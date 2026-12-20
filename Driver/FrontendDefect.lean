/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Frontend
import Driver.BoolInit

/-!
# Known frontend miscompiles, refused until the pin that fixes them

The pinned lean-c-frontend (`cd0ea7c5`, since PR #749) elaborates some defined C17
programs to an `Ast.Program` that behaves differently from the source
(ledger 173, block F; docs/TRUST.md, *Known frontend defects*). The
compiler's theorems are about the elaborated program, so they still hold;
what fails is applying them to the source text. Until the frontend pin
that fixes each defect, the driver
refuses the source patterns behind them, with a scan of the tokens of the
preprocessed unit (system headers included), on the model of
`Driver.BoolInit`'s scope-hazard scan (`BoolInit.hazardStep`). It runs on
a unit the frontend elaborated, after `BoolInit`'s check (whose refusals
of static initialisers in a unit with a scope hazard keep their code), and
before the slice check. The scan needs no elaborated program:

* `driver.tag-scope` (`tagScopeAt`; issues #837 and #844): a declaration
  of a tag or an enumeration constant whose scope the pinned frontend
  rolls back, reorders or binds out of source order (C17 6.2.1p4, p7):
  - a tag body (`struct`, `union` or `enum` with `{`) inside parentheses
    or brackets, counted from the innermost enclosing brace (so a block
    of a statement expression starts again at 0): in the operand of
    `sizeof`, an alignof, `typeof`, a generic selection,
    `__builtin_constant_p` or an attribute, a cast, a compound literal,
    an array bound or a prototype. The frontend rolls back the
    declarations of a generic selection's unselected associations and of
    `__builtin_constant_p`'s argument, elaborates association types
    before the selected expression, an array's bounds right to left
    (`int a[(enum { N = 2 })2][N];` with a file-scope `enum { N = 1 };`
    gives `sizeof a` 8, GCC 16: no `sizeof` is needed), an array's
    initialiser for its length before the initialiser's own
    declarations, and a GNU compound literal's `__typeof__` type name only
    provisionally. A prototype's tag body is refused only because the
    scan does not tell those parentheses apart (a cast's can itself
    misbind, as in the array bound above);
  - a `struct`, `union` or `enum` keyword inside a generic selection or
    `__builtin_constant_p` (also `(__builtin_constant_p)(...)`), a body or
    not: a forward reference (`struct S *`) declares the tag there, and is
    rolled back too (#844's v4). Not a reference, with no body and not
    the whole declaration (`struct S;`, 6.7.2.3p7), to a tag named earlier
    at file scope, which is visible there and declares nothing new
    (6.7.2.3p9);
  - a tag body after an attribute (`__attribute__`, `[[...]]`) or
    `_Alignas` argument naming an identifier, in the same declaration's
    specifiers: the frontend resolves a GNU attribute's argument after the
    body (`typedef __attribute__((aligned(N))) enum { N = 16 } T;` sees the
    inner `N`). It takes `_Alignas` in source order, which is included
    only conservatively, as in `BoolInit`.
* `driver.self-init` (`selfInitAt`; issue #844's v1): a name in the
  initialiser of the array of unknown size its declarator declares
  (`static char a[] = { [sizeof a[0]] = 1 };`): the frontend computes the
  array's length before the array is in scope, so the name can denote an
  outer declaration (6.2.1p7). Any mention is refused, not only one in a
  designator (`char a[] = { sizeof a[0] };` is elaborated correctly).
* `driver.volatile-literal` (`volatileLiteralAt`; issue #829): a compound
  literal whose type name may be volatile: one with a `volatile` keyword
  (any spelling), a `typeof` (any spelling, whose operand's
  qualifiers the scan cannot see), or a name of `volatileNames`. In GNU
  modes the frontend elaborates a compound literal of the type of the
  object or member it initialises as the braced list it holds
  (`compoundAsList?`), and drops `volatile`, so the literal's volatile
  write and read (5.1.2.3p6) are erased. A compound literal the frontend
  keeps is refused by the slice (`slice.expr`), so this refuses nothing
  more that elaborates to a compound literal, in every dialect.

* `driver.alignof-expr` (`alignofExprAt`; issue #899,
  lean-c-frontend#356): GNU `__alignof__` or `__alignof` applied to an
  expression. The pinned frontend folds it to the alignment of the
  expression's type where GCC gives the designated object's (`long a
  __attribute__((aligned(4)));` then `__alignof__(a)` is 8, GCC 4; also
  through `*&a`). A GNU extension, but the default dialect is GNU17. The
  operand is a type name only if it starts with a type keyword or a
  file-scope typedef name the unit declares as nothing else
  (`typeNamesOf`).

* `driver.mode-type` (`modeTypeAt`; issue #844's v11): a GNU `mode`
  attribute inside parentheses or brackets, or nested in another
  attribute's argument, as on a type name, which the
  pinned frontend ignores there.

These are refusals of defined programs, each lifted when its own fix is
pinned: docs/TRUST.md, *Known frontend defects*, names the fix. The
`driver.tag-scope`, `driver.self-init`, `driver.volatile-literal` and
`driver.mode-type` fixes are in the next re-pin (PR #887, `9d5795b4`); the
`driver.alignof-expr` fix (lean-c-frontend#356) is not, and waits for a
later re-pin.
-/

namespace Driver.FrontendDefect

open LeanCFrontend LeanCFrontend.Syntax

/-- A `struct`, `union` or `enum` keyword. -/
def isTagKw : TokKind → Bool
  | .kw .struct | .kw .union | .kw .enum => true
  | _ => false

/-- The state of `tagStep`: `d`, the nesting depth in parentheses and
brackets since the innermost open brace, and `saved`, the depths of the
enclosing braces; `gd`, the depth inside the outermost generic selection
or `__builtin_constant_p` (every bracket counted, 0 outside), with
`garm` set after one's keyword until its `(`; `tag`, the depth of a
pending `struct`, `union` or `enum` keyword whose body may follow, and
whether its name has been seen (a second identifier at that depth ends
it; an attribute may come between the name and the body); `attr`, the depth at an attribute
(`__attribute__`, `[[`) or `_Alignas`, with the depth inside it up to
which an identifier is the attribute's own name (as `BoolInit.HzSt`);
`argId`, an attribute or `_Alignas` argument has named an identifier
since the last `;`, `{` or `}` outside parentheses and brackets;
`prevL`, the previous token was `[`; `fileTags`, the tags named so far
at file scope (outside braces, parentheses and brackets); `gref`, a tag
keyword inside a generic selection or `__builtin_constant_p`, with its
name once seen, waiting for the token after it; `hit`, the first refused
token. -/
structure TagSt where
  d : Nat := 0
  saved : List Nat := []
  gd : Nat := 0
  garm : Bool := false
  tag : Option (Nat × Bool) := none
  attr : Option (Nat × Nat) := none
  argId : Bool := false
  prevL : Bool := false
  fileTags : Std.HashSet String := {}
  gref : Option (SrcPos × Option String) := none
  hit : Option SrcPos := none

/-- The step of `tagScopeAt` at token `t`. -/
def tagStep (a : TagSt) (t : Token) : TagSt :=
  if a.hit.isSome then a else
  let k := t.kind
  let pb := k == .punct .lparen || k == .punct .lbracket
  let pc := k == .punct .rparen || k == .punct .rbracket
  -- A generic selection's or `__builtin_constant_p`'s parenthesised
  -- group; `(__builtin_constant_p)(...)` too.
  let (gd, garm) :=
    if a.gd > 0 then (if BoolInit.opens k then a.gd + 1 else if BoolInit.closes k then a.gd - 1 else a.gd, false)
    else if a.garm && k == .punct .lparen then (1, false)
    else if a.garm && k == .punct .rparen then (0, true)
    else match k with
      | .kw .generic => (0, true)
      | .ident "__builtin_constant_p" => (0, true)
      | _ => (0, false)
  let tagKw := isTagKw k
  -- A tag body: a `{` after a pending tag keyword.
  let body := k == .punct .lbrace && a.tag.isSome
  -- A tag keyword inside a generic selection or `__builtin_constant_p` is
  -- refused unless it names, with no body, a tag named before at file
  -- scope, which stays visible (a reference declares nothing new,
  -- 6.7.2.3p9).
  let (gHit, gref) : Option SrcPos × Option (SrcPos × Option String) := match a.gref, k with
    | some (p, none), .ident n => (none, some (p, some n))
    | some (p, none), _ => (some p, none)
    | some (p, some n), _ =>
      if k != .punct .lbrace && k != .punct .semi && a.fileTags.contains n then (none, none) else (some p, none)
    | none, _ => (none, none)
  let gref := if gHit.isNone && tagKw && a.gd > 0 then some (t.pos, none) else gref
  let hit := if gHit.isSome then gHit
    else if body && (a.d > 0 || a.argId) then some t.pos else none
  -- The pending tag keyword, as in `BoolInit.hazardStep`; one nested in a
  -- pending tag's attribute keeps the outer one pending.
  let tag : Option (Nat × Bool) :=
    if tagKw then
      match a.tag with
      | some (td, n) => if a.d > td then some (td, n) else some (a.d, false)
      | none => some (a.d, false)
    else match a.tag with
      | none => none
      | some (td, named) =>
        if a.d == td then
          match k with
          | .punct .semi | .punct .comma | .punct .assign | .punct .star
          | .punct .lbrace | .punct .rbrace | .punct .rparen | .punct .rbracket => none
          | .ident _ => if named then none else some (td, true)
          | _ => some (td, named)
        else if a.d < td then none
        else some (td, named)
  -- Attributes and `_Alignas`.
  let startAttr : Option (Nat × Nat) := match k with
    | .kw .attribute => some (a.d, 2)
    | .kw .alignas => some (a.d, 0)
    | .punct .lbracket => if a.prevL then some (a.d - 1, 2) else none
    | _ => none
  let d' := if pb then a.d + 1 else if pc then a.d - 1 else a.d
  let inArg := match a.attr with
    | some (ad, nm) => (k matches .ident _) && a.d > ad + nm
    | none => false
  let attr := match a.attr with
    | some (ad, nm) => if pc && d' ≤ ad then none else some (ad, nm)
    | none => startAttr
  let argId := if a.d == 0 && (k == .punct .semi || k == .punct .lbrace || k == .punct .rbrace) then false
    else a.argId || inArg
  -- A brace starts the depth again; its `}` restores it.
  let (d'', saved) :=
    if k == .punct .lbrace then (0, d' :: a.saved)
    else if k == .punct .rbrace then (match a.saved with | s :: r => (s, r) | [] => (0, []))
    else (d', a.saved)
  -- A tag named at file scope.
  let fileTags := match a.tag, k with
    | some (0, false), .ident n => if a.d == 0 && a.saved.isEmpty then a.fileTags.insert n else a.fileTags
    | _, _ => a.fileTags
  { d := d'', saved, gd, garm, tag, attr, argId, prevL := k == .punct .lbracket, fileTags, gref, hit }

/-- The first token of `toks` behind a tag declaration whose scope the
pinned frontend can misbind (`driver.tag-scope`, the module doc). One
pass over the tokens. -/
def tagScopeAt (toks : Array Token) : Option SrcPos :=
  let a := toks.foldl tagStep {}
  a.hit <|> a.gref.map (·.1)

/-- The index of the `=` that begins the initialiser of the declarator
whose name ends before index `i` of `toks` (after the name's `[]`), at
nesting depth `d` in parentheses and brackets: none at a `;`, `,`, brace
or the end at depth 0. A `)` at depth 0 closes the declarator's own
parentheses (`int (a[]) = ...`) and is passed. -/
def assignAfter (toks : Array Token) (i d : Nat) : Option Nat :=
  if h : i < toks.size then
    match toks[i].kind with
    | .punct .assign => if d == 0 then some i else assignAfter toks (i + 1) d
    | .punct .lparen | .punct .lbracket => assignAfter toks (i + 1) (d + 1)
    | .punct .rparen | .punct .rbracket => assignAfter toks (i + 1) (d - 1)
    | .punct .semi | .punct .comma | .punct .lbrace | .punct .rbrace =>
      if d == 0 then none else assignAfter toks (i + 1) d
    | .eof => none
    | _ => assignAfter toks (i + 1) d
  else none
termination_by toks.size - i

/-- The index of the first token after index `i` of `toks` that is not a
`)`. -/
def skipClose (toks : Array Token) (i : Nat) : Nat :=
  if h : i < toks.size then
    if toks[i].kind == .punct .rparen then skipClose toks (i + 1) else i
  else i
termination_by toks.size - i

/-- The position of the first mention, in the initialiser that begins
after the `=` at index `s` of `toks` (to its end, `BoolInit.initEnd`), of
the identifier `n`, not after `.` or `->` (a member name). -/
def mentionIn (toks : Array Token) (s : Nat) (n : String) : Option SrcPos := Id.run do
  let e := BoolInit.initEnd toks (s + 1) 0 0
  for h : x in [s + 1:e] do
    if toks[x]?.map (·.kind) == some (.ident n) then
      let member := x > 0 && (toks[x - 1]?.map fun t => t.kind == .punct .dot || t.kind == .punct .arrow) == some true
      if !member then return some toks[x]!.pos
  return none

/-- The first token of `toks` that names, in its initialiser, the array
that its declarator declares (`driver.self-init`): the identifier of a
declarator followed (after any `)`) by `[]`, or at a position of
`arrays` (the declarators of the elaborated program's array objects)
and followed by no `[` (an array of unknown size through a typedef or
`typeof`, `static A a = ...` with `typedef char A[];`),
then an `=` (`assignAfter`), and the same identifier in the initialiser
(`mentionIn`). Each candidate's initialiser is scanned once. -/
def selfInitAt (toks : Array Token) (arrays : Std.HashSet SrcPos) : Option SrcPos := Id.run do
  for h : i in [0:toks.size] do
    if let .ident n := toks[i].kind then
      let j := skipClose toks (i + 1)
      let s? :=
        if (toks[j]?.map (·.kind)) == some (.punct .lbracket) && (toks[j + 1]?.map (·.kind)) == some (.punct .rbracket) then
          assignAfter toks (j + 2) 0
        -- An array of the elaborated program whose declarator gives no
        -- bound (its type a typedef's or `typeof`'s, maybe of unknown size).
        else if arrays.contains toks[i].pos && (toks[j]?.map (·.kind)) != some (.punct .lbracket) then
          assignAfter toks (i + 1) 0
        else none
      if let some s := s? then
        if let some q := mentionIn toks s n then return some q
  return none

/-- The declarator positions of the array objects of `p`: those with
static storage, and the automatic objects of its function definitions. -/
def arrayObjects (p : Ast.Program) : Std.HashSet SrcPos := Id.run do
  let mut s : Std.HashSet SrcPos := {}
  for g in p.globals do
    if g.type.ty matches .array .. then s := s.insert g.loc
  for f in p.functions ++ p.sharedFunctions do
    if let some b := f.body then
      for l in b.locals do
        if l.type.ty matches .array .. then s := s.insert l.loc
  return s

/-- A segment of `volatileNames`: the tokens of one declaration at one
brace level so far: whether one is volatile (`volTok`), whether one is
`typedef`, and its identifiers. -/
structure VolSeg where
  vol : Bool := false
  isTypedef : Bool := false
  ids : Array String := #[]

/-- The state of `volNamesStep`: `names`, the names found so far; `pd`,
the nesting depth in parentheses and brackets; `segs`, the segment of
each open brace level (innermost first, the file scope's last); `frames`,
for each open brace, the name of the tag whose body it is, whether it is
one, `pd` at its `{`, and whether a volatile token is inside it (across
its declarations); `tag`, a pending tag keyword (its `pd`, and its
name once seen). -/
structure VolSt where
  names : Std.HashSet String := {}
  pd : Nat := 0
  segs : List VolSeg := [{}]
  frames : List (Option String × Bool × Nat × Bool) := []
  tag : Option (Nat × Option String) := none

/-- The token is a `volatile` keyword, or a name of `names`. -/
def volTok (names : Std.HashSet String) : TokKind → Bool
  | .kw .volatile => true
  | .ident n => names.contains n
  | _ => false

/-- The token may make the type it is in volatile: `volTok`, or a
`typeof` (`typeof`, `__typeof__`, `typeof_unqual`), whose operand's
qualifiers the scan cannot see. -/
def volishTok (names : Std.HashSet String) (k : TokKind) : Bool :=
  volTok names k || k == .kw .typeof || k == .kw .typeofUnqual

/-- The step of `volatileNames` at token `t`. -/
def volNamesStep (a : VolSt) (t : Token) : VolSt :=
  let k := t.kind
  let vol := volishTok a.names k
  let (cur, rest) := match a.segs with
    | c :: r => (c, r)
    | [] => ({}, [])
  let cur : VolSeg := { vol := cur.vol || vol, isTypedef := cur.isTypedef || k == .kw .typedef,
                        ids := match k with | .ident n => cur.ids.push n | _ => cur.ids }
  let body := k == .punct .lbrace && a.tag.isSome
  let aframes := if vol then (match a.frames with | (n, t, o, _) :: r => (n, t, o, true) :: r | [] => []) else a.frames
  let (names, segs, frames) : Std.HashSet String × List VolSeg × List (Option String × Bool × Nat × Bool) :=
    if k == .punct .semi then
      -- The end of a declaration: a volatile `typedef` declaration's
      -- identifiers are names (more than the typedef names).
      ((if cur.isTypedef && cur.vol then cur.ids.foldl (fun (s : Std.HashSet String) n => s.insert n) a.names
        else a.names), ({} : VolSeg) :: rest, aframes)
    else if k == .punct .lbrace then
      (a.names, ({} : VolSeg) :: cur :: rest,
        ((if body then a.tag.bind (·.2) else none), body, a.pd, false) :: aframes)
    else if k == .punct .rbrace then
      match rest, aframes with
      | parent :: rest', (nm, isTag, opd, fv) :: frames0 =>
        -- A volatile token inside the closed brace (a member's or a
        -- nested tag's) marks the enclosing brace too.
        let v := fv || cur.vol
        let frames' := if v then (match frames0 with | (n, t, o, _) :: r => (n, t, o, true) :: r | [] => []) else frames0
        if isTag then
          ((match nm with | some s => if v then a.names.insert s else a.names | none => a.names),
            { parent with vol := parent.vol || v } :: rest', frames')
        -- A function body or a block at depth 0 ends its declaration; a
        -- brace in parentheses or brackets (a compound literal's, a
        -- statement expression's) does not.
        else if opd == 0 then (a.names, ({} : VolSeg) :: rest', frames')
        else (a.names, parent :: rest', frames')
      | _, _ => (a.names, [{}], [])
    else (a.names, cur :: rest, aframes)
  let tag : Option (Nat × Option String) :=
    if isTagKw k then some (a.pd, none)
    else match a.tag with
      | none => none
      | some (dd, nm) =>
        if a.pd != dd then (if a.pd < dd then none else some (dd, nm))
        else match k with
          | .ident s => if nm.isNone then some (dd, some s) else none
          | .punct .semi | .punct .comma | .punct .assign | .punct .star | .punct .lbrace
          | .punct .rbrace | .punct .rparen | .punct .rbracket => none
          | _ => some (dd, nm)
  let pd := if k == .punct .lparen || k == .punct .lbracket then a.pd + 1
    else if k == .punct .rparen || k == .punct .rbracket then a.pd - 1 else a.pd
  { names, pd, segs, frames, tag }

/-- The names that may make a type volatile, in source order, in one pass
over `toks`: every identifier of a `typedef` declaration (from the start
of the declaration to its `;`, so `volatile typedef int V;` too) with a
volatile token (`volishTok`: a `volatile` or `typeof` keyword or an
earlier such name) in it, a tag body's included, and the name of every
tag whose body has one (a member's, a nested tag's or a pointer's
qualifier: more than the volatile types, which only refuses more). -/
def volatileNames (toks : Array Token) : Std.HashSet String :=
  (toks.foldl volNamesStep {}).names

/-- A compound literal's `(` cannot follow this token: an identifier, `)`
or `]` (a function declarator's, a call's or a subscript's group), or a
keyword whose parenthesised group a `{` follows (`if`, `while`, `for`,
`switch`) or that is followed by a group of its own (`__attribute__`,
`asm`). -/
def notLiteralAfter : TokKind → Bool
  | .ident _ | .punct .rparen | .punct .rbracket => true
  | .kw .if | .kw .while | .kw .for | .kw .switch | .kw .attribute | .kw .asm => true
  | _ => false

/-- The first compound literal of `toks` whose type name may be volatile
(`driver.volatile-literal`): a `(`, not after `notLiteralAfter`, whose
matching `)` is followed by `{`, with a `volatile` keyword, a `typeof`
keyword (`typeof`, `__typeof__`, `typeof_unqual`) or a name of
`volatileNames` between them. Linear: the parentheses are matched with a
stack, and the tokens counted by prefix sums. -/
def volatileLiteralAt (toks : Array Token) : Option SrcPos := Id.run do
  let names := volatileNames toks
  let bad : TokKind → Bool := volishTok names
  -- `cnt[i]`, the number of such tokens before index `i`.
  let mut cnt : Array Nat := #[0]
  for t in toks do cnt := cnt.push (cnt.back! + if bad t.kind then 1 else 0)
  let mut stack : List Nat := []
  for h : j in [0:toks.size] do
    match toks[j].kind with
    | .punct .lparen => stack := j :: stack
    | .punct .rparen =>
      match stack with
      | i :: r =>
        stack := r
        let lit := (toks[j + 1]?.map (·.kind)) == some (.punct .lbrace)
          && !(i > 0 && (toks[i - 1]?.map (notLiteralAfter ·.kind)) == some true)
        if lit && cnt[j]! > cnt[i + 1]! then return some toks[i]!.pos
      | [] => pure ()
    | _ => pure ()
  return none

/-- The token can begin a type name (C17 6.7.7): a type specifier or
qualifier keyword, an attribute, or an identifier of `typeNames`. -/
def typeStart (typeNames : Std.HashSet String) : TokKind → Bool
  | .kw k => match k with
    | .void | .char | .short | .int | .long | .float | .double | .signed | .unsigned
    | .bool | .complex | .struct | .union | .enum | .const | .volatile | .restrict
    | .atomic | .typeof | .typeofUnqual | .attribute | .int128 | .int128T | .uint128T
    | .builtinVaList => true
    | _ => false
  | .ident n => typeNames.contains n
  | _ => false

/-- The index of the `)` that closes, at depth `d`, the parenthesis open
before index `i` of `toks` (every bracket counted), or the size. -/
def closeOf (toks : Array Token) (i d : Nat) : Nat :=
  if h : i < toks.size then
    let k := toks[i].kind
    if BoolInit.closes k then (if d == 0 then i else closeOf toks (i + 1) (d - 1))
    else if BoolInit.opens k then closeOf toks (i + 1) (d + 1)
    else closeOf toks (i + 1) d
  else toks.size
termination_by toks.size - i

/-- The first GNU `__alignof__` or `__alignof` of `toks` applied to an
expression (`driver.alignof-expr`, issue #899): one not followed by `(`
and a token that can begin a type name (`typeStart`), or whose
parenthesised type name a `{` follows (a compound literal). `typeNames` is the
typedef names the scan takes as types (`typeNamesOf`); any other
identifier, a `(`, a `*` or anything else after the `(` is an expression
operand, refused. `_Alignof` takes only a type name in the pinned
frontend, which rejects an expression operand. -/
def alignofExprAt (toks : Array Token) (typeNames : Std.HashSet String) : Option SrcPos := Id.run do
  for h : i in [0:toks.size] do
    if toks[i].kind == .kw .gnuAlignof then
      let isType := (toks[i + 1]?.map (·.kind)) == some (.punct .lparen)
        && (toks[i + 2]?.map (typeStart typeNames ·.kind)) == some true
        -- Not a compound literal's type name, `__alignof__(long){0}`.
        && (toks[closeOf toks (i + 2) 0 + 1]?.map (·.kind)) != some (.punct .lbrace)
      if !isType then return some toks[i].pos
  return none

/-- The names `alignofExprAt` takes as types: the file-scope typedef
names of `p`, less every name the unit also declares as an object or
function (`globals`, `functions` and their shared names), a parameter or
automatic object of a function definition, or an enumeration constant,
which could hide the typedef name where `__alignof__` names it. A
block-scope typedef name is not one, so an operand naming it is refused
(more than the defect). -/
def typeNamesOf (p : Ast.Program) : Std.HashSet String := Id.run do
  let mut other : Std.HashSet String := {}
  for g in p.globals ++ p.sharedGlobals do other := other.insert g.name
  for f in p.functions ++ p.sharedFunctions do
    other := other.insert f.name
    if let some b := f.body then
      for q in b.params do other := other.insert q.var.source
      for l in b.locals do other := other.insert l.source
  for e in p.enums do
    for (n, _) in e.enumerators do other := other.insert n
  let mut s : Std.HashSet String := {}
  for (n, _) in p.typedefs do
    if !other.contains n then s := s.insert n
  return s

/-- The state of `modeStep`: `d` and `saved`, as `TagSt`'s; `attr`, the
depth at an open attribute (`__attribute__`, `[[`); `prevL`, the previous
token was `[`; `hit`, the first refused token. -/
structure ModeSt where
  d : Nat := 0
  saved : List Nat := []
  attr : Option Nat := none
  prevL : Bool := false
  hit : Option SrcPos := none

/-- The step of `modeTypeAt` at token `t`. -/
def modeStep (a : ModeSt) (t : Token) : ModeSt :=
  if a.hit.isSome then a else
  let k := t.kind
  let pb := k == .punct .lparen || k == .punct .lbracket
  let pc := k == .punct .rparen || k == .punct .rbracket
  let d' := if pb then a.d + 1 else if pc then a.d - 1 else a.d
  -- A `mode` attribute's name, in an attribute opened inside parentheses
  -- or brackets: a type name's (`sizeof`, a cast, a compound literal,
  -- `typeof`, a generic association; a prototype's parameter too, more).
  -- Also any `mode` deeper than an attribute's names, as in an attribute
  -- nested in another's argument (`aligned(sizeof(int
  -- __attribute__((mode(DI)))))`), whose depth `attr` does not record.
  let hit := match a.attr, k with
    | some ad, .ident n => if (ad > 0 || a.d > ad + 2) && (n == "mode" || n == "__mode__") then some t.pos else none
    | _, _ => none
  let attr := match a.attr with
    | some ad => if pc && d' ≤ ad then none else some ad
    | none => match k with
      | .kw .attribute => some a.d
      | .punct .lbracket => if a.prevL then some (a.d - 1) else none
      | _ => none
  let (d'', saved) :=
    if k == .punct .lbrace then (0, d' :: a.saved)
    else if k == .punct .rbrace then (match a.saved with | s :: r => (s, r) | [] => (0, []))
    else (d', a.saved)
  { d := d'', saved, attr, prevL := k == .punct .lbracket, hit }

/-- The first GNU `mode` attribute (`mode`, `__mode__`, also as
`[[gnu::mode(...)]]`) of `toks` inside parentheses or brackets, counted
from the innermost brace, or nested in another attribute's argument (`driver.mode-type`, issue #844's v11): the
pinned frontend ignores `mode` on a type name (`sizeof(int
__attribute__((mode(QI))))` is 4, GCC 1). On a declaration outside
parentheses (glibc's `typedef int register_t __attribute__ ((__mode__
(__word__)));`) it applies it, which is not refused. -/
def modeTypeAt (toks : Array Token) : Option SrcPos :=
  (toks.foldl modeStep {}).hit

/-- The refusals of this module, by code. -/
inductive Defect where
  | tagScope | selfInit | volatileLiteral | alignofExpr | modeType
  deriving DecidableEq, Repr

/-- The first refused pattern of the tokens of the preprocessed `text` of
`file` (as the frontend lexes it, with the pragmas the parser lifts out
taken out first, as `BoolInit.boolInitPtrsIn` does), elaborated as `p`,
in the order `driver.tag-scope`, `driver.self-init`,
`driver.volatile-literal`, `driver.alignof-expr`, `driver.mode-type`. -/
def defectIn (d : Dialect) (file text : String) (p : Ast.Program) : Option (Defect × SrcPos) :=
  let toks := (Syntax.liftPragmas (Syntax.lex d file text).1).1
  match tagScopeAt toks with
  | some q => some (.tagScope, q)
  | none => match selfInitAt toks (arrayObjects p) with
    | some q => some (.selfInit, q)
    | none => match volatileLiteralAt toks with
      | some q => some (.volatileLiteral, q)
      | none => match alignofExprAt toks (typeNamesOf p) with
        | some q => some (.alignofExpr, q)
        | none => (modeTypeAt toks).map (.modeType, ·)

end Driver.FrontendDefect
