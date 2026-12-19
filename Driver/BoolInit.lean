/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Frontend

/-!
# Pointers converted to `_Bool` in static initialisers

The pinned lean-c-frontend folds the initialiser of an object with static
storage to a constant where it can, and keeps the folded value in the
flattened initialiser; the typed initialiser (`StaticInit.staticScalar`)
may keep a top-level conversion to `_Bool` with its operand (`_Bool b =
&x;`, flattened to the byte 1); a pointer-to-integer
conversion it does not fold (`unsigned long t = (unsigned long)&x;`) is
kept as a `pointerToInt` expression, which the slice refuses
(`Slice.checkStaticInit`) after this check. For an arithmetic type one
pointer operand its fold admits is the operand of a conversion to
`_Bool` (`evalArith`, `.conv .toBool`), which it folds with `ptrConst`
(an integer-valued pointer converted to an integer is folded too,
below):
an address constant is 1 and an integer-valued pointer is compared with
0. `ptrConst` neither checks that the pointer arithmetic stays inside its
object (C17 6.5.6p8) nor reports an overflow of the integer index (it
drops `evalIntConst`'s overflow flag), so `int a[2]; int x = (_Bool)(a +
100);` folds to 1 with no diagnostic, and neither the driver
(`const.overflow`) nor the semantics (`InitExprsOK`, which sees only the
constant) can see the undefined behaviour (PR #53, reviews 1 and 2; a
`_Bool` object's own conversion, `_Bool f = a + 100;`, is kept since
kim-em/lean-c-frontend#68, below).

Until the frontend keeps every such operand, the driver checks the initialiser
of every object with static or thread storage duration holding integers
(an integer type, `_Bool` included, or an array of one: the frontend's
`.int`; an object of an enumerated type is left to the slice, which
refuses its type) against an allowlist of its tokens (`intInitBad`), from
the `=` after the object's declarator to the end of its initialiser (a
`;`, or a `,` at nesting depth 0 outside the middle operand of a `?:`),
in one pass over the unit's tokens (PR #53, review 3), with the pragmas
the parser lifts out taken out first. A definition with no explicit
initialiser (zero-initialised, C17 6.7.9p10, a tentative definition
included, 6.9.2p2) passes, as does a declaration that defines nothing. The
allowlists:

* an object holding `_Bool`s: only integer and character constants,
  parentheses, commas, the arithmetic, bitwise, relational, logical and
  conditional operators, and one outer pair of braces. No identifier,
  keyword (so no cast and no `sizeof`), string or other brace;
* any other integer object, outside the operand of `sizeof` or
  `_Alignof` (C23 `alignof`, GNU `__alignof__`), which is not evaluated
  (so C23's `alignof(typeof(true))` passes): no `_Bool` (or C23 `bool`)
  keyword, no `typeof`, `typeof_unqual` or `__typeof__`, and no typedef
  name that may name `_Bool` (`boolTypedefs`) (no conversion to `_Bool`
  by a cast, written, through a typedef name or through `typeof`, as
  `(typeof(true))p` in C23: issue #62); no identifier but an
  enumeration constant or a typedef name of an integer type other than
  `_Bool` or an enumerated type that the unit declares as nothing else,
  in any scope, and that no `typedef` declaration at block scope or that
  may name `_Bool` declares or mentions (`intNames`), a tag, or a member designator of `__builtin_offsetof`
  with no index; and nothing that forms a pointer (`ordStep`).

The second allowlist is milestone 12's RC-1 (the milestone 12 plan,
PR #777, issue #54), which admits real code's enumeration constants,
integer typedef casts and `offsetof` members. It is narrow because the
pinned frontend folds more than the conversion to `_Bool` without a
check (Codex round 1 on PR #795): a pointer's arithmetic converted to an
integer (`(int)((char *)0 + I)`, 6.5.6p8), the overflow of the integer
in a pointer (`(int)(void *)(I + 1)`), a reference to a name with no
definition in an operand it does not evaluate (`0 && &missing`,
`_Generic(&missing, ...)`, 6.9p5) and an `offsetof` index past its
array's bound. With no object or function named and no pointer formed
(no pointer declarator, string literal but as a whole element, compound
literal, `nullptr`, `->` or unary `&&`), none of these has an operand.
An enumeration constant's own definition is not scanned: its value is
an integer constant expression, but one whose fold erased the same
operations (`enum { E = _Generic(&missing, default: 7) }`) passes on
through `E`, undefined in C17 and folded to a value (a fidelity gap,
issue #807). A name an enumeration constant or integer typedef name
shares with an object, function, parameter or automatic object of a
function definition, block-scope typedef name or file-scope typedef
name of another type is refused everywhere, so no declaration in any
scope that outlives its own declarator can make an admitted name an
object or a pointer type where it is used (`intNames`); a prototype's
parameter names (prototype scope, 6.2.1p4) are not excluded, as they
end with the prototype, and one inside an initialiser can only be
inside a type name, which the pointer rules refuse outside the operand
of `sizeof`, or inside a generic selection, below. Two frontend
defects narrow it further: the constants of an enumeration whose
constants have the enumerated type (a value outside `int`, GNU), which
the pinned frontend types so even when GCC gives `int`, are refused;
and so is every name spelt inside a `_Generic(...)` or
`__builtin_constant_p(...)` anywhere in the unit, and an initialiser
naming one anywhere, `sizeof` operands included (`genNames`, issue
#837).

lean-c-frontend's fix of kim-em/lean-c-frontend#68 (`ad84c0b`, in the
pinned `92db4912`) keeps the conversion of a `_Bool` object's own
initialiser (`_Bool f = a + 100;` elaborates to `conv toBool (ptrAdd
...)`), but a conversion inside an integer object's or a member's
initialiser is still folded with no check (`int x = (_Bool)(a - 1);`
elaborates to the constant 1; checked on 2026-12-19), which is why the
keyword and typedef refusals stay.

Defined initialisers are refused too (`_Bool f = a;`, `_Bool b =
(_Bool)1;`, `int x = (B)1;` with `typedef _Bool B;`, every identifier
in a `_Bool` object's initialiser, an enumerator's too, and an integer
object's `__builtin_bswap32(1u)` or `(long)(int *)0`): a restriction,
not a semantic rule (docs/C-SEMANTICS.md, *Restrictions of the
supported domain*). An overflow in the constants is reported by the fold
(`const.overflow`), which the driver refuses wherever it is
(`Driver.Overflow`). A structure or union's initialiser
(`compInitBad`, milestone 12's RC-1b, issue #807) gets the `_Bool` and
`typeof` keyword check over all of it, and each of its members of
integer type, found through the typed initialiser, the integer object's
scan; its pointer members are not scanned, as a pointer object's
initialiser is not. What the scans keep out is undefined in C17 (the
fold gives it a value: more defined than C17, docs/C-SEMANTICS.md,
c17-87 and c17-156), so they are fidelity refusals.
-/

namespace Driver.BoolInit

open LeanCFrontend LeanCFrontend.Ast LeanCFrontend.Syntax

mutual
/-- The type holds `_Bool` objects: a `_Bool`, or an array of them. -/
def qHasBool : QualType → Bool
  | .mk t _ _ => cHasBool t

def cHasBool : CType → Bool
  | .int .bool => true
  | .array e _ => qHasBool e
  | _ => false
end

/-- The type holds integer objects: an integer type, or an array of one. -/
def cHasInt : CType → Bool
  | .int _ => true
  | .array (.mk t _ _) _ => cHasInt t
  | _ => false

def opens : TokKind → Bool
  | .punct .lparen | .punct .lbracket | .punct .lbrace => true
  | _ => false

def closes : TokKind → Bool
  | .punct .rparen | .punct .rbracket | .punct .rbrace => true
  | _ => false

/-- The index after the `=` of the declarator at index `i` of `toks` (at
nesting depth `d`), or `none` if it has no initialiser before its end (a
`,` or `;` at depth 0). One pass over the declarator. -/
def afterEq (toks : Array Token) (i d : Nat) : Option Nat :=
  if h : i < toks.size then
    let k := toks[i].kind
    if k == .punct .assign && d == 0 then some (i + 1)
    else if opens k then afterEq toks (i + 1) (d + 1)
    else if closes k then afterEq toks (i + 1) (d - 1)
    else if (k == .punct .comma || k == .punct .semi || k == .eof) && d == 0 then none
    else afterEq toks (i + 1) d
  else none
termination_by toks.size - i

/-- The index of the end of the initialiser starting at index `i` of
`toks`, at nesting depth `d` with `q` unmatched `?` at depth 0: a `;` or
the end at depth 0, a `,` at depth 0 outside the middle operand of a
`?:`, or a closing bracket at depth 0. One pass over the initialiser. -/
def initEnd (toks : Array Token) (i d q : Nat) : Nat :=
  if h : i < toks.size then
    let k := toks[i].kind
    if opens k then initEnd toks (i + 1) (d + 1) q
    else if closes k then (if d == 0 then i else initEnd toks (i + 1) (d - 1) q)
    else if d == 0 && (k == .punct .semi || k == .eof) then i
    else if d == 0 && k == .punct .comma && q == 0 then i
    else if d == 0 && k == .punct .question then initEnd toks (i + 1) d (q + 1)
    else if d == 0 && k == .punct .colon && q > 0 then initEnd toks (i + 1) d (q - 1)
    else initEnd toks (i + 1) d q
  else i
termination_by toks.size - i

/-- The operators and punctuators of the `_Bool` allowlist. -/
def boolPunct : Punct → Bool
  | .lparen | .rparen | .comma | .question | .colon
  | .plus | .minus | .star | .slash | .percent | .amp | .pipe | .caret | .tilde | .bang
  | .shl | .shr | .lt | .gt | .le | .ge | .eqeq | .ne | .ampamp | .pipepipe => true
  | _ => false

/-- A token of the `_Bool` allowlist (braces are checked apart). -/
def boolOk : TokKind → Bool
  | .int _ | .char _ => true
  | .punct p => boolPunct p
  | _ => false

section
variable {M : Type → Type} [Monad M] (tick : M Unit)

/-- The first token of `ts` outside the `_Bool` allowlist. `tick` runs
once per token visited (issue #125). -/
def boolScanBy : List Token → M (Option SrcPos)
  | [] => pure none
  | t :: ts => do
    tick
    if boolOk t.kind then boolScanBy ts else pure (some t.pos)

/-- The first token of a `_Bool` object's initialiser `ts` outside the
allowlist: any but its first and last token being a brace (one outer
pair) counts. -/
def boolInitBadBy (ts : List Token) : M (Option SrcPos) :=
  let braced : Bool := match ts.head?, ts.getLast? with
    | some f, some l => f.kind == TokKind.punct .lbrace && l.kind == TokKind.punct .rbrace && ts.length ≥ 2
    | _, _ => false
  let inner : List Token := if braced then (ts.drop 1).take (ts.length - 2) else ts
  boolScanBy tick inner

/-- What an integer object's initialiser may name (`intInitBad`): `bt`,
the typedef names that may name `_Bool` (`boolTypedefs`), refused; and
`ok`, the identifiers admitted as ordinary identifiers (`intNames`):
enumeration constants and typedef names of integer types other than
`_Bool` or an enumerated type, none of which the unit also declares as anything else. -/
structure IntNames where
  bt : Std.HashSet String := {}
  ok : Std.HashSet String := {}

/-- The state of the scan below: `sd` and `m` as in `intInitBadBy`; `pk`
the kind of the previous token if the ordinary step or a
`__builtin_offsetof` state took it (`none` for a token of a skipped
operand, and at the start); `str` whether that token was a string
literal; `off` the position in a `__builtin_offsetof` (0 outside; 1
after the keyword; 2 in its type name, at parenthesis depth `od`; 3
before a member designator's first identifier; 4 after an identifier
of it; 5 after a `.` in it). -/
structure ScanSt where
  sd : Nat := 0
  m : Nat := 0
  pk : Option TokKind := none
  str : Bool := false
  off : Nat := 0
  od : Nat := 0

/-- A qualifier or attribute keyword: after a `*` it makes the `*` a
pointer declarator (`(char * const)`). -/
def afterStarDecl : TokKind → Bool
  | .kw .const | .kw .volatile | .kw .restrict | .kw .atomic | .kw .attribute => true
  | .punct .rparen | .punct .star | .punct .lbracket | .punct .comma => true
  | _ => false

/-- The previous token ends an operand, so a `&&` after it is binary. -/
def valueEnd : Option TokKind → Bool
  | some (.ident _) | some (.int _) | some (.char _) | some (.float _) | some (.str _)
  | some (.punct .rparen) | some (.punct .rbracket) | some (.punct .inc) | some (.punct .dec) => true
  | _ => false

/-- The previous token is `struct`, `union` or `enum`: an identifier
after it is a tag. -/
def tagKw : Option TokKind → Bool
  | some (.kw .struct) | some (.kw .union) | some (.kw .enum) => true
  | _ => false

/-- The ordinary step of `initStep`: the position of `t` if it is refused
outside an unevaluated operand (`.inl`), else the next state, in mode 0
(`.inr`). Refused: a `_Bool` or `typeof` keyword; a typedef name of
`c.bt` (no name of `c.bt` is in `c.ok`, so this refuses beyond `c.ok`
only a tag spelt as such a name: a restriction); an identifier that is not a tag (after `struct`, `union` or
`enum`) and not one of `c.ok` (so no object, function or builtin is
named; a label, `&&L`, is left to the frontend and the slice,
`intNames`); a `*` of a pointer declarator (followed by `)`, `*`, `[`, `,`
or a qualifier or attribute keyword); a string literal anywhere but as
a whole element, which is a token rule, not the absence of a pointer
value: a string element is an array, and a harmless exception is below
(after the start, `{`, `,`, `=` or another string, and
before `,`, `}`, another string or the end; any `,` counts, so a string
may also be an operand of a comma operator, as in the unevaluated arm
of `0 ? 2, "ab", 3 : 4`, where no pointer arithmetic is folded); a brace after `(` or `)`
(a compound literal or a statement expression); `nullptr`; `->`; and
unary `&&`. So no pointer value is formed outside an unevaluated
operand, but for the string operand of a comma operator noted above and
a pointer type named as a generic association's type (`int *: 0`, where
`*` is followed by `:`), which forms no value. -/
def ordStep (c : IntNames) (t : Token) (s : ScanSt) : SrcPos ⊕ ScanSt :=
  let k := t.kind
  let next : ScanSt := { s with sd := 0, m := 0, pk := some k, str := k matches .str _ }
  let strBefore : Bool := match s.pk with
    | none | some (.punct .lbrace) | some (.punct .comma) | some (.punct .assign) | some (.str _) => true
    | _ => false
  let strAfter : Bool := match k with
    | .punct .comma | .punct .rbrace | .str _ => true
    | _ => false
  if s.str && !strAfter then .inl t.pos
  else if s.pk == some (.punct .star) && afterStarDecl k then .inl t.pos
  else match k with
    | .kw .sizeof | .kw .alignof | .kw .gnuAlignof => .inr { next with m := 1 }
    | .ident n =>
      if c.bt.contains n then .inl t.pos
      else if tagKw s.pk || c.ok.contains n then .inr next
      else .inl t.pos
    | .kw .bool | .kw .typeof | .kw .typeofUnqual | .kw .nullptr | .punct .arrow => .inl t.pos
    -- Unary `&&`, a label's address (GNU): the fold can drop the label
    -- reference (Codex round 4 on PR #795). `&&` after no operand of its
    -- own (at the start, after an operator or a skipped `sizeof`
    -- operand) is taken as unary, refusing more.
    | .punct .ampamp => if valueEnd s.pk then .inr next else .inl t.pos
    | .str _ => if strBefore then .inr next else .inl t.pos
    | .punct .lbrace =>
      if s.pk == some (.punct .lparen) || s.pk == some (.punct .rparen) then .inl t.pos else .inr next
    | .kw .builtinOffsetof => .inr { next with off := 1 }
    | _ => .inr next

/-- One token of the scan below: the position of `t` if it is refused
(`.inl`), else the next state (`.inr`). It is pure and makes no call, so
the scan takes one step per token in every monad (Codex round 1 on PR
#136: an ordinary step built eagerly was run at every token by `Id` and
deferred by a state monad). Inside a `__builtin_offsetof` the type name
is scanned by `ordStep` (with no `sizeof`, alignof, `_Generic` or nested
`__builtin_offsetof`), and the member designator must be identifiers
separated by `.`: no `[` (an index is not checked against the bound). -/
def initStep (c : IntNames) (t : Token) (s : ScanSt) : SrcPos ⊕ ScanSt :=
  let k := t.kind
  let op := k == .punct .lparen || k == .punct .lbracket
  let cl := k == .punct .rparen || k == .punct .rbracket
  if s.off == 1 then
    if k == .punct .lparen then .inr { s with off := 2, od := 1, pk := some k, str := false } else .inl t.pos
  else if s.off == 2 then
    match k with
    | .kw .sizeof | .kw .alignof | .kw .gnuAlignof | .kw .generic | .kw .builtinOffsetof => .inl t.pos
    | .punct .comma => if s.od == 1 then .inr { s with off := 3, pk := some k, str := false } else
        match ordStep c t s with
        | .inl q => .inl q
        | .inr s' => .inr { s' with off := 2 }
    | _ =>
      let od := if k == .punct .lparen then s.od + 1 else if k == .punct .rparen then s.od - 1 else s.od
      if k == .punct .rparen && s.od == 1 then .inl t.pos
      else match ordStep c t s with
        | .inl q => .inl q
        | .inr s' => .inr { s' with off := 2, od := od }
  else if s.off == 3 || s.off == 5 then
    match k with
    | .ident _ => .inr { s with off := 4, pk := some k, str := false }
    | _ => .inl t.pos
  else if s.off == 4 then
    if k == .punct .dot then .inr { s with off := 5, pk := some k, str := false }
    else if k == .punct .rparen then .inr { s with off := 0, od := 0, pk := some k, str := false }
    else .inl t.pos
  else if s.sd > 0 then
    if op then .inr { s with sd := s.sd + 1, pk := none, str := false }
    else if cl then (if s.sd == 1 then .inr { s with sd := 0, m := 2, pk := none, str := false }
      else .inr { s with sd := s.sd - 1, pk := none, str := false })
    else .inr { s with pk := none, str := false }
  else if s.m == 1 then
    if op then .inr { s with sd := 1, pk := none, str := false }
    else match k with
      | .kw .sizeof | .kw .alignof | .kw .gnuAlignof
      | .punct .star | .punct .amp | .punct .minus | .punct .plus | .punct .bang | .punct .tilde
      | .punct .inc | .punct .dec => .inr { s with m := 1, pk := none, str := false }
      -- A generic selection: its parenthesised group is skipped next.
      | .kw .generic => .inr { s with m := 1, pk := none, str := false }
      | .ident _ | .int _ | .char _ | .float _ | .str _ => .inr { s with m := 2, pk := none, str := false }
      | _ => ordStep c t s
  else if s.m == 2 then
    if op then .inr { s with sd := 1, pk := none, str := false }
    else match k with
      | .punct .dot | .punct .arrow => .inr { s with m := 3, pk := none, str := false }
      | .punct .inc | .punct .dec => .inr { s with m := 2, pk := none, str := false }
      | _ => ordStep c t s
  else if s.m == 3 then
    match k with
    | .ident _ => .inr { s with m := 2, pk := none, str := false }
    | _ => ordStep c t s
  else ordStep c t s

/-- The first refused token of an integer object's initialiser
(`initStep`), outside the operands of `sizeof` and `_Alignof` (not
evaluated, C17 6.5.3.4p2), which are skipped: a parenthesised group, or
unary operators, a primary token (or `_Generic` and its group) and its
postfix groups (`[...]`, `(...)`), members (`.`, `->`) and `++`/`--`
(`sizeof a[0]`). Skipping less than the operand only refuses more. In
the state, `sd` is the nesting depth inside a skipped group (0 outside);
`m` the mode: 0 ordinary, 1 after `sizeof` or `_Alignof` (or a unary
operator of its operand), 2 after a primary of the operand (postfix may
follow), 3 after `.` or `->` in it. `tick` runs once per token visited
(issue #125), so that a test can count the scan's steps in a state
monad. -/
def intInitBadBy (c : IntNames) : List Token → ScanSt → M (Option SrcPos)
  | [], _ => pure none
  | t :: ts, s => do
    tick
    match initStep c t s with
    | .inl p => pure (some p)
    | .inr s' => intInitBadBy c ts s'

end

/-- `intInitBadBy` run with no counting, from the start: the scan the
driver uses. -/
def intInitBad (c : IntNames) (ts : List Token) : Option SrcPos :=
  Id.run (intInitBadBy (pure ()) c ts {})

/-- `boolInitBadBy` run with no counting: the scan the driver uses. -/
def boolInitBad (ts : List Token) : Option SrcPos :=
  Id.run (boolInitBadBy (pure ()) ts)

/-- The type holds structures or unions: one, or an array of them. -/
def cHasComp : CType → Bool
  | .composite _ => true
  | .array (.mk t _ _) _ => cHasComp t
  | _ => false

/-- The state of `typedefScan`: `bool`, the names so far of `typedef`
declarations that may name `_Bool`; `block`, the names so far of
`typedef` declarations at block scope (inside braces); `depth`, the
brace depth outside `typedef` declarations; `cur`, inside a `typedef`
declaration, the identifiers it has so far, whether its specifiers may
name `_Bool`, its own nesting depth (parentheses, brackets and braces)
and whether it is at block scope. -/
structure TdSt where
  bool : Std.HashSet String := {}
  block : Std.HashSet String := {}
  depth : Nat := 0
  cur : Option (List String × Bool × Nat × Bool) := none

/-- The step of `typedefScan` at token `t`. A `typedef` declaration ends
at a `;` at its own depth 0, so a `;` inside a structure or union it
declares (`typedef _Bool P(struct { int k; } *), B;`) does not end it. -/
def typedefStep (a : TdSt) (t : Token) : TdSt :=
  match a.cur, t.kind with
  | none, .kw .typedef => { a with cur := some ([], false, 0, a.depth > 0) }
  | none, .punct .lbrace => { a with depth := a.depth + 1 }
  | none, .punct .rbrace => { a with depth := a.depth - 1 }
  | none, _ => a
  | some (ns, b, 0, blk), .punct .semi =>
    { a with bool := if b then ns.foldl (·.insert ·) a.bool else a.bool,
             block := if blk then ns.foldl (·.insert ·) a.block else a.block, cur := none }
  | some (ns, _, d, blk), .kw .bool | some (ns, _, d, blk), .kw .typeof
  | some (ns, _, d, blk), .kw .typeofUnqual => { a with cur := some (ns, true, d, blk) }
  | some (ns, b, d, blk), .ident n => { a with cur := some (n :: ns, b || a.bool.contains n, d, blk) }
  | some (ns, b, d, blk), k =>
    if opens k then { a with cur := some (ns, b, d + 1, blk) }
    else if closes k then { a with cur := some (ns, b, d - 1, blk) }
    else a

/-- The `typedef` declarations of the unit, in one pass over its tokens:
`bool`, every identifier of a `typedef` declaration (to its `;`) with a
`_Bool` or `typeof` keyword or such a name in it, in source order (more
than the names of `_Bool`: `typedef _Bool B, *PB;` gives `PB` too, and
a structure's member names, which only refuses more); `block`, every
identifier of a `typedef` declaration at block scope. -/
def typedefScan (toks : Array Token) : TdSt :=
  toks.foldl typedefStep {}

/-- The typedef names of the unit that may name `_Bool` (`typedefScan`). -/
def boolTypedefs (toks : Array Token) : Std.HashSet String :=
  (typedefScan toks).bool

/-- The type is an integer type other than `_Bool` (not an enumerated
or atomic type). -/
def intNotBool : QualType → Bool
  | .mk (.int .bool) _ _ => false
  | .mk (.int _) _ _ => true
  | _ => false

/-- What an integer object's initialiser may name (`IntNames`): `bt`, the
typedef names that may name `_Bool`; `ok`, the enumeration constants of
`p` and its file-scope typedef names of integer types other than
`_Bool` or an enumerated type, less every name the unit also declares as anything but an
enumeration constant or such a typedef name: as an object or function
(with static storage or linkage: `globals`, `functions` and their shared
names), a parameter or automatic object of a function definition
(`params` and `locals`, by their names as written; a prototype's
parameters are not, their scope ending with the prototype), any identifier of a `typedef`
declaration at block scope or of one that may name `_Bool`
(`typedefScan`, from the `typedef` keyword on: member and parameter
names included, not a specifier written before the keyword), a name
spelt inside a generic selection or `__builtin_constant_p` (`gen`,
`genNames`), a constant of an enumeration whose constants have the
enumerated type, or a file-scope typedef name
of any other type, so that no declaration in any scope can make an
admitted name an object or a pointer type where it is used. (A label is
in a name space of its own and is not excluded: a label's address,
unary `&&`, is refused by `ordStep`.) -/
def intNames (p : Program) (td : TdSt) (gen : Std.HashSet String := {}) : IntNames :=
  let other : Std.HashSet String := Id.run do
    -- A typedef name of another type, or one that may name `_Bool`, at
    -- file scope (Claude stand-in for Codex round 2 on PR #795: an
    -- enumerator of the same name in a block made a pointer typedef's
    -- name admitted at file scope).
    let mut o := (td.block.union td.bool).union gen
    -- The constants of an enumeration whose constants have the
    -- enumerated type (a value outside `int`, a GNU extension): the
    -- pinned frontend types them so even when they fit `int`, where GCC
    -- gives `int` (Codex round 4 on PR #795: `LOW - 1 < 0`).
    for e in p.enums do
      if e.constantsHaveEnumType then
        for (n, _) in e.enumerators do o := o.insert n
    for (n, t) in p.typedefs do
      if !intNotBool t then o := o.insert n
    for g in p.globals do o := o.insert g.name
    for g in p.sharedGlobals do o := o.insert g.name
    for f in p.functions ++ p.sharedFunctions do
      o := o.insert f.name
      if let some b := f.body then
        for q in b.params do o := o.insert q.var.source
        for l in b.locals do o := o.insert l.source
    return o
  let ok : Std.HashSet String := Id.run do
    let mut s : Std.HashSet String := {}
    for e in p.enums do
      for (n, _) in e.enumerators do
        if !other.contains n then s := s.insert n
    for (n, t) in p.typedefs do
      if intNotBool t && !other.contains n then s := s.insert n
    return s
  { bt := td.bool, ok }

/-- Every identifier spelt inside a generic selection (`_Generic(...)`)
or a `__builtin_constant_p(...)` anywhere in `toks`. The pinned frontend
types their unselected and unevaluated operands and then rolls back the
declarations they make, and elaborates a generic selection's
association types before its selected expression, so a name or tag
used after or inside one can be bound to the wrong declaration
(issue #837; Codex round 4 on PR #795). An integer object's initialiser
naming one, anywhere (the operands of `sizeof` included), is refused
until the frontend's fix is pinned. One pass. -/
def genNames (toks : Array Token) : Std.HashSet String := Id.run do
  let mut out : Std.HashSet String := {}
  -- `d` the parenthesis depth inside the outermost region (0 outside);
  -- `arm` set after a trigger, until its `(`.
  let mut d := 0
  let mut arm := false
  for t in toks do
    match t.kind with
    | .kw .generic => if d == 0 then arm := true
    | .ident n =>
      if d > 0 then out := out.insert n
      else if n == "__builtin_constant_p" then arm := true
    | .punct .lparen =>
      if d > 0 then d := d + 1
      else if arm then
        d := 1
        arm := false
    | .punct .rparen => if d > 0 then d := d - 1
    | _ => if d == 0 then arm := false
  return out

/-- The first identifier of `ts` spelt inside a generic selection or a
`__builtin_constant_p` of the unit (`genNames`, issue #837). -/
def genBad (gen : Std.HashSet String) (ts : List Token) : Option SrcPos :=
  (ts.find? fun t => match t.kind with | .ident n => gen.contains n | _ => false).map (·.pos)

/-- The first token of a structure or union object's initialiser that
may convert to `_Bool`: a `_Bool` or `typeof` keyword, or a typedef name
of `bt` (`boolTypedefs`), anywhere, the operands of `sizeof` included
(refusing more). A member is not of type `_Bool` (`Slice.memberOk`), so
an initialiser converts to `_Bool` only by a cast, which names the type
one of these ways. -/
def compKwBad (bt : Std.HashSet String) (ts : List Token) : Option SrcPos :=
  (ts.find? fun t => match t.kind with
    | .kw .bool | .kw .typeof | .kw .typeofUnqual => true
    | .ident n => bt.contains n
    | _ => false).map (·.pos)

/-- The index after the `]` closing the designator `[` before index `i`
of `toks`, at bracket depth `d` (1 just after the `[`). -/
def skipBracket (toks : Array Token) (i d : Nat) : Nat :=
  if h : i < toks.size then
    let k := toks[i].kind
    if k == .punct .rbracket then (if d ≤ 1 then i + 1 else skipBracket toks (i + 1) (d - 1))
    else if k == .punct .lbracket then skipBracket toks (i + 1) (d + 1)
    else if k == .eof then i
    else skipBracket toks (i + 1) d
  else i
termination_by toks.size - i

/-- The elements of the brace-enclosed initialiser list whose `{` is
before index `i` of `toks` (`lvl` lists open, `st` at the start of an
element), onto `acc`: each element that is an expression, as the range
`[a, b)` of its tokens, its designators (`.m`, `[k]`, `[k ... l]` and
the `=`) left out, nested lists entered. `none` if the tokens do not
have that shape (the scan then refuses). One pass over the list. -/
def leafRanges (toks : Array Token) (i lvl : Nat) (st : Bool) (acc : Array (Nat × Nat)) :
    Option (Array (Nat × Nat)) :=
  if lvl == 0 then some acc else
  if h : i < toks.size then
    let k := toks[i].kind
    if st then
      if k == .punct .lbrace then leafRanges toks (i + 1) (lvl + 1) true acc
      else if k == .punct .rbrace then leafRanges toks (i + 1) (lvl - 1) false acc
      else if k == .punct .dot then leafRanges toks (i + 2) lvl true acc
      else if k == .punct .lbracket then
        let j := skipBracket toks (i + 1) 1
        if j ≤ i then none else leafRanges toks j lvl true acc
      else if k == .punct .assign then leafRanges toks (i + 1) lvl true acc
      else if k == .eof then none
      else
        let j := initEnd toks i 0 0
        if j ≤ i then none else leafRanges toks j lvl false (acc.push (i, j))
    else if k == .punct .comma then leafRanges toks (i + 1) lvl true acc
    else if k == .punct .rbrace then leafRanges toks (i + 1) (lvl - 1) false acc
    else none
  else none
termination_by toks.size - i

/-- The type of an integer member: an integer or enumerated type
(`_Bool` included), atomic or not. -/
def intLeafTy : CType → Bool
  | .int _ | .enum _ => true
  | .atomic b _ _ => intLeafTy b
  | _ => false

/-- The scalars of integer type of the typed initialiser, in order. The
fold keeps only their values (a constant, `intConst`), so the operations
that produced them are in the source tokens only. -/
def intLeaves : StaticInit → List Ast.Expr
  | .scalar e => match e with
    -- An element the frontend made from a string literal's code units
    -- (`.a = "ab", .a[2] = 'x'` keeps `"ab"`'s as constants at no source
    -- position): no operation produced it.
    | .mk (.intConst _) _ _ loc => if loc.line == 0 then [] else
        match e with | .mk _ (.mk t _ _) _ _ => if intLeafTy t then [e] else []
    | .mk _ (.mk t _ _) _ _ => if intLeafTy t then [e] else []
  | .array es | .struct es => (es.attach.toList.map fun ⟨x, _⟩ => intLeaves x).flatten
  | .union _ v => intLeaves v
  | _ => []

/-- The first token of the initialiser of a structure or union object (or
an array of them) at index `j` of `toks` (its `{`), ending at index `e`,
that fails its check: `compKwBad` over all of it; then, for each scalar
member of integer type of the typed initialiser `si` (`intLeaves`), the
element of the list holding the position the frontend gives it (`idx`)
checked as an integer object's initialiser is (`boolInitBad` for a
`_Bool`, `genBad` and `intInitBad` otherwise); the member's own position
if no element holds it. A string literal's code units that the frontend
keeps as constants at no source position are not members here. Pointer members are not checked here, as a pointer
object's initialiser is not (issue #807). -/
def compInitBad (bt : Std.HashSet String) (c : IntNames) (gen : Std.HashSet String)
    (idx : Std.HashMap SrcPos Nat)
    (toks : Array Token) (j e : Nat) (si : StaticInit) : Option SrcPos :=
  match compKwBad bt (toks.extract j e).toList with
  | some q => some q
  | none =>
    let leaves := intLeaves si
    if leaves.isEmpty then none else
    let first := match toks[j]? with | some t => t.pos | none => default
    if (toks[j]?.map (·.kind)) != some (.punct .lbrace) then some first else
    match leafRanges toks (j + 1) 1 true #[] with
    | none => some first
    | some rs =>
      let owner : Std.HashMap Nat (Nat × Nat) := rs.foldl (init := {}) fun m (a, b) =>
        (List.range' a (b - a)).foldl (fun m k => m.insert k (a, b)) m
      -- Each element is scanned once, however many members share it (a
      -- GNU range designator, `[0 ... 9] = E`), with its first member's
      -- type.
      let rec go (seen : Std.HashSet Nat) : List Ast.Expr → Option SrcPos
        | [] => none
        | .mk _ q _ loc :: rest =>
          match idx[loc]?.bind (owner[·]?) with
          | none => some loc
          | some (a, b) =>
            if seen.contains a then go seen rest else
            let ts := (toks.extract a b).toList
            match (if qHasBool q then boolInitBad ts else genBad gen ts <|> intInitBad c ts) with
            | some r => some r
            | none => go (seen.insert a) rest
      go {} leaves

/-- The initialiser is the zero initialisation of an object declared
without one (C17 6.7.9p10; the frontend gives a block-scope `static int
x;` such an initialiser). -/
def zeroInit : Option GlobalInit → Bool
  | some i => (i.typed matches .zero)
  | none => true

/-- For each object of `p` with static storage holding integers, or
structures or unions (`compInitBad`: the fold of a member's initialiser
is the same `staticScalar`), and with an initialiser, whose initialiser (in `toks`, found from the object's
declarator position) fails its allowlist: the first failing token's
position (the object's own if a non-zero initialiser is not found, as
for a compound literal's object). The tokens are indexed by position
once, and each declarator and initialiser is scanned once, so the check
is linear in the size of the unit. -/
def boolInitPtrs (toks : Array Token) (p : Program) : List SrcPos :=
  let idx : Std.HashMap SrcPos Nat :=
    (toks.foldl (init := (({} : Std.HashMap SrcPos Nat), 0)) fun (m, i) t =>
      (m.insertIfNew t.pos i, i + 1)).1
  let td := typedefScan toks
  let bt := td.bool
  let gen := genNames toks
  let c := intNames p td gen
  p.globals.toList.filterMap fun g =>
    if g.init.isSome && (cHasInt g.type.ty || cHasComp g.type.ty) then
      match idx[g.loc]? with
      | none => some g.loc
      | some i =>
        -- A string literal's object holds its characters.
        if (toks[i]?.map (·.kind matches .str _)) == some true then none else
        match afterEq toks (i + 1) 0 with
        | none => if zeroInit g.init then none else some g.loc
        | some j =>
          let it := (toks.extract j (initEnd toks j 0 0)).toList
          if cHasComp g.type.ty then
            compInitBad bt c gen idx toks j (initEnd toks j 0 0) ((g.init.map (·.typed)).getD .zero)
          else if qHasBool g.type then boolInitBad it else genBad gen it <|> intInitBad c it
    else none

/-- `boolInitPtrs` of the tokens of the preprocessed `text` of `file` (as
the frontend lexes it), elaborated as `p`. -/
def boolInitPtrsIn (d : Dialect) (file text : String) (p : Program) : List SrcPos :=
  -- With the pragmas the parser lifts out taken out first (as
  -- `Driver.PlacementAttr` does), so that the adjacency rules see the
  -- tokens the parser does (Codex round 4 on PR #795: `*_Pragma("x"))`).
  boolInitPtrs (Syntax.liftPragmas (Syntax.lex d file text).1).1 p

end Driver.BoolInit
