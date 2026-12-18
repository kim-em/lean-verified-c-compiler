/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Frontend

/-!
# Visibility attributes the elaborated unit does not show (issue #245)

The pinned lean-c-frontend keeps one visibility per symbol
(`SymbolAttrs.visibility`), the last one written: a later attribute in
one attribute list, on a later declarator or on a later redeclaration
replaces an earlier one (`Elab.mergeSymbolAttrs`). GCC keeps the first
visibility of a symbol: it refuses two different ones in one declaration
("redeclared with different visibility") and keeps the old one on a
redeclaration ("old visibility preserved"). So the elaborated unit can
name another visibility than the one GCC gives a symbol, and a
`protected` or `internal` visibility the intake refuses
(`Slice.checkAttrs`) can be replaced by `hidden` before the intake sees
it, or sit on a declaration the intake does not look at.

Until the frontend keeps the visibilities it merges, the driver checks
the unit's tokens in a forward scan (with local rescans to match
brackets): the tokens the parser reads (the
preprocessed unit as the frontend lexes it, with the pragmas the parser
lifts out of the grammar taken out, `Syntax.liftPragmas`), without
attributing an attribute to a declarator: that would mean repeating the
parser's and the elaborator's rules for declarators, scopes and
assembler names. A visibility attribute is an entry `visibility` (or
`__visibility__`) of the attribute list of a GNU `__attribute__((...))`
(`__attribute`), or an entry `gnu::visibility` (or `__gnu__::`) of a C23
`[[...]]` (another namespace's, or none, is not GCC's, and GCC and the
frontend ignore it); an identifier inside an entry's argument, or
outside every attribute, is none. Its value is its argument: adjacent
string literals, concatenated, in any number of enclosing parentheses
(as the frontend's `strOfExpr?` reads it). The check (`visAttrsIn`) is
an allowlist; it refuses:

* an attribute outside the positions it admits (`visAttrsOf`): it
  admits a GNU attribute at file scope, outside every parenthesis and
  bracket of the code, not after a `*`, not on a tag and not in a
  `typedef`, and a C23 attribute at file scope at the start of a
  declaration. So it refuses every position where GCC takes the
  attribute as a type's and ignores it, while the frontend could give
  it to the entity (`int (__attribute__((visibility("hidden"))) x);`,
  `int [[gnu::visibility("hidden")]] x;`), and some where GCC honours
  it (`int x [[gnu::visibility("hidden")]];`, a block-scope
  declaration, one after a tag's name before a pointer declarator,
  `struct S __attribute__((visibility("hidden"))) *p;`); also one nested in another attribute, a GNU and a C23
  specifier side by side, and a specifier with a pragma the parser
  keeps;
* an attribute with no argument, or an argument that is not one string;
* a value other than `default` or `hidden` (the visibilities the slice
  admits, decision 4 of #245), wherever it is written, on a declaration
  the intake does not look at too;
* an explicit `hidden` in a unit with an assembler label (`asmLabels`,
  anywhere in the unit): GCC 11 gives the undefined symbol of an
  asm-named declaration that is used (`EXT int x __asm__("y");`, `EXT`
  the storage-class keyword for external linkage, which may not be
  spelt in Lean source) the default visibility, hidden attribute or
  not, while the backend hides it (an asm-named definition, `int x
  __asm__("y");` included, which is a tentative definition, GCC hides);
  refused as a whole, definitions included, since the label and the attribute may be on different
  declarations of one symbol;
* a second value: **a unit gives at most one visibility explicitly**,
  which may be written any number of times. Then no symbol has two, so
  the frontend's last and GCC's first agree on which value a symbol
  has, whatever the declarators and redeclarations (what GCC then emits
  for an asm-named declaration is the rule above).

The first, the assembler-label rule and the last are restrictions, not semantic rules
(docs/COMPLETENESS.md, *Current behaviour*, with GCC's meaning of each
refused shape; rulings 9 and 10 of PR #469): `int a
__attribute__((visibility("hidden"))), b
__attribute__((visibility("default")));` is refused, though GCC
compiles it, and so is `int x [[gnu::visibility("hidden")]];`. Every
unit of Lean's generated C passes: its only visibility attribute is
`LEAN_EXPORT`'s, `__attribute__((visibility("default")))` before the
declaration, and `-fvisibility=hidden` is a flag, not an attribute.
The C23 rules wait for C23: lean-cc refuses `-std=c2x` (#473), and `[[`
opens an attribute only under a C23 dialect.
-/

namespace Driver.VisAttr

open LeanCFrontend LeanCFrontend.Syntax

/-- The text of a string literal's elements. -/
def strText (l : StrLit) : String :=
  String.ofList (l.elems.toList.map fun
    | .unit v => Char.ofNat v
    | .codePoint v => Char.ofNat v)

/-- The kind of token `i`. -/
def kindAt (toks : Array Token) (i : Nat) : Option TokKind := toks[i]?.map Token.kind

def opens : TokKind → Bool
  | .punct .lparen | .punct .lbracket | .punct .lbrace => true
  | _ => false

def closes : TokKind → Bool
  | .punct .rparen | .punct .rbracket | .punct .rbrace => true
  | _ => false

/-- The index of the token that closes the bracket opened at `i`
(any of `(`, `[`, `{`, counted together), or the end. -/
def closeOf (toks : Array Token) (i : Nat) : Nat := Id.run do
  let mut d := 0
  let mut j := i
  while j < toks.size do
    let k := toks[j]!.kind
    if opens k then d := d + 1
    else if closes k then
      d := d - 1
      if d == 0 then return j
    j := j + 1
  return toks.size

/-- The value of an attribute argument, the tokens from `lo` inclusive
to `hi` exclusive: adjacent string literals, concatenated (C17 5.1.1.2p1,
phase 6), within any number of enclosing pairs of parentheses, as the
frontend's `strOfExpr?` reads it. `none` for anything else (a call of a
string, `("hid")("den")`, too). -/
def argValue (toks : Array Token) (lo hi : Nat) : Option String := Id.run do
  let mut lo := lo
  let mut hi := hi
  -- Strip enclosing parentheses that match each other.
  while lo + 1 < hi && kindAt toks lo == some (.punct .lparen) && closeOf toks lo + 1 == hi do
    lo := lo + 1; hi := hi - 1
  if lo ≥ hi then return none
  let mut acc := ""
  for j in [lo:hi] do
    match kindAt toks j with
    | some (.str l) => acc := acc ++ strText l
    | _ => return none
  return some acc

/-- The entries of an attribute list, the tokens from `lo` to `hi`
(exclusive) split at the commas outside brackets: each entry's first
index and end. -/
def entries (toks : Array Token) (lo hi : Nat) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  let mut start := lo
  let mut j := lo
  while j < hi do
    let k := toks[j]!.kind
    if opens k then j := closeOf toks j + 1
    else if k == .punct .comma then
      out := out.push (start, j); start := j + 1; j := j + 1
    else j := j + 1
  if start < hi then out := out.push (start, hi)
  return out

/-- The visibility attribute of an entry from `lo` to `hi` (exclusive)
whose name starts at `n`: `none` if it is another attribute, else its
position and value (`none` if it has no argument, `visibility` alone,
or one `argValue` does not read). -/
def visEntry (toks : Array Token) (n hi : Nat) : Option (SrcPos × Option String) :=
  match kindAt toks n with
  | some (.ident a) =>
    if a != "visibility" && a != "__visibility__" then none else
    some (toks[n]!.pos,
      if kindAt toks (n + 1) == some (.punct .lparen) && closeOf toks (n + 1) + 1 == hi then
        argValue toks (n + 2) (hi - 1)
      else none)
  | _ => none

/-- The visibility attributes of a GNU attribute specifier whose
parentheses open at `i` (`__attribute__` is at `i - 1`): the entries of
its list (inside the second pair of parentheses, as GCC writes it, or
the first), by name, never an identifier inside an entry's argument
(`aligned(sizeof(visibility(0)))` has none). -/
def gnuAttrs (toks : Array Token) (i : Nat) : Array (SrcPos × Option String) :=
  let c := closeOf toks i
  let (lo, hi) :=
    if kindAt toks (i + 1) == some (.punct .lparen) && closeOf toks (i + 1) + 1 == c then (i + 2, c - 1)
    else (i + 1, c)
  (entries toks lo hi).filterMap fun (a, b) => visEntry toks a b

/-- The visibility attributes of a C23 attribute specifier `[[`...`]]`
opening at `i`: the entries `gnu::visibility` (or `__gnu__::`, and
`__visibility__`); another namespace's, or no namespace, is not GCC's
visibility, which GCC and the frontend ignore. -/
def c23Attrs (toks : Array Token) (i : Nat) : Array (SrcPos × Option String) :=
  let c := closeOf toks i
  (entries toks (i + 2) (c - 1)).filterMap fun (a, b) =>
    match kindAt toks a, kindAt toks (a + 1) with
    | some (.ident ns), some (.punct .coloncolon) =>
      if ns == "gnu" || ns == "__gnu__" then visEntry toks (a + 2) b else none
    | _, _ => none

/-- A qualifier, which the position check looks through. -/
def qualifier : TokKind → Bool
  | .kw .const | .kw .volatile | .kw .restrict | .kw .atomic => true
  | _ => false

/-- A tag keyword. -/
def tagKw : Option TokKind → Bool
  | some (.kw .struct) | some (.kw .union) | some (.kw .enum) => true
  | _ => false

/-- An identifier. -/
def isIdent : Option TokKind → Bool
  | some (.ident _) => true
  | _ => false

/-- The outermost brace of the unit's file scope: a tag's member list, an
initialiser's braces, or a function body. -/
inductive Brace | tag | init | body
  deriving BEq, Inhabited

/-- The visibility attributes of the attribute specifiers among the
tokens from `lo` to `hi` (exclusive), at any depth: those nested in
another attribute's argument (`aligned(sizeof(int
__attribute__((visibility("hidden")))))`), all refused. -/
def nestedVis (c23 : Bool) (toks : Array Token) (lo hi : Nat) : Array (SrcPos × Option String) := Id.run do
  let mut out := #[]
  for j in [lo:hi] do
    match kindAt toks j with
    | some (.kw .attribute) =>
      if kindAt toks (j + 1) == some (.punct .lparen) then out := out ++ gnuAttrs toks (j + 1)
    | some (.punct .lbracket) =>
      if c23 && kindAt toks (j + 1) == some (.punct .lbracket) then out := out ++ c23Attrs toks j
    | _ => pure ()
  return out

/-- The visibility attributes of the unit (the tokens the parser reads,
pragmas lifted), each with whether the check admits it (`false`:
refused). An allowlist: admitted only

* a GNU `__attribute__` at file scope (outside every brace), outside
  every parenthesis and bracket of the code (not in a parenthesised
  declarator, a parameter list, a cast, a `sizeof` or `typeof`), not
  after a `*` (qualifiers and other attribute specifiers between are
  looked through), not after a tag keyword, a tag's name or a tag's
  closing brace, and not in a `typedef` declaration;
* a C23 `[[gnu::visibility(...)]]` at file scope at the start of a
  declaration (the unit's start, or after a `;` or a function body;
  `__extension__`, a positional pragma and other C23 attribute
  specifiers between are looked through), not in a `typedef`
  declaration.

Refused besides: an attribute nested in another attribute's argument
(`nestedVis`), and a GNU specifier and a C23 one adjacent, in either
order. `[[` opens an attribute only under C23 (`c23`), as the parser
reads it. -/
def visAttrsOf (c23 : Bool) (toks : Array Token) : Array (SrcPos × Option String × Bool) := Id.run do
  let mut out : Array (SrcPos × Option String × Bool) := #[]
  let mut depth := 0
  -- The last token that is no qualifier, no attribute specifier, no
  -- `__extension__` and no pragma, and the one before it.
  let mut last : Option TokKind := none
  let mut last2 : Option TokKind := none
  -- `last` is a tag's closing brace.
  let mut afterTag := false
  -- At the start of a declaration (for C23 attributes).
  let mut atStart := true
  -- The open braces; the outermost's kind.
  let mut braces := 0
  let mut outer : Brace := .body
  -- The current file-scope declaration's attributes (indices in `out`),
  -- and whether it is a `typedef`.
  let mut decl : Array Nat := #[]
  let mut typedefDecl := false
  -- The token before is an attribute specifier: whether GNU, and its
  -- entries (indices in `out`).
  let mut adj : Option (Bool × Array Nat) := none
  let mut i := 0
  while i < toks.size do
    let k := toks[i]!.kind
    let gnu := k == .kw .attribute && kindAt toks (i + 1) == some (.punct .lparen)
    let std := c23 && k == .punct .lbracket && kindAt toks (i + 1) == some (.punct .lbracket)
    if gnu || std then
      let c := if gnu then closeOf toks (i + 1) else closeOf toks i
      let here := if gnu then gnuAttrs toks (i + 1) else c23Attrs toks i
      let ok := braces == 0 && depth == 0 && !typedefDecl &&
        if gnu then
          last != some (.punct .star) && !tagKw last && !(isIdent last && tagKw last2) && !afterTag
        else atStart
      let start := out.size
      out := out ++ here.map fun (p, v) => (p, v, ok)
      let mine := (List.range here.size).toArray.map (start + ·)
      -- A pragma the parser does not lift, inside the specifier: refused.
      if (List.range (c - i)).any (fun d => match kindAt toks (i + d) with | some (.pragma _) => true | _ => false) then
        out := out.push (toks[i]!.pos, none, false)
      -- Nested attributes: refused.
      out := out ++ (nestedVis c23 toks (i + 1) c).map fun (p, v) => (p, v, false)
      -- A GNU specifier next to a C23 one: both refused.
      if let some (g, prevIdx) := adj then
        if g != gnu then
          for j in prevIdx ++ mine do
            out := out.modify j fun (p, v, _) => (p, v, false)
      adj := some (gnu, mine)
      if braces == 0 then decl := decl ++ mine
      if gnu then atStart := false
      i := c + 1
    else
      adj := none
      match k with
      | .pragma _ | .kw .extension => pure ()
      | _ =>
        if k == .kw .typedef && braces == 0 then
          typedefDecl := true
          for j in decl do
            out := out.modify j fun (p, v, _) => (p, v, false)
        if k == .punct .lparen || k == .punct .lbracket then depth := depth + 1
        else if (k == .punct .rparen || k == .punct .rbracket) && depth > 0 then depth := depth - 1
        let mut closedTag := false
        if k == .punct .lbrace then
          if braces == 0 then
            outer := if tagKw last || (isIdent last && tagKw last2) then .tag
              else if last == some (.punct .assign) then .init else .body
          braces := braces + 1
        else if k == .punct .rbrace && braces > 0 then
          braces := braces - 1
          if braces == 0 then closedTag := outer == .tag
        -- Where the next C23 attribute would be.
        atStart :=
          (k == .punct .semi && depth == 0) ||
          (k == .punct .rbrace && braces == 0 && outer == .body)
        if braces == 0 && depth == 0 && atStart then
          decl := #[]; typedefDecl := false
        if !qualifier k then
          last2 := last; last := some k; afterTag := closedTag
      i := i + 1
  return out

/-- The assembler labels of the unit: an `__asm__` (`asm`, `__asm`) right
after a declarator (after an identifier, a `)` or a `]`, attribute
specifiers looked through), as `int x __asm__("y");`. Conservatively, an
`asm` statement after a `)` (`if (c) __asm__("nop");`) counts too. -/
def asmLabels (c23 : Bool) (toks : Array Token) : Array SrcPos := Id.run do
  let mut out := #[]
  let mut last : Option TokKind := none
  let mut i := 0
  while i < toks.size do
    let k := toks[i]!.kind
    if k == .kw .attribute && kindAt toks (i + 1) == some (.punct .lparen) then
      i := closeOf toks (i + 1) + 1
    else if c23 && k == .punct .lbracket && kindAt toks (i + 1) == some (.punct .lbracket) then
      i := closeOf toks i + 1
    else
      if k == .kw .asm then
        match last with
        | some (.ident _) | some (.punct .rparen) | some (.punct .rbracket) => out := out.push toks[i]!.pos
        | _ => pure ()
      match k with
      | .pragma _ => pure ()
      | _ => last := some k
      i := i + 1
  return out

/-- The positions of the visibility attributes refused (the module
doc): one in a position the check does not admit, a malformed one, one
of another value than `default` or `hidden`, and one of another value
than the unit's first. -/
def visAttrs (c23 : Bool) (toks : Array Token) : List SrcPos := Id.run do
  let mut bad : Array SrcPos := #[]
  let mut first : Option String := none
  let mut hidden : Option SrcPos := none
  for (p, v?, ok) in visAttrsOf c23 toks do
    if !ok then bad := bad.push p else
    match v? with
    | none => bad := bad.push p
    | some v =>
      if v != "default" && v != "hidden" then bad := bad.push p
      else
        if v == "hidden" && hidden.isNone then hidden := some p
        match first with
        | none => first := some v
        | some w => if v != w then bad := bad.push p
  -- An explicit hidden visibility in a unit with an assembler label:
  -- GCC 11 emits an asm-named undefined symbol default although its
  -- declaration is hidden, while the backend hides it (round 6 of PR
  -- #469); refused, at the hidden attribute.
  if let some p := hidden then
    if !(asmLabels c23 toks).isEmpty then bad := bad.push p
  return bad.toList

/-- `visAttrs` of the tokens of the preprocessed `text` of `file` (as the
frontend lexes it). -/
def visAttrsIn (d : Dialect) (file text : String) : List SrcPos :=
  visAttrs (d.std == .c23) (Syntax.liftPragmas (Syntax.lex d file text).1).1

end Driver.VisAttr
