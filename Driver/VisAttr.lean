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
the unit's tokens (as the frontend lexes the preprocessed unit) in one
pass, without attributing an attribute to a declarator: that would mean
repeating the parser's and the elaborator's rules for declarators,
scopes and assembler names. A visibility attribute is an entry
`visibility` (or `__visibility__`) of the attribute list of a GNU
`__attribute__((...))` (`__attribute`), or an entry `gnu::visibility`
(or `__gnu__::`) of a C23 `[[...]]` (another namespace's, or none, is
not GCC's, and GCC and the frontend ignore it); an identifier inside an
entry's argument, or outside every attribute, is none. Its value is its
argument: adjacent string literals, concatenated, in any number of
enclosing parentheses (as the frontend's `strOfExpr?` reads it). The
check (`visAttrsIn`) refuses:

* an attribute where GCC takes it as a type's, which it ignores, and the
  frontend gives it to the declared entity: a GNU attribute inside a
  parenthesis or bracket of the code (a parenthesised declarator,
  `int (__attribute__((visibility("hidden"))) x);`, a parameter list, a
  cast) or after a `*`, and a C23 attribute anywhere but at the start
  of a declaration (`int [[gnu::visibility("hidden")]] x;` is in the
  type position);
* an attribute with no argument, or an argument that is not one string;
* a value other than `default` or `hidden` (the visibilities the slice
  admits, decision 4 of #245), wherever it is written, on a declaration
  the intake does not look at too;
* a second value: **a unit gives at most one visibility explicitly**,
  which may be written any number of times. Then no symbol has two, so
  the frontend's last and GCC's first agree, whatever the declarators,
  redeclarations and assembler names.

The first and the last are restrictions, not semantic rules
(docs/COMPLETENESS.md, *Current behaviour*; ruling 9 of PR #469): `int a
__attribute__((visibility("hidden"))), b
__attribute__((visibility("default")));` is refused, though GCC
compiles it, and so is `int x [[gnu::visibility("hidden")]];`. Every
unit of Lean's generated C passes: its only visibility attribute is
`LEAN_EXPORT`'s, `__attribute__((visibility("default")))` before the
declaration, and `-fvisibility=hidden` is a flag, not an attribute.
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

/-- The value of an attribute argument, the tokens strictly between
`lo` and `hi`: adjacent string literals, concatenated (C17 5.1.1.2p1,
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

/-- A token after which a C23 attribute specifier starts a declaration
(or a statement): its attributes appertain to what the declaration
declares, as GCC's and the frontend's do. -/
def declStart : Option TokKind → Bool
  | none | some (.punct .semi) | some (.punct .lbrace) | some (.punct .rbrace) => true
  | _ => false

/-- The visibility attributes of the unit, each with whether its
position is one the check admits (`false`: refused). Admitted: a GNU
`__attribute__` outside every parenthesis and bracket of the code (so
not in a parenthesised declarator, `int (__attribute__((...)) x);`, a
parameter list or a cast, where GCC takes it as a type's attribute and
ignores it, while the frontend gives it to the entity) and not after a
`*` (a pointer type's attribute; qualifiers and other attribute
specifiers between are looked through); a C23 `[[gnu::...]]` at the
start of a declaration (`[[gnu::visibility("hidden")]] int x;`), not in
the type position (`int [[gnu::...]] x;`, which GCC ignores) or after
a declarator. `[[` opens an attribute only under C23 (`c23`), as the
frontend's parser reads it. -/
def visAttrsOf (c23 : Bool) (toks : Array Token) : Array (SrcPos × Option String × Bool) := Id.run do
  let mut out := #[]
  let mut depth := 0
  -- The last token that is no qualifier and no attribute specifier.
  let mut last : Option TokKind := none
  -- The last token that is no attribute specifier (for C23 positions).
  let mut prev : Option TokKind := none
  let mut i := 0
  while i < toks.size do
    let k := toks[i]!.kind
    match k with
    | .kw .attribute =>
      if kindAt toks (i + 1) == some (.punct .lparen) then
        let ok := depth == 0 && last != some (.punct .star)
        out := out ++ (gnuAttrs toks (i + 1)).map fun (p, v) => (p, v, ok)
        i := closeOf toks (i + 1) + 1
      else
        i := i + 1
    | .punct .lbracket =>
      if c23 && kindAt toks (i + 1) == some (.punct .lbracket) then
        let ok := depth == 0 && declStart prev
        out := out ++ (c23Attrs toks i).map fun (p, v) => (p, v, ok)
        i := closeOf toks i + 1
      else
        depth := depth + 1; last := some k; prev := some k; i := i + 1
    | _ =>
      if k == .punct .lparen then depth := depth + 1
      else if (k == .punct .rparen || k == .punct .rbracket) && depth > 0 then depth := depth - 1
      if !qualifier k then last := some k
      prev := some k
      i := i + 1
  return out

/-- The positions of the visibility attributes refused (the module
doc): one in a position the check does not admit, a malformed one, one
of another value than `default` or `hidden`, and one of another value
than the unit's first. -/
def visAttrs (c23 : Bool) (toks : Array Token) : List SrcPos := Id.run do
  let mut bad : Array SrcPos := #[]
  let mut first : Option String := none
  for (p, v?, ok) in visAttrsOf c23 toks do
    if !ok then bad := bad.push p else
    match v? with
    | none => bad := bad.push p
    | some v =>
      if v != "default" && v != "hidden" then bad := bad.push p
      else match first with
        | none => first := some v
        | some w => if v != w then bad := bad.push p
  return bad.toList

/-- `visAttrs` of the tokens of the preprocessed `text` of `file` (as the
frontend lexes it). -/
def visAttrsIn (d : Dialect) (file text : String) : List SrcPos :=
  visAttrs (d.std == .c23) (Syntax.lex d file text).1

end Driver.VisAttr
