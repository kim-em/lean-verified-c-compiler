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
scopes and assembler names. A visibility attribute is the identifier
`visibility` (or `__visibility__`) followed by a parenthesised argument,
inside the parentheses of a GNU `__attribute__` (`__attribute`) or the
brackets of a C23 `[[...]]` attribute. Its value is the concatenation of
the argument's string literals, which may be parenthesised (as the
frontend's `strArg` reads it). The check (`visAttrsIn`) refuses:

* an attribute whose argument is not string literals and parentheses;
* a value other than `default` or `hidden` (the visibilities the slice
  admits, decision 4 of #245), wherever it is written, on a declaration
  the intake does not look at too;
* a second value: **a unit gives at most one visibility explicitly**,
  which may be written any number of times. Then no symbol has two, so
  the frontend's last and GCC's first agree, whatever the declarators,
  redeclarations and assembler names.

The last is a restriction, not a semantic rule (docs/C-SEMANTICS.md,
*Restrictions of the supported domain*): `int a
__attribute__((visibility("hidden"))), b
__attribute__((visibility("default")));` is refused, though GCC
compiles it. Every unit of Lean's generated C passes: its only
visibility attribute is `LEAN_EXPORT`'s, `visibility("default")`, and
`-fvisibility=hidden` is a flag, not an attribute. An identifier
`visibility` outside an attribute (a function of that name, say) is no
attribute.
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
`lo` and `hi`: its string literals concatenated, if it has only string
literals and parentheses, and at least one string. -/
def argValue (toks : Array Token) (lo hi : Nat) : Option String := Id.run do
  let mut acc := ""
  let mut any := false
  for j in [lo:hi] do
    match kindAt toks j with
    | some (.str l) => acc := acc ++ strText l; any := true
    | some (.punct .lparen) | some (.punct .rparen) => pure ()
    | _ => return none
  return if any then some acc else none

/-- The visibility attributes in the tokens from `lo` to `hi` (exclusive),
the inside of one attribute specifier: each one's position and value
(`none` if its argument is not one `argValue` reads). -/
def attrsIn (toks : Array Token) (lo hi : Nat) : Array (SrcPos × Option String) := Id.run do
  let mut out := #[]
  let mut j := lo
  while j < hi do
    match kindAt toks j with
    | some (.ident n) =>
      if (n == "visibility" || n == "__visibility__") && kindAt toks (j + 1) == some (.punct .lparen) then
        let c := closeOf toks (j + 1)
        out := out.push (toks[j]!.pos, argValue toks (j + 2) c)
        j := c + 1
      else j := j + 1
    | _ => j := j + 1
  return out

/-- Every visibility attribute of the tokens: those inside the
parentheses after `__attribute__`, and inside `[[`...`]]`. -/
def visAttrsOf (toks : Array Token) : Array (SrcPos × Option String) := Id.run do
  let mut out := #[]
  let mut i := 0
  while i < toks.size do
    match kindAt toks i with
    | some (.kw .attribute) =>
      if kindAt toks (i + 1) == some (.punct .lparen) then
        let c := closeOf toks (i + 1)
        out := out ++ attrsIn toks (i + 2) c
        i := c + 1
      else i := i + 1
    | some (.punct .lbracket) =>
      if kindAt toks (i + 1) == some (.punct .lbracket) then
        let c := closeOf toks i
        out := out ++ attrsIn toks (i + 2) c
        i := c + 1
      else i := i + 1
    | _ => i := i + 1
  return out

/-- The positions of the visibility attributes refused (the module
doc): a malformed one, one of another value than `default` or `hidden`,
and one of another value than the unit's first. -/
def visAttrs (toks : Array Token) : List SrcPos := Id.run do
  let mut bad : Array SrcPos := #[]
  let mut first : Option String := none
  for (p, v?) in visAttrsOf toks do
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
  visAttrs (Syntax.lex d file text).1

end Driver.VisAttr
