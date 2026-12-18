/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Frontend

/-!
# Visibility attributes the elaborated unit does not show (issue #245)

The pinned lean-c-frontend keeps one visibility per symbol
(`SymbolAttrs.visibility`), the last one written: a later attribute in
one attribute list, or on a later redeclaration, replaces an earlier one
(`Elab.mergeSymbolAttrs`). GCC keeps the first visibility of a symbol: it
refuses two different ones in one declaration ("redeclared with
different visibility") and keeps the old one on a redeclaration ("old
visibility preserved"). So the elaborated unit can name another
visibility than the one GCC gives the symbol, and a `protected` or
`internal` visibility the intake refuses (`Slice.checkAttrs`) can be
replaced by `hidden` before the intake sees it, or sit on a declaration
the intake does not look at.

Until the frontend keeps the visibilities it merges, the driver checks
the unit's tokens (as the frontend lexes the preprocessed unit) in one
pass. A visibility attribute is the identifier `visibility` (or
`__visibility__`) followed by a parenthesised list of string literals
(concatenated, as the frontend reads `strArg`); its value is refused
(`visAttrsIn`):

* unless it is `default` or `hidden` (the visibilities the slice admits,
  decision 4 of #245): wherever it is, on a declaration the intake does
  not look at too;
* if a declaration (the tokens between two `;`, `{` or `}`) has another
  visibility attribute of another value;
* if an identifier of the declaration names a file-scope object or
  function of the unit that another declaration gives another visibility.

The checks over-approximate: an identifier anywhere in a declaration (a
parameter's name too) counts as one it declares, and a call
`visibility("x")` counts as an attribute. A refusal is a restriction, not
a semantic rule (docs/C-SEMANTICS.md, *Restrictions of the supported
domain*). A unit that writes each symbol's visibility once, or the same
visibility each time, passes: so does every unit of Lean's generated C,
whose `LEAN_EXPORT` is `__attribute__((visibility("default")))`.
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

/-- The value of the visibility attribute at token `i`, and the index
after it: `visibility ( "s" ... )`. -/
def attrAt (toks : Array Token) (i : Nat) : Option (String × Nat) :=
  match kindAt toks i with
  | some (.ident n) =>
    if n != "visibility" && n != "__visibility__" then none else
    match kindAt toks (i + 1) with
    | some (.punct .lparen) =>
      let rec strs (j : Nat) (acc : String) (fuel : Nat) : Option (String × Nat) :=
        match fuel with
        | 0 => none
        | fuel + 1 =>
          match kindAt toks j with
          | some (.str l) => strs (j + 1) (acc ++ strText l) fuel
          | some (.punct .rparen) => if j == i + 2 then none else some (acc, j + 1)
          | _ => none
      strs (i + 2) "" (toks.size + 1)
    | _ => none
  | _ => none

/-- A token that ends a declaration, for the checks. -/
def ends : TokKind → Bool
  | .punct .semi | .punct .lbrace | .punct .rbrace => true
  | _ => false

/-- The positions of the visibility attributes refused, in the tokens of
a unit whose file-scope objects and functions are named `names`. -/
def visAttrs (toks : Array Token) (names : Std.HashSet String) : List SrcPos := Id.run do
  let mut bad : Array SrcPos := #[]
  -- Each file-scope name's visibility, from the first declaration that gives one.
  let mut seen : Std.HashMap String String := {}
  -- The current declaration's attributes and identifiers.
  let mut vals : Array (String × SrcPos) := #[]
  let mut ids : Array String := #[]
  let mut i := 0
  while i < toks.size do
    let t := toks[i]!
    if ends t.kind || t.kind matches .eof then
      if let some (v, p) := vals[0]? then
        if vals.any (·.1 != v) then bad := bad.push p
        for n in ids do
          match seen[n]? with
          | some w => if w != v then bad := bad.push p
          | none => seen := seen.insert n v
      vals := #[]; ids := #[]
      i := i + 1
    else match attrAt toks i with
      | some (v, j) =>
        if v != "default" && v != "hidden" then bad := bad.push t.pos
        vals := vals.push (v, t.pos)
        i := j
      | none =>
        if let .ident n := t.kind then
          if names.contains n then ids := ids.push n
        i := i + 1
  -- A declaration at the end of the tokens, with no `;`.
  if let some (v, p) := vals[0]? then
    if vals.any (·.1 != v) then bad := bad.push p
    for n in ids do
      match seen[n]? with
      | some w => if w != v then bad := bad.push p
      | none => pure ()
  return bad.toList

/-- `visAttrs` of the tokens of the preprocessed `text` of `file` (as the
frontend lexes it), elaborated as `p`. -/
def visAttrsIn (d : Dialect) (file text : String) (p : Ast.Program) : List SrcPos :=
  let names : Std.HashSet String :=
    (p.globals.foldl (fun s g => s.insert g.name) {}) |> p.functions.foldl (fun s f => s.insert f.name)
  visAttrs (Syntax.lex d file text).1 names

end Driver.VisAttr
