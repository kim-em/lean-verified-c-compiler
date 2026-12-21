/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Frontend
import Driver.BoolInit

/-!
# Known frontend miscompiles, refused until the pin that fixes them

The pinned lean-c-frontend elaborates some defined C17 programs to an
`Ast.Program` that behaves differently from the source (ledger 173, block
F; docs/TRUST.md, *Known frontend defects*). The compiler's theorems are
about the elaborated program, so they still hold; what fails is applying
them to the source text. Until the frontend pin that fixes each defect,
the driver refuses the source patterns behind it, with a scan of the
tokens of the preprocessed unit (system headers included), on the model
of `Driver.BoolInit`'s scope-hazard scan (`BoolInit.hazardStep`). It runs
on a unit the frontend elaborated, after `BoolInit`'s check, and before
the slice check.

* `driver.alignof-expr` (`alignofExprAt`; issue #899,
  lean-c-frontend#356): GNU `__alignof__` or `__alignof` applied to an
  expression. The pinned frontend folds it to the alignment of the
  expression's type where GCC gives the designated object's (`long a
  __attribute__((aligned(4)));` then `__alignof__(a)` is 8, GCC 4; also
  through `*&a`). A GNU extension, but the default dialect is GNU17. The
  operand is a type name only if it starts with a type keyword or a
  file-scope typedef name the unit declares as nothing else
  (`typeNamesOf`). Every form of an expression operand is refused here,
  a function designator's and an assignment's result's included.

The refusal is of defined programs, and is lifted when its fix is pinned:
docs/TRUST.md, *Known frontend defects*, names the fix and the earlier
miscompiles the current pin fixes, which need no refusal.
-/

namespace Driver.FrontendDefect

open LeanCFrontend LeanCFrontend.Syntax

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

/-- The first GNU `__alignof__` of an expression (`driver.alignof-expr`)
in the tokens of the preprocessed `text` of `file` (as the frontend lexes
it, with the pragmas the parser lifts out taken out first, as
`BoolInit.boolInitPtrsIn` does), elaborated as `p`. -/
def alignofExprIn (d : Dialect) (file text : String) (p : Ast.Program) : Option SrcPos :=
  alignofExprAt (Syntax.liftPragmas (Syntax.lex d file text).1).1 (typeNamesOf p)

end Driver.FrontendDefect
