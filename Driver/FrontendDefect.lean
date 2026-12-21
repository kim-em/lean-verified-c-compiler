/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Frontend
import Driver.BoolInit
import Driver.AlignofComma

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
  lean-c-frontend#462): GNU `__alignof__` or `__alignof` of an
  expression that may convert a pointer. The pinned frontend
  (`a467f1b8`) folds the alignment of an indirection from the pointer
  types its operand passes through, and through a cast of a cast pointer
  offset it gives the outer cast's: with `long *p`,
  `__alignof__(*(char *)(long *)((char *)p + 8))` is 1, GCC 14's 8 (also
  with `- 8`, `&((char *)p)[8]`, as a subscript, and with a `short *`
  outer cast). A GNU extension, but the default dialect is GNU17. Probed
  against GCC 14, plain names, members, subscripts, `*&a`, single casts
  and implicit conversions give GCC's values; the refusal is broader than
  the defect, as the scan cannot see types. The operand (`operandEnd`)
  is refused if it has a `(` before a token that can begin a type name
  (`typeStart`: a cast, a compound literal, `sizeof` of a type), a
  parenthesised group followed inside it by a token that can begin an
  operand (`startsOperand`: a cast to a block-scope typedef name, which
  `typeNamesOf` does not take as a type), a `?`, an assignment operator
  (an implicit pointer conversion) or a call. A type name operand is
  admitted: one that starts with a type keyword or a file-scope typedef
  name the unit declares as nothing else (`typeNamesOf`). An operand with
  a comma is `driver.alignof-comma`'s (`Driver.AlignofComma`), and the
  function designators and assignments of #980's codes are caught by
  their hooks, which run first.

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

/-- The token can begin an operand after a parenthesised group (as the
operand of a cast): any but a closing bracket, a separator, a postfix
`.`, `->` or `[`, a binary-only or assignment operator, or the end. -/
def startsOperand : TokKind → Bool
  | .eof => false
  | .punct p => match p with
    | .rparen | .rbracket | .rbrace | .comma | .semi | .question | .colon | .dot | .arrow
    | .lbracket | .slash | .percent | .shl | .shr | .lt | .gt | .le | .ge | .eqeq | .ne
    | .caret | .pipe | .ampamp | .pipepipe | .ellipsis | .hash | .hashhash | .coloncolon
    | .assign | .mulAssign | .divAssign | .modAssign | .addAssign | .subAssign
    | .shlAssign | .shrAssign | .andAssign | .xorAssign | .orAssign => false
    | _ => true
  | _ => true

/-- An assignment operator. -/
def isAssign : TokKind → Bool
  | .punct p => match p with
    | .assign | .mulAssign | .divAssign | .modAssign | .addAssign | .subAssign
    | .shlAssign | .shrAssign | .andAssign | .xorAssign | .orAssign => true
    | _ => false
  | _ => false

/-- The index after the last token, from index `i` of `toks` at depth
`d`, of an operand: the first `,`, `;`, `)`, `]`, `}`, `?`, `:`,
assignment operator or end at depth 0 (`AlignofComma.endsOperand`),
which no unary expression contains outside brackets. -/
def operandEnd (toks : Array Token) (i d : Nat) : Nat :=
  if h : i < toks.size then
    let k := toks[i].kind
    if d == 0 && AlignofComma.endsOperand k then i
    else if BoolInit.opens k then operandEnd toks (i + 1) (d + 1)
    else if BoolInit.closes k then operandEnd toks (i + 1) (d - 1)
    else operandEnd toks (i + 1) d
  else toks.size
termination_by toks.size - i

/-- The tokens of `toks` from index `s` to before `e` may convert a
pointer (`driver.alignof-expr`): a `(` before a `typeStart` token, a
closing `)` followed before `e` by a `startsOperand` token, a `?`, an
assignment operator, or a `(` after an identifier, `)` or `]` (a
call). An index past the tokens counts as a conversion (fails closed). -/
def convertsIn (toks : Array Token) (typeNames : Std.HashSet String) (s e : Nat) : Bool := Id.run do
  for j in [s:e] do
    let some t := toks[j]? | return true
    let k := t.kind
    let next := toks[j + 1]?.map (·.kind)
    if k == .punct .lparen then
      if (next.map (typeStart typeNames)) == some true then return true
      if j > s then
        let prev : Option TokKind := toks[j - 1]?.map (·.kind)
        match prev with
        | some (TokKind.ident _) | some (TokKind.punct .rparen) | some (TokKind.punct .rbracket) => return true
        | _ => pure ()
    if k == .punct .rparen && j + 1 < e && (next.map startsOperand) == some true then return true
    if k == .punct .question || isAssign k then return true
  return false

/-- The first GNU `__alignof__` or `__alignof` of `toks` applied to an
expression that may convert a pointer (`driver.alignof-expr`, issue
#899, lean-c-frontend#462). One followed by `(` and a token that can
begin a type name (`typeStart`), the group not followed by the `{` of a
compound literal, has a type name, admitted. Otherwise the operand is
the group after a `(` (with the postfix operators and the rest of the
operand after it, `operandEnd`, if a postfix `(`, `[`, `{`, `.`, `->`,
`++` or `--` follows, `AlignofComma.isPostfix`), or the tokens up to
`operandEnd`; it is refused if `convertsIn`. `typeNames` is the typedef
names the scan takes as types (`typeNamesOf`). `_Alignof` takes only a
type name in the pinned frontend, which rejects an expression
operand. -/
def alignofExprAt (toks : Array Token) (typeNames : Std.HashSet String) : Option SrcPos := Id.run do
  for h : i in [0:toks.size] do
    if toks[i].kind == .kw .gnuAlignof then
      let paren := (toks[i + 1]?.map (·.kind)) == some (.punct .lparen)
      let close := closeOf toks (i + 2) 0
      let isType := paren
        && (toks[i + 2]?.map (typeStart typeNames ·.kind)) == some true
        -- Not a compound literal's type name, `__alignof__(long){0}`.
        && (toks[close + 1]?.map (·.kind)) != some (.punct .lbrace)
      if !isType then
        let e :=
          if !paren then operandEnd toks (i + 1) 0
          else if (toks[close + 1]?.map (AlignofComma.isPostfix ·.kind)) == some true then
            operandEnd toks (close + 1) 0
          else close + 1
        if convertsIn toks typeNames (i + 1) e then return some toks[i].pos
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
