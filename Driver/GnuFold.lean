/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Frontend

/-!
# GNU constant folds the pinned frontend gets wrong (issue #980)

The lean-c-frontend pin `a467f1b8` folded three GNU-extension constants
to values other than GCC's (compared with GCC 11 and 14), and the intake
admits the results (docs/TRUST.md, docs/C-SEMANTICS.md, *Known
imprecisions*). The folded constant names nothing in the elaborated
program, so the driver refuses the source shapes, with a scan of the
tokens of the preprocessed unit (system headers included), as
`Driver.BoolInit` and `Driver.FoldedRem` do. Each refusal is lifted when
the frontend fixes its case. The third, `driver.stmt-expr-decl` (a
statement expression whose last block item is a declaration GCC skips,
after an expression statement: `sizeof (({ 1L; typedef int T; }))`,
which that pin typed `void`), is retired (#1135): the current pin
`d4fe3bf7` gives such a statement expression GCC's type. So is issue
#997's `driver.stmt-expr-attr` (a statement expression that ends in a
`fallthrough` attribute statement after an expression statement, `sizeof (({ 1L;
__attribute__((fallthrough)); }))`, which that pin typed as the
expression): the current pin types it `void`, as GCC 14 does (#1135).

* `driver.alignof-function` (`Scan.alignofFunction`): GNU `__alignof__` (or
  `__alignof`) of an expression that may designate a function declared
  with an `aligned` attribute greater than 1 (`void g(void)
  __attribute__((aligned(32)));` then `__alignof__(g)`, also `(g)`,
  `*&g`, `*g`, `*(void (*)(void))g`, `__extension__ g` and through
  `_Generic`): the pin `a467f1b8` folded it to 1, the alignment of a
  function type, where GCC gives the function's own alignment (32). The
  current pin `d4fe3bf7` gives 32 there, but it also applies an `aligned`
  attribute inside a parenthesised declarator, which GCC ignores
  (`void (__attribute__((aligned(32))) g)(void);` then `__alignof__(g)`:
  GCC 1, the frontend 32; lean-c-frontend#543, #1417), and the scan
  refuses every such query until the frontend's fix. The operand
  is refused when it names such a function and is not an rvalue the scan
  recognises (`&g`, `g()`, `0, g`, `g + 0`: GCC and the frontend agree on
  the alignment of the value's type) nor an indirection whose pointer
  operand starts with a cast to a pointer to a type spelled with keywords
  only and names no such function after that cast expression
  (`*(char *)g`, `*(long *)&g`, `*((char *)g + 1)`, whose type is not a
  function type, so neither GCC nor the frontend takes the function's
  alignment; an integer cast, `*((int)0 + g)`, is no such cast, and in
  `*((char *)g - (char *)g + g)` the pointer is the last `g`), and `__real__` and `__extension__` (with the cast expression
  after it) are looked through. A parenthesis that opens a name some
  `typedef` declaration of the unit declares, where that name may not be
  a type name everywhere (a block-scope typedef name, `(K) g`), is taken
  as a possible cast whose operand is unknown. Refused too, although the
  value is right, because the scan sees neither types nor scopes: an
  indirection of another shape that GCC does not fold to the function
  (`*(0, g)`, `*((char *)0, g)`, `*(F *)g` with `typedef void F(void)`); a subscript of
  such a cast (`((char *)g)[1]`, `0[(char *)g]`); an operand that
  names the function only in an index (`a[sizeof(&g)]`) or in a
  generic selection (an unselected association, or a selected rvalue,
  `_Generic(0, int: &g)`); and a name of a block-scope object
  that hides the function. A function's alignment is that of all its
  declarations (`FunctionDecl.align`), so an `aligned` declaration after
  the `__alignof__`, which GCC does not see there, also counts.
* `driver.alignof-assign` (`Scan.alignofAssign`): GNU `__alignof__` of an
  indirection (`*P` or a subscript) whose pointer operand converts, by a
  cast, the result of an assignment (`=`, `+=` or `-=`) with no call, no
  keyword's parenthesis (`sizeof`, `__builtin_...`) and no other named
  parenthesis between them (`long *p, *q;` then
  `__alignof__(*(char *)(p = q))`, also `p += 1` and `p -= 1`, through
  further casts, `&*`, a zero offset or a subscript): the pin `a467f1b8`
  took the alignment of what an assignment's result points to as 1, so
  the value was the alignment of the indirection's type (1), where GCC
  gives that of the assigned pointer's target (8). The current pin
  `d4fe3bf7` gives GCC's value there, but not for a compound assignment
  whose offset has a side effect (`*(char *)(p += (i = 0))`, also with
  `-=`, where GCC gives 1 and the frontend 8, #1417), which the scan
  refuses with the rest of the shape. Without a cast on the way
  (`*(p = q)`), the indirection's type is that target, and the values
  agree for the types the intake admits (an array's decay would differ,
  `**(pa = qa)` with `pa` a pointer to an array type aligned beyond its
  element, GCC 16, frontend 8, but the intake refuses such a type,
  `slice.type`). The scan does not tell an integer assignment converted to a
  pointer (`*(char *)(l = 8)`, right) from a pointer one, and refuses
  both, nor the assignment of a null pointer or of an object's address
  (`*(char *)(p = 0)`, `*(char *)(p = &y)` with `long y` of static
  storage duration: 1 for both; 8 with an automatic `y`), and it
  refuses a nonzero subscript (`((char *)(p = q))[1]`, `1[(char *)(p =
  q)]`: 1 for both) as it does a zero one, nor a narrowing cast on the
  way (`*(char *)(int)(long)(p = q)`: 1 for both), nor the address of
  an element (`*(char *)&(p = q)[0]`: 8 for both); it also refuses an assignment in the left operand of a comma
  under the cast (`*(char *)(i = 0, p)`: 1 for both at `d4fe3bf7`, 8 in
  the frontend at `a467f1b8`). It pairs the assignment with any
  possible cast before it at a smaller depth (`Scan.maybeCast`: a
  parenthesis that is no call's, keyword's or compound literal's and opens
  a type name, or a keyword or a name some `typedef` declaration declares
  with an operand after it, which takes in block-scope typedef names, `(T)
  &*(p = q)`), so it also refuses some right values in which the cast
  converts something else (`*((long)0 + (p = q))`, an assignment in an
  index) or the parenthesis after the cast is a call's
  (`*(char *)(fn)(p = q)`), and one in an unselected generic
  association. `__real__` is looked
  through (`__real__ *(char *)(p = q)`).
The scans are linear in the tokens but for the operands of alignof,
each scanned once per enclosing alignof (an alignof operand's assignment
scan, `Scan.castAssign`, is quadratic in its nesting depth).
-/

namespace Driver.GnuFold

open LeanCFrontend LeanCFrontend.Syntax

/-- An opening parenthesis, bracket or brace. -/
def isOpen : TokKind → Bool
  | .punct .lparen | .punct .lbracket | .punct .lbrace => true
  | _ => false

/-- A closing parenthesis, bracket or brace. -/
def isClose : TokKind → Bool
  | .punct .rparen | .punct .rbracket | .punct .rbrace => true
  | _ => false

/-- For each opening or closing parenthesis, bracket or brace of `toks`,
the index of its mate (the size for an unmatched one, and for every other
token). -/
def matesOf (toks : Array Token) : Array Nat := Id.run do
  let mut m : Array Nat := Array.replicate toks.size toks.size
  let mut st : List Nat := []
  for h : i in [0:toks.size] do
    let k := toks[i].kind
    if isOpen k then st := i :: st
    else if isClose k then
      match st with
      | j :: r => m := (m.set! j i).set! i j; st := r
      | [] => pure ()
  return m

/-- The tokens of a unit and what the scans need of its program. -/
structure Scan where
  toks : Array Token
  mate : Array Nat
  /-- The names taken as type names where a parenthesis may open a type
  name (`typeNamesOf`). -/
  types : Std.HashSet String
  /-- The names of the functions declared `aligned` above 1 (`alignedFunctions`). -/
  aligned : Std.HashSet String
  /-- The program's file-scope typedef names, and every identifier of a
  block's `typedef` declaration (`typedefIdents`). -/
  tdNames : Std.HashSet String

namespace Scan

/-- The kind of the token at `i` (`eof` past the end). -/
def kind (s : Scan) (i : Nat) : TokKind := (s.toks[i]?.map (·.kind)).getD .eof

/-- The mate of the bracket at `i` (`matesOf`). -/
def mateOf (s : Scan) (i : Nat) : Nat := s.mate[i]?.getD s.toks.size

/-- The token can begin a type name (C17 6.7.7): a type specifier or
qualifier keyword, an attribute, or a name of `types`. -/
def typeStart (s : Scan) : TokKind → Bool
  | .kw k => match k with
    | .void | .char | .short | .int | .long | .float | .double | .signed | .unsigned
    | .bool | .complex | .struct | .union | .enum | .const | .volatile | .restrict
    | .atomic | .typeof | .typeofStd | .typeofUnqual | .attribute | .int128 | .int128T
    | .uint128T | .builtinVaList | .bitInt | .decimalFloat => true
    | _ => false
  | .ident n => s.types.contains n
  | _ => false

/-- The parenthesis at `i` opens a type name: a type name's first token
follows it, and no `{` follows its mate (which would make it a compound
literal's). -/
def typeParen (s : Scan) (i : Nat) : Bool :=
  s.kind i == .punct .lparen && s.typeStart (s.kind (i + 1))
    && s.kind (s.mateOf i + 1) != .punct .lbrace

/-- A binary, conditional, assignment or comma operator: after a
complete unary expression, it makes the expression an rvalue. -/
def binaryOp : TokKind → Bool
  | .punct p => match p with
    | .star | .slash | .percent | .plus | .minus | .shl | .shr | .lt | .gt | .le | .ge
    | .eqeq | .ne | .amp | .caret | .pipe | .ampamp | .pipepipe | .question | .assign
    | .mulAssign | .divAssign | .modAssign | .addAssign | .subAssign | .shlAssign
    | .shrAssign | .andAssign | .xorAssign | .orAssign | .comma => true
    | _ => false
  | _ => false

/-- The token can start a cast expression's operand (a name, a constant,
a parenthesis, a unary operator, or `sizeof`, an alignof, `__extension__`
or `_Generic`). -/
def operandStart : TokKind → Bool
  | .ident _ | .int _ | .float _ | .char _ | .str _ => true
  | .punct p => match p with
    | .lparen | .star | .amp | .plus | .minus | .tilde | .bang | .inc | .dec => true
    | _ => false
  | .kw k => match k with
    | .sizeof | .alignof | .gnuAlignof | .extension | .generic | .real | .imag => true
    | _ => false
  | _ => false

/-- A name that some `typedef` declaration of the unit may declare
(`tdNames`) but that `types` does not take as a type name everywhere: in
a block it may name a type (a block-scope typedef, or a file-scope one
that a local object hides elsewhere), so a parenthesis it opens may be a
cast's. -/
def maybeTypedef (s : Scan) : TokKind → Bool
  | .ident n => s.tdNames.contains n && !s.types.contains n
  | _ => false

end Scan

/-- What an alignof operand is, as far as the scan can tell. -/
inductive Form where
  /-- A name alone. -/
  | ident (n : String)
  /-- An indirection `*P`, with the index of its `*` and its end. -/
  | deref (star e : Nat)
  /-- A subscript `X[i]` (the indirection `*(X + i)`). -/
  | subscript
  /-- A generic selection, which GCC and the frontend look through. -/
  | generic
  /-- What the scan treats as no designator of a function and no
  indirection: a call, a member, an operator's result, a cast, a
  constant, a compound literal or a statement expression (not a C value
  category: a member or a compound literal is an lvalue). -/
  | value
  /-- Anything else (the scan fails closed). -/
  | unknown
  deriving BEq, Repr, Inhabited

namespace Scan

mutual

/-- The end (exclusive) and form of the postfix expression at `i`, within
`b`: a primary expression and its postfix operators. -/
partial def postfixExpr (s : Scan) (i b : Nat) : Nat × Form :=
  if i ≥ b then (i, .unknown) else
  let (e, f) : Nat × Form := match s.kind i with
    | .ident n => (i + 1, .ident n)
    | .int _ | .float _ | .char _ | .kw .true | .kw .false | .kw .nullptr => (i + 1, .value)
    | .str _ => (strsEnd s (i + 1) b, .value)
    | .punct .lparen =>
      let c := s.mateOf i
      if c ≥ b then (b, .unknown)
      -- A statement expression's value is an rvalue.
      else if s.kind (i + 1) == .punct .lbrace then (c + 1, .value)
      -- A compound literal, `(T){...}`.
      else if s.typeStart (s.kind (i + 1)) && s.kind (c + 1) == .punct .lbrace then
        (s.mateOf (c + 1) + 1, .value)
      -- A parenthesis that may be a cast's, `(K) g` with a block-scope
      -- `typedef void (*K)(void);`: its operand is taken in, and the
      -- form is unknown.
      else if s.maybeTypedef (s.kind (i + 1)) && operandStart (s.kind (c + 1)) then
        ((s.castExpr (c + 1) b).1, .unknown)
      else (c + 1, s.form (i + 1) c)
    | .kw .generic =>
      if s.kind (i + 1) == .punct .lparen then (s.mateOf (i + 1) + 1, .generic) else (i, .unknown)
    | .kw .builtinVaArg | .kw .builtinOffsetof | .kw .builtinTypesCompatibleP =>
      if s.kind (i + 1) == .punct .lparen then (s.mateOf (i + 1) + 1, .value) else (i, .unknown)
    | _ => (i, .unknown)
  if e == i || e > b then (min e b, .unknown) else
  -- The postfix operators extend an unknown form, but leave it unknown.
  let (e', f') := postOps s e b f
  (e', if f == .unknown then .unknown else f')

/-- The postfix operators from `e`, after an expression of form `f`. -/
partial def postOps (s : Scan) (e b : Nat) (f : Form) : Nat × Form :=
  if e ≥ b then (e, f) else
  match s.kind e with
  | .punct .lbracket => postOps s (s.mateOf e + 1) b .subscript
  | .punct .lparen => postOps s (s.mateOf e + 1) b .value
  | .punct .dot | .punct .arrow => postOps s (e + 2) b .value
  | .punct .inc | .punct .dec => postOps s (e + 1) b .value
  | _ => (e, f)

/-- The end of a run of adjacent string literals from `i`. -/
partial def strsEnd (s : Scan) (i b : Nat) : Nat :=
  if i < b && (s.kind i matches .str _) then strsEnd s (i + 1) b else i

/-- The end and form of the unary expression at `i`, within `b`. -/
partial def unary (s : Scan) (i b : Nat) : Nat × Form :=
  if i ≥ b then (i, .unknown) else
  match s.kind i with
  | .punct .star => let e := (s.castExpr (i + 1) b).1; (e, .deref i e)
  -- `__real__` of a real operand is the operand (the frontend keeps it,
  -- lvalue and all): looked through.
  | .kw .real => s.castExpr (i + 1) b
  | .punct .amp | .punct .plus | .punct .minus | .punct .tilde | .punct .bang
  | .punct .inc | .punct .dec | .punct .ampamp | .kw .imag =>
    ((s.castExpr (i + 1) b).1, .value)
  | .kw .sizeof | .kw .alignof | .kw .gnuAlignof =>
    if s.typeParen (i + 1) then (s.mateOf (i + 1) + 1, .value)
    else ((s.unary (i + 1) b).1, .value)
  -- `__extension__` is looked through; a cast expression follows it,
  -- as in the frontend's parser and GCC's.
  | .kw .extension => s.castExpr (i + 1) b
  | _ => s.postfixExpr i b

/-- The end and form of the cast expression at `i`, within `b`: a cast's
result is an rvalue. -/
partial def castExpr (s : Scan) (i b : Nat) : Nat × Form :=
  if s.typeParen i && s.mateOf i < b then ((s.castExpr (s.mateOf i + 1) b).1, .value)
  else s.unary i b

/-- The form of the whole expression `[a, b)`: its parentheses taken off,
a unary expression, an rvalue if an operator follows one, and unknown
otherwise. -/
partial def form (s : Scan) (a b : Nat) : Form :=
  if a ≥ b then .unknown
  else if s.kind a == .punct .lparen && s.mateOf a + 1 == b && !s.typeStart (s.kind (a + 1))
      && s.kind (a + 1) != .punct .lbrace then
    s.form (a + 1) (b - 1)
  else
    let (e, f) := s.castExpr a b
    if e == b then f
    else if e < b && binaryOp (s.kind e) then .value
    else .unknown

end

/-- `[a, b)` without the parentheses that enclose all of it (not a type
name's, nor a statement expression's). -/
partial def strip (s : Scan) (a b : Nat) : Nat × Nat :=
  if a < b && s.kind a == .punct .lparen && s.mateOf a + 1 == b && !s.typeStart (s.kind (a + 1))
      && s.kind (a + 1) != .punct .lbrace then
    s.strip (a + 1) (b - 1)
  else (a, b)

/-- The operand of the alignof at `i` (`__alignof__` or `__alignof`) when
it is an expression: its tokens `[i + 1, e)` and its form. -/
def alignofOperand (s : Scan) (i : Nat) : Option (Nat × Nat × Form) :=
  if s.typeParen (i + 1) then none
  else
    let (e, f) := s.unary (i + 1) s.toks.size
    some (i + 1, e, f)

/-- The tokens `[a, b)` name a function of `aligned`. -/
def mentionsAligned (s : Scan) (a b : Nat) : Bool := Id.run do
  for j in [a:b] do
    if let .ident n := s.kind j then
      if s.aligned.contains n then return true
  return false

/-- A pointer type name spelled with keywords and `*` only (and a tag's
name after `struct`, `union` or `enum`), with at least one `*`, in `[a,
b)`: a pointer to no function type. (An integer cast at the head of the
operand, `*((int)0 + g)`, converts only an offset.) -/
def keywordTypeName (s : Scan) (a b : Nat) : Bool := Id.run do
  let mut star := false
  for j in [a:b] do
    match s.kind j with
    | .kw k => match k with
      | .void | .char | .short | .int | .long | .float | .double | .signed | .unsigned
      | .bool | .complex | .struct | .union | .enum | .const | .volatile | .restrict
      | .int128 | .int128T | .uint128T => pure ()
      | _ => return false
    | .punct .star => star := true
    | .ident _ =>
      if !(j > a && (s.kind (j - 1) == .kw .struct || s.kind (j - 1) == .kw .union
          || s.kind (j - 1) == .kw .enum)) then return false
    | _ => return false
  return star

/-- The pointer operand `[star + 1, e)` of an indirection starts with a
cast to a pointer whose type name `keywordTypeName` takes (after the
parentheses that enclose all of it): the indirection's type is not a
function type. -/
partial def derefKeywordCast (s : Scan) (star e : Nat) : Bool :=
  go (star + 1) e
where
  /-- `[a, b)`, past enclosing parentheses and `__extension__`s. -/
  go (a b : Nat) : Bool :=
    let (a, b) := s.strip a b
    if a < b && s.kind a == .kw .extension then go (a + 1) b
    else s.typeParen a && s.mateOf a < b && s.keywordTypeName (a + 1) (s.mateOf a)
      -- What follows the cast expression names no aligned function: in
      -- `(char *)g - (char *)g + g` the pointer operand is the last `g`.
      && !s.mentionsAligned (s.castExpr a b).1 b

/-- `driver.alignof-function` at the alignof at `i`: the module docstring. -/
def alignofFunction (s : Scan) (i : Nat) : Bool :=
  match s.alignofOperand i with
  | none => false
  | some (a, e, f) =>
    s.mentionsAligned a e && match f with
      | .ident n => s.aligned.contains n
      | .deref star de => !s.derefKeywordCast star de
      | .subscript | .generic | .unknown => true
      | .value => false

/-- The parenthesis at `o` is not a call's or a keyword's (`sizeof(`,
`__builtin_...(`, an attribute's): the token before it is no identifier,
`]` or such keyword. A generic selection's counts as plain (GCC and the
frontend look through it). -/
def plainParen (s : Scan) (o : Nat) : Bool :=
  if o == 0 then true else
  match s.kind (o - 1) with
  | .ident _ | .punct .rbracket => false
  | .kw k => match k with
    | .sizeof | .alignof | .gnuAlignof | .typeof | .typeofStd | .typeofUnqual | .attribute
    | .asm | .builtinVaArg | .builtinOffsetof | .builtinTypesCompatibleP | .staticAssert
    | .alignas | .atomic | .if | .while | .for | .switch => false
    | _ => true
  | _ => true

/-- The parenthesis group `[o, c]` may be a cast: it is no call's or
keyword's (`plainParen`: not `getp()`, `sizeof(int)`), no compound
literal's (no `{` follows it), and it opens a type name, or it starts with
a keyword or with a name some `typedef` declaration of the unit declares
(`tdNames`, so a block-scope typedef name, `(T)(p = q)`) and a cast's
operand may follow it (`operandStart`). A parenthesised name that no
typedef declares, `(p) + (i = 0)`, is none. -/
def maybeCast (s : Scan) (o c : Nat) : Bool :=
  s.plainParen o && s.kind (c + 1) != .punct .lbrace &&
  (s.typeStart (s.kind (o + 1)) ||
    (match s.kind (o + 1) with
      | .ident n => s.tdNames.contains n
      | .kw _ => true
      | _ => false) && operandStart (s.kind (c + 1)))

/-- `[a, b)` has an assignment (`=`, `+=`, `-=`) that a possible cast
(`maybeCast`) converts: one enclosed only by plain parentheses
(`plainParen`), brackets and braces within `[a, b)`, after a possible cast
that closed at a smaller depth. -/
def castAssign (s : Scan) (a b : Nat) : Bool := Id.run do
  -- The openers enclosing `j` within `[a, b)`, innermost first.
  let mut stack : List Nat := []
  -- The smallest depth of a possible cast that has closed.
  let mut castDepth : Option Nat := none
  for j in [a:b] do
    let k := s.kind j
    if isOpen k then stack := j :: stack
    else if isClose k then
      match stack with
      | o :: r =>
        stack := r
        if k == .punct .rparen && s.maybeCast o j then
          castDepth := some (min r.length (castDepth.getD r.length))
      | [] => pure ()
    else if k == .punct .assign || k == .punct .addAssign || k == .punct .subAssign then
      let plain := stack.all fun o => o == a || s.kind o != .punct .lparen || s.plainParen o
      if plain && castDepth.any (· < stack.length) then return true
  return false

/-- `driver.alignof-assign` at the alignof at `i`: the module docstring. -/
def alignofAssign (s : Scan) (i : Nat) : Bool :=
  match s.alignofOperand i with
  | none => false
  | some (a, e, f) =>
    match f with
    | .deref .. | .subscript | .generic | .unknown =>
      let (a', e') := s.strip a e
      s.castAssign a' e'
    | _ => false

/-- The first alignof (`__alignof__`, `__alignof`) of the tokens with
`p`, and its position. -/
def alignofAt (s : Scan) (p : Scan → Nat → Bool) : Option SrcPos := Id.run do
  for h : i in [0:s.toks.size] do
    if s.toks[i].kind == .kw .gnuAlignof && p s i then return some s.toks[i].pos
  return none

end Scan

/-- The names `Scan.typeStart` takes as types: the file-scope typedef
names of `p`, less every name the unit also declares as an object or
function, a parameter or automatic object of a function definition, or
an enumeration constant, which could hide the typedef name. -/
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

/-- The names of the functions of `p` declared with an `aligned`
attribute above 1 (`FunctionDecl.align`, over all their declarations),
1 being the alignment the frontend gives a function type on x86-64
(`Target.functionAlign`). -/
def alignedFunctions (p : Ast.Program) : Std.HashSet String := Id.run do
  let mut s : Std.HashSet String := {}
  for f in p.functions ++ p.sharedFunctions do
    if f.align.any (· > 1) then s := s.insert f.name
  return s

/-- The file-scope typedef names of `p` (`p.typedefs`, exact), and every
identifier of a `typedef` declaration of `toks` inside braces (a block's,
from the keyword to the `;` outside its brackets): more than the
block-scope typedef names (member and parameter names too), which only
makes `Scan.maybeCast` take more parentheses as casts. -/
def typedefIdents (toks : Array Token) (p : Ast.Program) : Std.HashSet String := Id.run do
  let mut s : Std.HashSet String := {}
  for (n, _) in p.typedefs do s := s.insert n
  let mut braces : Nat := 0
  let mut inTd := false
  let mut d : Nat := 0
  for t in toks do
    match t.kind with
    | .kw .typedef => if !inTd && braces > 0 then inTd := true; d := 0
    | .ident n => if inTd then s := s.insert n
    | .punct .semi => if inTd && d == 0 then inTd := false
    | k =>
      if inTd then
        if isOpen k then d := d + 1
        else if isClose k then d := d - 1
      if k == .punct .lbrace then braces := braces + 1
      else if k == .punct .rbrace then braces := braces - 1
  return s

/-- The refusals of this module, by code. -/
inductive Defect where
  | alignofFunction | alignofAssign
  deriving DecidableEq, Repr

/-- The scan of the tokens `toks` of a unit elaborated as `p`. -/
def scanOf (toks : Array Token) (p : Ast.Program) : Scan :=
  let types := typeNamesOf p
  { toks, mate := matesOf toks, types, aligned := alignedFunctions p,
    tdNames := typedefIdents toks p }

/-- The first refused shape of the tokens of the preprocessed `text` of
`file` (as the frontend lexes it, with the pragmas the parser lifts out
taken out first, as `BoolInit.boolInitPtrsIn` does), elaborated as `p`,
in the order `driver.alignof-function`, `driver.alignof-assign`. -/
def defectIn (d : Dialect) (file text : String) (p : Ast.Program) : Option (Defect × SrcPos) :=
  let s := scanOf (Syntax.liftPragmas (Syntax.lex d file text).1).1 p
  match s.alignofAt Scan.alignofFunction with
  | some q => some (.alignofFunction, q)
  | none => (s.alignofAt Scan.alignofAssign).map (.alignofAssign, ·)

end Driver.GnuFold
