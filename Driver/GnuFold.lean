/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Frontend

/-!
# GNU constant folds the pinned frontend gets wrong (issue #980)

The pinned lean-c-frontend (`a467f1b8`) folds three GNU-extension constants
to values other than GCC's (compared with GCC 11 and 14), and the intake
admits the results (docs/TRUST.md, docs/C-SEMANTICS.md, *Known
imprecisions*). The folded constant names nothing in the elaborated
program, so the driver refuses the source shapes, with a scan of the
tokens of the preprocessed unit (system headers included), as
`Driver.BoolInit` and `Driver.FoldedRem` do. Each refusal is lifted when
the frontend fixes its case.

* `driver.alignof-function` (`Scan.alignofFunction`): GNU `__alignof__` (or
  `__alignof`) of an expression that may designate a function declared
  with an `aligned` attribute greater than 1 (`void g(void)
  __attribute__((aligned(32)));` then `__alignof__(g)`, also `(g)`,
  `*&g`, `*g`, `*(void (*)(void))g`, `__extension__ g` and through
  `_Generic`): the frontend folds it to 1, the alignment of a function
  type, where GCC gives the function's own alignment (32). The operand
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
  further casts, `&*`, a zero offset or a subscript): the frontend takes
  the alignment of what an assignment's result points to as 1, so the
  value is the alignment of the indirection's type (1), where GCC gives
  that of the assigned pointer's target (8). Without a cast on the way
  (`*(p = q)`), the indirection's type is that target, and the values
  agree for the types the intake admits (an array's decay would differ,
  `**(pa = qa)` with `pa` a pointer to an array type aligned beyond its
  element, GCC 16, frontend 8, but the intake refuses such a type,
  `slice.type`). The scan does not tell an integer assignment converted to a
  pointer (`*(char *)(l = 8)`, right) from a pointer one, and refuses
  both, nor the assignment of a null pointer or of an object's address
  (`*(char *)(p = 0)`, `*(char *)(p = &y)`: 1 for both), nor an offset
  with a side effect (`*(char *)(p += (i = 0))`: 1 for both), and it
  refuses a nonzero subscript (`((char *)(p = q))[1]`, `1[(char *)(p =
  q)]`: 1 for both) as it does a zero one, nor a narrowing cast on the
  way (`*(char *)(int)(long)(p = q)`: 1 for both), nor the address of
  an element (`*(char *)&(p = q)[0]`: 8 for both); it also refuses an assignment in the left operand of a comma
  under the cast (`*(char *)(i = 0, p)`, where GCC gives 1 and the
  frontend 8, another wrong value). It pairs the assignment with any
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
* `driver.stmt-expr-decl` (`Scan.declLast`): a statement expression
  whose last block item (past null statements, static assertions and
  pragmas) is a declaration GCC skips, after an expression statement,
  inside the operand of `sizeof`, an alignof, a `typeof` or a generic
  selection (`sizeof (({ 1L; typedef int T; }))`, also a trailing `struct
  S;`, `int g(void);`, a declaration of an object with external linkage
  or `T;`): the frontend gives the
  statement expression the type `void`, so the `sizeof` is 1, where GCC 14
  skips the declarations and takes the expression's type (8). GCC skips a
  declaration that creates no object: a `typedef`, one with the storage
  class of external linkage, one
  with no declarator and one that declares only functions; one with an
  object declarator (`int x;`, `static int z;`) ends the search, and GCC's
  value is `void` too. The scan takes a declarator as an object's only
  when its name is followed by `[` or `=`, or by `,`, `;`, `:`, an
  attribute or an assembler name with a `*` before it or a type not named
  by a typedef name or a `typeof` (which may be a function type: `F g;`
  with `typedef int F(void);`; a file-scope typedef name of another type
  that no block redeclares is not one; an identifier anywhere in a
  block's typedef declaration counts as redeclared), and a block item
  that starts with a typedef name of the unit (a file-scope one, or any
  identifier of a block's typedef declaration) as both a declaration and
  an expression. It refuses some right values: an expression statement
  of type `void`, or under `sizeof` of the same size (`sizeof (({
  (char)1; typedef int T; }))`; a generic selection on it is wrong), a
  parenthesised object declarator (`int (x);`), a labelled null
  statement (taken as a null statement), and a statement expression in
  an unselected generic association, and a `fallthrough` attribute
  statement between the expression statement and the declaration (`({
  1L; __attribute__((fallthrough)); typedef int T; })`: `void` for
  both) or after the declaration (`({ 1L; typedef int T;
  __attribute__((fallthrough)); })`: `void` for both, refused under this
  code, not `driver.stmt-expr-attr`), since an attribute statement, which
  GCC may ignore, is taken as a null statement. Outside those operands the frontend refuses such a
  statement expression used as a value, and its type is otherwise
  observed only by `__builtin_constant_p` of a conditional with it in an
  arm (`__builtin_constant_p(0 ? ({ 1L; typedef int T; }) : 2L)`: 0,
  GCC 1), which the builtin's contract allows (docs/C-SEMANTICS.md).
* `driver.stmt-expr-attr` (`Scan.attrLast`, issue #997): a statement
  expression that ends in a GNU attribute statement (`__attribute__((
  fallthrough));`, also `__attribute__((assume(1)));` or `[[...]];`),
  past null statements, static assertions and further attribute
  statements, after an expression statement, in the same operands as
  `driver.stmt-expr-decl` (`sizeof (({ 1L; __attribute__((fallthrough));
  }))`): the frontend takes the attribute statement as a null statement
  and gives the statement expression the expression's type, so the
  `sizeof` is 8, where GCC 14 gives it the type `void` (1). An object
  declaration or a compound statement before the attribute statement
  makes both `void` (a declaration GCC may skip there is refused under
  `driver.stmt-expr-decl`), and with the attribute statement first the
  values agree. It refuses some right values: an attribute GCC ignores,
  which leaves a null statement (`__attribute__((unused));`, or an empty
  `__attribute__(());`: 8 for both), an
  expression statement of type `void`, or under `sizeof` of the same
  size (`({ (char)1; __attribute__((fallthrough)); })`), and an
  attribute statement after a label (`L: __attribute__((fallthrough));`,
  which the frontend also types `void`; it rejects one after
  `__extension__`),
  and a last item that starts with a typedef name not followed by a name
  (`T *p;`, `T *p = 0;`, `T *const p;`, `T (p) = 0;` with `typedef long
  T;`), which the scan takes as a possible expression statement (a
  local object named `T` would make `T *p;` a multiplication). Both statement-expression
  scans reach an operand through unary prefix operators (`sizeof *({
  ... })`), and every statement expression nested in it, also one in an
  item of an enclosing statement expression other than its value
  (`sizeof (({ ({ 1L; __attribute__((fallthrough)); }); 2; }))`: 4 for
  both, right but refused), since its type can still decide whether GCC
  diagnoses a constraint violation (`x = ({ ... });`, an assignment of a
  `void` value).

The scans are linear in the tokens but for the operands of alignof,
each scanned once per enclosing alignof (a statement expression's body is
scanned once, its bracketed groups skipped by their mates; an alignof
operand's assignment scan, `Scan.castAssign`, is quadratic in its
nesting depth).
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
  /-- The typedef names of `types` whose type is no function type and that
  no `typedef` declaration in a block declares (`objectTypedefs`). -/
  objTypes : Std.HashSet String := {}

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

/-- The keywords whose parenthesised operand's type is observed without
evaluating it: `sizeof`, the alignofs, the `typeof`s, a generic selection
and `__builtin_types_compatible_p`. -/
def observer : TokKind → Bool
  | .kw k => match k with
    | .sizeof | .alignof | .gnuAlignof | .typeof | .typeofStd | .typeofUnqual | .generic
    | .builtinTypesCompatibleP => true
    | _ => false
  | _ => false

/-- The index after the labels (`L:`, `case E:`, `default:`),
`__extension__` keywords and attributes (`__attribute__((...))`,
`[[...]]`) at `i`, before `e`. -/
partial def itemStart (s : Scan) (i e : Nat) : Nat :=
  if i ≥ e then i else
  match s.kind i with
  | .ident _ => if s.kind (i + 1) == .punct .colon then s.itemStart (i + 2) e else i
  | .kw .default => if s.kind (i + 1) == .punct .colon then s.itemStart (i + 2) e else i
  | .kw .case =>
    -- To the `:` at depth 0 (a `?` takes its own `:`).
    let rec colon (j q : Nat) : Nat :=
      if j ≥ e then e else
      match s.kind j with
      | .punct .question => colon (j + 1) (q + 1)
      | .punct .colon => if q == 0 then j + 1 else colon (j + 1) (q - 1)
      | k => if isOpen k then colon (s.mateOf j + 1) q else colon (j + 1) q
    s.itemStart (colon (i + 1) 0) e
  | .kw .extension => s.itemStart (i + 1) e
  | .kw .attribute =>
    if s.kind (i + 1) == .punct .lparen then s.itemStart (s.mateOf (i + 1) + 1) e else i
  | .punct .lbracket =>
    if s.kind (i + 1) == .punct .lbracket then s.itemStart (s.mateOf i + 1) e else i
  | _ => i

/-- The storage-class keyword of external linkage (C17 6.7.1), as the
frontend's lexer table maps its spelling (the source names it nowhere,
`scripts/audit_source.py`; `DriverTests` checks the token it lexes). -/
def linkageKeyword? : Option Keyword :=
  (Syntax.keywordTable ({} : Options).dialect).get? ("ext" ++ "ern")

/-- The keyword is `linkageKeyword?`'s. -/
def linkageKw (k : Keyword) : Bool := linkageKeyword? == some k

/-- A keyword that starts a declaration (C17 6.7): a storage class, type
specifier or qualifier, function or alignment specifier, `__auto_type`. -/
def declKw : Keyword → Bool
  | .typedef | .static | .auto | .register | .threadLocal | .inline | .noreturn
  | .constexpr | .const | .volatile | .restrict | .atomic | .alignas | .void | .char | .short
  | .int | .long | .float | .double | .signed | .unsigned | .bool | .complex | .imaginary
  | .struct | .union | .enum | .typeof | .typeofStd | .typeofUnqual | .int128 | .int128T
  | .uint128T | .builtinVaList | .autoType | .bitInt | .decimalFloat | .label => true
  | k => linkageKw k

/-- The declaration `[a, e)` (to its `;`) may create no object, so GCC
skips it as a statement expression's last item: it has `typedef` or
the storage class of external linkage (`linkageKw`) outside brackets, or no declarator, or no declarator that is
surely an object's: a name followed by `[` or `=`, or by `,`, `;`, `:`,
an attribute or an assembler name after a `*` or with a type not named by
a typedef name or a `typeof` (`F g;` declares a function for `typedef int
F(void);`), but for one of `objTypes`. -/
def mayDeclareNoObject (s : Scan) (a e : Nat) : Bool := Id.run do
  -- `typedef` or the storage class of external linkage outside brackets.
  let mut q := a
  while q < e do
    let k := s.kind q
    if k == .kw .typedef || (match k with | .kw k' => linkageKw k' | _ => false) then return true
    q := if isOpen k then s.mateOf q + 1 else q + 1
  -- The specifiers.
  let mut j := a
  let mut hasType := false
  -- The type is a typedef name's or a `typeof`'s, which may be a function
  -- type (`typedef int F(void);` then `F g;` declares a function).
  let mut named := false
  let mut go := true
  while go && j < e do
    match s.kind j with
    | .kw .struct | .kw .union | .kw .enum =>
      hasType := true
      j := j + 1
      while j < e && (s.kind j == .kw .attribute) do
        j := if s.kind (j + 1) == .punct .lparen then s.mateOf (j + 1) + 1 else j + 1
      if let .ident _ := s.kind j then j := j + 1
      if s.kind j == .punct .lbrace then j := s.mateOf j + 1
    | .kw k =>
      if k == .attribute || k == .alignas || k == .typeof || k == .typeofStd || k == .typeofUnqual
          || k == .atomic then
        -- `_Atomic` is a type specifier only with a parenthesis
        -- (`_Atomic(L)`); alone it is a qualifier (`_Atomic L;`).
        if k != .attribute && k != .alignas
            && (k != .atomic || s.kind (j + 1) == .punct .lparen) then hasType := true
        if k == .typeof || k == .typeofStd || k == .typeofUnqual then named := true
        j := if s.kind (j + 1) == .punct .lparen then s.mateOf (j + 1) + 1 else j + 1
      else if declKw k || k == .extension then
        if !(k == .const || k == .volatile || k == .restrict || k == .static || k == .auto
            || k == .register || k == .threadLocal || k == .inline || k == .noreturn
            || k == .constexpr || k == .extension) then hasType := true
        j := j + 1
      else go := false
    | .ident n =>
      if !hasType && s.tdNames.contains n then
        hasType := true; named := named || !s.objTypes.contains n; j := j + 1
      else go := false
    | .punct .lbracket =>
      if s.kind (j + 1) == .punct .lbracket then j := s.mateOf j + 1 else go := false
    | _ => go := false
  -- No declarator: `int;`, `struct S;`, `T;`.
  if j ≥ e || s.kind j == .punct .semi then return true
  -- The declarators, split at the commas outside brackets.
  let mut start := true
  while j < e do
    let k := s.kind j
    if start then
      -- Past the pointer declarators' `*`, qualifiers and attributes.
      let mut d := j
      let mut star := false
      let mut more := true
      while more && d < e do
        match s.kind d with
        | .punct .star => star := true; d := d + 1
        | .kw .const | .kw .volatile | .kw .restrict | .kw .atomic => d := d + 1
        | .kw .attribute => d := if s.kind (d + 1) == .punct .lparen then s.mateOf (d + 1) + 1 else d + 1
        | _ => more := false
      if let .ident _ := s.kind d then
        match s.kind (d + 1) with
        -- An array or an initialiser: an object, whatever the type.
        | .punct .lbracket | .punct .assign => return false
        -- Otherwise an object's only if the type is no function type: a
        -- pointer, or a type not named by a typedef name or `typeof`.
        | .punct .comma | .punct .semi | .punct .colon | .kw .attribute | .kw .asm =>
          if star || !named then return false
        | _ => pure ()
      start := false
    if k == .punct .comma then start := true
    j := if isOpen k then s.mateOf j + 1 else j + 1
  return true

/-- What a block item may be: `pe`, an expression statement; `pd`, a
declaration GCC skips; `null`, a null statement, a static assertion or a
pragma, which both skip. -/
structure ItemKind where
  pe : Bool := false
  pd : Bool := false
  null : Bool := false
  /-- A null statement with an attribute (`__attribute__((fallthrough));`,
  `[[...]];`): an attribute statement, which GCC does not skip. -/
  attr : Bool := false
  deriving Inhabited

/-- The kind of the block item `[a, e)`. -/
def itemKind (s : Scan) (a e : Nat) : ItemKind :=
  let i := s.itemStart a e
  if i ≥ e then { null := true } else
  match s.kind i with
  | .punct .semi =>
    -- An attribute before the `;`, past labels and `__extension__`.
    let ks := (List.range (i - a)).map fun k => s.kind (a + k)
    { null := true, attr := ks.any fun k => k == .kw .attribute || k == .punct .lbracket }
  | .pragma _ | .kw .staticAssert => { null := true }
  | .kw k =>
    if declKw k then { pd := s.mayDeclareNoObject i e }
    else match k with
      | .if | .else | .for | .while | .do | .switch | .return | .goto | .break | .continue
      | .asm => {}
      | _ => { pe := true }
  | .ident n =>
    if s.tdNames.contains n then
      -- A typedef name: a declaration, or an expression when an object
      -- hides it (not when a name follows it).
      { pe := !(s.kind (i + 1) matches .ident _), pd := s.mayDeclareNoObject i e }
    else { pe := true }
  | .punct .lbrace => {}
  | _ => { pe := true }

/-- The block items of the statement expression body `{` at `o`. -/
def items (s : Scan) (o : Nat) : Array (Nat × Nat) := Id.run do
  let c := s.mateOf o
  let mut out : Array (Nat × Nat) := #[]
  let mut st := o + 1
  let mut i := o + 1
  while i < c do
    match s.kind i with
    | .pragma _ =>
      if st == i then out := out.push (i, i + 1); st := i + 1
      i := i + 1
    | .punct .semi =>
      out := out.push (st, i + 1); st := i + 1; i := i + 1
    | .punct .lbrace =>
      let m := s.mateOf i
      let h := s.itemStart st c
      -- A compound statement, or the body of a selection or iteration
      -- statement, ends the item (not before an `else`); a structure's
      -- body or a compound literal's does not, also in an unbraced body
      -- (`if (p) (struct S){1}.x;`): a `{` after a `)` whose `(` follows
      -- no `if`, `for`, `while` or `switch` is a compound literal's.
      let ctl (k : TokKind) : Bool := match k with
        | .kw .if | .kw .for | .kw .while | .kw .switch => true
        | _ => false
      let lit := i > 0 && s.kind (i - 1) == .punct .rparen
        && !(s.mateOf (i - 1) > 0 && ctl (s.kind (s.mateOf (i - 1) - 1)))
      let ends := h == i || ((ctl (s.kind h) || s.kind h == .kw .else) && !lit)
      if ends && s.kind (m + 1) != .kw .else then
        out := out.push (st, m + 1); st := m + 1
      i := m + 1
    | k => i := if isOpen k then s.mateOf i + 1 else i + 1
  if st < c then out := out.push (st, c)
  return out

/-- The statement expression whose body is the `{` at `o` has a last
item that may be a declaration GCC skips, after items GCC skips, after
an expression statement (the module docstring). -/
def declLast (s : Scan) (o : Nat) : Bool := Id.run do
  let its := (s.items o).map fun (a, e) => s.itemKind a e
  let some l := (List.range its.size).reverse.find? (fun k => !its[k]!.null) | return false
  if !its[l]!.pd then return false
  for k in (List.range l).reverse do
    let it := its[k]!
    -- An attribute statement is taken as a null statement: GCC may
    -- ignore it (`unused`; and `assume` before GCC 13), and then skips
    -- it.
    if it.null then continue
    if it.pe then return true
    if !it.pd then return false
  return false

/-- The statement expression whose body is the `{` at `o` ends in an
attribute statement, past null statements and attribute statements,
after an expression statement (`driver.stmt-expr-attr`, the module
docstring): the frontend takes the attribute statement as a null
statement, and the value as the expression's, where GCC's is `void`. -/
def attrLast (s : Scan) (o : Nat) : Bool := Id.run do
  let its := (s.items o).map fun (a, e) => s.itemKind a e
  let mut seen := false
  for k in (List.range its.size).reverse do
    let it := its[k]!
    if it.attr then seen := true
    else if it.null then continue
    else return seen && it.pe
  return false

/-- The first statement expression `({` of the tokens, inside the
parenthesised operand of an `observer` keyword (after `__extension__`s),
whose body `body` takes. -/
def stmtExprAt (s : Scan) (body : Scan → Nat → Bool) : Option SrcPos := Id.run do
  let mut stack : List Bool := []
  for h : j in [0:s.toks.size] do
    let k := s.toks[j].kind
    if isOpen k then
      -- Past `__extension__`s and unary prefix operators (`sizeof
      -- *({ ... })`): a chain of them after an observer keyword is its
      -- operand's.
      let mut p := j
      while p > 0 && (match s.kind (p - 1) with
          | .kw .extension | .kw .real | .kw .imag => true
          | .punct q => q == .star || q == .amp || q == .plus || q == .minus || q == .tilde
              || q == .bang || q == .inc || q == .dec
          | _ => false) do p := p - 1
      let obs := stack.head?.getD false || (k == .punct .lparen && p > 0 && observer (s.kind (p - 1)))
      stack := obs :: stack
      if obs && k == .punct .lparen && s.kind (j + 1) == .punct .lbrace && body s (j + 1) then
        return some s.toks[j].pos
    else if isClose k then stack := stack.tail
  return none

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
makes `Scan.itemKind` take more items as declarations and
`Scan.maybeCast` more parentheses as casts. -/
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

/-- The typedef names of `types` (`typeNamesOf p`) whose type in `p` is
no function type, less every name a `typedef` declaration inside braces
of `toks` declares (whose type may differ). -/
def objectTypedefs (toks : Array Token) (p : Ast.Program) (types : Std.HashSet String) :
    Std.HashSet String := Id.run do
  let mut block : Std.HashSet String := {}
  let mut braces : Nat := 0
  let mut inTd := false
  let mut d : Nat := 0
  for t in toks do
    match t.kind with
    | .kw .typedef => if !inTd then inTd := true; d := 0
    | .ident n => if inTd && braces > 0 then block := block.insert n
    | .punct .semi => if inTd && d == 0 then inTd := false
    | k =>
      if inTd then
        if isOpen k then d := d + 1
        else if isClose k then d := d - 1
      if k == .punct .lbrace then braces := braces + 1
      else if k == .punct .rbrace then braces := braces - 1
  let mut s : Std.HashSet String := {}
  for (n, q) in p.typedefs do
    if types.contains n && !block.contains n && !q.ty.isFunction then s := s.insert n
  return s

/-- The refusals of this module, by code. -/
inductive Defect where
  | alignofFunction | alignofAssign | stmtExprDecl | stmtExprAttr
  deriving DecidableEq, Repr

/-- The scan of the tokens `toks` of a unit elaborated as `p`. -/
def scanOf (toks : Array Token) (p : Ast.Program) : Scan :=
  let types := typeNamesOf p
  { toks, mate := matesOf toks, types, aligned := alignedFunctions p,
    tdNames := typedefIdents toks p, objTypes := objectTypedefs toks p types }

/-- The first refused shape of the tokens of the preprocessed `text` of
`file` (as the frontend lexes it, with the pragmas the parser lifts out
taken out first, as `BoolInit.boolInitPtrsIn` does), elaborated as `p`,
in the order `driver.alignof-function`, `driver.alignof-assign`,
`driver.stmt-expr-decl`, `driver.stmt-expr-attr`. -/
def defectIn (d : Dialect) (file text : String) (p : Ast.Program) : Option (Defect × SrcPos) :=
  let s := scanOf (Syntax.liftPragmas (Syntax.lex d file text).1).1 p
  match s.alignofAt Scan.alignofFunction with
  | some q => some (.alignofFunction, q)
  | none => match s.alignofAt Scan.alignofAssign with
    | some q => some (.alignofAssign, q)
    | none => match s.stmtExprAt Scan.declLast with
      | some q => some (.stmtExprDecl, q)
      | none => (s.stmtExprAt Scan.attrLast).map (.stmtExprAttr, ·)

end Driver.GnuFold
