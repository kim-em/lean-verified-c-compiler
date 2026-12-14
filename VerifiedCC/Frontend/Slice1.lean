/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import CFrontend.Ast.Program
import VerifiedCC.C.Program

/-!
# Frontend intake: the first slice

The first language slice (PLAN.md, milestone 3) is `int`, pointers,
functions, `if`/`while`, globals and calls to external functions;
milestone 4 adds `do`, `for`, `break` and `continue`. This
module decides whether an elaborated translation unit of
`lean-c-frontend` (`CFrontend.Ast.Program`, `docs/AST.md` of that
repository) lies in the slice, and otherwise says precisely why not.

The adapter is kept thin on purpose: the frontend's AST is not yet stable,
so this module only inspects it and builds nothing of its own beyond the
slice's types (`Ty`). `check` is a total, structurally recursive function,
and `InSlice1` is its decidable predicate: it is one of the named source
predicates of the totality theorem (PLAN.md, *The correctness theorems*),
and it can be checked independently of the compiler.

## The slice

The intake is cumulative (docs/design/SLICES.md): this predicate is the
first slice of milestone 3 widened by each language slice of milestone 4
in place, so that the main theorems keep one intake. The slices so far:
the first slice (milestone 3) and *all the integer types* (milestone 4).

* **Types.** The integer types `_Bool`, `char`, `signed char`, `unsigned char`,
  `short`, `unsigned short`, `int`, `unsigned int`, `long`, `unsigned
  long`, `long long` and `unsigned long long` (`intKindOk`, with the LP64
  sizes of the frontend's `Target.x86_64_linux`), and pointers to slice
  types (`int *`, `char **`, ...), all unqualified. Objects (globals and locals) may also be
  one-dimensional arrays of a fixed, positive number of elements of a
  slice type, as in the shared two-unit fixture's `int table[4]`.
  Function types are prototyped, not variadic, take slice types and
  return a slice type or `void`. Nothing else: not `__int128`
  or `unsigned __int128`, no
  `void *`, no multidimensional arrays or pointers to arrays, no
  structures, unions, enums, floating types or function pointers, and no
  `const`, `volatile` or `restrict`.
* **Globals.** Objects of slice object type with their natural alignment, any
  linkage and definition status, without thread storage and without symbol
  attributes (`section`, `alias`, `weak`, `visibility`, `used`). Their
  flattened initialisers consist of zero runs, 1-, 2-, 4- and 8-byte integers and
  addresses. These object types have no padding, so every byte of an
  initialised global is defined (the frontend's defined-bit mask, which
  `--emit=data` gives, is all ones) and the flattened items alone are its
  initial bytes. A 16-byte integer flattens to two 8-byte items; it is
  rejected by its type.
* **Functions.** Declared or defined with a slice function type, without
  symbol attributes and not `_Noreturn`. A definition is external or
  internal (not an inline definition only, which emits no symbol), not in
  the K&R style, without GNU `aligned(N)` on any of its declarations (the
  slice does not place code at a requested alignment), and its parameters
  and locals have slice types and their natural alignment.
* **Statements.** Expression statements, initialisations of locals
  (stores and zero initialisation, of the whole object or of an array
  element; not a GNU range designator whose value has side effects,
  which the frontend holds in a `__range.N` temporary: see `checkLocal`),
  blocks, `if`,
  `while`, `do`, `for` (its clause-1 declaration is a block around it, in
  the frontend's AST), `break`, `continue`, `return` and the null
  statement. Not `switch`, labels or `goto`.
* **Expressions.** Locals and globals; integer constants of the slice's
  integer types (with any suffix, and `sizeof`, which the frontend folds
  to an `unsigned long` constant); lvalue
  conversion, array-to-pointer decay, null pointer constants, `(void)`
  casts, conversions between integer types other than to `_Bool` (the
  integer promotions, the usual arithmetic conversions, conversion as if
  by assignment and casts, C17 6.3.1), conversion of an integer or a
  pointer to `_Bool` (`toBool`, 6.3.1.2) and conversions
  between identical slice types; the integer operators in a promoted
  type, signed or unsigned, of 32 or 64 bits (all arithmetic,
  bitwise and shift operators, negation, `~`, `!`, comparisons), pointer
  comparison, pointer plus or minus an integer (scaled by the element
  size), `&&`, `||`, `?:`, the
  comma operator, `*` and `&`, simple and compound assignment, `++` and
  `--` on integers other than `_Bool` and on pointers; and direct calls of a named function
  (the callee is the decayed designator of a function the unit declares).
  Not: floating, string or compound literals, member access, pointer
  subtraction (its type is `ptrdiff_t`), pointer–integer conversions,
  compound assignment or `++`/`--` of a `_Bool` (whose conversion back
  is to `_Bool`, not by `convInt` truncation; a later step), builtins,
  `va_arg` or statement expressions.

Only what the unit defines, and the declarations it uses, must be in the
slice: an unused declaration from a header (`printf`, say) is ignored, and
so is an unused definition with internal linkage from a system header
(`prune`, *Unused header definitions*).
-/

namespace VerifiedCC.Frontend.Slice1

open CFrontend CFrontend.Ast

/-! ## Diagnostics -/

/-- Why a translation unit is outside the slice. `id` is a stable
identifier (tests match it, never the text). -/
structure Rejection where
  id : String
  message : String
  loc : Option SrcPos := none
  deriving Repr, BEq, DecidableEq

/-- `file:line:col: error: message [id]`, the frontend's format. -/
def Rejection.render (r : Rejection) : String :=
  let at_ := match r.loc with
    | some p => toString p ++ ": "
    | none => ""
  s!"{at_}error: {r.message} [{r.id}]"

/-- The result of checking part of a program: rejections, and the global
symbols it refers to (whose declarations must then be in the slice too). -/
structure Result where
  rejections : Array Rejection := #[]
  refs : Array String := #[]

instance : Append Result := ⟨fun a b => ⟨a.rejections ++ b.rejections, a.refs ++ b.refs⟩⟩

def ok : Result := {}

def reject (id : String) (loc : SrcPos) (msg : String) : Result :=
  { rejections := #[{ id, message := msg, loc := some loc }] }

def refer (sym : String) : Result := { refs := #[sym] }

/-! ## Types -/

/-- The integer types of the slice (milestone 4, *all the integer
types*): every standard integer type of C17 6.2.5p4–p6, `_Bool`
included, and `char` (6.2.5p15), with their LP64 sizes
(docs/PROFILE.md, *Data model*). Not the extended types `__int128` and
`unsigned __int128`. A `_Bool` holds 0 or 1 (6.2.5p2); loading one whose
byte is another is undefined (6.2.6.1p5, the semantics' `.bool` chunk),
and a conversion to it is `toBool` (6.3.1.2), never a truncation
(`intToIntConv`). -/
def intKindOk : IntKind → Bool
  | .int128 | .uint128 => false
  | _ => true

/-- The slice's object types: the integer types of `intKindOk`, and
pointers to slice types. -/
inductive Ty where
  | int (k : IntKind)
  | ptr (t : Ty)
  deriving DecidableEq, Repr

/-- Size, and alignment, in bytes on x86-64 (the frontend's
`Target.x86_64_linux.intLayout`, never recomputed). -/
def Ty.size : Ty → Nat
  | .int k => (Target.x86_64_linux.intLayout k).size
  | .ptr _ => 8

def IntKind.show : IntKind → String
  | .bool => "_Bool" | .char => "char" | .schar => "signed char" | .uchar => "unsigned char"
  | .short => "short" | .ushort => "unsigned short" | .int => "int" | .uint => "unsigned int"
  | .long => "long" | .ulong => "unsigned long" | .llong => "long long"
  | .ullong => "unsigned long long" | .int128 => "__int128" | .uint128 => "unsigned __int128"

def Quals.show (q : Quals) : String :=
  (if q.const then "const " else "") ++ (if q.volatile then "volatile " else "") ++
    (if q.restrict then "restrict " else "")

mutual
/-- A type, spelt for diagnostics (in the order the parts are read, so
`int *const` is `const pointer to int`). -/
def CType.show : CType → String
  | .void => "void"
  | .int k => IntKind.show k
  | .enum _ => "an enumerated type"
  | .float .float => "float"
  | .float .double => "double"
  | .float _ => "long double"
  | .pointer q => "pointer to " ++ QualType.show q
  | .array q _ => "array of " ++ QualType.show q
  | .function _ => "a function type"
  | .composite _ => "a structure or union type"
  | .nullptr => "nullptr_t"

def QualType.show : QualType → String
  | .mk t q _ => Quals.show q ++ CType.show t
end

mutual
/-- The slice type of an unqualified `CType`, if it has one. -/
def CType.slice? : CType → Option Ty
  | .int k => if intKindOk k then some (.int k) else none
  | .pointer q => (QualType.slice? q).map .ptr
  | _ => none

/-- The slice type of a qualified type: unqualified, and a slice type. -/
def QualType.slice? : QualType → Option Ty
  | .mk t q _ => if q.isNone then CType.slice? t else none
end

/-- The object types of the slice: a slice type, or a one-dimensional
array of a positive, fixed number of elements of a slice type (the
frontend keeps an array's qualifiers on its element type). The result is
the element type and the number of elements (`1` for a scalar). -/
def QualType.object? : QualType → Option (Ty × Nat)
  | .mk (.array e (.fixed n)) q _ =>
    if q.isNone && n > 0 then (QualType.slice? e).map (·, n) else none
  | t => (QualType.slice? t).map (·, 1)

/-- The type is `void`, unqualified. -/
def isVoidTy : QualType → Bool
  | .mk .void q _ => q.isNone
  | _ => false

/-- Check that `q` is a slice type, for `what`. -/
def checkTy (loc : SrcPos) (what : String) (q : QualType) : Result :=
  match QualType.slice? q with
  | some _ => ok
  | none => reject "slice1.type" loc
      s!"{what} has type '{QualType.show q}', outside the slice (only the integer types other than __int128, and pointers to slice types, unqualified)"

/-- Check that `q` is an object type of the slice, for `what`. -/
def checkObjTy (loc : SrcPos) (what : String) (q : QualType) : Result :=
  match QualType.object? q with
  | some _ => ok
  | none => reject "slice1.type" loc
      s!"{what} has type '{QualType.show q}', outside the slice (only the integer types other than __int128, pointers to slice types and one-dimensional arrays of them, unqualified)"

/-- Check a function type: prototyped, not variadic, slice parameters and
a slice or `void` result. -/
def checkFunType (loc : SrcPos) (name : String) (f : FunType) : Result :=
  (if f.prototyped then ok else
    reject "slice1.function" loc s!"function '{name}' has no prototype; the first slice needs prototypes") ++
  (if f.variadic then
    reject "slice1.function" loc s!"function '{name}' is variadic; varargs are a later slice" else ok) ++
  (if isVoidTy f.ret then ok else checkTy loc s!"the result of '{name}'" f.ret) ++
  f.params.foldl (fun acc q => acc ++ checkTy loc s!"a parameter of '{name}'" q) ok

/-! ## Expressions and statements -/

/-- The conversions between identical slice types (`int` to `int`, or a
pointer type to itself): value-preserving no-ops. -/
def identityConv (src dst : QualType) : Bool :=
  match QualType.slice? src, QualType.slice? dst with
  | some a, some b => a == b
  | _, _ => false

/-- A conversion between two integer types of the slice (C17 6.3.1.1,
6.3.1.3): the integer promotions, the usual arithmetic conversions,
conversion as if by assignment, argument conversions and casts. Not to
`_Bool`: a conversion to it compares with 0 (6.3.1.2), which the
frontend makes a `toBool` conversion (`toBoolConv`). -/
def intToIntConv (src dst : QualType) : Bool :=
  match QualType.slice? src, QualType.slice? dst with
  | some (.int _), some (.int k) => k != .bool
  | _, _ => false

/-- A conversion of a scalar of the slice, an integer or a pointer, to
`_Bool` (C17 6.3.1.2: 0 if the value compares equal to 0, else 1). -/
def toBoolConv (src dst : QualType) : Bool :=
  (QualType.slice? src).isSome && QualType.slice? dst == some (.int .bool)

def ConvKind.show : ConvKind → String
  | .intPromotion => "integer promotion" | .usualArith => "usual arithmetic conversion"
  | .lvalue => "lvalue conversion" | .arrayDecay => "array-to-pointer decay"
  | .functionDecay => "function-to-pointer decay" | .toBool => "conversion to _Bool"
  | .nullToPointer => "null pointer constant" | .pointerToInt => "pointer-to-integer conversion"
  | .intToPointer => "integer-to-pointer conversion"
  | .pointerToPointer => "conversion between different pointer types"
  | .defaultArgPromotion => "default argument promotion" | .assign => "conversion as if by assignment"
  | .cast => "cast" | .toVoid => "cast to void"

/-- The arithmetic of the slice: integer arithmetic in a promoted type
(C17 6.3.1.1p2: `int`, `unsigned int`, or a 64-bit `long`, `unsigned
long`, `long long` or `unsigned long long`), 32 or 64 bits, signed or
unsigned. -/
def intKind : ArithKind → Bool
  | .signed 32 | .signed 64 | .unsigned 32 | .unsigned 64 => true
  | _ => false

def cmpKind : CmpKind → Bool
  | .signed 32 | .signed 64 | .unsigned 32 | .unsigned 64 | .pointer => true
  | _ => false

/-- An integer type of the slice. -/
def isIntTy (q : QualType) : Bool :=
  match QualType.slice? q with
  | some (.int _) => true
  | _ => false

/-- Not `_Bool`. -/
def notBoolTy (q : QualType) : Bool := QualType.slice? q != some (.int .bool)

/-- The conversion kinds of a compound assignment on an integer (computed
in a promoted integer type), all of which are then integer-to-integer. -/
def convOk : ConvKind → Bool
  | .intPromotion | .usualArith | .assign | .cast => true
  | _ => false

/-- What an expression node is, for diagnostics. -/
def ExprNode.what : ExprNode → String
  | .var _ => "a variable" | .intConst _ => "an integer constant"
  | .floatConst _ => "a floating constant" | .stringLit _ => "a string literal"
  | .conv k _ => s!"the {ConvKind.show k}" | .unary _ _ _ => "a unary operator" | .logNot _ => "'!'"
  | .arith _ _ _ _ => "an arithmetic operator" | .cmp _ _ _ _ => "a comparison"
  | .ptrAdd _ _ _ _ => "pointer arithmetic" | .ptrDiff _ _ _ => "pointer subtraction"
  | .logAnd _ _ => "'&&'" | .logOr _ _ => "'||'" | .cond _ _ _ => "'?:'" | .comma _ _ => "','"
  | .deref _ => "'*'" | .addrOf _ => "'&'" | .member _ _ _ => "member access"
  | .bitField _ _ _ => "a bit-field access" | .assign _ _ => "an assignment"
  | .compoundAssign .. => "a compound assignment" | .ptrCompoundAssign .. => "a compound assignment"
  | .incDec .. => "'++' or '--'" | .ptrIncDec .. => "'++' or '--'" | .call _ _ _ => "a call"
  | .builtin _ _ => "a builtin" | .vaArg _ => "va_arg" | .compoundLit _ _ => "a compound literal"
  | .stmtExpr _ _ _ => "a statement expression"

/-- The conversions of the slice, to type `dst`: lvalue conversion, null
pointer constants, casts to `void`, conversions between integer types
(not to `_Bool`) and between identical slice types, and conversions of a
scalar to `_Bool`. A function designator decays only as a callee
(`checkCallee`), so its decay is rejected here. -/
def checkConv (loc : SrcPos) (k : ConvKind) (src dst : QualType) : Result :=
  match k with
  | .lvalue | .nullToPointer | .toVoid => ok
  | .intPromotion | .usualArith | .assign | .cast | .defaultArgPromotion | .pointerToPointer =>
    if (identityConv src dst && notBoolTy dst) || (k != .pointerToPointer && intToIntConv src dst) then ok else
      reject "slice1.conv" loc
        s!"a {ConvKind.show k} from '{QualType.show src}' to '{QualType.show dst}' is outside the slice (only conversions between integer types, not to _Bool, and between identical slice types)"
  | .arrayDecay =>
    -- The operand is a variable of array type (`checkExpr` checks it), and
    -- the result a pointer to its element.
    match QualType.object?  src, QualType.slice? dst with
    | some (e, _), some (.ptr e') => if e == e' then ok else
        reject "slice1.conv" loc "an array-to-pointer decay to another type"
    | _, _ => reject "slice1.conv" loc
        s!"an array-to-pointer decay of '{QualType.show src}' is outside the first slice"
  | .toBool =>
    if toBoolConv src dst then ok else
      reject "slice1.conv" loc
        s!"a conversion to _Bool from '{QualType.show src}' to '{QualType.show dst}' is outside the slice (only from an integer or pointer type of the slice to _Bool)"
  | .functionDecay | .pointerToInt | .intToPointer =>
    reject "slice1.conv" loc s!"a {ConvKind.show k} is outside the first slice"

/-- The expression forms outside the slice whatever their operands, with
the reason. A string literal is reported as such also under its decay. -/
def ExprNode.forbidden? : ExprNode → Option String
  | .floatConst _ => some "floating constants are outside the first slice"
  | .stringLit _ | .conv .arrayDecay (.mk (.stringLit _) _ _ _) =>
    some "string literals are outside the first slice"
  | .ptrDiff _ _ _ => some "pointer subtraction (of type ptrdiff_t) is outside the first slice"
  | .member _ _ _ | .bitField _ _ _ => some "structure and union members are outside the first slice"
  | .builtin _ _ => some "builtins are outside the first slice"
  | .vaArg _ => some "va_arg is outside the first slice"
  | .compoundLit _ _ => some "compound literals are outside the first slice"
  | .stmtExpr _ _ _ => some "statement expressions are outside the first slice"
  | _ => none

mutual
/-- Check an expression: its form is in the slice (`ExprNode.forbidden?`),
its type is a slice type or `void` (or, for a variable, an object type of
the slice), and its operands are in the slice. An expression of a form or
type outside the slice is reported once, without its operands. -/
def checkExpr : Expr → Result
  | .mk node ty _ loc =>
    match ExprNode.forbidden? node with
    | some msg => reject "slice1.expr" loc msg
    | none =>
      match node with
      | .var _ => checkObjTy loc (ExprNode.what node) ty ++ checkNode loc ty node
      | _ =>
        if isVoidTy ty || (QualType.slice? ty).isSome then checkNode loc ty node
        else checkTy loc (ExprNode.what node) ty

def checkNode (loc : SrcPos) (ty : QualType) : ExprNode → Result
  | .var (.local _) => ok
  | .var (.global s) => refer s
  | .intConst _ => ok
  | .conv k e => checkConv loc k e.ty ty ++ checkExpr e
  | .unary _ k e =>
    (if intKind k then ok else reject "slice1.expr" loc "a unary operator outside integer arithmetic") ++
      checkExpr e
  | .logNot e => checkExpr e
  | .arith _ k a b =>
    (if intKind k then ok else reject "slice1.expr" loc "an arithmetic operator outside integer arithmetic") ++
      checkExpr a ++ checkExpr b
  | .cmp _ k a b =>
    (if cmpKind k then ok else reject "slice1.expr" loc "a comparison outside integer and pointer comparison") ++
      checkExpr a ++ checkExpr b
  | .ptrAdd p i _ _ => checkExpr p ++ checkExpr i
  | .logAnd a b | .logOr a b | .comma a b | .assign a b => checkExpr a ++ checkExpr b
  | .cond c a b => checkExpr c ++ checkExpr a ++ checkExpr b
  | .deref e | .addrOf e => checkExpr e
  | .compoundAssign _ k a b ct c₁ c₂ =>
    (if intKind k && isIntTy ct && convOk c₁ && convOk c₂ then ok else
      reject "slice1.expr" loc "a compound assignment outside integer arithmetic") ++
    (if notBoolTy a.ty then ok else
      reject "slice1.expr" loc "a compound assignment to a _Bool is outside the slice") ++
      checkExpr a ++ checkExpr b
  | .ptrCompoundAssign a i _ _ => checkExpr a ++ checkExpr i
  | .incDec _ _ a k ct =>
    (if intKind k && isIntTy ct then ok else
      reject "slice1.expr" loc "'++' or '--' outside integer arithmetic") ++
    (if notBoolTy a.ty then ok else
      reject "slice1.expr" loc "'++' or '--' of a _Bool is outside the slice") ++ checkExpr a
  | .ptrIncDec _ _ a _ => checkExpr a
  | .call fn args fty => checkCallee loc fn fty ++ checkArgs args
  -- Rejected by `checkExpr` (`ExprNode.forbidden?`).
  | .floatConst _ | .stringLit _ | .ptrDiff _ _ _ | .member _ _ _ | .bitField _ _ _
  | .builtin _ _ | .vaArg _ | .compoundLit _ _ | .stmtExpr _ _ _ => ok

/-- The callee of a call: the decayed designator of a named function,
called through a function type of the slice. -/
def checkCallee (loc : SrcPos) (fn : Expr) (fty : FunType) : Result :=
  match fn with
  | .mk (.conv .functionDecay (.mk (.var (.global f)) _ _ _)) _ _ _ => refer f ++ checkFunType loc f fty
  | _ => reject "slice1.expr" loc "only direct calls of a named function are in the first slice"

def checkArgs : Array Expr → Result
  | ⟨es⟩ => checkExprList es

def checkExprList : List Expr → Result
  | [] => ok
  | e :: es => checkExpr e ++ checkExprList es
end

/-! ## Statements -/

/-- The subobjects the slice initialises: the whole object, or an element
of an array. -/
def pathOk : Array SubobjectStep → Bool
  | #[] | #[.element _] => true
  | _ => false

/-- An initialisation step of a local: a store into, or the zero
initialisation of, the whole object or an element of an array. -/
def checkInitStep (loc : SrcPos) : InitStep → Result
  | .store path v =>
    (if pathOk path then ok else
      reject "slice1.init" v.loc "an initialiser of this subobject is outside the first slice") ++
      checkExpr v
  | .zero path =>
    if pathOk path then ok else
      reject "slice1.init" loc "an initialiser of this subobject is outside the first slice"
  | .string _ _ _ => reject "slice1.init" loc "string initialisers are outside the first slice"

/-- The position of a statement's first expression, if it has one at its
top: the best position for a rejection of the statement, or of the
statements that follow it, which carry none of their own. -/
def Stmt.loc? : Stmt → Option SrcPos
  | .expr e | .ite e _ _ | .while e _ | .doWhile _ e | .switch e _ | .ret (some e) => some e.loc
  | .for (some e) _ _ => some e.loc
  | .init _ steps => match (steps[0]? : Option InitStep) with
    | some (.store _ v) => some v.loc
    | _ => none
  | _ => none

mutual
/-- Check a statement; `loc` is the position of the closest statement
before it that has one. -/
def checkStmt (loc : SrcPos) : Stmt → Result
  | .expr e => checkExpr e
  | .init _ steps => steps.foldl (fun acc st => acc ++ checkInitStep loc st) ok
  | .block _ body => checkStmts loc body
  | .ite c t e => checkExpr c ++ checkStmt c.loc t ++ checkStmt c.loc e
  | .while c b => checkExpr c ++ checkStmt c.loc b
  | .ret (some e) => checkExpr e
  | .ret none | .null => ok
  | .doWhile b c => checkStmt loc b ++ checkExpr c
  | .for c st b =>
    (match c with
      | some c => checkExpr c
      | none => ok) ++
    (match st with
      | some e => checkExpr e
      | none => ok) ++ checkStmt loc b
  | .switch e _ => reject "slice1.stmt" e.loc "switch statements are a later slice"
  | .case _ _ _ | .default _ => reject "slice1.stmt" loc "case labels are a later slice"
  | .label n _ => reject "slice1.stmt" loc s!"the label '{n}' is outside the first slice (labels and goto are a later slice)"
  | .goto n => reject "slice1.stmt" loc s!"'goto {n}' is outside the first slice (labels and goto are a later slice)"
  | .break | .continue => ok

def checkStmts (loc : SrcPos) : Array Stmt → Result
  | ⟨ss⟩ => checkStmtList loc ss

def checkStmtList (loc : SrcPos) : List Stmt → Result
  | [] => ok
  | st :: ss =>
    let loc' := (Stmt.loc? st).getD loc
    checkStmt loc' st ++ checkStmtList loc' ss
end

/-! ## Declarations -/

/-- An object has the alignment of its element type, or, for an array of
at least 16 bytes, 16 (which GCC gives such arrays, and so does the
frontend, System V AMD64 ABI §3.1.2): no `_Alignas` or `aligned` beyond
it. -/
def checkAlign (loc : SrcPos) (what : String) (q : QualType) (align : Nat) : Result :=
  match QualType.object? q with
  | some (t, n) =>
    if align == t.size || (n > 1 && t.size * n ≥ 16 && align == 16) then ok else
      reject "slice1.align" loc s!"{what} has alignment {align}; explicit alignment is outside the first slice"
  | none => ok

def checkAttrs (loc : SrcPos) (what : String) (a : SymbolAttrs) : Result :=
  if a == {} then ok else
    reject "slice1.attribute" loc
      s!"{what} has symbol attributes (section, alias, weak, visibility or used), outside the first slice"

/-- The data items of the slice's static initialisers. -/
def DataItem.inSlice : DataItem → Bool
  | .zeros _ | .addr _ _ => true
  | .int w _ => w == 1 || w == 2 || w == 4 || w == 8
  | .float32 _ | .float64 _ => false

def DataItem.refs : DataItem → Result
  | .addr s _ => refer s
  | _ => ok

mutual
/-- The typed static initialiser the frontend keeps beside the flattened
bytes (PR 10, second review): its scalar expressions are checked like an
automatic initialiser's (`checkExpr`), so a conversion or form outside the
slice is rejected even when its value flattens to allowed bytes (`int *p =
(int *)1;` is an eight-byte integer). Strings, structures and unions are
outside the slice. -/
def checkStaticInit (loc : SrcPos) : StaticInit → Result
  | .scalar e => checkExpr e
  | .array ⟨is⟩ => checkStaticInits loc is
  | .zero => ok
  | .string _ => reject "slice1.init" loc "string initialisers are outside the first slice"
  | .struct _ | .union _ _ =>
    reject "slice1.init" loc "structure and union initialisers are outside the first slice"

def checkStaticInits (loc : SrcPos) : List StaticInit → Result
  | [] => ok
  | i :: is => checkStaticInit loc i ++ checkStaticInits loc is
end

def checkGlobal (g : GlobalVar) : Result :=
  let what := s!"the global '{g.name}'"
  checkObjTy g.loc what g.type ++ checkAlign g.loc what g.type g.align ++ checkAttrs g.loc what g.attrs ++
  (if g.threadLocal then
    reject "slice1.global" g.loc s!"{what} is thread-local; thread-local storage is a later slice" else ok) ++
  (match g.init with
    | none => ok
    | some i =>
      let typed := checkStaticInit g.loc i.typed
      typed ++
      (if !typed.rejections.isEmpty || i.flat.all DataItem.inSlice then ok else
        reject "slice1.init" g.loc s!"the initialiser of {what} is outside the first slice") ++
      i.flat.foldl (fun acc d => acc ++ DataItem.refs d) ok)

/-- The frontend's temporary for the shared value of a GNU range
designator (`[lo ... hi] = x` with side effects in `x`, `docs/AST.md` of
lean-c-frontend, *Initialisers*): an unnamed automatic object (no source
name) `__range.N`. Its name contains a `.`, which no C identifier does, so
no object the program declares is taken for one (a user's shadowed
`__range` is also renamed `__range.N`, but keeps its source name). -/
def isRangeTemp (v : LocalVar) : Bool :=
  v.source.isEmpty && v.name.startsWith "__range."

def checkLocal (fn : String) (v : LocalVar) : Result :=
  let what := s!"'{if v.source.isEmpty then v.name else v.source}' in '{fn}'"
  -- The first store of the range assigns the temporary and the later ones
  -- read it, but the semantics may perform an initialiser's stores in any
  -- order (`Step.initStore`), so a read could come before the assignment
  -- (Codex review of PR 15, round 1). A later slice can sequence the
  -- assigning store first (docs/C-SEMANTICS.md, *Known imprecisions*).
  (if isRangeTemp v then
    reject "slice1.range" v.loc
      s!"a GNU range designator whose value has side effects (held in '{v.name}' in '{fn}') is outside the first slice"
   else ok) ++
  checkObjTy v.loc what v.type ++ checkAlign v.loc what v.type v.align

def checkFunction (f : FunctionDecl) : Result :=
  let what := s!"the function '{f.name}'"
  checkFunType f.loc f.name f.type ++ checkAttrs f.loc what f.attrs ++
  (if f.noreturn then reject "slice1.function" f.loc s!"{what} is _Noreturn, outside the first slice" else ok) ++
  -- `aligned(N)` on any declaration of the function (the frontend keeps the
  -- largest): the slice does not place code at a requested alignment.
  (match f.body, f.align with
    | some _, some n => reject "slice1.align" f.loc
        s!"{what} has the code alignment {n} (aligned); function alignment is outside the first slice"
    | _, _ => ok) ++
  (if f.definition == .inlineOnly then
    reject "slice1.function" f.loc
      s!"{what} has an inline definition only (no symbol is emitted for it), outside the first slice"
   else ok) ++
  match f.body with
  | none => ok
  | some b =>
    (if b.knr then reject "slice1.function" f.loc s!"{what} has a K&R definition, outside the first slice"
     else ok) ++
    b.params.foldl (fun acc p => acc ++ checkLocal f.name p.var ++
      -- C converts an argument to a `_Bool` parameter at entry (`C.entryVal`),
      -- which the proof does not yet follow (`Typed1.func`).
      (if notBoolTy p.var.type then ok else
        reject "slice1.type" p.var.loc s!"a _Bool parameter of {what} is outside the slice") ++
      -- They differ only in a K&R definition, rejected above.
      (if QualType.slice? p.incoming == QualType.slice? p.var.type then ok else
        reject "slice1.function" p.var.loc s!"a parameter of {what} is passed with another type")) ok ++
    b.locals.foldl (fun acc v => acc ++ checkLocal f.name v) ok ++
    checkStmt f.loc b.body

/-- A function with internal linkage that the unit declares, does not
define (`static int f(void);` and no definition) and uses (`used`, the
unit's `C.usedSyms`). C17 6.9p3 allows such a declaration only when the
function is not used, and GCC warns of it ("declared 'static' but never
defined"). The slice rejects a used one: its symbol would be a
declaration of the lowered unit that no unit can define, which the back
end's placement of symbols has no case for. An unused one is accepted
(PR 21's third review): the lowering keeps a body-less declaration only
when `C.usedSyms` has it (`Lower.unit`), so it takes no part in the
program. The frontend gives one declaration per symbol, with the body of
its definition if any, so a prototype followed by its definition is one
defined function; a header definition `prune` removes takes its prototype
with it. A used function without a body whose linkage is not external is
rejected the same way, whatever its `definition` field says: a function
has internal or external linkage (C17 6.2.2p3, p5), so the frontend never
gives one with no linkage, but the AST admits it, and its symbol would be
internal (`Lower.refOf`) with no definition to call. -/
def checkStaticDecl (used : List String) (f : FunctionDecl) : Result :=
  if f.linkage != .external && f.body.isNone && used.contains f.symbol then
    reject "slice1.static" f.loc
      s!"the function '{f.name}' is declared static and never defined (C17 6.9p3), outside the first slice"
  else ok

/-! ## Programs -/

/-- The target the slice is compiled for, by the frontend's name. -/
def targetName : String := "x86_64-linux"

/-- Every reason the translation unit is outside the first slice, in the
order of the unit's globals and functions. Definitions are checked whole;
a declaration only when the unit refers to it, and a function with
internal linkage that the unit uses must be defined (`checkStaticDecl`). -/
def check (p : Program) : Array Rejection :=
  let tgtMsg := s!"the program was elaborated for '{p.target}', not '{targetName}'"
  let tgt : Result := if p.target == targetName then ok else
    { rejections := #[{ id := "slice1.target", message := tgtMsg }] }
  let defs : Result :=
    p.globals.foldl (fun acc g => if g.status == .declaration then acc else acc ++ checkGlobal g) ok ++
    p.functions.foldl (fun acc f =>
      if f.body.isSome || f.definition != .none then acc ++ checkFunction f else acc) ok ++
    p.functions.foldl (fun acc f => acc ++ checkStaticDecl (C.usedSyms p) f) ok
  let used (s : String) : Bool := defs.refs.contains s
  let decls : Result :=
    p.globals.foldl (fun acc g =>
      if g.status == .declaration && used g.symbol then acc ++ checkGlobal g else acc) ok ++
    p.functions.foldl (fun acc f =>
      if f.body.isNone && f.definition == .none && used f.symbol then acc ++ checkFunction f else acc) ok
  tgt.rejections ++ defs.rejections ++ decls.rejections

/-- **The first slice**, as a source predicate: `check` finds nothing. -/
def InSlice1 (p : Program) : Prop := (check p).isEmpty = true

instance (p : Program) : Decidable (InSlice1 p) := inferInstanceAs (Decidable (_ = true))

/-! ## Unused header definitions

A system header may define functions and objects with internal linkage:
lean-c-frontend's own `<math.h>` defines `static inline` helpers on
`float` and `double` (`__lean_cfront_fpclassifyf`, ...) for the
classification macros. A unit that includes the header but uses none of
them is otherwise in the slice. The intake therefore removes such a
definition when nothing the unit keeps refers to it (`prune`), and then
checks the rest (`check`): a use of a helper, through a macro or
directly, keeps it, and it is checked whole like any other definition.

The provenance is the frontend's: the files that the preprocessor's line
markers flag as system headers (flag 3, `CFrontend.FrontendResult.systemFiles`).
These are the host's headers and the frontend's own, which it puts on the
`-isystem` path; a user file is one only with `#pragma GCC system_header`.
The pruned unit, not the elaborated one, is the unit of the slice predicate
and the one compiled (`intake`), so the two cannot differ. Removing a
definition with internal linkage that nothing kept refers to does not
change the program's behaviour: no other unit can name it (C11 6.2.2p3),
and no kept definition does. -/

/-- The global symbols a definition refers to, as for the symbols of a
linked program (`VerifiedCC.C.usedSyms`): in a function's body, and as
addresses in an object's initialiser. -/
def funRefs (f : FunctionDecl) : List String :=
  match f.body with
  | some b => VerifiedCC.C.stmtRefs b.body
  | none => []

def globalRefs (g : GlobalVar) : List String :=
  if g.status = .declaration then [] else match g.init with
    | some i => i.flat.toList.filterMap fun
      | .addr s _ => some s
      | _ => none
    | none => []

/-- The candidates of `prune`: definitions without external linkage from
a system header (`sys` holds of its file). -/
def funPrunable (sys : String → Bool) (f : FunctionDecl) : Bool :=
  f.body.isSome && f.linkage != .external && sys f.loc.file

def globalPrunable (sys : String → Bool) (g : GlobalVar) : Bool :=
  g.status != .declaration && g.linkage != .external && sys g.loc.file

/-- The symbols of the candidates `cs` (symbol and references) reachable
from the references `refs`. -/
def reachable (cs : List (String × List String)) (refs : List String) : List String :=
  let hit := cs.filter fun c => refs.contains c.1
  let rest := cs.filter fun c => !refs.contains c.1
  if h : hit = [] then [] else
    have : rest.length < cs.length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil hit h
      obtain ⟨hm, hr⟩ := List.mem_filter.mp hc
      exact ⟨c, hm, by rw [hr]; decide⟩
    hit.map (·.1) ++ reachable rest (hit.flatMap (·.2))
termination_by cs.length
decreasing_by exact this

/-- `p` without the definitions from system headers with internal (or no)
linkage that no definition it keeps refers to, directly or through other
such definitions. -/
def prune (sys : String → Bool) (p : Program) : Program :=
  let roots := (p.functions.toList.filter (!funPrunable sys ·)).flatMap funRefs ++
    (p.globals.toList.filter (!globalPrunable sys ·)).flatMap globalRefs
  let cs := (p.functions.toList.filter (funPrunable sys)).map (fun f => (f.symbol, funRefs f)) ++
    (p.globals.toList.filter (globalPrunable sys)).map (fun g => (g.symbol, globalRefs g))
  let kept := reachable cs roots
  { p with
    functions := p.functions.filter fun f => !funPrunable sys f || kept.contains f.symbol
    globals := p.globals.filter fun g => !globalPrunable sys g || kept.contains g.symbol }

/-- The intake of an elaborated unit whose system headers are the files of
`sys`: the unit to compile (`prune`), and why it is outside the first
slice (`check` of that same unit). -/
def intake (sys : String → Bool) (p : Program) : Program × Array Rejection :=
  let q := prune sys p
  (q, check q)

end VerifiedCC.Frontend.Slice1
