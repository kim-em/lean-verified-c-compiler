/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Ast.Program

/-!
# Variable length arrays and `alloca`: helper definitions

The pieces of the semantics of variably modified types and
`__builtin_alloca` (docs/C-SEMANTICS.md, *Variable length arrays and
`alloca`*) that need only the frontend's AST: which array lengths are
evaluated at run time, the alignment of a variable length array's
block, and the embedder declaration of `__builtin_alloca`.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- An array length that is not an integer constant: a variable length
array (`variable b`, its length held by the hidden object `b`) or one of
unspecified size (`[*]`, in the parameter types of a function type): an
array type with one at any depth is variably modified (`runtimeArray`,
C17 6.7.6p3). Its compatibility with other lengths is `arrayLenCompat`'s. -/
def lenRuntime : ArrayLen → Bool
  | .variable _ | .unspecified => true
  | _ => false

/-- The operands of the expression nodes of variably modified types, in
order, all evaluated before the node: the run-time size of `sizeof`
(`vlaSizeof`); the two operands of pointer arithmetic on a pointer to
a variable length array (`vmPtrAdd`, `vmPtrDiff`), which are unsequenced
(C17 6.5p2, 6.5p3); and the left operand of `+=`, `-=` (with the right
one, unsequenced, 6.5.16p3), `++` or `--` on such a pointer
(`vmPtrCompoundAssign`, `vmPtrIncDec`). The element size of all but
`vlaSizeof` is evaluated after them (`vmStride`). `none` for every other
node (`kidsOf` has those). -/
def vmKids : ExprNode → Option (List Expr)
  | .vlaSizeof _ e => some [e]
  | .vmPtrAdd a b _ _ | .vmPtrDiff a b _ | .vmPtrCompoundAssign a b _ _ => some [a, b]
  | .vmPtrIncDec _ _ l _ => some [l]
  | _ => none

/-- The run-time element size of pointer arithmetic on a pointer to a
variable length array (`vmPtrAdd`, `vmPtrDiff`, and the arithmetic of
`vmPtrCompoundAssign` and `vmPtrIncDec`): the frontend's canonical size
expression, which reads the saved bounds of the pointee type. It is
evaluated once all the operands (`vmKids`) are (`Red.vmStride`,
`Red.vmCompoundStride`, `Red.vmIncDecStride`): an operand may save a bound the size reads
(`((int (*)[n])a)[1]`: the cast's type name saves a fresh bound inside
the pointer operand), and the size is a property of the operands' types,
which C17 6.5.6p8 applies to their values, not an operand of its own. -/
def vmStride : ExprNode → Option Expr
  | .vmPtrAdd _ _ sz _ | .vmPtrDiff _ _ sz | .vmPtrCompoundAssign _ _ sz _ | .vmPtrIncDec _ _ _ sz => some sz
  | _ => none

/-- The alignment of the block of a variable length array whose
declaration asks `al` (`Stmt.vlaAlloc`: its element type's alignment, or
a stronger explicit one, `_Alignas(32) int a[n]`), never lowered: at least 16 (System V AMD64 ABI
§3.1.2: "a C99 variable-length array variable always has alignment of
at least 16 bytes", as `localAlign` for fixed arrays of 16 bytes or
more). -/
def vlaAlign (al : Nat) : Nat := max al 16

/-- A variable length array of type `t` is defined with a
`const`-qualified type: the array or, at any depth of its dimensions, its
element type is `const` (C11 6.7.3p9: qualifying an array type
qualifies its element type; the frontend puts the qualifier on the
innermost element, as in `const int a[2][n]`). -/
def vlaConst : QualType → Bool
  | .mk (.array e _) q _ => q.const || vlaConst e
  | .mk _ q _ => q.const
  termination_by structural q => q

/-- The bytes of the block of a variable length array or an `alloca` of
`n` bytes: `n`, and one for `n = 0` (an array of zero-sized elements,
`alloca(0)`). **Model choice:** the block of a
request of no bytes still has a byte, so that its base is distinct
from that of every other block of positive size (the pointer is unique,
not only its provenance), and several such blocks never share an
address, which would make more candidates than the two `Mem.IntToPtr`
resolves. An integer round trip of its address can still be ambiguous
with the one-past address of an object ending there, as for any two
adjacent objects. The byte is indeterminate; an
access to it is defined, more than GCC promises. -/
def vlaBytes (n : Int) : Nat := max n.toNat 1

/-- The name of GCC's `__builtin_alloca`. -/
def allocaName : String := "__builtin_alloca"

/-- The declaration of `__builtin_alloca` as an embedder builtin
(lean-c-frontend `docs/INTERFACE.md`, *Embedder builtins*), with GCC's
prototype `void *__builtin_alloca(size_t)` (GCC manual, *Other
Builtins*): the frontend has no node of its own for it, and a unit
elaborated with this declaration has each call as a `builtin .embedder`
node, its argument converted to `size_t` as by assignment. -/
def allocaDecl : BuiltinDecl :=
  { name := allocaName, params := #[.typed (.int .ulong)], result := .typed (.pointer .void {}) }

/-- The alignment of the object `__builtin_alloca` allocates: GCC's
manual (*Other Builtins*) aligns it "on the default stack alignment
boundary for the target determined by the `__BIGGEST_ALIGNMENT__`
macro", which is 16 for the x86-64 baseline (`gcc -dM -E` without `-mavx`;
the compiler emits no AVX code, so the baseline is the target). -/
def allocaAlign : Nat := 16

/-- The builtin node named `nm` in unit `P` is `__builtin_alloca`: the
node is a call of the builtin of that name, and the declaration the
frontend elaborated it with, the first of the unit's embedder builtins
with that name (lean-c-frontend's lookup, `find?`), is `allocaDecl`. -/
def IsAlloca (P : Program) (nm : String) : Prop :=
  nm = allocaName ∧ P.builtins.find? (·.name == allocaName) = some allocaDecl

/-- `IsAlloca`, decided (`isAllocaCall_iff`). -/
def isAllocaCall (P : Program) (nm : String) : Bool :=
  nm == allocaName && decide (P.builtins.find? (·.name == allocaName) = some allocaDecl)

theorem isAllocaCall_iff (P : Program) (nm : String) : isAllocaCall P nm = true ↔ IsAlloca P nm := by
  simp only [isAllocaCall, IsAlloca, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

/-! ### Dynamic allocations

**Which units have a dynamic allocation**: the AST predicate
`hasDynAlloc`. A dynamic allocation is a statement `Stmt.vlaAlloc`
(the allocation of a variable length array's block: `Step.vlaAllocS`
starts evaluating its size, and `Step.vlaAllocV` allocates and binds the
block once that is evaluated, C17 6.2.4p7, 6.7.6.2p5) or a
call of `__builtin_alloca` in the form the semantics recognises
(`IsAlloca`, `Step.alloca`: an embedder builtin node named `allocaName`
in a unit elaborated with `allocaDecl`), anywhere in the unit: at any
depth of the statements of every function body (`functions` and the
inline definitions of `sharedFunctions`), in statement expressions,
compound literals' and declarations' initialisers, bound expressions,
`asm` operands, and in the static initialisers of `globals` and
`sharedGlobals` (the frontend's checker gives the latter none).

The driver's gate under `-fstack-clash-protection` (`CUnit.dynAllocGate`,
docs/DRIVER.md, *The rule*; docs/design/HARDENING.md
section 5, S2a) refuses a unit for which this holds, on every path that
compiles or replays one. Milestone 9's admission PR (7b) uses this same
definition as the no-dynamic-allocation premise of the C-level
statements, `Main.StackFrontierStatement` and `compileObj_stackProbed`,
which the gate establishes for every unit it lets through under the
flag. `emit_stackProbed` (and S1b2's `emit` corollary) quantifies over
an `Mx.Unit`, which has no C AST, so 7b gives it a machine-IR premise of
its own (no dynamic frame in the unit) and connects the two by a
lowering fact: a unit without a dynamic allocation lowers to one without
a dynamic frame. Milestone 9's 7c retargets the `alloca`
case to lean-c-frontend#365's own node for `__builtin_alloca` once the
frontend is repinned to it. -/

/-- The expression node is a call of `__builtin_alloca` that unit `P`'s
semantics allocates by (`IsAlloca`, `isAllocaCall_iff`). -/
def allocaNode (P : Program) : ExprNode → Bool
  | .builtin .embedder _ nm _ => isAllocaCall P nm
  | _ => false

mutual
/-- A dynamic allocation in the expression, at any depth (`hasDynAlloc`). -/
def Expr.hasDynAlloc (P : Program) : Expr → Bool
  | .mk n _ _ _ => allocaNode P n || ExprNode.kidsDynAlloc P n

/-- A dynamic allocation in the operands of the node, its arguments, a
compound literal's initialiser or a statement expression. -/
def ExprNode.kidsDynAlloc (P : Program) : ExprNode → Bool
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ | .labelAddr .. => false
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ => Expr.hasDynAlloc P e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
      Expr.hasDynAlloc P a || Expr.hasDynAlloc P b
  | .cond a b c | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .atomicCompareExchange a b c _ _ _ _ _
  | .vmPtrCompoundAssign a b c _ =>
      Expr.hasDynAlloc P a || Expr.hasDynAlloc P b || Expr.hasDynAlloc P c
  | .call g args _ _ => Expr.hasDynAlloc P g || Expr.argsDynAlloc P args
  | .builtin _ args _ _ => Expr.argsDynAlloc P args
  | .compoundLit _ steps => Expr.stepsDynAlloc P steps
  | .stmtExpr _ body v => Stmt.arrDynAlloc P body || Expr.optDynAlloc P v

def Expr.argsDynAlloc (P : Program) : Array Expr → Bool
  | ⟨es⟩ => Expr.listDynAlloc P es

def Expr.listDynAlloc (P : Program) : List Expr → Bool
  | [] => false
  | e :: es => Expr.hasDynAlloc P e || Expr.listDynAlloc P es

def Expr.optDynAlloc (P : Program) : Option Expr → Bool
  | none => false
  | some e => Expr.hasDynAlloc P e

def Expr.stepsDynAlloc (P : Program) : Array InitStep → Bool
  | ⟨st⟩ => Expr.stepListDynAlloc P st

def Expr.stepListDynAlloc (P : Program) : List InitStep → Bool
  | [] => false
  | .store _ e :: st => Expr.hasDynAlloc P e || Expr.stepListDynAlloc P st
  | _ :: st => Expr.stepListDynAlloc P st

/-- A dynamic allocation in the statement, at any depth: a `vlaAlloc`
statement, or one in its expressions or statements. -/
def Stmt.hasDynAlloc (P : Program) : Stmt → Bool
  | .vlaAlloc _ _ _ => true
  | .expr e => Expr.hasDynAlloc P e
  | .init _ steps => Expr.stepsDynAlloc P steps
  | .block _ body => Stmt.arrDynAlloc P body
  | .ite c t e => Expr.hasDynAlloc P c || Stmt.hasDynAlloc P t || Stmt.hasDynAlloc P e
  | .while c b | .switch c b => Expr.hasDynAlloc P c || Stmt.hasDynAlloc P b
  | .doWhile b c => Stmt.hasDynAlloc P b || Expr.hasDynAlloc P c
  | .for c st b _ => Expr.optDynAlloc P c || Expr.optDynAlloc P st || Stmt.hasDynAlloc P b
  | .case _ _ b | .default b | .label _ b => Stmt.hasDynAlloc P b
  | .ret e => Expr.optDynAlloc P e
  | .vlaBound _ e | .computedGoto e => Expr.hasDynAlloc P e
  | .vlaExit _ j => Stmt.hasDynAlloc P j
  | .asm _ outs ins => Expr.argsDynAlloc P outs || Expr.argsDynAlloc P ins
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => false

def Stmt.arrDynAlloc (P : Program) : Array Stmt → Bool
  | ⟨ss⟩ => Stmt.listDynAlloc P ss

def Stmt.listDynAlloc (P : Program) : List Stmt → Bool
  | [] => false
  | st :: ss => Stmt.hasDynAlloc P st || Stmt.listDynAlloc P ss
end

mutual
/-- A dynamic allocation in a static initialiser. The expressions in a
static initialiser are constant expressions or string literals (C17
6.7.9p4), and a constant expression contains no evaluated call (6.6p3);
an unevaluated one is allowed (6.6p3's exception:
`sizeof(__builtin_alloca(12))`, whose operand is not evaluated,
6.5.3.4p2), the containing expression still meeting 6.6p6-9. C does not
erase that operand: that the unit keeps no
allocation node for it is the frontend's (it folds the `sizeof`), and
that a checked unit has none here is the intake's. The case is covered
so that the predicate depends on neither. -/
def StaticInit.hasDynAlloc (P : Program) : StaticInit → Bool
  | .scalar e => Expr.hasDynAlloc P e
  | .array ⟨xs⟩ | .struct ⟨xs⟩ => StaticInit.listDynAlloc P xs
  | .union _ x => StaticInit.hasDynAlloc P x
  | .string _ | .zero => false

def StaticInit.listDynAlloc (P : Program) : List StaticInit → Bool
  | [] => false
  | x :: xs => StaticInit.hasDynAlloc P x || StaticInit.listDynAlloc P xs
end

/-- A dynamic allocation in the function's body, if it has one. -/
def FunctionDecl.hasDynAlloc (P : Program) (f : FunctionDecl) : Bool :=
  match f.body with
  | some b => Stmt.hasDynAlloc P b.body
  | none => false

/-- A dynamic allocation in the object's static initialiser, if it has one. -/
def GlobalVar.hasDynAlloc (P : Program) (g : GlobalVar) : Bool :=
  match g.init with
  | some i => StaticInit.hasDynAlloc P i.typed
  | none => false

/-- **The unit has a dynamic allocation** (the section's docstring): in
a body of `functions` or `sharedFunctions`, or a static initialiser of
`globals` or `sharedGlobals`. -/
def hasDynAlloc (P : Program) : Bool :=
  P.functions.toList.any (FunctionDecl.hasDynAlloc P) || P.sharedFunctions.toList.any (FunctionDecl.hasDynAlloc P) ||
    P.globals.toList.any (GlobalVar.hasDynAlloc P) || P.sharedGlobals.toList.any (GlobalVar.hasDynAlloc P)

end VerifiedCC.C
