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

end VerifiedCC.C
