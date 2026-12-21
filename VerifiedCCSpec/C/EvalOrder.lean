/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Program

/-!
# Evaluation order: deferred stores and early reads (helpers)

The syntactic side of the rules `Red.defer`, `Red.pendFire`,
`Red.pendLift`, `Red.pendLiftSeqd`, `Red.compoundRead` and
`Red.compoundHeld` (docs/C-SEMANTICS.md, *Deferred stores and early
reads*). C17 leaves open when the side effect of an assignment or of
`++`/`--` is made, as long as it comes after the value computations of
its operands (6.5.16p3, 6.5.2.4p2) and before the next sequence point
(5.1.2.3p3); and when a compound assignment reads its left operand, as
long as that comes after the evaluation of the left operand and after
any call in the right one (6.5.16.2p3, 6.5.2.2p10).
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

mutual
/-- The expression evaluates no builtin, statement expression or atomic
operation, and no call (nor `__builtin_alloca`, which is sequenced as
one, `IsAlloca`) unless `calls`: a node outside a small set of
operators (and calls and compound literals, whose initialisers are
checked) is taken as one (conservatively). A compound assignment's early read
(`Red.compoundRead`) needs its right operand to have none left: the
read is part of the compound's operation, which comes after any call in
the right operand that is made, and after its builtins, which act as
callees (C17 6.5.16.2p3, 6.5.2.2p10). The read may be made before a call
it may still reach (`calls`): when the call is ready the read is given
up (`Red.compoundDrop`). A failing early read is undefined
(`RedUB.earlyRead`) only with no call left (not `calls`): with one, the
read comes after it, if it is made. -/
def exprEarlyOk (calls : Bool) : Ast.Expr → Bool
  | .mk n _ _ _ => nodeEarlyOk calls n

/-- `exprEarlyOk` of a node. -/
def nodeEarlyOk (calls : Bool) : ExprNode → Bool
  | .var _ | .intConst _ | .floatConst _ | .stringLit _ | .sizeofType .. | .alignofType .. => true
  -- A label's address reads nothing; outside the slice (`slice.label-address`).
  | .labelAddr .. => true
  | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ => exprEarlyOk calls e
  -- Complex types: a complex constant has no effect, and a part
  -- (`__real__`, `__imag__`) is as its operand (docs/C-SEMANTICS.md,
  -- *Complex types*).
  | .complexConst .. => true
  | .complexPart _ e => exprEarlyOk calls e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ => exprEarlyOk calls a && exprEarlyOk calls b
  | .cond a b c => exprEarlyOk calls a && exprEarlyOk calls b && exprEarlyOk calls c
  | .vlaSizeof _ e => exprEarlyOk calls e
  | .vmPtrAdd a b sz _ | .vmPtrDiff a b sz | .vmPtrCompoundAssign a b sz _ =>
      exprEarlyOk calls a && exprEarlyOk calls b && exprEarlyOk calls sz
  | .vmPtrIncDec _ _ a sz | .vlaBoundExpr _ a sz => exprEarlyOk calls a && exprEarlyOk calls sz
  | .call f ⟨args⟩ _ _ => calls && exprEarlyOk calls f && exprListEarlyOk calls args
  -- `__builtin_alloca` (`IsAlloca`, `Step.alloca`) is sequenced as a
  -- call (C17 6.5.2.2p10): allowed only with `calls`, so an untaken arm
  -- holding one does not forbid a defined early read.
  | .builtin (.alloca none none) ⟨args⟩ _ _ => calls && exprListEarlyOk calls args
  | .compoundLit _ ⟨steps⟩ => initEarlyOk calls steps
  | _ => false

/-- `exprEarlyOk` of every element. -/
def exprListEarlyOk (calls : Bool) : List Ast.Expr → Bool
  | [] => true
  | e :: es => exprEarlyOk calls e && exprListEarlyOk calls es

/-- `exprEarlyOk` of the values a compound literal's initialiser stores. -/
def initEarlyOk (calls : Bool) : List InitStep → Bool
  | [] => true
  | .store _ e :: steps => exprEarlyOk calls e && initEarlyOk calls steps
  | _ :: steps => initEarlyOk calls steps
end

/-- The designator of a node whose step stores to a scalar object it
designates (`Red.defer`): a simple or compound assignment, GNU `i += p`,
`++` or `--`, on a pointer to a variable length array too. -/
def storeLhs : ExprNode → Option Ast.Expr
  | .assign l _ | .compoundAssign _ _ l _ _ _ _ _ | .ptrCompoundAssign l _ _ _ | .intPtrAddAssign l _ _ _
  | .incDec _ _ l _ _ _ | .ptrIncDec _ _ l _ | .vmPtrCompoundAssign l _ _ _ | .vmPtrIncDec _ _ l _ => some l
  | _ => none

/-- The designator of a compound assignment, whose step reads it
(`Red.compoundRead`): `l op= r`, `l += n` on a pointer, GNU `i += p`,
and `l += n` on a pointer to a variable length array, whose held read
comes before its element size (`Red.vmCompoundStrideHeld`,
`Red.vmCompoundHeld`): the right operand may store to a union member
overlapping `l` of another size, which is no conflict (docs/C-SEMANTICS.md,
*Structures and unions*), so the early read can see other bytes. -/
def compoundLhs : ExprNode → Option Ast.Expr
  | .compoundAssign _ _ l _ _ _ _ _ | .ptrCompoundAssign l _ _ _ | .intPtrAddAssign l _ _ _
  | .vmPtrCompoundAssign l _ _ _ => some l
  | _ => none

/-- A node a pending store may be lifted out of (`Red.pendLift`): one
whose operands are unsequenced with each other. An operand's value
computation comes before the node's (C17 6.5p1), but its side effects
need not: the store of an operand may be postponed past the node's own
value computation (6.5p2, 6.5.16p3, 6.5.2.4p2), and lifting does only
that, the operand's value being already computed. Not a call or a builtin
(the operands come before the call, 6.5.2.2p10), not the first operand
of `&&`, `||`, `?:` or the comma (a sequence point follows it, 6.5.13p4,
6.5.14p4, 6.5.15p4, 6.5.17p2), not a compound literal (its initialisers
are indeterminately sequenced with each other, 6.7.9p23; the store of
the last one evaluated could come later, a known imprecision,
docs/C-SEMANTICS.md), nor any other node, conservatively. Pointer
arithmetic on a pointer to a variable length array (`vmPtrAdd`,
`vmPtrDiff`) is lifted through as `ptrAdd` and `ptrDiff` are: its
run-time element size (`Red.vmStride`) reads only the saved bounds, and
C17 does not sequence an operand's store before it (6.5.6p8, 6.5.16p3).
So is `+=`, `-=`, `++` or `--` on such a pointer
(`vmPtrCompoundAssign`, `vmPtrIncDec`), as on any pointer.
Not `vlaSizeof`, whose one operand is the size expression, which
stores nothing (an evaluated operand is a comma before it), nor the
size of `vlaBoundExpr`, sequenced before its `rest` (`liftSeqd`). -/
def liftThrough : ExprNode → Bool
  | .conv .. | .unary .. | .logNot _ | .deref .. | .addrOf _ | .member .. | .bitField ..
  | .arith .. | .cmp .. | .ptrAdd .. | .ptrDiff .. | .assign .. | .compoundAssign ..
  | .ptrCompoundAssign .. | .intPtrAddAssign .. | .incDec .. | .ptrIncDec ..
  | .vmPtrAdd .. | .vmPtrDiff .. | .vmPtrCompoundAssign .. | .vmPtrIncDec .. => true
  -- Complex types: a part (`__real__`, `__imag__`) of its one operand,
  -- with no sequence point (docs/C-SEMANTICS.md, *Complex types*).
  | .complexPart .. => true
  | _ => false

/-- A sequenced operator a pending store of its last operand may be
lifted out of (`Red.pendLiftSeqd`): no sequence point follows that
operand (C17 6.5.13p4, 6.5.14p4, 6.5.15p4, 6.5.17p2), nor the `rest` of
a `vlaBoundExpr`. -/
def liftSeqd : ExprNode → Bool
  | .logAnd .. | .logOr .. | .cond .. | .comma .. | .vlaBoundExpr .. => true
  | _ => false

/-- The operands of a sequenced operator that come after its first one:
`exprEarlyOk` of them (`RExpr.earlyOk` of the operator while its first
operand runs, which is checked as it is now). Both arms of `?:`,
conservatively: a builtin in either may be evaluated (and, not `calls`,
a call). -/
def seqRestEarlyOk (calls : Bool) : ExprNode → Bool
  | .logAnd _ b | .logOr _ b | .comma _ b | .vlaBoundExpr _ _ b => exprEarlyOk calls b
  | .cond _ b c => exprEarlyOk calls b && exprEarlyOk calls c
  | _ => false

/-- A read-modify-write: a node whose step reads its designated object
and stores to it (compound assignment, GNU `i += p`, `++`, `--`). With
respect to an indeterminately sequenced call it is a single evaluation
(C17 6.5.2.4p2, 6.5.16.2p3): no call may start between its read and its
store (`PendStore.rmw`, `RExpr.rmwOpen`, `Step.call`). -/
def rmwNode : ExprNode → Bool
  | .compoundAssign .. | .ptrCompoundAssign .. | .intPtrAddAssign .. | .incDec .. | .ptrIncDec ..
  | .vmPtrCompoundAssign .. | .vmPtrIncDec .. => true
  | _ => false

end VerifiedCC.C
