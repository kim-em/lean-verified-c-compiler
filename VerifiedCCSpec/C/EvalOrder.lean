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

open CFrontend CFrontend.Ast

mutual
/-- The expression evaluates no call, builtin, compound literal,
statement expression or atomic operation: a node outside a small set of
operators is taken as one (conservatively). A compound assignment's early read
(`Red.compoundRead`) needs its right operand to have none left: the
read is part of the compound's operation, which comes after any call in
the right operand (C17 6.5.16.2p3, 6.5.2.2p10). -/
def exprCallFree : Ast.Expr → Bool
  | .mk n _ _ _ => nodeCallFree n

/-- `exprCallFree` of a node. -/
def nodeCallFree : ExprNode → Bool
  | .var _ | .intConst _ | .floatConst _ | .stringLit _ | .sizeofType .. | .alignofType .. => true
  | .conv _ e _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ => exprCallFree e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ => exprCallFree a && exprCallFree b
  | .cond a b c => exprCallFree a && exprCallFree b && exprCallFree c
  | _ => false
end

/-- The designator of a node whose step stores to a scalar object it
designates (`Red.defer`): a simple or compound assignment, GNU `i += p`,
`++` or `--`. -/
def storeLhs : ExprNode → Option Ast.Expr
  | .assign l _ | .compoundAssign _ _ l _ _ _ _ _ | .ptrCompoundAssign l _ _ _ | .intPtrAddAssign l _ _ _
  | .incDec _ _ l _ _ _ | .ptrIncDec _ _ l _ => some l
  | _ => none

/-- The designator of a compound assignment, whose step reads it
(`Red.compoundRead`): `l op= r`, `l += n` on a pointer, GNU `i += p`. -/
def compoundLhs : ExprNode → Option Ast.Expr
  | .compoundAssign _ _ l _ _ _ _ _ | .ptrCompoundAssign l _ _ _ | .intPtrAddAssign l _ _ _ => some l
  | _ => none

/-- A node a pending store may be lifted out of (`Red.pendLift`): one
whose operands are unsequenced with each other and with what uses its
value, so that the store of an operand need not be made before the
node's own value computation (C17 6.5p1, p2). Not a call or a builtin
(the operands come before the call, 6.5.2.2p10), not the first operand
of `&&`, `||`, `?:` or the comma (a sequence point follows it, 6.5.13p4,
6.5.14p4, 6.5.15p4, 6.5.17p2), not a compound literal (its initialisers
are indeterminately sequenced, 6.7.9p23), nor any other node,
conservatively. -/
def liftThrough : ExprNode → Bool
  | .conv .. | .unary .. | .logNot _ | .deref .. | .addrOf _ | .member .. | .bitField ..
  | .arith .. | .cmp .. | .ptrAdd .. | .ptrDiff .. | .assign .. | .compoundAssign ..
  | .ptrCompoundAssign .. | .intPtrAddAssign .. | .incDec .. | .ptrIncDec .. => true
  | _ => false

/-- A sequenced operator a pending store of its last operand may be
lifted out of (`Red.pendLiftSeqd`): no sequence point follows that
operand (C17 6.5.13p4, 6.5.14p4, 6.5.15p4, 6.5.17p2). -/
def liftSeqd : ExprNode → Bool
  | .logAnd .. | .logOr .. | .cond .. | .comma .. => true
  | _ => false

/-- The operands of a sequenced operator that come after its first one:
`exprCallFree` of them (`RExpr.callFree` of the operator while its first
operand runs, which is checked as it is now). -/
def seqRestCallFree : ExprNode → Bool
  | .logAnd _ b | .logOr _ b | .comma _ b => exprCallFree b
  | .cond _ b c => exprCallFree b && exprCallFree c
  | _ => false

/-- A read-modify-write: a node whose step reads its designated object
and stores to it (compound assignment, GNU `i += p`, `++`, `--`). With
respect to an indeterminately sequenced call it is a single evaluation
(C17 6.5.2.4p2, 6.5.16.2p3): no call may start between its read and its
store (`PendStore.rmw`, `RExpr.rmwOpen`, `Step.call`). -/
def rmwNode : ExprNode → Bool
  | .compoundAssign .. | .ptrCompoundAssign .. | .intPtrAddAssign .. | .incDec .. | .ptrIncDec .. => true
  | _ => false

end VerifiedCC.C
