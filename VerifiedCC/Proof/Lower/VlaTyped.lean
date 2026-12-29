/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Expr

/-!
# `Typed` at `vla := false` admits no variably modified node

Milestone 9, PR 2a (docs/design/VLA.md section 10): the lowering lowers
the storage-free variably modified nodes (`LowRAt.vlaSizeof`,
`vlaBoundExpr`, `vmPtrAdd`, `vmPtrDiff`, `vmPtrCompound`, `vmPtrIncDec`)
and statements (`LowSAt.vlaBound`, `vmDecl`, `vmStatic`). `Typed` types
them only with its flag `vla` (`Typed.node'`, `Typed.stmt`). In PR 2a
the lowering's proofs were all at `vla := false`, and those that take
`Typed` dismissed the constructors with `typed_not_vlaNode` and
`typed_not_vlaStmt`. PR 2b-i states at either flag the lowered value of
an expression whose type is a slice or floating type (`lowR_valOkAt`,
`lowR_valOkTAt`, `LowRTy.lean`) and the absence of a result for a `void`
one (`lowR_void`, `SimVoid.lean`), with the lemmas on the views in
`VlaViews.lean`; they dismiss only at `false`. The checks after
linearisation (`LinChecks.lean`) and the emission facts
(`EmitFacts.lean`) stay at `false` until selection takes the dynamic
instructions (PR 5) and emission the calls through variably modified
parameter types (PRs 6a, 7b). PR 2b-p states the progress invariant
(`Progress.SInvAt`) at `vla := true`, PR 2b-ii threads the flag through
the typing invariant of C's states, and PR 2c proves the simulation of
each form at `vla := true`, and totality (2c-i: the expression match of
`vlaSizeof`, `vmPtrAdd` and `vmPtrDiff`, `MatchExpr.lean`; the catch-up
at any flags (A5-4a lifted its `F.am = false`), so at either flag `va`,
`CatchUp.lean`; and the stride and the steps of `ptrAddDyn` and
`ptrDiffDyn`, `ExprVla.lean`; 2c-ii-a: the match of
`vmPtrCompoundAssign`, `vmPtrIncDec` and `vlaBoundExpr`,
`MatchExpr.lean`; the catch-up of a stored bound's `rest`,
`CatchUp.lean` (the pointer updates always have code); and the two
pointer updates' strides, `ExprVlaMod.lean`; 2c-ii-b: after the
lowered read (`load_inv`, `Combined.lean`), the lowered `ptrAddDyn` and
write of the pointer updates against `Red.vmPtrCompound` and
`Red.vmPtrIncDec`, and the bound's `init` against `Red.vlaBoundL`,
`CombinedVla.lean`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend
variable {bf : Bool}

/-- A variably modified node the lowering lowers (PR 2a). -/
def VlaNode : ExprNode → Prop
  | .vlaSizeof .. | .vlaBoundExpr .. | .vmPtrAdd .. | .vmPtrDiff .. | .vmPtrCompoundAssign .. | .vmPtrIncDec .. => True
  | _ => False

/-- **At `vla := false`, a typed expression is no variably modified
node.** -/
theorem typed_not_vlaNode {Y : Typed.Ctx} {fl vo am bf : Bool} {n : ExprNode} {ty : QualType} {c : ValueCat} {l : SrcPos}
    (h : Typed.expr Y (.mk n ty c l) fl false vo am bf = true) (hv : VlaNode n) : False := by
  cases n <;> simp only [VlaNode] at hv <;> cases fl <;>
    simp [Typed.expr, Typed.fltNode, Typed.node'] at h

/-- A variably modified statement the lowering lowers (PR 2a). -/
def VlaStmt : Stmt → Prop
  | .vlaBound .. | .vmDecl _ | .vmStatic .. => True
  | _ => False

/-- **At `vla := false`, a typed statement is no variably modified
statement.** -/
theorem typed_not_vlaStmt {am : Bool} {Y : Typed.Ctx} {ret : QualType} {fl vo : Bool} {st : Stmt}
    (h : Typed.stmt Y ret st fl false vo am bf = true) (hv : VlaStmt st) : False := by
  cases st <;> simp only [VlaStmt] at hv <;> simp [Typed.stmt] at h

/-- A typed expression statement (no statement expression), at
`mem := false`, is a typed expression. -/
theorem typed_stmt_expr_noMem {Y : Typed.Ctx} {ret : QualType} {e : Ast.Expr} {fl va vo am bf : Bool}
    (hn : Stmt.voidStmtExpr? (.expr e) = none) (h : Typed.stmt Y ret (.expr e) fl va vo am bf false = true) :
    Typed.expr Y e fl va vo am bf = true := by
  rw [Typed.stmt] at h
  split at h
  · next hv => rw [hn] at hv; cases hv
  · simpa only [Bool.and_false, Bool.false_and, Bool.or_false] using h

end VerifiedCC.Proof.Lower
