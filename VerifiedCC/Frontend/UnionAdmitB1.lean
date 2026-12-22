/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Frontend.UnionAdmitB2

/-!
# B1: the touches match the designations (ledger 188 H a, A2)

`ExprReachH` forgets the memory between steps, which B2 does not need.
B1 needs one valuation for a whole execution, so it is stated over
`ExprRun`, which threads the memory: each step of a redex is from the
memory the previous step left. A call's start and return may change the
memory arbitrarily (the callee runs in between). Every `ExprRun` is an
`ExprReachH` (`ExprRun.reachH`), so B2 applies to it.

`b1` concludes `Agrees` for one valuation, under two premises that are
debts PR B's composed theorem must not carry: no designated root's value
is ambiguous (`Ptr.amb`, #1253), and the block of each `ptr` root is not
written during the evaluation (#1255).
-/

namespace VerifiedCC.Frontend.Slice

open LeanCFrontend LeanCFrontend.Ast

/-- The states and memories the evaluation of the full expression `e`
passes through in its own activation, with context `X`, and which nodes
made each touch (as `ExprReachH`): each step of a redex is from the
memory the previous step left; a call's start and its return may leave
any memory (the callee runs in between). -/
inductive ExprRun (X : C.Ctx) (e : Expr) : C.RExpr → C.Mem → Hist → Prop
  | start {m} : ExprRun X e (.src e) m fun _ _ => False
  | red {r x y r' m m' H} : ExprRun X e r m H → C.PlugRed r x y r' → C.Red X x m y m' →
      ExprRun X e r' m' fun p t => H p t ∨ (PlugAt x.isBuiltin e r p x y r' ∧ Made x y t)
  | call {r f args fty gen ty kids vs fps r' m m' H} : ExprRun X e r m H →
      C.Plug r (.op (.call f args fty gen) ty kids) (.hole fps.flatten) r' →
      C.valsOf kids = some (vs, fps) → ExprRun X e r' m' H
  | ret {r fp v r' m m' H} : ExprRun X e r m H → C.PlugRet r (.hole fp) (.val v fp.settleCall) r' →
      ExprRun X e r' m' H

/-- An `ExprRun` is an `ExprReachH`: B2 applies to it. -/
theorem ExprRun.reachH {X : C.Ctx} {e : Expr} {r : C.RExpr} {m : C.Mem} {H : Hist}
    (h : ExprRun X e r m H) : ExprReachH X e r H := by
  induction h with
  | start => exact .start
  | red _ hp hr ih => exact .red ih hp hr
  | call _ hp hv ih => exact .call ih hp hv
  | ret _ hp ih => exact .ret ih hp

end VerifiedCC.Frontend.Slice
