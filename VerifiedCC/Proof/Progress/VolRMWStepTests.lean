/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Expr
import VerifiedCC.C.SemTestsVolRMW

/-!
# Tests of the progress lemma of a volatile read-modify-write

`Progress.volRMW_step` applied to the fixtures of `SemTestsVolRMW`
(`volatile int v` at address 20, holding 7): `v += 3` at the top, under
a pending store (`Plug.pend`), and `v += INT_MAX`, whose step is
`Step.volRMWUB`; and `v++`. The expression continuation is arbitrary
(`asmOp` and `tmps` included), so no premise of the lemma excludes one.
The lemma is not yet wired into `expr_step` (iii-3-b-3).
-/

namespace VerifiedCC.Proof.Progress.VolRMWStepTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTestsVolatile (L mem seven vI2 noConflict_le1)
open VerifiedCC.C.SemTestsVolRMW (vadd vinc intMax)

/-- `v += 3`, at the top of the expression, in any continuation. -/
theorem step_add (E : EnvSpec) (log : List Event) (a : Act) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ∃ l s', Step L E log (.expr (vadd 3) c k a stk (mem 8 seven vI2)) l s' :=
  volRMW_step (noConflict_le1 _ (by decide)) (fun _ => ⟨_, .here⟩) ⟨rfl, rfl, rfl, ⟨_, rfl⟩, _, rfl⟩

/-- `v += 3` under a pending store (`Plug.pend`). -/
theorem step_add_pend (E : EnvSpec) (log : List Event) (a : Act) (c : ExprCont) (k : Cont) (stk : List Frame)
    (st : PendStore) : ∃ l s', Step L E log (.expr (.pend st (vadd 3)) c k a stk (mem 8 seven vI2)) l s' :=
  volRMW_step (noConflict_le1 _ (by simp [RExpr.touched]; decide)) (fun _ => ⟨_, .pend .here⟩)
    ⟨rfl, rfl, rfl, ⟨_, rfl⟩, _, rfl⟩

/-- `v += INT_MAX`, which has no `VolRMW` step (`Step.volRMWUB`). -/
theorem step_add_overflow (E : EnvSpec) (log : List Event) (a : Act) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ∃ l s', Step L E log (.expr (vadd intMax) c k a stk (mem 8 seven vI2)) l s' :=
  volRMW_step (noConflict_le1 _ (by decide)) (fun _ => ⟨_, .here⟩) ⟨rfl, rfl, rfl, ⟨_, rfl⟩, _, rfl⟩

/-- `v++` and `--v`. -/
theorem step_inc (E : EnvSpec) (log : List Event) (a : Act) (c : ExprCont) (k : Cont) (stk : List Frame) (pre inc : Bool) :
    ∃ l s', Step L E log (.expr (vinc pre inc) c k a stk (mem 8 seven vI2)) l s' :=
  volRMW_step (noConflict_le1 _ (by simp [VerifiedCC.C.SemTestsVolRMW.vinc, RExpr.touched, touchedList])) (fun _ => ⟨_, .here⟩) ⟨rfl, rfl, rfl, ⟨_, rfl⟩, _, rfl⟩

end VerifiedCC.Proof.Progress.VolRMWStepTests
