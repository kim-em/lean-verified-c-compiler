/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachRules
import VerifiedCCLogic.IncAsg

/-!
# Reach statement rules: `*(O + I) = R`

The twins of `VerifiedCCLogic/IncAsg.lean` (`out[len++] = letters[place];`):
the evaluation passes through `AF`, whose memories are the start's, the
increment's store into its variable's block `S.bx`, the assignment's
bytes written into `S.bo`, or both; neither block is protected.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {m : Mem} {S : IAS}

theorem PF.kept (hx : ¬ K S.bx) {r : RExpr} {M : Mem} (h : PF L a m S r M) : Kept K m M := by
  cases h with
  | vd => exact Kept.storeMem hx _ _
  | _ => exact Kept.refl _

theorem DF.kept (hx : ¬ K S.bx) {r : RExpr} {M : Mem} (h : DF L a m S r M) : Kept K m M := by
  cases h with
  | node h => exact PF.kept hx h
  | vd => exact Kept.storeMem hx _ _
  | _ => exact Kept.refl _

/-- Every memory of the evaluation keeps `K` of the start's. -/
theorem AF.kept (hx : ¬ K S.bx) (ho : ¬ K S.bo) {r : RExpr} {M : Mem} (h : AF L a m S r M) : Kept K m M := by
  cases h with
  | node h => exact DF.kept hx h
  | done => exact (Kept.storeMem hx _ _).trans (Kept.setMem ho _ _)
  | pA => exact Kept.storeMem hx _ _
  | pI => exact Kept.setMem ho _ _
  | _ => exact Kept.refl _

/-- **`*(O + I) = R` evaluates silently** to `R`'s value, `I`'s store made
and the bytes written, neither block protected (`exec_asgInc`). -/
theorem reach_asgInc (hIK : IKeep I K) (hS : S.OK L a m) {ec : ExprCont} {k : Cont} {stk : List Frame}
    (hc : NotAsm ec) (hx : ¬ K S.bx) (ho : ¬ K S.bo) (hI : I (.expr (.src S.A) ec k a stk m, log))
    (hk : ∀ fp, I (.expr (.val S.w fp) ec k a stk (setMem (S.mS L.target m) S.bo S.off S.bs), log) →
      Reach (openLTS L E) I W Q (.expr (.val S.w fp) ec k a stk (setMem (S.mS L.target m) S.bo S.off S.bs), log)) :
    Reach (openLTS L E) I W Q (.expr (.src S.A) ec k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src S.A) ec k a stk m) rfl (AF L a m S) (aW S.O S.lv S.R) ?_ ?_ ?_ hI ?_
    _ _ .src
  · intro r M h; exact AF.kept hx ho h
  · intro r M h hd
    obtain ⟨r₀, x, k', M', hp, hred, hb⟩ := h.exists hS hd
    exact step_of_red h.nc hb hp hred
  · intro r M h hd l st hs
    obtain ⟨rfl, r₀, x, r', M', hp, hred, rfl⟩ := step_inert (fun _ _ _ hp => h.inert hS hp)
      (fun _ _ _ hp => h.inertRet hS hp) h.nc hd hc hs
    obtain ⟨h', hw'⟩ := h.step hS hp hred
    exact ⟨rfl, r', M', rfl, h', hw'⟩
  · intro r M h hd hI'
    cases h with
    | done => exact hk _ hI'
    | _ => simp [RExpr.done] at hd

/-- **The statement `*(O + I) = R;`** (`exec_asgIncStmt`). -/
theorem reach_asgIncStmt (hIK : IKeep I K) (hS : S.OK L a m) {k : Cont} {stk : List Frame} (hx : ¬ K S.bx)
    (ho : ¬ K S.bo) (hI : I (.stmt (.expr S.A) k a stk m, log))
    (h : I (.stmt .null k a stk (setMem (S.mS L.target m) S.bo S.off S.bs), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (setMem (S.mS L.target m) S.bo S.off S.bs), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr S.A) k a stk m, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_asgInc hIK hS notAsm_discard hx ho hI₀ fun _ hI₁ => Only.reachSame hIK only_discardV rfl rfl hI₁ h

end

end VerifiedCC.Logic.VCG
