/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Run

/-!
# Reach through a simulation

A derivation of `Reach` from a state `sv` carries over to every state `s`
that `sv` simulates, by a relation `R`, under these conditions:
* each step of `s` has a step of `sv` with the same event, to a state
  that simulates the successor (`hstep`);
* `s` has a step when `sv` does (`hprog`);
both given that `sv` has a step, and that no step of `sv` is undefined, as a derivation from `sv`
ensures when no state of `Q` is undefined (`hQub`), and given the
derivation's invariant at `sv` and derivations from each successor (a
state from which no derivation can go on needs no simulated step);
* `s` is undefined, final, faulting, trapping or the environment's
  violation only when `sv` is.
The predicates are read through `R` (`Lift`). Waiting states are not
simulated (`hnw`): the steps of a waiting state idle back to it, and the
simulation does not follow that.
-/

namespace TrackerTheorems.Run

open VerifiedCC.Sem

variable {σ ε : Type}

/-- `P` read at the states a related state of `P` simulates. -/
def Lift (R : σ → σ → Prop) (P : σ → Prop) : σ → Prop := fun s => ∃ sv, R s sv ∧ P sv

/-- **`Reach` through a simulation** (module documentation). -/
theorem Reach.sim {S : LTS σ ε} {I W Q : σ → Prop} (R : σ → σ → Prop)
    (hnw : ∀ s sv, R s sv → W sv → False)
    (hub : ∀ s sv, R s sv → S.ub s → S.ub sv)
    (hfin : ∀ s sv, R s sv → S.final s → S.final sv)
    (hbad : ∀ s sv, R s sv → S.envBad s → S.envBad sv)
    (htrap : ∀ s sv, R s sv → S.trap s → S.trap sv)
    (hfault : ∀ s sv, R s sv → S.fault s → S.fault sv)
    (hQub : ∀ s, Q s → ¬ S.ub s)
    (hprog : ∀ s sv, R s sv → I sv → (∀ l sv', S.step sv l sv' → Reach S I W Q sv') →
      (∀ l sv', S.step sv l sv' → ¬ S.ub sv') → (∃ l sv', S.step sv l sv') → ∃ l s', S.step s l s')
    (hstep : ∀ s sv l s', R s sv → I sv → (∀ l sv', S.step sv l sv' → Reach S I W Q sv') →
      (∀ l sv', S.step sv l sv' → ¬ S.ub sv') → (∃ l sv', S.step sv l sv') → S.step s l s' →
      ∃ sv', S.step sv l sv' ∧ R s' sv')
    {sv : σ} (h : Reach S I W Q sv) : ∀ s, R s sv → Reach S (Lift R I) (Lift R W) (Lift R Q) s := by
  induction h with
  | done hq => exact fun s hr => .done ⟨_, hr, hq⟩
  | wait hw => exact fun s hr => (hnw s _ hr hw).elim
  | step hi hu hf he ht hfl hex hall ih =>
    intro s hr
    have hsafe : ∀ l sv', S.step _ l sv' → ¬ S.ub sv' := fun l sv' hs hu' => by
      cases hall l sv' hs with
      | done hq => exact hQub _ hq hu'
      | wait _ _ hu'' => exact hu'' hu'
      | step _ hu'' => exact hu'' hu'
    refine .step ⟨_, hr, hi⟩ (fun h => hu (hub _ _ hr h)) (fun h => hf (hfin _ _ hr h))
      (fun h => he (hbad _ _ hr h)) (fun h => ht (htrap _ _ hr h)) (fun h => hfl (hfault _ _ hr h))
      (hprog _ _ hr hi hall hsafe hex) fun l s' hs => ?_
    obtain ⟨sv', hsv, hr'⟩ := hstep _ _ l s' hr hi hall hsafe hex hs
    exact ih l sv' hsv s' hr'

end TrackerTheorems.Run
