/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Sem.Behaviour

/-!
# Total correctness on every path

`Reach S W Q s`: every execution of `S` from `s` reaches a state in `Q`,
without undefined behaviour and without diverging, except at a waiting
state in `W`, where the only silent step is back to the same state (the
environment idling during an external call). The rules are inductive, so a
derivation bounds every path to `Q` that leaves no waiting state: the
proofs of the sample theorems compose one per function.
-/

namespace TrackerTheorems.Run

open VerifiedCC.Sem

variable {σ ε : Type}

inductive Reach (S : LTS σ ε) (W Q : σ → Prop) : σ → Prop
  | done {s} : Q s → Reach S W Q s
  /-- A waiting state: each step idles (back to `s`, silently), breaks
  the environment's contract, or goes on. -/
  | wait {s} : W s → ¬ S.ub s →
      (∀ l s', S.step s l s' → ¬ (s' = s ∧ l = none) → ¬ S.envBad s' → Reach S W Q s') → Reach S W Q s
  | step {s} : ¬ S.ub s → ¬ S.final s → ¬ S.envBad s → ¬ S.trap s → ¬ S.fault s →
      (∃ l s', S.step s l s') → (∀ l s', S.step s l s' → Reach S W Q s') → Reach S W Q s

/-- Sequential composition. -/
theorem Reach.bind {S : LTS σ ε} {W Q R : σ → Prop} {s : σ} (h : Reach S W Q s)
    (k : ∀ q, Q q → Reach S W R q) : Reach S W R s := by
  induction h with
  | done hq => exact k _ hq
  | wait hw hu _ ih => exact .wait hw hu fun l s' hs hi he => ih l s' hs hi he
  | step hu hf he ht hfl hex _ ih => exact .step hu hf he ht hfl hex fun l s' hs => ih l s' hs

theorem Reach.mono {S : LTS σ ε} {W Q R : σ → Prop} {s : σ} (h : Reach S W Q s)
    (k : ∀ q, Q q → R q) : Reach S W R s := h.bind fun q hq => .done (k q hq)

/-- **No undefined behaviour before `Q`**: a path from a `Reach` state
reaches undefined behaviour only after passing a `Q` state. -/
theorem Reach.not_ub {S : LTS σ ε} {W Q : σ → Prop} {s : σ} (h : Reach S W Q s)
    (hbad : ∀ s₁ l s₂, S.envBad s₁ → ¬ S.step s₁ l s₂) (hbu : ∀ s₁, S.envBad s₁ → ¬ S.ub s₁) :
    ∀ {tr s'}, Star S s tr s' → S.ub s' → ∃ tr₁ q tr₂, tr = tr₁ ++ tr₂ ∧ Star S s tr₁ q ∧ Q q ∧ Star S q tr₂ s' := by
  induction h with
  | done hq => intro tr s' hst _; exact ⟨[], _, tr, rfl, .refl _, hq, hst⟩
  | @wait s hw hu hk ih =>
    intro tr s' hst hub
    -- Peel the idle loop off the front of the path.
    generalize e₀ : s = t at hst
    induction hst with
    | refl => subst e₀; exact absurd hub hu
    | @step _ s₁ _ l tr' hs hst' ihs =>
      subst e₀
      by_cases hi : s₁ = s ∧ l = none
      · obtain ⟨rfl, rfl⟩ := hi
        obtain ⟨tr₁, q, tr₂, e, h₁, hq, h₂⟩ := ihs hub rfl
        exact ⟨tr₁, q, tr₂, by simpa using e, by simpa using Star.step hs h₁, hq, h₂⟩
      by_cases he : S.envBad s₁
      · cases hst' with
        | refl => exact absurd hub (hbu _ he)
        | step hs' _ => exact absurd hs' (hbad _ _ _ he)
      · obtain ⟨tr₁, q, tr₂, e, h₁, hq, h₂⟩ := ih _ _ hs hi he hst' hub
        exact ⟨l.toList ++ tr₁, q, tr₂, by simp [e], .step hs h₁, hq, h₂⟩
  | step hu _ _ _ _ _ hk ih =>
    intro tr s' hst hub
    cases hst with
    | refl => exact absurd hub hu
    | step hs hst' =>
      obtain ⟨tr₁, q, tr₂, e, h₁, hq, h₂⟩ := ih _ _ hs hst' hub
      exact ⟨_ ++ tr₁, q, tr₂, by simp [e], .step hs h₁, hq, h₂⟩

end TrackerTheorems.Run
