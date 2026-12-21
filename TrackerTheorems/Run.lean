/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Sem.Behaviour

/-!
# Total correctness on every path

`Reach S I W Q s`: every execution of `S` from `s` reaches a state in `Q`,
through states satisfying the invariant `I`, without undefined behaviour
and without diverging, except at a waiting state in `W`, where a silent
step back to the same state (the environment idling) may repeat for
ever, and a step to a state where the environment broke its contract
ends the execution. What holds at the states of `Q` and `W` is the
caller's to show: a state of `Q` is not checked for safety, and a waiting
state need have no step (`Reach.wait` asks only that each step from it
is allowed); the sample theorems show both of theirs (`Top.outcome_of_reach`). The rules are inductive, so a derivation bounds every
path to `Q` that leaves no waiting state: the proofs of the sample
theorems compose one per function (`Reach.bind`).

What a derivation says of every execution: `Reach.path` (a finite one
passes `Q`, or ends at a state of the derivation, or ends with a step
to an `envBad` state from one), `Reach.star` (with no step from `Q`, a
finite one ends at a state of the derivation, or with a step to an
`envBad` state from a waiting one), and `Reach.inf` (an infinite one
passes `Q`, or stays for ever at a waiting state).
-/

namespace TrackerTheorems.Run

open VerifiedCC.Sem

variable {σ ε : Type}

inductive Reach (S : LTS σ ε) (I W Q : σ → Prop) : σ → Prop
  | done {s} : Q s → Reach S I W Q s
  /-- A waiting state: each step idles (back to `s`, silently), breaks
  the environment's contract, or goes on. -/
  | wait {s} : W s → I s → ¬ S.ub s →
      (∀ l s', S.step s l s' → ¬ (s' = s ∧ l = none) → ¬ S.envBad s' → Reach S I W Q s') → Reach S I W Q s
  | step {s} : I s → ¬ S.ub s → ¬ S.final s → ¬ S.envBad s → ¬ S.trap s → ¬ S.fault s →
      (∃ l s', S.step s l s') → (∀ l s', S.step s l s' → Reach S I W Q s') → Reach S I W Q s

variable {S : LTS σ ε} {I I' W W' Q R : σ → Prop}

/-- Sequential composition. -/
theorem Reach.bind {s : σ} (h : Reach S I W Q s) (k : ∀ q, Q q → Reach S I W R q) : Reach S I W R s := by
  induction h with
  | done hq => exact k _ hq
  | wait hw hi hu _ ih => exact .wait hw hi hu fun l s' hs hn he => ih l s' hs hn he
  | step hi hu hf he ht hfl hex _ ih => exact .step hi hu hf he ht hfl hex fun l s' hs => ih l s' hs

theorem Reach.mono {s : σ} (h : Reach S I W Q s) (k : ∀ q, Q q → R q) : Reach S I W R s :=
  h.bind fun q hq => .done (k q hq)

/-- Weaker invariant and more waiting states. -/
theorem Reach.weaken {s : σ} (h : Reach S I W Q s) (hI : ∀ s, I s → I' s) (hW : ∀ s, W s → W' s) :
    Reach S I' W' Q s := by
  induction h with
  | done hq => exact .done hq
  | wait hw hi hu _ ih => exact .wait (hW _ hw) (hI _ hi) hu ih
  | step hi hu hf he ht hfl hex _ ih => exact .step (hI _ hi) hu hf he ht hfl hex ih

/-- **A derivation goes on along every finite execution** that leaves
no state of `Q` (`hQ`: a state of `Q` has no step): its last state is a
state of the derivation, or it ends with a step to an `envBad` state
from a waiting one, the environment having broken its contract. -/
theorem Reach.star (hbad : ∀ s₁ l s₂, S.envBad s₁ → ¬ S.step s₁ l s₂) (hQ : ∀ q l s', Q q → ¬ S.step q l s')
    {s : σ} (h : Reach S I W Q s) {tr : List ε} {s' : σ} (hst : Star S s tr s') :
    Reach S I W Q s' ∨
      ∃ tr₁ s₁ l, tr = tr₁ ++ l.toList ∧ Star S s tr₁ s₁ ∧ W s₁ ∧ I s₁ ∧ S.step s₁ l s' ∧ S.envBad s' := by
  induction hst with
  | refl => exact .inl h
  | @step s₀ s₁ s₂ l tr' hs hst' ih =>
    have one : Reach S I W Q s₁ ∨ (W s₀ ∧ I s₀ ∧ S.envBad s₁) := by
      cases h with
      | done hq => exact absurd hs (hQ _ _ _ hq)
      | wait hw hi _ hk =>
        by_cases hid : s₁ = s₀ ∧ l = none
        · obtain ⟨rfl, rfl⟩ := hid
          exact .inl (.wait hw hi ‹_› hk)
        · by_cases he : S.envBad s₁
          · exact .inr ⟨hw, hi, he⟩
          · exact .inl (hk _ _ hs hid he)
      | step hi _ _ _ _ _ _ hk => exact .inl (hk _ _ hs)
    rcases one with h₁ | ⟨hw, hi, he⟩
    · rcases ih h₁ with h₂ | ⟨tr₁, s₃, l', e, h₃, hw₃, hi₃, hs₃, he₃⟩
      · exact .inl h₂
      · exact .inr ⟨l.toList ++ tr₁, s₃, l', by simp [e], .step hs h₃, hw₃, hi₃, hs₃, he₃⟩
    · cases hst' with
      | refl => exact .inr ⟨[], s₀, l, by simp, .refl _, hw, hi, hs, he⟩
      | step hs' _ => exact absurd hs' (hbad _ _ _ he)

/-- A state of a derivation, not yet in `Q`: it satisfies the invariant,
is no undefined behaviour, and is waiting, or is none of the ends and
has a step. -/
def Node (S : LTS σ ε) (I W : σ → Prop) (s : σ) : Prop :=
  I s ∧ ¬ S.ub s ∧ (W s ∨ (¬ S.final s ∧ ¬ S.envBad s ∧ ¬ S.trap s ∧ ¬ S.fault s ∧ ∃ l s', S.step s l s'))

/-- **Every finite execution from a derivation's state** passes a state
of `Q`, or ends at a state of the derivation, or ends with a step to an
`envBad` state from one, the environment having broken its contract
(`hbad`: an `envBad` state has no step). -/
theorem Reach.path (hbad : ∀ s₁ l s₂, S.envBad s₁ → ¬ S.step s₁ l s₂) {s : σ} (h : Reach S I W Q s) :
    ∀ {tr s'}, Star S s tr s' →
      (∃ tr₁ q tr₂, tr = tr₁ ++ tr₂ ∧ Star S s tr₁ q ∧ Q q ∧ Star S q tr₂ s') ∨ Node S I W s' ∨
        ∃ tr₁ s₁ l, tr = tr₁ ++ l.toList ∧ Star S s tr₁ s₁ ∧ I s₁ ∧ S.step s₁ l s' ∧ S.envBad s' := by
  induction h with
  | done hq => intro tr s' hst; exact .inl ⟨[], _, tr, rfl, .refl _, hq, hst⟩
  | @wait s hw hi hu hk ih =>
    intro tr s' hst
    generalize e₀ : s = t at hst
    induction hst with
    | refl => subst e₀; exact .inr (.inl ⟨hi, hu, .inl hw⟩)
    | @step _ s₁ _ l tr' hs hst' ihs =>
      subst e₀
      by_cases hid : s₁ = s ∧ l = none
      · obtain ⟨rfl, rfl⟩ := hid
        rcases ihs rfl with ⟨tr₁, q, tr₂, e, h₁, hq, h₂⟩ | hn | ⟨tr₁, s₂, l', e, h₁, hi₂, hs₂, he₂⟩
        · exact .inl ⟨tr₁, q, tr₂, by simpa using e, by simpa using Star.step hs h₁, hq, h₂⟩
        · exact .inr (.inl hn)
        · exact .inr (.inr ⟨tr₁, s₂, l', by simpa using e, by simpa using Star.step hs h₁, hi₂, hs₂, he₂⟩)
      by_cases he : S.envBad s₁
      · cases hst' with
        | refl => exact .inr (.inr ⟨[], s, l, by simp, .refl _, hi, hs, he⟩)
        | step hs' _ => exact absurd hs' (hbad _ _ _ he)
      · rcases ih _ _ hs hid he hst' with ⟨tr₁, q, tr₂, e, h₁, hq, h₂⟩ | hn | ⟨tr₁, s₂, l', e, h₁, hi₂, hs₂, he₂⟩
        · exact .inl ⟨l.toList ++ tr₁, q, tr₂, by simp [e], .step hs h₁, hq, h₂⟩
        · exact .inr (.inl hn)
        · exact .inr (.inr ⟨l.toList ++ tr₁, s₂, l', by simp [e], .step hs h₁, hi₂, hs₂, he₂⟩)
  | step hi hu hf he ht hfl hex hk ih =>
    intro tr s' hst
    cases hst with
    | refl => exact .inr (.inl ⟨hi, hu, .inr ⟨hf, he, ht, hfl, hex⟩⟩)
    | step hs hst' =>
      rcases ih _ _ hs hst' with ⟨tr₁, q, tr₂, e, h₁, hq, h₂⟩ | hn | ⟨tr₁, s₂, l', e, h₁, hi₂, hs₂, he₂⟩
      · exact .inl ⟨_ ++ tr₁, q, tr₂, by simp [e], .step hs h₁, hq, h₂⟩
      · exact .inr (.inl hn)
      · exact .inr (.inr ⟨_ ++ tr₁, s₂, l', by simp [e], .step hs h₁, hi₂, hs₂, he₂⟩)

/-- A state that differs from the one before it, if some state differs
from the first. -/
theorem first_change {s : σ} (x : InfExec S s) {j : Nat} (h : ∃ k, x.st (j + k) ≠ x.st j) :
    ∃ k, x.st (j + k) = x.st j ∧ x.st (j + k + 1) ≠ x.st j := by
  obtain ⟨k, hk⟩ := h
  induction k with
  | zero => exact absurd rfl hk
  | succ k ih =>
    by_cases e : x.st (j + k) = x.st j
    · exact ⟨k, e, by simpa [Nat.add_assoc] using hk⟩
    · exact ih e

/-- **Every infinite execution from a derivation's state** passes
a state of `Q`, or reaches a waiting state at which it stays for ever. -/
theorem Reach.inf (hbad : ∀ s₁ l s₂, S.envBad s₁ → ¬ S.step s₁ l s₂) {s : σ} (h : Reach S I W Q s)
    (x : InfExec S s) :
    (∃ n, Q (x.st n)) ∨ ∃ n, W (x.st n) ∧ I (x.st n) ∧ ∀ k, x.st (n + k) = x.st n := by
  suffices key : ∀ s, Reach S I W Q s → ∀ j, x.st j = s →
      (∃ n, Q (x.st n)) ∨ ∃ n, W (x.st n) ∧ I (x.st n) ∧ ∀ k, x.st (n + k) = x.st n from
    key s h 0 x.start
  intro s h
  induction h with
  | @done s hq => intro j hj; exact .inl ⟨j, by rw [hj]; exact hq⟩
  | @wait s hw hi hu hk ih =>
    intro j hj
    by_cases hall : ∀ k, x.st (j + k) = x.st j
    · exact .inr ⟨j, by rw [hj]; exact hw, by rw [hj]; exact hi, hall⟩
    · obtain ⟨k, hk₁, hk₂⟩ := first_change x (j := j) (Classical.not_forall.mp hall)
      have hst := x.steps (j + k)
      rw [hk₁, hj] at hst
      rw [hj] at hk₂
      refine ih _ _ hst (fun ⟨e, _⟩ => hk₂ e) (fun he => hbad _ _ _ he (x.steps (j + k + 1))) (j + k + 1) rfl
  | step _ _ _ _ _ _ _ _ ih =>
    intro j hj
    have hst := x.steps j
    rw [hj] at hst
    exact ih _ _ hst (j + 1) rfl

end TrackerTheorems.Run
