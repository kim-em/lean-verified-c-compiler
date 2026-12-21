/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# The execution judgment

`Exec L E log Q s`: every execution of the units `L` in the environment
`E` from the state `s`, after the trace `log`, takes only silent steps
(`Step` with no event) until it reaches a state satisfying `Q`, does so
after finitely many steps, and on the way never reaches undefined
behaviour (`State.wrong`, which has no step) nor a state with no step.
It is the judgment `c_exec` proves (`VerifiedCCLogic/Tactic.lean`).

The steps on the way make no event, so the trace stays `log`. They may
still depend on `E` and `log` in general (an `asm` statement's
precondition, the readiness of a call); the rules of this library are
for internal integer steps, whose premises consult neither.

The consequences for the open semantics `openLTS` are below:
`Exec.star` (every execution reaches `Q` first, or is still on its way
there, silently), `Exec.not_ub`, `Exec.safe`, `Exec.not_stuck`, `Exec.run` (a run to
`Q` exists, so `Exec` is never vacuous) and `Exec.inf` (no infinite
execution avoids `Q`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C VerifiedCC.Sem

/-- **Every execution from `s` silently reaches `Q`** (module
documentation): either `s` satisfies `Q`, or `s` has a silent step, and
every step of `s` is silent and leads to a state from which the same
holds. The induction makes the number of steps finite. -/
inductive Exec (L : Linked) (E : EnvSpec) (log : List Event) (Q : State → Prop) : State → Prop
  | done {s} : Q s → Exec L E log Q s
  | step {s} : (∃ s', Step L E log s none s') → (∀ l s', Step L E log s l s' → l = none) →
      (∀ s', Step L E log s none s' → Exec L E log Q s') → Exec L E log Q s

namespace Exec

variable {L : Linked} {E : EnvSpec} {log : List Event} {Q R : State → Prop}

/-- Consequence: a weaker postcondition. -/
theorem mono {s : State} (h : Exec L E log Q s) (hq : ∀ s, Q s → R s) : Exec L E log R s := by
  induction h with
  | done h => exact .done (hq _ h)
  | step hp hl _ ih => exact .step hp hl ih

/-- Sequencing: run to `R`, then from every `R` state to `Q`. -/
theorem bind {s : State} (h : Exec L E log R s) (hk : ∀ s, R s → Exec L E log Q s) : Exec L E log Q s := by
  induction h with
  | done h => exact hk _ h
  | step hp hl _ ih => exact .step hp hl ih

/-- A state with exactly one successor, silent. -/
theorem det {s s' : State} (hs : Step L E log s none s')
    (hu : ∀ l s'', Step L E log s l s'' → l = none ∧ s'' = s') (h : Exec L E log Q s') :
    Exec L E log Q s :=
  .step ⟨s', hs⟩ (fun l s'' h' => (hu l s'' h').1) fun s'' h' => by rw [(hu none s'' h').2]; exact h

/-- A state whose steps are all silent and lead to states satisfying
`P`, from each of which `Q` is reached. -/
theorem steps {s : State} {P : State → Prop} (hp : ∃ s', Step L E log s none s')
    (hu : ∀ l s', Step L E log s l s' → l = none ∧ P s') (h : ∀ s', P s' → Exec L E log Q s') :
    Exec L E log Q s :=
  .step hp (fun l s' h' => (hu l s' h').1) fun s' h' => h _ (hu none s' h').2

/-- **The cut-point rule** (loops): if from each state satisfying `P`
(a loop head with its invariant) every execution reaches `Q` or another
`P` state with a smaller variant `μ`, then from each `P` state every
execution reaches `Q`. -/
theorem cut (P : State → Prop) (μ : State → Nat)
    (h : ∀ s, P s → Exec L E log (fun s' => Q s' ∨ (P s' ∧ μ s' < μ s)) s) :
    ∀ s, P s → Exec L E log Q s := by
  intro s
  induction hμ : μ s using Nat.strongRecOn generalizing s with
  | _ n ih =>
    intro hP
    refine (h s hP).bind fun s' hs' => ?_
    rcases hs' with hq | ⟨hP', hlt⟩
    · exact .done hq
    · exact ih _ (hμ ▸ hlt) s' rfl hP'

/-! ### Consequences for the open semantics -/

/-- A silent step of `openLTS` keeps the trace. -/
theorem silent_trace {c c' : State × List Event} (h : (openLTS L E).step c none c') : c' = (c'.1, c.2) := by
  obtain ⟨_, h⟩ := h; rcases c' with ⟨_, _⟩; simp at h; simp [h]

/-- **Every execution from `s` reaches `Q` first, or is on its way**:
an execution of `openLTS` from `(s, log)` either has passed a state
satisfying `Q`, reached silently, or is silent so far and still in
`Exec`. -/
theorem star {s : State} (h : Exec L E log Q s) {t : List Event} {c : State × List Event}
    (hr : Star (openLTS L E) (s, log) t c) :
    (t = [] ∧ c.2 = log ∧ Exec L E log Q c.1) ∨
      ∃ c₁, Star (openLTS L E) (s, log) [] c₁ ∧ c₁.2 = log ∧ Q c₁.1 ∧ Star (openLTS L E) c₁ t c := by
  induction h generalizing t c with
  | @done s hq => exact .inr ⟨(s, log), .refl _, rfl, hq, hr⟩
  | @step s hp hl hs ih =>
    cases hr with
    | refl => exact .inl ⟨rfl, rfl, .step hp hl hs⟩
    | @step _ c' _ l tr hst hrest =>
      obtain rfl := hl l c'.1 hst.1
      have hc' := silent_trace hst
      rw [hc'] at hrest hst
      rcases ih c'.1 hst.1 hrest with ⟨rfl, h2, h3⟩ | ⟨c₁, h1, h2, h3, h4⟩
      · exact .inl ⟨rfl, h2, h3⟩
      · exact .inr ⟨c₁, by simpa using Star.step hst h1, h2, h3, by simpa using h4⟩

/-- A state in `Exec` that does not satisfy `Q` is not `wrong`. -/
theorem not_wrong {s : State} (h : Exec L E log Q s) (hq : ¬ Q s) : s ≠ .wrong := by
  rintro rfl
  cases h with
  | done h => exact hq h
  | step hp _ _ => obtain ⟨_, h⟩ := hp; cases h

/-- A state in `Exec` that does not satisfy `Q` is not `refused`. -/
theorem not_refused {s : State} (h : Exec L E log Q s) (hq : ¬ Q s) : s ≠ .refused := by
  rintro rfl
  cases h with
  | done h => exact hq h
  | step hp _ _ => obtain ⟨_, h⟩ := hp; cases h

/-- **No undefined behaviour before `Q`**: an execution from `s` that
reaches undefined behaviour has passed a state satisfying `Q` (when
`wrong` itself does not satisfy `Q`). -/
theorem not_ub {s : State} (h : Exec L E log Q s) (hw : ¬ Q .wrong) {t : List Event} {c : State × List Event}
    (hr : Star (openLTS L E) (s, log) t c) (hub : (openLTS L E).ub c) :
    ∃ c₁, Star (openLTS L E) (s, log) [] c₁ ∧ c₁.2 = log ∧ Q c₁.1 ∧ Star (openLTS L E) c₁ t c := by
  rcases h.star hr with ⟨-, -, h'⟩ | h'
  · rcases c with ⟨c, _⟩
    cases c <;> simp [openLTS] at hub
    exact absurd rfl (h'.not_wrong hw)
  · exact h'

/-- **No stuck state before `Q`**: an execution from `s` that has not
passed a state satisfying `Q` is not stuck. -/
theorem not_stuck {s : State} (h : Exec L E log Q s) {t : List Event} {c : State × List Event}
    (hr : Star (openLTS L E) (s, log) t c) (hq : ¬ Q c.1) (hn : ¬ ∃ c₁, Star (openLTS L E) (s, log) [] c₁ ∧
      c₁.2 = log ∧ Q c₁.1 ∧ Star (openLTS L E) c₁ t c) :
    ¬ (openLTS L E).Stuck c := by
  rcases h.star hr with ⟨-, h2, h3⟩ | h'
  · intro hs
    cases h3 with
    | done h => exact hq h
    | step hp _ _ =>
      obtain ⟨s', hs'⟩ := hp
      exact hs.2.2.2.2.2 none (s', c.2) ⟨by rw [h2]; exact hs', by simp⟩
  · exact absurd h' hn

/-- **Safety**: when every state satisfying `Q` is safe after `log`, so
is `s` (`Sem.Safe`: no execution reaches undefined behaviour). -/
theorem safe {s : State} (h : Exec L E log Q s) (hw : ¬ Q .wrong)
    (hq : ∀ s', Q s' → Safe (openLTS L E) (s', log)) : Safe (openLTS L E) (s, log) := by
  intro t hb
  cases hb with
  | ub hr hu =>
    obtain ⟨c₁, -, hc, hq₁, hr'⟩ := h.not_ub hw hr hu
    rcases c₁ with ⟨s₁, l₁⟩
    simp only at hc hq₁
    subst hc
    exact hq₁ |> hq s₁ |> (· t (.ub hr' hu))

/-- **A run to `Q` exists**: `Exec` is never vacuous. -/
theorem run {s : State} (h : Exec L E log Q s) :
    ∃ c, Star (openLTS L E) (s, log) [] c ∧ c.2 = log ∧ Q c.1 := by
  induction h with
  | @done s hq => exact ⟨(s, log), .refl _, rfl, hq⟩
  | @step s hp _ _ ih =>
    obtain ⟨s', hs'⟩ := hp
    obtain ⟨c, h1, h2, h3⟩ := ih s' hs'
    have hst : (openLTS L E).step (s, log) none (s', log) := ⟨hs', by simp⟩
    exact ⟨c, by simpa using Star.step hst h1, h2, h3⟩

/-- **No infinite execution avoids `Q`**: every infinite execution from
`s` passes a state satisfying `Q`. -/
theorem inf {s : State} (h : Exec L E log Q s) (x : InfExec (openLTS L E) (s, log)) : ∃ n, Q (x.st n).1 := by
  suffices key : ∀ s, Exec L E log Q s → ∀ k, x.st k = (s, log) → ∃ n, Q (x.st n).1 from
    key s h 0 x.start
  intro s h
  induction h with
  | @done s hq => intro k hk; exact ⟨k, by rw [hk]; exact hq⟩
  | @step s _ hl _ ih =>
    intro k hk
    have hst := x.steps k
    rw [hk] at hst
    obtain hn := hl _ _ hst.1
    rw [hn] at hst
    exact ih _ hst.1 (k + 1) (by rw [silent_trace hst])

end Exec

end VerifiedCC.Logic
