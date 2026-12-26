/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbSimInv
import TrackerTheorems.VCG.AmbSim
import VerifiedCC.Proof.Progress.Main

/-!
# The simulation relation for `Reach.sim`, and its side conditions

`SimR F L s sv`: the real configuration `s` against its view `sv`, with a
ghost `K`: related states and traces (`SRel`), the real state of the
fragment (`SFragS`), with the simulation's invariants (`SimInv`) and the
progress proof's (`PInv`: the jump and result-object invariants, and the
locals' shape at `va`), and the view with no frames and not
waiting (`ViewOK`).

For the open semantics (`openLTS`), every predicate `Reach.sim` reads
through `R` transfers: `StRel` relates `.wrong`, `.envWrong`, `.halted`,
`.trapped` and `.refused` each to itself, and relates no waiting state,
so a real final state is `.halted` (`simR_ub`, `simR_final`,
`simR_envBad`, `simR_trap`, `simR_fault`). The view is never waiting
(`simR_nw`, for any `W` of waiting states). A state returning to no
caller frame is not undefined (`ret_not_ub`, for `hQub`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Proof.Progress TrackerTheorems.Run

/-- The view: no frames, not waiting. -/
def ViewOK : State → Prop
  | .stmt _ _ _ stk _ | .expr _ _ _ _ stk _ | .ret _ _ _ stk _ => stk = []
  | .wait .. => False
  | _ => True

/-- The invariants `SInvAt.progress` asks besides `SInvAt`. -/
def PInv (F : Flags) (L : Linked) (s : State) : Prop :=
  JInv s ∧ RInv L s ∧ (F.va = true → VerifiedCC.Proof.CStep.StateShape s)

/-- **The simulation relation** (module documentation). -/
def SimR (F : Flags) (L : Linked) (s sv : State × List Event) : Prop :=
  ∃ K, SRel K s sv ∧ SFragS s.1 ∧ SimInv F L s.1 ∧ PInv F L s.1 ∧ ViewOK sv.1

section
variable {F : Flags} {L : Linked} {E : EnvSpec} {s sv : State × List Event}

theorem SimR.stRel (h : SimR F L s sv) : ∃ K, StRel K s.1 sv.1 := let ⟨K, hs, _⟩ := h; ⟨K, hs.2⟩

/-- The view is never waiting: no waiting state is related. -/
theorem simR_nw {W : State × List Event → Prop} (hW : ∀ c, W c → ∃ stk m, c.1 = .wait stk m)
    (h : SimR F L s sv) (hw : W sv) : False := by
  obtain ⟨K, hs⟩ := h.stRel
  obtain ⟨stk, m, e⟩ := hW sv hw
  rw [e] at hs; generalize s.1 = x at hs; cases hs

theorem simR_ub (h : SimR F L s sv) (hu : (openLTS L E).ub s) : (openLTS L E).ub sv := by
  obtain ⟨K, hs⟩ := h.stRel
  obtain ⟨s₁, t⟩ := s; obtain ⟨sv₁, tv⟩ := sv
  simp only [openLTS] at hu ⊢
  cases hs <;> simp_all

theorem simR_final (h : SimR F L s sv) (hf : (openLTS L E).final s) : (openLTS L E).final sv := by
  obtain ⟨K, hs⟩ := h.stRel
  obtain ⟨s₁, t⟩ := s; obtain ⟨sv₁, tv⟩ := sv
  simp only [openLTS] at hf ⊢
  cases hs <;> simp_all

theorem simR_envBad (h : SimR F L s sv) (hb : (openLTS L E).envBad s) : (openLTS L E).envBad sv := by
  obtain ⟨K, hs⟩ := h.stRel
  obtain ⟨s₁, t⟩ := s; obtain ⟨sv₁, tv⟩ := sv
  simp only [openLTS] at hb ⊢
  cases hs <;> simp_all

theorem simR_trap (h : SimR F L s sv) (ht : (openLTS L E).trap s) : (openLTS L E).trap sv := by
  obtain ⟨K, hs⟩ := h.stRel
  obtain ⟨s₁, t⟩ := s; obtain ⟨sv₁, tv⟩ := sv
  simp only [openLTS] at ht ⊢
  cases hs <;> simp_all

theorem simR_fault (h : SimR F L s sv) (hf : (openLTS L E).fault s) : (openLTS L E).fault sv := by
  obtain ⟨K, hs⟩ := h.stRel
  obtain ⟨s₁, t⟩ := s; obtain ⟨sv₁, tv⟩ := sv
  simp only [openLTS] at hf ⊢
  cases hs <;> simp_all

end

/-- A return state is not undefined: `hQub` for a `Q` of returns to no
caller frame. -/
theorem ret_not_ub {L : Linked} {E : EnvSpec} {Q : State × List Event → Prop}
    (hQ : ∀ c, Q c → ∃ v k a m, c.1 = .ret v k a [] m) : ∀ c, Q c → ¬ (openLTS L E).ub c := by
  intro c hq hu
  obtain ⟨v, k, a, m, e⟩ := hQ c hq
  obtain ⟨c₁, t⟩ := c
  simp only [openLTS] at hu e
  subst e; exact hu

end VerifiedCC.Logic.VCG
