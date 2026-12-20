/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Alloc.Fwd

/-!
# `Alloc.correct`: the register allocator refines

docs/design/SSA.md, section 5.5 (A3). For every per-function renaming
`S` that respects the liveness of each function (`Regalloc.Respects`),
the units with every function `f` renamed by `S f` refine the originals
(`correct_gen`), by a lock-step backward simulation (`bsim`): every step
of the renamed units is a step of the originals with the same label
(`step_back`), and the renamed units step wherever the originals do
(`step_fwd`). The allocator's colouring respects liveness
(`Regalloc.respects`), so the allocator refines (`correct`).
-/

namespace VerifiedCC.Proof.Alloc

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx

variable {S : Func → VReg → VReg} (P : List Mx.Unit) (FL : Bridge.FlatLayout)

/-- The lock-step simulation of the original units by the renamed ones. -/
def bsim (hS : ∀ f, Regalloc.Respects f (liveIn f) (S f)) : BSim (Mx.lts (P.map (renU S)) FL (.windows FL)) (Mx.lts P FL (.windows FL)) where
  R _ t s := SR S t s
  final := by
    intro _ t s hr hf
    cases hr with
    | wait hstk =>
      cases hstk with
      | nil => exact .inr ⟨_, Star.refl _, trivial⟩
      | cons _ _ => exact hf.elim
    | halted => exact .inr ⟨_, Star.refl _, trivial⟩
    | run _ _ => exact hf.elim
    | fault => exact hf.elim
    | wrong => exact hf.elim
    | envWrong => exact hf.elim
    | trapped => exact hf.elim
  ub := by
    intro _ t s hr hu
    cases hr with
    | wrong => exact ⟨_, Star.refl _, .inl trivial⟩
    | _ => exact hu.elim
  envBad := by
    intro _ t s hr hu
    cases hr with
    | envWrong => exact ⟨_, Star.refl _, .inr trivial⟩
    | _ => exact hu.elim
  trap := by
    intro _ t s hr hu
    cases hr with
    | trapped => exact .inr ⟨_, Star.refl _, trivial⟩
    | _ => exact hu.elim
  progress := by
    intro _ t s hr hnf
    by_cases hex : ∃ l s1, Step P FL (.windows FL) s l s1
    · obtain ⟨l, s1, hs⟩ := hex
      obtain ⟨t1, ht⟩ := step_fwd P FL hS hr hs
      exact .inr (.inr (.inr (.inr ⟨l, t1, ht⟩)))
    · have hns : ∀ l s', ¬ (Mx.lts P FL (.windows FL)).step s l s' := fun l s' h => hex ⟨l, s', h⟩
      cases hr with
      | run _ _ => exact .inr (.inl ⟨_, Star.refl _, fun h => h, fun h => h, fun h => h, fun h => h, fun h => h, hns⟩)
      | wait hstk =>
        cases hstk with
        | nil => exact (hnf trivial).elim
        | cons _ _ =>
          exact .inr (.inl ⟨_, Star.refl _, fun h => h, fun h => h, fun h => h, fun h => h, fun h => h, hns⟩)
      | fault => exact .inr (.inr (.inl trivial))
      | wrong => exact .inl ⟨_, Star.refl _, .inl trivial⟩
      | envWrong => exact .inl ⟨_, Star.refl _, .inr trivial⟩
      | halted => exact (hnf trivial).elim
      | trapped => exact .inr (.inr (.inr (.inl trivial)))
  step := by
    intro _ t s l t' hr ht
    obtain ⟨s1, hs, hr'⟩ := step_back P FL hS hr ht
    exact .inr ⟨0, s1, hr', .inl (by simpa using Plus.step hs (Star.refl s1))⟩

/-- **Renaming by a liveness-respecting renaming refines.** -/
theorem correct_gen (hS : ∀ f, Regalloc.Respects f (liveIn f) (S f)) (f₀ : Bridge.Flat.FMem) :
    Refines (Mx.lts (P.map (renU S)) FL (.windows FL)) (Mx.init FL f₀) (Mx.lts P FL (.windows FL)) (Mx.init FL f₀) :=
  (bsim P FL hS).refines (i := 0) (SR.wait .nil)

/-- **The register allocator refines** (docs/design/SSA.md, 5.5, A3). -/
theorem correct (P : List Mx.Unit) (FL : Bridge.FlatLayout) (f₀ : Bridge.Flat.FMem) :
    Refines (Mx.lts (P.map Regalloc.unit) FL (.windows FL)) (Mx.init FL f₀) (Mx.lts P FL (.windows FL)) (Mx.init FL f₀) := by
  rw [unit_eq]
  exact correct_gen P FL Regalloc.respects f₀

end VerifiedCC.Proof.Alloc
