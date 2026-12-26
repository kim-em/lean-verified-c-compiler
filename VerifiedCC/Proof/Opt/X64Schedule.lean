/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.X64
import VerifiedCC.Proof.Opt.PromoteX64

/-!
# The schedule keeps x86-64's checks

docs/design/OPT.md, section 2.1, *Back-end facts are separate*. Every
pass of the schedule meets x86-64's obligation (`X64Keeps`,
`Proof/Opt/X64.lean`): `schedule_x64Keeps`, from slot promotion's
(`promote_x64Keeps`), constant folding's (`fold_x64Keeps`) and
compare-and-branch's (`cmpbr_x64Keeps`); so the checks after the middle
end at a level, in their strict form (`ShapeExtraI`), follow from those
of `middle` (`middleAt_x64`).
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Opt

theorem schedule_x64Keeps : ∀ P ∈ schedule, X64Keeps P := by
  intro P h
  simp only [schedule, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact promote_x64Keeps
  · exact fold_x64Keeps
  · exact cmpbr_x64Keeps

/-- The checks after the middle end at a level, in their strict form
(`ShapeExtraI`), follow from those of `middle`. -/
theorem middleAt_x64 (o : Opts) {lc : Lc.Unit} (h₁ : Backend.X64.Select.ShapeExtraI (middle lc))
    (h₂ : progExtra (middle lc) = true) :
    Backend.X64.Select.ShapeExtraI (middleAt o lc) ∧ progExtra (middleAt o lc) = true := by
  unfold middleAt
  rw [run_eq_runOn]
  have h := runOn_x64 schedule schedule_x64Keeps o h₁ h₂
  rw [prune_of_shapeExtra h.1]
  exact h

end VerifiedCC.Proof.Opt
