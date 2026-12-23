/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.ImageCommons

/-!
# Facts of the commons model for the handoff (issue #1167)

`ImageCommons.checkFileCommons_nil` gives, from an accepted common
check, the model `M` of `modelCommons` and its link, the trusted
`Link.linkWith` of the commons and `M.ours ++ M.foreign`. The handoff to
`Main.LinkedFrom` (`Main.Handoff.linkedFrom_of_checkCommons`) also needs
two facts of that model, which the opaque path gets from `ImageCheck.model`
(`model_parts`, `PieTransfer.model_alignErrors`):

* `modelCommons_foreign`: every component of the model's foreign part
  (the evidence components and the opaque one) is foreign;
* `modelCommons_alignErrors`: when the model reports no problem, the
  placed pieces of our units are aligned (`alignErrors`, which the model
  reports among its problems).

Both are proved from `modelCommons`'s result, not checked: they add no
check and no refusal.
-/

namespace VerifiedCC.Target.ImageCommons

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkCheck VerifiedCC.Target.ImageCheck
open VerifiedCC.Target.CommonEvidence

/-- **The commons model's foreign part is foreign**: every component of
`M.foreign`, the evidence components and the opaque one, has
`foreign = true`, whatever problems the model reports. -/
theorem modelCommons_foreign {f : Elf.File} {R : RawImage} {units : List CompiledUnit}
    {contracts : List ForeignFn} {envRet : Label} {w : InputWitness} {g : Gathered} {ps : List Problem}
    {M : CommonModel} (h : modelCommons f R units contracts envRet w g = .ok (ps, M)) :
    ∀ c ∈ M.foreign, c.foreign = true := by
  unfold modelCommons at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · simp only [pure, bind, Except.pure, Except.bind] at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      intro c hc
      simp only [CommonModel.foreign, List.mem_append, List.mem_map, List.mem_singleton] at hc
      rcases hc with ⟨_, -, rfl⟩ | rfl <;> rfl
    · simp [throw, throwThe, MonadExceptOf.throw, throwThe] at h
  · simp [throw, throwThe, MonadExceptOf.throw, throwThe, bind, Except.bind] at h

/-- **An unproblematic commons model has aligned placements**: when
`modelCommons` reports no problem, no placed piece of our units misses
its section's alignment (`alignErrors` of `placements units M.ours`, one
of the problems the model reports). -/
theorem modelCommons_alignErrors {f : Elf.File} {R : RawImage} {units : List CompiledUnit}
    {contracts : List ForeignFn} {envRet : Label} {w : InputWitness} {g : Gathered} {M : CommonModel}
    (h : modelCommons f R units contracts envRet w g = .ok ([], M)) :
    alignErrors (placements units M.ours) = [] := by
  unfold modelCommons at h
  obtain ⟨ours, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · simp only [pure, bind, Except.pure, Except.bind] at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hps, rfl⟩ := h
      simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at hps
      exact hps.1.2
    · simp [throw, throwThe, MonadExceptOf.throw, throwThe] at h
  · simp [throw, throwThe, MonadExceptOf.throw, throwThe, bind, Except.bind] at h

end VerifiedCC.Target.ImageCommons
