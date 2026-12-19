/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.Pass
import VerifiedCC.Compile.Pipeline

/-!
# The x86-64 back end's obligation on the passes

docs/design/OPT.md, section 2.1, *Back-end facts are separate*.
`ShapeExtra` (x86-64 selection's own premise) and `progExtra` (with the
x86-64 frame's slot alignments) are the checks after the middle end
(`checkLinearised`), not part of `Opt.Pre`: each back end adds its own
preservation obligation for its pass list. `X64Keeps P` is x86-64's;
`schedule_x64Keeps` proves it of every pass of the schedule, and
`runOn_x64` carries the checks through the passes of a level.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Opt

/-- **x86-64's obligation**: the pass keeps the checks after the middle
end. -/
def X64Keeps (P : Pass) : Prop :=
  ∀ g, Backend.X64.Select.ShapeExtra g → progExtra g = true →
    Backend.X64.Select.ShapeExtra (P.unit g) ∧ progExtra (P.unit g) = true

theorem schedule_x64Keeps : ∀ P ∈ schedule, X64Keeps P := by
  intro P h; simp [schedule] at h

theorem foldl_x64 : ∀ (qs : List Pass), (∀ P ∈ qs, X64Keeps P) → ∀ g,
    Backend.X64.Select.ShapeExtra g → progExtra g = true →
      Backend.X64.Select.ShapeExtra (qs.foldl (fun g P => P.unit g) g) ∧
        progExtra (qs.foldl (fun g P => P.unit g) g) = true
  | [], _, _, h₁, h₂ => ⟨h₁, h₂⟩
  | P :: qs, h, g, h₁, h₂ => by
    obtain ⟨h₁', h₂'⟩ := h P List.mem_cons_self g h₁ h₂
    exact foldl_x64 qs (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)) _ h₁' h₂'

/-- The checks after the middle end hold through the passes of a level. -/
theorem runOn_x64 (ps : List Pass) (h : ∀ P ∈ ps, X64Keeps P) (o : Opts) {g : Cfg.Unit}
    (h₁ : Backend.X64.Select.ShapeExtra g) (h₂ : progExtra g = true) :
    Backend.X64.Select.ShapeExtra (runOn ps o g) ∧ progExtra (runOn ps o g) = true :=
  foldl_x64 _ (fun P hP => h P (List.mem_filter.mp hP).1) g h₁ h₂

/-- The checks after the middle end at a level follow from those of
`middle`. -/
theorem middleAt_x64 (o : Opts) {lc : Lc.Unit} (h₁ : Backend.X64.Select.ShapeExtra (middle lc))
    (h₂ : progExtra (middle lc) = true) :
    Backend.X64.Select.ShapeExtra (middleAt o lc) ∧ progExtra (middleAt o lc) = true := by
  unfold middleAt
  rw [run_eq_runOn]
  exact runOn_x64 schedule schedule_x64Keeps o h₁ h₂

end VerifiedCC.Proof.Opt
