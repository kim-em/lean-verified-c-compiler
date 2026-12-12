/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.Examples

/-!
# More regression examples on the flat machine

`bytecopy_flat`: the byte-copy fixture of `Spike/Examples.lean`
(`bytecopyProg`) on the flat machine, with the same trace as the source
(`bytecopy_spike`): the environment calls `main`, which copies `a`'s
address into `z` byte by byte, stores 42 through the copy, and returns
`a`, now 42. Each step is built from the step rules (`flat_step` tries
them in turn); the side conditions (no reserved byte touched, the bytes
mapped) are discharged by computation.
-/

namespace VerifiedCC.Spike.Examples

open VerifiedCC.Sem VerifiedCC.Spike.Flat

/-- One silent flat step of the forms `bytecopyProg` uses. -/
macro "flat_step" : tactic => `(tactic| first
  | refine Star.silent .seq ?_
  | refine Star.silent .skipSeq ?_
  | refine Star.silent .skipEnd ?_
  | refine Star.silent .ptrAdd ?_
  | refine Star.silent (.scope (by decide) (by decide)) ?_
  | refine Star.silent (.load (by
      simp [Touches, RunReserved, StackReserved, FCont.frame, Flat.evalExpr, FLocals.set, Mem.Chunk.size, lay,
        Flat.alignUp, VerifiedCC.Spike.blockAlign, bindParams, bytecopyMain] <;> decide) rfl) ?_
  | refine Star.silent (.store (by
      simp [Touches, RunReserved, StackReserved, FCont.frame, Flat.evalExpr, FLocals.set, Mem.Chunk.size, lay,
        Flat.alignUp, VerifiedCC.Spike.blockAlign, bindParams, bytecopyMain] <;> decide) rfl) ?_)

/-- The flat machine runs the byte copy: `main` returns 42. -/
theorem bytecopy_flat (fm : FloatModel) : ∃ m, Star (Flat.lts fm bytecopyProg lay) (.wait [] stk0 8192)
    [.callIn "main" [] [] [], .retOut 42] (.wait [] m 8192) := by
  apply Exists.intro
  refine Star.event (.callIn (sp' := 8192) (by simp) rfl rfl rfl (by simp [EnvTouches, StackReserved])
    (fun _ h => by cases h) .nil (envMem_refl _ _ _) ⟨by decide, by decide, by decide⟩ (by decide)) ?_
  repeat flat_step
  refine Star.silent (.ret (Bridge.FrameMem.refl _ _ _)) ?_
  exact Star.event (.retOut (by simp)) (.refl _)

end VerifiedCC.Spike.Examples
