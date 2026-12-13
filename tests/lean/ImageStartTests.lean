/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.Correctness
import VerifiedCC.C.SemTestsR1

/-!
# The statements' initial states match the loaded image (PR 21's second review)

`Main.ImageStart` restricts the initial states the statements choose
from, and of which the safe-program corollary asks safety, to those whose
startup memory matches the loaded image (`Main.ImageMem`). The startup
memory `SemTestsR1.mE` of `int *p; int main(void) { p; ... }` holds,
besides the blocks of `p` and `main`, a block of the environment's own
static storage (`C.EnvStatic`): it is a startup memory of the source
(`SemTestsR1.env_static_startup`), so `C.openInit` admits it, but it
matches no image (`env_static_not_image`), whatever the link and the
loaded state. Such a block (one filling the address space, say) made the
safety premise unsatisfiable for programs the image runs safely.
-/

namespace ImageStartTests

open VerifiedCC VerifiedCC.C VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTests

/-- The unit of `SemTestsR1.LE`, with a tag. -/
def unitsE : List (Compile.Opts × CFrontend.Ast.Program) := [({ unitTag := "u" }, unitE)]

theorem srcOf_unitsE : Main.srcOf unitsE = SemTestsR1.LE := rfl

/-- `mE`, with the environment's private block, is a startup memory of
the source but matches no loaded image. -/
theorem env_static_not_image (L : Target.Link.Linked) (s₀ : MachineState) :
    InitMem (Main.srcOf unitsE) mE ∧ ¬ Main.ImageMem unitsE L s₀ mE := by
  refine ⟨env_static_startup, fun h => ?_⟩
  have h1 := h.1
  have : (Main.srcOf unitsE).syms.length = 2 := by decide
  rw [this] at h1
  cases h1

end ImageStartTests
