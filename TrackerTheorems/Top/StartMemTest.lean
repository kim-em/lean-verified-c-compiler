/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Top.StartMem
import TrackerTheorems.Rgb.Program
import VerifiedCCSpec.Correctness

/-!
# The startup class, decided for a row

rgb's link (`TrackerTheorems/Rgb/Program.lean`, with a static `hex`
table, `putchar` from the environment and `main` exported) is of the
startup class (`Common.StartupClass`), by `decide` on
`Top.startupCheck`, for any options of the unit.
-/

namespace TrackerTheorems.Top

open VerifiedCC VerifiedCC.Main LeanCFrontend

theorem rgb_startupClass (o : Compile.Opts) :
    Common.StartupClass (srcOf Target.x86_64_linux [(o, Rgb.program)]) :=
  have h : startupCheck { target := Target.x86_64_linux, units := [Rgb.program], profile := fun _ => C.Profile.base } = true := by decide
  startupClass_of_check h

end TrackerTheorems.Top
