/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.Theorem

/-!
# heapsort: the machine-code corollary

`machine_spec : MachineSpec`, from the full description for the machine
code, `machine_run`, and word 0 of line 1 of `outputS` (`output_word`,
`TrackerTheorems/Heapsort/Math.lean`). `machine_run` is `machine_run_of`
of the proofs `main_spec` and `siftSpecOK`, and `machine_run_of` is
`Top.machine_run` of the program's facts (`facts_of`): from
`Main.compile_safe`, the unit's link (`linked_wf`), and the C theorem's
derivation from a startup memory with the image's placement facts
recorded and `main` at the link's address (`Top.reach_init`,
`Top.symsAt_of_imageStart`).
-/

namespace TrackerTheorems.Heapsort

/-- **The full description, for the machine code**, given `main`'s and
`sift`'s specifications: as `machine_run`. -/
theorem machine_run_of (hm : MainSpecOK) (hs : SiftSpecOK) :
    Common.MachineSpecOf [program] {} (Common.Outcome {} outputS) := Top.machine_run (facts_of hm hs)

/-- **The full description, for the machine code**: as `MachineSpec`,
with the outcome `Common.Outcome {} outputS` for the fact. -/
theorem machine_run : Common.MachineSpecOf [program] {} (Common.Outcome {} outputS) :=
  machine_run_of main_spec siftSpecOK

/-- **The machine-code corollary** (`Spec.lean`, `MachineSpec`), from the
full description. -/
theorem machine_spec : MachineSpec := machine_run.mono (Common.says_of_outcome output_bytes output_word)

end TrackerTheorems.Heapsort
