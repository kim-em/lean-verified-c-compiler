/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.Theorem

/-!
# heapsort: the machine-code corollary

`machine_spec_of : MainSpecOK → SiftSpecOK → MachineSpec`, from the full
description for the machine code, `machine_run_of`, and word 0 of line 1
of `output` (`output_word`). `machine_run_of` is `Top.machine_run` of
the program's facts (`facts_of`): from `Main.compile_safe`, the unit's
link (`linked_wf`), and the C theorem's derivation from a startup memory
with the image's placement facts recorded (`Top.reach_init`).
`machine_spec` is `machine_spec_of` of the proofs `main_spec` and
`siftSpecOK`.
-/

namespace TrackerTheorems.Heapsort

/-- **The full description, for the machine code**, given `main`'s and
`sift`'s specifications: as `MachineSpec`, with the outcome
`Common.Outcome outputS` for the fact. -/
theorem machine_run_of (hm : MainSpecOK) (hs : SiftSpecOK) :
    Common.MachineSpecOf program (Common.Outcome outputS) := Top.machine_run (facts_of hm hs)

/-- **The machine-code corollary** (`Spec.lean`, `MachineSpec`), from the
full description, given `main`'s and `sift`'s specifications. -/
theorem machine_spec_of (hm : MainSpecOK) (hs : SiftSpecOK) : MachineSpec :=
  (machine_run_of hm hs).mono
    (Common.says_of_outcome (outputS_toList ▸ output_bytes) (outputS_toList ▸ output_word))

/-- **The full description, for the machine code**: as `MachineSpec`,
with the outcome `Common.Outcome outputS` for the fact. -/
theorem machine_run : Common.MachineSpecOf program (Common.Outcome outputS) :=
  machine_run_of main_spec siftSpecOK

/-- **The machine-code corollary** (`Spec.lean`, `MachineSpec`). -/
theorem machine_spec : MachineSpec := machine_spec_of main_spec siftSpecOK

end TrackerTheorems.Heapsort
