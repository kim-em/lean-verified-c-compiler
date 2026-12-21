/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Lcg.Theorem

/-!
# lcg: the machine-code corollary

`machine_spec_of : MainSpecOK → RandSpecOK → MachineSpec`, from the full
description for the machine code, `machine_run_of`, and the first
space-separated piece of `output` (`output_piece0`). `machine_run_of` is
`Top.machine_run` of the program's facts (`facts_of`): from
`Main.compile_safe`, the unit's link (`linked_wf`), and the C theorem's
derivation from a startup memory with the image's placement facts
recorded (`Top.reach_init`). `machine_spec` is `machine_spec_of` of the
proofs `main_spec` and `randSpecOK`.
-/

namespace TrackerTheorems.Lcg

/-- **The full description, for the machine code**, given `main`'s and
`rand_seeded`'s specifications: as `MachineSpec`, with the outcome
`Common.Outcome outputS` for the fact. -/
theorem machine_run_of (hm : MainSpecOK) (hr : RandSpecOK) :
    Common.MachineSpecOf program (Common.Outcome outputS) := Top.machine_run (facts_of hm hr)

/-- **The machine-code corollary** (`Spec.lean`, `MachineSpec`), from the
full description, given `main`'s and `rand_seeded`'s specifications. -/
theorem machine_spec_of (hm : MainSpecOK) (hr : RandSpecOK) : MachineSpec :=
  (machine_run_of hm hr).mono
    (Common.says_of_outcome (outputS_toList ▸ output_bytes) (outputS_toList ▸ output_piece0))

/-- **The full description, for the machine code**: as `MachineSpec`,
with the outcome `Common.Outcome outputS` for the fact. -/
theorem machine_run : Common.MachineSpecOf program (Common.Outcome outputS) :=
  machine_run_of main_spec randSpecOK

/-- **The machine-code corollary** (`Spec.lean`, `MachineSpec`). -/
theorem machine_spec : MachineSpec := machine_spec_of main_spec randSpecOK

end TrackerTheorems.Lcg
