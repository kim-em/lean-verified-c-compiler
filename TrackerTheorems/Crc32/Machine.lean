/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Crc32.Theorem

/-!
# crc32: the machine-code corollary

`machine_spec : MachineSpec`, from the full description for the
machine code, `machine_run`, and line 0 of `output` (`output_line0`).
`machine_run` is `Top.machine_runM` of the program's facts (`facts`):
from `Main.compile_safe`, the unit's link (`linked_wf`), and the C
theorem's derivation from a startup memory with the image's placement
facts recorded (`Top.reach_init`).
-/

namespace TrackerTheorems.Crc32

/-- **The full description, for the machine code**: as
`MachineSpec`, with the outcome `Common.Outcome outputS` for the fact. -/
theorem machine_run : Common.MachineSpecOf program (Common.Outcome outputS) := Top.machine_runM facts

/-- **The machine-code corollary** (`Spec.lean`, `MachineSpec`), from the
full description. -/
theorem machine_spec : MachineSpec :=
  machine_run.mono (Common.says_of_outcome (outputS_toList ▸ output_bytes) (outputS_toList ▸ output_line0))

end TrackerTheorems.Crc32
