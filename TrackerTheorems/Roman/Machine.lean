/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Roman.Theorem

/-!
# roman: the machine-code corollary

`machine_spec : MachineSpec`, from the full description for the
machine code, `machine_run`, and line 57 of `output` (`output_piece57`,
`TrackerTheorems/Roman/Math.lean`). `machine_run` is `Top.machine_run`
of the program's facts (`facts`): from `Main.compile_safe`, the unit's
link (`linked_wf`), and the C theorem's derivation from a startup memory
with the image's placement facts recorded and `main` at the link's
address (`Top.reach_init`, `Top.symsAt_of_imageStart`).
-/

namespace TrackerTheorems.Roman

/-- **The full description, for the machine code**: as
`MachineSpec`, with the outcome `Common.Outcome {} outputS` for the fact. -/
theorem machine_run : Common.MachineSpecOf [program] {} (Common.Outcome {} outputS) := Top.machine_run facts

/-- **The machine-code corollary** (`Spec.lean`, `MachineSpec`), from the
full description. -/
theorem machine_spec : MachineSpec := machine_run.mono (Common.says_of_outcome output_bytes output_piece57)

end TrackerTheorems.Roman
