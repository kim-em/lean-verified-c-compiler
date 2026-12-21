/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Digits.Theorem

/-!
# digits: the machine-code corollary

`machine_run`, the full description for the machine code, is
`Top.machine_runM` of the program's facts (`facts`); `machine_spec`
follows from it as `c_spec` does from `c_run`.
-/

namespace TrackerTheorems.Digits

/-- **The full description, for the machine code**: as `MachineSpec`,
with the outcome `Common.Outcome outputS` for the fact. -/
theorem machine_run : Common.MachineSpecOf program (Common.Outcome outputS) := Top.machine_runM facts

/-- **The machine-code corollary** (`Spec.lean`, `MachineSpec`). -/
theorem machine_spec : MachineSpec :=
  machine_run.mono (Common.says_of_outcome (outputS_toList ▸ output_bytes) (outputS_toList ▸ output_line1))

end TrackerTheorems.Digits
