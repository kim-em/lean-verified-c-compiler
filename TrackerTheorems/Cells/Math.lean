/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Cells.Model
import TrackerTheorems.Text

/-!
# cells: the fact about the model

Line 0 of `outputS` is `63042` (`output_line0`): the first chain has 63
links and ends in 42. `outputS`'s characters are bytes
(`output_bytes`), and the specification's output is the program's
expected output (`output_eq`). All are by computation on the
specification. The module imports only the model and
`TrackerTheorems/Text.lean` (docs/design/TRACKER-THEOREMS.md, section
10.1).
-/

namespace TrackerTheorems.Cells

/-- `outputS`'s characters are `output`'s. -/
theorem outputS_toList : outputS.toList = output := by
  simp [outputS]

/-- The specification's output is the program's expected output
(a copy of `scripts/tracker/classics/cells.expected`), by computation
on the copied literal. The theorem does not read the file, and no test
compares the copy with it: the tracker's run comparison
(`tests/tracker_test.py`) checks the program's runs against the file,
GCC's (the check is skipped on a host without GCC) and Clang's when
Clang is available. -/
theorem output_eq : output = "63042\n54042\n45042\n36042\n27042\n18042\n9042\n42\n".toList := by
  decide +kernel

/-- **Line 0 of `outputS`** is `63042`: the first chain has 63 links and
ends in 42. -/
theorem output_line0 : Text.Piece '\n' 0 "63042" outputS.toList := by
  rw [outputS_toList]
  unfold Text.Piece
  decide +kernel

/-- `outputS`'s characters are bytes. -/
theorem output_bytes : Text.Bytes outputS.toList := by
  rw [outputS_toList]
  unfold Text.Bytes
  decide +kernel

end TrackerTheorems.Cells
