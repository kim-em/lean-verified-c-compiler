/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Ptrdiff.Model
import TrackerTheorems.Text

/-!
# ptrdiff: the fact about the model

The specification's output is the program's expected output
(`output_eq`, `outputS_toList`), and its line 9 is `9 5`
(`output_line9`): 9 first occurs at index 5. `outputS`'s characters are
bytes (`output_bytes`). Both are by computation on the specification.
The module imports only the model and `TrackerTheorems/Text.lean`, and
through the model `TrackerTheorems/Math/Decimal.lean`
(docs/design/TRACKER-THEOREMS.md, section 10.1).
-/

namespace TrackerTheorems.Ptrdiff

/-- The specification's output is the program's expected output
(a copy of `scripts/tracker/classics/ptrdiff.expected`), by computation
on the copied literal. The theorem does not read the file: the tracker's
run comparison (`tests/tracker_test.py`) checks gcc's and clang's runs of
the program against it. -/
theorem output_eq : output = "0 -1\n1 1\n2 6\n3 0\n4 2\n5 4\n6 7\n7 -1\n8 11\n9 5\n".toList := by
  decide +kernel

/-- `outputS`'s characters are `output`'s. -/
theorem outputS_toList : outputS.toList = output := output_eq.symm

/-- **Line 9 of the output** is `9 5`: 9 first occurs at index 5. -/
theorem output_line9 : Text.Piece '\n' 9 "9 5" outputS.toList := by
  rw [outputS_toList]
  unfold Text.Piece
  decide +kernel

/-- The output's characters are bytes. -/
theorem output_bytes : Text.Bytes outputS.toList := by
  rw [outputS_toList]
  unfold Text.Bytes
  decide +kernel

end TrackerTheorems.Ptrdiff
