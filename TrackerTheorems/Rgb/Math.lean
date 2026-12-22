/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Rgb.Model
import TrackerTheorems.Text

/-!
# rgb: the fact about the model

The specification's output is the program's expected output
(`output_eq`, `outputS_toList`), and its first field, up to its first
space, is `#0040ff` (`output_first`): at weight 0 the blend is the
second colour exactly. `outputS`'s characters are bytes
(`output_bytes`). Both are by computation on the specification. The
module imports only the model and `TrackerTheorems/Text.lean`
(docs/design/TRACKER-THEOREMS.md, section 10.1).
-/

namespace TrackerTheorems.Rgb

/-- The specification's output is the program's expected output
(a copy of `scripts/tracker/classics/rgb.expected`, against which
`tests/tracker_test.py` checks gcc's and clang's runs of the program), by
computation on the copied literal. -/
theorem output_eq : output = "#0040ff #334ccc #665999 #996666 #cc7333 #ff8000\n#81866f\n".toList := by
  decide +kernel

/-- `outputS`'s characters are `output`'s. -/
theorem outputS_toList : outputS.toList = output := output_eq.symm

/-- **The first field of the output**, up to its first space, is the
blend at weight 0, `#0040ff`. -/
theorem output_first : Text.Piece ' ' 0 "#0040ff" outputS.toList := by
  rw [outputS_toList]
  unfold Text.Piece
  decide +kernel

/-- The output's characters are bytes. -/
theorem output_bytes : Text.Bytes outputS.toList := by
  rw [outputS_toList]
  unfold Text.Bytes
  decide +kernel

end TrackerTheorems.Rgb
