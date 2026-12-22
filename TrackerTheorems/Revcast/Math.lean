/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Revcast.Model
import TrackerTheorems.Text

/-!
# revcast: the fact about the model

The first space-separated piece of `output` is `desserts`, `stressed`
reversed (`output_piece0`), and `output`'s characters are bytes
(`output_bytes`), both by evaluation on this instance (`decide`). The
module imports only the model and `TrackerTheorems/Text.lean`
(docs/design/TRACKER-THEOREMS.md, section 10.1).
-/

namespace TrackerTheorems.Revcast

open TrackerTheorems.Text

/-- **The first space-separated piece of `output`** is `desserts`:
`stressed` reversed. -/
theorem output_piece0 : Piece ' ' 0 "desserts" outputS.toList := by
  rw [outputS_toList]; unfold Piece; decide +kernel

/-- `output`'s characters are bytes. -/
theorem output_bytes : Bytes outputS.toList := by
  rw [outputS_toList]; unfold Bytes; decide +kernel

end TrackerTheorems.Revcast
