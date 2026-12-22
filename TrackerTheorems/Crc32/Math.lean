/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Crc32.Model
import TrackerTheorems.Text
import TrackerTheorems.Math.Hex
import TrackerTheorems.Math.Decimal

/-!
# crc32: the fact about the model

Line 0 of `output` is `cbf43926` (`output_line0`), the standard check
value of CRC-32, and `output`'s characters are bytes (`output_bytes`).
The proof of the line evaluates the first line only (`line0_eq`: the
table's entries at the nine indices the fold reaches, and the fold over
the nine bytes), not the CRC of `bufBytes`: `output` is that line, a
newline and the rest, whatever the rest is. The module imports only the
model, `TrackerTheorems/Text.lean`, `TrackerTheorems/Math/Hex.lean` and
`TrackerTheorems/Math/Decimal.lean` (docs/design/TRACKER-THEOREMS.md,
section 10.1).
-/

namespace TrackerTheorems.Crc32

open TrackerTheorems.Common TrackerTheorems.Text

/-- **The first line**: the CRC of `"123456789"` is `cbf43926`, by
evaluation of the table's entries the fold reaches and of the fold. -/
theorem line0_eq : hex8 (crcBytes checkBytes) = "cbf43926".toList := by decide +kernel

/-- **Line 0 of `output`** is `cbf43926`, the CRC-32 of `"123456789"`. -/
theorem output_line0 : Piece '\n' 0 "cbf43926" outputS.toList := by
  rw [outputS_toList]
  unfold Piece output
  rw [line0_eq, List.splitOn_append_cons_self, List.getElem?_append_left (by decide)]
  decide

/-! ### Bytes -/

theorem bytes_hexText (ss : List Nat) (v : Nat) : Bytes (hexText ss v) := by
  intro ch h
  simp only [hexText, List.mem_map] at h
  obtain ⟨s, -, rfl⟩ := h
  unfold hexDigit
  rw [List.getD_eq_getElem?_getD]
  by_cases hd : (v >>> s) &&& 15 < 16
  · rw [List.getElem?_eq_getElem (by simpa [hexChars] using hd)]
    have : ∀ i : Fin 16, (hexChars[i.1]'(by simp [hexChars])).toNat < 256 := by decide
    exact this ⟨_, hd⟩
  · rw [List.getElem?_eq_none (by simp [hexChars]; omega)]
    decide

/-- `output`'s characters are bytes. -/
theorem output_bytes : Bytes outputS.toList := by
  rw [outputS_toList]
  refine Bytes.append (bytes_hexText _ _) ?_
  intro ch h
  simp only [List.mem_cons] at h
  rcases h with rfl | h
  · decide
  · rcases List.mem_append.1 h with h | h
    · exact bytes_hexText _ _ ch h
    · simp at h; subst h; decide

end TrackerTheorems.Crc32
