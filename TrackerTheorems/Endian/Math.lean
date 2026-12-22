/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Endian.Model
import TrackerTheorems.Text
import TrackerTheorems.Math.Hex

/-!
# endian: the fact about the model

Line 0 of `output` is `0807060504030201` (`output_line0`): x86-64
stores `0x0102030405060708` low byte first. The proof computes `line0`
alone (`line0_eq`): `output` is line 0, a newline, and the rest, and the
total, 1000 checksums, is never evaluated. `output`'s characters are
bytes (`output_bytes`). The module imports only the model,
`TrackerTheorems/Text.lean` and `TrackerTheorems/Math/Hex.lean`
(docs/design/TRACKER-THEOREMS.md, section 10.1).
-/

namespace TrackerTheorems.Endian

open TrackerTheorems.Common TrackerTheorems.Text

theorem line0_eq : line0 = "0807060504030201".toList := by decide +kernel

/-- **Line 0 of `output`** is `0807060504030201`: x86-64 stores
`0x0102030405060708` low byte first. -/
theorem output_line0 : Piece '\n' 0 "0807060504030201" outputS.toList := by
  rw [outputS_toList]
  unfold Piece output
  rw [line0_eq, List.append_assoc]
  rw [show ['\n'] ++ (hex8 (totalTo 1000) ++ ['\n']) = '\n' :: (hex8 (totalTo 1000) ++ ['\n']) from rfl]
  rw [List.splitOn_append_cons_self_of_not_mem (by decide)]
  rfl

theorem bytes_append {a b : List Char} (ha : Bytes a) (hb : Bytes b) : Bytes (a ++ b) := by
  intro ch hch
  rcases List.mem_append.1 hch with h | h
  · exact ha ch h
  · exact hb ch h

theorem hexDigit_lt (d : Nat) : (hexDigit d).toNat < 256 := by
  unfold hexDigit
  by_cases h : d < 16
  · have : ∀ d, d < 16 → (hexChars.getD d '0').toNat < 256 := by decide
    exact this d h
  · have e : hexChars.getD d '0' = '0' := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp [hexChars]; omega)]; rfl
    rw [e]; decide

theorem hex8_bytes (v : Nat) : Bytes (hex8 v) := by
  intro ch h
  simp only [hex8, hexText, List.mem_map] at h
  obtain ⟨_, -, rfl⟩ := h
  exact hexDigit_lt _

/-- `output`'s characters are bytes. -/
theorem output_bytes : Bytes outputS.toList := by
  rw [outputS_toList]
  refine bytes_append (bytes_append ?_ ?_) (bytes_append (hex8_bytes _) ?_)
  · rw [line0_eq]; unfold Bytes; decide
  · unfold Bytes; decide
  · unfold Bytes; decide

end TrackerTheorems.Endian
