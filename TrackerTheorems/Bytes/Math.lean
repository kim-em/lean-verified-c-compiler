/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Bytes.Model
import TrackerTheorems.Text
import TrackerTheorems.Math.Hex
import TrackerTheorems.Math.Decimal

/-!
# bytes: the fact about the model

Field 0 of `output`, cut at spaces, is `9be17165`, FNV-1a of eight zero
bytes, the hash of 0 (`output_piece0`), and `output`'s characters are
bytes (`output_bytes`). The proof of the field evaluates `fnv 0` only
(`output_cons`); `accTo 200000` is never evaluated. The module imports
only the model, `TrackerTheorems/Text.lean`,
`TrackerTheorems/Math/Hex.lean` and `TrackerTheorems/Math/Decimal.lean`
(docs/design/TRACKER-THEOREMS.md, section 10.1).
-/

namespace TrackerTheorems.Bytes

open TrackerTheorems.Common TrackerTheorems.Text

theorem hashes_prefix : ∀ n, ∃ r, hashes (n + 1) = hashes 1 ++ r
  | 0 => ⟨[], by simp⟩
  | n + 1 => by
    obtain ⟨r, h⟩ := hashes_prefix n
    exact ⟨r ++ (hex8 (fnv (n + 1)) ++ [if n + 1 = 7 then '\n' else ' ']), by
      rw [hashes_succ_eq (n + 1), h, List.append_assoc]⟩

/-- `output` from its first hash: `fnv 0`'s digits, a space, and the rest. -/
theorem output_cons : ∃ rest, output = hex8 (fnv 0) ++ ' ' :: rest := by
  obtain ⟨r, h⟩ := hashes_prefix 7
  refine ⟨r ++ (hex8 (accTo 200000) ++ ['\n']), ?_⟩
  have h1 : hashes 1 = hex8 (fnv 0) ++ [' '] := rfl
  rw [output, h, h1]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem fnv_zero : fnv 0 = 0x9be17165 := by decide

/-- **Field 0 of `output`**, cut at spaces, is `9be17165`: FNV-1a of
eight zero bytes. -/
theorem output_piece0 : Piece ' ' 0 "9be17165" outputS.toList := by
  obtain ⟨rest, h⟩ := output_cons
  have hn : ' ' ∉ hex8 (fnv 0) := by rw [fnv_zero]; decide
  unfold Piece
  rw [outputS_toList, h, List.splitOn_append_cons_self_of_not_mem hn]
  simp only [List.getElem?_cons_zero, Option.some.injEq]
  rw [fnv_zero]; decide

/-! ### Bytes -/

theorem hexChars_bytes : ∀ c ∈ hexChars, c.toNat < 256 := by decide

theorem hexDigit_byte (d : Nat) : (hexDigit d).toNat < 256 := by
  unfold hexDigit
  rw [List.getD_eq_getElem?_getD]
  cases h : hexChars[d]? with
  | none => decide
  | some c => exact hexChars_bytes c (List.mem_of_getElem? h)

theorem hex8_bytes (v : Nat) : Bytes (hex8 v) := by
  intro ch h
  simp only [hex8, hexText, List.mem_map] at h
  obtain ⟨_, -, rfl⟩ := h
  exact hexDigit_byte _

theorem hashes_bytes : ∀ n, Bytes (hashes n)
  | 0 => by intro ch h; simp [hashes] at h
  | n + 1 => Bytes.append (hashes_bytes n)
      (Bytes.append (hex8_bytes _) (by intro ch h; simp at h; subst h; split <;> decide))

/-- `output`'s characters are bytes. -/
theorem output_bytes : Bytes outputS.toList := by
  rw [outputS_toList]
  exact Bytes.append (hashes_bytes 8) (Bytes.append (hex8_bytes _) (by intro ch h; simp at h; subst h; decide))

end TrackerTheorems.Bytes
