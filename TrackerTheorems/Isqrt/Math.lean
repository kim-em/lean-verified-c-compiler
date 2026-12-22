/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Isqrt.Model
import TrackerTheorems.Text
import TrackerTheorems.Math.Decimal

/-!
# isqrt: the fact about the model

Piece 7 of `output`, split at spaces, is `3162`, the integer square root
of `10 ^ 7` (`output_piece7`), and `output`'s characters are bytes
(`output_bytes`). The proof of the piece evaluates the first eight
entries (`output_cons`), not the sum, whose million terms the kernel is
never asked to compute: `output` is those entries, a space, and the
rest, whatever the rest is. The module imports only the model,
`TrackerTheorems/Text.lean` and `TrackerTheorems/Math/Decimal.lean`
(docs/design/TRACKER-THEOREMS.md, section 10.1).
-/

namespace TrackerTheorems.Isqrt

open TrackerTheorems.Common TrackerTheorems.Text

/-- The first eight entries, the last but for its space. -/
def first8 : List Char := "1 3 10 31 100 316 1000 3162".toList

/-- `output` from its first eight entries: `first8`, a space, and the
rest. -/
theorem output_cons : ∃ rest, output = first8 ++ ' ' :: rest := by
  obtain ⟨rest, hr⟩ := line0_prefix (show 8 ≤ 13 by omega)
  have h8 : line0 8 = first8 ++ [' '] := by decide +kernel
  refine ⟨rest ++ (decimal (sumTo 1000000) ++ ['\n']), ?_⟩
  rw [output, hr, h8]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- **Piece 7 of `output`, split at spaces, is `3162`**: the integer
square root of `10 ^ 7`. -/
theorem output_piece7 : Piece ' ' 7 "3162" outputS.toList := by
  obtain ⟨rest, h⟩ := output_cons
  unfold Piece
  rw [outputS_toList, h, List.splitOn_append_cons_self, List.getElem?_append_left (by decide)]
  decide

/-! ### Bytes -/

theorem bytes_decimal_nl (n : Nat) : Bytes (decimal n ++ ['\n']) :=
  Bytes.append (decimal_bytes n) (by intro ch h; simp at h; subst h; decide)

theorem entry_bytes (k : Nat) : Bytes (entry k) :=
  Bytes.append (decimal_bytes _) (by intro ch h; simp at h; subst h; split <;> decide)

theorem line0_bytes (k : Nat) : Bytes (line0 k) := by
  induction k with
  | zero => intro ch h; simp [line0] at h
  | succ k ih => exact Bytes.append ih (entry_bytes _)

/-- `output`'s characters are bytes. -/
theorem output_bytes : Bytes outputS.toList := by
  rw [outputS_toList]
  exact Bytes.append (line0_bytes _) (bytes_decimal_nl _)

end TrackerTheorems.Isqrt
