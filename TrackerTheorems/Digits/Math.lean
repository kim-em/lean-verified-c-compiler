/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Digits.Model
import TrackerTheorems.Text
import TrackerTheorems.Math.Decimal

/-!
# digits: the fact about the model

Line 1 of `output` is `333328333350000` (`output_line1`): the squares
below 100000 sum to 333328333350000. The proof uses the closed form of
the sum (`six_sumSq`, `sumSq_100000`, `TrackerTheorems/Digits/Model.lean`),
not its 100000 terms, and not the values of `v`: `output` is a text
without a newline, a newline, and the sum's line (`output_cons`),
whatever that text is. `output`'s characters are bytes
(`output_bytes`). The module imports only the model,
`TrackerTheorems/Text.lean` and `TrackerTheorems/Math/Decimal.lean`
(docs/design/TRACKER-THEOREMS.md, section 10.1).
-/

namespace TrackerTheorems.Digits

open TrackerTheorems.Common TrackerTheorems.Text

theorem not_nl_pieces (k : Nat) (hk : k ≤ 19) : '\n' ∉ pieces k := by
  induction k with
  | zero => simp [pieces]
  | succ k ih =>
    rw [pieces_succ]
    intro h
    rcases List.mem_append.1 h with h | h
    · exact ih (by omega) h
    · simp only [piece, List.mem_append] at h
      rcases h with h | h
      · exact newline_not_mem_decimal _ h
      · simp at h; omega

/-- `output` is a text without a newline, a newline, and the sum's line. -/
theorem output_cons : ∃ P, '\n' ∉ P ∧ output = P ++ '\n' :: (decimal (sumSq 100000) ++ ['\n']) := by
  refine ⟨pieces 19 ++ decimal (val 19), ?_, ?_⟩
  · intro h
    rcases List.mem_append.1 h with h | h
    · exact not_nl_pieces 19 (by omega) h
    · exact newline_not_mem_decimal _ h
  · simp [output, firstLine, pieces_succ, piece, List.append_assoc]

/-- **Line 1 of `output`** is `333328333350000`: the sum of the squares
below 100000. -/
theorem output_line1 : Piece '\n' 1 "333328333350000" outputS.toList := by
  obtain ⟨P, hP, h⟩ := output_cons
  unfold Piece
  rw [outputS_toList, h, List.splitOn_append_cons_self_of_not_mem hP,
    List.splitOn_append_cons_self_of_not_mem (newline_not_mem_decimal _), sumSq_100000]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq]
  decide

/-! ### Bytes -/

theorem bytes_append {a b : List Char} (ha : Bytes a) (hb : Bytes b) : Bytes (a ++ b) := by
  intro ch hch
  rcases List.mem_append.1 hch with h | h
  · exact ha ch h
  · exact hb ch h

theorem bytes_decimal_nl (n : Nat) : Bytes (decimal n ++ ['\n']) :=
  bytes_append (decimal_bytes n) (by intro ch h; simp at h; subst h; decide)

/-- `output`'s characters are bytes. -/
theorem output_bytes : Bytes outputS.toList := by
  rw [outputS_toList]
  have hp : ∀ k, Bytes (pieces k) := by
    intro k
    induction k with
    | zero => intro ch h; simp [pieces] at h
    | succ k ih =>
      rw [pieces_succ]
      refine bytes_append ih (bytes_append (decimal_bytes _) ?_)
      intro ch h; simp at h; subst h; split <;> decide
  exact bytes_append (hp 20) (bytes_decimal_nl _)

end TrackerTheorems.Digits
