/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Lcg.Model
import TrackerTheorems.Text
import TrackerTheorems.Math.Decimal

/-!
# lcg: the fact about the model

The first space-separated piece of `output` is `16838`, the generator's
first value from seed 1 (`output_piece0`), and `output`'s characters are
bytes (`output_bytes`). The proof of the piece evaluates only the first
value: `output` is that value's text, a space, and the rest
(`output_cons`), whatever the rest is. There is no `output_eq` against
`scripts/tracker/classics/lcg.expected`: it would make the kernel
evaluate the 100000 steps of the sum. The module imports only the model,
`TrackerTheorems/Text.lean` and `TrackerTheorems/Math/Decimal.lean`
(docs/design/TRACKER-THEOREMS.md, section 10.1).
-/

namespace TrackerTheorems.Lcg

open TrackerTheorems.Common TrackerTheorems.Text

/-- `output` is the first value's text, a space, and the rest. -/
theorem output_cons : ∃ rest, output = decimal (value (step 1)) ++ ' ' :: rest := by
  refine ⟨(((List.range' 1 9).map piece).flatten) ++ (decimal (value (step 7)) ++ ['\n']) ++
    (decimal (sumVals 100000 (step 7)) ++ ['\n']), ?_⟩
  have h : List.range 10 = 0 :: List.range' 1 9 := by decide
  simp only [output, firstLine, pieces, h, List.map_cons, List.flatten_cons, piece, iter]
  simp [List.append_assoc]

/-- **The first space-separated piece of `output`** is `16838`: the
generator's first value from seed 1. -/
theorem output_piece0 : Piece ' ' 0 "16838" outputS.toList := by
  obtain ⟨rest, h⟩ := output_cons
  unfold Piece
  rw [outputS_toList, h, List.splitOn_append_cons_self_of_not_mem (by decide)]
  simp only [List.getElem?_cons_zero, Option.some.injEq]
  decide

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
  exact bytes_append (bytes_append (hp 10) (bytes_decimal_nl _)) (bytes_decimal_nl _)

end TrackerTheorems.Lcg
