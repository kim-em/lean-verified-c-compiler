/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Decimal

/-!
# digits: the output the program is meant to write

The specification of `digits.c` in Lean, with no reference to how the C
code computes it. On x86-64, where `unsigned long` has 64 bits, `val k`
is the value of `v` in the first loop's pass `k`: from 1, `v * 7 + 1`
modulo `2 ^ 64` (C17 6.2.5p9). `output` is what `main` passes to
`putchar`: the first 20 values in decimal (`Common.decimal`, what
`print_ulong` passes), separated by spaces, and a newline
(`firstLine`); then the sum of the squares below 100000 (`sumSq`) and a
newline.

The statements state one fact about it, its line 1 (`output_line1`:
`333328333350000`). Its proof uses the closed form of the sum
(`six_sumSq`, `sumSq_100000`), not its 100000 terms, and not the values
of `v`: `output` is a text without a newline, a newline, and the sum's
line (`output_cons`), whatever that text is. The sum is below `2 ^ 64`
(`sumSq_lt`), so the `unsigned long` sum does not wrap.
-/

namespace TrackerTheorems.Digits

open TrackerTheorems.Common

/-- **The value of `v` in the first loop's pass `k`**: from 1, `v * 7 +
1` modulo `2 ^ 64`. -/
def val : Nat → Nat
  | 0 => 1
  | k + 1 => (val k * 7 + 1) % 2 ^ 64

/-- The text of the first loop's pass `k`: `val k` in decimal, then a
space, or a newline after the last (`k = 19`). -/
def piece (k : Nat) : List Char := decimal (val k) ++ [if k = 19 then '\n' else ' ']

/-- The text of the first `k` passes of the first loop. -/
def pieces (k : Nat) : List Char := ((List.range k).map piece).flatten

/-- The first line: the 20 values. -/
def firstLine : List Char := pieces 20

/-- **The sum of the squares below `n`**. -/
def sumSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumSq n + n * n

/-- **The output the program is meant to write** (module documentation). -/
def output : List Char := firstLine ++ (decimal (sumSq 100000) ++ ['\n'])

theorem pieces_succ (k : Nat) : pieces (k + 1) = pieces k ++ piece k := by
  simp [pieces, List.range_succ]

theorem val_lt (k : Nat) : val k < 2 ^ 64 := by
  cases k with
  | zero => decide
  | succ k => exact Nat.mod_lt _ (by decide)

/-- **The closed form of the sum of squares**: `6 (0² + ⋯ + n²) = n (n +
1) (2n + 1)`. -/
theorem six_sumSq (n : Nat) : 6 * sumSq (n + 1) = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumSq, Nat.mul_add, ih]
    grind

theorem sumSq_100000 : sumSq 100000 = 333328333350000 := by
  have := six_sumSq 99999
  simp only [Nat.reduceAdd, Nat.reduceMul] at this
  omega

theorem sumSq_mono {i j : Nat} (h : i ≤ j) : sumSq i ≤ sumSq j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- The partial sums are below `2 ^ 64`. -/
theorem sumSq_lt {i : Nat} (h : i ≤ 100000) : sumSq i < 2 ^ 64 := by
  have := sumSq_mono h
  rw [sumSq_100000] at this
  omega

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
theorem output_line1 : Piece '\n' 1 "333328333350000" output := by
  obtain ⟨P, hP, h⟩ := output_cons
  unfold Piece
  rw [h, List.splitOn_append_cons_self_of_not_mem hP,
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
theorem output_bytes : Bytes output := by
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
