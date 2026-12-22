/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Math.Decimal

/-!
# digits: the model

The specification of `digits.c` in Lean, with no reference to how the C
code computes it and no C semantics (docs/design/TRACKER-THEOREMS.md,
section 10.1). On x86-64, where `unsigned long` has 64 bits, `val k`
is the value of `v` in the first loop's pass `k`: from 1, `v * 7 + 1`
modulo `2 ^ 64` (C17 6.2.5p9). `output` is what `main` passes to
`putchar`: the first 20 values in decimal (`Common.decimal`, what
`print_ulong` passes), separated by spaces, and a newline
(`firstLine`); then the sum of the squares below 100000 (`sumSq`) and a
newline; `outputS` is it as a string, the form `Top.Facts` takes. The
sum has the closed form `six_sumSq`, so it is `333328333350000`
(`sumSq_100000`), below `2 ^ 64` (`sumSq_lt`), and the `unsigned long`
sum does not wrap.

The statements state one fact about it, its line 1 (`output_line1`:
`333328333350000`, `TrackerTheorems/Digits/Math.lean`).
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

/-- `output` as a string, the form `Top.Facts` takes. -/
def outputS : String := String.ofList output

/-- `outputS`'s characters are `output`'s. -/
theorem outputS_toList : outputS.toList = output := String.toList_ofList

end TrackerTheorems.Digits
