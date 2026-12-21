/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Decimal

/-!
# isqrt: the output the program is meant to write

The specification of `isqrt.c` in Lean, with no reference to how the C
code computes it.

* `isqrtN n` is the integer square root of `n` by Newton's method: for
  `n < 2` it is `n`; otherwise the estimates start at `x = n` and
  `y = (n + 1) / 2`, and while `y < x` the next pair is `y` and
  `(y + n / y) / 2`; the root is the last `x`. `newton n f x y` is that
  iteration from `x` and `y`, with fuel `f`. The estimates decrease
  strictly, so fuel `x` is enough (`newton_fuel`: any fuel from `x` on
  gives the same result), and `isqrtN` gives it fuel `n`.
* `entry k` is the text of `isqrtN (10 ^ k)` in decimal
  (`Common.decimal`), then a newline after the last (`k = 12`) and a
  space otherwise; `line0 k` is the first `k` entries.
* `sumTo k` is the sum of `isqrtN i` for `i < k`.
* `output` is what `main` passes to `putchar`: `line0 13`, then
  `sumTo 1000000` in decimal and a newline.

The statements state one fact about it: its piece 7, split at spaces, is
`3162` (`output_piece7`). Its proof evaluates the first eight entries
(`output_cons`), not the sum, whose million terms the kernel is never
asked to compute: `output` is those entries, a space, and the rest,
whatever the rest is.
-/

namespace TrackerTheorems.Isqrt

open TrackerTheorems.Common

/-- **Newton's iteration for the square root of `n`**, from the
estimates `x` and `y`, with fuel `f`: while `y < x`, the next estimates
are `y` and `(y + n / y) / 2`; the result is the last `x`. -/
def newton (n : Nat) : Nat → Nat → Nat → Nat
  | 0, x, _ => x
  | f + 1, x, y => if y < x then newton n f y ((y + n / y) / 2) else x

/-- **The integer square root of `n` by Newton's method** (module
documentation). -/
def isqrtN (n : Nat) : Nat := if n < 2 then n else newton n n n ((n + 1) / 2)

/-- **The text of entry `k`**: `isqrtN (10 ^ k)` in decimal, then a
newline after the last entry and a space otherwise. -/
def entry (k : Nat) : List Char := decimal (isqrtN (10 ^ k)) ++ [if k = 12 then '\n' else ' ']

/-- The first `k` entries. -/
def line0 : Nat → List Char
  | 0 => []
  | k + 1 => line0 k ++ entry k

/-- The sum of `isqrtN i` for `i < k`. -/
def sumTo : Nat → Nat
  | 0 => 0
  | k + 1 => sumTo k + isqrtN k

/-- **The output the program is meant to write** (module documentation). -/
def output : List Char := line0 13 ++ (decimal (sumTo 1000000) ++ ['\n'])

/-! ### Newton's iteration -/

/-- **Fuel `x` is enough**: any two fuels from `x` on give the same
result, since each step's `x` is below the last. -/
theorem newton_fuel (n : Nat) : ∀ (f f' x y : Nat), x ≤ f → x ≤ f' → newton n f x y = newton n f' x y := by
  intro f
  induction f with
  | zero =>
    intro f' x y hf _
    obtain rfl : x = 0 := by omega
    cases f' with
    | zero => rfl
    | succ f' => simp [newton]
  | succ f ih =>
    intro f' x y hf hf'
    cases f' with
    | zero =>
      obtain rfl : x = 0 := by omega
      simp [newton]
    | succ f' =>
      simp only [newton]
      split
      · exact ih f' _ _ (by omega) (by omega)
      · rfl

/-- A step of the iteration, with fuel the current estimate. -/
theorem newton_step {n x y : Nat} (h : y < x) : newton n x x y = newton n y y ((y + n / y) / 2) := by
  obtain ⟨f, rfl⟩ : ∃ f, x = f + 1 := ⟨x - 1, by omega⟩
  simp only [newton, h, ↓reduceIte]
  exact newton_fuel n f y y _ (by omega) (Nat.le_refl _)

/-- The end of the iteration, with fuel the current estimate `x ≥ 1`. -/
theorem newton_stop {n x y : Nat} (hx : 1 ≤ x) (h : ¬ y < x) : newton n x x y = x := by
  obtain ⟨f, rfl⟩ : ∃ f, x = f + 1 := ⟨x - 1, by omega⟩
  simp only [newton, h, ↓reduceIte]

/-- The result is at most the first estimate. -/
theorem newton_le (n : Nat) : ∀ (f x y : Nat), newton n f x y ≤ x := by
  intro f
  induction f with
  | zero => intro x y; exact Nat.le_refl _
  | succ f ih =>
    intro x y
    simp only [newton]
    split
    · exact Nat.le_trans (ih _ _) (by omega)
    · exact Nat.le_refl _

/-- **`isqrtN n` is at most `n`.** -/
theorem isqrtN_le (n : Nat) : isqrtN n ≤ n := by
  unfold isqrtN
  split
  · exact Nat.le_refl _
  · exact newton_le n n n _

/-- The next estimate from `x ≥ 1`, for `n ≥ 2`, is at least 1. -/
theorem newton_next_pos {n x : Nat} (hn : 2 ≤ n) (hx : 1 ≤ x) : 1 ≤ (x + n / x) / 2 := by
  by_cases h1 : x = 1
  · subst h1; rw [Nat.div_one]; omega
  · have : 2 ≤ x + n / x := Nat.le_trans (by omega) (Nat.le_add_right x (n / x))
    exact Nat.le_div_iff_mul_le (by decide) |>.2 (by omega)

/-! ### The sum -/

/-- A sum of `k` terms, each `isqrtN i ≤ i < k`, is at most `k * k`. -/
theorem sumTo_le (k : Nat) : sumTo k ≤ k * k := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih =>
    have := isqrtN_le k
    simp only [sumTo]
    calc sumTo k + isqrtN k ≤ k * k + k := Nat.add_le_add ih this
      _ ≤ (k + 1) * (k + 1) := by rw [Nat.succ_mul, Nat.mul_succ]; omega

/-- Every partial sum of the program's is below `2 ^ 64`. -/
theorem sumTo_lt {k : Nat} (hk : k ≤ 1000000) : sumTo k < 2 ^ 64 := by
  have h1 := sumTo_le k
  have h2 : k * k ≤ 1000000 * 1000000 := Nat.mul_le_mul hk hk
  omega

/-! ### The fact -/

/-- The first eight entries, the last but for its space. -/
def first8 : List Char := "1 3 10 31 100 316 1000 3162".toList

theorem line0_prefix {k n : Nat} (h : k ≤ n) : ∃ rest, line0 n = line0 k ++ rest := by
  induction n with
  | zero => obtain rfl : k = 0 := by omega
            exact ⟨[], by simp⟩
  | succ n ih =>
    by_cases e : k = n + 1
    · subst e; exact ⟨[], by simp⟩
    · obtain ⟨rest, hr⟩ := ih (by omega)
      exact ⟨rest ++ entry n, by rw [line0, hr, List.append_assoc]⟩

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
theorem output_piece7 : Piece ' ' 7 "3162" output := by
  obtain ⟨rest, h⟩ := output_cons
  unfold Piece
  rw [h, List.splitOn_append_cons_self, List.getElem?_append_left (by decide)]
  decide

/-! ### Bytes -/

theorem bytes_append {a b : List Char} (ha : Bytes a) (hb : Bytes b) : Bytes (a ++ b) := by
  intro ch hch
  rcases List.mem_append.1 hch with h | h
  · exact ha ch h
  · exact hb ch h

theorem bytes_decimal_nl (n : Nat) : Bytes (decimal n ++ ['\n']) :=
  bytes_append (decimal_bytes n) (by intro ch h; simp at h; subst h; decide)

theorem entry_bytes (k : Nat) : Bytes (entry k) :=
  bytes_append (decimal_bytes _) (by intro ch h; simp at h; subst h; split <;> decide)

theorem line0_bytes (k : Nat) : Bytes (line0 k) := by
  induction k with
  | zero => intro ch h; simp [line0] at h
  | succ k ih => exact bytes_append ih (entry_bytes _)

/-- `output`'s characters are bytes. -/
theorem output_bytes : Bytes output := bytes_append (line0_bytes _) (bytes_decimal_nl _)

end TrackerTheorems.Isqrt
