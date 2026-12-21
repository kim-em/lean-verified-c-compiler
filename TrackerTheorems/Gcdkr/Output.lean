/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Decimal

/-!
# gcdkr: the output the program is meant to write

The specification of `gcdkr.c` in Lean, with no reference to how the C
code computes it. `entry i j` is the text of the table's entry for `i`
and `j`: `Nat.gcd i j` in decimal (`Common.decimal`), then a newline
after the last column (`j = 12`) and a space otherwise; `rowText i k` is
the first `k` entries of row `i`, and `table k` the first `k` rows, each
of 12 entries. `lcmTo n` is the least common multiple of `1` to `n`, the
fold of `Nat.lcm` from 1. `rowSum i k` is the sum of `Nat.gcd i j` for
`j` from 1 to `k`, and `gcdSum J k` the sum of `rowSum i J` for `i` from
1 to `k`. `output` is what `main` passes to `putchar`: the 12 rows, then
`lcmTo 40` in decimal and a newline, then `gcdSum 300 3000` in decimal
and a newline.

The statements state one fact about it, its line 12
(`output_line12`: `5342931457063200`, the least common multiple of 1 to
40). Its proof evaluates the table and `lcmTo 40` (`output_cons`), not
the sum, whose 900000 terms the kernel is never asked to add: `output`
is the table, the multiple's line and the rest, whatever the rest is.
-/

namespace TrackerTheorems.Gcdkr

open TrackerTheorems.Common

/-- **The text of the table's entry for `i` and `j`**: `gcd i j` in
decimal, then a newline after the last column and a space otherwise. -/
def entry (i j : Nat) : List Char := decimal (Nat.gcd i j) ++ [if j = 12 then '\n' else ' ']

/-- The first `k` entries of row `i`. -/
def rowText (i : Nat) : Nat → List Char
  | 0 => []
  | k + 1 => rowText i k ++ entry i (k + 1)

/-- The first `k` rows of the table, each of 12 entries. -/
def table : Nat → List Char
  | 0 => []
  | k + 1 => table k ++ rowText (k + 1) 12

/-- **The least common multiple of `1` to `n`**. -/
def lcmTo : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.lcm (lcmTo n) (n + 1)

/-- The sum of `gcd i j` for `j` from 1 to `k`. -/
def rowSum (i : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => rowSum i k + Nat.gcd i (k + 1)

/-- The sum of `rowSum i J` for `i` from 1 to `k`. -/
def gcdSum (J : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => gcdSum J k + rowSum (k + 1) J

/-- **The output the program is meant to write** (module documentation). -/
def output : List Char := table 12 ++ (decimal (lcmTo 40) ++ ['\n']) ++ (decimal (gcdSum 300 3000) ++ ['\n'])

/-! ### Bounds -/

theorem lcmTo_pos : ∀ n, 0 < lcmTo n
  | 0 => by decide
  | n + 1 => Nat.lcm_pos (lcmTo_pos n) (Nat.succ_pos n)

theorem lcmTo_dvd_succ (n : Nat) : lcmTo n ∣ lcmTo (n + 1) := Nat.dvd_lcm_left _ _

theorem lcmTo_le {n k : Nat} (h : n ≤ k) : lcmTo n ≤ lcmTo k := by
  induction k with
  | zero => obtain rfl : n = 0 := by omega
            exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h'
    · exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_of_dvd (lcmTo_pos _) (lcmTo_dvd_succ k))

theorem lcmTo_40 : lcmTo 40 = 5342931457063200 := by decide +kernel

/-- Every `lcmTo n` for `n ≤ 40` is below `2 ^ 64`: `unsigned long`
holds it. -/
theorem lcmTo_lt {n : Nat} (h : n ≤ 40) : lcmTo n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (lcmTo_le h) (by rw [lcmTo_40]; decide)

theorem gcd_le_succ (i j : Nat) : Nat.gcd i (j + 1) ≤ j + 1 := Nat.gcd_le_right _ (Nat.succ_pos j)

/-- A row's sum of `k` terms is at most `k * k`. -/
theorem rowSum_le (i k : Nat) : rowSum i k ≤ k * k := by
  induction k with
  | zero => simp [rowSum]
  | succ k ih =>
    have := gcd_le_succ i k
    simp only [rowSum]
    calc rowSum i k + Nat.gcd i (k + 1) ≤ k * k + (k + 1) := Nat.add_le_add ih this
      _ ≤ (k + 1) * (k + 1) := by rw [Nat.succ_mul, Nat.mul_succ]; omega

/-- `k` rows of `J` terms sum to at most `k * (J * J)`. -/
theorem gcdSum_le (J k : Nat) : gcdSum J k ≤ k * (J * J) := by
  induction k with
  | zero => simp [gcdSum]
  | succ k ih =>
    have := rowSum_le (k + 1) J
    simp only [gcdSum, Nat.succ_mul]; omega

/-! ### The fact -/

/-- The table's 12 lines, and `output` from them: the table but for its
last newline (`P`, of 12 lines), a newline, `lcmTo 40` in decimal, a
newline, and the rest. -/
theorem output_cons : ∃ P rest, output = P ++ '\n' :: (decimal (lcmTo 40) ++ '\n' :: rest) ∧
    (P.splitOn '\n').length = 12 := by
  have hP : table 12 = (table 12).dropLast ++ ['\n'] := by decide +kernel
  refine ⟨(table 12).dropLast, decimal (gcdSum 300 3000) ++ ['\n'], ?_, by decide +kernel⟩
  unfold output
  generalize (table 12).dropLast = D at hP ⊢
  rw [hP]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- **Line 12 of `output`** is `5342931457063200`: the least common
multiple of 1 to 40. -/
theorem output_line12 : Piece '\n' 12 "5342931457063200" output := by
  obtain ⟨P, rest, h, hl⟩ := output_cons
  have hn : '\n' ∉ decimal (lcmTo 40) := by rw [lcmTo_40]; decide
  unfold Piece
  rw [h, List.splitOn_append_cons_self, List.splitOn_append_cons_self_of_not_mem hn,
    List.getElem?_append_right (by omega), hl]
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq]
  rw [lcmTo_40]; decide

/-! ### Bytes -/

theorem bytes_append {a b : List Char} (ha : Bytes a) (hb : Bytes b) : Bytes (a ++ b) := by
  intro ch hch
  rcases List.mem_append.1 hch with h | h
  · exact ha ch h
  · exact hb ch h

theorem bytes_decimal_nl (n : Nat) : Bytes (decimal n ++ ['\n']) :=
  bytes_append (decimal_bytes n) (by intro ch h; simp at h; subst h; decide)

theorem entry_bytes (i j : Nat) : Bytes (entry i j) :=
  bytes_append (decimal_bytes _) (by intro ch h; simp at h; subst h; split <;> decide)

theorem rowText_bytes (i k : Nat) : Bytes (rowText i k) := by
  induction k with
  | zero => intro ch h; simp [rowText] at h
  | succ k ih => exact bytes_append ih (entry_bytes _ _)

theorem table_bytes (k : Nat) : Bytes (table k) := by
  induction k with
  | zero => intro ch h; simp [table] at h
  | succ k ih => exact bytes_append ih (rowText_bytes _ _)

/-- `output`'s characters are bytes. -/
theorem output_bytes : Bytes output :=
  bytes_append (bytes_append (table_bytes _) (bytes_decimal_nl _)) (bytes_decimal_nl _)

end TrackerTheorems.Gcdkr
