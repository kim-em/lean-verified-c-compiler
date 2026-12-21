/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Decimal

/-!
# lcg: the output the program is meant to write

The specification of `lcg.c` in Lean, with no reference to how the C
code computes it. The generator is the C standard's example (C17
7.22.2.2p5) on x86-64, where `unsigned long` has 64 bits: a call of
`rand_seeded` replaces the state `x` by `step x = (x * 1103515245 +
12345) % 2 ^ 64` and returns `value (step x)`, `value y = (y / 65536) %
32768`. From the state 1 (the static's initial value), `iter n 1` is the
state after `n` calls. `output` is what `main` passes to `putchar`: the
first ten values in decimal (`Common.decimal`, what `print_uint` passes),
separated by spaces, and a newline (`firstLine`); the value after
reseeding with 7, `value (step 7)`, and a newline; and the sum of the
next 100000 values (`sumVals 100000 (step 7)`, below `2 ^ 64`, so the
`unsigned long` sum does not wrap: `sumVals_le`) and a newline.

The statements state one fact about it, its first space-separated piece
(`output_piece0`: `16838`, the first value from seed 1). Its proof
evaluates only the first value: `output` is that value's text, a space,
and the rest (`output_cons`), whatever the rest is. There is no
`output_eq` against `scripts/tracker/classics/lcg.expected`: it would
make the kernel evaluate the 100000 steps of the sum.
-/

namespace TrackerTheorems.Lcg

open TrackerTheorems.Common

/-- **One step of the generator**: `x * 1103515245 + 12345`, modulo
`2 ^ 64` (C17 6.2.5p9: `unsigned long` arithmetic, 64 bits here). -/
def step (x : Nat) : Nat := (x * 1103515245 + 12345) % 2 ^ 64

/-- **The value returned for the state `y`** (the state after the
step): `(y / 65536) % 32768`. -/
def value (y : Nat) : Nat := (y / 65536) % 32768

/-- The state after `n` steps from `x`. -/
def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => step (iter n x)

/-- The sum of the values of the `n` calls from the state `x`. -/
def sumVals : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => sumVals n x + value (iter (n + 1) x)

/-- The text of the first loop's pass `k`: the `k`th value from seed 1
in decimal, then a space, or a newline after the last (`k = 9`). -/
def piece (k : Nat) : List Char := decimal (value (iter (k + 1) 1)) ++ [if k = 9 then '\n' else ' ']

/-- The text of the first `k` passes of the first loop. -/
def pieces (k : Nat) : List Char := ((List.range k).map piece).flatten

/-- The first line: the ten values from seed 1. -/
def firstLine : List Char := pieces 10

/-- **The output the program is meant to write** (module documentation). -/
def output : List Char :=
  firstLine ++ (decimal (value (step 7)) ++ ['\n']) ++ (decimal (sumVals 100000 (step 7)) ++ ['\n'])

theorem pieces_succ (k : Nat) : pieces (k + 1) = pieces k ++ piece k := by
  simp [pieces, List.range_succ]

theorem step_lt (x : Nat) : step x < 2 ^ 64 := Nat.mod_lt _ (by decide)

theorem iter_lt (n x : Nat) (hx : x < 2 ^ 64) : iter n x < 2 ^ 64 := by
  cases n with
  | zero => exact hx
  | succ n => exact step_lt _

theorem value_lt (y : Nat) : value y < 32768 := Nat.mod_lt _ (by decide)

/-- The sum of `n` values is at most `32767 n`, so the sum of 100000 is
below `2 ^ 64`. -/
theorem sumVals_le (n x : Nat) : sumVals n x ≤ 32767 * n := by
  induction n with
  | zero => simp [sumVals]
  | succ n ih => have := value_lt (iter (n + 1) x); simp only [sumVals]; omega

/-- `output` is the first value's text, a space, and the rest. -/
theorem output_cons : ∃ rest, output = decimal (value (step 1)) ++ ' ' :: rest := by
  refine ⟨(((List.range' 1 9).map piece).flatten) ++ (decimal (value (step 7)) ++ ['\n']) ++
    (decimal (sumVals 100000 (step 7)) ++ ['\n']), ?_⟩
  have h : List.range 10 = 0 :: List.range' 1 9 := by decide
  simp only [output, firstLine, pieces, h, List.map_cons, List.flatten_cons, piece, iter]
  simp [List.append_assoc]

/-- **The first space-separated piece of `output`** is `16838`: the
generator's first value from seed 1. -/
theorem output_piece0 : Piece ' ' 0 "16838" output := by
  obtain ⟨rest, h⟩ := output_cons
  unfold Piece
  rw [h, List.splitOn_append_cons_self_of_not_mem (by decide)]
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
theorem output_bytes : Bytes output := by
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
