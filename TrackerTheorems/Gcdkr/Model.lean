/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Math.Decimal

/-!
# gcdkr: the model

The output `gcdkr.c` is meant to write, in Lean, with no reference to how
the C code computes it and no C semantics (docs/design/TRACKER-THEOREMS.md,
section 10.1). `entry i j` is the text of the table's entry for `i`
and `j`: `Nat.gcd i j` in decimal (`Common.decimal`), then a newline
after the last column (`j = 12`) and a space otherwise; `rowText i k` is
the first `k` entries of row `i`, and `table k` the first `k` rows, each
of 12 entries. `lcmTo n` is the least common multiple of `1` to `n`, the
fold of `Nat.lcm` from 1. `rowSum i k` is the sum of `Nat.gcd i j` for
`j` from 1 to `k`, and `gcdSum J k` the sum of `rowSum i J` for `i` from
1 to `k`. `output` is what `main` passes to `putchar`: the 12 rows, then
`lcmTo 40` in decimal and a newline, then `gcdSum 300 3000` in decimal
and a newline; `outputS` is it as a string, the form the statements'
full description takes.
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

/-- `output` as a string, the form `Top.Facts` takes. -/
def outputS : String := String.ofList output

/-- `outputS`'s characters are `output`'s. -/
theorem outputS_toList : outputS.toList = output := String.toList_ofList

end TrackerTheorems.Gcdkr
