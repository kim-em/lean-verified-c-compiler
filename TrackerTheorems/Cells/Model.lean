/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Math.Decimal

/-!
# cells: the model

The specification of `cells.c` in Lean, with no reference to how the C
code computes it and no C semantics (docs/design/TRACKER-THEOREMS.md,
section 10.1). After `main`'s first loop and the two stores that follow
it, cell `i < 63` of the pool links to cell `i + 1` and cell 63 holds
the number 42, so the chain from cell `i` has `63 - i` links and ends in
42: `chainSum i`, the value `sum_chain` returns for it, is
`(63 - i) * 1000 + 42`. `output` is what `main` passes to `putchar`: for
each `i` in `0, 9, …, 63`, the decimal text of `chainSum i`
(`Common.decimal`, what `print_long` passes for a nonnegative argument,
`TrackerTheorems/Math/Decimal.lean`) and a newline; `outputS` is the
same characters as a string. The proofs' full description (`c_run`) is
of this output; the statements state its line 0, proved by computation
on the specification in `TrackerTheorems/Cells/Math.lean`
(`output_line0`).
-/

namespace TrackerTheorems.Cells

/-- **The value `sum_chain` returns for the chain from cell `i`**
(`i < 64`): 1000 for each of its `63 - i` links, and the 42 in its last
cell. -/
def chainSum (i : Nat) : Nat := (63 - i) * 1000 + 42

/-- The cells `main`'s second loop starts chains from: `0, 9, …, 63`. -/
def starts : List Nat := (List.range 8).map (· * 9)

/-- The line for the chain from cell `i` (`i < 64`): the decimal text of
its sum and a newline. -/
def line (i : Nat) : List Char := Common.decimal (chainSum i) ++ ['\n']

/-- **The output the program is meant to write**: the lines for the
chains from cells `0, 9, …, 63`. -/
def output : List Char := (starts.map line).flatten

/-- `output` as a string, the form the full description (`Top.Facts`)
takes. -/
def outputS : String := String.ofList output

end TrackerTheorems.Cells
