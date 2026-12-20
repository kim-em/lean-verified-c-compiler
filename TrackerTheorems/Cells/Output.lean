/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Decimal

/-!
# cells: the output the program is meant to write

The specification of `cells.c` in Lean, with no reference to how the C
code computes it. After `main`'s first loop and the two stores that
follow it, cell `i < 63` of the pool links to cell `i + 1` and cell 63
holds the number 42, so the chain from
cell `i` has `63 - i` links and ends in 42: `chainSum i`, the value
`sum_chain` returns for it, is `(63 - i) * 1000 + 42`. `output` is what
`main` passes to `putchar`: for each `i` in `0, 9, …, 63`, the decimal
text of `chainSum i` (`Common.decimal`, what `print_long` passes for a
nonnegative argument) and a newline. The proofs' full description is of
this output (the C half shows the program attempts to write it: in a
complete run each call of `putchar` is answered as its contract allows, and `Common.Outcome` also
admits three alternatives to a complete run: the environment stopping at top level,
before it calls `main` in or once `main` has returned; the environment
idling for ever in a call of `putchar`, that call's character the last
attempted; and the environment breaking its contract with its next
event, in a call or at top level); the statements state one
fact about it, its line 0, proved here by computation on the
specification (`output_line0`).
-/

namespace TrackerTheorems.Cells

/-- The number of cells in the pool, `N`. -/
abbrev N : Nat := 64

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

/-- The specification's output is the program's expected output
(a copy of `scripts/tracker/classics/cells.expected`), by computation
on the copied literal. The theorem does not read the file, and no test
compares the copy with it: the tracker's run comparison
(`tests/tracker_test.py`) checks the program's runs against the file,
GCC's (the check is skipped on a host without GCC) and Clang's when
Clang is available. -/
theorem output_eq : output = "63042\n54042\n45042\n36042\n27042\n18042\n9042\n42\n".toList := by
  decide +kernel

/-- **Line 0 of `output`** is `63042`: the first chain has 63 links and
ends in 42. -/
theorem output_line0 : Common.Piece '\n' 0 "63042" output := by
  unfold Common.Piece
  decide +kernel

/-- `output`'s characters are bytes. -/
theorem output_bytes : Common.Bytes output := by
  unfold Common.Bytes
  decide +kernel

end TrackerTheorems.Cells
