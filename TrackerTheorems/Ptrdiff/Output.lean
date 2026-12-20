/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Decimal

/-!
# ptrdiff: the output the program is meant to write

The specification of `ptrdiff.c` in Lean, with no reference to how the C
code computes it: `table` is the static table, `firstIdx v` the index of
`v`'s first occurrence in it (`none` for a value it does not hold),
`reported v` the number the program prints for it (that index, or `-1`),
`longText` the decimal text `print_long` prints for a `long`
(`Common.signedDecimal`), and `output` what `main` passes to `putchar`:
for each `v` from 0 to 9, the digit `v`, a space, `reported v` and a
newline. The proofs' full description is of this output (the C half
shows the program writes it); the statements state one fact about it,
its line 9, proved here by computation on the specification
(`output_line9`).
-/

namespace TrackerTheorems.Ptrdiff

/-- The table, `{3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8}`. -/
def table : List Int := [3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8]

/-- The index of `v`'s first occurrence in `table`, or `none` if it does
not occur. -/
def firstIdx (v : Int) : Option Nat := table.findIdx? (· == v)

/-- The number the program prints for `v`: the index of its first
occurrence, or `-1` for a value not in the table. -/
def reported (v : Int) : Int := match firstIdx v with
  | some i => i
  | none => -1

/-- What `print_long(v)` passes to `putchar`: the decimal text of `v`. -/
abbrev longText (v : Int) : List Char := Common.signedDecimal v

/-- The line for `v` (a digit, `0 ≤ v < 10`): `putchar('0' + v)`, a
space, `print_long` of the reported index, and a newline. -/
def line (v : Nat) : List Char := v.digitChar :: ' ' :: longText (reported v) ++ ['\n']

/-- **The output the program is meant to write**: the lines for
`v = 0, …, 9`. -/
def output : List Char := ((List.range 10).map line).flatten

/-- The specification's output is the program's expected output
(a copy of `scripts/tracker/classics/ptrdiff.expected`, against which
`tests/tracker_test.py` checks gcc's and clang's runs of the program), by
computation on the copied literal. -/
theorem output_eq : output = "0 -1\n1 1\n2 6\n3 0\n4 2\n5 4\n6 7\n7 -1\n8 11\n9 5\n".toList := by
  decide +kernel

/-- **Line 9 of `output`** is `9 5`: 9 first occurs at index 5. -/
theorem output_line9 : Common.Piece '\n' 9 "9 5" output := by
  unfold Common.Piece
  decide +kernel

/-- `output`'s characters are bytes. -/
theorem output_bytes : Common.Bytes output := by
  unfold Common.Bytes
  decide +kernel

end TrackerTheorems.Ptrdiff
