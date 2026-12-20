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
`reported v` the number the program passes to `print_long` for it (that
index, or `-1`; from the distance `scan v` of `find`'s pointer,
`reported_eq`), `longText` the decimal text `print_long` passes to
`putchar` for a `long` (`Common.signedDecimal`), and `output` what
`main` passes to `putchar`:
for each `v` from 0 to 9, the digit `v`, a space, `reported v` and a
newline. The proofs' full description is of this output (the C half
shows the program attempts to write it, each call of `putchar` answered
as its contract allows); the statements state one fact about it,
its line 9, proved here by computation on the specification
(`output_line9`).
-/

namespace TrackerTheorems.Ptrdiff

/-- The table, `{3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8}`. -/
def table : List Int := [3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8]

/-- The index of `v`'s first occurrence in `table`, or `none` if it does
not occur. -/
def firstIdx (v : Int) : Option Nat := table.findIdx? (· == v)

/-- The number the program reports for `v`, one of `main`'s inputs
`0, …, 9`: the index of its first occurrence, or `-1` for a value not in
the table. -/
def reported (v : Int) : Int := match firstIdx v with
  | some i => i
  | none => -1

/-- **The distance of `find`'s result from the table's start**: the
index of `v`'s first occurrence, or 12, the length of the table, for a
value not in it (the one-past pointer). -/
def scan (v : Int) : Nat := table.findIdx (· == v)

theorem scan_le (v : Int) : scan v ≤ 12 := List.findIdx_le_length

/-- **What `main` passes to `print_long` for `v`**, `at == 12 ? -1 : at` for the
distance `at`, is `reported v`. -/
theorem reported_eq (v : Int) : reported v = if scan v = 12 then -1 else (scan v : Int) := by
  have hl : table.length = 12 := rfl
  unfold reported firstIdx scan
  by_cases h : table.findIdx (· == v) = table.length
  · rw [List.findIdx?_eq_none_iff_findIdx_eq.mpr h, ← hl, ite_eq_left h]
  · have hlt : table.findIdx (· == v) < table.length := Nat.lt_of_le_of_ne List.findIdx_le_length h
    rw [(List.findIdx?_eq_some_iff_findIdx_eq).mpr ⟨hlt, rfl⟩, ← hl, ite_eq_right h]

/-- What `print_long(v)` passes to `putchar`, for an argument it is
specified for (`PlArg`, not `LONG_MIN`): the decimal text of `v`. -/
abbrev longText (v : Int) : List Char := Common.signedDecimal v

/-- The line for `v` (a digit, `0 ≤ v < 10`): `putchar('0' + v)`, a
space, `print_long` of the reported index, and a newline. -/
def line (v : Nat) : List Char := v.digitChar :: ' ' :: longText (reported v) ++ ['\n']

/-- **The output the program is meant to write**: the lines for
`v = 0, …, 9`. -/
def output : List Char := ((List.range 10).map line).flatten

/-- The specification's output is the program's expected output
(a copy of `scripts/tracker/classics/ptrdiff.expected`), by computation
on the copied literal. The theorem does not read the file: the tracker's
run comparison (`tests/tracker_test.py`) checks gcc's and clang's runs of
the program against it. -/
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
