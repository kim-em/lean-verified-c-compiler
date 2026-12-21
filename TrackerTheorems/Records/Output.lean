/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Math.Hex

/-!
# records: the output the program is meant to write

The specification of `records.c` in Lean, with no reference to how the C
code computes it: `key i` and `val i` are the members `main` stores in
`recs[i]`, `0x9e3779b9u * (i + 1)` and `0x85ebca6bu ^ i` (`unsigned`,
modulo `2 ^ 32`: C17 6.2.5p9, with the 32-bit `unsigned` of the x86-64
Linux target), `step s k v` one iteration of
`checksum`'s loop, `(s << 7 | s >> 25) ^ (k * 31u + v)`, `checksum` its
result over the 6 records, and `output` what `main` passes to
`putchar`: the checksum's 8 hexadecimal digits (`Common.hex8`) and a
newline. The proofs' full description is of this output (the C half
shows the program attempts to write it: in a complete run each call of
`putchar` is answered as its contract allows, and `Common.Outcome` also
admits three alternatives to a complete run: the environment stopping at top level,
before it calls `main` in or once `main` has returned; the environment
idling for ever in a call of `putchar`, that call's character the last
attempted; and the environment breaking its contract with its next
event, in a call or at top level); the statements state one fact about it, its
line 0, proved here by computation on the specification
(`output_line0`).
-/

namespace TrackerTheorems.Records

open TrackerTheorems.Common

/-- The `key` `main` stores in `recs[i]`: `0x9e3779b9u * (unsigned)(i + 1)`. -/
def key (i : Nat) : Nat := u32 (0x9e3779b9 * (i + 1))

/-- The `val` `main` stores in `recs[i]`: `0x85ebca6bu ^ (unsigned)i`,
a function of every natural `i`; it agrees with the C expression for
the loop's `0 ≤ i < 6`, where converting the `int` `i` to `unsigned`
keeps its value (C17 6.3.1.3p1). -/
def val (i : Nat) : Nat := 0x85ebca6b ^^^ i

/-- One iteration of `checksum`'s loop: `(s << 7 | s >> 25) ^ (k * 31u + v)`,
as C computes it for `s, k, v < 2 ^ 32` (32-bit `unsigned` operands). -/
def step (s k v : Nat) : Nat := rotl32 7 s ^^^ u32 (u32 (k * 31) + v)

/-- `checksum` over the first `n` records, from `s = 0`. -/
def sumTo (n : Nat) : Nat := (List.range n).foldl (fun s i => step s (key i) (val i)) 0

/-- **The checksum** of the 6 records. -/
def checksum : Nat := sumTo 6

/-- **The output the program is meant to write**: the checksum's 8
hexadecimal digits and a newline. -/
def output : List Char := hex8 checksum ++ ['\n']

/-- The specification's output is the program's expected output
(a copy of `scripts/tracker/classics/records.expected`), by computation
on the copied literal. The theorem does not read the file, and no test
compares the copy with it: the tracker's run comparison
(`tests/tracker_test.py`) checks the program's runs against the file,
GCC's (the check is skipped on a host without GCC) and Clang's when
Clang is available. -/
theorem output_eq : output = "a0ac0164\n".toList := by
  decide +kernel

/-- **Line 0 of `output`** is `a0ac0164`. -/
theorem output_line0 : Common.Piece '\n' 0 "a0ac0164" output := by
  unfold Common.Piece
  decide +kernel

/-- `output`'s characters are bytes. -/
theorem output_bytes : Common.Bytes output := by
  unfold Common.Bytes
  decide +kernel

end TrackerTheorems.Records
