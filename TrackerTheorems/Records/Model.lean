/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Math.Hex

/-!
# records: the model

The specification of `records.c` in Lean, with no reference to how the C
code computes it and no C semantics (docs/design/TRACKER-THEOREMS.md,
section 10.1): `key i` and `val i` are the members `main` stores in
`recs[i]`, `0x9e3779b9u * (i + 1)` and `0x85ebca6bu ^ i` (`unsigned`,
modulo `2 ^ 32`: C17 6.2.5p9, with the 32-bit `unsigned` of the x86-64
Linux target), `step s k v` one iteration of
`checksum`'s loop, `(s << 7 | s >> 25) ^ (k * 31u + v)`, `checksum` its
result over the 6 records, and `output` what `main` passes to
`putchar`: the checksum's 8 hexadecimal digits (`Common.hex8`,
`TrackerTheorems/Math/Hex.lean`) and a
newline. `outputS` is the same characters as a string. The proofs' full
description (`c_run`) is of this output; the statements state its line
0, proved by computation on the specification in
`TrackerTheorems/Records/Math.lean` (`output_line0`).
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

/-- `output` as a string, the form the full description (`Top.Facts`)
takes. -/
def outputS : String := String.ofList output

end TrackerTheorems.Records
