/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Math.Hex

/-!
# words: the model

The specification of `words.c` in Lean, with no reference to how the C
code computes it and no C semantics (docs/design/TRACKER-THEOREMS.md,
section 10.1): `word i` is the `unsigned` `main` stores in `data[i]`,
`0x9e3779b9u * (i + 1)` (modulo `2 ^ 32`: C17 6.2.5p9, with the 32-bit
`unsigned` of the x86-64 Linux target), `step s w` one
iteration of `checksum`'s loop, `(s << 5 | s >> 27) ^ w`, `checksum`
its result over the 8 words, and `output` what `main` passes to
`putchar`: the checksum's 8 hexadecimal digits (`Common.hex8`,
`TrackerTheorems/Math/Hex.lean`) and a
newline. `outputS` is the same characters as a string. The proofs' full
description (`c_run`) is of this output; the statements state its line
0, proved by computation on the specification in
`TrackerTheorems/Words/Math.lean` (`output_line0`).
-/

namespace TrackerTheorems.Words

open TrackerTheorems.Common

/-- The word `main` stores in `data[i]`: `0x9e3779b9u * (unsigned)(i + 1)`. -/
def word (i : Nat) : Nat := u32 (0x9e3779b9 * (i + 1))

/-- One iteration of `checksum`'s loop: `(s << 5 | s >> 27) ^ w`, as C
computes it for `s, w < 2 ^ 32` (32-bit `unsigned` operands). -/
def step (s w : Nat) : Nat := rotl32 5 s ^^^ w

/-- `checksum` over the first `n` words, from `s = 0`. -/
def sumTo (n : Nat) : Nat := ((List.range n).map word).foldl step 0

/-- **The checksum** of the 8 words. -/
def checksum : Nat := sumTo 8

/-- **The output the program is meant to write**: the checksum's 8
hexadecimal digits and a newline. -/
def output : List Char := hex8 checksum ++ ['\n']

/-- `output` as a string, the form the full description (`Top.Facts`)
takes. -/
def outputS : String := String.ofList output

end TrackerTheorems.Words
