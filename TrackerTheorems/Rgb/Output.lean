/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Common

/-!
# rgb: the output the program is meant to write

The specification of `rgb.c` in Lean, with no reference to how the C
code computes it: `blend` is the C function's arithmetic on `unsigned`
(modulo `2 ^ 32` at every operation, C17 6.2.5p9), `hexOf` the six
hexadecimal digits `print_rgb` prints after `#`, and `output` what
`main` passes to `putchar`. The proofs' full description is of this
output (the C half shows the program writes it); the statements state
one fact about it, its first field, proved here by computation on the
specification (`output_first`).
-/

namespace TrackerTheorems.Rgb

/-- Arithmetic on `unsigned` (32 bits on x86-64): modulo `2 ^ 32`. -/
abbrev u32 (x : Nat) : Nat := x % 2 ^ 32

/-- One channel of `blend`: `(c1 * alpha + c2 * (255u - alpha)) / 255u`,
each operation on `unsigned`. -/
def chan (c1 c2 alpha : Nat) : Nat := u32 (u32 (c1 * alpha) + u32 (c2 * u32 (255 + 2 ^ 32 - alpha))) / 255

/-- `blend(r1, g1, b1, r2, g2, b2, alpha)`: the channels packed as
`r << 16 | g << 8 | b`, on `unsigned`. -/
def blend (r1 g1 b1 r2 g2 b2 alpha : Nat) : Nat :=
  u32 (chan r1 r2 alpha <<< 16) ||| u32 (chan g1 g2 alpha <<< 8) ||| chan b1 b2 alpha

/-- The table `hex`, `"0123456789abcdef"`. -/
def hexChars : List Char := "0123456789abcdef".toList

/-- The hexadecimal digit `hex[d]`, for `d < 16`. -/
def hexDigit (d : Nat) : Char := hexChars.getD d '0'

/-- The six digits `print_rgb(v)` prints after `#`: `hex[(v >> i) & 15u]`
for `i = 20, 16, …, 0`. -/
def hexOf (v : Nat) : List Char := [20, 16, 12, 8, 4, 0].map fun i => hexDigit ((v >>> i) &&& 15)

/-- What `print_rgb(v)` passes to `putchar`. -/
def rgbText (v : Nat) : List Char := '#' :: hexOf v

/-- The weights of the first loop: `a = 0, 51, …, 255`. -/
def weights : List Nat := [0, 51, 102, 153, 204, 255]

/-- The first line: the blends of `(255, 128, 0)` and `(0, 64, 255)` at
each weight, separated by spaces, then a newline. -/
def line0 : List Char :=
  (weights.map fun a => rgbText (blend 255 128 0 0 64 255 a) ++ [if a = 255 then '\n' else ' ']).flatten

/-- One step of the checksum loop: `sum * 33u + blend(a, 255u - a, a / 2u, 17, 34, 51, a)`. -/
def sumStep (sum a : Nat) : Nat := u32 (u32 (sum * 33) + blend a (u32 (255 + 2 ^ 32 - a)) (a / 2) 17 34 51 a)

/-- The checksum after the second loop, `a = 0, …, 255`. -/
def checksum : Nat := (List.range 256).foldl sumStep 0

/-- **The output the program is meant to write**: the first line, then
the low 24 bits of the checksum as a colour and a newline. -/
def output : List Char := line0 ++ rgbText (checksum &&& 0xffffff) ++ ['\n']

/-- The specification's output is the program's expected output
(a copy of `scripts/tracker/classics/rgb.expected`, against which
`tests/tracker_test.py` checks gcc's and clang's runs of the program), by
computation on the copied literal. -/
theorem output_eq : output = "#0040ff #334ccc #665999 #996666 #cc7333 #ff8000\n#81866f\n".toList := by
  decide +kernel

/-- **The first field of `output`**, up to its first space, is the blend
at weight 0, `#0040ff`. -/
theorem output_first : Common.Piece ' ' 0 "#0040ff" output := by
  unfold Common.Piece
  decide +kernel

/-- `output`'s characters are bytes. -/
theorem output_bytes : Common.Bytes output := by
  unfold Common.Bytes
  decide +kernel

end TrackerTheorems.Rgb
