/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Math.Decimal

/-!
# roman: the model

The specification of `roman.c` in Lean, with no reference to how the C
code computes it, and with no C semantics (docs/design/TRACKER-THEOREMS.md,
section 10.1). `letter i` is the `i`th character of `"IVXLCDM"`.
`digitText p d` is the text `roman` writes for the digit `d` (below 10)
at the place whose unit letter is `letter p` (`p` = 6, 4, 2, 0 for the
thousands, hundreds, tens and units): `letter p` and `letter (p + 2)`
for 9, `letter p` and `letter (p + 1)` for 4, otherwise `letter (p + 1)`
for a digit of at least 5, then `letter p` once for each unit of the
rest. `numeral n`, for `n < 10000`, is the four places' texts, the
digits of `n` most significant first (`digitOf n j`, the `j`th from the
thousands). `line n` is the text `main` passes to `putchar` for `n`:
the numeral and a newline when it is shown (`shown n`: `n ≤ 50`, a
multiple of 500 or 3999), nothing otherwise; `output` is the lines of 1
to 3999 and the checksum (`checksum`: the characters' codes folded by
`s ↦ (s * 31 + c) % 2 ^ 32`, C17 6.2.5p9 on the 64-bit `unsigned long`,
reduced by the mask) in decimal and a newline; `outputS` is it as a
string.

The statements state one fact about it, its line 57
(`output_piece57`, `TrackerTheorems/Roman/Math.lean`).
-/

namespace TrackerTheorems.Roman

open TrackerTheorems.Common

/-- The numeral letters, `"IVXLCDM"`. -/
def letters : List Char := ['I', 'V', 'X', 'L', 'C', 'D', 'M']

/-- The `i`th letter (a space past the last, unused). -/
def letter (i : Nat) : Char := letters.getD i ' '

/-- **The text of the digit `d` at the place of `letter p`** (module
documentation). -/
def digitText (p d : Nat) : List Char :=
  if d = 9 then [letter p, letter (p + 2)]
  else if d = 4 then [letter p, letter (p + 1)]
  else if 5 ≤ d then letter (p + 1) :: List.replicate (d - 5) (letter p)
  else List.replicate d (letter p)

/-- The `j`th decimal digit of `n` from the thousands (`j < 4`). -/
def digitOf (n j : Nat) : Nat := n % 10 ^ (4 - j) / 10 ^ (3 - j)

/-- The text of the first `j` places of `n`. -/
def placesText (n : Nat) : Nat → List Char
  | 0 => []
  | j + 1 => placesText n j ++ digitText (6 - 2 * j) (digitOf n j)

/-- **The numeral of `n`** (module documentation). -/
def numeral (n : Nat) : List Char := placesText n 4

/-- Whether `main` shows `n`. -/
def shown (n : Nat) : Bool := n ≤ 50 || n % 500 == 0 || n == 3999

/-- The text `main` writes for `n`. -/
def line (n : Nat) : List Char := if shown n then numeral n ++ ['\n'] else []

/-- The text of the numbers `1` to `k`. -/
def lines : Nat → List Char
  | 0 => []
  | k + 1 => lines k ++ line (k + 1)

/-- The checksum's step for one character. -/
def ckStep (s : Nat) (c : Char) : Nat := (s * 31 + c.toNat) % 2 ^ 32

/-- The checksum after the numerals of `1` to `k`. -/
def checksum : Nat → Nat
  | 0 => 0
  | k + 1 => (numeral (k + 1)).foldl ckStep (checksum k)

/-- **The output the program is meant to write** (module documentation). -/
def output : List Char := lines 3999 ++ (decimal (checksum 3999) ++ ['\n'])

/-- `output` as a string, the form the full description takes. -/
def outputS : String := String.ofList output

/-- `outputS`'s characters are `output`'s. -/
theorem outputS_toList : outputS.toList = output := String.toList_ofList

end TrackerTheorems.Roman
