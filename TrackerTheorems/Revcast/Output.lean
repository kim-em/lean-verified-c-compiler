/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Common

/-!
# revcast: the output the program is meant to write

The specification of `revcast.c` in Lean, with no reference to how the C
code computes it: `text` is `"stressed desserts level drawer"`;
`reversed` is its space-separated words each reversed, in order, joined
by single spaces (`List.splitOn ' '`, so an empty word between two
spaces, which this text has none of, stays empty, `revWords_two_spaces`);
`output` is that and a newline.

The statements state one fact about it, its first space-separated piece
(`output_piece0`: `desserts`, `stressed` reversed), and the proofs use
that its characters are bytes (`output_bytes`); both by evaluation on
this instance (`decide`).
-/

namespace TrackerTheorems.Revcast

open TrackerTheorems.Common

/-- The text, `"stressed desserts level drawer"`. -/
def text : List Char := "stressed desserts level drawer".toList

/-- The words of `s`, each reversed, joined by spaces. -/
def revWords (s : List Char) : List Char := [' '].intercalate ((s.splitOn ' ').map List.reverse)

/-- `revWords` keeps an empty word between two spaces: `"ab  cd"` gives
`"ba  dc"`, both spaces kept. -/
theorem revWords_two_spaces : revWords "ab  cd".toList = "ba  dc".toList := by
  decide +kernel

/-- `text` with each word reversed. -/
def reversed : List Char := revWords text

/-- **The output the program is meant to write** (module documentation). -/
def output : List Char := reversed ++ ['\n']

/-- **The first space-separated piece of `output`** is `desserts`:
`stressed` reversed. -/
theorem output_piece0 : Piece ' ' 0 "desserts" output := by
  unfold Piece; decide +kernel

/-- `output`'s characters are bytes. -/
theorem output_bytes : Bytes output := by
  unfold Bytes; decide +kernel

end TrackerTheorems.Revcast
