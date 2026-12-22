/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
# revcast: the model

The specification of `revcast.c` in Lean, with no reference to how the C
code computes it, and with no C semantics (docs/design/TRACKER-THEOREMS.md,
section 10.1): `text` is `"stressed desserts level drawer"`;
`reversed` is its space-separated words each reversed, in order, joined
by single spaces (`List.splitOn ' '`, so an empty word between two
spaces, which this text has none of, stays empty, `revWords_two_spaces`);
`output` is that and a newline, and `outputS` it as a string.

The statements state one fact about it, its first space-separated piece
(`output_piece0`, `TrackerTheorems/Revcast/Math.lean`).
-/

namespace TrackerTheorems.Revcast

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

/-- `output` as a string, the form the full description takes. -/
def outputS : String := String.ofList output

/-- `outputS`'s characters are `output`'s. -/
theorem outputS_toList : outputS.toList = output := String.toList_ofList

end TrackerTheorems.Revcast
