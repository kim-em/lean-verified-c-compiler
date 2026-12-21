/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Common

/-! Unit tests of the tracker theorems' text predicates
(`TrackerTheorems/Common.lean`): `Common.Word` picks a word of a line, by
the same cuts as `Common.Piece`. -/

namespace TrackerTheorems.CommonTests

open TrackerTheorems.Common

/-- heapsort's output, as gcc's run prints it. -/
def heapsortOut : List Char :=
  "0 105 204 310 408 508 603 703 802 896\n12497500 3818171412\n".toList

/-- Word 0 of line 1 is the serial sum. -/
theorem word_heapsort : Word '\n' 1 ' ' 0 "12497500" heapsortOut :=
  ⟨"12497500 3818171412", rfl, rfl⟩

/-- `Word` is `Piece` of a `Piece`: on a sample text, word `w` of line `l`
holds exactly when line `l` is `L` and piece `w` of `L` is `s`. -/
theorem word_iff_piece (L : String) (h : Piece '\n' 1 L heapsortOut) (s : String) (w : Nat) :
    Word '\n' 1 ' ' w s heapsortOut ↔ Piece ' ' w s L.toList := by
  constructor
  · rintro ⟨L', h', hw⟩
    have : L'.toList = L.toList := Option.some.inj (h'.symm.trans h)
    rwa [String.toList_inj.mp this] at hw
  · exact fun hw => ⟨L, h, hw⟩

/-- On a one-line text, word `w` of line 0 and `Piece ' ' w` agree, for
the words before the newline. -/
theorem word_piece_agree :
    Word '\n' 0 ' ' 7 "703" heapsortOut ∧ Piece ' ' 7 "703" heapsortOut :=
  ⟨⟨"0 105 204 310 408 508 603 703 802 896", rfl, rfl⟩, rfl⟩

/-- A word of the wrong line is not selected: word 0 of line 0 is `0`, not
the serial sum. -/
theorem word_wrong_line : ¬ Word '\n' 0 ' ' 0 "12497500" heapsortOut := by
  rintro ⟨L, hL, hw⟩
  have : L.toList = "0 105 204 310 408 508 603 703 802 896".toList :=
    (Option.some.inj hL).symm
  rw [this] at hw
  exact absurd hw (by unfold Piece; decide)

/-- The trailing newline makes an empty last line, as for `Piece`: its
word 0 is empty, and there is no line past it. -/
theorem word_trailing :
    Word '\n' 2 ' ' 0 "" heapsortOut ∧ Piece '\n' 2 "" heapsortOut ∧
      ¬ Word '\n' 3 ' ' 0 "" heapsortOut := by
  refine ⟨⟨"", rfl, rfl⟩, rfl, ?_⟩
  rintro ⟨L, hL, -⟩
  have h3 : (heapsortOut.splitOn '\n')[3]? = none := by decide
  unfold Piece at hL
  rw [h3] at hL
  cases hL

/-- Other separators, read from the arguments: line 1 of `skip|a,,b`, cut
at `|`, is `a,,b`, whose word 1, cut at `,`, is the empty field between
the adjacent commas, and word 2 is `b`. Neither `\n` nor ` ` occurs, so
an implementation fixed to those separators fails it. -/
theorem word_other_seps :
    Word '|' 1 ',' 1 "" "skip|a,,b".toList ∧ Word '|' 1 ',' 2 "b" "skip|a,,b".toList :=
  ⟨⟨"a,,b", rfl, rfl⟩, ⟨"a,,b", rfl, rfl⟩⟩

/-- A word index past the line's last word selects nothing: `a,,b` has
three words, so there is no word 3, whatever `s`. -/
theorem word_out_of_range (s : String) : ¬ Word '|' 1 ',' 3 s "skip|a,,b".toList := by
  rintro ⟨L, hL, hw⟩
  have : L.toList = "a,,b".toList := (Option.some.inj hL).symm
  rw [this] at hw
  have h3 : ("a,,b".toList.splitOn ',')[3]? = none := by decide
  unfold Piece at hw
  rw [h3] at hw
  cases hw

end TrackerTheorems.CommonTests
