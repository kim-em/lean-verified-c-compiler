/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
# The text a sample theorem's fact is about

The properties of a program's written text that sample theorems state:
the value of one piece of it (`Piece`) or of one word of a piece
(`Word`), and that its characters are bytes (`Bytes`). They are about
lists of characters only, so a row's math module (docs/design/TRACKER-THEOREMS.md, section 10.1) states its
fact with them without importing the C semantics; `Common` re-exports
them for the statements.
-/

namespace TrackerTheorems.Text

/-- **Piece `k` of the characters `T`, cut at `sep`, is `s`**, counting
from 0: the characters after the first `k` occurrences of `sep` (from the
start, for `k = 0`) up to the next one or the end. Pieces are fields, not
lines: an empty text has one empty piece, and a text that ends with
`sep` has an empty last piece. For `sep = '\n'` and a non-empty `s`, it
is line `k` (the facts the programs state are of non-empty pieces). -/
def Piece (sep : Char) (k : Nat) (s : String) (T : List Char) : Prop :=
  (T.splitOn sep)[k]? = some s.toList

/-- **Word `w` of piece `l` of the characters `T` is `s`**: some `L` is
piece `l` of `T`, cut at `lsep`, and piece `w` of `L`, cut at `wsep`, is
`s`. Both cuts are `Piece`'s, so they count from 0 and treat an empty
text, a trailing separator and an empty field as `Piece` does. For
`lsep = '\n'` and `wsep = ' '`, it is word `w` of line `l`. -/
def Word (lsep : Char) (l : Nat) (wsep : Char) (w : Nat) (s : String) (T : List Char) : Prop :=
  ∃ L : String, Piece lsep l L T ∧ Piece wsep w s L.toList

/-- Every character of `s` is a byte (below 256), as those `written`
records are. -/
def Bytes (s : List Char) : Prop := ∀ ch ∈ s, ch.toNat < 256

end TrackerTheorems.Text
