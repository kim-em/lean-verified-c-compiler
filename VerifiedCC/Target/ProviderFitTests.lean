/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness

/-!
# Provider fit at the premise level (issue #1076)

Tests of `Main.ProviderFits` (docs/design/COMMONS.md, section 6), the
one pre-link predicate that `ForeignFor.providerFits` and the realiser
`RealizesStorageOrCode` apply to the winning input definition and its
piece:

* kind, both ways: a function for a storage need, and an object for a
  code need, are refused (`kind_fun_for_object`, `kind_object_for_code`);
  the function row is sized and placed so that, with only `func` changed,
  it fits (`kind_fun_for_object_ctrl`);
  `.text` for storage and `.data` for code are refused
  (`kind_text_for_object`, `kind_data_for_code`);
* extent: a provider of size 8 with only 4 bytes left in its piece is
  refused for a 4-byte need (`extent_short`), and the 8-byte control fits
  (`extent_ok`); the need larger than the input definition's own size is
  refused (`size_short`); an unsized input definition fits no positive
  storage need (`unsized`), an explicitly sized one does (`sized`);
* alignment: a 4-byte provider at an odd address is refused
  (`align_odd`), and the aligned control fits (`align_ok`);
* writability: `.rodata` fits a read-only need (`rodata_ro`) and not a
  writable one (`rodata_rw`); `.bss` fits both (`bss_rw`, `bss_ro`);
* the exclusive code boundary: a function at `p.hi` is refused
  (`code_at_hi`), one at `p.hi - 1` fits (`code_before_hi`).
-/

namespace VerifiedCC.Main.ProviderFitTests

open VerifiedCC.Target

/-- A foreign piece of kind `k` at `0x1000` with `n` bytes. -/
def piece (k : Link.SecKind) (n : Nat) : Link.Piece :=
  { foreign := true, kind := k, base := 0x1000, dirs := [⟨.label "x", 0⟩, Link.blank n] }

/-- An object row of size `n`. -/
def obj (n : Nat) : Link.SymDef := { name := "x", func := false, size := n }

/-- A function row. -/
def fn : Link.SymDef := { name := "f", func := true }

/-- A function row of size 4 at the label `x`: the kind is the only thing
that keeps it from fitting a 4-byte storage need in `piece .data 8`. -/
def fnSized : Link.SymDef := { name := "x", func := true, size := 4 }

theorem kind_fun_for_object : ¬ ProviderFits (.storage 4 4 true) fnSized (piece .data 8) 0x1000 := by
  simp [ProviderFits, fnSized]
/-- The control for `kind_fun_for_object`: the same row with only `func`
changed fits. -/
theorem kind_fun_for_object_ctrl :
    ProviderFits (.storage 4 4 true) { fnSized with func := false } (piece .data 8) 0x1000 := by
  simp [ProviderFits, fnSized, piece, Link.Piece.hi, Link.Piece.size, Link.blank]
theorem kind_object_for_code : ¬ ProviderFits .code (obj 4) (piece .text 8) 0x1000 := by
  simp [ProviderFits, obj]
theorem kind_text_for_object : ¬ ProviderFits (.storage 4 4 false) (obj 4) (piece .text 8) 0x1000 := by
  simp [ProviderFits, obj, piece]
theorem kind_data_for_code : ¬ ProviderFits .code fn (piece .data 8) 0x1000 := by
  simp [ProviderFits, fn, piece]

theorem extent_short : ¬ ProviderFits (.storage 4 4 true) (obj 8) (piece .data 4) 0x1000 := by
  simp [ProviderFits, obj, piece, Link.Piece.hi, Link.Piece.size, Link.blank]
theorem extent_ok : ProviderFits (.storage 4 4 true) (obj 8) (piece .data 8) 0x1000 := by
  simp [ProviderFits, obj, piece, Link.Piece.hi, Link.Piece.size, Link.blank]
theorem size_short : ¬ ProviderFits (.storage 8 4 true) (obj 4) (piece .data 8) 0x1000 := by
  simp [ProviderFits, obj]
theorem unsized : ¬ ProviderFits (.storage 4 4 true) (obj 0) (piece .data 8) 0x1000 := by
  simp [ProviderFits, obj]
theorem sized : ProviderFits (.storage 4 4 true) (obj 4) (piece .data 8) 0x1000 := by
  simp [ProviderFits, obj, piece, Link.Piece.hi, Link.Piece.size, Link.blank]

theorem align_odd : ¬ ProviderFits (.storage 4 4 true) (obj 4) (piece .data 8) 0x1001 := by
  simp [ProviderFits, obj]
theorem align_ok : ProviderFits (.storage 4 4 true) (obj 4) (piece .data 8) 0x1004 := by
  simp [ProviderFits, obj, piece, Link.Piece.hi, Link.Piece.size, Link.blank]

theorem rodata_ro : ProviderFits (.storage 4 4 false) (obj 4) (piece .rodata 8) 0x1000 := by
  simp [ProviderFits, obj, piece, Link.Piece.hi, Link.Piece.size, Link.blank]
theorem rodata_rw : ¬ ProviderFits (.storage 4 4 true) (obj 4) (piece .rodata 8) 0x1000 := by
  simp [ProviderFits, obj, piece]
theorem bss_rw : ProviderFits (.storage 4 4 true) (obj 4) (piece .bss 8) 0x1000 := by
  simp [ProviderFits, obj, piece, Link.Piece.hi, Link.Piece.size, Link.blank]
theorem bss_ro : ProviderFits (.storage 4 4 false) (obj 4) (piece .bss 8) 0x1000 := by
  simp [ProviderFits, obj, piece, Link.Piece.hi, Link.Piece.size, Link.blank]

theorem code_at_hi : ¬ ProviderFits .code fn (piece .text 8) 0x1008 := by
  simp [ProviderFits, fn, piece, Link.Piece.hi, Link.Piece.size, Link.blank]
theorem code_before_hi : ProviderFits .code fn (piece .text 8) 0x1007 := by
  simp [ProviderFits, fn, piece, Link.Piece.hi, Link.Piece.size, Link.blank]

end VerifiedCC.Main.ProviderFitTests
