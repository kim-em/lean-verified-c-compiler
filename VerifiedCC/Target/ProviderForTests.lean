/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsLinkAttrs
import VerifiedCCSpec.Correctness

/-!
# The provider of an interface name against the source's need (issue #1076)

Tests of `Main.ProviderFor` (docs/design/COMMONS.md, section 6), the
premise `ForeignFor.providerFits` asks of each interface name, over
source units (ASTs) and foreign components:

* **the exact winning row of a component**: one foreign component
  defines `y` twice, a weak row then a strong row. The strong row wins
  (`InputDefId` with `nth = 1`, `res_strong_row`, `winner_strong_row`),
  so against `EXT int y;` (a four-byte need, `need_y`) a weak
  four-byte row before a strong two-byte one does not fit
  (`fit_strong_short`), and the swapped sizes do (`fit_strong_ok`).
  Choosing the first row of the component by name would accept the
  first case and refuse the second;
* **the common-storage branch**: against `EXT int a[2];` (an
  eight-byte, four-aligned need, `need_a`), foreign-only common requests
  merged to too few bytes (`common_short`) or too small an alignment
  (`common_underaligned`) do not fit; a declared function does not fit
  common storage of enough bytes (`common_for_code`); the exact-size,
  aligned control does (`common_exact`); and a request of 8 bytes aligned
  to 2 merged with one of 4 bytes aligned to 4 fits, in either order,
  though neither alone does (`common_merged`);
* **the common realiser pins the label to the base**: a common piece
  with its label of `n` four bytes in realises nothing at its base
  (`common_label_off_base`); and its pieces must be the link's: one
  only in `commonPieces` realises nothing (`common_not_in_link`), nor
  does an allocation whose suffix is only there (`common_suffix_not_in_link`,
  with the accepting control `common_both_in_link`).

`EXT` in these comments stands for the C storage-class specifier that the
audit forbids spelling in Lean source (C17 6.7.1). Every declaration
written with it here is at file scope with no earlier declaration of its
name in view, so it has external linkage (C17 6.2.2p4; after a visible
declaration with internal linkage it would take that linkage instead).
-/

namespace VerifiedCC.Main.ProviderForTests

open VerifiedCC.Target LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsLinkAttrs

/-- The options of each test unit. -/
def o : Compile.Opts :=
  { debugLines := false, debugPrefixMap := [], unitTag := "u1", profile := VerifiedCC.C.Profile.base,
    codeModel := .nonPic }

/-! ## The exact winning row -/

/-- `EXT int y;` -/
def uY : List (Compile.Opts × Ast.Program) := [(o, unitOf #[gv "y" .external .declaration] #[])]

/-- A foreign component defining `y` by a weak row of size `a`, then a
strong row of size `b`, at one label in `.data`. -/
def fY (a b : Nat) : Link.Component where
  relro := []
  foreign := true
  pieces := [Link.opaquePiece .data 0x2000 8 [("y", 0)]]
  defs := [{ name := "y", func := false, size := a, weak := true }, { name := "y", func := false, size := b }]

theorem need_y : need uY "y" = some (.storage 4 4 true) := by decide +kernel

theorem res_strong_row :
    Link.expectedResolution (inputContributions uY [fY 4 2]) "y" = some (.regular ⟨1, "y", 1⟩) := by decide +kernel

theorem winner_strong_row :
    foreignWinner uY [fY 4 2] "y" = some (⟨1, "y", 1⟩, { name := "y", func := false, size := 2 }) := by
  decide +kernel

/-- The strong row has two bytes: no fit for a four-byte need, though
the weak row before it has four. -/
theorem fit_strong_short : ¬ ProviderFor uY [fY 4 2] "y" := by
  have hr : Link.expectedResolution (inputContributions uY [fY 4 2]) "y" = some (.regular ⟨1, "y", 1⟩) := by
    decide +kernel
  have hw : foreignWinner uY [fY 4 2] "y" = some (⟨1, "y", 1⟩, { name := "y", func := false, size := 2 }) := by
    decide +kernel
  unfold ProviderFor
  rw [hr]
  intro h
  obtain ⟨k, d, c, p, a, hk, hd, hc, hp, hl, hf⟩ := h (by decide)
  rw [need_y, Option.some.injEq] at hk
  rw [hw, Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨-, rfl⟩ := hd
  subst hk
  simp [ProviderFits] at hf

/-- The control: a weak two-byte row, then a strong four-byte one. -/
theorem fit_strong_ok : ProviderFor uY [fY 2 4] "y" := by
  have hr : Link.expectedResolution (inputContributions uY [fY 2 4]) "y" = some (.regular ⟨1, "y", 1⟩) := by
    decide +kernel
  have hw : foreignWinner uY [fY 2 4] "y" = some (⟨1, "y", 1⟩, { name := "y", func := false, size := 4 }) := by
    decide +kernel
  unfold ProviderFor
  rw [hr]
  intro _
  refine ⟨_, _, fY 2 4, Link.opaquePiece .data 0x2000 8 [("y", 0)], 0x2000, need_y, hw, rfl,
    List.mem_singleton_self _, ⟨0, by simp [Link.Piece.withAddrs, Link.opaquePiece]⟩, ?_⟩
  simp [ProviderFits, Link.opaquePiece, Link.Piece.hi, Link.Piece.size, Link.blank]

/-! ## The common-storage branch -/

/-- `EXT int a[2];` -/
def uA : List (Compile.Opts × Ast.Program) :=
  [(o, unitOf #[{ gv "a" .external .declaration with type := fxArr intTy 2 }] #[])]

/-- A function `a` declared. -/
def uAf : List (Compile.Opts × Ast.Program) := [(o, unitOf #[] #[fd "a" .external .none none])]

/-- A foreign component with one common request of `a`. -/
def fA (s al : Nat) : Link.Component where
  relro := []
  foreign := true
  pieces := []
  defs := [{ name := "a", func := false, size := s, form := .common al }]

theorem need_a : need uA "a" = some (.storage 8 4 true) := by decide +kernel

theorem common_short : ¬ ProviderFor uA [fA 4 4] "a" := by
  have hr : Link.expectedResolution (inputContributions uA [fA 4 4]) "a" = some (.commonStorage 4 4) := by
    decide +kernel
  unfold ProviderFor
  rw [hr, need_a]
  simp

theorem common_underaligned : ¬ ProviderFor uA [fA 8 2] "a" := by
  have hr : Link.expectedResolution (inputContributions uA [fA 8 2]) "a" = some (.commonStorage 8 2) := by
    decide +kernel
  unfold ProviderFor
  rw [hr, need_a]
  simp

theorem common_for_code : ¬ ProviderFor uAf [fA 16 4] "a" := by
  have hr : Link.expectedResolution (inputContributions uAf [fA 16 4]) "a" = some (.commonStorage 16 4) := by
    decide +kernel
  have hn : need uAf "a" = some .code := by decide +kernel
  unfold ProviderFor
  rw [hr, hn]
  simp

theorem common_exact : ProviderFor uA [fA 8 4] "a" := by
  have hr : Link.expectedResolution (inputContributions uA [fA 8 4]) "a" = some (.commonStorage 8 4) := by
    decide +kernel
  unfold ProviderFor
  rw [hr]
  exact ⟨8, 4, true, need_a, by decide, by decide⟩

/-- **The merged request**: 8 bytes aligned to 2 (`fA 8 2`, too small an
alignment alone, `common_underaligned`) and 4 bytes aligned to 4 (`fA 4
4`, too few bytes alone, `common_short`) merge to the largest size and
alignment, 8 aligned to 4, which fits the eight-byte, four-aligned need,
in either order. A provider that took one request would refuse both. -/
theorem common_merged : ProviderFor uA [fA 8 2, fA 4 4] "a" ∧ ProviderFor uA [fA 4 4, fA 8 2] "a" := by
  have hr : Link.expectedResolution (inputContributions uA [fA 8 2, fA 4 4]) "a" = some (.commonStorage 8 4) := by
    decide +kernel
  have hr' : Link.expectedResolution (inputContributions uA [fA 4 4, fA 8 2]) "a" = some (.commonStorage 8 4) := by
    decide +kernel
  constructor
  · unfold ProviderFor
    rw [hr]
    exact ⟨8, 4, true, need_a, by decide, by decide⟩
  · unfold ProviderFor
    rw [hr']
    exact ⟨8, 4, true, need_a, by decide, by decide⟩

/-! ## The common realiser pins its label -/

/-- A `.bss` common piece of 8 bytes at `0x1000` whose label of `n` is
4 bytes in. -/
def offPiece : Link.Piece :=
  { foreign := false, kind := .bss, base := 0x1000, dirs := [Link.blank 4, ⟨.label "n", 0⟩, Link.blank 4] }

/-- A link holding `offPiece` alone, as a piece and as its common pieces. -/
def offL : Link.Linked :=
  { relro := [], profile := .exe, pieces := [offPiece], externs := [], exported := [], envRet := "r",
    commonPieces := [offPiece] }

/-- Every other condition of the common realiser holds at the piece's
base, but its label is not there (`LabelAt`), so it does not realise
`n`'s common storage at `0x1000`. -/
theorem common_label_off_base : ¬ RealizesStorageOrCode offL "n" (.storage 8 4 true) (.commonStorage 8 4) 0x1000 := by
  rintro ⟨-, p, ps, hs, -, hb, -, ⟨sz, hl⟩, -⟩
  have hp : p :: ps = [offPiece] := by
    obtain ⟨t, ht⟩ := hs
    cases t with
    | nil => simpa [offL] using ht
    | cons q t => simp [offL] at ht
  simp only [List.cons.injEq] at hp
  obtain ⟨rfl, -⟩ := hp
  simp [offPiece, Link.Piece.withAddrs, Link.blank] at hl

/-- The common pieces must be pieces of the link: `basePiece`, labelled
at its base, but only in `commonPieces`, realises nothing. -/
def basePiece : Link.Piece :=
  { foreign := false, kind := .bss, base := 0x1000, dirs := [⟨.label "n", 0⟩, Link.blank 8] }

theorem common_not_in_link :
    ¬ RealizesStorageOrCode { offL with pieces := [], commonPieces := [basePiece] } "n" (.storage 8 4 true)
      (.commonStorage 8 4) 0x1000 := by
  rintro ⟨-, p, ps, -, hk, -⟩
  exact absurd (hk p (List.mem_cons_self ..)).1 (by simp)

/-- An unlabelled eight-byte `.bss` suffix at `0x1008`. -/
def tailPiece : Link.Piece := { foreign := true, kind := .bss, base := 0x1008, dirs := [Link.blank 8] }

/-- Every common piece must be the link's, not only the first: with the
labelled prefix in `L.pieces` and the suffix only in `commonPieces`, a
16-byte allocation is realised by no infix. -/
theorem common_suffix_not_in_link :
    ¬ RealizesStorageOrCode { offL with pieces := [basePiece], commonPieces := [basePiece, tailPiece] } "n"
      (.storage 8 4 true) (.commonStorage 16 4) 0x1000 := by
  rintro ⟨-, p, ps, ⟨s, t, h⟩, hk, -, -, -, -, -, hsum, -⟩
  have hb : ∀ q ∈ p :: ps, q = basePiece := fun q hq => by simpa using (hk q hq).1
  have htp : tailPiece ≠ basePiece := by simp [tailPiece, basePiece]
  match s, ps, h with
  | [], [], h =>
    have := hb p (by simp)
    subst this
    simp [Link.Piece.size, basePiece, Link.blank] at hsum
  | [], q :: _, h =>
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact htp (h.2.1 ▸ hb q (by simp))
  | [_], ps, h =>
    simp only [List.singleton_append, List.cons_append, List.nil_append, List.cons.injEq] at h
    exact htp (h.2.1 ▸ hb p (by simp))
  | _ :: _ :: s, ps, h => simp at h

/-- The control: both pieces in the link realise the 16-byte allocation. -/
theorem common_both_in_link :
    RealizesStorageOrCode { offL with pieces := [basePiece, tailPiece], commonPieces := [basePiece, tailPiece] } "n"
      (.storage 8 4 true) (.commonStorage 16 4) 0x1000 := by
  refine ⟨by decide, basePiece, [tailPiece], List.infix_refl _, ?_, rfl, rfl,
    ⟨0, by simp [Link.Piece.withAddrs, basePiece]⟩, ?_, ?_, ?_, ?_, 8, 4, true, rfl, ?_, by decide⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact ⟨by simp, rfl⟩
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq; rfl
  · intro i q q' h h'
    match i, h, h' with
    | 0, h, h' =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at h h'
      subst h; subst h'
      simp [Link.Piece.hi, Link.Piece.size, basePiece, tailPiece, Link.blank]
    | i + 1, _, h' => simp at h'
  · simp [Link.Piece.size, basePiece, tailPiece, Link.blank]
  · intro q hq hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rfl
    · simp [tailPiece, Link.Piece.labels, Link.blank] at hn
  · simp [Link.Piece.size, basePiece, Link.blank]

end VerifiedCC.Main.ProviderForTests
