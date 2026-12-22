/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTests

/-!
# Regression tests of the C semantics: type compatibility (C17 6.2.7p1)

`tyCompatIn`, `CompMatch` and `Linked.CompatTy`
(docs/C-SEMANTICS.md, *Type compatibility*): what linking (`Linked.WF`)
and a call (`CallStep.internal`, `ArgsOK`) ask of two types. Each case
was undefined before the semantics followed 6.2.7p1, and is now
compatible; each has the incompatible case beside it, which stays
undefined. Like `SemTests.lean`, these import only the definitions, and
`scripts/mutation-check.sh` checks that each rejects its mutation
(docs/design/MUTATIONS.md, *Type compatibility follows C17 6.2.7p1*).
Enumerated types across units are tested in `SemTestsSmallGaps.lean`
(`enum_match`, `enumRel_units`, the `sg-enum-*` mutations):

* union members across units in any order: `compat_union_any_order`
  (named and unnamed; not with another member name, nor with another
  anonymous structure), one to one: `compat_union_one_to_one` (unnamed
  bit-fields of widths `3, 3, 4` with `4, 3, 3`, not with `3, 4, 4`);
* atomic types: `compat_atomic` (`_Atomic int` with itself, not with
  `int` or `_Atomic long`), `compat_atomic_promo` (an `_Atomic short`
  parameter is not compatible with an unprototyped declaration, an
  `_Atomic int` one is);
* arrays of a variable or unspecified length: `compat_vla` (`int (*)[*]`
  and `int (*)[n]` with `int (*)[3]`, as the parameter of a function
  type too; not `int (*)[2]` with `int (*)[3]`, nor `long (*)[*]` with
  `int (*)[3]`);
* complex types: `compat_complex`;
* GCC's `packed` attribute, which takes no part (the layout is compared):
  `compat_packed_layout`, and a member's recorded alignment
  `compat_member_align`;
* a refusal: an old-style definition with an `_Atomic short` parameter
  does not link with a prototype, though the types are compatible
  (`knr_atomic_unlinkable`, `Linked.WF.knrProto`);
* the same cases within one unit (`tyCompat`): `compat_same_unit`;
* a call with no argument through `int f();`: `compat_unproto_noarg`
  (compatible with `int f(int)` and undefined at the call, not
  compatible with `int f(int, ...)`).
-/

namespace VerifiedCC.C.SemTestsCompat

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests (T intTy)

/-- No enumerated types: no entries related, none with a compatible
integer type. -/
def E0 : EnumCmp := ⟨fun _ _ => false, fun _ => none, fun _ => none⟩

def P : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[]

/-! ### Unions -/

def longTy : QualType := .mk (.int .long) {} none

def mA : Member := { name := some "a", type := intTy, offset := 0, align := 4 }
def mB : Member := { name := some "b", type := longTy, offset := 0, align := 8 }
def mC : Member := { name := some "c", type := longTy, offset := 0, align := 8 }

/-- `union u { int a; long b; }`. -/
def uAB : Composite :=
  { tag := some "u", isUnion := true, members := #[mA, mB],
    size := 8, align := 8, complete := true, hasFlexibleArray := false, packed := false }

/-- `union u { long b; int a; }`: the same members, in another order. -/
def uBA : Composite := { uAB with members := #[mB, mA] }

/-- `union u { int a; long c; }`: another name. -/
def uAC : Composite := { uAB with members := #[mA, mC] }

/-- An unnamed member of entry `c` (an anonymous structure). -/
def mAnon (c : Nat) (al : Nat) : Member := { name := none, type := .mk (.composite c) {} none, offset := 0, align := al }

/-- `struct { int x; }` and `struct { long y; }`. -/
def sX : Composite :=
  { tag := none, isUnion := false, members := #[{ name := some "x", type := intTy, offset := 0, align := 4 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }
def sY : Composite :=
  { sX with members := #[{ name := some "y", type := longTy, offset := 0, align := 8 }], size := 8, align := 8 }

/-- `union u { struct { int x; }; struct { long y; }; }`, with the
anonymous structures at entries 1 and 2. -/
def uXY : Composite := { uAB with members := #[mAnon 1 4, mAnon 2 8] }
/-- The same, the anonymous structures in the other order. -/
def uYX : Composite := { uAB with members := #[mAnon 2 8, mAnon 1 4] }

def LU : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ P with composites := #[uAB] }, { P with composites := #[uBA] },
    { P with composites := #[uAC] }, { P with composites := #[uXY, sX, sY] }, { P with composites := #[uYX, sX, sY] },
    { P with composites := #[uYX, sX, sX] }] }

/-- Two units' `union u` with the same members in another order are
compatible (C17 6.2.7p1 asks the members of two structures, not of two
unions, to correspond in order), named or unnamed (anonymous
structures); not with a member of another name, nor when an anonymous
structure differs. -/
theorem compat_union_any_order :
    LU.CompatTy 0 1 (.composite 0) (.composite 0) ∧ LU.CompatTy 3 4 (.composite 0) (.composite 0) ∧
      ¬ LU.CompatTy 0 2 (.composite 0) (.composite 0) ∧ ¬ LU.CompatTy 3 5 (.composite 0) (.composite 0) := by
  refine ⟨⟨fun a b => a == 0 && b == 0, ?_, fun h => absurd h (by decide), by decide⟩,
    ⟨fun a b => a == b && a < 3, ?_, fun h => absurd h (by decide), by decide⟩, ?_, ?_⟩
  · intro a b h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨uAB, uBA, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, ?_⟩⟩
    show MembersCorrespond _ _ [mA, mB] [mB, mA]
    exact ⟨[mA, mB], .swap mB mA [], rfl, by decide⟩
  · intro a b h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, ha⟩ := h
    match a, ha with
    | 0, _ =>
      refine ⟨uXY, uYX, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, ?_⟩⟩
      show MembersCorrespond _ _ [mAnon 1 4, mAnon 2 8] [mAnon 2 8, mAnon 1 4]
      exact ⟨[mAnon 1 4, mAnon 2 8], .swap _ _ [], rfl, by decide⟩
    | 1, _ => exact ⟨sX, sX, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, by show _ ∧ _; decide⟩⟩
    | 2, _ => exact ⟨sY, sY, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, by show _ ∧ _; decide⟩⟩
    | n + 3, h => omega
  · rintro ⟨R, hR, -, h⟩
    simp only [tyCompatIn] at h
    obtain ⟨c, c', h1, h2, -, -, hm⟩ := hR 0 0 h
    have e1 : (LU.comps 0)[0]? = some uAB := rfl
    have e2 : (LU.comps 2)[0]? = some uAC := rfl
    rw [e1] at h1; rw [e2] at h2; cases h1; cases h2
    obtain ⟨-, -, hc⟩ := hm rfl
    change MembersCorrespond R _ [mA, mB] [mA, mC] at hc
    obtain ⟨σ, hp, hl, ha⟩ := hc
    match σ, hp, hl, ha with
    | [_, y], hp, _, ha =>
      have hy : y ∈ [mA, mC] := hp.mem_iff.mp (by simp)
      simp only [List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> simp [memberMatch, mA, mB, mC] at ha
  · rintro ⟨R, hR, -, h⟩
    simp only [tyCompatIn] at h
    obtain ⟨c, c', h1, h2, -, -, hm⟩ := hR 0 0 h
    have e1 : (LU.comps 3)[0]? = some uXY := rfl
    have e2 : (LU.comps 5)[0]? = some uYX := rfl
    rw [e1] at h1; rw [e2] at h2; cases h1; cases h2
    obtain ⟨-, -, hc⟩ := hm rfl
    change MembersCorrespond R _ [mAnon 1 4, mAnon 2 8] [mAnon 2 8, mAnon 1 4] at hc
    obtain ⟨σ, hp, hl, ha⟩ := hc
    -- `struct { long y; }` (entry 2 of unit 3) corresponds to entry 2 of
    -- unit 5, `struct { int x; }`, which does not match it.
    have h22 : ∃ b, R 2 b = true := by
      match σ, hp, hl, ha with
      | [_, y], hp, _, ha =>
        have hy : y ∈ [mAnon 2 8, mAnon 1 4] := hp.mem_iff.mp (by simp)
        simp only [List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;>
        · simp only [memberMatch, mAnon, qtCompatIn, tyCompatIn, Bool.and_eq_true] at ha
          exact ⟨_, ha.2.2.2⟩
    obtain ⟨b, hb⟩ := h22
    obtain ⟨d, d', h3, h4, hm'⟩ := hR 2 b hb
    have e3 : (LU.comps 3)[2]? = some sY := rfl
    rw [e3] at h3; cases h3
    match b, h4 with
    | 0, h4 => cases h4; exact absurd hm'.2.1 (by decide)
    | 1, h4 => cases h4; exact absurd (hm'.2.2 rfl).1 (by decide)
    | 2, h4 => cases h4; exact absurd (hm'.2.2 rfl).1 (by decide)
    | n + 3, h4 => simp [LU, Linked.comps] at h4

/-! ### GCC's `packed` attribute -/

/-- `union __attribute__((packed)) U { char c; }`, and the same without
the attribute: one layout. -/
def charTy : QualType := .mk (.int .char) {} none
def uPk (pk : Bool) : Composite :=
  { tag := some "U", isUnion := true, members := #[{ name := some "c", type := charTy, offset := 0, align := 1 }],
    size := 1, align := 1, complete := true, hasFlexibleArray := false, packed := pk }

def LPk : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ P with composites := #[uPk true] }, { P with composites := #[uPk false] }] }

/-- Whether `packed` was written takes no part in compatibility (it is no
C type information); the layout it gives is compared. -/
theorem compat_packed_layout : LPk.CompatTy 0 1 (.composite 0) (.composite 0) := by
  refine ⟨fun a b => a == 0 && b == 0, fun a b h => ?_, fun h => absurd h (by decide), by decide⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨uPk true, uPk false, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, ?_⟩⟩
  exact ⟨(uPk false).members.toList, .refl _, rfl, by decide⟩

/-! ### One to one: repeated unnamed members -/

def uintTy : QualType := .mk (.int .uint) {} none

/-- An unnamed bit-field `unsigned : w`. -/
def mBf (w : Nat) : Member :=
  { name := none, type := uintTy, offset := 0, align := 4,
    bitField := some { unitOffset := 0, unitSize := 4, bitPos := 0, width := w, signed := false } }

/-- `union u { int a; unsigned : w₁; unsigned : w₂; unsigned : w₃; }`. -/
def uBfs (w₁ w₂ w₃ : Nat) : Composite := { uAB with members := #[mA, mBf w₁, mBf w₂, mBf w₃], size := 4, align := 4 }

/-- A member's recorded alignment takes no part (`memberMatch`): GCC's
`packed` lowers it (here to 1) without changing the layout, which the
offsets, the bit-field data and the union's size and alignment give.
Members that differ only in an alignment specifier match too, where C17
6.2.7p1 makes the types incompatible (docs/C-SEMANTICS.md, *Known
imprecisions*; the driver refuses such specifiers). -/
theorem compat_member_align :
    memberMatch (fun _ _ => false) E0 (mBf 3) { mBf 3 with align := 1 } = true ∧
      memberMatch (fun _ _ => false) E0 mA { mA with align := 1 } = true := by decide

def LB : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ P with composites := #[uBfs 3 3 4] }, { P with composites := #[uBfs 4 3 3] },
    { P with composites := #[uBfs 3 4 4] }] }

theorem bitField_eq_of_beq : ∀ {a b : Option BitFieldLayout}, (a == b) = true → a = b
  | none, none, _ => rfl
  | some a, some b, h => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := a
    obtain ⟨b1, b2, b3, b4, b5⟩ := b
    simp only [BEq.beq, instBEqOption.beq] at h
    simp only [LeanCFrontend.Ast.instBEqBitFieldLayout.beq, Bool.and_eq_true, beq_iff_eq] at h
    simp [h]
  | none, some _, h => by cases h
  | some _, none, h => by cases h

/-- Members that correspond have the same bit-fields. -/
theorem bitFields_of_zip {R : Nat → Nat → Bool} {E : EnumCmp} :
    ∀ {ms σ : List Member}, ms.length = σ.length → (ms.zip σ).all (fun mm => memberMatch R E mm.1 mm.2) = true →
      ms.map (·.bitField) = σ.map (·.bitField)
  | [], [], _, _ => rfl
  | m :: ms, m' :: σ, hl, ha => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, memberMatch, beq_iff_eq] at ha
    simp only [List.map_cons, bitField_eq_of_beq ha.1.1.2, bitFields_of_zip (by simpa using hl) ha.2]

/-- The correspondence is one to one (C17 6.2.7p1): unnamed bit-fields
of widths `3, 3, 4` correspond to `4, 3, 3`, not to `3, 4, 4`, though
each width of one has a match in the other. -/
theorem compat_union_one_to_one :
    LB.CompatTy 0 1 (.composite 0) (.composite 0) ∧ ¬ LB.CompatTy 0 2 (.composite 0) (.composite 0) := by
  refine ⟨⟨fun a b => a == 0 && b == 0, ?_, fun h => absurd h (by decide), by decide⟩, ?_⟩
  · intro a b h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨uBfs 3 3 4, uBfs 4 3 3, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, ?_⟩⟩
    show MembersCorrespond _ _ [mA, mBf 3, mBf 3, mBf 4] [mA, mBf 4, mBf 3, mBf 3]
    exact ⟨[mA, mBf 3, mBf 3, mBf 4], .cons _ ((List.Perm.cons (mBf 3) (.swap (mBf 4) (mBf 3) [])).trans (.swap (mBf 4) (mBf 3) [mBf 3])), rfl, by decide⟩
  · rintro ⟨R, hR, -, h⟩
    simp only [tyCompatIn] at h
    obtain ⟨c, c', h1, h2, -, -, hm⟩ := hR 0 0 h
    have e1 : (LB.comps 0)[0]? = some (uBfs 3 3 4) := rfl
    have e2 : (LB.comps 2)[0]? = some (uBfs 3 4 4) := rfl
    rw [e1] at h1; rw [e2] at h2; cases h1; cases h2
    obtain ⟨-, -, hc⟩ := hm rfl
    change MembersCorrespond R _ [mA, mBf 3, mBf 3, mBf 4] [mA, mBf 3, mBf 4, mBf 4] at hc
    obtain ⟨σ, hp, hl, ha⟩ := hc
    have hmap := bitFields_of_zip hl ha
    have : ([mA, mBf 3, mBf 3, mBf 4].map (·.bitField)).Perm ([mA, mBf 3, mBf 4, mBf 4].map (·.bitField)) :=
      hmap ▸ hp.map _
    exact absurd this (by decide)

/-! ### Atomic types -/

def atomicInt : CType := .atomic (.int .int) 4 4

/-- `_Atomic int *` is compatible with itself, in any units (6.2.7p1:
the same type), and `_Atomic int` is compatible neither with `int` nor
with `_Atomic long` (6.2.5p27, 6.7.3p11). -/
theorem compat_atomic (L : Linked) (u₁ u₂ : Nat) :
    L.CompatTy u₁ u₂ (.pointer (.mk atomicInt {} none)) (.pointer (.mk atomicInt {} none)) ∧
      ¬ L.CompatTy u₁ u₂ atomicInt (.int .int) ∧ ¬ L.CompatTy u₁ u₂ atomicInt (.atomic (.int .long) 8 8) := by
  refine ⟨Linked.compatTy_none (by simp [atomicInt, tyCompatIn, qtCompatIn]), ?_, ?_⟩ <;>
  · rintro ⟨R, -, -, h⟩
    simp only [atomicInt, tyCompatIn] at h
    try exact absurd h (by decide)

/-- A prototype with an `_Atomic short` parameter is not compatible with
a declaration without one (6.7.6.3p15: each parameter's type must be
compatible with the type that results from the default argument
promotions, and under GCC's reading, which the semantics follows,
`_Atomic short` is not self-promoting); one with an `_Atomic int`
parameter is, as GCC has it. -/
theorem compat_atomic_promo :
    funCompatIn (fun _ _ => false) E0 (.mk intTy [.mk (.atomic (.int .short) 2 2) {} none] false true) (.mk intTy [] false false) = false ∧
      funCompatIn (fun _ _ => false) E0 (.mk intTy [.mk atomicInt {} none] false true) (.mk intTy [] false false) = true := by
  decide

/-! ### Arrays of variable or unspecified length -/

def arrPtr (e : QualType) (n : ArrayLen) : CType := .pointer (.mk (.array e n) {} none)

/-- `int (*)[*]` and `int (*)[n]` are compatible with `int (*)[3]`
(6.7.6.2p6: a length that is not an integer constant expression is
compatible with any), and so are the function types `int (int, int
(*)[3])` and `int (int, int (*)[*])` (a call of `int f(int n, int
(*a)[n])` through the former: `CallStep.internal`); `int (*)[2]` and
`int (*)[3]` are not, nor are `long (*)[*]` and `int (*)[3]`. -/
theorem compat_vla (L : Linked) (u₁ u₂ : Nat) :
    L.CompatTy u₁ u₂ (arrPtr intTy .unspecified) (arrPtr intTy (.fixed 3)) ∧
      L.CompatTy u₁ u₂ (arrPtr intTy (.fixed 3)) (arrPtr intTy (.variable "n")) ∧
      L.CompatTy u₁ u₂ (.function (.mk intTy [intTy, .mk (arrPtr intTy (.fixed 3)) {} none] false true))
        (.function (.mk intTy [intTy, .mk (arrPtr intTy .unspecified) {} none] false true)) ∧
      ¬ L.CompatTy u₁ u₂ (arrPtr intTy (.fixed 2)) (arrPtr intTy (.fixed 3)) ∧
      ¬ L.CompatTy u₁ u₂ (arrPtr longTy .unspecified) (arrPtr intTy (.fixed 3)) := by
  refine ⟨Linked.compatTy_none (by simp [arrPtr, intTy, tyCompatIn, qtCompatIn, arrayLenCompat]),
    Linked.compatTy_none (by simp [arrPtr, intTy, tyCompatIn, qtCompatIn, arrayLenCompat]),
    Linked.compatTy_none (by simp [arrPtr, intTy, tyCompatIn, qtCompatIn, funCompatIn, paramsCompatIn, arrayLenCompat]),
    ?_, ?_⟩ <;>
  · rintro ⟨R, -, -, h⟩
    simp [arrPtr, intTy, longTy, tyCompatIn, qtCompatIn, arrayLenCompat] at h
    try exact absurd h (by decide)

/-! ### Complex types -/

/-- `double _Complex` is compatible with itself, not with `float
_Complex`. -/
theorem compat_complex (L : Linked) (u₁ u₂ : Nat) :
    L.CompatTy u₁ u₂ (.complex .double) (.complex .double) ∧ ¬ L.CompatTy u₁ u₂ (.complex .float) (.complex .double) := by
  refine ⟨Linked.compatTy_none (by simp [tyCompatIn]), ?_⟩
  rintro ⟨R, -, -, h⟩
  simp [tyCompatIn] at h
  exact absurd h (by decide)

/-! ### Old-style definitions with an atomic parameter -/

def atomicShortQ : QualType := .mk (.atomic (.int .short) 2 2) {} none

/-- `int f(_Atomic short);` -/
def protoA : FunctionDecl :=
  { SemTests.fd "f" .external .none none with type := .mk intTy [atomicShortQ] false true }

/-- `int f(x) _Atomic short x; { return 0; }`, hand-built with the incoming
type `_Atomic short` (the pinned frontend records `_Atomic int`). -/
def knrBodyA : FunctionBody :=
  { params := #[⟨{ name := "x", type := atomicShortQ, align := 2, loc := default }, atomicShortQ, false, none⟩],
    locals := #[], body := .ret (some (SemTests.ex (.intConst 0))), knr := true }

/-- The definition, with the prototyped type `int (_Atomic short)` (the
body still old-style, `knr`), so that the function types are compatible
and only the atomic guard of `knrProto` refuses. -/
def knrA : FunctionDecl :=
  { SemTests.fd "f" .external .external (some knrBodyA) with type := .mk intTy [atomicShortQ] false true }

def LKA : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ P with functions := #[protoA] }, { P with functions := #[knrA] }] }

/-- The prototype's parameter type and the recorded incoming type are
compatible, yet the units do not link: `knrProto` refuses an atomic
incoming type that the promotions could change (`_Atomic short`), which
is then not the promoted type of an argument. -/
theorem knr_atomic_unlinkable :
    paramsCompatIn (fun _ _ => false) E0 [atomicShortQ] [atomicShortQ] = true ∧ ¬ LKA.WF := by
  refine ⟨by decide, fun hwf => ?_⟩
  have hdef : LKA.funDefs ⟨none, "f"⟩ = [(1, knrA, knrBodyA)] := rfl
  have hdecl : LKA.funDecls ⟨none, "f"⟩ = [(0, protoA), (1, knrA)] := rfl
  have := hwf.knrProto ⟨none, "f"⟩ (by decide) _ (by rw [hdef]; exact List.mem_singleton_self _)
    (.inl rfl) (0, protoA) (by rw [hdecl]; simp) rfl
  have h := this.2.2
  simp [knrBodyA, atomicShortQ, CType.isAtomic, promoChanges] at h
  exact absurd h (by decide)

/-! ### Within one unit (`tyCompat`) -/

/-- The single-unit relation (`tyCompat`, which `funCompat` uses) has the
same atomic, complex and array cases. -/
theorem compat_same_unit :
    tyCompat atomicInt atomicInt = true ∧ tyCompat atomicInt (.int .int) = false ∧
      tyCompat atomicInt (.atomic (.int .long) 8 8) = false ∧
      tyCompat (.complex .double) (.complex .double) = true ∧ tyCompat (.complex .float) (.complex .double) = false ∧
      tyCompat (arrPtr intTy .unspecified) (arrPtr intTy (.fixed 3)) = true ∧
      tyCompat (arrPtr intTy (.variable "n")) (arrPtr intTy (.fixed 3)) = true ∧
      tyCompat (arrPtr intTy (.fixed 2)) (arrPtr intTy (.fixed 3)) = false ∧
      funCompat (.mk intTy [.mk (.atomic (.int .short) 2 2) {} none] false true) (.mk intTy [] false false) = false ∧
      funCompat (.mk intTy [.mk atomicInt {} none] false true) (.mk intTy [] false false) = true := by
  decide

/-- **A call with no argument through `int f();` of a definition with a
parameter** (C17 6.5.2.2p6): `int f()` is compatible with `int f(int)`
(6.7.6.3p15), so such units link, but the call has no
`CallStep.internal` (no `ArgsOK` for no argument against one
parameter, variadic or not) and is undefined (`Step.callUB`). A
variadic `int f(int, ...)` is not compatible with `int f()` in either
order (6.7.6.3p15), so those units do not link. -/
theorem compat_unproto_noarg :
    funCompat (.mk intTy [] false false) (.mk intTy [.mk (.int .int) {} none] false true) = true ∧
      funCompat (.mk intTy [] false false) (.mk intTy [.mk (.int .int) {} none] true true) = false ∧
      funCompat (.mk intTy [.mk (.int .int) {} none] true true) (.mk intTy [] false false) = false ∧
      ∀ T compat exc v, ¬ ArgsOK T compat exc v [] [.int .int] [] := by
  refine ⟨by decide, by decide, by decide, fun _ _ _ _ h => nomatch h⟩

end VerifiedCC.C.SemTestsCompat
