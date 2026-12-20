/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTests
import VerifiedCC.Proof.CStep.Sub

/-!
# Regression tests of the C semantics: typed blocks

The subobjects of a declared type and the per-bit attributes they give
(`Sub`, `Leaf`, `ConstAt`, `VolatileAt`, `AtomicAt`,
`VerifiedCCSpec/C/Layout.lean`; docs/design/C17-PROFILE.md, sections 4.2
and 4.3), on the x86-64 layouts of

```c
struct P { int a; const int b[2]; };   /* size 12 */
union V { const int c; char d; };      /* size 4 */
struct F { int n; int a[]; };          /* size 4, a flexible array member */
struct Q { int x; unsigned b:3; };     /* size 8 */
const int x;  volatile int y;  _Atomic int z;  int w;
double _Complex cd[2];
```

and the bridge from the initialisation rules' `subobject` and
`bfSubobject` to `Sub` (`VerifiedCC/Proof/CStep/Sub.lean`).
-/

namespace VerifiedCC.C.SemTestsTyped

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Proof.CStep
open VerifiedCC.C.SemTests (T intTy)

def cIntTy : QualType := .mk (.int .int) { const := true } none
def vIntTy : QualType := .mk (.int .int) { volatile := true } none
def charTy : QualType := .mk (.int .char) {} none

def pA : Member := { name := some "a", type := intTy, offset := 0, align := 4 }
def pB : Member := { name := some "b", type := .mk (.array cIntTy (.fixed 2)) {} none, offset := 4, align := 4 }
def vC : Member := { name := some "c", type := cIntTy, offset := 0, align := 4 }
def vD : Member := { name := some "d", type := charTy, offset := 0, align := 1 }
def fN : Member := { name := some "n", type := intTy, offset := 0, align := 4 }
def fA : Member := { name := some "a", type := .mk (.array intTy .incomplete) {} none, offset := 4, align := 4 }

def pComp : Composite :=
  { tag := some "P", isUnion := false, complete := true, hasFlexibleArray := false, packed := false,
    size := 12, align := 4, members := #[pA, pB] }

def vComp : Composite :=
  { tag := some "V", isUnion := true, complete := true, hasFlexibleArray := false, packed := false,
    size := 4, align := 4, members := #[vC, vD] }

def fComp : Composite :=
  { tag := some "F", isUnion := false, complete := true, hasFlexibleArray := true, packed := false,
    size := 4, align := 4, members := #[fN, fA] }

def uintTy : QualType := .mk (.int .uint) {} none
def qX : Member := { name := some "x", type := intTy, offset := 0, align := 4 }
def bfQ : BitFieldLayout := { unitOffset := 4, unitSize := 4, bitPos := 0, width := 3, «signed» := false }
def qB : Member := { name := some "b", type := uintTy, offset := 4, bitField := some bfQ, align := 4 }

/-- `struct Q { int x; unsigned b:3; }`, size 8. -/
def qComp : Composite :=
  { tag := some "Q", isUnion := false, complete := true, hasFlexibleArray := false, packed := false,
    size := 8, align := 4, members := #[qX, qB] }

def cs : Array Composite := #[pComp, vComp, fComp, qComp]

def obj (t : QualType) : ObjType := { target := T, unit := 0, comps := cs, enums := #[], type := t }

def OP : ObjType := obj (.mk (.composite 0) {} none)
def OV : ObjType := obj (.mk (.composite 1) {} none)
def OF : ObjType := obj (.mk (.composite 2) {} none)

/-! ### Subobjects -/

/-- `p.b[1]` of `struct P` is at offset 8, a `const int` that is `const`. -/
theorem sub_p_b : Sub OP 12 [.member 0 1] 4 pB.type {} :=
  Sub.member (O := OP) (n := 12) (p := []) (o := 0) (c := 0) (qc := {}) (w := none) (q := {}) (d := pComp)
    (i := 1) (mb := pB) Sub.self rfl rfl rfl

theorem sub_p_b1 : Sub OP 12 [.member 0 1, .element 1] 8 cIntTy { const := true } :=
  Sub.elem (O := OP) (n := 12) (p := [.member 0 1]) (o := 4) (e := cIntTy) (k := 2) (qa := {}) (w := none)
    (q := {}) (i := 1) (sz := 4) sub_p_b (by decide) (by decide +kernel)

/-- A member of a `const struct P` is `const` (C17 6.5.2.3p3). -/
theorem sub_cp_a : Sub (obj (.mk (.composite 0) { const := true } none)) 12 [.member 0 0] 0 intTy
    { const := true } :=
  Sub.member (O := obj (.mk (.composite 0) { const := true } none)) (n := 12) (p := []) (o := 0) (c := 0)
    (qc := { const := true }) (w := none) (q := { const := true }) (d := pComp) (i := 0) (mb := pA)
    Sub.self rfl rfl rfl

/-- An element of an array whose own type is `volatile` is volatile
(6.7.3p9). -/
theorem sub_varr1 : Sub (obj (.mk (.array intTy (.fixed 2)) { volatile := true } none)) 8 [.element 1] 4 intTy
    { volatile := true } :=
  Sub.elem (O := obj (.mk (.array intTy (.fixed 2)) { volatile := true } none)) (n := 8) (p := []) (o := 0)
    (e := intTy) (k := 2) (qa := { volatile := true }) (w := none) (q := { volatile := true }) (i := 1) (sz := 4)
    Sub.self (by decide) (by decide +kernel)

/-- The initialisation rules' `subobject` finds `p.b[1]` at offset 8, and
so it is a `Sub` subobject there. -/
theorem subobject_p_b1 : subobject T cs OP.type [.member 0 1, .element 1] = some (8, cIntTy) := by
  decide +kernel

theorem sub_p_b1' : ∃ q, Sub OP 12 [.member 0 1, .element 1] 8 cIntTy q :=
  sub_of_subobject_root subobject_p_b1

def OQ2 : ObjType := obj (.mk (.array (.mk (.composite 3) {} none) (.fixed 2)) {} none)

/-- The initialisation rules' `bfSubobject` finds `q[1].b` of `struct Q
q[2]` in the structure at offset 8, with `b`'s layout. -/
theorem bfSubobject_q1b : bfSubobject T cs OQ2.type [.element 1, .member 3 1] = some (8, bfQ) := by
  decide +kernel

/-- So `b` is a bit-field member of the `Sub` structure `q[1]` at offset 8. -/
theorem sub_q1b : ∃ p' c i qc w q d mb, [SubobjectStep.element 1, .member 3 1] = p' ++ [.member c i] ∧
    Sub OQ2 16 p' 8 (.mk (.composite c) qc w) q ∧ OQ2.comps[c]? = some d ∧
    d.members[i]? = some mb ∧ mb.bitField = some bfQ :=
  sub_of_bfSubobject_root bfSubobject_q1b

def OQ : ObjType := obj (.mk (.composite 3) {} none)

/-- Bit 0 of byte 4 of `struct Q` is in the bit-field `b`'s leaf, at its
storage unit's offset. -/
theorem q_b_leaf : Leaf OQ 8 4 0 [.member 3 1] 4 uintTy {} :=
  Leaf.bitField (O := OQ) (n := 8) (p := []) (o := 0) (c := 3) (qc := {}) (w := none) (q := {}) (d := qComp)
    (i := 1) (mb := qB) (bf := bfQ) (j := 4) (k := 0) Sub.self rfl rfl rfl (by decide) (by decide)
    ⟨rfl, by decide, by decide⟩

/-- Bit 5 of byte 4, past `b`'s three bits, is padding. -/
theorem q_pad_leaf : Leaf OQ 8 4 5 [] 0 (reprTy {}) {} := by
  refine Leaf.pad (O := OQ) (n := 8) (p := []) (o := 0) (c := 3) (qc := {}) (w := none) (q := {}) (d := qComp)
    (j := 4) (k := 5) Sub.self rfl rfl (by decide) (by decide) (by decide) ?_
  intro mb hmb
  have : mb = qX ∨ mb = qB := by simpa [qComp] using hmb
  rcases this with rfl | rfl
  · rintro ⟨s, hs, -, h⟩
    rw [show qX.type.ty = intTy.ty from rfl, show OQ.size intTy.ty = some 4 by decide +kernel] at hs
    cases hs; simp [qX] at h
  · rintro ⟨-, -, h⟩; simp [bfQ] at h

/-- An element of a flexible array member is a subobject when it fits in
the block: `f.a[1]` of a 12-byte `struct F` is at offset 8. -/
theorem sub_f_a1 : Sub OF 12 [.member 2 1, .element 1] 8 intTy {} :=
  Sub.famElem (O := OF) (n := 12) (p := [.member 2 1]) (o := 4) (e := intTy) (qa := {}) (w := none) (q := {})
    (i := 1) (sz := 4)
    (Sub.member (O := OF) (n := 12) (p := []) (o := 0) (c := 2) (qc := {}) (w := none) (q := {}) (d := fComp)
      (i := 1) (mb := fA) Sub.self rfl rfl rfl) (by decide) (by decide +kernel) (by decide)

/-- A `double _Complex` has the target's complex size, 16 bytes, so
`cd[1]` is at offset 16. On x86-64 `layoutSize`'s twice the real type's
size is also 16; what `typedSize`'s complex arm decides for every target
is pinned by `typedSize_of_objSize` (`VerifiedCC/Proof/CStep/Sub.lean`). -/
theorem typedSize_cdouble : typedSize T cs #[] (.complex .double) = some 16 := by decide +kernel

def cdTy : QualType := .mk (.complex .double) {} none

theorem sub_cd1 :
    Sub (obj (.mk (.array cdTy (.fixed 2)) {} none)) 32 [.element 1] 16 cdTy {} :=
  Sub.elem (O := obj (.mk (.array cdTy (.fixed 2)) {} none)) (n := 32) (p := []) (o := 0) (e := cdTy) (k := 2)
    (qa := {}) (w := none) (q := {}) (i := 1) (sz := 16) Sub.self (by decide) typedSize_cdouble

/-! ### The attributes of a scalar object -/

/-- The subobjects of a scalar object: itself alone. -/
theorem sub_scalar {O : ObjType} {n p o t q} (hc : ∀ c, O.type.ty ≠ .composite c)
    (ha : ∀ e l, O.type.ty ≠ .array e l) (h : Sub O n p o t q) :
    p = [] ∧ o = 0 ∧ t = O.type ∧ q = O.type.quals := by
  induction h with
  | self => exact ⟨rfl, rfl, rfl, rfl⟩
  | member _ _ _ _ ih => obtain ⟨-, -, h, -⟩ := ih; exact absurd (congrArg QualType.ty h).symm (hc _)
  | elem _ _ _ ih => obtain ⟨-, -, h, -⟩ := ih; exact absurd (congrArg QualType.ty h).symm (ha _ _)
  | famElem _ _ _ _ ih => obtain ⟨-, -, h, -⟩ := ih; exact absurd (congrArg QualType.ty h).symm (ha _ _)

/-- Every leaf of a scalar object of its own size carries the object's
qualifiers. -/
theorem leaf_scalar {O : ObjType} {n j k p o t q} (hc : ∀ c, O.type.ty ≠ .composite c)
    (ha : ∀ e l, O.type.ty ≠ .array e l) (hn : O.size O.type.ty = some n)
    (h : Leaf O n j k p o t q) : q = O.type.quals := by
  cases h with
  | scalar hs => exact (sub_scalar hc ha hs).2.2.2
  | bitField hs => exact absurd (congrArg QualType.ty (sub_scalar hc ha hs).2.2.1).symm (hc _)
  | pad hs => exact absurd (congrArg QualType.ty (sub_scalar hc ha hs).2.2.1).symm (hc _)
  | unionRepr hs => exact absurd (congrArg QualType.ty (sub_scalar hc ha hs).2.2.1).symm (hc _)
  | tail hs hj hjn => rw [hn] at hs; cases hs; omega

theorem leaf_self {O : ObjType} {n j k s} (hc : ∀ c, O.type.ty ≠ .composite c)
    (ha : ∀ e l, O.type.ty ≠ .array e l) (hs : O.size O.type.ty = some s) (hj : j < s) (hk : k < 8) :
    HasLeaf O n j k :=
  ⟨[], 0, O.type, O.type.quals, Leaf.scalar Sub.self hc ha hs (Nat.zero_le _) (by omega) hk⟩

def OX : ObjType := obj cIntTy
def OY : ObjType := obj vIntTy
def OZ : ObjType := obj (.mk (.atomic (.int .int) 4 4) {} none)
def OW : ObjType := obj intTy

/-- Every bit of `const int x` is `const`, and none is volatile. -/
theorem constAt_x (j k : Nat) (hj : j < 4) (hk : k < 8) : ConstAt OX 4 j k ∧ ¬ VolatileAt OX 4 j k := by
  have hc : ∀ c, OX.type.ty ≠ .composite c := by intro c h; cases h
  have ha : ∀ e l, OX.type.ty ≠ .array e l := by intro e l h; cases h
  have hs : OX.size OX.type.ty = some 4 := by decide +kernel
  refine ⟨⟨leaf_self hc ha hs hj hk, fun _ _ _ _ h => by rw [leaf_scalar hc ha hs h]; rfl⟩, ?_⟩
  rintro ⟨-, hv⟩
  obtain ⟨p, o, t, q, hl⟩ := leaf_self (n := 4) hc ha hs hj hk
  have := hv p o t q hl
  rw [leaf_scalar hc ha hs hl] at this
  cases this

/-- Every bit of `volatile int y` is volatile, and none is `const`. -/
theorem volatileAt_y (j k : Nat) (hj : j < 4) (hk : k < 8) : VolatileAt OY 4 j k ∧ ¬ ConstAt OY 4 j k := by
  have hc : ∀ c, OY.type.ty ≠ .composite c := by intro c h; cases h
  have ha : ∀ e l, OY.type.ty ≠ .array e l := by intro e l h; cases h
  have hs : OY.size OY.type.ty = some 4 := by decide +kernel
  refine ⟨⟨leaf_self hc ha hs hj hk, fun _ _ _ _ h => by rw [leaf_scalar hc ha hs h]; rfl⟩, ?_⟩
  rintro ⟨-, hv⟩
  obtain ⟨p, o, t, q, hl⟩ := leaf_self (n := 4) hc ha hs hj hk
  have := hv p o t q hl
  rw [leaf_scalar hc ha hs hl] at this
  cases this

/-- Every byte of `_Atomic int z` lies in an atomic object. -/
theorem atomicAt_z (j : Nat) (hj : j < 4) : AtomicAt OZ 4 j := by
  have hc : ∀ c, OZ.type.ty ≠ .composite c := by intro c h; cases h
  have ha : ∀ e l, OZ.type.ty ≠ .array e l := by intro e l h; cases h
  have hs : OZ.size OZ.type.ty = some 4 := by decide +kernel
  refine ⟨⟨0, leaf_self hc ha hs hj (by decide)⟩, fun k p o t q h => ?_⟩
  cases h with
  | scalar hsub => obtain ⟨-, -, rfl, -⟩ := sub_scalar hc ha hsub; exact ⟨_, _, _, rfl⟩
  | bitField hsub => exact absurd (congrArg QualType.ty (sub_scalar hc ha hsub).2.2.1).symm (hc _)
  | pad hsub => exact absurd (congrArg QualType.ty (sub_scalar hc ha hsub).2.2.1).symm (hc _)
  | unionRepr hsub => exact absurd (congrArg QualType.ty (sub_scalar hc ha hsub).2.2.1).symm (hc _)
  | tail h1 => rw [hs] at h1; cases h1

/-- No byte of a plain `int w` is atomic, `const` or volatile. -/
theorem plain_w (j k : Nat) (hj : j < 4) (hk : k < 8) :
    ¬ AtomicAt OW 4 j ∧ ¬ ConstAt OW 4 j k ∧ ¬ VolatileAt OW 4 j k := by
  have hc : ∀ c, OW.type.ty ≠ .composite c := by intro c h; cases h
  have ha : ∀ e l, OW.type.ty ≠ .array e l := by intro e l h; cases h
  have hs : OW.size OW.type.ty = some 4 := by decide +kernel
  obtain ⟨p, o, t, q, hl⟩ := leaf_self (n := 4) hc ha hs hj hk
  have hq := leaf_scalar hc ha hs hl
  refine ⟨fun ⟨_, h⟩ => ?_, fun ⟨_, h⟩ => ?_, fun ⟨_, h⟩ => ?_⟩
  · obtain ⟨_, _, _, h⟩ := h k [] 0 OW.type OW.type.quals
      (Leaf.scalar Sub.self hc ha hs (Nat.zero_le _) (by omega) hk)
    cases h
  · have := h p o t q hl; rw [hq] at this; cases this
  · have := h p o t q hl; rw [hq] at this; cases this

/-! ### A union's bytes -/

/-- In `union V { const int c; char d; }`, byte 0 is a byte of the
non-`const` `d` too, so it is not `const`; byte 2 is beyond `d`, and
its representation leaf has the union's qualifiers, so it is not `const`
either (C17 6.2.6.1p7). -/
theorem union_v_not_const : ¬ ConstAt OV 4 0 0 ∧ ¬ ConstAt OV 4 2 0 := by
  have hV : Sub OV 4 [] 0 (.mk (.composite 1) {} none) {} := Sub.self
  have hd : Sub OV 4 [.member 1 1] 0 charTy {} :=
    Sub.member (O := OV) (n := 4) (p := []) (o := 0) (c := 1) (qc := {}) (w := none) (q := {}) (d := vComp)
      (i := 1) (mb := vD) hV rfl rfl rfl
  have hsz : OV.size charTy.ty = some 1 := by decide +kernel
  refine ⟨fun ⟨_, h⟩ => ?_, fun ⟨_, h⟩ => ?_⟩
  · have := h _ _ _ _ (Leaf.scalar (O := OV) (n := 4) (j := 0) (k := 0) hd (by intro c h; cases h)
      (by intro e l h; cases h) hsz (by decide) (by decide) (by decide))
    cases this
  · have hnot : ¬ memberHasBit OV vD (2 - 0) 0 := by
      rintro ⟨s, hs, -, h2⟩
      rw [show vD.type.ty = charTy.ty from rfl, hsz] at hs
      cases hs; simp [vD] at h2
    have := h _ _ _ _ (Leaf.unionRepr (O := OV) (n := 4) (j := 2) (k := 0) (d := vComp) (mb := vD)
      hV rfl rfl (by decide) (by decide) (by decide) (by simp [vComp]) hnot)
    cases this

/-- Byte 4 of `struct P`, in `p.b[0]`, has a `const` leaf. -/
theorem p_b0_leaf : Leaf OP 12 4 0 [.member 0 1, .element 0] 4 cIntTy { const := true } :=
  Leaf.scalar (O := OP) (n := 12) (j := 4) (k := 0) (s := 4)
    (Sub.elem (O := OP) (n := 12) (p := [.member 0 1]) (o := 4) (e := cIntTy) (k := 2) (qa := {}) (w := none)
      (q := {}) (i := 0) (sz := 4) sub_p_b (by decide) (by decide +kernel))
    (by intro c h; cases h) (by intro e l h; cases h) (by decide +kernel) (by decide) (by decide) (by decide)

/-- Byte 0 of `struct P`, in `p.a`, is not `const`. -/
theorem p_a_not_const : ¬ ConstAt OP 12 0 0 := by
  rintro ⟨_, h⟩
  have ha : Sub OP 12 [.member 0 0] 0 intTy {} :=
    Sub.member (O := OP) (n := 12) (p := []) (o := 0) (c := 0) (qc := {}) (w := none) (q := {}) (d := pComp)
      (i := 0) (mb := pA) Sub.self rfl rfl rfl
  have := h _ _ _ _ (Leaf.scalar (O := OP) (n := 12) (j := 0) (k := 0) (s := 4) ha
    (by intro c h; cases h) (by intro e l h; cases h) (by decide +kernel) (by decide) (by decide) (by decide))
  cases this

/-! ### An `asm` block's view

The view an `asm` block's contract gets (`Mem.envView`) cannot tell two
memories apart that differ only in a block's declared type or
effective-type tags. -/

theorem envView_ty (m : Mem) (b : BlockId) (blk : Block) (ty : DeclTy) (e : Nat → Option (ObjType × Nat × Nat))
    (h : m.blocks b = some blk) :
    Mem.envView { m with blocks := fun b' => if b' = b then some { blk with ty, eff := e } else m.blocks b' } =
      Mem.envView m := by
  simp only [Mem.envView, Mem.mk.injEq, and_true]
  funext b'
  by_cases hb : b' = b
  · subst hb; simp [h]
  · simp [hb]

end VerifiedCC.C.SemTestsTyped
