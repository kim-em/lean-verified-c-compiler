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
struct R { unsigned a:3; unsigned b:4; unsigned :0; unsigned c:2; };  /* size 8 */
union U { unsigned x:3; unsigned y:5; };  /* size 4 */
union U2 { const unsigned c; unsigned :0; };  /* size 4 */
struct G { int n; char c; char a[]; };  /* size 8, a at 5 */
union W { struct G g; int l; };        /* size 8 */
struct B { unsigned a:1; char c; unsigned b:1; };  /* size 4, b at bit 16 */
const int x;  volatile int y;  _Atomic int z;  int w;
double _Complex cd[2];
volatile long vl;  _Atomic long al;  /* in 4-byte blocks */
const volatile int a[n][0];          /* n = 3, a 1-byte block */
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

def bfL (off pos w : Nat) : BitFieldLayout := { unitOffset := off, unitSize := 4, bitPos := pos, width := w, «signed» := false }
def rA : Member := { name := some "a", type := uintTy, offset := 0, bitField := some (bfL 0 0 3), align := 4 }
def rB : Member := { name := some "b", type := uintTy, offset := 0, bitField := some (bfL 0 3 4), align := 4 }
def rZ : Member := { name := none, type := uintTy, offset := 4, bitField := some (bfL 4 0 0), align := 4 }
def rC : Member := { name := some "c", type := uintTy, offset := 4, bitField := some (bfL 4 0 2), align := 4 }

/-- `struct R { unsigned a:3; unsigned b:4; unsigned :0; unsigned c:2; }`,
size 8: `a` and `b` in the unit at 0, `c` in the next one, after the
zero-width bit-field. -/
def rComp : Composite :=
  { tag := some "R", isUnion := false, complete := true, hasFlexibleArray := false, packed := false,
    size := 8, align := 4, members := #[rA, rB, rZ, rC] }

def uX : Member := { name := some "x", type := uintTy, offset := 0, bitField := some (bfL 0 0 3), align := 4 }
def uY : Member := { name := some "y", type := uintTy, offset := 0, bitField := some (bfL 0 0 5), align := 4 }

/-- `union U { unsigned x:3; unsigned y:5; }`, size 4: two bit-fields over
the same low bits. -/
def ubComp : Composite :=
  { tag := some "U", isUnion := true, complete := true, hasFlexibleArray := false, packed := false,
    size := 4, align := 4, members := #[uX, uY] }

def cUintTy : QualType := .mk (.int .uint) { const := true } none
def u2C : Member := { name := some "c", type := cUintTy, offset := 0, align := 4 }
def bfZ0 : BitFieldLayout := { unitOffset := 0, unitSize := 0, bitPos := 0, width := 0, «signed» := false }
def u2Z : Member := { name := none, type := uintTy, offset := 0, bitField := some bfZ0, align := 4 }

/-- `union U2 { const unsigned c; unsigned :0; }`, size 4. -/
def u2Comp : Composite :=
  { tag := some "U2", isUnion := true, complete := true, hasFlexibleArray := false, packed := false,
    size := 4, align := 4, members := #[u2C, u2Z] }

def gN : Member := { name := some "n", type := intTy, offset := 0, align := 4 }
def gC : Member := { name := some "c", type := charTy, offset := 4, align := 1 }
def gATy : QualType := .mk (.array charTy .incomplete) {} none
def gA : Member := { name := some "a", type := gATy, offset := 5, align := 1 }

/-- `struct G { int n; char c; char a[]; }`, size 8: three bytes of
padding after `c`, where `a` begins. -/
def gComp : Composite :=
  { tag := some "G", isUnion := false, complete := true, hasFlexibleArray := true, packed := false,
    size := 8, align := 4, members := #[gN, gC, gA] }

def gTy : QualType := .mk (.composite 7) {} none
def wG : Member := { name := some "g", type := gTy, offset := 0, align := 4 }
def wL : Member := { name := some "l", type := intTy, offset := 0, align := 4 }

/-- `union W { struct G g; int l; }`, size 8. -/
def wComp : Composite :=
  { tag := some "W", isUnion := true, complete := true, hasFlexibleArray := false, packed := false,
    size := 8, align := 4, members := #[wG, wL] }

def bA : Member := { name := some "a", type := uintTy, offset := 0, bitField := some (bfL 0 0 1), align := 4 }
def bC : Member := { name := some "c", type := charTy, offset := 1, align := 1 }
def bB : Member := { name := some "b", type := uintTy, offset := 0, bitField := some (bfL 0 16 1), align := 4 }

/-- `struct B { unsigned a:1; char c; unsigned b:1; }`, size 4: `a` at
bit 0 of the unit at 0, `c` at byte 1, `b` at bit 16 of the same unit. -/
def bComp : Composite :=
  { tag := some "B", isUnion := false, complete := true, hasFlexibleArray := false, packed := false,
    size := 4, align := 4, members := #[bA, bC, bB] }

def cs : Array Composite := #[pComp, vComp, fComp, qComp, rComp, ubComp, u2Comp, gComp, wComp, bComp]

def obj (t : QualType) : ObjType := { target := T, unit := 0, comps := cs, enums := #[], type := t }

def OP : ObjType := obj (.mk (.composite 0) {} none)
def OV : ObjType := obj (.mk (.composite 1) {} none)
def OF : ObjType := obj (.mk (.composite 2) {} none)

/-! ### Enumerated types -/

/-- `enum E { A, B }`, complete (`unsigned int` compatible), and an
`enum G` only declared (a GNU forward reference), entries 0 and 1. -/
def enumE : EnumInfo :=
  { tag := some "E", compatible := .uint, fixedUnderlying := false, enumerators := #[("A", 0), ("B", 1)],
    complete := true }
def enumG : EnumInfo :=
  { tag := some "G", compatible := .uint, fixedUnderlying := false, enumerators := #[], complete := false }

/-- **A complete enum has its compatible type's size, through an array**:
`enum E e[3]` is 12 bytes (C17 6.7.2.2p4); an incomplete `enum G` has no
size (6.7.2.3p4), alone or as an array's element. -/
theorem typedSize_enum :
    typedSize T cs #[enumE, enumG] (.array (.mk (.enum 0) {} none) (.fixed 3)) = some 12 ∧
      typedSize T cs #[enumE, enumG] (.enum 1) = none ∧
      typedSize T cs #[enumE, enumG] (.array (.mk (.enum 1) {} none) (.fixed 3)) = none := by
  decide +kernel

/-! ### Subobjects -/

/-- `p.b` of `struct P` is at offset 4. -/
theorem sub_p_b : Sub .empty OP 12 [.member 0 1] 4 pB.type {} :=
  Sub.member (O := OP) (n := 12) (p := []) (o := 0) (c := 0) (qc := {}) (w := none) (q := {}) (d := pComp)
    (i := 1) (mb := pB) Sub.self rfl rfl rfl

/-- `p.b[1]` of `struct P` is at offset 8, a `const int` that is `const`. -/
theorem sub_p_b1 : Sub .empty OP 12 [.member 0 1, .element 1] 8 cIntTy { const := true } :=
  Sub.elem (O := OP) (n := 12) (p := [.member 0 1]) (o := 4) (e := cIntTy) (k := 2) (qa := {}) (w := none)
    (q := {}) (i := 1) (sz := 4) sub_p_b (by decide) (by decide +kernel) nofun

/-- A member of a `const struct P` is `const` (C17 6.5.2.3p3). -/
theorem sub_cp_a : Sub .empty (obj (.mk (.composite 0) { const := true } none)) 12 [.member 0 0] 0 intTy
    { const := true } :=
  Sub.member (O := obj (.mk (.composite 0) { const := true } none)) (n := 12) (p := []) (o := 0) (c := 0)
    (qc := { const := true }) (w := none) (q := { const := true }) (d := pComp) (i := 0) (mb := pA)
    Sub.self rfl rfl rfl

/-- An element of an array whose own type is `volatile` is volatile
(6.7.3p9). -/
theorem sub_varr1 : Sub .empty (obj (.mk (.array intTy (.fixed 2)) { volatile := true } none)) 8 [.element 1] 4 intTy
    { volatile := true } :=
  Sub.elem (O := obj (.mk (.array intTy (.fixed 2)) { volatile := true } none)) (n := 8) (p := []) (o := 0)
    (e := intTy) (k := 2) (qa := { volatile := true }) (w := none) (q := { volatile := true }) (i := 1) (sz := 4)
    Sub.self (by decide) (by decide +kernel) nofun

/-- The initialisation rules' `subobject` finds `p.b[1]` at offset 8, and
so it is a `Sub` subobject there. -/
theorem subobject_p_b1 : subobject T cs #[] OP.type [.member 0 1, .element 1] = some (8, cIntTy) := by
  decide +kernel

theorem sub_p_b1' : ∃ q, Sub .empty OP 12 [.member 0 1, .element 1] 8 cIntTy q :=
  sub_of_subobject_root subobject_p_b1

def OQ2 : ObjType := obj (.mk (.array (.mk (.composite 3) {} none) (.fixed 2)) {} none)

/-- The initialisation rules' `bfSubobject` finds `q[1].b` of `struct Q
q[2]` in the structure at offset 8, with `b`'s layout. -/
theorem bfSubobject_q1b : bfSubobject T cs #[] OQ2.type [.element 1, .member 3 1] = some (8, bfQ) := by
  decide +kernel

/-- So `b` is a bit-field member of the `Sub` structure `q[1]` at offset 8. -/
theorem sub_q1b : ∃ p' c i qc w q d mb, [SubobjectStep.element 1, .member 3 1] = p' ++ [.member c i] ∧
    Sub .empty OQ2 16 p' 8 (.mk (.composite c) qc w) q ∧ OQ2.comps[c]? = some d ∧
    d.members[i]? = some mb ∧ mb.bitField = some bfQ :=
  sub_of_bfSubobject_root bfSubobject_q1b

def OQ : ObjType := obj (.mk (.composite 3) {} none)

/-- Bit 0 of byte 4 of `struct Q` is in the bit-field `b`'s leaf, at its
storage unit's offset. -/
theorem q_b_leaf : Leaf .empty OQ 8 4 0 [.member 3 1] 4 uintTy {} :=
  Leaf.bitField (O := OQ) (n := 8) (p := []) (o := 0) (c := 3) (qc := {}) (w := none) (q := {}) (d := qComp)
    (i := 1) (mb := qB) (bf := bfQ) (j := 4) (k := 0) Sub.self rfl rfl rfl (by decide) (by decide)
    ⟨rfl, by decide, by decide⟩

/-- Bit 5 of byte 4, past `b`'s three bits, is padding. -/
theorem q_pad_leaf : Leaf .empty OQ 8 4 5 [] 0 (reprTy {}) {} := by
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
theorem sub_f_a1 : Sub .empty OF 12 [.member 2 1, .element 1] 8 intTy {} :=
  Sub.famElem (O := OF) (n := 12) (p := [.member 2 1]) (o := 4) (e := intTy) (qa := {}) (w := none) (q := {})
    (i := 1) (sz := 4)
    (Sub.member (O := OF) (n := 12) (p := []) (o := 0) (c := 2) (qc := {}) (w := none) (q := {}) (d := fComp)
      (i := 1) (mb := fA) Sub.self rfl rfl rfl) (by decide +kernel) (by decide) (by decide)

/-- **... and not when only its first byte fits**: in a 10-byte `struct
F`, `f.a[0]` (bytes 4 to 7) is a subobject, `f.a[1]` (bytes 8 to 11)
is not, and bytes 8 and 9, a partial element, have no leaf. -/
theorem f10_fam_bound :
    Sub .empty OF 10 [.member 2 1, .element 0] 4 intTy {} ∧ (∀ o t q, ¬ Sub .empty OF 10 [.member 2 1, .element 1] o t q) ∧
      ∀ k, ¬ HasLeaf .empty OF 10 8 k ∧ ¬ HasLeaf .empty OF 10 9 k := by
  have hfa : Sub .empty OF 10 [.member 2 1] 4 fA.type {} :=
    Sub.member (O := OF) (n := 10) (p := []) (o := 0) (c := 2) (qc := {}) (w := none) (q := {}) (d := fComp)
      (i := 1) (mb := fA) Sub.self rfl rfl rfl
  have hsz : OF.size intTy.ty = some 4 := by decide +kernel
  -- Every subobject of the 10-byte `struct F`: itself, `n`, `a` and `a[0]`.
  have hsub : ∀ {p o t q}, Sub .empty OF 10 p o t q →
      (p = [] ∧ o = 0 ∧ t = OF.type) ∨ (p = [.member 2 0] ∧ o = 0 ∧ t = intTy) ∨
        (p = [.member 2 1] ∧ o = 4 ∧ t = fA.type) ∨ (p = [.member 2 1, .element 0] ∧ o = 4 ∧ t = intTy) := by
    intro p o t q h
    induction h with
    | trailElem _ hf => simp [FlexPolicy.empty] at hf
    | self => exact .inl ⟨rfl, rfl, rfl⟩
    | @member p o c qc w q d i mb _ hd hm hb ih =>
      rcases ih with ⟨rfl, rfl, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩
      · cases ht
        simp only [OF, obj, cs] at hd
        cases hd
        rcases i with _ | _ | i <;> simp [fComp] at hm <;> subst hm
        · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
        · exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
      all_goals cases ht
    | elem _ _ _ _ ih =>
      rcases ih with ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ <;> cases ht
    | @famElem p o e qa w q i sz _ hs hfit _ ih =>
      rcases ih with ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨rfl, rfl, ht⟩ | ⟨-, -, ht⟩
      all_goals try cases ht
      rw [hsz] at hs; cases hs
      obtain rfl : i = 0 := by omega
      exact .inr (.inr (.inr ⟨rfl, rfl, rfl⟩))
    | @famElemIn p o e qa w q i sz p' c j o' qc w' q' d _ hd _ _ hs _ hfit ihp ih =>
      rcases ih with ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, rfl, ht⟩ | ⟨-, -, ht⟩
      all_goals try cases ht
      rcases ihp with ⟨-, rfl, ht'⟩ | ⟨-, -, ht'⟩ | ⟨-, -, ht'⟩ | ⟨-, -, ht'⟩
      all_goals try cases ht'
      simp only [OF, obj, cs] at hd; cases hd
      rw [hsz] at hs; cases hs
      simp [fComp] at hfit
      omega
  refine ⟨Sub.famElem (O := OF) (n := 10) (p := [.member 2 1]) (o := 4) (e := intTy) (qa := {}) (w := none)
      (q := {}) (i := 0) (sz := 4) hfa hsz (by decide) (by decide), fun o t q h => ?_, fun k => ?_⟩
  · rcases hsub h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp at h
  · have hno : ∀ j, 8 ≤ j → ¬ HasLeaf .empty OF 10 j k := by
      rintro j hj ⟨p, o, t, q, hl⟩
      cases hl with
      | scalar hs hc ha hst hoj hjs =>
        rcases hsub hs with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
        · exact hc 2 rfl
        · rw [hsz] at hst; cases hst; omega
        · exact ha _ _ rfl
        · rw [hsz] at hst; cases hst; omega
      | @bitField p o c qc w q d i mb bf j k hs hd hm hb =>
        rcases hsub hs with ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ <;> try cases ht
        simp only [OF, obj, cs] at hd; cases hd
        rcases i with _ | _ | i <;> simp [fComp] at hm <;> subst hm <;> simp [fN, fA] at hb
      | pad hs hd _ hoj hjs =>
        rcases hsub hs with ⟨-, rfl, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ <;> try cases ht
        simp only [OF, obj, cs] at hd; cases hd
        simp [fComp] at hjs; omega
      | unionRepr hs hd hu =>
        rcases hsub hs with ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ <;> try cases ht
        simp only [OF, obj, cs] at hd; cases hd
        simp [fComp] at hu
      | tail h0 => exact absurd h0 (by decide +kernel)
    exact ⟨hno 8 (by decide), hno 9 (by decide)⟩

/-- A `double _Complex` has the target's complex size, 16 bytes, so
`cd[1]` is at offset 16. On x86-64 `layoutSize`'s twice the real type's
size is also 16; what `typedSize`'s complex arm decides for every target
is pinned by `typedSize_of_objSize` (`VerifiedCC/Proof/CStep/Sub.lean`). -/
theorem typedSize_cdouble : typedSize T cs #[] (.complex .double) = some 16 := by decide +kernel

/-- `struct S;` never completed. -/
def sInc : Composite :=
  { tag := some "S", isUnion := false, complete := false, hasFlexibleArray := false, packed := false,
    size := 0, align := 0, members := #[] }

/-- `_Atomic struct S` of a never-completed `S` records size 0 and has no
size: it is incomplete, as `S` is (C17 6.2.5p27), so a declaration of
that type is no complete declaration for `InitBlock.objEnv`. -/
theorem typedSize_atomic_incomplete : typedSize T #[sInc] #[] (.atomic (.composite 0) 0 0) = none := by
  decide +kernel

/-- `_Atomic int` and `_Atomic struct P` have their recorded sizes. -/
theorem typedSize_atomic_complete :
    typedSize T cs #[] (.atomic (.int .int) 4 4) = some 4 ∧
      typedSize T cs #[] (.atomic (.composite 0) 12 4) = some 12 := by
  decide +kernel

def cdTy : QualType := .mk (.complex .double) {} none

theorem sub_cd1 :
    Sub .empty (obj (.mk (.array cdTy (.fixed 2)) {} none)) 32 [.element 1] 16 cdTy {} :=
  Sub.elem (O := obj (.mk (.array cdTy (.fixed 2)) {} none)) (n := 32) (p := []) (o := 0) (e := cdTy) (k := 2)
    (qa := {}) (w := none) (q := {}) (i := 1) (sz := 16) Sub.self (by decide) typedSize_cdouble nofun

/-! ### The attributes of a scalar object -/

/-- The subobjects of a scalar object: itself alone. -/
theorem sub_scalar {O : ObjType} {n p o t q} (hc : ∀ c, O.type.ty ≠ .composite c)
    (ha : ∀ e l, O.type.ty ≠ .array e l) (h : Sub .empty O n p o t q) :
    p = [] ∧ o = 0 ∧ t = O.type ∧ q = O.type.quals := by
  induction h with
  | trailElem _ hf => simp [FlexPolicy.empty] at hf
  | self => exact ⟨rfl, rfl, rfl, rfl⟩
  | member _ _ _ _ ih => obtain ⟨-, -, h, -⟩ := ih; exact absurd (congrArg QualType.ty h).symm (hc _)
  | elem _ _ _ _ ih => obtain ⟨-, -, h, -⟩ := ih; exact absurd (congrArg QualType.ty h).symm (ha _ _)
  | famElem _ _ _ _ ih => obtain ⟨-, -, h, -⟩ := ih; exact absurd (congrArg QualType.ty h).symm (ha _ _)
  | famElemIn _ _ _ _ _ _ _ _ ih => obtain ⟨-, -, h, -⟩ := ih; exact absurd (congrArg QualType.ty h).symm (ha _ _)

/-- Every leaf of a scalar object of its own size carries the object's
qualifiers. -/
theorem leaf_scalar {O : ObjType} {n j k p o t q} (hc : ∀ c, O.type.ty ≠ .composite c)
    (ha : ∀ e l, O.type.ty ≠ .array e l) (hn : O.size O.type.ty = some n)
    (h : Leaf .empty O n j k p o t q) : q = O.type.quals := by
  cases h with
  | scalar hs => exact (sub_scalar hc ha hs).2.2.2
  | bitField hs => exact absurd (congrArg QualType.ty (sub_scalar hc ha hs).2.2.1).symm (hc _)
  | pad hs => exact absurd (congrArg QualType.ty (sub_scalar hc ha hs).2.2.1).symm (hc _)
  | unionRepr hs => exact absurd (congrArg QualType.ty (sub_scalar hc ha hs).2.2.1).symm (hc _)
  | tail hs hj hjn => rw [hn] at hs; cases hs; omega

theorem leaf_self {O : ObjType} {n j k s} (hc : ∀ c, O.type.ty ≠ .composite c)
    (ha : ∀ e l, O.type.ty ≠ .array e l) (hs : O.size O.type.ty = some s) (hj : j < s) (hk : k < 8) :
    HasLeaf .empty O n j k :=
  ⟨[], 0, O.type, O.type.quals, Leaf.scalar Sub.self hc ha hs (Nat.zero_le _) (by omega) hk⟩

def OX : ObjType := obj cIntTy
def OY : ObjType := obj vIntTy
def OZ : ObjType := obj (.mk (.atomic (.int .int) 4 4) {} none)
def OW : ObjType := obj intTy

/-- Every bit of `const int x` is `const`, and none is volatile. -/
theorem constAt_x (j k : Nat) (hj : j < 4) (hk : k < 8) : ConstAt .empty OX 4 j k ∧ ¬ VolatileAt .empty OX 4 j k := by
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
theorem volatileAt_y (j k : Nat) (hj : j < 4) (hk : k < 8) : VolatileAt .empty OY 4 j k ∧ ¬ ConstAt .empty OY 4 j k := by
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
theorem atomicAt_z (j : Nat) (hj : j < 4) : AtomicAt .empty OZ 4 j := by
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
    ¬ AtomicAt .empty OW 4 j ∧ ¬ ConstAt .empty OW 4 j k ∧ ¬ VolatileAt .empty OW 4 j k := by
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
theorem union_v_not_const : ¬ ConstAt .empty OV 4 0 0 ∧ ¬ ConstAt .empty OV 4 2 0 := by
  have hV : Sub .empty OV 4 [] 0 (.mk (.composite 1) {} none) {} := Sub.self
  have hd : Sub .empty OV 4 [.member 1 1] 0 charTy {} :=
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
      hV rfl rfl (by decide) (by decide) (by decide) (by simp [vComp]) (.inr rfl) hnot)
    cases this

/-- Byte 4 of `struct P`, in `p.b[0]`, has a `const` leaf. -/
theorem p_b0_leaf : Leaf .empty OP 12 4 0 [.member 0 1, .element 0] 4 cIntTy { const := true } :=
  Leaf.scalar (O := OP) (n := 12) (j := 4) (k := 0) (s := 4)
    (Sub.elem (O := OP) (n := 12) (p := [.member 0 1]) (o := 4) (e := cIntTy) (k := 2) (qa := {}) (w := none)
      (q := {}) (i := 0) (sz := 4) sub_p_b (by decide) (by decide +kernel) nofun)
    (by intro c h; cases h) (by intro e l h; cases h) (by decide +kernel) (by decide) (by decide) (by decide)

/-- Byte 0 of `struct P`, in `p.a`, is not `const`. -/
theorem p_a_not_const : ¬ ConstAt .empty OP 12 0 0 := by
  rintro ⟨_, h⟩
  have ha : Sub .empty OP 12 [.member 0 0] 0 intTy {} :=
    Sub.member (O := OP) (n := 12) (p := []) (o := 0) (c := 0) (qc := {}) (w := none) (q := {}) (d := pComp)
      (i := 0) (mb := pA) Sub.self rfl rfl rfl
  have := h _ _ _ _ (Leaf.scalar (O := OP) (n := 12) (j := 0) (k := 0) (s := 4) ha
    (by intro c h; cases h) (by intro e l h; cases h) (by decide +kernel) (by decide) (by decide) (by decide))
  cases this

/-! ### Memory locations (C17 3.14) -/

def OR : ObjType := obj (.mk (.composite 4) {} none)
def OU : ObjType := obj (.mk (.composite 5) {} none)

theorem nz_r (l : Nat) (_ : 0 ≤ l) (hl : l ≤ 1) : NzBitField rComp l := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with rfl | rfl
  · exact ⟨rA, _, rfl, rfl, by decide⟩
  · exact ⟨rB, _, rfl, rfl, by decide⟩

/-- The zero-width bit-field is no bit-field of nonzero width, and there
is no member after `c`. -/
theorem not_nz_r2 : ¬ NzBitField rComp 2 := by
  rintro ⟨mb, bf, h1, h2, h3⟩
  simp [rComp] at h1; subst h1; simp [rZ, bfL] at h2; subst h2; simp at h3

theorem not_nz_r4 : ¬ NzBitField rComp 4 := by
  rintro ⟨mb, bf, h1, -⟩; simp [rComp] at h1

/-- **Two adjacent nonzero bit-fields are one memory location** (C17
3.14): bit 0 of byte 0 (`a`) and bit 4 of byte 0 (`b`) both lie in the
location of the run `a`, `b`, designated by its first member. -/
theorem memLoc_run : MemLoc .empty OR 8 [.member 4 0] 0 0 ∧ MemLoc .empty OR 8 [.member 4 0] 0 4 :=
  ⟨MemLoc.bfRun (O := OR) (n := 8) (p := []) (o := 0) (c := 4) (qc := {}) (w := none) (q := {}) (d := rComp)
      (i := 0) (i' := 1) (l := 0) (mb := rA) Sub.self rfl rfl (by decide) (by decide) nz_r (.inl rfl) not_nz_r2
      rfl (by decide) (by decide) ⟨_, rfl, by decide, by decide⟩,
    MemLoc.bfRun (O := OR) (n := 8) (p := []) (o := 0) (c := 4) (qc := {}) (w := none) (q := {}) (d := rComp)
      (i := 0) (i' := 1) (l := 1) (mb := rB) Sub.self rfl rfl (by decide) (by decide) nz_r (.inl rfl) not_nz_r2
      rfl (by decide) (by decide) ⟨_, rfl, by decide, by decide⟩⟩

/-- **A zero-width bit-field ends the run** (C17 3.14 NOTE 2): `c`'s bit
0 of byte 4 lies in the location of `c` alone. -/
theorem memLoc_c : MemLoc .empty OR 8 [.member 4 3] 4 0 :=
  MemLoc.bfRun (O := OR) (n := 8) (p := []) (o := 0) (c := 4) (qc := {}) (w := none) (q := {}) (d := rComp)
    (i := 3) (i' := 3) (l := 3) (mb := rC) Sub.self rfl rfl (by decide) (by decide)
    (fun l' h1 h2 => by
      obtain rfl : l' = 3 := by omega
      exact ⟨rC, _, rfl, rfl, by decide⟩)
    (.inr not_nz_r2) not_nz_r4 rfl (by decide) (by decide) ⟨_, rfl, by decide, by decide⟩

/-- The only subobject at the root path is the object itself. -/
theorem sub_nil {O : ObjType} {n o t q} (h : Sub .empty O n [] o t q) : o = 0 ∧ t = O.type := by
  generalize hp : ([] : List SubobjectStep) = p at h
  cases h with
  | trailElem _ hf => simp [FlexPolicy.empty] at hf
  | self => exact ⟨rfl, rfl⟩
  | member => simp at hp
  | elem => simp at hp
  | famElem => simp at hp
  | famElemIn => simp at hp

/-- A subobject one member below the root is a member that is no
bit-field (`Sub.member`). -/
theorem sub_member1 {O : ObjType} {n c i o t q} (h : Sub .empty O n [.member c i] o t q) :
    ∃ d mb, O.comps[c]? = some d ∧ d.members[i]? = some mb ∧ mb.bitField = none := by
  generalize hp : [SubobjectStep.member c i] = p at h
  cases h with
  | trailElem _ hf => simp [FlexPolicy.empty] at hf
  | self => cases hp
  | member _ hd hm hb =>
    obtain ⟨rfl, h⟩ := List.append_eq_singleton_iff.mp hp.symm |>.resolve_right (by simp)
    cases h; exact ⟨_, _, hd, hm, hb⟩
  | elem => have := congrArg List.getLast? hp; simp at this
  | famElem => have := congrArg List.getLast? hp; simp at this
  | famElemIn => have := congrArg List.getLast? hp; simp at this

/-- **The run does not reach past the zero-width bit-field**: `c`'s bit
is not in the location of the run `a`, `b`. -/
theorem memLoc_c_not_run : ¬ MemLoc .empty OR 8 [.member 4 0] 4 0 := by
  intro h
  generalize hp : [SubobjectStep.member 4 0] = p at h
  cases h with
  | scalar hs =>
    subst hp
    obtain ⟨d, mb, hd, hm, hb⟩ := sub_member1 hs
    cases hd; cases hm; cases hb
  | @bfRun p o c qc w q d i i' l mb j k hs hd hu hil hli hall hi hnext hm hk hoj hbit =>
    obtain ⟨rfl, h⟩ := List.append_eq_singleton_iff.mp hp.symm |>.resolve_right (by simp)
    cases h
    obtain ⟨rfl, -⟩ := sub_nil hs
    have hd' : d = rComp := by simpa [OR, obj, cs] using hd.symm
    subst hd'
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ 4 ≤ l) with rfl | rfl | rfl | rfl | h4
    · simp [rComp] at hm; subst hm; obtain ⟨_, h1, h2, h3⟩ := hbit; simp [rA, bfL] at h1; subst h1; simp at h2 h3
    · simp [rComp] at hm; subst hm; obtain ⟨_, h1, h2, h3⟩ := hbit; simp [rB, bfL] at h1; subst h1; simp at h2 h3
    · simp [rComp] at hm; subst hm; obtain ⟨_, h1, h2, h3⟩ := hbit; simp [rZ, bfL] at h1; subst h1; simp at h2 h3
    · exact not_nz_r2 (hall 2 (by omega) (by omega))
    · have : rComp.members.size ≤ l := by simp [rComp]; omega
      simp [Array.getElem?_eq_none this] at hm
  | @unionBf p o c qc w q d i mb j k hs hd hu =>
    obtain ⟨rfl, h⟩ := List.append_eq_singleton_iff.mp hp.symm |>.resolve_right (by simp)
    cases h
    have hd' : d = rComp := by simpa [OR, obj, cs] using hd.symm
    subst hd'; simp [rComp] at hu

/-- **Two union bit-fields over the same bits are two locations** (C17
3.14): bit 0 of `union U` lies in the location of `x` and in that of
`y`. -/
theorem memLoc_union : MemLoc .empty OU 4 [.member 5 0] 0 0 ∧ MemLoc .empty OU 4 [.member 5 1] 0 0 :=
  ⟨MemLoc.unionBf (O := OU) (n := 4) (p := []) (o := 0) (c := 5) (qc := {}) (w := none) (q := {}) (d := ubComp)
      (i := 0) (mb := uX) Sub.self rfl rfl ⟨uX, _, rfl, rfl, by decide⟩ rfl (by decide) (by decide)
      ⟨_, rfl, by decide, by decide⟩,
    MemLoc.unionBf (O := OU) (n := 4) (p := []) (o := 0) (c := 5) (qc := {}) (w := none) (q := {}) (d := ubComp)
      (i := 1) (mb := uY) Sub.self rfl rfl ⟨uY, _, rfl, rfl, by decide⟩ rfl (by decide) (by decide)
      ⟨_, rfl, by decide, by decide⟩⟩

/-! ### A bit with no leaf -/

/-- Every leaf of a scalar object of a positive size carries the
object's qualifiers, in a block of any size. -/
theorem leaf_scalar_pos {O : ObjType} {n j k p o t q s} (hc : ∀ c, O.type.ty ≠ .composite c)
    (ha : ∀ e l, O.type.ty ≠ .array e l) (hs : O.size O.type.ty = some s) (h0 : 0 < s)
    (h : Leaf .empty O n j k p o t q) : t = O.type ∧ q = O.type.quals ∧ j < s := by
  cases h with
  | scalar hsub _ _ hs' _ hj =>
    obtain ⟨-, rfl, rfl, rfl⟩ := sub_scalar hc ha hsub
    rw [hs] at hs'; cases hs'; exact ⟨rfl, rfl, by omega⟩
  | bitField hsub => exact absurd (congrArg QualType.ty (sub_scalar hc ha hsub).2.2.1).symm (hc _)
  | pad hsub => exact absurd (congrArg QualType.ty (sub_scalar hc ha hsub).2.2.1).symm (hc _)
  | unionRepr hsub => exact absurd (congrArg QualType.ty (sub_scalar hc ha hsub).2.2.1).symm (hc _)
  | tail hs' => rw [hs] at hs'; cases hs'; omega

/-- `const volatile _Atomic int`. -/
def OCVA : ObjType := obj (.mk (.atomic (.int .int) 4 4) { const := true, volatile := true } none)

/-- **No attribute holds where no leaf does**: in an 8-byte block of
`const volatile _Atomic int`, every bit of bytes 0 to 3 is `const` and
volatile, and those bytes are atomic, while byte 4, past the type, has
no leaf, so none of them holds there, though every leaf of the type
would give each (`HasLeaf`). -/
theorem no_leaf_no_attr :
    (∀ j k, j < 4 → k < 8 → ConstAt .empty OCVA 8 j k ∧ VolatileAt .empty OCVA 8 j k ∧ AtomicAt .empty OCVA 8 j) ∧
      ¬ HasLeaf .empty OCVA 8 4 0 ∧ ¬ ConstAt .empty OCVA 8 4 0 ∧ ¬ VolatileAt .empty OCVA 8 4 0 ∧ ¬ AtomicAt .empty OCVA 8 4 := by
  have hc : ∀ c, OCVA.type.ty ≠ .composite c := by intro c h; cases h
  have ha : ∀ e l, OCVA.type.ty ≠ .array e l := by intro e l h; cases h
  have hs : OCVA.size OCVA.type.ty = some 4 := by decide +kernel
  have hq : ∀ {j k p o t q}, Leaf .empty OCVA 8 j k p o t q → t = OCVA.type ∧ q = OCVA.type.quals ∧ j < 4 :=
    fun h => leaf_scalar_pos hc ha hs (by decide) h
  have hno : ∀ k, ¬ HasLeaf .empty OCVA 8 4 k := fun k ⟨_, _, _, _, h⟩ => absurd (hq h).2.2 (by decide)
  refine ⟨fun j k hj hk => ?_, hno 0, fun h => hno 0 h.1, fun h => hno 0 h.1, fun ⟨⟨k, h⟩, _⟩ => hno k h⟩
  have hl : HasLeaf .empty OCVA 8 j k := leaf_self hc ha hs hj hk
  exact ⟨⟨hl, fun _ _ _ _ h => by rw [(hq h).2.1]; rfl⟩, ⟨hl, fun _ _ _ _ h => by rw [(hq h).2.1]; rfl⟩,
    ⟨⟨k, hl⟩, fun _ _ _ _ _ h => by rw [(hq h).1]; exact ⟨_, _, _, rfl⟩⟩⟩

/-! ### Block-level attributes -/

/-- A live block of `size` bytes of declared type `ty`. -/
def blkT (ty : DeclTy) (size : Nat) : Block :=
  { size, align := 4, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .object true, owner := .unit, ty }

/-- **A declared type gives the block its attributes**: `const int x`'s
block is `const`, and `struct R`'s has the run's memory location. -/
theorem blk_declared : (blkT (.declared OX) 4).ConstAt 0 0 ∧ (blkT (.declared OR) 8).MemLoc [.member 4 0] 0 4 :=
  ⟨⟨by decide, (constAt_x 0 0 (by decide) (by decide)).1⟩, ⟨by decide, memLoc_run.2⟩⟩

/-- **Storage with no declared type, or of an unknown one, has none**
(`Block.ConstAt` and the others are `False` there). -/
theorem blk_untyped_unknown (ty : DeclTy) (hty : ty = .untyped ∨ ty = .unknown) (n j k : Nat)
    (path : List SubobjectStep) :
    ¬ (blkT ty n).ConstAt j k ∧ ¬ (blkT ty n).VolatileAt j k ∧ ¬ (blkT ty n).AtomicAt j ∧
      ¬ (blkT ty n).MemLoc path j k := by
  rcases hty with rfl | rfl <;>
    exact ⟨nofun, nofun, nofun, nofun⟩

/-- `const long`. -/
def OCL : ObjType := obj (.mk (.int .long) { const := true } none)

/-- **A declared type says nothing past its block** (`j < blk.size`): in
a 4-byte block of `const long`, byte 5 is `const`, and lies in the
`long`'s memory location, by the type, but not by the block. -/
theorem blk_guard :
    ConstAt .empty OCL 4 5 0 ∧ ¬ (blkT (.declared OCL) 4).ConstAt 5 0 ∧
      MemLoc .empty OCL 4 [] 5 0 ∧ ¬ (blkT (.declared OCL) 4).MemLoc [] 5 0 := by
  have hc : ∀ c, OCL.type.ty ≠ .composite c := by intro c h; cases h
  have ha : ∀ e l, OCL.type.ty ≠ .array e l := by intro e l h; cases h
  have hs : OCL.size OCL.type.ty = some 8 := by decide +kernel
  refine ⟨⟨leaf_self hc ha hs (by decide) (by decide), fun _ _ _ _ h => by
      rw [(leaf_scalar_pos hc ha hs (by decide) h).2.1]; rfl⟩,
    fun h => absurd h.1 (by decide),
    MemLoc.scalar Sub.self hc ha hs (by decide) (by decide) (by decide),
    fun h => absurd h.1 (by decide)⟩

/-! ### An `asm` block's view

The view an `asm` block's contract gets (`Mem.envView`) cannot tell two
memories apart that differ only in a block's declared type or
effective-type tags, where the two types agree on being `const`
(`Block.viewKind`). -/

theorem envView_ty (m : Mem) (b : BlockId) (blk : Block) (ty : DeclTy) (e : Nat → Option (ObjType × Nat × Nat))
    (h : m.blocks b = some blk) (hk : ({ blk with ty } : Block).viewKind = blk.viewKind) :
    Mem.envView { m with blocks := fun b' => if b' = b then some { blk with ty, eff := e } else m.blocks b' } =
      Mem.envView m := by
  simp only [Mem.envView, Mem.mk.injEq, and_true]
  funext b'
  by_cases hb : b' = b
  · subst hb; simp [h]; exact hk
  · simp [hb]

/-! ### An unnamed bit-field is no union alternative -/

def OU2 : ObjType := obj (.mk (.composite 6) {} none)

/-- The subobjects of `union U2`: itself and `c` (the unnamed bit-field
is none). -/
theorem sub_u2 {p o t q} (h : Sub .empty OU2 4 p o t q) :
    (p = [] ∧ o = 0 ∧ t = OU2.type ∧ q = {}) ∨ (p = [.member 6 0] ∧ o = 0 ∧ t = cUintTy ∧ q = { const := true }) := by
  induction h with
  | trailElem _ hf => simp [FlexPolicy.empty] at hf
  | self => exact .inl ⟨rfl, rfl, rfl, rfl⟩
  | @member p o c qc w q d i mb _ hd hm hb ih =>
    rcases ih with ⟨rfl, rfl, ht, rfl⟩ | ⟨-, -, ht, -⟩
    · cases ht
      simp only [OU2, obj, cs] at hd
      cases hd
      rcases i with _ | _ | i <;> simp [u2Comp] at hm <;> subst hm
      · exact .inr ⟨rfl, rfl, rfl, rfl⟩
      · simp [u2Z] at hb
    · cases ht
  | elem hs _ _ _ ih =>
    rcases ih with ⟨-, -, ht, -⟩ | ⟨-, -, ht, -⟩ <;> cases ht
  | famElem hs _ _ _ ih =>
    rcases ih with ⟨-, -, ht, -⟩ | ⟨-, -, ht, -⟩ <;> cases ht
  | famElemIn _ _ _ _ _ _ _ _ ih =>
    rcases ih with ⟨-, -, ht, -⟩ | ⟨-, -, ht, -⟩ <;> cases ht

/-- Bit 0 of `union U2` is `const`: its only value-bearing alternative,
`c`, is, and the unnamed bit-field gives no representation leaf (C17
6.7.2.1p12, 6.2.6.1p7). -/
theorem union_unnamed_const : ConstAt .empty OU2 4 0 0 := by
  refine ⟨⟨_, _, _, _, Leaf.scalar (O := OU2) (n := 4) (j := 0) (k := 0) (s := 4)
    (Sub.member (O := OU2) (n := 4) (p := []) (o := 0) (c := 6) (qc := {}) (w := none) (q := {}) (d := u2Comp)
      (i := 0) (mb := u2C) Sub.self rfl rfl rfl)
    (by intro c h; cases h) (by intro e l h; cases h) (by decide +kernel) (by decide) (by decide) (by decide)⟩, ?_⟩
  intro p o t q h
  cases h with
  | scalar hs hc =>
    rcases sub_u2 hs with ⟨-, -, rfl, -⟩ | ⟨-, -, -, rfl⟩
    · exact absurd rfl (hc 6)
    · rfl
  | @bitField p o c qc w q d i mb bf j k hs hd hm hb _ _ hbit =>
    rcases sub_u2 hs with ⟨-, -, ht, -⟩ | ⟨-, -, ht, -⟩ <;> cases ht
    simp only [OU2, obj, cs] at hd; cases hd
    rcases i with _ | _ | i <;> simp [u2Comp] at hm <;> subst hm
    · simp [u2C] at hb
    · exact absurd hbit.1 (by decide)
  | pad hs hd hu => rcases sub_u2 hs with ⟨-, -, ht, -⟩ | ⟨-, -, ht, -⟩ <;> cases ht; simp only [OU2, obj, cs] at hd; cases hd; cases hu
  | @unionRepr p o c qc w q d mb j k hs hd _ _ _ _ hmem hnm hno =>
    rcases sub_u2 hs with ⟨-, rfl, ht, -⟩ | ⟨-, -, ht, -⟩ <;> cases ht
    simp only [OU2, obj, cs] at hd; cases hd
    have : mb = u2C ∨ mb = u2Z := by simpa [u2Comp] using hmem
    rcases this with rfl | rfl
    · exact absurd ⟨4, by decide +kernel, by decide, by decide⟩ hno
    · simp [u2Z] at hnm
  | tail hs => cases hs

/-! ### A flexible array member of a union's member -/

def OWu : ObjType := obj (.mk (.composite 8) {} none)

/-- The subobjects of `union W` in a 16-byte block: `g.a`'s elements are
those within `struct G`'s 8 bytes, `g.a[0]` to `g.a[2]`, though the
block has room past them (C17 6.7.2.1p18's replacement array fits in
`g`; docs/design/C17-PROFILE.md, section 4.3). -/
theorem sub_w {p o t q} (h : Sub .empty OWu 16 p o t q) :
    (p = [] ∧ o = 0 ∧ t = OWu.type) ∨ (p = [.member 8 0] ∧ o = 0 ∧ t = gTy) ∨
    (p = [.member 8 1] ∧ o = 0 ∧ t = intTy) ∨ (p = [.member 8 0, .member 7 0] ∧ o = 0 ∧ t = intTy) ∨
    (p = [.member 8 0, .member 7 1] ∧ o = 4 ∧ t = charTy) ∨
    (p = [.member 8 0, .member 7 2] ∧ o = 5 ∧ t = gATy) ∨
    (∃ i, i < 3 ∧ p = [.member 8 0, .member 7 2, .element i] ∧ o = 5 + i ∧ t = charTy) := by
  induction h with
  | trailElem _ hf => simp [FlexPolicy.empty] at hf
  | self => exact .inl ⟨rfl, rfl, rfl⟩
  | @member p o c qc w q d i mb _ hd hm hb ih =>
    rcases ih with ⟨rfl, rfl, ht⟩ | ⟨rfl, rfl, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ |
      ⟨_, -, -, -, ht⟩
    · cases ht
      simp only [OWu, obj, cs] at hd
      cases hd
      rcases i with _ | _ | i <;> simp [wComp] at hm <;> subst hm
      · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
      · exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
    · cases ht
      simp only [OWu, obj, cs] at hd
      cases hd
      rcases i with _ | _ | _ | i <;> simp [gComp] at hm <;> subst hm
      · exact .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))))
    all_goals cases ht
  | elem _ _ _ _ ih =>
    rcases ih with ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ |
      ⟨_, -, -, -, ht⟩ <;> cases ht
  | famElem _ _ _ hl ih =>
    rcases ih with ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨rfl, -, -⟩ |
      ⟨_, -, -, -, ht⟩
    all_goals first | cases ht | simp at hl
  | famElemIn _ hd hp _ hsz _ hfit ihp ih =>
    rcases ih with ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨rfl, rfl, ht⟩ |
      ⟨_, -, -, -, ht⟩
    all_goals try cases ht
    obtain ⟨rfl, h⟩ := List.append_inj' (hp.symm.trans
      (show [SubobjectStep.member 8 0, .member 7 2] = [.member 8 0] ++ [.member 7 2] from rfl)) rfl
    cases h
    rcases ihp with ⟨h, -⟩ | ⟨-, rfl, ht⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨_, -, h, -⟩
    all_goals try cases h
    cases ht
    simp only [OWu, obj, cs] at hd
    cases hd
    have h1 : OWu.size charTy.ty = some 1 := by decide +kernel
    rw [h1] at hsz; cases hsz
    refine .inr (.inr (.inr (.inr (.inr (.inr ⟨_, ?_, rfl, by omega, rfl⟩)))))
    simp [gComp] at hfit
    omega

/-- `g.a[2]`, the last byte of `struct G`, is a subobject
(`Sub.famElemIn`). -/
theorem sub_w_ga2 : Sub .empty OWu 16 [.member 8 0, .member 7 2, .element 2] 7 charTy {} :=
  have hg : Sub .empty OWu 16 [.member 8 0] 0 gTy {} :=
    Sub.member (O := OWu) (n := 16) (p := []) (o := 0) (c := 8) (qc := {}) (w := none) (q := {}) (d := wComp)
      (i := 0) (mb := wG) (Sub.self (fx := .empty) (O := OWu) (n := 16)) rfl rfl rfl
  Sub.famElemIn (O := OWu) (n := 16) (p := [.member 8 0, .member 7 2]) (o := 5) (e := charTy) (qa := {})
    (w := none) (q := {}) (i := 2) (sz := 1) (p' := [.member 8 0]) (c := 7) (j := 2) (o' := 0) (qc := {})
    (w' := none) (q' := {}) (d := gComp) hg rfl rfl
    (Sub.member (O := OWu) (n := 16) (p := [.member 8 0]) (o := 0) (c := 7) (qc := {}) (w := none) (q := {})
      (d := gComp) (i := 2) (mb := gA) hg rfl rfl rfl)
    (by decide +kernel) (by decide) (by decide)

/-- `g.a[3]` is no subobject: it would be past `struct G`'s 8 bytes,
though within the block's 16. -/
theorem not_sub_w_ga3 {o t q} : ¬ Sub .empty OWu 16 [.member 8 0, .member 7 2, .element 3] o t q := by
  intro h
  rcases sub_w h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨i, hi, h, -⟩
  all_goals simp at h
  omega

/-! ### A bit-field after an ordinary member (C17 3.14 NOTE 2) -/

def OB : ObjType := obj (.mk (.composite 9) {} none)

/-- **A bit-field after an ordinary member has its own location**: in
`struct B`, `b`'s bit (bit 0 of byte 2) lies in the run that `b` alone
makes, though `a` and `b` share a storage unit; `c` ends `a`'s run. -/
theorem memLoc_b : MemLoc .empty OB 4 [.member 9 2] 2 0 :=
  MemLoc.bfRun (O := OB) (n := 4) (p := []) (o := 0) (c := 9) (qc := {}) (w := none) (q := {}) (d := bComp)
    (i := 2) (i' := 2) (l := 2) (mb := bB) Sub.self rfl rfl (by decide) (by decide)
    (fun l' h1 h2 => by
      obtain rfl : l' = 2 := by omega
      exact ⟨bB, _, rfl, rfl, by decide⟩)
    (.inr (by rintro ⟨mb, bf, h1, h2, -⟩; simp [bComp] at h1; subst h1; simp [bC] at h2))
    (by rintro ⟨mb, bf, h1, -⟩; simp [bComp] at h1) rfl (by decide) (by decide) ⟨_, rfl, by decide, by decide⟩

/-- **... and not `a`'s**: `b`'s bit is not in the location designated
by `a`'s path, as it would be if the run passed over `c`. -/
theorem memLoc_b_not_a : ¬ MemLoc .empty OB 4 [.member 9 0] 2 0 := by
  intro h
  generalize hp : [SubobjectStep.member 9 0] = p at h
  cases h with
  | scalar hs =>
    subst hp
    obtain ⟨d, mb, hd, hm, hb⟩ := sub_member1 hs
    cases hd; cases hm; cases hb
  | @bfRun p o c qc w q d i i' l mb j k hs hd hu hil hli hall hi hnext hm hk hoj hbit =>
    obtain ⟨rfl, h⟩ := List.append_eq_singleton_iff.mp hp.symm |>.resolve_right (by simp)
    cases h
    obtain ⟨rfl, -⟩ := sub_nil hs
    have hd' : d = bComp := by simpa [OB, obj, cs] using hd.symm
    subst hd'
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ 3 ≤ l) with rfl | rfl | rfl | h3
    · simp [bComp] at hm; subst hm; obtain ⟨_, h1, h2, h3⟩ := hbit; simp [bA, bfL] at h1; subst h1; simp at h2 h3
    · simp [bComp] at hm; subst hm; obtain ⟨_, h1, -⟩ := hbit; simp [bC] at h1
    · obtain ⟨mb', bf', h1, h2, -⟩ := hall 1 (by omega) (by omega)
      simp [bComp] at h1; subst h1; simp [bC] at h2
    · have : bComp.members.size ≤ l := by simp [bComp]; omega
      simp [Array.getElem?_eq_none this] at hm
  | @unionBf p o c qc w q d i mb j k hs hd hu =>
    obtain ⟨rfl, h⟩ := List.append_eq_singleton_iff.mp hp.symm |>.resolve_right (by simp)
    cases h
    have hd' : d = bComp := by simpa [OB, obj, cs] using hd.symm
    subst hd'; simp [bComp] at hu

/-! ### The volatile and atomic forms at the block's edge -/

/-- `volatile long` and `_Atomic long`. -/
def OVL : ObjType := obj (.mk (.int .long) { volatile := true } none)
def OAL : ObjType := obj (.mk (.atomic (.int .long) 8 8) {} none)

/-- **The volatile and atomic block forms hold in the block, and not past
it** (`j < blk.size`, as `blk_guard` for `const`): in a 4-byte block of
`volatile long`, byte 0 is volatile, and byte 5 is by the type but not by
the block; so for `_Atomic long` and atomicity. -/
theorem blk_guard_vol_atomic :
    (blkT (.declared OVL) 4).VolatileAt 0 0 ∧ VolatileAt .empty OVL 4 5 0 ∧ ¬ (blkT (.declared OVL) 4).VolatileAt 5 0 ∧
      (blkT (.declared OAL) 4).AtomicAt 0 ∧ AtomicAt .empty OAL 4 5 ∧ ¬ (blkT (.declared OAL) 4).AtomicAt 5 := by
  have hcV : ∀ c, OVL.type.ty ≠ .composite c := by intro c h; cases h
  have haV : ∀ e l, OVL.type.ty ≠ .array e l := by intro e l h; cases h
  have hsV : OVL.size OVL.type.ty = some 8 := by decide +kernel
  have hcA : ∀ c, OAL.type.ty ≠ .composite c := by intro c h; cases h
  have haA : ∀ e l, OAL.type.ty ≠ .array e l := by intro e l h; cases h
  have hsA : OAL.size OAL.type.ty = some 8 := by decide +kernel
  have hv : ∀ j, j < 8 → VolatileAt .empty OVL 4 j 0 := fun j hj =>
    ⟨leaf_self hcV haV hsV hj (by decide), fun _ _ _ _ h => by rw [(leaf_scalar_pos hcV haV hsV (by decide) h).2.1]; rfl⟩
  have hat : ∀ j, j < 8 → AtomicAt .empty OAL 4 j := fun j hj =>
    ⟨⟨0, leaf_self hcA haA hsA hj (by decide)⟩, fun _ _ _ _ _ h => by
      rw [(leaf_scalar_pos hcA haA hsA (by decide) h).1]; exact ⟨_, _, _, rfl⟩⟩
  exact ⟨⟨by decide, hv 0 (by decide)⟩, hv 5 (by decide), fun h => absurd h.1 (by decide),
    ⟨by decide, hat 0 (by decide)⟩, hat 5 (by decide), fun h => absurd h.1 (by decide)⟩

/-! ### The reserved byte of an array of no bytes -/

/-- `const volatile int`, and `const volatile int[0]`, a row of `a`. -/
def cvIntTy : QualType := .mk (.int .int) { const := true, volatile := true } none
def cv0Row : QualType := .mk (.array cvIntTy (.fixed 0)) {} none

/-- `const volatile int a[n][0]` with `n` 3, as its block records it (the
lengths fixed): a type of no bytes, in the one-byte block `vlaBytes`
gives it (`SemTestsVla.vla_alloc_empty_volatile_none`). -/
def OCV0 : ObjType := obj (.mk (.array cv0Row (.fixed 3)) {} none)

/-- `a`'s subobjects are `a` and its rows: a row has no elements. -/
theorem sub_cv0 {p o t q} (h : Sub .empty OCV0 1 p o t q) : t = OCV0.type ∨ t = cv0Row := by
  induction h with
  | trailElem _ hf => simp [FlexPolicy.empty] at hf
  | self => exact .inl rfl
  | member _ _ _ _ ih => rcases ih with h | h <;> simp [OCV0, obj, cv0Row] at h
  | elem _ hi _ _ ih =>
    rcases ih with h | h <;> simp only [OCV0, obj, cv0Row] at h <;> cases h
    · exact .inr rfl
    · exact absurd hi (Nat.not_lt_zero _)
  | famElem _ _ _ _ ih => rcases ih with h | h <;> simp [OCV0, obj, cv0Row] at h
  | famElemIn _ _ _ _ _ _ _ _ ih => rcases ih with h | h <;> simp [OCV0, obj, cv0Row] at h

/-- **The reserved byte has a leaf, `const`, and nothing else**
(`Leaf.tail`): byte 0 of `const volatile int a[n][0]`'s block, with
`n > 0`, has a representation leaf with the element's `const` (C17
6.7.3p9) and no volatility: the block is `const` there, and not
volatile, atomic or in any memory location. -/
theorem reserved_byte :
    HasLeaf .empty OCV0 1 0 0 ∧ (blkT (.declared OCV0) 1).ConstAt 0 0 ∧ ¬ (blkT (.declared OCV0) 1).VolatileAt 0 0 ∧
      ¬ (blkT (.declared OCV0) 1).AtomicAt 0 ∧ ∀ p, ¬ (blkT (.declared OCV0) 1).MemLoc p 0 0 := by
  have hs : OCV0.size OCV0.type.ty = some 0 := by decide +kernel
  have hl : Leaf .empty OCV0 1 0 0 [] 0 (reprTy { const := true }) { const := true } := Leaf.tail hs (by decide) (by decide)
  have hq : ∀ {j k p o t q}, Leaf .empty OCV0 1 j k p o t q → t = reprTy { const := true } ∧ q = { const := true } := by
    intro j k p o t q h
    cases h with
    | scalar hsub _ ha => rcases sub_cv0 hsub with e | e <;> subst e <;> exact (ha _ _ rfl).elim
    | bitField hsub => rcases sub_cv0 hsub with e | e <;> simp [OCV0, obj, cv0Row] at e
    | pad hsub => rcases sub_cv0 hsub with e | e <;> simp [OCV0, obj, cv0Row] at e
    | unionRepr hsub => rcases sub_cv0 hsub with e | e <;> simp [OCV0, obj, cv0Row] at e
    | tail => exact ⟨rfl, rfl⟩
  refine ⟨⟨_, _, _, _, hl⟩, ⟨by decide, ⟨_, _, _, _, hl⟩, fun _ _ _ _ h => by rw [(hq h).2]⟩,
    fun h => absurd (h.2.2 _ _ _ _ hl) (by decide), fun h => ?_, fun p h => ?_⟩
  · obtain ⟨b, s, a, he⟩ := h.2.2 0 _ _ _ _ hl
    cases he
  · obtain ⟨-, h⟩ := h
    cases h with
    | scalar hsub _ ha => rcases sub_cv0 hsub with e | e <;> subst e <;> exact (ha _ _ rfl).elim
    | bfRun hsub => rcases sub_cv0 hsub with e | e <;> simp [OCV0, obj, cv0Row] at e
    | unionBf hsub => rcases sub_cv0 hsub with e | e <;> simp [OCV0, obj, cv0Row] at e

end VerifiedCC.C.SemTestsTyped
