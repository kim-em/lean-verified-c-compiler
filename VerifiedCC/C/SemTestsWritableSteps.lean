/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsWritable
import VerifiedCC.C.SemTestsR3
import VerifiedCC.C.SemTestsVarargs

/-!
# Regression tests of the C semantics: writability by declared type, with
other test files' fixtures

The tests of `VerifiedCC/C/SemTestsWritable.lean` that use the fixtures of
other test files:

* `va_arg_const_fp`: `va_arg` writes the 4 bytes of `gp_offset`, of a
  `va_list` at offset 8 of another object, and a `const` byte past them,
  or at the object's start, does not stop it.
* `va_start_const_fp_no_step`: `va_start` writes all 24, so a `const`
  byte among them stops it.
* `va_arg_ovf_const_gp`: from the overflow area, `va_arg` writes
  `overflow_arg_area` only, so a `const` `gp_offset` does not stop it;
  `va_arg_reg_const_gp_no_step`: it stops the register case, with the
  cursor otherwise viable and the object's first 4 bytes writable (both
  with the `va_list` at offset 8). `va_gp_const` is the permission lemma
  at offset 0.
* `const_local_inits`, `const_member_inits`: initialisations of a
  `const` local and of a `const` member of a local structure step.
-/

namespace VerifiedCC.C.SemTestsWritable

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTests (T intTy blk0 mem1 fixTy fxCInt gv fd ex L2)
open VerifiedCC.C.SemTestsTyped (cIntTy uintTy cUintTy bfL)

/-! ### 5. `va_arg` writes 4 bytes of the `va_list` -/

/-- **Byte 4, `fp_offset`'s, is `const`**: a write of the whole `va_list`
(`vaListSize`, 24 bytes), or of 8 bytes from its start, is refused
(`va_start_const_fp_no_step`). -/
theorem va_fp_const {blk : Block} (hty : blk.ty = .declared (wobj 3)) (hs : 8 ≤ blk.size) :
    ¬ blk.WritableBytes 0 8 ∧ ¬ blk.WritableBytes 0 vaListSize := by
  have hc : blk.ConstAt 4 0 := by
    unfold Block.ConstAt; rw [hty]
    refine ⟨by omega, constAt_members (d := vaCComp) rfl rfl (wobj_scalars 3 _ rfl) rfl (by decide +kernel)
      ⟨1, vaFp, rfl, 4, by decide +kernel, by decide, by decide⟩ (by decide) ?_⟩
    intro i mb hmb hb
    have hm := mem_of_idx hmb
    simp [vaCComp] at hm
    have e4 : (wobj 3).size uintTy.ty = some 4 := by decide +kernel
    have e8 : (wobj 3).size voidPtr.ty = some 8 := by decide +kernel
    rcases hm with rfl | rfl | rfl | rfl
    · obtain ⟨s, hs, -, h2⟩ := hb
      rw [show vaGp.type.ty = uintTy.ty from rfl, e4] at hs; cases hs; simp [vaGp] at h2
    · rfl
    · obtain ⟨s, hs, h1, -⟩ := hb
      rw [show vaOvf.type.ty = voidPtr.ty from rfl, e8] at hs; cases hs; simp [vaOvf] at h1
    · obtain ⟨s, hs, h1, -⟩ := hb
      rw [show vaReg.type.ty = voidPtr.ty from rfl, e8] at hs; cases hs; simp [vaReg] at h1
  exact ⟨Block.not_writableBytes_of_constAt (by decide) (by decide) (by decide) hc,
    Block.not_writableBytes_of_constAt (by decide) (by decide) (by decide) hc⟩

/-- `SemTestsVarargs.base`, with `ap`'s block (0) of the `va_list` type with
a `const` `fp_offset`. -/
def baseC : Mem :=
  { SemTestsVarargs.base with
    blocks := fun b => if b = 0 then some (SemTestsVarargs.blkOf (.declared (wobj 3)) 24 8 16)
      else SemTestsVarargs.base.blocks b }

/-- **`va_start` refuses a `va_list` with a `const` byte** among its 24
(`Red.vaStart`, `Block.WritableBytes off vaListSize`): `fp_offset`'s. -/
theorem va_start_const_fp_no_step (r' : RExpr) (m' : Mem) :
    ¬ Red SemTestsVarargs.X (SemTestsVarargs.startR SemTestsVarargs.ap) (baseC.vaInstall 1 2 SemTestsVarargs.lay) r' m' := by
  intro h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | vaStart _ hr hb hw =>
    cases hr with
    | blk hb₁ =>
      rw [hb₁] at hb; cases hb
      have h0 : (baseC.vaInstall 1 2 SemTestsVarargs.lay).blocks 0 =
          some (SemTestsVarargs.blkOf (.declared (wobj 3)) 24 8 16) := by
        first | rfl | simp [Mem.vaInstall, baseC]
      rw [h0] at hb₁; cases hb₁
      exact (va_fp_const (blk := SemTestsVarargs.blkOf (.declared (wobj 3)) 24 8 16) rfl (by decide)).2 hw

/-- A `va_list` structure whose `gp_offset` is `const`, the rest not. -/
def vaGcGp : Member := { name := some "gp_offset", type := cUintTy, offset := 0, align := 4 }
def vaGcFp : Member := { name := some "fp_offset", type := uintTy, offset := 4, align := 4 }
def vaGComp : Composite :=
  { tag := some "__va_list_tag", isUnion := false, complete := true, hasFlexibleArray := false, packed := false,
    size := 24, align := 8, members := #[vaGcGp, vaGcFp, vaOvf, vaReg] }

def OVG : ObjType :=
  { target := T, unit := 0, comps := #[vaGComp], enums := #[], type := .mk (.composite 0) {} none }

theorem vaG_scalars : ScalarMembers vaGComp := by
  intro i mb hmb _
  have hm := mem_of_idx hmb
  simp [vaGComp] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> refine ⟨fun _ h => ?_, fun _ _ h => ?_⟩ <;>
    simp [vaGcGp, vaGcFp, vaOvf, vaReg, uintTy, cUintTy, voidPtr] at h <;> cases h

/-- A permission lemma: **its `gp_offset` may not be written**, byte 0
being `const` (the step test is `va_arg_reg_const_gp_no_step`, with the
structure inside another). -/
theorem va_gp_const {blk : Block} (hty : blk.ty = .declared OVG) (hs : 4 ≤ blk.size) : ¬ blk.WritableBytes 0 4 := by
  refine Block.not_writableBytes_of_constAt (j := 0) (k := 0) (by decide) (by decide) (by decide) ?_
  unfold Block.ConstAt; rw [hty]
  refine ⟨by omega, constAt_members (d := vaGComp) rfl rfl vaG_scalars rfl (by decide +kernel)
    ⟨0, vaGcGp, rfl, 4, by decide +kernel, by decide, by decide⟩ (by decide) ?_⟩
  intro i mb hmb hb
  have hm := mem_of_idx hmb
  simp [vaGComp] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · rfl
  all_goals obtain ⟨s, -, h1, -⟩ := hb
  all_goals simp [vaGcFp, vaOvf, vaReg] at h1

/-! #### `va_arg` on a `va_list` at offset 8 of another object

So that a range taken from the block's start, not the `va_list`'s, is
told apart: `struct WA { const unsigned x; unsigned y; struct
__va_list_tag v; }` (`v.fp_offset` `const`), and `struct WB { unsigned
x; unsigned y; struct __va_list_tag v; }` (`v.gp_offset` `const`). In
`WA`, bytes 0 to 3 are `const` and `v.gp_offset`'s, 8 to 11, are not; in
`WB` the reverse, and bytes 8 to 15 hold the `const` `v.gp_offset` where
`v.overflow_arg_area`'s, 16 to 23, do not. -/

def vtagTy : QualType := .mk (.composite 0) {} none
def wcX : Member := { name := some "x", type := cUintTy, offset := 0, align := 4 }
def wX : Member := { name := some "x", type := uintTy, offset := 0, align := 4 }
def wY : Member := { name := some "y", type := uintTy, offset := 4, align := 4 }
def wV : Member := { name := some "v", type := vtagTy, offset := 8, align := 8 }
def waComp : Composite :=
  { tag := some "WA", isUnion := false, complete := true, hasFlexibleArray := false, packed := false,
    size := 32, align := 8, members := #[wcX, wY, wV] }
def wbComp : Composite :=
  { tag := some "WB", isUnion := false, complete := true, hasFlexibleArray := false, packed := false,
    size := 32, align := 8, members := #[wX, wY, wV] }

def OWA : ObjType :=
  { target := T, unit := 0, comps := #[vaCComp, waComp], enums := #[], type := .mk (.composite 1) {} none }
def OWB : ObjType :=
  { target := T, unit := 0, comps := #[vaGComp, wbComp], enums := #[], type := .mk (.composite 1) {} none }

/-- A bit of a member of `v` whose type is not `const` is not `const`:
the leaf `v.mb` holds it. -/
theorem not_constAt_v {O : ObjType} {n j k i s : Nat} {d1 d0 : Composite} {mb : Member}
    (hO : O.type = .mk (.composite 1) {} none) (hd1 : O.comps[1]? = some d1) (hm1 : d1.members[2]? = some wV)
    (hd0 : O.comps[0]? = some d0) (hm0 : d0.members[i]? = some mb) (hbf : mb.bitField = none)
    (hc : ∀ c, mb.type.ty ≠ .composite c) (ha : ∀ e l, mb.type.ty ≠ .array e l) (hs : O.size mb.type.ty = some s)
    (hj1 : 8 + mb.offset ≤ j) (hj2 : j < 8 + mb.offset + s) (hk : k < 8) (hq : mb.type.quals.const = false) :
    ¬ C.ConstAt .empty O n j k := by
  rintro ⟨-, hall⟩
  have h0 : Sub .empty O n [] 0 (.mk (.composite 1) {} none) {} := by
    have h := Sub.self (fx := .empty) (O := O) (n := n); rw [hO] at h; exact h
  have h1 := Sub.member (mb := wV) h0 hd1 hm1 rfl
  have h2 := Sub.member (p := [] ++ [.member 1 2]) (o := 0 + wV.offset) (qc := {}) (w := none) (c := 0) h1 hd0 hm0 hbf
  have hl := Leaf.scalar h2 hc ha hs (by simp [wV]; omega) (by simp [wV]; omega) hk
  have := hall _ _ _ _ hl
  simp [Quals.union, hq, wV, vtagTy] at this
  exact absurd this (by decide)

/-- `ap` at offset 8 of block 0 in `M`, holding `gp_offset` `g` and the
pointers `po` and `pr`. -/
theorem get_at8 {M : Mem} {blk : Block} (l : List (BitVec 8)) (g : Nat) (po pr : Ptr) (hb : M.blocks 0 = some blk)
    (hk : blk.alive = true ∧ blk.isObject = true) (hs : 32 ≤ blk.size) (hal : 8 ∣ blk.align)
    (hl : SemTestsVarargs.bytesAt M 0 8 4 = l.map .int) (hg : (intOfBytes false l).toNat = g)
    (ho : SemTestsVarargs.bytesAt M 0 16 8 = ptrFrags po) (hr : SemTestsVarargs.bytesAt M 0 24 8 = ptrFrags pr) :
    VaListGet M (.blk 0 8 .whole) 0 8 M g po pr := by
  subst hg
  refine .mk (m₁ := M) (m₂ := M) (SemTestsVarargs.resolve_of hb hk hs hal (by decide)) hb ?_ ?_ ?_
  · rw [SemTestsVarargs.getBytes_at hb, hl]
    exact .int (SemTestsVarargs.noFrags _ _ (by simp [SemTestsVarargs.isFrag])) (SemTestsVarargs.intBytes_ints _ _)
  · rw [SemTestsVarargs.getBytes_at hb]; exact SemTestsVarargs.field_of ho
  · rw [SemTestsVarargs.getBytes_at hb]; exact SemTestsVarargs.field_of hr

/-- What a `va_list` at offset 8 of block 0 holds, read. -/
theorem get_inv8 {M : Mem} {l : List (BitVec 8)} {g : Nat} {po pr : Ptr}
    (hl : SemTestsVarargs.bytesAt M 0 8 4 = l.map .int) (hg : (intOfBytes false l).toNat = g)
    (ho : SemTestsVarargs.bytesAt M 0 16 8 = ptrFrags po) (hr : SemTestsVarargs.bytesAt M 0 24 8 = ptrFrags pr)
    {b off m₁ gp ovf reg} (h : VaListGet M (.blk 0 8 .whole) b off m₁ gp ovf reg) :
    b = 0 ∧ off = 8 ∧ m₁ = M ∧ gp = g ∧ ovf = po ∧ reg = pr := by
  cases h with
  | mk hR hb hd₁ hd₂ hd₃ =>
    cases hR
    rw [SemTestsVarargs.getBytes_at hb, hl] at hd₁
    rw [SemTestsVarargs.getBytes_at hb, show (8 + 8 : Nat) = 16 from rfl, ho] at hd₂
    rw [SemTestsVarargs.getBytes_at hb, show (8 + 16 : Nat) = 24 from rfl, hr] at hd₃
    obtain ⟨e₁, v₁⟩ := SemTestsVarargs.decode_ints hd₁
    obtain ⟨e₂, rfl⟩ := SemTestsVarargs.field_frags_eq hd₂
    obtain ⟨e₃, rfl⟩ := SemTestsVarargs.field_frags_eq hd₃
    cases v₁; subst e₃; subst e₂; subst e₁
    exact ⟨rfl, rfl, rfl, hg, rfl, rfl⟩

/-- `SemTestsVarargs.base` with block 0 of declared type `O` and 32 bytes,
the call's arguments installed, and `apBytes gp o` at offset 8. -/
def baseW (O : ObjType) : Mem :=
  { SemTestsVarargs.base with
    blocks := fun b => if b = 0 then some (SemTestsVarargs.blkOf (.declared O) 32 8 16)
      else SemTestsVarargs.base.blocks b }

def apW (O : ObjType) (gp o : Nat) : Mem :=
  ((baseW O).vaInstall 1 2 SemTestsVarargs.lay).setAt 0 8 (SemTestsVarargs.apBytes gp o)

theorem apW_blk0 (O : ObjType) (gp o : Nat) :
    (apW O gp o).blocks 0 =
      some (Mem.setBytes (SemTestsVarargs.blkOf (.declared O) 32 8 16) 8 (SemTestsVarargs.apBytes gp o)) := by
  first | rfl | simp [apW, baseW, Mem.setAt, Mem.vaInstall, Mem.update]

/-- **`va_arg(ap, int)` steps**, `ap` at offset 8 of a `struct WA`, though
byte 12 (`v.fp_offset`) and bytes 0 to 3 are `const`: it writes
`gp_offset` only, bytes 8 to 11 (`Red.vaArgReg`, `Block.WritableBytes off
4`). A rule that wrote 8 bytes there, or 4 from the block's start, would
have no step. -/
theorem va_arg_const_fp :
    Red SemTestsVarargs.X (SemTestsVarargs.argR SemTestsVarargs.intTy (.blk 0 8 .whole)) (apW OWA 8 0) (.val (.int 5) [])
      ((apW OWA 8 0).setAt 0 8 ((bytesOfInt 4 16).map .int)) := by
  open SemTestsVarargs in
  exact .vaArgReg (w := 1) rfl rfl (get_at8 (bytesOfInt 4 8) 8 (.blk 2 0 .whole) (.blk 1 0 .whole) (apW_blk0 _ _ _) ⟨rfl, rfl⟩ (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)) (by decide) (ptrAdd_of 8 rfl ⟨rfl, rfl⟩ (by decide))
    (load_of [5, 0, 0, 0] 5 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide))
    (.inl ⟨.blk rfl, rfl, (ok_compatible _)⟩) (apW_blk0 _ _ _)
    ⟨rfl, fun j k h1 hj _ hc => not_constAt_v (i := 0) (s := 4) (mb := vaGp) rfl rfl rfl rfl rfl rfl
      (by intro c h; cases h) (by intro e l h; cases h) (by decide +kernel) (by simpa [vaGp] using h1)
      (by simpa [vaGp] using hj) (BitVec.lt_of_getLsbD ‹_›) rfl hc.2⟩ rfl (by va_shape)

/-- **`va_arg(ap, int)` from the overflow area steps**, `ap` at offset 8
of a `struct WB`, though `v.gp_offset` is `const`: it writes
`v.overflow_arg_area` only, bytes 16 to 23 (`Red.vaArgOvf`,
`Block.WritableBytes (off + 8) 8`). A rule that wrote bytes 8 to 15, from
the block's start, would have no step. -/
theorem va_arg_ovf_const_gp :
    Red SemTestsVarargs.X (SemTestsVarargs.argR SemTestsVarargs.intTy (.blk 0 8 .whole)) (apW OWB 48 0) (.val (.int 11) [])
      ((apW OWB 48 0).setAt 0 16 (ptrFrags (.blk 2 8 .whole))) := by
  open SemTestsVarargs in
  exact .vaArgOvf (w := 1) rfl rfl (get_at8 (bytesOfInt 4 48) 48 (.blk 2 0 .whole) (.blk 1 0 .whole) (apW_blk0 _ _ _) ⟨rfl, rfl⟩ (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)) (by decide) (.blk rfl) rfl (fun h => by cases h) rfl
    (load_of [11, 0, 0, 0] 11 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide))
    (.inl ⟨rfl, (ok_compatible _)⟩) (apW_blk0 _ _ _)
    ⟨rfl, fun j k h1 hj _ hc => not_constAt_v (i := 2) (s := 8) (mb := vaOvf) rfl rfl rfl rfl rfl rfl
      (by intro c h; cases h) (by intro e l h; cases h) (by decide +kernel) (by simpa [vaOvf] using h1)
      (by simpa [vaOvf] using hj) (BitVec.lt_of_getLsbD ‹_›) rfl hc.2⟩ rfl (by va_shape) (.inBlock rfl (by decide))

/-- The subobjects of `struct WB`: itself, its members, and `v`'s. -/
theorem sub_wb {n p o t q} (h : Sub .empty OWB n p o t q) :
    (o = 0 ∧ t = OWB.type ∧ q.const = false) ∨ (o = 8 ∧ t = vtagTy ∧ q.const = false) ∨
      ((o = 0 ∨ o = 4 ∨ o = 12) ∧ t = uintTy ∧ q.const = false) ∨ (o = 8 ∧ t = cUintTy ∧ q.const = true) ∨
      ((o = 16 ∨ o = 24) ∧ t = voidPtr ∧ q.const = false) := by
  induction h with
  | trailElem _ hf => simp [FlexPolicy.empty] at hf
  | self => exact .inl ⟨rfl, rfl, rfl⟩
  | member _ hd hm _ ih =>
    have hmm := mem_of_idx hm
    rcases ih with ⟨rfl, ht, hq⟩ | ⟨rfl, ht, hq⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩
    · cases ht; simp [OWB] at hd; subst hd; simp [wbComp] at hmm
      rcases hmm with rfl | rfl | rfl <;> simp [wX, wY, wV, uintTy, vtagTy, OWB, QualType.quals, Quals.union, hq]
    · cases ht; simp [OWB] at hd; subst hd; simp [vaGComp] at hmm
      rcases hmm with rfl | rfl | rfl | rfl <;>
        simp [vaGcGp, vaGcFp, vaOvf, vaReg, uintTy, cUintTy, voidPtr, vtagTy, QualType.quals, Quals.union, hq]
    · cases ht
    · cases ht
    · cases ht
  | elem _ _ _ _ ih | famElem _ _ _ _ ih | famElemIn _ _ _ _ _ _ _ _ ih =>
    rcases ih with ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ <;> cases ht

/-- **Every bit of byte 8 of a `struct WB`, `v.gp_offset`'s first, is
`const`.** -/
theorem wb_const8 {n k : Nat} (hk : k < 8) : C.ConstAt .empty OWB n 8 k := by
  have h1 := Sub.member (fx := .empty) (O := OWB) (n := n) (p := []) (o := 0) (c := 1) (qc := {}) (w := none) (q := {})
    (d := wbComp) (i := 2) (mb := wV) Sub.self rfl rfl rfl
  have h2 := Sub.member (p := [.member 1 2]) (c := 0) (qc := {}) (w := none) (d := vaGComp) (i := 0) (mb := vaGcGp)
    h1 rfl rfl rfl
  have e4 : OWB.size uintTy.ty = some 4 := by decide +kernel
  have e8 : OWB.size voidPtr.ty = some 8 := by decide +kernel
  refine ⟨⟨_, _, _, _, Leaf.scalar h2 (by intro c h; cases h) (by intro e l h; cases h) e4
    (by simp [wV, vaGcGp]) (by simp [wV, vaGcGp]) hk⟩, fun p o t q hl => ?_⟩
  cases hl with
  | scalar hs hc _ hsz h1 h2 =>
    rcases sub_wb hs with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨ho, rfl, -⟩ | ⟨-, -, hq⟩ | ⟨ho, rfl, -⟩
    · exact absurd rfl (hc _)
    · exact absurd rfl (hc _)
    · rw [e4] at hsz; cases hsz; omega
    · exact hq
    · rw [e8] at hsz; cases hsz; omega
  | bitField hs hd hm hbf =>
    have hmm := mem_of_idx hm
    rcases sub_wb hs with ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ <;> cases ht <;>
      simp [OWB] at hd <;> subst hd
    · simp [wbComp] at hmm; rcases hmm with rfl | rfl | rfl <;> cases hbf
    · simp [vaGComp] at hmm; rcases hmm with rfl | rfl | rfl | rfl <;> cases hbf
  | pad hs hd _ hoj hj' _ hno =>
    rcases sub_wb hs with ⟨rfl, ht, -⟩ | ⟨rfl, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ <;> cases ht <;>
      simp [OWB] at hd <;> subst hd
    · exact (hno wV (by simp [wbComp]) ⟨24, by decide +kernel, by simp [wV], by simp [wV]⟩).elim
    · exact (hno vaGcGp (by simp [vaGComp]) ⟨4, e4, by simp [vaGcGp], by simp [vaGcGp]⟩).elim
  | unionRepr hs hd hu =>
    rcases sub_wb hs with ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ <;> cases ht <;>
      simp [OWB] at hd <;> subst hd <;> cases hu
  | tail h => exact absurd h (by decide +kernel)

/-- **`va_arg(ap, int)` from the registers has no step**, `ap` at offset 8
of a `struct WB` whose `v.gp_offset` is `const`, though the cursor is
viable (`gp_offset` 8, a slot holding the `int` 5 there): `Red.vaArgReg`
writes bytes 8 to 11. A rule that checked bytes 0 to 3, from the block's
start, writable here, would step. -/
theorem va_arg_reg_const_gp_no_step (r' : RExpr) (m' : Mem) :
    ¬ Red SemTestsVarargs.X (SemTestsVarargs.argR SemTestsVarargs.intTy (.blk 0 8 .whole)) (apW OWB 8 0) r' m' := by
  have hg8 : ∀ {b off m₁ g ovf reg}, VaListGet (apW OWB 8 0) (.blk 0 8 .whole) b off m₁ g ovf reg →
      b = 0 ∧ off = 8 ∧ m₁ = apW OWB 8 0 ∧ g = 8 ∧ ovf = .blk 2 0 .whole ∧ reg = .blk 1 0 .whole := fun hg =>
    get_inv8 (l := bytesOfInt 4 8) (by decide) (by decide) (by decide) (by decide) hg
  intro h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | vaArgReg hw hc hg hle hpa hl hs hb hwr =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hg8 hg
    cases hw; cases hc
    cases hpa
    rw [SemTestsVarargs.commitAdd_blk] at hl
    cases hl with
    | mk hR hb' hd =>
      cases hR
      rw [SemTestsVarargs.getBytes_at hb'] at hd
      change Mem.Decode _ _ (SemTestsVarargs.bytesAt (apW OWB 8 0) 1 8 4) _ _ at hd
      rw [show SemTestsVarargs.bytesAt (apW OWB 8 0) 1 8 4 = [5, 0, 0, 0].map .int by decide] at hd
      obtain ⟨rfl, -⟩ := SemTestsVarargs.decode_ints hd
      rw [show ∀ o, ((apW OWB 8 0).commit (.blk 1 o .whole) true).blocks 0 = (apW OWB 8 0).blocks 0 from
        fun _ => by simp [Mem.commit], apW_blk0] at hb
      cases hb
      exact Block.not_writableBytes_of_constAt
        (blk := Mem.setBytes (SemTestsVarargs.blkOf (.declared OWB) 32 8 16) 8 (SemTestsVarargs.apBytes 8 0))
        (j := 8) (k := 0) (by decide) (by decide) (by decide) ⟨by decide, wb_const8 (by decide)⟩ hwr
  | vaArgOvf hw hc hg hlt =>
    obtain ⟨-, -, -, rfl, -⟩ := hg8 hg
    cases hw; exact absurd hlt (by decide)
  | vaArgSse hk => cases hk
  | vaArgSseOvf hk => cases hk

/-! ### 8 to 11. Initialisations of `const` objects step -/

theorem alloc_self (m : Mem) (size align : Nat) (ty : DeclTy) (kind : BlockKind)
    (owner : Owner) (rl : Bool) :
    (m.alloc size align ty kind owner rl).1.blocks (m.alloc size align ty kind owner rl).2 =
      some { size, align, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
               born := m.clock, died := none, kind, owner, ty, eff := fun _ => none,
               regLike := rl } := by
  simp [Mem.alloc, Mem.update]

/-- **8. `const int x = 5;` at block scope initialises `x`**: the block
`AllocLocals` gives it (`object true`, `const` by its declared type,
`SemTestsR3.const_local_readonly`) takes the value (`Step.initV`,
`Mem.Initialise`). -/
theorem const_local_inits (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) (m : Mem) (a' : Act)
    (m' : Mem) (bs : List BlockId) (h : AllocLocals L2 SemTestsR3.constAct m ["x"] a' m' bs) :
    ∃ b, bs = [b] ∧ ∃ m'', Step L2 E log (.expr (.val (.int 5) []) (.init b 0 SemTestsR1.constInt) k a' stk m') none
      (.stmt .null k a' stk m'') := by
  cases h with
  | cons hlv hn _ hrest =>
    cases hrest
    have : SemTestsR3.constAct.localVar "x" = some SemTestsR3.constX := rfl
    rw [this] at hlv; cases hlv
    have hn' : objSize L2.target (L2.comps SemTestsR3.constAct.unit) (L2.enums SemTestsR3.constAct.unit) SemTestsR3.constX.type.ty = some 4 := rfl
    rw [hn'] at hn; cases hn
    exact ⟨_, rfl, _, .initV rfl rfl (.mk (.blk (alloc_self ..) rfl rfl (by dsimp only; decide)
      (SemTestsR1.aligned_of _ _ _ 0 4 (alloc_self ..) (by dsimp only; decide) (Nat.dvd_zero 4))) (alloc_self ..) rfl)⟩

/-- A unit with the composites `wcs`, and a `main` with the local
`struct S2 { const int a; int b; } s`. -/
def s2Ty : QualType := .mk (.composite 1) {} none
def sLv : LocalVar := { name := "s", type := s2Ty, align := 4, loc := default }
def sBody : FunctionBody := { params := #[], locals := #[sLv], body := .null }

def unitS : Program where
  target := "x86_64-linux"
  composites := wcs
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[fd "main" .external .external (some sBody)]

def LSw : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitS] }
def actS : Act := Act.start 0 (fd "main" .external .external (some sBody)) sBody

/-- Bytes 0 to 3 of `struct S2`, `a`, are `const`. -/
theorem s2_a_const {n j k : Nat} (hj : j < 4) (hk : k < 8) : C.ConstAt .empty (wobj 1) n j k := by
  refine constAt_members (d := s2Comp) rfl rfl (wobj_scalars 1 _ rfl) rfl (by decide +kernel)
    ⟨0, s2A, rfl, 4, by decide +kernel, Nat.zero_le _, by simpa [s2A] using hj⟩ hk ?_
  intro i mb hmb hb
  have hm := mem_of_idx hmb
  simp [s2Comp] at hm
  rcases hm with rfl | rfl
  · rfl
  · obtain ⟨s, -, h1, -⟩ := hb
    simp [s2B] at h1; omega

/-- **9. `struct { const int a; int b; } s = {1, 2};` initialises `s.a`**,
in the block `AllocLocals` gives `s` (`Step.initV`, `Mem.Initialise`), a
byte of which no store may write. -/
theorem const_member_inits (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) (m : Mem) (a' : Act)
    (m' : Mem) (bs : List BlockId) (h : AllocLocals LSw actS m ["s"] a' m' bs) :
    ∃ b, bs = [b] ∧ (∃ m'', Step LSw E log (.expr (.val (.int 1) []) (.init b 0 cIntTy) k a' stk m') none
      (.stmt .null k a' stk m'')) ∧
      ∀ c al v b' off m₃, 0 < c.size → ¬ m'.Store c al (.blk b 0 .whole) v b' off m₃ := by
  cases h with
  | cons hlv hn _ hrest =>
    cases hrest
    have : actS.localVar "s" = some sLv := rfl
    rw [this] at hlv; cases hlv
    have hn' : objSize LSw.target (LSw.comps actS.unit) (LSw.enums actS.unit) sLv.type.ty = some 8 := by decide +kernel
    rw [hn'] at hn; cases hn
    refine ⟨_, rfl, ⟨_, .initV rfl rfl (.mk (.blk (alloc_self ..) rfl rfl (by dsimp only; decide)
      (SemTestsR1.aligned_of _ _ _ 0 4 (alloc_self ..) (by dsimp only; decide) (Nat.dvd_zero 4))) (alloc_self ..) rfl)⟩, ?_⟩
    rintro c al v b' off m₃ hc ⟨hr, hb, hw, -⟩
    cases hr with
    | blk hb₁ _ _ hle =>
      rw [alloc_self] at hb₁; cases hb₁
      rw [alloc_self] at hb; cases hb
      exact absurd hw (Block.not_writableBytes_of_constAt (j := 0) (k := 0) (Nat.zero_le _) (by omega) (by decide)
        ⟨by dsimp only; decide, s2_a_const (by decide) (by decide)⟩)
end VerifiedCC.C.SemTestsWritable
