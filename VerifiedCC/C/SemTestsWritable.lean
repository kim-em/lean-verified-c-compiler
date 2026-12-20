/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsTyped
import VerifiedCC.C.SemTestsR3
import VerifiedCC.C.WritableFacts
import VerifiedCC.C.SemTestsVarargs
import VerifiedCC.C.SemTestsCompLit

/-!
# Regression tests of the C semantics: writability by declared type

Each test below can fail: the write rules ask `Block.WritableAt` (`Mem.Store`,
`Mem.StoreAgg`, `Block.BFWritable`, `Red.vaArgReg`) of exactly the bits they
write, while `Mem.Initialise`, `Mem.InitAgg` and `BFInit` ask nothing of
`const`.

* `store_s1_a`, `no_store_s1_b`: in `struct { int a; const int b; }`, a
  store to `a` steps; one to any byte of `b` has no `Mem.Store`.
* `no_store_const_obj`: no store to any byte of a `const int` object of
  kind `object true`.
* `bf_writable_b`, `not_bf_writable_a`: a `const` bit-field sharing a byte
  with a non-`const` one.
* `zeroDst_const_obj`, `zeroDst_const_member`: `Mem.ZeroDst` excludes an
  object `const` at every bit, and admits one with a `const` member, also
  at that member's offset.
* `va_arg_const_fp`: `va_arg` writes 4 bytes of the `va_list`, and a
  `const` byte past them does not stop it.
* `shKind_const_obj`: a contract sees a `const` object of kind `object true`
  read-only.
* `objEnv_all_const`, `objEnv_one_writable`: the kind of an environment
  object.
* `const_local_inits`, `const_member_inits`, `const_param_binds`,
  `const_lit_inits`: initialisations of `const` objects step.
-/

namespace VerifiedCC.C.SemTestsWritable

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTests (T intTy blk0 mem1 fixTy fxCInt gv fd ex L2)
open VerifiedCC.C.SemTestsTyped (cIntTy uintTy cUintTy bfL)

/-! ### Structures of scalar members -/

/-- The members of `d` that are no bit-fields are scalars. -/
def ScalarMembers (d : Composite) : Prop :=
  ∀ (i : Nat) (mb : Member), d.members[i]? = some mb → mb.bitField = none →
    (∀ c', mb.type.ty ≠ .composite c') ∧ ∀ e l, mb.type.ty ≠ .array e l

section
variable {O : ObjType} {c : Nat} {qO : Quals} {w : Option String} {d : Composite}

/-- The subobjects of a structure whose members that are no bit-fields are
scalars: itself, and those members. -/
theorem sub_struct1 (hO : O.type = .mk (.composite c) qO w) (hd : O.comps[c]? = some d)
    (hm : ScalarMembers d)
    {n p o t q} (h : Sub O n p o t q) :
    (p = [] ∧ o = 0 ∧ t = O.type ∧ q = O.type.quals) ∨
      ∃ i mb, d.members[i]? = some mb ∧ mb.bitField = none ∧ p = [.member c i] ∧ o = mb.offset ∧
        t = mb.type ∧ q = mb.type.quals.union qO := by
  induction h with
  | self => exact .inl ⟨rfl, rfl, rfl, rfl⟩
  | member _ hd' hmb hbf ih =>
    rcases ih with ⟨rfl, rfl, ht, hq⟩ | ⟨i, mb, hmb', hbf', -, -, ht, -⟩
    · rw [hO] at ht hq; cases ht; rw [hd] at hd'; cases hd'
      exact .inr ⟨_, _, hmb, hbf, rfl, by simp, rfl, by rw [hq]; rfl⟩
    · exact absurd (congrArg QualType.ty ht).symm ((hm _ _ hmb' hbf').1 _)
  | elem _ _ _ ih | famElem _ _ _ _ ih | famElemIn _ _ _ _ _ _ _ _ ih =>
    rcases ih with ⟨-, -, ht, -⟩ | ⟨i, mb, hmb', hbf', -, -, ht, -⟩
    · rw [hO] at ht; cases ht
    · exact absurd (congrArg QualType.ty ht).symm ((hm _ _ hmb' hbf').2 _ _)

/-- A member holding bit `k` of byte `j` of the structure is a leaf
there. -/
theorem leaf_of_member (hO : O.type = .mk (.composite c) qO w) (hd : O.comps[c]? = some d)
    (hm : ScalarMembers d)
    {n i j k : Nat} {mb : Member} (hmb : d.members[i]? = some mb) (hb : memberHasBit O mb j k) (hk : k < 8) :
    ∃ p o, Leaf O n j k p o mb.type (mb.type.quals.union qO) := by
  have h0 : Sub O n [] 0 (.mk (.composite c) qO w) qO := by
    have := @Sub.self O n; rw [hO] at this; exact this
  unfold memberHasBit at hb
  cases hbf : mb.bitField with
  | none =>
    rw [hbf] at hb
    obtain ⟨s, hs, h1, h2⟩ := hb
    exact ⟨_, _, Leaf.scalar (Sub.member h0 hd hmb hbf) (hm _ _ hmb hbf).1 (hm _ _ hmb hbf).2 hs
      (by simpa using h1) (by simpa using h2) hk⟩
  | some bf =>
    exact ⟨_, _, Leaf.bitField h0 hd hmb hbf hk (Nat.zero_le _) (by unfold memberHasBit; rw [hbf]; simpa [hbf] using hb)⟩

/-- **A bit of a non-`const` member is not `const`.** -/
theorem not_constAt_member (hO : O.type = .mk (.composite c) qO w) (hd : O.comps[c]? = some d)
    (hm : ScalarMembers d)
    {n i j k : Nat} {mb : Member} (hmb : d.members[i]? = some mb) (hb : memberHasBit O mb j k) (hk : k < 8)
    (hq : (mb.type.quals.union qO).const = false) : ¬ C.ConstAt O n j k := by
  rintro ⟨-, hall⟩
  obtain ⟨p, o, hl⟩ := leaf_of_member hO hd hm hmb hb hk (n := n)
  rw [hall _ _ _ _ hl] at hq; cases hq

/-- **A bit that only `const` members hold is `const`**, in a structure
(not a union) of a positive size. -/
theorem constAt_members (hO : O.type = .mk (.composite c) qO w) (hd : O.comps[c]? = some d)
    (hm : ScalarMembers d)
    (hu : d.isUnion = false) (hz : O.size O.type.ty ≠ some 0)
    {n j k : Nat} (hex : ∃ (i : Nat) (mb : Member), d.members[i]? = some mb ∧ memberHasBit O mb j k) (hk : k < 8)
    (hcov : ∀ (i : Nat) (mb : Member), d.members[i]? = some mb → memberHasBit O mb j k → (mb.type.quals.union qO).const = true) :
    C.ConstAt O n j k := by
  obtain ⟨i₀, mb₀, hmb₀, hb₀⟩ := hex
  obtain ⟨p, o, hl⟩ := leaf_of_member hO hd hm hmb₀ hb₀ hk (n := n)
  refine ⟨⟨_, _, _, _, hl⟩, fun p o t q hl => ?_⟩
  cases hl with
  | scalar hs hc _ hsz h1 h2 =>
    rcases sub_struct1 hO hd hm hs with ⟨-, -, ht, -⟩ | ⟨i, mb, hmb, hbf, -, rfl, rfl, rfl⟩
    · rw [ht, hO] at hc; exact absurd rfl (hc _)
    · exact hcov _ _ hmb (by unfold memberHasBit; rw [hbf]; exact ⟨_, hsz, h1, h2⟩)
  | bitField hs hd' hmb hbf _ _ hb =>
    rcases sub_struct1 hO hd hm hs with ⟨-, rfl, ht, hq⟩ | ⟨i, mb, hmb', hbf', -, -, ht, -⟩
    · rw [hO] at ht hq; cases ht; rw [hd] at hd'; cases hd'; rw [hq]
      exact hcov _ _ hmb (by simpa using hb)
    · exact absurd (congrArg QualType.ty ht).symm ((hm _ _ hmb' hbf').1 _)
  | pad hs hd' _ _ _ _ hno =>
    rcases sub_struct1 hO hd hm hs with ⟨-, rfl, ht, -⟩ | ⟨i, mb, hmb', hbf', -, -, ht, -⟩
    · rw [hO] at ht; cases ht; rw [hd] at hd'; cases hd'
      exact absurd (by simpa using hb₀) (hno _ (Array.mem_of_getElem? hmb₀))
    · exact absurd (congrArg QualType.ty ht).symm ((hm _ _ hmb' hbf').1 _)
  | unionRepr hs hd' hu' =>
    rcases sub_struct1 hO hd hm hs with ⟨-, -, ht, -⟩ | ⟨i, mb, hmb', hbf', -, -, ht, -⟩
    · rw [hO] at ht; cases ht; rw [hd] at hd'; cases hd'; rw [hu] at hu'; cases hu'
    · exact absurd (congrArg QualType.ty ht).symm ((hm _ _ hmb' hbf').1 _)
  | tail h => exact absurd h hz
end

/-- The members of a concrete composite, from an index. -/
theorem mem_of_idx {d : Composite} {i : Nat} {mb : Member} (h : d.members[i]? = some mb) : mb ∈ d.members.toList :=
  Array.mem_toList_iff.2 (Array.mem_of_getElem? h)

/-! ### The composites -/

def int' (k : IntKind) (q : Quals := {}) : QualType := .mk (.int k) q none

/-- `struct S1 { int a; const int b; }`. -/
def s1A : Member := { name := some "a", type := intTy, offset := 0, align := 4 }
def s1B : Member := { name := some "b", type := cIntTy, offset := 4, align := 4 }
def s1Comp : Composite :=
  { tag := some "S1", isUnion := false, complete := true, hasFlexibleArray := false, packed := false,
    size := 8, align := 4, members := #[s1A, s1B] }

/-- `struct S2 { const int a; int b; }`. -/
def s2A : Member := { name := some "a", type := cIntTy, offset := 0, align := 4 }
def s2B : Member := { name := some "b", type := intTy, offset := 4, align := 4 }
def s2Comp : Composite :=
  { tag := some "S2", isUnion := false, complete := true, hasFlexibleArray := false, packed := false,
    size := 8, align := 4, members := #[s2A, s2B] }

/-- `struct B { const unsigned a : 3; unsigned b : 4; }`: both in byte 0. -/
def bfA : Member := { name := some "a", type := cUintTy, offset := 0, bitField := some (bfL 0 0 3), align := 4 }
def bfB : Member := { name := some "b", type := uintTy, offset := 0, bitField := some (bfL 0 3 4), align := 4 }
def bComp : Composite :=
  { tag := some "B", isUnion := false, complete := true, hasFlexibleArray := false, packed := false,
    size := 4, align := 4, members := #[bfA, bfB] }

/-- A `va_list` structure whose `fp_offset` is `const`. -/
def voidPtr : QualType := .mk (.pointer (.mk .void {} none)) {} none
def vaGp : Member := { name := some "gp_offset", type := uintTy, offset := 0, align := 4 }
def vaFp : Member := { name := some "fp_offset", type := cUintTy, offset := 4, align := 4 }
def vaOvf : Member := { name := some "overflow_arg_area", type := voidPtr, offset := 8, align := 8 }
def vaReg : Member := { name := some "reg_save_area", type := voidPtr, offset := 16, align := 8 }
def vaCComp : Composite :=
  { tag := some "__va_list_tag", isUnion := false, complete := true, hasFlexibleArray := false, packed := false,
    size := 24, align := 8, members := #[vaGp, vaFp, vaOvf, vaReg] }

def wcs : Array Composite := #[s1Comp, s2Comp, bComp, vaCComp]

def wobj (c : Nat) : ObjType :=
  { target := T, unit := 0, comps := wcs, enums := #[], type := .mk (.composite c) {} none }

theorem wobj_scalars (c : Nat) (d : Composite) (hd : (wobj c).comps[c]? = some d) : ScalarMembers d := by
  intro i mb hmb _
  have hm := mem_of_idx hmb
  obtain ⟨hc, rfl⟩ := Array.getElem?_eq_some_iff.1 hd
  match c, hc with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp [wobj, wcs, s1Comp, s2Comp, bComp, vaCComp] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> refine ⟨fun _ h => ?_, fun _ _ h => ?_⟩ <;>
      simp [s1A, s1B, s2A, s2B, bfA, bfB, vaGp, vaFp, vaOvf, vaReg, intTy, cIntTy, uintTy, cUintTy, voidPtr] at h <;> cases h

/-- A block of `size` bytes of declared type `O`, of kind `object true`. -/
def wblk (O : ObjType) (size : Nat) (align : Nat := 4) : Block :=
  { size, align, contents := fun _ => .int 0, alive := true, addr := none, exposed := false, born := 0,
    died := none, volatile := [], kind := .object true, owner := .unit, ty := .declared O }

theorem wblk_constAt {O : ObjType} {size align j k : Nat} :
    (wblk O size align).ConstAt j k ↔ j < size ∧ C.ConstAt O size j k := Iff.rfl

/-! ### 1. A structure with a `const` member -/

/-- Bytes 4 to 7 of `struct S1`, `b`, are `const`. -/
theorem s1_b_const {n j k : Nat} (hj1 : 4 ≤ j) (hj2 : j < 8) (hk : k < 8) : C.ConstAt (wobj 0) n j k := by
  refine constAt_members (d := s1Comp) rfl rfl (wobj_scalars 0 _ rfl) rfl (by decide +kernel)
    ⟨1, s1B, rfl, 4, by decide +kernel, hj1, by simpa [s1B] using hj2⟩ hk ?_
  intro i mb hmb hb
  have hm := mem_of_idx hmb
  simp [s1Comp] at hm
  rcases hm with rfl | rfl
  · obtain ⟨s, hs, -, h2⟩ := hb
    have : s = 4 := by
      have e : (wobj 0).size s1A.type.ty = some 4 := by decide +kernel
      rw [e] at hs; cases hs; rfl
    subst this; simp [s1A] at h2; omega
  · rfl

/-- Bytes 0 to 3 of `struct S1`, `a`, are not. -/
theorem s1_a_not_const {n j k : Nat} (hj : j < 4) (hk : k < 8) : ¬ C.ConstAt (wobj 0) n j k :=
  not_constAt_member (d := s1Comp) (i := 0) (mb := s1A) rfl rfl (wobj_scalars 0 _ rfl) rfl
    ⟨4, by decide +kernel, Nat.zero_le _, by simpa [s1A] using hj⟩ hk rfl

def s1Blk : Block := wblk (wobj 0) 8

theorem s1_al (off : Nat) (h : 4 ∣ off) : Mem.Aligned (mem1 s1Blk) (.blk 0 off) 4 :=
  SemTestsR1.aligned_of _ _ _ off 4 rfl (Nat.dvd_refl 4) h

/-- **A store to the non-`const` member steps.** -/
theorem store_s1_a (v : Int) : ∃ m', (mem1 s1Blk).Store (.int 4 true) 4 (.blk 0 0) (.int v) 0 0 m' :=
  ⟨_, .mk (.blk rfl rfl rfl (by decide) (s1_al 0 (Nat.dvd_zero 4))) rfl
    ⟨rfl, fun j k _ hj _ ⟨_, hc⟩ => s1_a_not_const (by have : (Chunk.int 4 true).size = 4 := rfl; omega) (Nat.lt_of_lt_of_le
      (BitVec.lt_of_getLsbD ‹_›) (Nat.le_refl 8)) hc⟩ rfl⟩

/-- **No store to any byte of the `const` member**, of any size, through
any pointer that designates one, so it is undefined (C17 6.7.3p6). -/
theorem no_store_s1_b (c : Chunk) (al : Nat) (v : Val) (j b off : Nat) (m' : Mem) (hj1 : 4 ≤ j) (hj2 : j < 8)
    (hc : 0 < c.size) : ¬ (mem1 s1Blk).Store c al (.blk 0 j) v b off m' := by
  rintro ⟨hr, hb, hw, -⟩
  cases hr with
  | blk hb' _ _ hle =>
    rw [hb'] at hb; cases hb
    simp only [mem1, ↓reduceIte, Option.some.injEq] at hb'; subst hb'
    exact Block.not_writableBytes_of_constAt (blk := s1Blk) (j := j) (k := 0) (Nat.le_refl _) (by omega) (by decide)
      ⟨by simp [s1Blk, wblk]; omega, s1_b_const hj1 hj2 (by decide)⟩ hw

/-! ### 2. An object `const` at every bit, of kind `object true` -/

def cBlk : Block := blk0 fxCInt 4 4 (.object true) .unit none false

theorem cBlk_constAt {j k : Nat} (hj : j < 4) (hk : k < 8) : cBlk.ConstAt j k :=
  Block.constAt_scalar rfl (by intro c h; cases h) (by intro e l h; cases h) (s := 4) rfl rfl hj hj hk

/-- **No store to any byte of it**, of any positive size. -/
theorem no_store_const_obj (c : Chunk) (al : Nat) (v : Val) (j b off : Nat) (m' : Mem) (hc : 0 < c.size) :
    ¬ (mem1 cBlk).Store c al (.blk 0 j) v b off m' := by
  rintro ⟨hr, hb, hw, -⟩
  cases hr with
  | blk hb' _ _ hle =>
    rw [hb'] at hb; cases hb
    simp only [mem1, ↓reduceIte, Option.some.injEq] at hb'; subst hb'
    have hle' : j + c.size ≤ 4 := hle
    exact Block.not_writableBytes_of_constAt (j := j) (k := 0) (Nat.le_refl _) (by omega) (by decide)
      (cBlk_constAt (by omega) (by decide)) hw

/-! ### 3. A `const` bit-field sharing a byte with a non-`const` one -/

def bBlk : Block := wblk (wobj 2) 4

theorem bf_mask_bit {bf : BitFieldLayout} {j k : Nat}
    (h : (BitVec.ofNat 8 (bfByteMask bf j)).getLsbD k = true) : k < 8 :=
  BitVec.lt_of_getLsbD h

/-- **The store to `b` may be written**: its bits, 3 to 6 of byte 0, are
not `const`, though bits 0 to 2 of the byte, `a`'s, are. -/
theorem bf_writable_b : bBlk.BFWritable (bfL 0 3 4) 0 := by
  refine ⟨rfl, fun j k h1 h2 hm ⟨_, hc⟩ => ?_⟩
  have hk := bf_mask_bit hm
  have hj : j = 0 := by simp [bfCoverOff, bfCoverLen, bfL] at h1 h2; omega
  subst hj
  have hk' : 3 ≤ k ∧ k < 7 := by
    have : ∀ k < 8, (BitVec.ofNat 8 (bfByteMask (bfL 0 3 4) (0 - (0 + bfCoverOff (bfL 0 3 4))))).getLsbD k = true →
      3 ≤ k ∧ k < 7 := by decide
    exact this k hk hm
  exact not_constAt_member (d := bComp) (i := 1) (mb := bfB) rfl rfl (wobj_scalars 2 _ rfl) rfl
    ⟨rfl, by simp [bfL]; omega, by simp [bfL]; omega⟩ hk rfl hc

/-- **The store to `a` may not**: bit 0 of byte 0 is `const`. -/
theorem not_bf_writable_a : ¬ bBlk.BFWritable (bfL 0 0 3) 0 := by
  rintro ⟨-, h⟩
  refine h 0 0 (by decide) (by decide) (by decide) ⟨by decide, ?_⟩
  refine constAt_members (d := bComp) rfl rfl (wobj_scalars 2 _ rfl) rfl (by decide +kernel)
    ⟨0, bfA, rfl, rfl, by decide, by decide⟩ (by decide) ?_
  intro i mb hmb hb
  have hm := mem_of_idx hmb
  simp [bComp] at hm
  rcases hm with rfl | rfl
  · rfl
  · simp [memberHasBit, bfB, bfL] at hb

/-! ### 4. A copy of no bytes into a `const` object -/

/-- **An object `const` at every bit is no destination**, through any
pointer. -/
theorem zeroDst_const_obj (p : Ptr) : ¬ Mem.ZeroDst (mem1 cBlk) p 0 := by
  rintro ⟨-, blk, hb, -, hn⟩
  simp only [mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
  exact hn ⟨by decide, fun j hj k hk => cBlk_constAt hj hk⟩

/-- **One with a non-`const` member is**, also through a pointer at its
`const` member, `b` at offset 4. -/
theorem zeroDst_const_member : Mem.ZeroDst (mem1 s1Blk) (.blk 0 4) 0 :=
  ⟨.blk rfl rfl rfl (by decide), s1Blk, rfl, rfl, fun ⟨_, h⟩ =>
    s1_a_not_const (j := 0) (k := 0) (by decide) (by decide) (h 0 (by decide) 0 (by decide)).2⟩

/-! ### 6. What a contract sees -/

/-- **A `const` object of kind `object true` is read-only to a contract**,
and an object with a `const` member only is writable. -/
theorem shKind_const_obj : cBlk.shKind = .object false .unit ∧ s1Blk.shKind = .object true .unit := by
  decide

/-! ### 7. The kind of an environment object -/

def gC : GlobalVar := { gv "e" .external .declaration with type := cIntTy }
def gN : GlobalVar := { gv "e" .external .declaration with type := intTy }

/-- The kind of an environment object (`InitBlock.objEnv`). -/
theorem objEnv_kind {L : Linked} {s : Sym} {blk : Block} (hdef : L.objDefs s = []) (hfd : L.funDecls s = [])
    (hf : L.funDefs s = []) (h : InitBlock L s blk) :
    blk.kind = .object ((L.objDecls s).any fun d => !constObj d.2.type) := by
  cases h with
  | fnUnit hd => rw [hf] at hd; cases hd
  | fnEnv hd => exact absurd hfd hd
  | objUnit hd => rw [hdef] at hd; cases hd
  | objEnv _ _ _ _ _ _ hk => exact hk

/-- **Every declaration `const`: read-only storage.** -/
theorem objEnv_all_const {L : Linked} {s : Sym} {blk : Block} (hd : L.objDecls s = [(0, gC), (1, gC)])
    (hdef : L.objDefs s = []) (hfd : L.funDecls s = []) (hf : L.funDefs s = []) (h : InitBlock L s blk) :
    blk.kind = .object false := by
  rw [objEnv_kind hdef hfd hf h, hd]; rfl

/-- **One declaration not `const`: writable storage.** -/
theorem objEnv_one_writable {L : Linked} {s : Sym} {blk : Block} (hd : L.objDecls s = [(0, gC), (1, gN)])
    (hdef : L.objDefs s = []) (hfd : L.funDecls s = []) (hf : L.funDefs s = []) (h : InitBlock L s blk) :
    blk.kind = .object true := by
  rw [objEnv_kind hdef hfd hf h, hd]; rfl

/-! ### 5. `va_arg` writes 4 bytes of the `va_list` -/

/-- Bytes 0 to 3 (`gp_offset`) of the `va_list` structure with a `const`
`fp_offset` may be written. -/
theorem va_gp_writable {blk : Block} (hw : blk.isWritable = true) (hty : blk.ty = .declared (wobj 3)) :
    blk.WritableBytes 0 4 := by
  refine ⟨hw, fun j k _ hj hm hc => ?_⟩
  unfold Block.ConstAt at hc; rw [hty] at hc
  exact not_constAt_member (d := vaCComp) (i := 0) (mb := vaGp) rfl rfl (wobj_scalars 3 _ rfl) rfl
    ⟨4, by decide +kernel, Nat.zero_le _, by simpa [vaGp] using hj⟩ (BitVec.lt_of_getLsbD hm) rfl hc.2

/-- **Byte 4, `fp_offset`'s, is `const`**: a write of the whole `va_list`
(`vaListSize`, 24 bytes), or of 8 bytes from its start, is refused, so
`va_arg_const_fp` fails if `Red.vaArgReg` asks more than 4 bytes. -/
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

def apAtC : Mem := SemTestsVarargs.apAt 8 0 (baseC.vaInstall 1 2 SemTestsVarargs.lay)

/-- **`va_arg(ap, int)` steps**, though byte 4 of `ap` is `const`: it
writes `gp_offset` only (`Red.vaArgReg`, `Block.WritableBytes off 4`). -/
theorem va_arg_const_fp :
    Red SemTestsVarargs.X (SemTestsVarargs.argR SemTestsVarargs.intTy SemTestsVarargs.ap) apAtC (.val (.int 5) [])
      (SemTestsVarargs.afterReg apAtC 16) := by
  open SemTestsVarargs in
  exact .vaArgReg (w := 1) rfl rfl (get_ap 8 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (ptrAdd_of 8 rfl ⟨rfl, rfl⟩ (by decide))
    (load_of [5, 0, 0, 0] 5 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)) (.inl ⟨.blk rfl, rfl, (ok_compatible _)⟩)
    rfl (va_gp_writable rfl rfl) rfl (by va_shape)

/-! ### 8 to 11. Initialisations of `const` objects step -/

theorem alloc_self (m : Mem) (size align : Nat) (ty : DeclTy) (vol : List (Nat × Nat)) (kind : BlockKind)
    (owner : Owner) (rl : Bool) :
    (m.alloc size align ty vol kind owner rl).1.blocks (m.alloc size align ty vol kind owner rl).2 =
      some { size, align, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
               born := m.clock, died := none, kind, owner, ty, eff := fun _ => none, volatile := vol,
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
    have hn' : objSize L2.target (L2.comps SemTestsR3.constAct.unit) SemTestsR3.constX.type.ty = some 4 := rfl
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
theorem s2_a_const {n j k : Nat} (hj : j < 4) (hk : k < 8) : C.ConstAt (wobj 1) n j k := by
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
      ∀ c al v b' off m₃, 0 < c.size → ¬ m'.Store c al (.blk b 0) v b' off m₃ := by
  cases h with
  | cons hlv hn _ hrest =>
    cases hrest
    have : actS.localVar "s" = some sLv := rfl
    rw [this] at hlv; cases hlv
    have hn' : objSize LSw.target (LSw.comps actS.unit) sLv.type.ty = some 8 := by decide +kernel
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

/-- `int g(const int p)`, called from `main`. -/
def gcParam : Param := ⟨{ name := "p", type := cIntTy, align := 4, loc := default }, intTy, false, none⟩
def gcTy : FunType := .mk intTy [intTy] false true
def gcBody : FunctionBody := { params := #[gcParam], locals := #[], body := .ret none }
def gcMain : FunctionBody := { params := #[], locals := #[], body := .ret none }

def unitGc : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[{ fd "g" .external .external (some gcBody) with type := gcTy },
    fd "main" .external .external (some gcMain)]

def LGc : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitGc] }
def actGc : Act := Act.start 0 (fd "main" .external .external (some gcMain)) gcMain
def gcFn : Block := blk0 .untyped 1 1 (.function (some 0) "g") .unit none false
def mGc : Mem := { blocks := fun b => if b = 2 then some gcFn else none, next := 5, clock := 1, retMasks := [],
                   vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem mGc_small : SemTestsR1.Small mGc := by
  refine ⟨fun b blk hb => ?_, rfl⟩
  simp only [mGc] at hb
  split at hb
  · cases hb; subst_vars; exact ⟨by decide, by decide, by decide, rfl⟩
  · cases hb

def callGc : ExprNode := .call (ex (.var (.global "g"))) #[ex (.intConst 1)] gcTy false

/-- The memory once `p` is bound. -/
def mGc1 : Mem :=
  (mGc.alloc 4 4 (LGc.declTy 0 cIntTy) [] (.object true) .unit false).1.update 5
    (Mem.setBytes (SemTestsR1.parBlk 1 (LGc.declTy 0 cIntTy)) 0 ((bytesOfInt 4 1).map .int))

/-- **10. Calling `int g(const int p)` binds `p`** (`CallStep.internal`,
`BindParams.cons`, `Mem.Initialise`), and no store may write it after. -/
theorem const_param_binds (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ∃ a', Step LGc E log (.expr (.op callGc intTy [.val (.ptr (.blk 2 0)) [], .val (.int 1) []]) c k actGc stk mGc)
      none (.stmt gcBody.body (.endBlock [5] .stop) a' (.internal (.hole []) c k actGc :: stk) mGc1) ∧
      a'.locals "p" = some 5 ∧
      ∀ ch al v b off m₃, 0 < ch.size → ¬ mGc1.Store ch al (.blk 5 0) v b off m₃ := by
  have h₁ := SemTestsR1.small_alloc mGc 4 4 (LGc.declTy 0 cIntTy) mGc_small (by decide) (by decide) (by decide)
  have hs₁ : Mem.Initialise (mGc.alloc 4 4 (LGc.declTy 0 cIntTy) [] (.object true) .unit false).1 (.int 4 true) 4
      (.blk 5 0) (.int 1) 5 0 mGc1 :=
    .mk (.blk rfl rfl rfl (by decide) (SemTestsR1.aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl rfl
  refine ⟨_, .call (by first | exact SemTestsR1.noExprConflict_vals _ _ _ (by simp) | trivial)
    (.internal (p := .blk 2 0) (b := 2) (u := 0) (sym := "g") .here rfl
      (SemTestsR1.noConflict_empty [[], []] (by simp)) rfl rfl
      rfl rfl rfl rfl (Linked.compatTy_none (by decide))
      (.cons (.inl (Linked.compatTy_none rfl)) .nil) (by simp [Passable, Val.Indet]) rfl
      (.cons (v := .int 1) rfl rfl ⟨_, SemTestsR1.small_consistent _ h₁⟩ hs₁ .nil)) rfl, rfl, ?_⟩
  rintro ch al v b off m₃ hc ⟨hr, hb, hw, -⟩
  cases hr with
  | blk hb₁ _ _ hle =>
    rw [hb₁] at hb; cases hb
    simp only [mGc1, Mem.update, ↓reduceIte, Option.some.injEq] at hb₁; subst hb₁
    exact Block.not_writableBytes_of_constAt (j := 0) (k := 0) (Nat.zero_le _) (by omega) (by decide)
      (Block.constAt_scalar rfl (by intro c h; cases h) (by intro e l h; cases h) (s := 4) rfl rfl (by decide)
        (by decide) (by decide)) hw

/-- The memory once `(const int){7}` is initialised: its block of kind
`object true`, as `AllocLocals` gives it. -/
def litInit : Mem :=
  ((SemTestsCompLit.litMem SemTestsCompLit.constIntTy 4).commit (.blk 0 0) true).update 0
    (Mem.setBytes (SemTestsCompLit.litBlk SemTestsCompLit.constIntTy 4 (fun _ => .undef)) 0 ((bytesOfInt 4 7).map .int))

/-- **11. `(const int){7}` initialises its object** (`Step.exprStep` of
`Red.litStore`, `Mem.Initialise`), and no store may write it after. -/
theorem const_lit_inits (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    Step SemTestsCompLit.LS E log
        (.expr (.op (SemTestsCompLit.litN #[SemTestsCompLit.st7]) SemTestsCompLit.constIntTy
          [.val .void [], .val (.int 7) []]) c k (SemTestsCompLit.actOf SemTestsCompLit.constIntTy) stk
          (SemTestsCompLit.litMem SemTestsCompLit.constIntTy 4)) none
        (.expr (.op (SemTestsCompLit.litN ⟨[]⟩) SemTestsCompLit.constIntTy
          [.val .void [⟨true, 0, 0, 4, true, false, false, .plain⟩]]) c k
          (SemTestsCompLit.actOf SemTestsCompLit.constIntTy) stk litInit) ∧
      ∀ ch al v b off m₃, 0 < ch.size → ¬ litInit.Store ch al (.blk 0 0) v b off m₃ := by
  refine ⟨.exprStep (SemTestsR1.noExprConflict_vals _ _ _ (by simp))
    (by simp only [PlugRed, RExpr.isBuiltin]; exact .here)
    (.litStore (c := .int 4 true) (al := 4) rfl rfl rfl rfl rfl rfl
      (.mk (.blk rfl rfl rfl (by decide) (SemTestsCompLit.al4 _ _ true)) rfl rfl) SemTestsCompLit.slots_nil), ?_⟩
  rintro ch al v b off m₃ hc ⟨hr, hb, hw, -⟩
  cases hr with
  | blk hb₁ _ _ hle =>
    rw [hb₁] at hb; cases hb
    simp [litInit, Mem.update, Mem.commit, SemTestsCompLit.litMem, SemTestsCompLit.memOf] at hb₁
    subst hb₁
    exact Block.not_writableBytes_of_constAt (j := 0) (k := 0) (Nat.zero_le _) (by omega) (by decide)
      (Block.constAt_scalar rfl (by intro c h; cases h) (by intro e l h; cases h) (s := 4) rfl rfl (by decide)
        (by decide) (by decide)) hw

end VerifiedCC.C.SemTestsWritable
