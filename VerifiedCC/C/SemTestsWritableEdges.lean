/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsWritable

/-!
# Regression tests of the C semantics: the edges of writability by declared type

Tests of the boundaries of the bytes a write may modify (C17 6.7.3p6),
beside those of `SemTestsWritable.lean`, each able to fail:

* `no_store_s1_across`, `no_store_s1_8`, `no_store_s1_off1`: a store that
  starts in the non-`const` member of `struct S1 { int a; const int b; }`
  and reaches the first byte of `b` is refused (`Mem.Store`);
  `store_s1_8_cf`: the 8-byte store of `no_store_s1_8`, with the same
  alignment, steps on a copy of the block with no `const` part, and
  `store_s1_a'`: one of `a`'s bytes alone steps.
* `storeAgg_mut`, `no_storeAgg_const`: in `struct O { struct I m; const
  struct I c; }`, a whole-structure store into `m` steps and one into `c`
  has no `Mem.StoreAgg`.
* `bf_writable_e_b`, `not_bf_writable_e_a`: a bit-field whose storage unit
  is at offset 4 and whose bits cross from byte 4 into byte 5, beside a
  `const` bit-field in byte 4 (`Block.BFWritable`).
* `store_ptr_to_const`, `no_store_const_ptr`, `ptr_qual_views`: a store
  to a `const int *` steps and one to an `int *const` has none, and the
  contracts' views show the first writable and the second read-only.
-/

namespace VerifiedCC.C.SemTestsWritable

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTests (T intTy mem1)
open VerifiedCC.C.SemTestsTyped (cIntTy uintTy cUintTy bfL)

/-! ### A store across the boundary of a `const` member -/

/-- **A store of the bytes `[j, j + n)` that starts in `a` and covers
byte 4, `b`'s first, has no step**, whatever its chunk. -/
theorem no_store_s1_across (c : Chunk) (al : Nat) (v : Val) (j b off : Nat) (m' : Mem) (hj : j ≤ 4)
    (hc : 4 < j + c.size) : ¬ (mem1 s1Blk).Store c al (.blk 0 j .whole) v b off m' := by
  rintro ⟨hr, hb, hw, -⟩
  cases hr with
  | blk hb' _ _ hle =>
    rw [hb'] at hb; cases hb
    simp only [mem1, ↓reduceIte, Option.some.injEq] at hb'; subst hb'
    exact Block.not_writableBytes_of_constAt (blk := s1Blk) (j := 4) (k := 0) hj hc (by decide)
      ⟨by decide, s1_b_const (by decide) (by decide) (by decide)⟩ hw

/-- An 8-byte store at offset 0, over both members, with the block's
alignment 4 (so it resolves: `store_s1_8_cf`). -/
theorem no_store_s1_8 (v : Val) (b off : Nat) (m' : Mem) :
    ¬ (mem1 s1Blk).Store (.int 8 true) 4 (.blk 0 0 .whole) v b off m' :=
  no_store_s1_across _ _ _ 0 _ _ _ (by decide) (by decide)

/-- `s1Blk` with a declared type of the same size and no `const` part,
`int[2]`. -/
def s1CfBlk : Block := wblk { wobj 0 with type := .mk (.array intTy (.fixed 2)) {} none } 8

/-- **The companion: the same 8-byte store, on the block with no `const`
part, resolves, encodes and steps**, so `no_store_s1_8` is refused for
the `const` byte alone. -/
theorem store_s1_8_cf (v : Int) : ∃ m', (mem1 s1CfBlk).Store (.int 8 true) 4 (.blk 0 0 .whole) (.int v) 0 0 m' :=
  ⟨_, .mk (.blk rfl rfl rfl (by decide)
    (SemTestsR1.aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl (by writable_bytes) rfl⟩

/-- A 4-byte store at offset 1, unaligned, reaching byte 4. -/
theorem no_store_s1_off1 (v : Val) (b off : Nat) (m' : Mem) :
    ¬ (mem1 s1Blk).Store (.int 4 true) 1 (.blk 0 1 .whole) v b off m' :=
  no_store_s1_across _ _ _ 1 _ _ _ (by decide) (by decide)

/-- **The control: a store of `a`'s 4 bytes alone steps** (`store_s1_a`),
so the refusals above are of the byte of `b`. -/
theorem store_s1_a' (v : Int) : ∃ m', (mem1 s1Blk).Store (.int 4 true) 4 (.blk 0 0 .whole) (.int v) 0 0 m' :=
  store_s1_a v

/-! ### Whole-structure stores beside a `const` member structure -/

/-- `struct I { int x; }`, and `struct O { struct I m; const struct I c; }`. -/
def iX : Member := { name := some "x", type := intTy, offset := 0, align := 4 }
def iComp : Composite :=
  { tag := some "I", isUnion := false, complete := true, hasFlexibleArray := false, packed := false,
    size := 4, align := 4, members := #[iX] }
def iTy : QualType := .mk (.composite 0) {} none
def ciTy : QualType := .mk (.composite 0) { const := true } none
def oM : Member := { name := some "m", type := iTy, offset := 0, align := 4 }
def oC : Member := { name := some "c", type := ciTy, offset := 4, align := 4 }
def oComp : Composite :=
  { tag := some "O", isUnion := false, complete := true, hasFlexibleArray := false, packed := false,
    size := 8, align := 4, members := #[oM, oC] }

def O2 : ObjType :=
  { target := T, unit := 0, comps := #[iComp, oComp], enums := #[], type := .mk (.composite 1) {} none }

theorem o2_size_int : O2.size intTy.ty = some 4 := by decide +kernel
theorem o2_size_i : O2.size iTy.ty = some 4 := by decide +kernel

/-- The subobjects of `struct O`: itself, its members, and their `x`. -/
theorem sub_o2 {n p o t q} (h : Sub .empty O2 n p o t q) :
    (o = 0 ∧ t = O2.type ∧ q = {}) ∨ (o = 0 ∧ t = iTy ∧ q = {}) ∨ (o = 4 ∧ t = ciTy ∧ q.const = true) ∨
      (o = 0 ∧ t = intTy ∧ q.const = false) ∨ (o = 4 ∧ t = intTy ∧ q.const = true) := by
  induction h with
  | trailElem _ hf => simp [FlexPolicy.empty] at hf
  | self => exact .inl ⟨rfl, rfl, rfl⟩
  | member _ hd hm _ ih =>
    have hmm := mem_of_idx hm
    rcases ih with ⟨rfl, ht, rfl⟩ | ⟨rfl, ht, rfl⟩ | ⟨rfl, ht, hq⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩
    · cases ht; cases hd; simp [O2, oComp] at hmm
      rcases hmm with rfl | rfl
      · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
      · exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
    · cases ht; cases hd; simp [O2, iComp] at hmm; subst hmm
      exact .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
    · cases ht; cases hd; simp [O2, iComp] at hmm; subst hmm
      exact .inr (.inr (.inr (.inr ⟨rfl, rfl, by simp [Quals.union, hq]⟩)))
    · cases ht
    · cases ht
  | elem _ _ _ _ ih | famElem _ _ _ _ ih | famElemIn _ _ _ _ _ _ _ _ ih =>
    rcases ih with ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ <;> cases ht

/-- The leaf of `m.x` at byte `j < 4`. -/
theorem o2_leaf_mx {n j k : Nat} (hj : j < 4) (hk : k < 8) :
    Leaf .empty O2 n j k [.member 1 0, .member 0 0] 0 intTy ({ } : Quals) := by
  have h1 : Sub .empty O2 n [.member 1 0] 0 iTy {} :=
    Sub.member (p := []) (o := 0) (c := 1) (qc := {}) (w := none) (q := {}) (d := oComp) (i := 0) (mb := oM)
      Sub.self rfl rfl rfl
  have h2 : Sub .empty O2 n [.member 1 0, .member 0 0] 0 intTy {} :=
    Sub.member (p := [.member 1 0]) (o := 0) (c := 0) (qc := {}) (w := none) (q := {}) (d := iComp) (i := 0)
      (mb := iX) h1 rfl rfl rfl
  exact Leaf.scalar h2 (by intro c h; cases h) (by intro e l h; cases h) o2_size_int (Nat.zero_le _) hj hk

theorem o2_not_const {n j k : Nat} (hj : j < 4) (hk : k < 8) : ¬ C.ConstAt .empty O2 n j k := fun ⟨_, h⟩ =>
  absurd (h _ _ _ _ (o2_leaf_mx hj hk)) (by decide)

/-- **Every bit of `c`'s bytes is `const`**: every leaf there is `c.x`,
or padding of no structure (`struct I` and `struct O` have none). -/
theorem o2_const {n j k : Nat} (hj1 : 4 ≤ j) (hj2 : j < 8) (hk : k < 8) : C.ConstAt .empty O2 n j k := by
  have h1 : Sub .empty O2 n [.member 1 1] 4 ciTy { const := true } :=
    Sub.member (p := []) (o := 0) (c := 1) (qc := {}) (w := none) (q := {}) (d := oComp) (i := 1) (mb := oC)
      Sub.self rfl rfl rfl
  have h2 := Sub.member (p := [.member 1 1]) (c := 0) (d := iComp) (i := 0) (mb := iX) h1 rfl rfl rfl
  refine ⟨⟨_, _, _, _, Leaf.scalar h2 (by intro c h; cases h) (by intro e l h; cases h) o2_size_int
    (by simp [iX]; omega) (by simp [iX]; omega) hk⟩, fun p o t q hl => ?_⟩
  cases hl with
  | scalar hs hc _ hsz h1 h2 =>
    rcases sub_o2 hs with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨-, -, hq⟩
    · exact absurd rfl (hc _)
    · exact absurd rfl (hc _)
    · exact absurd rfl (hc _)
    · rw [o2_size_int] at hsz; cases hsz; omega
    · exact hq
  | bitField hs hd hm hbf =>
    have hmm := mem_of_idx hm
    rcases sub_o2 hs with ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ <;> cases ht <;> cases hd <;>
      simp [O2, oComp, iComp] at hmm <;> rcases hmm with rfl | rfl <;> cases hbf
  | pad hs hd _ hoj hj' _ hno =>
    rcases sub_o2 hs with ⟨rfl, ht, -⟩ | ⟨rfl, ht, -⟩ | ⟨rfl, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ <;> cases ht <;> cases hd
    · exact (hno oC (by simp [O2, oComp]) ⟨4, o2_size_i, by simp [oC]; omega, by simp [oC]; omega⟩).elim
    · simp [O2, iComp] at hj'; omega
    · exact (hno iX (by simp [O2, iComp]) ⟨4, o2_size_int, by simp [iX], by simp [O2, iX, iComp] at hj' ⊢; omega⟩).elim
  | unionRepr hs hd hu =>
    rcases sub_o2 hs with ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ <;> cases ht <;> cases hd <;>
      cases hu
  | tail h => exact absurd h (by decide +kernel)

def oBlk : Block := wblk O2 8

/-- **A whole-structure store into `m` steps.** -/
theorem storeAgg_mut (bs : List AByte) (hl : bs.length = 4) :
    ∃ m', (mem1 oBlk).StoreAgg 4 4 (.blk 0 0 .whole) bs 0 0 m' :=
  ⟨_, .mk (.blk rfl rfl rfl (by decide) (SemTestsR1.aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl
    ⟨rfl, fun j k _ hj hm ⟨_, hc⟩ => o2_not_const (by omega) (BitVec.lt_of_getLsbD hm) hc⟩ hl⟩

/-- **One into `c` has no step**, so it is undefined (C17 6.7.3p6). -/
theorem no_storeAgg_const (bs : List AByte) (b off : Nat) (m' : Mem) :
    ¬ (mem1 oBlk).StoreAgg 4 4 (.blk 0 4 .whole) bs b off m' := by
  rintro ⟨hr, hb, hw, -⟩
  cases hr with
  | blk hb' _ _ hle =>
    rw [hb'] at hb; cases hb
    simp only [mem1, ↓reduceIte, Option.some.injEq] at hb'; subst hb'
    exact Block.not_writableBytes_of_constAt (blk := oBlk) (j := 4) (k := 0) (by decide) (by decide) (by decide)
      ⟨by decide, o2_const (by decide) (by decide) (by decide)⟩ hw

/-! ### A bit-field across a byte boundary, at offset 4 -/

/-- `struct E { int x; const unsigned a : 6; unsigned b : 4; }`: `a` in
bits 0 to 5 of byte 4, `b` in bits 6 and 7 of byte 4 and 0 and 1 of byte
5. -/
def eX : Member := { name := some "x", type := intTy, offset := 0, align := 4 }
def eA : Member := { name := some "a", type := cUintTy, offset := 4, bitField := some (bfL 4 0 6), align := 4 }
def eB : Member := { name := some "b", type := uintTy, offset := 4, bitField := some (bfL 4 6 4), align := 4 }
def eComp : Composite :=
  { tag := some "E", isUnion := false, complete := true, hasFlexibleArray := false, packed := false,
    size := 8, align := 4, members := #[eX, eA, eB] }

def OE : ObjType :=
  { target := T, unit := 0, comps := #[eComp], enums := #[], type := .mk (.composite 0) {} none }

theorem oe_scalars : ScalarMembers eComp := by
  intro i mb hmb _
  have hm := mem_of_idx hmb
  simp [eComp] at hm
  rcases hm with rfl | rfl | rfl <;> refine ⟨fun _ h => ?_, fun _ _ h => ?_⟩ <;>
    simp [eX, eA, eB, intTy, uintTy, cUintTy] at h <;> cases h

def eBlk : Block := wblk OE 8

/-- **The store to `b` may be written**: its bits of bytes 4 and 5 are
not `const`, though the other bits of byte 4, `a`'s, are. -/
theorem bf_writable_e_b : eBlk.BFWritable (bfL 4 6 4) 0 := by
  refine ⟨rfl, fun j k h1 h2 hm ⟨_, hc⟩ => ?_⟩
  rw [bfMask, if_neg (by omega)] at hm
  have hk := bf_mask_bit hm
  have hcov : bfCoverOff (bfL 4 6 4) = 4 ∧ bfCoverLen (bfL 4 6 4) = 2 := by decide
  rw [hcov.1, Nat.zero_add] at h1 h2 hm; rw [hcov.2] at h2
  have key : ∀ j < 6, ∀ k < 8, 4 ≤ j → (BitVec.ofNat 8 (bfByteMask (bfL 4 6 4) (j - 4))).getLsbD k = true →
      38 ≤ j * 8 + k ∧ j * 8 + k < 42 := by decide
  obtain ⟨k1, k2⟩ := key j (by omega) k hk h1 hm
  exact not_constAt_member (d := eComp) (i := 2) (mb := eB) rfl rfl oe_scalars rfl
    ⟨rfl, by simp [bfL]; omega, by simp [bfL]; omega⟩ hk rfl hc

/-- **The store to `a` may not**: bit 0 of byte 4 is `const`. -/
theorem not_bf_writable_e_a : ¬ eBlk.BFWritable (bfL 4 0 6) 0 := by
  rintro ⟨-, h⟩
  refine h 4 0 (by decide) (by decide) (by decide) ⟨by decide, ?_⟩
  refine constAt_members (d := eComp) rfl rfl oe_scalars rfl (by decide +kernel)
    ⟨1, eA, rfl, rfl, by decide, by decide⟩ (by decide) ?_
  intro i mb hmb hb
  have hm := mem_of_idx hmb
  simp [eComp] at hm
  rcases hm with rfl | rfl | rfl
  · obtain ⟨s, hs, -, h2⟩ := hb
    have e : OE.size eX.type.ty = some 4 := by decide +kernel
    rw [e] at hs; cases hs; simp [eX] at h2
  · rfl
  · simp [memberHasBit, eB, bfL] at hb

/-! ### A pointer's own qualifier, not its referent's (C17 6.7.6.1p1) -/

/-- `const int *p`: a writable pointer to `const int`. -/
def pcBlk : Block :=
  SemTests.blk0 (SemTests.fixTy (SemTests.fxPtr (SemTests.fxQ .int { const := true }))) 8 8 (.object true) .unit none false

/-- `int *const q`: a `const` pointer to `int`. -/
def cpBlk : Block :=
  SemTests.blk0 (SemTests.fixTy (.mk (.pointer (SemTests.fxQ .int)) { const := true } none)) 8 8 (.object true) .unit
    none false

/-- **A store to `p` steps**: the `const` of its referent does not make
the pointer object's bytes `const`. -/
theorem store_ptr_to_const (v : Int) : ∃ m', (mem1 pcBlk).Store (.int 8 true) 8 (.blk 0 0 .whole) (.int v) 0 0 m' :=
  ⟨_, .mk (.blk rfl rfl rfl (by decide)
    (SemTestsR1.aligned_of _ _ _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8))) rfl (by writable_bytes) rfl⟩

/-- **No store to any byte of `q`**, of any positive size (C17 6.7.3p7). -/
theorem no_store_const_ptr (c : Chunk) (al : Nat) (v : Val) (j b off : Nat) (m' : Mem) (hc : 0 < c.size) :
    ¬ (mem1 cpBlk).Store c al (.blk 0 j .whole) v b off m' := by
  rintro ⟨hr, hb, hw, -⟩
  cases hr with
  | blk hb' _ _ hle =>
    rw [hb'] at hb; cases hb
    simp only [mem1, ↓reduceIte, Option.some.injEq] at hb'; subst hb'
    have hle' : j + c.size ≤ 8 := hle
    exact Block.not_writableBytes_of_constAt (j := j) (k := 0) (Nat.le_refl _) (by omega) (by decide)
      (Block.constAt_scalar rfl (by intro c h; cases h) (by intro e l h; cases h) (s := 8) rfl rfl (by omega)
        (by show j < 8; omega) (by decide)) hw

/-- **The contracts' views agree**: `p` is writable storage to an `asm`
block's contract and to an external one, `q` read-only
(`Block.viewKind`, `Block.shKind`). -/
theorem ptr_qual_views :
    pcBlk.viewKind = .object true ∧ cpBlk.viewKind = .object false ∧
    pcBlk.shKind = .object true .unit ∧ cpBlk.shKind = .object false .unit := by
  decide

end VerifiedCC.C.SemTestsWritable
