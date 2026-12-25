/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsWritable
import VerifiedCC.C.SemTestsAtomics

/-!
# Regression tests of the C semantics: a compare-exchange beside a `const`
atomic member

`struct P { _Atomic int w; const _Atomic int c; }`, an object of kind
`object true` (block 0) whose members both hold 5, and `int e` holding 3
(block 1): a compare-exchange on `w` that fails steps (`casFail`, with
`Mem.WritableAt` of `w`'s bytes), and one on `c`, at offset 4, has no
step at all (`casFail_const_member`), as a compare-exchange on an object
defined `const` is undefined (C17 7.17.7.4p3, 6.7.3p6).
-/

namespace VerifiedCC.C.SemTestsWritable

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTests (T intTy ctxA)
open VerifiedCC.C.SemTestsAtomics (aIntTy caIntTy lv vE aMem cell loadE same_int_ne accNV_aInt acc_int
  intBytes_ints exposeInts_eq load_cell_val loadV_det)

def pW : Member := { name := some "w", type := aIntTy, offset := 0, align := 4 }
def pC : Member := { name := some "c", type := caIntTy, offset := 4, align := 4 }
def pairComp : Composite :=
  { tag := some "P", isUnion := false, complete := true, hasFlexibleArray := false, packed := false,
    size := 8, align := 4, members := #[pW, pC] }

def OPair : ObjType :=
  { target := T, unit := 0, comps := #[pairComp], enums := #[], type := .mk (.composite 0) {} none }

theorem pair_scalars : ScalarMembers pairComp := by
  intro i mb hmb _
  have hm := mem_of_idx hmb
  simp [pairComp] at hm
  rcases hm with rfl | rfl <;> refine ⟨fun _ h => ?_, fun _ _ h => ?_⟩ <;>
    simp [pW, pC, aIntTy, caIntTy] at h <;> cases h

theorem pair_size : OPair.size aIntTy.ty = some 4 := by decide +kernel

theorem pair_w_not_const {n j k : Nat} (hj : j < 4) (hk : k < 8) : ¬ C.ConstAt .empty OPair n j k :=
  not_constAt_member (d := pairComp) (i := 0) (mb := pW) rfl rfl pair_scalars rfl
    ⟨4, pair_size, Nat.zero_le _, by simpa [pW] using hj⟩ hk rfl

theorem pair_c_const {n j k : Nat} (hj1 : 4 ≤ j) (hj2 : j < 8) (hk : k < 8) : C.ConstAt .empty OPair n j k := by
  refine constAt_members (d := pairComp) rfl rfl pair_scalars rfl (by decide +kernel)
    ⟨1, pC, rfl, 4, by decide +kernel, hj1, by simpa [pC] using hj2⟩ hk ?_
  intro i mb hmb hb
  have hm := mem_of_idx hmb
  simp [pairComp] at hm
  rcases hm with rfl | rfl
  · obtain ⟨s, hs, -, h2⟩ := hb
    rw [show pW.type.ty = aIntTy.ty from rfl, pair_size] at hs; cases hs; simp [pW] at h2; omega
  · rfl

/-- The pair, both members holding 5. -/
def pairBlk : Block :=
  { size := 8, align := 4, contents := fun i => if i < 8 then (if i % 4 = 0 then .int 5 else .int 0) else .undef,
    alive := true, addr := none, exposed := false, born := 0, died := none,
    kind := .object true, owner := .unit, ty := .declared OPair }

def pMem : Mem := aMem 5 3 0 (some pairBlk)

/-- The compare-exchange on the member at `off`, expecting `e`, desiring 7. -/
def casP (off : Nat) : RExpr :=
  .op (.atomicCompareExchange (lv aIntTy) (lv intTy) vE false .seqCst .seqCst false false) intTy
    [.loc (.blk 0 off .whole) [], .loc (.blk 1 0 .whole) [], .val (.int 7) []]

theorem pair_bytes (off : Nat) (h : off = 0 ∨ off = 4) :
    Mem.getBytes pairBlk off (Chunk.int 4 true).size = [5, 0, 0, 0].map .int := by
  rcases h with rfl | rfl <;> decide

/-- Every `int` load from the pair reads 5, and changes nothing. -/
theorem load_pair {m : Mem} {al off b' off' : Nat} {m' : Mem} {v : Val} (hb : m.blocks 0 = some pairBlk)
    (ho : off = 0 ∨ off = 4) (h : m.Load (.int 4 true) al (.blk 0 off .whole) b' off' m' v) :
    v = .int (intOfBytes true [5, 0, 0, 0]) ∧ m' = m ∧ b' = 0 ∧ off' = off := by
  cases h with
  | mk hr hb' hd =>
    cases hr with
    | blk hb₀ =>
      rw [hb] at hb'; cases hb'
      rw [pair_bytes _ ho] at hd
      cases hd with
      | int he hi => rw [intBytes_ints] at hi; cases hi; exact ⟨rfl, exposeInts_eq he, rfl, rfl⟩
      | indet _ _ _ hi => rw [intBytes_ints] at hi; cases hi

theorem pair_load (off : Nat) (ho : off = 0 ∨ off = 4) :
    pMem.Load (.int 4 true) 4 (.blk 0 off .whole) 0 off pMem (.int (intOfBytes true [5, 0, 0, 0])) := by
  refine .mk (.blk rfl rfl rfl (by rcases ho with rfl | rfl <;> decide)
    (SemTestsR1.aligned_of _ _ _ off 4 rfl (Nat.dvd_refl 4) (by rcases ho with rfl | rfl <;> decide))) rfl ?_
  show (pMem.commit _ true).Decode _ (Mem.getBytes pairBlk off _) pMem _
  rw [pair_bytes _ ho]
  exact .int (SemTestsOverflow.exposeInts _ _) (intBytes_ints _ _)

/-- **A failing compare-exchange on `w` steps** (`casFail`): `w`'s bytes
are writable. -/
theorem casFail_mut_member : ∃ acc r m', AtomicStep ctxA (casP 0) pMem acc r m' :=
  ⟨_, _, _, AtomicStep.casFail (obj := lv aIntTy) (ex := lv intTy) (des := vE) (weak := false) (wb := false)
    (so := .seqCst) (fo := .seqCst) (ty := intTy) (f₁ := []) (d := .int 7)
    rfl accNV_aInt rfl acc_int (SemTestsOverflow.noConflict_first []) (.ofLoad (pair_load 0 (.inl rfl)) (by simp))
    ⟨_, rfl, ⟨rfl, fun j k _ hj hm ⟨_, hc⟩ => pair_w_not_const (by have : (Chunk.int 4 true).size = 4 := rfl; omega) (BitVec.lt_of_getLsbD hm) hc⟩⟩
    (loadE 5 3 0 pMem rfl) (same_int_ne _ (by decide)) (.inl rfl) (fun h => by cases h)
    ⟨_, _, rfl, rfl, (by writable_bytes), rfl⟩⟩

/-- **One on `c`, at offset 4, has no step**: its failure asks `c`'s
bytes writable (`Mem.WritableAt`), and its success stores to them
(`Mem.ARmw`), and it does not succeed (5 is not 3). -/
theorem casFail_const_member : ¬ ∃ acc r m', AtomicStep ctxA (casP 4) pMem acc r m' := by
  rintro ⟨_, _, _, h⟩
  cases h with
  | casOk _ hacc _ hex _ he hs hm =>
    rw [show atomicAccessNV ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv aIntTy).ty = some (.int 4 true, 4) from rfl] at hacc
    rw [show accessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv intTy).ty = some (.int 4 true, 4) from rfl] at hex
    cases hacc; cases hex
    obtain ⟨hl, -⟩ := hm
    obtain ⟨rfl, rfl, -, -⟩ := load_pair (m := pMem) rfl (.inr rfl) (loadV_det hl (pair_load 4 (.inr rfl)))
    obtain ⟨rfl, rfl, -, -⟩ := load_cell_val (m := pMem) (b := 1) rfl he
    cases hs
  | casFail _ hacc _ _ _ hl hw =>
    rw [show atomicAccessNV ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv aIntTy).ty = some (.int 4 true, 4) from rfl] at hacc
    cases hacc
    obtain ⟨-, -, rfl, rfl⟩ := load_pair (m := pMem) rfl (.inr rfl) (loadV_det hl (pair_load 4 (.inr rfl)))
    obtain ⟨_, hb, hw⟩ := hw
    simp only [pMem, aMem, ↓reduceIte, Option.getD_some, Option.some.injEq] at hb; subst hb
    exact Block.not_writableBytes_of_constAt (blk := pairBlk) (j := 4) (k := 0) (by decide) (by decide) (by decide)
      ⟨by decide, pair_c_const (by decide) (by decide) (by decide)⟩ hw

end VerifiedCC.C.SemTestsWritable
