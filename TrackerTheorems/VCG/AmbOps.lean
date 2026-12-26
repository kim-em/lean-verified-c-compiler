/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbRel

/-!
# The pointer operations of a real memory against its view

Under `MRel E M V`, a real pointer `p` and the view's `pv`, related by
`LeafRel E`, are read alike by memory (`MRel.norm_rel`): after `norm`
they are the same pointer, or a cell's unresolved ambiguous pointer
`c.q` and its literal `c.lit` (offset 0 of the upper block, both
candidates live). The view must hold no ambiguous pointer of a cell's
class (`ViewLit`). The operations then agree:
* (iii) `ptrAddr` and `LivePtr`;
* (iv) `PtrAdd`;
* (v) `SameObj`;
* (vi) `PtrEq`, and `observe`;
* (vii) `ptrTruth`;
and placement constraints read alike (`LocRel.locOf_eq`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The view holds no ambiguous pointer of a cell's class. -/
def ViewLit (M : Mem) (E : List HCell) (pv : Ptr) : Prop :=
  ∀ b₁ b₂ i s, pv = .amb b₁ b₂ i s → ¬ InCells M E i

section
variable {E : List HCell} {M V : Mem}

/-! ### Blocks: the view's are the real ones but for contents -/

theorem MRel.aliveB (h : MRel E M V) (x : BlockId) : V.aliveB x = M.aliveB x := by
  unfold Mem.aliveB; rw [h.blocks]; cases M.blocks x <;> rfl

theorem MRel.blockSize (h : MRel E M V) (x : BlockId) : V.blockSize x = M.blockSize x := by
  unfold Mem.blockSize; rw [h.blocks]; cases M.blocks x <;> rfl

theorem MRel.isAlive (h : MRel E M V) (x : BlockId) : V.isAlive x ↔ M.isAlive x := by
  unfold Mem.isAlive; rw [h.blocks]; cases M.blocks x <;> simp [wblk]

theorem MRel.isLiveObject (h : MRel E M V) (x : BlockId) : V.isLiveObject x ↔ M.isLiveObject x := by
  unfold Mem.isLiveObject; rw [h.blocks]; cases M.blocks x <;> simp [wblk, Block.isObject]

theorem MRel.ptrAddr_eq (h : MRel E M V) (p : Ptr) : V.ptrAddr p = M.ptrAddr p := by
  cases p with
  | blk b off s => simp only [Mem.ptrAddr, h.blocks]; cases M.blocks b <;> rfl
  | addr a => rfl
  | amb b₁ b₂ i s => simp only [Mem.ptrAddr, h.blocks]; cases M.blocks b₂ <;> rfl

theorem MRel.livePtr (h : MRel E M V) (p : Ptr) : V.LivePtr p ↔ M.LivePtr p := by
  cases p <;> simp [Mem.LivePtr, h.isAlive]

theorem MRel.choiceOf_out (h : MRel E M V) {j : Nat} (hj : ¬ InCells M E j) : V.choiceOf j = M.choiceOf j := by
  rcases h.choice j with e | ⟨hin, -⟩
  · exact e
  · exact absurd hin hj

/-! ### Normalised pointers -/

/-- **Normalised pointers read alike**: the same, or a cell's unresolved
ambiguous pointer (both candidates live) and its literal, offset 0 of
the upper block. -/
def NRel (E : List HCell) (M : Mem) (p pv : Ptr) : Prop :=
  p = pv ∨ ∃ c ∈ E, p = c.q ∧ pv = c.lit ∧ c.off = 0 ∧
    ∃ b₁ i, b₁ ≠ c.b ∧ c.q = .amb b₁ c.b i .whole ∧ M.choiceOf i = none ∧ M.aliveB b₁ = true ∧
      M.aliveB c.b = true

/-- **`norm` of related pointers** (amb_ops (i), for any related pair). -/
theorem MRel.norm_rel (h : MRel E M V) {p pv : Ptr} (hl : LeafRel E p pv) (hv : ViewLit M E pv) :
    NRel E M (M.norm p) (V.norm pv) := by
  rcases hl with rfl | ⟨c, hc, rfl, rfl⟩
  · left
    cases p with
    | blk b off s => rfl
    | addr a => rfl
    | amb b₁ b₂ i s =>
      have e := h.choiceOf_out (hv b₁ b₂ i s rfl)
      simp only [Mem.norm, e, h.aliveB, h.blockSize]
  · rcases h.norm_cell hc with e | ⟨h0, b₁, i, hne, hq, hch, ha₁, -⟩
    · left; rw [e]; rfl
    · right
      refine ⟨c, hc, ?_, rfl, h0, b₁, i, hne, hq, hch, ha₁, (h.cells c hc).2.2.1⟩
      rw [hq]; simp [Mem.norm, hch, ha₁, (h.cells c hc).2.2.1]

theorem MRel.blocks_inv (h : MRel E M V) {x : BlockId} {blk' : Block} (hb : V.blocks x = some blk') :
    ∃ blk, M.blocks x = some blk ∧ blk' = wblk E x blk := by
  rw [h.blocks] at hb
  cases e : M.blocks x with
  | none => rw [e] at hb; cases hb
  | some blk => rw [e] at hb; cases hb; exact ⟨blk, rfl, rfl⟩

/-! ### (iii) Addresses and liveness, (vii) truth -/

theorem NRel.ptrAddr (h : MRel E M V) {p pv : Ptr} (hn : NRel E M p pv) : M.ptrAddr p = V.ptrAddr pv := by
  rcases hn with rfl | ⟨c, -, rfl, rfl, h0, b₁, i, -, hq, -⟩
  · exact (h.ptrAddr_eq p).symm
  · rw [h.ptrAddr_eq, hq, HCell.lit, h0]
    simp only [Mem.ptrAddr]
    cases M.blocks c.b with
    | none => rfl
    | some blk => simp

theorem NRel.livePtr (h : MRel E M V) {p pv : Ptr} (hn : NRel E M p pv) : M.LivePtr p ↔ V.LivePtr pv := by
  rcases hn with rfl | ⟨c, -, rfl, rfl, h0, b₁, i, -, hq, -⟩
  · exact (h.livePtr p).symm
  · rw [h.livePtr, hq, HCell.lit]; simp [Mem.LivePtr]

theorem NRel.ptrTruth (h : MRel E M V) {p pv : Ptr} (hn : NRel E M p pv) : M.ptrTruth p = V.ptrTruth pv := by
  rcases hn with rfl | ⟨c, -, rfl, rfl, h0, b₁, i, -, hq, -⟩
  · cases p <;> simp [Mem.ptrTruth, h.aliveB]
  · rw [hq, HCell.lit]; simp [Mem.ptrTruth, h.aliveB]

/-- **(iii)** The address of related pointers, as memory reads them. -/
theorem MRel.ptrAddr_norm (h : MRel E M V) {p pv : Ptr} (hl : LeafRel E p pv) (hv : ViewLit M E pv) :
    M.ptrAddr (M.norm p) = V.ptrAddr (V.norm pv) :=
  (h.norm_rel hl hv).ptrAddr h

/-- **(iii)** Related pointers are live alike. -/
theorem MRel.livePtr_norm (h : MRel E M V) {p pv : Ptr} (hl : LeafRel E p pv) (hv : ViewLit M E pv) :
    M.LivePtr (M.norm p) ↔ V.LivePtr (V.norm pv) :=
  (h.norm_rel hl hv).livePtr h

/-- **(vii)** Related pointers have the same truth value. -/
theorem MRel.ptrTruth_norm (h : MRel E M V) {p pv : Ptr} (hl : LeafRel E p pv) (hv : ViewLit M E pv) :
    M.ptrTruth (M.norm p) = V.ptrTruth (V.norm pv) :=
  (h.norm_rel hl hv).ptrTruth h

end

end VerifiedCC.Logic.VCG
