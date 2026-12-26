/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapIte

/-!
# Pointer locals into heap blocks: the cells after a slot write

A statement `x = e;` storing a heap-derived pointer `q` into the pointer
slot at block `sb` (`storePtrMem M sb 0 q`) changes the heap cells `E`
the view reads through: the slot's old cells go, and when `q` is a cell's
ambiguous pointer (`LeafRel E q pv`'s second case, `q = c.q`), the slot
becomes a cell for it, `{c with sb := sb, so := 0}`. A literal `q` needs
no cell: the view reads the slot as it is. A pointer one past a block's
end is always literal (`Mem.PtrAdd.ambUp` gives `.blk`), so `HCells`'
`c.off < blockSize` costs nothing here.

`HCells.setSlot` is that change: the cells off the slot are kept, the
slot holds `q` read back as the view's `pv`, and the cells stay disjoint
(`HDisj`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- A byte write keeps every block's liveness and size, and the choices. -/
theorem Shape.setMem (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) : Shape m (setMem m b off bs) := by
  unfold VerifiedCC.Logic.setMem
  split
  · rename_i blk hb; exact Shape.update (blk' := Mem.setBytes blk off bs) hb rfl rfl
  · exact .refl _

/-- The cells of `E` off the slot block `sb`. -/
def offSlot (E : List HCell) (sb : BlockId) : List HCell := E.filter (fun d => d.sb != sb)

theorem mem_offSlot {E : List HCell} {sb : BlockId} {d : HCell} : d ∈ offSlot E sb ↔ d ∈ E ∧ d.sb ≠ sb := by
  simp [offSlot]

/-- The cells after storing `q` into the slot `sb`: those off the slot,
and the slot itself when `q` is a cell's ambiguous pointer. -/
def slotCells (E : List HCell) (sb : BlockId) (q : Ptr) (pv : Ptr) : List HCell :=
  match E.find? (fun c => decide (c.q = q ∧ c.lit = pv)) with
  | some c => offSlot E sb ++ [{ c with sb := sb, so := 0 }]
  | none => offSlot E sb

section
variable {M : Mem} {E : List HCell} {sb : BlockId} {q pv : Ptr}

/-- The cells off the slot survive a write of the slot. -/
theorem HCells.offSlot (hE : HCells M E) :
    HCells (storePtrMem M sb 0 q) (offSlot E sb) := by
  have hs := Shape.setMem M sb 0 (ptrFrags q)
  intro d hd
  obtain ⟨hdE, hne⟩ := mem_offSlot.mp hd
  obtain ⟨h1, h2, h3, h4⟩ := hE d hdE
  refine ⟨by rw [ptrCellAt_setMem_ne hne]; exact h1, h2.shape hs, by rw [hs.alive]; exact h3, by rw [hs.size]; exact h4⟩

/-- **Storing a heap-derived pointer into a slot**: the view's cells
after it (`slotCells`) hold, keep every cell off the slot, and read the
slot as the view's value `pv` when `q` is not already `pv`. -/
theorem HCells.setSlot (hE : HCells M E) (hD : HDisj E) (hr : ReadAt M sb 0 8 8) (hq : LeafRel E q pv) :
    HCells (storePtrMem M sb 0 q) (slotCells E sb q pv) ∧ HDisj (slotCells E sb q pv) ∧
      (∀ d ∈ E, d.sb ≠ sb → d ∈ slotCells E sb q pv) ∧
      (q = pv ∨ ∃ c ∈ slotCells E sb q pv, c.sb = sb ∧ c.so = 0 ∧ c.q = q ∧ c.lit = pv) := by
  have hs := Shape.setMem M sb 0 (ptrFrags q)
  have hoff : HCells (storePtrMem M sb 0 q) (VCG.offSlot E sb) := hE.offSlot
  have hDoff : HDisj (VCG.offSlot E sb) := fun c hc d hd =>
    hD c (mem_offSlot.mp hc).1 d (mem_offSlot.mp hd).1
  unfold slotCells
  split
  · rename_i c hc
    have hcE := List.mem_of_find?_eq_some hc
    have hcq : c.q = q ∧ c.lit = pv := by simpa using List.find?_some hc
    obtain ⟨-, h2, h3, h4⟩ := hE c hcE
    refine ⟨?_, ?_, ?_, .inr ⟨{ c with sb := sb, so := 0 }, by simp, rfl, rfl, hcq.1, hcq.2⟩⟩
    · intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hoff d hd
      · simp only [List.mem_singleton] at hd; subst hd
        refine ⟨by rw [← hcq.1]; exact ptrCellAt_storePtrMem hr _, h2.shape hs, ?_, ?_⟩
        · show (storePtrMem M sb 0 q).aliveB c.b = true; rw [hs.alive]; exact h3
        · show c.off < (storePtrMem M sb 0 q).blockSize c.b; rw [hs.size]; exact h4
    · intro x hx y hy hxy h₁ h₂
      rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
      · exact hDoff x hx y hy hxy h₁ h₂
      · simp only [List.mem_singleton] at hy; subst hy
        exact absurd hxy (mem_offSlot.mp hx).2
      · simp only [List.mem_singleton] at hx; subst hx
        exact absurd hxy.symm (mem_offSlot.mp hy).2
      · simp only [List.mem_singleton] at hx hy; subst hx hy; exact ⟨rfl, rfl⟩
    · intro d hd hne; exact List.mem_append_left _ (mem_offSlot.mpr ⟨hd, hne⟩)
  · rename_i hn
    refine ⟨hoff, hDoff, fun d hd hne => mem_offSlot.mpr ⟨hd, hne⟩, ?_⟩
    rcases hq with h | ⟨c, hc, h1, h2⟩
    · exact .inl h
    · have := List.find?_eq_none.mp hn c hc
      simp [h1, h2] at this

end

end VerifiedCC.Logic.VCG
