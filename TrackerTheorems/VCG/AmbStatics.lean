/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbCall
import TrackerTheorems.VCG.AmbPost

/-!
# Pointer cells that point to a heap block, in the view

A cell holding a pointer to the start of a heap block `H`
(`PtrToAt m b o H 0`: memory reads it as `.blk H 0`, or it is a
`malloc` result still ambiguous with `H` its upper candidate and no
choice recorded) reads, in the view of a class list `Kc`
(`viewMem Kc m`, AmbEntry.lean), as the literal `.blk H 0 .whole`,
provided `Kc` holds the cell's class when the cell holds an ambiguity
(`view_cell_lit`). `cellsKc` collects the classes of the ambiguities a
list of cells holds; the view of `cellsKc` makes every cell of the list
literal (`view_cells_lit`), and its classes have the facts
`entry_simR_of_memOK` asks of them (`hcells_of_cells`): held whole by a
cell, not committed to the lower block, of candidates a `HeapPair`.

For nauty's static heap pointers (`stats`, `firstcode`, `firsttc`,
`firstlab`, `canonlab`, `canoncode`; `NautyState`'s `PtrToAt`), the
literal cells are the view's: a fact about the view's memory, not the
real one's, where a cell may hold the ambiguity.

The premises:
* `H` is not empty (`0 < m.blockSize H`): a pointer committed to its
  lower block `b₁` reads as `.blk b₁ (blockSize b₁)`, which is
  `.blk H 0` only for an empty `H = b₁`; such a class is not committed
  by the view (`entry_simR` asks `choiceOf ≠ some false`);
* for a cell holding an ambiguity, its candidates are a `HeapPair`
  (AmbCall.lean): the caller's facts about the lower block and the
  heap block.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic

/-- The classes of the ambiguities the cells hold whole (offset `o` of
block `b`, read with alignment 8). -/
def cellsKc (m : Mem) : List (BlockId × Nat) → List Nat
  | [] => []
  | (b, o) :: cs =>
    match ptrCellAt m b o 8 with
    | some (.amb _ _ j _) => j :: cellsKc m cs
    | _ => cellsKc m cs

theorem mem_cellsKc {m : Mem} {cs : List (BlockId × Nat)} {i : Nat} (h : i ∈ cellsKc m cs) :
    ∃ b o b₁ b₂ s, (b, o) ∈ cs ∧ ptrCellAt m b o 8 = some (.amb b₁ b₂ i s) := by
  induction cs with
  | nil => simp [cellsKc] at h
  | cons c cs ih =>
    obtain ⟨b, o⟩ := c
    simp only [cellsKc] at h
    split at h
    · rename_i b₁ b₂ j s e
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨b, o, b₁, b₂, s, List.mem_cons_self .., e⟩
      · obtain ⟨b', o', b₁', b₂', s', hm, hc⟩ := ih h
        exact ⟨b', o', b₁', b₂', s', List.mem_cons_of_mem _ hm, hc⟩
    · obtain ⟨b', o', b₁', b₂', s', hm, hc⟩ := ih h
      exact ⟨b', o', b₁', b₂', s', List.mem_cons_of_mem _ hm, hc⟩

theorem inKc_cellsKc {m : Mem} {cs : List (BlockId × Nat)} {b o : Nat} (hm : (b, o) ∈ cs) {b₁ b₂ j : Nat}
    {s : PtrSub} (hc : ptrCellAt m b o 8 = some (.amb b₁ b₂ j s)) : inKc (cellsKc m cs) m j = true := by
  induction cs with
  | nil => simp at hm
  | cons c cs ih =>
    obtain ⟨b', o'⟩ := c
    simp only [cellsKc]
    rcases List.mem_cons.mp hm with e | hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [hc]
      simp [inKc]
    · have := ih hm
      split
      · simp only [inKc, List.any_cons, Bool.or_eq_true]; exact .inr this
      · exact this

/-- **An ambiguity pointing to the start of `H`**, of a non-empty `H`, has
`H` its upper candidate and is not committed to its lower one. -/
theorem PtrTo.amb_upper {m : Mem} {b₁ b₂ H : BlockId} {j : Nat} {s : PtrSub} (h : PtrTo m (.amb b₁ b₂ j s) H 0)
    (hz : 0 < m.blockSize H) : b₂ = H ∧ s = .whole ∧ m.choiceOf j ≠ some false := by
  rcases h with h | ⟨-, b₁', i, -, e, hc⟩
  · simp only [Mem.norm] at h
    split at h
    · obtain ⟨rfl, h0, -⟩ := Ptr.blk.inj h; omega
    · rename_i ht; cases h; exact ⟨rfl, rfl, by rw [ht]; simp⟩
    · rename_i hn
      split at h
      · split at h
        · cases h
        · cases h; exact ⟨rfl, rfl, by rw [hn]; simp⟩
      · obtain ⟨rfl, h0, -⟩ := Ptr.blk.inj h; omega
  · cases e; exact ⟨rfl, rfl, by rw [hc]; simp⟩

/-- **The view's cell is the literal pointer to `H`** (module
documentation). -/
theorem view_cell_lit {m : Mem} {Kc : List Nat} {b o H : BlockId} (h : PtrToAt m b o H 0) (hz : 0 < m.blockSize H)
    (hin : ∀ b₁ b₂ j s, ptrCellAt m b o 8 = some (.amb b₁ b₂ j s) → inKc Kc m j = true) :
    ptrCellAt (viewMem Kc m) b o 8 = some (.blk H 0 .whole) := by
  obtain ⟨q, hc, hp⟩ := h
  rw [ptrCellAt_viewMem, hc, Option.map_some]
  congr 1
  cases q with
  | blk b' o' s' =>
    rcases hp with hp | ⟨-, x₁, x₂, -, e, -⟩
    · simpa [Mem.norm, litPtr] using hp
    · cases e
  | addr a =>
    rcases hp with hp | ⟨-, x₁, x₂, -, e, -⟩
    · simp [Mem.norm] at hp
    · cases e
  | amb b₁ b₂ j s =>
    obtain ⟨rfl, rfl, -⟩ := hp.amb_upper hz
    simp [litPtr, hin _ _ _ _ hc]

/-- **Every cell of the list is literal in the view of `cellsKc`.** -/
theorem view_cells_lit {m : Mem} {cs : List (BlockId × Nat)} {b o H : BlockId} (hm : (b, o) ∈ cs)
    (h : PtrToAt m b o H 0) (hz : 0 < m.blockSize H) :
    ptrCellAt (viewMem (cellsKc m cs) m) b o 8 = some (.blk H 0 .whole) :=
  view_cell_lit h hz fun _ _ _ _ hc => inKc_cellsKc hm hc

/-- **`entry_simR_of_memOK`'s `hcells` for `cellsKc`**: each cell points
to the start of a non-empty block, and, where it holds an ambiguity,
its candidates are a `HeapPair`. -/
theorem hcells_of_cells {m : Mem} {cs : List (BlockId × Nat)}
    (hcs : ∀ b o, (b, o) ∈ cs → ∃ H, PtrToAt m b o H 0 ∧ 0 < m.blockSize H ∧
      ∀ b₁ j s, ptrCellAt m b o 8 = some (.amb b₁ H j s) → HeapPair m b₁ H) :
    ∀ i ∈ cellsKc m cs, ∃ b off al b₁ b₂ j sb, ptrCellAt m b off al = some (.amb b₁ b₂ j sb) ∧
      m.ambRep j = m.ambRep i ∧ m.choiceOf j ≠ some false ∧ HeapPair m b₁ b₂ := by
  intro i hi
  obtain ⟨b, o, b₁, b₂, s, hm, hc⟩ := mem_cellsKc hi
  obtain ⟨H, ⟨q, hq, hp⟩, hz, hpair⟩ := hcs b o hm
  rw [hc] at hq; cases hq
  obtain ⟨rfl, rfl, hch⟩ := hp.amb_upper hz
  exact ⟨b, o, 8, b₁, b₂, i, .whole, hc, rfl, hch, hpair b₁ i .whole hc⟩

end VerifiedCC.Logic.VCG
