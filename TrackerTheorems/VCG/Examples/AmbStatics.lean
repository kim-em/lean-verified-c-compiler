/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbStatics

/-!
# Pointer cells to a heap block in the view: regressions

For `VCG/AmbStatics.lean`, in a concrete memory `M1`:
* block 0, a static's cell (nauty's `stats`, say), holds the ambiguous
  `malloc` result `.amb 1 2 0`, between an exposed block 1 ending at
  4096 and the heap block 2 starting there, no choice recorded;
* block 3, another static's cell, holds the literal `.blk 2 0`.

`cellsKc` takes the one ambiguity's class; in the view both cells read
`.blk 2 0`; the class has `entry_simR_of_memOK`'s facts. A pointer
committed to its lower block does not point to a non-empty `H`'s start.
-/

namespace VerifiedCC.Logic.VCG.Examples.AmbStaticsEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic VerifiedCC.Logic.VCG

/-- An 8-byte static cell holding `p` whole. -/
def cellBlk (p : Ptr) : Block where
  size := 8
  align := 8
  contents := fun i => .frag p i
  alive := true
  addr := none
  exposed := false
  born := 0
  died := none
  kind := .object true
  owner := .unit
  ty := .unknown

/-- Block 1: an exposed object ending at 4096. -/
def lowBlk : Block where
  size := 16
  align := 8
  contents := fun _ => .int 0
  alive := true
  addr := some 4080
  exposed := true
  born := 0
  died := none
  kind := .object true
  owner := .unit
  ty := .unknown

/-- Block 2: a `malloc`ed block of the environment's heap at 4096. -/
def heapBlk : Block where
  size := 88
  align := 1
  contents := fun _ => .undef
  alive := true
  addr := some 4096
  exposed := true
  born := 0
  died := none
  shared := true
  kind := .object true
  owner := .envHeap
  ty := .untyped

/-- The memory. -/
def M1 : Mem where
  blocks := fun b => if b = 0 then some (cellBlk (.amb 1 2 0 .whole)) else if b = 1 then some lowBlk
    else if b = 2 then some heapBlk else if b = 3 then some (cellBlk (.blk 2 0 .whole)) else none
  next := 4
  clock := 0
  ambRep := id
  ambNext := 1
  vaSlots := fun _ _ => none
  vaLive := fun _ _ => false
  retMasks := []
  handoffViews := []

/-- The two cells. -/
abbrev cs1 : List (BlockId × Nat) := [(0, 0), (3, 0)]

/-- A cell block reads its pointer whole. -/
theorem cellBlk_ptr {m : Mem} {b : BlockId} {p : Ptr} (hb : m.blocks b = some (cellBlk p)) :
    ptrCellAt m b 0 8 = some p := by
  have hr : ReadOK (cellBlk p) 0 8 8 := by
    simp [ReadOK, cellBlk, Block.isObject, BlkAligned, blockVolFree, tyVolFree]
  unfold ptrCellAt
  rw [hb]
  simp only [hr, ↓reduceIte]
  simp only [getBytes, cellBlk, Nat.zero_add]
  exact wholePtr_frags p

theorem cell0 : ptrCellAt M1 0 0 8 = some (.amb 1 2 0 .whole) := cellBlk_ptr rfl

theorem cell3 : ptrCellAt M1 3 0 8 = some (.blk 2 0 .whole) := cellBlk_ptr rfl

theorem size2 : 0 < M1.blockSize 2 := by simp [Mem.blockSize, M1, heapBlk]

/-- The ambiguous cell points to block 2's start: no choice recorded. -/
theorem to0 : PtrToAt M1 0 0 2 0 := ⟨_, cell0, .inr ⟨rfl, 1, 0, by decide, rfl, rfl⟩⟩

/-- The literal cell does too. -/
theorem to3 : PtrToAt M1 3 0 2 0 := ⟨_, cell3, .inl (by simp [Mem.norm])⟩

/-- `cellsKc` takes the ambiguity's class, and only it. -/
example : cellsKc M1 cs1 = [0] := by simp [cellsKc, cell0, cell3]

/-- Both cells are literal in the view. -/
example : ptrCellAt (viewMem (cellsKc M1 cs1) M1) 0 0 8 = some (.blk 2 0 .whole) ∧
    ptrCellAt (viewMem (cellsKc M1 cs1) M1) 3 0 8 = some (.blk 2 0 .whole) :=
  ⟨view_cells_lit (by simp) to0 size2, view_cells_lit (by simp) to3 size2⟩

/-- The candidates are a `HeapPair`. -/
theorem pair12 : HeapPair M1 1 2 := by
  intro blk₁ blk₂ h₁ h₂
  simp only [M1] at h₁ h₂
  simp at h₁ h₂
  subst h₁ h₂
  simp [lowBlk, heapBlk]

/-- The class has `entry_simR_of_memOK`'s facts. -/
example : ∀ i ∈ cellsKc M1 cs1, ∃ b off al b₁ b₂ j sb, ptrCellAt M1 b off al = some (.amb b₁ b₂ j sb) ∧
    M1.ambRep j = M1.ambRep i ∧ M1.choiceOf j ≠ some false ∧ HeapPair M1 b₁ b₂ := by
  refine hcells_of_cells fun b o hm => ⟨2, ?_, size2, ?_⟩
  · simp only [cs1, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact to0
    · exact to3
  · intro b₁ j s hc
    simp only [cs1, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [cell0] at hc; cases hc; exact pair12
    · rw [cell3] at hc; cases hc

/-- A pointer committed to its lower block does not point to the start of
a non-empty `H`: the view does not commit such a class. -/
example {m : Mem} {b₁ b₂ H : BlockId} {j : Nat} (hc : m.choiceOf j = some false) (hz : 0 < m.blockSize H)
    (h : PtrTo m (.amb b₁ b₂ j .whole) H 0) : False :=
  (h.amb_upper hz).2.2 hc

end VerifiedCC.Logic.VCG.Examples.AmbStaticsEx
