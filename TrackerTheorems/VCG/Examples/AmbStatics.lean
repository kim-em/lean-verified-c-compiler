/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbStatics
import TrackerTheorems.VCG.PIncRd

/-!
# Pointer cells to a heap block in the view: regressions

For `VCG/AmbStatics.lean`, in a synthetic memory `M1`, built directly
to establish the cell lemmas' premises (it is not reached by running a
program, and does not satisfy `MemOK`: the exposed block 1 is not
`shared`):
* block 0, a static's cell (nauty's `stats`, say), stores the ambiguity
  `.amb 1 2 0`, with the shape of a modeled `malloc` result between an
  exposed block 1 ending at 4096 and the heap block 2 starting there,
  no choice recorded;
* block 3, another static's cell, stores the literal `.blk 2 0`.

`cellsKc` collects the one ambiguity's id; in the view both cells read
`.blk 2 0`; the id has `entry_simR_of_memOK`'s facts.

Variants: `M2` lists a literal cell and an unreadable slot before two
ambiguities with distinct ids, one at offset 8; `M1` with the upper
choice recorded, and with block 1 dead and no choice recorded, still
store the ambiguity and read literal in the view; `M3`, with an empty
lower block committed to, has a cell satisfying `PtrToAt` to the lower
block while the view of its id reads the upper one, the case the
positive-size premise excludes. Finally, a lower-committed ambiguity
does not satisfy `PtrTo` to a non-empty block's start.

The read `*p++` (`PIncRd.lean`) on cell 0's ambiguity: its pointer facts
(`PRd.Src`) hold in `M1`, the class uncommitted, and in `M1up`, committed
to the upper block, designating block 2's start, the pointer moved by an
8-byte displacement into it. With block 2 dead and no choice, a decrement has none:
memory reads the ambiguity as one past block 1's end, inside its bounds
after the step back, but the decrement's arithmetic commits the class to
the lower block (`(0 < k ∨ mC M = M)`, the conjunct that excludes it).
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

/-- Block 2: a synthetic environment-heap block at address 4096. -/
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

/-- An ambiguity with the lower choice recorded does not satisfy `PtrTo`
to the start of a non-empty `H`, so no cell `hcells_of_cells` accepts
stores one, and `entry_simR`'s premise `choiceOf ≠ some false` holds. -/
example {m : Mem} {b₁ b₂ H : BlockId} {j : Nat} (hc : m.choiceOf j = some false) (hz : 0 < m.blockSize H)
    (h : PtrTo m (.amb b₁ b₂ j .whole) H 0) : False :=
  (h.amb_upper hz).2.2 hc

/-! ### A literal cell and an unreadable slot before two ambiguities -/

/-- A 16-byte static holding `p` at offset 0 and `q` at offset 8. -/
def pairBlk (p q : Ptr) : Block :=
  { cellBlk p with size := 16, contents := fun i => if i < 8 then .frag p i else .frag q (i - 8) }

/-- `M1` with block 4, a pair of cells holding `.blk 2 0` and the second
ambiguity `.amb 1 2 1`, and block 5 holding the first ambiguity
`.amb 1 2 0`. Block 7 is absent. -/
def M2 : Mem :=
  { M1 with
    blocks := fun b => if b = 4 then some (pairBlk (.blk 2 0 .whole) (.amb 1 2 1 .whole))
      else if b = 5 then some (cellBlk (.amb 1 2 0 .whole)) else M1.blocks b
    next := 6
    ambNext := 2 }

abbrev cs2 : List (BlockId × Nat) := [(3, 0), (7, 0), (5, 0), (4, 8)]

theorem m2cell3 : ptrCellAt M2 3 0 8 = some (.blk 2 0 .whole) := cellBlk_ptr rfl

theorem m2cell5 : ptrCellAt M2 5 0 8 = some (.amb 1 2 0 .whole) := cellBlk_ptr rfl

theorem m2cell7 : ptrCellAt M2 7 0 8 = none := rfl

theorem m2cell48 : ptrCellAt M2 4 8 8 = some (.amb 1 2 1 .whole) := by
  have hr : ReadOK (pairBlk (.blk 2 0 .whole) (.amb 1 2 1 .whole)) 8 8 8 := by
    simp [ReadOK, pairBlk, cellBlk, Block.isObject, BlkAligned, blockVolFree, tyVolFree]
  unfold ptrCellAt
  rw [show M2.blocks 4 = some (pairBlk (.blk 2 0 .whole) (.amb 1 2 1 .whole)) from rfl]
  simp only [hr, ↓reduceIte]
  simp [getBytes, pairBlk, wholePtr, range8]

theorem m2size2 : 0 < M2.blockSize 2 := by simp [Mem.blockSize, M2, M1, heapBlk]

/-- Both ambiguities' ids, in list order; the literal cell and the
unreadable slot give none. -/
example : cellsKc M2 cs2 = [0, 1] := by simp [cellsKc, m2cell3, m2cell5, m2cell7, m2cell48]

/-- Both ambiguous cells, including the one at offset 8, are literal in
the view. -/
example : ptrCellAt (viewMem (cellsKc M2 cs2) M2) 5 0 8 = some (.blk 2 0 .whole) ∧
    ptrCellAt (viewMem (cellsKc M2 cs2) M2) 4 8 8 = some (.blk 2 0 .whole) :=
  ⟨view_cells_lit (by simp) ⟨_, m2cell5, .inr ⟨rfl, 1, 0, by decide, rfl, rfl⟩⟩ m2size2,
   view_cells_lit (by simp) ⟨_, m2cell48, .inr ⟨rfl, 1, 1, by decide, rfl, rfl⟩⟩ m2size2⟩

/-! ### The two normalization routes of a stored ambiguity -/

/-- `M1` with the upper choice recorded for id 0. -/
def M1up : Mem := { M1 with ambChoice := fun r => if r = 0 then some true else none }

/-- `M1` with block 1 dead and no choice recorded. -/
def M1dead : Mem :=
  { M1 with blocks := fun b => if b = 1 then some { lowBlk with alive := false } else M1.blocks b }

theorem up_cell0 : ptrCellAt M1up 0 0 8 = some (.amb 1 2 0 .whole) := cellBlk_ptr rfl

theorem dead_cell0 : ptrCellAt M1dead 0 0 8 = some (.amb 1 2 0 .whole) := cellBlk_ptr rfl

/-- Upper choice recorded: the cell still stores the ambiguity, which
normalizes to block 2's start, and reads literal in the view. -/
example : ptrCellAt (viewMem (cellsKc M1up [(0, 0)]) M1up) 0 0 8 = some (.blk 2 0 .whole) :=
  view_cells_lit (by simp)
    ⟨_, up_cell0, .inl (by simp [Mem.norm, Mem.choiceOf, M1up, M1])⟩
    (by simp [Mem.blockSize, M1up, M1, heapBlk])

/-- Lower candidate dead, no choice recorded: the same. -/
example : ptrCellAt (viewMem (cellsKc M1dead [(0, 0)]) M1dead) 0 0 8 = some (.blk 2 0 .whole) :=
  view_cells_lit (by simp)
    ⟨_, dead_cell0, .inl (by simp [Mem.norm, Mem.choiceOf, Mem.aliveB, M1dead, M1, heapBlk])⟩
    (by simp [Mem.blockSize, M1dead, M1, heapBlk])

/-! ### An empty lower block committed to -/

/-- `M1` with block 1 empty and the lower choice recorded for id 0. -/
def M3 : Mem :=
  { M1 with
    blocks := fun b => if b = 1 then some { lowBlk with size := 0 } else M1.blocks b
    ambChoice := fun r => if r = 0 then some false else none }

theorem m3cell0 : ptrCellAt M3 0 0 8 = some (.amb 1 2 0 .whole) := cellBlk_ptr rfl

/-- The cell satisfies `PtrToAt` to the start of the empty block 1 ... -/
example : PtrToAt M3 0 0 1 0 :=
  ⟨_, m3cell0, .inl (by simp [Mem.norm, Mem.choiceOf, Mem.blockSize, M3, M1])⟩

/-- ... while the view of its id reads the upper block 2. -/
example : ptrCellAt (viewMem [0] M3) 0 0 8 = some (.blk 2 0 .whole) := by
  rw [ptrCellAt_viewMem, m3cell0]
  simp [litPtr, inKc, M3, M1]

/-! ### The read `*p++` on cell 0's ambiguity -/

/-- A read `*p++` (`inc`) or `*p--` of the ambiguity `.amb 1 2 0`,
postfix, by 8 bytes, its other fields (the load's width among them)
`X`'s. -/
abbrev rd1 (X : VCG.PRd) (inc : Bool) (q' : Ptr) (bo off : Nat) : VCG.PRd :=
  { X with pre := false, inc := inc, sz := 8, q := .amb 1 2 0 .whole, q' := q', bo := bo, off := off }

/-- The class uncommitted: block 2's start designated, `p` 8 bytes on. -/
example (X : VCG.PRd) : (rd1 X true (.blk 2 8 .whole) 2 0).Src M1 :=
  ⟨0, heapBlk, .inr ⟨rfl, 1, 0, show (1 : Nat) ≠ 2 by decide, rfl, rfl⟩, rfl, rfl, rfl, Nat.zero_le _,
    show (0 : Int) ≤ ((0 : Nat) : Int) + 8 by decide,
    show ((0 : Nat) : Int) + 8 ≤ (heapBlk.size : Int) by decide, .inl (show (8 : Int) ≠ 0 by decide),
    .inl (show (0 : Int) < 8 by decide), rfl, rfl⟩

/-- The class committed to the upper block: the same. -/
example (X : VCG.PRd) : (rd1 X true (.blk 2 8 .whole) 2 0).Src M1up :=
  ⟨0, heapBlk, .inl (by simp [Mem.norm, Mem.choiceOf, M1up, M1]), rfl, rfl, rfl, Nat.zero_le _,
    show (0 : Int) ≤ ((0 : Nat) : Int) + 8 by decide,
    show ((0 : Nat) : Int) + 8 ≤ (heapBlk.size : Int) by decide, .inl (show (8 : Int) ≠ 0 by decide),
    .inl (show (0 : Int) < 8 by decide), rfl, rfl⟩

/-- `M1` with block 2 dead and no choice recorded. -/
def M1dead2 : Mem :=
  { M1 with blocks := fun b => if b = 2 then some { heapBlk with alive := false } else M1.blocks b }

/-- Memory reads the ambiguity as one past block 1's end ... -/
example : PtrTo M1dead2 (.amb 1 2 0 .whole) 1 16 :=
  .inl (by simp [Mem.norm, Mem.choiceOf, Mem.aliveB, Mem.blockSize, M1dead2, M1, heapBlk, lowBlk])

/-- ... but a decrement commits the class to the lower block ... -/
example (X : VCG.PRd) {q' : Ptr} {bo off : Nat} : ((rd1 X false q' bo off).mC M1dead2).choiceOf 0 = some false := by
  show (M1dead2.commitAdd (.amb 1 2 0 .whole) (VerifiedCC.Logic.incBy false 8)).choiceOf 0 = some false
  rw [show M1dead2.commitAdd (.amb 1 2 0 .whole) (VerifiedCC.Logic.incBy false 8) =
    M1dead2.commit (.amb 1 2 0 .whole) false by simp [Mem.commitAdd, VerifiedCC.Logic.incBy]]
  exact VCG.choiceOf_commit_none rfl

/-- ... so it has no pointer facts, wherever it would read. -/
example (X : VCG.PRd) {q' : Ptr} {bo off : Nat} : ¬ (rd1 X false q' bo off).Src M1dead2 :=
  fun h => absurd (h.amb_none rfl rfl).2.2.1 (show ¬ (0 : Int) < -8 by decide)

end VerifiedCC.Logic.VCG.Examples.AmbStaticsEx
