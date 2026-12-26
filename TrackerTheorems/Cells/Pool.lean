/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Cells.Start
import TrackerTheorems.Cells.PrintSpec
import VerifiedCCLogic.AssignLv

/-!
# The pool and its cells

`pool`'s block `bp` (`PoolBlock`): a live, writable, unshared object of
1024 bytes (the 64 cells of 16 bytes) aligned to 16, with no volatile
bytes, as at startup (`init_pool`), whatever its bytes hold. The cells'
contents as `main` leaves them, in its byte offsets (cell `j` at
`16 * j`, its `is_link` at `16 * j`, its `v.next` and `v.num` at
`16 * j + 8`, `SumSpec.lean`'s composites):

* `Link bp m j`: cell `j`'s `is_link` is 1 and its `v.next` points to
  cell `j + 1` (`&pool[j + 1]`);
* `Links bp m i`: cells `0, …, i - 1` link on (`main`'s first loop
  after `i` passes: `Links.step`);
* `Chain bp m`: cells `0, …, 62` link on, and cell 63 has `is_link` 0 and
  `v.num` 42 (after the stores to `pool[N - 1]`: `Chain.of_stores`).

They read only `bp`'s block, so they hold of any memory with that block
as it was (`*.of_blocks`).

The locations of the members (`memberPtr_isLink`, `memberPtr_v`,
`memberPtr_next`, `memberPtr_num`) of cell `j` from a pointer to it, in an activation whose
unit's composites are `program`'s.
-/

namespace TrackerTheorems.Cells

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The types and the composites -/

/-- `struct cell`. -/
abbrev tCell : QualType := .mk (.composite 10) {} none
/-- `union value`. -/
abbrev tValue : QualType := .mk (.composite 11) {} none
/-- `struct cell *`. -/
abbrev tPC : QualType := .mk (.pointer tCell) {} none

/-! ### The block -/

/-- **A block like `pool`'s at startup**, whatever its bytes hold. -/
structure PoolOK (blk : Block) : Prop where
  alive : blk.alive = true
  kind : blk.kind = .object true
  size : blk.size = 1024
  align : blk.align = 16
  vol : VerifiedCC.Logic.blockVolFree blk = true
  shared : blk.shared = false
  cf : blockConstFree blk = true

/-- **`pool`'s block** `bp` in `m` (module documentation). -/
def PoolBlock (bp : BlockId) (m : Mem) : Prop := ∃ blk, m.blocks bp = some blk ∧ PoolOK blk

section
variable {bp : BlockId} {m m' : Mem}

theorem PoolBlock.of_blocks (h : PoolBlock bp m) (e : m'.blocks bp = m.blocks bp) : PoolBlock bp m' := by
  obtain ⟨blk, hb, hok⟩ := h; exact ⟨blk, e.trans hb, hok⟩

theorem PoolOK.isObject {blk : Block} (h : PoolOK blk) : blk.isObject = true := by
  simp [Block.isObject, h.kind]

theorem PoolOK.setBytes {blk : Block} (h : PoolOK blk) (off : Nat) (bs : List AByte) :
    PoolOK (Mem.setBytes blk off bs) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, by simpa [blockConstFree, Mem.setBytes] using h7⟩

/-- A write into the pool's block keeps it a pool. -/
theorem PoolBlock.setMem (h : PoolBlock bp m) (b : BlockId) (off : Nat) (bs : List AByte) :
    PoolBlock bp (VerifiedCC.Logic.setMem m b off bs) := by
  obtain ⟨blk, hb, hok⟩ := h
  by_cases e : bp = b
  · subst e; exact ⟨_, setMem_blocks_self hb, hok.setBytes off bs⟩
  · exact ⟨blk, by rw [setMem_blocks_ne e, hb], hok⟩

theorem PoolBlock.storeMem (h : PoolBlock bp m) (b : BlockId) (n : Nat) (v : Int) :
    PoolBlock bp (VerifiedCC.Logic.storeMem m b n v) := by
  rw [storeMem_eq_setMem]; exact h.setMem _ _ _

/-- **A slot of the pool**: a nonempty writable range of `n` bytes at
`off` within the pool's 1024 (`0 < n`, `off + n ≤ 1024`), meeting the
extent and alignment checks for a positive alignment dividing 16 and
`off` (`SlotAt`); its contents are unconstrained (a pointer slot not yet
assigned qualifies). -/
theorem PoolBlock.slot (h : PoolBlock bp m) {off n al : Nat} (hn : 0 < n) (hal : al ∣ 16) (hoff : al ∣ off)
    (hal0 : 0 < al) (hle : off + n ≤ 1024) : SlotAt m bp off n al := by
  obtain ⟨blk, hb, hok⟩ := h
  exact ⟨blk, hb, ⟨hn, hok.alive, hok.isObject, by rw [hok.size]; exact hle, .inl (by rw [hok.align]; exact hal), hoff,
    hal0, hok.vol⟩, writableBytes_of_blockConstFree (by simp [Block.isWritable, hok.kind]) hok.cf _ _⟩

theorem PoolBlock.isAlive (h : PoolBlock bp m) : m.isAlive bp := by
  obtain ⟨blk, hb, hok⟩ := h; exact ⟨blk, hb, hok.alive⟩

end

/-! ### The cells' contents -/

/-- **Cell `j` is tagged a link to `&pool[j + 1]`**: its `is_link` is 1
and its `v.next` holds the pointer `16 * (j + 1)` bytes into the pool.
That pointer is a successor cell only for `j < 63` (for `j = 63` it is
one past the end, C17 6.5.6p8, with no cell after it); `Link` itself
does not bound `j`, and the loop and `Chain` use `Links` only up to 63. -/
def Link (bp : BlockId) (m : Mem) (j : Nat) : Prop :=
  cellValAt m bp (16 * j) 4 true 4 = some 1 ∧ ptrCellAt m bp (16 * j + 8) 8 = some (.blk bp (16 * (j + 1)) .whole)

/-- **Cells `0, …, i - 1` link on.** -/
def Links (bp : BlockId) (m : Mem) (i : Nat) : Prop := ∀ j, j < i → Link bp m j

/-- **The chains `main`'s second loop sums**: cells `0, …, 62` link on,
and cell 63 has `is_link` 0 and `v.num` 42. -/
def Chain (bp : BlockId) (m : Mem) : Prop :=
  Links bp m 63 ∧ cellValAt m bp (16 * 63) 4 true 4 = some 0 ∧ cellValAt m bp (16 * 63 + 8) 8 true 8 = some 42

section
variable {bp : BlockId} {m m' : Mem}

theorem cellValAt_of_blocks (e : m'.blocks bp = m.blocks bp) (off n : Nat) (s : Bool) (al : Nat) :
    cellValAt m' bp off n s al = cellValAt m bp off n s al := by
  simp only [cellValAt, e]

theorem ptrCellAt_of_blocks' (e : m'.blocks bp = m.blocks bp) (off al : Nat) :
    ptrCellAt m' bp off al = ptrCellAt m bp off al := by
  simp only [ptrCellAt, e]

theorem Links.of_blocks {i : Nat} (h : Links bp m i) (e : m'.blocks bp = m.blocks bp) : Links bp m' i :=
  fun j hj => by
    obtain ⟨h1, h2⟩ := h j hj
    exact ⟨by rw [cellValAt_of_blocks e]; exact h1, by rw [ptrCellAt_of_blocks' e]; exact h2⟩

theorem Chain.of_blocks (h : Chain bp m) (e : m'.blocks bp = m.blocks bp) : Chain bp m' :=
  ⟨h.1.of_blocks e, by rw [cellValAt_of_blocks e]; exact h.2.1, by rw [cellValAt_of_blocks e]; exact h.2.2⟩

theorem Links.zero : Links bp m 0 := fun _ h => absurd h (Nat.not_lt_zero _)

theorem bytesOfInt_length (n : Nat) (v : Int) : ((bytesOfInt n v).map VerifiedCC.C.AByte.int).length = n := by
  simp [bytesOfInt]

/-- **A pass of `main`'s first loop**: `is_link` 1 stored into cell `i`,
then `&pool[i + 1]` into its `v.next`, links cell `i` on, the cells
before it as they were. -/
theorem Links.step {i : Nat} (h : Links bp m i) (hp : PoolBlock bp m) (hi : i < 63) :
    Links bp (VerifiedCC.Logic.setMem (VerifiedCC.Logic.setMem m bp (16 * i)
      ((bytesOfInt 4 1).map VerifiedCC.C.AByte.int)) bp (16 * i + 8) (ptrFrags (.blk bp (16 * (i + 1)) .whole)))
      (i + 1) := by
  intro j hj
  have hs₁ : SlotAt m bp (16 * i) 4 4 := hp.slot (by decide) (by decide) ⟨4 * i, by omega⟩ (by decide) (by omega)
  have hs₂ : SlotAt (VerifiedCC.Logic.setMem m bp (16 * i) ((bytesOfInt 4 1).map VerifiedCC.C.AByte.int)) bp
      (16 * i + 8) 8 8 :=
    (hp.setMem _ _ _).slot (by decide) (by decide) ⟨2 * i + 1, by omega⟩ (by decide) (by omega)
  by_cases e : j = i
  · subst e
    refine ⟨?_, ptrCellAt_storePtrMem hs₂.readAt _⟩
    rw [cellValAt_setMem_disjoint (.inl (by omega)), cellValAt_setMem_self hs₁.readAt]
    rfl
  · obtain ⟨h1, h2⟩ := h j (by omega)
    have hl := ptrFrags_length (.blk bp (16 * (i + 1)) .whole)
    refine ⟨?_, ?_⟩
    · rw [cellValAt_setMem_disjoint (.inl (by omega)), cellValAt_setMem_disjoint
        (by rw [bytesOfInt_length]; omega)]
      exact h1
    · rw [ptrCellAt_setMem_disjoint (by rw [hl]; omega), ptrCellAt_setMem_disjoint
        (by rw [bytesOfInt_length]; omega)]
      exact h2

/-- **The stores to `pool[N - 1]`**: `is_link` 0, then `v.num` 42, after
the first loop, give the chains. -/
theorem Chain.of_stores (h : Links bp m 63) (hp : PoolBlock bp m) :
    Chain bp (VerifiedCC.Logic.setMem (VerifiedCC.Logic.setMem m bp (16 * 63)
      ((bytesOfInt 4 0).map VerifiedCC.C.AByte.int)) bp (16 * 63 + 8)
      ((bytesOfInt 8 42).map VerifiedCC.C.AByte.int)) := by
  have hs₁ : SlotAt m bp (16 * 63) 4 4 := hp.slot (by decide) (by decide) ⟨4 * 63, by omega⟩ (by decide) (by omega)
  have hs₂ : SlotAt (VerifiedCC.Logic.setMem m bp (16 * 63) ((bytesOfInt 4 0).map VerifiedCC.C.AByte.int)) bp
      (16 * 63 + 8) 8 8 :=
    (hp.setMem _ _ _).slot (by decide) (by decide) ⟨2 * 63 + 1, by omega⟩ (by decide) (by omega)
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h j hj
    have hl₁ := bytesOfInt_length 4 0
    have hl₂ := bytesOfInt_length 8 42
    refine ⟨?_, ?_⟩
    · rw [cellValAt_setMem_disjoint (by rw [hl₂]; omega), cellValAt_setMem_disjoint (by rw [hl₁]; omega)]
      exact h1
    · rw [ptrCellAt_setMem_disjoint (by rw [hl₂]; omega), ptrCellAt_setMem_disjoint (by rw [hl₁]; omega)]
      exact h2
  · rw [cellValAt_setMem_disjoint (.inl (by omega)), cellValAt_setMem_self hs₁.readAt]
    rfl
  · rw [cellValAt_setMem_self hs₂.readAt]
    rfl

end

/-! ### The members' locations -/

/-- `struct cell`'s member `i`, by the unit's composite table. -/
def cellMember (i : Nat) : Member := program.composites[10]!.members[i]!
/-- `union value`'s member `i`, by the unit's composite table. -/
def valueMember (i : Nat) : Member := program.composites[11]!.members[i]!

theorem cellMember_offsets : (cellMember 0).offset = 0 ∧ (cellMember 1).offset = 8 := ⟨rfl, rfl⟩
theorem valueMember_offsets : (valueMember 0).offset = 0 ∧ (valueMember 1).offset = 0 := ⟨rfl, rfl⟩
theorem member_types : (cellMember 0).type = tI ∧ (cellMember 1).type = tValue ∧ (valueMember 0).type = tL ∧
    (valueMember 1).type = tPC := ⟨rfl, rfl, rfl, rfl⟩

section
variable {L : Linked} {a : Act} {m : Mem} {bp : BlockId} (hc : L.comps a.unit = program.composites)
include hc

theorem memberOf_cell {i : Nat} (hi : i < 2) : memberOf (L.comps a.unit) 10 i = some (cellMember i) := by
  rw [hc]; obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals rfl

theorem memberOf_value {i : Nat} (hi : i < 2) : memberOf (L.comps a.unit) 11 i = some (valueMember i) := by
  rw [hc]; obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals rfl

theorem compSize_cell : compSize (L.comps a.unit) 10 = some 16 := by rw [hc]; rfl

theorem compSize_value : compSize (L.comps a.unit) 11 = some 8 := by rw [hc]; rfl

variable {j : Nat} (hp : PoolBlock bp m) (hj : j < 64)
include hp hj

/-- `memberPtr` of `is_link` of cell `j`. -/
theorem memberPtr_isLink : memberPtr ⟨L, a⟩ m 10 0 (.blk bp (16 * j) .whole) = some (.blk bp (16 * j) .whole) := by
  obtain ⟨blk, hb, hok⟩ := hp
  exact memberPtr_blk (X := ⟨L, a⟩) (memberOf_cell hc (i := 0) (by decide)) (compSize_cell hc) (by decide) hb hok.alive hok.isObject
    (by rw [hok.size]; omega)

/-- `memberPtr` of `v` of cell `j`. -/
theorem memberPtr_v : memberPtr ⟨L, a⟩ m 10 1 (.blk bp (16 * j) .whole) = some (.blk bp (16 * j + 8) .whole) := by
  obtain ⟨blk, hb, hok⟩ := hp
  exact memberPtr_blk (X := ⟨L, a⟩) (memberOf_cell hc (i := 1) (by decide)) (compSize_cell hc) (by decide) hb hok.alive hok.isObject
    (by rw [hok.size]; omega)

/-- `memberPtr` of `num` of cell `j`'s `v`. -/
theorem memberPtr_num : memberPtr ⟨L, a⟩ m 11 0 (.blk bp (16 * j + 8) .whole) = some (.blk bp (16 * j + 8) .whole) := by
  obtain ⟨blk, hb, hok⟩ := hp
  exact memberPtr_blk (X := ⟨L, a⟩) (memberOf_value hc (i := 0) (by decide)) (compSize_value hc) (by decide) hb hok.alive hok.isObject
    (by rw [hok.size]; omega)

/-- `memberPtr` of `next` of cell `j`'s `v`. -/
theorem memberPtr_next : memberPtr ⟨L, a⟩ m 11 1 (.blk bp (16 * j + 8) .whole) = some (.blk bp (16 * j + 8) .whole) := by
  obtain ⟨blk, hb, hok⟩ := hp
  exact memberPtr_blk (X := ⟨L, a⟩) (memberOf_value hc (i := 1) (by decide)) (compSize_value hc) (by decide) hb hok.alive hok.isObject
    (by rw [hok.size]; omega)

end

end TrackerTheorems.Cells
