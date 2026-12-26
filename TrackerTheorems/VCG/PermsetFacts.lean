/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Changes
import TrackerTheorems.VCG.Arrays
import VerifiedCCLogic.ConstFree

/-!
# Cells written from nothing, for nautil.c's `permset`

`Changes.lean`'s `CellsAt` describes cells that hold integers; `permset`
first clears its result's words (`EMPTYSET0`, `*set2 = 0`), cells that may
hold anything. The facts here:

* `Writable m b sz`: block `b` is a writable object whose type has no
  `const` and no `volatile` part (lvcc-nauty-proofs' proposed v14
  `WritableAt`, for one block): its bytes may be written
  (`writableBytes_of_blockConstFree`) and its cells read (`blockVolFree`),
  what a store into a block outside the frame asks (`AsgL.slot`) beyond
  `LiveAt`. `sz` is unused; it names the bytes the proof writes.
* `slotAt_of_live`: such a block, live and placed, has a slot at each
  aligned offset.
* `CellsAt.nil`, `CellsAt.cons`: no cells; one more written just below.
* `CellsAt.intsAt`: the cells as `Arrays.lean`'s `IntsAt`, which `c_val`'s
  indexing lemmas read.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic

/-- Block `b` is a writable object with no `const` and no `volatile` part
(module documentation). -/
def Writable (m : Mem) (b : BlockId) (_sz : Nat) : Prop :=
  ∀ blk, m.blocks b = some blk → blk.kind = .object true ∧ blockConstFree blk = true ∧ blockVolFree blk = true

section
variable {m M : Mem} {b b' : BlockId} {sz : Nat}

theorem Writable.of_blocks (h : Writable m b sz) (he : M.blocks b = m.blocks b) : Writable M b sz := by
  intro blk hb; exact h blk (he ▸ hb)

theorem Writable.setMem (h : Writable m b sz) (off : Nat) (v : List AByte) :
    Writable (VerifiedCC.Logic.setMem m b' off v) b sz := by
  by_cases e : b = b'
  · subst e
    intro blk' hb'
    cases hb : m.blocks b with
    | none => rw [setMem_none hb] at hb'; simp_all
    | some blk =>
      rw [setMem_blocks_self hb] at hb'; cases hb'
      obtain ⟨h1, h2, h3⟩ := h blk hb
      exact ⟨by simpa [Mem.setBytes] using h1, by simpa [Mem.setBytes, blockConstFree] using h2,
        by simpa [Mem.setBytes, blockVolFree] using h3⟩
  · exact h.of_blocks (setMem_blocks_ne e)

theorem Writable.mono {sz' : Nat} (h : Writable m b sz) (_hs : sz' ≤ sz) : Writable m b sz' := h

/-- A writable block's bytes may be written. -/
theorem Writable.bytes (h : Writable m b sz) {blk : Block} (hb : m.blocks b = some blk) (off n : Nat) :
    blk.WritableBytes off n := by
  obtain ⟨h1, h2, -⟩ := h blk hb
  exact writableBytes_of_blockConstFree (by simp [Block.isWritable, h1]) h2 off n

/-- **A slot at an aligned offset** of a live, placed, writable block. -/
theorem slotAt_of_live {w : Nat} (hw : 0 < w) (hL : LiveAt m b sz w) (hW : Writable m b sz) {o : Nat}
    (ho : o + w ≤ sz) (ha : w ∣ o) : SlotAt m b o w w := by
  obtain ⟨blk, hb, h1, h2, h3, h4⟩ := hL
  exact ⟨blk, hb, ⟨hw, h1, h2, by omega, h4, ha, hw, (hW blk hb).2.2⟩, hW.bytes hb o w⟩

/-- **No cells.** -/
theorem CellsAt.nil {off w : Nat} {sg : Bool} (h : LiveAt m b off w) : CellsAt m b off w sg [] :=
  ⟨by simpa using h, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

/-- **One more cell, written just below the cells** of a writable block. -/
theorem CellsAt.cons {o w : Nat} {sg : Bool} {cs : List Int} (hw : 0 < w) (h : CellsAt m b (o + w) w sg cs)
    (hW : Writable m b (o + w + w * cs.length)) (ha : w ∣ o) (x : Int) :
    CellsAt (VerifiedCC.Logic.setMem m b o ((bytesOfInt w x).map AByte.int)) b o w sg (wrapInt sg w x :: cs) := by
  have hsl := slotAt_of_live hw h.1 hW (o := o) (by omega) ha
  have hl : ((bytesOfInt w x).map AByte.int).length = w := by simp [bytesOfInt]
  refine ⟨?_, fun i hi => ?_⟩
  · have e : o + w * (wrapInt sg w x :: cs).length = o + w + w * cs.length := by
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; omega
    rw [e]; exact h.1.setMem
  · cases i with
    | zero => simpa using cellValAt_setMem_self hsl.readAt (s := sg) x
    | succ i =>
      have hi' : i < cs.length := by simpa using hi
      have hc := h.2 i hi'
      have e : o + w * (i + 1) = o + w + w * i := by rw [Nat.mul_add, Nat.mul_one]; omega
      simp only [List.getElem_cons_succ, e]
      rw [cellValAt_setMem_disjoint (by rw [hl]; omega)]
      exact hc

/-- **A slot at a cell** of a writable block. -/
theorem CellsAt.slotAt {o w : Nat} {sg : Bool} {cs : List Int} (h : CellsAt m b o w sg cs) (hW : Writable m b sz)
    (hsz : o + w * cs.length ≤ sz) (hw : 0 < w) (ha : w ∣ o) {i : Nat} (hi : i < cs.length) :
    SlotAt m b (o + w * i) w w := by
  have hle : w * i + w ≤ w * cs.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  exact slotAt_of_live hw h.1 (hW.mono hsz) (by omega) (Nat.dvd_add ha (Nat.dvd_mul_right w i))

/-- **The cells as an `IntsAt`**, the block below `next`. -/
theorem CellsAt.intsAt {off w : Nat} {sg : Bool} {cs : List Int} (h : CellsAt m b off w sg cs) (hlt : b < m.next) :
    IntsAt m b off w sg cs.length (fun i => cs.getD i 0) := by
  obtain ⟨⟨blk, hb, h1, h2, h3, -⟩, hc⟩ := h
  exact ⟨hlt, ⟨blk, hb, h1, h2, h3⟩, fun i hi => by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hc i hi⟩

/-- A live block of a consistent memory is below its `next`. -/
theorem LiveAt.lt_next {al : Nat} (hok : MInv m) (h : LiveAt m b sz al) : b < m.next := by
  obtain ⟨blk, hb, -⟩ := h
  exact Nat.lt_of_not_le fun hle => by rw [hok.bounded b hle] at hb; cases hb

/-- Cells of the frame's entry memory, below its `next`, read in the frame's memory. -/
theorem CellsAt.chain {sc : List (BlockId × Nat)} {off w : Nat} {sg : Bool} {cs : List Int} (h : CellsAt m b off w sg cs)
    (hc : Chain m sc M) (hb : b < m.next) : CellsAt M b off w sg cs :=
  h.of_blocks (hc.blocks_lt hb)

end

end VerifiedCC.Logic.VCG
