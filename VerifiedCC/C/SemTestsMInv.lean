/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.MInv
import VerifiedCC.C.SemTests

/-!
# Tests: the memory invariant `MInv`, clause by clause

`MInv` is a premise of `CImplementsFrom` (VerifiedCCSpec/C/CallSpec.lean);
`SemTestsCallSpec` tests the use of the premise. This module tests each
clause on its own, with a memory that meets the other two: `MInv.bounded` by `bnd_not_minv` (a live block at `next`),
`MInv.died` by `died_not_minv` (a live block with a recorded death, so
`Consistent` lets it overlap a block born at that time) and
`MInv.consistent` by `cons_not_minv` (two live blocks recorded at one
address). The module depends on no proof that uses `MInv` (it imports
the definitions and the shared fixtures of `VerifiedCC.C.SemTests`,
whose `consistent_one` `bnd_consistent` uses), so a mutation of `MInv`
is checked here without them; `SemTestsCallSpec` tests the premise's
use.

For the mutants, see docs/design/MUTATIONS.md.
-/

namespace VerifiedCC.C.SemTestsMInv

open VerifiedCC.C SemTests

/-- A one-block memory whose `next` is 0 although block 0 exists: the
next allocation would reuse block 0's identifier and overwrite the live
block. -/
def bndMem : Mem := { mem1 (blk0 .untyped 1 1 (.function (some 0) "h") .unit (some 64) true) with next := 0 }

/-- `bndMem`'s live block has not died. -/
theorem bnd_died : ∀ b blk, bndMem.blocks b = some blk → blk.alive = true → blk.died = none := by
  intro b blk hb _
  by_cases h0 : b = 0
  · subst h0; simp [bndMem, mem1] at hb; subst hb; rfl
  · simp [bndMem, mem1, h0] at hb

/-- `bndMem` has a consistent placement: block 0 at 64. -/
theorem bnd_consistent : ∃ pl, Mem.Consistent bndMem pl :=
  ⟨_, consistent_one _ 64 (by simp [blk0]) (by decide) (by simp [blk0, Mem.addrBound]) (by simp [blk0])⟩

/-- **`MInv.bounded` rejects a live block at `next`**: `bndMem` meets
`MInv`'s other clauses (`bnd_died`, `bnd_consistent`) but is not well
formed. -/
theorem bnd_not_minv : ¬ MInv bndMem := fun hw => by
  have h := hw.bounded 0 (Nat.le_refl _)
  simp [bndMem, mem1] at h

/-- A one-block memory whose `next` is 0 although block 0 exists, dead:
the next allocation would reuse the dead block's identifier, and a
pointer still carrying it would point to the new block. -/
def dbndMem : Mem := { mem1 { blk0 fxChar 1 1 (.object true) .unit (some 64) true with alive := false } with next := 0 }

/-- `dbndMem` has a consistent placement: block 0 at 64. -/
theorem dbnd_consistent : ∃ pl, Mem.Consistent dbndMem pl :=
  ⟨_, consistent_one _ 64 (by simp [blk0]) (by decide) (by simp [blk0, Mem.addrBound]) (by simp [blk0])⟩

/-- **`MInv.bounded` rejects a dead block at `next`** too: `dbndMem`
meets `died` (it has no live block) and `consistent` (`dbnd_consistent`). -/
theorem dbnd_not_minv : ¬ MInv dbndMem := fun hw => by
  have h := hw.bounded 0 (Nat.le_refl _)
  simp [dbndMem, mem1] at h

/-- A memory whose `next` is 0, slot 0 empty, and a live block at 1: the
second allocation would reuse block 1's identifier. -/
def gapMem : Mem :=
  { mem1 (blk0 fxChar 1 1 (.object true) .unit (some 64) true) with
    blocks := fun b => if b = 1 then some (blk0 fxChar 1 1 (.object true) .unit (some 64) true) else none, next := 0 }

/-- `gapMem`'s live block has not died. -/
theorem gap_died : ∀ b blk, gapMem.blocks b = some blk → blk.alive = true → blk.died = none := by
  intro b blk hb _
  by_cases h1 : b = 1
  · subst h1; simp [gapMem] at hb; subst hb; rfl
  · simp [gapMem, h1] at hb

/-- `gapMem` has a consistent placement: block 1 at 64. -/
theorem gap_consistent : ∃ pl, Mem.Consistent gapMem pl := by
  refine ⟨fun _ => 64, fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by simp [gapMem, mem1] at hc⟩
  · by_cases h1 : b = 1
    · subst h1; simp [gapMem] at hb; subst hb; simp [blk0, Block.Fits, Mem.addrBound]
    · simp [gapMem, h1] at hb
  · by_cases h1 : b = 1
    · subst h1
      have : b' = 1 := Classical.byContradiction fun h => by simp [gapMem, h] at hb'
      exact absurd this.symm hne
    · simp [gapMem, h1] at hb

/-- **`MInv.bounded` rejects a block above `next`**, not only at it:
`gapMem` meets `died` (`gap_died`) and `consistent` (`gap_consistent`),
and its slot `next` is empty. -/
theorem gap_not_minv : ¬ MInv gapMem := fun hw => by
  have h := hw.bounded 1 (Nat.zero_le _)
  simp [gapMem] at h

/-- Two live shared bytes recorded at 128: block 0, whose recorded death
is at time 1 although it is live, and block 1, born at 1. -/
def diedA : Block := { blk0 fxChar 1 1 (.object true) .unit (some 128) true with died := some 1 }
def diedB : Block := { blk0 fxChar 1 1 (.object true) .unit (some 128) true with born := 1 }

def twoMem (a b : Block) : Mem :=
  { blocks := fun x => if x = 0 then some a else if x = 1 then some b else none, next := 2, clock := 2, retMasks := [], handoffViews := [],
    ambRep := id, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

theorem twoMem_block {a b : Block} {x : BlockId} {blk : Block} (h : (twoMem a b).blocks x = some blk) :
    (x = 0 ∧ blk = a) ∨ (x = 1 ∧ blk = b) := by
  by_cases h0 : x = 0
  · subst h0; simp [twoMem] at h; exact .inl ⟨rfl, h.symm⟩
  · by_cases h1 : x = 1
    · subst h1; simp [twoMem] at h; exact .inr ⟨rfl, h.symm⟩
    · simp [twoMem, h0, h1] at h

theorem twoMem_bounded (a b : Block) : ∀ x, (twoMem a b).next ≤ x → (twoMem a b).blocks x = none := by
  intro x hx
  have h0 : x ≠ 0 := by rintro rfl; simp [twoMem] at hx
  have h1 : x ≠ 1 := by rintro rfl; simp [twoMem] at hx
  simp [twoMem, h0, h1]

/-- `twoMem diedA diedB` has a consistent placement, both at 128: their
recorded lifetimes do not overlap. -/
theorem died_consistent : ∃ pl, Mem.Consistent (twoMem diedA diedB) pl := by
  refine ⟨fun _ => 128, fun x blk hb => ?_, fun x x' blk blk' hne hb hb' h₁ h₂ => ?_, fun c hc => by simp [twoMem] at hc⟩
  · rcases twoMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [diedA, diedB, blk0, Block.Fits, Mem.addrBound]
  · rcases twoMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases twoMem_block hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · simp [Mem.lifetimesOverlap, diedA, diedB, blk0] at h₂
    · simp [Mem.lifetimesOverlap, diedA, diedB, blk0] at h₁
    · exact absurd rfl hne

/-- **`MInv.died` rejects a live block with a recorded death**:
`twoMem diedA diedB` meets `bounded` and `consistent`
(`died_consistent`), so its two live shared bytes share 128. -/
theorem died_not_minv : ¬ MInv (twoMem diedA diedB) := fun hw => by
  have h := hw.died 0 diedA (by simp [twoMem]) rfl
  simp [diedA] at h

/-- Two live shared bytes recorded at 128, neither dead. -/
def consA : Block := blk0 fxChar 1 1 (.object true) .unit (some 128) true

/-- `twoMem consA consA` has no recorded death. -/
theorem cons_died : ∀ x blk, (twoMem consA consA).blocks x = some blk → blk.alive = true → blk.died = none := by
  intro x blk hb _
  rcases twoMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- **`MInv.consistent` rejects two live blocks recorded at one
address**: `twoMem consA consA` meets `bounded` (`twoMem_bounded`) and
`died` (`cons_died`). -/
theorem cons_not_minv : ¬ MInv (twoMem consA consA) := fun hw => by
  obtain ⟨pl, hpl, hdis, -⟩ := hw.consistent
  have h0 := (hpl 0 consA (by simp [twoMem])).2.2.2 128 rfl
  have h1 := (hpl 1 consA (by simp [twoMem])).2.2.2 128 rfl
  have := hdis 0 1 consA consA (by decide) (by simp [twoMem]) (by simp [twoMem]) trivial trivial
  simp [consA, blk0] at this
  omega

/-- One live block recorded at 64, with a recorded comparison saying its
start is the address 65. -/
def conMem : Mem :=
  { mem1 (blk0 fxChar 1 1 (.object true) .unit (some 64) true) with
    constraints := [{ p := .blk 0 0 .whole, q := .addr 65, eq := true }] }

/-- `conMem`'s block, placed alone at 64, fits and is disjoint from every
other block: only the recorded comparison fails. -/
theorem con_place : ∃ pl, Mem.Consistent { conMem with constraints := [] } pl :=
  ⟨_, consistent_one _ 64 (by simp [blk0]) (by decide) (by simp [blk0, Mem.addrBound]) (by simp [blk0])⟩

/-- **`MInv.consistent` checks the recorded comparisons**: `conMem` has
a placement and no overlap (`con_place`), is below `next` and has no
recorded death, but no placement agrees with its comparison. -/
theorem con_not_minv : ¬ MInv conMem := fun hw => by
  obtain ⟨pl, hpl, -, hc⟩ := hw.consistent
  have h0 := (hpl 0 (blk0 fxChar 1 1 (.object true) .unit (some 64) true) (by simp [conMem, mem1])).2.2.2 64 rfl
  have := hc ⟨.blk 0 0 .whole, .addr 65, true⟩ (by simp [conMem])
  simp [Mem.locOf, h0] at this

end VerifiedCC.C.SemTestsMInv
