/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.MInv
import VerifiedCC.C.SemTests

/-!
# Tests: the memory invariant `MInv`, clause by clause

`MInv` is a premise of `CImplementsFrom` (VerifiedCCSpec/C/CallSpec.lean);
its other clauses are tested there, through the function specifications.
This module tests `MInv.bounded` on its own: `bnd_not_minv`, a memory
that meets the other clauses (`bnd_died`, `bnd_consistent`) and has a
live block at its `next`. The module imports only the definitions, so a
mutation of `MInv` is checked here without the proofs that use it.

For the mutants, see docs/design/MUTATIONS.md.
-/

namespace VerifiedCC.C.SemTestsMInv

open VerifiedCC.C SemTests

/-- A one-block memory whose `next` is 0 although block 0 exists: the
next allocation would reuse block 0's identifier and overwrite the live
block. -/
def bndMem : Mem := { mem1 (blk0 1 1 (.function (some 0) "h") .unit (some 64) true) with next := 0 }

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

end VerifiedCC.C.SemTestsMInv
