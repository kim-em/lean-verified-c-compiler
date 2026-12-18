/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem

/-!
# The memory invariant of the C semantics

`MInv`: every block is below `next`, live blocks have not died, and some
placement is consistent. Every memory that has it has a snapshot
(`snapOK_snapOf`, `VerifiedCC/Proof/CStep/Snap.lean`). Its preservation
by the operations of the C semantics is proved from states that meet the
semantics' state invariants, and cannot be assumed of arbitrary ones (a
return frees its scopes'
blocks with `freeAll`, which also frees a dead block again; its
preservation lemma `freeAll_pres` has the hypothesis `LiveDistinct`
that the blocks are live and distinct; `VerifiedCC/Proof/CStep/Mem.lean`), so it
holds of every state reachable from startup in a program whose units
meet `UnitsAt` (`SInvAt.star`, `VerifiedCC/Proof/Progress/Pres.lean`).
It is stated here because the function specifications assume it of an
entry memory (`CImplementsFrom`).
-/

namespace VerifiedCC.C

open Mem

/-- A well-formed memory: every block is below `next`, live blocks have
not died, and some placement is consistent. -/
structure MInv (m : Mem) : Prop where
  bounded : ∀ b, m.next ≤ b → m.blocks b = none
  died : ∀ b blk, m.blocks b = some blk → blk.alive = true → blk.died = none
  consistent : ∃ pl, Consistent m pl

end VerifiedCC.C
