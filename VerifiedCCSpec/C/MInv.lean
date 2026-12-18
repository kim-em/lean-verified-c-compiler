/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem

/-!
# The memory invariant of the C semantics

`MInv`: every block is below `next`, live blocks have not died, and some
placement is consistent. The operations of the C semantics keep it
from states that meet the semantics' state invariants (a return frees
its scopes' blocks only when they are live and distinct, `freeAll_pres`
and `LiveDistinct`; `VerifiedCC/Proof/CStep/Mem.lean`), so every memory
reachable from startup has it. It is stated here because the function specifications
assume it of an entry memory (`CImplementsFrom`).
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
