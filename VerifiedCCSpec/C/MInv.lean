/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem

/-!
# The memory invariant of the C semantics

`MInv`: every block is below `next`, live blocks have not died, and some
placement is consistent. Every operation of the C semantics keeps it
(`VerifiedCC/Proof/CStep/Mem.lean`), so every memory reachable from
startup has it. It is stated here because the function specifications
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
