/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Mx
import VerifiedCC.Target.Kraken

/-!
# Register assignment

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *Register
assignment*). An assignment gives every virtual register of a function a
location. Emission is proved for every assignment satisfying
`Assignment.Valid` (lane E: two virtual registers live at the same point
have different locations; the scratch registers of emission's sequences
are never assigned), so the allocator can be replaced without touching
emission's proof.

Milestone 3 uses `spillAll`: every virtual register has its own spill
slot in the frame, and emission computes in scratch registers. It is
valid for every function. Milestone 7 adds the proved SSA-based
allocator with the same result type.

Owner: lane E.
-/

namespace VerifiedCC.Backend.X64

/-- A location: a general-purpose register the allocator may use, or a
spill slot of the frame (numbered; emission lays them out). -/
inductive Loc where
  | reg (r : Reg64)
  | spill (k : Nat)

structure Assignment where
  loc : Mx.VReg → Loc

/-- The milestone-3 allocator: one spill slot per virtual register. -/
def spillAll (_f : Mx.Func) : Assignment := ⟨fun v => .spill v.id⟩

end VerifiedCC.Backend.X64
