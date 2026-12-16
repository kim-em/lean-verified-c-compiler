/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.Target
import VerifiedCC.Backend.X64.Select
import VerifiedCC.Backend.X64.Emit
import VerifiedCC.Backend.X64.Regalloc

/-!
# The x86-64 back end

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`). Selection, the
register allocator (`Regalloc.unit`: liveness, colouring and renaming,
docs/design/SSA.md section 5) and emission, as a `Backend`. Emission
places colour `k` in spill slot `k` (`spillAll` of the renamed unit)
until it is proved for register locations (docs/design/SSA.md, 5.6).

Owner: lane E.
-/

namespace VerifiedCC.Backend

/-- x86-64 Linux, System V ABI, non-PIC static linking (milestone 3). -/
def x64 : Backend where
  target := "x86_64-linux"
  Mach := X64.Mx.Unit
  Obj := X64.Obj
  select := X64.select
  emit := fun o m => X64.emit o (X64.Regalloc.unit m) X64.spillAll

end VerifiedCC.Backend
