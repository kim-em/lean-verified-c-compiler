/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.Target
import VerifiedCC.Backend.X64.Select
import VerifiedCC.Backend.X64.Prepare
import VerifiedCC.Backend.X64.Place
import VerifiedCC.Backend.X64.Emit

/-!
# The x86-64 back end

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`). Selection, the
register allocator (`Regalloc.unit`, which renames the virtual registers
by a colouring of their interference), SSA destruction on the colours
(`Destruct.unit`, which turns block parameters into moves; the two are
`prepare`), the placement of the colours in the callee-saved registers
and spill slots (`place`, valid for every function: `place_valid`) and
emission, as a `Backend`.

Owner: lane E.
-/

namespace VerifiedCC.Backend

/-- x86-64 Linux, System V ABI, non-PIC static linking (milestone 3). -/
def x64 : Backend where
  target := "x86_64-linux"
  Mach := X64.Mx.Unit
  Obj := X64.Obj
  select := X64.select
  emit := fun o m => X64.emit o (X64.prepare m) X64.place

end VerifiedCC.Backend
