/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.Target
import VerifiedCC.Backend.X64.Select
import VerifiedCC.Backend.X64.Prepare
import VerifiedCC.Backend.X64.Place
import VerifiedCC.Backend.X64.Emit
import VerifiedCC.Proof.Select.Ok

/-!
# The x86-64 back end

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`). Selection, the
register allocator (`Regalloc.unit`, which renames the virtual registers
by a colouring of their interference), SSA destruction on the colours
(`Destruct.unit`, which turns block parameters into moves; the two are
`prepare`), the placement of the colours in the callee-saved registers
and spill slots (`place`, valid for every function: `place_valid`;
looked up from `placeTable`, built once per unit, since emission asks
for each function's assignment twice) and emission, as a `Backend`,
with selection's premise `Select.ShapeExtra` (decided by
`Select.ShapeExtra.check`) as its `ready`.

Owner: lane E.
-/

namespace VerifiedCC.Backend

/-- x86-64 Linux, System V ABI, non-PIC static linking (milestone 3). -/
def x64 : Backend where
  target := "x86_64-linux"
  cTarget := LeanCFrontend.Target.x86_64_linux
  Mach := X64.Mx.Unit
  Obj := X64.Obj
  ready := X64.Select.ShapeExtra.check
  select := X64.selectFor
  emit := fun o m =>
    let u := X64.prepare m
    let t := X64.placeTable u
    X64.emit o u (X64.placeFrom t)
  report := X64.Obj.withPasses

end VerifiedCC.Backend
