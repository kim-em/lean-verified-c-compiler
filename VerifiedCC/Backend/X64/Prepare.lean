/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Regalloc
import VerifiedCC.Backend.X64.Destruct

/-!
# The unit emission takes

`prepare`: register allocation (`Regalloc.unit`, docs/design/SSA.md,
section 5), then SSA destruction on the colours (`Destruct.unit`,
section 4). The back end emits `prepare (selectFor o g)` (`Backend.x64`).
-/

namespace VerifiedCC.Backend.X64

/-- A function allocated, then destructed. -/
def prepareFunc (f : Mx.Func) : Mx.Func := Destruct.func (Regalloc.func f)

/-- **A unit allocated, then destructed**: what emission takes. -/
def prepare (m : Mx.Unit) : Mx.Unit := { m with funcs := m.funcs.map prepareFunc }

theorem prepare_eq (m : Mx.Unit) : prepare m = Destruct.unit (Regalloc.unit m) := by
  simp only [prepare, Destruct.unit, Regalloc.unit, List.map_map]; rfl

end VerifiedCC.Backend.X64
