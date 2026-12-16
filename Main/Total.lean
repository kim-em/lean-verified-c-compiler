/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.Compose
import VerifiedCC.Proof.Emit.TotalUnit
import VerifiedCC.Proof.Emit.Placeable
import VerifiedCC.Proof.Asm.CheckSpec

/-!
# Totality for the intake, proved

`total_of_passes` (`Main/Compose.lean`) with every premise discharged:
the lowering's totality (`Proof.Lower.total`, from the first slice,
`Bounds`, `Names` and `Typed`), linearisation's and selection's
(`Linearise.ok`, `Select.ok_of_cfgOk`), the checks after linearisation
(`lin_checks_of_slice`), and emission's (`Emit.total'`, from the asm
library's checker's specification `checkSpec`, `NamesOk'` of the
selected unit, `namesOk'_of`, and emission's checks, `unitChecks_of_lower`
with `Placeable.emitUnit_placeable`, both kept by register allocation:
`namesOk'_unit`, `Alloc.unitChecks_unit`, `Alloc.unit_ok`).
-/

namespace VerifiedCC.Main

open VerifiedCC.Compile VerifiedCC.Backend VerifiedCC.Proof.Emit

/-- **Theorem 1 (totality) for the intake**: every unit of the intake
within the first slice's bounds and names compiles. -/
theorem total_intake : TotalIntakeStatement compileObj :=
  total_of_passes (Accepted := fun p => Intake p ∧ Frontend.Bounds p ∧ Frontend.Names p)
    (CfgOk := IR.Cfg.Ok) (MxOk := X64.Mx.Unit.Ok)
    (NamesOk := fun o m => NamesOk' o m ∧
      X64.unitChecks m (X64.emitUnit o (X64.Regalloc.unit m) X64.spillAll).sections = true)
    (fun _ h => Proof.Lower.total h.1.1 h.2.1 h.2.2 h.1.2.1 h.1.2.2)
    (fun _ h => ⟨h.1.2.1, h.1.2.2⟩)
    (fun _ h => Linearise.ok h)
    (lin_checks_of_slice fun _ h => h.1.1)
    (fun _ h hx => X64.Select.Select.ok_of_cfgOk h hx)
    (fun _ _ _ ho _ hq => ⟨namesOk'_of hq ho, unitChecks_of_lower hq (Placeable.emitUnit_placeable' _ _ _)⟩)
    (fun _ _ hm hn => Emit.total' checkSpec (Proof.Alloc.unit_ok hm) (namesOk'_unit hn.1)
      (by rw [Proof.Alloc.unitChecks_unit]; exact hn.2))

/-- **The intake's decision is the totality premise**: `sourceCheck`,
which `lower` and the driver's `-fsyntax-only` both call, accepts
exactly the units of `TotalIntakeStatement` (`Intake ∧ Bounds ∧
Names`). -/
theorem sourceCheck_ok_iff (p : CFrontend.Ast.Program) :
    sourceCheck p = .ok () ↔ Intake p ∧ Frontend.Bounds p ∧ Frontend.Names p := by
  constructor
  · intro h
    obtain ⟨hr, ht, hs⟩ := Proof.Lower.sourceCheck_ok h
    unfold sourceRejections at hr
    rw [Proof.Lower.SliceCheck.isEmpty_append, Proof.Lower.SliceCheck.isEmpty_append] at hr
    exact ⟨⟨hr.1.1, ht, hs⟩, hr.1.2, hr.2⟩
  · rintro ⟨⟨h1, ht, hs⟩, h2, hn⟩
    refine Proof.Lower.sourceCheck_of ?_ ht hs
    unfold sourceRejections
    rw [Proof.Lower.SliceCheck.isEmpty_append, Proof.Lower.SliceCheck.isEmpty_append]
    exact ⟨⟨h1, h2⟩, hn⟩

end VerifiedCC.Main
