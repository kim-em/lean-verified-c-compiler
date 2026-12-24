/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.Compose
import Main.Links
import VerifiedCC.Proof.Emit.TotalUnit
import VerifiedCC.Proof.Destruct.Names
import VerifiedCC.Proof.Emit.Placeable
import VerifiedCC.Proof.Asm.CheckSpec

/-!
# Totality for the intake, proved

`total_of_passes` (`Main/Compose.lean`) with every premise discharged:
the lowering's totality (`Proof.Lower.total`, from the first slice,
`Bounds`, `Names`, `Typed` and `Scoped`), the middle end's and selection's
(`middleAt_cfgOk`: `Linearise.ok`, `Ssa.ssa_ok` and `Opt.run_pre`;
`Select.ok_of_cfgOk`), the
checks after the middle end (`lin_checks_of_slice`, with
`Ssa.ssa_shapeExtra`, `Ssa.ssa_progExtra` and the x86-64 pass list's
`Opt.X64Keeps`, `Opt.middleAt_x64`), and emission's (`Emit.total'`, from the asm
library's checker's specification, proved here for the pinned checker
(`checkSpec`, `Proof/Asm/CheckSpec.lean`), `NamesOk'` of the
selected unit (`X64.selectFor o`, with the level's rules `X64.rulesFor o`
and compare-and-branch mode `X64.cmpBrFor o`; the supporting lemmas over
`selectWith opt cb` hold for any rule list and either mode), `namesOk'_of`, and emission's checks, `unitChecks_of_lower`,
both kept by register allocation and SSA destruction:
`Destruct.namesOk'_prepare`, `Destruct.unitChecks_prepare` (for a fixed
list of sections: here the prepared unit's emitted sections, whose
placeability `Placeable.emitUnit_placeable'` gives), `Destruct.prepare_ok`,
and the interim absence of dynamic-stack instructions, `Emit.NoDynForms`:
selection makes none, `noDynForms_of_lower`, and preparation adds none,
`Destruct.noDynForms_prepare`). The statement's
link conjunct follows from the first (`Links.total_of_compiles`: the
compiled objects of linked units link, `Main/Links.lean`).

The proofs read the units after the passes of each unit's level
(`middleAt o q`) through the contract only (docs/design/OPT.md, section
2.4), so totality holds for any schedule whose passes meet it and
x86-64's `Opt.X64Keeps`: `Opt.run_pre` (`Pre`, so `Cfg.Ok` and
`ProgCommon`'s call and return typing), `Opt.run_refs` (no reference is
added, so emission's facts on the bodies, stated over `Opt.Refs`,
`Proof.Emit.KeyGood`, carry over: `Proof.Emit.post_good`),
`Opt.X64Keeps` (`ShapeExtra` and `progExtra` of the output), and
placeability of every emitted unit (`Placeable.emitUnit_placeable'`).
-/

-- Totality is generic in the schedule: no proof here may unfold it.
attribute [local irreducible] VerifiedCC.Compile.Opt.schedule

namespace VerifiedCC.Main

open VerifiedCC.Compile VerifiedCC.Backend VerifiedCC.Proof.Emit

-- atom: removed by A3-ii (the `Emit.NoAtomForms` premise)
/-- **Theorem 1 (totality) for the intake**: every unit of the intake
within the first slice's bounds and names compiles, under options
satisfying `Opts.TagOk`, and the objects of such units, each of a tag
satisfying `Opts.TagOk` and the tags distinct, that link as C units,
link with any
foreign components fit for them (`ForeignFor`) at any placement satisfying `Placed` (`VerifiedCCSpec/Correctness.lean`: a base for each
section, every two pieces `Apart`, each ending at most at `2 ^ 47`). Proved for any
schedule whose passes meet the contract and `Opt.X64Keeps`
(docs/design/OPT.md, section 2.4). -/
theorem total_intake : TotalIntakeStatement compileObj :=
  Links.total_of_compiles <| total_of_passes (Accepted := fun p => Intake p ∧ Frontend.Bounds p ∧ Frontend.Names p)
    (CfgOk := IR.Cfg.Ok) (MxOk := X64.Mx.Unit.Ok)
    (NamesOk := fun o m => NamesOk' o m ∧
      X64.unitChecks m (X64.emitUnit o (X64.prepare m) X64.place).sections = true ∧ X64.Emit.NoDynForms m ∧
        X64.Emit.NoAtomForms m)
    (fun _ h => Proof.Lower.total h.1.1 h.2.1 h.2.2 h.1.2.1 h.1.2.2)
    (fun _ h => ⟨h.1.2.1, h.1.2.2⟩)
    (fun _ _ h hx => middleAt_cfgOk h hx)
    (lin_checks_of_slice fun _ h => h.1.1)
    (fun _ _ h hx => X64.Select.Select.ok_of_cfgOk h hx)
    (fun _ _ _ ho _ hq => ⟨namesOk'_of hq ho, unitChecks_of_lower hq (vaFix_of_lower hq) (Placeable.emitUnit_placeable' _ _ _),
      noDynForms_of_lower hq, noAtomForms_of_lower hq⟩)
    (fun _ _ hm hn => Emit.total' checkSpec (Proof.Destruct.prepare_ok hm) (Proof.Destruct.namesOk'_prepare hn.1)
      (Proof.Destruct.unitChecks_prepare hn.2.1) (Proof.Destruct.noDynForms_prepare hn.2.2.1)
      (Proof.Destruct.noAtomForms_prepare hn.2.2.2))

/-- **The intake's decision is the totality premise**: `sourceCheck`,
which `lower` and the driver's `-fsyntax-only` both call, accepts
exactly the units of `TotalIntakeStatement` (`Intake ∧ Bounds ∧
Names`). -/
theorem sourceCheck_ok_iff (p : LeanCFrontend.Ast.Program) :
    sourceCheck p = .ok () ↔ Intake p ∧ Frontend.Bounds p ∧ Frontend.Names p := by
  constructor
  · intro h
    obtain ⟨hr, ht, hs⟩ := Proof.Lower.sourceCheck_ok h
    unfold sourceRejections at hr
    rw [Proof.Lower.SliceCheck.isEmpty_append, Proof.Lower.SliceCheck.isEmpty_append] at hr
    exact ⟨⟨hr.1.1, ht, hs⟩, hr.1.2, hr.2⟩
  · rintro ⟨⟨h1, ht, hs⟩, h2, hn⟩
    refine Proof.Lower.sourceCheckAt_of (fl := true) ?_ ht hs
    unfold Proof.Lower.sourceRejectionsAt
    rw [Proof.Lower.SliceCheck.isEmpty_append, Proof.Lower.SliceCheck.isEmpty_append]
    exact ⟨⟨h1, h2⟩, hn⟩

/-- **A compiled unit passed the intake**: `compileObj` lowers first, and
the lowering refuses a unit `sourceCheck` does not accept, so a unit
that compiles satisfies the totality premise's source predicates,
`Intake ∧ Bounds ∧ Names` (not the tag premise), among them `Intake`, the
premise of Theorem 2' (`NoStuckStatement`; Theorem 2' is proved for any
schedule meeting the contract, and totality for any meeting the contract
and x86-64's `Opt.X64Keeps`: docs/design/OPT.md, section 2.4).
docs/LVCC-COMPILE.md cites it:
the unit a `lean-cc -c` object was compiled from passed the intake. -/
theorem sourceCheck_of_compileObj {o : Opts} {p : LeanCFrontend.Ast.Program} {obj : Backend.X64.Object}
    (h : compileObj o p = .ok obj) : sourceCheck p = .ok () := by
  unfold compileObj compileUnit compileWith compileWithPasses lower at h
  cases hs : sourceCheck p with
  | ok u => cases u; rfl
  | error e => simp [hs] at h; cases h

/-- A unit that compiles satisfies `Intake`, `Bounds` and `Names`
(`sourceCheck_of_compileObj`, `sourceCheck_ok_iff`). -/
theorem intake_of_compileObj {o : Opts} {p : LeanCFrontend.Ast.Program} {obj : Backend.X64.Object}
    (h : compileObj o p = .ok obj) : Intake p ∧ Frontend.Bounds p ∧ Frontend.Names p :=
  (sourceCheck_ok_iff p).1 (sourceCheck_of_compileObj h)

end VerifiedCC.Main
