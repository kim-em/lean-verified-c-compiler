/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Lower
import VerifiedCC.Compile.Linearise
import VerifiedCC.Compile.Ssa
import VerifiedCC.Compile.Prune
import VerifiedCC.Compile.Opt.Schedule
import VerifiedCC.Backend.Target
import VerifiedCCSpec.Frontend.Scoped

/-!
# The compiler: one translation unit

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *The pipeline*).

```
LeanCFrontend.Ast.Program ──lowerFor B.cTarget──▶ Lc.Unit ──linearise──▶ Cfg.Unit ──prune──▶ Cfg.Unit ──ssa──▶ Cfg.Unit
  ──Opt.run o──▶ Cfg.Unit ──prune──▶ Cfg.Unit ──B.select──▶ B.Mach ──B.emit──▶ B.Obj ──B.report──▶ B.Obj   (B : Backend)
```

**The prunes** (milestone 9, docs/design/VLA.md section 4.3,
`Cfg.prune`): after linearisation and after the middle end's passes, the
blocks of each dynamic function that no path from its entry reaches are
removed, so that the dynamic slots' check after the middle end
(`DynOk.checkUnit`, the last of `checkLinearised`'s three) sees a unit on
which it decides `Cfg.DynOk`: `DynOk.checkUnit` decides it of a
well-formed (`Cfg.Ok`) unit whose dynamic functions have all their
blocks reachable (`DynOk.checkUnit_iff`), and rejects a dynamic function
with an unreached block. `checkLinearised` as a whole is not that
decision (its earlier checks, `B.ready` and `progExtra`, can fail on a
`Cfg.DynOk` unit, x86-64's `ready` on any dynamic one), and it expects
its caller to have pruned: on an unpruned dynamic unit it can report the
discipline's error of a unit that satisfies `Cfg.DynOk`
(`DynOkTests.unreached_dynOk`). A unit with no dynamic function is
returned unchanged (`Proof.Prune.prune_static`).

The middle end (`middle`) is linearisation, the prune, and SSA
construction (docs/design/SSA.md); at options `o` it is followed by the
passes of `o`'s level and the second prune (`middleAt`, `Opt.run`;
docs/design/OPT.md), whose outcome counts the object carries
(`Backend.report`; for x86-64, `X64.Obj.passes`).

This module takes the back end as a parameter and imports none: no
module it imports, directly or not, is a back end's or a target
instance's (milestone 13, R0; docs/design/AARCH64.md;
`Compile/NeutralTests.lean` checks it). It lowers at the back end's
C-level target (`lowerFor B.cTarget`, R3), but is not yet
target-neutral: the intake requires x86-64 Linux's recorded target
name, and `checkLowered`'s typing facts are x86-64's (S2). The x86-64
instance (`compileUnit`, `compileBare` and `compileObj`, the function
both main theorems are about, with their lemmas) is in
`Compile/X64.lean`, where `lowerFor x64.cTarget` is `lower`
(`Proof.Lower.lowerFor_x86_64`). In that instance only the lowering
rejects (on the named source predicates): x86-64 emission's errors are internal ones, proved
unreachable under the totality premises (below; among them the unit
tag's, `Opts.TagOk`); another back end's `emit` could return any error.

**Checks between passes.** Each is decidable, and an internal error if it
fails, so that correctness may assume it and totality owes it (PLAN.md,
*Failure census*):

* after the lowering (`lowerFor`), the unit's facts the proofs rely on beyond the slice:
  `Frontend.Typed` (the lowering's correctness and progress) and
  `Proof.Progress.Scoped` (progress, `C.progress`). Lane A's lowering
  (`sourceCheck`, before it lowers) checks both already; checking them
  here too is redundant, but keeps the premise of the composition
  independent of the lowering's own checks;
* after the lowering, the lowered unit is well formed (`Lc.Ok`, the premise of
  `Linearise.correct`; for the x86-64 specialisation, `lower`,
  `Lower.total` proves it);
* after the middle end (`linearise`, then `ssa`, then the passes of the
  unit's level, `middleAt`), the back end's premise on its output
  (`Backend.ready`; for x86-64, lane D's `ShapeExtra`, decided by
  `ShapeExtra.check`, `Proof/Select/Ok.lean`, the premise of
  `Select.correct` beyond `Cfg.Ok`); and the facts the memory bridge
  takes beyond `Cfg.Ok` (`progExtra`, which with `Cfg.Ok` and the
  absence of milestone 9's dynamic allocation forms, `Bridge.StaticProg`, which the
  pipeline has from `ShapeExtra`, gives lane C's `Bridge.ProgOk`,
  `Main.progOk_of_pipeline`; `progExtra` also gives the slot
  alignment `FrameLayout.WF` needs, which `ProgOk` does not ask): every
  slot of positive size and of an alignment dividing 16 (the frame base
  is 16-byte aligned, so emission can align no slot more:
  `FrameLayout.WF`), every call agreeing with its signature, every
  returned value of the function's result type; and the dynamic slots'
  discipline (`Cfg.DynOk`, decided by `DynOk.checkUnit` on a `Cfg.Ok`
  unit whose dynamic functions have `AllReach`, `DynOk.checkUnit_iff`,
  which the prune establishes, `Proof.Prune.checkUnit_prune_iff`; a
  static unit passes by its fast path). Linearisation keeps the
  instructions and returns of an `Lc.Ok` unit, whose `Stmt.check` asks
  the calls' agreement with their signatures and the returned values'
  types, so
  totality owes `progExtra` from `Lc.Ok` and the lowering's slot sizes
  and alignments (each parameter's and local's alignment positive and dividing 16, from
  `Typed`: `Proof.Lower.var_facts`, `CStep.localAlign_ok`; a slot of the
  right size with alignment 32 fails, PipelineTests.lean), and
  `ShapeExtra` from the lowering (`Main.total_of_passes`); SSA
  construction keeps both (`Proof.Ssa.ssa_shapeExtra`,
  `Proof.Ssa.ssa_progExtra`);
* emission's internal error branches (for x86-64: the unit checks,
  `unitChecks`, the asm library's checker, `Program.check`, and the
  defensive duplicate-definition guard, `nodupB`; all proved to pass,
  docs/COMPLETENESS.md, rows 4, 5 and 5a). Milestones 7 and 8 insert `Cfg.Unit → Cfg.Unit`
passes between `linearise` and `B.select` (SSA construction, here, and
optimisations, each returning its input unchanged on "no change"), and
replace the allocator inside `B.emit`.

The passes are the lanes' own: lane A's `lowerFor` (for x86-64, `lower`, the specialisation its proofs are about), lane B's `linearise`,
lane D's `X64.selectFor` (with the optional rules of the unit's options,
`X64.rulesFor`) and lane E's `X64.emit` after `X64.prepare`
(the allocator `X64.Regalloc.unit`, then SSA destruction
`X64.Destruct.unit`), with the placement `X64.place` of the prepared
unit's colours (looked up from `X64.placeTable`, built once per unit).

Owner: lane G.
-/

namespace VerifiedCC.Compile

open VerifiedCC.Backend

/-- The checks after lowering (see the module documentation): the unit
has the facts `Typed` and `Scoped`, and its lowering is `Lc.Ok`. -/
def checkLowered (p : LeanCFrontend.Ast.Program) (lc : IR.Lc.Unit) : Except CompileError Unit :=
  if Frontend.Typed.check p && Proof.Progress.Scoped.check p then
    if lc.check then .ok () else .error (.internal "pipeline" "the lowered unit is not Lc.Ok")
  else .error (.internal "pipeline" "the unit does not have the facts of Typed and Scoped")

/-- A returned value has the function's result type (lane C's
`Bridge.RetTyped`, decided). -/
def retTypedB (fn : IR.Cfg.Func) : IR.Cfg.Term → Bool
  | .ret (some e) _ => decide (some e.1 = fn.sig.ret)
  | _ => true

/-- A call agrees with its signature (lane C's `Bridge.CallTyped`,
decided: `Lc`'s `Instr.sigOk`). -/
def callTypedB : IR.Cfg.Inst → Bool
  | .op i => i.sigOk
  | _ => true

/-- The facts the memory bridge takes of a linearised unit beyond
`Cfg.Ok` (lane C's `Bridge.ProgOk`, and `FrameLayout.WF`'s alignments):
every slot of positive size and of an alignment dividing 16, every call
agreeing with its signature, every returned value of the result
type. -/
def progExtra (g : IR.Cfg.Unit) : Bool :=
  g.funcs.all fun fn => fn.slots.all (fun d => decide (0 < d.size) && decide (0 < d.align ∧ 16 % d.align = 0)) &&
    fn.blocks.all fun lb => lb.2.body.all callTypedB && retTypedB fn lb.2.term

/-- The checks after the middle end for back end `B` (see the module
documentation): `B.ready`, `progExtra`, and `DynOk.checkUnit`. The
caller prunes first (`Cfg.prune`), so that the last decides `Cfg.DynOk`
of a well-formed unit (`Proof.Prune.checkUnit_prune_iff`). -/
def checkLinearised (B : Backend) (g : IR.Cfg.Unit) : Except CompileError Unit :=
  if B.ready g then
    if progExtra g then
      if IR.Cfg.DynOk.checkUnit g then .ok ()
      else .error (.internal "pipeline" "the linearised unit fails the dynamic slots' discipline (Cfg.DynOk)")
    else .error (.internal "pipeline" "the linearised unit fails the bridge's checks (progExtra)")
  else .error (.internal "pipeline" s!"the linearised unit fails the {B.target} back end's premise (Backend.ready)")

/-- Compile one translation unit for back end `B`, with middle-end passes
`ps` (those of the unit's level run, `Opt.passesAt`). The compiler runs
the schedule (`compileWith`); other pass lists are for tests of the
pipeline's reporting. -/
def compileWithPasses (ps : List Opt.Pass) (B : Backend) (o : Opts) (p : LeanCFrontend.Ast.Program) :
    Except CompileError B.Obj := do
  let lc ← lowerFor B.cTarget p
  checkLowered p lc
  let r := Opt.runPasses (Opt.passesAt ps o.optLevel) (middle lc)
  let g := IR.Cfg.prune r.1
  checkLinearised B g
  let obj ← B.emit o (B.select o g)
  pure (B.report obj r.2)

/-- Compile one translation unit for back end `B`: with the schedule's
passes (`Opt.run`). -/
def compileWith (B : Backend) (o : Opts) (p : LeanCFrontend.Ast.Program) : Except CompileError B.Obj :=
  compileWithPasses Opt.schedule B o p

/-- The middle end at options `o`: `middle`, the passes of `o`'s level
(`Opt.run`, docs/design/OPT.md, section 2), and the prune. -/
def middleAt (o : Opts) (lc : IR.Lc.Unit) : IR.Cfg.Unit := IR.Cfg.prune (Opt.run o (middle lc)).1

/-- The checks after the middle end pass exactly when the back end's
premise, `progExtra` and the dynamic slots' checker hold. -/
theorem checkLinearised_ready {B : Backend} {g : IR.Cfg.Unit} :
    checkLinearised B g = .ok () ↔
      B.ready g = true ∧ progExtra g = true ∧ IR.Cfg.DynOk.checkUnit g = true := by
  unfold checkLinearised
  cases B.ready g <;> cases progExtra g <;> cases IR.Cfg.DynOk.checkUnit g <;> simp

theorem checkLowered_ok {p : LeanCFrontend.Ast.Program} {lc : IR.Lc.Unit} :
    checkLowered p lc = .ok () ↔ Frontend.Typed p ∧ Proof.Progress.Scoped p ∧ IR.Lc.Ok lc := by
  unfold checkLowered Frontend.Typed Proof.Progress.Scoped IR.Lc.Ok
  cases Frontend.Typed.check p <;> cases Proof.Progress.Scoped.check p <;> cases lc.check <;> simp

end VerifiedCC.Compile
