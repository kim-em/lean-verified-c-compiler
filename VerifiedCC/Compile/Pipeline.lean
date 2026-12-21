/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Lower
import VerifiedCC.Compile.Linearise
import VerifiedCC.Compile.Ssa
import VerifiedCC.Compile.Prune
import VerifiedCC.Compile.Opt.Pass
import VerifiedCC.Backend.X64
import VerifiedCCSpec.Frontend.Scoped
import VerifiedCC.Proof.Select.Ok

/-!
# The compiler: one translation unit

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *The pipeline*).

```
LeanCFrontend.Ast.Program ──lower──▶ Lc.Unit ──linearise──▶ Cfg.Unit ──prune──▶ Cfg.Unit ──ssa──▶ Cfg.Unit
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
returned unchanged (`Proof.Prune.prune_static`), so today's outputs
are: the lowering's units are static (milestone 9's interim), and so are
the outputs of the schedule's passes (`Proof/Prune/Pipeline.lean`; a
pass list given to `compileWithPasses` may make a unit dynamic), where
`compileUnit_ok` is stated, with the prunes gone, of `middleAt`.

The middle end (`middle`) is linearisation followed by SSA construction
(docs/design/SSA.md); at options `o` it is followed by the passes of
`o`'s level (`middleAt`, `Opt.run`; docs/design/OPT.md), whose outcome
counts the object carries (`Backend.report`, `X64.Obj.passes`).
`compileBare` is `compileUnit` with the counts dropped: emission's
object, which the composition reads (`compileBare_ok`).

`compileObj`, `compileUnit` (the x86-64 instance) with the object's
compiler-side fields forgotten, is the function both main theorems are
about. Only `lower` rejects (on the named source predicates).

**Checks between passes.** Each is decidable, and an internal error if it
fails, so that correctness may assume it and totality owes it (PLAN.md,
*Failure census*):

* after `lower`, the unit's facts the proofs rely on beyond the slice:
  `Frontend.Typed` (the lowering's correctness and progress) and
  `Proof.Progress.Scoped` (progress, `C.progress`). Lane A's lowering
  (m3-laneA-correct) checks `Typed` itself; checking it here too is
  redundant once that lowering is merged, but keeps the premise of the
  composition independent of which `lower` is in place;
* after `lower`, the lowered unit is well formed (`Lc.Ok`, the premise of
  `Linearise.correct`; `Lower.total` proves it);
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

The passes are the lanes' own: lane A's `lower`, lane B's `linearise`,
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
  let lc ← lower p
  checkLowered p lc
  let r := Opt.runPasses (Opt.passesAt ps o.optLevel) (ssa (IR.Cfg.prune (linearise lc)))
  let g := IR.Cfg.prune r.1
  checkLinearised B g
  let obj ← B.emit o (B.select o g)
  pure (B.report obj r.2)

/-- Compile one translation unit for back end `B`: with the schedule's
passes (`Opt.run`). -/
def compileWith (B : Backend) (o : Opts) (p : LeanCFrontend.Ast.Program) : Except CompileError B.Obj :=
  compileWithPasses Opt.schedule B o p

/-- Compile one translation unit for x86-64: the asm library's checked
program and its model. The caller must check the frontend's `WellTyped`
first, as the driver does (`Lower.sourceCheck`; docs/TRUST.md, *Callers
of the AST API check `WellTyped` first*). -/
def compileUnit (o : Opts) (p : LeanCFrontend.Ast.Program) : Except CompileError X64.Obj :=
  compileWith x64 o p

/-- The middle end at options `o`: linearisation, SSA construction, and
the passes of `o`'s level (`Opt.run`, docs/design/OPT.md, section 2). -/
def middleAt (o : Opts) (lc : IR.Lc.Unit) : IR.Cfg.Unit := (Opt.run o (middle lc)).1

/-- `compileUnit` with the middle end's outcome counts dropped
(`X64.Obj.strip`): emission's output (`compileBare_ok`), the objects the
composition reads. -/
def compileBare (o : Opts) (p : LeanCFrontend.Ast.Program) : Except CompileError X64.Obj :=
  (compileUnit o p).map X64.Obj.strip

/-- **The compiler the main theorems are about**: `compileUnit`, the
driver's entry point, with the compiler-side fields of its output (the
frames, the tag and the outcome counts) forgotten, so that it is a compiler in the sense of
the specification (`Main.Compiler`, `VerifiedCCSpec/Correctness.lean`).
`scripts/CheckStatementType.lean` checks that the proved theorems are
about this constant, and that its body is exactly this. -/
def compileObj (o : Opts) (p : LeanCFrontend.Ast.Program) : Except CompileError X64.Object :=
  (compileUnit o p).map X64.Obj.toObject

theorem x64_select (o : Opts) (g : IR.Cfg.Unit) : x64.select o g = X64.selectFor o g := rfl

theorem x64_emit (o : Opts) (m : X64.Mx.Unit) : x64.emit o m = X64.emit o (X64.prepare m) X64.place := by
  show X64.emit o (X64.prepare m) (X64.placeFrom (X64.placeTable (X64.prepare m))) = _
  rw [X64.placeFrom_table]

theorem x64_ready (g : IR.Cfg.Unit) : x64.ready g = X64.Select.ShapeExtra.check g := rfl

/-- The checks after the middle end pass exactly when the back end's
premise, `progExtra` and the dynamic slots' checker hold. -/
theorem checkLinearised_ready {B : Backend} {g : IR.Cfg.Unit} :
    checkLinearised B g = .ok () ↔
      B.ready g = true ∧ progExtra g = true ∧ IR.Cfg.DynOk.checkUnit g = true := by
  unfold checkLinearised
  cases B.ready g <;> cases progExtra g <;> cases IR.Cfg.DynOk.checkUnit g <;> simp

/-- A function with `FuncExtra` has no dynamic form: it declares no
dynamic slot, and `instExtra` refuses the dynamic allocations. -/
theorem hasDyn_of_funcExtra {f : IR.Cfg.Func} (h : X64.Select.FuncExtra f) : f.hasDyn = false := by
  unfold IR.Cfg.Func.hasDyn
  rw [h.dyns]
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or, List.any_eq_false]
  intro lb hlb hany
  obtain ⟨i, hi, hd⟩ := List.any_eq_true.mp hany
  have := h.insts lb hlb i hi
  cases i <;> simp_all [X64.Select.instExtra, IR.Cfg.Inst.isDyn]

/-- A unit with `ShapeExtra` passes the dynamic slots' checker, by its
fast path. -/
theorem checkUnit_of_shapeExtra {g : IR.Cfg.Unit} (h : X64.Select.ShapeExtra g) :
    IR.Cfg.DynOk.checkUnit g = true :=
  List.all_eq_true.mpr fun f hf => IR.Cfg.DynOk.check_static (hasDyn_of_funcExtra (h.funcs f hf))

/-- For x86-64: `ShapeExtra` and `progExtra` (`ShapeExtra` has the
dynamic slots' checker pass, `checkUnit_of_shapeExtra`). -/
theorem checkLinearised_ok {g : IR.Cfg.Unit} :
    checkLinearised x64 g = .ok () ↔ X64.Select.ShapeExtra g ∧ progExtra g = true := by
  rw [checkLinearised_ready, x64_ready, X64.Select.ShapeExtra.check_iff]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, checkUnit_of_shapeExtra h.1⟩⟩

theorem checkLowered_ok {p : LeanCFrontend.Ast.Program} {lc : IR.Lc.Unit} :
    checkLowered p lc = .ok () ↔ Frontend.Typed p ∧ Proof.Progress.Scoped p ∧ IR.Lc.Ok lc := by
  unfold checkLowered Frontend.Typed Proof.Progress.Scoped IR.Lc.Ok
  cases Frontend.Typed.check p <;> cases Proof.Progress.Scoped.check p <;> cases lc.check <;> simp

/-- `compileObj` forgets the counts too: it is `compileBare`'s object,
the compiler-side fields forgotten. -/
theorem compileObj_bare (o : Opts) (p : LeanCFrontend.Ast.Program) :
    compileObj o p = (compileBare o p).map X64.Obj.toObject := by
  unfold compileObj compileBare
  cases compileUnit o p <;> rfl

end VerifiedCC.Compile
