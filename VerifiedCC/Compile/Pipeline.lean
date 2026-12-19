/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Lower
import VerifiedCC.Compile.Linearise
import VerifiedCC.Compile.Ssa
import VerifiedCC.Compile.Opt.Pass
import VerifiedCC.Backend.X64
import VerifiedCCSpec.Frontend.Scoped
import VerifiedCC.Proof.Select.Ok

/-!
# The compiler: one translation unit

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *The pipeline*).

```
LeanCFrontend.Ast.Program ──lower──▶ Lc.Unit ──linearise──▶ Cfg.Unit ──ssa──▶ Cfg.Unit
  ──Opt.run o──▶ Cfg.Unit ──B.select──▶ B.Mach ──B.emit──▶ B.Obj ──B.report──▶ B.Obj   (B : Backend)
```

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
  takes beyond `Cfg.Ok` (`progExtra`, which with `Cfg.Ok` gives lane C's
  `Bridge.ProgOk`, `Main.progOk_of_pipeline`, and also the slot
  alignment `FrameLayout.WF` needs, which `ProgOk` does not ask): every
  slot of positive size and of an alignment dividing 16 (the frame base
  is 16-byte aligned, so emission can align no slot more:
  `FrameLayout.WF`), every call agreeing with its signature, every
  returned value of the function's result type. Linearisation keeps the instructions and
  returns of an `Lc.Ok` unit, whose `Stmt.check` asks the last two, so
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
  | .ret (some e) => decide (some e.1 = fn.sig.ret)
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
documentation): `B.ready` and `progExtra`. -/
def checkLinearised (B : Backend) (g : IR.Cfg.Unit) : Except CompileError Unit :=
  if B.ready g then
    if progExtra g then .ok () else .error (.internal "pipeline" "the linearised unit fails the bridge's checks (progExtra)")
  else .error (.internal "pipeline" s!"the linearised unit fails the {B.target} back end's premise (Backend.ready)")

/-- Compile one translation unit for back end `B`, with middle-end passes
`ps` (those of the unit's level run, `Opt.passesAt`). The compiler runs
the schedule (`compileWith`); other pass lists are for tests of the
pipeline's reporting. -/
def compileWithPasses (ps : List Opt.Pass) (B : Backend) (o : Opts) (p : LeanCFrontend.Ast.Program) :
    Except CompileError B.Obj := do
  let lc ← lower p
  checkLowered p lc
  let r := Opt.runPasses (Opt.passesAt ps o.optLevel) (ssa (linearise lc))
  checkLinearised B r.1
  let obj ← B.emit o (B.select o r.1)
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

/-- With today's empty schedule (`Opt.schedule`), the middle end at
every level is `middle`. -/
theorem middleAt_eq (o : Opts) (lc : IR.Lc.Unit) : middleAt o lc = middle lc := rfl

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
premise and `progExtra` hold. -/
theorem checkLinearised_ready {B : Backend} {g : IR.Cfg.Unit} :
    checkLinearised B g = .ok () ↔ B.ready g = true ∧ progExtra g = true := by
  unfold checkLinearised
  cases B.ready g <;> cases progExtra g <;> simp

/-- For x86-64: `ShapeExtra` and `progExtra`. -/
theorem checkLinearised_ok {g : IR.Cfg.Unit} :
    checkLinearised x64 g = .ok () ↔ X64.Select.ShapeExtra g ∧ progExtra g = true := by
  rw [checkLinearised_ready, x64_ready, X64.Select.ShapeExtra.check_iff]

theorem checkLowered_ok {p : LeanCFrontend.Ast.Program} {lc : IR.Lc.Unit} :
    checkLowered p lc = .ok () ↔ Frontend.Typed p ∧ Proof.Progress.Scoped p ∧ IR.Lc.Ok lc := by
  unfold checkLowered Frontend.Typed Proof.Progress.Scoped IR.Lc.Ok
  cases Frontend.Typed.check p <;> cases Proof.Progress.Scoped.check p <;> cases lc.check <;> simp

/-- `compileUnit` succeeds exactly when lowering does, the checks after it
and after the middle end pass, and emission succeeds on the allocated,
destructed selection of the middle end's output; its object is
emission's with the passes' outcome counts attached. -/
theorem compileUnit_ok {o : Opts} {p : LeanCFrontend.Ast.Program} {obj : X64.Obj} :
    compileUnit o p = .ok obj ↔
      ∃ lc, lower p = .ok lc ∧ Frontend.Typed p ∧ Proof.Progress.Scoped p ∧ IR.Lc.Ok lc ∧
        X64.Select.ShapeExtra (middleAt o lc) ∧ progExtra (middleAt o lc) = true ∧
        ∃ obj₀, X64.emit o (X64.prepare (X64.selectFor o (middleAt o lc))) X64.place = .ok obj₀ ∧
          obj = obj₀.withPasses (Opt.run o (middle lc)).2 := by
  unfold compileUnit compileWith compileWithPasses
  constructor
  · intro hc
    cases h : lower p with
    | error e => simp only [bind, Except.bind, h] at hc; cases hc
    | ok lc =>
      cases hk : checkLowered p lc with
      | error e => simp only [bind, Except.bind, h, hk] at hc; cases hc
      | ok u =>
        cases u
        simp only [bind, Except.bind, h, hk] at hc
        obtain ⟨h₁, h₂, h₃⟩ := checkLowered_ok.mp hk
        cases hg : checkLinearised x64 (Opt.runPasses (Opt.passesAt Opt.schedule o.optLevel) (ssa (linearise lc))).1 with
        | error e => rw [hg] at hc; cases hc
        | ok u =>
          cases u
          rw [hg] at hc
          obtain ⟨h₄, h₅⟩ := checkLinearised_ok.mp hg
          simp only [x64_select, x64_emit] at hc
          cases he : X64.emit o (X64.prepare (X64.selectFor o (Opt.runPasses (Opt.passesAt Opt.schedule o.optLevel) (ssa (linearise lc))).1)) X64.place with
          | error e => rw [he] at hc; cases hc
          | ok obj₀ =>
            rw [he] at hc
            cases hc
            exact ⟨lc, rfl, h₁, h₂, h₃, h₄, h₅, obj₀, he, rfl⟩
  · rintro ⟨lc, hl, h₁, h₂, h₃, h₄, h₅, obj₀, he, rfl⟩
    unfold middleAt middle Opt.run at h₄ h₅ he
    simp only [bind, Except.bind, hl, checkLowered_ok.mpr ⟨h₁, h₂, h₃⟩, checkLinearised_ok.mpr ⟨h₄, h₅⟩]
    simp only [x64_select, x64_emit, he]
    rfl

/-- `compileBare` succeeds exactly when `compileUnit` does, with
emission's object (the shape the composition of the per-pass lemmas
uses, `Main/Compose.lean`). -/
theorem compileBare_ok {o : Opts} {p : LeanCFrontend.Ast.Program} {obj : X64.Obj} :
    compileBare o p = .ok obj ↔
      ∃ lc, lower p = .ok lc ∧ Frontend.Typed p ∧ Proof.Progress.Scoped p ∧ IR.Lc.Ok lc ∧
        X64.Select.ShapeExtra (middleAt o lc) ∧ progExtra (middleAt o lc) = true ∧
        X64.emit o (X64.prepare (X64.selectFor o (middleAt o lc))) X64.place = .ok obj := by
  unfold compileBare
  constructor
  · intro hc
    cases hu : compileUnit o p with
    | error e => rw [hu] at hc; cases hc
    | ok obj' =>
      rw [hu] at hc
      cases hc
      obtain ⟨lc, hl, h₁, h₂, h₃, h₄, h₅, obj₀, he, rfl⟩ := compileUnit_ok.mp hu
      rw [X64.Obj.strip_withPasses (X64.emit_passes he)]
      exact ⟨lc, hl, h₁, h₂, h₃, h₄, h₅, he⟩
  · rintro ⟨lc, hl, h₁, h₂, h₃, h₄, h₅, he⟩
    rw [compileUnit_ok.mpr ⟨lc, hl, h₁, h₂, h₃, h₄, h₅, obj, he, rfl⟩]
    show Except.ok ((obj.withPasses _).strip) = _
    rw [X64.Obj.strip_withPasses (X64.emit_passes he)]

/-- `compileObj` forgets the counts too: it is `compileBare`'s object,
the compiler-side fields forgotten. -/
theorem compileObj_bare (o : Opts) (p : LeanCFrontend.Ast.Program) :
    compileObj o p = (compileBare o p).map X64.Obj.toObject := by
  unfold compileObj compileBare
  cases compileUnit o p <;> rfl

end VerifiedCC.Compile
