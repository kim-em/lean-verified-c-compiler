/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Prune.Basic
import VerifiedCC.Proof.Ssa.Preserve
import VerifiedCC.Proof.Lower.LinChecks
import VerifiedCC.Proof.Opt.Fold

/-!
# The prunes in the pipeline: static units

Milestone 9, docs/design/VLA.md section 4.3. The pipeline prunes after
linearisation and after the middle end's passes (`Compile.compileWithPasses`).
Until the lowering makes dynamic forms (milestone 9's interim), every
unit reaching the prunes under the schedule (`Opt.schedule`, which
`compileUnit` runs; a pass list given to `compileWithPasses` may make a
unit dynamic, PipelineTests.lean) is static, so each returns its input
(`prune_static`): linearisation of a lowered unit makes none
(`linearise_static`; `Lc.Ok` admits the dynamic statements, the lowering
makes none), and SSA
construction and the schedule's passes add none (`ssa_static`,
`runPasses_static`; the schedule is constant folding, an expression
rewrite). So `compileUnit_ok` states the compiler, with the prunes gone,
of the middle end `middleAt`, and the composition (`Main/Compose.lean`)
is unchanged. When the lowering makes dynamic forms, the composition
inserts the prunes' general refinement (`Proof.Prune.prune_refines`)
instead.
-/

namespace VerifiedCC.Proof.Prune

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile

theorem hasDyn_false_iff {f : Func} :
    f.hasDyn = false ↔ f.dyns = [] ∧ ∀ lb ∈ f.blocks, ∀ i ∈ lb.2.body, i.isDyn = false := by
  unfold Func.hasDyn
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff, List.any_eq_false, Bool.not_eq_true]

/-- **Linearisation of a lowered unit makes no dynamic form**
(milestone 9's interim: the lowering makes none, `Lower.func_dyns`,
`Lower.lin_blocks`). -/
theorem linearise_static {p : LeanCFrontend.Ast.Program} {lc : Lc.Unit} (hq : lower p = .ok lc) :
    ∀ f ∈ (linearise lc).funcs, f.hasDyn = false := by
  intro f hf
  simp only [linearise, List.mem_map] at hf
  obtain ⟨f₀, hf₀, rfl⟩ := hf
  obtain ⟨g, -, b, -, hlow⟩ := Lower.lowered_func hq hf₀
  obtain ⟨N, -, hb⟩ := Lower.lin_blocks hq (Lower.lower_lcOk hq) hf₀
  refine hasDyn_false_iff.mpr ⟨Lower.func_dyns hlow, fun lb hlb i hi => ?_⟩
  have := (hb lb hlb).2.1 i hi
  cases i <;> simp_all [Inst.isDyn, Linearise.InstEvery]

/-- The prune after linearisation returns its input. -/
theorem prune_linearise {p : LeanCFrontend.Ast.Program} {lc : Lc.Unit} (hq : lower p = .ok lc) :
    prune (linearise lc) = linearise lc :=
  prune_static (linearise_static hq)

theorem isDyn_rwInst (N : Nat) (σ : Compile.Ssa.Env) (n : Nat) (i : Inst) :
    (Compile.Ssa.rwInst N σ n i).isDyn = i.isDyn := by
  cases i <;> rfl

/-- **SSA construction makes no dynamic form.** -/
theorem ssaFunc_hasDyn {f : Func} (h : f.hasDyn = false) : (Compile.Ssa.func f).hasDyn = false := by
  obtain ⟨hd, hb⟩ := hasDyn_false_iff.mp h
  refine hasDyn_false_iff.mpr ⟨hd, ?_⟩
  refine Proof.Ssa.func_blocks (f := f) (P := fun b => ∀ i ∈ b.body, i.isDyn = false) (fun lb hlb => hb lb hlb)
    (by intro i hi; simp [Proof.Ssa.entryBlock] at hi) ?_
  intro c l b hP i hi
  obtain ⟨j, hj, σ, n, rfl⟩ := Proof.Ssa.mem_rwBody hi
  rw [isDyn_rwInst]
  exact hP j hj

theorem ssa_static {g : Cfg.Unit} (h : ∀ f ∈ g.funcs, f.hasDyn = false) : ∀ f ∈ (ssa g).funcs, f.hasDyn = false := by
  intro f hf
  simp only [ssa, List.mem_map] at hf
  obtain ⟨f₀, hf₀, rfl⟩ := hf
  exact ssaFunc_hasDyn (h f₀ hf₀)

theorem isDyn_mapInst (k : (t : Sty) → Expr t → Expr t) (i : Inst) : (Compile.Opt.mapInst k i).isDyn = i.isDyn := by
  cases i <;> rfl

/-- An expression rewrite keeps the dynamic forms. -/
theorem mapFunc_hasDyn (k : (t : Sty) → Expr t → Expr t) (f : Func) : (Compile.Opt.mapFunc k f).hasDyn = f.hasDyn := by
  simp only [Func.hasDyn, Compile.Opt.mapFunc, Compile.Opt.mapBlock, List.any_map, Function.comp_def, List.any_map,
    isDyn_mapInst]

/-- **Constant folding makes no dynamic form**, so neither does a run of
the schedule's passes. -/
theorem runPasses_static : ∀ (ps : List Opt.Pass), (∀ P ∈ ps, P = Opt.fold) → ∀ g : Cfg.Unit,
    (∀ f ∈ g.funcs, f.hasDyn = false) → ∀ f ∈ (Opt.runPasses ps g).1.funcs, f.hasDyn = false
  | [], _, _, h => h
  | P :: ps, hP, g, h => by
    rw [Opt.runPasses_fst, List.foldl_cons, ← Opt.runPasses_fst]
    refine runPasses_static ps (fun Q hQ => hP Q (List.mem_cons_of_mem _ hQ)) _ ?_
    rw [hP P List.mem_cons_self, Proof.Opt.fold_unit]
    intro f hf
    simp only [List.mem_map] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := hf
    rw [mapFunc_hasDyn]
    exact h f₀ hf₀

/-- **The prune after the middle end returns its input** on the middle
end's output from a lowered unit. -/
theorem prune_run_static (o : Opts) {p : LeanCFrontend.Ast.Program} {lc : Lc.Unit} (h : lower p = .ok lc) :
    prune (Opt.runPasses (Opt.passesAt Opt.schedule o.optLevel) (ssa (linearise lc))).1 =
      (Opt.runPasses (Opt.passesAt Opt.schedule o.optLevel) (ssa (linearise lc))).1 :=
  prune_static (runPasses_static _ (fun P hP => by simpa [Opt.schedule] using (List.mem_filter.mp hP).1) _
    (ssa_static (linearise_static h)))

theorem prune_middleAt (o : Opts) {p : LeanCFrontend.Ast.Program} {lc : Lc.Unit} (h : lower p = .ok lc) : prune (middleAt o lc) = middleAt o lc :=
  prune_run_static o h

end VerifiedCC.Proof.Prune

namespace VerifiedCC.Compile

open VerifiedCC.Backend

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
        rw [Proof.Prune.prune_linearise h, Proof.Prune.prune_run_static o h] at hc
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
    simp only [bind, Except.bind, hl, checkLowered_ok.mpr ⟨h₁, h₂, h₃⟩, Proof.Prune.prune_linearise hl,
      Proof.Prune.prune_run_static o hl, checkLinearised_ok.mpr ⟨h₄, h₅⟩]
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

end VerifiedCC.Compile
