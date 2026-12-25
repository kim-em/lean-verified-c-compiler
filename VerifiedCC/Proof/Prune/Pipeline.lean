/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Prune.Basic
import VerifiedCC.Proof.Ssa.Preserve
import VerifiedCC.Proof.Lower.LinChecks
import VerifiedCC.Proof.Opt.Fold
import VerifiedCC.Compile.X64

/-!
# The pipeline's statement

`compileUnit_ok` states `compileUnit` of the middle end `middleAt`, which
contains the prunes (`Compile/Pipeline.lean`); the composition
(`Main/Compose.lean`) inserts the prunes' refinement
(`Proof.Prune.prune_refines`) at each.
-/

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
  -- x86-64's C-level target, at which `lowerFor` is `lower`.
  rw [show lowerFor x64.cTarget = lower from Proof.Lower.lowerFor_x86_64]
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
        have e : IR.Cfg.prune (Opt.runPasses (Opt.passesAt Opt.schedule o.optLevel) (middle lc)).1 = middleAt o lc := rfl
        rw [e] at hc
        cases hg : checkLinearised x64 (middleAt o lc) with
        | error e => rw [hg] at hc; cases hc
        | ok u =>
          cases u
          rw [hg] at hc
          obtain ⟨h₄, h₅⟩ := checkLinearised_ok.mp hg
          simp only [x64_select, x64_emit] at hc
          cases he : X64.emit o (X64.prepare (X64.selectFor o (middleAt o lc))) X64.place with
          | error e => rw [he] at hc; cases hc
          | ok obj₀ =>
            rw [he] at hc
            cases hc
            exact ⟨lc, rfl, h₁, h₂, h₃, h₄, h₅, obj₀, he, rfl⟩
  · rintro ⟨lc, hl, h₁, h₂, h₃, h₄, h₅, obj₀, he, rfl⟩
    have e : IR.Cfg.prune (Opt.runPasses (Opt.passesAt Opt.schedule o.optLevel) (middle lc)).1 = middleAt o lc := rfl
    simp only [bind, Except.bind, hl, checkLowered_ok.mpr ⟨h₁, h₂, h₃⟩, e, checkLinearised_ok.mpr ⟨h₄, h₅⟩]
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
