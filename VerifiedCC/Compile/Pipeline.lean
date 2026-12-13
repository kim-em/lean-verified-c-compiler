/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Lower
import VerifiedCC.Compile.Linearise
import VerifiedCC.Backend.X64
import VerifiedCC.Proof.Progress.Scope

/-!
# The compiler: one translation unit

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *The pipeline*).

```
LeanCFrontend.Ast.Program ──lower──▶ Lc.Unit ──linearise──▶ Cfg.Unit
  ──B.select──▶ B.Mach ──B.emit──▶ B.Obj          (B : Backend)
```

`compileUnit` (the x86-64 instance) is the function both main theorems
are about. Only `lower` rejects (on the named source predicates).

**Checks between passes.** Each is decidable, and an internal error if it
fails, so that correctness may assume it and totality owes it (PLAN.md,
*Failure census*):

* after `lower`, the unit's facts the proofs rely on beyond the slice:
  `Frontend.Typed1` (the lowering's correctness and progress) and
  `Proof.Progress.Scoped1` (progress, `C.progress1`). Lane A's lowering
  (m3-laneA-correct) checks `Typed1` itself; checking it here too is
  redundant once that lowering is merged, but keeps the premise of the
  composition independent of which `lower` is in place;
* after `lower`, the lowered unit is well formed (`Lc.Ok`, the premise of
  `Linearise.correct`; `Lower.total` proves it);
* after `linearise`: **HOOK (lane D)**, lane D's `ShapeExtra` of the
  linearised unit (with `ScaleOk`; `Proof/Select/Ok.lean` on m3-laneD2,
  in progress), the premise of `Select.correct`. Not checked yet;
* emission's internal error branch (for x86-64, the asm library's
  checker, proved to pass). Milestones 7 and 8 insert `Cfg.Unit → Cfg.Unit`
passes between `linearise` and `B.select` (SSA construction,
optimisations, each returning its input unchanged on "no change"), and
replace the allocator inside `B.emit`.

Until lanes A–E replace the placeholders, `compileUnit` fails with an
internal error on every unit in the slice.

Owner: lane G.
-/

namespace VerifiedCC.Compile

open VerifiedCC.Backend

/-- The checks after lowering (see the module documentation): the unit
has the facts `Typed1` and `Scoped1`, and its lowering is `Lc.Ok`. -/
def checkLowered (p : LeanCFrontend.Ast.Program) (lc : IR.Lc.Unit) : Except CompileError Unit :=
  if Frontend.Typed1.check p && Proof.Progress.Scoped1.check p then
    if lc.check then .ok () else .error (.internal "pipeline" "the lowered unit is not Lc.Ok")
  else .error (.internal "pipeline" "the unit does not have the facts of Typed1 and Scoped1")

/-- Compile one translation unit for back end `B`. -/
def compileWith (B : Backend) (o : Opts) (p : LeanCFrontend.Ast.Program) : Except CompileError B.Obj := do
  let lc ← lower p
  checkLowered p lc
  let g := linearise lc
  -- HOOK (lane D): check `ShapeExtra g` here (`ShapeExtra.check`,
  -- `Proof/Select/Ok.lean`), failing with an internal error. Not merged
  -- from m3-laneD2 (2cdb811): that branch predates PR 10's third and
  -- fourth reviews, and its `Mx` semantics finds call-ins by name
  -- (`findByName`), which `C.Event.callIn` by address breaks; lane D3
  -- ports it. Lane G merges the check once D3 lands.
  B.emit o (B.select g)

/-- Compile one translation unit for x86-64: the asm library's checked
program and its model. -/
def compileUnit (o : Opts) (p : LeanCFrontend.Ast.Program) : Except CompileError X64.Obj :=
  compileWith x64 o p

theorem x64_select (g : IR.Cfg.Unit) : x64.select g = X64.select g := rfl

theorem x64_emit (o : Opts) (m : X64.Mx.Unit) : x64.emit o m = X64.emit o m X64.spillAll := rfl

theorem checkLowered_ok {p : LeanCFrontend.Ast.Program} {lc : IR.Lc.Unit} :
    checkLowered p lc = .ok () ↔ Frontend.Typed1 p ∧ Proof.Progress.Scoped1 p ∧ IR.Lc.Ok lc := by
  unfold checkLowered Frontend.Typed1 Proof.Progress.Scoped1 IR.Lc.Ok
  cases Frontend.Typed1.check p <;> cases Proof.Progress.Scoped1.check p <;> cases lc.check <;> simp

/-- `compileUnit` succeeds exactly when lowering does, the checks after it
pass, and emission succeeds on the selected linearisation (the shape the
composition of the per-pass lemmas uses, `Main/Compose.lean`). -/
theorem compileUnit_ok {o : Opts} {p : LeanCFrontend.Ast.Program} {obj : X64.Obj} :
    compileUnit o p = .ok obj ↔
      ∃ lc, lower p = .ok lc ∧ Frontend.Typed1 p ∧ Proof.Progress.Scoped1 p ∧ IR.Lc.Ok lc ∧
        X64.emit o (X64.select (linearise lc)) X64.spillAll = .ok obj := by
  unfold compileUnit compileWith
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
        rw [x64_select, x64_emit] at hc
        exact ⟨lc, rfl, h₁, h₂, h₃, hc⟩
  · rintro ⟨lc, hl, h₁, h₂, h₃, he⟩
    simp only [bind, Except.bind, hl, checkLowered_ok.mpr ⟨h₁, h₂, h₃⟩]
    rw [x64_select, x64_emit]
    exact he

end VerifiedCC.Compile
