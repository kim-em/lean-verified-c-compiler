/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Pipeline
import VerifiedCC.Backend.X64
import VerifiedCC.Proof.Select.Ok

/-!
# The compiler for x86-64: one translation unit

The instance of the pipeline that is parametric in the back end
(`Compile/Pipeline.lean`, `compileWith`) at `Backend.x64`
(`Backend/X64.lean`; the pipeline lowers at the back end's C-level
target, `lowerFor x64.cTarget`, which is `Compile.lower`, the lowering
at `Target.x86_64_linux`: `Proof.Lower.lowerFor_x86_64`), split out of `Compile/Pipeline.lean` so
that `Compile/Pipeline.lean` and `Proof/Iface/Lower.lean` import no back
end (milestone 13, R0; docs/design/AARCH64.md). Other middle-end proofs
still reach one through the x86-64 premise's proofs (`Proof/Lower/LinChecks.lean`,
`Proof/Opt/X64.lean`).

`compileUnit` is the driver's entry point (`Driver.CUnit`).
`compileBare` is `compileUnit` with the middle end's outcome counts
dropped: emission's object, which the composition reads
(`compileBare_ok`). `compileObj`, `compileUnit` with the object's
compiler-side fields forgotten, is the function both main theorems are
about (`scripts/main-compiler.txt`).

The lemmas relate `Backend.x64`'s fields to the x86-64 passes
(`x64_select`, `x64_emit`, `x64_ready`) and `checkLinearised x64` to
selection's premise `ShapeExtra` (`checkLinearised_ok`).

Owner: lane G.
-/

namespace VerifiedCC.Compile

open VerifiedCC.Backend

/-- Compile one translation unit for x86-64: the asm library's checked
program and its model. The caller must check the frontend's `WellTyped`
first, as the driver does (`Lower.sourceCheck`; docs/TRUST.md, *Callers
of the AST API check `WellTyped` first*). -/
def compileUnit (o : Opts) (p : LeanCFrontend.Ast.Program) : Except CompileError X64.Obj :=
  compileWith x64 o p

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

/-- `compileObj` forgets the counts too: it is `compileBare`'s object,
the compiler-side fields forgotten. -/
theorem compileObj_bare (o : Opts) (p : LeanCFrontend.Ast.Program) :
    compileObj o p = (compileBare o p).map X64.Obj.toObject := by
  unfold compileObj compileBare
  cases compileUnit o p <;> rfl

end VerifiedCC.Compile
