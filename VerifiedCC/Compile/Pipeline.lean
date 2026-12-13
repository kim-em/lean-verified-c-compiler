/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Lower
import VerifiedCC.Compile.Linearise
import VerifiedCC.Backend.X64

/-!
# The compiler: one translation unit

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *The pipeline*).

```
LeanCFrontend.Ast.Program ──lower──▶ Lc.Unit ──linearise──▶ Cfg.Unit
  ──B.select──▶ B.Mach ──B.emit──▶ B.Obj          (B : Backend)
```

`compileUnit` (the x86-64 instance) is the function both main theorems
are about. Only `lower` rejects (on the named source predicates); only
emission has an internal error branch (for x86-64, the asm library's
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

/-- Compile one translation unit for back end `B`. -/
def compileWith (B : Backend) (o : Opts) (p : LeanCFrontend.Ast.Program) : Except CompileError B.Obj := do
  let lc ← lower p
  B.emit o (B.select (linearise lc))

/-- Compile one translation unit for x86-64: the asm library's checked
program and its model. -/
def compileUnit (o : Opts) (p : LeanCFrontend.Ast.Program) : Except CompileError X64.Obj :=
  compileWith x64 o p

/-- `compileUnit` succeeds exactly when lowering does and emission
succeeds on the selected linearisation (the shape the composition of the
per-pass lemmas uses, `Main/Compose.lean`). -/
theorem compileUnit_ok {o : Opts} {p : LeanCFrontend.Ast.Program} {obj : X64.Obj} :
    compileUnit o p = .ok obj ↔
      ∃ lc, lower p = .ok lc ∧ X64.emit o (X64.select (linearise lc)) X64.spillAll = .ok obj := by
  unfold compileUnit compileWith
  cases h : lower p with
  | error e => simp [bind, Except.bind]
  | ok lc => simp [bind, Except.bind, x64]

end VerifiedCC.Compile
