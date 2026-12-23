/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import CompiledLoadedTests

/-!
The assembly of `CompiledLoadedTests.src` under `CompiledLoadedTests.opts`
(unit tag `u`), as the driver prints a compiled unit
(`Driver.CUnit.emitText`: the asm library's printing of `compileUnit`'s
object), written to the file `$HANDOFF_ASM_OUT` by `main`, which
`tests/handoff-fixtures/handoff-image/regen.sh` runs from a scratch copy that
ends in a command evaluating `main`; not a module of the build (a script, as `scripts/` holds
them), and it evaluates nothing when elaborated.
-/

open VerifiedCC VerifiedCC.Compile.CompiledLoadedTests

def main : IO Unit := do
  let some out ← IO.getEnv "HANDOFF_ASM_OUT" | throw (IO.userError "HANDOFF_ASM_OUT is not set")
  match IR.Lc.LowerTests.parse src with
  | .error e => throw (IO.userError s!"parse: {e}")
  | .ok p =>
    match Compile.compileUnit opts p with
    | .error e => throw (IO.userError s!"compileUnit: {reprStr e}")
    | .ok o => IO.FS.writeFile out o.asm.print
