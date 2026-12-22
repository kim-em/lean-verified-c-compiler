/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import CompiledLoadedTests
import Main.Handoff
import Driver.Build

/-!
The two generation steps of the Handoff commons image fixture
(`tests/handoff-fixtures/handoff-commons-image/regen.sh`, issue #1167), done by
`main`; not a module of the build (a script, as `scripts/` holds them),
and it evaluates nothing when elaborated: `regen.sh` runs `main`.
`$HANDOFF_COMMONS_STAGE` selects one:

* `asm`: the assembly of `CompiledLoadedTests.src` under
  `CompiledLoadedTests.opts` (unit tag `u`) as the driver writes a
  compiled unit (`Driver/Main.lean`): `CUnit.file0Asm` of the record, the
  printed object, then the unit's note, `UnitRecord.noteAsm` of the
  encoded record. The record is `CUnit.recordOf`'s fields at a fixed
  path and directory (`record`), so that regenerating reproduces it.
  Written to `$HANDOFF_COMMONS_OUT`.
* `inputs`: the driver's evidence of the link (`CheckImage.commonInputs`,
  what `lean-cc` collects for a link with commons of ours) of that unit,
  replayed from its record and object as the driver's checked link
  replays a unit (`ReplaySrc.record`: `CheckImage.replayAsm`, which must
  give the assembly the link's input was assembled from,
  `$HANDOFF_COMMONS_ASM`), the image
  `$HANDOFF_COMMONS_IMAGE`, its map `$HANDOFF_COMMONS_MAP` and the link
  directory `$HANDOFF_COMMONS_DIR`: the witness and the replayed objects,
  as Lean terms (`repr`), apart by a line `%%`, written to
  `$HANDOFF_COMMONS_OUT`.
-/

open VerifiedCC VerifiedCC.Compile.CompiledLoadedTests

/-- The unit's record: `CUnit.recordOf`'s fields for a compile of the
absolute path `/handoff-commons/u.c`, at level 0, of the printed assembly
`asm`, with no relative option or environment search path (so its `cwd`
is `/`, as `recordOf` records it then). -/
def record (asm : String) : Driver.UnitRecord.Record :=
  { path := "/handoff-commons/u.c", canonical := "/handoff-commons/u.c", cwd := "/", tag := "u",
    hash := Driver.UnitRecord.hex16 (Driver.UnitRecord.fnv1a64 asm), std := "", flexArrays := 0, noWarnings := false,
    cppArgs := [] }

/-- The unit's assembly with its note, as the driver writes it. -/
def unitAsm (o : Backend.X64.Obj) : String :=
  let asm := o.asm.print
  let rd := record asm
  Driver.CUnit.file0Asm rd o.asm.files ++ asm ++ Driver.UnitRecord.noteAsm rd.encode

def env (v : String) : IO String := do
  let some x ← IO.getEnv v | throw (IO.userError s!"{v} is not set")
  pure x

def main : IO Unit := do
  let stage ← env "HANDOFF_COMMONS_STAGE"
  let out ← env "HANDOFF_COMMONS_OUT"
  let p ← match IR.Lc.LowerTests.parse src with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"parse: {e}")
  let o ← match Compile.compileUnit opts p with
    | .ok o => pure o
    | .error e => throw (IO.userError s!"compileUnit: {reprStr e}")
  match stage with
  | "asm" => IO.FS.writeFile out (unitAsm o)
  | "inputs" =>
    let asm ← IO.FS.readFile (← env "HANDOFF_COMMONS_ASM")
    unless asm == unitAsm o do throw (IO.userError "the assembly is not the unit's")
    let b ← IO.FS.readBinFile (← env "HANDOFF_COMMONS_IMAGE")
    let map ← IO.FS.readFile (← env "HANDOFF_COMMONS_MAP")
    let dir ← env "HANDOFF_COMMONS_DIR"
    let rd := (record o.asm.print).encode
    match Driver.CheckImage.replayAsm rd o with
    | .ok r => unless r == asm do throw (IO.userError "the replay is not the unit's assembly")
    | .error e => throw (IO.userError s!"the replay fails: {e}")
    let us := Main.Handoff.unitsOf ["u"] [o.toObject]
    match ← Driver.CheckImage.commonInputs (us.map fun u => (u, .record rd o)) b (some map) (some dir) Driver.mkTempDir with
    | .error ps => throw (IO.userError s!"commonInputs refused: {ps.map toString}")
    | .ok (w, objs) => IO.FS.writeFile out (reprStr w ++ "\n%%\n" ++ reprStr objs ++ "\n")
  | s => throw (IO.userError s!"unknown stage {s}")
