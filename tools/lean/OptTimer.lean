/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Frontend
import Driver.Flags
import Driver.Build
import Driver.CUnit
import VerifiedCC.Compile.Pipeline

/-!
# `opt-timer`: the pipeline's stages, timed one by one

docs/design/OPT.md, section 2.3, *Reporting*, and section 5. `lake exe
opt-timer [--runs=N] [OPTION...] FILE.c` takes `lean-cc`'s options
(`Driver.parse`, as `lean-cc -S OPTION... FILE.c`) and resolves them as
`lean-cc` does: the host compiler's PIE default when no code-model flag
is given (`Driver.pieLevelOf`), the frontend's options and predefined
macros (`Driver.frontendOptions`), the profile, code model, visibility
default and level of `Codegen`, and the unit's tag (`CUnit.uniqueTag` of
its canonical path). It elaborates `FILE.c` (`Driver.frontendSliceFull`)
and runs the
compiler's pipeline (`Compile.compileWith`) stage by stage, timing each:
lowering, `checkLowered`, linearisation, SSA construction, each
middle-end pass of the level's schedule (`Opt.passesAt Opt.schedule`, in
order, with its outcome counts), `checkLinearised`, selection,
allocation with destruction (`prepare`, function by function, as the
back end runs them), placement and emission. `--asm=OUT` writes the
assembly (as `lean-cc -S` writes it, before its unit note). Each run prints one
JSON line: the level, the stages' times in nanoseconds, the passes'
counts, and whether the object's assembly is `compileUnit`'s
(`agrees`), so that the stages timed are the compiler's.

It times one assembly compile of one C input: it refuses what `lean-cc
-S` refuses before compiling (an option the verified backend does not
honour, `Driver.verifiedRefusal`; another mode or a query; an output
other than `--asm=OUT`, which may not be the input) and after it (a
hidden library name, `CUnit.checkHiddenLibrary`). It does not read
response files (`@file`): give the options themselves.

It is a measurement tool, not `lean-cc`: the driver reaches the compiler
only through `compileProgram` (scripts/main-compiler.txt), and these
runs are apart from the protocol's `--time-report` figures
(docs/BENCHMARKS.md).
-/

open VerifiedCC VerifiedCC.Compile VerifiedCC.Backend

namespace OptTimer

/-- Run `f` on `x`, timed. -/
def stage {α β : Type} (acc : IO.Ref (Array (String × Nat))) (name : String) (f : α → β) (x : α) : IO β := do
  let t0 ← IO.monoNanosNow
  let r ← IO.lazyPure fun _ => f x
  let t1 ← IO.monoNanosNow
  acc.modify (·.push (name, t1 - t0))
  return r

/-- A stage that may fail: its error ends the run. -/
def stageE {α β : Type} (acc : IO.Ref (Array (String × Nat))) (name : String) (f : α → Except CompileError β)
    (x : α) : IO β := do
  match ← stage acc name f x with
  | .ok r => return r
  | .error e => throw (IO.userError s!"opt-timer: {name}: {reprStr e}")

/-- One run on program `p` at options `o`: the stages' times, the
passes' counts, and whether the assembly is `compileUnit`'s. -/
def run (o : Opts) (p : LeanCFrontend.Ast.Program) : IO (X64.Obj × String × String) := do
  let acc ← IO.mkRef #[]
  let lc ← stageE acc "lower" lower p
  stageE acc "checkLowered" (checkLowered p) lc
  let g ← stage acc "linearise" linearise lc
  let g ← stage acc "ssa" ssa g
  let mut g := g
  let mut counts : Array (String × Nat × Nat × Nat) := #[]
  for P in Opt.passesAt Opt.schedule o.optLevel do
    let (g', c) ← stage acc s!"pass:{P.name}" P.apply g
    g := g'
    counts := counts.push c
  stageE acc "checkLinearised" checkLinearised g
  let m ← stage acc "select" (X64.selectFor o) g
  -- Allocation and destruction function by function, as the back end
  -- runs them (`X64.prepare`).
  let m ← stage acc "prepare" X64.prepare m
  let t ← stage acc "place" X64.placeTable m
  let obj ← stageE acc "emit" (fun m => X64.emit o m (X64.placeFrom t)) m
  let agrees := match compileUnit o p with
    | .ok obj' => obj'.asm.print == obj.asm.print
    | .error _ => false
  let stages := (← acc.get).toList.map fun (n, ns) => s!"\{\"stage\":\"{Driver.jsonEscape n}\",\"ns\":{ns}}"
  let cs := counts.toList.map fun (n, c, u, f) =>
    s!"\{\"pass\":\"{Driver.jsonEscape n}\",\"changed\":{c},\"noChange\":{u},\"fallback\":{f}}"
  return (obj, obj.asm.print, s!"\{\"level\":\"{Driver.optLevelName o.optLevel}\",\"stages\":[{",".intercalate stages}],\"outcomes\":[{",".intercalate cs}],\"agrees\":{agrees}}")

def usage : String := "usage: opt-timer [--runs=N] [--asm=OUT] [lean-cc option...] FILE.c"

def main (args : List String) : IO UInt32 := do
  let mut runs := 1
  let mut rest : Array String := #[]
  let mut asmOut : Option String := none
  for a in args do
    if a.startsWith "--asm=" then asmOut := some (a.drop "--asm=".length).toString
    else if a.startsWith "--runs=" then
      match (a.drop "--runs=".length).toString.toNat? with
      | some n => if n > 0 then runs := n else throw (IO.userError usage)
      | none => throw (IO.userError usage)
    else if a.startsWith "@" && a.length > 1 then
      throw (IO.userError s!"opt-timer: {a}: response files are not read; give the options themselves")
    else rest := rest.push a
  -- `lean-cc -S OPTION... FILE.c`'s options, resolved as `lean-cc` resolves them.
  let o ← match Driver.parse ("-S" :: rest.toList) with
    | .ok o => pure o
    | .error e => throw (IO.userError e)
  -- One assembly compile of one C input, and nothing else: no other mode,
  -- query, output, plan or record.
  unless o.mode == .assemble && o.queries.isEmpty && !o.depsOnly && !o.syntaxOnly && !o.dryRun &&
      o.output.isNone && o.timeReport.isNone && o.astRecord.isNone && o.saveTemps.isNone do
    throw (IO.userError s!"opt-timer: only one assembly compile is timed ({usage}): no -o, mode, query, -###, --time-report, -save-temps or AST record")
  let i ← match o.inputs.toList with
    | [i] => if i.lang == .c && i.path != "-" then pure i else throw (IO.userError s!"opt-timer: {i.path}: not a C file")
    | _ => throw (IO.userError s!"opt-timer: exactly one C input is timed ({usage})")
  -- What the verified backend does not honour is refused, as `lean-cc` refuses it.
  if let some e := Driver.verifiedRefusal o.codegen i then throw (IO.userError e)
  -- The assembly is not written over the input.
  if let some f := asmOut then
    let canon (p : String) : IO String := do
      match ← (IO.FS.realPath p).toBaseIO with
      | .ok r => pure r.toString
      | .error _ => pure p
    if (← canon f) == (← canon i.path) then
      throw (IO.userError s!"opt-timer: --asm={f}: the input file '{i.path}' is the same file")
  let o ← if o.needsPieLevel then pure { o with hostPieLevel := (← Driver.pieLevelOf o) } else pure o
  let fo ← match Driver.frontendOptions o with
    | .ok f => pure f
    | .error e => throw (IO.userError e)
  let ik ← match ← Driver.frontendSliceFull fo i.path (macroMaps := Driver.macroPrefixMaps o.codegen.prefixMaps) with
    | .ok ik => pure ik
    | .error e => throw (IO.userError e)
  let opts : Opts := { unitTag := Driver.CUnit.uniqueTag [] (← Driver.CUnit.canonical i.path),
                       profile := { o.codegen.profile with std := o.cProfile.std },
                       codeModel := Driver.CUnit.codeModelOf o.pieLevel o.picLevel,
                       hiddenDefault := o.codegen.hidden, optLevel := o.codegen.optLevel }
  for _ in [0:runs] do
    let (obj, asm, line) ← run opts ik.unit
    -- What `lean-cc` refuses after emission is refused here too.
    if let .error e := Driver.CUnit.checkHiddenLibrary i.path obj then throw (IO.userError e)
    IO.println line
    if let some f := asmOut then IO.FS.writeFile f asm
  return 0

end OptTimer

def main (args : List String) : IO UInt32 := do
  try OptTimer.main args
  catch e =>
    IO.eprintln (toString e)
    return 1
