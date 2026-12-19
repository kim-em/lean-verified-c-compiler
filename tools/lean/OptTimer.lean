/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Frontend
import Driver.Flags
import VerifiedCC.Compile.Pipeline

/-!
# `opt-timer`: the pipeline's stages, timed one by one

docs/design/OPT.md, section 2.3, *Reporting*, and section 5. `lake exe
opt-timer [-O<level>] [--runs=N] FILE.c` elaborates `FILE.c` as `lean-cc`
does with no other options (`Driver.frontendSlice`), then runs the
compiler's pipeline (`Compile.compileWith`) stage by stage, timing each:
lowering, `checkLowered`, linearisation, SSA construction, each
middle-end pass of the level's schedule (`Opt.passesAt Opt.schedule`, in
order, with its outcome counts), `checkLinearised`, selection,
allocation, destruction, placement and emission. Each run prints one
JSON line: the level, the stages' times in nanoseconds, the passes'
counts, and whether the object's assembly is `compileUnit`'s
(`agrees`), so that the stages timed are the compiler's.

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
def run (o : Opts) (p : LeanCFrontend.Ast.Program) : IO String := do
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
  let m ← stage acc "regalloc" X64.Regalloc.unit m
  let m ← stage acc "destruct" X64.Destruct.unit m
  let t ← stage acc "place" X64.placeTable m
  let obj ← stageE acc "emit" (fun m => X64.emit o m (X64.placeFrom t)) m
  let agrees := match compileUnit o p with
    | .ok obj' => obj'.asm.print == obj.asm.print
    | .error _ => false
  let stages := (← acc.get).toList.map fun (n, ns) => s!"\{\"stage\":\"{n}\",\"ns\":{ns}}"
  let cs := counts.toList.map fun (n, c, u, f) =>
    s!"\{\"pass\":\"{n}\",\"changed\":{c},\"noChange\":{u},\"fallback\":{f}}"
  return s!"\{\"level\":\"{Driver.optLevelName o.optLevel}\",\"stages\":[{",".intercalate stages}],\"outcomes\":[{",".intercalate cs}],\"agrees\":{agrees}}"

def usage : String := "usage: opt-timer [-O<level>] [--runs=N] FILE.c"

def main (args : List String) : IO UInt32 := do
  let mut lvl : OptLevel := .O0
  let mut runs := 1
  let mut file : Option String := none
  for a in args do
    if a.startsWith "--runs=" then
      match (a.drop "--runs=".length).toString.toNat? with
      | some n => if n > 0 then runs := n else throw (IO.userError usage)
      | none => throw (IO.userError usage)
    else if a.startsWith "-O" then
      let n := (a.drop 1).toString
      match Driver.optLevelOfName? (if n == "O" then "O1" else n) with
      | some l => lvl := l
      | none => throw (IO.userError s!"opt-timer: {a}: not a level the driver accepts")
    else if file.isNone then file := some a
    else throw (IO.userError usage)
  let some path := file | throw (IO.userError usage)
  let fo ← match Driver.frontendOptions {} with
    | .ok f => pure f
    | .error e => throw (IO.userError e)
  let p ← match ← Driver.frontendSlice fo path with
    | .ok p => pure p
    | .error e => throw (IO.userError e)
  let o : Opts := { unitTag := "u", profile := C.Profile.base, codeModel := .nonPic, optLevel := lvl }
  for _ in [0:runs] do
    IO.println (← run o p)
  return 0

end OptTimer

def main (args : List String) : IO UInt32 := do
  try OptTimer.main args
  catch e =>
    IO.eprintln (toString e)
    return 1
