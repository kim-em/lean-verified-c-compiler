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
opt-timer [--runs=N] [--asm=OUT] [OPTION...] FILE.c` takes, after its
own options, some of `lean-cc`'s compile options (`takes`: the level, the
code-model flags, `-std=`, `-fvisibility=`, `-w`, joined `-D`, `-U`,
`-I`), parses them as `lean-cc -S OPTION... FILE.c` (`Driver.parse`) and resolves them as
`lean-cc` does: the host compiler's PIE default when no code-model flag
is given (`Driver.pieLevelOf`), the frontend's options and predefined
macros (`Driver.frontendOptions`), the profile, code model, visibility
default and level of `Codegen`, and the unit's tag (`CUnit.uniqueTag` of
its canonical path). It elaborates `FILE.c` (`Driver.frontendSliceFull`)
and runs the
compiler's pipeline (`Compile.compileWith`) stage by stage, timing each:
lowering, `checkLowered`, linearisation, the prune after it
(`Cfg.prune`, `prune:linearised`), SSA construction, each middle-end
pass of the level's schedule (`Opt.passesAt Opt.schedule`, in order,
with its outcome counts), the prune after the passes (`prune:middle`),
`checkLinearised`, selection,
allocation with destruction (`prepare`, function by function, as the
back end runs them), placement and emission. `--asm=OUT` writes the
assembly (as `lean-cc -S` writes it, before its unit note). Each run prints one
JSON line: the level, the stages' times in nanoseconds, the passes'
counts, and whether the object's assembly is `compileUnit`'s
(`agrees`), so that the stages timed are the compiler's.

It times one assembly compile of one C input: it refuses what `lean-cc
-S` refuses before compiling, in the driver's order (with the host's PIE
default needed, the frontend's option mapping, `Driver.frontendOptions`,
before the probe; then an option the verified backend does not honour,
`Driver.verifiedRefusal`; a missing input; the frontend's other
refusals) and after it (a hidden library name,
`CUnit.checkHiddenLibrary`), and every option it does not take.
`--asm=OUT` names a file, which may not be the input nor one of the
timer's standard streams (each resolved in the timer, then compared by
real path and by device and inode), and both outputs are flushed and
checked.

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
  let g ← stage acc "prune:linearised" IR.Cfg.prune g
  let g ← stage acc "ssa" ssa g
  let mut g := g
  let mut counts : Array (String × Nat × Nat × Nat) := #[]
  for P in Opt.passesAt Opt.schedule o.optLevel do
    let (g', c) ← stage acc s!"pass:{P.name}" P.apply g
    g := g'
    counts := counts.push c
  g ← stage acc "prune:middle" IR.Cfg.prune g
  stageE acc "checkLinearised" (checkLinearised Backend.x64) g
  let m ← stage acc "select" (X64.selectFor o) g
  -- Allocation and destruction function by function, as the back end
  -- runs them (`X64.prepare`).
  let m ← stage acc "prepare" X64.prepare m
  let t ← stage acc "place" X64.placeTable m
  let obj ← stageE acc "emit" (fun m => X64.emit o m (X64.placeFrom t)) m
  let asm := obj.asm.print
  let agrees := match compileUnit o p with
    | .ok obj' => obj'.asm.print == asm
    | .error _ => false
  let stages := (← acc.get).toList.map fun (n, ns) => s!"\{\"stage\":\"{Driver.jsonEscape n}\",\"ns\":{ns}}"
  let cs := counts.toList.map fun (n, c, u, f) =>
    s!"\{\"pass\":\"{Driver.jsonEscape n}\",\"changed\":{c},\"noChange\":{u},\"fallback\":{f}}"
  return (obj, asm, s!"\{\"level\":\"{Driver.optLevelName o.optLevel}\",\"stages\":[{",".intercalate stages}],\"outcomes\":[{",".intercalate cs}],\"agrees\":{agrees}}")

def usage : String := "usage: opt-timer [--runs=N] [--asm=OUT] [OPTION...] FILE.c"

/-- The compile options `opt-timer` takes: the level, the code-model
flags, the dialect, the visibility default, `-w`, and joined `-D`, `-U`
and `-I`. Every other option is refused, so that nothing `lean-cc -S`
would do besides the one compile (a dependency file, a host side pass, a
record) is asked for and silently left out. -/
def takes (a : String) : Bool :=
  a.startsWith "-O" || a.startsWith "-std=" || a.startsWith "-fvisibility=" || a == "-w" ||
    ["-fpie", "-fPIE", "-fpic", "-fPIC", "-fno-pie", "-fno-PIE", "-fno-pic", "-fno-PIC"].contains a ||
    ((a.startsWith "-D" || a.startsWith "-U" || a.startsWith "-I") && a.length > 2)

/-- `f`'s real path, resolved in this process (`/dev/stdout` names this
process's standard output), or none if it does not resolve to a name (a
pipe, a socket). -/
def resolved (f : String) : IO (Option String) :=
  try (some ·.toString) <$> IO.FS.realPath f catch _ => pure none

/-- Are the resolved names `a` and `b` one file: the same path, or the
same device and inode (`Driver.fileIds`: hard links)? -/
def sameFile (a b : String) : IO Bool := do
  if a == b then return true
  let ids ← Driver.fileIds #[a, b]
  return ids[0]? == ids[1]?

def main (args : List String) : IO UInt32 := do
  -- The timer's own options come first; the rest are `lean-cc`'s, then the file.
  let mut runs := 1
  let mut asmOut : Option String := none
  let mut rest := args
  repeat
    match rest with
    | a :: r =>
      if a.startsWith "--asm=" then asmOut := some (a.drop "--asm=".length).toString; rest := r
      else if a.startsWith "--runs=" then
        match (a.drop "--runs=".length).toString.toNat? with
        | some n => if n > 0 then runs := n; rest := r else throw (IO.userError usage)
        | none => throw (IO.userError usage)
      else break
    | [] => break
  let some path := rest.getLast? | throw (IO.userError usage)
  if path.startsWith "-" || path.startsWith "@" then throw (IO.userError usage)
  for a in rest.dropLast do
    unless takes a do
      throw (IO.userError s!"opt-timer: {a}: not an option opt-timer takes (-O, the code-model flags, -std=, -fvisibility=, -w, and joined -D, -U and -I)")
  -- `lean-cc -S OPTION... FILE.c`'s options, resolved as `lean-cc` resolves them.
  let o ← match Driver.parse ("-S" :: rest) with
    | .ok o => pure o
    | .error e => throw (IO.userError e)
  let i ← match o.inputs.toList with
    | [i] => if i.lang == .c && i.path == path then pure i else throw (IO.userError s!"opt-timer: {i.path}: not a C file")
    | _ => throw (IO.userError s!"opt-timer: exactly one C input is timed ({usage})")
  -- In `lean-cc`'s order (`Driver.main`, `Driver.build`): with the host's
  -- PIE default needed, the frontend's option mapping is refused before
  -- the probe runs; then what the verified backend does not honour
  -- (`verifiedRefusal`), then a missing input, then the frontend's other
  -- refusals (the option mapping, on the explicit code model's path).
  -- The timer takes no prefix map, so `macroMapRefusal?` has nothing to refuse.
  if o.needsPieLevel then
    if let .error e := Driver.frontendOptions o then throw (IO.userError e)
  let o ← if o.needsPieLevel then pure { o with hostPieLevel := (← Driver.pieLevelOf o) } else pure o
  if let some e := Driver.verifiedRefusal o.codegen i then throw (IO.userError e)
  Driver.checkInputsExist o
  -- The assembly is written over none of the input and the timer's own
  -- standard streams: each name resolved here (`realPath`, in this
  -- process, so that `/dev/stdout` or `/dev/stdin` name what they name
  -- for the timer), then compared by real path and by device and inode.
  if let some f := asmOut then
    if ← System.FilePath.pathExists f then
      let some fr ← resolved f
        | throw (IO.userError s!"opt-timer: --asm={f}: not the name of a file (a pipe or a socket?)")
      if ← sameFile fr (← IO.FS.realPath i.path).toString then
        throw (IO.userError s!"opt-timer: --asm={f}: the input file '{i.path}' is the same file")
      for (fd, what) in [(1, "standard output, where the timings go,"), (0, "standard input"), (2, "standard error")] do
        if let some r ← resolved s!"/proc/self/fd/{fd}" then
          if ← sameFile fr r then
            throw (IO.userError s!"opt-timer: --asm={f}: {what} is the same file")
  let fo ← match Driver.frontendOptions o with
    | .ok f => pure f
    | .error e => throw (IO.userError e)
  let ik ← match ← Driver.frontendSliceFull fo i.path (macroMaps := Driver.macroPrefixMaps o.codegen.prefixMaps) with
    | .ok ik => pure ik
    | .error e => throw (IO.userError e)
  let opts : Opts := { unitTag := Driver.CUnit.uniqueTag [] (← Driver.CUnit.canonical i.path),
                       profile := { o.codegen.profile with std := o.cProfile.std },
                       codeModel := Driver.CUnit.codeModelOf o.pieLevel o.picLevel,
                       hiddenDefault := o.codegen.hidden, optLevel := o.codegen.optLevel,
                       debugLines := o.codegen.debugLines, debugPrefixMap := [] }
  for _ in [0:runs] do
    let (obj, asm, line) ← run opts ik.unit
    -- What `lean-cc` refuses after emission is refused here too.
    if let .error e := Driver.CUnit.checkHiddenLibrary i.path obj then throw (IO.userError e)
    -- Both written and flushed (a full device is an error), the assembly first.
    if let some f := asmOut then Driver.CUnit.writeFileChecked f asm.toUTF8
    let out ← IO.getStdout
    out.putStrLn line
    out.flush
  return 0

end OptTimer

def main (args : List String) : IO UInt32 := do
  try OptTimer.main args
  catch e =>
    IO.eprintln (toString e)
    return 1
