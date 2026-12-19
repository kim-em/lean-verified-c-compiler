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
honour, `Driver.verifiedRefusal`; the frontend's option-mapping refusals,
`Driver.frontendOptions`, before the PIE probe, and its environment
refusals after it, as the driver orders them) and after it (a hidden library name, `CUnit.checkHiddenLibrary`),
and every option it does not take. `--asm=OUT` may not be the input (by
path or by file identity, `Driver.isOneOf`) nor standard output (by file
identity), and both outputs are flushed and checked.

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

/-- Is the file `f` this process's standard output (the same device and
inode, the shell's `-ef`)? The test runs with this process's standard
output as its own, so that a name that resolves through standard output
(`/dev/stdout`, or a link to it) resolves as it would here. -/
def sameAsStdout (f : String) : IO Bool := do
  let child ← IO.Process.spawn { cmd := "sh", args := #["-c", "[ \"$1\" -ef /dev/stdout ]", "sh", f],
                                 stdin := .null, stdout := .inherit, stderr := .inherit }
  return (← child.wait) == 0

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
  -- What the verified backend does not honour is refused, as `lean-cc` refuses it.
  if let some e := Driver.verifiedRefusal o.codegen i then throw (IO.userError e)
  -- The assembly is not written over the input (by real path or by file identity).
  if let some f := asmOut then
    if ← Driver.isOneOf f [i.path] then
      throw (IO.userError s!"opt-timer: --asm={f}: the input file '{i.path}' is the same file")
    -- Nor over the timer's own output (`/dev/stdout`, or the file standard
    -- output is redirected to): by file identity.
    if ← System.FilePath.pathExists f then
      if ← sameAsStdout f then
        throw (IO.userError s!"opt-timer: --asm={f}: standard output, where the timings go, is the same file")
  -- The frontend's options are refused before the host's PIE probe, as `lean-cc` refuses them.
  if let .error e := Driver.frontendOptions o then throw (IO.userError e)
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
