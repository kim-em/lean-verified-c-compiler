/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Args
import Driver.CheckImage
import Driver.DepFile

/-!
# `lean-cc`: planning and running the build steps

The driver turns the parsed `Options` into a `Plan`: an ordered list of
steps, each either an in-process compilation of one input to assembly
text (`Step.compile`: the backend compiles, and `execute` writes the
private dependency file of compiled C from the files its preprocessing
read, `Driver/DepFile.lean`), a command for the host toolchain
(`Step.host`: preprocessing, assembling the user's assembly, which writes
that input's own dependency file, assembling generated assembly,
linking), or the copy of a private file to its place (`Step.copy`).

The planner (`plan`) is a pure function, so that its decisions (output
names, `-save-temps` names, dependency-file names and targets, link
order) are unit-tested (`tests/lean/DriverPlanTests.lean`). The executor
(`execute`) runs the steps, or prints them for `-###` and `-v`.

**The backend slots in here.** Everything that turns a compilable input
into assembly text is the `compile` function passed to `build`; the
command that preprocesses C (for `-E`, `-M`/`-MM`, and the side pass of
`-save-temps` and `-H` beside a compilation) is the `CppCommand` passed to
`preprocess` and `build`, which defaults to the host `gcc` (`hostCpp`).
When the frontend's own preprocessor command is used for C, it replaces
`hostCpp`, and those steps follow it; the dependency file of compiled C
is written from the frontend's own preprocessing (`Step.compile`)
whatever the `CppCommand` is.
-/

namespace Driver

/-- Fail with a message on stderr. -/
def die {α : Type} (msg : String) : IO α := throw (IO.userError msg)

/-- Peak resident set size in kB, from `/proc/self/status`. -/
def peakRssKb : IO Nat := do
  try
    let s ← IO.FS.readFile "/proc/self/status"
    for l in s.splitOn "\n" do
      if l.startsWith "VmHWM:" then
        return ((dropS l 6).trimAscii.toString.takeWhile Char.isDigit).toString.toNat!
    return 0
  catch _ => return 0

/-- One middle-end pass's outcome counts on one compiled unit: the
compilation's ordinal (`compilation`, which groups the rows by
compilation: one per pass the unit's level ran, in pass order), its source (`unit`, for display), the emitted object's tag
(`tag`, not unique: two compilations of one source can carry one tag),
whether it was compiled here or recompiled for a checked link's image
check (`replay`), the pass, and the functions it changed, left unchanged
and refused. -/
structure Outcome where
  /-- The compilation's ordinal in the invocation (from 0, in the order
  the units were compiled), which tells apart two compilations of one
  source with one tag (a link of two objects of one source). -/
  compilation : Nat
  unit : String
  tag : String
  replay : Bool
  pass : String
  changed : Nat
  noChange : Nat
  fallback : Nat

/-- Per-pass timing, recorded from the first milestone (PLAN.md, *Compile time*),
and the middle end's outcome counts (docs/design/OPT.md, section 2.3,
*Reporting*): per compiled unit, per pass its level ran, the functions it
changed, left unchanged and refused (`X64.Obj.passes`). -/
structure Timing where
  passes : Array (String × Nat) := #[]
  /-- The outcome counts, in compile order. -/
  outcomes : Array Outcome := #[]
  /-- The units compiled so far (`recordOutcomes`). -/
  compilations : Nat := 0

/-- Record a compiled unit's middle-end outcome counts
(`Backend.X64.Obj.passes`) for `--time-report`, with its source, its tag
and whether it was recompiled for a checked link (`replay`). -/
def recordOutcomes (ref : IO.Ref Timing) (unit : String) (replay : Bool) (obj : VerifiedCC.Backend.X64.Obj) : IO Unit :=
  ref.modify fun t => { t with compilations := t.compilations + 1, outcomes := t.outcomes ++ (obj.passes.map fun c =>
    { compilation := t.compilations, unit, tag := obj.tag, replay, pass := c.name, changed := c.changed, noChange := c.noChange,
      fallback := c.fallback : Outcome }).toArray }

def timed {α : Type} (ref : IO.Ref Timing) (name : String) (act : IO α) : IO α := do
  let t0 ← IO.monoNanosNow
  let r ← act
  let t1 ← IO.monoNanosNow
  ref.modify fun t => { t with passes := t.passes.push (name, t1 - t0) }
  return r

def hex4 (n : Nat) : String :=
  let d := String.ofList (Nat.toDigits 16 n)
  "".pushn '0' (4 - d.length) ++ d

def jsonEscape (s : String) : String :=
  s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\"" else if c == '\\' then acc ++ "\\\\"
    else if c.toNat < 0x20 then acc ++ "\\u" ++ hex4 c.toNat
    else acc.push c) ""

/-- One JSON line per invocation. Passes named `host:…` are stages
delegated to the host toolchain (wall time of the child process); the peak
memory is this process's own and excludes children. The line is appended
to `file` by one `dd` output block (given the line on its standard
input): for a local regular file, one write when it transfers the whole
block, so
that it is not split among those of other invocations appending to the
same report (`make -j` with a shared report; Codex round 2 on PR #143).
The shell's standard error is read while the line is written (so that
neither waits on the other), and on a failure its diagnostic is the
error, not the broken pipe of a write it did not read (#378's first
review). -/
def writeTiming (file : String) (args : List String) (t : Timing) : IO Unit := do
  let rss ← peakRssKb
  let passes := t.passes.toList.map fun (n, ns) => s!"\{\"pass\":\"{jsonEscape n}\",\"ns\":{ns}}"
  let outcomes := t.outcomes.toList.map fun c =>
    s!"\{\"compilation\":{c.compilation},\"unit\":\"{jsonEscape c.unit}\",\"tag\":\"{jsonEscape c.tag}\",\"replay\":{c.replay},\"pass\":\"{jsonEscape c.pass}\",\"changed\":{c.changed},\"noChange\":{c.noChange},\"fallback\":{c.fallback}}"
  let argv := ",".intercalate (args.map fun a => s!"\"{jsonEscape a}\"")
  let line := s!"\{\"args\":[{argv}],\"passes\":[{",".intercalate passes}],\"outcomes\":[{",".intercalate outcomes}],\"compilations\":{t.compilations},\"peak_rss_kb\":{rss}}\n"
  let script := "exec dd bs=\"$1\" count=1 iflag=fullblock status=none >>\"$2\""
  let child ← IO.Process.spawn
    { cmd := "sh", args := #["-c", script, "sh", toString line.utf8ByteSize, file]
      stdin := .piped, stdout := .null, stderr := .piped, env := #[("LC_ALL", some "C")] }
  let (stdin, child) ← child.takeStdin
  let err ← IO.asTask child.stderr.readToEnd .dedicated
  let wrote ← try stdin.putStr line; stdin.flush; pure none catch e => pure (some e)
  let rc ← child.wait
  let err := match err.get with | .ok e => e.trimAscii.toString | .error _ => ""
  if rc != 0 then throw (IO.userError (if err.isEmpty then s!"exit status {rc}" else err))
  if let some e := wrote then throw e

/-- Base name without directory and suffix. -/
def stem (p : String) : String :=
  let base := (System.FilePath.mk p).fileName.getD p
  match (System.FilePath.mk base).fileStem with
  | some s => s
  | none => base

/-- `p` with its suffix replaced by `ext`, or `ext` appended if it has none. -/
def withExt (p ext : String) : String :=
  match (System.FilePath.mk p).extension with
  | some _ => (System.FilePath.mk p |>.withExtension ext).toString
  | none => p ++ "." ++ ext

/-- `p` without its suffix. -/
def dropExt (p : String) : String :=
  match (System.FilePath.mk p).extension with
  | some e => (p.dropEnd (e.length + 1)).toString
  | none => p

def isCompilable (i : Input) : Bool := i.lang == .c || i.lang == .cpp_output

def langFlag : Lang → String
  | .asm => "assembler" | .asmCpp => "assembler-with-cpp" | .c => "c"
  | .cpp_output => "cpp-output" | _ => "none"

/-- The target ISA of every host preprocessing and assembly step: baseline
x86-64 (docs/PROFILE.md, *CPU features*), whatever the host gcc's own
default `-march` is, so that predefined feature macros (`__SSE4_2__`, …)
describe what this compiler targets. No code-model flag: the step's
`__pie__`, `__PIE__`, `__pic__` and `__PIC__` are gcc's own default,
which the frontend's follow (`Options.hostPieLevel`,
`Frontend.pieMacros`), so a plan (`-###`) needs no probe of it (#187's
fourth review). A user's `-mtune=` comes later and wins; so does a code-model flag
(any of the eight `-f[no-]pie`, `-f[no-]PIE`, `-f[no-]pic`,
`-f[no-]PIC`) in the steps that take the user's preprocessing options
(`cppUser`), not in the assembly of generated text; any other `-march=` is rejected by the parser. -/
def hostBaseline (_o : Options) : Array String :=
  #["-march=x86-64", "-mtune=generic"]

/-- Parsed words with `allDeps` applied to each `-MM` and `-MMD` option
and its operand, if any (not to an operand that is spelled so, as
`-MT -MM`'s target). -/
def allDepsArgs (as : List Arg) : List String :=
  as.flatMap fun
    | .opt s _ (w :: rest) => (if s.name == w then allDeps w else w) :: rest
    | .opt _ _ [] => []
    | .operand w => [w]

/-- The preprocessor words of `-Wp,` and `-Xpreprocessor` in `cppArgs`
with `allDeps` applied to their `-MM` and `-MMD` options, read across all
of them as the preprocessor reads them (`parseCppForwarded`); as given if
they do not parse (they are refused then). -/
def cppArgsAllDeps (o : Options) : Array String := Id.run do
  let some as := (parseCppForwarded o.cppFwd.toList).toOption | return o.cppArgs
  let ws := (allDepsArgs as).toArray
  if ws.size != o.cppFwd.size then return o.cppArgs
  let mut out : Array String := #[]
  let mut k := 0
  let mut i := 0
  while i < o.cppArgs.size do
    let a := o.cppArgs[i]!
    if a.startsWith "-Wp," then
      let n := ((a.drop 4).toString.splitOn ",").length
      out := out.push ("-Wp," ++ ",".intercalate (ws.extract k (k + n)).toList)
      k := k + n; i := i + 1
    else if a == "-Xpreprocessor" && i + 1 < o.cppArgs.size then
      out := out ++ #[a, ws[k]!]
      k := k + 1; i := i + 2
    else
      out := out.push a; i := i + 1
  return out

/-- The user's dependency options with `allDeps` applied to `-MM` and
`-MMD`: the host preprocessor lists system headers too. -/
def depArgsAllDeps (o : Options) : Array String :=
  match parseArgs driverTable .asFlag (fun _ _ => none) o.depArgs.toList with
  | .ok as => (allDepsArgs as).toArray
  | .error _ => o.depArgs

/-- The user's arguments of every host preprocessing step, `-MM` and
`-MMD` given as `-M` and `-MD` (`allDeps`), in `-Wp,` and
`-Xpreprocessor` too. -/
def cppUser (o : Options) : Array String :=
  o.cppFlags ++ cppArgsAllDeps o ++ depArgsAllDeps o ++ (match o.std with | some s => #[s!"-std={s}"] | none => #[])

/-- Arguments common to every host preprocessing step. -/
def cppCommon (o : Options) : Array String := hostBaseline o ++ cppUser o

/-- How C input is preprocessed: given the options, the input and the
extra arguments of this step (output, dependency-file names, `-E` output
options), the command and its arguments. -/
abbrev CppCommand := Options → Input → Array String → String × Array String

/-- The dialect the host preprocessor is given for C when the user gives
none, directly or forwarded: GNU17, the frontend's default and the
edition C17's (`editionOf none`), not the host's default, which is
GNU23 from GCC 15. -/
def defaultCStd (o : Options) : Array String :=
  if o.std.isNone && !(((parseCppForwarded o.cppFwd.toList).toOption.getD []).any fun a => (a.name?.getD "").startsWith "-std=") then #["-std=gnu17"]
  else #[]

/-- The host `gcc` as the C preprocessor; for C, with the frontend's
profile macros (`profileCppArgs`) and the default dialect (`defaultCStd`). -/
def hostCpp : CppCommand := fun o i extra =>
  ("gcc", #["-E"] ++ hostBaseline o ++ (if i.lang == .c then defaultCStd o ++ profileCppArgs else #[]) ++ cppUser o ++ extra ++
    #["-x", langFlag i.lang, i.path])

/-- The dependency file of a compiled C input (`-MD`, `-MMD`), which the
compilation writes from the files lean-c-frontend's preprocessor read
(`Driver/DepFile.lean`). -/
structure DepSpec where
  /-- The private file it is written to (published by a later `copy`
  when the plan has one: none when `-c`'s object has the same name). -/
  file : String
  /-- The targets, each with whether it is quoted for Make (`-MQ`, and the
  default target, used only when the user gives no `-MT` or `-MQ`) or
  given as it is (`-MT`), in the user's order (`DepFile.orderTargets` puts
  them in GCC's). -/
  targets : Array (String × Bool)
  /-- `-MP`: a rule of its own for each dependency but the main file. -/
  phony : Bool
  deriving Repr, BEq, Inhabited

/-- One step of a build. -/
inductive Step where
  /-- Compile the compilable input `source` (the user's own: C goes
  through `lean-c-frontend`, which preprocesses it itself,
  `Driver/Frontend.lean`) to assembly text, written to `out` (`-` is
  standard output), and, with `deps`, write its dependency file from the
  files that preprocessing read. -/
  | compile (source : Input) (out : String) (deps : Option DepSpec)
  /-- Run a host program (`stage` names it in the time report). With
  `sidePass`, the program runs without the environment variables that
  ask GCC for an implicit dependency file (`DEPENDENCIES_OUTPUT`,
  `SUNPRO_DEPENDENCIES`): the host preprocessing pass of compiled C under
  `-save-temps` or `-H`, which writes no dependency file. -/
  | host (stage : String) (cmd : String) (args : Array String) (sidePass : Bool := false)
    (setEnv : Array (String × String) := #[])
  /-- Copy private files, one after the other, to their final place (`-`
  is standard output): a dependency file, published once the compilation
  has succeeded, with the rules of every unit whose dependency file it is
  (`shareDepFiles`). With `keep` (`-c`'s objects, a link's saved objects,
  and a staged link's output, `stagedKeep`), nothing is copied if `dst`
  is one of those files when the step runs (`isKeptFile`: another name of
  it, `sub/../out.o`, a symbolic or hard link: GCC's object replaces the
  dependency file written there before it). The planner plans no copy
  when a `-c` unit's dependency file is its object by `samePath`, or when
  a link's default one is its output (`depNamesLinkOutput`); a `-MF` that
  names a link's output is planned and checked here. -/
  | copy (srcs : Array String) (dst : String) (keep : Array String := #[])
  deriving Repr, BEq, Inhabited

structure Plan where
  steps : Array Step := #[]
  /-- Diagnostics GCC also gives as warnings (an unused linker input). -/
  warnings : Array String := #[]
  deriving Repr, Inhabited

def Plan.push (p : Plan) (s : Step) : Plan := { p with steps := p.steps.push s }

/-- The words forwarded to the preprocessor, as it reads them (validated
when parsed, `parseCppForwarded`). -/
def cppFwdArgs (o : Options) : List Arg :=
  (parseCppForwarded o.cppFwd.toList).toOption.getD []

/-- The user's direct dependency options, read with their operands (so
in `-MT -MFx` the target is `-MFx`). -/
def depArgsParsed (o : Options) : List Arg :=
  (parseArgs driverTable .asFlag (fun _ _ => none) o.depArgs.toList).toOption.getD []

/-- Is a dependency file asked for (`-MD` or `-MMD`, at an option
position: in `-MT -MD` the target is `-MD`)? -/
def hasDepFile (o : Options) : Bool :=
  (depArgsParsed o).any fun a => a.name? == some "-MD" || a.name? == some "-MMD"

/-- A dependency option that needs a dependency mode (`-MF`, `-MT`,
`-MQ`, `-MP`, `-MG`), given with neither `-MD` nor `-MMD`, as its words:
GCC's preprocessor refuses it ("to generate dependencies you must
specify either -M or -MM") unless `DEPENDENCIES_OUTPUT` or
`SUNPRO_DEPENDENCIES` supplies a dependency mode, which the driver refuses
for compiled C anyway (`checkDepEnv`); `-MG` needs `-M` or `-MM` even
then. C the frontend compiles is preprocessed by the
frontend, and a host pass (for `-save-temps` or `-H`) is planned only for
some compilations, so the driver refuses it itself, for every C
compilation alike (#385, a8). -/
def bareDepOption (o : Options) : Option String :=
  if hasDepFile o then none else
    ((depArgsParsed o).find? fun a => ["-MF", "-MT", "-MQ", "-MP", "-MG"].contains (a.name?.getD "")).map
      fun a => " ".intercalate a.words

/-- The refusal of `bareDepOption`'s option `w`. Not under `-###`, which
runs no preprocessor (as with GCC). -/
def bareDepMsg (w : String) : String :=
  s!"lean-cc: '{w}': to generate dependencies you must specify either -M or -MM (as GCC's preprocessor refuses it)"

/-- Did the user give the dependency option `flag` (`-MF`, `-MT`, `-MQ`),
directly or through `-Wp,`/`-Xpreprocessor`? -/
def userDepOpt (o : Options) (flag : String) : Bool :=
  (depArgsParsed o ++ cppFwdArgs o).any (·.name? == some flag)

/-- The effective mode for dependency names: `-M`/`-MM` preprocess,
whatever `-c`, `-S` or linking also asks. -/
def depMode (o : Options) : Mode := if o.depsOnly then .preprocess else o.mode

/-- The base name GCC gives the auxiliary files of an input when linking
without `-o`: `a-STEM`, but `a` for a single input whose stem is `a` (the
file name of `a.out` without its suffix), as for `a.c` alone. (`-M` and
`-MM` do not change this: `gcc -M -MD t.c` writes `a-t.d`, and `gcc -M
-MD a.c` writes `a.d`, with GCC 11 and 13.) -/
def linkAuxDefault (o : Options) (i : Input) : String :=
  if o.inputs.size == 1 && stem i.path == "a" then "a" else "a-" ++ stem i.path

/-- A path's last component. -/
def fileNameOf (p : String) : String := (System.FilePath.mk p).fileName.getD p

/-- `p` with the suffix of its file name replaced by `.d`, as GCC names a
dependency file after `-o`: the suffix starts at the file name's last
`.`, which may be its first character (issue #19: `-o .out` gives `.d`,
`-o dir/.out` gives `dir/.d`, where `withExt` would keep the name of a
hidden file whole). -/
def depWithExt (p : String) : String :=
  -- The file name is what follows the last `/` (empty for `dir.x/`, as
  -- GCC gives `dir.x/.d`), not `fileNameOf`'s whole path.
  let name := (p.splitOn "/").getLast!
  let dir := (p.dropEnd name.length).toString
  match (name.splitOn ".").dropLast with
  | [] => p ++ ".d"
  | parts => dir ++ ".".intercalate parts ++ ".d"

/-- The dependency file GCC names for an input when the user names none:
`OUT.d` with `-o OUT` (`depWithExt`), else `STEM.d`, or when linking
`a-STEM.d` (`linkAuxDefault`). -/
def depFileDefault (o : Options) (i : Input) : String :=
  match o.output with
  | some out => depWithExt out
  | none => if o.mode == .link then linkAuxDefault o i ++ ".d" else s!"{stem i.path}.d"

/-- The dependency file of compiled C: the user's last direct `-MF`, else
the default. (A forwarded `-MF` is refused when compiling C,
`forwardedDepOutput`.) -/
def depFile (o : Options) (i : Input) : String :=
  (((depArgsParsed o).filter (·.name? == some "-MF")).getLast?.bind (·.value?)).getD (depFileDefault o i)

/-- The default target: `OUT`, else `STEM.o` (also under `-E`, where
standard input's target is `-`), quoted for Make (`-MQ`), unless the user
gave `-MT` or `-MQ`. -/
def depTargetDefault (o : Options) (i : Input) : Array String :=
  if userDepOpt o "-MT" || userDepOpt o "-MQ" then #[] else
    let s := stem i.path
    #["-MQ", match depMode o, o.output with
      | .preprocess, _ => if i.path == "-" then "-" else s ++ ".o"
      | _, some out => out
      | _, none => s ++ ".o"]

/-- Dependency options for an assembly input whose dependency file the
host gcc writes where the driver names it (`-S` of `.S`, or an assembly
input assembled to a temporary object) and for C preprocessed with
`-E -MD` or `-E -MMD` (`planPreprocess`), chosen as GCC chooses them
(`depFileDefault`, `depTargetDefault`; compiled C's are `depSpec`'s). A user's `-MF`, `-MT` or `-MQ`, given directly or
through `-Wp,`/`-Xpreprocessor`, is kept. -/
def depDefaults (o : Options) (i : Input) : Array String :=
  if !hasDepFile o then #[] else
    (if userDepOpt o "-MF" then #[] else #["-MF", depFileDefault o i]) ++ depTargetDefault o i

/-- `p` without a final `.exe`, the only suffix GCC 11 removes from a
link output to name the auxiliary files. -/
def dropExe (p : String) : String := if p.endsWith ".exe" then (p.dropEnd 4).toString else p

/-- The base name of `-save-temps` files for an input, as GCC 11 names
them. With `-c`/`-S`: the output without its suffix, else the input's
stem. When linking: `OUT-STEM`, where `OUT` is the output without a final
`.exe` (`a` without `-o`, `linkAuxDefault`), except that a single input whose stem is `OUT`'s
file name gets `OUT` alone (`main.S -o sub/main` and `-o sub/main.exe`
save `sub/main.s`, but `x.S -o sub/x.o` saves `sub/x.o-x.s`, as the
object `sub/x.o` would otherwise be the link's input and output). With an
explicit `-save-temps=cwd`, the same names without their directory (in
the current directory; bare `-save-temps` uses the output's directory). -/
def auxBase (o : Options) (i : Input) : String :=
  let here (p : String) := if o.saveTemps == some "cwd" then fileNameOf p else p
  match o.mode, o.output with
  | .link, some out =>
    let b := here (dropExe out)
    if o.inputs.size == 1 && fileNameOf b == stem i.path then b else b ++ "-" ++ stem i.path
  | .link, none => linkAuxDefault o i
  | _, some out => here (dropExt out)
  | _, none => stem i.path

/-- Assembler options that hold of the compiler's own output, so they may
be given when compiling C: the generated assembly marks the stack
non-executable. (A target switch such as `--64` is refused by the parser
for every input: the target is fixed.) -/
def asmOkForGenerated : List String := ["--noexecstack"]

/-- The user's assembler options, split into the words the assembler sees. -/
def asmWords (o : Options) : List String := (asmWordsSrc o.asmArgs).map (·.1)

/-- The assembler options passed when assembling generated assembly. -/
def generatedAsmArgs (o : Options) : Except String (Array String) := do
  for w in asmWords o do
    unless asmOkForGenerated.contains w do
      throw s!"lean-cc: assembler option '{w}' applies only to assembly inputs; the compiler's own output is not assembled with user assembler options (accepted with C input: {", ".intercalate asmOkForGenerated})"
  return o.asmArgs

/-- Whether the assembler gets the compilation directory's rule
(`debugAsmArgs`): at a debug level above 0, when the working directory
maps to another name. -/
def compDirRule (o : Options) : Bool := o.codegen.debugLines && CUnit.debugCompDir o != o.cwd

/-- The assembler options of a C unit at a debug level above 0 (none at
level 0). `--gdwarf-N` sets the DWARF version of its line table and
compilation unit (`Codegen.dwarfVersionOf`): GNU `as` 2.41 writes
version 3 without it. The rows are the assembly's own numbered `.file`
and `.loc` directives, which name the C source (already mapped,
`Compile.Opts.debugPrefixMap`): with them `as` writes no rows for the
lines of the assembly file (without them, `--gdwarf-N` alone would make
it write rows naming the `.s` file). The user's maps are never passed to
`as` (the compiler maps every name it writes); the compilation directory,
which `as` takes from `PWD` (the assemble step sets it to the physical
working directory, `assembleEnv`), gets the single rule
`--debug-prefix-map=<working directory>=<CUnit.debugCompDir>` when it maps to
another name (`compDirRule`), as the single operand of `-Xassembler`
(`-Wa,` would split it at a comma of either directory): with `as` 2.41 neither `.file 0` alone
(which sets `.debug_line`'s directory 0, not the compilation unit's
`DW_AT_comp_dir`) nor a rule alone suffices without touching other names
(docs/design/HARDENING.md, D1b3b). The rule's refusals are
`compDirRefusal?`'s and `compDirFileRefusal?`'s. -/
def debugAsmArgs (o : Options) : Array String :=
  if o.codegen.debugLines then
    #[s!"-Wa,--gdwarf-{o.codegen.dwarfVersionOf}"] ++
      (if compDirRule o then #["-Xassembler", s!"--debug-prefix-map={o.cwd}={CUnit.debugCompDir o}"] else #[])
  else #[]

/-- The environment of a C unit's assemble step: at a debug level above
0, `PWD` set to the physical working directory (`Options.cwd`), which GNU
`as` 2.41 writes as the compilation directory before applying the rule
(`debugAsmArgs`): an inherited `PWD` naming the directory otherwise
(`$cwd/.`, a symbolic link to it, `/proc/self/cwd`) would escape the
rule. -/
def assembleEnv (o : Options) : Array (String × String) :=
  if o.codegen.debugLines then #[("PWD", o.cwd)] else #[]

/-- Why a C compile under `o` cannot get its compilation directory's rule
(`debugAsmArgs`), at a debug level above 0, when there is one
(`compDirRule`): the working directory contains `=`, at which `as` would
split the rule; or its mapped name still starts with it, so `as` would
map the name it writes again (with `as` 2.41, mapping `/var/tmp/x` to
`/var/tmp/x/logical` gives `/var/tmp/x/logical/logical` in the line
table's directory 0). Nothing to refuse without a rule (a plain `-g`,
or a map under which the directory maps to itself). -/
def compDirRefusal? (o : Options) : Option String :=
  if !compDirRule o then none
  else if o.cwd.contains '=' then
    some s!"lean-cc: the working directory '{o.cwd}' contains '=', so the assembler cannot be given the rule that maps the compilation directory under -fdebug-prefix-map= (it splits the rule at the first '='); compile from another directory, or without a map of it"
  else if o.cwd.isPrefixOf (CUnit.debugCompDir o) then
    some s!"lean-cc: -fdebug-prefix-map= maps the working directory '{o.cwd}' to '{CUnit.debugCompDir o}', which still starts with it, so the assembler's rule for the compilation directory would map that name again; use a map whose result is outside the working directory"
  else none

/-- Why the file names a C unit's line table names (`files`, already
mapped) cannot be assembled under its compilation directory's rule
(`debugAsmArgs`), when there is one: a mapped name that still starts
with the physical working directory would be mapped again by `as` (with
`as` 2.41 the rule also applies to the `.file` names). -/
def compDirFileRefusal? (o : Options) (path : String) (files : List String) : Option String :=
  if !compDirRule o then none else
    (files.find? (o.cwd.isPrefixOf ·)).map fun f =>
      s!"lean-cc: {path}: the line table names '{f}', which still starts with the working directory '{o.cwd}' after -fdebug-prefix-map=, so the assembler's rule for the compilation directory would map it again; add a map for it, or compile from another directory"

/-- The `-save-temps` option the host gcc gets: the user's effective one,
as GCC distinguishes them (`-save-temps=cwd` saves in the current
directory, bare `-save-temps` beside the output). -/
def saveTempsArgs (o : Options) : Array String :=
  match o.saveTemps with
  | some "obj" => #["-save-temps=obj"]
  | some "cwd" => #["-save-temps=cwd"]
  | some _ => #["-save-temps"]
  | none => #[]

def unusedWarning (i : Input) : String :=
  s!"lean-cc: warning: {i.path}: linker input file unused because linking not done"

/-- The options that select the assembler and the files it reads (`-B`,
`--sysroot`), as parsed (`Options.tools`): every host step that runs the
assembler gets them. -/
def toolSelection (o : Options) : Array String :=
  (o.tools.filter fun ws => ws.any fun a => a.startsWith "-B" || a.startsWith "--sysroot=").flatten

/-- A dependency-output option given through `-Wp,` or `-Xpreprocessor`
(`-M`, `-MM`, `-MD`, `-MMD`, `-MF…`). For compiled C the driver must write
the dependency file privately and publish it only after the compilation
succeeds; the preprocessor would read such an option after the driver's
own (GCC places the forwarded words later), so it cannot be redirected,
and it is refused. -/
def forwardedDepOutput (o : Options) : Option String :=
  ((cppFwdArgs o).find? fun a => ["-M", "-MM", "-MD", "-MMD", "-MF"].contains (a.name?.getD "")).bind
    (·.name?)

/-- The preprocessor-output options that reach the host side pass of
compiled C under `-save-temps` or `-H` (`compileSteps`): not `-dM` and the
other dumps, which would change the `.i` it writes (`-dM` would replace
it; `-dD`, `-dN`, `-dI` and `-dU` add to it), and which GCC keeps
out of the `-E` pass that writes its saved `.i` (it gives them to the
compiler proper, where `-dM` asks for an RTL dump). -/
def cppOutForCompile (o : Options) : Array String :=
  o.cppOutArgs.filter (["-H", "-P", "-C", "-CC"].contains ·)

/-- A path with `.` and empty components removed, to compare two names of
an output in the plan (`./out.o` is `out.o`). -/
def normPath (p : String) : String :=
  let abs := p.startsWith "/"
  let cs := (p.splitOn "/").filter fun c => c != "" && c != "."
  (if abs then "/" else "") ++ "/".intercalate cs

/-- A staged link's output as an entry of `Step.copy`'s `keep`: marked by
a leading NUL (no file name has one), so that only a regular file is
protected (`isKeptFile`; ack 129): an output that is a symbolic link
(`app -> app.d`, `app -> old-app`) adds no protection of its own (a
saved object it names is still kept by its own entry), and the dependency file
is written as GCC's preprocessor writes it. -/
def stagedKeep (p : String) : String := "\x00" ++ p

/-- Whether two names are one output by `normPath`, neither naming a
directory (ending in `/`, or with a last component `.` or `..`): `out.o/`
is not `out.o`, as a file cannot be opened there (#634; GCC refuses
`-MF out.o/`). -/
def samePath (a b : String) : Bool :=
  !dirLike a && !dirLike b && normPath a == normPath b
where
  /-- A name of a directory: ending in `/`, or a last component `.` or `..`. -/
  dirLike (p : String) : Bool := p.endsWith "/" || p == "." || p == ".." ||
    p.endsWith "/." || p.endsWith "/.."

/-- The linker options that are pure queries (issue #39): the linker
prints its answer and exits with status 0 before it reads an input or
writes an output, whatever else the command line says. GNU ld's
`--version` and `--help` (either dash; ld exits at once, as gold and
lld do). Not `-v` or `-V`: ld prints its version and goes on to link
(gcc's startup files are inputs, so it writes the output), and not
`--target-help`, `--print-*` and the like. -/
def ldQueryNames : List String := ["--version", "-version", "--help", "-help"]

/-- The linker options after which GNU ld writes no output, whatever
else the command line says (Codex round 2 on PR #128): the pure queries
(`ldQueryNames`), and `--target-help` and `--print-sysroot` (either
dash), which ld answers and then exits without linking, as measured with
the host's ld (`-v`, `-V`, `--verbose`, `--print-output-format`,
`--print-memory-usage` and `--print-map` print and link). For deciding whether a link to `/dev/null` wrote its
output, where no stamp can tell, or a staged link to its reserved
staging file, which exists before ld runs, so that existence alone cannot
tell (`linkerNoOutput`, `linkProduced`; #385, a4), and
whether an unstaged link's dependency file named after its output is
written (`depNamesLinkOutput`). -/
def ldNoOutputNames : List String :=
  ldQueryNames ++ ["--target-help", "-target-help", "--print-sysroot", "-print-sysroot"]

/-- The words the linker reads include an option of `ldNoOutputNames`, so
that it writes no output (Codex round 2 on PR #128), read as
`linkerQuery` reads them. -/
def linkerNoOutput (o : Options) : Bool :=
  o.mode == .link && (parseLdForwarded (linkerWords o.items)).toOption.any fun as =>
    as.any fun | .opt s none _ => ldNoOutputNames.contains s.name | _ => false

/-- Whether the dependency file the driver names itself (no user `-MF`)
is the link's own output (`-MD x.c -o app.d`, whose file is `app.d`):
then it is not written there (`/dev/null`, or the private copy not
published), as the link replaces it, so that a staged link or check
that fails leaves an earlier output as it was (#378's third review; an
unstaged link's output is ld's, which may remove it on failure). A link
that succeeds ends as GCC's, with the link's output; an unstaged
linker query that writes none (`linkerNoOutput`) leaves the dependency
file, as GCC does (#378's twentieth review), while a staged one
(`staged`) does not write it, as it fails after the link (#378's
twenty-first review). -/
def depNamesLinkOutput (o : Options) (i : Input) (staged : Bool := false) : Bool :=
  o.mode == .link && (staged || !linkerNoOutput o) && hasDepFile o && !userDepOpt o "-MF" &&
    o.output.any fun out => samePath (depFileDefault o i) out

/-- The refusal of a dependency-output option `w` forwarded to the
preprocessor (`forwardedDepOutput`) with C input (`compileSteps`, and
before the PIE probe). -/
def forwardedDepMsg (w : String) : String :=
  rejectMsg w "a dependency-output option given through -Wp, or -Xpreprocessor cannot be kept private until the compilation of C succeeds; give it directly (-MD, -MMD, -MF FILE)"

/-- A `-MG` with `-MD` or `-MMD`, which GCC's preprocessor refuses ("-MG
may only be used with -M or -MM"): the driver writes the dependency file
of compiled C itself (`DepSpec`), so it refuses it as GCC would, before any
step runs. -/
def mgWithDepFile (o : Options) : Bool :=
  hasDepFile o && (depArgsParsed o ++ cppFwdArgs o).any (·.name? == some "-MG")

/-- The refusal of `mgWithDepFile`. Not under `-###`, which runs no
preprocessor (as with GCC). -/
def mgDepMsg : String :=
  "lean-cc: '-MG': -MG may only be used with -M or -MM (as GCC's preprocessor refuses it)"

/-- A `-MQ` target that is empty once its leading `./` is dropped
(`DepFile.stripDot`: `-MQ ''`, `-MQ ./`), with `-MD` or `-MMD`, as its
words: refused, before any step runs, a restriction of the driver's own.
GCC 11's preprocessor fails on some uses of one (an internal compiler
error for `-MQ ''` alone, or after `-MT a`) and accepts others (`-MT a
-MQ '' -MQ x`), which the driver does not model. An empty `-MT` target
is GCC's, and is kept. -/
def emptyQuotedTarget (o : Options) : Option String :=
  if !hasDepFile o then none else
    ((depArgsParsed o ++ cppFwdArgs o).find? fun a =>
      a.name? == some "-MQ" && (a.value?.map fun v => (DepFile.stripDot v).isEmpty).getD false).map
      fun a => " ".intercalate a.words

/-- The refusal of `emptyQuotedTarget`'s option `w`. Not under `-###`,
which runs no preprocessor (as with GCC). -/
def emptyTargetMsg (w : String) : String :=
  s!"lean-cc: '{w}': an empty dependency target is not supported with -MQ (GCC's preprocessor fails on some uses of one)"

/-- The targets of the dependency file of compiled C: each `-MT` and
`-MQ` (with whether it is quoted, `-MQ`), in order, else the default
target, quoted (`depTargetDefault`). The plan reads a target given
through `-Wp,`/`-Xpreprocessor` too, as `userDepOpt` does; compiling C
refuses those forwarding options (`frontendOptions`), so a compiled C
input's targets are its direct options. -/
def depTargets (o : Options) (i : Input) : Array (String × Bool) :=
  let user := ((cppFwdArgs o ++ depArgsParsed o).filterMap fun a =>
    match a.name?, a.value? with
    | some "-MT", some v => some (v, false)
    | some "-MQ", some v => some (v, true)
    | _, _ => none).toArray
  if !user.isEmpty then user else
    match (depTargetDefault o i).toList with
    | [_, t] => #[(t, true)]
    | _ => #[]

/-- The dependency file of compiled C, written to the private `file`
(`DepSpec`): `-MP` adds a rule for each dependency but the main file.
(`-MMD` was read as `-MD`, `allDeps`: system headers are listed too.) -/
def depSpec (o : Options) (i : Input) (file : String) : DepSpec :=
  { file, targets := depTargets o i,
    phony := (depArgsParsed o ++ cppFwdArgs o).any (·.name? == some "-MP") }

/-- Steps that compile one compilable input to assembly in `asmFile`, and
then, unless `obj` is `none` (`-S`), assemble it to `obj`. `scratch` is a
private base name for this input's temporary files.

C is preprocessed by lean-c-frontend's built-in preprocessor as part of
its compilation (`Step.compile`), and its dependency file, if one is asked
for, is written from the files that preprocessing read (`DepSpec`,
`Driver/DepFile.lean`), so the dependencies are those of exactly what is
compiled (issue #540). Under `-save-temps` or `-H` a host `gcc -E` pass
runs first, a side pass that writes the `.i` that `-save-temps` keeps (as
`AUX.i`) and the include listing of `-H`, and no dependency file: the
host's predefined macros and headers are not the frontend's, so its `.i`
and listing can differ from what is compiled, and if it fails the
invocation fails. The dependency file is written privately and copied to
its place only after the compilation and the assembly succeeded, the
driver's own guarantee (GCC's preprocessor writes it as preprocessing
ends, so GCC can leave one after a failed compilation or assembly); with `-c`, GCC's object replaces a
dependency file of the same name, so none is copied then (none planned
for the same path, and none made at run time to another name of the
object, `Step.copy`'s `keep`). -/
def compileSteps (o : Options) (cpp : CppCommand) (i : Input) (scratch asmFile : String)
    (obj : Option String) (staged : Bool := false) : Except String (Array Step) := do
  let mut s : Array Step := #[]
  let mut deps : Option DepSpec := none
  let mut publish : Array Step := #[]
  if i.lang == .c then
    if let some w := forwardedDepOutput o then
      throw (forwardedDepMsg w)
    if let some w := bareDepOption o then
      unless o.dryRun do throw (bareDepMsg w)
    if mgWithDepFile o then
      unless o.dryRun do throw mgDepMsg
    if let some w := emptyQuotedTarget o then
      unless o.dryRun do throw (emptyTargetMsg w)
  if i.lang == .c && (o.saveTemps.isSome || o.cppOutArgs.contains "-H") then
    let pp := if o.saveTemps.isSome then auxBase o i ++ ".i" else scratch ++ ".i"
    let (cmd, args) := cpp { o with depArgs := #[] } i (cppOutForCompile o ++ #["-o", pp])
    s := s.push (.host "preprocess" cmd args true)
  if i.lang == .c && hasDepFile o then
    let depTmp := scratch ++ ".d"
    deps := some (depSpec o i depTmp)
    -- `-MF -` is standard output, never the object's file, `./-` say
    -- (#385, a6).
    if (depFile o i == "-" || !obj.any (samePath (depFile o i))) && !depNamesLinkOutput o i staged then
      publish := #[.copy #[depTmp] (depFile o i) (if depFile o i == "-" then #[] else obj.toArray)]
  s := s.push (.compile i asmFile deps)
  if let some ob := obj then
    let gen ← generatedAsmArgs o
    s := s.push (.host "assemble" "gcc"
      (#["-c"] ++ toolSelection o ++ gen ++ (if i.lang == .c then debugAsmArgs o else #[]) ++
        #["-x", "assembler", asmFile, "-o", ob]) (setEnv := if i.lang == .c then assembleEnv o else #[]))
  return s ++ publish

/-- The plan for `-E`, `-M` and `-MM`. -/
def planPreprocess (o : Options) (cpp : CppCommand) : Except String Plan := do
  -- Only these produce preprocessor output; others (objects, …) are unused, as in GCC.
  let ins := o.inputs.filter fun i => i.lang == .c || i.lang == .asmCpp || i.lang == .cpp_output
  if ins.isEmpty then throw "lean-cc: no input files"
  -- `-M`/`-MM` alone imply preprocessing, but, as with GCC, not a language for stdin.
  if o.stdinNoLang && o.mode != .preprocess then
    throw "lean-cc: -E or -x required when input is from standard input"
  if o.output.isSome && ins.size > 1 && !o.depsOnly then
    throw "lean-cc: cannot specify -o with -E and multiple files"
  -- C source is preprocessed in a dialect of an edition lean-cc
  -- implements, as it is compiled (`cEdition`), and so is preprocessed
  -- C (`.i`): lean-cc checks its dialect and delegates to GCC, which
  -- skips preprocessing of this input (its output is empty; its
  -- compile is refused in `compileToAsm`); assembly
  -- with preprocessing (`.S`) is the host's.
  if ins.any (fun i => i.lang == .c || i.lang == .cpp_output) then discard <| cEdition o
  let out := match o.output with | some f => #["-o", f] | none => #[]
  let mut p : Plan := {}
  for i in ins do
    if i.lang == .c then
      let (cmd, args) := cpp o i (o.cppOutArgs ++ depDefaults o i ++ out)
      p := p.push (.host "preprocess" cmd args)
    else
      p := p.push (.host "preprocess" "gcc"
        (#["-E"] ++ cppCommon o ++ o.cppOutArgs ++ out ++ #["-x", langFlag i.lang, i.path]))
  return p

/-- One dependency file for every unit whose dependency file is the same
path (`normPath`): several inputs with one `-MF`, a link of several
inputs with `-o` (`-MD a.c b.c -o app`, whose units' files are all
`app.d`), or two inputs with one stem (`-c -MD d1/x.S d2/x.S`, both
`x.d`). GCC writes each unit's rule to it in turn, so only the last
unit's survives and a change to a header only an earlier unit read can
leave the output stale (where the dependency file is the build's only
record of it); here each unit writes its own private file
(a host step that preprocesses assembly given a last `-MF`, which gcc
takes, `TMP/dep-N.d`; plain assembly writes no preprocessor dependency
file) and one copy, after the
last of them, publishes them all, in the order of the inputs (Make takes
the prerequisites of every rule of a target). Standard output (`-MF -`)
takes each unit's in turn already. -/
def shareDepFiles (tmp : String) (steps : Array Step) (asmDeps : Std.HashMap Nat String) (guarded : Bool) :
    Array Step := Id.run do
  -- Each step's dependency file: a copy's destination, or the one a host
  -- step that preprocesses assembly writes (`asmDeps`, by the step's
  -- position, as `planBuild` names it), standard output and `/dev/null`
  -- aside.
  let dests : Array (Option String) := (List.range steps.size).toArray.map fun k =>
    let d? := match steps[k]! with
      | .copy #[_] dst _ => some dst
      | .host .. => asmDeps.get? k
      | _ => none
    d?.filter fun d => d != "-" && d != "/dev/null"
  -- How many units write each file (by `normPath`), and the last of them.
  let mut count : Std.HashMap String Nat := {}
  let mut last : Std.HashMap String Nat := {}
  for k in [0:steps.size] do
    if let some d := dests[k]! then
      count := count.insert (normPath d) (count.getD (normPath d) 0 + 1)
      last := last.insert (normPath d) k
  let mut out : Array Step := #[]
  -- Each file's sources so far, the last first.
  let mut srcs : Std.HashMap String (List String) := {}
  let mut n := 0
  for k in [0:steps.size] do
    let st := steps[k]!
    let some d := dests[k]! | out := out.push st; continue
    let key := normPath d
    -- A file of one unit is published as it is, but with `guarded` (an
    -- object to keep, `Step.copy`) one an assembly step writes is
    -- published by a copy too, which checks it.
    let lone := match st with | .host .. => !guarded | _ => true
    if count.getD key 0 < 2 && lone then out := out.push st; continue
    -- This unit's private file: a host step's last `-MF`, which gcc
    -- takes, or the compilation's own.
    let mut src := ""
    match st with
    | .host stg cmd args side env =>
      src := tmp ++ s!"/dep-{n}.d"
      n := n + 1
      out := out.push (.host stg cmd (args ++ #["-MF", src]) side env)
    | .copy ss _ _ => src := ss[0]!
    | _ => out := out.push st
    srcs := srcs.insert key (src :: srcs.getD key [])
    if last.get? key == some k then out := out.push (.copy (srcs.getD key []).reverse.toArray d)
  return out

/-- The plan for `-S`, `-c` and linking. `tmp` is a private temporary
directory. `linkOut`, if given, is where the link step writes instead of
the output (`build`'s staging path, published only after the post-link
step passes); nothing else derived from the output changes. -/
def planBuild (o : Options) (cpp : CppCommand) (tmp : String) (linkOut : Option String := none)
    (staged : Bool := false) :
    Except String Plan := do
  if o.stdinNoLang then throw "lean-cc: -E or -x required when input is from standard input"
  let ins := o.inputs
  let save := o.saveTemps.isSome
  let mut p : Plan := {}
  -- The dependency file each host step that preprocesses assembly writes
  -- (by the step's position), for `shareDepFiles`: with `-MD` or `-MMD`
  -- given directly (then gcc ignores `DEPENDENCIES_OUTPUT` and
  -- `SUNPRO_DEPENDENCIES`), and no file forwarded with `-Wp,` or
  -- `-Xpreprocessor` (a driver-level `-MF` loses to a forwarded `-MF`,
  -- `-MD` or `-MMD`, so that file is left to gcc; a forwarded `-M` or
  -- `-MM` changes only the mode, and the driver's file is still the one
  -- written, #654's first review).
  let mut asmDeps : Std.HashMap Nat String := {}
  let fwdFile := (cppFwdArgs o).any fun a => ["-MD", "-MMD", "-MF"].contains (a.name?.getD "")
  -- A forwarded `-M` or `-MM` with a direct `-MF` and no `-MD`: gcc's
  -- preprocessor writes that file too (#654's third review).
  let fwdMode := (cppFwdArgs o).any fun a => ["-M", "-MM"].contains (a.name?.getD "")
  let writesDep := hasDepFile o || (fwdMode && (depArgsParsed o).any (·.name? == some "-MF"))
  let asmDep (i : Input) : Option String :=
    if i.lang == .asmCpp && writesDep && !fwdFile &&
        !depNamesLinkOutput o i staged then some (depFile o i) else none
  -- The objects no dependency file replaces (`Step.copy`): `-c`'s, a
  -- link's saved ones (`-save-temps`), and a staged link's output.
  let mut objs : Array String := #[]
  match o.mode with
  | .assemble =>
    let outs := ins.filter fun i => isCompilable i || i.lang == .asmCpp
    if o.output.isSome && outs.size > 1 then
      throw "lean-cc: cannot specify -o with -S and multiple files"
    let mut n := 0
    for i in ins do
      if isCompilable i then
        let scratch := tmp ++ s!"/{n}-{stem i.path}"
        n := n + 1
        for s in ← compileSteps o cpp i scratch (o.output.getD (stem i.path ++ ".s")) none do
          p := p.push s
      else if i.lang == .asmCpp then
        -- As with GCC, `-S` on assembly with preprocessing preprocesses it
        -- to standard output; `-o` still names the dependency file and
        -- its target (`-S -MD x.S -o sub/e.s` writes `sub/e.d`, for
        -- `sub/e.s`).
        if let some d := asmDep i then asmDeps := asmDeps.insert p.steps.size d
        p := p.push (.host "preprocess" "gcc" (#["-E"] ++ cppCommon o ++ o.cppOutArgs ++ depDefaults o i ++
          #["-x", langFlag i.lang, i.path]))
      else if i.lang != .asm then
        p := { p with warnings := p.warnings.push (unusedWarning i) }
  | .compile =>
    let objIns := ins.filter fun i => isCompilable i || i.lang == .asm || i.lang == .asmCpp
    if o.output.isSome && objIns.size > 1 then
      throw "lean-cc: cannot specify -o with -c and multiple files"
    let mut n := 0
    for i in ins do
      let out := o.output.getD (stem i.path ++ ".o")
      if isCompilable i || i.lang == .asm || i.lang == .asmCpp then objs := objs.push out
      if isCompilable i then
        let scratch := tmp ++ s!"/{n}-{stem i.path}"
        let asmFile := if save then auxBase o i ++ ".s" else scratch ++ ".s"
        n := n + 1
        for s in ← compileSteps o cpp i scratch asmFile (some out) do p := p.push s
      else if i.lang == .asm || i.lang == .asmCpp then
        if let some d := asmDep i then asmDeps := asmDeps.insert p.steps.size d
        p := p.push (.host "assemble" "gcc"
          (#["-c"] ++ cppCommon o ++ o.cppOutArgs ++ o.asmArgs ++ saveTempsArgs o ++
            #["-x", langFlag i.lang, i.path, "-o", out]))
      else
        p := { p with warnings := p.warnings.push (unusedWarning i) }
  | _ =>
    -- A staged link's earlier output too (#634): a dependency file that
    -- is it under another name (`app.d` a symbolic link to `app`) is not
    -- written, as for `depNamesLinkOutput`'s, so that a link or check
    -- that fails leaves it as it was.
    if staged then objs := objs.push (stagedKeep (o.output.getD "a.out"))
    let mut linkArgs : Array String := #[]
    let mut n := 0
    for it in o.items do
      match it with
      | .arg a => linkArgs := linkArgs.push a
      | .input i =>
        let scratch := tmp ++ s!"/{n}-{stem i.path}"
        let base := if save then auxBase o i else scratch
        if save && (isCompilable i || i.lang == .asm || i.lang == .asmCpp) then objs := objs.push (base ++ ".o")
        if isCompilable i then
          n := n + 1
          for s in ← compileSteps o cpp i scratch (base ++ ".s") (some (base ++ ".o")) staged do
            p := p.push s
          linkArgs := linkArgs.push (base ++ ".o")
        else if i.lang == .asm || i.lang == .asmCpp then
          n := n + 1
          if let some d := asmDep i then asmDeps := asmDeps.insert p.steps.size d
          p := p.push (.host "assemble" "gcc"
            (#["-c"] ++ cppCommon o ++ o.cppOutArgs ++
              (if depNamesLinkOutput o i staged then #["-MF", "/dev/null"] ++ depTargetDefault o i else depDefaults o i) ++
              o.asmArgs ++ saveTempsArgs o ++ #["-x", langFlag i.lang, i.path, "-o", base ++ ".o"]))
          linkArgs := linkArgs.push (base ++ ".o")
        else
          linkArgs := linkArgs.push i.path
    -- Without `-o` or `linkOut`, the line is gcc's own: `build` passes
    -- the explicit default (`defaultLinkOut`, `-o a.out`) as `linkOut`
    -- for every link but a pure linker query (Meson's `-Wl,--version`
    -- probe), and the staging path for a staged one.
    p := p.push (.host "link" "gcc" (linkArgs ++ (match linkOut <|> o.output with | some f => #["-o", f] | none => #[])))
  -- Every copy keeps every object (another unit's too: `-c -MD -MF a.o
  -- a.c b.c`, where GCC's second preprocessor replaces `a.o`, a
  -- departure from GCC).
  let steps := (shareDepFiles tmp p.steps asmDeps (!objs.isEmpty)).map fun
    | .copy ss d k => .copy ss d (if d == "-" || objs.isEmpty then k else objs)
    | st => st
  return { p with steps }

/-- Quote one word as `-###` does. -/
def quoteWord (s : String) : String :=
  "\"" ++ s.foldl (fun acc c => if c == '"' || c == '\\' then acc.push '\\' |>.push c else acc.push c) "" ++ "\""

/-- The dependency options a compilation step carries out, as `-###`
shows them: `-MD` (`-MMD` too: `allDeps`), `-MF` and the private file, `-MP`, and the
targets in GCC's order (`DepFile.orderTargets`). -/
def depWords : Option DepSpec → List String
  | none => []
  | some d => ["-MD", "-MF", d.file] ++ (if d.phony then ["-MP"] else []) ++
    (DepFile.orderTargets d.targets).toList.flatMap fun (t, q) => [if q then "-MQ" else "-MT", t]

/-- A step as `-###` and `-v` print it. The in-process compilation is shown
as the pseudo-command `lean-cc -cc1`; it is not a separate program. A
host step's environment settings (`PWD` for a C unit's assembly at a
debug level above 0, `assembleEnv`) come first, as shell assignments. -/
def showStep : Step → String
  | .compile i out d => " " ++ " ".intercalate ((["lean-cc", "-cc1", i.path, "-o", out] ++ depWords d).map quoteWord)
  | .host _ cmd args _ env => " " ++ " ".intercalate (env.toList.map (fun (k, v) => k ++ "=" ++ quoteWord v) ++
      (cmd :: args.toList).map quoteWord)
  | .copy srcs dst _ => " " ++ " ".intercalate ((["lean-cc", "-copy"] ++ srcs.toList ++ [dst]).map quoteWord)

/-- The environment of the code-model probe (`hostPieLevel`): the dependency-output
variables (`CUnit.replayClearedEnv`) unset, with which the host
preprocessor would write a dependency file (#187's third review). -/
def probeEnv : Array (String × Option String) := CUnit.replayClearedEnv.toArray.map (·, none)

/-- The macros the PIE level predefines, in this order: `__pie__`,
`__PIE__`, `__pic__`, `__PIC__` (`Frontend.pieMacros`). -/
def pieMacroList : List String := ["__pie__", "__PIE__", "__pic__", "__PIC__"]

/-- The definitions of the PIE macros (`pieMacroList`) in a `-dM` dump:
each the text after its name, or none. A function-like definition
(`#define __PIE__(x) …`, C17 6.10.3p10) is its text from the
parenthesis, so it is no level (#378's first review). -/
def pieDefsIn (dump : String) : List (Option String) :=
  let ls := dump.splitOn "\n"
  pieMacroList.map fun m => ls.findSome? fun l => do
    let rest := (← l.dropPrefix? s!"#define {m}").toString
    if rest.startsWith " " || rest.startsWith "(" then some rest else none

/-- **The definitions of the PIE macros in the host gcc's preprocessor**
(`pieMacroList`, each the text after its name in gcc's `-dM` dump, or
none), given `args` (the bare baseline, `hostBaseline`), read from one
`gcc -E -dM` of `/dev/null` with `-nostdinc`, so that no header is
included (GCC otherwise includes `stdc-predef.h`): only gcc's own
predefined macros are read (`pieDefsIn`). If gcc fails, its
diagnostic. -/
def pieDump? (args : Array String) : IO (Except String (List (Option String))) := do
  let args := args ++ #["-Xpreprocessor", "-nostdinc", "-E", "-Xpreprocessor", "-dM", "-x", "c", "/dev/null"]
  let out ← IO.Process.output { cmd := "gcc", args, env := probeEnv }
  if out.exitCode != 0 then return .error out.stderr.trimAscii.toString
  return .ok (pieDefsIn out.stdout)

/-- The PIE level of the four macros' definitions: the level in each, or
none of them (#187's fifteenth review). -/
def pieLevelIn : List (Option String) → Option Nat
  | [some " 1", some " 1", some " 1", some " 1"] => some 1
  | [some " 2", some " 2", some " 2", some " 2"] => some 2
  | [none, none, none, none] => some 0
  | _ => none

/-- **The PIE level the host gcc's preprocessor predefines by default**:
its `__PIE__` given none of the eight code-model flags (`-f[no-]pie`,
`-f[no-]PIE`, `-f[no-]pic`, `-f[no-]PIC`), or 0, from `pieDump?` of
`args`. A default of `-fpic` or
`-fPIC` without PIE (`__PIC__` without `__PIE__`), which no supported
host has, is refused, and a failure of gcc's is this driver's. -/
def hostPieLevel (args : Array String := #[]) : IO Nat := do
  match ← pieDump? args with
  | .error e => die s!"lean-cc: cannot read the host gcc's compile default (gcc -E -dM failed: {e})"
  | .ok vs =>
    let some n := pieLevelIn vs
      | die "lean-cc: the host gcc's compile default is not -fpie, -fPIE or -fno-pie (its __PIE__ and __PIC__), which lean-cc does not support"
    return n

/-- The device and inode of each path (following symbolic links), so that
two names of one file (hard links) are recognised. -/
def fileIds (paths : Array String) : IO (Array String) := do
  -- In batches of at most 16 KiB of paths (and at least one path), so
  -- that a long list (a unit's every header) stays within the host's
  -- argument-size limit, whatever the paths' lengths.
  let mut batches : Array (Array String) := #[]
  let mut cur : Array String := #[]
  let mut bytes := 0
  for p in paths do
    if !cur.isEmpty && bytes + p.utf8ByteSize + 1 > 16384 then
      batches := batches.push cur; cur := #[]; bytes := 0
    cur := cur.push p; bytes := bytes + p.utf8ByteSize + 1
  unless cur.isEmpty do batches := batches.push cur
  let mut ids := #[]
  for batch in batches do
    let out ← IO.Process.output { cmd := "stat", args := #["-L", "-c", "%d:%i", "--"] ++ batch }
    let got := (out.stdout.splitOn "\n").filter (· != "") |>.toArray
    if out.exitCode != 0 || got.size != batch.size then
      die s!"lean-cc: cannot identify the files {batch.toList}"
    ids := ids ++ got
  return ids

/-- Is the file `f` one of the files `reads` (the same real path, or the
same device and inode)? For the AST record (`writeAstRecord`). -/
def isOneOf (f : String) (reads : List String) : IO Bool := do
  unless ← System.FilePath.pathExists f do return false
  let fr ← IO.FS.realPath f
  let rs ← reads.eraseDups.filterM fun (r : String) => System.FilePath.pathExists r
  for r in rs do
    if (← IO.FS.realPath r) == fr then return true
  let ids ← fileIds (#[f] ++ rs.toArray)
  return ids.toList.tail.contains (ids[0]!)

def runOrDie (cmd : String) (args : Array String) (env : Array (String × Option String) := #[]) : IO Unit := do
  let child ← IO.Process.spawn { cmd, args, env, stdin := .inherit, stdout := .inherit, stderr := .inherit }
  let rc ← child.wait
  if rc != 0 then die s!"lean-cc: '{cmd}' failed with exit status {rc}"

/-- Write assembly to a file (`CUnit.writeFileChecked`), or to standard
output for `-o -` (`CUnit.writeStdoutChecked`). -/
def writeOut (path : String) (s : String) : IO Unit :=
  if path == "-" then CUnit.writeStdoutChecked s.toUTF8 else CUnit.writeFileChecked path s.toUTF8

/-- What the backend's compilation of one input gives (the `compile`
function of `build`): its assembly text and, for C, the files its
preprocessing read (headers and `#embed` resources, in the order of their
first read; not the main file's first load, though an
`#include` of the main file is a read, which `DepFile.deps` drops), from
which `execute` writes a dependency file (`Step.compile`); `none` if no
dependency file is asked for or the preprocessor did not report them. -/
structure CompileOut where
  asm : String
  reads : Option (Array String)

/-- Whether `dst` is one of the files `keep`. If `dst` exists: by device
and inode, symbolic links followed, as `stat -L` reports them (one `stat`
of `dst`, and one of all of `keep`; those that do not exist give no
line; a name that is just a dash gets a leading `./`, as GNU `stat`
takes a lone dash for its standard input; every lookup runs with
`LC_ALL=C`, so that a diagnostic is never in a locale's non-UTF-8 bytes,
#654's eighth review). If not, and `dst` is a
symbolic link (a dangling one to a staged link's output not yet made;
#654's reviews, narrowed by ack 123): the link is read once, and its
target, which must not be a link itself or name a directory
(`samePath.dirLike`), is a member of `keep` that does not exist and is
no link either if both are one name in one directory (the directory's
device and inode, and the last component). A longer chain of links is
not followed: its write goes ahead. A missing `dst` that is no link is
written. A staged output (`stagedKeep`) that is a symbolic link keeps
nothing (ack 129). -/
def isKeptFile (dst : String) (keep : Array String) : IO Bool := do
  let lit (p : String) := if p == "-" then "./-" else p
  let isLink (p : String) : IO Bool := do
    try pure ((← System.FilePath.symlinkMetadata p).type == .symlink) catch _ => pure false
  let absent (p : String) : IO Bool := do
    try let _ ← System.FilePath.symlinkMetadata p; pure false catch _ => pure true
  -- The target of the link `p`, read once (bytes that are not UTF-8: none),
  -- relative to `p`'s directory; none for a name of a directory.
  let linkTarget (p : String) : IO (Option String) := do
    let r ← IO.Process.output { cmd := "readlink", args := #["-z", "--", p], env := #[("LC_ALL", some "C")] } |>.toBaseIO
    let .ok r := r | return none
    if r.exitCode != 0 then return none
    let t := (r.stdout.dropSuffix "\x00").toString
    if t.isEmpty || samePath.dirLike t then return none
    return some <| if t.startsWith "/" then t else
      match (System.FilePath.mk p).parent with
      | some d => (d / t).toString
      | none => t
  -- One name in one directory: the directory's device and inode, and the
  -- last component.
  let key (p : String) : IO (Option (String × String)) := do
    if samePath.dirLike p then return none
    let fp := System.FilePath.mk p
    let some leaf := fp.fileName | return none
    let dir := (fp.parent.map (·.toString)).getD "."
    let dir := if dir.isEmpty then "." else dir
    let st ← IO.Process.output { cmd := "stat", args := #["-L", "-c", "%d:%i", "--", lit dir], env := #[("LC_ALL", some "C")] }
    if st.exitCode != 0 then return none
    return some (st.stdout.trimAscii.toString, leaf)
  -- A staged output (`stagedKeep`) that is a symbolic link keeps nothing
  -- (ack 129).
  let keep : Array String ← keep.filterMapM fun (k : String) => do
    let some (n : String) := (k.dropPrefix? "\x00").map (·.toString) | return some k
    return if ← isLink n then (none : Option String) else some n
  if keep.isEmpty then return false
  let d ← IO.Process.output { cmd := "stat", args := #["-L", "-c", "%d:%i", "--", lit dst], env := #[("LC_ALL", some "C")] }
  if d.exitCode != 0 then
    if !(← isLink dst) then return false
    let missing ← keep.filterM absent
    if missing.isEmpty then return false
    let some target ← linkTarget dst | return false
    unless ← absent target do return false
    let some kt ← key target | return false
    for k in missing do
      if (← key k) == some kt then return true
    return false
  let id := d.stdout.trimAscii.toString
  let ks ← IO.Process.output { cmd := "stat", args := #["-L", "-c", "%d:%i", "--"] ++ keep.map lit, env := #[("LC_ALL", some "C")] }
  return (ks.stdout.splitOn "\n").any (· == id)

/-- Run a plan, or print it under `-###`. Under `-v` each step is printed
before it runs, and the host steps get `-v` too, so that their own
details (include search list, the linker command line) are reported as
GCC reports them. -/
def execute (ref : IO.Ref Timing) (o : Options) (compile : Input → IO CompileOut) (p : Plan) : IO Unit := do
  for w in p.warnings do IO.eprintln w
  if o.dryRun then
    for s in p.steps do IO.eprintln (showStep s)
    return
  for s in p.steps do
    if o.verbose then IO.eprintln (showStep s)
    match s with
    | .compile source out deps =>
      let r ← compile source
      -- The private dependency file first (from the files the
      -- compilation's preprocessing read, issue #540), so that a failure
      -- there leaves the assembly output as it was.
      if let some d := deps then
        let some reads := r.reads |
          die s!"lean-cc: {source.path}: the dependency file cannot be written: the preprocessor did not report the files it read"
        let text := DepFile.rule (DepFile.orderTargets d.targets) (DepFile.deps source.path reads) d.phony
        CUnit.writeFileChecked d.file text.toUTF8
      writeOut out r.asm
    | .copy srcs dst keep =>
      if ← isKeptFile dst keep then continue
      let mut b := ByteArray.empty
      for src in srcs do b := b ++ (← IO.FS.readBinFile src)
      if dst == "-" then CUnit.writeStdoutChecked b else CUnit.writeFileChecked dst b
    | .host stage cmd args side setEnv =>
      let args := if o.verbose && cmd == "gcc" then #["-v"] ++ args else args
      -- The link's messages and map in the C locale, which the driver
      -- reads (`UnitRecord.mapOwners`; PR 61's fourth review).
      let env := (if side then (depEnvVars.map (·, none)).toArray
        else if stage == "link" then #[("LC_ALL", some "C")] else #[]) ++ setEnv.map fun (k, v) => (k, some v)
      timed ref s!"host:{stage}" (runOrDie cmd args env)

/-- Refuse an output path that is also an input, as GCC does: unless the
output is standard output (`-`) or `/dev/null`, each input is compared
with it by real path, a name that does not resolve by its spelling
(GCC's `canonical_filename_eq` with `lrealpath`; so `-S missing.c -o
missing.c` is refused and `-E -x c /dev/null -o /dev/null` is not, #385,
a7); otherwise a link could overwrite its own source. -/
def checkOutputNotInput (o : Options) : IO Unit := do
  let some out := o.output | return
  if out == "-" || out == "/dev/null" then return
  let canon (p : String) : IO String := do
    match ← (IO.FS.realPath p).toBaseIO with
    | .ok r => pure r.toString
    | .error _ => pure p
  let outC ← canon out
  for i in o.inputs do
    if i.path != "-" && (← canon i.path) == outC then
      die s!"lean-cc: input file '{i.path}' is the same as output file"

/-! ## Linker queries -/

/-- A link that is a pure linker query (issue #39: Meson's probe
`cc -Wl,--version`): an option of `ldQueryNames` among the words the
linker reads, read with their operands (`linkerWords`,
`parseLdForwarded`: in `-Wl,-Map,--version` the map is `--version`). It
links no executable, so it is no unchecked link (`uncheckedFinalLink`):
it gets no note, and `-fvcc-require-image-check` does not refuse it.
With C compiled here it is refused (`linkRefusal`): there is no image to
check. -/
def linkerQuery (o : Options) : Bool :=
  o.mode == .link && (parseLdForwarded (linkerWords o.items)).toOption.any fun as =>
    as.any fun | .opt s none _ => ldQueryNames.contains s.name | _ => false

/-- The `-o` an unstaged link without one is given: gcc's default,
`a.out`, explicitly, so that a linker script's `OUTPUT` cannot send the
link elsewhere than the output the driver then reads for records (#378's
second review), shown by `-###` too (its third); none for a pure linker
query, to which this adds no `-o` (a link of foreign objects alone,
Meson's `-Wl,--version` probe, then runs gcc's own line; with recorded
units the driver still adds the check's arguments, and, when staged, the
private map and the staging `-o`). -/
def defaultLinkOut (o : Options) : Option String :=
  if o.mode == .link && o.output.isNone && !linkerQuery o then some "a.out" else none

/-- An entry's metadata, not followed if it is a symbolic link (the
`lstat` of the entry), numeric (PR #43's second review: `stat`'s `%F`
names the file type in the user's language): device, inode, owner,
group and mode (file type and permission bits). -/
structure EntryInfo where
  dev : Nat
  ino : Nat
  uid : Nat
  gid : Nat
  mode : Nat
  deriving BEq, Repr

/-- The value of a string of hexadecimal digits (`stat`'s `%f`). -/
def hexValue? (s : String) : Option Nat :=
  if s.isEmpty then none else
  s.toList.foldlM (init := 0) fun n c =>
    if '0' ≤ c && c ≤ '9' then some (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c && c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10))
    else none

/-- `stat -c '%d %i %u %g %f'`'s line: decimal device, inode, owner and
group, and the mode in hexadecimal. -/
def parseEntryInfo (line : String) : Option EntryInfo :=
  match (line.trimAscii.toString.splitOn " ") with
  | [d, i, u, g, f] => do
    pure { dev := ← d.toNat?, ino := ← i.toNat?, uid := ← u.toNat?, gid := ← g.toNat?, mode := ← hexValue? f }
  | _ => none

/-- The metadata of the entry at `p` (`stat` without `-L`, numeric, in
the C locale); `none` if there is no entry. -/
def entryInfo (p : String) : IO (Option EntryInfo) := do
  let r ← IO.Process.output
    { cmd := "stat", args := #["-c", "%d %i %u %g %f", "--", p], env := #[("LC_ALL", some "C")] }
  if r.exitCode != 0 then return none
  return parseEntryInfo r.stdout

/-- A fresh private directory (`mktemp -d`: owner-only, 0700 less what
the umask removes, an unpredictable name `PREFIXXXXXXX`) in `TMPDIR` if
its real path is a directory, else `/tmp` (main's fallback for a
missing or unresolvable one, as GCC passes over a `TMPDIR` that does not
exist; main also passed over one other users can write, which this
does not); `tmpdir` overrides `TMPDIR` (for
the tests). The root is taken by its real path, so the name returned is
absolute (a relative `TMPDIR` would not be after the replay enters the
recorded directory, #378's second review). Only `mktemp`'s terminating
newline is stripped from its output. -/
def freshTempDir (pre : String) (tmpdir : Option String := none) : IO (Except String String) := do
  let t ← match tmpdir with
    | some t => pure (some t)
    | none => IO.getEnv "TMPDIR"
  let real (d : String) : IO (Option String) := do
    match ← (IO.FS.realPath d).toBaseIO with
    | .ok r => return if ← r.isDir then some r.toString else none
    | .error _ => return none
  let root ← match ← (match t with | some t => if t.isEmpty then pure none else real t | none => pure none) with
    | some r => pure r
    | none => pure ((← real "/tmp").getD "/tmp")
  let r ← IO.Process.output { cmd := "mktemp", args := #["-d", "-p", root, pre ++ "XXXXXX"] }
  if r.exitCode != 0 then return .error s!"cannot create a private directory in {root}: {r.stderr.trimAscii}"
  return .ok (if r.stdout.endsWith "\n" then String.ofList r.stdout.toList.dropLast else r.stdout)

/-- The build's scratch directory (`freshTempDir`, `lean-cc.XXXXXX`). -/
def mkTempDir (tmpdir : Option String := none) : IO String := do
  match ← freshTempDir "lean-cc." tmpdir with
  | .ok d => return d
  | .error e => die s!"lean-cc: {e}"

/-- Every input file must exist, as GCC checks before running anything. -/
def checkInputsExist (o : Options) : IO Unit := do
  for i in o.inputs do
    if i.path != "-" && !(← System.FilePath.pathExists i.path) then
      die s!"lean-cc: error: {i.path}: No such file or directory"

/-- `-E`, `-M` and `-MM`. -/
def preprocess (ref : IO.Ref Timing) (o : Options) (cpp : CppCommand := hostCpp) : IO Unit := do
  -- `-###` only prints the plan: no input need exist (as with GCC).
  unless o.dryRun do checkInputsExist o
  match planPreprocess o cpp with
  | .error e => die e
  | .ok p => execute ref o (fun _ => pure { asm := "", reads := none }) p

/-- The scratch directory `-###` shows: it prints the plan without
creating one. -/
def dryRunScratch : String := "/tmp/lean-cc.XXXXXX"

/-- The name of the staged image in its private staging directory
(`stagingPath`): short, so that the path fits wherever the output's does
less a short directory name (PR 21's ninth review: a valid output name
near the file system's name-length limit would not fit with a suffix). -/
def stagedName : String := "image"

/-- A private staging directory (`stagingPath`): its path; and the
output's directory by its real path, resolved once before the staging
(`outDir`), with the output's name in it (`outName`; PR #43's
fourth review). -/
structure Staging where
  dir : String
  outDir : String
  outName : String

/-- The staged image in the staging directory. -/
def Staging.path (s : Staging) : String := (System.FilePath.mk s.dir / stagedName).toString

/-- The output, in the validated real directory. -/
def Staging.out (s : Staging) : String := (System.FilePath.mk s.outDir / s.outName).toString

/-- Remove what the staging made, and nothing else (PR #43's first
review): no recursive removal and no symbolic link followed: the file
`stagedName` in it, unlinked (a symbolic link there would be removed,
not followed), then the directory, by `rmdir` (which removes only an
empty directory, and never follows a link). Anything else is left. -/
def Staging.cleanup (s : Staging) : IO Unit := do
  if (← entryInfo s.path).isSome then
    try IO.FS.removeFile s.path catch _ => pure ()
  try IO.FS.removeDir s.dir catch _ => pure ()

/-- `n` in octal digits (for `chmod`). -/
def octal (n : Nat) : String :=
  if n < 8 then toString n else octal (n / 8) ++ toString (n % 8)

/-- A fresh name for the private directory of a publication:
`.lean-cc-` and 16 random hexadecimal digits. -/
def freshName : IO String := do
  let b ← IO.getRandomBytes 8
  let hex := fun (n : Nat) => if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  return ".lean-cc-" ++ String.ofList (b.toList.flatMap fun x => [hex (x.toNat / 16), hex (x.toNat % 16)])

/-- The process's file mode creation mask (`umask`, read by `sh -c
umask`, which inherits it). -/
def currentUmask : IO Nat := do
  let r ← IO.Process.output { cmd := "sh", args := #["-c", "umask"], env := #[("LC_ALL", some "C")] }
  let t := r.stdout.trimAscii.toString
  if r.exitCode != 0 || t.isEmpty || !t.all (fun c => '0' ≤ c && c ≤ '7') then
    throw (IO.userError s!"cannot read the umask: {r.stderr.trimAscii}")
  return t.foldl (fun n c => n * 8 + (c.toNat - 48)) 0

/-- The permission bits GNU ld gives its output (issue #65): those of the
file as created (`created`: under the umask, or the directory's default
access control list), with, for an executable (`exec`), the execute bits
the umask allows added (BFD's `bfd_close`). -/
def linkerMode (created umask : Nat) (exec : Bool) : Nat :=
  if exec then (created ||| (0o111 &&& (0o777 - (umask &&& 0o777)))) &&& 0o777 else created &&& 0o777

/-- Set the permission bits of `f` to `m` (`chmod`). -/
def chmodFile (f : String) (m : Nat) : IO Unit := do
  let r ← IO.Process.output { cmd := "chmod", args := #[octal m, "--", f] }
  if r.exitCode != 0 then throw (IO.userError s!"setting the mode of {f}: {r.stderr.trimAscii}")

/-- Publish the checked image at the output (PR #43's third to fifth
reviews). One path, on
every file system layout (PR #43's fifth review). In the output's
directory (`Staging.outDir`: its real path) a private
directory is made, under a fresh name, by `mkdir -m 0700`, which creates
it or fails, never following or reusing an entry there (a name taken by
anything, a FIFO or a symbolic link included, is passed over for
another) (a set-group-ID bit it inherits gives it, and the file in it,
the directory's group, as a linker writing there would). In it the checked bytes are
written to a new file (`O_CREAT|O_EXCL`, `.writeNew`), flushed (an error
writing or flushing refuses), given the mode the linker would have
given it there (`linkerMode`: as created in the private directory,
which has the output directory's default access control list, so under
the umask or that list, with the execute bits the umask allows if the
checked file is executable; issue #65), and renamed onto the output;
then the private directory is removed. No other user can open the copy
before the rename, whatever the umask or a default access control list:
the directory is private. On any failure, a tool that cannot be started
included, the file and the (then empty) directory are removed, and the
build is refused. `shown` is the output's name for diagnostics; `fresh`
gives the names, `setMode` sets the mode and `info` reads an entry's
metadata (for the tests). -/
def Staging.publish (s : Staging) (shown : String := s.out) (fresh : IO String := freshName)
    (setMode : String → Nat → IO Unit := chmodFile)
    (info : String → IO (Option EntryInfo) := entryInfo) : IO Unit := do
  let some img ← entryInfo s.path
    | die s!"lean-cc: {shown}: the checked image {s.path} is gone; it is not published"
  let bytes ← IO.FS.readBinFile s.path
  let mut made : Option String := none
  for _ in [0:64] do
    let pd := (System.FilePath.mk s.outDir / (← fresh)).toString
    let r ← IO.Process.output { cmd := "mkdir", args := #["-m", "0700", "--", pd], env := #[("LC_ALL", some "C")] }
    if r.exitCode != 0 then
      if (← info pd).isSome then continue
      die s!"lean-cc: {shown}: the checked image could not be published: cannot create a private directory in {s.outDir}: {r.stderr.trimAscii}"
    made := some pd
    break
  let some pd := made
    | die s!"lean-cc: {shown}: no fresh name for a private directory in {s.outDir}; the checked image is not published"
  let f := (System.FilePath.mk pd / stagedName).toString
  let res : Except String Unit ← try
      match ← (IO.FS.withFile f .writeNew fun h => do h.write bytes; h.flush).toBaseIO with
      | .error e => pure (.error s!"writing {f}: {e}")
      | .ok _ =>
        match ← info f with
        | none => pure (.error s!"the mode of the copy {f} cannot be read")
        | some c =>
          setMode f (linkerMode c.mode (← currentUmask) (img.mode &&& 0o111 != 0))
          match ← (IO.FS.rename f s.out).toBaseIO with
          | .ok _ => pure (.ok ())
          | .error e => pure (.error s!"{f} to {s.out}: {e}")
    catch e => pure (.error (toString e))
  if let .error msg := res then
    try IO.FS.removeFile f catch _ => pure ()
    try IO.FS.removeDir pd catch _ => pure ()
    die s!"lean-cc: {shown}: the checked image could not be published: {msg}"
  try IO.FS.removeDir pd catch _ => pure ()

/-- The output of a checked link, resolved once (PR #43's fourth review;
issue #65): its directory's real path and its name, which the
classification (`publishMode`), the staging (`stagingPath`) and the
publication (`Staging.publish`) use. -/
def resolveOutput (out : String) : IO (String × String) := do
  let fp := System.FilePath.mk out
  let some base := fp.fileName | die s!"lean-cc: {out}: the output names no file"
  let odir := (fp.parent.map (·.toString)).getD ""
  let odir := if odir.isEmpty then "." else odir
  match ← (IO.FS.realPath odir).toBaseIO with
    | .ok r =>
      -- A directory: one that is a file (`README.md/app`) is refused
      -- here, before the link and the map's copy (#378's ninth review).
      unless ← r.isDir do die s!"lean-cc: {out}: the output's directory {odir} is not a directory"
      pure (r.toString, base)
    | .error e => die s!"lean-cc: {out}: the output's directory {odir} cannot be resolved: {e}"

/-- The staging of a link to `out`, reserved and private (PR 21's
eleventh review; PR #43's third and fourth reviews). The output is
`resolved` (by `resolveOutput`, which it is resolved with if not
given). Then a fresh private directory `.lean-cc-XXXXXX`
(`freshTempDir`: `mktemp -d`, owner-only, in `TMPDIR` or `/tmp`); in it
the file `stagedName`, created exclusively (`O_EXCL`, `.writeNew`, by
`reserve`), which the linker then writes and the check reads, and which
is then published (`Staging.publish`). If reserving the file fails, the
directory is removed (`Staging.cleanup`); otherwise `build` removes what
is left after the build. `tmpdir` overrides `TMPDIR` (for the tests). -/
def stagingPath (out : String)
    (reserve : String → IO Unit := fun p => discard <| IO.FS.Handle.mk p .writeNew)
    (tmpdir : Option String := none) (resolved : Option (String × String) := none) : IO Staging := do
  let (outDir, base) ← match resolved with
    | some r => pure r
    | none => resolveOutput out
  let d ← match ← freshTempDir ".lean-cc-" tmpdir with
    | .ok d => pure d
    | .error e => die s!"lean-cc: {out}: {e}"
  let s : Staging := { dir := d, outDir, outName := base }
  -- Reserved: created here, failing if anything is at that name.
  try reserve s.path
  catch e => s.cleanup; throw e
  return s

/-- The user's effective `-Map`: the position, among the linker words
parsed (`parseLdForwarded`), and the operand of the last `-Map` other
than the driver's own private map (`ours`), as ld takes the last `-Map`
alone (#385, a5). In a checked link ld writes the private map, and the
driver copies it to this destination after the checks. -/
def userLastMap (o : Options) (ours : Option String := none) : Option (Nat × String) :=
  (((parseLdForwarded (linkerWords o.items)).toOption.getD []).zipIdx.filterMap fun
    | (.opt s (some v) _, i) => if s.slotName == "map" && some v != ours then some (i, v) else none
    | _ => none).getLast?

/-- Why a link staged under a temporary name (`stagingPath`) cannot be
carried out as asked (PR 21's sixth review), given which names are
directories (`isDir`): the linker derives some of its auxiliary outputs
from its `-o`, which is then the staging name, not the published one. A
link map named by a directory (`-Wl,-Map=DIR`, which GNU ld writes to
`DIR/OUT.map`) or with `%` (`OUT` substituted), the dependency file
(`--dependency-file`, whose make rule names `OUT` as its target) and
`--force-exe-suffix` (which writes `OUT.exe`) are refused; a map named
explicitly by a file is not affected. Only the user's effective map
destination is judged, by its position (`userLastMap`): ld takes the last
`-Map` alone, so an earlier one is not, nor is the driver's own private
map (`ours`), given last, which is the one ld writes (#385, a5). The forwarded words are those the linker reads
(`linkerWords`, with their operands). -/
def stagedLinkProblem (o : Options) (isDir : String → Bool) (ours : Option String := none) : Option String :=
  let as := (parseLdForwarded (linkerWords o.items)).toOption.getD []
  let lastMap := (userLastMap o ours).map (·.1)
  as.zipIdx.findSome? fun
    | (.opt s (some v) ws, i) =>
      let src := " ".intercalate ws
      if s.slotName == "map" && v != "-" && some i == lastMap && (v.contains '%' || isDir v) then
        some s!"lean-cc: '{src}': the linker names this map after its output, which a checked link writes under a temporary name before publishing it; name the map file explicitly (-Wl,-Map=FILE)"
      else if s.slotName == "deps" then
        some s!"lean-cc: '{src}': the linker's dependency file names its output as the target, which a checked link writes under a temporary name before publishing it; not supported for a checked link"
      else none
    | (.opt s none ws, _) =>
      if s.name == "--force-exe-suffix" || s.name == "-force-exe-suffix" then
        some s!"lean-cc: '{" ".intercalate ws}': the linker would also write its output with .exe appended, under the temporary name a checked link uses; not supported for a checked link"
      else none
    | _ => none

/-- `stagedLinkProblem`, with the file system's directories. -/
def checkStagedLink (o : Options) (ours : Option String := none)
    (isDir : String → IO Bool := fun v => System.FilePath.isDir v) : IO Unit := do
  -- Only the user's effective map destination is looked up (`userLastMap`).
  let dirs ← match userLastMap o ours with
    | some (_, v) => do pure (if ← isDir v then [v] else [])
    | none => pure []
  if let some e := stagedLinkProblem o (dirs.contains ·) ours then die e

/-- How a staged link publishes its output `final` (PR 21's fifth
review): renamed over a regular file or a new name (`.file`), discarded
after the check for `/dev/null` (`.discard`: the image is staged in the
private directory, as no file can be renamed over the device), refused
for any other existing file that is not a regular one (a device, a
directory, a FIFO: renaming over it would replace it, not write to it). -/
inductive Publish where
  | file
  | discard
  deriving BEq

def publishMode (final : String) : IO Publish := do
  unless ← System.FilePath.pathExists final do return .file
  if (← IO.FS.realPath final).toString == "/dev/null" then return .discard
  let md ← System.FilePath.metadata final
  if md.type == .file then return .file
  die s!"lean-cc: {final}: not a regular file; a checked link publishes its image by renaming it over the output, so only a regular file, a new name or /dev/null is supported"

/-- Whether the output `final` is `/dev/null`, where a link discards what
it writes (`publishMode`'s `.discard`); `false` if there is no entry. -/
def discardsOutput (final : String) : IO Bool := do
  unless ← System.FilePath.pathExists final do return false
  return (← IO.FS.realPath final).toString == "/dev/null"

/-- Whether a link wrote its output (PR 61's first review: a linker query
such as `-Wl,--version` writes none): for a staged link, whether the
staged file exists (`exists`) and the linker was asked no query; for one writing in place, whether the
output's stamp changed from the one taken before the link (`before`,
`after`), except at `/dev/null` (`discard`), whose stamp a write does not
change, so a link there counts as written (Codex round 6 on PR 61:
`lean-cc -pie main.c -o /dev/null`) unless the linker was asked a query
(`query`, `linkerNoOutput`; Codex round 1 on PR #128, `-pie -Wl,--version
-o /dev/null`, and round 2, `--print-sysroot`). -/
def linkProduced (staged discard query «exists» : Bool) (before after : Option String) : Bool :=
  -- Staged: a link staged for publication reserves its file before ld
  -- runs, so its existence cannot tell a query that wrote nothing from a
  -- link (#385, a4); a staged discard's file does not exist before.
  if staged then «exists» && !query else if discard then !query else after.isSome && after != before

/-- The destination of a staged link to `final` (issue #65): the output
resolved once (`resolveOutput`), its path in the resolved directory
(`target`), and how it is published, decided on that path
(`publishMode target`). -/
def outputTarget (final : String) : IO ((String × String) × String × Publish) := do
  let r ← resolveOutput final
  let target := (System.FilePath.mk r.1 / r.2).toString
  return (r, target, ← publishMode target)

/-- `-S`, `-c` and linking, with `compile` as the backend. The backend gets
the effective code-generation settings with each input; `refusal` says,
before anything runs, which settings it cannot honour for an input (see
`verifiedRefusal`), so that none is accepted without being carried
out, but for the documented exceptions there (the section flags, kept
as layout no-ops, and the flags asking for
no unwind tables, which are emitted all the same). `preflight` refuses, after planning (so that a planning refusal is
reported first) and before any step runs, what the backend is already
known to refuse (an option its frontend does not take). `postLink` runs
after a link has succeeded (not under `-###`), on the linked file: the
linked-image check (`Driver/CheckImage.lean`). It gets the path of the
file to check and the output's name (for diagnostics).

With `stage`, the link writes to a staging path in a private directory
(`stagingPath`: in `TMPDIR` or `/tmp`, reserved, owner-only, so the
bytes `postLink` checks are the bytes published), `postLink`
checks that file, and only then are its bytes published at the output
(`Staging.publish`: copied into a private directory made in the output's
directory and renamed from there onto it): an image the check rejects (or a link or check
that fails) is removed and never published, so a timestamp-based build
cannot reuse it (PR 21's fourth review); an image `postLink` passes with
nothing to check (a link that took no recorded unit, with a note) is
published as it is. Under `-###` the plan shows the
link to the output itself. The linker may not derive an auxiliary
output from the staging name (`checkStagedLink`; PR 21's sixth review);
a link to `/dev/null` is staged privately, put through `postLink` and
discarded, and
one to another non-regular file is refused (`publishMode`; PR 21's fifth
review). `beforePublish` runs after the checks, before the output is
published. `privateMap` is the driver's own `-Map` operand, which
`checkStagedLink` does not take for the user's. -/
def build (ref : IO.Ref Timing) (o : Options) (compile : Codegen → Input → IO CompileOut)
    (refusal : Codegen → Input → Option String) (cpp : CppCommand := hostCpp)
    (preflight : IO Unit := pure ())
    (postLink : String → String → IO Unit := fun _ _ => pure ())
    (stage : Bool := false) (beforePublish : IO Unit := pure ())
    (privateMap : Option String := none) :
    IO Unit := do
  -- `-v` (or `-###`) alone reports the version, as GCC does.
  if o.items.isEmpty && (o.verbose || o.dryRun) then return
  -- In link mode, `-l` arguments alone are inputs too.
  if o.inputs.isEmpty && (o.mode != .link || o.items.isEmpty) then die "lean-cc: no input files"
  for i in o.inputs do
    if let some e := refusal o.codegen i then die e
  -- `-###` prints the plan: no input need exist and no scratch directory is made.
  if o.dryRun then
    match planBuild o cpp dryRunScratch (defaultLinkOut o) (staged := stage && o.mode == .link) with
    | .error e => die e
    | .ok p => preflight; execute ref o (compile o.codegen) p
    return
  checkInputsExist o
  -- Without `-o`, gcc links to `a.out`.
  let final := o.output.getD "a.out"
  let staging := stage && o.mode == .link
  -- The output resolved once, and classified on that pinned path
  -- (`outputTarget`; issue #65, PR #74's first review).
  let (resolved, publish) ← if staging then do
      let (r, _, m) ← outputTarget final
      pure (some r, m)
    else pure (none, Publish.file)
  let tmp ← mkTempDir
  -- The staging, once made (after every check that needs no file:
  -- `stagingPath` makes a directory in the staging root).
  let stagedRef ← IO.mkRef (none : Option Staging)
  try
    match planBuild o cpp tmp (staged := staging) with
    | .error e => die e
    | .ok _ =>
      preflight
      if staging then checkStagedLink o privateMap
      let stg ← if !staging || publish == .discard then pure none
        else some <$> stagingPath final (resolved := resolved)
      stagedRef.set stg
      -- A link to `/dev/null` is staged in the private directory; an
      -- unstaged link without `-o` gets `defaultLinkOut`.
      let staged := match stg with
        | some g => some g.path
        | none => if staging then some (tmp ++ "/discarded.out") else none
      let linkOut := staged <|> defaultLinkOut o
      let p ← match planBuild o cpp tmp linkOut (staged := staging) with
        | .ok p => pure p
        | .error e => die e
      execute ref o (compile o.codegen) p
      if o.mode == .link then
        postLink (staged.getD final) final
        -- After the checks, before the output is published: a failure
        -- here leaves an existing output as it was.
        beforePublish
        match stg with
        | some g => g.publish (shown := final)
        | none => if let some s := staged then IO.FS.removeFile s
  finally
    -- The staging's cleanup is attempted whether or not the scratch
    -- directory's removal fails (#385, a3).
    try IO.FS.removeDirAll tmp
    finally
      -- What the staging made, and nothing else (`Staging.cleanup`: the
      -- image if it is left, then the empty directory, neither followed).
      if let some g ← stagedRef.get then g.cleanup

/-! ## What the verified backend honours -/

/-- The flags asking for code-generation settings that the verified
backend (`Compile.compileUnit`, which compiles every C input) does not
carry out. Its output addresses code and data PC-relatively and calls
directly (so it is PIE-compatible, and also links without PIE), keeps no
frame pointer (frames are addressed from `%rsp`), places every definition
in `.text`, `.rodata`, `.data` or `.bss` with the default visibility or,
under a `visibility("hidden")` attribute or, without a `visibility`
attribute, `-fvisibility=hidden` (`Compile.Opts.hiddenDefault`), hidden (an external definition: an internal one stays local and default),
contains no `.ident`, and, at a debug level above 0 (`-g`, `-g1`,
`-g2`, `Codegen.debugLines`), the line rows of its code and their file
table (`Compile.Opts.debugLines`), assembled under the DWARF version
`Codegen.dwarfVersionOf` (`debugAsmArgs`), with the names under the
debug prefix maps (`Compile.Opts.debugPrefixMap`, `Codegen.debugPrefixMap`)
and the compilation directory `CUnit.debugCompDir` (`debugAsmArgs`,
`file0Asm`), and no other debug
information (the host `as` adds its own compilation unit), and gives no library
function its library semantics (the driver adds the unit's record, a
non-allocated note, `UnitRecord.noteAsm`, with its source path, its
code-model word (`UnitRecord.codeModelWord`: the PIE level, or `pic1` or
`pic2` for a PIC-only compile), its optimisation level and its
visibility: a replay preprocesses the unit with that word's macros, none
of the four for `0`, the PIE level's four for `1` and `2`, and `__pic__`
and `__PIC__` alone for `pic1` and `pic2`, then the recorded
preprocessing options after them, compiles it under its code model and
visibility, and at the optimisation level). It always emits CFI, from which the
assembler writes asynchronous unwind tables (`.eh_frame`, precise at
every instruction; `Backend/X64/Emit.lean`, *Call frame information*), so
it honours `-funwind-tables`, `-fasynchronous-unwind-tables` and
`-fexceptions` (unwinding through its frames), for every function within
the CFI limits (a function past them gets none). It honours every setting
except: level 3 debug information (`-g3`, `-ggdb3`: macro information),
at a debug level above 0 a `-g` modifier that turns a feature on
(`positiveModifiers`: column numbers, views, inline points, recorded
switches, statement frontiers, strict DWARF, compression), the
visibilities `protected` and
`internal`, keeping the frame pointer and `-fno-plt`. A negative
modifier is honoured: the output has none of the feature it turns off.
Two settings are exceptions to "refused unless carried out", accepted
though nothing is done for them: per-function and per-object sections
(`-ffunction-sections`, `-fdata-sections`), object-layout requests for
which, by this project's choice (#243; the split is #244's), the output
keeps its layout, at most one section of each kind per unit
(`Codegen.functionSections`); and
`-fno-unwind-tables`, `-fno-asynchronous-unwind-tables`, under which the
tables are emitted all the same, as unwinders expect of most code. The
tuning settings (`Codegen.tuning`, `-funroll-loops` say) are recorded
only: no backend has to act on them (docs/DRIVER.md). -/
def verifiedUnhonoured (c : Codegen) : Array String :=
  (if c.debugLevel ≤ 2 then #[] else #[s!"-g{c.debugLevel}"]) ++
  (if c.debugLevel == 0 then #[] else positiveModifiers c.debugMods) ++
  (match c.visibility with
    | .default | .hidden => #[]
    | .internal => #["-fvisibility=internal"] | .«protected» => #["-fvisibility=protected"]) ++
  (if c.omitFramePointer == some false then #["-fno-omit-frame-pointer"] else #[]) ++
  (if c.plt then #[] else #["-fno-plt"])

/-- The refusal of the verified backend: for a C input, the first setting
it does not honour. -/
def verifiedRefusal (c : Codegen) (i : Input) : Option String :=
  if i.lang != .c then none else
    (verifiedUnhonoured c)[0]?.map fun f =>
      rejectMsg f s!"the verified backend that compiles '{i.path}' does not implement it (docs/DRIVER.md, Code-generation settings)"

/-! ## The link and the linked-image check -/

/-- A link without the C library: `-nostdlib` on the link line. The
linked-image check reads such an image (static, non-PIE, every byte of it
from our units and the user's own objects): the driver links it
statically with its own startup code (`freestandingLink`). Any other
link of C compiled here links the host C library dynamically
(`hostLink`); the check is mandatory on both, unless the user asks for an
image outside its scope (`uncheckedReason`). -/
def isFreestanding (o : Options) : Bool := hasDriverFlag o.items "-nostdlib"

/-- The driver's startup code for a freestanding link (a foreign
component, the environment's): the loader enters at `_start`, which calls
`main` with the stack aligned as at a call (psABI 3.4.1: `%rsp` is
16-byte aligned at process entry), and ends the process with `main`'s
result as the exit status (`exit_group`), as returning from `main` does
(C11 5.1.2.2.3) when no `atexit` handler or stream needs flushing. The
return site of the call is the environment's return label
`__vcc_env_ret` (`CheckImage.defaultEnvRet`), the label the check asks
for. -/
def startupAsm : String :=
  "\t.text\n\t.globl _start\n\t.type _start, @function\n_start:\n\tcall main\n" ++
  "\t.globl __vcc_env_ret\n__vcc_env_ret:\n\tmovl %eax, %edi\n\tmovl $231, %eax\n\tsyscall\n\thlt\n" ++
  "\t.size _start, .-_start\n\t.section .note.GNU-stack,\"\",@progbits\n"

/-- The link arguments the driver adds in front of the user's for a
freestanding link: a static non-PIE executable with the relocations kept
(`--emit-relocs`, which the check reads), and the startup object `start`
first. -/
def freestandingArgs (start : String) : Array String :=
  #["-static", "-no-pie", "-Wl,--emit-relocs", start]

/-- The options of a freestanding link: `freestandingArgs` before the
user's link items (as link arguments, not inputs, so that no input-derived
name changes). -/
def freestandingLink (o : Options) (start : String) : Options :=
  { o with items := (freestandingArgs start).map LinkItem.arg ++ o.items }

/-- The link arguments the driver adds in front of the user's for any
other link of C compiled here (a link with the host C library): every
dynamic symbol bound at load time (`-z now`, no lazy binding) and the
relocations kept (`--emit-relocs`), the executables the linked-image
check reads (`CheckImage.dynLinkFlags`, the one place these flags are
set; docs/design/LINKING.md, *Dynamically linked executables*). No
`-pie` or `-no-pie`: gcc links the kind its own default gives with the
link's options, a PIE or not (docs/design/CODE-MODELS.md, section 6),
which the check reads either way; a probe of that default could miss
what its `specs` file reads from the link's options (#187's sixth
review). A user's `-pie` or `-no-pie` selects the kind; a `-static` or
`-z lazy` is outside the check's scope (`uncheckedReason`). -/
def hostLinkArgs : Array String := CheckImage.dynLinkFlags.toArray

/-- The driver's own flags of a `-shared` link (milestone 6, PIC PR 6b;
docs/design/CODE-MODELS.md, section 10), after `hostLinkArgs`: a shared
object, its `PT_GNU_RELRO` protection (the check asks every import slot
on it, `ImageCheck.sharedLoadProblems`), and D1's local binding of the
library's calls to the functions it defines
(`-Bsymbolic-functions`), with `hostLinkArgs`' eager binding. -/
def sharedLinkArgs : Array String := #["-shared", "-Wl,-z,relro", "-Wl,-Bsymbolic-functions"]

/-- The options of a link of C compiled here with the host C library:
`hostLinkArgs` before the user's link items (as link arguments, not
inputs). -/
def hostLink (o : Options) : Options :=
  { o with items := (hostLinkArgs ++ (if o.shared then sharedLinkArgs else #[])).map LinkItem.arg ++ o.items }

/-- The `-z` keywords of the user's link items: the operands of the
driver's `-z KEYWORD` (`driverLinkArgs`), then those the linker reads
from `-Wl,…` and `-Xlinker` (`-z KEYWORD` or `-zKEYWORD`), read with their
operands (`ldArgs`: in `-Wl,-Map,-z,-z,now` the map is `-z`; PR 21's fifth
review). -/
def zKeywords (items : Array LinkItem) : List String :=
  ((driverLinkArgs items).filterMap fun (a, v) => if a == "-z" then v else none) ++
    (ldArgs items).filterMap fun a => if a.name? == some "-z" then a.value? else none

/-- A partial (relocatable) link, `-r` (the driver's, or the linker's
`-r`, `-i`, `--relocatable` or `-Ur`, which `parse` also makes the
driver's): its output is an object, not an executable, so it gets no
startup code, no C library flags and no linked-image check; the image is
checked when it is linked into an executable (PR 21's fourth review).
Both are read with their operands (`hasDriverFlag`, `ldPartialLink`), so
that `-Wl,-Map,-r` (a map named `-r`) or `-T -r` (a script named `-r`)
is a link of an executable and checked (PR 21's fifth review). -/
def isPartialLink (o : Options) : Bool :=
  hasDriverFlag o.items "-r" || ldPartialLink o.items

/-- The effective position independence of a link: the last of the
driver's `-pie` and `-no-pie` wins (they negate each other in GCC), so
`-pie -no-pie` is not a PIE. `none` if neither is given. -/
def effectivePie (items : Array LinkItem) : Option Bool :=
  (driverLinkArgs items).foldl (fun acc it => match it with
    | ("-pie", none) => some true
    | ("-no-pie", none) => some false
    | _ => acc) none

/-- The effective binding of a link: the last of the `-z lazy` and
`-z now` keywords in the order the linker reads them (`zKeywords`: the
driver's `-z KEYWORD`s, which GCC passes before the `-Wl,…` words, then
those), so `-Wl,-z,lazy,-z,now` binds eagerly. -/
def effectiveLazy (items : Array LinkItem) : Bool :=
  (zKeywords items).foldl (fun acc k => if k == "lazy" then true else if k == "now" then false else acc) false

/-- Why a link of C compiled here with the host C library is outside the
linked-image check's scope, as the user asked for: a static glibc
(`-static`: IRELATIVE relocations the reader refuses;
GCC's `-static` also overrides `-pie`) or lazy binding (`-z lazy`). Each
is decided on the effective options of the link the driver runs
(`hostLink`: the driver's own flags first, then the user's, in link
order; `effectiveLazy`), so that a later `-z now` of the user's, which
makes the image one the check reads, is checked. (`-static` has no
negation in GCC: given anywhere, it holds.) A PIE and a non-PIE
(`-pie`, `-no-pie`, whichever is last) are both checked. Every other
such link is checked (docs/TRUST.md, *The linked-image check in the
driver*). Were one missed, the check itself refuses the image (lazy
binding and a static glibc's relocations are reader errors), so the
build fails rather than passing unchecked. -/
def uncheckedReason (o : Options) : Option String :=
  let items := (hostLink o).items
  if hasDriverFlag items "-static" then some "-static links the host C library statically"
  else if effectiveLazy items then some "-z lazy binds the C library's functions lazily"
  else none

/-- Is the link of `o` staged (`build`'s `stage`): a final link of an
executable (not `-r`, `isPartialLink`) of C compiled here that the
linked-image check reads, freestanding (`isFreestanding`) or with the C
library and no `uncheckedReason`. A link the check does not read is not
staged, so the restrictions of staging (`checkStagedLink`) do not apply
to it (PR 21's eleventh review); it still gets its note, or the refusal
of `-fvcc-require-image-check` (`linkRefusal`). -/
def stagedLink (o : Options) : Bool :=
  o.mode == .link && o.inputs.any (·.lang == .c) && !isPartialLink o &&
    (isFreestanding o || (uncheckedReason o).isNone)

/-- Does the plan `p` for the options `o` link an executable: a final
(not partial, `isPartialLink`) link step? -/
def Plan.linksExecutable (o : Options) (p : Plan) : Bool :=
  o.mode == .link && !isPartialLink o && p.steps.any fun
    | .host "link" .. => true
    | _ => false

/-- The units the plan `p` compiles here (its `.compile` steps): the
units the linked-image check runs with. -/
def Plan.compiledUnits (p : Plan) : Nat :=
  p.steps.foldl (fun n s => match s with | .compile .. => n + 1 | _ => n) 0

/-- A final link of an executable for which the plan compiles no unit
here (PR 21's ninth and tenth reviews), decided from the build plan, not
from the kinds of the inputs. Its units, if any, are those whose records
the pre-scan finds in its inputs (`UnitRecord.prescan`: objects compiled
earlier by `lean-cc -c`, a partial link `lean-cc -r` of C, an archive
named by `-l`, assembly made by `lean-cc -S`, …); with none, the driver
has no unit to run the linked-image check with. The
plan's shape (which steps compile, whether one links) does not depend on
the preprocessor command or the scratch directory, so it is planned with
`hostCpp` and `dryRunScratch`. An invocation that builds nothing (a
query such as `--version` or `-print-*`, `-M`, `-fsyntax-only`, a pure
linker query `-Wl,--version` (`linkerQuery`), or no items at all: `-v`,
`-###` alone) and one the planner rejects (which fails when built) are
not such links. -/
def uncheckedFinalLink (o : Options) : Bool :=
  o.queries.isEmpty && !o.depsOnly && !o.syntaxOnly && !o.items.isEmpty && !linkerQuery o &&
    match planBuild o hostCpp dryRunScratch with
    | .ok p => p.linksExecutable o && p.compiledUnits == 0
    | .error _ => false

/-- The linker options a `-shared` link takes (by the name the operand
parser recognised, `Driver/ToolArgs.lean`, compared without its leading
dashes), beside those it refuses with
their own reason (`sharedRefusal`): a checked shared object's link is
GCC's default one with these alone (D1). An option outside the list
(`--remap-inputs`, `--defsym`, `--allow-multiple-definition`, …) can
change which inputs or which definitions the link uses, so it is
refused. -/
def sharedLdOptions : List String :=
  ["soname", "h", "rpath", "rpath-link", "as-needed", "no-as-needed", "gc-sections", "no-gc-sections",
   "build-id", "hash-style", "O", "no-undefined", "version-script", "emit-relocs", "z", "Map",
   "push-state", "pop-state", "start-group", "end-group", "(", ")", "whole-archive", "no-whole-archive",
   "Bstatic", "Bdynamic", "dn", "dy", "call_shared", "non_shared", "l", "library", "L", "library-path",
   "Bsymbolic-functions", "eh-frame-hdr", "no-eh-frame-hdr", "fatal-warnings", "no-fatal-warnings",
   "no-copy-dt-needed-entries", "compress-debug-sections", "S", "strip-debug"]

/-- The `-z` keywords a `-shared` link takes (the part before any `=`),
beside `lazy` and `norelro`, which it refuses with their own reason. -/
def sharedZKeywords : List String :=
  ["now", "relro", "defs", "text", "noexecstack", "separate-code", "noseparate-code", "max-page-size",
   "common-page-size", "nodlopen", "nodelete", "origin"]

/-- GNU ld's options that give the link a script of the user's (beside
`-T` and `--script`, `UnitRecord.linkScripts`): a default script, an MRI
script (`-c`, `--mri-script`), a section-ordering script (D1). A
`-shared` link refuses them. -/
def sharedScriptOptions : List String :=
  ["-dT", "--dT", "-default-script", "--default-script", "-c", "--mri-script",
   "-section-ordering-file", "--section-ordering-file"]

/-- GNU ld's options that change which functions the library's
initialiser and finaliser entries name, or the binding
`-Bsymbolic-functions` gives the library's functions (D1): a `-shared`
link refuses them (beside every `-Bsymbolic` variant but
`-Bsymbolic-functions`). -/
def sharedBindingOptions : List String :=
  ["-init", "--init", "-fini", "--fini", "-Bno-symbolic", "--Bno-symbolic",
   "-dynamic-list", "--dynamic-list", "-dynamic-list-data", "--dynamic-list-data",
   "-dynamic-list-cpp-new", "--dynamic-list-cpp-new", "-dynamic-list-cpp-typeinfo", "--dynamic-list-cpp-typeinfo"]

/-- Why a `-shared` link (`Options.shared`) cannot go ahead, decided
before anything runs (milestone 6, PIC PR 6b): a shared object is always
checked, so each option that would put it outside the check's scope is
refused, not noted: a partial link (`-r`), a freestanding one
(`-nostdlib`: no CRT, `crti.o` and the rest, which the check
authenticates), `-static`, any `-z lazy` (even one a later `-z now`
overrides, unlike an executable's `effectiveLazy`), `-z norelro`
(the import slots must be protected), an executable kind (`-pie`,
`-no-pie`), `-Bsymbolic` (it also binds data references locally, which
D1 does not model; `-Bsymbolic-functions` is the driver's own), and a
link with no lean-cc unit (neither C compiled here nor `records`), which
the driver has nothing to check with. With `-shared` the units must
also all be PIC, which `Driver/Main.lean` checks once it knows them. -/
def sharedRefusal (o : Options) (records : Bool) : Option String :=
  if !o.shared || o.mode != .link then none
  else
    let items := (hostLink o).items
    let ld := (ldArgs o.items).filterMap (·.name?)
    if isPartialLink o then some (rejectMsg "-shared" "a partial link (-r) is an object, not a shared object")
    else if isFreestanding o then some (rejectMsg "-shared" "a freestanding link (-nostdlib) has none of GCC's CRT objects (crti.o, crtbeginS.o, crtendS.o, crtn.o), the only foreign objects a checked shared object may hold")
    else if hasDriverFlag items "-nostartfiles" then some (rejectMsg "-nostartfiles" "a checked shared object's CRT objects are the ones gcc links by default (crti.o, crtbeginS.o, crtendS.o, crtn.o), compared with the host gcc's own (D1, docs/design/CODE-MODELS.md section 10)")
    else if let some w := o.tools.flatten.find? (fun w => w.startsWith "-B" || w.startsWith "--sysroot") <|>
        -- GNU ld takes a `--sysroot=` word wherever it is among its
        -- arguments, an option's operand too (`-u --sysroot=DIR`,
        -- `-Wl,-soname,--sysroot=DIR`).
        -- (`-Xlinker`'s operand is one word, a `-Wl,` list one per comma.)
        ((o.items.toList.zip (LinkItem.arg "" :: o.items.toList)).findSome? fun
          | (.arg a, prev) =>
            (if a.startsWith "-Wl," && prev != .arg "-Xlinker" then a.splitOn "," else [a]).find? (·.startsWith "--sysroot=")
          | _ => none) then
      some (rejectMsg w "it changes which CRT objects (crti.o, crtbeginS.o, crtendS.o, crtn.o) gcc links, and a checked shared object's are compared with the host gcc's own (D1, docs/design/CODE-MODELS.md section 10)")
    else if let some w := o.tools.flatten.find? (fun w => (w.startsWith "-fuse-ld=" || w.startsWith "--fuse-ld=") && w != "-fuse-ld=bfd" && w != "--fuse-ld=bfd") then
      some (rejectMsg w "a checked shared object is linked by GNU ld (bfd), whose link map the driver reads")
    else if !(UnitRecord.linkScripts o.items).isEmpty || ld.any (fun n => sharedScriptOptions.contains n) then
      some (rejectMsg ((ld.find? fun n => sharedScriptOptions.contains n).getD "-T") "a linker script of the link's own can place, add or move the bytes of a checked shared object's CRT objects, which the driver compares with GCC's default link (D1, docs/design/CODE-MODELS.md section 10)")
    else if ld.any (fun n => ["-pie", "--pie", "-pic-executable", "--pic-executable", "-no-pie", "--no-pie"].contains n) then
      some (rejectMsg "-shared" "the linker's -pie, --pic-executable and -no-pie select an executable's kind, which a shared object is not")
    else if hasDriverFlag items "-static" then some (rejectMsg "-static" "a static link is outside the checked shared profile, which links a shared object's dependencies dynamically (with or without the C library)")
    else if hasDriverFlag items "-s" then some (rejectMsg "-s" "a checked shared object keeps its symbol table, which the image check reads, as the linker's -s, refused here, would remove")
    else if (zKeywords items).contains "lazy" then some (rejectMsg "-z lazy" "a checked shared object binds eagerly (-z now): its import slots must be filled before the RELRO protection the check relies on")
    else if (zKeywords items).contains "norelro" then some (rejectMsg "-z norelro" "a checked shared object's import slots must lie in its PT_GNU_RELRO range")
    else if (effectivePie o.items).isSome then some (rejectMsg "-shared" "-pie and -no-pie select an executable's kind, which a shared object is not")
    else if ld.contains "-Bsymbolic" || ld.contains "--Bsymbolic" then some (rejectMsg "-Bsymbolic" "it also binds the library's data references locally, which the model does not cover (D1, docs/design/CODE-MODELS.md section 10); the driver's own -Bsymbolic-functions binds its calls")
    else if let some n := ld.find? (fun n => sharedBindingOptions.contains n ||
        ((n.startsWith "-Bsymbolic" || n.startsWith "--Bsymbolic") && n != "-Bsymbolic-functions" && n != "--Bsymbolic-functions")) then
      some (rejectMsg n "it changes the binding the driver's -Bsymbolic-functions gives the library's functions, or which functions the library's own calls of them reach (D1, docs/design/CODE-MODELS.md section 10)")
    else if let some n := (ldArgs o.items).findSome? (fun a => a.name?.filter fun n => !sharedLdOptions.contains (n.dropWhile (· == '-')).toString) then
      some (rejectMsg n "a checked shared object is linked by GCC's default link with only the linker options the driver lists (Driver.sharedLdOptions; D1, docs/design/CODE-MODELS.md section 10): others can change which inputs or definitions the link uses")
    else if (ldArgs o.items).any (fun a => match a with
        | .operand w => !w.startsWith "-l" && !o.inputs.any (·.path == w)
        | _ => false) then
      some (rejectMsg "-shared" "an input given to the linker itself (-Wl, or -Xlinker) is not one the driver sees: give it to lean-cc directly")
    else if let some k := (zKeywords items).find? (fun k => !sharedZKeywords.contains ((k.splitOn "=").headD k)) then
      some (rejectMsg s!"-z {k}" "a checked shared object is linked with only the -z keywords the driver lists (Driver.sharedZKeywords; D1, docs/design/CODE-MODELS.md section 10)")
    else if !(o.inputs.any (·.lang == .c) || records) then some "lean-cc: -shared: a link with no C compiled in this invocation and no lean-cc unit record in its inputs: the driver checks the shared objects it links, and has no unit to check this one with; link it with gcc"
    else none

/-- Why a link cannot go ahead, decided before anything runs: under
`-fvcc-require-image-check`, a final link for which the plan compiles no
unit here (`uncheckedFinalLink`, which the driver cannot check; PR 21's
ninth and tenth reviews);
and for a link of C compiled here, a pure linker query (`linkerQuery`,
which writes no image to check), an effective `-pie` with a
freestanding link (the check reads static non-PIE executables), and,
under `-fvcc-require-image-check`, a link outside the check's scope
(`uncheckedReason`). A partial link (`-r`, `isPartialLink`) is an object,
which the check does not cover: a final link of it alone is
`uncheckedFinalLink`. With `records` (the pre-scan found lean-cc's unit
records in the link's inputs, `UnitRecord.prescan`), a final link is a
link of C units, recompiled from their records, and is decided as one
compiled here (but for a pure linker query, refused only with C compiled
here: with records alone it writes no output, which the driver then
says, `Driver/Main.lean`). -/
def linkRefusal (o : Options) (records : Bool := false) : Option String :=
  if let some e := sharedRefusal o records then some e
  else if o.requireImageCheck && uncheckedFinalLink o && !records then
    some "lean-cc: -fvcc-require-image-check: a link of an executable with no C compiled in this invocation and no lean-cc unit record in its inputs: the linked-image check has no unit to check (docs/DRIVER.md); link objects lean-cc compiled, or the .c sources"
  else if o.mode != .link || !(o.inputs.any (·.lang == .c) || records) || isPartialLink o then none
  -- A pure linker query writes no image, so a link of C compiled here
  -- with one has nothing to check or publish (PR #43's first review).
  else if linkerQuery o && o.inputs.any (·.lang == .c) then
    some "lean-cc: a pure linker query (-Wl,--version, -Wl,--help) links no image, so a link of C compiled here with one is refused (the linked-image check would have no image); ask the linker without the .c inputs"
  else if isFreestanding o && effectivePie o.items == some true then
    some (rejectMsg "-pie" "a freestanding link (-nostdlib) of C is static and non-PIE, the executables the linked-image check reads")
  else if o.requireImageCheck && !isFreestanding o then
    (uncheckedReason o).map fun r =>
      s!"lean-cc: -fvcc-require-image-check: {r}, an image the linked-image check cannot read (docs/DRIVER.md)"
  else none

/-- The note for a link of C compiled here that the linked-image check
cannot read (`uncheckedReason` gives `why`): printed on standard error,
so that the check is never skipped silently. -/
def uncheckedNote (out why : String) : String :=
  s!"lean-cc: note: {out}: the linked-image check was not run: {why}, outside the check's scope (docs/TRUST.md); -fvcc-require-image-check refuses such a link"

/-- The note for a final link with no C compiled in this invocation
(`uncheckedFinalLink`) and no unit record in its inputs, which the
driver does not check: printed on
standard error, so that the check is never skipped silently (PR 21's
ninth and tenth reviews). -/
def uncheckedFinalNote (out : String) : String :=
  s!"lean-cc: note: {out}: the linked-image check was not run: a link of an executable with no C compiled in this invocation and no lean-cc unit record in its inputs; -fvcc-require-image-check refuses such a link"

/-! ## Informational queries -/

/-- The host gcc's own arguments for a query: the tool selectors (program
prefix, sysroot, linker), so that it answers for the installation and the
programs the build uses (`-fuse-ld=gold -print-prog-name=ld` is `ld.gold`). -/
def hostQueryArgs (o : Options) : Array String :=
  #["-m64"] ++ o.tools.flatten

/-- **The compile default of an invocation**: `hostPieLevel` of the bare
`hostBaseline`, the host gcc's own default, from one `gcc -E -dM` probe.
A `specs` file that selects the code model by some other option of the
invocation is an unsupported toolchain setup (docs/DRIVER.md, *Known
restrictions*). -/
def pieLevelOf (o : Options) : IO Nat := hostPieLevel (hostBaseline o)

/-- The host gcc's answer to a query. Its diagnostics are passed on, and
its failure is this driver's failure, so that a caller can tell an error
from an empty answer. -/
def hostOutput (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := "gcc", args }
  IO.eprint out.stderr
  if out.exitCode != 0 then
    IO.print out.stdout
    die s!"lean-cc: the host gcc failed to answer '{" ".intercalate args.toList}' (exit status {out.exitCode})"
  return out.stdout

/-- The search variables of GCC 11 a `-shared` link refuses
(docs/design/CODE-MODELS.md, section 10, D1), and the reference lookup
clears: `GCC_EXEC_PREFIX` and `LIBRARY_PATH` change both the CRT objects a
link selects and the answer of `-print-file-name`; `COMPILER_PATH` changes
which programs gcc runs (`collect2`, the linker). -/
def crtSearchVars : List String := ["GCC_EXEC_PREFIX", "COMPILER_PATH", "LIBRARY_PATH"]

/-- GCC's CRT objects of a shared object (`gcc -shared`'s startfiles and
endfiles on GNU/Linux: `crti.o`, `crtbeginS.o`, `crtendS.o`, `crtn.o`),
the reference a checked shared object's foreign objects are compared with
(`link.shared.foreign`, `Driver/Main.lean`; milestone 6, PIC PR 6b): each
as the host gcc finds it with no option of the invocation and with
`crtSearchVars` cleared (`-print-file-name`), by its real path. gcc uses
`-B` both to choose the `crti.o` it links and to answer the query, so a
query with the user's options would compare a replacement with itself
(D1); `sharedRefusal` refuses those options. Each is given with its name;
one gcc does not find (a bare name, not a path) is a refusal. -/
def sharedCrtObjects : IO (List (String × String)) := do
  let mut out := []
  for n in ["crti.o", "crtbeginS.o", "crtendS.o", "crtn.o"] do
    let env : Array (String × Option String) := (crtSearchVars.map fun v => (v, none)).toArray
    let r ← IO.Process.output { cmd := "gcc", args := #["-m64", "-print-file-name=" ++ n], env }
    if r.exitCode != 0 then
      IO.eprint r.stderr
      die s!"lean-cc: the host gcc failed to answer '-print-file-name={n}' (exit status {r.exitCode})"
    let p := r.stdout.trimAscii.toString
    let rp ← if p.startsWith "/" then (try pure (some (← IO.FS.realPath p).toString) catch _ => pure none) else pure none
    let some rp := rp
      | die s!"lean-cc: -shared: the host gcc does not find its {n} ('-print-file-name={n}' gives '{p}'), one of the CRT objects a checked shared object is compared with"
    out := out ++ [(n, rp)]
  return out

def usage : String :=
  "Usage: lean-cc [options] file...\n" ++
  "A GCC-compatible driver for lean-verified-c-compiler. It accepts GCC's options for\n" ++
  "C builds; options that would change the meaning of programs are rejected with the\n" ++
  "reason. See docs/DRIVER.md in the repository for the complete list.\n"

/-- The banner `-v` and `-###` print on standard error. -/
def verboseBanner (version : String) : IO Unit := do
  IO.eprintln s!"lean-cc version {version} (lean-verified-c-compiler)"
  IO.eprintln "Target: x86_64-pc-linux-gnu"
  IO.eprintln "Host toolchain (preprocessing, assembly and linking):"
  IO.eprint ((← hostOutput #["--version"]).splitOn "\n").head!
  IO.eprintln ""

/-- Answer one query. `banner` and `version` identify this compiler. The
`--version` text also reports the host toolchain that preprocesses,
assembles and links, with its own version text, because those steps are
its. The `-print-…` queries are about files and programs of the host
installation that the link step uses, so the host gcc answers them. -/
def answerQuery (banner version : String) (o : Options) : Query → IO Unit
  | .version => do
    IO.print banner
    IO.println ""
    IO.println "Preprocessing, assembly and linking use the host toolchain:"
    IO.print (← hostOutput #["--version"])
  | .dumpversion | .dumpfullversion => IO.println version
  | .dumpmachine => IO.println "x86_64-pc-linux-gnu"
  | .help => IO.print usage
  | .printFileName f => do IO.print (← hostOutput (hostQueryArgs o ++ #[s!"-print-file-name={f}"]))
  | .printProgName p => do IO.print (← hostOutput (hostQueryArgs o ++ #[s!"-print-prog-name={p}"]))
  | .printHost flag => do IO.print (← hostOutput (hostQueryArgs o ++ #[flag]))

end Driver
