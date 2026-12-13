/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Args

/-!
# `lean-cc`: planning and running the build steps

The driver turns the parsed `Options` into a `Plan`: an ordered list of
steps, each either an in-process compilation of one input to assembly
text (`Step.compile`, done by the backend) or a command for the host
toolchain (`Step.host`: preprocessing, assembling the user's assembly,
assembling generated assembly, writing dependency files, linking).

The planner (`plan`) is a pure function, so that its decisions (output
names, `-save-temps` names, dependency-file names and targets, link
order) are unit-tested (`tests/lean/DriverPlanTests.lean`). The executor
(`execute`) runs the steps, or prints them for `-###` and `-v`.

**The backend slots in here.** Everything that turns a compilable input
into assembly text is the `compile` function passed to `build`; the
command that preprocesses C (for `-E`, `-M`/`-MM` and the dependency files
of compiled C) is the `CppCommand` passed to `preprocess` and `build`,
which defaults to the host `gcc` (`hostCpp`). When the frontend's own
preprocessor command is used for C, it replaces `hostCpp`, and every C
preprocessing step follows it.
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

/-- Per-pass timing, recorded from the first milestone (PLAN.md, *Compile time*). -/
structure Timing where
  passes : Array (String × Nat) := #[]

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
memory is this process's own and excludes children. -/
def writeTiming (file : String) (args : List String) (t : Timing) : IO Unit := do
  let rss ← peakRssKb
  let passes := t.passes.toList.map fun (n, ns) => s!"\{\"pass\":\"{jsonEscape n}\",\"ns\":{ns}}"
  let argv := ",".intercalate (args.map fun a => s!"\"{jsonEscape a}\"")
  let line := s!"\{\"args\":[{argv}],\"passes\":[{",".intercalate passes}],\"peak_rss_kb\":{rss}}\n"
  let h ← IO.FS.Handle.mk file .append
  h.putStr line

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

def isCompilable (i : Input) : Bool := i.lang == .c || i.lang == .cpp_output || i.lang == .fixture

def langFlag : Lang → String
  | .asm => "assembler" | .asmCpp => "assembler-with-cpp" | .c => "c"
  | .cpp_output => "cpp-output" | _ => "none"

/-- The target ISA of every host preprocessing and assembly step: baseline
x86-64 (docs/PROFILE.md, *CPU features*), whatever the host gcc's own
default `-march` is, so that predefined feature macros (`__SSE4_2__`, …)
describe what this compiler targets. A user's `-mtune=` comes later and
wins; any other `-march=` is rejected by the parser. -/
def hostBaseline : Array String := #["-march=x86-64", "-mtune=generic"]

/-- Arguments common to every host preprocessing step. -/
def cppCommon (o : Options) : Array String :=
  hostBaseline ++ o.cppFlags ++ o.cppArgs ++ o.depArgs ++
    (match o.std with | some s => #[s!"-std={s}"] | none => #[])

/-- How C input is preprocessed: given the options, the input and the
extra arguments of this step (output, dependency-file names, `-E` output
options), the command and its arguments. -/
abbrev CppCommand := Options → Input → Array String → String × Array String

/-- The host `gcc` as the C preprocessor. -/
def hostCpp : CppCommand := fun o i extra =>
  ("gcc", #["-E"] ++ cppCommon o ++ extra ++ #["-x", langFlag i.lang, i.path])

/-- One step of a build. -/
inductive Step where
  /-- Compile a compilable input to assembly text, written to `out`
  (`-` is standard output). `source` is the user's input the step comes
  from: `i` itself, or the C source that an earlier step preprocessed to
  `i` (for a dependency file, `-save-temps` or `-H`). The backend is given
  `source`: C goes through `lean-c-frontend`, which preprocesses it itself
  (`Driver/Frontend.lean`), so the host's `.i` is then only a by-product. -/
  | compile (i : Input) (out : String) (source : Input)
  /-- Run a host program (`stage` names it in the time report). -/
  | host (stage : String) (cmd : String) (args : Array String)
  /-- Copy a private file to its final place (`-` is standard output):
  a dependency file, published once the compilation has succeeded. Not
  done if `dst` is the same file as `keep` (GCC's object replaces a
  dependency file of the same name). -/
  | copy (src dst : String) (keep : Option String := none)
  deriving Repr, BEq, Inhabited

structure Plan where
  steps : Array Step := #[]
  /-- Diagnostics GCC also gives as warnings (an unused linker input). -/
  warnings : Array String := #[]
  deriving Repr, Inhabited

def Plan.push (p : Plan) (s : Step) : Plan := { p with steps := p.steps.push s }

def hasDepFile (o : Options) : Bool := o.depArgs.contains "-MD" || o.depArgs.contains "-MMD"

/-- The words forwarded to the preprocessor, as it reads them (validated
when parsed, `parseCppForwarded`). -/
def cppFwdArgs (o : Options) : List Arg :=
  (parseCppForwarded o.cppFwd.toList).toOption.getD []

/-- The user's direct dependency options, read with their operands (so
in `-MT -MFx` the target is `-MFx`). -/
def depArgsParsed (o : Options) : List Arg :=
  (parseArgs driverTable .asFlag (fun _ _ => none) o.depArgs.toList).toOption.getD []

/-- Did the user give the dependency option `flag` (`-MF`, `-MT`, `-MQ`),
directly or through `-Wp,`/`-Xpreprocessor`? -/
def userDepOpt (o : Options) (flag : String) : Bool :=
  (depArgsParsed o ++ cppFwdArgs o).any (·.name? == some flag)

/-- The direct dependency options without `-MF FILE`. -/
def depArgsWithoutMF (o : Options) : Array String :=
  ((depArgsParsed o).filter (·.name? != some "-MF")).flatMap (·.words) |>.toArray

/-- The effective mode for dependency names: `-M`/`-MM` preprocess,
whatever `-c`, `-S` or linking also asks. -/
def depMode (o : Options) : Mode := if o.depsOnly then .preprocess else o.mode

/-- The dependency file GCC names for an input when the user names none:
`OUT.d` with `-o OUT`, else `STEM.d` (`a-STEM.d` when linking). -/
def depFileDefault (o : Options) (i : Input) : String :=
  match o.output with
  | some out => withExt out "d"
  | none => if o.mode == .link then s!"a-{stem i.path}.d" else s!"{stem i.path}.d"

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

/-- Dependency options for an input whose dependency file the driver
names itself (a compiled C input, or an assembly input assembled to a
temporary object), chosen as GCC chooses them (`depFileDefault`,
`depTargetDefault`). A user's `-MF`, `-MT` or `-MQ`, given directly or
through `-Wp,`/`-Xpreprocessor`, is kept. -/
def depDefaults (o : Options) (i : Input) : Array String :=
  if !hasDepFile o then #[] else
    (if userDepOpt o "-MF" then #[] else #["-MF", depFileDefault o i]) ++ depTargetDefault o i

/-- A path's last component. -/
def fileNameOf (p : String) : String := (System.FilePath.mk p).fileName.getD p

/-- `p` without a final `.exe`, the only suffix GCC 11 removes from a
link output to name the auxiliary files. -/
def dropExe (p : String) : String := if p.endsWith ".exe" then (p.dropEnd 4).toString else p

/-- The base name of `-save-temps` files for an input, as GCC 11 names
them. With `-c`/`-S`: the output without its suffix, else the input's
stem. When linking: `OUT-STEM`, where `OUT` is the output without a final
`.exe` (`a` without `-o`), except that a single input whose stem is `OUT`'s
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
  | .link, none => "a-" ++ stem i.path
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

/-- The preprocessor-output options that reach the one preprocessing pass
of compiled C (`-dM` and the other dumps would replace the source the
backend reads; GCC ignores them when compiling). -/
def cppOutForCompile (o : Options) : Array String :=
  o.cppOutArgs.filter (["-H", "-P", "-C", "-CC"].contains ·)

/-- A path with `.` and empty components removed, to compare two names of
an output in the plan (`./out.o` is `out.o`). -/
def normPath (p : String) : String :=
  let abs := p.startsWith "/"
  let cs := (p.splitOn "/").filter fun c => c != "" && c != "."
  (if abs then "/" else "") ++ "/".intercalate cs

/-- Steps that compile one compilable input to assembly in `asmFile`, and
then, unless `obj` is `none` (`-S`), assemble it to `obj`. `scratch` is a
private base name for this input's temporary files.

A C input with a dependency file, or under `-save-temps`, is read once:
one preprocessing pass writes the preprocessed source (kept as `AUX.i`
under `-save-temps`) and the dependency file, if one is asked for, and the
backend compiles that preprocessed source. So the dependencies are those of exactly what is compiled, also
for standard input. The dependency file is written privately and copied
to its place only after the compilation (and the assembly) succeeded, as
GCC leaves none after a failed compilation; with `-c`, GCC's object
replaces a dependency file of the same name, so none is copied then. -/
def compileSteps (o : Options) (cpp : CppCommand) (i : Input) (scratch asmFile : String)
    (obj : Option String) : Except String (Array Step) := do
  let mut s : Array Step := #[]
  let mut src := i
  let mut publish : Array Step := #[]
  if i.lang == .c then
    if let some w := forwardedDepOutput o then
      throw (rejectMsg w "a dependency-output option given through -Wp, or -Xpreprocessor cannot be kept private until the compilation of C succeeds; give it directly (-MD, -MMD, -MF FILE)")
  if i.lang == .c && (hasDepFile o || o.saveTemps.isSome || o.cppOutArgs.contains "-H") then
    let pp := if o.saveTemps.isSome then auxBase o i ++ ".i" else scratch ++ ".i"
    if hasDepFile o then
      let depTmp := scratch ++ ".d"
      let (cmd, args) := cpp { o with depArgs := depArgsWithoutMF o } i
        (cppOutForCompile o ++ #["-MF", depTmp] ++ depTargetDefault o i ++ #["-o", pp])
      s := s.push (.host "preprocess" cmd args)
      if obj.map normPath != some (normPath (depFile o i)) then
        publish := #[.copy depTmp (depFile o i) obj]
    else
      let (cmd, args) := cpp o i (cppOutForCompile o ++ #["-o", pp])
      s := s.push (.host "preprocess" cmd args)
    src := ⟨pp, .cpp_output⟩
  s := s.push (.compile src asmFile i)
  if let some ob := obj then
    let gen ← generatedAsmArgs o
    s := s.push (.host "assemble" "gcc"
      (#["-c"] ++ toolSelection o ++ gen ++ #["-x", "assembler", asmFile, "-o", ob]))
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

/-- The plan for `-S`, `-c` and linking. `tmp` is a private temporary
directory. -/
def planBuild (o : Options) (cpp : CppCommand) (tmp : String) : Except String Plan := do
  if o.stdinNoLang then throw "lean-cc: -E or -x required when input is from standard input"
  let ins := o.inputs
  let save := o.saveTemps.isSome
  let mut p : Plan := {}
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
        p := p.push (.host "preprocess" "gcc" (#["-E"] ++ cppCommon o ++ o.cppOutArgs ++ depDefaults o i ++
          #["-x", langFlag i.lang, i.path]))
      else if i.lang != .asm then
        p := { p with warnings := p.warnings.push (unusedWarning i) }
  | .compile =>
    let objs := ins.filter fun i => isCompilable i || i.lang == .asm || i.lang == .asmCpp
    if o.output.isSome && objs.size > 1 then
      throw "lean-cc: cannot specify -o with -c and multiple files"
    let mut n := 0
    for i in ins do
      let out := o.output.getD (stem i.path ++ ".o")
      if isCompilable i then
        let scratch := tmp ++ s!"/{n}-{stem i.path}"
        let asmFile := if save then auxBase o i ++ ".s" else scratch ++ ".s"
        n := n + 1
        for s in ← compileSteps o cpp i scratch asmFile (some out) do p := p.push s
      else if i.lang == .asm || i.lang == .asmCpp then
        p := p.push (.host "assemble" "gcc"
          (#["-c"] ++ cppCommon o ++ o.cppOutArgs ++ o.asmArgs ++ saveTempsArgs o ++
            #["-x", langFlag i.lang, i.path, "-o", out]))
      else
        p := { p with warnings := p.warnings.push (unusedWarning i) }
  | _ =>
    let mut linkArgs : Array String := #[]
    let mut n := 0
    for it in o.items do
      match it with
      | .arg a => linkArgs := linkArgs.push a
      | .input i =>
        let scratch := tmp ++ s!"/{n}-{stem i.path}"
        let base := if save then auxBase o i else scratch
        if isCompilable i then
          n := n + 1
          for s in ← compileSteps o cpp i scratch (base ++ ".s") (some (base ++ ".o")) do
            p := p.push s
          linkArgs := linkArgs.push (base ++ ".o")
        else if i.lang == .asm || i.lang == .asmCpp then
          n := n + 1
          p := p.push (.host "assemble" "gcc"
            (#["-c"] ++ cppCommon o ++ o.cppOutArgs ++ depDefaults o i ++ o.asmArgs ++ saveTempsArgs o ++
              #["-x", langFlag i.lang, i.path, "-o", base ++ ".o"]))
          linkArgs := linkArgs.push (base ++ ".o")
        else
          linkArgs := linkArgs.push i.path
    -- Without `-o`, gcc's own default (`a.out`) applies, and the link line
    -- is the one gcc itself would run (Meson's `-Wl,--version` probe).
    p := p.push (.host "link" "gcc" (linkArgs ++ (match o.output with | some f => #["-o", f] | none => #[])))
  return p

/-- Quote one word as `-###` does. -/
def quoteWord (s : String) : String :=
  "\"" ++ s.foldl (fun acc c => if c == '"' || c == '\\' then acc.push '\\' |>.push c else acc.push c) "" ++ "\""

/-- A step as `-###` and `-v` print it. The in-process compilation is shown
as the pseudo-command `lean-cc -cc1`; it is not a separate program. -/
def showStep : Step → String
  | .compile i out _ => " " ++ " ".intercalate (["lean-cc", "-cc1", i.path, "-o", out].map quoteWord)
  | .host _ cmd args => " " ++ " ".intercalate ((cmd :: args.toList).map quoteWord)
  | .copy src dst _ => " " ++ " ".intercalate (["lean-cc", "-copy", src, dst].map quoteWord)

/-- The files a step names as its outputs (not counting standard output
and `/dev/null`): the compilation's output, a copy's destination, and the
effective `-o` and `-MF` operands of a host command. For a host `gcc`
command, `checkWritesNotInputs` uses the outputs gcc itself plans
(`gccWrites`) instead. -/
def Step.writes : Step → List String
  | .compile _ out _ => [out].filter (· != "-")
  | .copy _ dst _ => [dst].filter (· != "-")
  | .host _ _ args => (driverWrites args.toList).filter fun f => f != "-" && f != "/dev/null"

/-- The programs gcc runs when run with `args`, as it selects them (`-B`
prefixes and directories, `--sysroot`, `-fuse-ld=`): the names `gcc ARGS
-print-prog-name=P` gives, which are the names `gcc -###` prints, with the
tool each is (`collect2` runs `ld`). -/
def hostPrograms (args : Array String) : IO (List (String × Tool)) := do
  let mut r : List (String × Tool) := []
  for (p, t) in [("cc1", Tool.cpp), ("as", .as), ("collect2", .ld), ("ld", .ld)] do
    let out ← IO.Process.output { cmd := "gcc", args := args ++ #[s!"-print-prog-name={p}"] }
    if out.exitCode != 0 then die s!"lean-cc: the host gcc cannot name its program '{p}'"
    r := r ++ [(out.stdout.trimAscii.toString, t)]
  return r

/-- The files gcc would write when run with `args`, as it plans them
itself (`gcc -###`), so that its implicit outputs count too: `-save-temps`
files, default dependency files, and outputs forwarded with
`-Wp,`/`-Xpreprocessor`/`-Wa,`/`-Wl,`. Each command is read as the tool
gcc selected for it reads it (`hostPrograms`), with the tool's own rules:
the last of the options setting one destination wins, and a link map
named by a directory goes inside it. A command of a program gcc did not
select as one of its tools is refused, as its writes cannot be known.
`none` if gcc rejects `args` (it would then run nothing). -/
def gccWrites (args : Array String) : IO (Option (List String)) := do
  let out ← IO.Process.output { cmd := "gcc", args := #["-###"] ++ args }
  if out.exitCode != 0 then return none
  let progs ← hostPrograms args
  let mut ws : List String := []
  for l in out.stderr.splitOn "\n" do
    unless l.startsWith " " do continue
    match (splitResponse l).toList with
    | [] => pure ()
    | prog :: rest =>
      let some t := progs.lookup prog
        | die s!"lean-cc: cannot tell which files the host program '{prog}' would write (gcc selects {", ".intercalate (progs.map (·.1))})"
      for d in toolWrites t rest do
        let isDir ← match d with
          | .ldMap m _ => System.FilePath.isDir m
          | .file _ => pure false
        if let some f := d.resolve fun _ => isDir then ws := ws ++ [f]
  return some ws

/-- The device and inode of each path (following symbolic links), so that
two names of one file (hard links) are recognised. -/
def fileIds (paths : Array String) : IO (Array String) := do
  if paths.isEmpty then return #[]
  let out ← IO.Process.output { cmd := "stat", args := #["-L", "-c", "%d:%i", "--"] ++ paths }
  let ids := (out.stdout.splitOn "\n").filter (· != "") |>.toArray
  if out.exitCode != 0 || ids.size != paths.size then
    die s!"lean-cc: cannot identify the files {paths.toList}"
  return ids

def runOrDie (cmd : String) (args : Array String) : IO Unit := do
  let child ← IO.Process.spawn { cmd, args, stdin := .inherit, stdout := .inherit, stderr := .inherit }
  let rc ← child.wait
  if rc != 0 then die s!"lean-cc: '{cmd}' failed with exit status {rc}"

/-- Write assembly to a file, or to standard output for `-o -`. -/
def writeOut (path : String) (s : String) : IO Unit :=
  if path == "-" then IO.print s else IO.FS.writeFile path s

/-- Run a plan, or print it under `-###`. Under `-v` each step is printed
before it runs, and the host steps get `-v` too, so that their own
details (include search list, the linker command line) are reported as
GCC reports them. -/
def execute (ref : IO.Ref Timing) (o : Options) (compile : Input → IO String) (p : Plan) : IO Unit := do
  for w in p.warnings do IO.eprintln w
  if o.dryRun then
    for s in p.steps do IO.eprintln (showStep s)
    return
  for s in p.steps do
    if o.verbose then IO.eprintln (showStep s)
    match s with
    | .compile _ out source => writeOut out (← compile source)
    | .copy src dst keep =>
      let same ← match keep with
        | some k =>
          if dst != "-" && (← System.FilePath.pathExists k) && (← System.FilePath.pathExists dst) then
            pure ((← fileIds #[k, dst]).toList.eraseDups.length == 1)
          else pure false
        | none => pure false
      unless same do
        let b ← IO.FS.readBinFile src
        if dst == "-" then (← IO.getStdout).write b else IO.FS.writeBinFile dst b
    | .host stage cmd args =>
      let args := if o.verbose && cmd == "gcc" then #["-v"] ++ args else args
      timed ref s!"host:{stage}" (runOrDie cmd args)

/-- Refuse an output path that is also an input (GCC refuses this too);
otherwise a link could overwrite its own source. -/
def checkOutputNotInput (o : Options) : IO Unit := do
  let some out := o.output | return
  if out == "-" || !(← System.FilePath.pathExists out) then return
  let outReal ← IO.FS.realPath out
  for i in o.inputs do
    if i.lang != .fixture && i.path != "-" && (← System.FilePath.pathExists i.path) then
      if (← IO.FS.realPath i.path) == outReal then
        die s!"lean-cc: input file '{i.path}' is the same as output file"

/-- Refuse a plan that would write over one of its inputs: an intermediate
(a `-save-temps` file, a dependency file) can have the name of another
input, as in `-c -save-temps a.c a.s` or `-c -save-temps a.S a.s`, which
GCC carries out, overwriting `a.s` before assembling it. Every file every
step can write counts: for a host `gcc` step, those gcc itself plans
(`gccWrites`: its effective destinations, which include the step's own
`-o` and `-MF`), or, if gcc rejects the step's arguments, the outputs the
step names; for the other steps, those the plan names. A file is an input's if it
has the same real path or the same device and inode (a hard link).
Checked before any step runs, in every mode. -/
def checkWritesNotInputs (o : Options) (p : Plan) : IO Unit := do
  let mut ins : Array (String × System.FilePath) := #[]
  for i in o.inputs do
    if i.lang != .fixture && i.path != "-" && (← System.FilePath.pathExists i.path) then
      ins := ins.push (i.path, ← IO.FS.realPath i.path)
  if ins.isEmpty then return
  let mut ws : Array (String × System.FilePath) := #[]
  for s in p.steps do
    let writes ← match s with
      | .host _ "gcc" args => do pure ((← gccWrites args).getD s.writes)
      | _ => pure s.writes
    for w in writes do
      if w != "-" && w != "/dev/null" && (← System.FilePath.pathExists w) then
        ws := ws.push (w, ← IO.FS.realPath w)
  let inIds ← fileIds (ins.map (·.1))
  let wIds ← fileIds (ws.map (·.1))
  for ((w, wr), wid) in ws.zip wIds do
    for ((ip, ir), iid) in ins.zip inIds do
      if wr == ir || wid == iid then
        die s!"lean-cc: input file '{ip}' would be overwritten: this build writes '{w}'"

/-- Every input file must exist, as GCC checks before running anything. -/
def checkInputsExist (o : Options) : IO Unit := do
  for i in o.inputs do
    if i.lang != .fixture && i.path != "-" && !(← System.FilePath.pathExists i.path) then
      die s!"lean-cc: error: {i.path}: No such file or directory"

def mkTempDir : IO String := do
  let out ← IO.Process.output { cmd := "mktemp", args := #["-d", "-t", "lean-cc.XXXXXX"] }
  if out.exitCode != 0 then die "lean-cc: cannot create a temporary directory"
  return out.stdout.trimAscii.toString

/-- `-E`, `-M` and `-MM`. -/
def preprocess (ref : IO.Ref Timing) (o : Options) (cpp : CppCommand := hostCpp) : IO Unit := do
  -- `-###` only prints the plan: no input need exist (as with GCC).
  unless o.dryRun do checkInputsExist o
  match planPreprocess o cpp with
  | .error e => die e
  | .ok p =>
    unless o.dryRun do checkWritesNotInputs o p
    execute ref o (fun _ => pure "") p

/-- The scratch directory `-###` shows: it prints the plan without
creating one. -/
def dryRunScratch : String := "/tmp/lean-cc.XXXXXX"

/-- `-S`, `-c` and linking, with `compile` as the backend. The backend gets
the effective code-generation settings with each input; `refusal` says,
before anything runs, which settings it cannot honour for an input (see
`placeholderRefusal`), so that none is accepted without being carried
out. -/
def build (ref : IO.Ref Timing) (o : Options) (compile : Codegen → Input → IO String)
    (refusal : Codegen → Input → Option String) (cpp : CppCommand := hostCpp) : IO Unit := do
  -- `-v` (or `-###`) alone reports the version, as GCC does.
  if o.items.isEmpty && (o.verbose || o.dryRun) then return
  -- In link mode, `-l` arguments alone are inputs too.
  if o.inputs.isEmpty && (o.mode != .link || o.items.isEmpty) then die "lean-cc: no input files"
  for i in o.inputs do
    if let some e := refusal o.codegen i then die e
  -- `-###` prints the plan: no input need exist and no scratch directory is made.
  if o.dryRun then
    match planBuild o cpp dryRunScratch with
    | .error e => die e
    | .ok p => execute ref o (compile o.codegen) p
    return
  checkInputsExist o
  let tmp ← mkTempDir
  try
    match planBuild o cpp tmp with
    | .error e => die e
    | .ok p =>
      checkWritesNotInputs o p
      execute ref o (compile o.codegen) p
  finally
    IO.FS.removeDirAll tmp

/-! ## What the placeholder backend honours -/

/-- The flags asking for code-generation settings that the placeholder
backend (milestone 1's, which compiles the fixture inputs) does not carry
out. Its output keeps the frame pointer, calls through the PLT, addresses
data PC-relatively (so it is PIE-compatible, and also links without PIE),
gives every definition default visibility in `.text`, `.data` or `.bss`,
contains no debug information, no CFI, no `.ident` and no path but the
fixture's own file name, and gives no library function its library
semantics. So it honours every setting except: debug information, a
visibility other than `default`, per-function or per-object sections,
omitting the frame pointer, either kind of unwind tables, `-fexceptions`
and `-fno-plt`. -/
def placeholderUnhonoured (c : Codegen) : Array String :=
  (if c.debugLevel == 0 then #[] else if c.debugLevel == 2 then #["-g"] else #[s!"-g{c.debugLevel}"]) ++
  (match c.visibility with
    | .default => #[] | .hidden => #["-fvisibility=hidden"]
    | .internal => #["-fvisibility=internal"] | .«protected» => #["-fvisibility=protected"]) ++
  (if c.functionSections then #["-ffunction-sections"] else #[]) ++
  (if c.dataSections then #["-fdata-sections"] else #[]) ++
  (if c.omitFramePointer == some true then #["-fomit-frame-pointer"] else #[]) ++
  (if c.unwindTables == some true then #["-funwind-tables"] else #[]) ++
  (if c.asyncUnwindTables == some true then #["-fasynchronous-unwind-tables"] else #[]) ++
  (if c.exceptions then #["-fexceptions"] else #[]) ++
  (if c.plt then #[] else #["-fno-plt"])

/-- The refusal of the placeholder backend: for a fixture input, the first
setting it does not honour. C input is refused by the compilation itself
(it needs `lean-c-frontend`), whatever the settings. -/
def placeholderRefusal (c : Codegen) (i : Input) : Option String :=
  if i.lang != .fixture then none else
    (placeholderUnhonoured c)[0]?.map fun f =>
      rejectMsg f s!"the placeholder backend that compiles '{i.path}' does not implement it (docs/DRIVER.md, Code-generation settings)"

/-! ## Informational queries -/

/-- The host gcc's own arguments for a query: the tool selectors (program
prefix, sysroot, linker), so that it answers for the installation and the
programs the build uses (`-fuse-ld=gold -print-prog-name=ld` is `ld.gold`). -/
def hostQueryArgs (o : Options) : Array String :=
  #["-m64"] ++ o.tools.flatten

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
