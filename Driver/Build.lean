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
  (`-` is standard output). -/
  | compile (i : Input) (out : String)
  /-- Run a host program (`stage` names it in the time report). -/
  | host (stage : String) (cmd : String) (args : Array String)
  deriving Repr, BEq, Inhabited

structure Plan where
  steps : Array Step := #[]
  /-- Diagnostics GCC also gives as warnings (an unused linker input). -/
  warnings : Array String := #[]
  deriving Repr, Inhabited

def Plan.push (p : Plan) (s : Step) : Plan := { p with steps := p.steps.push s }

def hasDepFile (o : Options) : Bool := o.depArgs.contains "-MD" || o.depArgs.contains "-MMD"

/-- Dependency options for an input whose dependency file the driver
names itself (a compiled C input, or an assembly input assembled to a
temporary object), chosen as GCC chooses them: the file is `OUT.d` with
`-o OUT`, else `STEM.d` (`a-STEM.d` when linking); the target is `OUT`,
else `STEM.o` (also under `-E`), quoted for Make (`-MQ`). A user's `-MF`,
`-MT` or `-MQ` is kept. -/
def depDefaults (o : Options) (i : Input) : Array String :=
  if !hasDepFile o then #[] else
    let s := stem i.path
    let file := match o.output with
      | some out => withExt out "d"
      | none => if o.mode == .link then s!"a-{s}.d" else s!"{s}.d"
    let target := match o.mode, o.output with
      | .preprocess, _ => s ++ ".o"
      | _, some out => out
      | _, none => s ++ ".o"
    (if o.depArgs.contains "-MF" then #[] else #["-MF", file]) ++
      (if o.depArgs.contains "-MT" || o.depArgs.contains "-MQ" then #[] else #["-MQ", target])

/-- The base name of `-save-temps` files for an input, as GCC 11 names
them: with `-c`/`-S`, the output without its suffix (else the input's
stem, in the current directory); when linking, `OUT-STEM` (else
`a-STEM`). -/
def auxBase (o : Options) (i : Input) : String :=
  match o.mode, o.output with
  | .link, some out => out ++ "-" ++ stem i.path
  | .link, none => "a-" ++ stem i.path
  | _, some out => dropExt out
  | _, none => stem i.path

/-- Assembler options that hold of the compiler's own output, so they may
be given when compiling C: the generated assembly marks the stack
non-executable and is 64-bit. -/
def asmOkForGenerated : List String := ["--noexecstack", "--64"]

/-- The user's assembler options, split into the words the assembler sees. -/
def asmWords (o : Options) : List String := Id.run do
  let mut ws := #[]
  let mut prevX := false
  for a in o.asmArgs do
    if prevX then ws := ws.push a; prevX := false
    else if a == "-Xassembler" then prevX := true
    else ws := ws ++ ((dropS a 4).splitOn ",").toArray
  return ws.toList

/-- The assembler options passed when assembling generated assembly. -/
def generatedAsmArgs (o : Options) : Except String (Array String) := do
  for w in asmWords o do
    unless asmOkForGenerated.contains w do
      throw s!"lean-cc: assembler option '{w}' applies only to assembly inputs; the compiler's own output is not assembled with user assembler options (accepted with C input: {", ".intercalate asmOkForGenerated})"
  return o.asmArgs

def saveTempsArgs (o : Options) : Array String :=
  match o.saveTemps with
  | some "obj" => #["-save-temps=obj"]
  | some _ => #["-save-temps"]
  | none => #[]

def unusedWarning (i : Input) : String :=
  s!"lean-cc: warning: {i.path}: linker input file unused because linking not done"

/-- Steps that compile one compilable input to an object: the assembly
goes to `asmFile`, the object to `obj`; then the dependency file of a C
input, once the compilation has succeeded (GCC leaves none after a failed
compilation). -/
def compileSteps (o : Options) (cpp : CppCommand) (i : Input) (asmFile obj : String) :
    Except String (Array Step) := do
  let gen ← generatedAsmArgs o
  let mut s := #[Step.compile i asmFile,
                 .host "assemble" "gcc" (#["-c"] ++ gen ++ #["-x", "assembler", asmFile, "-o", obj])]
  if i.lang == .c && hasDepFile o then
    let (cmd, args) := cpp o i (depDefaults o i ++ #["-o", "/dev/null"])
    s := s.push (.host "deps" cmd args)
  return s

/-- The plan for `-E`, `-M` and `-MM`. -/
def planPreprocess (o : Options) (cpp : CppCommand) : Except String Plan := do
  -- Only these produce preprocessor output; others (objects, …) are unused, as in GCC.
  let ins := o.inputs.filter fun i => i.lang == .c || i.lang == .asmCpp || i.lang == .cpp_output
  if ins.isEmpty then throw "lean-cc: no input files"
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
    for i in ins do
      if isCompilable i then
        p := p.push (.compile i (o.output.getD (stem i.path ++ ".s")))
        if i.lang == .c && hasDepFile o then
          let (cmd, args) := cpp o i (depDefaults o i ++ #["-o", "/dev/null"])
          p := p.push (.host "deps" cmd args)
      else if i.lang == .asmCpp then
        -- As with GCC, `-S` on assembly with preprocessing preprocesses it
        -- to standard output (GCC ignores `-o` here).
        p := p.push (.host "preprocess" "gcc" (#["-E"] ++ cppCommon o ++ #["-x", langFlag i.lang, i.path]))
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
        let asmFile := if save then auxBase o i ++ ".s" else tmp ++ s!"/{n}-{stem i.path}.s"
        n := n + 1
        for s in ← compileSteps o cpp i asmFile out do p := p.push s
      else if i.lang == .asm || i.lang == .asmCpp then
        p := p.push (.host "assemble" "gcc"
          (#["-c"] ++ cppCommon o ++ o.asmArgs ++ saveTempsArgs o ++ #["-x", langFlag i.lang, i.path, "-o", out]))
      else
        p := { p with warnings := p.warnings.push (unusedWarning i) }
  | _ =>
    let mut linkArgs : Array String := #[]
    let mut n := 0
    for it in o.items do
      match it with
      | .arg a => linkArgs := linkArgs.push a
      | .input i =>
        let base := if save then auxBase o i else tmp ++ s!"/{n}-{stem i.path}"
        if isCompilable i then
          n := n + 1
          for s in ← compileSteps o cpp i (base ++ ".s") (base ++ ".o") do p := p.push s
          linkArgs := linkArgs.push (base ++ ".o")
        else if i.lang == .asm || i.lang == .asmCpp then
          n := n + 1
          p := p.push (.host "assemble" "gcc"
            (#["-c"] ++ cppCommon o ++ depDefaults o i ++ o.asmArgs ++ saveTempsArgs o ++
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
  | .compile i out => " " ++ " ".intercalate (["lean-cc", "-cc1", i.path, "-o", out].map quoteWord)
  | .host _ cmd args => " " ++ " ".intercalate ((cmd :: args.toList).map quoteWord)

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
    | .compile i out => writeOut out (← compile i)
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
  checkInputsExist o
  match planPreprocess o cpp with
  | .error e => die e
  | .ok p => execute ref o (fun _ => pure "") p

/-- `-S`, `-c` and linking, with `compile` as the backend. -/
def build (ref : IO.Ref Timing) (o : Options) (compile : Input → IO String)
    (cpp : CppCommand := hostCpp) : IO Unit := do
  -- `-v` (or `-###`) alone reports the version, as GCC does.
  if o.items.isEmpty && (o.verbose || o.dryRun) then return
  -- In link mode, `-l` arguments alone are inputs too.
  if o.inputs.isEmpty && (o.mode != .link || o.items.isEmpty) then die "lean-cc: no input files"
  checkInputsExist o
  let tmp ← mkTempDir
  try
    match planBuild o cpp tmp with
    | .error e => die e
    | .ok p => execute ref o compile p
  finally
    IO.FS.removeDirAll tmp

/-! ## Informational queries -/

/-- The host gcc's own arguments for a query: its program prefix and
sysroot, so that it answers for the installation the link uses. -/
def hostQueryArgs (o : Options) : Array String :=
  #["-m64"] ++ o.cppArgs.filter fun a => a.startsWith "-B" || a.startsWith "--sysroot="

def hostOutput (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := "gcc", args }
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
