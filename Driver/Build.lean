/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Args
import Driver.CheckImage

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
command that preprocesses C is the `CppCommand` passed to `preprocess`
and `build`, which defaults to the host `gcc` (`hostCpp`). `-E`, `-M` and
`-MM` alone use `hostCpp`; compiled C uses the frontend's own
preprocessing command (`Driver.frontendCpp`) for its one preprocessing
pass (the dependency file, `-save-temps`'s `.i`, `-H`) and for the files
the alias checks find it reads (`inputReads`), so that each reads the
headers the frontend reads (Codex round 5 on PR #213).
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
  /-- The output of a staged link as `build` resolved it (`outputTarget`),
  against which the time report is checked before it is written. -/
  output : Option String := none
  /-- The files the build's alias checks found it reads
  (`checkWritesNotInputs`, and after a link the replay's), against which
  the time report, written last, is checked too (PR 61's third review). -/
  reads : Array String := #[]
  /-- Whether `reads` is complete: false while the build is finding the
  files it reads, so that a build that fails then writes no time report,
  which could be one of those it had not found yet (PR 61's fourth
  review). -/
  readsKnown : Bool := true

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

/-- The script through which the time report is appended (issue #82): it
opens the report once, appending (`>>`, which creates a file that does
not exist, also through a dangling symbolic link: a report through a
dangling link elsewhere is written there, PR 21's eighth review), reads
the identity of the file it opened (`stat -L` of `/dev/fd/3`), and
writes the line, its standard input of `$3` bytes, through that
descriptor, in one write (`dd`: a record is not split among those of
other invocations appending to the same report; Codex round 2 on PR
#143), only if the file is none of the files listed, one per line, in
the file `$2` (status 3 if it is one, 2 if the report cannot be
opened). A report that does not exist yet is first compared by its
resolved path (`readlink -m`, as `samePath` compares names, a name's
trailing newlines kept) with those files, so that one of them that does
not exist (the output of a failed build) is not created by opening the
report. A listed file is passed over only if `stat` says it does not
exist (its message's last words, after the quoted name); when its
identity, or a resolved path, cannot be read, the line is not written
(status 4; Codex rounds 1 and 2 on PR #143). Every exit reads the line
first, so that its writer is not left with a closed pipe. -/
def timingScript : String :=
  "f=$1; list=$2; len=$3\n" ++
  "out() { cat >/dev/null; exit \"$1\"; }\n" ++
  "if [ ! -e \"$f\" ]; then\n" ++
  "  t=$(readlink -m -- \"$f\" && printf x) || out 2; t=${t%?x}\n" ++
  "  while IFS= read -r g <&4; do\n" ++
  "    tg=$(readlink -m -- \"$g\" && printf x) || out 4; tg=${tg%?x}; [ \"$tg\" = \"$t\" ] && out 3\n" ++
  "  done 4<\"$list\"\n" ++
  "fi\n" ++
  "exec 3>>\"$f\" || out 2\n" ++
  "id=$(stat -L -c '%d:%i' /dev/fd/3) || out 2\n" ++
  "while IFS= read -r g <&4; do\n" ++
  "  if gid=$(stat -L -c '%d:%i' -- \"$g\" 2>/dev/null); then [ \"$gid\" = \"$id\" ] && out 3\n" ++
  "  else e=$(stat -L -c '%d:%i' -- \"$g\" 2>&1 >/dev/null)\n" ++
  "    case $e in *\": No such file or directory\"|*\": Not a directory\") ;; *) out 4 ;; esac; fi\n" ++
  "done 4<\"$list\"\n" ++
  "dd bs=\"$len\" count=1 iflag=fullblock status=none >&3 || exit 2\n"

/-- One JSON line per invocation. Passes named `host:…` are stages
delegated to the host toolchain (wall time of the child process); the peak
memory is this process's own and excludes children. The line is appended
through the file opened (`timingScript`), given on its standard input,
and `forbidden` (the build's output and the files it reads, each once)
in a file, so that neither has a limit on its length as the arguments
of a process have (Codex rounds 1 and 2 on PR #143: a long command
line, a link of many archive members); the line only if that file is
none of `forbidden` (issue #82: the path is not opened again after it
was checked). Why it was not written, if it was not: a forbidden name
with a newline, which the list cannot hold, is not compared, and the
report is not written. -/
def writeTiming (file : String) (args : List String) (t : Timing) (forbidden : List String := []) :
    IO (Option String) := do
  let rss ← peakRssKb
  let passes := t.passes.toList.map fun (n, ns) => s!"\{\"pass\":\"{jsonEscape n}\",\"ns\":{ns}}"
  let argv := ",".intercalate (args.map fun a => s!"\"{jsonEscape a}\"")
  let line := s!"\{\"args\":[{argv}],\"passes\":[{",".intercalate passes}],\"peak_rss_kb\":{rss}}\n"
  let forbidden := forbidden.eraseDups
  if forbidden.any (·.contains '\n') then
    return some "a file the build reads or writes has a newline in its name, so the file opened cannot be compared with it"
  let (h, list) ← IO.FS.createTempFile
  try
    h.putStr (String.join (forbidden.map (· ++ "\n"))); h.flush
    let argsSh : Array String := #["-c", timingScript, "sh", file, list.toString, toString line.utf8ByteSize]
    let child ← IO.Process.spawn
      { cmd := "sh", args := argsSh, env := #[("LC_ALL", some "C")], stdin := .piped, stdout := .null, stderr := .piped }
    let (stdin, child) ← child.takeStdin
    -- A script that stops early still reads the line (`out`); a failure to
    -- write it is the script's to report, by its status.
    try stdin.putStr line; stdin.flush catch _ => pure ()
    let err ← child.stderr.readToEnd
    match ← child.wait with
    | 0 => return none
    | 3 => return some "the file opened is the output or one the build reads"
    | 4 => return some "whether the file opened is the output or one the build reads cannot be told"
    | _ => throw (IO.userError s!"lean-cc: {file}: the time report cannot be written: {err.trimAscii}")
  finally
    try IO.FS.removeFile list catch _ => pure ()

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
fourth review). A user's `-mtune=`, `-fpie` or `-fno-pie` comes later
and wins; any other `-march=` is rejected by the parser. -/
def hostBaseline (_o : Options) : Array String :=
  #["-march=x86-64", "-mtune=generic"]

/-- The user's arguments of every host preprocessing step. -/
def cppUser (o : Options) : Array String :=
  o.cppFlags ++ o.cppArgs ++ o.depArgs ++ (match o.std with | some s => #[s!"-std={s}"] | none => #[])

/-- Arguments common to every host preprocessing step. -/
def cppCommon (o : Options) : Array String := hostBaseline o ++ cppUser o

/-- How C input is preprocessed: given the options, the input and the
extra arguments of this step (output, dependency-file names, `-E` output
options), the command and its arguments. -/
abbrev CppCommand := Options → Input → Array String → String × Array String

/-- The host `gcc` as the C preprocessor; for C, with the frontend's
profile macros (`profileCppArgs`). -/
def hostCpp : CppCommand := fun o i extra =>
  ("gcc", #["-E"] ++ hostBaseline o ++ (if i.lang == .c then profileCppArgs else #[]) ++ cppUser o ++ extra ++
    #["-x", langFlag i.lang, i.path])

/-- The environment changes of the preprocessing pass of compiled C (a
`Step.host` side pass) and of its reads pre-pass (`inputReads`): no
variable that asks GCC for an implicit dependency file (`depEnvVars`),
nor an include-path one, which the frontend's command passes as options
instead, as its own preprocessor runs without them
(`CFrontend.ExternalCpp.childEnv`). -/
def sidePassEnv : Array (String × Option String) :=
  (depEnvVars ++ ["CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "OBJC_INCLUDE_PATH"]).toArray.map (·, none)

/-- The line `l` of a dependency file without its words starting with
`pre` and staying under it (each with the blanks before it); words end at a blank not escaped
by a backslash, as GCC writes them; the blanks after the last word stay. -/
def dropWordsStarting (pre : String) (l : String) : String := Id.run do
  -- Under the directory by its spelling with no `..` after it: a name
  -- that leaves it (`DIR/../common.h`) is kept (Codex round 10 on PR #213).
  let under (w : String) : Bool :=
    w.startsWith pre && !(((w.drop pre.length).toString.splitOn "/").contains "..")
  let cs := l.toList
  let mut out := ""
  let mut blanks := ""
  let mut word := ""
  let mut esc := false
  for c in cs do
    if (c == ' ' || c == '\t') && !esc then
      if !word.isEmpty then
        unless under word do out := out ++ blanks ++ word
        blanks := ""; word := ""
      blanks := blanks.push c
    else
      word := word.push c
    esc := c == '\\' && !esc
  if !word.isEmpty then
    unless under word do out := out ++ blanks ++ word
    blanks := ""
  return out ++ blanks

/-- The name `p` as GCC writes it in a dependency rule (its `munge`): a
space or tab after N backslashes as 2N+1 backslashes and the blank, `#`
as `\#`, `$` as `$$` (Codex rounds 7 and 8 on PR #213). -/
def makeEscape (p : String) : String := Id.run do
  let mut out := ""
  let mut bs := 0
  for c in p.toList do
    if c == '\\' then bs := bs + 1
    else
      if c == ' ' || c == '\t' then out := (out.pushn '\\' (2 * bs + 1)).push c
      else out := (out.pushn '\\' bs) ++ (if c == '#' then "\\#" else if c == '$' then "$$" else c.toString)
      bs := 0
  return out.pushn '\\' bs

/-- A rule line `l` without its continuation backslash and the blanks
before it, but a blank a backslash escapes (`file.c\ ` keeps its space;
Codex round 8 on PR #213). -/
def dropContinuation (l : String) : String := Id.run do
  let cs := (l.dropEnd 1).toString.toList.reverse
  let mut rest := cs
  while rest.head? == some ' ' || rest.head? == some '\t' do
    let r := rest.tail
    -- the blank is escaped when an odd number of backslashes precede it
    let n := (r.takeWhile (· == '\\')).length
    if n % 2 == 1 then break
    rest := r
  return String.ofList rest.reverse

/-- The index of the colon of `: ` in a rule line `l` that no backslash
escapes (an odd run of them before it: `x\\\\: y` is the target `x\\`;
Codex round 11 on PR #213), if there is one. -/
def ruleColon? (l : String) : Option Nat := Id.run do
  let cs := l.toList.toArray
  -- Not inside a Make expression, `$(...)` or `${...}` (delimiters
  -- matched), nor a one-character reference (`$:`); `$$` is a `$` (Codex
  -- round 12 on PR #213: `-MT '$(if yes,app.o,: fallback)'`).
  let mut stack : List Char := []
  let mut k := 0
  while k < cs.size do
    let c := cs[k]!
    if c == '$' && k + 1 < cs.size then
      let n := cs[k + 1]!
      if n == '(' || n == '{' then stack := (if n == '(' then ')' else '}') :: stack
      k := k + 2
      continue
    -- Only the delimiter of the innermost expression nests (`{` is text
    -- in `$(...)`; Codex round 13 on PR #213).
    if let some top := stack.head? then
      if (top == ')' && c == '(') || (top == '}' && c == '{') then stack := top :: stack
      else if c == top then stack := stack.tail
    else if c == ':' && k + 1 < cs.size && cs[k + 1]! == ' ' &&
        ((cs.extract 0 k).toList.reverse.takeWhile (· == '\\')).length % 2 == 0 then
      return some k
    k := k + 1
  return none

/-- The last `: ` of the first rule of the dependency rules `s` that no
backslash escapes, as the index of its line and its place in the line:
GCC's own, after the targets, which may hold one (a static pattern
`-MT 'a.o: %.o'`, a Make expression; Codex rounds 16, 19 and 20 on PR
#213). GCC escapes a blank in a file name but not a colon, so a
prerequisite named with a colon at its end (`last:`) gives one too; the
rule ends at the first line that does not continue. -/
def lastRuleColon? (s : String) : Option (Nat × Nat) := Id.run do
  let ls := s.splitOn "\n"
  let n := (ls.findIdx? (!·.endsWith "\\")).getD (ls.length - 1)
  let mut last : Option (Nat × Nat) := none
  for (l, i) in (ls.take (n + 1)).zipIdx do
    let cs := l.toList.toArray
    let mut bs := 0
    for k in [0:cs.size] do
      if cs[k]! == ':' && k + 1 < cs.size && cs[k + 1]! == ' ' && bs % 2 == 0 then last := some (i, k)
      bs := if cs[k]! == '\\' then bs + 1 else 0
  return last

/-- The dependency rules `s` without the files under the directory `dir`
(lean-c-frontend's own headers, `Options.ownHeaders`): as prerequisites,
and as the targets of `-MP`'s rules. The first rule's targets are kept
as written, over as many lines as they take (Codex rounds 7 and 8 on PR
#213: `-MT` targets under the directory). A continuation line left empty
is dropped, and the line before it ends the rule when it was its last. -/
def dropPrereqsUnder (dir : String) (s : String) : String := Id.run do
  -- GCC drops a leading `./` (Codex round 9 on PR #213: XDG_CACHE_HOME=./cache).
  let rec bare (d : String) (fuel : Nat) : String :=
    match fuel with
    | 0 => d
    | f + 1 => if d.startsWith "./" then bare ((d.drop 2).toString) f else d
  let pre := makeEscape (dir ++ "/")
  let pre' := makeEscape (bare dir dir.length ++ "/")
  -- And GCC spells a run of slashes as one (`XDG_CACHE_HOME=/a//b`; Codex
  -- round 18 on PR #213); `..` is left as it is.
  let collapse (d : String) : String :=
    String.ofList (d.toList.foldl (fun acc c => if c == '/' && acc.head? == some '/' then acc else c :: acc) []).reverse
  let pre'' := makeEscape (collapse (bare dir dir.length) ++ "/")
  let mut out : Array String := #[]
  let mut inTargets := true
  let colon := lastRuleColon? s
  for (l, li) in (s.splitOn "\n").zipIdx do
    let cont := l.endsWith "\\"
    let body := if cont then (l.dropEnd 1).toString else l
    let mut keep := ""
    let mut body := body
    if inTargets then
      -- The rule's colon, not one a backslash escapes (`a\:`; Codex round
      -- 9 on PR #213): the first rule's last (`lastRuleColon?`).
      let here : Option Nat := match colon with
        | some (i, k) => if li == i then some k else none
        | none => ruleColon? body
      match here with
      | some k =>
        keep := String.ofList (body.toList.take (k + 2))
        body := String.ofList (body.toList.drop (k + 2))
        inTargets := false
      | none =>
        let t := body.trimAsciiEnd.toString
        if colon.isNone && t.endsWith ":" && !t.endsWith "\\:" then inTargets := false
        keep := body
        body := ""
    let nb := keep ++ dropWordsStarting pre'' (dropWordsStarting pre' (dropWordsStarting pre body))
    let whole := keep ++ body
    if nb.trimAscii.isEmpty && !whole.trimAscii.isEmpty then
      if !cont then
        if let some last := out.back? then
          if last.endsWith "\\" then
            out := out.pop.push (dropContinuation last)
      continue
    out := out.push (if cont then nb ++ "\\" else nb)
  return "\n".intercalate out.toList

/-- One step of a build. -/
inductive Step where
  /-- Compile a compilable input to assembly text, written to `out`
  (`-` is standard output). `source` is the user's input the step comes
  from: `i` itself, or the C source that an earlier step preprocessed to
  `i` (for a dependency file, `-save-temps` or `-H`). The backend is given
  `source`: C goes through `lean-c-frontend`, which preprocesses it itself
  (`Driver/Frontend.lean`), so the host's `.i` is then only a by-product. -/
  | compile (i : Input) (out : String) (source : Input)
  /-- Run a host program (`stage` names it in the time report). With
  `sidePass`, the program runs with `sidePassEnv`: the preprocessing
  pass of compiled C, whose dependency file, if any, is the driver's own. -/
  | host (stage : String) (cmd : String) (args : Array String) (sidePass : Bool := false)
  /-- Copy a private file to its final place (`-` is standard output):
  a dependency file, published once the compilation has succeeded. Not
  done if `dst` is the same file as `keep` (GCC's object replaces a
  dependency file of the same name). -/
  | copy (src dst : String) (keep : Option String := none) (dropUnder : Option String := none)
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

/-- Dependency options for an input whose dependency file the driver
names itself (a compiled C input, or an assembly input assembled to a
temporary object), chosen as GCC chooses them (`depFileDefault`,
`depTargetDefault`). A user's `-MF`, `-MT` or `-MQ`, given directly or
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

/-- The refusal of a dependency-output option `w` forwarded to the
preprocessor (`forwardedDepOutput`) with C input (`compileSteps`, and
before the code-model probes). -/
def forwardedDepMsg (w : String) : String :=
  rejectMsg w "a dependency-output option given through -Wp, or -Xpreprocessor cannot be kept private until the compilation of C succeeds; give it directly (-MD, -MMD, -MF FILE)"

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
      throw (forwardedDepMsg w)
  -- With `-C` or `-CC`, a comment is a token, which can change which
  -- headers the pass reads (a comment before a directive's `#`), so the
  -- pass would not preprocess as the frontend does (Codex round 6 on PR
  -- #213).
  if i.lang == .c then
    if let some a := o.cppOutArgs.find? (["-C", "-CC"].contains ·) then
      throw s!"lean-cc: '{a}' is not supported when compiling C (comments kept as tokens would make its preprocessing pass read otherwise than lean-c-frontend's)"
  if i.lang == .c && (hasDepFile o || o.saveTemps.isSome || o.cppOutArgs.contains "-H") then
    let pp := if o.saveTemps.isSome then auxBase o i ++ ".i" else scratch ++ ".i"
    if hasDepFile o then
      let depTmp := scratch ++ ".d"
      let (cmd, args) := cpp { o with depArgs := depArgsWithoutMF o } i
        (cppOutForCompile o ++ #["-MF", depTmp] ++ depTargetDefault o i ++ #["-o", pp])
      s := s.push (.host "preprocess" cmd args true)
      if obj.map normPath != some (normPath (depFile o i)) then
        publish := #[.copy depTmp (depFile o i) obj o.ownHeaders]
    else
      -- A private dependency file, for the check of the files the pass
      -- read (`nonRegularRead?`).
      let (cmd, args) := cpp o i (cppOutForCompile o ++ #["-MD", "-MF", scratch ++ ".d", "-o", pp])
      s := s.push (.host "preprocess" cmd args true)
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
directory. `linkOut`, if given, is where the link step writes instead of
the output (`build`'s staging path, published only after the post-link
step passes); nothing else derived from the output changes. -/
def planBuild (o : Options) (cpp : CppCommand) (tmp : String) (linkOut : Option String := none) :
    Except String Plan := do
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
    p := p.push (.host "link" "gcc" (linkArgs ++ (match linkOut <|> o.output with | some f => #["-o", f] | none => #[])))
  return p

/-- Quote one word as `-###` does. -/
def quoteWord (s : String) : String :=
  "\"" ++ s.foldl (fun acc c => if c == '"' || c == '\\' then acc.push '\\' |>.push c else acc.push c) "" ++ "\""

/-- A step as `-###` and `-v` print it. The in-process compilation is shown
as the pseudo-command `lean-cc -cc1`; it is not a separate program. -/
def showStep : Step → String
  | .compile i out _ => " " ++ " ".intercalate (["lean-cc", "-cc1", i.path, "-o", out].map quoteWord)
  | .host _ cmd args _ => " " ++ " ".intercalate ((cmd :: args.toList).map quoteWord)
  | .copy src dst _ _ => " " ++ " ".intercalate (["lean-cc", "-copy", src, dst].map quoteWord)

/-- The files a step names as its outputs (not counting standard output
and `/dev/null`): the compilation's output, a copy's destination, and the
effective `-o` and `-MF` operands of a host command. For a host `gcc`
command, `checkWritesNotInputs` uses the outputs gcc itself plans
(`gccWrites`) instead. -/
def Step.writes : Step → List String
  | .compile _ out _ => [out].filter (· != "-")
  | .copy _ dst _ _ => [dst].filter (· != "-")
  | .host _ _ args _ => (driverWrites args.toList).filter fun f => f != "-" && f != "/dev/null"

/-- The programs gcc runs when run with `args`, as it selects them (`-B`
prefixes and directories, `--sysroot`, `-fuse-ld=`): the names `gcc ARGS
-print-prog-name=P` gives, which are the names `gcc -###` prints, with the
tool each is (`collect2` runs `ld`; the last entry is the linker itself). -/
def hostPrograms (args : Array String) : IO (List (String × Tool)) := do
  let mut r : List (String × Tool) := []
  for (p, t) in [("cc1", Tool.cpp), ("as", .as), ("collect2", .ld), ("ld", .ld)] do
    let out ← IO.Process.output { cmd := "gcc", args := args ++ #[s!"-print-prog-name={p}"] }
    if out.exitCode != 0 then die s!"lean-cc: the host gcc cannot name its program '{p}'"
    r := r ++ [(out.stdout.trimAscii.toString, t)]
  return r

/-- Is the program `ld` GNU ld itself (BFD), whose map rules `ldMapFile`
models? Gold, lld and mold name their maps otherwise (gold takes a `%`
literally). A program that cannot be run is not. -/
def isGnuBfd (ld : String) : IO Bool := do
  try
    let out ← IO.Process.output { cmd := ld, args := #["--version"] }
    return out.exitCode == 0 && out.stdout.startsWith "GNU ld"
  catch _ => return false

/-- What gcc would do when run with `args`, as it plans it itself (`gcc
-###`): the files it would write, and whether it runs the preprocessor.
The files include its implicit outputs: `-save-temps` files, default
dependency files, and outputs forwarded with
`-Wp,`/`-Xpreprocessor`/`-Wa,`/`-Wl,`. Each command is read as the tool
gcc selected for it reads it (`hostPrograms`), with the tool's own rules:
the last of the options setting one destination wins; `-` is standard
output for the preprocessor's outputs and a link map, and a file named
`-` for the assembler's and the linker's others; a link map named by a
directory goes inside it. A command of a program gcc did not select as
one of its tools is refused, as its writes cannot be known; so is a map
name with `%` for a linker other than GNU ld, and an argument containing
a newline, which `-###` prints across lines. `none` if gcc rejects `args`
(it would then run nothing). -/
def gccWrites (args : Array String) : IO (Option (List String × Bool × Option (List String))) := do
  if let some a := args.find? (·.contains '\n') then
    die s!"lean-cc: the argument '{a}' contains a newline, so the files this build writes cannot be read from gcc's plan (gcc -###); it is not supported"
  let out ← IO.Process.output { cmd := "gcc", args := #["-###"] ++ args }
  if out.exitCode != 0 then return none
  let progs ← hostPrograms args
  let ldProg := (progs.getLast?.map (·.1)).getD "ld"
  let mut ws : List String := []
  let mut runsCpp := false
  let mut ldWords : Option (List String) := none
  for l in out.stderr.splitOn "\n" do
    unless l.startsWith " " do continue
    match (splitResponse l).toList with
    | [] => pure ()
    | prog :: rest =>
      let some t := progs.lookup prog
        | die s!"lean-cc: cannot tell which files the host program '{prog}' would write (gcc selects {", ".intercalate (progs.map (·.1))})"
      if t == .cpp then runsCpp := true
      if t == .ld then ldWords := some rest
      for d in toolWrites t rest do
        let isDir ← match d with
          | .ldMap m _ =>
            if m.contains '%' && !(← isGnuBfd ldProg) then
              die s!"lean-cc: the link map '{m}' is not supported with the linker '{ldProg}': only GNU ld's (BFD's) reading of '%' in a map name is known"
            System.FilePath.isDir m
          | .file _ => pure false
        if let some f := d.resolve fun _ => isDir then ws := ws ++ [f]
  return some (ws, runsCpp, ldWords)

/-- The environment of the code-model probe (`hostPieLevel`): the dependency-output
variables (`CUnit.replayClearedEnv`) unset, with which the host
preprocessor would write a dependency file (#187's third review). -/
def probeEnv : Array (String × Option String) := CUnit.replayClearedEnv.toArray.map (·, none)

/-- The macros the PIE level predefines, in this order: `__pie__`,
`__PIE__`, `__pic__`, `__PIC__` (`Frontend.pieMacros`). -/
def pieMacroList : List String := ["__pie__", "__PIE__", "__pic__", "__PIC__"]

/-- The prerequisites of a probe's first rule (`firstRule`): its input,
`/dev/null`, is the first, so they are the text after the first colon
that is not escaped and that white space and line continuations alone
separate from the word `/dev/null`; no target of the user's (`foo\:`, `$(ROOT:a=b)`) is read
as one (#187's twenty-third and twenty-fourth reviews). None if there is
no such colon. -/
def probePrereqs (r : String) : Option String :=
  let rec blank : List Char → List Char
    | ' ' :: cs | '\t' :: cs | '\n' :: cs => blank cs
    | '\\' :: '\n' :: cs => blank cs
    | cs => cs
  let isDevNull (cs : List Char) : Bool :=
    cs.take 9 == "/dev/null".toList && (match cs.drop 9 with
      | [] | ' ' :: _ | '\t' :: _ | '\n' :: _ | '\\' :: '\n' :: _ => true
      | _ => false)
  -- `open`: the closers of the `$(`/`${` references open, innermost
  -- first (a Make expression, whose colons are its own; a `(` or `{`
  -- within one nests as Make counts it; #187's twenty-sixth and
  -- twenty-seventh reviews).
  let rec go : List Char → List Char → Option (List Char)
    -- `\$(`: the backslash is Make's, the reference still opens (#187's
    -- twenty-ninth review).
    | o, '\\' :: '$' :: '(' :: cs => go (')' :: o) cs
    | o, '\\' :: '$' :: '{' :: cs => go ('}' :: o) cs
    | o, '\\' :: '$' :: _ :: cs => go o cs
    | o, '\\' :: _ :: cs => go o cs
    | o, '$' :: '(' :: cs => go (')' :: o) cs
    | o, '$' :: '{' :: cs => go ('}' :: o) cs
    -- `$$`, and a one-character reference (`$:`, `$@`; #187's
    -- twenty-eighth review).
    | o, '$' :: _ :: cs => go o cs
    | c :: o, d :: cs =>
      if d == c then go o cs
      else if (c == ')' && d == '(') || (c == '}' && d == '{') then go (c :: c :: o) cs
      else go (c :: o) cs
    | [], ':' :: cs => if isDevNull (blank cs) then some cs else go [] cs
    | [], _ :: cs => go [] cs
    | _, [] => none
  (go [] r.toList).map String.ofList

/-- The definition of macro `m` in gcc's `-dM` dump `ls` (its lines):
the text after the name (its parameters and replacement list, or a space
and its replacement list), with the lines after it up to the next
`#define` (a comment kept by `-CC` may span lines; #187's twenty-second
review), as gcc prints it; none if the dump has no such line. -/
def dumpVal (ls : List String) (m : String) : Option String :=
  match ls with
  | [] => none
  | l :: rest =>
    match l.dropPrefix? s!"#define {m}" with
    | some r =>
      let r := r.toString
      if r.isEmpty || r.startsWith " " || r.startsWith "(" then
        let cont := ((rest.takeWhile (!·.startsWith "#define ")).reverse.dropWhile (· == "")).reverse
        some (String.join (r :: cont.map ("\n" ++ ·)))
      else dumpVal rest m
    | none => dumpVal rest m

/-- **The definitions of the PIE macros in the host gcc's preprocessor**
(`pieMacroList`, each the text after its name in gcc's dump, `dumpVal`;
or none), given `args` (the bare baseline, or the options
probe's `pieLevelArgs`; `pieLevelOf`), read from `gcc -E -dM`. The
link's kind is not read: it is gcc's own link default, which a `specs`
file may set apart from this one (`hostLinkArgs`; #187's third and sixth
reviews). Without `predef`, with `-nostdinc`, so that no header is
included (GCC otherwise includes `stdc-predef.h`, which `CPATH` or
`C_INCLUDE_PATH` may supply): only gcc's own predefined macros are read
(#187's fourth review). `-nostdinc` and `-dM` are given to the
preprocessor itself (`-Xpreprocessor`), not to the gcc driver, whose
`specs` may select by them, so that the driver's conditions are the
build's (#187's tenth and eighteenth reviews). If gcc fails, its
diagnostic, whole. -/
def pieDump? (args : Array String) (predef : Bool) : IO (Except String (List (Option String))) := do
  let args := args ++ (if predef then #[] else #["-Xpreprocessor", "-nostdinc"]) ++
    #["-E", "-Xpreprocessor", "-dM", "-x", "c", "/dev/null"]
  let out ← IO.Process.output { cmd := "gcc", args, env := probeEnv }
  -- Its whole diagnostic, the error and its location (#187's
  -- twenty-eighth review).
  if out.exitCode != 0 then return .error out.stderr.trimAscii.toString
  -- The text after the name, as gcc prints it: a function-like
  -- definition (`#define __PIE__(x) 1`, from a header) with its
  -- parameters, an object-like one after a space (#187's sixteenth to
  -- twentieth reviews), compared as printed: the reference run gets the
  -- same `-C`/`-CC` (`pieRefArgs`), so that gcc keeps the same comments
  -- in both (#187's twenty-first and twenty-ninth reviews).
  let val := dumpVal (out.stdout.splitOn "\n")
  return .ok (pieMacroList.map val)

/-- The first rule of a dependency file: its lines up to the first that
does not end in a backslash. `-MP` adds a phony rule for each header
after it, whose targets are no prerequisites (#187's twenty-second
review). -/
def firstRule (s : String) : String :=
  let rec go : List String → List String
    | [] => []
    | l :: ls => if l.endsWith "\\" then l :: go ls else [l]
  "\n".intercalate (go (s.splitOn "\n"))

/-- The PIE level of the four macros' definitions: the level in each, or
none of them (#187's fifteenth review). -/
def pieLevelIn : List (Option String) → Option Nat
  | [some " 1", some " 1", some " 1", some " 1"] => some 1
  | [some " 2", some " 2", some " 2", some " 2"] => some 2
  | [none, none, none, none] => some 0
  | _ => none

/-- **The PIE level the host gcc's preprocessor predefines by default**:
its `__PIE__` given neither `-fpie`, `-fPIE` nor `-fno-pie`, or 0, from
`pieDump?` of `args` without any header. A default of `-fpic` or
`-fPIC` without PIE (`__PIC__` without `__PIE__`), which no supported
host has, is refused, and a failure of gcc's is this driver's. -/
def hostPieLevel (args : Array String := #[]) : IO Nat := do
  match ← pieDump? args false with
  | .error e => die s!"lean-cc: cannot read the host gcc's compile default (gcc -E -dM failed: {e})"
  | .ok vs =>
    let some n := pieLevelIn vs
      | die "lean-cc: the host gcc's compile default is not -fpie, -fPIE or -fno-pie (its __PIE__ and __PIC__), which lean-cc does not support"
    return n

/-- The plans `gccWrites` found in this invocation, by the arguments of
the step: each `gcc -###` plan is asked for once (PR 61's fifth review:
the alias checks ask for the same steps' plans several times, and each
plan runs gcc several times). -/
abbrev GccPlans := IO.Ref (Std.HashMap (Array String) (Option (List String × Bool × Option (List String))))

/-- `gccWrites`, from `cache` when it has the plan. -/
def gccWritesIn (cache : Option GccPlans) (args : Array String) : IO (Option (List String × Bool × Option (List String))) := do
  let some c := cache | gccWrites args
  if let some r := (← c.get).get? args then return r
  let r ← gccWrites args
  c.modify (·.insert args r)
  return r

/-- The device and inode of each path (following symbolic links), so that
two names of one file (hard links) are recognised. -/
def fileIds (paths : Array String) : IO (Array String) := do
  if paths.isEmpty then return #[]
  let out ← IO.Process.output { cmd := "stat", args := #["-L", "-c", "%d:%i", "--"] ++ paths }
  let ids := (out.stdout.splitOn "\n").filter (· != "") |>.toArray
  if out.exitCode != 0 || ids.size != paths.size then
    die s!"lean-cc: cannot identify the files {paths.toList}"
  return ids

def runOrDie (cmd : String) (args : Array String) (env : Array (String × Option String) := #[]) : IO Unit := do
  let child ← IO.Process.spawn { cmd, args, env, stdin := .inherit, stdout := .inherit, stderr := .inherit }
  let rc ← child.wait
  if rc != 0 then die s!"lean-cc: '{cmd}' failed with exit status {rc}"

/-- Write assembly to a file, or to standard output for `-o -`. -/
def writeOut (path : String) (s : String) : IO Unit :=
  if path == "-" then IO.print s else IO.FS.writeFile path s

/-- The state of `makeWords`: the word read so far (`cur`, `ne` when it
has begun), the backslashes read and not yet placed (`k`), whether a `$`
was read and not yet placed (`dollar`), and the words read. -/
structure MakeWordsState where
  cur : String := ""
  ne : Bool := false
  k : Nat := 0
  dollar : Bool := false
  acc : List String := []

/-- One character of `makeWords`. -/
def makeWordsStep (st : MakeWordsState) (c : Char) : MakeWordsState :=
  let bs (n : Nat) : String := String.ofList (List.replicate n '\\')
  let flush (st : MakeWordsState) : MakeWordsState :=
    { st with cur := "", ne := false, acc := if st.ne then st.cur :: st.acc else st.acc }
  -- A `$` waiting for its pair: `$$` is `$`, a lone `$` itself.
  if st.dollar && c == '$' then { st with cur := st.cur.push '$', dollar := false }
  else
  let st := if st.dollar then { st with cur := st.cur.push '$', dollar := false } else st
  let k := st.k
  let st := { st with k := 0 }
  if c == '\\' then { st with k := k + 1 }
  else if c == ' ' || c == '\t' then
    -- 2N+1 backslashes and a blank: N backslashes and the blank, in the
    -- word; 2N: N backslashes ending it (GCC's `munge`, GNU make).
    if k == 0 then flush st
    else if k % 2 == 1 then { st with cur := st.cur ++ bs (k / 2) |>.push c, ne := true }
    else flush { st with cur := st.cur ++ bs (k / 2), ne := true }
  else if c == '#' then { st with cur := st.cur ++ bs (k - 1) |>.push '#', ne := true }
  else if c == '\n' then flush { st with cur := st.cur ++ bs (k - 1), ne := st.ne || k > 1 }
  else if c == '\r' then flush { st with cur := st.cur ++ bs k, ne := st.ne || k > 0 }
  else if c == '$' then { st with cur := st.cur ++ bs k, dollar := true, ne := true }
  else { st with cur := (st.cur ++ bs k).push c, ne := true }

/-- The words of a make rule as GCC's preprocessor and GNU as write
dependency files (GCC's `munge`), read back exactly (PR 61's fourth
review): whitespace separates words; a space or tab after 2N+1
backslashes is N backslashes and the blank, in the word, and after 2N,
N backslashes ending it; a backslash-newline is whitespace; `\#` is `#`
(the backslashes before it but one kept); `$$` is `$`; any other
backslash is itself. (A name these rules cannot spell back is read as
some other name, which then does not exist: the build is refused then,
`inputReads`, `Driver.recordedReads`.) -/
def makeWords (s : String) : List String :=
  let st := s.toList.foldl makeWordsStep {}
  let st := if st.dollar then { st with cur := st.cur.push '$', ne := true } else st
  let cur := st.cur ++ String.ofList (List.replicate st.k '\\')
  let ne := st.ne || st.k > 0
  (if ne then cur :: st.acc else st.acc).reverse

/-- The prerequisites of the (one) rule of a dependency file. -/
def makePrereqs (s : String) : List String :=
  match (makeWords s).dropWhile (!·.endsWith ":") with
  | _ :: rest => rest
  | [] => []

/-- The prerequisites of the first rule of a dependency file whose targets
are the user's: after the rule's last `: ` that no backslash escapes, or
with `first`, its first outside a Make expression (`ruleColon?`). A target can hold one (`-MT '$(if a,b,: c)'`, a
static pattern rule `src.o: %.o`; Codex rounds 16 and 19 on PR #213), and
so can a prerequisite named with a colon at its end (`last:`: GCC does
not escape a colon; Codex round 20): the words after the first are all
the prerequisites, perhaps with some of the targets' words. The rule ends
at the first line that does not continue. -/
def depPrereqs (s : String) (first : Bool := false) : List String := Id.run do
  let ls := s.splitOn "\n"
  let n := (ls.findIdx? (!·.endsWith "\\")).getD (ls.length - 1)
  let rule := "\n".intercalate (ls.take (n + 1))
  -- The first is the rule's colon outside a Make expression of the
  -- targets (`ruleColon?`: `-MT '$(if a,b,: /dev/null)'`).
  if first then
    match ruleColon? rule with
    | some p => return makeWords (String.ofList (rule.toList.drop (p + 2)))
    | none => return []
  let cs := rule.toList.toArray
  let mut last : Option Nat := none
  let mut k := 0
  let mut bs := 0
  while k + 1 < cs.size do
    if cs[k]! == ':' && cs[k + 1]! == ' ' && bs % 2 == 0 then last := some k
    bs := if cs[k]! == '\\' then bs + 1 else 0
    k := k + 1
  match last with
  | some p => return makeWords (String.ofList (cs.toList.drop (p + 2)))
  | none => return []

/-- A file the preprocessing pass of compiled C read, listed in the
dependency file `d` it wrote (`-MF`), that is no regular file (a FIFO), if
any: the frontend opens the files of its unit again after the pass, and
would block on one the pass consumed (Codex rounds 15 and 16 on PR #213).
The dependency file lists the files the pass opened, by their names, and
no `#line` name. -/
def nonRegularRead? (d : String) (mg : Bool) : IO (Option String) := do
  let some t ← (try some <$> IO.FS.readFile d catch _ => pure none) | return none
  -- Every word that may be a prerequisite: those after the first `: `
  -- (a header `last:` hides the ones before it from the last; Codex
  -- round 20 on PR #213).
  for f in depPrereqs t (first := true) do
    if let some m ← (try some <$> (System.FilePath.mk f).metadata catch _ => pure none) then
      unless m.type == .file do return some f
  -- A name that cannot be found again (one the rule cannot spell, a
  -- carriage return in it; Codex round 18 on PR #213) is refused too,
  -- but a missing header that `-MG` lists: of the words after the last
  -- `: `, which are prerequisites (a static pattern's `%.o:` is not).
  for f in depPrereqs t do
    unless ← System.FilePath.pathExists f do
      unless mg do return some f
  return none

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
    | .copy src dst keep drop =>
      let same ← match keep with
        | some k =>
          if dst != "-" && (← System.FilePath.pathExists k) && (← System.FilePath.pathExists dst) then
            pure ((← fileIds #[k, dst]).toList.eraseDups.length == 1)
          else pure false
        | none => pure false
      unless same do
        let b ← IO.FS.readBinFile src
        let b := match drop with
          | some d => (dropPrereqsUnder d (String.fromUTF8! b)).toUTF8
          | none => b
        -- And under the directory's resolved name, which GCC may write
        -- (`/./`, `/../` or a symbolic link in XDG_CACHE_HOME; Codex round
        -- 20 on PR #213).
        let b ← match drop with
          | some d =>
            match ← (try some <$> IO.FS.realPath d catch _ => pure none) with
            | some r => if r.toString != d then pure (dropPrereqsUnder r.toString (String.fromUTF8! b)).toUTF8 else pure b
            | none => pure b
          | none => pure b
        if dst == "-" then (← IO.getStdout).write b else IO.FS.writeBinFile dst b
    | .host stage cmd args side =>
      let args := if o.verbose && cmd == "gcc" then #["-v"] ++ args else args
      -- The link's messages and map in the C locale, which the driver
      -- reads (`UnitRecord.mapOwners`; PR 61's fourth review).
      let env := if side then sidePassEnv
        else if stage == "link" then #[("LC_ALL", some "C")] else #[]
      timed ref s!"host:{stage}" (runOrDie cmd args env)
      -- After the preprocessing pass of compiled C, its dependency file
      -- (the last `-MF`; `planCompileC` always gives one).
      if side then
        if let some k := (List.range args.size).reverse.find? (fun k => args[k]! == "-MF" && k + 1 < args.size) then
          let mg := (depArgsParsed o ++ cppFwdArgs o).any (·.name? == some "-MG")
          if let some f ← nonRegularRead? args[k + 1]! mg then
            die s!"lean-cc: {f}, a file the unit reads, is not a regular file or cannot be found again by its name in the dependency rule, which the frontend cannot read again after the preprocessing pass; not supported"

/-- Refuse an output path that is also an input (GCC refuses this too);
otherwise a link could overwrite its own source. -/
def checkOutputNotInput (o : Options) : IO Unit := do
  let some out := o.output | return
  if out == "-" || !(← System.FilePath.pathExists out) then return
  let outReal ← IO.FS.realPath out
  for i in o.inputs do
    if i.path != "-" && (← System.FilePath.pathExists i.path) then
      if (← IO.FS.realPath i.path) == outReal then
        die s!"lean-cc: input file '{i.path}' is the same as output file"

/-! ## The files a build reads -/

/-- The dependency options (`-M`, `-MF`, …), which the reads pre-pass
replaces by its own. -/
def depOptionNames : List String := ["-M", "-MM", "-MD", "-MMD", "-MF", "-MT", "-MQ", "-MP", "-MG"]

/-- The arguments with which the host preprocessor reads an input in
this build, without any of the user's dependency outputs: the target
baseline, the macro- and diagnostic-affecting flags, the preprocessor
arguments (the words forwarded with `-Wp,`/`-Xpreprocessor` but their
dependency options) and the dialect. `prof` (the profile's macros, for
C) goes after the baseline, where `hostCpp` puts it, so that the user's
`-D` and `-U` apply over it in both (#187's eleventh review). -/
def cppReadArgs (o : Options) (prof : Array String := #[]) : Array String :=
  hostBaseline o ++ prof ++ o.cppFlags ++ direct o.cppArgs.toList ++
    ((cppFwdArgs o).filter (fun a => !depOptionNames.contains (a.name?.getD ""))).toArray.flatMap
      (fun a => a.words.toArray.flatMap (#["-Xpreprocessor", ·])) ++
    (match o.std with | some s => #[s!"-std={s}"] | none => #[])
where
  direct : List String → Array String
  | [] => #[]
  | a :: v :: rest =>
    if a == "-Xpreprocessor" then direct rest
    else if cppJoinable.contains a || cppSeparate.contains a then #[a, v] ++ direct rest
    else if a.startsWith "-Wp," then direct (v :: rest)
    else #[a] ++ direct (v :: rest)
  | [a] => if a.startsWith "-Wp," then #[] else #[a]

/-- The words forwarded to the assembler that only affect what it reads
and assembles: all but those that write (`--MD`, listings). -/
def asReadWords (o : Options) : Array String :=
  (((parseAsmForwarded (asmWordsSrc o.asmArgs)).toOption.getD []).filter fun
    | .opt s _ _ => !s.writes && s.name != "-a"
    | .operand _ => true).toArray.flatMap fun a => a.words.toArray.flatMap (#["-Xassembler", ·])

/-- Does the build run the linker? Linking mode, not `-fsyntax-only` nor
dependency output only. -/
def runsLinker (o : Options) : Bool := o.mode == .link && !o.syntaxOnly && !o.depsOnly

/-- Files named by the words forwarded to the assembler and the linker
(their inputs, and the operands of their options that read a file,
`Spec.reads`, such as a linker script or a version script, but not a
symbol: issue #19, `-Wl,-e,main -o main`), and by `-T`, `-include` and
`-imacros`: all are files a host tool may read, as named. A link that
would make ld read a file it finds by searching, or one a script
`INCLUDE`s, is refused (`refuseLinkSearch`). Names that do not exist are
dropped. -/
def forwardedReads (o : Options) : List String :=
  let fromArgs (as : List Arg) : List String := as.filterMap fun
    | .opt s (some v) _ => if s.reads && !s.writes then some v else none
    | .opt _ none _ => none
    | .operand w => some w
  let asm := fromArgs ((parseAsmForwarded (asmWordsSrc o.asmArgs)).toOption.getD [])
  let ld := fromArgs ((parseLdForwarded (linkerWords o.items)).toOption.getD [])
  let after (flag : String) (l : List String) : List String :=
    (l.zip (l.drop 1)).filterMap fun (a, v) => if a == flag then some v else none
  let items := o.items.toList.filterMap fun | .arg a => some a | .input _ => none
  asm ++ ld ++ after "-T" items ++ after "-include" o.cppArgs.toList ++ after "-imacros" o.cppArgs.toList

/-- GNU ld's options whose operand is a linker script. -/
def ldScriptNames : List String := ["-T", "-script", "--script", "-dT", "--dT", "-default-script", "--default-script"]

/-- GNU ld's options whose operand is an MRI script. -/
def ldMriNames : List String := ["-c", "--mri-script"]

/-- GNU ld's options whose operand, named by a relative path, ld looks for
in its search directories (the `-L` ones, gcc's, those a script's
`SEARCH_DIR` adds) when it is not in the current directory: the scripts,
and the version, dynamic-list, symbol-list and section-ordering files.
The others of `ldReadOperands` are opened as named, but a bare
`--error-handling-script` operand, which ld may find through `PATH`, so
the alias check protects the name as written only. -/
def ldSearchNames : List String :=
  ldScriptNames ++ ldMriNames ++ ["-version-script", "--version-script", "-dynamic-list", "--dynamic-list",
    "--export-dynamic-symbol-list", "-section-ordering-file", "--section-ordering-file"]

/-- The operands of the link's ld options of `names`, and, with `driverT`,
of the driver's `-T`; none unless the build links (`runsLinker`). -/
def ldOperandsOf (o : Options) (names : List String) (driverT : Bool) : List String :=
  if !runsLinker o then [] else
  let ldArgs := (parseLdForwarded (linkerWords o.items)).toOption.getD []
  (if driverT then (driverLinkArgs o.items).filterMap fun (a, v) => if a == "-T" then v else none else []) ++
    ldArgs.filterMap fun
      | .opt s (some v) _ => if names.contains s.name then some v else none
      | _ => none

/-- Is the file at `f` neither an ELF file, an archive (ordinary or thin)
nor an x86-64 COFF object (`0x8664`, no optional header: two zero bytes
at 16) or a PE file (`MZ`, and `PE\0\0` where its offset at `0x3c`
says), which GNU ld reads as objects without `-b` (Codex rounds 11 and
12 on PR #155: a text script may begin `MZ = 1;`), so that ld may read
it as a linker script? True when it is not a regular file, which is not
opened (a FIFO's bytes would be consumed); false when it cannot be
read. Another binary format ld recognises is scanned as a script,
conservatively. -/
def notElfOrArchive (f : String) : IO Bool := do
  try
    if (← System.FilePath.metadata f).type != .file then return true
    let h ← IO.FS.Handle.mk f .read
    let b ← h.read 4096
    let head := b.extract 0 8
    let coff := b.size ≥ 20 && b[0]! == 0x64 && b[1]! == 0x86 && b[16]! == 0 && b[17]! == 0
    -- An x86-64 BigObj COFF object: signatures 0 and 0xffff, version 2 or
    -- later, machine 0x8664 (Codex round 14 on PR #155).
    let bigobj := b.size ≥ 32 && b[0]! == 0 && b[1]! == 0 && b[2]! == 0xff && b[3]! == 0xff &&
      (b[4]!.toNat + 256 * b[5]!.toNat ≥ 2) && b[6]! == 0x64 && b[7]! == 0x86
    -- A PE file: `MZ`, and `PE\0\0` at the offset stored at 0x3c, which
    -- may lie past the block read (Codex round 14 on PR #155).
    let pe ← if b.size ≥ 0x40 && b[0]! == 0x4d && b[1]! == 0x5a then do
        let off := b[0x3c]!.toNat + 256 * b[0x3d]!.toNat + 65536 * b[0x3e]!.toNat + 16777216 * b[0x3f]!.toNat
        -- Read on to the offset a block at a time, keeping none of it
        -- (Codex round 15 on PR #155: not the whole file).
        let sig ← if off + 4 ≤ b.size then pure (b.extract off (off + 4)) else do
          let mut pos := b.size
          -- with the bytes of it the first block holds (Codex round 16).
          let mut sig := if off < b.size then b.extract off b.size else ByteArray.empty
          let mut fin := false
          while !fin do
            let c ← h.read 65536
            if c.isEmpty then fin := true
            else
              if pos + c.size > off then
                sig := sig ++ c.extract (off - min off pos) (off + 4 - pos)
                if sig.size ≥ 4 then fin := true
              pos := pos + c.size
          pure sig
        pure (sig.size == 4 && sig[0]! == 0x50 && sig[1]! == 0x45 && sig[2]! == 0 && sig[3]! == 0)
      else pure false
    return !(b.size ≥ 4 && b[0]! == 0x7f && b[1]! == 0x45 && b[2]! == 0x4c && b[3]! == 0x46) &&
      !(head.size == 8 && (String.fromUTF8? head == some "!<arch>\n" || String.fromUTF8? head == some "!<thin>\n")) &&
      !coff && !bigobj && !pe
  catch _ => return false

/-- Can ld open the file at `f` for reading: a regular file that opens? -/
def readableFile (f : String) : IO Bool := do
  try
    unless (← System.FilePath.metadata f).type == .file do return false
    discard <| IO.FS.Handle.mk f .read
    return true
  catch _ => return false

/-- The linker options that are pure queries (issue #39): the linker
prints its answer and exits with status 0 before it reads an input or
writes an output, whatever else the command line says. GNU ld's
`--version` and `--help` (either dash; ld exits at once, as gold and
lld do). Not `-v` or `-V`: ld prints its version and goes on to link
(gcc's startup files are inputs, so it writes the output), and not
`--target-help`, `--print-*` and the like. -/
def ldQueryNames : List String := ["--version", "-version", "--help", "-help"]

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

/-- The linker options after which GNU ld writes no output, whatever
else the command line says (Codex round 2 on PR #128): the pure queries
(`ldQueryNames`), and `--target-help` and `--print-sysroot` (either
dash), which ld answers and then exits without linking, as measured with
the host's ld (`-v`, `-V`, `--verbose`, `--print-output-format`,
`--print-memory-usage` and `--print-map` print and link). Only for
deciding whether a link to `/dev/null` wrote its output
(`linkerNoOutput`, `linkProduced`), where no stamp can tell. -/
def ldNoOutputNames : List String :=
  ldQueryNames ++ ["--target-help", "-target-help", "--print-sysroot", "-print-sysroot"]

/-- The words the linker reads include an option of `ldNoOutputNames`, so
that it writes no output (Codex round 2 on PR #128), read as
`linkerQuery` reads them. -/
def linkerNoOutput (o : Options) : Bool :=
  o.mode == .link && (parseLdForwarded (linkerWords o.items)).toOption.any fun as =>
    as.any fun | .opt s none _ => ldNoOutputNames.contains s.name | _ => false

/-- ld's words in the plan `p`'s link step, as gcc plans them (`gcc -###`,
from `cache` as the write checks asked it: `gccWrites`, the last command
that runs ld), parsed with ld's table; `none` when the build does not
link; an error when they cannot be had (gcc rejects the step's arguments,
or plans no link) or read. -/
def linkPlan (o : Options) (p : Plan) (cache : Option GccPlans) : IO (Option (Except String (List Arg))) := do
  unless runsLinker o do return none
  let some largs := p.steps.toList.findSome? (fun | .host "link" "gcc" a _ => some a | _ => none) | return none
  match ← gccWritesIn cache largs with
  | some (_, _, some ws) => return some ((Tool.ld.parse ws).mapError fun e => s!"the words gcc passes the linker cannot be read ({e})")
  | _ => return some (.error "the words gcc passes the linker cannot be read from its plan (gcc -###)")

/-- The objects the plan `p` makes before its link (a C or assembly
input's), which reach ld by their scratch names. -/
def madeObjects (p : Plan) : List String :=
  (p.steps.toList.filter fun | .host "link" .. => false | _ => true).flatMap (·.writes)

/-- The files ld's words `as` name as files it reads (the operands of its
options that read one, `Spec.reads`, and its inputs), but the objects the
plan makes (`made`): reads of the build, which no output may replace
(Codex round 12 on PR #155: read as ld binds them, not as the forwarded
words alone bind them). -/
def ldPlanReads (as : List Arg) (made : List String) : List String :=
  as.filterMap fun
    | .opt s (some v) _ => if s.reads && !s.writes then some v else none
    | .opt _ none _ => none
    | .operand w => if made.contains w then none else some w

/-- Refuse ld's words `ldArgs` when a word binds otherwise for ld than
the table reads it (`why` says which build): an abbreviation of a long
option ld takes with one dash, or an operand collect2 removes. -/
def refuseLdBinding (ldArgs : List Arg) (why : String) : IO Unit := do
  -- A one-dash word that abbreviates a long option ld takes with one dash
  -- is that option to ld (`-entr` is `-entry`), not the short option its
  -- first letter names, as the table reads it (`-e ntr`): its operand
  -- would be another word (Codex round 13 on PR #155: `-Wl,-entr,--version`
  -- links, its entry `--version`). Refused.
  for a in ldArgs do
    if let .opt _ _ (w :: _) := a then
      let base := (w.splitOn "=").head!
      if base.startsWith "-" && !base.startsWith "--" && base.length > 2 && !(ldTable.any (·.name == base)) &&
          ldTable.any (fun s => !s.name.startsWith "--" && s.name.length > 2 && s.name.startsWith base) then
        die s!"lean-cc: {why}, and ld reads '{w}' as an abbreviation of a long option, which lean-cc does not follow; not supported (spell the option in full)"
  -- collect2 removes a word of gcc's plan (`collect2Drops`) wherever it
  -- is, the operand of the driver's `-T` too, so the words after it bind
  -- otherwise than the plan shows (Codex round 18 on PR #155). Refused.
  -- (As an operand only: gcc itself passes collect2 a standalone
  -- `-fuse-ld=`, `-flto` or `-fno-lto` of the driver, which it consumes;
  -- Codex round 21 on PR #155.)
  for a in ldArgs do
    -- Whole words only: collect2 leaves a joined `--opt=-flto.map` (Codex
    -- round 22 on PR #155).
    let ws := match a with | .opt _ _ (_ :: ws) => ws | _ => []
    if let some w := ws.find? collect2Drops then
      die s!"lean-cc: {why}, and gcc's collect2 removes the linker word '{w}', so the words after it would reach ld otherwise than lean-cc reads them; not supported"

/-- Refuse ld's words `ldArgs` (`why` says which build) when ld reads
another file than the one named: relative to its sysroot (`=`,
`$SYSROOT`; Codex round 14 on PR #155), or remapped (`--remap-inputs`,
`--remap-inputs-file`). -/
def refuseLdIndirection (ldArgs : List Arg) (made : List String) (why : String) : IO Unit := do
  for f in ldPlanReads ldArgs made do
    if f.startsWith "=" || f.startsWith "$SYSROOT" then
      die s!"lean-cc: {why}, and ld reads '{f}' relative to its sysroot, which lean-cc does not follow; not supported (name the file by its path)"
  if ldArgs.any (fun a => ["-remap-inputs", "--remap-inputs", "-remap-inputs-file", "--remap-inputs-file"].contains (a.name?.getD "")) then
    die s!"lean-cc: {why}, and with ld's inputs remapped (--remap-inputs, --remap-inputs-file) which files ld reads is not followed; not supported"

/-- The linker scripts the user gives ld in its words `ldArgs` (but the
objects the build makes, `made`): the operands of `ldScriptNames`
(`-T`, `--default-script`) and `ldMriNames` (MRI scripts), section-ordering files, and the inputs that
reach ld that are no ELF file, archive, COFF object nor PE file, which
ld reads as scripts. -/
def linkScripts (ldArgs : List Arg) (made : List String) : IO (List String) := do
  let named := ldArgs.filterMap fun
    | .opt s (some v) _ => if (ldScriptNames ++ ldMriNames ++ ["-section-ordering-file", "--section-ordering-file"]).contains s.name then some v else none
    | _ => none
  let positional := ldArgs.filterMap fun | .operand w => if made.contains w then none else some w | _ => none
  let inputs ← positional.filterM fun (f : String) => do
    unless ← System.FilePath.pathExists f do return false
    notElfOrArchive f
  return named ++ inputs

/-- Issue #19: refuse a link that replaces an existing file when the
linker may read a file the driver does not see as it reads it:
* an MRI script (`-c`, `--mri-script`);
* any linker script the user gives ld (the coordinator's ruling (b) on
  PR #155): of `ldScriptNames` (`-T`, `--default-script`), a
  section-ordering file, or an input reaching ld that is no ELF file,
  archive (ordinary or thin), COFF object nor PE file;
* another file of `ldSearchNames` that is not a readable file as named
  (`readableFile`; relative, in the current directory, where ld looks
  first): ld would search its directories for it, also for an absolute
  name it cannot open;
* an input format chosen (`-b`, `--format`);
* a word gcc's collect2 removes (`collect2Drops`), wherever it is.
A link with an option after which ld exits without linking
(`linkerNoOutput`: `--version`, `--help`, …) is checked as any other
(Codex round 14 on PR #155: gcc's `collect2` may drop a word of the
plan, `-flto`, so which word is the query, and what ld reads before it,
cannot be told from the plan). A file named relative to the sysroot
(`=`, `$SYSROOT`) is refused. ld's words are those of gcc's own plan for the plan
`p`'s link step (`gccLinkArgs`; Codex round 11 on PR #155: gcc puts its
default libraries between the forwarded words and the driver's `-T`), so
each binds to the option ld binds it to; a link whose words cannot be
had or read is refused. The files named as ld reads them are protected
by `forwardedReads`. A library `-l` finds that is a linker script is not
followed (a known gap: docs/DRIVER.md). -/
def refuseLinkSearch (o : Options) (p : Plan) (plan : Option (Except String (List Arg))) : IO Unit := do
  let some plan := plan | return
  -- The words ld reads, as gcc runs it.
  let ldArgs ← match plan with
    | .ok as => pure as
    | .error e => die s!"lean-cc: this build replaces an existing file, and {e}, so which files ld reads cannot be checked; not supported"
  refuseLdBinding ldArgs "this build replaces an existing file"
  -- The objects the build itself makes are no input of the user's to scan.
  let made := madeObjects p
  refuseLdIndirection ldArgs made "this build replaces an existing file"
  let opsOf (names : List String) : List String :=
    ldArgs.filterMap fun | .opt s (some v) _ => if names.contains s.name then some v else none | _ => none
  unless (opsOf ldMriNames).isEmpty do
    die "lean-cc: this build replaces an existing file, and the files an MRI linker script (-c, --mri-script) makes ld read are not followed; not supported"
  if ldArgs.any (fun a => a.name? == some "-b" || a.name? == some "--format") then
    die "lean-cc: this build replaces an existing file, and with an input format chosen (-b, --format) which inputs ld reads as linker scripts is not followed; not supported"
  -- Every linker script the user gives ld is refused (the coordinator's
  -- ruling (b) on PR #155): its grammar names files in more ways than
  -- lean-cc follows (INCLUDE, INSERT with the default script, OUTPUT, a
  -- file name as an input-section selector, an INCLUDE in a
  -- section-ordering file; Codex rounds 17 to 19).
  if let some f := (← linkScripts ldArgs made).head? then
    die s!"lean-cc: this build replaces an existing file, and ld reads the linker script '{f}', whose reads lean-cc does not follow; not supported"
  -- The other files ld looks for in its search directories.
  for f in opsOf (ldSearchNames.filter fun n => !ldScriptNames.contains n && !ldMriNames.contains n) do
    unless ← readableFile f do
      die s!"lean-cc: this build replaces an existing file, and ld would search its directories for '{f}', which lean-cc does not follow; not supported (name it by a path to a readable file)"

/-- Run a pre-pass command, failing with its diagnostics. -/
def runPrePass (what : String) (args : Array String) (cmd : String := "gcc")
    (env : Array (String × Option String) := (depEnvVars.map (·, none)).toArray) : IO Unit := do
  let out ← IO.Process.output { cmd, args, env }
  if out.exitCode != 0 then
    IO.eprint out.stderr
    die s!"lean-cc: cannot list the files {what} reads (the host gcc failed on it, exit status {out.exitCode})"

/-- The reads pre-pass of `inputReads`: `args d` with `-MD -MF d`, a full
preprocessing run whose text is discarded, not `-M`, which GCC 11 runs
without expanding macros in the text, so that a `__COUNTER__` there
could change which headers the run reads (Codex round 19 on PR #213).
`-MG` takes only `-M`: with it (`mg`), a run that fails (a missing
header, which the compilation then fails on) falls back to `-M -MG`. -/
def readsDepPass (what : String) (cmd : String) (env : Array (String × Option String))
    (mg : Bool) (d : String) (args : Array String → Array String) : IO Unit := do
  let full ← IO.Process.output { cmd, args := args #["-w", "-MD", "-MF", d, "-MT", "lean-cc-reads", "-o", "/dev/null"], env }
  if full.exitCode != 0 then
    unless mg do
      IO.eprint full.stderr
      die s!"lean-cc: cannot list the files {what} reads (the host gcc failed on it, exit status {full.exitCode})"
    runPrePass what (args #["-w", "-M", "-MG", "-MF", d, "-MT", "lean-cc-reads"]) cmd env

/-- A file a reads pre-pass of `i` read that is no regular file (a FIFO)
is refused, before the step that reads it again would block (Codex
rounds 14 and 19 on PR #213: `-E` with a time report over an existing
file too). -/
def regularReads (i : Input) (reads : List String) : IO Unit := do
  for r in reads do
    if let some m ← (try some <$> (System.FilePath.mk r).metadata catch _ => pure none) then
      unless m.type == .file do
        die s!"lean-cc: {i.path}: {r}, a file the unit reads, is not a regular file, which the step that reads it after this pre-pass cannot read again; not supported"

/-- Whether the alias scan (`inputReads`) gives its `-M` pass `-MG`: when
the user gives `-MG`, directly or forwarded. -/
def scanMg (o : Options) : Bool := (depArgsParsed o ++ cppFwdArgs o).any (·.name? == some "-MG")

/-- The files the host tools read for the user's input `i`, found by
running the reading part of the steps on their own in the private
directory `tmp` (`n` numbers the pre-pass): the files a preprocessed
input includes (a `readsDepPass` of the preprocessor with this build's
arguments: for C, of `cpp`, the command of its preprocessing pass, when
given), and the files an assembled input includes with `.include` or
`.incbin` (a pass of the assembler with `--MD`, on the preprocessed text
for `.S`). Standard input cannot be read twice, so nothing is listed for
it (`docs/DRIVER.md`, known restrictions). Each listed file must exist,
but a missing header that `-MG` accepts. -/
def inputReads (o : Options) (tmp : String) (n : Nat) (i : Input) (cpp : Option CppCommand := none) :
    IO (List String) := do
  if i.path == "-" then return []
  let preprocessed := i.lang == .c || i.lang == .asmCpp
  let assembled := (i.lang == .asm || i.lang == .asmCpp) && (o.mode == .compile || o.mode == .link)
    && !o.depsOnly
  let mg := scanMg o
  let mut reads : List String := []
  if let (some cpp, .c) := (cpp, i.lang) then
    let d := tmp ++ s!"/reads{n}.d"
    let cmd := (cpp { o with depArgs := #[] } i #[]).1
    readsDepPass s!"preprocessing '{i.path}'" cmd sidePassEnv mg d
      fun dep => (cpp { o with depArgs := #[] } i dep).2
    reads := reads ++ makePrereqs (← IO.FS.readFile d)
  else if preprocessed then
    let d := tmp ++ s!"/reads{n}.d"
    -- For C, with the profile's macros where `hostCpp` puts them (#187's
    -- tenth and eleventh reviews). Its pass cannot select another code
    -- model: `pieLevelOf` refuses a host whose `specs` would. And with
    -- `-C`/`-CC` (Codex round 11 on PR #213).
    let prof := if i.lang == .c then profileCppArgs else #[]
    let keep := o.cppOutArgs.filter (["-C", "-CC"].contains ·)
    let run (dep : Array String) := #["-E"] ++ cppReadArgs o prof ++ keep ++ dep ++ #["-x", langFlag i.lang, i.path]
    readsDepPass s!"preprocessing '{i.path}'" "gcc" ((depEnvVars.map (·, none)).toArray) mg d run
    reads := reads ++ makePrereqs (← IO.FS.readFile d)
    -- (A FIFO it read is refused before `-M` opens it again and blocks.)
    regularReads i reads
    -- And `-M`'s, which does not expand macros in the text, as GCC does
    -- not under `-M`, `-MM` or `-dM` (Codex round 20 on PR #213): the
    -- files of either reading.
    runPrePass s!"preprocessing '{i.path}'" (run (#["-w", "-M"] ++ (if mg then #["-MG"] else #[]) ++ #["-MF", d, "-MT", "lean-cc-reads"]))
    reads := reads ++ makePrereqs (← IO.FS.readFile d)
  regularReads i reads
  if assembled then
    let mut src := i.path
    if i.lang == .asmCpp then
      src := tmp ++ s!"/reads{n}.s"
      runPrePass s!"preprocessing '{i.path}'" (#["-E"] ++ cppReadArgs o ++ #["-w", "-x", langFlag i.lang, i.path, "-o", src])
    let d := tmp ++ s!"/reads{n}.ad"
    let dir := ((System.FilePath.mk i.path).parent.map (·.toString)).getD "."
    runPrePass s!"assembling '{i.path}'" (#["-c"] ++ toolSelection o ++ hostBaseline o ++ asReadWords o ++
      #["-Xassembler", "-I", "-Xassembler", if dir.isEmpty then "." else dir,
        "-Xassembler", "--MD", "-Xassembler", d, "-x", "assembler", src, "-o", tmp ++ s!"/reads{n}.o"])
    reads := reads ++ (makePrereqs (← IO.FS.readFile d)).filter (· != src)
  for f in reads do
    unless (← System.FilePath.pathExists f) || mg do
      die s!"lean-cc: cannot identify the file '{f}' that the host tools read for '{i.path}' (a name the dependency output cannot spell); not supported"
  return reads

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

/-- The effective user ID (`id -u`). -/
def effectiveUid : IO Nat := do
  let r ← IO.Process.output { cmd := "id", args := #["-u"], env := #[("LC_ALL", some "C")] }
  match r.stdout.trimAscii.toString.toNat? with
  | some u => if r.exitCode == 0 then pure u else die "lean-cc: cannot determine the effective user ID"
  | none => die "lean-cc: cannot determine the effective user ID"

/-- The mode is a directory's. -/
def isDirMode (m : Nat) : Bool := m &&& 0o170000 == 0o040000

/-- Why no user but `euid` (and root) is kept from renaming or removing
entries of a directory with metadata `e`, if one is not (PR #43's second
review): it must be a directory (not a symbolic link: an `lstat`), owned
by `euid` or root, and writable by neither others nor its group, unless
it is sticky (then only an entry's owner, the directory's owner or root
may rename or remove it, as in `/tmp`). The group bits of a directory
with an access control list are its mask, which bounds every entry of the
list: a list granting another user write access shows as group-writable. -/
def unstableReason (euid : Nat) (e : EntryInfo) : Option String :=
  if !isDirMode e.mode then some "is not a directory"
  else if e.uid != euid && e.uid != 0 then some s!"is owned by another user (uid {e.uid})"
  else if e.mode &&& 0o1000 != 0 then none
  else if e.mode &&& 0o002 != 0 then some "is writable by other users and not sticky"
  else if e.mode &&& 0o020 != 0 then some s!"is writable by its group (gid {e.gid}) and not sticky"
  else none

/-- The directories a path to an entry of the absolute, symbolic-link
free directory `real` passes through: `/`, and each of `real`'s
prefixes, `real` itself last. -/
def dirChain (real : String) : List String :=
  let parts := (real.splitOn "/").filter (· ≠ "")
  "/" :: (parts.foldl (fun (acc : List String × String) c =>
    let q := acc.2 ++ "/" ++ c
    (acc.1 ++ [q], q)) ([], "")).1

/-- The directory `dir` by its real path, if it is stable; else why not
(PR #43's second review): every directory on its real path, `/` to it,
is one no other user can rename or remove entries of (`unstableReason`),
looked at with `lstat`, numerically. Once they all are, none can be
changed by another user (but root) before or after the check, so the real
path names the same directory for the whole build. -/
def stableDir (dir : String) : IO (Except String String) := do
  let real ← match ← (IO.FS.realPath dir).toBaseIO with
    | .ok r => pure r.toString
    | .error e => return .error s!"{dir} cannot be resolved: {e}"
  let euid ← effectiveUid
  for d in dirChain real do
    match ← entryInfo d with
    | none => return .error s!"{d} cannot be examined"
    | some e =>
      if let some why := unstableReason euid e then
        return .error s!"{d} {why}"
  return .ok real

/-- The root the staging directory is made in (PR #43's third review):
`TMPDIR` if it is set and stable (`stableDir`), else `/tmp` if it is;
else why neither is. -/
def stagingRoot (tmpdir : Option String) : IO (Except String String) := do
  let cands := (match tmpdir with | some t => if t.isEmpty then [] else [t] | none => []) ++ ["/tmp"]
  let mut why : List String := []
  for c in cands do
    match ← stableDir c with
    | .ok r => return .ok r
    | .error w => why := why ++ [w]
  return .error ("; ".intercalate why)

/-- The build's scratch directory (`lean-cc.XXXXXX`, by `mktemp -d`, mode
0700), in the stable root (`stagingRoot`, as the staging is; PR #43's
third review), so that its recursive removal after the build happens
only in a directory no other user can change; no stable root refuses the
build. `tmpdir` overrides `TMPDIR` (for the tests). -/
def mkTempDir (tmpdir : Option String := none) : IO String := do
  let t ← match tmpdir with
    | some t => pure (some t)
    | none => IO.getEnv "TMPDIR"
  let root ← match ← stagingRoot t with
    | .ok r => pure r
    | .error why => die s!"lean-cc: a scratch directory is made only in a directory no other user can change, and neither TMPDIR nor /tmp is one: {why}; refused (docs/DRIVER.md, *Staging*)"
  let out ← IO.Process.output { cmd := "mktemp", args := #["-d", "-p", root, "lean-cc.XXXXXX"] }
  if out.exitCode != 0 then die "lean-cc: cannot create a temporary directory"
  return out.stdout.trimAscii.toString

/-- Refuse a plan that would write over a file it reads: an intermediate
(a `-save-temps` file, a dependency file) can have the name of another
input, as in `-c -save-temps a.c a.s` or `-c -save-temps a.S a.s`, which
GCC carries out, overwriting `a.s` before assembling it, or of a header
an input includes (`a.c` including `a.i` under `-c -save-temps`).

Every file every step can write counts: for a host `gcc` step, those gcc
itself plans (`gccWrites`: its effective destinations, which include the
step's own `-o` and `-MF`), with the dependency file named by
`DEPENDENCIES_OUTPUT` or `SUNPRO_DEPENDENCIES` where the step runs the
preprocessor with them, or, if gcc rejects the step's arguments, the
outputs the step names; for the other steps, those the plan names.

Every file the build reads counts: the inputs, the files named by the
words forwarded to the assembler and the linker (`forwardedReads`), and
the files the host tools read for each input (`inputReads`: headers,
`.include`d files), listed only if some file the build writes exists
already. `extra` are further files the build writes that no step names:
the output a staged link is published to (`build`; PR 21's fifth review:
`-o defs.h` must not replace a header a compiled source includes).
`extraReads` are further files the build reads that no input names: the
sources and headers a separate link's check recompiles from the unit
records of its inputs (`Driver/Main.lean`; PR 61's first review: linking
`main.o -o main.c` must not replace the source the check reads). A file is read if it has the same real path or the same device
and inode (a hard link). Checked before any step runs, in every mode. -/
def buildWrites (o : Options) (p : Plan) (extra : List String := []) (cache : Option GccPlans := none) :
    IO (Array (String × System.FilePath)) := do
  let envDeps ← depEnvVars.filterMapM fun v => do
    match ← IO.getEnv v with
    | some val => if val.isEmpty then pure none else pure (some ((val.splitOn " ").headD val))
    | none => pure none
  let mut ws : Array (String × System.FilePath) := #[]
  for s in p.steps do
    let writes ← match s with
      | .host _ "gcc" args side => do
        match ← gccWritesIn cache args with
        | some (fs, runsCpp, _) => pure (fs ++ (if runsCpp && !side then envDeps else []))
        | none => pure s.writes
      | _ => pure s.writes
    for w in writes do
      if w != "/dev/null" && (← System.FilePath.pathExists w) then
        ws := ws.push (w, ← IO.FS.realPath w)
  for w in extra do
    if w != "/dev/null" && (← System.FilePath.pathExists w) then
      ws := ws.push (w, ← IO.FS.realPath w)
  -- A link without `-o` writes `a.out`, which gcc's plan does not name
  -- (Codex round 17 on PR #155).
  if runsLinker o && o.output.isNone && !(ws.any (·.1 == "a.out")) && (← System.FilePath.pathExists "a.out") then
    ws := ws.push ("a.out", ← IO.FS.realPath "a.out")
  return ws

/-- Refuse a write of `ws` (`buildWrites`) that is one of the files `named`
(the same real path, or the same device and inode). -/
def refuseOverwrites (ws : Array (String × System.FilePath)) (named : List String) : IO Unit := do
  let mut ins : Array (String × System.FilePath) := #[]
  for f in named.eraseDups do
    if (← System.FilePath.pathExists f) then ins := ins.push (f, ← IO.FS.realPath f)
  if ins.isEmpty then return
  let inIds ← fileIds (ins.map (·.1))
  let wIds ← fileIds (ws.map (·.1))
  for ((w, wr), wid) in ws.zip wIds do
    for ((ip, ir), iid) in ins.zip inIds do
      if wr == ir || wid == iid then
        die s!"lean-cc: input file '{ip}' would be overwritten: this build writes '{w}'"

/-- `buildWrites` and `refuseOverwrites` of the build's reads (the doc
above), which `onReads` is given before any is refused. -/
def checkWritesNotInputs (o : Options) (p : Plan) (extra : List String := [])
    (extraReads : IO (List String) := pure []) (onReads : List String → IO Unit := fun _ => pure ())
    (cache : Option GccPlans := none) (cpp : Option CppCommand := none) :
    IO Unit := do
  let ws ← buildWrites o p extra cache
  if ws.isEmpty then
    -- Without `-o`, a script's `OUTPUT` may name the output, which the
    -- writes above do not show (Codex rounds 19 and 20 on PR #155): such
    -- a link with a user linker script is refused, a first build too.
    if runsLinker o && o.output.isNone then
      if let some (.ok as) ← linkPlan o p cache then
        -- Bound as ld binds them first (Codex round 21 on PR #155).
        refuseLdBinding as "this link has no -o"
        refuseLdIndirection as (madeObjects p) "this link has no -o"
        if let some f := (← linkScripts as (madeObjects p)).head? then
          die s!"lean-cc: this link has no -o, and ld reads the linker script '{f}', which may name the output (OUTPUT) where lean-cc does not look; not supported (give -o)"
    return
  let mut named : List String := o.inputs.toList.filterMap fun i =>
    if i.path == "-" then none else some i.path
  -- ld's reads as gcc's plan binds them too (`ldPlanReads`), when it
  -- can be had; when not, `refuseLinkSearch` refuses the build below.
  let plan ← linkPlan o p cache
  let ldReads := match plan with | some (.ok as) => ldPlanReads as (madeObjects p) | _ => []
  named := named ++ forwardedReads o ++ ldReads ++ o.probeReads.toList ++ (← extraReads)
  -- In the stable root, as every scratch directory (PR #43's fourth
  -- review: it is removed recursively).
  let tmp ← mkTempDir
  try
    let mut n := 0
    for i in o.inputs do
      named := named ++ (← inputReads o tmp n i cpp)
      n := n + 1
  finally
    IO.FS.removeDirAll tmp
  onReads named
  refuseOverwrites ws named
  -- After the direct overwrites, which say more.
  refuseLinkSearch o p plan

/-- Is the file `f` one of the files `reads` (the same real path, or the
same device and inode)? -/
def isOneOf (f : String) (reads : List String) : IO Bool := do
  unless ← System.FilePath.pathExists f do return false
  let fr ← IO.FS.realPath f
  let rs ← reads.eraseDups.filterM fun (r : String) => System.FilePath.pathExists r
  for r in rs do
    if (← IO.FS.realPath r) == fr then return true
  let ids ← fileIds (#[f] ++ rs.toArray)
  return ids.toList.tail.contains (ids[0]!)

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
  | .ok p =>
    unless o.dryRun do
      -- The time report is a write too, and once the check has found the
      -- reads it may be written (Codex round 10 on PR #213).
      checkWritesNotInputs o p o.timeReport.toList
        (onReads := fun rs => ref.modify fun t => { t with reads := t.reads ++ rs.toArray })
      ref.modify fun t => { t with readsKnown := true }
    execute ref o (fun _ => pure "") p

/-- The scratch directory `-###` shows: it prints the plan without
creating one. -/
def dryRunScratch : String := "/tmp/lean-cc.XXXXXX"

/-- The name of the staged image in its private staging directory
(`stagingPath`): short, so that the path fits wherever the output's does
less a short directory name (PR 21's ninth review: a valid output name
near the file system's name-length limit would not fit with a suffix). -/
def stagedName : String := "image"

/-- The staging directory's metadata as made (PR #43's second review): a
directory owned by `euid`, private to it (permission bits 0700; a
set-group-ID bit inherited from a parent is allowed: it grants nothing). -/
def privateStaging (euid : Nat) (e : EntryInfo) : Bool :=
  isDirMode e.mode && e.uid == euid && e.mode &&& 0o777 == 0o700

/-- A private staging directory (`stagingPath`): its path and the
directory made there (`entryInfo`), so that every later use checks that
the entry at the path is still that directory (PR #43's first review;
defence in depth: it is in a stable root); and the output's directory by
its real path, checked stable once before the staging (`outDir`), with
the output's name in it (`outName`; PR #43's fourth review). -/
structure Staging where
  dir : String
  id : EntryInfo
  outDir : String
  outName : String

/-- The staged image in the staging directory. -/
def Staging.path (s : Staging) : String := (System.FilePath.mk s.dir / stagedName).toString

/-- The output, in the validated real directory. -/
def Staging.out (s : Staging) : String := (System.FilePath.mk s.outDir / s.outName).toString

/-- The entry at the staging directory's path is still the directory
made there (not a replacement, nor a symbolic link to another). -/
def Staging.ours (s : Staging) : IO Bool := return (← entryInfo s.dir) == some s.id

/-- Remove what the staging made, and nothing else (PR #43's first
review): no recursive removal and no symbolic link followed. Only if
the entry at the path is still the directory made (`ours`): the file
`stagedName` in it, unlinked (a symbolic link there would be removed,
not followed), then the directory, by `rmdir` (which removes only an
empty directory, and never follows a link). Anything else is left. -/
def Staging.cleanup (s : Staging) : IO Unit := do
  unless ← s.ours do return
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
reviews), if the staging directory is still the one made (`ours`); else
refuse (the file checked might not be the file there). One path, on
every file system layout (PR #43's fifth review). In the output's
directory (`Staging.outDir`: its real path, checked stable before the
staging, so no other user can rename or remove entries there) a private
directory is made, under a fresh name, by `mkdir -m 0700`, which creates
it or fails, never following or reusing an entry there (a name taken by
anything, a FIFO or a symbolic link included, is passed over for
another), and checked private (`privateStaging`; a set-group-ID bit it
inherits is allowed, and gives it, and the file in it, the directory's
group, as a linker writing there would). In it the checked bytes are
written to a new file (`O_CREAT|O_EXCL`, `.writeNew`), flushed (an error
writing or flushing refuses), given the mode the linker would have
given it there (`linkerMode`: as created in the private directory,
which has the output directory's default access control list, so under
the umask or that list, with the execute bits the umask allows if the
checked file is executable; issue #65), and renamed onto the output;
then the private directory is removed. No other user can open the copy
before the rename, whatever the umask or a default access control list:
the directory is private. On any failure, a tool that cannot be started
included, the file and the directory are removed, only if the entry at
the directory's path is still the directory made, and the build is
refused. The identity is checked with `stat` (`info`); if that cannot
be run (PR #74's first review), the entry is left alone, with the copy
in it, and the diagnostic says so: no identity can be read in the
process, and a directory of the same user's that replaced it there is
not ours to remove (issue #82). `shown` is the output's name for diagnostics; `fresh` gives the
names, `setMode` sets the mode and `info` reads an entry's identity
(for the tests). -/
def Staging.publish (s : Staging) (shown : String := s.out) (fresh : IO String := freshName)
    (setMode : String → Nat → IO Unit := chmodFile)
    (info : String → IO (Option EntryInfo) := entryInfo) : IO Unit := do
  unless ← s.ours do
    die s!"lean-cc: {shown}: the staging directory {s.dir} was replaced during the build; the checked image is not published"
  let some img ← entryInfo s.path
    | die s!"lean-cc: {shown}: the checked image {s.path} is gone; it is not published"
  let bytes ← IO.FS.readBinFile s.path
  let euid ← effectiveUid
  let mut made : Option (String × EntryInfo) := none
  for _ in [0:64] do
    let pd := (System.FilePath.mk s.outDir / (← fresh)).toString
    let r ← IO.Process.output { cmd := "mkdir", args := #["-m", "0700", "--", pd], env := #[("LC_ALL", some "C")] }
    if r.exitCode != 0 then
      if (← info pd).isSome then continue
      die s!"lean-cc: {shown}: the checked image could not be published: cannot create a private directory in {s.outDir}: {r.stderr.trimAscii}"
    let some e ← info pd
      | die s!"lean-cc: {shown}: the checked image could not be published: the private directory {pd} is gone"
    unless privateStaging euid e do
      try IO.FS.removeDir pd catch _ => pure ()
      die s!"lean-cc: {shown}: the checked image could not be published: {pd} was not made private to this user"
    made := some (pd, e)
    break
  let some (pd, pid) := made
    | die s!"lean-cc: {shown}: no fresh name for a private directory in {s.outDir}; the checked image is not published"
  let f := (System.FilePath.mk pd / stagedName).toString
  let res : Except String Unit ← try
      match ← (IO.FS.withFile f .writeNew fun h => do h.write bytes; h.flush).toBaseIO with
      | .error e => pure (.error s!"writing {f}: {e}")
      | .ok _ =>
        match ← info f with
        | none => pure (.error s!"the copy {f} is gone")
        | some c =>
          setMode f (linkerMode c.mode (← currentUmask) (img.mode &&& 0o111 != 0))
          match ← (IO.FS.rename f s.out).toBaseIO with
          | .ok _ => pure (.ok ())
          | .error e => pure (.error s!"{f} to {s.out}: {e}")
    catch e => pure (.error (toString e))
  -- `some true`: the directory made; `none`: it cannot be identified.
  let ours : Option Bool ← try pure (some ((← info pd) == some pid)) catch _ => pure none
  if let .error msg := res then
    match ours with
    | some true =>
      try IO.FS.removeFile f catch _ => pure ()
      try IO.FS.removeDir pd catch _ => pure ()
      die s!"lean-cc: {shown}: the checked image could not be published: {msg}"
    | some false =>
      die s!"lean-cc: {shown}: the checked image could not be published: {msg}; {pd} is no longer the directory made, and is left"
    | none =>
      die s!"lean-cc: {shown}: the checked image could not be published: {msg}; {pd} cannot be identified, so it and the copy in it are left"
  if ours == some true then
    try IO.FS.removeDir pd catch _ => pure ()

/-- The refusal of a checked link to `out` whose directory is not stable
(`why`). -/
def unstableOutputMessage (out why : String) : String :=
  s!"lean-cc: {out}: a checked link is published only into a directory no other user can change, and {why}; refused (docs/DRIVER.md, *The threat model*)"

/-- The output of a checked link, resolved once (PR #43's fourth review;
issue #65): its directory's real path, which must be stable
(`stableDir`), else the build is refused before anything is staged, as
the checked image could not be kept the published one there, and its
name. `build` resolves it before any check of the output, and every
check (`checkWritesNotInputs`, `checkAuxNotFinal`, `publishMode`), the
staging (`stagingPath`) and the publication (`Staging.publish`) use
that one path, so a symbolic link on the way to the output that changes
during the build cannot make them name different files. -/
def resolveOutput (out : String) : IO (String × String) := do
  let fp := System.FilePath.mk out
  let some base := fp.fileName | die s!"lean-cc: {out}: the output names no file"
  let odir := (fp.parent.map (·.toString)).getD ""
  let odir := if odir.isEmpty then "." else odir
  match ← stableDir odir with
    | .ok r => pure (r, base)
    | .error why => die (unstableOutputMessage out why)

/-- The output `out` pinned by its directory's real path and its name,
the directory not required to be stable (`resolveOutput` requires it):
for the classification (`outputTarget`), which needs no stable directory
for a link to `/dev/null` (issue #82). -/
def pinOutput (out : String) : IO (String × String) := do
  let fp := System.FilePath.mk out
  let some base := fp.fileName | die s!"lean-cc: {out}: the output names no file"
  let odir := (fp.parent.map (·.toString)).getD ""
  let odir := if odir.isEmpty then "." else odir
  match ← (IO.FS.realPath odir).toBaseIO with
    | .ok r => pure (r.toString, base)
    | .error e => die (unstableOutputMessage out s!"{odir} cannot be resolved: {e}")

/-- The staging of a link to `out`, reserved and private (PR 21's
eleventh review; PR #43's third and fourth reviews). The output is
`resolved` (by `resolveOutput`, which it is resolved with if not
given). Then a
fresh directory `.lean-cc-XXXXXX` in a stable root (`stagingRoot`:
`TMPDIR`, else `/tmp`; neither stable refuses the build), made by
`mktemp -d`, which creates it with mode 0700, so no other user can
create, replace or change an entry in it (checked: `privateStaging`); in
it the file `stagedName`, created exclusively (`O_EXCL`, `.writeNew`, by
`reserve`), which the linker then writes and the check reads, and which
is then published (`Staging.publish`). Only `mktemp`'s terminating
newline is stripped from its output. If reserving the file fails, the
directory is removed (`Staging.cleanup`); otherwise `build` removes what
is left after the build. `tmpdir` overrides `TMPDIR` (for the tests). -/
def stagingPath (out : String)
    (reserve : String → IO Unit := fun p => discard <| IO.FS.Handle.mk p .writeNew)
    (tmpdir : Option String := none) (resolved : Option (String × String) := none) : IO Staging := do
  let (outDir, base) ← match resolved with
    | some r => pure r
    | none => resolveOutput out
  let t ← match tmpdir with
    | some t => pure (some t)
    | none => IO.getEnv "TMPDIR"
  let root ← match ← stagingRoot t with
    | .ok r => pure r
    | .error why => die s!"lean-cc: {out}: a checked link is staged only in a directory no other user can change, and neither TMPDIR nor /tmp is one: {why}; refused (docs/DRIVER.md, *Staging*)"
  let r ← IO.Process.output { cmd := "mktemp", args := #["-d", "-p", root, ".lean-cc-XXXXXX"] }
  if r.exitCode != 0 then
    die s!"lean-cc: {out}: cannot create a private staging directory in {root}: {r.stderr.trimAscii}"
  let d := if r.stdout.endsWith "\n" then String.ofList r.stdout.toList.dropLast else r.stdout
  let some id ← entryInfo d
    | do (try IO.FS.removeDir d catch _ => pure ()); die s!"lean-cc: {out}: cannot identify the staging directory {d}"
  let s : Staging := { dir := d, id, outDir, outName := base }
  unless privateStaging (← effectiveUid) id do
    s.cleanup
    die s!"lean-cc: {out}: the staging path {d} is not a private directory of this user (mode 0700)"
  -- Reserved: created here, failing if anything is at that name.
  try reserve s.path
  catch e => s.cleanup; throw e
  return s

/-- `p` is a symbolic link itself (not followed). -/
def isSymlink (p : String) : IO Bool := do
  match ← (System.FilePath.symlinkMetadata p).toBaseIO with
  | .ok m => pure (m.type == .symlink)
  | .error _ => pure false

/-- The path `p` stands for, for comparing two names of one file: its
real path if it exists; for a dangling symbolic link (PR 21's seventh
review), the file a write through it creates, every link of the chain
followed (`readlink -m`), and a link whose chain cannot be resolved (a
loop) is refused; else its directory's real path with its file name (a
file not yet created). -/
def canonicalPath (p : String) : IO String := do
  if ← System.FilePath.pathExists p then return (← IO.FS.realPath p).toString
  if ← isSymlink p then
    let out ← IO.Process.output { cmd := "readlink", args := #["-m", "--", p] }
    -- Only `readlink`'s terminating newline is stripped: other trailing
    -- whitespace is part of the target's name (PR 21's eighth review).
    let r := if out.stdout.endsWith "\n" then String.ofList out.stdout.toList.dropLast else out.stdout
    -- A loop resolves to a link of it (`readlink -m` stops there).
    if out.exitCode != 0 || r.isEmpty || (← isSymlink r) then
      die s!"lean-cc: {p}: a symbolic link whose target cannot be resolved; refused, as it may name the output"
    return r
  let fp := System.FilePath.mk p
  let dir := (fp.parent.map (·.toString)).getD ""
  let dir := if dir.isEmpty then "." else dir
  if ← System.FilePath.pathExists dir then
    return ((← IO.FS.realPath dir) / (fp.fileName.getD "")).toString
  return p

/-- The names `p` may stand for: `canonicalPath`, and, for a symbolic
link, the link's own place too (its directory's real path with its file
name), which a rename replaces (PR 21's seventh review). -/
def pathNames (p : String) : IO (List String) := do
  let c ← canonicalPath p
  unless ← isSymlink p do return [c]
  let fp := System.FilePath.mk p
  let dir := (fp.parent.map (·.toString)).getD ""
  let dir := if dir.isEmpty then "." else dir
  if ← System.FilePath.pathExists dir then
    return [c, ((← IO.FS.realPath dir) / (fp.fileName.getD "")).toString]
  return [c, p]

/-- `a` and `b` may name one file: a name in common (`pathNames`: a
dangling symbolic link stands for the file a write through it creates;
PR 21's seventh review), or, both existing, the same device and inode. -/
def samePath (a b : String) : IO Bool := do
  let nb ← pathNames b
  if (← pathNames a).any nb.contains then return true
  if (← System.FilePath.pathExists a) && (← System.FilePath.pathExists b) then
    let ids ← fileIds #[a, b]
    return ids[0]? == ids[1]?
  return false

/-- The files a staged build writes that no step of the plan names: the
time report (`--time-report=FILE`, written after the build, whether it
succeeded or not; PR 21's sixth review). -/
def unplannedWrites (o : Options) : List String := o.timeReport.toList

/-- The files the steps of `p` name as their outputs (`Step.writes`), and
`unplannedWrites`: the writes known without running gcc's plan
(`checkAuxNotFinal` adds those gcc plans for each host step). -/
def namedWrites (o : Options) (p : Plan) : List String :=
  p.steps.toList.flatMap Step.writes ++ unplannedWrites o

/-- A staged build writes nothing at its final destination but by the
rename after the check (PR 21's fifth and sixth reviews): any other write
at the final output `final` would happen before the check (or, for the
time report, after it, whatever its outcome), over an existing output,
and stay there when the check fails. So every planned write is compared
with `final`: of each host `gcc` step those gcc plans (`gccWrites`: a
linker map `-Wl,-Map,OUT`, a dependency file `-MD -MF OUT`, `-save-temps`
files), of the other steps those they name (a dependency file's copy to
its place), and the time report (`unplannedWrites`); the staged image
`staged` excepted. Checked before any step runs. -/
def checkAuxNotFinal (o : Options) (p : Plan) (staged final : String) (deferred : List String := [])
    (cache : Option GccPlans := none) : IO Unit := do
  let mut writes : List String := unplannedWrites o ++ deferred
  for s in p.steps do
    let ws ← match s with
      | .host _ "gcc" args _ => do
        match ← gccWritesIn cache args with
        | some (fs, _) => pure fs
        | none => pure s.writes
      | _ => pure s.writes
    writes := writes ++ ws
  for w in writes do
    unless ← samePath w staged do
      if ← samePath w final then
        die s!"lean-cc: {final}: the build also writes '{w}' there (an auxiliary output aliasing the output: a linker map, a dependency file, the time report); it would be written outside the linked-image check, so it is refused"

/-- Refuse a planned write of `p` that is one of the files the driver
writes after the build (`deferred`, the user's linker map, and the time
report), or two of those that are one file: either would be written
before, or over, what the other's checks protect (PR 61's fourth
review). The time report is then not written either (`Timing.readsKnown`):
what it would replace is not known to be safe. -/
def checkDeferredAliases (ref : IO.Ref Timing) (o : Options) (p : Plan) (deferred : List String)
    (cache : Option GccPlans := none) : IO Unit := do
  let late := deferred ++ unplannedWrites o
  if late.isEmpty then return
  let mut writes : List String := []
  for s in p.steps do
    let ws ← match s with
      | .host _ "gcc" args _ => do
        match ← gccWritesIn cache args with
        | some (fs, _) => pure fs
        | none => pure s.writes
      | _ => pure s.writes
    writes := writes ++ ws
  for d in late do
    for w in writes do
      if w != "/dev/null" && (← samePath w d) then
        ref.modify fun t => { t with readsKnown := false }
        die s!"lean-cc: '{w}' is written by this build and also, after it, as '{d}' (the linker map or the time report); not supported"
  for (d, i) in late.zipIdx do
    for e in late.drop (i + 1) do
      if d != "/dev/null" && (← samePath d e) then
        ref.modify fun t => { t with readsKnown := false }
        die s!"lean-cc: the linker map and the time report are one file ('{d}', '{e}'); not supported"

/-- Why a link staged under a temporary name (`stagingPath`) cannot be
carried out as asked (PR 21's sixth review), given which names are
directories (`isDir`): the linker derives some of its auxiliary outputs
from its `-o`, which is then the staging name, not the published one. A
link map named by a directory (`-Wl,-Map=DIR`, which GNU ld writes to
`DIR/OUT.map`) or with `%` (`OUT` substituted), the dependency file
(`--dependency-file`, whose make rule names `OUT` as its target) and
`--force-exe-suffix` (which writes `OUT.exe`) are refused; a map named
explicitly by a file is not affected. The forwarded words are those the
linker reads (`linkerWords`, with their operands). -/
def stagedLinkProblem (o : Options) (isDir : String → Bool) : Option String :=
  let as := (parseLdForwarded (linkerWords o.items)).toOption.getD []
  as.findSome? fun
    | .opt s (some v) ws =>
      let src := " ".intercalate ws
      if s.slotName == "map" && v != "-" && (v.contains '%' || isDir v) then
        some s!"lean-cc: '{src}': the linker names this map after its output, which a checked link writes under a temporary name before publishing it; name the map file explicitly (-Wl,-Map=FILE)"
      else if s.slotName == "deps" then
        some s!"lean-cc: '{src}': the linker's dependency file names its output as the target, which a checked link writes under a temporary name before publishing it; not supported for a checked link"
      else none
    | .opt s none ws =>
      if s.name == "--force-exe-suffix" || s.name == "-force-exe-suffix" then
        some s!"lean-cc: '{" ".intercalate ws}': the linker would also write its output with .exe appended, under the temporary name a checked link uses; not supported for a checked link"
      else none
    | _ => none

/-- `stagedLinkProblem`, with the file system's directories. -/
def checkStagedLink (o : Options) : IO Unit := do
  let as := (parseLdForwarded (linkerWords o.items)).toOption.getD []
  let mut dirs : List String := []
  for a in as do
    if let .opt s (some v) _ := a then
      if s.slotName == "map" && (← System.FilePath.isDir v) then dirs := v :: dirs
  if let some e := stagedLinkProblem o (dirs.contains ·) then die e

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
  if (← canonicalPath final) == "/dev/null" then return .discard
  let md ← System.FilePath.metadata final
  if md.type == .file then return .file
  die s!"lean-cc: {final}: not a regular file; a checked link publishes its image by renaming it over the output, so only a regular file, a new name or /dev/null is supported"

/-- Whether the output `final` is `/dev/null`, where a link discards what
it writes (`publishMode`'s `.discard`); `false` if there is no entry. -/
def discardsOutput (final : String) : IO Bool := do
  unless ← System.FilePath.pathExists final do return false
  return (← canonicalPath final) == "/dev/null"

/-- Whether a link wrote its output (PR 61's first review: a linker query
such as `-Wl,--version` writes none): for a staged link, whether the
staged file exists (`exists`); for one writing in place, whether the
output's stamp changed from the one taken before the link (`before`,
`after`), except at `/dev/null` (`discard`), whose stamp a write does not
change, so a link there counts as written (Codex round 6 on PR 61:
`lean-cc -pie main.c -o /dev/null`) unless the linker was asked a query
(`query`, `linkerNoOutput`; Codex round 1 on PR #128, `-pie -Wl,--version
-o /dev/null`, and round 2, `--print-sysroot`). -/
def linkProduced (staged discard query «exists» : Bool) (before after : Option String) : Bool :=
  if staged then «exists» else if discard then !query else after.isSome && after != before

/-- The pre-scan `scan`, run so that the files it reads are reads of the
build (`Timing.reads`: the time report is not written over one, `files`
of its result), and so that, until it returns, the reads are not known
(`Timing.readsKnown`): a scan that fails, which may have read any input,
writes no time report (Codex round 1 on PR #128: a refusal inside the
scan appended the report to an input object). -/
def recordScan {α : Type} (ref : IO.Ref Timing) (files : α → List String) (scan : IO α) : IO α := do
  let known := (← ref.get).readsKnown
  ref.modify fun t => { t with readsKnown := false }
  let r ← scan
  ref.modify fun t => { t with reads := t.reads ++ (files r).toArray, readsKnown := known }
  return r

/-- Whether the time report `f` may be written after a build that
recorded `t` (PR #74's first review): not if it names the output as the
build resolved it (`Timing.output`), where it would append to the
output, refused or published (`samePath`; a name that cannot be compared
counts as the output). -/
def timeReportAllowed (f : String) (t : Timing) : IO Bool := do
  match t.output with
  | none => pure true
  | some o => try pure !(← samePath f o) catch _ => pure false

/-- The destination of a staged link to `final` (issue #65; PR #74's
first review): the output resolved once (`resolveOutput`), its path in
the resolved directory (`target`), and how it is published, decided on
that pinned path (`publishMode target`), not on `final` as spelled, so a
symbolic link on the way that changes after the resolution cannot make
the build discard an output it would publish, or the reverse. The
output's directory is pinned by its real path (`pinOutput`), and must be
stable (`stableDir`) only when the output is published (`.file`): a link
to `/dev/null`, from a directory other users can write too, is discarded,
not refused (issue #82). `record` gets the pinned path before it is
classified (`build` records it in `Timing.output`, so the time report is
checked against an output `publishMode` refuses, a FIFO; issue #82).
`afterResolve` runs between the resolution and the classification (for
the tests). -/
def outputTarget (final : String) (afterResolve : IO Unit := pure ())
    (record : String → IO Unit := fun _ => pure ()) :
    IO ((String × String) × String × Publish) := do
  let r ← pinOutput final
  afterResolve
  let target := (System.FilePath.mk r.1 / r.2).toString
  -- Recorded before it is classified, which can refuse it (a FIFO), so
  -- that the time report is still checked against it (issue #82).
  record target
  let m ← publishMode target
  -- Only an output that is published needs a stable directory; a link to
  -- `/dev/null` (through a link in any directory) is discarded (issue #82).
  if m == .file then
    match ← stableDir r.1 with
    | .ok d => unless d == r.1 do die (unstableOutputMessage final s!"{r.1} changed during the build")
    | .error why => die (unstableOutputMessage final why)
  return (r, target, m)

/-- `-S`, `-c` and linking, with `compile` as the backend. The backend gets
the effective code-generation settings with each input; `refusal` says,
before anything runs, which settings it cannot honour for an input (see
`verifiedRefusal`), so that none is accepted without being carried
out. `preflight` refuses, after planning (so that a planning refusal is
reported first) and before any step runs, what the backend is already
known to refuse (an option its frontend does not take). `postLink` runs
after a link has succeeded (not under `-###`), on the linked file: the
linked-image check (`Driver/CheckImage.lean`). It gets the path of the
file to check, the output's name (for diagnostics), and a check that
refuses a write of the build that is one of the files it is given
(`refuseOverwrites`), for files the build reads that are known only
after the link (the sources and headers of the archive members it
included, `Driver/Main.lean`).

With `stage`, the link writes to a staging path in a private directory
of a stable root (`stagingPath`: `TMPDIR` or `/tmp`, reserved and mode
0700, so the file `postLink` checks is the file published), `postLink`
checks that file, and only then are its bytes published at the output
(`Staging.publish`: copied into a private directory made in the output's
directory and renamed from there onto it): an image the check rejects (or a link or check
that fails) is removed and never published, so a timestamp-based build
cannot reuse it (PR 21's fourth review). Under `-###` the plan shows the
link to the output itself. The output is a write of the build, checked
against its inputs (`checkWritesNotInputs`), and no other write of the
build may be it (`checkAuxNotFinal`: a linker map, a dependency file, the
time report), nor may the linker derive an auxiliary output from the
staging name (`checkStagedLink`; PR 21's sixth review); a link to `/dev/null` is staged
privately, checked and discarded, and one to another non-regular file is
refused (`publishMode`; PR 21's fifth review). -/
def build (ref : IO.Ref Timing) (o : Options) (compile : Codegen → Input → IO String)
    (refusal : Codegen → Input → Option String) (cpp : CppCommand := hostCpp)
    (preflight : IO Unit := pure ())
    (postLink : String → String → (List String → IO Unit) → IO Unit := fun _ _ _ => pure ())
    (stage : Bool := false) (extraReads : IO (List String) := pure [])
    (auxWrites : List String → IO Unit := fun _ => pure ())
    (deferred : List String := []) (beforePublish : IO Unit := pure ())
    (readsAfterLink : Bool := false) :
    IO Unit := do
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
    | .ok p => preflight; execute ref o (compile o.codegen) p
    return
  checkInputsExist o
  -- Without `-o`, gcc links to `a.out`.
  let final := o.output.getD "a.out"
  let staging := stage && o.mode == .link
  -- The output resolved once, and classified on that pinned path
  -- (`outputTarget`; issue #65, PR #74's first review): every check of
  -- it, the staging and the publication use `target`.
  -- The time report is not written where it would alias the pinned
  -- output (`Timing.output`, read by `Main.main`; PR #74's first review),
  -- recorded before the output is classified (issue #82).
  let (resolved, target, publish) ← if staging then do
      let (r, t, m) ← outputTarget final (record := fun t => ref.modify fun x => { x with output := some t })
      pure (some r, t, m)
    else pure (none, final, Publish.file)
  let tmp ← mkTempDir
  -- The staging, once made (after every check that needs no file:
  -- `stagingPath` makes a directory in the staging root).
  let stagedRef ← IO.mkRef (none : Option Staging)
  try
    -- Planned with the staged name a link to `/dev/null` uses for every
    -- check made before anything is written: the plan's writes other than
    -- the link's output do not depend on that name.
    let pre := if staging then some (tmp ++ "/discarded.out") else none
    match planBuild o cpp tmp pre with
    | .error e => die e
    | .ok p =>
      -- A refusal of the preflight comes before the alias checks, so the
      -- reads are not known then and no time report is written (Codex
      -- round 3 on PR #213: `--time-report=x.c x.c` under a refused C23).
      ref.modify fun t => { t with readsKnown := false }
      preflight
      -- The final output is written too, by the rename (PR 21's fifth
      -- review), and the time report and the driver's `deferred` writes
      -- (the user's linker map), after the build (PR 61's third review);
      -- the files found read are kept for the report's own check
      -- (`Timing.reads`).
      let extraWrites := (if staging then [target] else []) ++ o.timeReport.toList ++ deferred
      -- The reads are all known once the alias checks have found them:
      -- before the link, or, with `readsAfterLink` (archive members'
      -- headers, which only the link shows), after it (PR 61's fifth
      -- review).
      let plans : GccPlans ← IO.mkRef {}
      let keepReads (rs : List String) : IO Unit :=
        ref.modify fun t => { t with reads := t.reads ++ rs.toArray }
      ref.modify fun t => { t with readsKnown := false }
      checkWritesNotInputs o p extraWrites extraReads keepReads plans (cpp := some cpp)
      unless readsAfterLink do ref.modify fun t => { t with readsKnown := true }
      -- No planned write may be a write the driver makes after the build
      -- (PR 61's fourth review): that one would be checked too late.
      checkDeferredAliases ref o p deferred plans
      -- The writes of the build that exist already, the outputs aside
      -- (`auxWrites`: the driver refuses those it cannot check before
      -- they are written).
      auxWrites ((← buildWrites o p (cache := plans)).toList.map (·.1) |>.filter (· != final))
      if let some s := pre then
        checkStagedLink o
        unless publish == .discard do checkAuxNotFinal o p s target deferred plans
      let stg ← if !staging || publish == .discard then pure none
        else some <$> stagingPath final (resolved := resolved)
      stagedRef.set stg
      let staged := match stg with
        | some g => some g.path
        | none => pre
      let p₀ := p
      let p ← match planBuild o cpp tmp staged with
        | .ok p => pure p
        | .error e => die e
      execute ref o (compile o.codegen) p
      if o.mode == .link then
        -- The file checked is in the staging directory made (`Staging.ours`),
        -- and is published only from it (`Staging.publish`).
        if let some g := stg then
          unless ← g.ours do
            die s!"lean-cc: {final}: the staging directory {g.dir} was replaced during the build; the image is not checked or published"
        postLink (staged.getD final) final fun reads => do
          keepReads reads
          ref.modify fun t => { t with readsKnown := true }
          -- The writes as planned before the staging (`p₀`: they differ only
          -- in the link's output, which `extraWrites` names), so that each
          -- gcc plan is asked for once (`plans`).
          refuseOverwrites (← buildWrites o p₀ extraWrites plans) reads
        ref.modify fun t => { t with readsKnown := true }
        -- After the checks, before the output is published: a failure
        -- here leaves an existing output as it was.
        beforePublish
        match stg with
        | some g => g.publish (shown := final)
        | none => if let some s := staged then IO.FS.removeFile s
  finally
    IO.FS.removeDirAll tmp
    -- What the staging made, and nothing else (`Staging.cleanup`: the
    -- image if it is left, then the empty directory, neither followed).
    if let some g ← stagedRef.get then g.cleanup

/-! ## What the verified backend honours -/

/-- The flags asking for code-generation settings that the verified
backend (`Compile.compileUnit`, which compiles every C input) does not
carry out. Its output addresses code and data PC-relatively and calls
directly (so it is PIE-compatible, and also links without PIE), keeps no
frame pointer (frames are addressed from `%rsp`), gives every definition
default visibility in `.text`, `.data` or `.bss`, contains no debug
information, no CFI and no `.ident`, and gives no library
function its library semantics (the driver adds the unit's record, a
non-allocated note with its source path, `UnitRecord.noteAsm`, which no
code-generation flag concerns). So it honours every setting except: debug
information, a visibility other than `default`, per-function or
per-object sections, keeping the frame pointer, either kind of unwind
tables, `-fexceptions` and `-fno-plt`. -/
def verifiedUnhonoured (c : Codegen) : Array String :=
  (if c.debugLevel == 0 then #[] else if c.debugLevel == 2 then #["-g"] else #[s!"-g{c.debugLevel}"]) ++
  (match c.visibility with
    | .default => #[] | .hidden => #["-fvisibility=hidden"]
    | .internal => #["-fvisibility=internal"] | .«protected» => #["-fvisibility=protected"]) ++
  (if c.functionSections then #["-ffunction-sections"] else #[]) ++
  (if c.dataSections then #["-fdata-sections"] else #[]) ++
  (if c.omitFramePointer == some false then #["-fno-omit-frame-pointer"] else #[]) ++
  (if c.unwindTables == some true then #["-funwind-tables"] else #[]) ++
  (if c.asyncUnwindTables == some true then #["-fasynchronous-unwind-tables"] else #[]) ++
  (if c.exceptions then #["-fexceptions"] else #[]) ++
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

/-- The options of a link of C compiled here with the host C library:
`hostLinkArgs` before the user's link items (as link arguments, not
inputs). -/
def hostLink (o : Options) : Options :=
  { o with items := hostLinkArgs.map LinkItem.arg ++ o.items }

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
(`-static`: IFUNC, TLS and IRELATIVE relocations the reader refuses;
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
  if o.requireImageCheck && uncheckedFinalLink o && !records then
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

/-- Whether a `-D` or `-U` operand names one of the macros the PIE level
predefines (`__pie__`, `__PIE__`, `__pic__`, `__PIC__`;
`macroOperandName`). -/
def pieMacroName (v : String) : Bool := pieMacroList.contains (macroOperandName v)

/-- The `-D` and `-U` options of a PIE macro among the preprocessor
arguments `args`, in order, each one word (`-DN=v`, `-UN`). Another
option's separate operand (`-I -D__PIE__`, a directory) is not one. -/
def pieUserArgs : List String → List String
  | a :: v :: rest =>
    if a == "-D" || a == "-U" then
      (if pieMacroName v then [a ++ v] else []) ++ pieUserArgs rest
    else if cppJoinable.contains a || cppSeparate.contains a || a == "-Xpreprocessor" then pieUserArgs rest
    else one a ++ pieUserArgs (v :: rest)
  | [a] => one a
  | [] => []
where
  one (a : String) : List String :=
    if (a.startsWith "-D" || a.startsWith "-U") && pieMacroName (a.drop 2).toString then [a] else []

/-- `-std=` as the frontend's host preprocessor gets it
(`CFrontend.Dialect.hostStdFlags`, its last, most widely accepted
spelling: GCC 11 and 13 take `c2x`, not `c23`). -/
def probeStd (o : Options) : Array String :=
  match o.std with
  | some s => match CFrontend.Dialect.parse? s with
    | some d => ((CFrontend.Dialect.hostStdFlags d).getLast?).toArray
    | none => #[s!"-std={s}"]
  | none => #[]

/-- The arguments of the **reference run** (`pieLevelOf`): gcc's
preprocessor without gcc's own predefined macros, the four code-model
ones among them (`-undef`, which keeps only the standard ones such as
`__STDC_VERSION__`), and no header, given
the PIE macros at `level` as the frontend defines them
(`Frontend.pieMacros`), then the user's `-D` and `-U` of them, in order
(`pieUserArgs`), and the dialect: its dump is the four macros the
frontend defines, in gcc's own spelling, which the options probes must
match exactly (#187's eighteenth to twentieth reviews). All are given
to the preprocessor itself (`-Xpreprocessor`), so that no `specs`
condition of the driver's sees them. -/
def pieRefArgs (o : Options) (level : Nat) (scan : Bool := false) : Array String :=
  let defs := if level == 0 then [] else pieMacroList.map (s!"-D{·}={level}")
  -- The dialect too, through `-Xpreprocessor`, so that the driver's
  -- `specs` does not see it: a rule keyed on `-std=` fires only in the
  -- options probes, which are refused (#187's twenty-seventh and
  -- twenty-ninth reviews). And the options probe's `-C` and `-CC`
  -- (`pieLevelArgs`; the scan gets none), so that gcc keeps the comments
  -- of a user's `-D` in both dumps alike, which are compared as printed
  -- (`dumpVal`; #187's twenty-first and twenty-ninth reviews).
  let cmt := if scan then [] else (cppOutForCompile o).toList.filter (["-C", "-CC"].contains ·)
  (["-undef"] ++ defs ++ pieUserArgs o.cppArgs.toList ++ cmt ++ (probeStd o).toList).toArray.flatMap (#["-Xpreprocessor", ·])

/-- The arguments of the **options probe** (`pieLevelOf`), which only
checks that this invocation's options do not change the host gcc's
compile default: those of its host preprocessing step of C (`hostCpp`:
`hostBaseline`, the profile's macros, `profileCppArgs`, the user's
preprocessing flags and arguments, its output options `-H`, `-P`, `-C`
and `-CC` (`cppOutForCompile`; not given to the scan, which reads none), its
`-o`, to standard output, `-std=`), and either the dependency
options that step gets (but `-MG`, which gcc takes only with `-M` or
`-MM`) or, with `scan`, the alias scan's `-M` (and its `-MG`, `scanMg`) instead (`inputReads`,
which gets no dependency option of the user's), each set probed apart
(#187's thirteenth review), with a last `-MF /dev/null`, so that no
dependency file is written (gcc writes the last `-MF`, and prints
`-dM`'s macros under `-M` too). The files of `-include` and `-imacros`
are replaced by `/dev/null`, so that none is read. Not given: the words
forwarded unread (`-Wp,`, `-Xpreprocessor`). The `-D` and `-U` of a PIE
macro are given (`pieRefArgs` applies them over the level, as the
frontend does; #187's eighteenth review). Each option is read with
its separate operand (`-I -Dinc` is a directory, kept), as the parser
stored them. With `flags := false`, without the code-generation, warning
and machine flags (`Options.cppFlags`; `pieLevelOf`). `-std=` as the
frontend's host preprocessor gets it (`CFrontend.Dialect.hostStdFlags`,
its last, most widely accepted spelling: GCC 11 and 13 take `c2x`, not
`c23`). -/
def pieLevelArgs (o : Options) (flags : Bool := true) (scan : Bool := false) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut i := 0
  let ws := o.cppArgs
  while h : i < ws.size do
    let a := ws[i]
    if (cppJoinable.contains a || cppSeparate.contains a || a == "-Xpreprocessor") && i + 1 < ws.size then
      let v := ws[i + 1]!
      if a == "-include" || a == "-imacros" then out := out ++ #[a, "/dev/null"]
      else unless a == "-Xpreprocessor" do
        out := out ++ #[a, v]
      i := i + 2
    else
      unless a.startsWith "-Wp," do
        out := out.push a
      i := i + 1
  let deps := ((depArgsParsed o).filter (·.name? != some "-MG")).toArray.flatMap (·.words.toArray)
  -- The scan's own options; or the step's, with the target `-MQ` the
  -- driver adds (`depTargetDefault`), only in a dependency mode: alone,
  -- `-MP`, `-MF`, `-MT` and `-MQ` are not forwarded (#187's fifteenth
  -- review).
  let mode := (depArgsParsed o).any fun a => ["-M", "-MM", "-MD", "-MMD"].contains (a.name?.getD "")
  -- The preprocessing step's output options (`cppOutForCompile`: `-H`,
  -- `-P`, `-C`, `-CC`), which a `specs` file may select by too (#187's
  -- sixteenth review); the scan gets none.
  -- The scan's `-MG` when it takes one, and the step's `-o`, to
  -- standard output, which the probe reads (#187's seventeenth review).
  let deps := if scan then #["-w", "-M"] ++ (if scanMg o then #["-MG"] else #[]) ++
      #["-MF", "/dev/null", "-MT", "lean-cc-reads"]
    else if !mode then cppOutForCompile o ++ #["-o", "-"]
    else cppOutForCompile o ++ deps ++ #["-MF", "/dev/null"] ++
      (if userDepOpt o "-MT" || userDepOpt o "-MQ" then #[] else #["-MQ", "lean-cc-probe"]) ++ #["-o", "-"]
  -- The step's `-v`, which `execute` adds under `-v` (#187's
  -- twenty-sixth review); the scan runs without it.
  return (if o.verbose && !scan then #["-v"] else #[]) ++ hostBaseline o ++ profileCppArgs ++
    (if flags then o.cppFlags else #[]) ++ out ++ deps ++ probeStd o

/-- The refusal of an invocation whose options or headers change the host
gcc's PIE macros (`pieLevelOf`): its level `base` without them, and
the macros `vs` it defines with them. -/
def pieSpecsMsg (base : Nat) (vs : List (Option String)) : String :=
  let shown := ", ".intercalate ((pieMacroList.zip vs).map fun
    | (m, none) => s!"{m} undefined"
    | (m, some v) => s!"'{m}{v}'")
  s!"lean-cc: the host gcc's compile default depends on this invocation's options or headers (its PIE level is {base} without them; with them gcc's preprocessor defines {shown}, not what lean-cc's frontend defines: a specs file selecting the code model by an option, or a stdc-predef.h on the include path redefining __PIE__ or __PIC__), which lean-cc does not support; give -fpie, -fPIE or -fno-pie"

/-- **The compile default of an invocation**: `hostPieLevel` of the bare
`hostBaseline`, the host gcc's own default. A `specs` file that selects
the code model by some other option of the invocation (`-pthread`, a
`-D`, `-include`, a dependency option, `-H`, `-o`, or the alias scan's
`-M`), or a `stdc-predef.h` on the include path that redefines the PIE
macros (under any condition), is an unsupported toolchain setup
(docs/DRIVER.md, *Known restrictions*; docs/design/CODE-MODELS.md,
section 6; the coordinator, on #187's twelfth review): the options
probes (`pieLevelArgs`, as the preprocessing step and as the alias scan)
must give the four macros the frontend defines, as gcc's reference run
prints them, comments kept by `-C` or `-CC` included (`dumpVal`; `pieRefArgs`: the level, with the user's `-D`
and `-U` of them applied; #187's eighteenth to twentieth reviews), or the invocation is refused (`pieSpecsMsg`). If gcc refuses
the options, it is retried without the code-generation, warning and
machine flags (`pieLevelArgs o false`): lean-cc accepts some of those as
having no effect that an older gcc does not know (`-mno-ibt` on GCC 11),
and an invocation with no host preprocessing step (`-c` without
dependency output, `-fsyntax-only`) gives gcc none of them (#187's
seventh review). With the level, the headers the probes read (#187's
nineteenth review). -/
def pieLevelOf (o : Options) : IO (Nat × List String) := do
  let n ← hostPieLevel (hostBaseline o)
  let readErr {α : Type} (e : String) : IO α := die s!"lean-cc: cannot read the host gcc's compile default (gcc -E -dM failed: {e})"
  -- The headers each probe reads (`stdc-predef.h`, from the include path
  -- too), from a dependency file its preprocessor writes (given with
  -- `-Xpreprocessor`, unseen by the driver's `specs`), in the driver's
  -- scratch directory (`mkTempDir`): reads of the build, which no output
  -- or time report may replace (#187's nineteenth and twentieth reviews).
  let tmp ← mkTempDir
  try
    let mut reads : List String := []
    -- The reference of each probe; the scan's is run apart only when
    -- it differs (`-C`, `-CC`; `pieRefArgs`).
    let ref (scan : Bool) : IO (List (Option String)) := do
      match ← pieDump? (pieRefArgs o n scan) false with
      | .ok vs => pure vs
      | .error e => readErr e
    let stepRef ← ref false
    let scanRef ← if pieRefArgs o n true == pieRefArgs o n then pure stepRef else ref true
    for scan in [false, true] do
      let want := if scan then scanRef else stepRef
      let d := tmp ++ s!"/probe-{scan}.d"
      let deps := #["-Xpreprocessor", "-MD", "-Xpreprocessor", d]
      let vs ← match ← pieDump? (pieLevelArgs o (scan := scan) ++ deps) true with
        | .ok vs => pure vs
        | .error _ => match ← pieDump? (pieLevelArgs o false scan ++ deps) true with
          | .ok vs => pure vs
          | .error e => readErr e
      if vs != want then die (pieSpecsMsg n vs)
      if ← System.FilePath.pathExists d then
        let s ← IO.FS.readFile d
        let unread {α : Type} : IO α :=
          die "lean-cc: cannot identify the headers the host gcc's preprocessor reads for its compile default (a name the dependency output cannot spell, such as one with a newline); not supported"
        let r := firstRule s
        -- gcc writes a carriage return in a name as it is, which
        -- `makeWords` reads as white space (#187's twenty-fifth review).
        if r.contains '\r' then unread
        let some body := probePrereqs r | unread
        let ps := makePrereqs ("lean-cc-probe-reads: " ++ body)
        -- After the first rule, only with `-MP`, its phony rule of each
        -- header (`HEADER:`); any other line is a name the file cannot
        -- spell (a newline in a directory; #187's twenty-third and
        -- twenty-fourth reviews).
        let mp := !scan && (pieLevelArgs o (scan := scan)).contains "-MP"
        let rest := ((s.drop r.length).toString.splitOn "\n").filter (·.trimAscii.toString != "")
        unless rest.all fun l => mp && match makeWords l with
            | [w] => w.endsWith ":" && ps.contains (w.dropEnd 1).toString
            | _ => false do
          unread
        reads := reads ++ ps.filter (· != "/dev/null")
    -- Each must be a file: a name the dependency file cannot spell (a
    -- newline in a directory) is no read the build can protect (#187's
    -- twenty-first review), as for the alias scan (`inputReads`).
    for f in reads do
      unless ← System.FilePath.pathExists f do
        die s!"lean-cc: cannot identify the file '{f}' that the host gcc's preprocessor reads for its compile default (a name the dependency output cannot spell); not supported"
    return (n, reads.eraseDups)
  finally
    IO.FS.removeDirAll tmp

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
