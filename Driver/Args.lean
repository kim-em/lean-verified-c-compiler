/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.ToolArgs

/-!
# `lean-cc` command-line parsing

Pure parsing of a GCC-compatible command line into `Options`. The driver
is part of the trusted base (PLAN.md, *The correctness theorems*), so the
rules here are kept explicit:

* flags that do not affect the semantics of the generated code are
  accepted and recorded (`Driver.classify`, in `Driver/Flags.lean`);
* flags that would change semantics, and flags this milestone does not
  support yet, are rejected with an error, never silently ignored;
* link-affecting arguments and inputs are kept in one ordered list, so
  link order is preserved exactly.
-/

namespace Driver

/-- `String.drop`, as a `String`. -/
def dropS (s : String) (n : Nat) : String := (s.drop n).toString

/-- What the driver should produce. -/
inductive Mode where
  /-- `-E`: preprocess only. Also used for `-M`/`-MM`. -/
  | preprocess
  /-- `-S`: assembly text. -/
  | assemble
  /-- `-c`: relocatable objects. -/
  | compile
  /-- No mode flag: link an executable. -/
  | link
  deriving Repr, BEq, Inhabited

/-- GCC's precedence between mode flags, regardless of order: `-E` over
`-S` over `-c`. -/
def Mode.rank : Mode → Nat
  | .preprocess => 3 | .assemble => 2 | .compile => 1 | .link => 0

def Mode.combine (a b : Mode) : Mode := if b.rank > a.rank then b else a

/-- The language of an input, from `-x` or the file suffix. -/
inductive Lang where
  | c | cpp_output | asm | asmCpp | object | archive | sharedObject
  deriving Repr, BEq, Inhabited

structure Input where
  path : String
  lang : Lang
  deriving Repr, BEq, Inhabited

/-- One element of the ordered link line. -/
inductive LinkItem where
  | input (i : Input)
  /-- A raw argument for the link step (`-l`, `-L`, `-Wl,`, …), verbatim. -/
  | arg (a : String)
  deriving Repr, BEq, Inhabited

/-- Informational queries, answered without compiling. -/
inductive Query where
  | version | dumpversion | dumpmachine
  | printFileName (f : String) | printProgName (p : String)
  /-- `-dumpfullversion`. -/
  | dumpfullversion
  /-- `--help`. -/
  | help
  /-- Another `-print-…` query about the host toolchain's installation
  (`-print-search-dirs`, `-print-libgcc-file-name`, …), answered by the host
  gcc, which performs the link and so owns those files. -/
  | printHost (flag : String)
  deriving Repr, BEq, Inhabited

structure Options where
  mode : Mode := .link
  /-- The physical working directory of the invocation (`IO.currentDir`,
  set by `main` after parsing at a debug level above 0; `/` otherwise):
  the compilation directory a C unit's debug information names, under
  the debug prefix maps (`CUnit.debugCompDir`). -/
  cwd : String := "/"
  output : Option String := none
  /-- Inputs and link arguments, in command-line order. -/
  items : Array LinkItem := #[]
  /-- Preprocessor arguments (`-I`, `-D`, `-U`, `-include`, `-Wp,`, `-M…`), in order. -/
  cppArgs : Array String := #[]
  std : Option String := none
  queries : Array Query := #[]
  /-- `--time-report=FILE`: append per-pass timings as JSON lines. -/
  timeReport : Option String := none
  /-- `-M` or `-MM` was given (dependency output instead of preprocessing). -/
  depsOnly : Bool := false
  verbose : Bool := false
  /-- `-fsyntax-only`: check the C inputs (here: elaborate them and check
  them against the current language slice) and produce no output. -/
  syntaxOnly : Bool := false
  /-- Flags that change the host preprocessor's predefined macros or its
  diagnostics (`-O…`, `-fpie`/`-fno-pie`, `-W…`, `-w`, `-pedantic…`),
  forwarded to every preprocessing step. -/
  cppFlags : Array String := #[]
  /-- Code-generation settings recorded from the flags (`Driver/Flags.lean`). -/
  codegen : Codegen := {}
  /-- Dependency-file options (`-M`, `-MM`, `-MD`, `-MMD`, `-MF`, `-MT`,
  `-MQ`, `-MP`, `-MG`), in order, as given (the host preprocessor is given
  `-M` and `-MD` for `-MM` and `-MMD`, `allDeps`). -/
  depArgs : Array String := #[]
  /-- Options of the preprocessor's output (`-dM`, `-dD`, `-dN`, `-dI`,
  `-dU`, `-C`, `-CC`, `-P`, `-H`): with `-E`, and wherever the host gcc
  preprocesses the user's assembly; for compiled C, `-H` (and with a saved
  `.i`, `-P`, `-C`, `-CC`). -/
  cppOutArgs : Array String := #[]
  /-- Assembler options (`-Wa,…`, `-Xassembler …`), as given. -/
  asmArgs : Array String := #[]
  /-- `-###`: print the steps, run nothing. -/
  dryRun : Bool := false
  /-- `-save-temps` (`dump`: beside the output), `-save-temps=cwd` (`cwd`)
  or `-save-temps=obj` (`obj`), the effective one as GCC 11 decides. -/
  saveTemps : Option String := none
  /-- The input `-` (standard input) was given without `-x`. -/
  stdinNoLang : Bool := false
  /-- The options that select the host toolchain's programs and files
  (`-B…`, `--sysroot=…`, `-fuse-ld=…`), recorded as options when parsed,
  so that an operand of another option can never be taken for one; each
  as the words it is passed as (`-B ''` stays two words). -/
  tools : Array (Array String) := #[]
  /-- The words forwarded to the preprocessor (`-Wp,…`, `-Xpreprocessor
  …`), in order, each with the argument it came from. -/
  cppFwd : Array (String × String) := #[]
  /-- `-fvcc-require-image-check`: a link of C compiled here whose image
  the linked-image check cannot read (a link with the C library, outside
  its static scope), or a final link of an executable for which the
  invocation compiles no C, whose units the driver does not know
  (`uncheckedFinalLink`; PR 21's ninth and tenth reviews), is refused before anything runs, instead of
  being done with a note (`Driver/Main.lean`, `docs/DRIVER.md`). -/
  requireImageCheck : Bool := false
  /-- `-shared`: the final link makes a shared object (milestone 6, PIC PR
  6b; `Driver.hostLink` with `Driver.sharedLinkArgs`, `Driver.sharedRefusal`), of PIC units only,
  checked as a library (docs/design/CODE-MODELS.md, section 10). -/
  shared : Bool := false
  /-- `-fvcc-ast-record=FILE`: with `-c` of one C file, write the unit's AST
  record to `FILE` after the object (`Driver.AstRecord`, docs/LVCC-COMPILE.md). -/
  astRecord : Option String := none
  /-- `-fvcc-frozen-record=FILE` (repeatable): in a checked final link,
  the AST records of the frozen units (`lean-cc --compile-frozen`) among
  its inputs, from which the linked-image check replays them
  (`CheckImage.sidecarOf`; docs/DRIVER.md, *Frozen units*). -/
  frozenRecords : Array String := #[]
  /-- The host gcc's compile default: the PIE level its preprocessor
  predefines given none of the eight code-model flags (its
  `__PIE__`, or 0; `Driver.hostPieLevel`, read by `main` when a compile
  needs it). lean-cc's predefined `__pie__`/`__PIE__`/`__pic__`/`__PIC__`
  follow it (`Frontend.pieMacros`); its host steps get gcc's own
  default (`Driver.hostBaseline`). The link's kind is gcc's own link
  default, not read (`Driver.hostLinkArgs`), so a `specs` file may set
  the two apart (#187's third and sixth reviews). -/
  hostPieLevel : Nat := 2
  deriving Repr, Inhabited


/-- The dependency option that lists every header: `-MM` lists what `-M`
lists and `-MMD` what `-MD` lists, system headers too, where GCC leaves
those out. A deliberate departure from GCC (docs/DRIVER.md, *Dependency
files*): a dependency file that lists more is never stale. -/
def allDeps (w : String) : String :=
  if w == "-MM" then "-M" else if w == "-MMD" then "-MD" else w
/-- The PIE level the compile predefines (`Frontend.pieMacros`): the
last of the eight code-model flags decides it (`-fpie` 1, `-fPIE` 2,
the others 0: `-fpic` and `-fPIC` give their level in `picLevel`), or
else, with none of them, the host gcc's compile default
(`hostPieLevel`). -/
def Options.pieLevel (o : Options) : Nat := o.codegen.pie.getD o.hostPieLevel

/-- The PIC-only level: that of a last `-fpic` (1) or `-fPIC` (2)
(`Codegen.pic`), else 0. When nonzero it seeds `__pic__` and `__PIC__`
as it and selects the `pic` model; at 0 the PIE level alone decides
the macros (`-fPIE` seeds `__PIC__` at 2 with this level 0). The driver accepts only
a non-PIC or a PIE compile default (`Driver.hostPieLevel` refuses a
PIC-only one when it probes), so the default has no part here. -/
def Options.picLevel (o : Options) : Nat := o.codegen.pic

/-- Whether the frontend runs with the host gcc's compile default (`main`
then reads `hostPieLevel`): C input it compiles or checks, not a plan
(`-###`) or the host preprocessor's `-E` or `-M`/`-MM` alone, and none
of the eight code-model flags (`-f[no-]pie`, `-f[no-]PIE`, `-f[no-]pic`,
`-f[no-]PIC`). The host steps need no probe
(`Driver.hostBaseline`; #187's fourth review). -/
def Options.needsPieLevel (o : Options) : Bool :=
  o.codegen.pie.isNone && !o.dryRun && o.mode != .preprocess && !o.depsOnly && o.items.any fun
    | .input i => i.lang == .c
    | .arg _ => false

def Options.inputs (o : Options) : Array Input :=
  o.items.filterMap fun | .input i => some i | .arg _ => none

/-- Suffixes GCC would compile as some other source language. Passing such
a file on would let the host compiler build it, so the driver rejects it. -/
def foreignSourceSuffixes : List String :=
  [".cc", ".cp", ".cxx", ".cpp", ".CPP", ".c++", ".C", ".ii", ".m", ".mi", ".mm", ".M", ".mii",
   ".h", ".hh", ".H", ".hp", ".hxx", ".hpp", ".HPP", ".h++", ".tcc",
   ".f", ".for", ".ftn", ".F", ".FOR", ".fpp", ".FPP", ".FTN",
   ".f90", ".f95", ".f03", ".f08", ".F90", ".F95", ".F03", ".F08",
   ".go", ".d", ".di", ".dd", ".ads", ".adb", ".sx", ".D", ".rs", ".m2", ".mod", ".def"]

def isForeignSource (p : String) : Bool := foreignSourceSuffixes.any fun s => p.endsWith s

/-- Classify an input file by suffix, as GCC does. -/
def langOfPath (p : String) : Lang :=
  if p.endsWith ".c" then .c
  else if p.endsWith ".i" then .cpp_output
  else if p.endsWith ".s" then .asm
  else if p.endsWith ".S" then .asmCpp
  else if p.endsWith ".a" then .archive
  else if p.endsWith ".so" || (p.splitOn ".so.").length > 1 then .sharedObject
  else .object

def langOfX : String → Except String (Option Lang)
  | "c" => pure (some .c)
  | "cpp-output" => pure (some .cpp_output)
  | "assembler" => pure (some .asm)
  | "assembler-with-cpp" => pure (some .asmCpp)
  | "none" => pure none
  | l => throw s!"lean-cc: language '{l}' not supported (supported: c, cpp-output, assembler, assembler-with-cpp, none)"

/-- C dialects accepted by `-std=`. They are passed to the frontend and to
the host's preprocessor; with C input, the C23 modes (`c23Std`) are
refused (`cEdition`), and with assembly to preprocess (`.S`, `-x
assembler-with-cpp`) the host's preprocessor reads them; assembly
without preprocessing (`.s`, `-x assembler`) is not preprocessed,
though the host's GCC driver still validates a direct `-std=`. -/
def knownStd : List String :=
  ["c99", "c11", "c17", "c18", "c2x", "c23", "gnu99", "gnu11", "gnu17", "gnu18", "gnu2x", "gnu23",
   "iso9899:1999", "iso9899:2011", "iso9899:2017", "iso9899:2018"]

/-- The C23 modes among `knownStd`, which no edition of the semantics is
(`VerifiedCC.C.Std`): refused with C input (`cEdition`). -/
def c23Std : List String := ["c2x", "c23", "gnu2x", "gnu23"]

/-- The edition of C (`VerifiedCC.C.Std`) that the dialect of `-std=`
selects for C input, or `none` for one that has none (a C23 mode,
`c23Std`). The C99 modes are C99; the C11, C17 and C18 modes are C17
(C17 is C11 with its defect reports applied, which is why the semantics
gives them one edition; the dialect itself is kept for preprocessing,
where `__STDC_VERSION__` is `201112L` under `-std=c11` and `201710L`
under `-std=c17`); no `-std=` is the frontend's default, GNU17 (GCC
11's too; from GCC 15 the host's default is GNU23, so the host's
preprocessing of C is given GNU17, `Build.defaultCStd`, when neither a
direct nor a forwarded dialect is given). The GNU forms
select the edition of their ISO one: the extensions they add are the
frontend's to accept or refuse, and change no rule of the semantics. -/
def editionOf : Option String → Option VerifiedCC.C.Std
  | none => some .c17
  | some s =>
    if ["c99", "gnu99", "iso9899:1999"].contains s then some .c99
    else if ["c11", "c17", "c18", "gnu11", "gnu17", "gnu18", "iso9899:2011", "iso9899:2017",
        "iso9899:2018"].contains s then some .c17
    else none

/-- The refusal of the dialect `s` with C input, which has no edition
(`editionOf`): a C23 mode, or (from a forwarded word or a unit record,
past the parser's `knownStd`) another. -/
def dialectRefusal (s : String) : String :=
  if c23Std.contains s then
    s!"lean-cc: '-std={s}' is not supported with C input: lean-cc implements the C99 and C17 editions of C (a C11 or C18 mode is C17), not C23"
  else
    s!"lean-cc: '-std={s}' is not supported with C input: lean-cc implements the C99 and C17 editions of C (the C99, C11, C17 and C18 dialects and their GNU forms)"

/-- The options `o` with the dialect `-std=s` (`none`: no `-std=`), and
the edition it selects in the profile (`Codegen.profile`, `editionOf`).
A C23 mode leaves the edition C17: it is refused with C input
(`cEdition`), and assembly has no profile (with preprocessing, `.S`,
the host's preprocessor reads the dialect; `.s` reads none). The parser and the separate-link replay
(`CUnit.replayDriverOptions`) both set the dialect through it. -/
def Options.withStd (o : Options) (s : Option String) : Options :=
  { o with std := s, codegen := { o.codegen with profile := { o.codegen.profile with std := (editionOf s).getD .c17 } } }

/-- The profile C input is compiled under with the options `o`: its
choices, and the edition of its dialect (`editionOf o.std`), whatever
`o.codegen.profile` says of it, so that options built without `withStd`
cannot pair one dialect with another edition. A dialect with no edition
is refused before any compile (`cEdition`). -/
def Options.cProfile (o : Options) : VerifiedCC.C.Profile :=
  { o.codegen.profile with std := (editionOf o.std).getD .c17 }

/-- The trailing-array level (`VerifiedCC.C.Profile.flexArrays`) that a
spelling of GCC's `-fstrict-flex-arrays` selects. The contract is six
spellings: `=0`, `=1`, `=2` and `=3` exactly, the bare flag (3) and
`-fno-strict-flex-arrays` (0); `none` for any other, even one GCC reads
as a level (`=03`, `=0x3`), a conservative refusal. -/
def flexArraysOf? (a : String) : Option (Fin 4) :=
  if a == "-fstrict-flex-arrays" then some 3
  else if a == "-fno-strict-flex-arrays" then some 0
  else match a with
    | "-fstrict-flex-arrays=0" => some 0
    | "-fstrict-flex-arrays=1" => some 1
    | "-fstrict-flex-arrays=2" => some 2
    | "-fstrict-flex-arrays=3" => some 3
    | _ => none

/-- Split the contents of a GCC response file into arguments: whitespace
separates, single and double quotes group, backslash escapes one
character. -/
def splitResponse (s : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur : String := ""
  let mut nonEmpty := false
  let mut quote : Option Char := none
  let mut esc := false
  for ch in s.toList do
    if esc then
      cur := cur.push ch; nonEmpty := true; esc := false
    else if ch == '\\' then
      esc := true
    else match quote with
      | some q =>
        if ch == q then quote := none else cur := cur.push ch
      | none =>
        if ch == '\'' || ch == '"' then
          quote := some ch; nonEmpty := true
        else if ch.isWhitespace then
          if nonEmpty then out := out.push cur
          cur := ""; nonEmpty := false
        else
          cur := cur.push ch; nonEmpty := true
  if nonEmpty then out := out.push cur
  return out

/-- The macros the host preprocessing pass of C input changes, so that
it sees what lean-c-frontend's profile (`Frontend.frontendProfile`) gives
the compiled program: no Annex F (`__GCC_IEC_559` and
`__GCC_IEC_559_COMPLEX` 0, so that glibc's `stdc-predef.h` defines no
`__STDC_IEC_559__`), and no variable length arrays, atomics, complex
types or threads (C17 6.10.8.3; `Frontend.frontendMacros`). The pass writes the `.i`
of `-save-temps` and `-E`, which should follow the same conditional
inclusions as the compiled program for these macros (the dependency file
of compiled C is written from the frontend's own preprocessing,
`Driver/DepFile.lean`). The driver refuses a user's `-D` or
`-U` of these macros for C input (`Frontend.profileMacroNames`). -/
def profileCppArgs : Array String :=
  #["-U__GCC_IEC_559", "-D__GCC_IEC_559=0", "-U__GCC_IEC_559_COMPLEX", "-D__GCC_IEC_559_COMPLEX=0",
    "-D__STDC_NO_VLA__=1", "-D__STDC_NO_ATOMICS__=1", "-D__STDC_NO_COMPLEX__=1", "-D__STDC_NO_THREADS__=1"]

/-- Flags taking a separate argument (or joined, for the first group). -/
def cppJoinable : List String := ["-I", "-D", "-U", "-isystem", "-iquote", "-idirafter"]

/-- Preprocessor flags taking a separate argument only. -/
def cppSeparate : List String :=
  ["-include", "-imacros", "-iprefix", "-iwithprefix", "-iwithprefixbefore", "-isysroot",
   "-imultilib"]

/-- The words the linker sees from the link items, in GCC's order, each
with the command-line argument it came from. GCC passes the inputs, the
`-l` libraries, the words of `-Wl,…` and the operands of `-Xlinker` to the
linker in command-line order, and places its other link flags (`-L`, `-u`,
`-z`, `-T`, `-static`, …) elsewhere on the linker's command line, so those
are not part of the sequence: in `-Wl,-Map -L. -Wl,-shared`, the linker
reads `-Map -shared`. -/
def linkerWords (items : Array LinkItem) : List (String × String) := Id.run do
  let mut ws : Array (String × String) := #[]
  -- A driver flag whose operand is the next item (`-Xlinker`, `-T`, `-u`, `-z`).
  let mut pending : Option String := none
  for it in items do
    match pending, it with
    | some "-Xlinker", .arg v => ws := ws.push (v, s!"-Xlinker {v}"); pending := none
    | some _, _ => pending := none
    | none, .input i => ws := ws.push (i.path, i.path)
    | none, .arg a =>
      if a == "-Xlinker" || a == "-T" || a == "-u" || a == "-z" then pending := some a
      else if a.startsWith "-Wl," then ws := ws ++ ((dropS a 4).splitOn ",").toArray.map (·, a)
      else if a.startsWith "-l" then ws := ws.push (a, a)
  return ws.toList

/-- The driver's own link arguments, with the operand of each that takes
the next item (`-Xlinker`, `-T`, `-u`, `-z`), in order: `-T -r` names a
linker script `-r`, and `-Xlinker -r` is the linker's `-r`, neither the
driver's (PR 21's fifth review). `-Wl,…` words are single items. -/
def driverLinkArgs (items : Array LinkItem) : List (String × Option String) := Id.run do
  let mut out : Array (String × Option String) := #[]
  let mut pending : Option String := none
  for it in items do
    match pending, it with
    | some p, .arg v => out := out.push (p, some v); pending := none
    | some p, _ => out := out.push (p, none); pending := none
    | none, .arg a =>
      if a == "-Xlinker" || a == "-T" || a == "-u" || a == "-z" then pending := some a
      else out := out.push (a, none)
    | none, _ => pure ()
  if let some p := pending then out := out.push (p, none)
  return out.toList

/-- The driver's link flag `f` (one without an operand) is given, as a
flag and not as the operand of another (`driverLinkArgs`). -/
def hasDriverFlag (items : Array LinkItem) (f : String) : Bool :=
  (driverLinkArgs items).any fun (a, v) => a == f && v.isNone

/-- The linker's arguments, as it reads the forwarded words (`-Wl,…`,
`-Xlinker`, inputs and `-l`; `linkerWords`), with their operands
(`parseLdForwarded`): `-Wl,-Map,-r` is a map named `-r`, not `-r` (PR
21's fifth review). `parse` refuses a command line whose forwarded words
do not parse, so for its options this is never empty but for no words. -/
def ldArgs (items : Array LinkItem) : List Arg :=
  match parseLdForwarded (linkerWords items) with
  | .ok as => as
  | .error _ => []

/-- GNU ld's spellings of a relocatable (partial) link: `-r`, `-i`,
`--relocatable` (with one dash or two) and `-Ur`. -/
def ldRelocatable : List String := ["-r", "-i", "-relocatable", "--relocatable", "-Ur", "--Ur"]

/-- The forwarded words ask the linker for a relocatable link
(`ldRelocatable`), read with their operands (`ldArgs`). -/
def ldPartialLink (items : Array LinkItem) : Bool :=
  (ldArgs items).any fun a => match a.name? with
    | some n => ldRelocatable.contains n
    | none => false

/-- The words the assembler sees from `-Wa,…` and `-Xassembler …`, in
order, each with the argument it came from. -/
def asmWordsSrc (asmArgs : Array String) : List (String × String) := Id.run do
  let mut ws : Array (String × String) := #[]
  let mut prevX := false
  for a in asmArgs do
    if prevX then ws := ws.push (a, s!"-Xassembler {a}"); prevX := false
    else if a == "-Xassembler" then prevX := true
    else ws := ws ++ ((dropS a 4).splitOn ",").toArray.map (·, a)
  return ws.toList

/-- Link-line flags taken verbatim, in order. -/
def linkWords : List String :=
  ["-static", "-pie", "-no-pie", "-rdynamic", "-s", "-r", "-nostdlib", "-nostartfiles",
   "-nodefaultlibs", "-nolibc", "-static-libgcc", "-shared-libgcc", "-fuse-linker-plugin",
   "-fno-use-linker-plugin", "-flto", "-fno-lto"]

/-- Parse already-expanded arguments. -/
def parse (args : List String) : Except String Options := do
  let o ← go args {} none
  -- The words forwarded to the host tools, each read with its tool's
  -- operand-aware model (`Driver/ToolArgs.lean`).
  discard <| parseLdForwarded (linkerWords o.items)
  if o.mode == .link && !o.syntaxOnly && !o.depsOnly && o.queries.isEmpty then
    ldAbbreviationRefusal (linkerWords o.items)
  discard <| parseAsmForwarded (asmWordsSrc o.asmArgs)
  -- Only when the assembler runs: a C or assembly input compiled or
  -- linked (not `-S`, `-E`, `-fsyntax-only`, `-M`, a query or objects
  -- alone).
  if (o.mode == .compile || o.mode == .link) && !o.syntaxOnly && !o.depsOnly && o.queries.isEmpty &&
      o.inputs.any (fun i => i.lang == .c || i.lang == .cpp_output || i.lang == .asm || i.lang == .asmCpp) then
    asInfoOnlyRefusal (asmWordsSrc o.asmArgs)
  discard <| parseCppForwarded o.cppFwd.toList
  -- A relocatable link asked of the linker (`-Wl,-r`, `-Xlinker
  -- --relocatable`) is the driver's `-r` too, so that GCC links in its
  -- partial-link mode (no startup files, no default libraries) and the
  -- driver treats it as one (PR 21's fifth review). GCC's `-r` passes
  -- `-r` to the linker, which reads it twice as once.
  if ldPartialLink o.items && !hasDriverFlag o.items "-r" then
    return { o with items := o.items.push (.arg "-r") }
  return o
where
  go : List String → Options → Option Lang → Except String Options
  | [], o, _ => pure o
  | a :: rest, o, xl =>
    let next (o : Options) := go rest o xl
    let needArg (k : String → Options) : Except String Options :=
      match rest with
      | v :: rest' => go rest' (k v) xl
      | [] => throw s!"lean-cc: missing argument to '{a}'"
    if a == "-E" then next { o with mode := o.mode.combine .preprocess }
    else if a == "-S" then next { o with mode := o.mode.combine .assemble }
    else if a == "-c" then next { o with mode := o.mode.combine .compile }
    else if a == "-o" then needArg fun v => { o with output := some v }
    else if a.startsWith "-o" && a.length > 2 then next { o with output := some (dropS a 2) }
    else if a == "-x" then
      match rest with
      | v :: rest' => do let l ← langOfX v; go rest' o l
      | [] => throw "lean-cc: missing argument to '-x'"
    else if a.startsWith "-x" && a.length > 2 then do
      let l ← langOfX (dropS a 2); go rest o l
    else if a == "-v" then next { o with verbose := true }
    else if a == "-fsyntax-only" then next { o with syntaxOnly := true }
    else if a == "--version" then next { o with queries := o.queries.push .version }
    else if a == "-dumpversion" then next { o with queries := o.queries.push .dumpversion }
    else if a == "-dumpmachine" then next { o with queries := o.queries.push .dumpmachine }
    else if a.startsWith "-print-file-name=" then
      next { o with queries := o.queries.push (.printFileName (dropS a "-print-file-name=".length)) }
    else if a.startsWith "-print-prog-name=" then
      next { o with queries := o.queries.push (.printProgName (dropS a "-print-prog-name=".length)) }
    else if a.startsWith "--time-report=" then
      next { o with timeReport := some (dropS a "--time-report=".length) }
    else if a == "-fvcc-require-image-check" then next { o with requireImageCheck := true }
    else if a.startsWith "-fvcc-ast-record=" then
      next { o with astRecord := some (dropS a "-fvcc-ast-record=".length) }
    else if a.startsWith "-fvcc-frozen-record=" then
      next { o with frozenRecords := o.frozenRecords.push (dropS a "-fvcc-frozen-record=".length) }
    -- Preprocessor.
    else if cppJoinable.contains a || cppSeparate.contains a then
      needArg fun v => { o with cppArgs := o.cppArgs ++ #[a, v] }
    else if cppJoinable.any (fun p => a.startsWith p && a.length > p.length) then
      next { o with cppArgs := o.cppArgs.push a }
    else if a.startsWith "-Wp," then
      next { o with cppArgs := o.cppArgs.push a,
                    cppFwd := o.cppFwd ++ ((dropS a 4).splitOn ",").toArray.map (·, a) }
    else if a == "-nostdinc" || a == "-undef" || a == "-trigraphs" then
      next { o with cppArgs := o.cppArgs.push a }
    -- Whether external tentative definitions are common symbols, the last
    -- given winning: a frontend option (`LeanCFrontend.Options.fcommon`,
    -- `frontendOptions`), kept with the preprocessor arguments so that the
    -- unit record carries it and the replay compiles under it.
    else if a == "-fcommon" || a == "-fno-common" then
      next { o with cppArgs := o.cppArgs.push a }
    else if a == "-Xpreprocessor" then
      needArg fun v => { o with cppArgs := o.cppArgs ++ #[a, v], cppFwd := o.cppFwd.push (v, s!"-Xpreprocessor {v}") }
    else if a == "-traditional" || a == "-traditional-cpp" || a == "-ansi" then
      throw (rejectMsg a "lean-cc accepts the C99, C11, C17 and C18 dialects and their GNU forms (-std=), not C90 (-ansi) or pre-standard C (-traditional)")
    -- Text of `-E` output only.
    else if ["-dM", "-dD", "-dN", "-dI", "-dU", "-C", "-CC", "-P", "-H"].contains a then
      next { o with cppOutArgs := o.cppOutArgs.push a }
    -- Dependency files.
    else if a == "-M" || a == "-MM" then
      next { o with depArgs := o.depArgs.push a, depsOnly := true }
    else if a == "-MD" || a == "-MMD" || a == "-MP" || a == "-MG" then
      next { o with depArgs := o.depArgs.push a }
    else if a == "-MF" || a == "-MT" || a == "-MQ" then
      needArg fun v => { o with depArgs := o.depArgs ++ #[a, v] }
    else if (a.startsWith "-MF" || a.startsWith "-MT" || a.startsWith "-MQ") && a.length > 3 then
      next { o with depArgs := o.depArgs ++ #[(a.take 3).toString, dropS a 3] }
    else if a == "-pthread" then
      next { o with cppArgs := o.cppArgs.push a, items := o.items.push (.arg a) }
    -- Both the host preprocessor and the link step: sysroot and program prefix.
    else if a == "--sysroot" || a == "-B" then
      needArg fun v =>
        -- An empty prefix stays a separate (empty) word, so that the host
        -- does not take the next option for it.
        let ws := if a == "-B" then (if v.isEmpty then #["-B", ""] else #["-B" ++ v]) else #["--sysroot=" ++ v]
        { o with cppArgs := o.cppArgs ++ ws, items := o.items ++ ws.map .arg, tools := o.tools.push ws }
    else if a.startsWith "--sysroot=" || (a.startsWith "-B" && a.length > 2) then
      next { o with cppArgs := o.cppArgs.push a, items := o.items.push (.arg a), tools := o.tools.push #[a] }
    -- Assembler.
    else if a.startsWith "-Wa," then next { o with asmArgs := o.asmArgs.push a }
    else if a == "-Xassembler" then
      needArg fun v => { o with asmArgs := o.asmArgs ++ #["-Xassembler", v] }
    -- Driver behaviour.
    else if a == "-###" then next { o with dryRun := true }
    else if a == "--verbose" then next { o with verbose := true }
    else if a == "-pipe" then next o
    -- As in GCC 11, a bare `-save-temps` does not override an earlier
    -- `-save-temps=cwd` or `=obj`; either of those overrides any earlier.
    else if a == "-save-temps" then next { o with saveTemps := some (o.saveTemps.getD "dump") }
    else if a == "-save-temps=cwd" then next { o with saveTemps := some "cwd" }
    else if a == "-save-temps=obj" || a == "-save-temps=object" then next { o with saveTemps := some "obj" }
    else if a == "-dumpfullversion" then next { o with queries := o.queries.push .dumpfullversion }
    else if a == "--help" then next { o with queries := o.queries.push .help }
    else if ["-print-search-dirs", "-print-libgcc-file-name", "-print-multi-directory",
             "-print-multi-lib", "-print-multi-os-directory", "-print-multiarch",
             "-print-sysroot", "-print-sysroot-headers-suffix"].contains a then
      next { o with queries := o.queries.push (.printHost a) }
    -- Link.
    else if a == "-shared" then next { o with shared := true }
    else if a == "-symbolic" then
      throw (rejectMsg a whySymbolic)
    else if a == "-static-pie" then
      throw (rejectMsg a whyStaticPie)
    else if a == "-l" || a == "-L" then
      needArg fun v => { o with items := o.items.push (.arg (a ++ v)) }
    else if a.startsWith "-l" || a.startsWith "-L" || a.startsWith "-Wl," then
      next { o with items := o.items.push (.arg a) }
    else if a == "-Xlinker" then
      match rest with
      | v :: rest' => go rest' { o with items := o.items ++ #[.arg "-Xlinker", .arg v] } xl
      | [] => throw s!"lean-cc: missing argument to '{a}'"
    else if a == "-T" || a == "-u" || a == "-z" then
      needArg fun v => { o with items := o.items ++ #[.arg a, .arg v] }
    else if a.startsWith "-fuse-ld=" then
      next { o with items := o.items.push (.arg a), tools := o.tools.push #[a] }
    else if linkWords.contains a || a.startsWith "-flto" then
      next { o with items := o.items.push (.arg a) }
    else if a == "--param" then
      needArg fun v => { o with codegen := { o.codegen with tuning := o.codegen.tuning.push s!"--param={v}" },
                                cppFlags := o.cppFlags.push s!"--param={v}" }
    else if a.startsWith "-std=" then
      let s := dropS a 5
      if knownStd.contains s then next (o.withStd (some s))
      else throw s!"lean-cc: unsupported dialect '{a}'"
    -- The trailing-array level (`Profile.flexArrays`), in the six
    -- spellings `flexArraysOf?` reads, the last one winning. Not forwarded to the host tools (GCC 11 has
    -- no such flag) nor to the frontend; a forwarded `-Wp,` word reaches
    -- `classify`, which refuses it as unknown.
    else if a == "-fstrict-flex-arrays" || a == "-fno-strict-flex-arrays"
        || a.startsWith "-fstrict-flex-arrays=" then
      match flexArraysOf? a with
      | some n => next { o with codegen := { o.codegen with profile := { o.codegen.profile with flexArrays := n } } }
      | none => throw s!"lean-cc: invalid argument to '{a}': the level of -fstrict-flex-arrays= is 0, 1, 2 or 3"
    -- Code generation, warnings and machine flags (`Driver/Flags.lean`).
    else match classify a with
    | .accept f =>
      -- One spelling of each alias, so that a later check sees it
      -- (`--pedantic-errors` is `-pedantic-errors`).
      let a := if a == "--pedantic-errors" then "-pedantic-errors" else if a == "--pedantic" then "-pedantic" else a
      next { o with codegen := f o.codegen, cppFlags := o.cppFlags.push a }
    | .reject msg => throw msg
    | .other =>
    if a == "-" then
      match xl with
      | some l => next { o with items := o.items.push (.input ⟨a, l⟩) }
      | none => next { o with items := o.items.push (.input ⟨a, .c⟩), stdinNoLang := true }
    else if a.startsWith "-" then
      throw s!"lean-cc: unsupported option '{a}' (rejected because it may change semantics)"
    else if xl.isNone && isForeignSource a then
      throw s!"lean-cc: {a}: unsupported source language"
    else
      let lang := xl.getD (langOfPath a)
      next { o with items := o.items.push (.input ⟨a, lang⟩) }

/-- The ranges of C17 Annex D.1: the characters an identifier may hold
beyond the basic ones, written as a universal character name or in UTF-8
(6.4.2.1p3; GCC reads C11 and C17 identifiers by them; C23's UAX #31
rules are not modelled, #187's fourteenth review). -/
def annexDRanges : List (Nat × Nat) :=
  [(0xA8, 0xA8), (0xAA, 0xAA), (0xAD, 0xAD), (0xAF, 0xAF), (0xB2, 0xB5), (0xB7, 0xBA),
   (0xBC, 0xBE), (0xC0, 0xD6), (0xD8, 0xF6), (0xF8, 0xFF), (0x100, 0x167F), (0x1681, 0x180D),
   (0x180F, 0x1FFF), (0x200B, 0x200D), (0x202A, 0x202E), (0x203F, 0x2040), (0x2054, 0x2054),
   (0x2060, 0x206F), (0x2070, 0x218F), (0x2460, 0x24FF), (0x2776, 0x2793), (0x2C00, 0x2DFF),
   (0x2E80, 0x2FFF), (0x3004, 0x3007), (0x3021, 0x302F), (0x3031, 0x303F), (0x3040, 0xD7FF),
   (0xF900, 0xFD3D), (0xFD40, 0xFDCF), (0xFDF0, 0xFE44), (0xFE47, 0xFFFD),
   (0x10000, 0x1FFFD), (0x20000, 0x2FFFD), (0x30000, 0x3FFFD), (0x40000, 0x4FFFD),
   (0x50000, 0x5FFFD), (0x60000, 0x6FFFD), (0x70000, 0x7FFFD), (0x80000, 0x8FFFD),
   (0x90000, 0x9FFFD), (0xA0000, 0xAFFFD), (0xB0000, 0xBFFFD), (0xC0000, 0xCFFFD),
   (0xD0000, 0xDFFFD), (0xE0000, 0xEFFFD)]

/-- Whether code point `n` may appear in an identifier by Annex D.1. -/
def annexD (n : Nat) : Bool := annexDRanges.any fun (lo, hi) => lo ≤ n && n ≤ hi

/-- The ranges of C17 Annex D.2: the characters of Annex D.1 an
identifier may not start with (combining marks; 6.4.2.1p3). -/
def annexD2Ranges : List (Nat × Nat) :=
  [(0x300, 0x36F), (0x1DC0, 0x1DFF), (0x20D0, 0x20FF), (0xFE20, 0xFE2F)]

/-- The value of hexadecimal digits. -/
def hexValue (cs : List Char) : Nat :=
  cs.foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - '0'.toNat
    else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10 else c.toNat - 'A'.toNat + 10)) 0

/-- The universal character names of an identifier replaced by their
characters (C17 6.4.3), as gcc's macro table holds them. -/
def decodeUcns : List Char → List Char
  | '\\' :: 'u' :: a :: b :: c :: d :: rest => Char.ofNat (hexValue [a, b, c, d]) :: decodeUcns rest
  | '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    Char.ofNat (hexValue [a, b, c, d, e, f, g, h]) :: decodeUcns rest
  | c :: rest => c :: decodeUcns rest
  | [] => []

/-- One step of a literal-aware scan in text (`scanLine`, and the
only): the state after `c`
when `c` is not white space nor starts a comment (2 for a string
literal, 3 for a character literal, else 0), whether a preprocessing
number continues (`num`), and whether an identifier or number character
was last (`idc`); `next` is the character after `c`. With `c23`, a `'`
in a number before a digit or a nondigit is C23's digit separator (6.4.8:
`pp-number ' digit`, `pp-number ' nondigit`), not a character constant,
and takes that character with it (no `idc` after it, for `expSign`);
before C23 it begins one (#187's twenty-third, twenty-fifth and
twenty-sixth reviews). A `.` begins a number before a digit, after an
identifier too (`name.1`; #187's twenty-seventh review). An exponent's
sign stays in the number (`1e+5`, 6.4.8: `pp-number e sign`), which the
scans read with `expSign` (#187's twenty-eighth review). -/
def litStep (c23 num idc : Bool) (c : Char) (next : Option Char) : Nat × Bool × Bool :=
  if c == '"' then (2, false, false)
  else if c == '\'' then
    if c23 && num && next.any (fun d => d.isAlphanum || d == '_') then (0, true, false) else (3, false, false)
  else if c.isDigit then (0, num || !idc, true)
  else if c.isAlphanum || c == '_' || c == '$' || c.toNat ≥ 0x80 then (0, num, true)
  else if c == '.' then
    if num || next.any Char.isDigit then (0, true, true) else (0, false, false)
  else (0, false, false)

/-- Whether `c` and the next character are an exponent and its sign in a
preprocessing number (`num`): `e`, `E`, `p` or `P`, then `+` or `-`
(C17 6.4.8), after an identifier or number character (`idc`): the
nondigit after a C23 digit separator is the separator's (`pp-number '
nondigit`; `litStep` gives no `idc` after it), and the sign after it
starts a new token (#187's twenty-ninth review). -/
def expSign (num idc : Bool) (c : Char) (next : Option Char) : Bool :=
  num && idc && (c == 'e' || c == 'E' || c == 'p' || c == 'P') && (next == some '+' || next == some '-')

/-- What `scanLine` finds on a `-U` line. -/
structure LineScan where
  /-- A `/*` comment it does not close. -/
  openComment : Bool := false
  /-- A complete universal character name no identifier may hold. -/
  badUcn : Bool := false

/-- **A literal-aware scan of a `-U` operand**, as gcc reads its
`#undef` line: up to a newline or carriage return outside a comment (in
a literal too, escaped or not; #187's nineteenth, twentieth and
twenty-fourth reviews), and outside `//` comments and string and
character literals (`litStep`, C23's digit separators with `c23`;
#187's twenty-seventh review):

* a `/*` comment it does not close, which gcc refuses ("unterminated
  comment"; #187's eighteenth review);
* a complete universal character name that no identifier may hold
  (outside a literal it can only be in one): one 6.4.3p2 forbids, one
  outside Annex D but `$` (6.4.2.1p3), or one of Annex D.2 that starts
  an identifier (#187's twenty-third, twenty-sixth, twenty-seventh and
  twenty-eighth reviews); and a character of Annex D.2 in UTF-8 that
  starts one. Any other character beyond ASCII in UTF-8 is accepted: one
  outside Annex D is a token of its own, which gcc warns of after the
  name (`LOCAL` then U+00A0; #187's twenty-ninth review). An incomplete UCN is read on character by
  character (`LOCAL\u00\u0041`; #187's twenty-fourth review).

`st` is the state: 0 in text, 1 in a comment, 2 in a string literal, 3
in a character literal. Fuel: the text's length, one character or more
a step. -/
def scanLine (c23 : Bool) (v : String) : LineScan := go (v.length + 1) 0 false false v.toList
where
  digits (k : Nat) (cs : List Char) : Option (Nat × List Char) :=
    let ds := cs.take k
    if ds.length == k && ds.all Char.isHexDigit then some (hexValue ds, cs.drop k) else none
  d2 (n : Nat) : Bool := annexD2Ranges.any fun (lo, hi) => lo ≤ n && n ≤ hi
  go : Nat → Nat → Bool → Bool → List Char → LineScan
  | 0, _, _, _, _ => {}
  | _ + 1, st, _, _, [] => { openComment := st == 1 }
  | k + 1, 0, num, idc, '\\' :: u :: rest =>
    if u == 'u' || u == 'U' then
      match digits (if u == 'u' then 4 else 8) rest with
      | some (n, r) =>
        if !(annexD n || n == 0x24) || (!idc && d2 n) then { badUcn := true }
        else go k 0 num true r
      | none => go k 0 false false (u :: rest)
    else go k 0 false false (u :: rest)
  | k + 1, 0, _, _, '/' :: '*' :: rest => go k 1 false false rest
  | _ + 1, 0, _, _, '/' :: '/' :: _ => {}
  | _ + 1, 0, _, _, '\n' :: _ | _ + 1, 0, _, _, '\r' :: _ => {}
  | k + 1, 0, num, idc, c :: rest =>
    if c == ' ' || c == '\t' || c == '\x0c' || c == '\x0b' then go k 0 false false rest
    else if expSign num idc c rest.head? then go k 0 true true rest.tail
    else if c.toNat ≥ 0x80 && !idc && d2 c.toNat then { badUcn := true }
    else let (st, n, i) := litStep c23 num idc c rest.head?; go k st n i rest
  | k + 1, 1, _, _, '*' :: '/' :: rest => go k 0 false false rest
  | k + 1, 1, _, _, _ :: rest => go k 1 false false rest
  | _ + 1, _, _, _, '\\' :: '\n' :: _ | _ + 1, _, _, _, '\\' :: '\r' :: _ => {}
  | _ + 1, _, _, _, '\n' :: _ | _ + 1, _, _, _, '\r' :: _ => {}
  | k + 1, st, _, _, '\\' :: _ :: rest => go k st false false rest
  | k + 1, st, _, _, c :: rest =>
    go k (if (st == 2 && c == '"') || (st == 3 && c == '\'') then 0 else st) false false rest

/-- `scanLine`'s unterminated comment. -/
def openComment (c23 : Bool) (v : String) : Bool := (scanLine c23 v).openComment

/-- `scanLine`'s universal character name, or UTF-8 character, no
identifier may hold. -/
def badUcn (c23 : Bool) (v : String) : Bool := (scanLine c23 v).badUcn

/-- The text of `v` after its leading white space (blanks, tabs, form
feeds, vertical tabs) and `/* */` comments, which are white space too
(C17 5.1.1.2p1, phase 3). -/
def skipBlanks (v : String) : List Char := go v.length v.toList
where
  skip : Nat → List Char → List Char
  | 0, cs => cs
  | k + 1, c :: cs => if c == ' ' || c == '\t' || c == '\x0c' || c == '\x0b' then skip k cs else c :: cs
  | _, [] => []
  go : Nat → List Char → List Char
  | 0, cs => cs
  | k + 1, cs =>
    match skip cs.length cs with
    | '/' :: '*' :: rest => go k (comment rest)
    | cs' => cs'
  comment : List Char → List Char
  | '*' :: '/' :: rest => rest
  | _ :: rest => comment rest
  | [] => []

/-- The macro name of a `-D` or `-U` operand as GCC's `#define` or
`#undef` line reads it: the identifier after any white space (blanks,
tabs, form feeds, vertical tabs) and `/* */` comments, which are white
space too (C17 5.1.1.2p1, phase 3; `-D '/**/__PIE__=1'`, #187's eighth
and ninth reviews); its replacement text is not read
(`-DSELECT_PIE=__PIE__` names `SELECT_PIE`, #187's tenth review). The
frontend undefines the name `-U` gives, as gcc does (#187's twelfth
review). -/
def macroOperandName (v : String) : String :=
  let cs := skipBlanks v
  let id := ident cs
  -- An identifier does not start with a digit, nor with a character of
  -- Annex D.2 (6.4.2.1p2 and p3; #187's seventeenth review): then the
  -- operand names no macro, as gcc reads it.
  let first : Option Nat := match id with
    | '\\' :: 'u' :: a :: b :: c :: d :: _ => some (hexValue [a, b, c, d])
    | '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: _ => some (hexValue [a, b, c, d, e, f, g, h])
    | c :: _ => some c.toNat
    | [] => none
  if first.any fun n => ('0'.toNat ≤ n && n ≤ '9'.toNat) || annexD2Ranges.any fun (lo, hi) => lo ≤ n && n ≤ hi then "" else
  -- A name that a complete but invalid universal character name ends
  -- (`__PIE__\u00A0`) names no macro: gcc refuses it (#187's fifteenth
  -- review). An incomplete one (`__PIE__\u00`, fewer hexadecimal digits
  -- than 6.4.3 requires) is no UCN: the name ends before it, as gcc
  -- reads it (#187's sixteenth review).
  match cs.drop id.length with
  | '\\' :: 'u' :: a :: b :: c :: d :: _ =>
    if [a, b, c, d].all Char.isHexDigit then "" else String.ofList id
  | '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: _ =>
    if [a, b, c, d, e, f, g, h].all Char.isHexDigit then "" else String.ofList id
  | _ => String.ofList id
where
  /-- The identifier at the start, C17 6.4.2.1: letters, digits, `_`,
  GCC's `$`, and the characters of Annex D.1 (`annexD`), in UTF-8 or as
  universal character names `\uXXXX` and `\UXXXXXXXX` (6.4.3), as
  written (#187's thirteenth and fourteenth reviews). -/
  ident : List Char → List Char
  | '\\' :: 'u' :: a :: b :: c :: d :: rest =>
    if [a, b, c, d].all Char.isHexDigit && ucnOk (hexValue [a, b, c, d]) then
      '\\' :: 'u' :: a :: b :: c :: d :: ident rest else []
  | '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    if [a, b, c, d, e, f, g, h].all Char.isHexDigit && ucnOk (hexValue [a, b, c, d, e, f, g, h]) then
      '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: ident rest else []
  | c :: rest =>
    if c.isAlphanum || c == '_' || c == '$' || annexD c.toNat then c :: ident rest else []
  | [] => []
  /-- A UCN in an identifier: of Annex D, or `\u0024`, GCC's `$` (6.4.3p2
  allows it; #187's fifteenth review). -/
  ucnOk (n : Nat) : Bool := annexD n || n == 0x24

end Driver
