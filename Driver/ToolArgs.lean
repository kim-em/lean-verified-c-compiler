/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Flags

/-!
# The arguments of the host tools, read with their operands

`lean-cc` hands options to the host preprocessor (`-Wp,…`,
`-Xpreprocessor`), assembler (`-Wa,…`, `-Xassembler`) and linker
(`-Wl,…`, `-Xlinker`), and reads the command lines gcc itself plans
(`gcc -###`) to find every file a step writes. All of these are read with
one operand-aware model: a table of each tool's options and their arity
(`Arity`), and one parser (`parseArgs`) that consumes an option's operand
together with the option, separate or joined, so that an operand is never
taken for an option (`-MT -MF` names the target `-MF`) and an option is
never missed in a joined spelling (`-MFfile`, `--MD=file`).

The tables have two uses:
* **forwarded** words (the user's `-Wp,`/`-Wa,`/`-Wl,` words) are
  validated: a word the model cannot classify is refused, not guessed; so
  are forwarded response files (`@file`), which the tool would expand
  after the driver's checks, and options that change the target;
* **planned** command lines (from `gcc -###`) are read for the files they
  write (`Spec.writes`); there an unknown word is a flag, because every
  word in them comes from options the driver has already validated.
-/

namespace Driver

/-- How an option takes its operand. -/
inductive Arity where
  /-- No operand. -/
  | flag
  /-- The next word (`-MD FILE`). -/
  | sep
  /-- The next word, or joined to the name (`-MF FILE`, `-MFFILE`). -/
  | sepOrJoined
  /-- Joined only (`-lNAME`); the name alone takes the next word too. -/
  | joined
  /-- `--name=VALUE` only. -/
  | eq
  /-- The next word, or after `=` (`--MD FILE`, `--MD=FILE`). -/
  | sepOrEq
  /-- No operand, or one after `=` (`--build-id`, `--build-id=sha1`). -/
  | flagOrEq
  deriving Repr, BEq, Inhabited

/-- One option of a tool. -/
structure Spec where
  name : String
  arity : Arity
  /-- The operand is a file the tool writes. -/
  writes : Bool := false
  /-- The operand is a file the tool reads (a linker script, a version
  script), not a name of another kind (a symbol, an address, a library
  to search for). Issue #19: `-Wl,-e,main -o main` names no file read. -/
  reads : Bool := false
  /-- May the user forward it? (`-o` given to the assembler or linker
  behind gcc's back, for example, may not.) -/
  forward : Bool := true
  /-- The destination it sets, for an option that `writes`: of the options
  setting one destination, the last one given wins (`-MD x.d -MF y.d`
  writes only `y.d`). Empty: the option's own name. -/
  slot : String := ""
  deriving Repr, Inhabited

/-- An option without an operand (also how an unknown word of a planned
command line is read). -/
def Spec.flagOf (name : String) : Spec := { name, arity := .flag }

/-- The destination an option sets (`Spec.slot`). -/
def Spec.slotName (s : Spec) : String := if s.slot.isEmpty then s.name else s.slot

/-- One argument as the tool reads it. `words` are the command-line words
it was made of. -/
inductive Arg where
  | opt (spec : Spec) (value : Option String) (words : List String)
  | operand (w : String)
  deriving Repr, Inhabited

def Arg.name? : Arg → Option String
  | .opt s _ _ => some s.name
  | .operand _ => none

def Arg.value? : Arg → Option String
  | .opt _ v _ => v
  | .operand _ => none

/-- The words of an argument, as given. -/
def Arg.words : Arg → List String
  | .opt _ _ ws => ws
  | .operand w => [w]

private def drop'' (s : String) (n : Nat) : String := (s.drop n).toString

/-- A long option of a tool that reads long options with one dash or two
(`getopt_long_only`: GNU `as` and `ld`): both spellings. -/
def long (name : String) (arity : Arity) (writes : Bool := false) (forward : Bool := true)
    (slot : String := "") : List Spec :=
  [{ name := "-" ++ name, arity, writes, forward, slot }, { name := "--" ++ name, arity, writes, forward, slot }]

/-- A long option that GNU ld reads with two dashes only: with one dash it
reads the word as a single-letter option with its operand joined
(`-omagic` is `-o magic`, `-library` is `-l ibrary`). -/
def long2 (name : String) (arity : Arity) (writes : Bool := false) (forward : Bool := true)
    (slot : String := "") : List Spec :=
  [{ name := "--" ++ name, arity, writes, forward, slot }]

/-- What to do with a word that no spec classifies. -/
inductive Unknown where
  /-- Refuse it (a forwarded position). -/
  | refuse
  /-- Take it as a flag (a command line gcc planned from validated options). -/
  | asFlag
  deriving BEq

/-- Read `ws` with `table`. An operand-taking option at the very end takes
no operand (gcc places further words after a forwarded one). Exact names
win over joined spellings, and a longer joined name over a shorter. `pre`
classifies a word before the table (special cases of a tool), returning
the argument and how many words it took. -/
def parseArgs (table : List Spec) (unknown : Unknown)
    (pre : String → List String → Option (Except String (Arg × Nat)) := fun _ _ => none)
    (ws : List String) : Except String (List Arg) :=
  go ws.length ws
where
  go : Nat → List String → Except String (List Arg)
  | 0, _ => pure []
  | _, [] => pure []
  | n + 1, w :: rest => do
    if let some r := pre w rest then
      let (a, k) ← r
      return a :: (← go n (rest.drop (k - 1)))
    if !w.startsWith "-" || w == "-" then return .operand w :: (← go n rest)
    match table.find? (·.name == w) with
    | some s =>
      match s.arity with
      | .sep | .sepOrJoined | .sepOrEq | .joined =>
        match rest with
        | v :: rest' => return .opt s (some v) [w, v] :: (← go n rest')
        | [] => return [.opt s none [w]]
      | _ => return .opt s none [w] :: (← go n rest)
    | none =>
      let joinedSpecs := table.filter fun s =>
        (s.arity == .sepOrJoined || s.arity == .joined) && w.startsWith s.name
      let eqSpecs := table.filter fun s =>
        (s.arity == .eq || s.arity == .sepOrEq || s.arity == .flagOrEq) && w.startsWith (s.name ++ "=")
      let best (l : List Spec) := l.foldl (fun (b : Option Spec) s =>
        match b with | some b => if s.name.length > b.name.length then some s else some b | none => some s) none
      match best eqSpecs, best joinedSpecs with
      | some s, _ => return .opt s (some (drop'' w (s.name.length + 1))) [w] :: (← go n rest)
      | none, some s => return .opt s (some (drop'' w s.name.length)) [w] :: (← go n rest)
      | none, none =>
        if unknown == .refuse then throw w
        return .opt (.flagOf w) none [w] :: (← go n rest)

/-! ## The preprocessor (`cc1 -E`) -/

/-- The preprocessor's options taking an operand, as `cc1` reads them. -/
def cppTable : List Spec :=
  (["-D", "-U", "-I", "-A", "-MT", "-MQ", "-isystem", "-iquote", "-idirafter", "-iprefix",
    "-iwithprefix", "-iwithprefixbefore", "-isysroot", "-imultilib", "-imultiarch"].map
      ({ name := ·, arity := .sepOrJoined })) ++
  -- One dependency file: the last of `-MD FILE`, `-MMD FILE` and `-MF FILE`.
  [{ name := "-MF", arity := .sepOrJoined, writes := true, slot := "deps" },
   { name := "-MD", arity := .sep, writes := true, slot := "deps" },
   { name := "-MMD", arity := .sep, writes := true, slot := "deps" },
   { name := "-o", arity := .sepOrJoined, writes := true, forward := false }] ++
  (["-include", "-imacros"].map ({ name := ·, arity := .sep })) ++
  -- Generated by gcc only.
  (["-dumpbase", "-dumpbase-ext", "-dumpdir", "-auxbase", "-auxbase-strip", "--param"].map
      ({ name := ·, arity := .sep, forward := false })) ++
  (["-M", "-MM", "-MG", "-MP", "-P", "-C", "-CC", "-H", "-dM", "-dD", "-dN", "-dI", "-dU",
    "-nostdinc", "-undef", "-trigraphs"].map Spec.flagOf) ++
  (["-E", "-quiet", "-lang-asm", "-fpch-preprocess"].map ({ name := ·, arity := .flag, forward := false }))

/-- Read the words forwarded to the preprocessor (`-Wp,`, `-Xpreprocessor`).
Besides the preprocessor's own options, the single-word flags of the
catalogue (`-f…`, `-m…`, `-W…`, `-O…`, `-std=`) are judged as on the
command line: so `-Xpreprocessor -m32` is refused like `-m32`. Anything
else, and a response file, is refused. `src` gives, for each word, the
argument it came from. -/
def parseCppForwarded (ws : List (String × String)) : Except String (List Arg) := do
  let srcOf (w : String) := ((ws.find? (·.1 == w)).map (·.2)).getD w
  for (w, src) in ws do
    if w.startsWith "@" then
      throw (rejectMsg src "a response file forwarded to a host tool would be read after lean-cc's checks")
  let pre (w : String) (_ : List String) : Option (Except String (Arg × Nat)) :=
    if w.startsWith "-std=" then some (pure (.opt (.flagOf w) none [w], 1))
    else if (cppTable.any fun s => s.name == w || ((s.arity == .sepOrJoined) && w.startsWith s.name)) then none
    else match classify w with
      | .accept _ => some (pure (.opt (.flagOf w) none [w], 1))
      | .reject msg => some (throw (msg.replace s!"'{w}'" s!"'{srcOf w}'"))
      | .other => none
  match parseArgs (cppTable.filter (·.forward)) .refuse pre (ws.map (·.1)) with
  | .ok as => pure as
  | .error w =>
    if w.startsWith "lean-cc: " then throw w
    else throw s!"lean-cc: unsupported option '{w}' forwarded to the preprocessor in '{srcOf w}' (rejected because it may change semantics)"

/-! ## The assembler (GNU `as`) -/

/-- Could GNU `as` read this option as a switch of target or ABI? Its option
parser is `getopt_long_only`, so a long option may have one dash or two
and be abbreviated: any non-empty prefix of `32`, `x32` or `64` (`-3`,
`--x`, `-64`, …) selects an ELF class. All are refused, `--64` included:
the target is fixed, so the assembler is never asked to choose one. Asked
of the words at option positions only (`parseAsmForwarded`): in
`-I --32`, `--32` is the include directory. -/
def asmChangesTarget (w : String) : Bool :=
  let name := if w.startsWith "--" then drop'' w 2 else if w.startsWith "-" then drop'' w 1 else ""
  !name.isEmpty && ("32".startsWith name || "x32".startsWith name || "64".startsWith name)

/-- The options of GNU `as` 2.41 (x86-64 ELF), every one `as --help` lists,
with their arity, as it reads them (`getopt_long_only`: a long option has
one dash or two; one that takes an operand takes the next word, or one
after `=`). Each entry is checked against the host's assembler by
`tests/driver/tooltables.sh`. The target switches (`--32`, `--64`,
`--x32`) are not here: they are refused (`asmChangesTarget`). The listing
options (`-a…`) are read by `asListing`. -/
def asTable : List Spec :=
  (["alternate", "nocompress-debug-sections", "dump-config", "execstack", "noexecstack",
    "sectname-subst", "gsframe", "gen-debug", "gstabs", "gstabs+", "gdwarf-2", "gdwarf-3",
    "gdwarf-4", "gdwarf-5", "gdwarf2", "gdwarf-sections", "help", "target-help", "keep-locals",
    "mri", "nocpp", "no-pad-sections", "reduce-memory-overheads", "statistics",
    "strip-local-absolute", "traditional-format", "version", "no-warn", "warn",
    "fatal-warnings", "divide", "msse2avx", "muse-unaligned-vector-move", "mindex-reg",
    "mnaked-reg", "madd-bnd-prefix", "mshared", "mbranches-within-32B-boundaries", "mamd64",
    "mintel64"].flatMap (long · .flag)) ++
  (["debug-prefix-map", "defsym", "size-check", "elf-stt-common",
    "generate-missing-build-notes", "gdwarf-cie-version", "hash-size", "multibyte-handling",
    "listing-lhs-width", "listing-lhs-width2", "listing-rhs-width", "listing-cont-lines",
    "march", "mtune", "msse-check", "moperand-check", "mavxscalar", "mvexwig", "mevexlig",
    "mevexwig", "mevexrcig", "mmnemonic", "msyntax", "mx86-used-note", "momit-lock-prefix",
    "mfence-as-lock-add", "mrelax-relocations", "malign-branch-boundary", "malign-branch",
    "malign-branch-prefix-size", "mlfence-after-load", "mlfence-before-indirect-branch",
    "mlfence-before-ret"].flatMap (long · .sepOrEq)) ++
  long "compress-debug-sections" .flagOrEq ++
  long "MD" .sepOrEq (writes := true) (slot := "deps") ++
  (["-D", "-f", "-g", "-J", "-L", "-M", "-R", "-W", "-Z", "-v", "-V", "-w", "-X", "-k",
    "-n", "-q", "-s", "-O", "-O0", "-O1", "-O2", "-Os"].map Spec.flagOf) ++
  [{ name := "-I", arity := .sepOrJoined }, { name := "-Q", arity := .sepOrJoined },
   { name := "-o", arity := .sepOrJoined, writes := true, forward := false }]

/-- The assembler's listing options, `-a[cdghlmns]*[=FILE]`: the argument,
with the file it writes if any (the last `=FILE` wins). -/
def asListing (w : String) : Option Arg :=
  if !w.startsWith "-a" || w.startsWith "--" then none else
    let body := drop'' w 2
    let (letters, file) := match body.splitOn "=" with
      | [l] => (l, none)
      | l :: rest => (l, some ("=".intercalate rest))
      | [] => ("", none)
    if letters.toList.all fun c => "cdghlmns".toList.contains c then
      some (.opt { name := "-a", arity := .flag, writes := file.isSome, slot := "listing" } file [w])
    else none

/-- The special cases of `as`'s words, in a planned command line. -/
def asPre (w : String) (_ : List String) : Option (Except String (Arg × Nat)) :=
  (asListing w).map fun a => pure (a, 1)

/-- The assembler's options that print and exit without assembling. -/
def asInfoOnly : List String :=
  ["help", "target-help", "version", "dump-config"].flatMap fun n => ["-" ++ n, "--" ++ n]

/-- Read the words forwarded to the assembler (`-Wa,`, `-Xassembler`),
with the argument each came from: a target switch (at an option position:
an operand is not an option), a response file and any word the model does
not classify are refused. -/
def parseAsmForwarded (ws : List (String × String)) : Except String (List Arg) := do
  let srcOf (w : String) := ((ws.find? (·.1 == w)).map (·.2)).getD w
  for (w, src) in ws do
    if w.startsWith "@" then
      throw (rejectMsg src "a response file forwarded to a host tool would be read after lean-cc's checks")
  let pre (w : String) (rest : List String) : Option (Except String (Arg × Nat)) :=
    if asmChangesTarget w then some (throw (rejectMsg (srcOf w) whyAbi)) else asPre w rest
  match parseArgs (asTable.filter (·.forward)) .refuse pre (ws.map (·.1)) with
  | .ok as => pure as
  | .error w =>
    if w.startsWith "lean-cc: " then throw w
    else throw s!"lean-cc: unsupported assembler option '{w}' in '{srcOf w}' (rejected because it may change semantics)"

/-- Issue #19: an assembler option of `asInfoOnly` among the forwarded
words `ws`, refused when the build assembles (`Driver.parse`): the
assembler would print and exit without assembling, so the build's steps
(and its pre-pass for the files the assembler reads) would not produce
the outputs they plan. -/
def asInfoOnlyRefusal (ws : List (String × String)) : Except String Unit := do
  let srcOf (w : String) : String := ((ws.find? (·.1 == w)).map (·.2)).getD w
  match parseAsmForwarded ws with
  | .ok as =>
    if let some (.opt s _ (w :: _)) := as.find? fun a => (asInfoOnly.contains (a.name?.getD "")) then
      throw (rejectMsg (srcOf w) s!"'{s.name}' makes the assembler print and exit without assembling")
  | .error _ => pure ()

/-! ## The linker (GNU `ld`) -/

/-- GNU ld reads long options with one dash or two, and accepts any
unambiguous abbreviation (its option parser is `getopt_long_only`). The
spellings it reads as a request for a shared object: any abbreviation of
`shared` from `sh` on, or of `Bshareable` from `Bsh` on (`-s` alone is
`--strip-all`, `-B` and `-Bs` are ambiguous). -/
def ldAsksShared (w : String) : Bool :=
  let name := if w.startsWith "--" then drop'' w 2 else if w.startsWith "-" then drop'' w 1 else ""
  (name.length ≥ 2 && "shared".startsWith name) || (name.length ≥ 3 && "Bshareable".startsWith name)

/-- `strtoul`'s numbers, as GNU ld reads `-G`'s size: an optional sign,
then decimal digits, or `0x`/`0X` and hexadecimal digits. -/
def isLdNumber (s : String) : Bool :=
  let t := if s.startsWith "-" || s.startsWith "+" then drop'' s 1 else s
  if t.startsWith "0x" || t.startsWith "0X" then
    let h := drop'' t 2
    !h.isEmpty && h.toList.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
  else !t.isEmpty && t.toList.all Char.isDigit

/-- A size ld reads from the word after a separate `-G`: unsigned, as
measured (`-G +8` is a shared request and an input `+8`, `-G+8` a size;
Codex round 16 on PR #155). -/
def isLdSepNumber (s : String) : Bool := !(s.startsWith "-" || s.startsWith "+") && isLdNumber s

/-- GNU ld's single-letter options taking an operand, the next word or
joined (`-lm`, `-znow`, `-O1`). -/
def ldShortOperand : List String :=
  ["a", "A", "b", "c", "e", "h", "I", "l", "L", "m", "o", "O", "P", "R", "T", "u", "y", "Y", "z"]

/-- GNU ld's single-letter options without an operand. -/
def ldShortFlags : List String :=
  ["d", "E", "g", "i", "M", "n", "N", "q", "r", "s", "S", "t", "v", "V", "w", "x", "X", "(", ")"]

/-- GNU ld's long options taking an operand (the next word, or after
`=`), read with one dash or two. -/
def ldLongOperand : List String :=
  ["dependency-file", "entry", "gpsize", "soname", "dynamic-linker", "sysroot", "plugin",
   "plugin-opt", "just-symbols", "remap-inputs-file", "remap-inputs", "script",
   "default-script", "dT", "undefined", "require-defined", "trace-symbol", "assert", "defsym",
   "fini", "init", "Map", "retain-symbols-file", "rpath", "rpath-link", "sort-section",
   "section-ordering-file", "spare-dynamic-tags", "task-link", "section-start", "Tbss",
   "Tdata", "Ttext", "Ttext-segment", "Trodata-segment", "Tldata-segment",
   "unresolved-symbols", "version-script", "version-exports-section", "dynamic-list",
   "wrap", "ignore-unresolved-symbol", "error-handling-script", "orphan-handling",
   "ctf-share-types", "hash-size", "audit", "depaudit", "exclude-libs", "hash-style",
   "compress-debug-sections", "fuse-ld"]

/-- GNU ld's long options taking an operand that it reads with two dashes
only: with one dash, ld takes them for a single-letter option with its
operand joined (`-library` is `-l ibrary`, `-mri-script` selects the
emulation `ri-script`). `-format` is `--format` for ld 2.41 but `-f ormat`
for ld 2.42, so only `--format` is read (and `-format` is refused). -/
def ldLongOperand2 : List String :=
  ["format", "mri-script", "library", "library-path", "export-dynamic-symbol",
   "export-dynamic-symbol-list", "max-cache-size"]

/-- GNU ld's long options with an optional operand after `=`. -/
def ldLongOptional : List String :=
  ["unique", "demangle", "sort-common", "split-by-file", "split-by-reloc", "verbose", "build-id",
   "package-metadata"]

/-- GNU ld's long options without an operand: every one `ld --help` lists
for the host's ELF x86-64 emulation, but the requests for a shared object
(refused), `--force-exe-suffix` (read on its own: it writes a second
output) and those this linker refuses in every link lean-cc allows:
`-EB` (big-endian objects, a change of target, which ld 2.42 ignores
with a warning, and lean-cc refuses) and `--no-define-common` (only with
`-shared`), like `-f`/`--auxiliary` and `-F`/`--filter`; and `-A`'s long
spelling `--architecture`, which ld 2.41 refuses as ambiguous with either
dash. The options of the PE emulations (`--dll`, `--image-base`, …) are
not options of the ELF link either. -/
def ldLongFlags : List String :=
  ["force-group-allocation", "export-dynamic", "no-export-dynamic",
   "enable-non-contiguous-regions", "enable-non-contiguous-regions-warnings",
   "disable-linker-version", "enable-linker-version", "EL", "dc", "dp",
   "no-dynamic-linker", "print-map", "nmagic", "flto", "no-map-whole-files", "Qy", "emit-relocs", "relocatable", "strip-all", "strip-debug",
   "strip-discarded", "no-strip-discarded", "trace", "Ur", "version", "discard-all",
   "discard-locals", "discard-none", "start-group", "end-group", "accept-unknown-input-arch",
   "no-accept-unknown-input-arch", "as-needed", "no-as-needed", "Bdynamic", "dy",
   "call_shared", "Bstatic", "dn", "non_shared", "static", "Bno-symbolic", "Bsymbolic",
   "Bsymbolic-functions", "check-sections", "no-check-sections", "copy-dt-needed-entries",
   "no-copy-dt-needed-entries", "cref", "disable-multiple-abs-defs", "embedded-relocs",
   "fatal-warnings", "no-fatal-warnings", "gc-sections", "no-gc-sections",
   "print-gc-sections", "no-print-gc-sections", "gc-keep-exported", "help", "no-demangle", "no-keep-memory", "no-undefined", "no-warnings",
   "allow-shlib-undefined", "no-allow-shlib-undefined", "allow-multiple-definition",
   "no-undefined-version", "default-symver", "default-imported-symver",
   "no-warn-mismatch", "no-warn-search-mismatch", "whole-archive", "no-whole-archive",
   "noinhibit-exec", "nostdlib", "print-output-format", "print-sysroot", "qmagic",
   "reduce-memory-overheads", "relax", "no-relax", "pie", "pic-executable", "no-pie", "stats",
   "target-help", "traditional-format", "dynamic-list-data", "dynamic-list-cpp-new",
   "dynamic-list-cpp-typeinfo", "warn-common", "warn-constructors", "error-execstack",
   "no-error-execstack", "warn-execstack-objects", "warn-execstack", "no-warn-execstack",
   "error-rwx-segments", "no-error-rwx-segments", "warn-rwx-segments",
   "no-warn-rwx-segments", "warn-multiple-gp", "warn-once", "warn-section-align",
   "warn-textrel", "warn-alternate-em", "warn-unresolved-symbols", "error-unresolved-symbols",
   "push-state", "pop-state", "print-memory-usage", "print-map-discarded",
   "no-print-map-discarded", "print-map-locals", "no-print-map-locals", "ctf-variables",
   "no-ctf-variables", "no-ld-generated-unwind-info", "Bgroup",
   "disable-new-dtags", "enable-new-dtags", "eh-frame-hdr", "no-eh-frame-hdr",
   -- Old spellings of `--copy-dt-needed-entries` and its negation, still read.
   "add-needed", "no-add-needed"]

/-- GNU ld's long options without an operand that it reads with two dashes
only (as `ldLongOperand2`: `-undefined-version` is `-u ndefined-version`;
`-no-omagic` is refused as ambiguous). -/
def ldLongFlags2 : List String :=
  ["map-whole-files", "ld-generated-unwind-info", "no-omagic", "undefined-version"]

/-- GNU ld's options whose operand is a file it reads (`Spec.reads`): the
linker scripts (`-T`, `--script`, `-dT`, `--default-script`, `-c`,
`--mri-script`), `-R`/`--just-symbols` (a file of symbols; as a directory,
an rpath, which reads nothing), and the version, dynamic, symbol-list,
remapping, ordering and error-handling files, and the plugin gcc names
(`-plugin`, which a user cannot forward; Codex round 14 on PR #155). -/
def ldReadOperands : List String :=
  ["-T", "-R", "-c"] ++
  (["script", "default-script", "dT", "just-symbols", "remap-inputs-file", "retain-symbols-file",
    "section-ordering-file", "version-script", "dynamic-list", "error-handling-script"].flatMap
    fun n => ["-" ++ n, "--" ++ n]) ++
  ["--mri-script", "--export-dynamic-symbol-list", "-plugin", "--plugin"]

/-- GNU ld's table. The output (`-o`, `--output`), the plugin and its
options come from gcc only. ld's options beginning with `o` have two
dashes only (`-omagic` is `-o magic`). Each entry is checked against the
host's linker by `tests/driver/tooltables.sh`. The options of
`ldReadOperands` read their operand (`Spec.reads`). -/
def ldTable : List Spec := ldTableAll.map fun s => { s with reads := ldReadOperands.contains s.name }
where ldTableAll : List Spec :=
  let writes : List (String × String) :=
    [("Map", "map"), ("dependency-file", "deps"), ("out-implib", "implib")]
  let fwd (n : String) := n != "plugin" && n != "plugin-opt"
  (ldShortOperand.map fun n =>
    if n == "o" then { name := "-o", arity := .sepOrJoined, writes := true, forward := false, slot := "o" }
    else { name := "-" ++ n, arity := .sepOrJoined }) ++
  ldShortFlags.map (Spec.flagOf ∘ ("-" ++ ·)) ++
  (ldLongOperand.flatMap fun n =>
    match writes.lookup n with
    | some slot => long n .sepOrEq true (fwd n) slot
    | none => long n .sepOrEq false (fwd n)) ++
  ldLongOperand2.flatMap (long2 · .sepOrEq) ++ ldLongFlags2.flatMap (long2 · .flag) ++
  -- `--flto-partition` takes the next word as its operand, `-flto-partition`
  -- only a joined one, as measured (Codex round 14 on PR #155).
  [{ name := "-flto-partition", arity := .eq }, { name := "--flto-partition", arity := .sepOrEq }] ++
  long2 "output" .sepOrEq true false "o" ++ long2 "oformat" .sepOrEq ++
  long2 "out-implib" .sepOrEq true true "implib" ++ long2 "omagic" .flag ++
  ldLongOptional.flatMap (long · .flagOrEq) ++
  ldLongFlags.flatMap (long · .flag) ++
  long "force-exe-suffix" .flag

/-- The special case of ld's `-G`: a size from the next word if that is a
number (decimal or hexadecimal), else a request for a shared object;
joined (`-G0x10`), the size must be a number. A shared request is
`Except.error`. -/
def ldPre (w : String) (rest : List String) : Option (Except String (Arg × Nat)) :=
  if ldAsksShared w then some (throw w)
  else if w == "-G" then
    match rest with
    | v :: _ => if isLdSepNumber v then some (pure (.opt { name := "-G", arity := .sep } (some v) [w, v], 2))
                else some (throw w)
    | [] => some (throw w)
  else if w.startsWith "-G" && !w.startsWith "--" then
    if isLdNumber (drop'' w 2) then some (pure (.opt { name := "-G", arity := .sep } (some (drop'' w 2)) [w], 1))
    else some (throw w)
  else none

/-- ld's `-G` with a size, as `ldPre` reads it (a number from the next word,
or joined), for reading a command gcc plans (`Tool.parse`), whose other
words are ld's own; a `-G` without a size is left to the table. -/
def ldSizePre (w : String) (rest : List String) : Option (Except String (Arg × Nat)) :=
  if w == "-G" then
    match rest with
    | v :: _ => if isLdSepNumber v then some (pure (.opt { name := "-G", arity := .sep } (some v) [w, v], 2)) else none
    | [] => none
  else if w.startsWith "-G" && !w.startsWith "--" && isLdNumber (drop'' w 2) then
    some (pure (.opt { name := "-G", arity := .sep } (some (drop'' w 2)) [w], 1))
  else none

/-- Whether gcc's collect2 removes the word `w` before it runs ld (as
measured with GCC 11: those starting `-flto`, `-fno-lto` or `-fuse-ld=`,
and `-debug`). -/
def collect2Drops (w : String) : Bool :=
  w.startsWith "-flto" || w.startsWith "-fno-lto" || w.startsWith "-fuse-ld=" || w == "-debug"

/-- Read the words the linker sees from the link items (the user's
forwarded words, in gcc's order, with the argument each came from): a
request for a shared object, a response file and any word the model does
not classify are refused. -/
def parseLdForwarded (ws : List (String × String)) : Except String (List Arg) := do
  let srcOf (w : String) := ((ws.find? (·.1 == w)).map (·.2)).getD w
  for (w, src) in ws do
    if w.startsWith "@" then
      throw (rejectMsg src "a response file forwarded to a host tool would be read after lean-cc's checks")
  -- gcc's collect2 removes some words before it runs ld (as measured with
  -- GCC 11: those starting `-flto`, `-fno-lto` or `-fuse-ld=`, and
  -- `-debug`), so the words after one bind otherwise than gcc's plan shows
  -- (Codex rounds 15 and 16 on PR #155: `-Wl,-e,-flto,-e,layout.ld` reads
  -- layout.ld).
  for (w, src) in ws do
    if collect2Drops w then
      throw (rejectMsg src s!"gcc's collect2 removes the linker word '{w}', so the words after it would reach ld otherwise than lean-cc reads them")
  match parseArgs (ldTable.filter (·.forward)) .refuse ldPre (ws.map (·.1)) with
  | .ok as => pure as
  | .error w =>
    if ldAsksShared w || w.startsWith "-G" then throw (rejectMsg (srcOf w) whyPic)
    else throw s!"lean-cc: unsupported linker option '{w}' in '{srcOf w}' (rejected because it may change semantics)"

/-! ## The gcc driver -/

/-- The gcc driver's options with an operand, as the steps lean-cc
composes use them, and its dependency options (where `-MD` and `-MMD` are
flags, unlike `cc1`'s). -/
def driverTable : List Spec :=
  [{ name := "-o", arity := .sepOrJoined, writes := true },
   { name := "-MF", arity := .sepOrJoined, writes := true },
   { name := "-MT", arity := .sepOrJoined }, { name := "-MQ", arity := .sepOrJoined }] ++
  (["-x", "-include", "-imacros", "-Xpreprocessor", "-Xassembler", "-Xlinker", "-T", "-u", "-z",
    "--param"].map ({ name := ·, arity := .sep })) ++
  (["-I", "-D", "-U", "-B", "-L", "-l", "-isystem", "-iquote", "-idirafter", "-iprefix",
    "-iwithprefix", "-iwithprefixbefore", "-isysroot", "-imultilib"].map ({ name := ·, arity := .sepOrJoined })) ++
  (["-M", "-MM", "-MD", "-MMD", "-MP", "-MG"].map Spec.flagOf)

/-- Of the options that write, the last one of each destination
(`Spec.slot`), with its operand: `-MD x.d -MF y.d` writes only `y.d`. -/
def effectiveWrites (as : List Arg) : List (Spec × String) :=
  lastOfEach (as.filterMap fun | .opt s (some v) _ => if s.writes then some (s, v) else none | _ => none)
where
  lastOfEach : List (Spec × String) → List (Spec × String)
  | [] => []
  | (s, v) :: rest =>
    if rest.any (·.1.slotName == s.slotName) then lastOfEach rest else (s, v) :: lastOfEach rest

/-- The files a gcc command line composed by lean-cc names as outputs
(`-o`, `-MF`, the last of each), read with `driverTable`. -/
def driverWrites (args : List String) : List String :=
  match parseArgs driverTable .asFlag (fun _ _ => none) args with
  | .ok as => (effectiveWrites as).map (·.2)
  | .error _ => []

/-! ## Command lines planned by gcc -/

/-- The host programs whose command lines gcc plans (`gcc -###`). -/
inductive Tool where
  /-- `cc1`, preprocessing. -/
  | cpp
  /-- GNU `as`. -/
  | as
  /-- `collect2`, which runs GNU `ld` with its own arguments. -/
  | ld
  deriving Repr, BEq, Inhabited

/-- A file a planned command writes. -/
inductive Dest where
  | file (path : String)
  /-- GNU ld's `-Map` operand, with the link's output: where the map goes
  depends on the operand naming a directory (`ldMapFile`). -/
  | ldMap (operand output : String)
  deriving Repr, BEq, Inhabited

/-- Where GNU ld (2.41) writes the map of `-Map M` for the output `out`,
given whether `M` names a directory: nowhere for `-` (standard output);
with a `%` in `M`, `M` with its first `%` replaced by `out` (and `.map`
appended if the `%` ends it); for a directory, `M/BASE.map` where `BASE`
is the output's file name; else `M`. -/
def ldMapFile (isDir : Bool) (m out : String) : Option String :=
  if m == "-" then none
  else match m.splitOn "%" with
    | pre :: post :: more =>
      let rest := "%".intercalate (post :: more)
      some (pre ++ out ++ (if rest.isEmpty then ".map" else rest))
    | _ =>
      if isDir then some (m ++ "/" ++ ((System.FilePath.mk out).fileName.getD out) ++ ".map") else some m

def Dest.resolve (isDir : String → Bool) : Dest → Option String
  | .file p => some p
  | .ldMap m out => ldMapFile (isDir m) m out

/-- The table `tool` reads its arguments with, and its special cases. -/
def Tool.parse : Tool → List String → Except String (List Arg)
  | .cpp => parseArgs cppTable .asFlag (fun _ _ => none)
  | .as => parseArgs asTable .asFlag asPre
  | .ld => parseArgs ldTable .asFlag ldSizePre

/-- The files one command of `gcc -###` writes, run by `tool` with `args`:
the operands of the options marked `writes`, separate or joined, the last
of each destination (`effectiveWrites`), standard output excluded. For the linker, the map is placed
against the effective output (`a.out` by default), and `--force-exe-suffix`
also writes the output with `.exe` appended (unless it ends so). -/
def toolWrites (tool : Tool) (args : List String) : List Dest :=
  match tool.parse args with
  | .error _ => []
  | .ok as =>
    let ws := effectiveWrites as
    -- `-` is standard output for the preprocessor (`-o -`, `-MF -`); GNU
    -- as and ld write a file named `-` (`--MD -`, `-a=-`, `-o -`,
    -- `--dependency-file -`), but for a link map (`ldMapFile`).
    if tool == .cpp then (ws.filter (·.2 != "-")).map (.file ·.2)
    else if tool != .ld then ws.map (.file ·.2) else
      let out := ((ws.find? (·.1.slotName == "o")).map (·.2)).getD "a.out"
      let exe := as.any fun a => a.name? == some "--force-exe-suffix" || a.name? == some "-force-exe-suffix"
      let lower := out.toList.map Char.toLower |> String.ofList
      (ws.map fun (s, v) => if s.slotName == "map" then .ldMap v out else .file v) ++
        (if exe && !lower.endsWith ".exe" then [.file (out ++ ".exe")] else [])

end Driver
