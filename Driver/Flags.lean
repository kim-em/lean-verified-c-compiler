/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Profile
import VerifiedCCSpec.Compile.Error

/-!
# The catalogue of code-generation, warning and machine flags

`lean-cc` accepts the GCC flags that real builds pass, under one rule
(PLAN.md, *The compiler*, *Driver*): a flag that does not affect the
semantics of the generated code is accepted; a flag that would change
semantics is rejected, with the reason. One kind of accepted flag
qualifies this (docs/DRIVER.md, *The rule*): the layout requests
`-ffunction-sections` and `-fdata-sections`, which change no C rule but
can change placement-dependent observations under GCC, and which the
verified backend accepts and keeps its layout for.
`-fstack-clash-protection` is accepted with its guarantee, which every
compile gives (`Codegen.stackClashProtection`). This file is the single place that
decides, for the single-word flag families: `-O…`, `-g…`, `-f…`, `-m…`,
`-W…` (warnings), `-w`, `-pedantic…` and `--param`.

An accepted flag is *recorded*: its effect on code generation is kept in
`Codegen`, which the backend reads, and the flag itself is forwarded to
the host steps that handle the user's own preprocessing and assembly
(so that, for example, `-O2` defines `__OPTIMIZE__` and `-g` gives
debug information for a `.S` input, as with GCC). Nothing is silently
dropped: the backend receives the settings with each input, and a setting
it cannot carry out yet is refused before anything runs (`Driver.build`'s
`refusal`), with two documented exceptions, accepted though the backend
does nothing for them: the layout requests `-ffunction-sections` and
`-fdata-sections` (the backend keeps its layout), and
`-fno-unwind-tables` with `-fno-asynchronous-unwind-tables` (the unwind
tables are emitted all the same);
`docs/DRIVER.md` lists what each field promises and which the current
backend honours.

A rejected flag is rejected for one of these reasons, each with its own
message:
* it changes the meaning of the program (`-fwrapv`, `-ffast-math`,
  `-funsigned-char`, …);
* it is an option lean-cc's frontend reads (`-fcommon`, `-fno-common`)
  forwarded to the preprocessor (`-Wp,`, `-Xpreprocessor`), which would
  reach GCC's preprocessor and not the frontend;
* it changes the ABI or the target (`-m32`, `-march=haswell`,
  `-fshort-enums`, `-mno-red-zone`, …);
* it asks the linker for what the driver does itself (the linker's
  spellings of `-shared`: the driver's checked `-shared` links shared
  objects);
* it asks for a guarantee that a later milestone provides (the
  hardening options: milestone
  11, except `-fstack-clash-protection`, whose guarantee every compile
  gives; `-ftls-model=`: milestone 9);
* it asks for instrumentation the compiler does not provide
  (`-fsanitize=`, `-fprofile-arcs`, `-pg`, …);
* it is a link mode or option spelling the model does not cover and no
  milestone plans (`-static-pie`, `-symbolic`);
* it is unknown. Unknown flags are rejected because they may change
  semantics.
-/

namespace Driver

/- `-O` levels. `-O` is `-O1`. `-O0` means no optional optimisations.
The compiler's own type (`Compile.OptLevel`), which the driver passes to
the compiler unchanged (`Compile.Opts.optLevel`). -/
export VerifiedCC.Compile (OptLevel)

/-- A level's spelling, without the dash (`O0`, `O1`, …): as the unit
record and the AST record store it. -/
def optLevelName : OptLevel → String
  | .O0 => "O0" | .O1 => "O1" | .O2 => "O2" | .O3 => "O3" | .Os => "Os" | .Og => "Og"

/-- The level spelled `s` (`optLevelName`), if it is one. -/
def optLevelOfName? (s : String) : Option OptLevel :=
  ([.O0, .O1, .O2, .O3, .Os, .Og] : List OptLevel).find? (optLevelName · == s)

/-- `-fvisibility=`. -/
inductive Visibility where
  | default | hidden | internal | «protected»
  deriving Repr, BEq, Inhabited

/-- Code-generation settings recorded from the command line, for the
backend. `none` means "the compiler's default". -/
structure Codegen where
  optLevel : OptLevel := .O0
  /-- The effective `-g` level, 0 (none) to 3, as GCC 11.5 has it
  (`classifyG`): the last numbered level (`-gN`, `-ggdbN`) wins, and a
  bare `-g`, `-ggdb`, `-gdwarf` or `-gdwarf-N` raises the level to 2
  without lowering a higher one. -/
  debugLevel : Nat := 0
  /-- `-gdwarf-N`'s version, the last given (a bare `-gdwarf` keeps it). -/
  dwarfVersion : Option Nat := none
  /-- The `-g` modifiers (`gModifier?`), in order, as given. At a debug
  level above 0 the verified backend refuses each feature whose last
  modifier turns it on (`verifiedUnhonoured`). -/
  debugMods : Array String := #[]
  /-- The flag's PIE level: that of `-fpie` (1), `-fPIE` (2), or 0 for
  `-fno-pie`, `-fno-PIE`, `-fno-pic`, `-fno-PIC`, `-fpic` and `-fPIC`,
  the last of these eight given (GCC reads them as one family, the last
  winning: `-fPIC -fno-pie` is neither PIC nor PIE, and `-fPIE -fpic` is
  PIC); `none` if none is. The effective level is `Options.pieLevel`
  (this one, else the host gcc's default, `hostPieLevel`). With the PIC
  level (`pic`), it seeds the predefined code-model macros
  (`Driver.pieMacros`), before the preprocessing options apply, and
  selects the code model (`CUnit.codeModelOf`). -/
  pie : Option Nat := none
  /-- The flag's PIC level: that of `-fpic` (1) or `-fPIC` (2) when one
  of them is the last of the eight code-model flags (`pie`), else 0.
  Such a compile is PIC and not PIE (`pie` is then `some 0`): it
  predefines `__pic__` and `__PIC__` as the level and leaves `__pie__`
  and `__PIE__` undefined, and compiles under `VerifiedAsm.CodeModel.pic`
  (the local aliases of docs/design/CODE-MODELS.md, section 10, D1). -/
  pic : Nat := 0
  visibility : Visibility := .default
  /-- `-ffunction-sections` and `-fdata-sections`: object-layout requests
  (GCC puts each eligible function and object of static storage
  duration in its own section, those given a section attribute aside, which lets the linker drop unused
  ones and can change which objects end up adjacent).
  The verified backend accepts them and leaves its layout as it is
  without them: at most one section of each kind per unit
  (docs/DRIVER.md, *Code-generation settings*; the per-symbol split is
  #244's). -/
  functionSections : Bool := false
  dataSections : Bool := false
  /-- `-f[no-]stack-clash-protection`. Recorded; it changes no code: every
  compiled prologue grows its frame in probed steps of at most
  `guardSize`, whatever the setting. The flag's guarantee (PLAN.md,
  *Hardening options*) is proved of every compiled unit:
  `Main.StackFrontierStatement`, proved as `compile_stackFrontier`
  (docs/TRUST.md, *The finite stack*; its domain is the static frames,
  as emission has no dynamic allocation). This ends the temporary
  exception of decision 62:b. -/
  stackClashProtection : Bool := false
  /-- `-fomit-frame-pointer` (true) or `-fno-omit-frame-pointer` (false). -/
  omitFramePointer : Option Bool := none
  /-- `-f[no-]unwind-tables`: (synchronous) unwind tables. Kept apart from
  `asyncUnwindTables`, as in GCC: turning one off leaves the other's request. -/
  unwindTables : Option Bool := none
  /-- `-f[no-]asynchronous-unwind-tables`: unwind tables precise at every
  instruction. -/
  asyncUnwindTables : Option Bool := none
  /-- `-fexceptions`: unwinding (a foreign exception, a forced unwind)
  through the compiled C frames to foreign handlers; the verified backend
  carries it out by its unwind tables, and compiles no cleanup handler of
  its own. -/
  exceptions : Bool := false
  /-- `-fno-builtin` (or `-ffreestanding`): no library function is given
  its library semantics beyond the generic external-call contract. -/
  noBuiltin : Bool := false
  /-- `-fno-builtin-NAME`, per function. -/
  noBuiltinFns : Array String := #[]
  /-- `-ffreestanding`. -/
  freestanding : Bool := false
  /-- `-fno-plt`: call external functions through the GOT. -/
  plt : Bool := true
  /-- `-fno-semantic-interposition`. -/
  semanticInterposition : Bool := true
  /-- `-ffile-prefix-map=`, `-fdebug-prefix-map=` and `-fmacro-prefix-map=`,
  as given (PLAN.md, *Reproducibility*). -/
  prefixMaps : Array String := #[]
  /-- `-fno-ident`. -/
  ident : Bool := true
  /-- Flags that tune GCC's own optimiser (`-funroll-loops`,
  `-fno-tree-vectorize`, `--param`, …). This compiler's optimiser does
  not read them; they are recorded so that nothing is dropped unseen. In
  GCC they are not meaning-neutral: `-fno-inline` defines
  `__NO_INLINE__`, and `__builtin_constant_p` can answer differently
  (docs/DRIVER.md, the `tuning` row). -/
  tuning : Array String := #[]
  /-- The profile the unit is compiled under (`VerifiedCC.C.Profile`,
  `Compile.Opts.profile`): its edition of C, which `-std=` selects
  (`Options.withStd`, `editionOf`; C17 without one), its trailing-array
  level, which `-fstrict-flex-arrays` selects (`Driver.parse`,
  `flexArraysOf?`; 0 without one), and the choices
  that the flags of `profileVerdict` select. Every choice field has one
  value today, so a flag either selects it, or asks for less defined
  semantics that it refines (`-fstrict-aliasing`, `-ffp-contract=fast`,
  `-ffinite-loops`), or needs a value that does not exist yet and is
  rejected (`-fwrapv`). -/
  profile : VerifiedCC.C.Profile := VerifiedCC.C.Profile.base
  deriving Repr, BEq, Inhabited

/-- How the driver treats one flag. -/
inductive Verdict where
  /-- Accepted: record its effect and forward it to the host steps for the
  user's own preprocessing and assembly. -/
  | accept (update : Codegen → Codegen)
  /-- Rejected, with the complete diagnostic. -/
  | reject (msg : String)
  /-- Not one of this catalogue's families. -/
  | other
  deriving Inhabited

/-- `String.drop`, as a `String`. -/
private def drop' (s : String) (n : Nat) : String := (s.drop n).toString

def rejectMsg (flag why : String) : String := s!"lean-cc: '{flag}' is not supported: {why}"

/-- Reasons, shared by many flags. -/
def whySemantics : String := "it changes the meaning of programs (PLAN.md: flags that would change semantics are rejected)"
def whyFloat : String := "it changes the floating-point profile (docs/design/FLOATS.md: the dialect's IEEE 754 arithmetic with the default MXCSR control bits, and the C library's math_errhandling; Annex F conformance is not claimed)"
def whyAbi : String := "it changes the ABI or the representation of types (the target is the System V x86-64 psABI)"
def whyTarget : String := "lean-cc targets baseline x86-64 (SSE2), LP64, System V (docs/PROFILE.md, CPU features); further CPU features need an explicit option that does not exist yet"
def whyPic : String := "a shared object is linked by the driver's -shared (milestone 6, PIC PR 6b: the driver adds its own linker flags and checks the library; docs/design/CODE-MODELS.md section 10), not by a linker word that the driver would not see"
def whyStaticPie : String := "lean-cc does not link static PIEs: a hosted one relocates itself before main (the C library's startup), which nothing models, and no milestone plans them (docs/design/CODE-MODELS.md section 6)"
def whySymbolic : String := "symbolic binding (-symbolic) is not modelled: -symbolic is the SVR4 driver spelling, which GCC turns into a linker option only on some targets (on GNU/Linux it adds none), and checked local binding for libraries is a separate policy, the driver's -shared, which links with GNU ld's -Bsymbolic-functions (docs/design/CODE-MODELS.md section 10, PR 6b)"
def whyHardening : String := "the hardening options arrive in milestone 11, each with its stated guarantee; accepting one now would silently drop the protection"
def whyInstrument : String := "instrumentation (sanitizers, profiling, coverage) is not provided by this compiler"
def whyTls : String := "TLS arrives in milestone 9"

/-- Optimiser-tuning flags of GCC, by base name (without `no-` and without
`=VALUE`): the fallback classification (`classifyF`) records a flag
named here (`Codegen.tuning`) and does nothing else with it, unless an
earlier rule of `classifyF` refuses it (`-fkeep-inline-functions`). In
GCC such a flag can change more than how it optimises: a predefined
macro (`-fno-inline` defines `__NO_INLINE__` under `-O2`) and the result
of an optimisation-sensitive extension (`__builtin_constant_p`); the
checked unit's predefined macros are the frontend's, not GCC's
(docs/DRIVER.md, the predefined-macro restriction). -/
def tuningNames : List String :=
  ["inline", "inline-functions", "inline-small-functions", "inline-functions-called-once",
   "early-inlining", "partial-inlining", "inline-limit", "unroll-loops", "unroll-all-loops",
   "peel-loops", "optimize-sibling-calls", "optimize-strlen", "gcse", "gcse-lm", "gcse-sm",
   "gcse-las", "gcse-after-reload", "cse-follow-jumps", "cse-skip-blocks",
   "rerun-cse-after-loop", "crossjumping", "thread-jumps", "if-conversion", "if-conversion2",
   "defer-pop", "guess-branch-probability", "expensive-optimizations", "caller-saves",
   "peephole", "peephole2", "schedule-insns", "schedule-insns2", "rename-registers", "web",
   "ivopts", "dce", "dse", "forward-propagate", "code-hoisting", "hoist-adjacent-loads",
   "predictive-commoning", "prefetch-loop-arrays", "tracer", "shrink-wrap",
   "shrink-wrap-separate", "ree", "cprop-registers", "auto-inc-dec", "branch-count-reg",
   "combine-stack-adjustments", "compare-elim", "move-loop-invariants", "jump-tables",
   "bit-tests", "zero-initialized-in-bss", "keep-inline-functions", "keep-static-functions",
   "keep-static-consts", "merge-constants", "toplevel-reorder", "lra-remat", "ipa-ra",
   "devirtualize", "devirtualize-speculatively", "store-merging", "modulo-sched",
   "modulo-sched-allow-regmoves", "selective-scheduling", "selective-scheduling2",
   "live-range-shrinkage", "isolate-erroneous-paths-dereference",
   "isolate-erroneous-paths-attribute", "ssa-phiopt", "ssa-backprop", "stdarg-opt",
   "strict-enums", "unswitch-loops", "version-loops-for-strides", "vect-cost-model",
   "simd-cost-model", "stack-reuse", "align-functions", "align-jumps", "align-labels",
   "align-loops", "reorder-blocks", "reorder-blocks-and-partition", "reorder-functions",
   "var-tracking", "var-tracking-assignments", "var-tracking-uninit",
   "eliminate-unused-debug-types", "eliminate-unused-debug-symbols", "opt-info",
   "time-report", "time-report-details", "mem-report", "stack-protector-guard"]

/-- Prefixes of further tuning families (`-ftree-…`, `-fipa-…`, …). -/
def tuningPrefixes : List String :=
  ["tree-", "ipa-", "sched-", "sched2-", "ira-", "loop-", "graphite", "reorder-", "align-",
   "opt-info-", "inline-", "split-loops", "split-paths", "split-wide-types", "split-ivs-in-unroller"]

/-- Is `-fBODY` (or `-fno-BODY`) an optimiser-tuning flag? `BODY` may carry
`=VALUE`. -/
def isTuning (body : String) : Bool :=
  let b := if body.startsWith "no-" then drop' body 3 else body
  let base := (b.splitOn "=").head!
  tuningNames.contains base || tuningPrefixes.any (b.startsWith ·)

/-- Diagnostics-only `-f` flags (GCC manual, *Diagnostic Message Formatting
Options*), and preprocessor-output tuning. -/
def isDiagnosticF (body : String) : Bool :=
  body.startsWith "diagnostics-" || body.startsWith "no-diagnostics-"
  || body.startsWith "message-length=" || body.startsWith "max-errors="
  || body == "show-column" || body == "no-show-column"
  || body.startsWith "track-macro-expansion" || body.startsWith "tabstop="
  || body == "working-directory" || body == "no-working-directory"
  || body == "directives-only" || body == "no-directives-only"
  || body == "no-diagnostics-color" || body.startsWith "diagnostics-color"
  || body == "verbose-asm" || body == "no-verbose-asm"
  || body == "record-gcc-switches" || body == "no-record-gcc-switches"
  || body.startsWith "random-seed="

/-- A `-fdebug-prefix-map=` argument's map, `(OLD, NEW)`, split at its
last `=` as GCC 11.5 splits it (checked on the build host:
`-fdebug-prefix-map=/d/e=q=/Z` maps `/d/e=q`, and
`-fdebug-prefix-map=/d=/x=y` maps `/d=/x` to `y`), or none without
one (an argument GCC refuses). -/
def debugMapOf? (a : String) : Option (String × String) :=
  let body := (a.drop "-fdebug-prefix-map=".length).toString
  match (body.splitOn "=").reverse with
  | new :: old@(_ :: _) => some ("=".intercalate old.reverse, new)
  | _ => none

/-- The verdict on an `-f` flag; `body` is the flag without `-f`. -/
def classifyF (a body : String) : Verdict :=
  let acc := Verdict.accept
  let rej (why : String) := Verdict.reject (rejectMsg a why)
  match body with
  -- Code model.
  | "pie" => acc fun c => { c with pie := some 1, pic := 0 }
  | "PIE" => acc fun c => { c with pie := some 2, pic := 0 }
  | "no-pie" | "no-PIE" | "no-pic" | "no-PIC" => acc fun c => { c with pie := some 0, pic := 0 }
  | "pic" => acc fun c => { c with pie := some 0, pic := 1 }
  | "PIC" => acc fun c => { c with pie := some 0, pic := 2 }
  | "function-sections" => acc fun c => { c with functionSections := true }
  | "no-function-sections" => acc fun c => { c with functionSections := false }
  | "data-sections" => acc fun c => { c with dataSections := true }
  | "no-data-sections" => acc fun c => { c with dataSections := false }
  | "omit-frame-pointer" => acc fun c => { c with omitFramePointer := some true }
  | "no-omit-frame-pointer" => acc fun c => { c with omitFramePointer := some false }
  | "unwind-tables" => acc fun c => { c with unwindTables := some true }
  | "no-unwind-tables" => acc fun c => { c with unwindTables := some false }
  | "asynchronous-unwind-tables" => acc fun c => { c with asyncUnwindTables := some true }
  | "no-asynchronous-unwind-tables" => acc fun c => { c with asyncUnwindTables := some false }
  | "exceptions" => acc fun c => { c with exceptions := true }
  | "no-exceptions" => acc fun c => { c with exceptions := false }
  | "plt" => acc fun c => { c with plt := true }
  | "no-plt" => acc fun c => { c with plt := false }
  | "semantic-interposition" => acc fun c => { c with semanticInterposition := true }
  | "no-semantic-interposition" => acc fun c => { c with semanticInterposition := false }
  | "ident" => acc fun c => { c with ident := true }
  | "no-ident" => acc fun c => { c with ident := false }
  -- Library semantics.
  | "builtin" => acc fun c => { c with noBuiltin := false }
  | "no-builtin" => acc fun c => { c with noBuiltin := true }
  | "freestanding" => acc fun c => { c with freestanding := true, noBuiltin := true }
  -- As in GCC, `-fhosted` gives the library functions their library
  -- semantics again (a global `-fno-builtin` is undone); the per-function
  -- `-fno-builtin-NAME` exclusions stay.
  | "hosted" => acc fun c => { c with freestanding := false, noBuiltin := false }
  -- Defaults of this compiler, accepted because they state what it does.
  -- The profile (`Codegen.profile`, docs/DRIVER.md, *The profile*). With
  -- one value per field, each of these selects it: the flag's own choice
  -- (`-fno-strict-aliasing`: effective types not enforced), or a less
  -- defined one that it refines, so that the output is one of the
  -- behaviours the requested semantics allows (`-fstrict-aliasing`
  -- permits type-based alias analysis, which the compiler does not do;
  -- `-ffp-contract=on`/`fast` permit contraction, `-ffinite-loops` lets
  -- loops be assumed to terminate).
  | "strict-aliasing" | "no-strict-aliasing" =>
    acc fun c => { c with profile := { c.profile with aliasing := .unchecked } }
  | "fp-contract=off" | "fp-contract=on" | "fp-contract=fast" =>
    acc fun c => { c with profile := { c.profile with fpContract := .off } }
  | "finite-loops" | "no-finite-loops" =>
    acc fun c => { c with profile := { c.profile with loops := .preserved } }
  | "strict-overflow" | "no-wrapv" | "no-trapv" =>
    acc fun c => { c with profile := { c.profile with overflow := .undefined } }
  | "no-wrapv-pointer" | "signed-char" | "no-unsigned-char" | "signed-bitfields"
  | "no-unsigned-bitfields" | "math-errno" | "trapping-math" | "no-rounding-math"
  | "no-signaling-nans" | "no-fast-math" | "no-unsafe-math-optimizations"
  | "no-finite-math-only" | "signed-zeros" | "no-associative-math" | "no-reciprocal-math"
  | "no-cx-limited-range" | "no-cx-fortran-rules"
  | "excess-precision=standard" | "excess-precision=fast" | "no-allow-store-data-races"
  | "delete-null-pointer-checks" | "aggressive-loop-optimizations" | "no-gnu89-inline"
  | "no-merge-all-constants" | "no-stack-protector" | "cf-protection=none"
  | "no-stack-check" | "no-split-stack" | "no-sanitize=all"
  | "no-profile-arcs" | "no-test-coverage" | "no-instrument-functions" | "no-openmp"
  | "extended-identifiers" | "dollars-in-identifiers" | "input-charset=UTF-8"
  | "input-charset=utf-8" | "exec-charset=UTF-8" | "exec-charset=utf-8" | "no-lto"
  | "no-ms-extensions" | "no-plan9-extensions" | "no-short-enums" | "no-short-wchar"
  | "no-pack-struct" | "no-leading-underscore" | "no-fast-math-only" => acc id
  -- `leanc` passes it (v4.37.0 and v4.38.0-rc1, x86-64 Linux), so `lean-cc` accepts it; every compile
  -- gives its guarantee (`Codegen.stackClashProtection`).
  | "stack-clash-protection" => acc fun c => { c with stackClashProtection := true }
  | "no-stack-clash-protection" => acc fun c => { c with stackClashProtection := false }
  | "visibility=default" => acc fun c => { c with visibility := .default }
  | "visibility=hidden" => acc fun c => { c with visibility := .hidden }
  | "visibility=internal" => acc fun c => { c with visibility := .internal }
  | "visibility=protected" => acc fun c => { c with visibility := .«protected» }
  -- Changes the meaning of programs.
  -- GCC emits the unused inline functions of the system headers, static
  -- inline ones included, which the intake prunes, where
  -- `Driver.prunedEmittedRef` counts only those an emitted definition
  -- reaches (issue #245, rounds 12 and 13 of PR #469). (-fkeep-static-functions
  -- keeps the static functions that are not inline, which the check
  -- counts as emitted at every level already: accepted.)
  | "keep-inline-functions" => rej "it makes GCC emit unused inline functions, static inline ones included, which lean-cc's intake leaves out (Slice.prune): their calls could change a hidden symbol's linked binding (issue #245, docs/COMPLETENESS.md)"
  -- On the command line `Driver.parse` takes `-fcommon` and `-fno-common`
  -- before this table (as frontend options, `Options.cppArgs`); a word
  -- reaching here is forwarded to the preprocessor (`-Wp,`, `-Xpreprocessor`).
  | "common" | "no-common" => rej "forwarded to the preprocessor, it would not reach lean-cc's frontend, which takes -fcommon and -fno-common from the command line only; give -fcommon or -fno-common on the command line"
  | "wrapv" => rej "it makes signed addition, subtraction and multiplication wrap, which the C semantics leaves undefined on overflow (the profile's `overflow` has no `wraps` value yet)"
  | "wrapv-pointer" => rej "it makes pointer addition and subtraction wrap around the address space, which the C semantics leaves undefined (no profile field covers it)"
  | "no-strict-overflow" => rej "it implies -fwrapv and -fwrapv-pointer: signed addition, subtraction and multiplication wrap, and pointer addition and subtraction wrap around the address space, which the C semantics leaves undefined (no profile value covers either yet)"
  | "trapv" => rej "it traps on overflow of signed addition, subtraction and multiplication, which the C semantics leaves undefined (no value of the profile's `overflow` traps)"
  | "no-delete-null-pointer-checks" | "no-aggressive-loop-optimizations" => rej whySemantics
  | "allow-store-data-races" => rej "it permits data races the C11 memory model forbids"
  | "merge-all-constants" => rej "distinct objects could share an address"
  | "gnu89-inline" => rej "it changes the linkage of inline functions"
  | "ms-extensions" | "plan9-extensions" | "no-asm" | "permissive" | "cond-mismatch"
  | "openmp" | "openacc" | "openmp-simd" | "trigraphs" => rej whySemantics
  | "fast-math" | "unsafe-math-optimizations" | "finite-math-only" | "no-signed-zeros"
  | "associative-math" | "reciprocal-math" | "cx-limited-range" | "cx-fortran-rules"
  | "no-trapping-math" | "rounding-math" | "signaling-nans" | "single-precision-constant"
  | "no-math-errno" => rej whyFloat
  | "unsigned-char" | "no-signed-char" | "unsigned-bitfields" | "no-signed-bitfields"
  | "short-enums" | "short-wchar" | "pcc-struct-return" | "reg-struct-return"
  | "leading-underscore" | "strict-volatile-bitfields" | "no-strict-volatile-bitfields" => rej whyAbi
  | "stack-protector" | "stack-protector-strong" | "stack-protector-all"
  | "stack-protector-explicit" | "stack-check" | "cf-protection"
  | "cf-protection=full" | "cf-protection=branch" | "cf-protection=return"
  | "split-stack" => rej whyHardening
  | "profile-arcs" | "test-coverage" | "instrument-functions" | "branch-probabilities"
  | "auto-profile" | "profile-generate" | "profile-use" | "profile-update=atomic"
  | "profile-update=single" | "stack-usage" | "callgraph-info" => rej whyInstrument
  | _ =>
    if body.startsWith "builtin-" then acc id
    else if body.startsWith "no-builtin-" then
      acc fun c => { c with noBuiltinFns := c.noBuiltinFns.push (drop' body "no-builtin-".length) }
    else if body.startsWith "debug-prefix-map=" && (debugMapOf? a).isNone then
      Verdict.reject s!"lean-cc: invalid argument '{(a.drop "-fdebug-prefix-map=".length).toString}' to '-fdebug-prefix-map' (it is OLD=NEW, as GCC requires)"
    else if body.startsWith "file-prefix-map=" || body.startsWith "debug-prefix-map="
        || body.startsWith "macro-prefix-map=" then
      acc fun c => { c with prefixMaps := c.prefixMaps.push a }
    else if body.startsWith "sanitize" || body.startsWith "profile-" || body.startsWith "instrument-"
        || body.startsWith "no-sanitize" || body.startsWith "dump-" || body.startsWith "patchable-function-entry"
        || body.startsWith "zero-call-used-regs" || body.startsWith "stack-limit" then
      rej whyInstrument
    else if body.startsWith "stack-protector" || body.startsWith "cf-protection=" then rej whyHardening
    else if body.startsWith "tls-model=" then rej whyTls
    else if body.startsWith "visibility=" then
      rej "unknown visibility (default, hidden, internal and protected are accepted)"
    else if body.startsWith "input-charset=" || body.startsWith "exec-charset="
        || body.startsWith "wide-exec-charset=" then
      rej "only UTF-8 source and execution character sets are supported"
    else if body.startsWith "lto" || body.startsWith "use-ld=" || body.startsWith "use-linker-plugin"
        || body == "no-use-linker-plugin" then
      Verdict.other  -- link-line flags, handled by the parser
    -- Diagnostic output selectors (`=…-file`, GCC 15's added and set
    -- outputs), refused as a family: `json-file` and `sarif-file` write a
    -- file named after the input, outside the driver's plan.
    else if (body.startsWith "diagnostics-format=" && body.endsWith "-file")
        || body.startsWith "diagnostics-add-output" || body.startsWith "diagnostics-set-output" then
      rej "a diagnostic output selector is not supported (json-file and sarif-file write a file named after the input, outside the driver's plan)"
    else if isDiagnosticF body then acc id
    else if isTuning body then acc fun c => { c with tuning := c.tuning.push a }
    else Verdict.reject s!"lean-cc: unsupported option '{a}' (rejected because it may change semantics)"

/-- CPU features beyond the baseline, which `-mno-FEATURE` may turn off
(a no-op for this compiler, which never uses them). -/
def extraFeatures : List String :=
  ["sse3", "ssse3", "sse4", "sse4.1", "sse4.2", "sse4a", "popcnt", "lzcnt", "abm", "bmi",
   "bmi2", "avx", "avx2", "avx512f", "avx512bw", "avx512dq", "avx512vl", "avx512cd", "fma",
   "fma4", "f16c", "aes", "pclmul", "sha", "rdrnd", "rdseed", "movbe", "xsave", "xsaveopt",
   "cx16", "sahf", "adx", "tbm", "vaes", "vpclmulqdq", "gfni", "3dnow", "3dnowa", "xop"]

/-- The verdict on an `-m` flag; `body` is the flag without `-m`. -/
def classifyM (a body : String) : Verdict :=
  let acc := Verdict.accept id
  let rej (why : String) := Verdict.reject (rejectMsg a why)
  match body with
  | "64" | "arch=x86-64" | "fpmath=sse" | "sse" | "sse2" | "mmx" | "fxsr" | "80387"
  | "ieee-fp" | "red-zone" | "abi=sysv" | "cmodel=small" | "preferred-stack-boundary=4"
  | "omit-leaf-frame-pointer" | "no-omit-leaf-frame-pointer" | "indirect-branch=keep"
  | "function-return=keep" | "no-shstk" | "no-ibt" | "tls-dialect=gnu" | "no-fentry"
  | "no-stackrealign" => acc
  | "32" | "x32" | "16" | "abi=ms" | "no-red-zone" | "no-sse" | "no-sse2" | "no-mmx"
  | "no-80387" | "soft-float" | "general-regs-only" | "long-double-64" | "long-double-80"
  | "long-double-128" | "stackrealign" | "ms-bitfields" | "rtd" | "regparm" | "align-double"
  | "no-align-double" | "pc32" | "pc64" | "pc80" | "large-data-threshold" => rej whyAbi
  | "shstk" | "ibt" | "fentry" | "record-mcount" | "nop-mcount" => rej whyHardening
  | _ =>
    if body.startsWith "tune=" then acc
    else if body.startsWith "no-" && extraFeatures.contains (drop' body 3) then acc
    else if body.startsWith "arch=" || extraFeatures.contains body then rej whyTarget
    else if body.startsWith "cmodel=" || body.startsWith "preferred-stack-boundary="
        || body.startsWith "incoming-stack-boundary=" || body.startsWith "regparm="
        || body.startsWith "abi=" || body.startsWith "fpmath=" || body.startsWith "tls-dialect="
        || body.startsWith "stack-protector-guard" then rej whyAbi
    else if body.startsWith "indirect-branch" || body.startsWith "function-return" then rej whyHardening
    else Verdict.reject s!"lean-cc: unsupported option '{a}' (rejected because it may change semantics)"

/-- A `-g` modifier: the feature it is about and whether it turns it on.
`-gno-pubnames`, `-gno-gnu-pubnames` and `-gno-split-dwarf` have no
accepted positive form (`-gsplit-dwarf` is refused at every level), and
`-gz=none` is `-gz`'s negative (there is no `-gno-z`). -/
def gModifier? (a : String) : Option (String × Bool) :=
  match a with
  | "-gz" | "-gz=zlib" => some ("z", true)
  | "-gz=none" => some ("z", false)
  | _ =>
    let fams := ["strict-dwarf", "column-info", "record-gcc-switches", "statement-frontiers",
                 "variable-location-views", "inline-points", "as-locview-support"]
    let negOnly := ["pubnames", "gnu-pubnames", "split-dwarf"]
    if a.startsWith "-gno-" then
      let f := drop' a 5
      if fams.contains f || negOnly.contains f then some (f, false) else none
    else if a.startsWith "-g" && fams.contains (drop' a 2) then some (drop' a 2, true)
    else none

/-- The modifiers of `mods` (`Codegen.debugMods`) whose feature their last
modifier turns on, each the flag that does, in order of first mention. -/
def positiveModifiers (mods : Array String) : Array String := Id.run do
  let mut fams : Array String := #[]
  for m in mods do
    if let some (f, _) := gModifier? m then
      unless fams.contains f do fams := fams.push f
  let mut out : Array String := #[]
  for f in fams do
    let last := mods.foldl (fun acc m => match gModifier? m with
      | some (g, _) => if g == f then some m else acc
      | none => acc) none
    if let some m := last then
      if (gModifier? m).any (·.2) then out := out.push m
  return out

/-- Whether a C unit compiled under `c` carries line rows
(`Compile.Opts.debugLines`): its effective debug level is above 0. -/
def Codegen.debugLines (c : Codegen) : Bool := c.debugLevel > 0

/-- The debug prefix maps a C unit compiled under `c` is compiled with
(`Compile.Opts.debugPrefixMap`): its `-fdebug-prefix-map=` maps in
command-line order at a debug level above 0, and none at level 0, where
no name is written. -/
def Codegen.debugPrefixMap (c : Codegen) : List (String × String) :=
  if c.debugLevel == 0 then [] else
    (c.prefixMaps.toList.filter (·.startsWith "-fdebug-prefix-map=")).filterMap debugMapOf?

/-- The DWARF version a C unit compiled under `c` is assembled with
(`--gdwarf-N`): `-gdwarf-N`'s, else GCC 11.5's default, 5. -/
def Codegen.dwarfVersionOf (c : Codegen) : Nat := c.dwarfVersion.getD 5

/-- The verdict on a `-g` flag. The levels and versions follow GCC 11.5
(checked against it: `-g3 -g` and `-g3 -ggdb` stay at level 3, `-g1 -g`,
`-g1 -ggdb` and `-g1 -gdwarf-4` give level 2, `-g2 -g1` level 1,
`-gdwarf-4 -g0` none and `-g0 -gdwarf-4` level 2 with version 4). -/
def classifyG (a : String) : Verdict :=
  let lvl (n : Nat) := Verdict.accept fun c => { c with debugLevel := n }
  let raise := Verdict.accept fun c => { c with debugLevel := max c.debugLevel 2 }
  match a with
  | "-g" | "-ggdb" => raise
  | "-g2" | "-ggdb2" => lvl 2
  | "-g0" | "-ggdb0" => lvl 0
  | "-g1" | "-ggdb1" => lvl 1
  | "-g3" | "-ggdb3" => lvl 3
  | "-gdwarf" => raise
  | "-gdwarf-2" | "-gdwarf-3" | "-gdwarf-4" | "-gdwarf-5" =>
    Verdict.accept fun c => { c with debugLevel := max c.debugLevel 2,
                                     dwarfVersion := (drop' a 8).toNat? }
  | _ =>
  if (gModifier? a).isSome then Verdict.accept fun c => { c with debugMods := c.debugMods.push a } else
  match a with
  | "-gsplit-dwarf" =>
    Verdict.reject (rejectMsg a "split DWARF (.dwo files) is not produced; debug information is milestone 11")
  | _ => Verdict.reject s!"lean-cc: unsupported option '{a}' (rejected because it may change semantics)"

/-- The verdict on a single-word flag, or `.other` if it is not in one of
this catalogue's families. -/
def classify (a : String) : Verdict :=
  if a == "-O" || a == "-O1" then .accept fun c => { c with optLevel := .O1 }
  else if a == "-O0" then .accept fun c => { c with optLevel := .O0 }
  else if a == "-O2" then .accept fun c => { c with optLevel := .O2 }
  else if a == "-O3" then .accept fun c => { c with optLevel := .O3 }
  else if a == "-Os" then .accept fun c => { c with optLevel := .Os }
  else if a == "-Og" then .accept fun c => { c with optLevel := .Og }
  else if a == "-Ofast" then .reject (rejectMsg a "it enables -ffast-math, which changes floating-point semantics")
  else if a.startsWith "-O" then .reject s!"lean-cc: unsupported optimisation level '{a}'"
  else if a.startsWith "-g" then classifyG a
  else if a.startsWith "-f" then classifyF a (drop' a 2)
  else if a.startsWith "-m" then classifyM a (drop' a 2)
  -- Warnings: diagnostics only. `-Wl,`, `-Wp,` and `-Wa,` are not warnings.
  else if a.startsWith "-W" && !a.startsWith "-Wl," && !a.startsWith "-Wp," && !a.startsWith "-Wa," then
    .accept id
  else if a == "-w" || a == "-pedantic" || a == "-pedantic-errors" || a == "--pedantic"
      || a == "--pedantic-errors" then .accept id
  else if a.startsWith "--param=" then .accept fun c => { c with tuning := c.tuning.push a }
  else .other

/-- `-fvisibility=hidden` is in effect: the verified backend gives the
external definitions without a `visibility` attribute hidden visibility
(`Compile.Opts.hiddenDefault`; `protected` and `internal` it refuses,
`Build.verifiedUnhonoured`). -/
def Codegen.hidden (c : Codegen) : Bool := c.visibility == .hidden

end Driver
