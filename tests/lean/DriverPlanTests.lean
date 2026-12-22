/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Build

/-! Unit tests for the flag catalogue and the build planner of `lean-cc`,
checked at build time. The names the planner decides for compiled C (the
dependency files and `-save-temps` names) are fixed here, from the
behaviour of gcc 11 on the same command lines (tests/driver/flags.sh
compares those of assembly inputs against gcc directly). -/

open Driver

private def ok (args : List String) : Option Options :=
  match parse args with | .ok o => some o | .error _ => none

private def rejected (args : List String) : Bool := (ok args).isNone

private def msg (args : List String) : String :=
  match parse args with | .ok _ => "" | .error e => e

private def steps (args : List String) : Option (Array Step) :=
  match parse args with
  | .error _ => none
  | .ok o => match planBuild o hostCpp "/T" with
    | .ok p => some p.steps
    | .error _ => none

private def planErr (args : List String) : String :=
  match parse args with
  | .error e => e
  | .ok o => match planBuild o hostCpp "/T" with
    | .ok _ => ""
    | .error e => e

private def cg (args : List String) : Option Codegen := (ok args).map (·.codegen)

/-- The compile steps of a plan, as (input, assembly file). -/
private def compiles (args : List String) : Option (Array (String × String)) :=
  (steps args).map fun ss => ss.filterMap fun | .compile i o _ => some (i.path, o) | _ => none

/-- The outputs (`-o`) of the host preprocessing steps: for compiled C, the
side pass of `-save-temps` and `-H`. -/
private def ppOuts (args : List String) : Option (Array String) :=
  (steps args).map fun ss => ss.filterMap fun
    | .host "preprocess" _ a _ _ => (a.toList.dropWhile (· != "-o")).drop 1 |>.head?
    | _ => none

/-- The dependency files the compile steps write. -/
private def depSpecs (args : List String) : Option (Array DepSpec) :=
  (steps args).map fun ss => ss.filterMap fun | .compile _ _ d => d | _ => none

/-- The arguments of the host steps of one stage. -/
private def hostArgs (stage : String) (args : List String) : Option (Array (Array String)) :=
  (steps args).map fun ss => ss.filterMap fun | .host s _ a _ => if s == stage then some a else none | _ => none

private def has (xs : Array String) (w : List String) : Bool :=
  (List.range (xs.size + 1)).any fun k => (xs.toList.drop k).take w.length == w

-- The flag catalogue: accepted flags are recorded.
#guard (cg ["-O2", "x.c"]).map (·.optLevel) == some .O2
#guard (cg ["-O", "x.c"]).map (·.optLevel) == some .O1
#guard (cg ["-O3", "-O0", "x.c"]).map (·.optLevel) == some .O0
#guard (cg ["-g", "x.c"]).map (·.debugLevel) == some 2
#guard (cg ["-g3", "-g0", "x.c"]).map (·.debugLevel) == some 0
#guard (cg ["-gdwarf-4", "x.c"]).map (·.dwarfVersion) == some (some 4)
#guard (cg ["-fPIE", "x.c"]).map (·.pie) == some (some 2)
#guard (cg ["-fpie", "x.c"]).map (·.pie) == some (some 1)
#guard (cg ["-fno-pie", "x.c"]).map (·.pie) == some (some 0)
#guard (cg ["x.c"]).map (·.pie) == some none
#guard (cg ["-fvisibility=hidden", "x.c"]).map (·.visibility) == some .hidden
#guard (cg ["-ffunction-sections", "-fdata-sections", "x.c"]).map (fun c => (c.functionSections, c.dataSections)) == some (true, true)
#guard (cg ["-fno-omit-frame-pointer", "x.c"]).map (·.omitFramePointer) == some (some false)
#guard (cg ["-ffreestanding", "x.c"]).map (fun c => (c.freestanding, c.noBuiltin)) == some (true, true)
#guard (cg ["-fno-builtin-memcpy", "x.c"]).map (·.noBuiltinFns) == some #["memcpy"]
#guard (cg ["-fno-plt", "-fno-semantic-interposition", "x.c"]).map (fun c => (c.plt, c.semanticInterposition)) == some (false, false)
#guard (cg ["-ffile-prefix-map=/a=/b", "x.c"]).map (·.prefixMaps) == some #["-ffile-prefix-map=/a=/b"]
#guard (cg ["-funroll-loops", "-fno-tree-vectorize", "--param", "max-unroll-times=4", "x.c"]).map (·.tuning) ==
  some #["-funroll-loops", "-fno-tree-vectorize", "--param=max-unroll-times=4"]
-- ... and forwarded to the host steps of the user's own preprocessing and assembly.
#guard (ok ["-O2", "-g", "-Wall", "-fno-plt", "-mtune=native", "x.c"]).map (·.cppFlags) ==
  some #["-O2", "-g", "-Wall", "-fno-plt", "-mtune=native"]

-- Rejected flags, with the reason.
#guard rejected ["-fwrapv", "x.c"]
#guard rejected ["-fno-strict-overflow", "x.c"]
#guard rejected ["-ffast-math", "x.c"]
#guard rejected ["-Ofast", "x.c"]
-- The profile (docs/DRIVER.md, *The profile*): each choice field has one
-- value, and flags that ask for less defined semantics are compiled under
-- it (sound by refinement); `-fwrapv` needs a profile value that does not
-- exist yet. These tests use the default dialect, so the edition is C17
-- (`Profile.base`); `-std=c99` gives the same choices at C99.
#guard (cg ["-ffp-contract=fast", "x.c"]).map (·.profile) == some VerifiedCC.C.Profile.base
#guard (cg ["-ffinite-loops", "x.c"]).map (·.profile) == some VerifiedCC.C.Profile.base
#guard (cg ["-fno-finite-loops", "-fstrict-aliasing", "-fno-strict-aliasing", "x.c"]).map (·.profile) ==
  some VerifiedCC.C.Profile.base
#guard (cg ["-O2", "-fstrict-overflow", "-fno-wrapv", "-ffp-contract=on", "x.c"]).map (·.profile) ==
  some VerifiedCC.C.Profile.base
#guard (msg ["-fwrapv", "x.c"]).startsWith "lean-cc: '-fwrapv' is not supported: it makes signed addition, subtraction and multiplication wrap"
#guard (msg ["-ftrapv", "x.c"]).startsWith "lean-cc: '-ftrapv' is not supported: it traps on overflow"
#guard (msg ["-fwrapv-pointer", "x.c"]).startsWith "lean-cc: '-fwrapv-pointer' is not supported: it makes pointer addition and subtraction wrap"
#guard (cg ["-fno-wrapv-pointer", "x.c"]).map (·.profile) == some VerifiedCC.C.Profile.base
#guard rejected ["-funsigned-char", "x.c"]
-- `-fcommon` and `-fno-common`, the last given: frontend options
-- (`frontendOptions`), kept with the preprocessor arguments (so the unit
-- record carries them), and refused forwarded to the preprocessor, either
-- of them (a completeness limit: docs/DRIVER.md).
#guard ((ok ["-fcommon", "x.c"]).bind (frontendOptions · |>.toOption)).map (·.fcommon) == some true
#guard ((ok ["-fcommon", "-fno-common", "x.c"]).bind (frontendOptions · |>.toOption)).map (·.fcommon) == some false
#guard ((ok ["-fno-common", "-fcommon", "x.c"]).bind (frontendOptions · |>.toOption)).map (·.fcommon) == some true
#guard ((ok ["-fno-common", "x.c"]).bind (frontendOptions · |>.toOption)).map (·.fcommon) == some false
#guard ((ok ["x.c"]).bind (frontendOptions · |>.toOption)).map (·.fcommon) == some false
#guard (ok ["-fcommon", "x.c"]).map (·.cppArgs) == some #["-fcommon"]
#guard (ok ["-fno-common", "x.c"]).map (·.cppArgs) == some #["-fno-common"]
#guard (ok ["-fcommon", "-fno-common", "x.c"]).map (·.cppArgs) == some #["-fcommon", "-fno-common"]
#guard (ok ["-fno-common", "-fcommon", "x.c"]).map (·.cppArgs) == some #["-fno-common", "-fcommon"]
#guard rejected ["-Wp,-fcommon", "x.c"]
#guard rejected ["-Wp,-fno-common", "x.c"]
#guard rejected ["-Xpreprocessor", "-fcommon", "x.c"]
#guard rejected ["-Xpreprocessor", "-fno-common", "x.c"]
#guard (msg ["-Wp,-fno-common", "x.c"]).startsWith "lean-cc: '-Wp,-fno-common' is not supported: forwarded to the preprocessor"
#guard (msg ["-Wp,-fcommon", "x.c"]).startsWith "lean-cc: '-Wp,-fcommon' is not supported: forwarded to the preprocessor"
#guard (msg ["-Xpreprocessor", "-fcommon", "x.c"]).startsWith "lean-cc: '-Xpreprocessor -fcommon' is not supported: forwarded to the preprocessor"
#guard (msg ["-Xpreprocessor", "-fno-common", "x.c"]).startsWith "lean-cc: '-Xpreprocessor -fno-common' is not supported: forwarded to the preprocessor"
-- A forwarded word the catalogue refuses is named by the argument it
-- came from at its own position: here the first `-fno-common` is `-MT`'s
-- operand, and the refused one is the other argument's, in either order
-- (and `-fwrapv`, whose refusal quotes the whole word too); a refusal
-- that does not quote the whole word is followed by its argument.
#guard (msg ["-Wp,-MT,-fno-common", "-Xpreprocessor", "-fno-common", "x.c"]).startsWith "lean-cc: '-Xpreprocessor -fno-common' is not supported"
#guard (msg ["-Xpreprocessor", "-fno-common", "-Wp,-MT,-fno-common", "x.c"]).startsWith "lean-cc: '-Xpreprocessor -fno-common' is not supported"
#guard (msg ["-Wp,-MT,-fwrapv", "-Wp,-fwrapv", "x.c"]).startsWith "lean-cc: '-Wp,-fwrapv' is not supported"
#guard (msg ["-Wp,-MT,-fdebug-prefix-map=bad", "-Xpreprocessor", "-fdebug-prefix-map=bad", "x.c"]).endsWith
  " (forwarded to the preprocessor in '-Xpreprocessor -fdebug-prefix-map=bad')"
#guard rejected ["-m32", "x.c"]
#guard rejected ["-march=native", "x.c"]
#guard rejected ["-mavx2", "x.c"]
#guard rejected ["-mno-red-zone", "x.c"]
#guard rejected ["-fsanitize=address", "x.c"]
#guard rejected ["-fstack-protector-strong", "x.c"]
#guard rejected ["-ftls-model=initial-exec", "x.c"]
#guard rejected ["-gsplit-dwarf", "x.c"]
#guard rejected ["-fbogus", "x.c"]
#guard rejected ["-ansi", "x.c"]
#guard (ok ["-shared", "x.o"]).any (·.shared)
-- `-shared` does not change the mode of `-c`, `-S` or `-E`, in either order.
#guard (ok ["-shared", "-c", "x.c"]).any (·.mode == .compile)
#guard (ok ["-c", "-shared", "x.c"]).any (·.mode == .compile)
#guard (ok ["-shared", "-S", "x.c"]).any (·.mode == .assemble)
#guard (ok ["-S", "-shared", "x.c"]).any (·.mode == .assemble)
#guard (ok ["-E", "-shared", "x.c"]).any (·.mode == .preprocess)
#guard (ok ["-shared", "-E", "x.c"]).any (·.mode == .preprocess)
#guard (msg ["-Wl,-shared", "x.o"]).startsWith "lean-cc: '-Wl,-shared' is not supported: a shared object is linked by the driver's -shared"
#guard msg ["-static-pie", "x.o"] == "lean-cc: '-static-pie' is not supported: lean-cc does not link static PIEs: a hosted one relocates itself before main (the C library's startup), which nothing models, and no milestone plans them (docs/design/CODE-MODELS.md section 6)"
#guard (msg ["-symbolic", "x.o"]).startsWith "lean-cc: '-symbolic' is not supported: symbolic binding (-symbolic) is not modelled"
#guard (msg ["-Wl,-soname,x,-shared", "x.o"]).startsWith "lean-cc: '-Wl,-soname,x,-shared' is not supported"
#guard (msg ["-Xlinker", "--shared", "x.o"]).startsWith "lean-cc: '-Xlinker --shared' is not supported"
#guard (msg ["-fstack-protector", "x.c"]).endsWith "silently drop the protection"
#guard (msg ["-fbogus", "x.c"]) == "lean-cc: unsupported option '-fbogus' (rejected because it may change semantics)"
-- Accepted: requests for what the compiler already does.
#guard (ok ["-fno-stack-protector", "-fcf-protection=none", "-mno-avx", "-march=x86-64", "x.c"]).isSome

-- Preprocessor, dependency and `-E`-output options go to their own lists.
#guard (ok ["-dM", "-P", "-E", "x.c"]).map (·.cppOutArgs) == some #["-dM", "-P"]
#guard (ok ["-nostdinc", "-undef", "-isysroot", "/s", "x.c"]).map (·.cppArgs) == some #["-nostdinc", "-undef", "-isysroot", "/s"]
#guard (ok ["--sysroot=/s", "x.o"]).map (fun o => (o.cppArgs, o.items)) ==
  some (#["--sysroot=/s"], #[.arg "--sysroot=/s", .input ⟨"x.o", .object⟩])
#guard (ok ["-Wa,--noexecstack", "-Xassembler", "-g", "x.s"]).map (·.asmArgs) ==
  some #["-Wa,--noexecstack", "-Xassembler", "-g"]
#guard (ok ["-T", "s.ld", "-u", "f", "-z", "now", "x.o"]).map (·.items) ==
  some #[.arg "-T", .arg "s.ld", .arg "-u", .arg "f", .arg "-z", .arg "now", .input ⟨"x.o", .object⟩]

-- Standard input.
#guard (ok ["-E", "-"]).map (·.inputs) == some #[⟨"-", .c⟩]
#guard (ok ["-x", "assembler", "-"]).map (fun o => (o.inputs, o.stdinNoLang)) == some (#[⟨"-", .asm⟩], false)
#guard planErr ["-c", "-"] == "lean-cc: -E or -x required when input is from standard input"

-- Plans: -c of C writes assembly to the temporary directory, assembles it
-- to the output, and writes no dependency file unless asked.
#guard compiles ["-c", "x.c"] == some #[("x.c", "/T/0-x.s")]
#guard hostArgs "assemble" ["-c", "x.c", "-o", "sub/y.o"] == some #[#["-c", "-x", "assembler", "/T/0-x.s", "-o", "sub/y.o"]]
#guard hostArgs "deps" ["-c", "x.c"] == some #[]
-- -S of C to the named output, or `STEM.s`.
#guard compiles ["-S", "d/x.c"] == some #[("d/x.c", "x.s")]
#guard compiles ["-S", "x.c", "-o", "-"] == some #[("x.c", "-")]

-- Dependency files of compiled C, named as gcc names them. The
-- compilation writes a private dependency file from the files the
-- frontend's preprocessor read (issue #540), with the target gcc chooses;
-- no host preprocessing pass runs for it. The file is copied to the name
-- gcc chooses once the compilation has succeeded.
private def copies (args : List String) : Option (Array (Array String × String)) :=
  (steps args).map fun ss => ss.filterMap fun | .copy ss d _ => some (ss, d) | _ => none
#guard depSpecs ["-c", "-MD", "x.c"] == some #[{ file := "/T/0-x.d", targets := #[("x.o", true)], phony := false }]
#guard hostArgs "preprocess" ["-c", "-MD", "x.c"] == some #[]
#guard copies ["-c", "-MD", "x.c"] == some #[(#["/T/0-x.d"], "x.d")]
#guard compiles ["-c", "-MD", "x.c"] == some #[("x.c", "/T/0-x.s")]
#guard depSpecs ["-c", "-MMD", "x.c", "-o", "sub/z.o"] == some #[{ file := "/T/0-x.d", targets := #[("sub/z.o", true)], phony := false }]
#guard copies ["-c", "-MMD", "x.c", "-o", "sub/z.o"] == some #[(#["/T/0-x.d"], "sub/z.d")]
-- -MMD is -MD (system headers listed too, a deliberate departure from
-- gcc), alone or with -MD in either order; -MM is -M.
#guard depSpecs ["-c", "-MMD", "-MD", "x.c"] == depSpecs ["-c", "-MD", "x.c"]
#guard depSpecs ["-c", "-MD", "-MMD", "x.c"] == depSpecs ["-c", "-MD", "x.c"]
#guard (parse ["-c", "-MMD", "-MM", "-Wp,-MMD,d.d", "-Xpreprocessor", "-MM", "x.c"]).toOption.map cppUser ==
  some #["-Wp,-MD,d.d", "-Xpreprocessor", "-M", "-MD", "-M"]
#guard (depSpecs ["-S", "-MD", "x.c", "-o", "q.s"]).map (·.map (·.targets)) == some #[#[("q.s", true)]]
#guard copies ["-S", "-MD", "x.c", "-o", "q.s"] == some #[(#["/T/0-x.d"], "q.d")]
#guard (depSpecs ["-S", "-MD", "x.c"]).map (·.map (·.targets)) == some #[#[("x.o", true)]]
#guard copies ["-S", "-MD", "x.c"] == some #[(#["/T/0-x.d"], "x.d")]
#guard (depSpecs ["-MD", "x.c", "-o", "prog"]).map (·.map (·.targets)) == some #[#[("prog", true)]]
#guard copies ["-MD", "x.c", "-o", "prog"] == some #[(#["/T/0-x.d"], "prog.d")]
#guard (depSpecs ["-MD", "x.c"]).map (·.map (·.targets)) == some #[#[("x.o", true)]]
#guard copies ["-MD", "x.c"] == some #[(#["/T/0-x.d"], "a-x.d")]
-- A user's -MF, -MT, -MQ and -MP are kept, and no default target is added.
#guard depSpecs ["-c", "-MD", "-MF", "f.d", "-MT", "t", "-MQ", "q", "-MP", "x.c"] ==
  some #[{ file := "/T/0-x.d", targets := #[("t", false), ("q", true)], phony := true }]
#guard copies ["-c", "-MD", "-MF", "f.d", "-MT", "t", "x.c"] == some #[(#["/T/0-x.d"], "f.d")]
-- -###: the compilation shows the dependency options it carries out.
#guard (steps ["-c", "-MD", "-MQ", "q", "-MT", "t", "x.c"]).map (·.filterMap fun s => match s with | .compile .. => some (showStep s) | _ => none) ==
  some #[" \"lean-cc\" \"-cc1\" \"x.c\" \"-o\" \"/T/0-x.s\" \"-MD\" \"-MF\" \"/T/0-x.d\" \"-MT\" \"t\" \"-MQ\" \"q\""]
-- -MG needs -M or -MM, as GCC's preprocessor says; a plan is not refused.
#guard planErr ["-c", "-MD", "-MG", "x.c"] == mgDepMsg
#guard planErr ["-###", "-c", "-MD", "-MG", "x.c"] == ""
-- An empty -MQ target (GCC's preprocessor fails on it) is refused; an
-- empty -MT target is GCC's too.
#guard planErr ["-c", "-MD", "-MQ", "", "x.c"] == emptyTargetMsg "-MQ "
#guard planErr ["-c", "-MD", "-MQ", ".//", "x.c"] == emptyTargetMsg "-MQ .//"
#guard planErr ["-c", "-MD", "-MT", "", "x.c"] == ""
#guard planErr ["-###", "-c", "-MD", "-MQ", "", "x.c"] == ""
-- -###: GCC's target order (`DepFile.orderTargets`).
#guard (steps ["-c", "-MD", "-MT", "x", "-MQ", "p", "-MQ", "q", "x.c"]).map (·.filterMap fun s => match s with | .compile .. => some (showStep s) | _ => none) ==
  some #[" \"lean-cc\" \"-cc1\" \"x.c\" \"-o\" \"/T/0-x.s\" \"-MD\" \"-MF\" \"/T/0-x.d\" \"-MT\" \"x\" \"-MQ\" \"q\" \"-MQ\" \"p\""]
-- A dependency output forwarded with -Wp, or -Xpreprocessor cannot be kept
-- private when compiling C (the preprocessor reads it after the driver's
-- own -MF), so it is refused.
#guard (planErr ["-c", "-MD", "-Wp,-MF,g.d", "x.c"]).startsWith "lean-cc: '-MF' is not supported: a dependency-output option given through -Wp,"
#guard (planErr ["-c", "-MD", "-Wp,-MF,g.d", "-MF", "f.d", "x.c"]).startsWith "lean-cc: '-MF' is not supported"
#guard (planErr ["-c", "-MD", "-Xpreprocessor", "-MF", "-Xpreprocessor", "g.d", "x.c"]).startsWith "lean-cc: '-MF' is not supported"
#guard (planErr ["-c", "-Wp,-MD,g.d", "x.c"]).startsWith "lean-cc: '-MD' is not supported"
#guard (planErr ["-S", "-Wp,-MMD,g.d", "x.c"]).startsWith "lean-cc: '-MMD' is not supported"
#guard planErr ["-c", "-MD", "-Wp,-MT,t", "x.c"] == ""
-- ... but not for assembly, which the host gcc preprocesses itself.
#guard planErr ["-c", "-Wp,-MD,g.d", "x.S"] == ""
-- -save-temps keeps the preprocessed source, as gcc does, from a host side
-- pass that writes no dependency file.
#guard (hostArgs "preprocess" ["-c", "-save-temps", "-MD", "-MT", "t", "x.c"]).map (·.map fun a =>
  has a ["-o", "x.i"] && !a.contains "-MD" && !a.contains "-MF" && !a.contains "-MT") == some #[true]
#guard compiles ["-c", "-save-temps", "-MD", "x.c"] == some #[("x.c", "x.s")]
#guard ppOuts ["-c", "-save-temps", "-MD", "x.c"] == some #["x.i"]
#guard (depSpecs ["-c", "-save-temps", "-MD", "x.c"]).map (·.map (·.file)) == some #["/T/0-x.d"]
-- The backend is given the user's C source (the frontend preprocesses it).
#guard (steps ["-c", "-save-temps", "-MD", "x.c"]).map (fun ss => ss.filterMap fun | .compile src _ _ => some (src.path, src.lang == .c) | _ => none) ==
  some #[("x.c", true)]
-- The steps' order: compile (writing the private dependency file),
-- assemble, then publish the dependency file (none is left if the
-- compilation fails); -H adds the side pass first.
#guard (steps ["-c", "-MD", "x.c"]).map (fun ss => ss.map fun | .compile .. => "compile" | .host s .. => s | .copy .. => "copy") ==
  some #["compile", "assemble", "copy"]
#guard (steps ["-c", "-H", "-MD", "x.c"]).map (fun ss => ss.map fun | .compile .. => "compile" | .host s .. => s | .copy .. => "copy") ==
  some #["preprocess", "compile", "assemble", "copy"]
-- Standard input is named by one step only (C from standard input is
-- refused when run, `cPreflight`).
#guard (steps ["-x", "c", "-MD", "-c", "-", "-o", "s.o"]).map (fun ss =>
  (ss.filter fun | .host _ _ a _ => a.contains "-" | .compile i _ _ => i.path == "-" | _ => false).size) == some 1
#guard compiles ["-x", "c", "-MD", "-c", "-", "-o", "s.o"] == some #[("-", "/T/0--.s")]
-- With -c, gcc's object replaces a dependency file of the same name; with
-- -S, gcc's dependency file replaces the assembly.
#guard copies ["-c", "-MD", "x.c", "-o", "out.d"] == some #[]
#guard copies ["-c", "-MD", "-MF", "x.o", "x.c"] == some #[]
#guard copies ["-S", "-MD", "x.c", "-o", "out.d"] == some #[(#["/T/0-x.d"], "out.d")]
-- The host preprocessing pass of C (-save-temps, -H, -E)
-- predefines what the frontend's profile does (`profileCppArgs`: no Annex
-- F, no VLAs, atomics or complex types), before the user's -D/-U, which
-- win; assembly with preprocessing does not get them.
#guard (hostArgs "preprocess" ["-c", "-save-temps", "-DX=1", "x.c"]).map (·.map fun a =>
  has a profileCppArgs.toList && has a (profileCppArgs.toList ++ ["-DX=1"])) == some #[true]
#guard (match parse ["-E", "x.c"] with
  | .ok o => (planPreprocess o hostCpp).toOption.map (·.steps.map fun | .host _ _ a _ => has a profileCppArgs.toList | _ => false)
  | .error _ => none) == some #[true]
#guard (match parse ["-E", "x.S"] with
  | .ok o => (planPreprocess o hostCpp).toOption.map (·.steps.map fun | .host _ _ a _ => !has a ["-D__STDC_NO_VLA__=1"] | _ => false)
  | .error _ => none) == some #[true]

-- A dependency target given through the preprocessor options is respected.
#guard (depSpecs ["-c", "-MD", "-Wp,-MT,custom", "x.c"]).map (·.map (·.targets)) == some #[#[("custom", false)]]
#guard (match parse ["-E", "-MD", "-Wp,-MT,custom", "x.c", "-o", "out.i"] with
  | .ok o => (planPreprocess o hostCpp).toOption.map (·.steps.map fun | .host _ _ a _ => !has a ["-MQ"] && has a ["-MF", "out.d"] | _ => false)
  | .error _ => none) == some #[true]
#guard (match parse ["-E", "-MD", "-Xpreprocessor", "-MQ", "q", "x.c"] with
  | .ok o => (planPreprocess o hostCpp).toOption.map (·.steps.map fun | .host _ _ a _ => !has a ["-MQ", "x.o"] | _ => false)
  | .error _ => none) == some #[true]
-- -M of standard input needs -E or -x, as in gcc.
#guard (match parse ["-M", "-"] with
  | .ok o => (match planPreprocess o hostCpp with | .error e => e | .ok _ => "")
  | .error _ => "") == "lean-cc: -E or -x required when input is from standard input"
#guard (match parse ["-M", "-x", "c", "-"] with | .ok o => (planPreprocess o hostCpp).toOption.isSome | .error _ => false)
#guard (match parse ["-E", "-M", "-"] with | .ok o => (planPreprocess o hostCpp).toOption.isSome | .error _ => false)
-- -E -MD of C, through the C preprocessor command.
#guard (match parse ["-E", "-MD", "x.c", "-o", "out.i"] with
  | .ok o => (planPreprocess o hostCpp).toOption.map (·.steps.map fun | .host _ _ a _ => has a ["-MF", "out.d", "-MQ", "x.o", "-o", "out.i"] | _ => false)
  | .error _ => none) == some #[true]

-- -save-temps names for compiled C.
-- The preprocessed source is saved too, with or without a dependency file.
#guard compiles ["-c", "-save-temps", "x.c"] == some #[("x.c", "x.s")]
#guard ppOuts ["-c", "-save-temps", "x.c"] == some #["x.i"]
#guard (hostArgs "preprocess" ["-c", "-save-temps", "x.c"]).map (·.map fun a => has a ["-o", "x.i"] && !a.contains "-MF") == some #[true]
#guard copies ["-c", "-save-temps", "x.c"] == some #[]
#guard compiles ["-c", "-save-temps", "x.c", "-o", "sub/y.o"] == some #[("x.c", "sub/y.s")]
#guard ppOuts ["-c", "-save-temps", "x.c", "-o", "sub/y.o"] == some #["sub/y.i"]
#guard compiles ["-save-temps", "x.c", "-o", "sub/prog"] == some #[("x.c", "sub/prog-x.s")]
#guard ppOuts ["-save-temps", "x.c", "-o", "sub/prog"] == some #["sub/prog-x.i"]
#guard compiles ["-save-temps", "x.c"] == some #[("x.c", "a-x.s")]
#guard ppOuts ["-save-temps", "x.c"] == some #["a-x.i"]
#guard compiles ["-S", "-save-temps", "x.c"] == some #[("x.c", "x.s")]
#guard ppOuts ["-S", "-save-temps", "x.c"] == some #["x.i"]
-- Without -save-temps or a dependency file, the backend reads the C input itself.
#guard compiles ["-c", "x.c"] == some #[("x.c", "/T/0-x.s")]
#guard (hostArgs "link" ["-save-temps", "x.c", "-o", "p"]) == some #[#["p-x.o", "-o", "p"]]

-- Link order: compiled objects, assembled objects and libraries in command-line order.
#guard hostArgs "link" ["a.c", "-lm", "b.s", "c.o", "-Wl,--as-needed", "d.a", "-o", "p"] ==
  some #[#["/T/0-a.o", "-lm", "/T/1-b.o", "c.o", "-Wl,--as-needed", "d.a", "-o", "p"]]

-- Assembler options: passed to the user's assembly; with C input only
-- those true of the generated code are accepted.
#guard (hostArgs "assemble" ["-c", "-Wa,-al", "x.s"]).map (·.map (has · ["-Wa,-al"])) == some #[true]
#guard (hostArgs "assemble" ["-c", "-Wa,--noexecstack", "x.c"]).map (·.map (has · ["-Wa,--noexecstack"])) == some #[true]
#guard (planErr ["-c", "-Wa,-al", "x.c"]).startsWith "lean-cc: assembler option '-al' applies only to assembly inputs"

-- Output conflicts, as gcc.
#guard planErr ["-c", "a.c", "b.c", "-o", "x.o"] == "lean-cc: cannot specify -o with -c and multiple files"
#guard planErr ["-S", "a.c", "b.c", "-o", "x.s"] == "lean-cc: cannot specify -o with -S and multiple files"

-- Helpers.
#guard withExt "sub/x.o" "d" == "sub/x.d"
#guard withExt "prog" "d" == "prog.d"
#guard withExt "a.b/prog" "d" == "a.b/prog.d"
-- Issue #19: a dependency file after `-o` drops the suffix from the last
-- `.` of the file name, the first character of a hidden file's included.
#guard depWithExt ".out" == ".d"
#guard depWithExt "sub/.out" == "sub/.d"
#guard depWithExt "a.b/prog" == "a.b/prog.d"
#guard depWithExt "x.tar.gz" == "x.tar.d"
#guard depWithExt "sub/x.o" == "sub/x.d"
#guard depWithExt "dir.dot/" == "dir.dot/.d"
#guard depWithExt "d.x/y" == "d.x/y.d"
#guard (ok ["-E", "-MD", "x.c", "-o", ".out"]).map (depFileDefault · ⟨"x.c", .c⟩) == some ".d"
#guard dropExt "sub/y.o" == "sub/y"
#guard dropExt "a.b/y" == "a.b/y"
#guard quoteWord "a \"b\"\\" == "\"a \\\"b\\\"\\\\\""

-- The tool-selection options reach the assembly of generated code.
#guard (hostArgs "assemble" ["-B", "/p/", "--sysroot=/s", "-c", "x.c"]).map (·.map (has · ["-B/p/", "--sysroot=/s"])) == some #[true]

-- `-fhosted` gives builtins back (as gcc), keeping per-function exclusions.
#guard (cg ["-ffreestanding", "-fhosted", "x.c"]).map (fun c => (c.freestanding, c.noBuiltin)) == some (false, false)
#guard (cg ["-fno-builtin-memcpy", "-fno-builtin", "-fhosted", "x.c"]).map (fun c => (c.noBuiltin, c.noBuiltinFns)) ==
  some (false, #["memcpy"])
#guard (cg ["-fhosted", "-ffreestanding", "x.c"]).map (fun c => (c.freestanding, c.noBuiltin)) == some (true, true)

-- What the verified backend refuses, for C inputs only.
private def refusal (args : List String) : Option String :=
  (ok args).bind fun o => o.inputs.findSome? (verifiedRefusal o.codegen)
/-- Parsed, and not refused by the verified backend (`refusal` alone is
`none` on a parse failure too). -/
private def honoured (args : List String) : Bool := (ok args).isSome && refusal args == none
#guard honoured ["f.c", "-O2", "-fomit-frame-pointer", "-fno-builtin", "-fpie", "-fno-pie", "-fvisibility=default", "-g0"]
-- Default and hidden visibility are honoured (#245); protected and internal are not.
#guard honoured ["f.c", "-fvisibility=hidden"]
#guard honoured ["f.c", "-fvisibility=hidden", "-fvisibility=default"]
#guard (refusal ["f.c", "-fvisibility=protected"]).map (·.startsWith "lean-cc: '-fvisibility=protected' is not supported") == some true
#guard (refusal ["f.c", "-fvisibility=internal"]).map (·.startsWith "lean-cc: '-fvisibility=internal' is not supported") == some true
#guard (cg ["-fvisibility=hidden", "x.c"]).map (·.hidden) == some true
#guard (cg ["-fvisibility=hidden", "-fvisibility=default", "x.c"]).map (·.hidden) == some false
-- Per-function and per-object sections are layout requests, honoured as
-- no-ops (one section of each kind per unit; the split is #244's).
#guard honoured ["f.c", "-ffunction-sections"]
#guard honoured ["f.c", "-fdata-sections"]
#guard honoured ["f.c", "-ffunction-sections", "-fdata-sections", "-fno-function-sections"]
-- Each pair, both orders: the last wins, and the other field is kept.
#guard (cg ["-ffunction-sections", "x.c"]).map (fun c => (c.functionSections, c.dataSections)) == some (true, false)
#guard (cg ["-fdata-sections", "x.c"]).map (fun c => (c.functionSections, c.dataSections)) == some (false, true)
#guard (cg ["-ffunction-sections", "-fdata-sections", "-fno-function-sections", "x.c"]).map
  (fun c => (c.functionSections, c.dataSections)) == some (false, true)
#guard (cg ["-fdata-sections", "-fno-function-sections", "-ffunction-sections", "x.c"]).map
  (fun c => (c.functionSections, c.dataSections)) == some (true, true)
#guard (cg ["-fdata-sections", "-ffunction-sections", "x.c"]).map
  (fun c => (c.functionSections, c.dataSections)) == some (true, true)
-- A disable with its companion off leaves the companion off.
#guard (cg ["-ffunction-sections", "-fno-function-sections", "x.c"]).map
  (fun c => (c.functionSections, c.dataSections)) == some (false, false)
#guard (cg ["-fdata-sections", "-fno-data-sections", "x.c"]).map
  (fun c => (c.functionSections, c.dataSections)) == some (false, false)
-- Either stack-clash spelling after the section flags keeps them.
#guard (cg ["-ffunction-sections", "-fdata-sections", "-fstack-clash-protection", "x.c"]).map
  (fun c => (c.functionSections, c.dataSections, c.stackClashProtection)) == some (true, true, true)
#guard (cg ["-ffunction-sections", "-fdata-sections", "-fstack-clash-protection", "-fno-stack-clash-protection", "x.c"]).map
  (fun c => (c.functionSections, c.dataSections, c.stackClashProtection)) == some (true, true, false)
#guard (cg ["-ffunction-sections", "-fdata-sections", "-fno-data-sections", "x.c"]).map
  (fun c => (c.functionSections, c.dataSections)) == some (true, false)
#guard (cg ["-ffunction-sections", "-fno-data-sections", "-fdata-sections", "x.c"]).map
  (fun c => (c.functionSections, c.dataSections)) == some (true, true)
-- -fstack-clash-protection: accepted and recorded; every compile gives
-- its guarantee (compile_stackFrontier, docs/TRUST.md *The finite stack*).
#guard honoured ["f.c", "-fstack-clash-protection"]
-- Accepted flags are forwarded to the host steps of the user's own
-- preprocessing and assembly, these as others.
#guard (ok ["-fstack-clash-protection", "-ffunction-sections", "-fdata-sections", "-O3", "x.c"]).map (·.cppFlags) ==
  some #["-fstack-clash-protection", "-ffunction-sections", "-fdata-sections", "-O3"]
-- ... and reach the planned host commands for a user's `.S` input.
#guard (hostArgs "assemble" ["-c", "-fstack-clash-protection", "-ffunction-sections", "-fdata-sections", "-O3", "m.S"]).map
  (·.map fun a => ["-fstack-clash-protection", "-ffunction-sections", "-fdata-sections", "-O3"].all a.contains) == some #[true]
#guard (hostArgs "preprocess" ["-S", "-fstack-clash-protection", "-ffunction-sections", "-fdata-sections", "-O3", "m.S"]).map
  (·.map fun a => ["-fstack-clash-protection", "-ffunction-sections", "-fdata-sections", "-O3"].all a.contains) == some #[true]
#guard (cg ["-fstack-clash-protection", "x.c"]).map (·.stackClashProtection) == some true
#guard (cg ["-fstack-clash-protection", "-fno-stack-clash-protection", "x.c"]).map (·.stackClashProtection) == some false
#guard (cg ["-fno-stack-clash-protection", "-fstack-clash-protection", "x.c"]).map (·.stackClashProtection) == some true
#guard (cg ["x.c"]).map (·.stackClashProtection) == some false
-- The other hardening options stay refused until milestone 11.
#guard (msg ["-fstack-protector-strong", "x.c"]).startsWith "lean-cc: '-fstack-protector-strong' is not supported: the hardening options arrive in milestone 11"
-- The flags `leanc --print-cflags` gives at v4.37.0 (the x86-64 Linux
-- distribution's wrapper; the include path a placeholder), with the
-- release build's `-O3 -DNDEBUG`, which the Lake fixture's custom target
-- passes itself: all accepted by the verified backend, `-fPIC` (PIC
-- level 2, PIC PR 6a) and `-fvisibility=hidden` (#245) included.
private def leancFlags : List String :=
  ["-I", "/opt/lean/include", "-fstack-clash-protection", "-ffp-contract=off", "-fdata-sections",
   "-ffunction-sections", "-fPIC", "-fvisibility=hidden", "-O3", "-DNDEBUG"]
#guard (cg ((leancFlags.filter (· != "-fvisibility=hidden")) ++ ["x.c"])).map (fun c => (c.pie, c.pic)) == some (some 0, 2)
#guard (ok ((leancFlags.filter (· != "-fPIC")) ++ ["f.c"])).isSome
#guard honoured ((leancFlags.filter (· != "-fPIC")) ++ ["-fPIE", "f.c"])
#guard honoured (leancFlags ++ ["f.c"])
-- The whole set together: PIC level 2 and hidden visibility, neither
-- clearing the other.
#guard (cg (leancFlags ++ ["x.c"])).map (fun c => (c.pie, c.pic, c.hidden)) == some (some 0, 2, true)
-- `-O3` is recorded as given; that it means `-O2` (no optional
-- optimisation is specific to it) is checked on the assembly
-- (tests/driver/flags.sh).
#guard (cg ((leancFlags.filter (· != "-fPIC")) ++ ["x.c"])).map (·.optLevel) == some .O3
#guard (cg ((leancFlags.filter (· != "-fPIC")) ++ ["x.c"])).map
  (fun c => (c.functionSections, c.dataSections, c.stackClashProtection)) == some (true, true, true)
-- Debug information (D1b3a): levels 1 and 2 are honoured, with the
-- DWARF version as an independent setting, as GCC 11.5 has them.
#guard ["-g", "-g1", "-g2", "-ggdb", "-ggdb1", "-ggdb2", "-gdwarf", "-gdwarf-4", "-g3 -g0", "-g3 -g2"].all fun a =>
  honoured ("f.c" :: a.splitOn " ")
#guard (refusal ["f.c", "-g3"]).map (·.startsWith "lean-cc: '-g3' is not supported") == some true
#guard (refusal ["f.c", "-ggdb3"]).map (·.startsWith "lean-cc: '-g3' is not supported") == some true
-- A bare `-g` or `-ggdb` does not lower an earlier `-g3`; it raises `-g1`.
#guard (refusal ["f.c", "-g3", "-g"]).isSome && (refusal ["f.c", "-g3", "-ggdb"]).isSome
#guard ([["-g1", "-g"], ["-g1", "-ggdb"], ["-g1", "-gdwarf-4"], ["-g2", "-g1"], ["-gdwarf-4", "-g0"], ["-g0", "-gdwarf-4"],
    ["-gdwarf-4", "-gdwarf"], ["-gdwarf"], ["-g"]].map fun a => (cg ("f.c" :: a)).map fun c => (c.debugLevel, c.dwarfVersionOf)) ==
  [some (2, 5), some (2, 5), some (2, 4), some (1, 5), some (0, 4), some (2, 4), some (2, 4), some (2, 5), some (2, 5)]
-- The modifiers at a debug level above 0: a positive one is refused, by
-- its last spelling; a negative one is honoured; at level 0 all are.
#guard ["-gcolumn-info", "-gstrict-dwarf", "-grecord-gcc-switches", "-gstatement-frontiers", "-gvariable-location-views",
    "-ginline-points", "-gas-locview-support", "-gz", "-gz=zlib"].all fun m =>
  (refusal ["f.c", "-g", m]).map (·.startsWith s!"lean-cc: '{m}' is not supported") == some true && honoured ["f.c", "-g0", m]
#guard ["-gno-column-info", "-gno-strict-dwarf", "-gno-record-gcc-switches", "-gno-statement-frontiers",
    "-gno-variable-location-views", "-gno-inline-points", "-gno-as-locview-support", "-gno-pubnames", "-gno-gnu-pubnames",
    "-gno-split-dwarf", "-gz=none"].all fun m => honoured ["f.c", "-g", m]
#guard honoured ["f.c", "-g", "-gcolumn-info", "-gno-column-info"] && honoured ["f.c", "-g", "-gz", "-gz=none"]
#guard (refusal ["f.c", "-g", "-gno-column-info", "-gcolumn-info"]).isSome
#guard (refusal ["f.c", "-gsplit-dwarf"]).isNone && (ok ["f.c", "-gsplit-dwarf"]).isNone
-- `-fdebug-prefix-map=` is honoured at every level (D1b3b: the compiler
-- maps the names it writes); the unit is compiled with the maps, in
-- command-line order, at a debug level above 0, and with none at level 0.
#guard honoured ["f.c", "-g", "-fdebug-prefix-map=/a=/b"] && honoured ["f.c", "-g1", "-fdebug-prefix-map=/a=/b"]
#guard honoured ["f.c", "-g0", "-fdebug-prefix-map=/a=/b"]
#guard (cg ["f.c", "-g", "-fdebug-prefix-map=/a=/b", "-fdebug-prefix-map=/c=/d"]).map (·.debugPrefixMap) ==
  some [("/a", "/b"), ("/c", "/d")]
#guard (cg ["f.c", "-g0", "-fdebug-prefix-map=/a=/b"]).map (·.debugPrefixMap) == some []
#guard (cg ["f.c", "-fdebug-prefix-map=/a=/b"]).map (·.debugPrefixMap) == some []
-- Split at the last `=`, as GCC 11.5 splits it; `-ffile-prefix-map=`
-- is not a debug map here (refused with C input, R3).
#guard (cg ["f.c", "-g", "-fdebug-prefix-map=/d/e=q=/Z", "-fdebug-prefix-map==/E"]).map (·.debugPrefixMap) ==
  some [("/d/e=q", "/Z"), ("", "/E")]
#guard Driver.debugMapOf? "-fdebug-prefix-map=/d=/x=y" == some ("/d=/x", "y")
#guard Driver.debugMapOf? "-fdebug-prefix-map=/d" == none
-- Without `=`, refused at any level, as GCC refuses it.
#guard ["-g", "-g0"].all fun g => (ok ["f.c", g, "-fdebug-prefix-map=/d"]).isNone
#guard (ok ["f.c", "-g", "-fdebug-prefix-map=/d=/e"]).isSome
-- The verified backend always emits CFI (asynchronous unwind tables):
-- either kind of table, and unwinding through its frames, is honoured, and
-- asking for none is accepted (the tables are emitted all the same).
#guard honoured ["f.c", "-fasynchronous-unwind-tables"]
#guard honoured ["f.c", "-funwind-tables", "-fno-asynchronous-unwind-tables"]
#guard honoured ["f.c", "-fasynchronous-unwind-tables", "-fno-unwind-tables"]
#guard honoured ["f.c", "-fno-unwind-tables", "-fno-asynchronous-unwind-tables"]
#guard honoured ["f.c", "-fexceptions"]
-- The two kinds of unwind tables are separate requests, as in gcc.
#guard (cg ["-funwind-tables", "-fno-asynchronous-unwind-tables", "x.c"]).map (fun c => (c.unwindTables, c.asyncUnwindTables)) == some (some true, some false)
-- The verified backend's frames are addressed from %rsp: no frame pointer.
#guard (refusal ["f.c", "-fno-omit-frame-pointer"]).map (·.startsWith "lean-cc: '-fno-omit-frame-pointer'") == some true
#guard (refusal ["f.c", "-fno-plt"]).isSome
-- Other inputs are not compiled by it.
#guard honoured ["x.s", "lib.o", "-fvisibility=hidden", "-g"]

-- The link of C compiled here: freestanding with -nostdlib (static,
-- non-PIE, the driver's startup first, relocations kept), refused with
-- -pie; outside the check's scope otherwise, refused under
-- -fvcc-require-image-check.
private def linkRef (args : List String) : Option String := (ok args).bind linkRefusal
#guard (ok ["-nostdlib", "a.c"]).map isFreestanding == some true
#guard (ok ["a.c", "-Wl,-nostdlib"]).map isFreestanding == some false
#guard (ok ["-nostdlib", "a.c", "-lfoo"]).map (fun o => (freestandingLink o "/S/start.o").items) ==
  some #[.arg "-static", .arg "-no-pie", .arg "-Wl,--emit-relocs", .arg "/S/start.o", .arg "-nostdlib",
    .input ⟨"a.c", .c⟩, .arg "-lfoo"]
#guard linkRef ["-nostdlib", "a.c"] == none
#guard linkRef ["-nostdlib", "-fvcc-require-image-check", "a.c"] == none
#guard linkRef ["a.c"] == none
#guard linkRef ["-fvcc-require-image-check", "a.c"] == none
-- A PIE and a non-PIE are both checked (milestone 6).
#guard linkRef ["-fvcc-require-image-check", "-pie", "a.c"] == none
#guard linkRef ["-fvcc-require-image-check", "-no-pie", "a.c"] == none
#guard (linkRef ["-nostdlib", "-pie", "a.c"]).map (·.startsWith "lean-cc: '-pie' is not supported") == some true
-- Only links of C compiled here are concerned, and, under
-- -fvcc-require-image-check, a final link with no C compiled here, which
-- the driver cannot check, is refused (PR 21's ninth and tenth reviews).
#guard (linkRef ["-fvcc-require-image-check", "a.o"]).map (·.startsWith "lean-cc: -fvcc-require-image-check: a link of an executable with no C compiled") == some true
#guard (linkRef ["-fvcc-require-image-check", "-lfoo"]).isSome
#guard (linkRef ["-fvcc-require-image-check", "x.s"]).isSome
#guard linkRef ["a.o"] == none
#guard linkRef ["-fvcc-require-image-check", "-c", "a.c"] == none
#guard linkRef ["-pie", "-nostdlib", "-S", "a.c"] == none
-- No `-pie` or `-no-pie` of the driver's: gcc's own default, or the user's.
#guard (ok ["a.c", "-no-pie"]).map (fun o => (hostLink o).items) ==
  some #[.arg "-Wl,-z,now", .arg "-Wl,--emit-relocs", .input ⟨"a.c", .c⟩, .arg "-no-pie"]
#guard (ok ["a.c"]).map (fun o => (hostLink o).items) ==
  some #[.arg "-Wl,-z,now", .arg "-Wl,--emit-relocs", .input ⟨"a.c", .c⟩]
#guard (uncheckedNote "prog" "-static links the host C library statically").startsWith "lean-cc: note: prog: the linked-image check was not run: -static"

-- Standard input's default dependency target under -E is `-`, as gcc's.
#guard (match parse ["-E", "-MD", "-x", "c", "-", "-o", "out.i"] with
  | .ok o => (planPreprocess o hostCpp).toOption.map (·.steps.map fun | .host _ _ a _ => has a ["-MF", "out.d", "-MQ", "-"] | _ => false)
  | .error _ => none) == some #[true]
#guard (depSpecs ["-c", "-MD", "-x", "c", "-", "-o", "s.o"]).map (·.map (·.targets)) == some #[#[("s.o", true)]]

-- Tool selectors are options, recorded when parsed; an operand that looks
-- like one is not.
#guard (ok ["-include", "-Btools/header", "-c", "x.c"]).map (·.tools) == some #[]
#guard (hostArgs "assemble" ["-include", "-Btools/header", "-c", "x.c"]).map (·.map fun a => !a.contains "-Btools/header") == some #[true]
#guard (ok ["-B", "p/", "--sysroot", "/s", "-fuse-ld=gold", "x.o"]).map (·.tools) == some #[#["-Bp/"], #["--sysroot=/s"], #["-fuse-ld=gold"]]
#guard (ok ["-fuse-ld=gold", "-B", "p/", "x.o"]).map hostQueryArgs == some #["-m64", "-fuse-ld=gold", "-Bp/"]
#guard (hostArgs "assemble" ["-fuse-ld=gold", "-c", "x.c"]).map (·.map fun a => !a.contains "-fuse-ld=gold") == some #[true]

-- Round 3: one operand-aware model for every tool's arguments.
-- The dependency helpers read the parsed options: `-MT -MFcustom`'s target is `-MFcustom`.
#guard copies ["-c", "-MD", "-MT", "-MFcustom", "x.c"] == some #[(#["/T/0-x.d"], "x.d")]
#guard (depSpecs ["-c", "-MD", "-MT", "-MFcustom", "x.c"]).map (·.map (·.targets)) == some #[#[("-MFcustom", false)]]
-- -M/-MM give the dependency-only mode its default target, whatever -c says.
#guard (match parse ["-MM", "-c", "-MD", "x.c", "-o", "all.d"] with
  | .ok o => (planPreprocess o hostCpp).toOption.map (·.steps.map fun | .host _ _ a _ => has a ["-MF", "all.d", "-MQ", "x.o"] | _ => false)
  | .error _ => none) == some #[true]
-- A dependency file the driver names as the link's output is not
-- written there: not published for C, `/dev/null` for `.S`.
#guard copies ["-MD", "x.c", "-o", "app.d"] == some #[]
#guard (steps ["-MD", "x.S", "-o", "./app.d"]).map (·.any fun | .host "assemble" _ a _ _ => has a ["-MF", "/dev/null"] | _ => false) == some true
#guard (copies ["-MD", "x.c", "-o", "app"]).map (·.map (·.2)) == some #["app.d"]
-- Without -MD there is no dependency option to give: none for `.S`.
#guard (steps ["x.S", "-o", "app.d"]).map (·.any fun | .host "assemble" _ a _ _ => a.contains "-MF" | _ => false) == some false
-- A dependency path naming the object is compared as a path.
#guard copies ["-c", "-MD", "-MF", "./output.o", "x.c", "-o", "output.o"] == some #[]
#guard copies ["-c", "-MD", "-MF", "sub//./o.o", "x.c", "-o", "sub/o.o"] == some #[]
#guard (steps ["-c", "-MD", "-MF", "../d/o.o", "x.c", "-o", "o.o"]).map (·.toList.filterMap fun | .copy _ d _ => some d | _ => none) ==
  some ["../d/o.o"]
-- ... and, when it is run, as a file (#572): a copy to another name of
-- -c's object (sub/../out.o, a symbolic link) is skipped, as GCC's object
-- replaces the dependency file it wrote there. Not for -S, where GCC's
-- dependency file replaces the assembly, nor for -MF -.
#guard (steps ["-c", "-MD", "-MF", "sub/../out.o", "x.c", "-o", "out.o"]).map (·.toList.filterMap fun
    | .copy s d k => some (s, d, k) | _ => none) == some [(#["/T/0-x.d"], "sub/../out.o", #["out.o"])]
#guard (steps ["-S", "-MD", "-MF", "sub/../out.s", "x.c", "-o", "out.s"]).map (·.toList.filterMap fun
    | .copy _ _ k => some k | _ => none) == some [#[]]
#guard (steps ["-c", "-MD", "-MF", "-", "x.c", "-o", "out.o"]).map (·.toList.filterMap fun
    | .copy _ _ k => some k | _ => none) == some [#[]]
-- With -c every copy keeps every object of the invocation: a shared file
-- that is another name of one (-MF sub/../b.o, the .S units writing it
-- privately), or one unit's file that is another unit's object.
#guard (steps ["-c", "-MD", "-MF", "sub/../b.o", "a.S", "b.S"]).map (·.toList.filterMap fun
    | .copy s d k => some (s, d, k) | _ => none) == some [(#["/T/dep-0.d", "/T/dep-1.d"], "sub/../b.o", #["a.o", "b.o"])]
#guard (steps ["-c", "-MD", "-MF", "a.o", "a.c", "b.c"]).map (·.toList.filterMap fun
    | .copy s d k => some (s, d, k) | _ => none) == some [(#["/T/1-b.d"], "a.o", #["a.o", "b.o"])]
-- Units with one dependency file (a link of several inputs with -o, one
-- -MF for several): each writes its own, and one copy after the last
-- publishes them all, in order (GCC keeps only the last unit's rule).
#guard (steps ["-MD", "a.c", "b.c", "-o", "app"]).map (·.toList.filterMap fun
    | .copy s d k => some (s, d, k) | _ => none) == some [(#["/T/0-a.d", "/T/1-b.d"], "app.d", #[])]
#guard (steps ["-c", "-MD", "-MF", "all.d", "a.c", "b.c"]).map (·.toList.filterMap fun
    | .copy s d _ => some (s, d) | _ => none) == some [(#["/T/0-a.d", "/T/1-b.d"], "all.d")]
#guard (steps ["-MD", "a.c", "s.S", "-o", "app"]).map (·.toList.filterMap fun
    | .copy s d _ => some (s, d)
    | .host "assemble" _ a _ _ => if a.contains "assembler-with-cpp" then some (a.extract (a.size - 2) a.size, "MF") else none
    | _ => none) == some [(#["-MF", "/T/dep-0.d"], "MF"), (#["/T/0-a.d", "/T/dep-0.d"], "app.d")]
-- The assembly's private file is its last -MF (gcc takes the last), and a
-- -MT target spelled -MF is left as it is.
#guard (steps ["-MD", "-MF", "all.d", "-MT", "-MF", "m.S", "n.S", "-o", "app"]).map (·.toList.filterMap fun
    | .host "assemble" _ a _ _ => some ((a.extract (a.size - 2) a.size).toList, has a ["-MT", "-MF"]) | _ => none) ==
  some [(["-MF", "/T/dep-0.d"], true), (["-MF", "/T/dep-1.d"], true)]
-- A dependency file forwarded with -Wp, or -Xpreprocessor (assembly only:
-- refused with C) is gcc's to write, each unit's in turn: the host steps
-- keep the forwarded words, with no -MF of the driver's after them.
#guard (steps ["-MD", "-MF", "d.d", "-Wp,-MF,all.d", "m.S", "n.S", "-o", "app"]).map (·.toList.filterMap fun
    | .copy .. => some none | .host "assemble" _ a _ _ => some (some (a.contains "-Wp,-MF,all.d" && !a.any (·.startsWith "/T/dep")))
    | _ => none) == some [some true, some true]
#guard (steps ["-MD", "-Xpreprocessor", "-MF", "-Xpreprocessor", "all.d", "m.S", "n.S", "-o", "app"]).map (·.toList.filterMap fun
    | .copy .. => some none | .host "assemble" _ a _ _ => some (some (has a ["-Xpreprocessor", "all.d"] && !a.any (·.startsWith "/T/dep")))
    | _ => none) == some [some true, some true]
-- With -c even one assembly unit's file is published by a checked copy.
#guard (steps ["-c", "-MD", "-MF", "a.o", "a.c", "b.S"]).map (·.toList.filterMap fun
    | .copy s d k => some (s, d, k) | _ => none) == some [(#["/T/dep-0.d"], "a.o", #["a.o", "b.o"])]
-- A link's saved objects are kept too.
#guard (steps ["-save-temps", "-MD", "-MF", "app-b.o", "a.S", "b.S", "-o", "app"]).map (·.toList.filterMap fun
    | .copy _ d k => some (d, k) | _ => none) == some [("app-b.o", #["app-a.o", "app-b.o"])]
-- -S of several .S with one -MF; interleaved groups, each with its own
-- order and its own copy after its last unit.
#guard (steps ["-S", "-MD", "-MF", "all.d", "a.S", "b.S"]).map (·.toList.filterMap fun
    | .copy s d _ => some (s, d) | _ => none) == some [(#["/T/dep-0.d", "/T/dep-1.d"], "all.d")]
#guard (steps ["-c", "-MD", "d1/x.S", "d1/y.S", "d2/x.S", "d2/y.S"]).map (·.toList.filterMap fun
    | .copy s d _ => some (s, d) | _ => none) ==
  some [(#["/T/dep-0.d", "/T/dep-2.d"], "x.d"), (#["/T/dep-1.d", "/T/dep-3.d"], "y.d")]
#guard (steps ["-c", "-MD", "d1/x.S", "d2/x.S"]).map (·.toList.filterMap fun
    | .copy s d _ => some (s, d) | _ => none) == some [(#["/T/dep-0.d", "/T/dep-1.d"], "x.d")]
-- Assembly gcc does not preprocess (.s) writes no preprocessor dependency
-- file.
#guard (steps ["-MD", "a.c", "f.s", "-o", "app"]).map (·.toList.filterMap fun
    | .copy s d _ => some (s, d) | _ => none) == some [(#["/T/0-a.d"], "app.d")]
-- The copy comes after the last unit's steps, before the link.
#guard (steps ["-MD", "a.c", "b.c", "-o", "app"]).map (·.toList.map fun
    | .compile .. => "compile" | .host s .. => s | .copy .. => "copy") ==
  some ["compile", "assemble", "compile", "assemble", "copy", "link"]
-- Distinct files stay apart: without -o, a-a.d and a-b.d; -MF - is
-- standard output, which takes each in turn.
#guard (steps ["-MD", "a.c", "b.c"]).map (·.toList.filterMap fun
    | .copy s d _ => some (s, d) | _ => none) == some [(#["/T/0-a.d"], "a-a.d"), (#["/T/1-b.d"], "a-b.d")]
#guard (steps ["-c", "-MD", "-MF", "-", "a.c", "b.c"]).map (·.toList.filterMap fun
    | .copy s d _ => some (s, d) | _ => none) == some [(#["/T/0-a.d"], "-"), (#["/T/1-b.d"], "-")]
-- -save-temps names for a single input with the output's stem, as GCC 11's.
#guard compiles ["-save-temps", "main.c", "-o", "sub/main"] == some #[("main.c", "sub/main.s")]
#guard ppOuts ["-save-temps", "main.c", "-o", "sub/main"] == some #["sub/main.i"]
#guard compiles ["-save-temps", "main.c", "-o", "sub/main.exe"] == some #[("main.c", "sub/main.s")]
#guard ppOuts ["-save-temps", "main.c", "-o", "sub/main.exe"] == some #["sub/main.i"]
#guard compiles ["-save-temps", "main.c", "lib.o", "-o", "sub/main"] == some #[("main.c", "sub/main-main.s")]
#guard ppOuts ["-save-temps", "main.c", "lib.o", "-o", "sub/main"] == some #["sub/main-main.i"]
#guard compiles ["-save-temps", "x.c", "-o", "sub/main"] == some #[("x.c", "sub/main-x.s")]
#guard ppOuts ["-save-temps", "x.c", "-o", "sub/main"] == some #["sub/main-x.i"]
#guard (hostArgs "link" ["-save-temps", "main.S", "-o", "sub/main"]) == some #[#["sub/main.o", "-o", "sub/main"]]
-- Preprocessor-output options reach the host's preprocessing of assembly,
-- and -H (and with a saved .i, -P, -C) that of compiled C.
#guard (hostArgs "preprocess" ["-S", "-P", "m.S"]).map (·.map (·.contains "-P")) == some #[true]
#guard (hostArgs "assemble" ["-c", "-H", "m.S"]).map (·.map (·.contains "-H")) == some #[true]
#guard (hostArgs "assemble" ["-H", "m.S", "-o", "p"]).map (·.map (·.contains "-H")) == some #[true]
#guard (hostArgs "preprocess" ["-c", "-H", "x.c"]).map (·.map (·.contains "-H")) == some #[true]
#guard (hostArgs "preprocess" ["-c", "-save-temps", "-P", "-dM", "x.c"]).map (·.map fun a => a.contains "-P" && !a.contains "-dM") == some #[true]
#guard (hostArgs "preprocess" ["-c", "-P", "x.c"]) == some #[]
-- An empty program prefix stays a separate word.
#guard (ok ["-B", "", "x.o"]).map (·.tools) == some #[#["-B", ""]]
#guard (ok ["-B", "", "x.o"]).map hostQueryArgs == some #["-m64", "-B", ""]
#guard (hostArgs "assemble" ["-B", "", "-c", "x.c"]).map (·.map (has · ["-c", "-B", "", "-x"])) == some #[true]

-- Round 4.
-- One-dash ld options beginning with o are -o with a joined operand.
#guard rejected ["x.o", "-Wl,-omagic"]
#guard (ok ["x.o", "-Wl,--omagic"]).isSome
-- The assembler's target switches are refused at option positions only.
#guard (ok ["-c", "x.s", "-Wa,-I,--32"]).isSome
#guard (ok ["-c", "x.s", "-Wa,-I--32"]).isSome
#guard (ok ["-c", "x.s", "-Xassembler", "-I", "-Xassembler", "--64"]).isSome
#guard (msg ["-c", "x.s", "-Wa,--32"]).startsWith "lean-cc: '-Wa,--32' is not supported"
#guard (msg ["-c", "x.s", "-Wa,-I,inc,--x3"]).startsWith "lean-cc: '-Wa,-I,inc,--x3' is not supported"
#guard rejected ["-c", "x.s", "-Wa,--defsym,x=1,-64"]
-- Separate operands of the assembler's options, dash-prefixed too.
#guard (ok ["-c", "x.s", "-Wa,--debug-prefix-map,-old=/src"]).isSome
#guard (ok ["-c", "x.s", "-Wa,-march,generic64,-mtune=generic64"]).isSome
-- GNU as's legacy and no-op spellings, GNU ld's sysroot and -w.
#guard (ok ["-c", "x.s", "-Wa,-gdwarf2", "-Wa,-Qy", "-Wa,-Q,n"]).isSome
#guard (ok ["x.o", "-Wl,--sysroot=/", "-Wl,-w", "-Wl,--no-warnings"]).isSome
#guard (ok ["x.o", "-Wl,--sysroot,/"]).isSome
-- Options this host's tools do not take, or take in no allowed link, are refused.
#guard rejected ["-c", "x.s", "-Wa,-K"]
#guard rejected ["x.o", "-Wl,-EB"]
#guard rejected ["x.o", "-Wl,-f,libx.so"]
#guard rejected ["x.o", "-Wl,--kill-at"]
#guard (ok ["x.o", "-Wl,--mri-script,x"]).isSome
-- -save-temps names as GCC 11's: only `.exe` is removed from the link
-- output, so `x.S -o sub/x.o` saves sub/x.o-x.s, not sub/x.s (which would
-- make the object sub/x.o the link's input and output).
#guard (hostArgs "link" ["-save-temps", "x.S", "-o", "sub/x.o"]) == some #[#["sub/x.o-x.o", "-o", "sub/x.o"]]
#guard (hostArgs "link" ["-save-temps", "x.S", "-o", "sub/x.exe"]) == some #[#["sub/x.o", "-o", "sub/x.exe"]]
#guard (hostArgs "link" ["-save-temps", "x.S", "-o", "sub/x.foo"]) == some #[#["sub/x.foo-x.o", "-o", "sub/x.foo"]]
#guard (hostArgs "link" ["-save-temps", "x.S", "f.S", "-o", "sub/x.exe"]) == some #[#["sub/x-x.o", "sub/x-f.o", "-o", "sub/x.exe"]]
#guard compiles ["-save-temps", "x.c", "-o", "sub/x.o"] == some #[("x.c", "sub/x.o-x.s")]
#guard ppOuts ["-save-temps", "x.c", "-o", "sub/x.o"] == some #["sub/x.o-x.i"]
-- An explicit -save-temps=cwd saves in the current directory, and is
-- passed on as given; a later bare -save-temps does not override it.
#guard (ok ["-save-temps=cwd", "-c", "x.S"]).map (·.saveTemps) == some (some "cwd")
#guard (ok ["-save-temps=cwd", "-save-temps", "-c", "x.S"]).map (·.saveTemps) == some (some "cwd")
#guard (ok ["-save-temps", "-save-temps=obj", "-c", "x.S"]).map (·.saveTemps) == some (some "obj")
#guard (ok ["-save-temps=object", "-c", "x.S"]).map (·.saveTemps) == some (some "obj")
#guard (ok ["-save-temps", "-c", "x.S"]).map (·.saveTemps) == some (some "dump")
#guard (hostArgs "assemble" ["-c", "-save-temps=cwd", "x.S", "-o", "sub/z.o"]).map (·.map (·.contains "-save-temps=cwd")) == some #[true]
#guard (hostArgs "assemble" ["-c", "-save-temps", "x.S", "-o", "sub/z.o"]).map (·.map (·.contains "-save-temps")) == some #[true]
#guard compiles ["-c", "-save-temps=cwd", "x.c", "-o", "sub/z.o"] == some #[("x.c", "z.s")]
#guard ppOuts ["-c", "-save-temps=cwd", "x.c", "-o", "sub/z.o"] == some #["z.i"]
#guard compiles ["-save-temps=cwd", "x.c", "-o", "sub/prog"] == some #[("x.c", "prog-x.s")]
#guard ppOuts ["-save-temps=cwd", "x.c", "-o", "sub/prog"] == some #["prog-x.i"]
#guard compiles ["-save-temps=cwd", "x.c", "-o", "sub/x"] == some #[("x.c", "x.s")]
#guard ppOuts ["-save-temps=cwd", "x.c", "-o", "sub/x"] == some #["x.i"]
#guard compiles ["-c", "-save-temps", "x.c", "-o", "sub/z.o"] == some #[("x.c", "sub/z.s")]
#guard ppOuts ["-c", "-save-temps", "x.c", "-o", "sub/z.o"] == some #["sub/z.i"]
-- -S on .S: the text goes to standard output, but -o names the dependency
-- file and its target, as in gcc (`-S -MD x.S -o sub/e.s` writes sub/e.d for sub/e.s).
#guard (hostArgs "preprocess" ["-S", "-MD", "x.S", "-o", "sub/e.s"]).map (·.map (has · ["-MF", "sub/e.d", "-MQ", "sub/e.s"])) == some #[true]
#guard (hostArgs "preprocess" ["-S", "-MD", "x.S", "-o", "sub/e.s"]).map (·.map fun a => !a.contains "-o") == some #[true]
#guard (hostArgs "preprocess" ["-S", "-MD", "-MT", "tt", "x.S", "-o", "sub/e.s"]).map (·.map fun a => has a ["-MF", "sub/e.d"] && !a.contains "-MQ") == some #[true]
#guard (hostArgs "preprocess" ["-S", "x.S", "-o", "sub/e.s"]).map (·.map fun a => !a.contains "-MF") == some #[true]

/-! Round 5 of the review. -/

-- Dependency flags are found at option positions only: in `-M -MT -MD`
-- the target is `-MD`, so no dependency file is named (GCC prints the
-- rule to standard output).
#guard (ok ["-M", "-MT", "-MD", "a.c"]).map hasDepFile == some false
#guard (match parse ["-M", "-MT", "-MD", "a.c"] with
  | .ok o => (planPreprocess o hostCpp).toOption.map (·.steps.map fun | .host _ _ a _ => !a.contains "-MF" | _ => false)
  | .error _ => none) == some #[true]
#guard (ok ["-c", "-MD", "a.c"]).map hasDepFile == some true
-- When linking without -o (also with -M), the auxiliary base is `a-STEM`,
-- but `a` for a single input `a.c` (GCC 11 and 13).
#guard (ok ["-M", "-MD", "a.c"]).map (depFileDefault · ⟨"a.c", .c⟩) == some "a.d"
#guard (ok ["-MD", "a.c"]).map (depFileDefault · ⟨"a.c", .c⟩) == some "a.d"
#guard (ok ["-M", "-MD", "t.c"]).map (depFileDefault · ⟨"t.c", .c⟩) == some "a-t.d"
#guard (ok ["-M", "-MD", "a.c", "b.c"]).map (depFileDefault · ⟨"a.c", .c⟩) == some "a-a.d"
#guard (ok ["-M", "-MD", "-c", "t.c"]).map (depFileDefault · ⟨"t.c", .c⟩) == some "t.d"
#guard compiles ["-save-temps", "a.c"] == some #[("a.c", "a.s")]
#guard ppOuts ["-save-temps", "a.c"] == some #["a.i"]
#guard compiles ["-save-temps", "a.c", "b.c"] == some #[("a.c", "a-a.s"), ("b.c", "a-b.s")]
#guard ppOuts ["-save-temps", "a.c", "b.c"] == some #["a-a.i", "a-b.i"]
-- The host preprocessing pass of compiled C runs without the implicit
-- dependency-output variables; the other host steps keep them.
#guard (steps ["-c", "-H", "x.c"]).map (·.toList.filterMap fun | .host s _ _ side => some (s, side) | _ => none) ==
  some [("preprocess", true), ("assemble", false)]
#guard (steps ["-c", "x.S"]).map (·.toList.filterMap fun | .host _ _ _ side => some side | _ => none) == some [false]
-- Diagnostic formats that write a file are refused; the others are accepted.
#guard rejected ["-fdiagnostics-format=json-file", "x.c"]
#guard rejected ["-fdiagnostics-format=sarif-file", "x.c"]
#guard rejected ["-fdiagnostics-add-output=sarif:file=x.sarif", "x.c"]
#guard rejected ["-fdiagnostics-set-output=sarif", "x.c"]
#guard (ok ["-fdiagnostics-format=json", "x.c"]).isSome
#guard (ok ["-fdiagnostics-format=text", "x.c"]).isSome
-- `--pedantic-errors` is recorded as `-pedantic-errors`.
#guard (ok ["--pedantic-errors", "x.c"]).map (·.cppFlags) == some #["-pedantic-errors"]
#guard (ok ["--pedantic", "x.c"]).map (·.cppFlags) == some #["-pedantic"]
-- Issue #19: an assembler option that prints and exits is refused.
#guard rejected ["-c", "-Wa,--version", "a.s"]
#guard rejected ["-c", "-Xassembler", "-help", "a.s"]
#guard rejected ["-c", "-Wa,--dump-config", "a.s"]
-- Only when the build assembles: -S and -E do not.
#guard (ok ["-S", "-Wa,--version", "a.S"]).isSome
#guard (ok ["-E", "-Wa,--version", "a.S"]).isSome
-- Nor a driver query or objects alone (Codex round 6 on PR #155).
#guard (ok ["--version", "-Wa,--version"]).isSome
#guard (ok ["--version", "-Wa,--version", "f.s"]).isSome
#guard (ok ["-Wa,--version", "f.o", "-o", "app"]).isSome
#guard rejected ["-Wa,--version", "a.c", "-o", "app"]
#guard (msg ["-c", "-Wa,--target-help", "a.s"]).startsWith "lean-cc: '-Wa,--target-help' is not supported"
