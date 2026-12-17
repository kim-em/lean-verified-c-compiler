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
-- The profile (docs/DRIVER.md, *The profile*): flags that ask for less
-- defined semantics than the one profile are compiled under it (sound by
-- refinement); `-fwrapv` needs a profile value that does not exist yet.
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
#guard rejected ["-fcommon", "x.c"]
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
#guard (msg ["-fPIC", "x.c"]).startsWith "lean-cc: '-fPIC' is not supported: position-independent code"
#guard (msg ["-shared", "x.o"]).startsWith "lean-cc: '-shared' is not supported: position-independent code"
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

-- Dependency files of compiled C, named as gcc names them. One
-- preprocessing pass writes the preprocessed source and a private
-- dependency file, with the target gcc chooses; the file is copied to the
-- name gcc chooses once the compilation has succeeded.
private def copies (args : List String) : Option (Array (String × String)) :=
  (steps args).map fun ss => ss.filterMap fun | .copy s d _ => some (s, d) | _ => none
#guard (hostArgs "preprocess" ["-c", "-MD", "x.c"]).map (·.map (has · ["-MF", "/T/0-x.d", "-MQ", "x.o", "-o", "/T/0-x.i"])) == some #[true]
#guard copies ["-c", "-MD", "x.c"] == some #[("/T/0-x.d", "x.d")]
#guard compiles ["-c", "-MD", "x.c"] == some #[("/T/0-x.i", "/T/0-x.s")]
#guard (hostArgs "preprocess" ["-c", "-MMD", "x.c", "-o", "sub/z.o"]).map (·.map (has · ["-MQ", "sub/z.o"])) == some #[true]
#guard copies ["-c", "-MMD", "x.c", "-o", "sub/z.o"] == some #[("/T/0-x.d", "sub/z.d")]
#guard (hostArgs "preprocess" ["-S", "-MD", "x.c", "-o", "q.s"]).map (·.map (has · ["-MQ", "q.s"])) == some #[true]
#guard copies ["-S", "-MD", "x.c", "-o", "q.s"] == some #[("/T/0-x.d", "q.d")]
#guard (hostArgs "preprocess" ["-S", "-MD", "x.c"]).map (·.map (has · ["-MQ", "x.o"])) == some #[true]
#guard copies ["-S", "-MD", "x.c"] == some #[("/T/0-x.d", "x.d")]
#guard (hostArgs "preprocess" ["-MD", "x.c", "-o", "prog"]).map (·.map (has · ["-MQ", "prog"])) == some #[true]
#guard copies ["-MD", "x.c", "-o", "prog"] == some #[("/T/0-x.d", "prog.d")]
#guard (hostArgs "preprocess" ["-MD", "x.c"]).map (·.map (has · ["-MQ", "x.o"])) == some #[true]
#guard copies ["-MD", "x.c"] == some #[("/T/0-x.d", "a-x.d")]
-- A user's -MF and -MT are kept, and no default target is added; the
-- private file replaces the -MF on the preprocessor's command line.
#guard (hostArgs "preprocess" ["-c", "-MD", "-MF", "f.d", "-MT", "t", "x.c"]).map
  (·.map fun a => has a ["-MT", "t"] && !has a ["-MQ"] && a.toList.count "-MF" == 1 && !a.contains "f.d") == some #[true]
#guard copies ["-c", "-MD", "-MF", "f.d", "-MT", "t", "x.c"] == some #[("/T/0-x.d", "f.d")]
-- A dependency output forwarded with -Wp, or -Xpreprocessor cannot be kept
-- private when compiling C (the preprocessor reads it after the driver's
-- own -MF), so it is refused.
#guard (planErr ["-c", "-MD", "-Wp,-MF,g.d", "x.c"]).startsWith "lean-cc: '-MF' is not supported: a dependency-output option given through -Wp,"
#guard (planErr ["-c", "-MD", "-Wp,-MF,g.d", "-MF", "f.d", "x.c"]).startsWith "lean-cc: '-MF' is not supported"
#guard (planErr ["-c", "-MD", "-Xpreprocessor", "-MF", "-Xpreprocessor", "g.d", "x.c"]).startsWith "lean-cc: '-MF' is not supported"
#guard (planErr ["-c", "-Wp,-MD,g.d", "x.c"]).startsWith "lean-cc: '-MD' is not supported"
#guard (planErr ["-S", "-Wp,-MMD,g.d", "x.c"]).startsWith "lean-cc: '-MMD' is not supported"
#guard planErr ["-c", "-MD", "-Wp,-MT,t", "x.c"] == ""
-- ... but not for assembly, which the host gcc handles (and the overwrite
-- check reads gcc's own plan).
#guard planErr ["-c", "-Wp,-MD,g.d", "x.S"] == ""
-- -save-temps keeps the preprocessed source, as gcc does.
#guard (hostArgs "preprocess" ["-c", "-save-temps", "-MD", "x.c"]).map (·.map (has · ["-o", "x.i"])) == some #[true]
#guard compiles ["-c", "-save-temps", "-MD", "x.c"] == some #[("x.i", "x.s")]
-- The backend is still given the user's C source (the frontend preprocesses it).
#guard (steps ["-c", "-save-temps", "-MD", "x.c"]).map (fun ss => ss.filterMap fun | .compile _ _ src => some (src.path, src.lang == .c) | _ => none) ==
  some #[("x.c", true)]
-- The steps' order: preprocess once, compile, assemble, then publish the
-- dependency file (none is left if the compilation fails).
#guard (steps ["-c", "-MD", "x.c"]).map (fun ss => ss.map fun | .compile .. => "compile" | .host s .. => s | .copy .. => "copy") ==
  some #["preprocess", "compile", "assemble", "copy"]
-- Standard input is read once, by the one preprocessing pass.
#guard (steps ["-x", "c", "-MD", "-c", "-", "-o", "s.o"]).map (fun ss =>
  (ss.filter fun | .host _ _ a _ => a.contains "-" | .compile i _ _ => i.path == "-" | _ => false).size) == some 1
#guard compiles ["-x", "c", "-MD", "-c", "-", "-o", "s.o"] == some #[("/T/0--.i", "/T/0--.s")]
-- With -c, gcc's object replaces a dependency file of the same name; with
-- -S, gcc's dependency file replaces the assembly.
#guard copies ["-c", "-MD", "x.c", "-o", "out.d"] == some #[]
#guard copies ["-c", "-MD", "-MF", "x.o", "x.c"] == some #[]
#guard copies ["-S", "-MD", "x.c", "-o", "out.d"] == some #[("/T/0-x.d", "out.d")]
-- The host preprocessing pass of C (the dependency file, -save-temps, -E)
-- predefines what the frontend's profile does (`profileCppArgs`: no Annex
-- F, no VLAs, atomics or complex types), before the user's -D/-U, which
-- win; assembly with preprocessing does not get them.
#guard (hostArgs "preprocess" ["-c", "-MD", "-DX=1", "x.c"]).map (·.map fun a =>
  has a profileCppArgs.toList && has a (profileCppArgs.toList ++ ["-DX=1"])) == some #[true]
#guard (match parse ["-E", "x.c"] with
  | .ok o => (planPreprocess o hostCpp).toOption.map (·.steps.map fun | .host _ _ a _ => has a profileCppArgs.toList | _ => false)
  | .error _ => none) == some #[true]
#guard (match parse ["-E", "x.S"] with
  | .ok o => (planPreprocess o hostCpp).toOption.map (·.steps.map fun | .host _ _ a _ => !has a ["-D__STDC_NO_VLA__=1"] | _ => false)
  | .error _ => none) == some #[true]

-- A dependency target given through the preprocessor options is respected.
#guard (hostArgs "preprocess" ["-c", "-MD", "-Wp,-MT,custom", "x.c"]).map (·.map fun a => !has a ["-MQ"]) == some #[true]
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
#guard compiles ["-c", "-save-temps", "x.c"] == some #[("x.i", "x.s")]
-- (With a private dependency file, for the check of the files the pass
-- read: Codex round 16 on PR #213.)
#guard (hostArgs "preprocess" ["-c", "-save-temps", "x.c"]).map (·.map fun a => has a ["-MD", "-MF", "/T/0-x.d", "-o", "x.i"]) == some #[true]
#guard copies ["-c", "-save-temps", "x.c"] == some #[]
#guard compiles ["-c", "-save-temps", "x.c", "-o", "sub/y.o"] == some #[("sub/y.i", "sub/y.s")]
#guard compiles ["-save-temps", "x.c", "-o", "sub/prog"] == some #[("sub/prog-x.i", "sub/prog-x.s")]
#guard compiles ["-save-temps", "x.c"] == some #[("a-x.i", "a-x.s")]
#guard compiles ["-S", "-save-temps", "x.c"] == some #[("x.i", "x.s")]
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

-- The files a plan writes, which are checked against its inputs.
#guard (steps ["-c", "-save-temps", "a.c", "a.s"]).map (·.toList.flatMap Step.writes) ==
  some ["/T/0-a.d", "a.i", "a.s", "a.o", "a.o"]
#guard (steps ["-c", "-MD", "x.c"]).map (·.toList.flatMap Step.writes) == some ["/T/0-x.d", "/T/0-x.i", "/T/0-x.s", "x.o", "x.d"]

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
#guard refusal ["f.c", "-O2", "-fomit-frame-pointer", "-fno-builtin", "-fpie", "-fno-pie", "-fvisibility=default", "-g0"] == none
#guard (refusal ["f.c", "-fvisibility=hidden"]).map (·.startsWith "lean-cc: '-fvisibility=hidden' is not supported: the verified backend") == some true
#guard (refusal ["f.c", "-ffunction-sections"]).map (·.startsWith "lean-cc: '-ffunction-sections' is not supported") == some true
#guard (refusal ["f.c", "-fdata-sections"]).isSome
#guard (refusal ["f.c", "-g"]).map (·.startsWith "lean-cc: '-g' is not supported") == some true
#guard (refusal ["f.c", "-g3"]).map (·.startsWith "lean-cc: '-g3' is not supported") == some true
#guard (refusal ["f.c", "-fasynchronous-unwind-tables"]).isSome
-- The two kinds of unwind tables are separate requests, as in gcc.
#guard (refusal ["f.c", "-funwind-tables", "-fno-asynchronous-unwind-tables"]).map (·.startsWith "lean-cc: '-funwind-tables'") == some true
#guard (refusal ["f.c", "-fasynchronous-unwind-tables", "-fno-unwind-tables"]).map (·.startsWith "lean-cc: '-fasynchronous-unwind-tables'") == some true
#guard refusal ["f.c", "-fno-unwind-tables", "-fno-asynchronous-unwind-tables"] == none
#guard (cg ["-funwind-tables", "-fno-asynchronous-unwind-tables", "x.c"]).map (fun c => (c.unwindTables, c.asyncUnwindTables)) == some (some true, some false)
-- The verified backend's frames are addressed from %rsp: no frame pointer.
#guard (refusal ["f.c", "-fno-omit-frame-pointer"]).map (·.startsWith "lean-cc: '-fno-omit-frame-pointer'") == some true
#guard (refusal ["f.c", "-fexceptions"]).isSome
#guard (refusal ["f.c", "-fno-plt"]).isSome
-- Other inputs are not compiled by it.
#guard refusal ["x.s", "lib.o", "-fvisibility=hidden", "-g"] == none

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
#guard (hostArgs "preprocess" ["-c", "-MD", "-x", "c", "-", "-o", "s.o"]).map (·.map (has · ["-MQ", "s.o"])) == some #[true]

-- Tool selectors are options, recorded when parsed; an operand that looks
-- like one is not.
#guard (ok ["-include", "-Btools/header", "-c", "x.c"]).map (·.tools) == some #[]
#guard (hostArgs "assemble" ["-include", "-Btools/header", "-c", "x.c"]).map (·.map fun a => !a.contains "-Btools/header") == some #[true]
#guard (ok ["-B", "p/", "--sysroot", "/s", "-fuse-ld=gold", "x.o"]).map (·.tools) == some #[#["-Bp/"], #["--sysroot=/s"], #["-fuse-ld=gold"]]
#guard (ok ["-fuse-ld=gold", "-B", "p/", "x.o"]).map hostQueryArgs == some #["-m64", "-fuse-ld=gold", "-Bp/"]
#guard (hostArgs "assemble" ["-fuse-ld=gold", "-c", "x.c"]).map (·.map fun a => !a.contains "-fuse-ld=gold") == some #[true]

/-- The files a planned command writes, no operand naming a directory. -/
private def commandWrites (tool : Tool) (args : List String) : List String :=
  (toolWrites tool args).filterMap (·.resolve fun _ => false)

-- The outputs read from gcc's own plan (`gcc -###`).
#guard commandWrites .cpp ["-E", "-MD", "x.d", "-MF", "y.d", "a.S", "-o", "a.s"] == ["y.d", "a.s"]
#guard commandWrites .as ["--64", "-alh=list.txt", "--MD", "dep.d", "-o", "a.o", "a.s"] == ["list.txt", "dep.d", "a.o"]
#guard commandWrites .ld ["-o", "prog", "-Map", "m.map", "--Map=n.map", "--dependency-file=d", "x.o"] ==
  ["prog", "n.map", "d"]
#guard commandWrites .cpp ["-auxbase", "x", "-dumpbase", "x.c"] == []

-- Round 3: one operand-aware model for every tool's arguments.
-- Joined output spellings in gcc's planned command lines.
#guard commandWrites .cpp ["-E", "-MFdep.d", "x.c", "-ox.i"] == ["dep.d", "x.i"]
#guard commandWrites .as ["--MD=dep.d", "-o", "a.o", "a.s"] == ["dep.d", "a.o"]
-- GNU as takes long options with one dash too.
#guard commandWrites .as ["-MD", "dep.d"] == ["dep.d"]
#guard commandWrites .ld ["-Map=m.map", "--output=p", "-plugin-opt=-fresolution=r", "x.o"] == ["m.map", "p"]
-- Operands are consumed with their options: `-MT -MF` names the target `-MF`.
#guard commandWrites .cpp ["-E", "-M", "-MT", "-MF", "t.c"] == []
#guard commandWrites .cpp ["-MQ", "-o", "-MT", "-MFx", "t.c"] == []
#guard driverWrites ["-E", "-M", "-MT", "-MF", "t.c"] == []
#guard driverWrites ["-E", "-include", "-ofoo", "-MFd", "-o", "out"] == ["d", "out"]
#guard (steps ["-c", "-MD", "-MT", "-MF", "x.c"]).map (·.toList.flatMap Step.writes) ==
  some ["/T/0-x.d", "/T/0-x.i", "/T/0-x.s", "x.o", "x.d"]
-- The dependency helpers read the parsed options: `-MT -MFcustom`'s target is `-MFcustom`.
#guard copies ["-c", "-MD", "-MT", "-MFcustom", "x.c"] == some #[("/T/0-x.d", "x.d")]
#guard (hostArgs "preprocess" ["-c", "-MD", "-MT", "-MFcustom", "x.c"]).map
  (·.map fun a => has a ["-MT", "-MFcustom"] && !has a ["-MQ"]) == some #[true]
-- -M/-MM give the dependency-only mode its default target, whatever -c says.
#guard (match parse ["-MM", "-c", "-MD", "x.c", "-o", "all.d"] with
  | .ok o => (planPreprocess o hostCpp).toOption.map (·.steps.map fun | .host _ _ a _ => has a ["-MF", "all.d", "-MQ", "x.o"] | _ => false)
  | .error _ => none) == some #[true]
-- A dependency path naming the object is compared as a path.
#guard copies ["-c", "-MD", "-MF", "./output.o", "x.c", "-o", "output.o"] == some #[]
#guard copies ["-c", "-MD", "-MF", "sub//./o.o", "x.c", "-o", "sub/o.o"] == some #[]
#guard (steps ["-c", "-MD", "-MF", "../d/o.o", "x.c", "-o", "o.o"]).map (·.toList.filterMap fun | .copy _ _ k => k | _ => none) ==
  some ["o.o"]
-- -save-temps names for a single input with the output's stem, as GCC 11's.
#guard compiles ["-save-temps", "main.c", "-o", "sub/main"] == some #[("sub/main.i", "sub/main.s")]
#guard compiles ["-save-temps", "main.c", "-o", "sub/main.exe"] == some #[("sub/main.i", "sub/main.s")]
#guard compiles ["-save-temps", "main.c", "lib.o", "-o", "sub/main"] == some #[("sub/main-main.i", "sub/main-main.s")]
#guard compiles ["-save-temps", "x.c", "-o", "sub/main"] == some #[("sub/main-x.i", "sub/main-x.s")]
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
-- The last of the options setting one destination wins: gcc's `-M -MF t.c
-- -Wp,-MF,dep.d t.c` writes only dep.d (cc1 reads both, the forwarded one last).
#guard commandWrites .cpp ["-E", "-M", "-MF", "t.c", "-MF", "dep.d", "t.c"] == ["dep.d"]
#guard commandWrites .cpp ["-E", "-MD", "a.d", "-MF", "b.d", "x.S", "-o", "o.i"] == ["b.d", "o.i"]
#guard commandWrites .cpp ["-E", "-MF", "b.d", "-MD", "a.d", "x.S"] == ["a.d"]
#guard commandWrites .as ["--MD=a.d", "--MD=b.d", "-al=l1", "-alh", "-o", "x.o", "-o", "y.o"] == ["b.d", "l1", "y.o"]
#guard commandWrites .ld ["-o", "p1", "-Map=m1", "-Map=m2", "--dependency-file=d1", "--dependency-file=d2", "-o", "p2"] ==
  ["m2", "d2", "p2"]
#guard driverWrites ["-M", "-MF", "a.d", "-MF", "b.d", "-o", "x", "-o", "y"] == ["b.d", "y"]
-- A link map named by a directory goes inside it, named after the output;
-- `%` stands for the output; `-` is standard output.
#guard ldMapFile true "maps" "sub/prog" == some "maps/prog.map"
#guard ldMapFile false "maps" "sub/prog" == some "maps"
#guard ldMapFile true "maps" "a.out" == some "maps/a.out.map"
#guard ldMapFile false "%" "sub/prog" == some "sub/prog.map"
#guard ldMapFile true "m%x" "sub/prog" == some "msub/progx"
#guard ldMapFile false "q%r%s" "sub/prog" == some "qsub/progr%s"
#guard ldMapFile true "-" "sub/prog" == none
#guard toolWrites .ld ["-Map", "maps", "-o", "sub/prog", "x.o"] == [.ldMap "maps" "sub/prog", .file "sub/prog"]
#guard toolWrites .ld ["-Map=maps", "x.o"] == [.ldMap "maps" "a.out"]
#guard ((toolWrites .ld ["-Map", "maps", "-o", "sub/prog"]).filterMap (·.resolve (· == "maps"))) == ["maps/prog.map", "sub/prog"]
-- --force-exe-suffix also writes OUT.exe.
#guard commandWrites .ld ["--force-exe-suffix", "-o", "p", "x.o"] == ["p", "p.exe"]
#guard commandWrites .ld ["-force-exe-suffix", "-o", "p.EXE", "x.o"] == ["p.EXE"]
-- One-dash ld options beginning with o are -o with a joined operand.
#guard commandWrites .ld ["-o", "prog", "-omagic", "x.o"] == ["magic"]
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
#guard commandWrites .as ["--debug-prefix-map", "-MD=x", "-o", "a.o"] == ["a.o"]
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
#guard compiles ["-save-temps", "x.c", "-o", "sub/x.o"] == some #[("sub/x.o-x.i", "sub/x.o-x.s")]
-- An explicit -save-temps=cwd saves in the current directory, and is
-- passed on as given; a later bare -save-temps does not override it.
#guard (ok ["-save-temps=cwd", "-c", "x.S"]).map (·.saveTemps) == some (some "cwd")
#guard (ok ["-save-temps=cwd", "-save-temps", "-c", "x.S"]).map (·.saveTemps) == some (some "cwd")
#guard (ok ["-save-temps", "-save-temps=obj", "-c", "x.S"]).map (·.saveTemps) == some (some "obj")
#guard (ok ["-save-temps=object", "-c", "x.S"]).map (·.saveTemps) == some (some "obj")
#guard (ok ["-save-temps", "-c", "x.S"]).map (·.saveTemps) == some (some "dump")
#guard (hostArgs "assemble" ["-c", "-save-temps=cwd", "x.S", "-o", "sub/z.o"]).map (·.map (·.contains "-save-temps=cwd")) == some #[true]
#guard (hostArgs "assemble" ["-c", "-save-temps", "x.S", "-o", "sub/z.o"]).map (·.map (·.contains "-save-temps")) == some #[true]
#guard compiles ["-c", "-save-temps=cwd", "x.c", "-o", "sub/z.o"] == some #[("z.i", "z.s")]
#guard compiles ["-save-temps=cwd", "x.c", "-o", "sub/prog"] == some #[("prog-x.i", "prog-x.s")]
#guard compiles ["-save-temps=cwd", "x.c", "-o", "sub/x"] == some #[("x.i", "x.s")]
#guard compiles ["-c", "-save-temps", "x.c", "-o", "sub/z.o"] == some #[("sub/z.i", "sub/z.s")]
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
#guard compiles ["-save-temps", "a.c"] == some #[("a.i", "a.s")]
#guard compiles ["-save-temps", "a.c", "b.c"] == some #[("a-a.i", "a-a.s"), ("a-b.i", "a-b.s")]
-- The host preprocessing pass of compiled C runs without the implicit
-- dependency-output variables; the other host steps keep them.
#guard (steps ["-c", "-H", "x.c"]).map (·.toList.filterMap fun | .host s _ _ side => some (s, side) | _ => none) ==
  some [("preprocess", true), ("assemble", false)]
#guard (steps ["-c", "x.S"]).map (·.toList.filterMap fun | .host _ _ _ side => some side | _ => none) == some [false]
-- `-` is standard output for the preprocessor's outputs, a file for the
-- assembler's and the linker's (but for a link map).
#guard commandWrites .cpp ["-E", "-M", "-MF", "-", "-o", "-", "t.c"] == []
#guard commandWrites .cpp ["-E", "-MD", "-", "t.c"] == []
#guard commandWrites .as ["--MD", "-", "-o", "x.o", "x.s"] == ["-", "x.o"]
#guard commandWrites .as ["-al=-", "-o", "x.o", "x.s"] == ["-", "x.o"]
#guard commandWrites .ld ["-o", "-", "--dependency-file=-", "x.o"] == ["-", "-"]
#guard (toolWrites .ld ["-Map", "-", "-o", "p", "x.o"]).filterMap (·.resolve fun _ => false) == ["p"]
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
-- Dependency files read as make rules (GCC's and GNU as's escapes).
#guard makePrereqs "t: a.c sp\\ ace.h ha\\#sh.h do$$ll.h \\\n /usr/x.h\n" == ["a.c", "sp ace.h", "ha#sh.h", "do$ll.h", "/usr/x.h"]
#guard makePrereqs "x.o: ha#sh.h sp\\ ace.h e.s\n" == ["ha#sh.h", "sp ace.h", "e.s"]
-- The reads pre-pass keeps what selects the files read, without any
-- dependency output (also a forwarded one).
#guard (ok ["-E", "-Iinc", "-I", "-Xpreprocessor", "-Wp,-MD,x.d,-DA", "-Xpreprocessor", "-MF",
    "-Xpreprocessor", "y.d", "-include", "h.h", "-MD", "x.c"]).map cppReadArgs ==
  some #["-march=x86-64", "-mtune=generic", "-Iinc", "-I", "-Xpreprocessor", "-include", "h.h", "-Xpreprocessor", "-DA"]
-- Files named by forwarded assembler and linker words are read.
#guard (ok ["-c", "-Xassembler", "f.s", "-Wa,--MD,d.d", "-Wl,--version-script,v.map,-Map,m.map", "-T", "s.ld",
    "-include", "h.h", "a.S"]).map forwardedReads == some ["f.s", "v.map", "a.S", "s.ld", "h.h"]
-- Issue #19: an operand that names no file (a symbol) is not listed, so
-- `-Wl,-e,main -o main` can be rebuilt. The files ld would find by
-- searching are not tracked: a link that replaces an existing file is
-- refused when ld would search for one (`refuseLinkSearch`).
#guard (ok ["-Wl,-e,main", "a.o", "-o", "main"]).map forwardedReads == some ["a.o"]
#guard (ok ["-Wl,--entry=main,--defsym=x=1,-u,y", "a.o"]).map forwardedReads == some ["a.o"]
#guard (ok ["-Lscripts", "-T", "layout.ld", "a.o"]).map forwardedReads == some ["a.o", "layout.ld"]
#guard (ok ["-Wl,--dynamic-list=d.lst,-R,syms.o,--library-path=q", "-Wl,-dT,x.ld", "a.o"]).map forwardedReads ==
  some ["d.lst", "syms.o", "x.ld", "a.o"]
#guard (ok ["-c", "-T", "l.ld", "a.s"]).map (ldOperandsOf · ldSearchNames true) == some []
#guard (ok ["-T", "l.ld", "-Wl,--version-script=v.map,--retain-symbols-file=k", "a.o"]).map (ldOperandsOf · ldSearchNames true) ==
  some ["l.ld", "v.map"]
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

-- The files a preprocessing pass read, from a dependency file whose
-- target is a Make expression with a colon in it (Codex round 16 on PR
-- #213), across continuation lines, and not the -MP rules after it.
#guard depPrereqs "$(if yes,x.o,: /dev/null fallback): a.c h.h\n" == ["a.c", "h.h"]
#guard depPrereqs "x.o: a.c \\\n h.h\n\nh.h:\n" == ["a.c", "h.h"]
#guard depPrereqs "x \\\n y.o: a.c\n" == ["a.c"]
