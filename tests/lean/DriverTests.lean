/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Args
import Driver.Frontend

/-! Unit tests for `lean-cc` argument parsing, checked at build time. -/

open Driver

private def ok (args : List String) : Option Options :=
  match parse args with | .ok o => some o | .error _ => none

private def rejected (args : List String) : Bool := (ok args).isNone

-- Response-file splitting.
#guard splitResponse "a b\n  c" == #["a", "b", "c"]
#guard splitResponse "'a b' \"c d\" e\\ f" == #["a b", "c d", "e f"]
#guard splitResponse "\"\"" == #[""]
#guard splitResponse "" == #[]

-- Modes and outputs.
#guard (ok ["-c", "x.c", "-o", "x.o"]).map (·.mode) == some .compile
#guard (ok ["-S", "x.c", "-ofoo.s"]).map (·.output) == some (some "foo.s")
#guard (ok ["-E", "x.c"]).map (·.mode) == some .preprocess

-- Link order is preserved, including -Wl, and -Xlinker.
#guard (ok ["a.o", "-lm", "b.c", "-Wl,--as-needed", "-Xlinker", "-z", "c.a", "-L", "d"]).map (·.items) ==
  some #[.input ⟨"a.o", .object⟩, .arg "-lm", .input ⟨"b.c", .c⟩, .arg "-Wl,--as-needed",
         .arg "-Xlinker", .arg "-z", .input ⟨"c.a", .archive⟩, .arg "-Ld"]

-- -x applies to later inputs only.
#guard (ok ["a.s", "-x", "c", "b.txt", "-x", "none", "c.s"]).map (·.inputs) ==
  some #[⟨"a.s", .asm⟩, ⟨"b.txt", .c⟩, ⟨"c.s", .asm⟩]

-- Preprocessor arguments, joined and separate.
#guard (ok ["-DX=1", "-I", "inc", "-include", "h.h", "-MF", "d.d", "-MD", "x.c"]).map (·.cppArgs) ==
  some #["-DX=1", "-I", "inc", "-include", "h.h", "-MF", "d.d", "-MD"]

-- Ignored flags do not change semantics.
#guard (ok ["-Wall", "-Wextra", "-pipe", "-m64", "-w", "x.c"]).map (·.cppArgs) == some #[]

-- Semantics-changing or unsupported flags are rejected, not ignored.
#guard rejected ["-ffast-math", "x.c"]
#guard rejected ["-fwrapv", "x.c"]
#guard rejected ["-funsigned-char", "x.c"]
#guard rejected ["-shared", "x.c"]
#guard rejected ["-fPIC", "x.c"]
#guard rejected ["-O9", "x.c"]
#guard rejected ["-std=c++17", "x.c"]
#guard rejected ["-x", "fortran", "x.f"]
#guard rejected ["-o"]
#guard rejected ["-fwrapv-pointer", "x.c"]

-- GCC's mode precedence: -E over -S over -c, in any order.
#guard (ok ["-E", "-c", "x.c"]).map (·.mode) == some .preprocess
#guard (ok ["-c", "-S", "x.c"]).map (·.mode) == some .assemble
#guard (ok ["-S", "-c", "x.c"]).map (·.mode) == some .assemble

-- Joined dependency operands.
#guard (ok ["-MM", "-MFdeps.d", "-MTtgt", "x.c"]).map (·.cppArgs) == some #["-MM", "-MF", "deps.d", "-MT", "tgt"]

-- Flags that change the host preprocessor's macros or diagnostics are forwarded.
#guard (ok ["-O2", "-fno-pie", "-Werror", "x.c"]).map (·.cppFlags) == some #["-O2", "-fno-pie", "-Werror"]

-- Sources in other languages are rejected, not passed to the host compiler.
#guard rejected ["main.cc"]
#guard rejected ["x.cpp", "-o", "x"]
#guard (ok ["-x", "c", "main.cc"]).isSome

-- The macros of the frontend's force-included feature header are refused
-- with C input, joined or separate, as `-D` or `-U` (Codex review of PR 15,
-- round 1): the header would override them after the command line.
private def feOk (args : List String) : Bool :=
  match ok args with
  | some o => match frontendOptions o with | .ok _ => true | .error _ => false
  | none => false

#guard ["__has_builtin", "__has_feature", "__has_extension"].all frontendFeatureMacros.contains
#guard frontendFeatureMacros.contains "__lean_cfront_has_builtin___builtin_expect"
#guard !feOk ["-D__has_builtin(x)=0", "x.c"]
#guard !feOk ["-D", "__has_feature(x)=1", "x.c"]
#guard !feOk ["-U__has_extension", "x.c"]
#guard !feOk ["-U", "__has_builtin", "x.c"]
#guard !feOk ["-D__lean_cfront_has_builtin___builtin_expect=0", "x.c"]
#guard !feOk ["-D__has_builtin", "x.c"]
#guard feOk ["-D__has_builtinX=1", "-DFOO(x)=x", "-UBAR", "x.c"]
#guard macroName "F(x)=1" == "F" && macroName "G=2" == "G" && macroName "H" == "H"
