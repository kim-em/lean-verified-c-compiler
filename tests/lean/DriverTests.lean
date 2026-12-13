/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Args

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
  some #["-DX=1", "-I", "inc", "-include", "h.h"]
#guard (ok ["-DX=1", "-I", "inc", "-include", "h.h", "-MF", "d.d", "-MD", "x.c"]).map (·.depArgs) ==
  some #["-MF", "d.d", "-MD"]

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
#guard (ok ["-MM", "-MFdeps.d", "-MTtgt", "x.c"]).map (·.depArgs) == some #["-MM", "-MF", "deps.d", "-MT", "tgt"]

-- Flags that change the host preprocessor's macros or diagnostics are forwarded.
#guard (ok ["-O2", "-fno-pie", "-Werror", "x.c"]).map (·.cppFlags) == some #["-O2", "-fno-pie", "-Werror"]

-- Sources in other languages are rejected, not passed to the host compiler.
#guard rejected ["main.cc"]
#guard rejected ["x.cpp", "-o", "x"]
#guard (ok ["-x", "c", "main.cc"]).isSome

-- Assembler options may not override the target.
#guard rejected ["-Wa,--32", "x.s"]
#guard rejected ["-Wa,--noexecstack,--x32", "x.s"]
#guard rejected ["-Xassembler", "--32", "x.s"]
#guard (ok ["-Wa,--64", "-Xassembler", "--noexecstack", "x.s"]).isSome

-- Linker options are read with their operands: `-Map`'s operand may be
-- `-shared`; `-G` without a numeric size asks for a shared object.
#guard (ok ["-Wl,-Map,-shared", "x.o"]).isSome
#guard (ok ["-Xlinker", "-Map", "-Xlinker", "-shared", "x.o"]).isSome
#guard (ok ["-Wl,-Map", "-Wl,--shared", "x.o"]).isSome
#guard (ok ["-Wl,-G,8", "x.o"]).isSome
#guard (ok ["-Wl,-soname,-G", "x.o"]).isSome
#guard rejected ["-Wl,-G", "x.o"]
#guard rejected ["-Wl,-G,-Map,m", "x.o"]
#guard rejected ["-Xlinker", "-G", "x.o"]
#guard rejected ["-Wl,-Map,m,-shared", "x.o"]
#guard rejected ["-Wl,-Bshareable", "x.o"]
