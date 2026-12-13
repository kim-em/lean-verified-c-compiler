/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Args
import Driver.Frontend
import Driver.CUnit
import VerifiedCC.IR.Lc.LowerTests

/-! Unit tests for `lean-cc` argument parsing, checked at build time. -/

open Driver

private def ok (args : List String) : Option Options :=
  match parse args with | .ok o => some o | .error _ => none

private def rejected (args : List String) : Bool := (ok args).isNone

private def msg (args : List String) : String :=
  match parse args with | .ok _ => "" | .error e => e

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
#guard (ok ["-Wa,--noexecstack,-al", "-Xassembler", "--fatal-warnings", "x.s"]).isSome
-- GNU as reads abbreviated long options with one dash or two: every
-- spelling that selects an ELF class is refused, `--64` included.
#guard ["-3", "-32", "--3", "-x", "-x3", "--x", "--x3", "--x32", "-6", "-64", "--6", "--64"].all
  fun w => rejected [s!"-Wa,{w}", "x.s"] && rejected ["-Xassembler", w, "x.s"]
#guard (ok ["-Wa,-mx86-used-note=no,--gdwarf-5,-I,inc", "x.s"]).isSome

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

-- GNU ld's abbreviations of --shared and -Bshareable; hexadecimal sizes for -G.
#guard ["-Wl,--share", "-Wl,-sh", "-Wl,--sh", "-Wl,-shar", "-Wl,-Bsh", "-Wl,--Bshareable", "-Wl,-G,8k",
        "-Wl,-Gfoo"].all fun a => rejected [a, "x.o"]
#guard ["-Wl,-s", "-Wl,-G,0x10", "-Wl,-G,0X1f", "-Wl,-G,010", "-Wl,-G0x10", "-Wl,-G,-1", "-Wl,-call_shared",
        "-Wl,-Bsymbolic"].all fun a => (ok [a, "x.o"]).isSome
-- Operand boundaries follow gcc's grouping: `-L`, `-u`, `-z` and `-T` are
-- not among the words gcc passes in order, so `-Map`'s operand here is `-shared`.
#guard (ok ["main.o", "-Wl,-Map", "-L.", "-Wl,-shared", "-o", "prog"]).isSome
#guard (ok ["main.o", "-Wl,-Map", "-u", "f", "-z", "now", "-T", "s.ld", "-Wl,-shared"]).isSome
#guard (ok ["main.o", "-Wl,-Map", "-lm", "-Wl,-shared"]).isNone
#guard (ok ["-Wl,-Map", "main.o", "-Wl,-shared"]).isNone

-- Round 3: forwarded words are read with each tool's model.
-- The target policy applies to words forwarded to the preprocessor.
#guard ["-m32", "-mx32", "-m16", "-mabi=ms", "-funsigned-char", "-fwrapv", "-ffast-math", "-march=haswell"].all
  fun w => rejected [s!"-Wp,{w}", "-E", "x.c"] && rejected ["-Xpreprocessor", w, "-E", "x.c"]
#guard (msg ["-Xpreprocessor", "-m32", "-E", "x.c"]).startsWith "lean-cc: '-Xpreprocessor -m32' is not supported"
#guard (msg ["-Wp,-DX,-m32", "-E", "x.c"]).startsWith "lean-cc: '-Wp,-DX,-m32' is not supported"
#guard (ok ["-Wp,-DX=1,-Iinc,-MT,-m32,-O2,-Wall,-std=c11,-P", "-Xpreprocessor", "-MQ", "-Xpreprocessor", "-mx32", "-E", "x.c"]).isSome
#guard rejected ["-Wp,-bogus", "-E", "x.c"]
-- Forwarded response files are refused, in every tool.
#guard ["-Wa,@f", "-Wl,@f", "-Wp,@f", "-Wa,--noexecstack,@f"].all fun a => rejected [a, "x.s"]
#guard ["-Xassembler", "-Xlinker", "-Xpreprocessor"].all fun x => rejected [x, "@f", "x.s"]
#guard (msg ["-Wl,@f", "x.o"]).startsWith "lean-cc: '-Wl,@f' is not supported: a response file forwarded"
-- What the assembler and linker models do not classify is refused.
#guard rejected ["-Wa,--bogus", "x.s"]
#guard rejected ["-Wa,-o,elsewhere.o", "x.s"]
#guard (ok ["-Wa,-alh=list.txt,--MD=d.d,-I,inc,--defsym,X=1", "x.s"]).isSome
#guard rejected ["-Wl,--bogus", "x.o"]
#guard rejected ["-Wl,-o,elsewhere", "x.o"]
#guard rejected ["-Wl,--whole-arch", "x.o"]
#guard (ok ["-Wl,-soname,-shared,--hash-style=gnu,-z,relro,-znow,--build-id", "x.o"]).isSome
#guard (msg ["-Wl,--bogus", "x.o"]) == "lean-cc: unsupported linker option '--bogus' in '-Wl,--bogus' (rejected because it may change semantics)"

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

/-! PR 21's first review: the compiled unit given to the linked-image check
(`CUnit.unitOfObj`) carries each section's alignment, which the check
asks of its placement (`ImageCheck.placements`). -/

/-- The pieces' kinds and alignments of a compiled unit with a 4-aligned
`.data` object. -/
def alignedPieces : Option (List (VerifiedCC.Target.Link.SecKind × Nat)) :=
  match VerifiedCC.IR.Lc.LowerTests.parse "int g = 7; int main(void) { return g; }" with
  | .ok p => match VerifiedCC.Compile.compileUnit { unitTag := "al" } p with
    | .ok o => some ((CUnit.unitOfObj "al" o).pieces.map fun q => (q.kind, q.align))
    | .error _ => none
  | .error _ => none

open Lean Elab Tactic in
def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

theorem unitOfObj_align : True := by
  run_tac expectEq alignedPieces (some [(.text, 1), (.data, 4)])
  trivial

/-! PR 21's second review: `--check-image --c-unit` carries the C units'
source interface (`CUnit.ifaceOfC`, `Open.ifaceOf`), so the check asks
the foreign definition of a declared object to fit it
(`ImageCheck.ifaceProblems`; tests/link-image.sh runs it on an
undersized and a misaligned foreign `y`). -/

/-- The declared objects of `rw-main.c`'s source: `y`, four bytes,
aligned to 4. -/
def rwMainObjs : IO (Option (List (String × Nat × Nat))) := do
  let src ← IO.FS.readFile "tests/link-image/rw-main.c"
  return match VerifiedCC.IR.Lc.LowerTests.parse src with
    | .ok p => some (CUnit.ifaceOfC [("rw-main.c", p)]).objs
    | .error _ => none

theorem ifaceOfC_objs : True := by
  run_tac do expectEq (← rwMainObjs) (some [("y", 4, 4)])
  trivial

/-! PR 21's third review: C units of one basename get different tags
(`CUnit.tagOf` hashes the path), each one the asm library accepts
(`Opts.TagOk`); tests/link-image.sh links `a/io.c` with `b/io.c`. -/

def tagOkB (t : String) : Bool :=
  LeanX86Asm.Names.isPlain t && (t.front.isAlpha || t.front == '_') && !t.startsWith "__vcc_"

theorem tagOf_distinct : True := by
  run_tac expectEq (CUnit.tagOf "/src/a/io.c" == CUnit.tagOf "/src/b/io.c") false
  run_tac expectEq (CUnit.tagOf "/src/a/io.c" == CUnit.tagOf "/src/a/io.c") true
  run_tac expectEq ((CUnit.tagOf "/src/a/io.c").startsWith "io_") true
  run_tac expectEq ([CUnit.tagOf "/src/a/io.c", CUnit.tagOf "/t/rw-main.c", CUnit.tagOf "/t/1x.c",
    CUnit.tagOf "/t/__vcc_x.c"].all tagOkB) true
  trivial
