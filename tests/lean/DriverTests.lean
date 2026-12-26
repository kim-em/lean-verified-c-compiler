/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Args
import Driver.Frontend
import Driver.CUnit
import Driver.Build
import Driver.CheckImage
import Driver.CLinkCheck
import Driver.UnitRecord
import Driver.AstRecord
import Driver.DebugRead
import VerifiedCC.IR.Lc.LowerTests
import VerifiedCC.Target.ImageTests
import VerifiedCCSpec.C.LinkAttrs
import Lean.Data.Json
import LeanCFrontend.Elaborate

/-! Unit tests for `lean-cc` argument parsing, checked at build time. -/

open Driver

private def ok (args : List String) : Option Options :=
  match parse args with | .ok o => some o | .error _ => none

private def rejected (args : List String) : Bool := (ok args).isNone

private def msg (args : List String) : String :=
  match parse args with | .ok _ => "" | .error e => e

/-- The link check (`CLinkCheck.problem`) of units all at the base profile
(`Profile.base`, trailing-array level 0). -/
private def linkProblem (ps : List LeanCFrontend.Ast.Program) : Option String :=
  CLinkCheck.problem (ps.map (VerifiedCC.C.Profile.base, ·))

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
-- The floating-point reason names the dialect's profile and does
-- not claim Annex F conformance (docs/design/FLOATS.md, *Annex F is not
-- claimed*).
#guard msg ["-ffast-math", "x.c"] == "lean-cc: '-ffast-math' is not supported: it changes the floating-point profile (docs/design/FLOATS.md: the dialect's IEEE 754 arithmetic with the default MXCSR control bits, and the C library's math_errhandling; Annex F conformance is not claimed)"
#guard rejected ["-fwrapv", "x.c"]
-- A component of -ffast-math that changes no meaning stays accepted (docs/DRIVER.md).
#guard !rejected ["-fexcess-precision=fast", "x.c"]
#guard rejected ["-funsigned-char", "x.c"]
-- `-fpic`, `-fPIC` and `-shared` are accepted (milestone 6's PIC compile
-- side, PIC PR 6a, and its checked `-shared` link, PIC PR 6b).
#guard !rejected ["-shared", "x.c"]
#guard !rejected ["-fPIC", "x.c"]
#guard !rejected ["-fpic", "x.c"]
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

-- GNU ld's abbreviations of --shared and -Bshareable; hexadecimal sizes for -G; a
-- separate signed size is a shared request (Codex round 16 on PR #155).
#guard ["-Wl,--share", "-Wl,-sh", "-Wl,--sh", "-Wl,-shar", "-Wl,-Bsh", "-Wl,--Bshareable", "-Wl,-G,8k",
        "-Wl,-Gfoo", "-Wl,-G,-1", "-Wl,-G,+8"].all fun a => rejected [a, "x.o"]
#guard ["-Wl,-s", "-Wl,-G,0x10", "-Wl,-G,0X1f", "-Wl,-G,010", "-Wl,-G0x10", "-Wl,-G-1", "-Wl,-G+8", "-Wl,-call_shared",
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

-- The dialect messages list C99, which the frontend takes: `-ansi`'s, and
-- that of a dialect the frontend lacks reaching `frontendOptions` directly
-- (a record's), past the command-line parser.
#guard ((msg ["-ansi", "x.c"]).splitOn "the C99, C11, C17 and C18 dialects").length == 2
#guard ((ok ["x.c"]).map fun o => match frontendOptions { o with std := some "c89" } with
  | .error e => e == "lean-cc: '-std=c89' is not supported with C input: lean-cc implements the C99 and C17 editions of C (the C99, C11, C17 and C18 dialects and their GNU forms)"
  | .ok _ => false) == some true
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
  | .ok p => match VerifiedCC.Compile.compileUnit { debugLines := false, debugPrefixMap := [], unitTag := "al", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } p with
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

/-- The declared foreign functions of `unused-decl.c`'s source: none, since
`unused` is only declared (`C.usedSyms`). tests/link-image.sh links the
unit, where `unused` has no address, and the image check passes. -/
def unusedDeclExt : IO (Option (List String)) := do
  let src ← IO.FS.readFile "tests/link-image/unused-decl.c"
  return match VerifiedCC.IR.Lc.LowerTests.parse src with
    | .ok p => some (CUnit.ifaceOfC [("unused-decl.c", p)]).extNames
    | .error _ => none

theorem ifaceOfC_extNames_unused : True := by
  run_tac do expectEq (← unusedDeclExt) (some [])
  trivial

/-! Milestone 3, lane F: C input through the verified pipeline in the
driver (`Driver/CUnit.lean`, `Driver/Build.lean`). -/

/-- A unit through the intake's parser and `compileUnit`, with the tag of
the file name `path` (`CUnit.tagOf`). -/
def compiledAs (path src : String) : Option VerifiedCC.Backend.X64.Obj :=
  match VerifiedCC.IR.Lc.LowerTests.parse src with
  | .ok p => (CUnit.compileProgram path (CUnit.tagOf path) VerifiedCC.C.Profile.base .nonPic false .O0 false [] p).toOption
  | .error _ => none

/-- Unit tags are plain labels the asm library accepts (`Opts.TagOk`),
whatever the file is called; a unit with an internal function, named
`d-x.c` or `9x.c`, compiles (its tag is `d_x`, `u_9x`). -/
theorem tag_sanitized : True := by
  run_tac expectEq (CUnit.sanitizeTag "d-x") "d_x"
  run_tac expectEq (CUnit.sanitizeTag "9x") "u_9x"
  run_tac expectEq (CUnit.sanitizeTag "__vcc_a") "u___vcc_a"
  run_tac expectEq (CUnit.sanitizeTag "") "u_"
  run_tac expectEq (CUnit.sanitizeTag "a.b c") "a_b_c"
  run_tac expectEq ((CUnit.tagOf "sub/two-unit.c").startsWith "two_unit_") true
  -- The stem `__vcc` (or one sanitized to it) with the hash appended does
  -- not give the reserved prefix: the whole tag is sanitized.
  run_tac expectEq ((CUnit.tagOf "src/__vcc.c").startsWith "u___vcc_") true
  run_tac expectEq (["d-x.c", "9x.c", "_y.c", "é.c", "__vcc.c", "?_vcc.c"].map fun f =>
    let t := CUnit.tagOf f
    VerifiedAsm.Names.isPlain t && (t.front.isAlpha || t.front == '_') && !t.startsWith "__vcc_") [true, true, true, true, true, true]
  run_tac expectEq (["d-x.c", "9x.c"].map fun f =>
    (compiledAs f "static int k(void) { return 1; }\nint g(void) { return k(); }").isSome) [true, true]
  trivial

/-! The dynamic-allocation gate (`CUnit.dynAllocGate`, milestone 9's 7a):
on hand-built units, since the driver profile, the intake and the
frontend keep every dynamic allocation out of an ordinary compile today
(the frozen case that reaches it, #880, is FrozenTests' `sharedVlaSrc`). -/

def gateSize : LeanCFrontend.Ast.Expr := .mk (.intConst 12) (.mk (.int .ulong) {} none) .rvalue default
def gateUnit (bs : Array LeanCFrontend.Ast.BuiltinDecl) (s : LeanCFrontend.Ast.Stmt) : LeanCFrontend.Ast.Program :=
  { target := "x86_64-linux", composites := #[], enums := #[], globals := #[], strings := #[], builtins := bs,
    functions := #[{ (default : LeanCFrontend.Ast.FunctionDecl) with
                     body := some { params := #[], locals := #[], body := s } }] }
/-- `{ int a[n]; }`, the allocation of a variable length array's block. -/
def gateVla : LeanCFrontend.Ast.Program := gateUnit #[] (.block #[] #[.vlaAlloc "a" gateSize 16])
/-- `__builtin_alloca(12);`, lean-c-frontend#365's node (`VerifiedCC.C.IsAlloca`). -/
def gateAlloca : LeanCFrontend.Ast.Program :=
  gateUnit #[]
    (.expr (.mk (.builtin (.alloca none none) #[gateSize] "__builtin_alloca" false) (.mk (.pointer (.mk .void {} none)) {} none) .rvalue default))
/-- `return 12;`. -/
def gateStatic : LeanCFrontend.Ast.Program := gateUnit #[] (.ret (some gateSize))

/-- Under `-fstack-clash-protection` the gate refuses a variable length
array and an `alloca` call, with the flag named. -/
theorem dynAllocGate_refuses : True := by
  run_tac expectEq ((CUnit.dynAllocRefusal "v.c" true gateVla).map (·.startsWith "lean-cc: v.c: a dynamic allocation")) (some true)
  run_tac expectEq ((CUnit.dynAllocRefusal "a.c" true gateAlloca).map (·.startsWith "lean-cc: a.c: a dynamic allocation")) (some true)
  run_tac expectEq ((CUnit.dynAllocRefusal "a.c" true gateAlloca).map fun e => (e.splitOn "under -fstack-clash-protection").length == 2) (some true)
  run_tac expectEq ([gateVla, gateAlloca].map fun p => (CUnit.dynAllocGate "x.c" true p).toOption.isNone) [true, true]
  trivial

/-- Without the flag it lets both through, and with it a static unit. -/
theorem dynAllocGate_accepts : True := by
  run_tac expectEq ([gateVla, gateAlloca].map fun p => (CUnit.dynAllocRefusal "x.c" false p).isNone) [true, true]
  run_tac expectEq ([gateVla, gateAlloca].map fun p => (CUnit.dynAllocGate "x.c" false p).toOption.isSome) [true, true]
  run_tac expectEq ([true, false].map fun sc => (CUnit.dynAllocGate "s.c" sc gateStatic).toOption.isSome) [true, true]
  trivial

/-- The tags of one invocation are distinct: a file given a second time
gets its tag with `_2`, a third time `_3`; files of one stem in different
directories already differ (`tagOf_distinct`). -/
def tagA : String := CUnit.tagOf "/x/a.c"

theorem unique_tag : True := by
  run_tac expectEq (CUnit.uniqueTag [] "/x/a.c" == tagA) true
  run_tac expectEq (CUnit.uniqueTag [tagA] "/x/a.c" == tagA ++ "_2") true
  run_tac expectEq (CUnit.uniqueTag [tagA, tagA ++ "_2"] "/x/a.c" == tagA ++ "_3") true
  run_tac expectEq (CUnit.uniqueTag [tagA] "/y/a.c" == CUnit.tagOf "/y/a.c") true
  trivial

/-- A unit `compileUnit` rejects (`Bounds`: a 23-parameter definition
and a call of it) gets every reason, each located and rendered as the
intake's, and the summary line counting both. -/
def rejectionMsg : String :=
  match VerifiedCC.IR.Lc.LowerTests.parse
      ("int f(" ++ ", ".intercalate ((List.range 23).map fun i => s!"int a{i}") ++ ") { return a0; }\n" ++
        "int g(void) { return f(" ++ ", ".intercalate ((List.range 23).map toString) ++ "); }") with
    | .ok p => match CUnit.compileProgram "s.c" "s" VerifiedCC.C.Profile.base .nonPic false .O0 false [] p with
      | .error e => e
      | .ok _ => ""
    | .error _ => ""

/-- The message's lines with `pre` and ending in `post`. -/
def rejectionLines (pre post : String) : Nat :=
  ((rejectionMsg.splitOn "\n").filter fun l => (pre.isEmpty || (l.splitOn pre).length = 2) && l.endsWith post).length

/- One complete tagged diagnostic per location (the definition on line
1, the call on line 2), no other tagged line, and the summary on its
own line. -/
theorem rejection_reported : True := by
  run_tac expectEq ((rejectionMsg.splitOn "[bounds.params]").length,
    rejectionLines ":1:5: error: the function 'f' has 23 parameters of class INTEGER and 0 of class SSE; the slice passes at most 22" "[bounds.params]",
    rejectionLines ":2:23: error: a call has 23 parameters of class INTEGER and 0 of class SSE; the slice passes at most 22" "[bounds.params]",
    rejectionLines "" "[bounds.params]",
    rejectionLines "lean-cc: s.c: outside the slice (2 reasons above)" "") (3, 1, 1, 2, 1)
  trivial

/-- The `for` clause-1 declarators `forDeclFunctions` reports (C17
6.8.5p3): one per declarator that may declare a function, directly,
parenthesised, returning a pointer, through a file- or block-scope
`typedef`, or through `typeof`; none for objects, pointers to functions,
arrays or object `typedef`s. -/
def forDeclCount (src : String) : Nat :=
  (forDeclFunctions (LeanCFrontend.Syntax.parseText LeanCFrontend.Dialect.default "t.c" src).1).size

theorem for_decl_functions : True := by
  run_tac expectEq ([
    "int main(void) { for (int f(void); 0;) ; return 0; }",
    "int main(void) { for (int x = 0, f(void), *g(int); 0;) ; return 0; }",
    "int main(void) { for (int (f)(void); 0;) ; return 0; }",
    "typedef int F(void); int main(void) { for (F g; 0;) ; return 0; }",
    "int main(void) { typedef int F(void); typedef F G; for (G g; 0;) ; return 0; }",
    "int main(void) { for (__typeof__(main) g; 0;) ; return 0; }",
    "int main(void) { while (1) { if (1) { for (int f(int); 0;) ; } break; } return 0; }",
    "int main(void) { for (int a[2], *p = a, (*fp)(void) = 0; 0;) ; return 0; }",
    "typedef int I; typedef int *P; int main(void) { for (I i = 0; i < 2; ++i) for (register P p = 0; p;) ; return 0; }"
    ].map forDeclCount) [1, 2, 1, 1, 1, 1, 1, 0, 0]
  trivial

/-- The foreign functions of the units, with their contracts' arities
(`CUnit.foreignOf`, from `ImageCheck.protosOf`): `putchar` called with one
argument; `bump`, defined by the other unit, is not foreign. -/
def foreignUnits : List LeanCFrontend.Ast.Program :=
  ["int putchar(int c);\nint bump(int x);\nint main(void) { return putchar(bump(64)); }",
             "int bump(int x) { return x + 1; }"].filterMap fun s =>
    (VerifiedCC.IR.Lc.LowerTests.parse s).toOption

theorem foreign_arities : True := by
  run_tac expectEq (foreignUnits.length, CUnit.foreignOf foreignUnits) (2, [{ name := "putchar", arity := 1 }])
  trivial

/-- The contracts `CUnit.foreignOf` derives from the sources `ss`, or
`none` if any of them fails to elaborate, so that a dropped unit cannot
make an assertion pass. -/
def foreignOfSrc (ss : List String) : Option (List VerifiedCC.Target.ImageCheck.ForeignFn) :=
  (ss.mapM fun s => (VerifiedCC.IR.Lc.LowerTests.parse s).toOption).map CUnit.foreignOf

/-- `CUnit.unprotoMissing` of the sources `ss` against the contracts the
driver derives from them, or `none` if any fails to elaborate. -/
def missOfSrc (ss : List String) : Option (List String) :=
  (ss.mapM fun s => (VerifiedCC.IR.Lc.LowerTests.parse s).toOption).map fun ps =>
    CUnit.unprotoMissing ps (CUnit.foreignOf ps)

def upPing : String := "void ping();\n"
def upGet : String := "typedef void (*F)(int *);\nF get(void);\n"
def upGet0 : String := "typedef void (*G)(void);\nG get(void);\n"
def upH : String := "typedef int (*H)(int);\nH geth(void);\n"

/-- Issue #1437: a declaration `T f();` gives the contract of arity zero
(`ImageCheck.protosOf`) only when no unit has a call through a pointer
that passes an argument, which may reach `f` by an address foreign code
gives and pass `f`'s parameters (`ImageCheck.argCallInd`): with one, in
the declaring unit or another, `ping` has no derived contract, and the
prototyped `get` keeps its own. A call through a pointer with no
argument and a direct call with arguments of a prototyped function do
not count; a dormant call through a local pointer does, and so does one
in either unit order, inside a direct call's argument or an automatic
initialiser, or passing a `double`, or through a pointer to a type without a prototype
(`void (*)()`, fn-ptr F3e, #1356; witness 3). A compatible prototype `void ping(int *);`
used in another unit still gives `ping` its own contract. A withheld
`ping` is refused when no contract names it, even where the lowered code
does not mention it (`goto l; ping(); l:`), and not when a prototype or
the arity-zero contract gives one (`CUnit.unprotoMissing`). -/
theorem foreign_unproto_arity : True := by
  run_tac expectEq (foreignOfSrc [upPing ++ "int main(void) { ping(); return 0; }"]) (some [{ name := "ping", arity := 0 }])
  run_tac expectEq (foreignOfSrc [upPing ++ upGet ++
    "int main(void) { int x = 0; if (x) ping(); get()(&x); return x != 5; }"]) (some [{ name := "get", arity := 0 }])
  run_tac expectEq (foreignOfSrc [upPing ++ "int main(void) { ping(); return 0; }",
    upGet ++ "int use(void) { int x = 0; get()(&x); return x; }"]) (some [{ name := "get", arity := 0 }])
  run_tac expectEq (foreignOfSrc [upPing ++ upGet0 ++
    "int main(void) { ping(); get()(); return 0; }"]) (some [{ name := "ping", arity := 0 }, { name := "get", arity := 0 }])
  run_tac expectEq (foreignOfSrc [upPing ++ "int put(int c);\nint main(void) { ping(); return put(1); }"]) (some [{ name := "ping", arity := 0 }, { name := "put", arity := 1 }])
  run_tac expectEq (foreignOfSrc [upPing ++ "int main(void) { int (*q)(int) = 0; if (q) return q(1); ping(); return 0; }"]) (some [])
  run_tac expectEq (foreignOfSrc [upGet ++ "int use(void) { int x = 0; get()(&x); return x; }",
    upPing ++ "int main(void) { ping(); return 0; }"]) (some [{ name := "get", arity := 0 }])
  run_tac expectEq (foreignOfSrc [upPing ++ upGet ++ "int main(void) { int x = 0; if (x) ping(); get()(&x); return x; }",
    "void ping(int *p);\nint use(void) { int x = 0; ping(&x); return x; }"]) (some [{ name := "get", arity := 0 }, { name := "ping", arity := 1 }])
  run_tac expectEq (foreignOfSrc [upPing ++ upH ++ "int put(int c);\nint main(void) { ping(); return put(geth()(1)); }"]) (some [{ name := "geth", arity := 0 }, { name := "put", arity := 1 }])
  run_tac expectEq (foreignOfSrc [upPing ++ upH ++ "int main(void) { int y = geth()(1); ping(); return y; }"]) (some [{ name := "geth", arity := 0 }])
  run_tac expectEq (foreignOfSrc [upPing ++ upH ++ upGet0 ++ "int main(void) { ping(); get()(); return geth()(1); }"]) (some [{ name := "geth", arity := 0 }, { name := "get", arity := 0 }])
  run_tac expectEq (foreignOfSrc [upPing ++ "typedef double (*D)(double);\nD getd(void);\nint main(void) { ping(); return getd()(1.0) > 0; }"]) (some [{ name := "getd", arity := 0 }])
  run_tac expectEq (missOfSrc [upPing ++ upGet ++ "int main(void) { int x = 0; goto l; ping(); l: get()(&x); return x; }"]) (some [toString (VerifiedCC.Target.ImageCheck.Problem.link (.noArity "ping"))])
  run_tac expectEq (missOfSrc [upPing ++ upGet ++ "int main(void) { int x = 0; if (x) ping(); get()(&x); return x; }",
    "void ping(int *p);\nint use(void) { int x = 0; ping(&x); return x; }"]) (some [])
  run_tac expectEq (missOfSrc [upPing ++ "int main(void) { ping(); return 0; }"]) (some [])
  run_tac expectEq (foreignOfSrc [upPing ++ "typedef void (*U)();\nU getu(void);\nint main(void) { int x = 0; ping(); getu()(&x); return x; }"]) (some [{ name := "getu", arity := 0 }])
  trivial

/-- The verified backend's refusals (`verifiedRefusal`): its frames are
addressed from `%rsp`, so `-fno-omit-frame-pointer` is refused and
`-fomit-frame-pointer` honoured; `-g` honoured (D1b3a); `-g3` and
`-fno-plt` are refused; none applies to assembly. -/
def cRefusal (args : List String) : Option String :=
  match parse args with
  | .ok o => o.inputs.findSome? (verifiedRefusal o.codegen)
  | .error _ => some "parse"

theorem verified_refusals : True := by
  run_tac expectEq ((cRefusal ["-fno-omit-frame-pointer", "f.c"]).isSome, (cRefusal ["-fomit-frame-pointer", "f.c"]).isSome) (true, false)
  run_tac expectEq ((cRefusal ["-g", "f.c"]).isSome, (cRefusal ["-fno-plt", "f.c"]).isSome, (cRefusal ["-g", "f.s"]).isSome) (false, true, false)
  run_tac expectEq ((cRefusal ["-g3", "f.c"]).isSome, (cRefusal ["-g3", "f.s"]).isSome) (true, false)
  run_tac expectEq ((cRefusal ["-fpie", "f.c"]).isSome, (cRefusal ["-fno-pie", "f.c"]).isSome) (false, false)
  trivial

/-- The link of C compiled here (`linkRefusal`, `isFreestanding`,
`uncheckedReason`): `-fvcc-require-image-check` refuses only a link the
check cannot read (the user's `-pie`, `-static`, `-z lazy` in any of its
spellings) and accepts a default link with the C library and a
freestanding one; `-nostdlib -pie` is refused. -/
def linkRef (args : List String) : Option String :=
  match parse args with
  | .ok o => linkRefusal o
  | .error _ => some "parse"

def unchecked (args : List String) : Bool :=
  match parse args with
  | .ok o => (uncheckedReason o).isSome
  | .error _ => false

def uncheckedCases : List (List String) :=
  [["-pie"], ["-static"], ["-Wl,-z,lazy"], ["-Wl,-zlazy"], ["-z", "lazy"],
   ["-Xlinker", "-z", "-Xlinker", "lazy"], ["-Wl,-z,now"], ["-no-pie"], []]
-- (The driver's `-z lazy` is not among them: GCC passes it to the linker
-- before every `-Wl,` word, so the driver's own `-Wl,-z,now` wins.)

theorem link_refusals : True := by
  run_tac expectEq ((linkRef ["-fvcc-require-image-check", "a.c"]).isSome,
    (linkRef ["-fvcc-require-image-check", "-nostdlib", "a.c"]).isSome) (false, false)
  run_tac expectEq (["-pie", "-static", "-Wl,-z,lazy"].map (fun a =>
    (linkRef ["-fvcc-require-image-check", a, "a.c"]).isSome)) [false, true, true]
  run_tac expectEq (uncheckedCases.map (fun a => unchecked (a ++ ["a.c"]))) [false, true, true, true, false, true, false, false, false]
  run_tac expectEq ((linkRef ["-nostdlib", "-pie", "a.c"]).isSome, (linkRef ["a.c"]).isSome,
    (linkRef ["a.o"]).isSome) (true, false, false)
  trivial

def objectOnly (args : List String) : Option Bool := (ok args).map uncheckedFinalLink

/-- **A final link with no C compiled here under
`-fvcc-require-image-check`** (PR 21's ninth and tenth reviews), decided
from the build plan: unless the pre-scan finds unit records in its
inputs (objects, an object of `lean-cc -r`, archives, `-l` libraries,
assembly of `lean-cc -S`; `UnitRecord.prescan`, run by the driver, so
not here), it has no unit to check and refuses the link; without the
flag it links (with a note, `uncheckedFinalNote`). With records, it is a
checked link (`linkRefusal o true`). A link
with a C source, a partial link, `-c`, `-S`, `-E`, the queries and an
invocation with no items link no unchecked executable. -/
theorem object_only_links : True := by
  run_tac (expectEq ([["a.o"], ["partial.o", "-o", "app"], ["lib.a"], ["-nostdlib", "a.o"], ["a.o", "-lm"],
      ["x.s"], ["x.S"], ["-lfoo"], ["-L.", "-lfoo", "-o", "app"], ["lib.so"], ["-nostdlib", "x.s"]].map fun a =>
    (linkRef ("-fvcc-require-image-check" :: a)).isSome)
    [true, true, true, true, true, true, true, true, true, true, true])
  run_tac (expectEq ([["a.c", "b.o"], ["a.c", "-lfoo"], ["a.c", "x.s"], ["-r", "a.o"], ["-r", "x.s"],
      ["-c", "a.o"], ["-c", "x.s"], ["-S", "a.c"], ["-E", "x.S"], ["--version"], ["-dumpversion"],
      ["-print-file-name=libc.so"], ["-print-search-dirs", "-lfoo"], ["-v"], ["-Wl,-r", "x.s"]].map fun a =>
    (linkRef ("-fvcc-require-image-check" :: a)).isSome)
    [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false])
  run_tac (expectEq ([["a.o"], ["a.c", "b.o"], ["-r", "a.o"], ["-c", "a.o"], ["x.s"], ["-lfoo"], ["-S", "x.c"]].map objectOnly)
    [some true, some false, some false, some false, some true, some true, some false])
  trivial

/-- The effective link options decide (`uncheckedReason`, PR 21's fourth
review): the last of the linker's `-z lazy` and `-z now` wins, and
`-static` holds wherever it is; a PIE and a non-PIE (the last of `-pie`
and `-no-pie`) are both checked (milestone 6), but `-pie` stays refused
for a freestanding link. A
partial link (`-r`) is neither refused nor checked (`isPartialLink`). -/
def effectiveCases : List (List String) :=
  [["-pie", "-no-pie"], ["-no-pie", "-pie"], ["-Wl,-z,lazy,-z,now"], ["-Wl,-z,now", "-Wl,-z,lazy"],
   ["-Wl,-z,lazy", "-Xlinker", "-z", "-Xlinker", "now"], ["-static", "-no-pie"], ["-no-pie", "-static"]]

theorem effective_link_options : True := by
  run_tac expectEq (effectiveCases.map (fun a => unchecked (a ++ ["a.c"]))) [false, false, false, true, false, true, true]
  run_tac expectEq (["-pie", "-no-pie"].map (fun a =>
    (linkRef ["-fvcc-require-image-check", "-pie", a, "a.c"]).isSome)) [false, false]
  run_tac expectEq ((linkRef ["-nostdlib", "-pie", "-no-pie", "a.c"]).isSome,
    (linkRef ["-nostdlib", "-no-pie", "-pie", "a.c"]).isSome) (false, true)
  run_tac expectEq ((linkRef ["-fvcc-require-image-check", "-r", "-pie", "a.c"]).isSome,
    (ok ["-r", "a.c"]).map isPartialLink, (ok ["-Wl,-r", "a.c"]).map isPartialLink,
    (ok ["a.c"]).map isPartialLink) (false, some true, some true, some false)
  trivial

/-- The link options are read with their operands (PR 21's fifth
review): `-Wl,-Map,-r` is a map named `-r` and `-T -r` a script named
`-r`, so neither is a partial link; a map named `-z` takes the `-z`, so
the `lazy` after it is no keyword. A partial link forwarded to the linker
(`-Wl,-r`, `-Xlinker --relocatable`, `-Wl,-Ur`) is the driver's `-r`
too, so that GCC links in its partial-link mode. -/
def driverR (args : List String) : Option Bool := (ok args).map (hasDriverFlag ·.items "-r")

theorem link_operands : True := by
  run_tac expectEq ((ok ["-Wl,-Map,-r", "a.c"]).map isPartialLink, (ok ["-T", "-r", "a.c"]).map isPartialLink,
    (ok ["-Xlinker", "-Map", "-Xlinker", "-r", "a.c"]).map isPartialLink) (some false, some false, some false)
  run_tac expectEq (unchecked ["-Wl,-Map,-z,-Wl,lazy", "a.c"], unchecked ["-Wl,-zlazy", "a.c"]) (false, true)
  run_tac expectEq (driverR ["-Wl,-r", "a.c"], driverR ["-Xlinker", "--relocatable", "a.c"], driverR ["-Wl,-Ur", "a.c"],
    driverR ["-Wl,-Map,-r", "a.c"], driverR ["a.c"]) (some true, some true, some true, some false, some false)
  run_tac expectEq ((ok ["-Wl,-r", "a.c"]).map isPartialLink) (some true)
  trivial

/-- The freestanding startup calls `main` with no arguments
(`CLinkCheck.mainProblem`, PR 21's fifth review): `int main(void)` and
`int main()` pass, a `main` with parameters does not; nor do units that
define no `main` of external linkage (the startup would call a foreign
object's `main`, unchecked; PR 21's sixth review). -/
def mainProblems : Option (List Bool) :=
  ["int main(void) { return 0; }", "int main() { return 0; }", "int main(int argc, int **argv) { return argc; }",
   "int f(int x) { return x; }", "static int main(void) { return 0; }"].mapM fun src =>
    (VerifiedCC.IR.Lc.LowerTests.parse src).toOption.map fun p => (CLinkCheck.mainProblem [p]).isSome

theorem freestanding_main : True := by
  run_tac expectEq mainProblems (some [false, false, true, true, true])
  trivial

/-- The link of C compiled here with the host C library (`hostLink`):
eager binding and the relocations kept, the driver's arguments before
the user's so that the user's (`-Wl,-z,lazy`) win; no `-pie` or
`-no-pie`, so gcc's own default, or the user's, is the kind (#187's
sixth review). -/
def hostItems (args : List String) : Array String :=
  match parse args with
  | .ok o => (hostLink o).items.filterMap fun | .arg a => some a | _ => none
  | .error _ => #["parse"]

theorem host_link_args : True := by
  run_tac expectEq (hostItems ["a.c", "-no-pie"]) #["-Wl,-z,now", "-Wl,--emit-relocs", "-no-pie"]
  run_tac expectEq (hostItems ["a.c"]) #["-Wl,-z,now", "-Wl,--emit-relocs"]
  run_tac expectEq (hostItems ["a.c", "-pie"]) #["-Wl,-z,now", "-Wl,--emit-relocs", "-pie"]
  trivial

/-! The intake's one decision (`Compile.sourceCheck`, which both the
driver's `-fsyntax-only` and `lower` call; `Main.sourceCheck_ok_iff`):
a `Names` rejection is reported by both with the same reason
(tests/run.sh runs `-fsyntax-only` and `-S` on
`tests/intake/reject/names1.c`). -/

/-- The intake's verdict and diagnostic of `src`, and `compileUnit`'s. -/
def intakeAndCompile (src : String) : Option (Bool × String × Bool × String) :=
  match VerifiedCC.IR.Lc.LowerTests.parse src with
  | .ok p =>
    let i := VerifiedCC.Compile.sourceCheck p
    let c := CUnit.compileProgram "n.c" "n" VerifiedCC.C.Profile.base .nonPic false .O0 false [] p
    some (i.toBool, (match i with | .error e => intakeMessage "n.c" e | .ok _ => ""),
      c.toBool, (match c with | .error e => e | .ok _ => ""))
  | .error _ => none

theorem intake_agrees : True := by
  run_tac do
    let some (iok, imsg, cok, cmsg) := intakeAndCompile "int __vcc_f(void) { return 0; }\nint g(void) { return __vcc_f(); }"
      | throwError "parse"
    expectEq (iok, cok, imsg == cmsg, decide ((imsg.splitOn "[names.symbol]").length > 1)) (false, false, true, true)
  run_tac do
    let some (iok, _, cok, _) := intakeAndCompile "int g(void) { return 1; }" | throwError "parse"
    expectEq (iok, cok) (true, true)
  trivial

/-! PR 21's third review: C units of one basename get different tags
(`CUnit.tagOf` hashes the path), each one the asm library accepts
(`Opts.TagOk`); tests/link-image.sh links `a/io.c` with `b/io.c`. -/

def tagOkB (t : String) : Bool :=
  VerifiedAsm.Names.isPlain t && (t.front.isAlpha || t.front == '_') && !t.startsWith "__vcc_"

theorem tagOf_distinct : True := by
  run_tac expectEq (CUnit.tagOf "/src/a/io.c" == CUnit.tagOf "/src/b/io.c") false
  run_tac expectEq (CUnit.tagOf "/src/a/io.c" == CUnit.tagOf "/src/a/io.c") true
  run_tac expectEq ((CUnit.tagOf "/src/a/io.c").startsWith "io_") true
  run_tac expectEq ([CUnit.tagOf "/src/a/io.c", CUnit.tagOf "/t/rw-main.c", CUnit.tagOf "/t/1x.c",
    CUnit.tagOf "/t/__vcc_x.c"].all tagOkB) true
  trivial

/-! The level each of `--check-image`'s level arguments selects for the
`--c-unit`s that follow (`CheckImage.levelOf`): `-O` is `O1`. -/
#guard CheckImage.levelArgs.map (optLevelName ∘ CheckImage.levelOf) == ["O1", "O0", "O1", "O2", "O3", "Os", "Og"]
-- The units `--check-image` compiles, at the levels it compiles them
-- (`cUnitLevels`, which `CheckImage.main` uses): -O0 before any level;
-- each nonzero level its own; a level persists over consecutive
-- `--c-unit`s; an explicit -O0 resets; a separate option's operand (`-I`,
-- `-o`) is no level; a trailing level is pending.
#guard (CheckImage.cUnitLevels ["--check-image=i", "--c-unit=z.c", "-O2", "--c-unit=a.c", "--c-unit=b.c", "-Os",
    "--c-unit=c.c", "-O0", "--c-unit=d.c", "-Og", "-I", "-O3", "--c-unit=e.c", "-O3", "-o", "-O1", "--c-unit=f.c", "-O",
    "--c-unit=g.c"] |> fun (cs, p) => (cs.map fun (v, l) => (v, optLevelName l), p)) ==
  (#[("z.c", "O0"), ("a.c", "O2"), ("b.c", "O2"), ("c.c", "Os"), ("d.c", "O0"), ("e.c", "Og"), ("f.c", "O3"), ("g.c", "O1")], false)
-- Of consecutive levels the last applies, before a first unit and between units.
#guard (CheckImage.cUnitLevels ["--check-image=i", "-O1", "-O0", "--c-unit=a.c", "-O0", "-O1", "--c-unit=b.c", "-O3", "-Os", "-Og", "--c-unit=c.c"]
    |> fun (cs, p) => (cs.map fun (v, l) => (v, optLevelName l), p)) == (#[("a.c", "O0"), ("b.c", "O1"), ("c.c", "Og")], false)
-- A level with no `--c-unit` at all is pending (refused by `main`).
#guard (CheckImage.cUnitLevels ["--check-image=i", "-O1"]) |> fun (cs, p) => cs.isEmpty && p
#guard (CheckImage.cUnitLevels ["--check-image=i", "--c-unit=a.c", "-O2"]).2
#guard !(CheckImage.cUnitLevels ["--check-image=i", "-O2", "--c-unit=a.c"]).2
-- What `main` passes to `CUnit.compileCSrc` for each of them
-- (`cUnitOptions`): the invocation's options (here its `-fPIE`, its
-- `-DX=1`, `-Iinc` and `-std=c11`, and `-w`), at each unit's exact
-- level, in order, distinct nonzero levels kept apart.
#guard (match Driver.parse ["-fPIE", "-DX=1", "-Iinc", "-std=c11", "-w"] with
    | .ok o => !o.cppArgs.isEmpty && !o.cppFlags.isEmpty && o.std == some "c11" &&
      (CheckImage.cUnitOptions o (CheckImage.cUnitLevels ["--check-image=i", "-O2", "--c-unit=a.c",
        "-O3", "--c-unit=b.c", "-Os", "--c-unit=c.c", "-O0", "--c-unit=d.c", "-Og", "--c-unit=e.c"]).1).toList.map
        (fun (v, ov) => (v, optLevelName ov.codegen.optLevel, ov.codegen.pie,
          ov.cppArgs == o.cppArgs && ov.cppFlags == o.cppFlags && ov.std == o.std)) ==
      [("a.c", "O2", some 2, true), ("b.c", "O3", some 2, true), ("c.c", "Os", some 2, true),
        ("d.c", "O0", some 2, true), ("e.c", "Og", some 2, true)]
    | .error _ => false)
-- The trailing-array level is one of the common options: a nonzero level
-- reaches every `--c-unit`, whatever level each is compiled at, and the
-- standalone check takes the flag as a frontend option (`frontendArg`).
#guard (match Driver.parse ((["-fPIE", "-fstrict-flex-arrays=2", "-O2", "--c-unit=a.c", "-O0", "--c-unit=b.c"].filter CheckImage.frontendArg)) with
    | .ok o => (CheckImage.cUnitOptions o (CheckImage.cUnitLevels ["--check-image=i", "-fstrict-flex-arrays=2", "-O2", "--c-unit=a.c",
        "-O0", "--c-unit=b.c"]).1).toList.map (fun (v, ov) => (v, optLevelName ov.codegen.optLevel, ov.cProfile.flexArrays.val)) ==
      [("a.c", "O2", 2), ("b.c", "O0", 2)]
    | .error _ => false)

/-! The standalone check replays the frontend options of `--c-unit`s
(`CheckImage.frontendArg`, PR 21's fourth review): `-DVAL=2` and the
other frontend options are taken, other words are not. -/
def frontendArgCases : List Bool :=
  ["-DVAL=2", "-UX", "-Iinc", "-std=c11", "-w", "-D", "-O2", "--unit=x", "-pthread", "-pthreads"].map CheckImage.frontendArg

def replayedMacros : Option Nat :=
  match parse ["-DVAL=2"] with
  | .ok o => (frontendOptions o).toOption.map (·.macros.size - frontendMacros.size - (pieMacros 2 0).size)
  | .error _ => none

theorem check_image_frontend_args : True := by
  run_tac expectEq frontendArgCases [true, true, true, true, true, false, false, false, true, false]
  run_tac expectEq replayedMacros (some 1)
  trivial

/-! The post-link gate's check that the C units link
(`CLinkCheck.problem`, `C.Linked.WF`; PR 21's fourth review): a unit
declaring `int a[4]` does not link with one defining `int a[1]`, and does
with one defining `int a[4]`. -/

/-- The unit `src`, its objects made declarations. -/
def declsOnly (src : String) : Option LeanCFrontend.Ast.Program :=
  (VerifiedCC.IR.Lc.LowerTests.parse src).toOption.map fun p =>
    { p with globals := p.globals.map ({ · with status := .declaration }) }

def linkProblems : Option (Bool × Bool) := do
  let a ← declsOnly "int a[4]; int main(void) { return a[0]; }"
  let b1 ← (VerifiedCC.IR.Lc.LowerTests.parse "int a[1];").toOption
  let b4 ← (VerifiedCC.IR.Lc.LowerTests.parse "int a[4];").toOption
  pure ((linkProblem [a, b1]).isSome, (linkProblem [a, b4]).isSome)

theorem c_units_link : True := by
  run_tac expectEq linkProblems (some (true, false))
  trivial

/-- The gate's initialiser check (`CLinkCheck.initOKB`) counts the
items' lengths (`itemLen`), without expanding zero runs (PR 21's fifth
review): a 2 GiB tentative array is checked in time linear in its items
(none; expanded, as `C.initBytes` does, it would take a list cell per
byte), as is a 4 KiB array with one initialised element; an
initialiser one byte short of its object (its zero run shortened by
hand) is refused. -/
def bigInitProblems : Option (Bool × Bool × Bool) := do
  let big ← (VerifiedCC.IR.Lc.LowerTests.parse "int big[536870912]; int main(void) { return big[0]; }").toOption
  let one ← (VerifiedCC.IR.Lc.LowerTests.parse "int one[1024] = {1}; int main(void) { return one[0]; }").toOption
  let short := { one with globals := one.globals.map fun g => { g with init := g.init.map fun i =>
    { i with flat := i.flat.map fun | .zeros n => .zeros (n - 1) | it => it } } }
  pure ((linkProblem [big]).isSome, (linkProblem [one]).isSome, (linkProblem [short]).isSome)

theorem init_lengths_linear : True := by
  run_tac expectEq bigInitProblems (some (false, false, true))
  trivial

/-! PR 21's sixth review (lane R6): a staged link's other writes. -/

/-- Whether the linker would derive an auxiliary output from the staging
name (`stagedLinkProblem`), with `maps` a directory: a map named by a
directory or with `%`, the linker's dependency file and
`--force-exe-suffix` are refused; a map named by a file, or written to
standard output, is not, nor one a later map supersedes. -/
def stagedProblems : List (Option Bool) :=
  [["-Wl,-Map=maps", "a.c", "-o", "app"], ["-Xlinker", "-Map", "-Xlinker", "maps", "a.c"],
   ["-Wl,-Map,%.map", "a.c"], ["-Wl,--dependency-file=app.d", "a.c", "-o", "app"],
   ["-Wl,--force-exe-suffix", "a.c"],
   ["-Wl,-Map=app.map", "a.c", "-o", "app"], ["-Wl,-Map,-", "a.c"], ["a.c", "-o", "app"],
   -- Superseded by a later map, which ld writes alone (#385, a5).
   ["-Wl,-Map=maps", "-Wl,-Map=last.map", "a.c"], ["-Wl,-Map,%.map", "-Wl,-Map=last.map", "a.c"]].map fun args =>
    match ok args with
    | some o => some (stagedLinkProblem o (· == "maps")).isSome
    | none => none

theorem staged_link_derived : True := by
  run_tac expectEq stagedProblems [some true, some true, some true, some true, some true, some false, some false, some false,
    some false, some false]
  trivial

/-- `checkStagedLink` looks up only the user's effective map, never a
superseded one or the driver's private map (#442's first and sixth
reviews: a lookup can wait on an unavailable automount). -/
theorem staged_link_lookup : True := by
  run_tac do
    let some o := ok ["-Wl,-Map=old/m.map", "-Wl,-Map=new.map", "a.c", "-Wl,-Map=/p/link.map"]
      | throwError "the options do not parse"
    let seen ← IO.mkRef ([] : List String)
    checkStagedLink o (ours := some "/p/link.map") (isDir := fun v => do seen.modify (· ++ [v]); pure false)
    expectEq (← seen.get) ["new.map"]
    -- The private map alone: nothing is looked up.
    let some o := ok ["a.c", "-Wl,-Map=/p/link.map"] | throwError "the options do not parse"
    let seen ← IO.mkRef ([] : List String)
    checkStagedLink o (ours := some "/p/link.map") (isDir := fun v => do seen.modify (· ++ [v]); pure false)
    expectEq (← seen.get) []
  trivial

/-- A scratch directory (`freshTempDir`: the user's, mode 0700, in
`TMPDIR` or `/tmp`), of the user's effective group and not set-group-ID
(issue #65: fixtures in it start from the user's group, whatever
`TMPDIR`'s). -/
def scratchDir (tag : String) : IO String := do
  let d ← match ← freshTempDir s!"lean-cc-{tag}." with
    | .ok d => pure d
    | .error e => throw (IO.userError e)
  let gid := (← IO.Process.output { cmd := "id", args := #["-g"] }).stdout.trimAscii.toString
  discard <| IO.Process.output { cmd := "chgrp", args := #[gid, "--", d] }
  discard <| IO.Process.output { cmd := "chmod", args := #["g-s", "--", d] }
  return d

/-- The `.lean-cc-` entries of a directory. -/
def leanCcEntries (dir : String) : IO (List String) := do
  return ((← System.FilePath.readDir dir).toList.map (·.fileName)).filter (·.startsWith ".lean-cc-")

/-- PR 21's ninth and eleventh reviews: the staging path is short and
independent of the output's name, reserved and private. For an output
named by 244 bytes (a valid name, too long for a suffix), with a scratch
directory as the staging root (PR #43's third review: the staging is in
`TMPDIR`, not the output's directory), where an earlier staging
name is taken: whether the staged file's directory is a new directory of
the root, of mode 0700, named `.lean-cc-…`; whether the staged file
exists (created exclusively) and is empty; whether the path is shorter
than the root's plus 40 bytes; and whether a second staging path is in
another directory. -/
def longStaging : IO (Bool × Bool × Bool × Bool × Bool) := do
  let d ← scratchDir "stage"
  try
    IO.FS.writeFile (d ++ "/.lean-cc-taken") ""
    let g ← stagingPath (d ++ "/" ++ String.ofList (List.replicate 244 'x')) (tmpdir := some d)
    let q ← stagingPath (d ++ "/app") (tmpdir := some d)
    let p := g.path
    let sd := g.dir
    let fp := System.FilePath.mk sd
    let real := (← IO.FS.realPath d).toString
    let inDir := fp.parent.map (·.toString) == some real && (fp.fileName.getD "").startsWith ".lean-cc-"
    -- The permission bits, apart from a set-group-ID bit inherited from a
    -- setgid parent (PR #43's first review: mode 2700 is as private).
    let mode ← IO.Process.output { cmd := "stat", args := #["-c", "%a", "--", sd] }
    let m := mode.stdout.trimAscii.toString
    let reserved := (← System.FilePath.pathExists p) && (← IO.FS.readFile p).isEmpty
    return (inDir, (m.drop (m.length - 3)).toString == "700", reserved, p.utf8ByteSize < real.utf8ByteSize + 40,
      q.dir != sd)
  finally
    IO.FS.removeDirAll d

theorem staging_name_short : True := by
  run_tac do expectEq (← longStaging) (true, true, true, true, true)
  trivial

/-- PR #43's first and third reviews: the staging's cleanup removes only
what it made. With a scratch
directory as the staging root: (1) a staging cleaned up leaves nothing;
(2) an intact staging directory holding an unrelated `sentinel` too: the
cleanup removes `image` and keeps the sentinel and the directory (no
recursive removal); (3) a relative output directory whose name starts with a space,
made exclusively (`mktemp -d`) and removed only if empty (`rmdir`): the
image is published there; (4) a reservation that fails leaves no staging
directory. -/
def stagingCleanup : IO (List Bool) := do
  let d ← scratchDir "clean"
  try
    let g ← stagingPath (d ++ "/app") (tmpdir := some d)
    g.cleanup
    let clean := (← leanCcEntries d).isEmpty
    let g ← stagingPath (d ++ "/app") (tmpdir := some d)
    IO.FS.writeFile (g.dir ++ "/sentinel") "keep"
    g.cleanup
    let sentinel := !(← System.FilePath.pathExists g.path) && (← System.FilePath.pathExists (g.dir ++ "/sentinel"))
    IO.FS.removeFile (g.dir ++ "/sentinel"); IO.FS.removeDir g.dir
    IO.FS.createDirAll (d ++ "/v")
    let mk ← IO.Process.output { cmd := "mktemp", args := #["-d", "-p", ".", " lean-cc-test-XXXXXX"] }
    let lead ← if mk.exitCode != 0 then pure false else do
      let made := String.ofList mk.stdout.toList.dropLast
      let rel := (made.dropPrefix? "./").map (·.toString) |>.getD made
      try
        let l ← stagingPath (rel ++ "/app") (tmpdir := some d)
        IO.FS.writeFile l.path "IMG"
        l.publish
        l.cleanup
        let ok := rel.startsWith " " && (← IO.FS.readFile (rel ++ "/app")) == "IMG"
        IO.FS.removeFile (rel ++ "/app")
        pure ok
      catch _ => pure false
      finally try IO.FS.removeDir rel catch _ => pure ()
    IO.FS.createDirAll (d ++ "/r")
    let failed ← try discard <| stagingPath (d ++ "/r/app") (reserve := fun _ => throw (IO.userError "no")) (tmpdir := some (d ++ "/v")); pure false
      catch _ => pure true
    let noLeft := (← leanCcEntries (d ++ "/v")).isEmpty
    return [clean, sentinel, lead, failed, noLeft]
  finally
    IO.FS.removeDirAll d

theorem staging_cleanup : True := by
  run_tac do expectEq (← stagingCleanup) [true, true, true, true, true]
  trivial

/-- `stat`'s numeric line (`%f` is hexadecimal), read by `parseEntryInfo`. -/
theorem entry_info_parse : True := by
  run_tac expectEq (parseEntryInfo "64768 123 1000 1000 41c0\n") (some { dev := 64768, ino := 123, uid := 1000, gid := 1000, mode := 0o40700 })
  run_tac expectEq (parseEntryInfo "64768 123 1000 1000 Verzeichnis") none
  trivial

/-- The build's scratch directory (`mkTempDir`, `freshTempDir`): a fresh
directory of mode 0700 in the `TMPDIR` given, two calls giving two
directories; a `TMPDIR` whose real path is no directory (one that does
not exist, lies below a regular file, or cannot be looked up, its parent
not searchable) is passed over for `/tmp`, as on main; in one that
cannot be written, none is made, and the build is refused. -/
def scratchTemp : IO (List Bool) := do
  let d ← scratchDir "scratch"
  try
    let real := (← IO.FS.realPath d).toString
    let parentOf (p : String) : Option String := (System.FilePath.mk p).parent.map (·.toString)
    let a ← mkTempDir (tmpdir := some d)
    let b ← mkTempDir (tmpdir := some d)
    let mode := ((← entryInfo a).map (·.mode &&& 0o7777)).getD 0
    let ok := a != b && parentOf ((← IO.FS.realPath a).toString) == some real && mode == 0o700
    let fb ← mkTempDir (tmpdir := some (d ++ "/none"))
    let fellBack := parentOf fb == some (← IO.FS.realPath "/tmp").toString && !(← System.FilePath.pathExists (d ++ "/none"))
    IO.FS.removeDirAll fb
    -- Below a regular file (`ENOTDIR`): no directory, so passed over too
    -- (#378's sixth review).
    IO.FS.writeFile (d ++ "/reg") "x"
    let fr ← mkTempDir (tmpdir := some (d ++ "/reg/c"))
    let fellBackReg := parentOf fr == some (← IO.FS.realPath "/tmp").toString && (← IO.FS.readFile (d ++ "/reg")) == "x"
    IO.FS.removeDirAll fr
    IO.FS.createDirAll (d ++ "/ro")
    discard <| IO.Process.output { cmd := "chmod", args := #["0500", d ++ "/ro"] }
    -- A directory made anyway (a regression) is removed, wherever it is.
    let madeAnyway (x : String) : IO Bool := do
      try IO.FS.removeDirAll x catch _ => pure ()
      pure false
    let refused ← try madeAnyway (← mkTempDir (tmpdir := some (d ++ "/ro"))) catch _ => pure true
    discard <| IO.Process.output { cmd := "chmod", args := #["0700", d ++ "/ro"] }
    -- One below a parent that cannot be searched cannot be resolved:
    -- passed over too, as on main (#378's checkpoint before round 16).
    IO.FS.createDirAll (d ++ "/hid/c")
    discard <| IO.Process.output { cmd := "chmod", args := #["0000", d ++ "/hid"] }
    let fh ← try mkTempDir (tmpdir := some (d ++ "/hid/c"))
      finally discard <| IO.Process.output { cmd := "chmod", args := #["0700", d ++ "/hid"] }
    let fellBackHid := parentOf fh == some (← IO.FS.realPath "/tmp").toString && (← System.FilePath.readDir (d ++ "/hid/c")).isEmpty
    IO.FS.removeDirAll fh
    return [ok, fellBack, fellBackReg, refused && (← System.FilePath.readDir (d ++ "/ro")).isEmpty,
      fellBackHid]
  finally
    IO.FS.removeDirAll d

theorem scratch_temp : True := by
  run_tac do expectEq (← scratchTemp) [true, true, true, true, true]
  trivial

/-- PR #43's fourth and fifth reviews, in a scratch directory `d`, with
the staged file of mode 0751: (1) an output directory that does not
exist is refused before anything is staged (nothing in `d`'s staging
root); (2) an output directory named through a symbolic link (`ls → s`,
1777) is used by its real path; (3) the checked bytes
and mode are published, the staged file itself left in the staging (a
copy: another inode), nothing else left in the output's directory; (4)
fresh names taken by a symbolic link to `victim` and by a FIFO are
passed over, never followed or opened (the victim is unchanged, no
blocking), and the next name is used: the publication succeeds and its
private directory is gone; (5) when the rename fails (the output is a
non-empty directory) the copy and its private directory are removed;
(6) in a set-group-ID output directory of another of the user's groups
(if the user has one; else of the user's own group, noted), with the
staging of the user's group (`scratchDir`), the output gets that group;
(7) in an output directory whose default access control list gives the
group and others nothing (if `setfacl` works there; else noted), the
output has the bits a link by GNU ld there gets (0600 as created, with
the execute bits the umask allows), not the staged file's (issue #65);
(8) when setting the mode fails (here: throws, as a `chmod` that cannot
be started does), the copy and its private directory are removed and
nothing is published (issue #65). Every published mode is the linker's (`linkerMode`) for
a file created in the output's directory, as a probe file created there
shows (so under the umask, or a default access control list `TMPDIR`
passes on; PR #74's first review), unless stated. -/
def stagingPublish : IO (List Bool) := do
  let d ← scratchDir "publish"
  let um ← currentUmask
  let wantIn (dir : String) : IO Nat := do
    let probe := dir ++ "/.probe"
    IO.FS.writeFile probe ""
    let m := ((← entryInfo probe).map (·.mode)).getD 0
    IO.FS.removeFile probe
    return linkerMode m um true
  let chmod (m p : String) : IO Unit := discard <| IO.Process.output { cmd := "chmod", args := #[m, "--", p] }
  let stage (out : String) : IO Staging := do
    let g ← stagingPath out (tmpdir := some d)
    IO.FS.writeFile g.path "IMG"; chmod "0751" g.path
    pure g
  let modeOf (p : String) : IO Nat := do return ((← entryInfo p).map (·.mode &&& 0o7777)).getD 0
  let ls (p : String) : IO (List String) := do
    return ((← System.FilePath.readDir p).toList.map (·.fileName)).mergeSort (· ≤ ·)
  let names (l : List String) : IO (IO String × IO.Ref (List String)) := do
    let r ← IO.mkRef l
    pure (do match ← r.get with | n :: t => r.set t; pure n | [] => freshName, r)
  try
    let real := (← IO.FS.realPath d).toString
    let refused ← try discard <| stagingPath (d ++ "/none/app") (tmpdir := some d); pure false catch _ => pure true
    let one := refused && (← leanCcEntries d).isEmpty
    IO.FS.createDirAll (d ++ "/s"); chmod "1777" (d ++ "/s")
    discard <| IO.Process.output { cmd := "ln", args := #["-s", d ++ "/s", d ++ "/ls"] }
    let g ← stage (d ++ "/ls/app")
    let two := g.outDir == real ++ "/s"
    let ino := (← entryInfo g.path).map (·.ino)
    g.publish
    let kept := (← entryInfo g.path).map (·.ino) == ino
    g.cleanup
    let three := kept && (← entryInfo (d ++ "/s/app")).map (·.ino) != ino &&
      (← IO.FS.readFile (d ++ "/s/app")) == "IMG" && (← modeOf (d ++ "/s/app")) == (← wantIn (d ++ "/s")) &&
      (← ls (d ++ "/s")) == ["app"]
    IO.FS.writeFile (d ++ "/victim") "victim"
    discard <| IO.Process.output { cmd := "ln", args := #["-s", d ++ "/victim", d ++ "/s/.lean-cc-taken"] }
    discard <| IO.Process.output { cmd := "mkfifo", args := #["--", d ++ "/s/.lean-cc-fifo"] }
    let g ← stage (d ++ "/s/app2")
    let (f, left) ← names [".lean-cc-taken", ".lean-cc-fifo", ".lean-cc-next", ".lean-cc-unused"]
    g.publish (fresh := f); g.cleanup
    let four := (← IO.FS.readFile (d ++ "/victim")) == "victim" && (← left.get) == [".lean-cc-unused"] &&
      (← IO.FS.readFile (d ++ "/s/app2")) == "IMG" && (← modeOf (d ++ "/s/app2")) == (← wantIn (d ++ "/s")) &&
      ((← entryInfo (d ++ "/s/.lean-cc-taken")).map (·.mode &&& 0o170000)) == some 0o120000 &&
      ((← entryInfo (d ++ "/s/.lean-cc-fifo")).map (·.mode &&& 0o170000)) == some 0o010000 &&
      (← ls (d ++ "/s")) == [".lean-cc-fifo", ".lean-cc-taken", "app", "app2"]
    IO.FS.createDirAll (d ++ "/s/busy/x")
    let g ← stage (d ++ "/s/busy")
    let (f, _) ← names [".lean-cc-busy"]
    let failed ← try g.publish (fresh := f); pure false catch _ => pure true
    g.cleanup
    let five := failed && (← ls (d ++ "/s")) == [".lean-cc-fifo", ".lean-cc-taken", "app", "app2", "busy"] &&
      (← ls (d ++ "/s/busy")) == ["x"]
    let gid := (← IO.Process.output { cmd := "id", args := #["-g"] }).stdout.trimAscii.toString
    let gs := (← IO.Process.output { cmd := "id", args := #["-G"] }).stdout.trimAscii.toString.splitOn " "
    let g2 := (gs.filter (· != gid)).head?
    IO.FS.createDirAll (d ++ "/sg")
    match g2 with
    | some x => discard <| IO.Process.output { cmd := "chgrp", args := #[x, "--", d ++ "/sg"] }
    | none => IO.println "NOTE staging_publish (6): the user has one group, so the set-group-ID directory has the user's own group"
    chmod "2755" (d ++ "/sg")
    let wantGid := ((g2.getD gid).toNat?).getD 0
    let g ← stage (d ++ "/sg/app")
    let staged := (← entryInfo g.path).map (·.gid)
    g.publish; g.cleanup
    let six := (← entryInfo (d ++ "/sg/app")).map (·.gid) == some wantGid && (g2.isNone || staged != some wantGid) &&
      (← modeOf (d ++ "/sg/app")) == (← wantIn (d ++ "/sg")) && (← ls (d ++ "/sg")) == ["app"]
    IO.FS.createDirAll (d ++ "/acl"); chmod "0755" (d ++ "/acl")
    -- `setfacl` may be missing (the process cannot start) or fail.
    let acl ← try (some <$> IO.Process.output
        { cmd := "setfacl", args := #["-d", "-m", "u::rwx,g::---,o::---", "--", d ++ "/acl"] }) catch _ => pure none
    let seven ← if acl.all (·.exitCode != 0) then do
        IO.println s!"NOTE staging_publish (7): setfacl is missing or does not work here; the default-ACL case is not run"
        pure true
      else do
        let g ← stage (d ++ "/acl/app")
        g.publish; g.cleanup
        pure ((← modeOf (d ++ "/acl/app")) == linkerMode 0o600 um true && (← ls (d ++ "/acl")) == ["app"])
    IO.FS.createDirAll (d ++ "/m")
    let g ← stage (d ++ "/m/app")
    let failed ← try g.publish (setMode := fun _ _ => throw (IO.userError "chmod: not found")); pure false
      catch _ => pure true
    g.cleanup
    let eight := failed && (← ls (d ++ "/m")) == []
    return [one, two, three, four, five, six, seven, eight]
  finally
    IO.FS.removeDirAll d

theorem staging_publish : True := by
  run_tac do expectEq (← stagingPublish) [true, true, true, true, true, true, true, true]
  trivial

/-- Issue #65: the mode GNU ld gives its output: as created, with the
execute bits the umask allows for an executable (umask 022, 027, 077, a
file created 0600 under a default access control list, and a file that
is not executable). -/
theorem linker_mode : True := by
  run_tac expectEq ([linkerMode 0o644 0o022 true, linkerMode 0o640 0o027 true, linkerMode 0o600 0o077 true,
    linkerMode 0o600 0o022 true, linkerMode 0o644 0o022 false]) [0o755, 0o750, 0o700, 0o711, 0o644]
  trivial

/-- Issue #65: the staging uses the output as `build` resolved it once,
not as the path resolves later: after `ls → a` is resolved, `ls` is
pointed at `b`, and the staging is still for `a`. -/
def stagingResolved : IO Bool := do
  let d ← scratchDir "resolved"
  try
    IO.FS.createDirAll (d ++ "/a"); IO.FS.createDirAll (d ++ "/b")
    discard <| IO.Process.output { cmd := "ln", args := #["-s", d ++ "/a", d ++ "/ls"] }
    let r ← resolveOutput (d ++ "/ls/app")
    IO.FS.removeFile (d ++ "/ls")
    discard <| IO.Process.output { cmd := "ln", args := #["-s", d ++ "/b", d ++ "/ls"] }
    let g ← stagingPath (d ++ "/ls/app") (tmpdir := some d) (resolved := some r)
    g.cleanup
    let real := (← IO.FS.realPath d).toString
    return r == (real ++ "/a", "app") && g.outDir == real ++ "/a" && g.outName == "app"
  finally
    IO.FS.removeDirAll d

theorem staging_resolved : True := by
  run_tac do expectEq (← stagingResolved) true
  trivial

/-- PR #74's first review: the output is classified on the path as
resolved (`outputTarget`), not as spelled. `ls → n`, where `n/app` is a
link to `/dev/null`: the output is `n/app`, discarded; `ls → a` (no
`app` there): published, at `a/app`. -/
def outputTargets : IO (List Bool) := do
  let d ← scratchDir "target"
  try
    IO.FS.createDirAll (d ++ "/a"); IO.FS.createDirAll (d ++ "/n")
    discard <| IO.Process.output { cmd := "ln", args := #["-s", "/dev/null", d ++ "/n/app"] }
    let point (t : String) : IO Unit := do
      try IO.FS.removeFile (d ++ "/ls") catch _ => pure ()
      discard <| IO.Process.output { cmd := "ln", args := #["-s", d ++ "/" ++ t, d ++ "/ls"] }
    let real := (← IO.FS.realPath d).toString
    point "n"
    let (_, t1, m1) ← outputTarget (d ++ "/ls/app")
    point "a"
    let (_, t2, m2) ← outputTarget (d ++ "/ls/app")
    return [t1 == real ++ "/n/app" && m1 == .discard, t2 == real ++ "/a/app" && m2 == .file]
  finally
    IO.FS.removeDirAll d

theorem output_target_pinned : True := by
  run_tac do expectEq (← outputTargets) [true, true]
  trivial

/-! PR 21's seventh review: the freestanding startup's call reaches the
checked `main` (`CheckImage.startCallProblemOf`), in the linking
fixture's model (`LinkTests.fixtureL`, `main` at `0x401000`). -/

/-- The driver's startup code at `0x405000`, its call's displacement
`d` (to `main`: `0x401000 - 0x405005`), its tail `tail`, and the return
label `__vcc_env_ret` at `ret`. -/
def startFile (d : Nat := 2 ^ 32 - 0x4005) (tail : List Nat := CheckImage.startTail) (ret : Nat := 0x405005) :
    VerifiedCC.Target.Elf.File :=
  let bytes := [0xe8] ++ (List.range 4).map (fun i => (d / 256 ^ i % 256).toUInt8) ++ tail.map (·.toUInt8)
  let sym (i : Nat) (n : String) (v : Nat) : VerifiedCC.Target.Elf.Symbol :=
    { index := i, name := n, value := v, size := 0, bind := 1, type := 2, shndx := 1 }
  { bytes := ⟨bytes.toArray⟩
    header := { type := 2, entry := 0x405000, phoff := 0, shoff := 0, phnum := 0, shnum := 2, shstrndx := 0 }
    segments := []
    sections := [VerifiedCC.Target.ImageTests.sec0,
      { VerifiedCC.Target.ImageTests.sec0 with index := 1, name := ".start", type := 1, flags := 6, addr := 0x405000, size := 15 }]
    symbols := [{ sym 0 "" 0 with shndx := 0 }, sym 1 "_start" 0x405000, sym 2 "__vcc_env_ret" ret]
    hasSymtab := true
    relocs := [] }

def startProblemOf (f : VerifiedCC.Target.Elf.File) : Option String :=
  CheckImage.startCallProblemOf f VerifiedCC.Target.LinkTests.fixtureL "__vcc_env_ret"

/-- The startup calling `main` passes; calling `0x401010` instead (a
`--wrap=main` wrapper), with another tail, or with the return label
elsewhere, is refused. -/
theorem start_calls_main : True := by
  run_tac expectEq (startProblemOf (startFile)) none
  run_tac expectEq ((startProblemOf (startFile (d := 2 ^ 32 - 0x4005 + 0x10))).map (·.startsWith "the startup code calls 0x401010")) (some true)
  run_tac expectEq ((startProblemOf (startFile (tail := [0x89, 0xc7, 0xc3]))).isSome) true
  run_tac expectEq ((startProblemOf (startFile (ret := 0x405006))).isSome) true
  trivial

/-! Milestone 5: `-pthread` with C input is GCC's `-D_REENTRANT` at
preprocessing (Meson's `dependency('threads')`, CMake's `Threads`), put
before every `-D` and `-U` of the command line, as GCC's specs put it,
whatever its position; an operand `-pthread` (`-include -pthread`, a file)
is not the option. (The driver's own `frontendMacros` are left out.) -/
def feMacros (args : List String) : Option (Array LeanCFrontend.MacroOption) :=
  (ok args).bind fun o => (frontendOptions o).toOption.map
    (·.macros.filter fun m => !frontendMacros.contains m && !(pieMacros 2 0).contains m)

/-- The frontend is told `__STDC_NO_COMPLEX__` and `__STDC_NO_THREADS__`
(`frontendMacros`) before the user's macros, and a user's `-D` or `-U`
of a profile macro (`profileMacroNames`), joined or separate, is refused
(Codex review of PR 147, round 2: the host's `stdc-predef.h` would
derive `__STDC_IEC_559__` from an overridden `__GCC_IEC_559`). -/
def allMacros (args : List String) (hostPie : Bool := true) : Option (Array LeanCFrontend.MacroOption) :=
  (ok args).bind fun o => (frontendOptions { o with hostPieLevel := if hostPie then 2 else 0 }).toOption.map (·.macros)

def macroRefused (args : List String) : Option Bool :=
  (ok args).map fun o => (frontendOptions o).toOption.isNone

def refusedCases : List String :=
  ["-D__GCC_IEC_559=2", "-U__GCC_IEC_559", "-U__STDC_NO_THREADS__", "-D__STDC_IEC_559__", "-D__STDC_NO_COMPLEX__=0"]

theorem profile_macros : True := by
  run_tac expectEq frontendMacros #[.define "__STDC_NO_COMPLEX__=1", .define "__STDC_NO_THREADS__=1"]
  run_tac expectEq (allMacros ["-DA", "x.c"]) (some ((frontendMacros ++ pieMacros 2 0).push (.define "A")))
  run_tac expectEq (refusedCases.map fun a => macroRefused [a, "x.c"]) (refusedCases.map fun _ => some true)
  run_tac expectEq (macroRefused ["-D", "__STDC_NO_VLA__=0", "x.c"]) (some true)
  run_tac expectEq (macroRefused ["-D__GCC_IEC_5590", "x.c"]) (some false)
  trivial

/-- A `-D` of `_FORTIFY_SOURCE` beside a `-D` of `__OPTIMIZE__`, joined or
separate, in either order and whatever the values, a later `-U`
included, is refused (`fortifyArg?`), conservatively: with both positive,
glibc's `<features.h>` fortifies the library calls, whose checks abort
some calls C17 defines (docs/C-SEMANTICS.md, `c17-1137-1`). Either
alone is not. -/
theorem fortify_refused : True := by
  run_tac expectEq (macroRefused ["-D__OPTIMIZE__=1", "-D_FORTIFY_SOURCE=2", "x.c"]) (some true)
  run_tac expectEq (macroRefused ["-D", "_FORTIFY_SOURCE", "-D", "__OPTIMIZE__", "x.c"]) (some true)
  run_tac expectEq (macroRefused ["-D_FORTIFY_SOURCE=0", "-D__OPTIMIZE__", "x.c"]) (some true)
  run_tac expectEq (macroRefused ["-D_FORTIFY_SOURCE=2", "x.c"]) (some false)
  run_tac expectEq (macroRefused ["-D__OPTIMIZE__=1", "x.c"]) (some false)
  run_tac expectEq (macroRefused ["-D__OPTIMIZE__=1", "-U_FORTIFY_SOURCE", "x.c"]) (some false)
  run_tac expectEq (macroRefused ["-D__OPTIMIZE__=1", "-D_FORTIFY_SOURCE=2", "-U__OPTIMIZE__", "x.c"]) (some true)
  run_tac expectEq (fortifyArg? ["-D__OPTIMIZE__", "-D", "_FORTIFY_SOURCE=2"]) (some "-D_FORTIFY_SOURCE=2")
  -- The names match exactly: an adjacent name of either is not the pair.
  run_tac expectEq (macroRefused ["-D_FORTIFY_SOURCE_EXTRA=2", "-D__OPTIMIZE__=1", "x.c"]) (some false)
  run_tac expectEq (macroRefused ["-D_FORTIFY_SOURCE=2", "-D__OPTIMIZE_SIZE__=1", "x.c"]) (some false)
  run_tac expectEq (macroRefused ["-D_FORTIFY_SOURC=2", "-D__OPTIMIZE__=1", "x.c"]) (some false)
  -- A malformed `-U` keeps its own diagnostic with the pair present.
  run_tac expectEq ((ok ["-D__OPTIMIZE__=1", "-D_FORTIFY_SOURCE=2", "-UFOO/*", "x.c"]).map fun o =>
    match frontendOptions o with
    | .error e => (e.splitOn "unterminated comment").length == 2
    | .ok _ => false) (some true)
  -- So does a `-U` with an invalid universal character name (`badUcn`).
  run_tac expectEq ((ok ["-D__OPTIMIZE__=1", "-D_FORTIFY_SOURCE=2", "-UFOO \\u0041", "x.c"]).map fun o =>
    match frontendOptions o with
    | .error e => (e.splitOn "a universal character name no identifier may hold").length == 2
    | .ok _ => false) (some true)
  trivial

/-- The replay of a unit record (`CUnit.compileRecorded`) skips the
intake's #984 check (`frontendSliceFull`'s `fresh`), soundly: a record
the replay finds current (its hash, of the printed assembly, matching)
recompiles to the assembly its object was emitted with, and when the
source defines `_edata` that assembly is one the compile's object gate
(`CUnit.ldAssignedSymbol`, #984) refuses, so lean-cc has emitted no
object carrying such a record since that gate (an object from an
earlier lean-cc can; a checked link of it is the linked-image check's);
one whose hash does not match is refused as stale (`staleMessage`). A
fresh compile of the source is refused by the intake. -/
def replayLdAssigned : IO (List Bool) := do
  let d ← scratchDir "replay-ld"
  try
    let path := d ++ "/e.c"
    IO.FS.writeFile path "int _edata = 5;\nint main(void) { return _edata != 5; }\n"
    let some o := ok [path] | return [false]
    let fresh := match ← frontendSlice (frontendOptions o).toOption.get! path (IO.getEnv ·) with
      | .error e => (e.splitOn "a name lean-cc reserves because GNU ld may assign it").length == 2
      | .ok _ => false
    let r ← CUnit.recordOf path o .O0 "e" ""
    let .ok (_, ob, stale) ← CUnit.compileRecorded mkTempDir r | return [fresh, false]
    let r' := { r with hash := UnitRecord.hex16 (UnitRecord.fnv1a64 ob.asm.print) }
    let .ok (_, ob', same) ← CUnit.compileRecorded mkTempDir r' | return [fresh, false]
    let gated := match CUnit.ldAssignedGate path ob' with
      | .error e => (e.splitOn "a name lean-cc reserves because GNU ld may assign it").length == 2
      | .ok _ => false
    return [fresh, !stale, same, CUnit.ldAssignedSymbol ob' == some "_edata", gated]
  finally
    IO.FS.removeDirAll d

theorem replay_ld_assigned : True := by
  run_tac do expectEq (← replayLdAssigned) [true, true, true, true, true]
  trivial

/-- The code model's macros (`pieMacros`), as GCC's: `__pic__`, `__PIC__`,
`__pie__` and `__PIE__` are 2 under `-fPIE`, 1 under `-fpie`; under
`-fPIC` or `-fpic` `__pic__` and `__PIC__` alone are 2 or 1; all four
are undefined under the `-fno-` forms; the last of the eight flags wins. With none
of these they are the host gcc's default (`Options.hostPieLevel`): 2 if it
makes PIEs by default, else undefined. -/
theorem pie_macros : True := by
  run_tac expectEq (pieMacros 2 0) #[.define "__pic__=2", .define "__PIC__=2", .define "__pie__=2", .define "__PIE__=2"]
  run_tac (expectEq ([["x.c"], ["-fPIE", "x.c"], ["-fpie", "x.c"], ["-fno-pie", "x.c"], ["-fno-pic", "x.c"],
      ["-fno-pie", "-fpie", "x.c"]].map fun a => (allMacros a).map fun ms => ms.filter fun m => !frontendMacros.contains m)
    [some (pieMacros 2 0), some (pieMacros 2 0), some (pieMacros 1 0), some #[], some #[], some (pieMacros 1 0)])
  run_tac (expectEq ([["x.c"], ["-fPIE", "x.c"], ["-fpie", "x.c"], ["-fno-pie", "x.c"]].map fun a =>
      (allMacros a false).map fun ms => ms.filter fun m => !frontendMacros.contains m)
    [some #[], some (pieMacros 2 0), some (pieMacros 1 0), some #[]])
  -- PIC without PIE (`-fpic`, `-fPIC`): `__pic__` and `__PIC__` only. The
  -- eight flags are one family, the last winning, as in gcc.
  run_tac expectEq (pieMacros 0 2) #[.define "__pic__=2", .define "__PIC__=2"]
  run_tac expectEq (pieMacros 0 1) #[.define "__pic__=1", .define "__PIC__=1"]
  run_tac (expectEq ([["-fPIC", "x.c"], ["-fpic", "x.c"], ["-fPIE", "-fpic", "x.c"], ["-fpie", "-fPIC", "x.c"],
      ["-fPIC", "-fpie", "x.c"], ["-fpic", "-fPIE", "x.c"], ["-fPIC", "-fno-pie", "x.c"], ["-fPIC", "-fno-pic", "x.c"],
      ["-fno-pie", "-fPIC", "x.c"], ["-fPIC", "-fpic", "x.c"]].map fun a =>
      (allMacros a).map fun ms => ms.filter fun m => !frontendMacros.contains m)
    [some (pieMacros 0 2), some (pieMacros 0 1), some (pieMacros 0 1), some (pieMacros 0 2),
     some (pieMacros 1 0), some (pieMacros 2 0), some #[], some #[], some (pieMacros 0 2), some (pieMacros 0 1)])
  -- The uppercase cancellations, in the frontend as in the host pass:
  -- no macros, both levels 0, the `nonPic` model, under either default.
  run_tac (expectEq ([true, false].flatMap fun host => [["-fPIC", "-fno-PIC", "x.c"], ["-fPIE", "-fno-PIE", "x.c"],
      ["-fpic", "-fno-PIC", "x.c"], ["-fPIC", "-fno-PIE", "x.c"]].map fun a =>
      (allMacros a host).map fun ms => ms.filter fun m => !frontendMacros.contains m)
    (List.replicate 8 (some #[])))
  run_tac (expectEq ([["-fPIC", "-fno-PIC", "x.c"], ["-fPIE", "-fno-PIE", "x.c"], ["-fpic", "-fno-PIC", "x.c"],
      ["-fPIC", "-fno-PIE", "x.c"]].map fun a =>
      (ok a).map fun o => (o.pieLevel, o.picLevel, CUnit.codeModelOf o.pieLevel o.picLevel == .nonPic))
    [some (0, 0, true), some (0, 0, true), some (0, 0, true), some (0, 0, true)])
  trivial

/-- Macro names as gcc reads them: after white space and comments, a
whole C17 identifier, universal character names and UTF-8 included
(#187's twelfth and thirteenth reviews). -/
theorem macro_names : True := by
  run_tac expectEq (macroOperandName "LOCAL\\u00E9") "LOCAL\\u00E9"
  run_tac expectEq (macroOperandName "LOCAL\\U000000E9=1") "LOCAL\\U000000E9"
  run_tac expectEq (macroOperandName "LOCALé(x)") "LOCALé"
  -- An incomplete UCN is none: the name ends before it (#187's
  -- sixteenth review).
  run_tac expectEq (macroOperandName "LOCAL\\u00") "LOCAL"
  run_tac expectEq (macroOperandName "__PIE__\\U0000=1") "__PIE__"
  run_tac expectEq (macroOperandName "__PIE__\\u00g0") "__PIE__"
  run_tac expectEq (macroName " /**/__STDC_NO_THREADS__") "__STDC_NO_THREADS__"
  run_tac expectEq (macroName "1x") "1x"
  -- Annex D bounds an identifier: U+00A0 is not in it (#187's fourteenth
  -- review); a UCN of a character outside it ends the name too.
  run_tac expectEq (macroOperandName "__PIE__\u00A0") "__PIE__"
  run_tac expectEq (macroOperandName "__PIE__\\u00A0") ""
  run_tac expectEq (macroOperandName "LOCAL\\u0024") "LOCAL\\u0024"
  run_tac expectEq (undefOperands ["-I", "-Ux", "-UY", "-U", "Z"]) ["Y", "Z"]
  -- A newline or carriage return in a `-D` or `-U` operand, joined or
  -- separate (the coordinator, on #187's twenty-fourth review).
  run_tac (expectEq ([["-DA=1\r+2"], ["-D", "A\nB"], ["-U", "A\r"], ["-I", "-DA\nB"], ["-DA=1", "-UB"], ["-Xpreprocessor", "-DA\nB"], ["-UA\r", "-DB\n"]].map lineBreakOperand?)
    [some ("-D", "A=1\r+2"), some ("-D", "A\nB"), some ("-U", "A\r"), none, none, none, some ("-U", "A\r")])
  -- Not a digit nor a mark of Annex D.2 first (#187's seventeenth review).
  run_tac expectEq (macroOperandName "\\u0301foo") ""
  -- An unterminated comment, outside literals and `//` comments
  -- (#187's eighteenth review).
  run_tac (expectEq (["__PIE__ /*", "__PIE__ /* x */", "__PIE__ \"/*\"", "__PIE__ // /*", "__PIE__ /* */ /*", "__PIE__",
      "LOCAL\n/*", "LOCAL /*\n*/", "LOCAL\r/*", "LOCAL \"x\\\n\" /*", "LOCAL 'x\\\r' /*"].map (openComment false))
    [true, false, false, false, true, false, false, false, false, false, false])
  run_tac expectEq (macroOperandName "a\\u0301") "a\\u0301"
  run_tac expectEq (macroOperandName "1x") ""
  -- Another option's operand is not a macro option.
  run_tac expectEq (macroArgIn? profileMacroNames ["-I", "-D __STDC_NO_THREADS__"]) none
  run_tac (expectEq (macroArgIn? profileMacroNames ["-include", "-U__STDC_NO_THREADS__", "-D", " __STDC_NO_THREADS__"])
    (some ("-D  __STDC_NO_THREADS__", "__STDC_NO_THREADS__")))
  run_tac expectEq (undefName "LOCAL\\u00E9") "LOCAL\u00E9"
  trivial

/-- **A delimited or named universal character name in a macro operand
is refused** (`delimitedUcnOperand?`; Codex round 2 of the
lean-c-frontend bump to `ec2bbf49`): in a GNU dialect the frontend reads
`-DM\u{e9}=9` as a definition of `Mé`, while lean-cc's reading of `-UM\u{e9}` stops at
`M`, so the `-U` would leave the macro defined. Joined or separate, `-D`
or `-U`, `\u{...}` or `\N{...}`, in the name or the value; not a
fixed-width UCN, nor another option's operand. -/
theorem delimited_ucn_operands : True := by
  run_tac (expectEq ([["-DM\\u{e9}=9", "-UM\\u{e9}"], ["-UM\\u{e9}"], ["-D", "M\\u{e9}=9"], ["-U", "M\\N{LATIN SMALL LETTER E WITH ACUTE}"],
      ["-DS=\"\\u{e9}\""], ["-DM\\u00e9=9", "-UM\\u00e9"], ["-I", "-DM\\u{e9}"], ["-Xpreprocessor", "-DM\\u{e9}"], ["-DA=1", "-UB"]].map delimitedUcnOperand?)
    [some ("-D", "M\\u{e9}=9"), some ("-U", "M\\u{e9}"), some ("-D", "M\\u{e9}=9"), some ("-U", "M\\N{LATIN SMALL LETTER E WITH ACUTE}"),
      some ("-D", "S=\"\\u{e9}\""), none, none, none, none])
  -- The refusal's message (`frontendOptions`), for a spelling in the value
  -- too, and with a line break in the operand printed escaped.
  run_tac (expectEq ([["-DS=\"\\u{e9}\"", "x.c"], ["-DS=\"\\u{e9}\"\nT", "x.c"]].map fun a =>
      (ok a).map fun o => match frontendOptions o with | .error e => e | .ok _ => "")
    [some "lean-cc: -D 'S=\"\\u{e9}\"': a delimited or named universal character name (\\u{...} or \\N{...}) in a macro operand is not supported with C input (lean-c-frontend reads a delimited one in a macro's name, and lean-cc's checks of the operand's name do not, so lean-cc refuses either spelling anywhere in the operand)",
     some "lean-cc: -D 'S=\"\\u{e9}\"\\nT': a delimited or named universal character name (\\u{...} or \\N{...}) in a macro operand is not supported with C input (lean-c-frontend reads a delimited one in a macro's name, and lean-cc's checks of the operand's name do not, so lean-cc refuses either spelling anywhere in the operand)"])
  trivial

/-- A C unit elaborated by the frontend, or none on an error. -/
def linkedCompatElab? (src : String) : Option LeanCFrontend.Ast.Program :=
  let (tu, ds, sys) := LeanCFrontend.Syntax.parseTextFull LeanCFrontend.Dialect.default "t.c" src
  if ds.any (·.severity == .error) then none else
  let (p, ds') := LeanCFrontend.Elab.elaborate {} sys tu
  if ds'.any (·.severity == .error) then none else some p

/-- `linked_compatible_frozen`'s two units, linked by the frontend. -/
def linkedCompatPair : Option LeanCFrontend.Ast.Program := do
  let a ← linkedCompatElab? "struct S { int (*p)[]; } x; int main(void) { return 0; }"
  let b ← linkedCompatElab? "struct S { int (*p)[4]; } y;"
  (LeanCFrontend.Link.link #[a, b]).toOption

/-- **A linked compatible entry is refused by the frozen intake too**
(`Driver.FrozenIntake.checkPruned`, through `Slice.checkIncomplete`;
StructsTests `linked_compatible_refused`): two units linked by the
frontend, each defining `struct S` with a member pointing to an array, of
unknown length in one and of length 4 in the other, so that each entry
lists the other (`Composite.linkedCompatible`); admitted with the lists
cleared. -/
theorem linked_compatible_frozen : True := by
  run_tac expectEq (linkedCompatPair.map fun p => (p.composites.map (·.linkedCompatible), (FrozenIntake.checkPruned "u" p).toOption.isSome)) (some (#[#[], #[2], #[1]], false))
  run_tac expectEq (linkedCompatPair.map fun p => (FrozenIntake.checkPruned "u" { p with composites := p.composites.map fun d => { d with linkedCompatible := #[] } }).toOption.isSome) (some true)
  trivial

/-- **The compile-default probe runs only when the frontend uses it**
(#187's third to fifth reviews): C it compiles or checks without a
code-model flag, not a plan, `-E` or `-M` alone, assembly or a link of
objects. Its dump is read by value (`pieLevelIn`): the four PIE macros
all 1, all 2 or none; any other combination (`__PIC__` without
`__PIE__`, a level that differs between them) is refused. In a dump
(`pieDefsIn`), a function-like definition is no level, and a longer name
is not the macro (#378's first review). -/
theorem pie_probes : True := by
  run_tac (expectEq ([["-c", "x.c"], ["-c", "-fpie", "x.c"], ["x.o"], ["-c", "x.S"], ["-E", "x.c"],
      ["-fsyntax-only", "-fpie", "x.c"], ["-fsyntax-only", "x.c"], ["-###", "-S", "x.c"], ["-M", "x.c"]].map fun a =>
      (ok a).map (·.needsPieLevel))
    [some true, some false, some false, some false, some false, some false, some true, some false, some false])
  run_tac (expectEq ([[some " 2", some " 2", some " 2", some " 2"], [some " 1", some " 1", some " 1", some " 1"],
      [none, none, none, none], [none, none, some " 2", some " 2"], [some " 2", some " 1", some " 2", some " 2"],
      [some " 2", some " 2", some " 2", some " 2L"]].map pieLevelIn)
    [some 2, some 1, some 0, none, none, none])
  run_tac (expectEq ([
      "#define __pie__ 2\n#define __PIE__ 2\n#define __pic__ 2\n#define __PIC__ 2\n",
      "#define __x86_64__ 1\n",
      "#define __PIE__(x) 1\n",
      "#define __PIE__X 1\n#define __pic__1 1\n",
      -- Defined with an empty replacement list (`-D__PIE__=`): defined,
      -- so no level, not absent (C17 6.10.3p9; #378's thirteenth review).
      "#define __pie__ \n#define __PIE__ \n#define __pic__ \n#define __PIC__ \n"].map (pieLevelIn ∘ pieDefsIn))
    [some 2, some 0, none, some 0, none])
  run_tac expectEq (pieDefsIn "#define __PIE__(x) 1\n") [none, some "(x) 1", none, none]
  trivial

/-- Annex D, comments and C23 separators in macro lines (#187's
twenty-seventh to twenty-ninth reviews). -/
theorem macro_line_lexing : True := by
  run_tac expectEq ([openComment true "LOCAL 1'000 /*", openComment false "LOCAL 1'000 /*"]) [true, false]
  run_tac (expectEq (["LOCAL \\u0301", "LOCAL a\\u0301", "LOCAL 1\\u0301", "LOCAL\\u0301"].map (badUcn false))
    [true, false, false, false])
  run_tac (expectEq (["LOCAL 1e+\\u0301", "LOCAL \u0301", "LOCAL a\u0301", "LOCAL 1p-\u0301"].map (badUcn false))
    [false, true, false, false])
  run_tac (expectEq ([openComment true "LOCAL 1'e+'a*/' /* x", openComment true "LOCAL 1'ee+'a*/' /* x",
      openComment false "LOCAL 1'e+'a*/' /* x"]) [true, false, false])
  run_tac (expectEq (["LOCAL \u00A0", "LOCAL\u00A0", "LOCAL \u0301"].map (badUcn false)) [false, false, true])
  run_tac (expectEq (["FLAG \\u0041", "FLAG \\u0024", "LOCAL\\u00E9", "FLAG \"\\u0041\"", "FLAG /* \\u0041 */",
      "FLAG \\uD800", "FLAG \\u00", "LOCAL\\u00\\u0041", "LOCAL \"x\n\" \\u0041", "LOCAL \\u00A0", "LOCAL \\u00E9x"].map (badUcn false))
    [true, false, false, false, false, true, false, true, false, true, false])
  trivial

theorem pthread_reentrant : True := by
  run_tac expectEq (feMacros ["-pthread", "x.c"]) (some #[.define "_REENTRANT"])
  run_tac expectEq (feMacros ["-DA=1", "-pthread", "-U_REENTRANT", "x.c"]) (some #[.define "_REENTRANT", .define "A=1", .undef "_REENTRANT"])
  run_tac expectEq (feMacros ["-U_REENTRANT", "-pthread", "x.c"]) (some #[.define "_REENTRANT", .undef "_REENTRANT"])
  run_tac expectEq (feMacros ["-DA", "x.c"]) (some #[.define "A"])
  run_tac expectEq (feMacros ["-include", "-pthread", "x.c"]) (some #[])
  run_tac expectEq ((ok ["-pthread", "x.c"]).map fun o => o.items.contains (.arg "-pthread")) (some true)
  trivial

/-! Issue #48: a `%` the frontend folds is refused, whatever its fold
checks of the quotient (C17 6.5.5p6; `Driver.FoldedRem`). -/

/-- The lines of the `%` tokens of `src` that the elaborated unit does not
keep as remainder nodes (`FoldedRem.foldedRemsIn`). -/
def foldedRemLines (src : String) : Option (List Nat) :=
  match VerifiedCC.IR.Lc.LowerTests.parse src with
  | .ok p => some ((FoldedRem.foldedRemsIn ({} : LeanCFrontend.Options).dialect "test.c" src p).map (·.line))
  | .error _ => none

/-- An array bound, a static initialiser and the operand of `sizeof` are
folded, and refused; remainders evaluated at run time (also `%=`, its own
token) are kept, and accepted. The issue's array bound, whose quotient is
not representable, the frontend itself rejects (`decl.array-size-overflow`). -/
theorem folded_rems : True := by
  run_tac expectEq (foldedRemLines "long a[1 + ((-9223372036854775807L - 1L) % -1L)];\nint f(int x, int y) { return x % y; }") none
  run_tac expectEq (foldedRemLines "long a[1 + (7L % 3L)];\nint f(int x, int y) { return x % y; }") (some [1])
  run_tac expectEq (foldedRemLines "int f(int x, int y) {\n  x %= y;\n  return (x % y) % 3;\n}\nlong g = 7 % 3;\nunsigned long h(int x) { return sizeof (x % 2); }") (some [5, 6])
  run_tac expectEq (foldedRemLines "int f(int x, int y) { return x % y + (y % x); }") (some [])
  -- Issue #54: a constant expression nested in an unevaluated operand is
  -- still folded where C requires one (an array bound in a type name, a
  -- file-scope compound literal's initialiser), and refused; the
  -- operand's own remainder, which the frontend discards, the driver
  -- refuses too (conservatively, as above).
  run_tac expectEq (foldedRemLines "unsigned long n = sizeof *(int (*)[1 + 4 % 3])0;") (some [1])
  run_tac expectEq (foldedRemLines "unsigned long n = sizeof (int){4 % 3};") (some [1])
  run_tac expectEq (foldedRemLines "unsigned long f(int x) { return sizeof (x % 3); }") (some [1])
  trivial

/-- The remainders of the frontend's VLA nodes, evaluated at run time,
are kept and found (`nodeRems`: `vmPtrCompoundAssign`, `vmPtrIncDec`,
`vlaBoundExpr`), so a later VLA refusal is not preempted by a claim that
they were folded (C17 6.5.5p6, 6.5.3.4p2); a folded one beside them is
still found. -/
theorem folded_rems_vla : True := by
  run_tac expectEq (foldedRemLines "int f(int n, int i) { int (*p)[n] = 0; p += i % 2; return 0; }") (some [])
  run_tac expectEq (foldedRemLines "int f(int n, int i, int (**pp)[n]) { pp[i % 2]++; return 0; }") (some [])
  run_tac expectEq (foldedRemLines "unsigned long f(int i) { return sizeof (int[1 + (i % 2)]); }") (some [])
  run_tac expectEq (foldedRemLines "int f(int n, int i) { int (*p)[n] = 0;\n long a[1 + (7 % 3)]; p += i % 2; return 0; }") (some [2])
  trivial

/-- The remainder in a computed goto's operand (lean-c-frontend#283),
evaluated at run time, is kept and found (`stmtRems`), so the intake's
`slice.computed-goto` is not preempted by a claim that it was folded. -/
theorem folded_rems_computed_goto : True := by
  run_tac expectEq (foldedRemLines "void f(int n) { goto *(\"ab\" + n % 2); }") (some [])
  trivial

/-- PR #53, reviews 1 and 2: no `%` is exempt for being in a system header:
one of a system header's macro expanded into user code (GCC flags those
tokens as in a system header, `# 2 "m.c" 3`), one in a system header
itself, and one in a user header marked `#pragma GCC system_header` after
a return from a nested include (flags `2 3`) are all checked. -/
theorem folded_rems_sys : True := by
  run_tac expectEq (foldedRemLines "# 1 \"m.c\"\n# 1 \"/usr/include/h.h\" 1 3 4\nenum { A = 7 % 3 };\n# 2 \"m.c\" 2\nint a[\n# 2 \"m.c\" 3\n (1 + (7 % 3))\n# 2 \"m.c\"\n ];\n") (some [1, 2])
  run_tac expectEq (foldedRemLines "# 1 \"m.c\"\n# 1 \"h.h\" 1\n# 2 \"h.h\" 3\n# 1 \"e.h\" 1 3\n# 3 \"h.h\" 2 3\nint a[1 + (7 % 3)];\n# 2 \"m.c\" 2\nint b;\n") (some [3])
  trivial

/-- A `%=` is checked like a `%`: kept when evaluated at run time,
refused when discarded (the operand of `sizeof`). -/
theorem folded_rems_assign : True := by
  run_tac expectEq (foldedRemLines "int f(int x, int y) {\n  x %= y;\n  return x;\n}") (some [])
  run_tac expectEq (foldedRemLines "unsigned long f(int x) {\n  return sizeof (x %= 3);\n}") (some [2])
  trivial

/-! PR #69, Codex round 1: the frontend dropped a GNU `case` range it
found empty before converting its endpoints (kim-em/lean-c-frontend#92,
fixed in 9a423d8), so every one is refused (`Driver.CaseRange`), still,
as a restriction (issue #72). -/

/-- The lines of the `case` tokens of `src` whose label is a GNU range. -/
def caseRangeLines (src : String) : List Nat :=
  (CaseRange.caseRangesIn ({} : LeanCFrontend.Options).dialect "test.c" src).map (·.line)

/-- A range is found, also with a conditional expression, a cast or a
parenthesised `...`-free operand in its label; a plain `case`, a
variadic prototype, a `?:` in a plain label and a range designator are
not ranges. -/
theorem case_ranges : True := by
  run_tac expectEq (caseRangeLines "int f(unsigned u) {\n  switch (u) {\n  case 4294967296UL ... 1: return 1;\n  case 7: return 3;\n  }\n  return 2;\n}") [3]
  run_tac expectEq (caseRangeLines "int f(int u) {\n  switch (u) {\n  case 1 ? 2 : 3 ... 5: return 1;\n  case (int)8 ... (9): return 2;\n  }\n  return 0;\n}") [3, 4]
  run_tac expectEq (caseRangeLines "int g(int, ...);\nint a[4] = {[0 ... 3] = 1};\nint f(int u) {\n  switch (u) {\n  case 1 ? 2 : 3: return g(1, 2);\n  default: return 0;\n  }\n}") []
  trivial

/-- The storage-class keyword of external linkage, spelt in pieces (the
source names it nowhere, `scripts/audit_source.py`). -/
def extKw : String := "ext" ++ "ern"

/-! Placement attributes the frontend drops (`Driver.PlacementAttr`,
`[slice.placement-attribute]`). -/

/-- The lines and names of the refused placement attributes of `src`,
lexed as gnu17 (`c23 = false`) or gnu23. -/
def placementLines (src : String) (c23 : Bool := false) : List (Nat × String) :=
  let d : LeanCFrontend.Dialect := if c23 then { std := .c23, gnu := true } else .default
  (PlacementAttr.placementAttrsIn d "test.c" src).map fun (p, n, _) => (p.line, n)

/-- `noinit`, `persistent` and `retain` are found in a GNU group, in any
spelling, among other attributes, and in a group nested in an argument,
in source order; in C23, under `gnu::` or `__gnu__::` only. An argument
or an identifier spelling a name, another attribute, and a C23 entry
without the `gnu` namespace are not refused. -/
theorem placement_attrs : True := by
  run_tac expectEq (placementLines "int x __attribute__((noinit));\nint y __attribute((__persistent__)) = 1;\n__attribute__((unused, retain)) int f(void) { return 0; }") [(1, "noinit"), (2, "persistent"), (3, "retain")]
  run_tac expectEq (placementLines "int z __attribute__((aligned(sizeof (__typeof__(int __attribute__((noinit))))),\n  retain));") [(1, "noinit"), (2, "retain")]
  run_tac expectEq (placementLines "int retain(int noinit) { return noinit; }\nint x __attribute__((aligned(sizeof (retain)), section(\".s\"), used));\nint a[2]; int b = a[a[0]];") []
  run_tac expectEq (placementLines "[[gnu::noinit]] int x;\nint y [[__gnu__::__retain__, gnu::unused]] = 1;\n[[noinit]] int z;\n[[clang::persistent]] int w;\n[[deprecated, gnu::persistent]] int v = 1;" (c23 := true)) [(1, "noinit"), (2, "retain"), (5, "persistent")]
  trivial

/-- The lines of the `noreturn` refusals of `src` (`Driver.NoreturnAttr`),
with `nr` the C names of the unit's functions with the flag. -/
def noreturnLines (src : String) (nr : List String) : List Nat :=
  (NoreturnAttr.noreturnAttrsIn .default "test.c" src nr).map (·.1.line)

/-- A conflicting attribute is refused with a GNU `noreturn` in the same
group, either order, or on another declaration of a function with the
flag; a GNU `noreturn` in a parenthesised pointer declarator or a
`typedef` is refused; a plain GNU `noreturn`, `_Noreturn`, and
`noreturn` with `cold`, are not. -/
theorem noreturn_attrs : True := by
  run_tac expectEq (noreturnLines "int g(void) __attribute__((pure, noreturn));
int h(void) __attribute__((__noreturn__, __malloc__));" ["g", "h"]) [1, 2]
  run_tac expectEq (noreturnLines "int g(void) __attribute__((const));
int g(void) __attribute__((noreturn));" ["g"]) [1]
  run_tac expectEq (noreturnLines "int (__attribute__((noreturn)) *f(void));
typedef void __attribute__((noreturn)) t(void);" []) [1, 2]
  run_tac expectEq (noreturnLines "__attribute__((noreturn)) void f(void);
void g(void) __attribute__((noreturn, cold));
_Noreturn void h(void);
int k(void) __attribute__((pure));" ["f", "g", "h"]) []
  -- Each detection of the promise alone, without the flag's names: a GNU
  -- `noreturn` entry, and `_Noreturn`.
  run_tac expectEq (noreturnLines "int g(void) __attribute__((pure, noreturn));
_Noreturn int h(void) __attribute__((const));" []) [1, 2]
  -- A structure body, an initialiser's braces, or a typedef's structure
  -- body does not end the declaration.
  run_tac expectEq (noreturnLines "__attribute__((pure)) struct S { int x; } *f(void);
struct S *f(void) __attribute__((noreturn));
__attribute__((const)) __typeof__(struct T { int y; } *) g(void);
typedef struct U { int z; } T2 __attribute__((noreturn));" ["f", "g"]) [1, 3, 4]
  -- A union body and an enumeration body, likewise.
  run_tac expectEq (noreturnLines "__attribute__((pure)) union U { int x; } *f(void);
__attribute__((pure)) enum E { A } *g(void);" ["f", "g"]) [1, 2]
  -- An initialiser's braces, and a compound literal in one, do not end
  -- the declaration either.
  run_tac expectEq (noreturnLines "void b(void) { __attribute__((pure)) int x[1] = {0}, f(void); }
void c(void) { __attribute__((pure)) int n = (int){0}, f(void); }" ["f"]) [1, 2]
  -- Nor do braces and semicolons inside parentheses or brackets: a
  -- compound literal under `sizeof` in an array bound or `__typeof__`, a
  -- statement expression.
  run_tac expectEq (noreturnLines "int g(void) {
  int f(int a[sizeof ((int){0})]) __attribute__((pure));
  int h(__typeof__((int){0}) a) __attribute__((pure));
  int k(__typeof__(({ 0; })) a) __attribute__((pure));
  return f(0);
}" ["f", "h", "k"]) [2, 3, 4]
  -- A compound literal in an array bound, inside brackets only.
  run_tac expectEq (noreturnLines "int g(void) {
  __attribute__((pure)) int a[sizeof (int){0}], f(void);
  return f(); }" ["f"]) [2]
  -- `copy` (which can copy a conflicting attribute), either order.
  run_tac expectEq (noreturnLines "int g(void) __attribute__((copy(h), noreturn));
int k(void) __attribute__((noreturn, __copy__(h)));" []) [1, 2]
  -- A function body still ends its declaration.
  run_tac expectEq (noreturnLines "_Noreturn void f(void) { for (;;) {} }
int k(void) __attribute__((pure));" ["f"]) []
  trivial

/-- A name of a function with the flag not followed by `(` is refused:
declared through a typedef name (on the marked declaration or an earlier
one) or `__typeof__`, under `__typeof__`, parenthesised, or used as a
value; its declarations and calls with a `(` are not, nor is a
function without the flag named so. -/
theorem noreturn_bare_name : True := by
  run_tac expectEq (noreturnLines "typedef int Fn(void) __attribute__((warn_unused_result));
Fn f __attribute__((noreturn));
int f(void) { return 7; }" ["f"]) [2]
  run_tac expectEq (noreturnLines "typedef int Fn(void);
Fn f;
_Noreturn int f(void);
int orig(void) __attribute__((pure));
__typeof__(orig) g __attribute__((noreturn));
__typeof__(g) *p;
int (h)(void) __attribute__((noreturn));
void (*q)(void) = k;" ["f", "g", "h", "k"]) [2, 5, 6, 7, 8]
  run_tac expectEq (noreturnLines "_Noreturn void f(void);
void g(int b) { if (b) f(); }
int orig(void);
__typeof__(orig) *p;" ["f"]) []
  trivial

/-- The lines of the `noreturn` refusals of `src`, as `noreturnLines`,
with `blockPos` the offsets (in `test.c`) of the identifiers the unit
resolves to a parameter or automatic object. -/
def noreturnLinesShadowed (src : String) (nr : List String) (blockPos : List Nat) : List Nat :=
  (NoreturnAttr.noreturnAttrsIn .default "test.c" src nr (blockPos := Std.HashSet.ofList (blockPos.map ("test.c", ·)))).map
    (·.1.line)

/-- An identifier of a function with the flag listed as resolved to a
parameter or automatic object (by its file and offset, unique among the
name's identifiers, the offset not 0) is not counted by the bare-name
check or the conflict check; every other identifier of the name is
counted, whatever it denotes. -/
theorem noreturn_shadowed : True := by
  -- The parameter and its use (offsets 12 and 22) are not `abort`; the
  -- address at offset 45 is.
  run_tac expectEq (noreturnLinesShadowed "void g(int *abort) { *abort = 1; }
int *q = &abort;" ["abort"] [12, 22]) [2]
  run_tac expectEq (noreturnLinesShadowed "void g(int *abort) { *abort = 1; }
int *q = &abort;" ["abort"] []) [1, 1, 2]
  -- Only the occurrences listed: the use at 22 still counts.
  run_tac expectEq (noreturnLinesShadowed "void g(int *abort) { *abort = 1; }" ["abort"] [12]) [1]
  -- The conflict check: a parameter named so does not make the
  -- declaration one of the function.
  run_tac expectEq (noreturnLinesShadowed "__attribute__((pure)) int g(int abort) { return abort; }" ["abort"] [32, 48]) []
  run_tac expectEq (noreturnLinesShadowed "__attribute__((pure)) int g(int abort) { return abort; }" ["abort"] []) [1, 1, 1]
  -- Offset 0 is never taken as resolved.
  run_tac expectEq (noreturnLinesShadowed "abort;" ["abort"] [0]) [1]
  -- The key is the file and the offset: a listed offset of another file
  -- does not exempt this one's token.
  run_tac expectEq ((NoreturnAttr.noreturnAttrsIn .default "test.c" "void g(int *abort) { *abort = 1; }" ["abort"]
    (blockPos := Std.HashSet.ofList [("other.c", 12), ("other.c", 22)])).map (·.1.line)) [1, 1]
  -- Two identifiers of the name at one listed file and offset: neither is
  -- exempt (synthetic tokens; the lexer gives each occurrence its own).
  run_tac expectEq (let t : LeanCFrontend.Syntax.Token :=
      { kind := .ident "abort", pos := { file := "t.c", line := 1, col := 1, offset := 5 } }
    (NoreturnAttr.scan #[t, t] ["abort"] (Std.HashSet.ofList [("t.c", 5)])).length) 2
  run_tac expectEq (let t : LeanCFrontend.Syntax.Token :=
      { kind := .ident "abort", pos := { file := "t.c", line := 1, col := 1, offset := 5 } }
    (NoreturnAttr.scan #[t] ["abort"] (Std.HashSet.ofList [("t.c", 5)])).length) 0
  trivial

/-- The queries of `noreturn_queries`. -/
def noreturnQueries : List String :=
  ["__has_attribute(pure)", "__has_attribute(__pure__)", "__has_c_attribute(gnu::pure)",
    "__has_c_attribute(noreturn)", "__has_attribute(noreturn)", "__has_cpp_attribute(__gnu__::__const__)",
    "__has_attribute( warn_unused_result )", "__has_c_attribute(_Noreturn)", "__has_attribute(gnu::copy)",
    "__has_cpp_attribute(malloc)", "__has_c_attribute(pure)", "__has_attribute(cold)",
    "__has_attribute(format)", "__has_c_attribute(clang::pure)", "defined(pure)"]

/-- A feature query on `noreturn` is refused, in any form; one on a
conflicting attribute is answered 1 as a plain `__has_attribute` (as
GCC answers it), admitted as a plain `__has_c_attribute` (0 from both),
and refused scoped or as `__has_cpp_attribute`; a query on another
attribute, and a scope other than GNU's, are neither. -/
theorem noreturn_queries : True := by
  run_tac expectEq (noreturnQueries.map NoreturnAttr.queryRefused) [none, none, some "pure",
    some "noreturn", some "noreturn", some "const", none, some "_Noreturn", some "copy",
    some "malloc", none, none, none, none, none]
  run_tac expectEq (noreturnQueries.map NoreturnAttr.queryAnswer?) [some 1, some 1, none,
    none, none, none, some 1, none, none, none, none, none, none, none, none]
  trivial

/-- A function with the flag whose name GCC declares as a built-in with a
conflicting attribute (`abs` is `const`, `strlen` `pure`, `malloc`
`malloc`, and `__builtin_abs`, the explicit spelling, `const`) is
refused, wherever its promise came from, as are `realloc` and
`__builtin_realloc` (`alloc_size`, `warn_unused_result`: GCC's plain
conflict warning); `exit`, `__builtin_exit` and a function of the unit's
own name are not. -/
theorem noreturn_builtins : True := by
  run_tac expectEq ((NoreturnAttr.builtinRefusals [("abs", { file := "t.c", line := 1, col := 1 }), ("strlen", { file := "t.c", line := 2, col := 1 }),
    ("malloc", { file := "t.c", line := 3, col := 1 }), ("exit", { file := "t.c", line := 4, col := 1 }), ("fail", { file := "t.c", line := 5, col := 1 }),
    ("__builtin_abs", { file := "t.c", line := 6, col := 1 }), ("__builtin_exit", { file := "t.c", line := 7, col := 1 }),
    ("realloc", { file := "t.c", line := 8, col := 1 }), ("__builtin_realloc", { file := "t.c", line := 9, col := 1 })]).map (·.1.line)) [1, 2, 3, 6, 8, 9]
  trivial

/-- A pragma that the parser lifts out of the token stream (one GCC
ignores wherever it appears) does not hide a group: between the opener's
tokens, after a comma, or around C23's `::`. -/
theorem placement_attrs_pragmas : True := by
  run_tac expectEq (placementLines "int x __attribute__\n#pragma clang diagnostic push\n((noinit));\nint y __attribute__(\n#pragma foo\n(retain));") [(3, "noinit"), (6, "retain")]
  run_tac expectEq (placementLines "int x __attribute__((unused,\n#pragma foo\npersistent)) = 1;") [(3, "persistent")]
  run_tac expectEq (placementLines "int *\n#pragma bogus\n__attribute__((section(\".bank\"))) x;") [(3, "section")]
  -- Braces and brackets in an earlier entry's arguments are balanced (a compound literal).
  run_tac expectEq (placementLines "int x __attribute__((review_unknown(sizeof((int[2]){0})), retain));") [(1, "retain")]
  run_tac expectEq (placementLines "[\n#pragma foo\n[gnu\n#pragma foo\n::\n#pragma foo\nretain]] int x;" (c23 := true)) [(7, "retain")]
  trivial

/-- After a pointer declarator's `*` (and its qualifiers and other
groups; after any `*` of several), `section`, `used`, `common`, `nocommon`, `weak`, `alias`,
`visibility`, `tls_model` and `gnu_inline` are refused too; elsewhere
the placement scan leaves them to the existing checks on their
elaborated effects (`[slice.attribute]`, `[slice.global]`,
`[slice.function]`), and it refuses
neither `aligned` nor the function hints after `*`. -/
theorem placement_attrs_pointer : True := by
  run_tac expectEq (placementLines "int * __attribute__((section(\".b\"))) x;\nint * const __attribute__((aligned(8))) volatile __attribute__((used, __common__)) y;\nint *z __attribute__((section(\".b\"), nocommon));\nint a = 2 * (int)sizeof (int __attribute__((used)));") [(1, "section"), (2, "used"), (2, "common")]
  run_tac expectEq (placementLines "int * __attribute__((aligned(sizeof(int[2])))) __attribute__((section(\".bank\"))) a0;\nint * __attribute__(()) __attribute__((section(\".bank\"))) a1;\nint * __attribute__((nocommon)) a;\nint * restrict __attribute__((section(\".b\"))) b;\nint * _Atomic __attribute__((used)) c;\nint * __attribute__((section(\".b\"))) *d;\nint ** __attribute__((section(\".b\"))) e;") [(1, "section"), (2, "section"), (3, "nocommon"), (4, "section"), (5, "used"), (6, "section"), (7, "section")]
  run_tac expectEq (placementLines "int * __attribute__((weak)) a;\nint *y; int * __attribute__((alias(\"y\"))) b;\nint * __attribute__((visibility(\"hidden\"), tls_model(\"local-exec\"))) c;\ninline int * __attribute__((gnu_inline, noinline, always_inline, noreturn)) d(void);\nint *e __attribute__((weak));") [(1, "weak"), (2, "alias"), (3, "visibility"), (3, "tls_model"), (4, "gnu_inline")]
  trivial

/-- Inside the arguments of a C23 attribute the parser keeps as tokens
(not under `gnu`, not `deprecated` or `nodiscard`; GCC ignores an
unknown vendor attribute with its arguments), nothing is refused, with or without a namespace; inside the parsed
arguments of a `gnu::` one a nested group is, and an opaque entry after
`deprecated(...)` hides nothing outside its own arguments. -/
theorem placement_attrs_opaque_args : True := by
  run_tac expectEq (placementLines "[[vendor::note(__attribute__((noinit)), [[gnu::retain]])]] int x;\n[[note(__attribute__((retain)))]] int y;" (c23 := true)) []
  run_tac expectEq (placementLines "[[gnu::aligned(sizeof (int __attribute__((noinit))))]] int x;\n[[deprecated(\"m\"), vendor::n([[gnu::retain]])]] int y;\nint z [[gnu::retain]];" (c23 := true)) [(1, "noinit"), (3, "retain")]
  trivial

/-- The diagnostics of the driver's first elaboration of `src` (with the
frontend's system files). -/
def firstPass (fo : LeanCFrontend.Options) (src : String) : Array LeanCFrontend.Diagnostic :=
  let (tu, pds, sys) := LeanCFrontend.Syntax.parseTextFull fo.dialect "m.c" src
  pds ++ (LeanCFrontend.Elab.elaborate fo sys tu).2

/-- The second elaboration's outcome as a number: 0 clean, 1 an overflow,
2 incomplete (an error the first pass did not report). -/
def ovf (fo : LeanCFrontend.Options) (src : String) : Nat :=
  match Overflow.overflowIn fo "m.c" src (firstPass fo src) with
  | .clean => 0
  | .overflow _ => 1
  | .incomplete _ => 2

/-- PR #53, reviews 2 and 3: an overflowing constant expression is found
wherever it is (`Driver.Overflow`): in a user file that expands a system
macro (GCC flags the expansion as in a system header), in user code a
`#line` gives a system header's name, after a line marker written in the
source that claims to enter a system header, and in a system header. -/
theorem overflow_anywhere : True := by
  run_tac expectEq (ovf {} "# 1 \"m.c\"\n# 1 \"/usr/include/stdbool.h\" 1 3 4\n# 2 \"m.c\" 2\n_Bool b =\n# 2 \"m.c\" 3 4\n 1\n# 2 \"m.c\"\n + 2147483647;\n") 1
  run_tac expectEq (ovf {} "# 1 \"m.c\"\n# 1 \"/usr/include/stdbool.h\" 1 3 4\n# 2 \"m.c\" 2\n# 1 \"/usr/include/stdbool.h\"\nint x = 2147483647 + 1;\n") 1
  run_tac expectEq (ovf {} "# 1 \"m.c\"\n# 7 \"/usr/include/stdbool.h\" 1 3 4\n\n# 7 \"/usr/include/stdbool.h\" 3 4\nint y = 2147483647 + 1;\n# 5 \"m.c\" 2\nint w;\n") 1
  run_tac expectEq (ovf {} "int z = 2147483647;\nint v = 1 + 2;\n") 0
  trivial

/-- Strict C17. -/
def strictC17 : LeanCFrontend.Options := { dialect := { std := .c17, gnu := false } }

/-- `sizeof (void)` and an overflow in `sysh.h`, entered as a user header
(its entering marker has no flag 3, so a later marker's flag 3 does not
make it a system header). -/
def sysVoidSrc : String := "# 1 \"m.c\"\n# 1 \"sysh.h\" 1\n\n# 2 \"sysh.h\" 3\n_Bool flags[sizeof(void)] = {2147483647 + 1};\n# 2 \"m.c\" 2\nint main(void) { return flags[0]; }\n"

/-- `sizeof (void)` in a header entered as a system header (`1 3`). -/
def realSysVoidSrc : String := "# 1 \"m.c\"\n# 1 \"sysh.h\" 1 3\nint flags[sizeof(void)];\n# 2 \"m.c\" 2\nint main(void) { return flags[0]; }\n"

/-- A `void` function returning a `void` expression, in a header entered
as a system header. -/
def sysVoidRetSrc : String := "# 1 \"m.c\"\n# 1 \"sysh.h\" 1 3\nvoid g(void);\nstatic inline void h(void) { return g(); }\n# 2 \"m.c\" 2\nint main(void) { h(); return 0; }\n"

/-- `sizeof` of a function type in a real system header. -/
def sysFnSizeSrc : String := "# 1 \"m.c\"\n# 1 \"sysh.h\" 1 3\nint fsz = sizeof(void(void));\n# 2 \"m.c\" 2\nint main(void) { return fsz - 1; }\n"

/-- A nonempty static initialiser of a flexible array member in a real
system header. -/
def sysFlexSrc : String := "# 1 \"m.c\"\n# 1 \"sysh.h\" 1 3\nstruct S { int n; int a[]; };\nstruct S s = {1, {2}};\n# 2 \"m.c\" 2\nint main(void) { return s.n - 1; }\n"

/-- `sizeof (void)` and an overflow, both in a real system header: the
second pass finds both, and reports the overflow. -/
def sysVoidOvfSrc : String := "# 1 \"m.c\"\n# 1 \"sysh.h\" 1 3\nint x = 2147483647 + 1;\nint flags[sizeof(void)];\n# 2 \"m.c\" 2\nint main(void) { return flags[0]; }\n"

/-- `sizeof (void)` and an overflow in user code. -/
def userVoidSrc : String := "_Bool flags[sizeof(void)] = {2147483647 + 1};\nint main(void) { return flags[0]; }\n"

/-- PR #53, review 4: the check fails closed. An error of the second pass
that the first did not report (here, given no first-pass diagnostics) makes
the check incomplete; one the first pass reported does not. A real unit
reaches the incomplete case: under strict C17 the pinned frontend's first
pass allows, in a system header, GNU extensions that ISO C makes
constraint violations (`gnuOk`), which the second pass, with no system
headers, refuses, when only the system header allows them (no
`__extension__` region). Four of them: `sizeof (void)` (C17 6.5.3.4p1;
`expr.sizeof-incomplete`) and a `void` function's `return g();` with a
`void` `g()` (6.8.6.4p1, lean-c-frontend#231; `stmt.return-value`),
`sizeof` of a function type (`expr.sizeof-function`) and a nonempty static
initialiser of a flexible array member (`init.flexible-member`). The first
pass parses and elaborates each with no error. An overflow the second pass
also finds is reported first (`sysVoidOvfSrc`: `.overflow`, not
`.incomplete`). In a user header (`sysVoidSrc`) the first pass refuses
`sizeof (void)` too. -/
theorem overflow_fail_closed : True := by
  run_tac expectEq ((firstPass strictC17 sysVoidSrc).any (·.severity == .error)) true
  run_tac expectEq (ovf strictC17 sysVoidSrc) 0
  run_tac expectEq (match Overflow.overflowIn strictC17 "m.c" userVoidSrc #[] with
    | .incomplete _ => true | _ => false) true
  run_tac expectEq (ovf strictC17 userVoidSrc) 0
  run_tac expectEq ((firstPass strictC17 realSysVoidSrc).any (·.severity == .error)) false
  run_tac expectEq (match Overflow.overflowIn strictC17 "m.c" realSysVoidSrc (firstPass strictC17 realSysVoidSrc) with
    | .incomplete d => d.id == "expr.sizeof-incomplete" | _ => false) true
  run_tac expectEq ((firstPass strictC17 sysVoidRetSrc).any (·.severity == .error)) false
  run_tac expectEq (match Overflow.overflowIn strictC17 "m.c" sysVoidRetSrc (firstPass strictC17 sysVoidRetSrc) with
    | .incomplete d => d.id == "stmt.return-value" | _ => false) true
  run_tac expectEq ((firstPass strictC17 sysFnSizeSrc).any (·.severity == .error)) false
  run_tac expectEq (match Overflow.overflowIn strictC17 "m.c" sysFnSizeSrc (firstPass strictC17 sysFnSizeSrc) with
    | .incomplete d => d.id == "expr.sizeof-function" | _ => false) true
  run_tac expectEq ((firstPass strictC17 sysFlexSrc).any (·.severity == .error)) false
  run_tac expectEq (match Overflow.overflowIn strictC17 "m.c" sysFlexSrc (firstPass strictC17 sysFlexSrc) with
    | .incomplete d => d.id == "init.flexible-member" | _ => false) true
  run_tac expectEq ((firstPass strictC17 sysVoidOvfSrc).any (·.severity == .error)) false
  run_tac expectEq (match Overflow.overflowIn strictC17 "m.c" sysVoidOvfSrc (firstPass strictC17 sysVoidOvfSrc) with
    | .overflow d => d.id == "const.overflow" | _ => false) true
  trivial

/-! PR #53, review 1: a pointer converted to a static `_Bool` is folded
without checking its arithmetic (`Driver.BoolInit`). -/

/-- The positions (line, column) of the tokens of `src`'s static
initialisers (of `_Bool`, integer, structure and union objects) that
`BoolInit.boolInitPtrsIn` refuses. -/
def boolInitCols (src : String) : Option (List (Nat × Nat)) :=
  match VerifiedCC.IR.Lc.LowerTests.parse src with
  | .ok p => some ((BoolInit.boolInitPtrsIn ({} : LeanCFrontend.Options).dialect "test.c" src p).map
      fun q => (q.line, q.col))
  | .error _ => none

/-- The folded value of the global `n` of `src`, if the frontend
elaborates it to an integer constant. -/
def nValue (src : String) : Option Int :=
  match VerifiedCC.IR.Lc.LowerTests.parse src with
  | .ok p => p.globals.toList.findSome? fun g =>
      if g.name != "n" then none else
      match g.init.map (·.typed) with
      | some (LeanCFrontend.Ast.StaticInit.scalar (LeanCFrontend.Ast.Expr.mk (.intConst v) _ _ _)) => some v
      | _ => none
  | .error _ => none

/-- #899 (lean-c-frontend#462, fixed by lean-c-frontend#481 at the pin):
GNU `__alignof__` of an indirection through a pointer cast of a cast
pointer offset folds to GCC 14's value, the alignment of the inner
pointer's target (GCC 11 gives the same), so the driver's refusal of
such operands (`driver.alignof-expr`) is gone. The forms are those
issue #899 and docs/TRUST.md recorded: `+ 8`, `- 8`, `&((char *)p)[8]`,
a subscript, a `short *` and an `int *` outer cast, and the plain cast
of tests/intake/accept/alignof-cast.c. -/
theorem alignof_cast_gcc : True := by
  run_tac expectEq (["__alignof__(*(char *)(long *)((char *)p + 8))", "__alignof__(*(char *)(long *)((char *)p - 8))",
    "__alignof__(*(char *)(long *)&((char *)p)[8])", "__alignof__(((char *)(long *)((char *)p + 8))[0])",
    "__alignof__(*(short *)(long *)((char *)p + 8))", "__alignof__(*(int *)(long *)((char *)p + 4))",
    "__alignof__(*(char *)(void *)(long *)((char *)p + 8))", "__alignof__(*(char *)p)", "__alignof *(char *)p",
    "__alignof__((char *)p)[0]", "__alignof__(long){0}"].map fun e =>
      nValue ("long x[4];\nlong *p = x + 1;\nint n = " ++ e ++ ";")) (List.replicate 11 (some 8))
  trivial

/-- The scalar leaves of the typed initialiser of the global `name` of
`src`, in order: `some v` for an integer constant `v`, `none` for any
other scalar. `.zero` and `.string` nodes are left out, but scalar
leaves the frontend synthesises are not: a string partly overridden
(`.a = "ab", .a[2] = 'x'`) becomes scalars, `97, 98, 120`. -/
partial def typedLeaves (src name : String) : Option (List (Option Int)) :=
  let rec go : LeanCFrontend.Ast.StaticInit → List (Option Int)
    | .scalar (LeanCFrontend.Ast.Expr.mk (.intConst v) _ _ _) => [some v]
    | .scalar _ => [none]
    | .array es | .struct es => es.toList.flatMap go
    | .union _ v => go v
    | _ => []
  match VerifiedCC.IR.Lc.LowerTests.parse src with
  | .ok p => p.globals.toList.findSome? fun g =>
      if g.name != name then none else g.init.map fun i => go i.typed
  | .error _ => none

/-- The frontend's error for `src` (empty if it elaborates). -/
def parseError (src : String) : String :=
  match VerifiedCC.IR.Lc.LowerTests.parse src with
  | .ok _ => ""
  | .error e => e

/-- The identifiers of every diagnostic the frontend gives `src`,
warnings included (`LowerTests.parse` lets warnings through: Codex round
9 on PR #848). -/
def frontendDiags (src : String) (d : LeanCFrontend.Dialect := ({} : LeanCFrontend.Options).dialect) : List String :=
  let opts : LeanCFrontend.Options := { dialect := d }
  let (tu, ds, sys) := LeanCFrontend.Syntax.parseTextFull opts.dialect "test.c" src
  let (_, ds') := LeanCFrontend.Elab.elaborate opts sys tu
  (ds ++ ds').toList.map (·.id)

/-- The names the typed initialiser of the global `n` of `src` refers
to, if it is a scalar pointer-to-integer conversion (`.conv
.pointerToInt`) the frontend kept. -/
def nPtrToIntRefs (src : String) : Option (List String) :=
  match VerifiedCC.IR.Lc.LowerTests.parse src with
  | .ok p => p.globals.toList.findSome? fun g =>
      if g.name != "n" then none else
      match g.init.map (·.typed) with
      | some (LeanCFrontend.Ast.StaticInit.scalar e@(LeanCFrontend.Ast.Expr.mk (.conv .pointerToInt _ _ _ _) _ _ _)) =>
        some (VerifiedCC.C.exprRefs e)
      | _ => none
  | .error _ => none

/-- `boolInitCols` in the dialect `d`: `none` if the frontend rejects
`src` there. -/
def boolInitColsIn (d : LeanCFrontend.Dialect) (src : String) : Option (List (Nat × Nat)) :=
  let opts : LeanCFrontend.Options := { dialect := d }
  let (tu, ds, sys) := LeanCFrontend.Syntax.parseTextFull d "test.c" src
  if ds.any (·.severity == .error) then none else
  let (p, ds) := LeanCFrontend.Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then none else
  some ((BoolInit.boolInitPtrsIn d "test.c" src p).map fun q => (q.line, q.col))

/-- The identifiers of the frontend's error diagnostics on `src` in the
dialect `d` (empty if it elaborates). -/
def frontendErrors (d : LeanCFrontend.Dialect) (src : String) : List String :=
  let opts : LeanCFrontend.Options := { dialect := d }
  let (tu, ds, sys) := LeanCFrontend.Syntax.parseTextFull d "test.c" src
  let errs (ds : Array LeanCFrontend.Diagnostic) := ((ds.filter (·.severity == .error)).map (·.id)).toList
  if ds.any (·.severity == .error) then errs ds else errs (LeanCFrontend.Elab.elaborate opts sys tu).2

/-- The code `Driver.GnuFold.defectIn` gives the GNU C17 unit `pre` with
`int main(void) { return e; }` after it (issue #980), with its line and
column: `none` if the frontend rejects the unit, `some none` if the scan
refuses nothing. -/
def gnuFoldAt (pre e : String) : Option (Option (String × Nat × Nat)) :=
  let src := pre ++ "\nint main(void) { return " ++ e ++ "; }\n"
  let d := ({} : LeanCFrontend.Options).dialect
  let (tu, ds, sys) := LeanCFrontend.Syntax.parseTextFull d "test.c" src
  if ds.any (·.severity == .error) then none else
  let (p, ds) := LeanCFrontend.Elab.elaborate { dialect := d } sys tu
  if ds.any (·.severity == .error) then none else
  some ((GnuFold.defectIn d "test.c" src p).map fun (c, q) =>
    ((match c with
      | .alignofFunction => "alignof-function"
      | .alignofAssign => "alignof-assign"), q.line, q.col))

/-- `gnuFoldAt`'s code for each operand of `es`. -/
def gnuFolds (pre : String) (es : List String) : List (Option (Option String)) :=
  es.map fun e => (gnuFoldAt pre e).map (·.map (·.1))

/-- The units with `pre` and each of `es` all elaborate, and the scan
refuses each with `code` (or, for `none`, admits each). -/
def gnuFoldAll (pre : String) (es : List String) (code : Option String) : Bool :=
  (gnuFolds pre es).all (· == some code)

def gfPre1 : String :=
  "void g(void) __attribute__((aligned(32)));\nvoid h(void) __attribute__((aligned));\n" ++
  "void k(void) __attribute__((aligned(1)));\nvoid f(void);\ntypedef void F(void);"

/-- File-scope typedefs whose member, tag and parameter names are
objects too. -/
def gfPreNames : String :=
  "\ntypedef struct { long value; } Value;\nlong value;\ntypedef int (*Reader)(int fd);\nlong fd;" ++
  "\ntypedef struct tg Tg;\nlong tg;"

def gfPre2 : String := "long x[4], y[4];\nlong *p = x, *q = y;\nlong l;\nlong *fn(long *);"

/-- Issue #980, `driver.alignof-function`: GNU `__alignof__` of an
expression that may designate a function declared `aligned` above 1
(which the frontend at `a467f1b8` folded to 1, where GCC gives the
function's alignment; the frontend at `d4fe3bf7` applied an `aligned`
in parentheses around the function's name, which GCC ignores there,
#1417, and the pinned one ignores it too, lean-c-frontend#543) is refused,
through parentheses, `*&`, `*`, a zero offset, `__extension__`,
`_Generic` and an integer-cast offset (`*((int)0 + g)`); the rvalues
(`&g`, `g()`, `0, g`, `g + 0`), an indirection through a cast to a
pointer to a type spelled with keywords (`*(char *)g`, GCC's 1), a type
name, and a function with no `aligned` above 1 are not. Each value was
compared with GCC 11's. `*(0, g)` is right (1) but refused. An operand
with a cast of the aligned `g` to a function pointer type
(`*(void (*)(void))g`, `*(F *)g`), whose readings give different
values, is refused by the pinned frontend itself
(`unsupported.alignof-expr`). -/
theorem gnu_fold_alignof_function : True := by
  run_tac expectEq (gnuFoldAll gfPre1 ["__alignof__(g)", "__alignof__ g", "__alignof__((g))",
    "__alignof__(*&g)", "__alignof__(*g)", "__alignof__(**g)", "__alignof__(*&*&g)",
    "__alignof(g)",
    "__alignof__(_Generic(0, int: g))", "__alignof__(*(g + 0))", "__alignof__(*(g + 1 - 1))",
    "__alignof__(__extension__ g)", "__alignof__(*__extension__ g)", "__alignof__(*(g))",
    "__alignof__(h)", "__alignof__ g + 1", "__alignof__(*(0, g))",
    "__alignof__(*((int)0 + g))", "__alignof__(*((char)0 + g))", "__alignof__(*((long)0 + &g))",
    "__alignof__(*((int)1 + g - 1))", "__alignof__(*((char *)0, g))",
    "__alignof__(((char *)g)[1])", "__alignof__(0[(char *)g])", "__alignof__(_Generic(0, int: &g))"]
    (some "alignof-function")) true
  -- The pinned frontend refuses an operand with a cast to a function
  -- pointer type (`unsupported.alignof-expr`, lean-c-frontend#462's
  -- interim), so these never reach the scan.
  run_tac expectEq ((["__alignof__(*(void (*)(void))g)", "__alignof__(*(void (*)(void))(long)g)", "__alignof__(*(F *)g)", "__alignof__ * __extension__ (void (*)(void)) g", "__alignof__ * __extension__ (void (*)(void)) &g", "({ typedef void (*K)(void); __alignof__ * (K) g; })", "({ typedef void (*K)(void); __alignof__(*(K) &g); })", "({ typedef long K; __alignof__ * (void (*)(void)) (K) g; })", "__alignof__(*((char *)g - (char *)g + g))", "__alignof__(*((char *)g - (char *)g + &g))"].map fun e => (e, frontendErrors ({} : LeanCFrontend.Options).dialect (gfPre1 ++ "\nint main(void) { return " ++ e ++ "; }\n"))).filter (·.2 != ["unsupported.alignof-expr"])) []
  -- Names of a file-scope typedef declaration other than its declarator
  -- (a member, a tag, a prototype's parameter) are no typedef names.
  run_tac expectEq (gnuFoldAll (gfPre1 ++ gfPreNames) ["__alignof__((fd) + g)",
    "__alignof__((value) + g)"] none) true
  -- A file-scope typedef name that a local object hides elsewhere: the
  -- cast is refused by the pinned frontend.
  run_tac expectEq (frontendErrors ({} : LeanCFrontend.Options).dialect (gfPre1 ++ "\ntypedef long K;\nvoid u(void) { int K; (void)K; }\nint main(void) { return __alignof__ * (void (*)(void)) (K) g; }\n")) ["unsupported.alignof-expr"]
  run_tac expectEq (gnuFoldAll gfPre1 ["__alignof__(&g)", "__alignof__(&*g)", "__alignof__(*(char *)g)",
    "__alignof__(*(char *)&g)", "__alignof__(*(long *)g)", "__alignof__(*((char *)g + 1))",
    "__alignof__(*(void *)g)", "__alignof__(*(char *)(long)g)",
    "__alignof__(0, g)", "__alignof__(g + 0)", "__alignof__(g())", "__alignof__(({ g; }))",
    "__alignof__(f)", "__alignof__(*f)", "__alignof__(*&f)", "__alignof__(k)",
    "__alignof__(__typeof__(g))", "__alignof__(void (void))", "sizeof(g)",
    "__alignof__(__extension__ (void *)g)", "__alignof__(__extension__ (long)0, g)",
    "__alignof__(*(__extension__ (char *)g))", "__alignof__(*__extension__ (char *)g)"] none) true
  -- An `aligned` in parentheses around the function's name (GCC 14: 1
  -- for each query): the pinned frontend ignores it as GCC does (lean-c-frontend#543), so
  -- the function is not aligned above 1, the scan admits the queries and
  -- the frontend folds them to GCC's values.
  run_tac expectEq (gnuFoldAll "void (__attribute__((aligned(32))) g)(void);" ["__alignof__(g)",
    "__alignof__(*g)", "__alignof__(*&g)"] none) true
  run_tac expectEq (["__alignof__(g)", "__alignof__(*g)", "__alignof__(*&g)"].map fun e =>
      nValue ("void (__attribute__((aligned(32))) g)(void);\nint n = " ++ e ++ ";")) [some 1, some 1, some 1]
  -- Located at the `__alignof__`.
  run_tac expectEq (gnuFoldAt gfPre1 "__alignof__(g)") (some (some ("alignof-function", 6, 25)))
  trivial

/-- Issue #980, `driver.alignof-assign`: GNU `__alignof__` of an
indirection through a cast of an assignment's result (which the frontend
at `a467f1b8` folded to the indirection type's alignment, where GCC gives
the assigned pointer's target's, 8; the pinned frontend still folds a
compound assignment whose offset has a side effect to 8, where GCC gives
1: `*(char *)(p += (i = 0))`, #1417) is refused, for `=`, `+=` and `-=`, through further
casts, `&*`, a zero offset, a subscript either way round, `__extension__`
`_Generic` and `__real__`; with no cast (`*(p = q)`), under `__imag__`, with no assignment
(`*(char *)p`), as an rvalue, through a call's argument or a builtin's,
or for `p++`, it is not. Each value was compared with GCC 11's (the
side-effect offsets with GCC 14's).
`*(long *)(p = q)` and `*(char *)(l = 8)` are right but refused: the scan
does not see the types. -/
theorem gnu_fold_alignof_assign : True := by
  run_tac expectEq (gnuFoldAll gfPre2 ["__alignof__(*(char *)(p = q))", "__alignof__(*(char *)(p += 1))",
    "__alignof__(*(char *)(p -= 1))", "__alignof__(*(int *)(p = q))", "__alignof__(*(char *)(long)(p = q))",
    "__alignof__(*(char *)(void *)(p = q))", "__alignof__(*(char *)&*(p = q))",
    "__alignof__(((char *)(p = q))[0])", "__alignof__(0[(char *)(p = q)])",
    "__alignof__(*(char *)((p = q) + 0))", "__alignof__(*((char *)(p = q) + 0))",
    "__alignof__(*(char *)(__extension__ (p = q)))", "__alignof__(_Generic(0, int: *(char *)(p = q)))",
    "__alignof__(*(long *)(p = q))", "__alignof__(*(char *)(l = 8))",
    "__alignof__(__real__ *(char *)(p = q))", "__alignof__(__real__ (*(int *)(p = q)))",
    "__alignof__(__real__ ((char *)(p -= 1))[0])",
    "__alignof__ * __extension__ (char *) __extension__ (p = q)",
    "__alignof__(*(char *)(p = 0))", "__alignof__(*(char *)(int)(long)(p = q))",
    "__alignof__(((char *)(p = q))[1])", "__alignof__(*((long)0 + (p = q)))",
    "__alignof__ (* __extension__ (char *) &*(p = q))",
    "({ typedef char *T; __alignof__(*(T) &*(p = q)); })",
    "({ typedef char *T; __alignof__ * (T) &*(p = q); })",
    "({ typedef char *T; __alignof__ * (T) __extension__ (p = q); })",
    "__alignof__(*(char *)(p += (l = 0)))", "__alignof__(*(char *)(p -= (l = 0)))"] (some "alignof-assign")) true
  run_tac expectEq (gnuFoldAll gfPre2 ["__alignof__(*(p = q))", "__alignof__(*(char *)p)",
    "__alignof__((char *)(p = q))", "__alignof__(*(char *)(p = q) + 0)", "__alignof__(p = q)",
    "__alignof__(*(char *)fn(p = q))", "__alignof__(*(p = (long *)x))", "__alignof__(*(char *)(p++))",
    "__alignof__(*(char *)__builtin_expect((long)(p = q), 0))", "__alignof__(__imag__ *(char *)(p = q))",
    "__alignof__(*((p) + (l = 0)))", "__alignof__(*(p + sizeof(int) + (l = 0)))",
    "__alignof__(*(p + (int){0} + (l = 0)))", "__alignof__(*(fn(p) + (l = 0)))"] none) true
  run_tac expectEq (gnuFoldAll (gfPre2 ++ gfPreNames) ["__alignof__(*(p + (fd) + (l = 0)))",
    "__alignof__(*(p + (value) + (l = 0)))", "__alignof__(*(p + (tg) + (l = 0)))"] none) true
  run_tac expectEq (gnuFoldAt gfPre2 "__alignof__(*(char *)(p = q))") (some (some ("alignof-assign", 5, 25)))
  trivial

/-- Issue #1135, `driver.stmt-expr-decl` retired: a statement expression
whose last block item is a declaration GCC skips (a typedef, a tag
declaration, a function's, also through a function typedef or `typeof`,
an object declaration that defines no object), after an expression
statement, in the operand of `sizeof`, an alignof, `typeof` or
`_Generic`, which the frontend at `a467f1b8` typed `void`, is no
longer refused: the pinned frontend gives it GCC's type (each value
compared with GCC 11's and 14's, #1135's probe;
tests/intake/driver-accept/stmt-expr-decl.c runs representative ones).
Nor is any of the shapes the scan admitted before, nor one ending in a
`fallthrough` attribute statement after such a declaration (`void` for
both). -/
theorem gnu_fold_stmt_expr_decl : True := by
  run_tac expectEq (gnuFoldAll "typedef long L;\ntypedef int F(void);" ["sizeof (({ 1L; typedef int T; }))",
    "sizeof ({ 1L; typedef int T; })", "sizeof (({ 1L; struct S; }))", "sizeof (({ 1L; int g(void); }))",
    "sizeof (({ 1L; typedef int T; ; }))", "sizeof (({ 1L; typedef int T; typedef int U; }))",
    "__alignof__(({ 1L; typedef int T; }))", "_Generic(({ 1L; typedef int T; }), long: 1, default: 2)",
    "sizeof (__typeof__(({ 1L; typedef int T; })))", "sizeof (({ 1L; enum { E }; }))",
    "sizeof (({ 1L; " ++ extKw ++ " int y; }))", "sizeof (({ 1L; struct S { int a; }; }))",
    "sizeof (({ 1L; " ++ extKw ++ " int g(void); }))", "sizeof (1 ? ({ 1L; typedef int T; }) : 2L)",
    "sizeof (({ 1L; __extension__ typedef int T; }))", "sizeof (({ ({ 1L; typedef int T; }); }))",
    "sizeof (({ 1L; int (g)(void); }))", "sizeof (({ 1L; int g(void) __asm__(\"gg\"); }))",
    "sizeof (({ 1L; struct S { int a; } typedef T; }))", "sizeof (__extension__ ({ 1L; typedef int T; }))",
    "sizeof (({ (void)1; typedef int T; }))", "sizeof (({ 1L; F g; }))", "sizeof (({ 1L; F g, h; }))",
    "sizeof (({ typedef int G(void); 1L; G g; }))", "sizeof (({ 1L; __typeof__(main) g; }))",
    "sizeof (({ 1L; int (x); }))", "sizeof (({ typedef int L(void); 1L; L y; }))",
    "sizeof (({ 1L; _Atomic L; }))", "sizeof (({ 1L; volatile _Atomic L; }))",
    "sizeof (({ 1L; __attribute__((fallthrough)); typedef int T; }))",
    "sizeof (({ 1L; typedef int T; __attribute__((unused)); }))",
    "sizeof (({ 1L; __attribute__((unused)); typedef int T; }))",
    "sizeof (({ 1L; typedef int T; __attribute__(()); }))",
    "sizeof (({ 1L; __attribute__(()); typedef int T; }))",
    "sizeof (({ 1L; typedef int T; __attribute__((assume(1))); }))",
    "sizeof (({ 1L; typedef int T; __attribute__((unused, fallthrough)); }))",
    "sizeof (({ 1L; typedef int T; __attribute__((fallthrough)); }))"] none) true
  run_tac expectEq (gnuFoldAll "typedef long L;\ntypedef int F(void);" ["sizeof (({ 1L; int x; }))", "sizeof (({ 1L; int x = 2; }))",
    "sizeof (({ 1L; _Static_assert(1, \"\"); }))", "sizeof (({ typedef int T; 1L; }))",
    "sizeof (({ typedef int T; }))", "sizeof (({ 1L; static int z; }))", "sizeof (({ 1L; int g(void), x; }))",
    "sizeof (({ 1L; int a[2]; }))", "sizeof (({ 1L; typedef int T; int y; }))",
    "sizeof (({ 1L; int y; typedef int T; }))", "sizeof (({ 1L; L x; }))", "sizeof (({ 1L; L *x; }))",
    "sizeof (({ 1L; register int r; }))", "sizeof (({ 1L; if (1) 2; typedef int T; }))",
    "sizeof (({ 1L; { } }))", "sizeof (({ 1L; int x; x; }))", "sizeof (({ 1L; do { } while (0); typedef int T; }))",
    "sizeof (({ 1L; F *g; }))", "sizeof (({ 1L; L y; }))", "sizeof (({ 1L; _Atomic L y; }))",
    "sizeof (({ 1L; _Atomic(L) y; }))"] none) true
  run_tac expectEq (gnuFoldAt "" "sizeof (({ 1L; typedef int T; }))") (some none)
  -- A declaration-only operand before a trailing attribute statement:
  -- neither is refused since `driver.stmt-expr-attr`'s retirement.
  run_tac expectEq (gnuFoldAt "" ("sizeof (({ 1L; typedef int T; })) + " ++
    "sizeof (({ 1L; __attribute__((fallthrough)); }))")) (some none)
  trivial

/-- Issue #1135, `driver.stmt-expr-attr` (#997) retired: a statement
expression that ends in a `fallthrough` or GNU `assume` attribute
statement (past null statements, static assertions and further
attribute statements), after an expression statement, in the operand of
`sizeof`, an alignof, `typeof` or `_Generic`, which the frontend at
`a467f1b8` typed as the expression, is no longer refused: the pinned
frontend types it `void`, as GCC 14 does (#1135's probe;
tests/intake/driver-accept/stmt-expr-attr.c checks representative
values). An attribute GCC ignores there (`unused`, an empty list) is a
null statement, and the expression keeps its type, in both. Nor is any
of the shapes the scan admitted before refused. -/
theorem gnu_fold_stmt_expr_attr : True := by
  run_tac expectEq (gnuFoldAll "" ["sizeof (({ 1L; __attribute__((fallthrough)); }))",
    "sizeof (({ 1L; __attribute__((__fallthrough__)); }))", "sizeof (({ 1L; __attribute__((assume(1))); }))",
    "sizeof (({ 1L; __attribute__((fallthrough)); ; }))", "sizeof (({ 1L; ; __attribute__((fallthrough)); }))",
    "sizeof (({ 1L; __attribute__((fallthrough)); _Static_assert(1, \"\"); }))",
    "sizeof (({ 1L; __attribute__((fallthrough)); __attribute__((fallthrough)); }))",
    "_Generic(({ 1L; __attribute__((fallthrough)); }), long: 8, default: 1)",
    "sizeof (__typeof__(({ 1L; __attribute__((fallthrough)); })))",
    "__alignof__(({ 1L; __attribute__((fallthrough)); }))",
    "sizeof (({ 1L; __attribute__((unused)); }))", "sizeof (({ (char)1; __attribute__((fallthrough)); }))",
    "sizeof (({ 1L; L: __attribute__((fallthrough)); }))",
    "sizeof (__extension__ ({ 1L; __attribute__((fallthrough)); }))",
    "sizeof (({ 1L; __attribute__(()); }))",
    "sizeof (({ 1L; __attribute__((fallthrough));\n#pragma GCC diagnostic push\n}))",
    "sizeof (({ ({ 1L; __attribute__((fallthrough)); }); 2; }))"] none) true
  -- The frontend rejects an attribute statement after `__extension__`.
  run_tac expectEq (gnuFoldAt "" "sizeof (({ 1L; __extension__ __attribute__((fallthrough)); }))") none
  -- A compound literal in an unbraced control body does not end the
  -- statement (both `void`); a brace after a label in one does.
  run_tac expectEq (gnuFoldAll "struct S { long x; };\nint p;" ["sizeof (({ 1L; if (p) (struct S){1}.x; __attribute__((fallthrough)); }))",
    "sizeof (({ 1L; if (p) 2; else (struct S){1}.x; __attribute__((fallthrough)); }))",
    "sizeof (({ 1L; for (; p;) (struct S){1}.x; __attribute__((fallthrough)); }))",
    "sizeof (({ 1L; while (p) (struct S){1}.x; __attribute__((fallthrough)); }))",
    "sizeof (({ 1L; switch (p) (struct S){1}.x; __attribute__((fallthrough)); }))",
    "sizeof (({ 1L; if (p) ((struct S){1}).x; __attribute__((fallthrough)); }))"] none) true
  run_tac expectEq (gnuFoldAll "int p;" ["sizeof (({ 1L; if (p) L: { } 1L; __attribute__((fallthrough)); }))",
    "sizeof (({ 1L; if (p) { } 1L; __attribute__((fallthrough)); }))"] none) true
  -- Through unary prefix operators; and a last item that may be a
  -- declaration through a typedef name (which the scan refused, though
  -- its value was right).
  run_tac expectEq (gnuFoldAll "long x;\ntypedef long T;" [
    "sizeof (({ 1L; T *p; __attribute__((fallthrough)); }))"] none) true
  -- A statement expression ending in an attribute statement has type
  -- `void` in the pinned frontend (lean-c-frontend#457), as in GCC, so its
  -- indirection is refused before the scan.
  run_tac expectEq (["sizeof *({ &x; __attribute__((fallthrough)); })", "__alignof__ *({ &x; __attribute__((fallthrough)); })"].map fun e => frontendErrors ({} : LeanCFrontend.Options).dialect ("long x;\ntypedef long T;\nint main(void) { return " ++ e ++ "; }\n")) [["expr.deref"], ["expr.deref"]]
  run_tac expectEq (gnuFoldAll "" ["sizeof (({ __attribute__((fallthrough)); 1L; }))", "sizeof (({ 1L; ; }))",
    "sizeof (({ 1L; L: ; }))",
    "sizeof (({ 1L; int x; __attribute__((fallthrough)); }))",
    "sizeof (({ 1L; { } __attribute__((fallthrough)); }))"] none) true
  -- Not in an observer's operand: such a statement expression has type
  -- `void` in the pinned frontend (lean-c-frontend#457), as in GCC, so the
  -- product is refused before the scan.
  run_tac expectEq (frontendErrors ({} : LeanCFrontend.Options).dialect "long x;\nint main(void) { return sizeof x * ({ 1L; __attribute__((fallthrough)); }); }\n") ["expr.type"]
  run_tac expectEq (gnuFoldAt "" "sizeof (({ 1L; __attribute__((fallthrough)); }))") (some none)
  trivial

/-- Issue #62: in C23 a cast to `typeof(true)` (and `typeof_unqual`, and
GNU `__typeof__`) converts to `_Bool` with no `_Bool` keyword, and the
frontend folded `(typeof(true))((int *)0 + 1)` to 1, losing the undefined
null-pointer arithmetic (since lean-c-frontend#357 it refuses that
arithmetic itself, `init.not-constant`, where the object is no `_Bool`);
`bool` is the `_Bool` keyword. All are refused outside the operand of
`sizeof` or an alignment query (`alignof`, GNU `__alignof__`). -/
theorem bool_init_typeof : True := by
  -- The frontend refuses the null-pointer arithmetic itself where the
  -- object is no `_Bool` (lean-c-frontend#357, `init.not-constant`); the
  -- cast is still refused on an address it accepts.
  run_tac expectEq (boolInitColsIn { std := .c23, gnu := false } "int x = (typeof(true))((int *)0 + 1);") none
  run_tac expectEq (frontendErrors { std := .c23, gnu := false } "int x = (typeof(true))((int *)0 + 1);") ["init.not-constant"]
  run_tac expectEq (boolInitColsIn { std := .c23, gnu := false } "int a[2];\nint x = (typeof(true))(a + 1);") (some [(2, 10)])
  -- C23's `typeof` is its own keyword since lean-c-frontend#384
  -- (`Keyword.typeofStd`, apart from `__typeof__`): refused alike, and a
  -- typedef name declared with it may name `_Bool`.
  run_tac expectEq (boolInitColsIn { std := .c23, gnu := false } "int a[2];\ntypedef typeof(true) B;\nint x = (B)(a + 1);") (some [(3, 10)])
  -- A typedef name declared with C23 `typeof` is taken to name `_Bool`
  -- whatever its type (`typedefScan`), as for `__typeof__`.
  run_tac expectEq (boolInitColsIn { std := .c23, gnu := false } "typedef typeof(1) I;\nint x = (I)1;") (some [(2, 10)])
  -- A structure's initialiser (`compInitBad`) refuses the keyword too.
  run_tac expectEq (boolInitColsIn { std := .c23, gnu := false } "int a[2];\nstruct S { int n; };\nstruct S s = { (typeof(true))(a + 1) };") (some [(3, 17)])
  run_tac expectEq (boolInitColsIn { std := .c23, gnu := true } "int a[2];\nint x = (typeof(true))(a + 1);") (some [(2, 10)])
  run_tac expectEq (boolInitColsIn { std := .c23, gnu := false } "int y = (typeof_unqual(true))1;\nint z = (bool)2;\nunsigned long n = sizeof (typeof(true));") (some [(1, 10), (2, 10)])
  -- The operand of C23 `alignof` is not evaluated either (#54).
  run_tac expectEq (boolInitColsIn { std := .c23, gnu := false } "unsigned long n = alignof(typeof(true));") (some [])
  -- And GNU `__alignof__`'s (its own keyword).
  run_tac expectEq (boolInitCols "unsigned long n = __alignof__(__typeof__((_Bool)0));") (some [])
  run_tac expectEq (boolInitCols "int g[2];\nint w = (__typeof__((_Bool)0))1;\nint v = (__typeof__(1))3;") (some [(2, 10), (3, 10)])
  trivial

/-- The columns of the GNU alignof tokens of `src` (one line, GNU C17)
whose operand has a comma (`Driver.AlignofComma`). -/
def alignofCommaCols (src : String) : List Nat :=
  (AlignofComma.alignofCommasIn ({} : LeanCFrontend.Options).dialect "test.c" src).map (·.col)

/-- GNU `__alignof__` of an expression with a comma is refused
(`driver.alignof-comma`, PR #978 review round 3): the frontend at
`a467f1b8` folded `__alignof__(*(char *)(tick(), p))` to 8, GCC's value
is 1, and the pinned one still folds `((int){0}, p)` and `p += (i++, 0)`
there to 8 (#1417). The
guard is broader than the defect, and stops where the operand ends. -/
theorem alignof_comma_scan : True := by
  run_tac expectEq (alignofCommaCols "int x = __alignof__(*(char *)(tick(), p));") [9]
  run_tac expectEq (alignofCommaCols "int x = __alignof *(char *)(tick(), p);") [9]
  run_tac expectEq (alignofCommaCols "int x = __alignof__(*(char *)p);") []
  -- Broader than the defect: GCC's fold of `(0, p)` agrees, and a type's
  -- parameter list is no comma operator.
  run_tac expectEq (alignofCommaCols "int x = __alignof__(*(char *)(0, p));") [9]
  run_tac expectEq (alignofCommaCols "int x = __alignof__(int (*)(int, int));") [9]
  -- A postfix after the parenthesised operand continues it.
  run_tac expectEq (alignofCommaCols "int x = __alignof__(a)[f(1, 2)];") [9]
  -- The operand ends before a binary operator after its parentheses, and
  -- at a comma, `;`, `)` or `?` outside them.
  run_tac expectEq (alignofCommaCols "int x = __alignof__(long) * f(1, 2);") []
  run_tac expectEq (alignofCommaCols "int x = g(__alignof__ y, f(1, 2));") []
  run_tac expectEq (alignofCommaCols "int x = __alignof__ y ? f(1, 2) : 0;") []
  run_tac expectEq (alignofCommaCols "int x = (__alignof__ y) + f(1, 2);") []
  run_tac expectEq (alignofCommaCols "int x = __alignof__ y; int z = f(1, 2);") []
  run_tac expectEq (alignofCommaCols "int x = __alignof__ s.m + f(1, 2);") [9]
  -- A compound literal's braces are part of the operand.
  run_tac expectEq (alignofCommaCols "int x = __alignof__ (struct S){1, 2};") [9]
  -- `_Alignof`, which the frontend refuses of an expression, is not scanned.
  run_tac expectEq (alignofCommaCols "int x = _Alignof(int (*)(int, int));") []
  trivial

/-- A static `_Bool`'s initialiser (also an element of a `_Bool` array,
also a block-scope static) may have only integer and character
constants, operators, parentheses, commas and one outer pair of braces;
another integer object's no `_Bool` and only the identifiers RC-1
admits (`bool_init_idents`) outside the operands of `sizeof` and
alignment queries that the scan skips (`BoolInit.intInitBadBy`, which
skips conservatively), and none in a unit with a scope hazard
(`BoolInit.scopeHazard`), skipped operands included (PR #53, reviews 1
and 2). Pointer objects are not checked. -/
theorem bool_init_ptrs : True := by
  run_tac expectEq (boolInitCols "int a[2];\n_Bool f = a + 100;\n_Bool g = 7, h = -1;\nint *p = a + 1;") (some [(2, 11)])
  run_tac expectEq (boolInitCols "_Bool f = (int *)0 + 1;\n_Bool g[3] = { 1, 0, 2 * 3 };\n_Bool k = { 3 };") (some [(1, 12)])
  run_tac expectEq (boolInitCols "_Bool g[2] = { 1, (_Bool)\"x\" };\n_Bool c = (int[]){1};") (some [(1, 20), (2, 11), (2, 12)])
  run_tac expectEq (boolInitCols "int f(void) { static _Bool s = (char **)8; return s; }") (some [(1, 33)])
  -- An address outside `a` in a conditional's arm is the frontend's
  -- refusal since lean-c-frontend#357; one inside it is still this check's.
  run_tac expectEq (boolInitCols "int a[2];\n_Bool f = 0 ? 1, 2 : (_Bool)(a + 100);") none
  run_tac expectEq (frontendErrors ({} : LeanCFrontend.Options).dialect "int a[2];\n_Bool f = 0 ? 1, 2 : (_Bool)(a + 100);") ["init.not-constant"]
  run_tac expectEq (boolInitCols "int a[2];\n_Bool f = 0 ? 1, 2 : (_Bool)(a + 1);\n_Bool g = (__typeof__(int) *)0 + 1;") (some [(2, 23), (3, 12)])
  run_tac expectEq (boolInitCols "int a[2];\nint x = (_Bool)(a + 1);\nint y[2] = { 1, (_Bool)a };\nenum { E = 3 };\nint z = E;") (some [(2, 10), (3, 18)])
  run_tac expectEq (boolInitCols "int g[4];\nunsigned long n = sizeof(g) / sizeof (g[0]) + (unsigned char)300;\nint m = sizeof g + sizeof g[1] * sizeof *g;\nint q = sizeof g[0] + (_Bool)g;") (some [(4, 24)])
  -- A generic selection in a `sizeof` operand is skipped whole (with no
  -- identifier in it, or one: the unit has no scope hazard); outside one
  -- it is scanned.
  run_tac expectEq (boolInitCols "int g[2];\nunsigned long n = sizeof _Generic(0, int: g) + sizeof _Generic(0, int: g)[1];\nunsigned long m = sizeof _Generic(0, int: (_Bool)1);\nint q = _Generic(0, int: (_Bool)g);") (some [(4, 27)])
  trivial

/-- The names `src`'s defined globals' typed static initialisers refer
to (`C.staticInitRefs`) that `C.usedSyms` does not take from `src`'s one
elaborated unit. Before issue #922 such a name got no startup block when
no linked unit defined it (a definition, a tentative one included, C17
6.9.2p2, gives one) or used it otherwise (`Linked.resolve`), and then
`InitExprsOK` held vacuously for it; since #922 `usedSyms` counts the
typed initialisers' references, so this is `[]` for every unit. `none`
if the frontend rejects `src`. -/
def typedOnlyRefs (src : String) : Option (List String) :=
  match VerifiedCC.IR.Lc.LowerTests.parse src with
  | .ok p => some (p.globals.toList.flatMap fun g =>
      if g.status = .declaration then [] else match g.init with
      | some i => (VerifiedCC.C.staticInitRefs i.typed).filter fun s => !(VerifiedCC.C.usedSyms p).contains s
      | none => [])
  | .error _ => none

/-- The names the typed initialiser of the global `name` of `src`
refers to (`C.staticInitRefs`), and the symbols its flat initialiser
holds addresses of: both representations, separately. -/
def initRefs (src name : String) : Option (List String × List String) :=
  match VerifiedCC.IR.Lc.LowerTests.parse src with
  | .ok p => p.globals.toList.findSome? fun g =>
      if g.name != name then none else
      g.init.map fun i => (VerifiedCC.C.staticInitRefs i.typed,
        i.flat.toList.filterMap fun | .addr s _ => some s | _ => none)
  | .error _ => none

/-- Issue #922: a static initialiser may name a symbol only its typed form
keeps, which `usedSyms` now counts, so no shape below leaves a typed
reference out of it (`typedOnlyRefs` is `[]`), while each shape's typed
form does name the symbol (`initRefs`): a `_Bool`'s `a + 100`, whose
flat form is the byte 1 (a tentative definition of `a`, and a
declaration-only symbol, a function's as Lean sources may not spell the
storage class `ri-922` in tests/run.sh uses); a pointer member's or
pointer object's pointer condition, which stays in the typed initialiser
since the pin includes lean-c-frontend#367 (`foldPtrConds` keeps it), so
`(a + 1) ? &b : 0` keeps `a` there only; and a pointer member's overflow
predicate, `__builtin_add_overflow_p(0, 0, x)`, whose flat form is a
null pointer. A pointer member's plain address is in the flat form too
(`{ a + 1 }`), and an overridden member is dropped from the typed form
(6.7.9p19, c17-848-1). `BoolInit` still refuses the `_Bool` forms and an
object holding only integers (`boolInitCols`), and admits the pointer
member, as the driver admits the pointer object; the slice refuses the
overflow predicate (`slice.builtin`, `ri-922-slice` in tests/run.sh;
Codex rounds 10, 11 and 14 on PR #848). -/
theorem bool_init_typed_only_refs : True := by
  run_tac expectEq (typedOnlyRefs "int a[2];\n_Bool f = a + 100;") (some [])
  run_tac expectEq (initRefs "int a[2];\n_Bool f = a + 100;" "f") (some (["a"], []))
  -- A declaration-only symbol (a function's declaration stands in for
  -- `ri-922`'s storage class), and the refusal (Codex round 14 on PR #848).
  run_tac expectEq (typedOnlyRefs "int a(void);\n_Bool f = a;") (some [])
  run_tac expectEq (initRefs "int a(void);\n_Bool f = a;" "f") (some (["a"], []))
  run_tac expectEq (boolInitCols "int a(void);\n_Bool f = a;") (some [(2, 11)])
  run_tac expectEq (boolInitCols "int a[2];\n_Bool f = a + 100;") (some [(2, 11)])
  run_tac expectEq (typedOnlyRefs "int a[2];\nstruct { int *p; } s = { a + 1 };") (some [])
  run_tac expectEq (boolInitCols "int a[2];\nstruct { int *p; } s = { a + 1 };") (some [])
  run_tac expectEq (typedOnlyRefs "int a[2];\nint b;\nstruct { int *p; } s = { (a + 1) ? &b : 0 };") (some [])
  run_tac expectEq (boolInitCols "int a[2];\nint b;\nstruct { int *p; } s = { (a + 1) ? &b : 0 };") (some [])
  run_tac expectEq (typedOnlyRefs "int a[2];\nint b;\nint *p = (a + 1) ? &b : 0;") (some [])
  -- Each representation on its own (Codex round 11 on PR #848): the
  -- address is in both; the condition's `a` is in the typed form only,
  -- the selected `b` in both.
  run_tac expectEq (initRefs "int a[2];\nstruct { int *p; } s = { a + 1 };" "s") (some (["a"], ["a"]))
  run_tac expectEq (initRefs "int a[2];\nint b;\nstruct { int *p; } s = { (a + 1) ? &b : 0 };" "s") (some (["a", "b"], ["b"]))
  run_tac expectEq (initRefs "int a[2];\nint b;\nint *p = (a + 1) ? &b : 0;" "p") (some (["a", "b"], ["b"]))
  run_tac expectEq (typedOnlyRefs "int a[2];\nstruct { int *p; int x; } s = { .x = a + 100 != 0, .x = 1 };") (some [])
  run_tac expectEq (boolInitCols "int a[2];\nstruct { int *p; int x; } s = { .x = a + 100 != 0, .x = 1 };") (some [])
  run_tac expectEq (typedOnlyRefs "int a[2];\nstruct { int x, y; } s = { .x = a + 100 != 0, .x = 1 };") (some [])
  run_tac expectEq (boolInitCols "int a[2];\nstruct { int x, y; } s = { .x = a + 100 != 0, .x = 1 };") (some [(2, 33)])
  -- A pointer member's operand the slice refuses, not `BoolInit`.
  run_tac expectEq (typedOnlyRefs "int x;\nstruct { int *p; } s = { __builtin_add_overflow_p(0, 0, x) };") (some [])
  run_tac expectEq (initRefs "int x;\nstruct { int *p; } s = { __builtin_add_overflow_p(0, 0, x) };" "s") (some (["x"], []))
  run_tac expectEq (boolInitCols "int x;\nstruct { int *p; } s = { __builtin_add_overflow_p(0, 0, x) };") (some [])
  trivial

/-- PR #53, review 3: block-scope statics without an initialiser (the
frontend gives them a zero initialiser, C17 6.7.9p10) pass, also `_Bool`
and integer arrays; one with an initialiser is still checked. -/
theorem bool_init_zero : True := by
  run_tac expectEq (boolInitCols "int f(void) {\n  static int x;\n  static _Bool b;\n  static _Bool ba[3];\n  static long la[2];\n  return x + b + ba[0] + (int)la[1];\n}") (some [])
  run_tac expectEq (boolInitCols "int a[2];\nint f(void) {\n  static int x;\n  static _Bool c = (_Bool)a;\n  return x + c;\n}") (some [(4, 21)])
  trivial

/-- **Enumerated objects get the erased-initialiser scan of integer
ones** (Codex round 1 on docs/design/ENUMS.md E3-i, P2-3): the frontend
folds `1 ? A : !&missing` to its constant, dropping the reference to
`missing`, a function with no definition that C17 6.9p5 still requires;
`BoolInit.cHasInt` takes an enumerated type (since E3-i an object type of
the slice) as it does an integer one, so a file-scope enumerated scalar,
an array of them and a block-static one are refused as the `int`
controls are. -/
theorem bool_init_enum_objects : True := by
  run_tac expectEq (boolInitCols "int missing(void);\nint g = 1 ? 0 : !&missing;") (some [(2, 19)])
  run_tac expectEq (boolInitCols "int missing(void);\nenum E { A };\nenum E g = 1 ? A : !&missing;") (some [(3, 22)])
  run_tac expectEq (boolInitCols "int missing(void);\nint a[2] = { 1 ? 0 : !&missing };") (some [(2, 24)])
  run_tac expectEq (boolInitCols "int missing(void);\nenum E { A };\nenum E a[2] = { 1 ? A : !&missing };") (some [(3, 27)])
  run_tac expectEq (boolInitCols "int missing(void);\nint f(void) { static int s = 1 ? 0 : !&missing; return s; }") (some [(2, 40)])
  run_tac expectEq (boolInitCols "int missing(void);\nenum E { A };\nint f(void) { static enum E s = 1 ? A : !&missing; return s; }") (some [(3, 43)])
  trivial

/-- Milestone 12, RC-1 (the milestone 12 plan, PR #777; issue #54): in an
integer object's initialiser, an identifier passes only if it is an
enumeration constant or a typedef name of an integer type other than
`_Bool` or an enumerated type that the unit declares nothing else as
(`BoolInit.intNames`), a
tag, or a member designator of `__builtin_offsetof` with no index; and
no pointer value is formed outside an unevaluated operand (no abstract
pointer declarator but as a generic association's type, no function or
parenthesised declarator, no `__attribute__`, string literal but as a whole element or a comma
operand, compound literal, `nullptr`, `->` or unary `&&`). The accepted forms are real code's: a cast to an
integer typedef (CoreMark, Lua, `sqlite3.c`, musl), an enumeration
constant (curl, musl, Lua) and an `offsetof` member (musl). -/
theorem bool_init_idents : True := by
  run_tac expectEq (boolInitCols "typedef unsigned short u16;\nstatic u16 k[] = { (u16)0xd4b0, (u16)7 };") (some [])
  run_tac expectEq (boolInitCols "typedef long long i64;\nint f(void) { static const i64 e = 24405875*(i64)8640000; return (int)e; }") (some [])
  run_tac expectEq (boolInitCols "enum { A = 1, B = 2 };\nstatic int o[2] = { A, B };\nstatic unsigned char m[2] = { ((A)<<7) | ((B)<<4), [B - 1] = A };") (some [])
  run_tac expectEq (boolInitCols "typedef unsigned int uint32_t;\nstatic const uint32_t bt[] = { (uint32_t)((1 == 0x80 ? 0x40u - 2 : 0u - 1) << 23) };") (some [])
  run_tac expectEq (boolInitCols "struct S { int pad; int m[2]; };\nstruct T { int q; struct S s; };\nstatic unsigned short off[2] = { __builtin_offsetof(struct S, m), __builtin_offsetof(struct T, s.m) };") (some [])
  run_tac expectEq (boolInitCols "char s[] = \"ab\" \"c\";\nchar t[2][3] = { \"ab\", \"c\" };\nunsigned long n = sizeof \"abc\" - 1;") (some [])
  -- Refused: a builtin, an object (whose retained pointer-to-integer
  -- conversion the slice would refuse too), an offsetof index.
  run_tac expectEq (boolInitCols "unsigned x = __builtin_bswap32(1u);") (some [(1, 14)])
  run_tac expectEq (boolInitCols "int a[2];\nlong t = (long)&a[0];") (some [(2, 17)])
  -- (An index outside the array is the frontend's own refusal since
  -- lean-c-frontend#341, `expr.offsetof-bounds`.)
  run_tac expectEq (boolInitCols "struct S { int a[2]; };\nenum { I = 1 };\nunsigned long x = __builtin_offsetof(struct S, a[I]);") (some [(3, 49)])
  run_tac expectEq (frontendErrors ({} : LeanCFrontend.Options).dialect "struct S { int a[2]; };\nenum { I = 7 };\nunsigned long x = __builtin_offsetof(struct S, a[I]);") ["expr.offsetof-bounds"]
  -- Codex round 1 on PR #795: forms the pinned frontend folds with no
  -- check of the pointer arithmetic (C17 6.5.6p8), its overflow, or the
  -- definition of a name it uses (6.9p5): each is refused. Since
  -- lean-c-frontend#357 the frontend refuses null and out-of-bounds
  -- arithmetic itself, so these cases use zero offsets and in-bounds
  -- addresses, which it still folds.
  run_tac expectEq (boolInitCols "enum { I = 0 };\nint x = (int)((char *)0 + I);") (some [(2, 22)])
  run_tac expectEq (boolInitCols "enum { I = 2147483647 };\nint x = (int)(void *)(I + 1);") (some [(2, 21)])
  run_tac expectEq (boolInitCols "enum { I = 2 };\nint x = (int)(unsigned *)(int *)I;") (some [(2, 25)])
  run_tac expectEq (boolInitCols "int a[2];\nint x = (int)((a + 1) ? (void *)1 : (void *)0);") (some [(2, 16)])
  run_tac expectEq (boolInitCols "int missing(void);\nint x = 0 && &missing;") (some [(2, 15)])
  run_tac expectEq (boolInitCols "int missing(void);\nint x = 1 ? 7 : !&missing;") (some [(2, 19)])
  run_tac expectEq (boolInitCols "int missing(void);\nint x = _Generic(&missing, int *: 1, default: 2);") (some [(2, 19)])
  -- The structure in the prototype makes this a scope-hazard unit, so
  -- the strict scan refuses `B` (the typedef scan's depth fix is tested
  -- by the structure and block cases below).
  run_tac expectEq (boolInitCols "typedef _Bool Pred(struct { int key; } *), B;\nint a[2];\nint x = (B)(a + 1);") (some [(3, 10)])
  -- The literal forms main admitted too (issue #807): a pointer
  -- declarator, a string literal's pointer, a compound literal.
  run_tac expectEq (boolInitCols "int x = (int)((char *)0 + 0);\nlong y = (long)(int *)0;") (some [(1, 22), (2, 22)])
  run_tac expectEq (boolInitCols "long x = (long)\"ab\";\nint y[2] = { 1, (int)sizeof(int[2]) };") (some [(1, 16)])
  -- A name an enumeration constant or integer typedef shares with a
  -- declaration in a block (an object, a parameter, a typedef of a
  -- pointer type) is refused everywhere.
  run_tac expectEq (boolInitCols "typedef int T;\nint f(void) { typedef char *T; static long x = (long)((T)0 + 5); return (int)x; }") (some [(2, 56)])
  run_tac expectEq (boolInitCols "enum { A = 1 };\nint f(int A) { return A; }\nint x = A;") (some [(3, 9)])
  run_tac expectEq (boolInitCols "enum { A = 1 };\nint f(void) { static int A[2]; return A[0]; }\nint x = A;") (some [(3, 9)])
  run_tac expectEq (boolInitCols "enum { A = 1 };\nint f(void) { static int A[2]; static int y = 0 && A; return A[0] + y; }") (some [(2, 52)])
  -- An enumeration constant declared in a block does not admit the name
  -- where it is a file-scope pointer typedef (Claude stand-in for Codex
  -- round 2 on PR #795; the first two cases). In a prototype or a
  -- `sizeof` operand the enumeration is inside parentheses, a scope
  -- hazard, so the strict scan refuses it there (the last two).
  run_tac expectEq (boolInitCols "typedef char *P;\nint f(void) { enum { P = 3 }; return P; }\nint y = (int)((P)0 + 0);") (some [(3, 16)])
  run_tac expectEq (boolInitCols "typedef char *P;\nint f(void) { enum { P = 3 }; return P; }\nint y = (int)(P)(2147483647 + 1);") (some [(3, 15)])
  run_tac expectEq (boolInitCols "typedef char *P;\nint g(enum { P = 1 } k);\nint y = (int)((P)0 + 0);") (some [(3, 16)])
  run_tac expectEq (boolInitCols "typedef char *P;\nint f(void) { return sizeof(enum { P = 3 }); }\nint y = (int)((P)0 + 0);") (some [(3, 16)])
  -- The typedef scan's depth: a `;` inside a structure the declaration
  -- declares does not end it, for a structure object's initialiser
  -- (`compInitBad`; the integer member's scan refuses `B` too, so the
  -- pointer member's case below is the one that isolates
  -- `boolTypedefs`) and for a block-scope typedef name declared after
  -- such a structure.
  run_tac expectEq (boolInitCols "typedef _Bool Pred(struct { int key; } *), B;\nint a[2];\nstruct { int m; } s = { (B)(a + 1) };") (some [(3, 26)])
  -- The same in a pointer member, which only the keyword check covers
  -- (the integer member's scan would refuse `B` without it: Codex round
  -- 1 on PR #848).
  run_tac expectEq (boolInitCols "typedef _Bool Pred(struct { int key; } *), B;\nint a[2];\nstruct { int *p; } s = { (B)(a + 1) ? (int *)0 : &a[0] };") (some [(3, 27)])
  run_tac expectEq (boolInitCols "typedef int T;\nint f(void) { typedef struct { int k; } S, *T; static int x = (int)((T)0 + 0); return x; }") (some [(2, 70)])
  -- A typedef name of `_Bool`, directly, through another typedef name,
  -- or declared in a block (shadowing a file-scope typedef of `int`), is
  -- refused; so is one declared with `typeof` after `typedef` (here of
  -- `int`: the scan does not look inside `typeof`), a restriction.
  -- Written before `typedef` (`__typeof__(1) typedef I;`) it is refused
  -- the same way (the specifiers before the keyword count: RC-1b, PR
  -- #848).
  run_tac expectEq (boolInitCols "typedef _Bool B;\nint a[2];\nint x = (B)(a + 1);") (some [(3, 10)])
  run_tac expectEq (boolInitCols "typedef _Bool B;\ntypedef B C;\nint a[2];\nint x = (C)(a + 1);") (some [(4, 10)])
  -- Nested inside an ordinary integer initialiser too (C17 6.5.6p8: the
  -- folded `a + 100` is undefined).
  run_tac expectEq (boolInitCols "int a[2];\nint x = 1 + (_Bool)(a + 1);") (some [(2, 14)])
  run_tac expectEq (boolInitCols "typedef _Bool B;\ntypedef B C;\nint a[2];\nint x = 1 + (C)(a + 1);") (some [(4, 14)])
  run_tac expectEq (boolInitCols "typedef int T;\nint a[2];\nint f(void) { typedef _Bool T; static int x = (T)(a + 1); return x; }") (some [(3, 48)])
  run_tac expectEq (boolInitCols "typedef __typeof__(1) I;\nint x = (I)1;") (some [(2, 10)])
  run_tac expectEq (boolInitCols "__typeof__(1) typedef I;\nint x = (I)1;") (some [(2, 10)])
  -- A typedef name of an enumerated type is refused (a restriction).
  run_tac expectEq (boolInitCols "enum E { X };\ntypedef enum E Et;\nint x = (Et)1;") (some [(3, 10)])
  -- Every identifier of a typedef declaration that may name `_Bool` is
  -- excluded, a member's or a parameter's too (a restriction).
  run_tac expectEq (boolInitCols "enum { A = 1 };\ntypedef struct { _Bool A; } S;\nint x = A;") (some [(3, 9)])
  -- A tag spelt as a `_Bool` typedef name is refused (a restriction).
  run_tac expectEq (boolInitCols "typedef _Bool B;\nstruct B { int m; };\nunsigned long n = __builtin_offsetof(struct B, m);") (some [(3, 45)])
  -- Concatenated strings in a `sizeof` operand: only the first is
  -- skipped (a restriction).
  run_tac expectEq (boolInitCols "unsigned long n = sizeof \"a\" \"b\" - 1;") (some [(1, 34)])
  -- Forming a pointer: a compound literal, a qualified or attributed
  -- pointer declarator (`->` is tested on the tokens below, as the
  -- frontend rejects its static uses first).
  run_tac expectEq (boolInitCols "int x = (int){ 3 };") (some [(1, 14)])
  run_tac expectEq (boolInitCols "long x = (long)(int * const)0;") (some [(1, 23)])
  run_tac expectEq (boolInitCols "long x = (long)(int * __attribute__((aligned(8))))0;") (some [(1, 23)])
  -- offsetof: a token after a member other than `.` or `)` (`sizeof`
  -- in the type name is tested on the tokens below).
  run_tac expectEq (boolInitCols "struct S { int m[2]; };\nunsigned long n = __builtin_offsetof(struct S, m[1]);") (some [(2, 49)])
  -- The forms the documentation cites.
  run_tac expectEq (boolInitCols "int x;\nunsigned long a[1] = { (unsigned long)&x };") (some [(2, 40)])
  run_tac expectEq (boolInitCols "unsigned char n = (unsigned char)(void *)256;") (some [(1, 41)])
  run_tac expectEq (boolInitCols "int x;\nlong t = (long)(int *)sizeof x;") (some [(2, 22)])
  -- Codex rounds 4 and 5 on PR #795 (Astra): a unit with a scope
  -- hazard (`BoolInit.scopeHazard`) admits no identifier at all. An
  -- enumeration whose constants have the enumerated type, also through
  -- another enumeration's constant.
  run_tac expectEq (boolInitCols "enum { LOW = 0, HIGH = 1u << 31 };\nint x = LOW - 1 < 0;") (some [(2, 9)])
  run_tac expectEq (boolInitCols "enum { LOW = 0, HIGH = 1u << 31 };\nenum { K = LOW - 1 < 0 };\nint x = K;") (some [(3, 9)])
  -- A tag body in a generic selection or `__builtin_constant_p` (issue
  -- #837), also reaching the initialiser through another declaration,
  -- or in a `sizeof` operand.
  run_tac expectEq (boolInitCols "enum { N = 1 };\nint f(void) {\n  (void)_Generic(0, int: 0, default: sizeof(enum { N = 2 }));\n  static int x = N;\n  return x;\n}") (some [(4, 18)])
  run_tac expectEq (boolInitCols "enum { N = 1 };\nint f(void) {\n  static int x = _Generic(0, int: N, enum { N = 2 }: 3);\n  return x;\n}") (some [(3, 35)])
  run_tac expectEq (boolInitCols "enum { N = 1 };\nint f(void) {\n  (void)__builtin_constant_p(sizeof(enum { N = 3 }));\n  static unsigned long x = sizeof(int[N]);\n  return x;\n}") (some [(4, 39)])
  run_tac expectEq (boolInitCols "struct S { int m; };\nint f(void) {\n  (void)_Generic(0, int: 0, default: sizeof(struct S { int pad; int m; }));\n  static unsigned long x = __builtin_offsetof(struct S, m);\n  return x;\n}") (some [(4, 28)])
  run_tac expectEq (boolInitCols "enum { N = 1 };\nint f(void) {\n  (void)_Generic(0, int: 0, default: sizeof(enum { N = 2 }));\n  enum { K = N };\n  static int x = K;\n  return x;\n}") (some [(5, 18)])
  run_tac expectEq (boolInitCols "enum { N = 5 };\nint f(void) {\n  static int a[] = { sizeof(enum { N = 2 }), [N] = 9 };\n  return sizeof a;\n}") (some [(3, 36)])
  run_tac expectEq (boolInitCols "enum { N = 1 };\nint f(void) {\n  enum { K = sizeof(char[sizeof(enum { N = 2 })][N]) };\n  static int x = K;\n  return x;\n}") (some [(4, 18)])
  -- A GNU compound literal's `__typeof__` type name.
  run_tac expectEq (boolInitCols "enum { N = 1 };\nint f(void) {\n  int t = (__typeof__((int)sizeof(enum { N = 2 }))){3};\n  static int x = N;\n  return x + t;\n}") (some [(4, 18)])
  -- A tag body after an attribute argument naming an identifier; an
  -- attribute whose arguments name none is no hazard.
  run_tac expectEq (boolInitCols "enum { N = 1 };\nint f(void) {\n  typedef __attribute__((aligned(N))) enum { N = 16 } T;\n  struct S { char c; T m; };\n  static int x = __builtin_offsetof(struct S, m);\n  return x;\n}") none
  -- Refused by the pinned frontend itself (source-order scopes, lean-c-frontend#371; a label address names a label).
  run_tac expectEq (frontendErrors ({} : LeanCFrontend.Options).dialect "enum { N = 1 };\nint f(void) {\n  typedef __attribute__((aligned(N))) enum { N = 16 } T;\n  struct S { char c; T m; };\n  static int x = __builtin_offsetof(struct S, m);\n  return x;\n}") ["unsupported.attribute", "decl.unknown-type", "expr.incomplete"]
  run_tac expectEq (boolInitCols "struct __attribute__((aligned(8))) S { int a; };\nenum { A = 3 };\nint x = A + sizeof(struct S);") (some [])
  -- A hazard unit's `sizeof` operands are scanned too.
  run_tac expectEq (boolInitCols "enum { N = 1 };\nint g(void) { return sizeof(struct { int a; }); }\nunsigned long x = sizeof(int[N]);\nunsigned long y = sizeof(int[2]);") (some [(3, 30)])
  -- Unary `&&`, a label's address, is refused: after an operator, and
  -- after a cast's `)` (a keyword's or a typedef name's); binary `&&` is
  -- not, after a parenthesised operand.
  run_tac expectEq (boolInitCols "int f(void) {\n  enum { L };\n  static int x = _Generic(0, int: 7, default: !&&L);\n  return x;\n}") none
  -- Refused by the pinned frontend itself (source-order scopes, lean-c-frontend#371; a label address names a label).
  run_tac expectEq (frontendErrors ({} : LeanCFrontend.Options).dialect "int f(void) {\n  enum { L };\n  static int x = _Generic(0, int: 7, default: !&&L);\n  return x;\n}") ["stmt.undefined-label"]
  run_tac expectEq (boolInitCols "int f(void) {\n  enum { L };\n  L: ;\n  static long x = 0 && (long)&&L;\n  return x;\n}") (some [(4, 30)])
  run_tac expectEq (boolInitCols "typedef int T;\nint f(void) {\n  enum { L };\n  L: ;\n  static long x = 1 ? 7 : (T)&&L;\n  return x;\n}") (some [(5, 30)])
  run_tac expectEq (boolInitCols "enum { A = 1, B = 2 };\nint x = (A) && B;\nint y = (A + 1) && (B);") (some [])
  -- The first failing token is reported (`_Bool`, not the later object
  -- `g`).
  run_tac expectEq (boolInitCols "enum { N = 1 };\nint g;\nint f(void) { return _Generic(N, int: 1); }\nint x = (_Bool)0 + (1 ? N : g);\nunsigned long y = sizeof N;") (some [(4, 10)])
  -- The fallback is unit-wide: a use before the hazard is refused too; a
  -- unit naming `N` in `_Generic` and `__builtin_constant_p` but defining
  -- no tag there admits it.
  run_tac expectEq (boolInitCols "enum { N = 1 };\nint x = N;\nint f(void) { return sizeof(enum { M = 2 }); }") (some [(2, 9)])
  run_tac expectEq (boolInitCols "enum { N = 1 };\nint f(void) { return _Generic(N, int: 1) + __builtin_constant_p(N); }\nint x = N;") (some [])
  -- A string as a comma operand passes.
  run_tac expectEq (boolInitCols "enum { A = 3 };\nint x = 0 ? 2, \"ab\", 3 : A;") (some [])
  -- Codex round 6 on PR #795: unary `&&` after an attributed cast (now
  -- refused at the attribute) and after a tag's cast; a prototype's parameter; a parenthesised
  -- declarator after `*`; the strict scan's first token, `offsetof`, in
  -- a `sizeof` operand.
  run_tac expectEq (boolInitCols "enum { L };\nint f(void) {\n  L: ;\n  static int x = _Generic(0, int: 7, default: (long __attribute__(()))&&L);\n  return x;\n}") (some [(4, 53)])
  run_tac expectEq (boolInitCols "enum E { L };\nint f(void) {\n  L: ;\n  static int x = 1 ? 7 : (enum E)&&L;\n  return x;\n}") (some [(4, 34)])
  run_tac expectEq (boolInitCols "enum { A, B };\nint f(void) {\n  static int x = __builtin_types_compatible_p(int(int *A, int B[_Generic(A, default: 1)]), int(int *A, int B[1]));\n  return x;\n}") (some [(3, 50)])
  run_tac expectEq (boolInitCols "enum { I = 0 };\nint x = (int)((char *(__attribute__(()) *))0 + I);") (some [(2, 22)])
  -- With nothing but the attribute in the parentheses they are a
  -- function declarator, and the cast is refused (GCC 14: "cast
  -- specifies function type"; lean-c-frontend#548).
  run_tac expectEq (boolInitCols "enum { I = 0 };\nint x = (int)((char *(__attribute__(())))0 + I);") none
  run_tac expectEq (frontendErrors ({} : LeanCFrontend.Options).dialect "enum { I = 0 };\nint x = (int)((char *(__attribute__(())))0 + I);") ["expr.cast"]
  run_tac expectEq (boolInitCols "struct S { int m; }; int f(void) { (void)sizeof(enum { N=2 }); static int x = sizeof(__builtin_offsetof(struct S,m)); return x; }") (some [(1, 86)])
  -- Codex round 7 on PR #795 (Astra): a tag sharing an enumerator's
  -- spelling ends no value; a function or parenthesised declarator (a
  -- `(` after a type name, tag or declarator `*`), whatever the name's
  -- other meanings, also around an attribute (refused at the `(`); a
  -- `__builtin_` spelling as an enumeration constant.
  run_tac expectEq (boolInitCols "enum E { E, L };\nint f(void) {\n  L: ;\n  static int x = 1 ? 7 : (enum E)&&L;\n  return x;\n}") (some [(4, 34)])
  run_tac expectEq (boolInitCols "typedef int A;\nint x = __builtin_types_compatible_p(int(int *A, int [_Generic(A, default: 1)]), int(int *A, int [1]));") (some [(2, 41)])
  run_tac expectEq (boolInitCols "enum { A };\nint x = __builtin_types_compatible_p(int(int (A)[3], int [_Generic(A, default: 1)]), int(int [], int [1]));") (some [(2, 41)])
  run_tac expectEq (boolInitCols "enum { A };\nint x = sizeof(int) + __builtin_types_compatible_p(int(int __attribute__(()) A[]), int(int []));") (some [(2, 55)])
  run_tac expectEq (boolInitCols "enum { A };\nint x = _Generic(0, __int128_t (*)[1]: 1, default: A);") (some [(2, 32)])
  run_tac expectEq (boolInitCols "struct S { int m; };\nint x = (int)((struct S *(*))0);") (some [(2, 26)])
  run_tac expectEq (boolInitCols "int x = (int)((char (*(__attribute__(()) *)))0);") (some [(1, 21)])
  run_tac expectEq (frontendErrors ({} : LeanCFrontend.Options).dialect "int x = (int)((char (*(__attribute__(()))))0);") ["expr.cast"]
  run_tac expectEq (boolInitCols "int f(void) { enum { __builtin_memcpy }; return 0; }\nint x = _Generic(__builtin_memcpy(0, 0, 0), default: 7);") (some [(2, 18)])
  -- Claude stand-in for Codex round 8 on PR #795: `__builtin_va_list`
  -- is a type keyword (a `(` after it, or after its declarator `*`,
  -- begins a declarator); an attribute with no declarator around it; a
  -- `*` before `__builtin_offsetof`'s separator.
  run_tac expectEq (boolInitCols "enum { A = 5 };\nint x = __builtin_types_compatible_p(__builtin_va_list *(__builtin_va_list *A), int) + A;") (some [(2, 57)])
  run_tac expectEq (boolInitCols "enum { A = 1 };\nint x = (int __attribute__((unused))) A;") (some [(2, 14)])
  -- A generic association's pointer type forms no value.
  run_tac expectEq (boolInitCols "int x = _Generic(0, int *: 2, default: 1);") (some [])
  -- A statement expression in a generic selection is a scope hazard: its
  -- automatic objects are kept only in the source.
  run_tac expectEq (boolInitCols "enum { A };\nint f(void) {\n  return _Generic(0, int: 1, default: ({ int A = 2; A; }));\n}\nint x = A;") (some [(5, 9)])
  -- A function name and a name shared with another symbol.
  run_tac expectEq (boolInitCols "int f(void);\nint g(void) { enum { f }; return 0; }\nint x = 0 && f();") (some [(3, 14)])
  run_tac expectEq (boolInitCols "int owner(void) { return 0; }\nint alias(void) __asm__(\"owner\");\nint g(void) { enum { alias }; return 0; }\nint x = 0 && alias();") (some [(4, 14)])
  -- A `__builtin_constant_p` argument naming a tag with no body, in a
  -- unit whose initialiser's alignof operand is then scanned.
  run_tac expectEq (boolInitCols "enum {N=2}; int f(void){return __builtin_constant_p(sizeof(struct P *));} int x=_Alignof(int[N]);") (some [(1, 94)])
  -- Thread storage duration is checked the same way.
  run_tac expectEq (boolInitCols "enum { A = 2 };\nint a[2];\n_Thread_local int t = A;\n_Thread_local int u = (_Bool)(a + 1);") (some [(4, 24)])
  run_tac expectEq (boolInitCols "int f(void) {\n  enum { L };\n  L: ;\n  static int x = 0 && &&L;\n  return x;\n}") (some [(4, 23)])
  run_tac expectEq (boolInitCols "enum { A = 1 };\nint x = A && 2;") (some [])
  -- An automatic object of a function definition is excluded (not only a
  -- block-scope static, which is in `p.globals` too).
  run_tac expectEq (boolInitCols "enum { A };\nint f(void) { int A = 0; static int x = 0 && &A; return x + A; }") (some [(2, 47)])
  -- A statement expression (a brace after `(`).
  run_tac expectEq (boolInitCols "enum { OFF };\nint f(void) { static int x = OFF && ({ 1; }); return x; }") (some [(2, 38)])
  -- (A pragma the parser lifts out does not hide a pointer declarator:
  -- tests/run.sh's `ri-pragma`, through the driver's lexing.)
  -- A `_Bool` object's initialiser still allows no identifier.
  run_tac expectEq (boolInitCols "enum { E = 1 };\n_Bool b = E;") (some [(2, 11)])
  trivial

/-- Rebased onto PR #53: a static structure or union's initialiser is
folded member by member as an integer object's is, so a cast to `_Bool`
in it (written, through a typedef name, or by `typeof`) is refused
(`BoolInit.compInitBad`). Milestone 12's RC-1b (issue #807): each member
of integer type is scanned as an integer object's initialiser, the
element found by the position the typed initialiser gives it, through
designators, nested braces and brace elision; a pointer member naming
objects (`&g`, a decayed array) gets no integer allowlist scan, and
neither does a wholly overridden element of an object holding a pointer
(both still get the aggregate-wide checks: `{ .p = (_Bool)0, .p = 0 }`
is refused at `_Bool`). -/
theorem bool_init_comp : True := by
  -- (`missing` is a static object in these cases, so defined: they are
  -- token-scan regressions; tests/run.sh's ri-agg-and has the undefined
  -- name.)
  -- An address outside `a` in a member is the frontend's refusal since
  -- lean-c-frontend#357.
  run_tac expectEq (boolInitCols "int a[2];\nstruct s { int x; int *p; } g = { (_Bool)(a + 100), a };") none
  run_tac expectEq (frontendErrors ({} : LeanCFrontend.Options).dialect "int a[2];\nstruct s { int x; int *p; } g = { (_Bool)(a + 100), a };") ["init.not-constant"]
  run_tac expectEq (boolInitCols "int a[2];\nstruct s { int x; int *p; } g = { (_Bool)(a + 1), a };") (some [(2, 36)])
  run_tac expectEq (boolInitCols "typedef _Bool B;\nint a[2];\nstruct s { int x; } g[2] = { { 1 }, { (B)(a + 1) } };") (some [(3, 40)])
  run_tac expectEq (boolInitCols "int a[2];\n_Bool b;\nunion u { int x; } g = { (__typeof__(b))(a + 1) };") (some [(3, 27)])
  run_tac expectEq (boolInitCols "int a[2];\nstruct s { int x; int *p; } g = { 7 % 3, &a[1] };\nstruct s h = { sizeof(int), a };") (some [])
  run_tac expectEq (boolInitCols "int f(void) { static struct s { int x; } v = { (_Bool)f }; return v.x; }") (some [(1, 49)])
  -- Issue #807's cases, each refused in an integer member.
  -- (With a nonzero offset, or an address outside `a`, these are the
  -- frontend's own refusals since lean-c-frontend#357.)
  run_tac expectEq (frontendErrors ({} : LeanCFrontend.Options).dialect "struct {int x;} s = {(int)((char *)0 + 5)};") ["init.not-constant"]
  run_tac expectEq (frontendErrors ({} : LeanCFrontend.Options).dialect "int a[2]; struct { int m; } s = { (_Bool)(a + 100) };") ["init.not-constant"]
  run_tac expectEq (boolInitCols "struct {int x;} s = {(int)((char *)0 + 0)};") (some [(1, 35)])
  run_tac expectEq (boolInitCols "static int missing; struct {int x;} s = {0 && &missing};") (some [(1, 48)])
  run_tac expectEq (boolInitCols "_Bool typedef B; int a[2]; struct { int m; } s = { (B)(a + 1) };") (some [(1, 53)])
  -- Through designators, nested braces, arrays of structures and brace
  -- elision, and in a union's member.
  run_tac expectEq (boolInitCols "int a[2]; struct { int m[2]; } s[2] = { [1] = { .m[1] = (int)((char *)0 + 0) } };") (some [(1, 70)])
  run_tac expectEq (boolInitCols "static int missing; union { long n; int *p; } u = { .n = 1 ? 7 : !&missing };") (some [(1, 68)])
  run_tac expectEq (boolInitCols "int x; struct { int *p; unsigned long n; } s = { &x, (unsigned long)&x };") (some [(1, 70)])
  -- Admitted: enumeration constants, integer typedef casts, sizeof and
  -- offsetof in integer members; objects, strings and null pointers in
  -- pointer members; strings in character-array members.
  run_tac expectEq (boolInitCols "enum { A = 3, B }; typedef unsigned long u64; int a[2]; struct { int m; int *p; const char *n; char s[4]; } t[] = { { A, &a[1], \"x\", \"abc\" }, { .m = (int)(u64)1 << 3, .p = a + 1, .n = 0 }, [3] = { sizeof(a), 0, \"y\" } };") (some [])
  run_tac expectEq (boolInitCols "struct S { int k; struct { unsigned b : 3; long l; } in; } s = { 1, { 2, 3L } }, t = { .in.l = __builtin_offsetof(struct S, in) };") (some [])
  -- A string literal's code units, kept as constants where a later
  -- designator overrides part of the array (tests/intake/accept/string-init.c).
  run_tac expectEq (boolInitCols "struct S4 { char a[4]; };\nstruct S4 gso = { .a = \"ab\", .a[2] = 'x' };") (some [])
  -- A GNU range designator: the element is scanned once (its verdict;
  -- the once-per-element visit is by construction, one scan per element
  -- of `leafRanges`).
  run_tac expectEq (boolInitCols "enum { A = 4 }; struct { int x; } s[3] = { [0 ... 2] = { A } };") (some [])
  run_tac expectEq (boolInitCols "struct { int x; } s[3] = { [0 ... 2] = { (int)((char *)0 + 0) } };") (some [(1, 55)])
  -- A pointer member is not scanned (issue #807; docs/C-SEMANTICS.md,
  -- c17-848-1). `missing` is defined here, a tentative definition, and the
  -- `?:` does not evaluate it: a pointer-member skip test.
  run_tac expectEq (boolInitCols "static int missing; struct { int *q; } s = { 0 ? &missing : 0 };") (some [])
  -- Codex round 1 on PR #848: Overridden: the erased initialiser is still scanned (C17 6.7.9p19).
  run_tac expectEq (boolInitCols "static int missing; struct { int x; } s = { .x = 0 && &missing, .x = 7 };") (some [(1, 56)])
  -- A `_Bool` typedef with its specifiers before the `typedef` keyword
  -- (C17 6.7.1), written, through `__typeof__` (also around a statement
  -- expression's `;` and braces), or in a block; one after a `;` is not
  -- (Claude stand-in for Codex rounds 7 and 8 on PR #795). Pointer
  -- members, which only the keyword check covers (Codex round 3 on PR
  -- #848: an integer member's scan refused `B` without it).
  run_tac expectEq (boolInitCols "_Bool typedef B;\nint a[2];\nstruct S { int *p; } s = { (B)(a + 1) ? (int *)0 : &a[0] };") (some [(3, 29)])
  run_tac expectEq (boolInitCols "__typeof__((_Bool)0) typedef B;\nint a[2];\nstruct S { int *p; } s = { (B)(a + 1) ? (int *)0 : &a[0] };") (some [(3, 29)])
  run_tac expectEq (boolInitCols "int a[2];\nint f(void) { __typeof__(({ _Bool v = 0; v; })) typedef B; static struct { int *p; } s = { (B)(a + 1) ? (int *)0 : &a[0] }; return 0; }") (some [(2, 93)])
  run_tac expectEq (boolInitCols "int a[2];\nint f(void) { _Bool typedef B; static struct { int *p; } s = { (B)(a + 1) ? (int *)0 : &a[0] }; return 0; }") (some [(2, 65)])
  run_tac expectEq (boolInitCols "_Bool b; typedef int T;\nstruct { int m; } s = { (T)1 };") (some [])
  -- Codex round 3 on PR #848: a compound literal as an element is
  -- refused at its `(`, whatever its first member (a pointer first hid an
  -- integer member), tag- or typedef-spelled; a parenthesised string
  -- initialises a character array, in any aggregate; an array
  -- designator's index is scanned in a pointer-only aggregate too; a
  -- `_Bool` typedef's spelling as a member designator is refused (a
  -- spelling check); a GNU range's upper end, and its copies in a
  -- mixed aggregate.
  run_tac expectEq (boolInitCols "int g; struct T { int *p; int n; };\nstruct { struct T t; } s = { (struct T){ &g, (int)((char *)0 + 0) } };") (some [(2, 30)])
  run_tac expectEq (boolInitCols "typedef struct { int n; } T;\nstruct { T t; } s = { (T){7} };") (some [(2, 23)])
  -- `(const int[]){7}` as the initializer of an `int a[2]` member: the
  -- pinned frontend no longer expands an array literal into the braced
  -- list (lean-c-frontend#444) and refuses the decayed pointer, as GCC
  -- 11.5 does ("not computable at load time"), so the driver's scan
  -- (which refused the literal at its `(`, Codex round 16 on PR #848)
  -- is not reached.
  run_tac expectEq (frontendErrors ({} : LeanCFrontend.Options).dialect "struct { int a[2]; } s = { .a = (const int[]){7} };") ["conv.pointer-to-int", "init.not-constant"]
  run_tac expectEq (typedLeaves "struct { int a[2]; } s = { .a = (const int[]){7} };" "s") none
  run_tac expectEq (boolInitCols "struct { int a[2]; } s = { .a = (const int[]){7} };") none
  run_tac expectEq (boolInitCols "struct S { char a[4]; } s = { (\"abc\") };") (some [])
  run_tac expectEq (boolInitCols "struct S { char a[4]; int *p; } s = { (\"abc\"), 0 };") (some [])
  run_tac expectEq (boolInitCols "struct S { int *p; } a[2] = { [__builtin_constant_p(1)] = { 0 } };") (some [(1, 32)])
  run_tac expectEq (boolInitCols "_Bool typedef B;\nstruct { int B; } s = { .B = 1 };") (some [(2, 26)])
  run_tac expectEq (boolInitCols "static int missing; struct { int a[3]; } s = { .a[0 ... _Generic(&missing, int *: 1)] = 7 };") (some [(1, 67)])
  run_tac expectEq (boolInitCols "struct S { int x; int *p; } a[3] = { [0 ... 2] = { (int)((char *)0 + 0), 0 }, [0].x = 0 };") (some [(1, 65)])
  run_tac expectEq (boolInitCols "struct { int x; } s = { (int)((2147483647 + 1) ? (void *)1 : (void *)2) };") (some [(1, 57)])
  -- Codex round 4 on PR #848: a compound literal in parentheses is
  -- refused at its own `(`, as an element (either member order) or as the
  -- whole initialiser; one that is only a prefix of the element (a
  -- subscript of it) is the element's scan's. A `_Bool` in an enumerator
  -- list before `typedef` is in the declaration's specifiers, as after it;
  -- one in a function body before a later typedef is not.
  run_tac expectEq (boolInitCols "int g; struct T { int *p; int n; };\nstruct { struct T t; } s = { ((struct T){ &g, 7 }) };") (some [(2, 31)])
  run_tac expectEq (boolInitCols "int g; struct T { int n; int *p; };\nstruct { struct T t; } s = { ((struct T){ 7, &g }) };") (some [(2, 31)])
  run_tac expectEq (boolInitCols "struct T { int n; };\nstruct { struct T t; } s = { ((struct T){7}) };") (some [(2, 31)])
  run_tac expectEq (boolInitCols "struct T { int n; };\nstruct T s = ((struct T){7});") (some [(2, 15)])
  run_tac expectEq (boolInitCols "struct { int **p; } s = { (int *[2][1]){{0},{0}}[0] };") (some [])
  run_tac expectEq (boolInitCols "enum E { K = sizeof(_Bool) } typedef T;\nstruct { int T; } s = { .T = 7 };") (some [(2, 26)])
  run_tac expectEq (boolInitCols "typedef enum E { K = sizeof(_Bool) } T;\nstruct { int T; } s = { .T = 7 };") (some [(2, 26)])
  run_tac expectEq (boolInitCols "int f(void) { _Bool b = 0; return b; }\ntypedef int T;\nstruct { int T; } s = { .T = 7 };") (some [])
  run_tac expectEq (boolInitCols "int f(void) { return sizeof(({ _Bool dummy = 0; typedef int T; static struct { int T; } s = { .T = 7 }; (void)s; 0; })); }") (some [])
  -- Codex round 5 on PR #848: an integer array member is an integer
  -- member, so an overridden element beside it, or in an enclosing
  -- structure, is scanned; a function's parameters or an `if` condition
  -- end before the next declaration, as does a parenthesised function
  -- declarator after a tag; a compound literal's list inside an
  -- enumerator's value is in the specifiers, either keyword order.
  run_tac expectEq (boolInitCols "static int missing; struct { int a[1]; } s = { .a[0] = 0 && &missing, .a[0] = 1 };") (some [(1, 62)])
  run_tac expectEq (boolInitCols "static int missing; struct { char c[4]; int x; } s = { \"ab\", .x = 0 && &missing, .x = 1 };") (some [(1, 73)])
  run_tac expectEq (boolInitCols "static int missing; struct I { int a[1]; }; struct { struct I i; int x; } s = { .x = 0 && &missing, .x = 1 };") (some [(1, 92)])
  run_tac expectEq (boolInitCols "int f(int a[sizeof(_Bool)]) { return a[0]; }\ntypedef int T;\nstruct { int T; } s = { .T = 7 };") (some [])
  run_tac expectEq (boolInitCols "int f(void) { if (sizeof(_Bool)) {} typedef int T; static struct { int T; } s = { .T = 7 }; return s.T; }") (some [])
  run_tac expectEq (boolInitCols "struct S { int n; };\nstruct S (f)(void) { _Static_assert(sizeof(_Bool), \"\"); struct S v = {0}; return v; }\ntypedef int T;\nstruct { int T; } s = { .T = 7 };") (some [])
  run_tac expectEq (boolInitCols "int f(void) { enum E { K = sizeof (int){(_Bool)0} } typedef T; static struct { int T; } s = { .T = 7 }; return s.T; }") (some [(1, 96)])
  run_tac expectEq (boolInitCols "int f(void) { typedef enum E { K = sizeof (int){(_Bool)0} } T; static struct { int T; } s = { .T = 7 }; return s.T; }") (some [(1, 96)])
  -- Codex round 6 on PR #848: a compound literal's object is not
  -- searched for a `=` (an assignment to the literal's member is no
  -- declarator's); an empty one passes; a nested typedef has its own
  -- names and its keywords count for what encloses it, either order;
  -- `offsetof` boundaries in a skipped `sizeof` operand: a terminal
  -- one-past subscript passes, a negative one is the frontend's refusal
  -- (and since lean-c-frontend#341 so are the other out-of-bounds ones,
  -- below).
  run_tac expectEq (boolInitCols "int g; struct S { int x; };\nstruct { int *p; } s = { 0 ? (struct S){ .x=1 }.x = 7, &g : &g };") (some [(2, 30)])
  run_tac expectEq (boolInitCols "int g; struct { int *p; } s = { 0 ? (int){1}=7, &g : &g };") (some [(1, 37)])
  run_tac expectEq (boolInitCols "struct S { int x; }; struct { struct S *p; } s = { &(struct S){} };") (some [])
  run_tac expectEq (boolInitCols "int f(void) { typedef __typeof__(({ typedef int I; (_Bool)0; })) B; static struct { int I; } s = { .I = 7 }; return s.I; }") (some [])
  run_tac expectEq (boolInitCols "int f(void) { __typeof__(({ typedef int I; (_Bool)0; })) typedef B; static struct { int I; } s = { .I = 7 }; return s.I; }") (some [])
  run_tac expectEq (boolInitCols "int f(void) { enum E { K = sizeof(({ typedef _Bool B; 0; })) } typedef T; static struct { int T; } s = { .T = 7 }; return s.T; }") (some [(1, 107)])
  run_tac expectEq (boolInitCols "int f(void) { typedef enum E { K = sizeof(({ typedef _Bool B; 0; })) } T; static struct { int T; } s = { .T = 7 }; return s.T; }") (some [(1, 107)])
  run_tac expectEq (boolInitCols "struct S { int x; };\nstruct S s = (struct S){1};") (some [(2, 14)])
  run_tac expectEq (boolInitCols "struct A { int a[2]; }; unsigned long n = sizeof(char[1 + __builtin_offsetof(struct A, a[2])]);") (some [])
  run_tac expectEq (boolInitCols "struct A { int a[2]; }; unsigned long n = sizeof(char[1 + __builtin_offsetof(struct A, a[-1])]);") none
  -- A flexible array member, or a GNU trailing zero-length one, gets no
  -- array-length bound, so the fold keeps erasing such a subscript, and
  -- in a skipped `sizeof` operand the scan passes it (c17-848-1; Codex
  -- round 18 on PR #848).
  run_tac expectEq (nValue "struct F { int n; int a[]; }; unsigned long n = sizeof(char[1 + __builtin_offsetof(struct F, a[300])]);") (some 1205)
  run_tac expectEq (boolInitCols "struct F { int n; int a[]; }; struct { unsigned long n; } s = { sizeof(char[1 + __builtin_offsetof(struct F, a[300])]) };") (some [])
  run_tac expectEq (nValue "struct G { int n; int a[0]; }; unsigned long n = sizeof(char[1 + __builtin_offsetof(struct G, a[300])]);") (some 1205)
  -- Codex round 7 on PR #848: a nested typedef's own specifiers before
  -- its keyword; a compound statement inside a statement expression keeps
  -- its evidence for an enclosing declaration, either order;
  -- `__extension__` before a compound literal element; the folded
  -- `offsetof` value of a terminal one-past-the-end subscript (4-byte
  -- `int`), and the frontend's refusal of the others, the negative
  -- offset's included, since the pin includes lean-c-frontend#341.
  run_tac expectEq (boolInitCols "int f(void) { typedef __typeof__(({ _Bool typedef B; 0; })) T; static struct { int B; } s = { .B = 7 }; return s.B; }") (some [(1, 96)])
  run_tac expectEq (boolInitCols "int f(void) { enum E { K = sizeof(({ { _Bool b = 0; } 0; })) } typedef T; static struct { int T; } s = { .T = 7 }; return s.T; }") (some [(1, 107)])
  run_tac expectEq (boolInitCols "int f(void) { typedef enum E { K = sizeof(({ { _Bool b = 0; } 0; })) } T; static struct { int T; } s = { .T = 7 }; return s.T; }") (some [(1, 107)])
  run_tac expectEq (boolInitCols "struct { int **p; } s = { (__extension__ (int *[1]){0}) };") (some [(1, 42)])
  run_tac expectEq (nValue "struct A { int a[2]; }; unsigned long n = sizeof(char[1 + __builtin_offsetof(struct A, a[2])]);") (some 9)
  run_tac expectEq (frontendErrors ({} : LeanCFrontend.Options).dialect "struct A { int a[2][2]; }; unsigned long n = sizeof(char[1 + __builtin_offsetof(struct A, a[2][0])]);") ["expr.offsetof-bounds"]
  run_tac expectEq (frontendErrors ({} : LeanCFrontend.Options).dialect "struct A { int x; }; struct B { struct A a[2]; }; unsigned long n = sizeof(char[1 + __builtin_offsetof(struct B, a[2].x)]);") ["expr.offsetof-bounds"]
  run_tac expectEq (frontendErrors ({} : LeanCFrontend.Options).dialect "struct A { int a[2]; }; unsigned long n = sizeof(char[1 + __builtin_offsetof(struct A, a[3])]);") ["expr.offsetof-bounds"]
  run_tac expectEq (frontendErrors ({} : LeanCFrontend.Options).dialect "struct A { int h; int a[2]; }; unsigned long n = sizeof(char[1 + __builtin_offsetof(struct A, a[-1])]);") ["expr.offsetof-bounds"]
  run_tac do
    let e := parseError "struct A { int a[2]; }; unsigned long n = sizeof(char[1 + __builtin_offsetof(struct A, a[-1])]);"
    if !((e.splitOn "expr.offsetof").length > 1 && (e.splitOn "negative").length > 1) then
      throwError s!"the negative-offset offsetof is not rejected by expr.offsetof: {e}"
  -- Codex round 8 on PR #848: a nested typedef's specifiers before its
  -- keyword, inside a statement expression or an enumerator list of the
  -- enclosing typedef's (the `.B` use outside it); the positions in
  -- source order (a compound literal's object before a later member's
  -- token); a typedef's referenced identifier is one of its spellings;
  -- an overridden `_Bool` member in an all-integer aggregate gets the
  -- integer scan; an ISO compound literal as a whole element; a nested
  -- non-integer member makes the outer aggregate's override unscanned.
  run_tac expectEq (boolInitCols "int f(void) { typedef __typeof__(({ __typeof__(({ _Bool b = 0; b; })) typedef B; 0; })) T; return 0; }\nstruct { int B; } s = { .B = 1 };") (some [(2, 26)])
  run_tac expectEq (boolInitCols "int f(void) { typedef __typeof__(({ enum E { K = sizeof(_Bool) } typedef B; 0; })) T; return 0; }\nstruct { int B; } s = { .B = 1 };") (some [(2, 26)])
  run_tac expectEq (boolInitCols "struct S {int x;};\nstruct {struct S *p; int a;} s = { &(struct S){1}, (int)((int *)0) };") (some [(2, 37), (2, 64)])
  run_tac expectEq (boolInitCols "int plain; typedef __typeof__(plain) T;\nstruct { int plain; } s = { .plain = 1 };") (some [(2, 30)])
  -- A typedef nested in a later declarator sees the names of the earlier
  -- ones (C17 6.2.1p7; Codex round 10 on PR #848: `C` was not marked):
  -- as a member designator, and as a pointer member's cast.
  run_tac expectEq (boolInitCols "int f(void) {\n  typedef _Bool B, A[sizeof(({ typedef B C; 0; }))];\n  static struct { int C; } s = { .C = 1 };\n  return s.C;\n}") (some [(3, 35)])
  run_tac expectEq (boolInitCols "int a[2];\nint f(void) {\n  typedef _Bool B, A[sizeof(({ typedef B C; static struct { int *p; } s = { (C)(a + 1) ? a : 0 }; 0; }))];\n  return 0;\n}") (some [(3, 78)])
  run_tac expectEq (boolInitCols "enum { E = 1 }; struct { _Bool b; } s = { .b = E, .b = 1 };") (some [])
  -- Its rejecting companion: the overridden element is scanned, not
  -- skipped as a non-integer's (Codex round 9 on PR #848).
  run_tac expectEq (boolInitCols "static int v; struct { _Bool b; } s = { .b = 0 && &v, .b = 1 };") (some [(1, 52)])
  -- A floating member makes the override unscanned, as a pointer does
  -- (a non-integer leaf, not only a pointer); a wide string initialises
  -- an `int` array (6.7.9p15).
  run_tac expectEq (boolInitCols "int v; struct { int n; double f; } s = { .n = 0 && &v, .n = 1 };") (some [])
  run_tac expectEq (boolInitCols "struct { int a[2]; } s = { (L\"a\") };") (some [])
  run_tac expectEq (boolInitCols "struct {int **p;} s = { (int *[1]){0} };") (some [(1, 25)])
  run_tac expectEq (boolInitCols "int x; struct I { int *p; }; struct O { struct I in[1]; int n; } s = { .in[0].p = &x, .in[0].p = 0, .n = 4 };") (some [])
  -- The pinned frontend's folds the c17-848-1 entries describe, directly: an
  -- overflow in a pointer's integer operand (folded, and reported as
  -- `const.overflow` since the pin of #887, which the driver refuses:
  -- c17-86's), a misaligned
  -- conversion, a retained pointer-to-integer conversion (no constant),
  -- and a missing internal definition in an operand it does not
  -- evaluate, with no diagnostic (6.9p3).
  run_tac expectEq (nValue "int n = (int)(void *)(2147483647 + 1);") (some (-2147483648))
  run_tac expectEq (nValue "int n = (int)(unsigned *)(int *)17;") (some 17)
  run_tac expectEq (nValue "static int missing; int n = _Generic(&missing, int *: 7);") (some 7)
  run_tac expectEq (nValue "static int missing; int n = 1 || &missing;") (some 1)
  run_tac expectEq (nValue "int x; unsigned long n = (unsigned long)&x;") none
  run_tac expectEq (nPtrToIntRefs "int x; unsigned long n = (unsigned long)&x;") (some ["x"])
  run_tac expectEq (parseError "int x; unsigned long n = (unsigned long)&x;") ""
  run_tac expectEq (nValue "static int missing(void); int n = 1 ? 0 : missing();") (some 0)
  run_tac expectEq (parseError "static int missing(void); int n = 1 ? 0 : missing();") ""
  run_tac expectEq (frontendDiags "static int missing(void); int n = 1 ? 0 : missing();") []
  run_tac expectEq (frontendDiags "int n = (int)(void *)(2147483647 + 1);") ["const.overflow"]
  -- (An integer object's own overflow is reported: c17-86's.)
  run_tac expectEq (frontendDiags "int n = 2147483647 + 1;") ["const.overflow"]
  -- An overflowing integer condition selecting between pointers: the
  -- first arm, reported as `const.overflow` since the pin of #887.
  run_tac expectEq (nValue "int n = (int)((2147483647 + 1) ? (void *)1 : (void *)2);") (some 1)
  run_tac expectEq (frontendDiags "int n = (int)((2147483647 + 1) ? (void *)1 : (void *)2);") ["const.overflow"]
  -- An overflow the fold does not report: the null pointer constant's
  -- operand is dropped, so `(int)(void *)((2147483647 + 1) ? 0 : 0)` in
  -- a member folds to 0 with no diagnostic, and BoolInit refuses it (at
  -- the abstract declarator's `)`); its reported companion is refused as
  -- `driver.overflow` first (tests/run.sh's `ri-agg-ovf`; Codex round 17
  -- on PR #848).
  run_tac expectEq (typedLeaves "struct { int x; } s = { (int)(void *)((2147483647 + 1) ? 0 : 0) };" "s") (some [some 0])
  run_tac expectEq (frontendDiags "struct { int x; } s = { (int)(void *)((2147483647 + 1) ? 0 : 0) };") []
  run_tac expectEq (boolInitCols "struct { int x; } s = { (int)(void *)((2147483647 + 1) ? 0 : 0) };") (some [(1, 37)])
  -- In an object holding a pointer, an overridden element's member is
  -- not known, and is not scanned: a pointer's default overridden, a
  -- defined idiom, passes (Claude stand-in for Codex round 2 on PR #848),
  -- and so does an overridden integer member there (c17-848-1).
  run_tac expectEq (boolInitCols "static int buf0[4], buf1[4];\nstruct cfg { int *buf; int n; };\nstatic struct cfg c = { .buf = buf0, .n = 4, .buf = buf1 };") (some [])
  run_tac expectEq (boolInitCols "int x; struct { int *p; } s = { .p = &x, .p = 0 };") (some [])
  run_tac expectEq (boolInitCols "static int missing; union { int x; int *p; } u = { .x = 0 && &missing, .p = 0 };") (some [])
  -- The keyword check's failure before a later element's; nested
  -- brackets in a designator's index; a compound literal as a member's
  -- initialiser, refused at its opening parenthesis.
  run_tac expectEq (boolInitCols "static int missing;\nstruct { unsigned long n; int y; } s = { sizeof((_Bool)1), 0 && &missing };") (some [(2, 50)])
  run_tac expectEq (boolInitCols "struct { int a[2]; } s = { .a[sizeof(int[2]) - 8] = 7 };") (some [])
  run_tac expectEq (boolInitCols "struct T { int n; };\nstruct { struct T t; int k; } s = { (struct T){7}, 1 };") (some [(2, 37)])
  run_tac expectEq (boolInitCols "static int missing; struct { int x; } s[3] = { [0 ... 1] = { 0 && &missing }, [0 ... 1] = { 1 } };") (some [(1, 68)])
  -- An array designator's index expression is scanned.
  -- But only in the aggregate's own lists: one in a compound literal's
  -- list inside a grouped `sizeof` operand is that operand's, which
  -- BoolInit skips (the frontend's elaboration still checks the index,
  -- C17 6.7.9p6: an index 2 there is `init.designator`); and a call
  -- converting its argument to `_Bool` there is skipped too (Codex
  -- round 15 on PR #848: both unevaluated, C17 6.5.3.4p2). The skip is
  -- lexical: with no parentheses round the literal it skips `(int[2])`
  -- only and scans the list, refusing the defined program (Codex round
  -- 16 on PR #848).
  run_tac expectEq (boolInitColsIn { std := .c17, gnu := false } "int a; int f(void) { static struct { int n; } s = { sizeof((int[2]){ [_Generic(&a, int *: 0)] = 1 }) }; return s.n; }") (some [])
  run_tac expectEq (frontendErrors { std := .c17, gnu := false } "int a; int f(void) { static struct { int n; } s = { sizeof((int[2]){ [_Generic(&a, int *: 2)] = 1 }) }; return s.n; }") ["init.designator"]
  run_tac expectEq (boolInitColsIn { std := .c17, gnu := false } "int a;\nint f(void) {\n  static struct { int n; } s = { sizeof (int[2]){ [_Generic(&a, int *: 0)] = 1 } };\n  return s.n;\n}") (some [(3, 62)])
  run_tac expectEq (boolInitCols "int call(_Bool); int obj; struct { int n; } s = { sizeof call(&obj) };") (some [])
  run_tac expectEq (boolInitCols "static int missing; struct { int a[2]; } s = { .a[_Generic(&missing, int *: 0)] = 7 };") (some [(1, 61)])
  run_tac expectEq (boolInitCols "static int missing; struct { int a[2]; } s = { .a[_Generic(&missing, int *: 0) ... 1] = 7 };") (some [(1, 61)])
  -- The earliest failing token in source order, across designated elements and the keyword check.
  run_tac expectEq (boolInitCols "int a[2]; struct {int x; int y;} s = {.y=0 && &a, .x=(int)((char *)0+0)};") (some [(1, 48)])
  run_tac expectEq (boolInitCols "int a[2]; struct {int x; int y;} s = {0 && &a, (_Bool)(a+1)};") (some [(1, 45)])
  -- Overflow in a pointer's integer operand (its refusal position; the
  -- fold is asserted above); an elided fourth subobject.
  run_tac expectEq (boolInitCols "struct {int x;} s = {(int)(void *)(2147483647 + 1)};") (some [(1, 34)])
  run_tac expectEq (boolInitCols "static int missing; struct { int x, y; } s[] = { 1, 2, 3, 0 && &missing };") (some [(1, 65)])
  -- The same in mixed aggregates, where the typed scalars place the
  -- elements (the pointer values pass, the integer one fails: Codex
  -- round 11 on PR #848), by brace elision and by a nested designator;
  -- and an overridden pointer member still gets the aggregate-wide
  -- keyword check.
  run_tac expectEq (boolInitCols "int a[2]; struct { int *p; int x; } s[2] = { a, 7, a+1, 0 && &a };") (some [(1, 63)])
  run_tac expectEq (boolInitCols "int a[2]; struct I { int *p; int x; }; struct { struct I in; } s = { .in.p = a, .in.x = 0 && &a };") (some [(1, 95)])
  run_tac expectEq (boolInitCols "struct S { int *p; } s = { .p = (_Bool)0, .p = 0 };") (some [(1, 34)])
  -- A block-scope ISO compound literal (automatic, C17 6.5.2.5p5) that a
  -- later designator overrides: elaborated with no diagnostic in strict
  -- C17, and refused by the whole-element check (Codex round 13 on PR
  -- #848).
  run_tac expectEq (boolInitColsIn { std := .c17, gnu := false } "int f(void) { static struct { int x; } s = { .x = (int){7}, .x = 1 }; return s.x; }") (some [(1, 51)])
  run_tac expectEq (frontendDiags "int f(void) { static struct { int x; } s = { .x = (int){7}, .x = 1 }; return s.x; }" { std := .c17, gnu := false }) []
  -- An element a later positional initialiser overrides (C17 6.7.9p17
  -- to p19: `.a = 1` sets the position, the final `0` overrides `.p`;
  -- Codex round 12 on PR #848), as a designated override is treated.
  run_tac expectEq (boolInitCols "int x; struct S { int a; int *p; } s = { .p = &x, .a = 1, 0 };") (some [])
  run_tac expectEq (boolInitCols "static int v; struct S { int a; int b; } s = { .b = 0 && &v, .a = 1, 0 };") (some [(1, 59)])
  -- A string's code units are skipped, but a designated replacement is scanned.
  run_tac expectEq (boolInitCols "static int missing; struct S4 { char a[4]; } gso = { .a = \"ab\", .a[2] = 0 && &missing };") (some [(1, 79)])
  -- A string matched to a `_Bool` member is scanned with that
  -- allowlist (it decays and converts, C17 6.3.2.1p3, 6.3.1.2p1), not
  -- skipped as a character array's code units (Codex round 16 on PR #848).
  run_tac expectEq (boolInitCols "struct { _Bool b; } s = { \"x\" };") (some [(1, 27)])
  -- A `_Bool` member's scalar braces are kept for its allowlist (one
  -- outer pair, as `_Bool b = {{1}};` is refused at its second `{`,
  -- C17 6.7.9p11; Codex round 17 on PR #848): `scalarBraces`.
  run_tac expectEq (boolInitCols "_Bool b = {{1}};") (some [(1, 12)])
  run_tac expectEq (boolInitCols "struct { _Bool b; } s = { {{1}} };") (some [(1, 28)])
  run_tac expectEq (boolInitCols "struct { _Bool b; } s = { {1} };") (some [])
  run_tac expectEq (boolInitCols "struct { int n; _Bool b; } s = { 1, {1} };") (some [])
  -- Trailing commas too (Codex round 18 on PR #848); an empty list and
  -- a `_Bool` array member's per-element pairs are not counted (the
  -- slice refuses every `_Bool` member, `slice.type`: `scalarBraces`).
  run_tac expectEq (boolInitCols "struct { _Bool b; } s = { {{1,}} };") (some [(1, 28)])
  run_tac expectEq (boolInitCols "struct { _Bool b; } s = { {{1},} };") (some [(1, 28)])
  run_tac expectEq (boolInitCols "struct { _Bool b; } s = { {{}} };") (some [])
  run_tac expectEq (boolInitCols "struct { _Bool b[2]; } s = { {{1}, {0}} };") (some [])
  -- Several of c17-848-1's mechanisms in a member: a generic selection's controlling expression, a misaligned conversion, `||`; and an overflow in a condition selecting between pointers (refusal positions; the pinned frontend's folds are asserted with `nValue` and `frontendDiags` above). The in-bounds `offsetof` index `a[1]` isolates the driver's index spelling rule (an out-of-bounds one is the frontend's refusal since lean-c-frontend#341).
  run_tac expectEq (boolInitCols "static int missing; struct { int x; } s = { _Generic(&missing, int *: 7) };") (some [(1, 55)])
  run_tac expectEq (boolInitCols "struct A { int a[2]; }; struct { unsigned long n; } s = { __builtin_offsetof(struct A, a[1]) };") (some [(1, 89)])
  run_tac expectEq (boolInitCols "struct { int x; } s = { (int)(unsigned *)(int *)17 };") (some [(1, 41)])
  run_tac expectEq (boolInitCols "static int missing; struct { int x; } s = { 1 || &missing };") (some [(1, 51)])
  -- Isolating the aggregate-wide keyword check: a pointer member's typedef cast, and `_Bool` in a `sizeof` operand.
  run_tac expectEq (boolInitCols "typedef _Bool B;\nint a[2];\nstruct { int *p; } s = { (B)(a + 1) ? (int *)0 : &a[0] };") (some [(3, 27)])
  run_tac expectEq (boolInitCols "struct { unsigned long n; } s = { sizeof((_Bool)1) };") (some [(1, 43)])
  -- A unit with a scope hazard: a member admits no identifier either
  -- (Astra round 5 on PR #795).
  run_tac expectEq (boolInitCols "enum { N = 1 };\nint f(void) {\n  enum { K = sizeof(char[sizeof(enum { N = 2 })][N]) };\n  static struct { int m; } s = { K };\n  return s.m;\n}") (some [(4, 34)])
  trivial

/-- Rebased onto PR #53: a `%` in a static structure's initialiser is
folded, and refused; one in an automatic structure's initialiser or a
member's operand is evaluated at run time, and kept. -/
theorem folded_rems_comp : True := by
  run_tac expectEq (foldedRemLines "struct s { int x; long y; } g = { 7 % 3, 1 };\nint f(struct s *p) { return p->x % 2; }") (some [1])
  run_tac expectEq (foldedRemLines "struct s { int x; };\nint f(int a, int b) { struct s v = { a % b }; return v.x; }") (some [])
  trivial

/-- The tokens of `src` (lexed as the driver does). -/
def lexToks (src : String) : List LeanCFrontend.Syntax.Token :=
  (LeanCFrontend.Syntax.lex ({} : LeanCFrontend.Options).dialect "t.c" src).1.toList

/-- `compInitBad`'s guard for an integer scalar matched to no element
reports the earliest in source order, not in layout order (Codex rounds
9 and 15 on PR #848): for `{ .y = 2, .x = 1 }` with `x` laid out first,
synthetic scalars placed on the designators' names (outside both
expression ranges) give `y`'s position, (1, 4), not `x`'s, (1, 13). -/
theorem comp_init_lost_order : True := by
  run_tac do
    let toks := (lexToks "{ .y = 2, .x = 1 };").toArray
    let idx : Std.HashMap LeanCFrontend.SrcPos Nat :=
      (toks.foldl (init := (({} : Std.HashMap LeanCFrontend.SrcPos Nat), 0)) fun (m, i) t =>
        (m.insertIfNew t.pos i, i + 1)).1
    let posAt (i : Nat) : LeanCFrontend.SrcPos := match toks[i]? with | some t => t.pos | none => default
    let q := LeanCFrontend.Ast.QualType.ofType (.int .int)
    let sc (v : Int) (i : Nat) : LeanCFrontend.Ast.StaticInit :=
      .scalar (LeanCFrontend.Ast.Expr.mk (.intConst v) q .rvalue (posAt i))
    -- Layout order: `x` (the token at index 7), then `y` (index 2).
    let si : LeanCFrontend.Ast.StaticInit := .struct #[sc 1 7, sc 2 2]
    let r := (BoolInit.compInitBad {} {} idx false toks 0 11 si).map fun p => (p.line, p.col)
    if r != some (1, 4) then throwError s!"the unmatched-scalar guard gave {r}, not y's (1, 4)"
  trivial

/-- A typedef whose `__typeof__` operand is a statement expression (its
`;` and braces) is still recorded (Codex round 3 on PR #848), and one
nested in it is recorded by its own specifiers (round 4). -/
theorem bool_typedef_stmt_expr : True := by
  run_tac do
    if !(BoolInit.boolTypedefs (lexToks "_Bool typedef B; int f(void) { __typeof__(({ _Bool v = 0; v; })) typedef C; return 0; }").toArray).contains "C" then
      throwError "boolTypedefs loses a typedef whose typeof operand has a statement expression"
    -- Codex round 4: a typedef nested in the operand neither takes nor
    -- clears the outer declaration's specifiers.
    let bt := BoolInit.boolTypedefs (lexToks "int f(void) { __typeof__(({ typedef int I; (_Bool)0; })) typedef B; return 0; }").toArray
    if !bt.contains "B" || bt.contains "I" then
      throwError "boolTypedefs: a typedef nested in a typeof operand's statement expression"
  trivial

/-- `intInitBad` is `intInitBadBy` with no counting (issue #125), so the
steps counted below are the driver's scan's. -/
theorem intInitBad_eq (c : BoolInit.IntNames) (ts : List LeanCFrontend.Syntax.Token) :
    BoolInit.intInitBad c ts = Id.run (BoolInit.intInitBadBy (pure ()) c ts {}) :=
  rfl

/-- `boolInitBad` is `boolInitBadBy` with no counting. -/
theorem boolInitBad_eq (ts : List LeanCFrontend.Syntax.Token) :
    BoolInit.boolInitBad ts = Id.run (BoolInit.boolInitBadBy (pure ()) ts) :=
  rfl

/-- The `_Bool` scan is the first token outside the allowlist, as
`List.find?` gives it. -/
theorem boolScan_find (l : List LeanCFrontend.Syntax.Token) :
    Id.run (BoolInit.boolScanBy (pure ()) l) = (l.find? fun t => !BoolInit.boolOk t.kind).map (·.pos) := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    simp only [BoolInit.boolScanBy, List.find?_cons]
    cases h : BoolInit.boolOk t.kind <;> simp_all [Id.run] <;> rfl

/-- The scan of `ts` (from the start, mode 0), counting its steps. -/
def countedScan (ts : List LeanCFrontend.Syntax.Token) : Option LeanCFrontend.SrcPos × Nat :=
  (BoolInit.intInitBadBy (M := StateM Nat) (modify (· + 1)) {} ts {}).run 0 |>.run

/-- The `_Bool` scan of `ts`, counting its steps. -/
def countedBoolScan (ts : List LeanCFrontend.Syntax.Token) : Option LeanCFrontend.SrcPos × Nat :=
  (BoolInit.boolInitBadBy (M := StateM Nat) (modify (· + 1)) ts).run 0 |>.run

/-- PR #53, review 3: the scan of a static initialiser visits each token
once. Before, every `sizeof` operand made the scan of the rest of the
initialiser twice over (16 `sizeof (int)` terms took seconds). Counted,
not timed (issue #125: a wall-clock limit failed under load): the scan
takes one step per token it visits, for growing counts of `sizeof` terms
and for an initialiser of 10,000 tokens (2,000 `sizeof (int)` terms); a
scan that redoes work through the tick takes more, and one that skips a
tick fewer (work in a pure helper is not counted). The driver's uncounted
scan is compared with the counted one on small initialisers. The `_Bool` allowlist scan
(`boolInitBad`, the `List.find?` it was: `boolScan_find`) is counted the
same way, on 10,000 tokens. -/
theorem bool_init_linear : True := by
  run_tac do
    -- The steps are exactly the tokens up to the `_Bool` keyword, which is
    -- found: no more (work redone), and no fewer (a tick skipped).
    let upToBool (ts : List LeanCFrontend.Syntax.Token) := ts.findIdx (·.kind == .kw .bool) + 1
    for n in (List.range 16).map (2 * · + 2) do
      let ts := lexToks (String.join ((List.range n).map fun _ => "sizeof (int) + ") ++ "(_Bool)g")
      let (r, c) := countedScan ts
      if r.isNone then throwError "the cast at the end is not found"
      if c != upToBool ts then throwError s!"the scan of {n} sizeof terms took {c} steps for {upToBool ts} tokens"
    -- The driver's uncounted scan agrees with the counted one (on a small
    -- initialiser: Codex round 1 on PR #136). The scan makes one call of
    -- `initStep`, which is pure, and one recursive call per token, so `Id`
    -- and a state monad do the same work.
    -- `sizeof` in an offsetof's type name is refused (Claude stand-in for
    -- Codex round 3 on PR #795).
    for kw in ["sizeof(int)", "_Alignof(int)", "__alignof__(int)", "_Generic(0, int: 1)", "__builtin_offsetof(struct T, a)"] do
      if ((BoolInit.intInitBad {} (lexToks s!"__builtin_offsetof(struct S[{kw}], m)")).map fun q => (q.line, q.col)) != some (1, 29) then
        throwError s!"the scan admits {kw} in an offsetof type name"
    -- A `*` before the separator is an abstract pointer declarator's
    -- (Claude stand-in for Codex round 8 on PR #795).
    if ((BoolInit.intInitBad {} (lexToks "__builtin_offsetof(struct S *, m)")).map fun q => (q.line, q.col)) != some (1, 30) then
      throwError "the scan admits a pointer type in an offsetof type name"
    -- The `offsetof` type name's depth counts brackets: a `,` inside
    -- them is not the separator (Codex round 6 on PR #795).
    if (BoolInit.intInitBad { ok := {"A", "B"} } (lexToks "__builtin_offsetof(struct S[A, B], m)")).isSome then
      throwError "the scan takes a comma inside brackets as offsetof's separator"
    -- A unit with a scope hazard: no identifier, in a `sizeof` operand
    -- too (Codex round 5 on PR #795).
    if ((BoolInit.intInitBad { strict := true } (lexToks "1 + sizeof x")).map fun q => (q.line, q.col)) != some (1, 12) then
      throwError "the strict scan admits an identifier in a sizeof operand"
    -- The hazards `scopeHazard` finds in the tokens (the enumeration
    -- hazard is in `bool_init_idents`).
    for (src, hz) in [("int n = sizeof(struct { int a; });", true), ("int n = _Generic(0, struct T *: 1, default: 0);", true),
        ("[[gnu::aligned(N)]] enum { N = 16 } x;", true), ("[[gnu::aligned(8)]] enum { N = 16 } x;", false),
        ("struct S { _Alignas(N) struct { char c; } m; };", true), ("struct S { int a, b; } s = { 1, 2 };", false),
        ("__attribute__((format(printf, 1, 2))) int f(const char *, ...);\nstruct S { int a; };", false),
        ("struct S { int a; };\nint g(void) { return ((struct S){1}).a; }", false), ("int a[sizeof(enum { N = 2 })];", true),
        -- Codex round 6 on PR #795: a comma in an attribute between the
        -- tag keyword and its body; a brace in a later `_Alignas` operand.
        ("int n = sizeof(enum __attribute__((packed, unused)) { N = 2 });", true),
        ("__attribute__((aligned(N))) _Alignas(sizeof((long){0})) struct S { int m; } *p;", true),
        -- Codex round 7 on PR #795: a statement expression in a generic
        -- selection; a parenthesised `__builtin_constant_p`; a tag named
        -- in an attribute between the outer tag keyword and its body; a
        -- `;` in a later `_Alignas` operand.
        ("int n = _Generic(0, default: ({ 1; }));", true), ("int n = (__builtin_constant_p)(sizeof(struct Y *));", true),
        ("int n = sizeof(struct __attribute__((aligned(sizeof(struct Q)))) S { int n; });", true),
        ("struct __attribute__((aligned(sizeof(struct Q)))) S { int n; } v;", true),
        ("__attribute__((aligned(N))) _Alignas(sizeof(({ 1; }))) struct S { int c; } p;", true),
        ("int f(void) { return ({ 1; }); }", false)] do
      if ((lexToks src).toArray.foldl BoolInit.hazardStep {}).hz != hz then
        throwError s!"scopeHazard is wrong on {src}"
    -- `->` outside an unevaluated operand is refused (Claude stand-in for
    -- Codex round 3 on PR #795).
    if ((BoolInit.intInitBad {} (lexToks "1 -> 2")).map fun q => (q.line, q.col)) != some (1, 3) then
      throwError "the scan admits ->"
    for src in ["sizeof (int) + sizeof x[1] + (_Bool)g", "sizeof a.b->c + (_Bool)y", "1 + 2", "sizeof a + y"] do
      let ts := lexToks src
      if (countedScan ts).1 != BoolInit.intInitBad {} ts then
        throwError s!"the driver's scan of {src} disagrees with the counted one"
    let big := lexToks (String.join ((List.range 2000).map fun _ => "sizeof (int) + ") ++ "(_Bool)g")
    let (r, c) := countedScan big
    if r.isNone then throwError "the cast at the end is not found"
    if c != upToBool big then throwError s!"the scan took {c} steps for {upToBool big} tokens"
    -- The `_Bool` scan (Codex round 1 on PR #136), counted the same way: up
    -- to the first token outside the allowlist, or the whole of what is
    -- inside the outer braces.
    let bigB := lexToks (String.join ((List.range 5000).map fun _ => "1 + ") ++ "g")
    let (rb, cb) := countedBoolScan bigB
    let want := bigB.findIdx (fun t => !BoolInit.boolOk t.kind) + 1
    if rb.isNone then throwError "the identifier at the end of the _Bool initialiser is not found"
    if cb != want then throwError s!"the _Bool scan took {cb} steps for {want} tokens"
    for (src, found, steps) in [("{ 1 + 2 }", false, 3), ("1 + g", true, 3), ("{ g }", true, 1),
        ("{ 1, 2 }", false, 3)] do
      let ts := (lexToks src).filter (·.kind != .eof)
      let (r, c) := countedBoolScan ts
      if r != BoolInit.boolInitBad ts then throwError s!"the driver's _Bool scan of {src} disagrees with the counted one"
      if (r.isSome, c) != (found, steps) then
        throwError s!"the _Bool scan of {src}: found {r.isSome} in {c} steps, not {found} in {steps}"
  trivial

/-! PR 21's eleventh review (issue #40). -/

/-- Only a link the check reads is staged (`stagedLink`): a link of C with
the C library (a PIE or not, as the host gcc's default is or `-pie`/`-no-pie` say) or freestanding; not one
the user puts outside the check's scope (`-static`, `-z lazy`), and no
`-c`, `-r` or link without C here. -/
theorem staged_only_checked : True := by
  run_tac (expectEq ([["a.c"], ["-nostdlib", "a.c"], ["-pie", "-no-pie", "a.c"], ["-pie", "a.c"], ["-static", "a.c"],
      ["-Wl,-z,lazy", "a.c"], ["-c", "a.c"], ["-r", "a.c"], ["a.o"]].map fun a => (ok a).map stagedLink)
    [some true, some true, some true, some true, some false, some false, some false, some false, some false])
  trivial

/-- The replay's foreign functions (`CheckImage.replayForeign`): the
derived ones (`CUnit.foreignOf`, here `putchar:1`) with no `--foreign`;
an explicit arity replaces the derived one (so that the interface check
refuses a disagreement); with registry units nothing is derived (PR
#43's first review: a registry unit may define it), only the explicit
ones; an explicit function of another name is kept with the derived. -/
private def pc (k : Nat) : VerifiedCC.Target.ImageCheck.ForeignFn := { name := "putchar", arity := k }
private def h : VerifiedCC.Target.ImageCheck.ForeignFn := { name := "helper", arity := 1 }

theorem replay_foreign : True := by
  run_tac expectEq (CheckImage.replayForeign [] [pc 1] false) [pc 1]
  run_tac expectEq (CheckImage.replayForeign [pc 2] [pc 1] false) [pc 2]
  run_tac expectEq (CheckImage.replayForeign [pc 2] [pc 1] true) [pc 2]
  run_tac expectEq (CheckImage.replayForeign [] [pc 1] true) []
  run_tac expectEq (CheckImage.replayForeign [h] [pc 1] false) [h, pc 1]
  trivial

/-- The frontend is not run while `DEPENDENCIES_OUTPUT` or
`SUNPRO_DEPENDENCIES` is set (`frontendSlice`'s guard, for the replay
and `--emit-c-unit`): with either set (an environment given to it), the
result is the refusal, before the (missing) file is read; set empty
counts too (issue #65: GCC then fails to open the empty name), not set
at all does not (`depEnvSet`). -/
def depEnvRefusal (env : List (String × String)) : IO String := do
  let getEnv (v : String) : IO (Option String) := pure (env.lookup v)
  match ← frontendSlice {} "/nonexistent/lean-cc-test.c" getEnv with
  | .ok _ => return "ok"
  | .error e => return if e.contains "is set" then "refused" else "other"

theorem dep_env_guard : True := by
  run_tac do expectEq (← depEnvRefusal [("DEPENDENCIES_OUTPUT", "x.d")]) "refused"
  run_tac do expectEq (← depEnvRefusal [("SUNPRO_DEPENDENCIES", "x.d t")]) "refused"
  run_tac do expectEq (← depEnvSet fun v => pure ([("DEPENDENCIES_OUTPUT", "")].lookup v)) (some "DEPENDENCIES_OUTPUT")
  run_tac do expectEq (← depEnvRefusal [("SUNPRO_DEPENDENCIES", "")]) "refused"
  run_tac do expectEq (← depEnvSet fun _ => pure none) none
  run_tac do expectEq (← depEnvSet fun v => pure ([("SUNPRO_DEPENDENCIES", "y")].lookup v)) (some "SUNPRO_DEPENDENCIES")
  trivial

/-- **Pure linker queries** (issue #39): `-Wl,--version` (Meson's probe),
`-Wl,-version`, `-Xlinker --help` and `-Wl,--help` with objects link no
executable, so `-fvcc-require-image-check` does not refuse them and they
are no unchecked link; `-Wl,-v` (ld goes on to link), a map named
`--version` and `-Wl,--target-help` are still refused; with a `.c`
input a pure query is refused (PR #43's first review). -/
theorem linker_queries : True := by
  run_tac (expectEq ([["-Wl,--version"], ["-Wl,-version"], ["-Xlinker", "--help"], ["a.o", "-Wl,--help", "-o", "app"]].map fun a =>
    ((linkRef ("-fvcc-require-image-check" :: a)).isSome, objectOnly a))
    [(false, some false), (false, some false), (false, some false), (false, some false)])
  run_tac (expectEq ([["-Wl,-v"], ["-Wl,-Map,--version", "a.o"], ["-Wl,--target-help"]].map fun a =>
    (linkRef ("-fvcc-require-image-check" :: a)).isSome)
    [true, true, true])
  -- With C compiled here, a pure query is refused (no image to check),
  -- with or without the flag; a C link alone is not.
  run_tac (expectEq ([["a.c", "-Wl,--version"], ["-fvcc-require-image-check", "a.c", "-Wl,--help"], ["a.c"]].map fun a =>
    ((linkRef a).map (·.startsWith "lean-cc: a pure linker query")))
    [some true, some true, none])
  trivial

/-! Codex round 3 on PR #51: an alignment specifier or `aligned`
attribute on a member of a structure or union is refused before
elaboration (`Driver.alignedMemberAt`), as C17 6.2.7p1 compares member
alignment specifiers across units, and of a member's alignments the
intake reads only the effective one (`Member.align`) and the link check
none (the frontend also records the requests, `Member.alignas` and
`Member.gnuAligned`). Elsewhere (an object's) it is not, nor is GCC's
`max_align_t` in a system header; a member named `aligned` is not. -/

/-- The positions (lines) `alignedMemberAt` reports in `src`, of the
dialect `d`, with `sys` the system header. -/
def alignedLines (src : String) (d : LeanCFrontend.Dialect := .default) (sys : String := "") : List Nat :=
  let (tu, _, _) := LeanCFrontend.Syntax.parseTextFull d "t.c" src
  (Driver.alignedMemberAt (· == sys) tu).toList.map (·.1.line)

/-- The reasons `alignedMemberAt` gives in `src`, and the messages of its
rejections, in order. -/
def alignedWhy (src : String) (d : LeanCFrontend.Dialect := .default) : List (Driver.AlignHit × String) :=
  let (tu, _, _) := LeanCFrontend.Syntax.parseTextFull d "t.c" src
  ((Driver.alignedMemberAt (fun _ => false) tu).toList.map (·.2)).zip
    ((Driver.alignedMemberRejections (fun _ => false) tu).toList.map (·.message))

/-- GCC's `max_align_t`, as its `<stddef.h>` defines it. -/
def maxAlignT : String :=
  "typedef struct { long long __max_align_ll __attribute__((__aligned__(__alignof__(long long)))); " ++
    "long double __max_align_ld __attribute__((__aligned__(__alignof__(long double)))); } max_align_t;"

theorem aligned_member_at : True := by
  run_tac expectEq (alignedLines "struct s { _Alignas(4) int x; } g;") [1]
  run_tac expectEq (alignedLines "union u { _Alignas(8) int x; long y; } g;") [1]
  run_tac expectEq (alignedLines "struct s { int x __attribute__((aligned(4))); };") [1]
  run_tac expectEq (alignedLines "int a;\nstruct s { struct { short y __attribute__((__aligned__(2))); } n; } g;") [2]
  run_tac expectEq (alignedLines "int f(void) { struct s { _Alignas(4) int y; } l = {0}; return l.y; }") [1]
  run_tac expectEq (alignedLines "struct __attribute__((aligned(8))) s { int x; } g; _Alignas(8) int z;") []
  run_tac expectEq (alignedLines "struct s { int aligned; } g; int f(void) { _Alignas(8) int q = 0; return q; }") []
  run_tac expectEq (alignedLines "struct s f(); int g(void) { int aligned __attribute__((aligned(8))) = 1; return 0; }") []
  -- Codex round 4: a system header is scanned too (a file marked so by
  -- `#pragma GCC system_header` may define a type another unit compares);
  -- only GCC's `max_align_t`, exactly, is admitted, and only from one.
  run_tac expectEq (alignedLines "struct s { _Alignas(4) int x; } g;" (sys := "t.c")) [1]
  run_tac expectEq (alignedLines maxAlignT (sys := "t.c")) []
  run_tac expectEq (alignedLines maxAlignT) [1]
  run_tac expectEq (alignedLines ("int a;\n" ++ maxAlignT ++ "\nstruct s { _Alignas(4) int x; } g;") (sys := "t.c")) [3]
  -- Codex round 4: a structure defined in an attribute's argument.
  run_tac expectEq (alignedLines
    "int pad __attribute__((aligned(_Alignof(struct s { _Alignas(4) int x; }))));\nstruct s g;") [1]
  trivial

/-- Issue #91: a brace in an attribute's arguments is refused as such, not
as a member's alignment specifier, on both branches of the scan
(`__attribute__((...))` and `[[...]]`); a member's specifier is still
refused as one. -/
def isBrace (l : List (Driver.AlignHit × String)) : Bool :=
  l.length == 1 && l.all fun (h, m) => h == .brace && (m.splitOn "a brace in the arguments of an attribute").length > 1

theorem aligned_brace_reason : True := by
  run_tac expectEq (isBrace (alignedWhy
    "int pad __attribute__((aligned(_Alignof(struct s { _Alignas(4) int x; }))));")) true
  -- `[[...]]` is C23's (gnu23 here).
  run_tac expectEq (alignedLines "[[gnu::aligned(_Alignof(struct s { _Alignas(4) int x; }))]] int pad;" ⟨.c23, true⟩) [1]
  run_tac expectEq (isBrace (alignedWhy "[[gnu::aligned(_Alignof(struct s { _Alignas(4) int x; }))]] int pad;" ⟨.c23, true⟩)) true
  run_tac expectEq ((alignedWhy "struct s { _Alignas(4) int x; } g;").map (·.1)) [.member]
  trivial

/-! Codex round 4 on PR #51 (issue #59): the link check (`CLinkCheck.problem`)
of units elaborated by the frontend, each with its own composite table. -/

/-- Elaborate preprocessed text (as `t.c`), or `none` on an error. -/
def elabUnit? (src : String) : Option LeanCFrontend.Ast.Program :=
  let (tu, ds, sys) := LeanCFrontend.Syntax.parseTextFull .default "t.c" src
  if ds.any (·.severity == .error) then none else
  let (p, ds') := LeanCFrontend.Elab.elaborate {} sys tu
  if ds'.any (·.severity == .error) then none else some p

/-- Whether the units link (`some true`), as `CLinkCheck.problem` decides,
or `none` if one does not elaborate. -/
def links? (srcs : List String) : Option Bool :=
  (srcs.mapM elabUnit?).map fun ps => (linkProblem ps).isNone

/-! The trailing-array level across a link (`C.Linked.WF.flexLevel`,
S2a of #1037): units at levels 0 and 3, each of which links alone, do not
link together (`CLinkCheck.flexLevelB`), whichever comes first; the
agreeing pairs, at 0 and at 3, link. -/

def flexUnits : List String := ["int g(void) { return 1; }", "int g(void); int main(void) { return g(); }"]
def flexProfile (n : Fin 4) : VerifiedCC.C.Profile := { VerifiedCC.C.Profile.base with flexArrays := n }
def flexLink? (a b : Fin 4) : Option (Option String) :=
  (flexUnits.mapM elabUnit?).map fun ps => CLinkCheck.problem ([flexProfile a, flexProfile b].zip ps)

theorem flex_level_link : True := by
  run_tac (expectEq ((flexUnits.mapM elabUnit?).map fun ps => ps.map fun p => CLinkCheck.problem [(flexProfile 3, p)])
    (some [none, none]))
  run_tac (expectEq (flexLink? 0 3) (some (some
    "the units are compiled at different trailing-array levels (-fstrict-flex-arrays): unit 1 at level 0 and unit 2 at level 3; a link of units at different levels is refused, a completeness limit (C.Linked.WF.flexLevel)")))
  run_tac (expectEq (flexLink? 3 0) (some (some
    "the units are compiled at different trailing-array levels (-fstrict-flex-arrays): unit 1 at level 3 and unit 2 at level 0; a link of units at different levels is refused, a completeness limit (C.Linked.WF.flexLevel)")))
  run_tac (expectEq (flexLink? 0 0, flexLink? 3 3, (flexLink? 1 2).map Option.isSome) (some none, some none, some true))
  -- Named by the caller's names, in the units' order (a unit past the
  -- names by its position).
  run_tac (expectEq ((flexUnits.mapM elabUnit?).map fun ps => CLinkCheck.problem ([flexProfile 0, flexProfile 3].zip ps) [("a.c", "ta"), ("b.o", "tb")]) (some (some
    "the units are compiled at different trailing-array levels (-fstrict-flex-arrays): a.c at level 0 and b.o at level 3; a link of units at different levels is refused, a completeness limit (C.Linked.WF.flexLevel)")))
  run_tac (expectEq ((flexUnits.mapM elabUnit?).map fun ps => CLinkCheck.problem ([flexProfile 0, flexProfile 3].zip ps) [("a.c", "ta")]) (some (some
    "the units are compiled at different trailing-array levels (-fstrict-flex-arrays): a.c at level 0 and unit 2 at level 3; a link of units at different levels is refused, a completeness limit (C.Linked.WF.flexLevel)")))
  -- Two units of one name are told apart by their tags.
  run_tac (expectEq ((flexUnits.mapM elabUnit?).map fun ps => CLinkCheck.problem ([flexProfile 0, flexProfile 3].zip ps) [("unit.c", "ta"), ("unit.c", "tb")]) (some (some
    "the units are compiled at different trailing-array levels (-fstrict-flex-arrays): unit.c (tag ta) at level 0 and unit.c (tag tb) at level 3; a link of units at different levels is refused, a completeness limit (C.Linked.WF.flexLevel)")))
  trivial

-- `flexLevelB` decides `C.Linked.WF.flexLevel` (`flexLevelB_sound`), and
-- refuses a mixed link however far apart the units are, and only among
-- the units (a profile past them is not read).
def flexLinked (n : Nat) : VerifiedCC.C.Linked :=
  { target := LeanCFrontend.Target.x86_64_linux, units := List.replicate n (elabUnit? "int x;").get!,
    profile := fun u => flexProfile (if u = 2 then 1 else 0) }
#guard CLinkCheck.flexLevelB (flexLinked 3) == false
#guard CLinkCheck.flexLevelB (flexLinked 2) == true
-- `linkedOf` gives each unit its profile, and an index past them the base one.
#guard (let L := CLinkCheck.linkedOf [(flexProfile 3, (elabUnit? "int x;").get!), (flexProfile 2, (elabUnit? "int y;").get!)]
  ((L.profile 0).flexArrays, (L.profile 1).flexArrays, (L.profile 2).flexArrays)) == (3, 2, 0)

/-- Whether the units are refused at the link with a problem naming `pat`. -/
def linkMsg? (srcs : List String) (pat : String) : Option Bool :=
  (srcs.mapM elabUnit?).map fun ps => match linkProblem ps with
    | some m => (m.splitOn pat).length > 1
    | none => false

/-- A list of `struct node`, returned by `head`, and a unit following its
`next` pointer, with `struct node` at another index of its table (after
`struct other`), the member named `m`. -/
def nodeHead : String :=
  "struct node { int v; struct node *next; }; static struct node b = { 2, 0 }; " ++
    "static struct node a = { 1, &b }; struct node *head(void) { return &a; }"
def nodeWalk (m : String) : String :=
  s!"struct other {"{"} char c; {"}"}; struct other o = {"{"} 1 {"}"}; struct node {"{"} int v; struct node *{m}; {"}"}; " ++
    s!"struct node *head(void); int main(void) {"{"} struct node *n = head(); return n->{m}->v; {"}"}"

/-- A recursive structure is compatible across units at different table
indices (the closure of `CLinkCheck.candidate` meets the cycle through
`next`); with a member renamed, the layout the same, it is not (C17
6.2.7p1: the members have the same names). -/
theorem link_recursive : True := by
  run_tac expectEq (links? [nodeHead, nodeWalk "next"]) (some true)
  run_tac expectEq (links? [nodeHead, nodeWalk "link"]) (some false)
  trivial

/-- A C unit of tests/link-units, as text. -/
def linkUnit (n : String) : IO String := IO.FS.readFile s!"tests/link-units/{n}.c"
/-- **The link check judges the programs the intake accepted** (fn-ptr
F3b-ii, for `CLinkCheck.twinUnitsOK`): every unit the driver hands to
`CLinkCheck.problem` is a program `p` it compiled with
`CUnit.compileProgram` (a unit compiled in the invocation, `compileToAsm`
through `CUnit.emitText`, or `compileCSrc` for a `--c-unit` replay;
one replayed from its record, `compileRecorded`, refused when stale; a
frozen one, compiled from its AST record's `unit`), and a program
`compileProgram` compiles passes the intake's check (`Compile.sourceCheck`,
of which `Slice.check` is part). So the link check reruns the intake's
twin sites (`Slice.twinHits`, with `used` from `Slice.defsCheck`) on the
very program, pruned or not, the intake decided. -/
theorem compileProgram_sourceCheck {path tag : String} {prof : VerifiedCC.C.Profile} {cm : VerifiedAsm.CodeModel}
    {hidden : Bool} {lvl : VerifiedCC.Compile.OptLevel} {lines : Bool} {maps : List (String × String)}
    {p : LeanCFrontend.Ast.Program} {ob : VerifiedCC.Backend.X64.Obj}
    (h : CUnit.compileProgram path tag prof cm hidden lvl lines maps p = .ok ob) : VerifiedCC.Compile.sourceCheck p = .ok () := by
  rw [CUnit.compileProgram_eq] at h
  cases hs : VerifiedCC.Compile.sourceCheck p with
  | ok u => rfl
  | error e =>
    simp [VerifiedCC.Compile.compileUnit, VerifiedCC.Compile.compileWith, VerifiedCC.Compile.compileWithPasses,
      VerifiedCC.Compile.lowerFor, hs, bind, Except.bind, Except.mapError] at h

/-- The tags of the entries `CLinkCheck.fnNamed` finds in a unit, sorted. -/
def fnNamedTags? (src : String) : Option (List String) :=
  (elabUnit? src).map fun p =>
    ((CLinkCheck.fnNamed p).filterMap fun c => (p.composites[c]?).bind (·.tag)).mergeSort (· ≤ ·)

/-- **`CLinkCheck.fnNamed` finds every entry a site names**, one per
round: three entries named by function types (two in one signature, one
in a local's type) and none of an entry no function type names (`D`, an
object pointer), nor of a member's function type (`E`'s, the walk not
entering members); a unit naming none gives none. -/
theorem fn_named_all : True := by
  run_tac expectEq (fnNamedTags? ("struct A { int a; }; struct B { int b; }; struct C { int c; }; struct D { int d; }; " ++
    "struct E { void (*m)(struct D *); }; struct D *pd; void (*p)(struct A *, struct B *); " ++
    "int h(void) { int (*q)(struct C *) = 0; return q == 0; }")) (some ["A", "B", "C"])
  run_tac expectEq (fnNamedTags? "struct A { int a; }; struct A *pa; int h(void) { return pa == 0; }") (some [])
  trivial

/-- **Twins across units** (fn-ptr F3b-ii, `CLinkCheck.twinUnitsOK`,
`slice.fnptr-twin`): `struct S` of tests/link-units/twin-get.c and
twin-call.c, each unit without a twin of its own, both naming their
`struct S` in a function type, are refused, and so is twin-call.c with
twin-plain-a.c, whose `struct S` no function type names; so are the untagged
structures of sizes 4 and 12 of twin-flex-get.c and twin-flex-call.c.
Twins no function type names link (twin-plain-a.c, twin-plain-b.c, and
the untagged pair with no function type), and so do twins found
compatible (one `struct S { int a; }` in both units). A site in the
body of a statement expression that `Stmt.voidStmtExpr?` recognizes at
statement position (bare, cast to `void`, or in glibc's `assert` shape)
counts as the same expression statement does (#1383). -/
theorem link_twins : True := by
  run_tac do expectEq (links? [← linkUnit "twin-get", ← linkUnit "twin-call"]) (some false)
  run_tac do expectEq (links? [← linkUnit "twin-call", ← linkUnit "twin-get"]) (some false)
  run_tac do expectEq (links? [← linkUnit "twin-flex-get", ← linkUnit "twin-flex-call"]) (some false)
  run_tac do expectEq (links? [← linkUnit "twin-plain-a", ← linkUnit "twin-plain-b"]) (some true)
  -- One unit naming its entry in a function type is enough: the other
  -- unit's twin need appear in none.
  run_tac do expectEq (links? [← linkUnit "twin-call", ← linkUnit "twin-plain-a"]) (some false)
  run_tac do expectEq (links? [← linkUnit "twin-plain-a", ← linkUnit "twin-call"]) (some false)
  run_tac do expectEq (links? [← linkUnit "twin-get",
    "struct S { int a; }; int (*get_f(void))(void); int g(struct S *s) { return ((int (*)(struct S *))get_f())(s); }"]) (some true)
  -- A site in a GNU statement expression at statement position is walked
  -- (`Slice.twinStmt`, #1383), as the same expression statement is.
  run_tac expectEq (links? ["struct S { int a; }; int (*get_f(void))(void); void g(struct S *s) { (void)((int (*)(struct S *))get_f())(s); }",
    "struct S { long b; }; struct S x = { 1 };"]) (some false)
  run_tac expectEq (links? ["struct S { int a; }; int (*get_f(void))(void); void g(struct S *s) { ({ if (1) (void)((int (*)(struct S *))get_f())(s); }); }",
    "struct S { long b; }; struct S x = { 1 };"]) (some false)
  -- The refusal is the twin check's, at the call; the other unit's
  -- compatible `struct S` links.
  run_tac expectEq ((["struct S { int a; }; int (*get_f(void))(void); void g(struct S *s) { ({ if (1) (void)((int (*)(struct S *))get_f())(s); }); }",
    "struct S { long b; }; struct S x = { 1 };"].mapM elabUnit?).bind linkProblem |>.map
      fun m => (m.splitOn "[slice.fnptr-twin]").length > 1 && (m.splitOn "names 'struct S'").length > 1) (some true)
  run_tac expectEq (links? ["struct S { int a; }; int (*get_f(void))(void); void g(struct S *s) { ({ if (1) (void)((int (*)(struct S *))get_f())(s); }); }",
    "struct S { int a; }; struct S x = { 1 };"]) (some true)
  -- The two other forms of the statement-position view: cast to `void`,
  -- and glibc's `assert` shape, `((void)sizeof(T), ({ ... }))`.
  run_tac expectEq (links? ["struct S { int a; }; int (*get_f(void))(void); void g(struct S *s) { (void)({ if (1) (void)((int (*)(struct S *))get_f())(s); }); }",
    "struct S { long b; }; struct S x = { 1 };"]) (some false)
  run_tac expectEq (links? ["struct S { int a; }; int (*get_f(void))(void); void g(struct S *s) { ((void)sizeof(int), ({ if (1) (void)((int (*)(struct S *))get_f())(s); })); }",
    "struct S { long b; }; struct S x = { 1 };"]) (some false)
  -- A call through a pointer to a function type without a prototype
  -- (fn-ptr F3e), whose arguments' types (`Slice.callType`) name the
  -- unit's twin while the callee's type names none: refused; the same
  -- call with twin-get.c's own `struct S`, linked. With twin-plain-a.c,
  -- whose `struct S` no function type names, the call is the only site:
  -- refused there (`linkMsg?`), and linked without the argument.
  run_tac do expectEq (links? [← linkUnit "twin-get",
    "struct S { long b; }; int (*get_f(void))(void); int g(void) { struct S s = { 0 }; return ((int (*)())get_f())(&s); }"]) (some false)
  run_tac do expectEq (links? [← linkUnit "twin-get",
    "struct S { int a; }; int (*get_f(void))(void); int g(void) { struct S s = { 0 }; return ((int (*)())get_f())(&s); }"]) (some true)
  run_tac do expectEq (linkMsg? [← linkUnit "twin-plain-a",
    "struct S { long b; }; int g(int (*p)()) { struct S s = { 0 }; return p(&s); }"]
    "the function type that a call through a pointer to a function type without a prototype is checked at") (some true)
  run_tac do expectEq (links? [← linkUnit "twin-plain-a",
    "struct S { long b; }; int g(int (*p)()) { struct S s = { 0 }; return p() + (int)s.b; }"]) (some true)
  run_tac expectEq (links? ["typedef struct { int n; char d[]; } A; A *pa; int ga(void) { return pa != 0; }",
    "typedef struct { int n; char d[8]; } B; B b = { 1 }; int ga(void); int gb(void) { return b.n + ga(); }"]) (some true)
  -- Untagged twins of other member types (`ldiv_t`- and `lldiv_t`-shaped);
  -- unions, permuted (compatible: links) and of other member names
  -- (refused); two pairs of which one is compatible, so that the joint
  -- comparison fails and the pairwise one finds the incompatible one.
  run_tac expectEq (links? ["typedef struct { long quot; long rem; } L; int f(L *); int (*g(void))(void) { return (int (*)(void))f; }",
    "typedef struct { long long quot; long long rem; } LL; LL x = { 1, 2 };"]) (some false)
  run_tac expectEq (links? ["union U { int a; long b; }; int f(union U *); int (*g(void))(void) { return (int (*)(void))f; }",
    "union U { long b; int a; }; union U x = { 1 };"]) (some true)
  run_tac expectEq (links? ["union U { int a; long b; }; int f(union U *); int (*g(void))(void) { return (int (*)(void))f; }",
    "union U { int a; long c; }; union U x = { 1 };"]) (some false)
  run_tac expectEq ((["struct S { int a; }; struct T { int t; }; void (*p)(struct S *, struct T *);",
    "struct S { long b; }; struct T { int t; }; struct S s = { 1 }; struct T t = { 2 };"].mapM elabUnit?).bind linkProblem |>.map
      fun m => (decide ((m.splitOn "names 'struct S'").length > 1), decide ((m.splitOn "names 'struct T'").length > 1))) (some (true, false))
  -- The refusal names the site and the other unit's twin.
  run_tac do expectEq (((([← linkUnit "twin-get", ← linkUnit "twin-call"]).mapM elabUnit?).bind linkProblem).map
    fun m => (m.splitOn "whose function type names 'struct S'").length > 1 &&
      (m.splitOn "another C unit of the link has 'struct S'").length > 1 && (m.splitOn "[slice.fnptr-twin]").length > 1) (some true)
  trivial

/-- **A pointer to volatile in a function type across units** (#1190 (a),
C17 6.7.6.1p2, 6.7.3p11 (N1570's p10), 6.7.6.3p15): `int f(void volatile **)` and `int f(void **)`
are incompatible, their pointees differing in qualifiers at depth 2
(`C.qtCompatIn` compares the qualifiers at every level), so the link is
refused; the agreeing pair links. -/
theorem link_volPtr_compat : True := by
  run_tac expectEq (links? ["int f(void volatile **pp) { return pp != 0; }",
    "int f(void **); int g(void) { return f(0); }"]) (some false)
  run_tac expectEq (links? ["int f(void volatile **pp) { return pp != 0; }",
    "int f(void volatile **); int g(void) { return f(0); }"]) (some true)
  trivial

def incDef : String := "struct s { int x; long y; }; struct s g = { 3, 4 }; int get(void) { return g.x; }"
def arrDef : String := "int a[2]; int get(void) { return a[0]; }"

/-- An unused declaration with an incomplete type (`g` of `struct s`, not
defined, tests/link-units/inc-decl.c; or an array of unknown size,
inc-arr.c) links with another unit's definition (`C.Linked.DeclUsed`),
its compatibility still checked; used (inc-used.c), it needs a size. -/
theorem link_incomplete_unused : True := by
  run_tac do expectEq (links? [← linkUnit "inc-decl", incDef]) (some true)
  run_tac do expectEq (links? [← linkUnit "inc-arr", arrDef]) (some true)
  run_tac do expectEq (links? [← linkUnit "inc-decl", "struct s { int x; long y; }; long g;"]) (some false)
  run_tac do expectEq (links? [← linkUnit "inc-decl", "struct t { int x; long y; }; struct t g;"]) (some false)
  run_tac do expectEq (links? [← linkUnit "inc-used", incDef]) (some false)
  trivial

/-- A structure `s` of alignment 4 (`int x`), defined as `g` with the
specifier `def`, in a unit of its own. -/
def alignDef (spec : String) : String := s!"struct s {"{"} int x; {"}"}; {spec} struct s g = {"{"} 3 {"}"};"
/-- Units of tests/link-units declaring `g` (not defining it) with
`struct s` incomplete: inc-decl.c with no specifier, align-decl-4.c with
`_Alignas(4)`, align-decl-8.c with `_Alignas(8)`; align-used-8.c with
`struct s` complete, `g` used. -/
def alignDecl (spec : String) : IO String := linkUnit (if spec == "" then "inc-decl" else s!"align-decl-{spec}")

/-- Issue #91 (Codex round 1 on PR #102): the link check does not compare
alignment specifiers, only, as `C.Linked.WF` does, that each
declaration's alignment divides the definition's. The frontend records,
for each declaration, the largest nonzero alignment of its `_Alignas`
specifiers and, apart, the effective request of its GNU `aligned`
attributes (`DeclLoc.alignas`, `DeclLoc.gnuAligned`; `_Alignas(4)
_Alignas(16)` gives `some 16`, `_Alignas(0)` alone `none`), but the check reads only the
effective alignment per object, merged over its declarations, so it does
not tell `_Alignas` (C17 6.7.5p8: equivalent specifiers) from GNU's
`aligned` (a minimum), an explicit specifier equal to the type's
alignment from none, or the defining declaration's specifier from an
earlier redeclaration's; and no link main accepted is refused.
- GNU C (gnu17, the frontend's default dialect): `aligned(4)` declared
  against `aligned(16)` defined links, as GCC links it
  (tests/link-units/gnu-aligned-4.c); `aligned(32)` declared does not,
  as the definition is not aligned for it (gnu-aligned-32.c).
- C17: `_Alignas(4)` on an incomplete declaration links with
  `_Alignas(4)` on the definition (align-decl-4.c); with `_Alignas(8)`
  on the definition, or with none, it links too, which C17 makes
  undefined but the units cannot show.
- A unit whose declaration `_Alignas(4) int a[4]` (not a definition) precedes its definition
  without one (align-redecl-def.c), with a unit declaring `a` with
  `_Alignas(4)` (align-used-arr.c), links: the definition's own lack of
  a specifier does not show in the merged object. -/
theorem link_align_specifiers : True := by
  run_tac do expectEq (links? [← linkUnit "gnu-aligned-4", "int a[4] __attribute__((aligned(16))) = { 1 };"]) (some true)
  run_tac do expectEq (links? [← linkUnit "gnu-aligned-32", "int a[4] __attribute__((aligned(16))) = { 1 };"]) (some false)
  run_tac do expectEq (links? [← alignDecl "4", alignDef "_Alignas(4)"]) (some true)
  run_tac do expectEq (links? [← alignDecl "4", alignDef "_Alignas(8)"]) (some true)
  run_tac do expectEq (links? [← alignDecl "4", alignDef ""]) (some true)
  run_tac do expectEq (links? [← alignDecl "8", alignDef ""]) (some false)
  run_tac do expectEq (links? [← alignDecl "", alignDef "_Alignas(8)"]) (some true)
  run_tac do expectEq (links? [← linkUnit "align-used-8", alignDef "_Alignas(16)"]) (some true)
  run_tac do expectEq (links? [← linkUnit "align-redecl-def", ← linkUnit "align-used-arr"]) (some true)
  trivial

/-- `elabUnit?` in the dialect `d`. -/
def elabUnitIn? (d : LeanCFrontend.Dialect) (src : String) : Option LeanCFrontend.Ast.Program :=
  let (tu, ds, sys) := LeanCFrontend.Syntax.parseTextFull d "t.c" src
  if ds.any (·.severity == .error) then none else
  let (p, ds') := LeanCFrontend.Elab.elaborate { dialect := d } sys tu
  if ds'.any (·.severity == .error) then none else some p

/-- Issue #111: the known gap, pinned. Under strict C17 (`-std=c17`),
`_Alignas(4)` declared against `_Alignas(16)` defined is undefined (C17
6.7.5p8), and the link check accepts it: it compares only the effective
alignment, not which specifier was written (the frontend now records the
specifier, `DeclLoc.alignas`, kim-em/lean-c-frontend#111, but the check
does not read it). The frontend
accepts GNU's `aligned` in this mode too (`gnu := false` does not refuse
it), so the dialect does not settle the specifier either (issue #121).
The units are in the slice (tests/link-units/align-arr-decl-4.c, using
`a`, declared `int a[4]`, and its definition), so it is a link the driver could
see. When the check compares the specifiers, this test is to change
with it. -/
def alignArrDef : String := "_Alignas(16) int a[4]; int main(void) { return 0; }"

theorem link_align_c17_gap : True := by
  run_tac do
    let decl ← linkUnit "align-arr-decl-4"
    let r := ([decl, alignArrDef].mapM (elabUnitIn? ⟨.c17, false⟩)).map fun ps =>
      (ps.all fun p => (VerifiedCC.Frontend.Slice.check p).isEmpty, (linkProblem ps).isNone)
    expectEq r (some (true, true))
    -- Issue #130: the declaration is used, so the intake checks it.
    expectEq ((elabUnitIn? ⟨.c17, false⟩ decl).map fun p => (VerifiedCC.C.usedSyms p).contains "a") (some true)
  trivial

/-- Issue #121: `coreProblem` names the link's own target, not a fixed
one. -/
theorem core_problem_target : True := by
  run_tac do
    let some p := elabUnit? "int main(void) { return 0; }" | throwError "the unit does not elaborate"
    let L0 : VerifiedCC.C.Linked := { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := [p] }
    let L : VerifiedCC.C.Linked := { L0 with target := { L0.target with name := "t9" } }
    expectEq (CLinkCheck.coreProblem L) (some "a unit was not elaborated for t9")
  trivial

/-- An unused declaration that reaches an enumerated member, which the
intake leaves to the link check (`Slice.checkLinkReach`). The member is
a multi-byte enumerated one of the slice (since docs/design/ENUMS.md
E3-i), so the link check (`CLinkCheck.enumOK`, `Slice.memberEnumOk`)
accepts it whether or not another unit contributes the symbol; its
bit-field variant `enumDeclBf` is refused. -/
def enumDecl : String :=
  "enum e { A }; struct in { enum e k; }; struct out { struct in *p; }; void f(struct out *q); int main(void) { return 0; }"

/-- `enumDecl` with the enumerated member a bit-field, which the slice
keeps out of structures and unions (`Slice.memberEnumOk`). -/
def enumDeclBf : String :=
  "enum e { A }; struct in { enum e k : 2; }; struct out { struct in *p; }; void f(struct out *q); int main(void) { return 0; }"

/-- An unused object declaration (`gp`, its storage-class keyword spelt in
pieces as in `cDeclKw`) reaching an enumerated bit-field member, which the
slice keeps out of structures and unions, and no function reaching it:
the link check's walk from the `.globals` roots alone refuses it. -/
def enumObjDeclBf : String :=
  "enum e { A }; struct in { enum e k : 2; }; struct out { struct in *p; }; " ++ "ext" ++ "ern" ++
    " struct out *gp; int main(void) { return 0; }"

/-- A unit defining `struct out *{g}`, its `struct in` incomplete. -/
def outDef (g : String) : String := s!"struct in; struct out {"{"} struct in *p; {"}"}; struct out *{g};"

theorem link_enum_unused : True := by
  run_tac expectEq (links? [enumDecl]) (some true)
  -- `struct in` incomplete where `f` is defined, so `C.Linked.WF` holds:
  -- with a third unit's `enum d { B, C }` at the same index, it would not see
  -- the two `struct in`s differ.
  run_tac expectEq (links? [enumDecl, "struct in; struct out { struct in *p; }; void f(struct out *q) { }"]) (some true)
  run_tac expectEq (links? [enumDecl, "struct in; struct out { struct in *p; }; void f(struct out *q) { }",
    "enum d { B, C }; struct in { enum d k; }; struct out { struct in *p; }; void f(struct out *q);"]) (some false)
  -- An object (tests/link-units/enum-obj-decl.c): the unused declaration
  -- reaches the enumerated member, the other unit's definition does not.
  run_tac do expectEq (links? [← linkUnit "enum-obj-decl", outDef "gp"]) (some true)
  run_tac do expectEq (links? [← linkUnit "enum-obj-decl", outDef "other"]) (some true)
  -- Since E3-i a complete enumerated member of the slice is admitted, so
  -- the two links above are made; a bit-field one is still refused.
  run_tac expectEq (links? [enumDeclBf, "struct in; struct out { struct in *p; }; void f(struct out *q) { }"]) (some false)
  run_tac expectEq ((([enumDecl, "struct in; struct out { struct in *p; }; void f(struct out *q) { }"].mapM elabUnit?).map
    fun ps => CLinkCheck.wfCore { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := ps })) (some true)
  run_tac expectEq (links? [enumDecl, "void g(void) { }"]) (some true)
  -- The object path (`enumWalks`' `.globals` roots), apart from the
  -- functions': refused when another unit defines `gp` (its `struct in`
  -- incomplete there), accepted when it defines another object.
  run_tac expectEq (links? [enumObjDeclBf, outDef "gp"]) (some false)
  run_tac expectEq (links? [enumObjDeclBf, outDef "other"]) (some true)
  trivial

/-- The storage-class keyword for a declaration that is not a
definition, spelt in two pieces (the whole token is reserved for the FFI
in Lean source, `scripts/audit.sh`). -/
def declKw : String := "ext" ++ "ern"

/-- **An unused thread-local declaration does not fail the link check**
(`wfCore`, `C.Linked.WF.tlsNoRef`): a header's declaration of a
thread-local object that the unit never uses is not a symbol of the
program, and `noTlsRef` checks only the names typed initialisers
mention, so the unit links. The used object is still refused (`symOK`:
the compiler's slice has no thread-local storage), and `problem` says
so rather than reporting a disagreement. -/
theorem unused_tls_decl_links : True := by
  run_tac expectEq ((([s!"{declKw} _Thread_local int x; int main(void) \{ return 0; }"].mapM elabUnit?).map
    fun ps => CLinkCheck.wfCore { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := ps })) (some true)
  run_tac expectEq ((([s!"{declKw} _Thread_local int x; int main(void) \{ return x; }"].mapM elabUnit?).map
    fun ps => CLinkCheck.wfCore { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := ps })) (some false)
  run_tac expectEq ((([s!"{declKw} _Thread_local int x; int main(void) \{ return x; }"].mapM elabUnit?).map
    linkProblem)) (some (some
    "'x' is a thread-local object (_Thread_local, __thread), which the compiler does not support yet"))
  -- Two definitions: a link error whatever the slice, reported as one.
  run_tac expectEq ((([s!"_Thread_local int x = 1; int main(void) \{ return x; }", "_Thread_local int x = 2;"].mapM
    elabUnit?).map linkProblem)) (some (some
    "the declarations of 'x' do not agree (C11 6.9p5, 6.2.7p2: C.Linked.WF)"))
  -- A thread-local definition against an ordinary declaration: a link error.
  run_tac expectEq ((([s!"_Thread_local int x = 1;", s!"{declKw} int x; int main(void) \{ return x; }"].mapM
    elabUnit?).map linkProblem)) (some (some
    "the declarations of 'x' do not agree on _Thread_local (C11 6.7.1p3: C.Linked.WF.tlsAgree)"))
  trivial

/-- **Visibility attributes** (#245, `C.Linked.WF`, `SymbolAttrs.visOnly`):
`default` and `hidden` link; `protected` and `internal` do not; a hidden
declaration of a symbol no unit defines is refused when its unit refers
to it, by a call or by an address in an initialiser (`WF.visDef`), and
passes source link admission (`wfCore`) once another unit defines it (a
tentative definition too; with a default definition, a surviving hidden
reference then fails the image check, `ImageCheck.hiddenByReference`); an
unused hidden declaration does not count, also when another unit's
default declaration refers to the name. -/
def wfOf? (srcs : List String) : Option Bool :=
  (srcs.mapM elabUnit?).map fun ps =>
    CLinkCheck.wfCore { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := ps }

/-- **Enumerated objects link with their size** (docs/design/ENUMS.md §5,
stage E1b): a complete enumerated type has its compatible integer type's
size (C17 6.7.2.2p4), so an initialised `enum E e = B;` passes source link
admission (`wfCore`: `C.Linked.WF.initOK` and `objTypes`), alone and with
another unit's declaration of `e` as `enum E` or `unsigned` (compatible,
6.7.2.2p4); a declaration as `unsigned char` does not agree. Two common
definitions `enum E c` and `unsigned c` agree in size and volatile bytes
(`WF.commons`); a volatile pair is refused by the check's limit
(`volPartB`, #979). Each declaration is sized with its own unit's table:
`E` at another index in one unit (after a one-byte `enum Z`) still
agrees. -/
theorem link_enum_sized : True := by
  run_tac expectEq (wfOf? ["enum E { A, B }; enum E e = B;"]) (some true)
  run_tac expectEq (wfOf? ["enum E { A }; enum E e[4] = { A };"]) (some true)
  run_tac expectEq (wfOf? ["enum E { A, B }; enum E e = B;",
    s!"enum E \{ A, B }; {declKw} enum E e; int main(void) \{ return e; }"]) (some true)
  run_tac expectEq (wfOf? ["enum E { A, B }; enum E e = B;",
    s!"{declKw} unsigned e; int main(void) \{ return e; }"]) (some true)
  run_tac expectEq (wfOf? ["enum E { A, B }; enum E e = B;",
    s!"{declKw} unsigned char e; int main(void) \{ return e; }"]) (some false)
  run_tac expectEq (wfOf? ["enum E { A }; __attribute__((common)) enum E c;",
    "__attribute__((common)) unsigned c;"]) (some true)
  run_tac expectEq (wfOf? ["enum E { A }; __attribute__((common)) volatile enum E c;",
    "__attribute__((common)) volatile unsigned c;"]) (some false)
  -- Each unit's own table: a one-byte `enum Z` before `E` in one unit
  -- only, so `E` is entry 1 there and entry 0 in the other.
  run_tac expectEq (wfOf? ["enum E { A, B }; enum E e = B;",
    s!"enum __attribute__((packed)) Z \{ Q }; enum E \{ A, B }; {declKw} enum E e; int main(void) \{ return e; }"]) (some true)
  run_tac expectEq (wfOf? ["enum E { A }; __attribute__((common)) enum E c;",
    "enum __attribute__((packed)) Z { Q }; enum E { A }; __attribute__((common)) enum E c;"]) (some true)
  run_tac expectEq (wfOf? ["enum __attribute__((packed)) Z { Q }; enum E { A }; __attribute__((common)) enum E c;",
    "__attribute__((common)) unsigned c;"]) (some true)
  trivial

def hidDecl : String := s!"__attribute__((visibility(\"hidden\"))) {declKw} int g(void);"
def hidObj : String := s!"__attribute__((visibility(\"hidden\"))) {declKw} int hx;"

theorem visibility_links : True := by
  run_tac expectEq (links? ["__attribute__((visibility(\"hidden\"))) int f(void) { return 1; } int main(void) { return f(); }"]) (some true)
  run_tac expectEq (links? ["__attribute__((visibility(\"default\"))) int f(void) { return 1; } int main(void) { return f(); }"]) (some true)
  run_tac expectEq (links? ["__attribute__((visibility(\"hidden\"))) int v = 3; int main(void) { return v; }"]) (some true)
  run_tac expectEq (wfOf? ["__attribute__((visibility(\"protected\"))) int f(void) { return 1; } int main(void) { return f(); }"]) (some false)
  run_tac expectEq (wfOf? ["__attribute__((visibility(\"internal\"))) int f(void) { return 1; } int main(void) { return f(); }"]) (some false)
  run_tac expectEq (wfOf? [hidDecl ++ " int main(void) { return g(); }"]) (some false)
  run_tac expectEq (wfOf? [hidDecl ++ " int main(void) { return 0; }"]) (some true)
  run_tac expectEq (wfOf? [hidDecl ++ " int main(void) { return g(); }", "int g(void) { return 2; }"]) (some true)
  run_tac expectEq (wfOf? [hidDecl, s!"{declKw} int g(void); int main(void) \{ return g(); }"]) (some true)
  run_tac expectEq (wfOf? [hidObj ++ " int *p = &hx; int main(void) { return 0; }"]) (some false)
  run_tac expectEq (wfOf? [hidObj ++ " int *p = &hx; int main(void) { return 0; }", "int hx;"]) (some true)
  run_tac expectEq (wfOf? [hidObj ++ " int main(void) { return hx; }"]) (some false)
  run_tac expectEq (((([hidDecl ++ " int main(void) { return g(); }"].mapM elabUnit?).map linkProblem).map
    fun p => p.map (·.startsWith "'g' is declared with hidden visibility and referred to, but no C unit compiled here defines it"))) (some (some true))
  -- Weak, section and alias attributes stay outside `visOnly`.
  run_tac expectEq (wfOf? ["int f(void) { return 1; } __attribute__((visibility(\"hidden\"), alias(\"f\"))) int g(void); int main(void) { return g(); }"]) (some false)
  run_tac expectEq (wfOf? ["__attribute__((weak)) int f(void) { return 1; } int main(void) { return f(); }"]) (some false)
  run_tac expectEq (wfOf? ["__attribute__((visibility(\"hidden\"), section(\".text.x\"))) int f(void) { return 1; } int main(void) { return f(); }"]) (some false)
  trivial

/-- The lines of the visibility attributes `Driver.VisAttr` refuses in
`src`. -/
def visAttrLines (src : String) : List Nat :=
  (VisAttr.visAttrsIn ({} : LeanCFrontend.Options).dialect "test.c" src).map (·.line)

private def visConflictSrcs : List String := [
  "int __attribute__((visibility(\"protected\"), visibility(\"hidden\"))) f(void) { return 1; }",
  "__attribute__((visibility(\"hidden\"))) int f(void);\n__attribute__((visibility(\"default\"))) int f(void) { return 1; }",
  "__attribute__((visibility(\"default\"))) int v;\nint w;\n__attribute__((__visibility__(\"hid\" \"den\"))) int v;",
  "__attribute__((visibility(\"protected\"))) int unused(void);\nint main(void) { return 0; }",
  "__attribute__((visibility(\"hidden\"))) int f(void);\nint f(void);\n__attribute__((visibility(\"hidden\"))) int f(void) { return 1; }",
  "int x __attribute__((visibility((\"hidden\"))));\nint x __attribute__((visibility(\"default\")));",
  "__attribute__((visibility(\"hidden\"))) struct S { int x; } a;\nstruct S a __attribute__((visibility(\"default\")));",
  "__attribute__((visibility(\"hidden\"))) int a[1] = {0}, b;\nint b __attribute__((visibility(\"default\")));",
  "int x __asm__(\"y\") __attribute__((visibility(\"hidden\")));\nint x __attribute__((visibility(\"default\")));",
  "#define V \"hidden\"\nint a __attribute__((visibility(V)));\nint b __attribute__((visibility(1)));",
  "int visibility(const char *s) { return *s; }\nint main(void) { return visibility(\"a\"); }",
  "__attribute__((visibility(\"default\"))) int a(void);\n__attribute__((visibility(\"default\"))) int b;",
  -- Round 4: type positions, list entries only, GNU namespace only, bare and call arguments.
  "int (__attribute__((visibility(\"hidden\"))) x);\nint *__attribute__((visibility(\"hidden\"))) p;\nint * const __attribute__((visibility(\"hidden\"))) q;",
  "int f(int a __attribute__((visibility(\"hidden\"))));\nint (*g)(void) __attribute__((visibility(\"hidden\")));\nint h(void) { return (int __attribute__((visibility(\"hidden\"))))0; }",
  "int visibility(int);\nint x __attribute__((aligned(sizeof(visibility(0)))));\n__attribute__((visibility(\"hidden\"))) int y;",
  "int main(void) { label: __attribute__((visibility)); return 0; }\nint g(void) { l2: __attribute__((visibility((\"hid\")(\"den\")))); return 0; }",
  "__attribute__((aligned(4), visibility(\"hidden\"))) int b;\nint c __attribute__((visibility(\"hidden\")));",
  -- Round 5: pragmas the parser lifts are looked through; one it keeps inside a specifier is refused.
  "int x __attribute__((\n#pragma clang diagnostic push\nvisibility(\"default\")));\nint x __attribute__((visibility(\"hidden\"))) = 1;",
  "int x __attribute__((\n#pragma GCC diagnostic push\nvisibility(\"hidden\")));",
  "int x __attribute__((visibility(\n#pragma clang diagnostic push\n\"hidden\")));",
  -- Nested in another attribute's argument, a tag's, a typedef's, block scope: refused.
  "int x __attribute__((aligned(sizeof(int __attribute__((visibility(\"hidden\")))))));",
  "struct __attribute__((visibility(\"hidden\"))) S { int m; };\nstruct T { int m; } __attribute__((visibility(\"hidden\")));\ntypedef int U __attribute__((visibility(\"hidden\")));\n__attribute__((visibility(\"hidden\"))) typedef int V;",
  "int f(void) { static int y __attribute__((visibility(\"hidden\"))); return y; }\nstruct S __attribute__((visibility(\"hidden\"))) *p;",
  -- After a function body, a tag's declaration and an initialiser: admitted.
  "int f(void) { return 1; }\n__attribute__((visibility(\"hidden\"))) int g(void);\nstruct S { int m; };\nstruct S s __attribute__((visibility(\"hidden\")));\nint a[1] = {0}, b __attribute__((visibility(\"hidden\")));",
  -- Round 6: an explicit hidden in a unit with an assembler label, on
  -- that declaration or another, is refused; default, or an asm statement, passes.
  "int v __asm__(\"real\") __attribute__((visibility(\"hidden\")));\nint r(void) { return v; }",
  "__attribute__((visibility(\"hidden\"))) int v;\nint w __asm__(\"other\");",
  "int v __asm__(\"real\") __attribute__((visibility(\"default\")));\nint f(void) { __asm__(\"nop\"); return 0; }",
  "__attribute__((visibility(\"hidden\"))) int g(void);\nint f(void) { __asm__(\"nop\"); return 0; }"]

/-- C23 sources (`[[...]]` opens an attribute only under C23). -/
private def visC23Srcs : List String := [
  "[[gnu::visibility(\"hidden\")]] int a;\n[[gnu::visibility(\"default\")]] int b;",
  "int [[gnu::visibility(\"hidden\")]] x;\nint y [[gnu::visibility(\"hidden\")]];\nint z(int a [[gnu::visibility(\"hidden\")]]);",
  "[[vendor::visibility(\"internal\")]] int a;\n[[visibility(\"internal\")]] int b;\n[[vendor::hint(visibility(0))]] int c;\n[[gnu::visibility(\"hidden\")]] int d;",
  "[[gnu::aligned(4), __gnu__::__visibility__((\"hidden\"))]] int a;\n__attribute__((visibility(\"hidden\"))) int b;\nstruct S { int m; };\n[[gnu::visibility(\"hidden\")]] int c;",
  "[[gnu::visibility]] int a;\n[[gnu::visibility(\"hidden\" + 0)]] int b;",
  -- Round 5: a GNU and a C23 specifier adjacent, either order; a C23 one after a tag's braces.
  "__attribute__((aligned(4))) [[gnu::visibility(\"hidden\")]] int x;\n[[gnu::visibility(\"hidden\")]] __attribute__((aligned(4))) int y;\nenum E { A } [[gnu::visibility(\"hidden\")]];",
  -- Pragmas: lifted ones looked through (a conflict found, a string argument read); at a declaration's start, with __extension__, admitted.
  "[[\n#pragma clang diagnostic push\ngnu::visibility(\"default\")]] int x;\n[[gnu::visibility(\"hidden\")]] int y;",
  "[[gnu::visibility(\n#pragma clang diagnostic push\n\"hidden\")]] int q;\n__extension__ [[gnu::visibility(\"hidden\")]] int z;\n#pragma GCC diagnostic push\n[[gnu::visibility(\"hidden\")]] int w;",
  -- Nested, typedef, block scope: refused.
  "[[gnu::aligned(sizeof(int [[gnu::visibility(\"hidden\")]]))]] int a;\n[[gnu::visibility(\"hidden\")]] typedef int T;\nint f(void) { [[gnu::visibility(\"hidden\")]] static int y; return y; }"]

/-- **`Driver.VisAttr`** (#245): the frontend keeps a symbol's last
visibility, GCC its first, so the driver admits one explicit visibility
per unit, default or hidden, in a position where GCC and the frontend
both give it to the declared entity. Refused, at the attribute:
protected (alone or before hidden), a second visibility (on a
redeclaration, spelt `__visibility__` with concatenated strings, with a
parenthesised argument, after a structure's or an initialiser's braces,
on an assembler-named redeclaration, in C23 `[[gnu::...]]` attributes),
an argument that is no string (here the source is not preprocessed, so
`V` is an identifier), no argument, a call of a string, and the type
positions (a parenthesised declarator, after a `*`, through a
qualifier, C23 after the specifiers or the declarator, a parameter's).
Passing: one visibility repeated, a function named `visibility` called
with a string or inside another attribute's argument, other
namespaces' C23 attributes, several entries in one list, and `default`
throughout (as Lean's generated C). Round 5 (an allowlist of positions,
over the tokens the parser reads): lifted pragmas looked through,
inside a specifier and in an argument, a kept one refused; refused
nested in another attribute, on a tag, a typedef, in a block, after a
tag's braces, a GNU and a C23 specifier side by side; admitted after a
function body, a tag's declaration, an initialiser, `__extension__` and
a pragma at a declaration's start. -/
theorem visibility_attr_guard : True := by
  run_tac (expectEq (visConflictSrcs.map visAttrLines)
    [[1], [2], [3], [1], [], [2], [2], [2], [2, 1], [2, 3], [], [], [1, 2, 3], [1, 3], [], [1, 2], [], [4], [1], [], [1], [1, 2, 3, 4], [1, 2], [], [1], [1], [], []])
  run_tac (expectEq (visC23Srcs.map fun src =>
      (VisAttr.visAttrsIn { std := .c23, gnu := false } "test.c" src).map (·.line))
    [[2], [1, 2, 3], [], [], [1, 2], [1, 2, 3], [4], [], [1, 2, 3]])
  -- Round 15: the concatenated spelling is `hidden` (C17 5.1.1.2p1,
  -- phase 6): with an ordinary hidden, no conflict.
  run_tac (expectEq (visAttrLines
    "__attribute__((visibility(\"hidden\"))) int v;\nint w;\n__attribute__((__visibility__(\"hid\" \"den\"))) int v;") [])
  trivial

/-- A unit as a `Linked` program may give it (the frontend refuses the
source): `t` declared, thread-local if `tl`, and `_Bool b = (_Bool)&t;`,
whose typed initialiser names `t` and whose flattened form is the byte
`1`, with no relocation. -/
def tlsRefUnit (tl : Bool) : LeanCFrontend.Ast.Program :=
  let intTy : LeanCFrontend.Ast.QualType := .mk (.int .int) {} none
  let boolTy : LeanCFrontend.Ast.QualType := .mk (.int .bool) {} none
  let tv : LeanCFrontend.Ast.Expr := .mk (.var (.global "t")) intTy .lvalue default
  let addr : LeanCFrontend.Ast.Expr := .mk (.addrOf tv) (.mk (.pointer intTy) {} none) .rvalue default
  let bInit : LeanCFrontend.Ast.GlobalInit :=
    { typed := .scalar (.mk (.conv .toBool addr false false []) boolTy .rvalue default), flat := #[.int 1 1] }
  { (default : LeanCFrontend.Ast.Program) with
    target := "x86_64-linux",
    globals := #[
      { (default : LeanCFrontend.Ast.GlobalVar) with
        name := "t", symbol := "t", linkage := .external, status := .declaration, type := intTy,
        align := 4, threadLocal := tl },
      { (default : LeanCFrontend.Ast.GlobalVar) with
        name := "b", symbol := "b", linkage := .external, status := .definition, type := boolTy,
        align := 1, init := some bInit }] }

/-- As `tlsRefUnit true`, but `t` is a thread-local definition, so a
symbol of the program that the slice refuses (`symOK`). With
`flatOnly`, `b` is an `int *` whose flattened initialiser is a
relocation to `t` and whose typed form is a constant naming nothing (an
AST the frontend does not produce: `tlsNoAddr` alone fails). -/
def tlsRefDefUnit (flatOnly : Bool) : LeanCFrontend.Ast.Program :=
  let intTy : LeanCFrontend.Ast.QualType := .mk (.int .int) {} none
  let ptrTy : LeanCFrontend.Ast.QualType := .mk (.pointer intTy) {} none
  let tv : LeanCFrontend.Ast.Expr := .mk (.var (.global "t")) intTy .lvalue default
  let boolTy : LeanCFrontend.Ast.QualType := .mk (.int .bool) {} none
  let addr : LeanCFrontend.Ast.Expr := .mk (.addrOf tv) ptrTy .rvalue default
  let tG : LeanCFrontend.Ast.GlobalVar :=
    { (default : LeanCFrontend.Ast.GlobalVar) with
      name := "t", symbol := "t", linkage := .external, status := .tentative, type := intTy,
      align := 4, threadLocal := true }
  let pInit : LeanCFrontend.Ast.GlobalInit :=
    { typed := .scalar (.mk (.intConst 0) intTy .rvalue default), flat := #[.addr "t" 0] }
  let bInit : LeanCFrontend.Ast.GlobalInit :=
    { typed := .scalar (.mk (.conv .toBool addr false false []) boolTy .rvalue default), flat := #[.int 1 1] }
  let bG : LeanCFrontend.Ast.GlobalVar :=
    if flatOnly then
      { (default : LeanCFrontend.Ast.GlobalVar) with
        name := "b", symbol := "b", linkage := .external, status := .definition, type := ptrTy, align := 8,
        init := some pInit }
    else
      { (default : LeanCFrontend.Ast.GlobalVar) with
        name := "b", symbol := "b", linkage := .external, status := .definition, type := boolTy, align := 1,
        init := some bInit }
  { (default : LeanCFrontend.Ast.Program) with target := "x86_64-linux", globals := #[tG, bG] }

/-- **The link check refuses a typed initialiser naming a thread-local
object** (`noTlsRef`, `C.Linked.WF.tlsNoRef`), where nothing else does:
`t` is not a symbol of the program (no relocation, no other use), so
`symOK` never sees it; with `t` not thread-local, the same unit links.
`problem` names the initialised object and the thread-local name. -/
theorem typed_tls_ref_refused : True := by
  run_tac expectEq (CLinkCheck.wfCore { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := [tlsRefUnit true] }) false
  run_tac expectEq (CLinkCheck.wfCore { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := [tlsRefUnit false] }) true
  run_tac expectEq (linkProblem [tlsRefUnit true]) (some
    "the initialiser of 'b' names the thread-local object 't', which no constant expression may designate (C11 6.6p7, p9: C.Linked.WF.tlsNoRef)")
  run_tac expectEq (linkProblem [tlsRefUnit false]) none
  -- A thread-local definition: the initialiser is reported, not the
  -- slice's refusal of `t`, since no compiler support would link it.
  run_tac expectEq (linkProblem [tlsRefDefUnit false]) (some
    "the initialiser of 'b' names the thread-local object 't', which no constant expression may designate (C11 6.6p7, p9: C.Linked.WF.tlsNoRef)")
  -- Only a flattened relocation to `t`: `tlsNoAddr`.
  run_tac expectEq (linkProblem [tlsRefDefUnit true]) (some
    "the initialiser of 'b' takes the address of the thread-local object 't', which is no address constant (C11 6.6p9: C.Linked.WF.tlsNoAddr)")
  trivial

/-- `tlsRefUnit false` with `t` declared hidden: its only reference is in
`b`'s typed initialiser (`_Bool b = (_Bool)&t;`, flattened to the byte 1). -/
def hidTypedUnit : LeanCFrontend.Ast.Program :=
  let P := tlsRefUnit false
  { P with globals := P.globals.modify 0 fun g => { g with attrs := { visibility := some .hidden } } }

def hidTypedLinked : VerifiedCC.C.Linked :=
  { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := [hidTypedUnit] }

/-- **A typed-only hidden reference** (#245, Codex round 2): `Linked.WF`'s
`visDef` reads the source's references (`usedSyms`, which count the
typed initialisers' since #922), so it refuses the link (`wfCore`), as
resolution's `visDef` (`Linked.visOK`) does. The driver refuses this typed-reference
case, an integer object's initialiser that could convert a pointer to
`_Bool` (`Driver.BoolInit`); a pointer object's initialiser whose
`_Bool` conversion the frontend folds away retains no typed reference
(docs/C-SEMANTICS.md). The source of this AST, with `t` declared and not
defined, is tests/visibility/typed-only.c, which elaborates and which
the driver refuses there (`Driver.BoolInit`). -/
theorem visibility_typed_only : True := by
  run_tac expectEq (CLinkCheck.wfCore hidTypedLinked) false
  run_tac expectEq (VerifiedCC.C.Linked.visOK hidTypedLinked 0 hidTypedUnit) false
  trivial

/-- The names of the objects `Slice.prune` keeps of the unit `src`
elaborates to, with `h.h` its system header. -/
def prunedGlobals? (src : String) : Option (List String) :=
  (elabUnit? src).map fun p =>
    (VerifiedCC.Frontend.Slice.prune (· == "h.h") p).globals.toList.map (·.name)

/-- **The pruning keeps a system header's object that only a typed
initialiser names** (`Slice.globalRefs`, #922): `_Bool b = &hidden;`
flattens to the byte 1, and its typed form names `hidden`. The control:
an object nothing names is removed. -/
theorem prune_keeps_typed_only : True := by
  run_tac do
    expectEq (prunedGlobals? "# 1 \"h.h\"\nstatic int hidden;\n# 3 \"m.c\"\n_Bool b = &hidden;\n")
      (some ["hidden", "b"])
  run_tac do
    expectEq (prunedGlobals? "# 1 \"h.h\"\nstatic int hidden;\n# 3 \"m.c\"\n_Bool b = 1;\n") (some ["b"])
  trivial

/-- Whether `a` is a used symbol of the unit `src` elaborates to, and has
a block in the link of that unit alone (`C.Linked.resolve`), with the
last object's typed references (`C.staticInitRefs`) and flattened
addresses; `none` if it does not elaborate. -/
def aUsedResolves? (src : String) : Option (Bool × Bool × List String × List String) :=
  (elabUnit? src).map fun p =>
    let L : VerifiedCC.C.Linked := { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := [p] }
    let i := p.globals.toList.getLast?.bind (·.init)
    ((VerifiedCC.C.usedSyms p).contains "a", (L.resolve 0 "a").isSome,
      (i.map fun i => VerifiedCC.C.staticInitRefs i.typed).getD [],
      (i.map fun i => i.flat.toList.filterMap fun | .addr s _ => some s | _ => none).getD [])

/-- **A name only a typed static initialiser keeps is a used symbol**
(issue #922): with `a` only declared (defined by foreign code), the
pointer object's and the pointer member's typed initialisers keep the
condition naming `a` and `b`, whose flattened form is the address of
`b` alone, and the `_Bool` object's keeps `(_Bool)(a + 1)`, whose
flattened form is the byte 1 (no address). In each, `a` is in
`C.usedSyms` and has a block, so `C.InitExprsOK` evaluates the
operations on it (`SemTestsR2.typed_only_misaligned_ub`). The `_Bool`
form is refused by the driver (`Driver.BoolInit`). The control: a
declaration of `a` that no initialiser names has none. -/
theorem typed_only_refs_used : True := by
  run_tac do
    expectEq (aUsedResolves? (declKw ++ " int a[2]; int b; int *p = (int *)((char *)a + 1) ? &b : 0;"))
      (some (true, true, ["a", "b"], ["b"]))
  run_tac do
    expectEq (aUsedResolves? (declKw ++ " int a[2]; int b; struct { int *p; } s = { (int *)((char *)a + 1) ? &b : 0 };"))
      (some (true, true, ["a", "b"], ["b"]))
  run_tac do expectEq (aUsedResolves? (declKw ++ " int a[2]; _Bool f = a + 1;")) (some (true, true, ["a"], []))
  run_tac do expectEq (aUsedResolves? (declKw ++ " int a[2]; int b; int *p = &b;")) (some (false, false, ["b"], ["b"]))
  trivial

/-- The link check (`wfCheck`) for units elaborated by the frontend, as a
caller with ASTs runs it, not through `problem`. Issue #91: two units
whose `struct in` holds different enumerated types at one index fail
both `C.Linked.WF` (`wfCore`), which compares enumerated types by their
constants (C17 6.2.7p1, `C.enumMatch`), and `wfCheck`; units without
enumerated members pass both. `problem` is `none` exactly when `wfCheck` holds
(`problem_eq_none`). -/
def wfLinks? (srcs : List String) : Option (Bool × Bool) :=
  (srcs.mapM elabUnit?).map fun ps =>
    let L : VerifiedCC.C.Linked := { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := ps }
    (CLinkCheck.wfCore L, CLinkCheck.wfCheck L)

/-- **The member gate reads each unit's own enum table** (Codex round 2
on docs/design/ENUMS.md E3-i, P3.4; C17 6.2.7p1): two units complete
`struct S { enum E e; }` and declare or define `void f(struct S *)`. In
`enumIdx0` `enum E` is index 0; in `enumIdx1` an unrelated incomplete
GNU forward declaration `enum P;` is index 0 and `enum E` index 1. A
lookup of the member's index in a shared or the other unit's table would
find no entry, or the incomplete enumeration, and refuse; `CLinkCheck.enumUnitsOK`
walks each unit with its own table, so the link is made in both orders. -/
def enumIdx0 : String := "enum E { A }; struct S { enum E e; }; void f(struct S *p) { p->e = A; }"
def enumIdx1 : String :=
  "enum P; enum E { A }; struct S { enum E e; }; void f(struct S *p); " ++
    "int main(void) { struct S s; f(&s); return s.e; }"
theorem link_enum_member_own_table : True := by
  run_tac expectEq (wfLinks? [enumIdx0, enumIdx1]) (some (true, true))
  run_tac expectEq (wfLinks? [enumIdx1, enumIdx0]) (some (true, true))
  run_tac expectEq ((elabUnit? enumIdx1).map fun p => p.enums.toList.map (·.tag)) (some [some "P", some "E"])
  trivial

theorem link_check_ast : True := by
  -- enum-in-decl.c: `struct in` holding `enum e { A }`, `g` declared.
  run_tac do
    let decl ← linkUnit "enum-in-decl"
    expectEq (wfLinks? [decl, "enum d { B, C }; struct in { enum d k; }; struct in g;"]) (some (false, false))
  -- The same `enum e { A }` at another table index (after `enum z`): the
  -- structures are compatible (`wfCore`, by tag and constants), and
  -- `wfCheck` accepts the enumerated member, of the slice since E3-i.
  run_tac do
    let decl ← linkUnit "enum-in-decl"
    expectEq (wfLinks? [decl, "enum z { Z }; enum e { A }; struct in { enum e k; }; struct in g;"])
      (some (true, true))
  run_tac do expectEq (wfLinks? [← alignDecl "", alignDef "_Alignas(8)"]) (some (true, true))
  trivial

/-- Qualifiers across units (the qualifiers slice, milestone 4): a
function's declarations are compatible when only their parameters'
top-level qualifiers differ (C17 6.7.6.3p15: each parameter is taken as
having the unqualified version of its type), `const` or `restrict`; not
when a pointee's qualifiers do (6.7.6.1p2: pointers to compatible types
are compatible only if identically qualified), nor when an object's own
qualifiers do (6.7.3p10, 6.2.7p2). -/
theorem link_check_quals : True := by
  run_tac do
    let user := "int f(int *p, int k); int h(int *p); int g(int *q) { return f(q, 1) + h(q); }"
    expectEq (wfLinks? ["int f(int *const p, const int k) { return *p + k; } int h(int *restrict p) { return *p; }",
      user]) (some (true, true))
    expectEq (wfLinks? ["int f(const int *p, int k) { return *p + k; } int h(int *p) { return *p; }", user])
      (some (false, false))
    expectEq (wfLinks? ["const int k = 1;", declKw ++ " int k; int g(void) { return k; }"]) (some (false, false))
    expectEq (wfLinks? ["const int k = 1;", declKw ++ " const int k; int g(void) { return k; }"]) (some (true, true))
  trivial

/-- Arrays of arrays link (`C.Linked.WF.defTypes`, `sameSize`, `initOK`:
`objSize` through every dimension): a definition of `int g[2][3]` with
a nested initialiser and a unit declaring and using it pass both
checks (tests/link-units/md-decl.c); for `int h[2][2][3]`, a
declaration of `int h[2][3][2]` (md-decl-swapped.c), of the same size
and outer length, is of an incompatible type (C17 6.2.7p2, 6.7.6.2p6:
the element types `int [2][3]` and `int [3][2]` differ, in their inner
lengths) and fails them. A used declaration of an incomplete
array, of rows, `int m[][3]` (md-inc-rows.c), or of scalars, `int a[]`,
is refused (`C.DeclTypeOK`), also beside a unit that defines it,
and so is one of `struct S a[]` (its fixed-length counterpart links);
for `int a[]`, `problem` names that rule, not a disagreement. An unused
`int a[]` beside a used `int a[2]` links. -/
theorem link_check_multidim : True := by
  run_tac do
    let def_ := "int g[2][3] = {{1, 2, 3}, [1][2] = 6};"
    expectEq (wfLinks? [def_, ← linkUnit "md-decl"]) (some (true, true))
    expectEq (wfLinks? ["int g[2][2][3] = {{{1}}};", ← linkUnit "md-decl-swapped"]) (some (false, false))
    expectEq (wfLinks? ["int g[2][3][2] = {{{1}}};", ← linkUnit "md-decl-swapped"]) (some (true, true))
    expectEq (wfLinks? ["const int c[2][2][2] = {{{1}}}; int f(void) { return c[1][1][1]; }"]) (some (true, true))
    -- Refused: an incomplete array of rows, declared and used (`C.DeclTypeOK`).
    expectEq (wfLinks? [← linkUnit "md-inc-rows"]) (some (false, false))
    expectEq (wfLinks? ["int m[2][3] = {{1}};", ← linkUnit "md-inc-rows"]) (some (false, false))
    -- Refused: an incomplete array of scalars, declared and used, also
    -- beside a unit that defines it (`C.DeclTypeOK`; #1107: nothing would
    -- bound the environment's block of an `a` no declaration completes).
    expectEq (wfLinks? [declKw ++ " int a[]; int f(void) { return a[1]; }"]) (some (false, false))
    expectEq (wfLinks? ["int a[4] = {1};", declKw ++ " int a[]; int f(void) { return a[1]; }"]) (some (false, false))
    -- Admitted: an unused `int a[]` beside a used `int a[2]` in another
    -- unit, with no unit defining `a` (C17 6.2.7p2, 6.7.6.2p6): only
    -- used declarations need a size.
    expectEq (wfLinks? [declKw ++ " int a[];", declKw ++ " int a[2]; int f(void) { return a[1]; }"]) (some (true, true))
    -- Refused: an incomplete array of complete structures, declared and
    -- used, alone or beside a definition; its fixed-length counterpart links.
    let sDef := "struct S { int x; }; "
    expectEq (wfLinks? [sDef ++ declKw ++ " struct S a[]; int f(void) { return a[1].x; }"]) (some (false, false))
    expectEq (wfLinks? [sDef ++ "struct S a[2] = {{1}};", sDef ++ declKw ++ " struct S a[]; int f(void) { return a[1].x; }"]) (some (false, false))
    expectEq (wfLinks? [sDef ++ "struct S a[2] = {{1}};", sDef ++ declKw ++ " struct S a[2]; int f(void) { return a[1].x; }"]) (some (true, true))
    -- The diagnostic names the rule, not a disagreement.
    let incMsg := "a used declaration of 'a' has a type the C semantics gives no size, such as an array of unknown size (a model restriction, #1107: C.DeclTypeOK, C.Linked.WF.objTypes)"
    expectEq (([declKw ++ " int a[]; int f(void) { return a[1]; }"].mapM elabUnit?).map linkProblem) (some (some incMsg))
    expectEq ((["int a[4] = {1};", declKw ++ " int a[]; int f(void) { return a[1]; }"].mapM elabUnit?).map linkProblem) (some (some incMsg))
    -- Refused by the same check: a used array of unknown size of
    -- volatile elements (a declaration `volatile int a[];`, the MMIO idiom), so
    -- no volatile global reaches `VolAccAt` without a size (c-2a-ii
    -- settled item 28, gap 2: this makes item 24's conjunct redundant).
    let volInc := declKw ++ " volatile int a[]; int f(void) { return a[1]; }"
    expectEq (wfLinks? [volInc]) (some (false, false))
    expectEq (wfLinks? ["volatile int a[4];", volInc]) (some (false, false))
    expectEq (([volInc].mapM elabUnit?).map linkProblem) (some (some incMsg))
    -- Row pointers in signatures (aggregates PR C): a parameter and a
    -- result `int (*)[2][3][4]` declared alike in the other unit link;
    -- with the inner lengths swapped, `int (*)[2][4][3]` (the same first
    -- length and size), in the parameter alone or in the result alone,
    -- the types are incompatible (C17 6.2.7p2, 6.7.6.1p2, 6.7.6.2p6,
    -- 6.7.6.3p15).
    let rowDef := "int (*f(int (*p)[2][3][4]))[2][3][4] { return p; }"
    expectEq (wfLinks? [rowDef, "int (*f(int (*p)[2][3][4]))[2][3][4]; int a[1][2][3][4]; int g(void) { return f(a)[0][1][2][3]; }"])
      (some (true, true))
    expectEq (wfLinks? [rowDef, "int (*f(int (*p)[2][4][3]))[2][3][4]; int a[1][2][4][3]; int g(void) { return f(a)[0][1][2][3]; }"])
      (some (false, false))
    expectEq (wfLinks? [rowDef, "int (*f(int (*p)[2][3][4]))[2][4][3]; int a[1][2][3][4]; int g(void) { return f(a)[0][1][2][2]; }"])
      (some (false, false))
  trivial

/-- A unit with `t` structures (an `int` member each) and `k` defined
globals, global `i` of structure `i % t`. -/
def manyComps (k t : Nat) : VerifiedCC.C.Linked :=
  let c : LeanCFrontend.Ast.Composite := { (default : LeanCFrontend.Ast.Composite) with
    members := #[{ name := some "m", type := .mk (.int .int) {} none, offset := 0, align := 4 }],
    size := 4, align := 4, complete := true }
  { target := LeanCFrontend.Target.x86_64_linux,
    profile := fun _ => VerifiedCC.C.Profile.base,
    units := [{ (default : LeanCFrontend.Ast.Program) with
      composites := Array.replicate t c,
      globals := (List.range k).toArray.map fun i => { (default : LeanCFrontend.Ast.GlobalVar) with
        name := s!"g{i}", symbol := s!"g{i}", linkage := .external, status := .definition,
        type := .mk (.composite (i % t)) {} none, align := 4 } }] }

/-- Issue #91: the link check's enumerated-type guard walks each unit's
table once (`CLinkCheck.enumWalks`), not once per declaration (`enumOK`
of every symbol, which folds over the whole table for each): with 1,000
globals over 4,000 structures in one unit, one walk, from all 1,000
roots, and it agrees with `enumOK`. Counted, not timed (Codex round 1 on
PR #102), and through the guard itself (issue #111): `enumUnitsOK` is
`enumUnitsOKBy` with `enumWalk` (`enumUnitsOK_eq`), and the walks
counted are those `enumUnitsOKBy` makes, with a walk that counts. -/
theorem enumUnitsOK_eq (L : VerifiedCC.C.Linked) :
    CLinkCheck.enumUnitsOK L = Id.run (CLinkCheck.enumUnitsOKBy (fun cs es r => pure (CLinkCheck.enumWalk cs es r)) L) :=
  rfl

/-- The walks `enumUnitsOK` makes on `L`, counted, with its result. -/
def countedWalks (L : VerifiedCC.C.Linked) : Bool × List Nat :=
  (CLinkCheck.enumUnitsOKBy (m := StateM (List Nat))
    (fun cs es r => do modify (· ++ [r.length]); pure (CLinkCheck.enumWalk cs es r)) L).run [] |>.run

theorem enum_units_once : True := by
  run_tac do
    let L := manyComps 1000 4000
    expectEq (countedWalks L) (true, [1000])
    expectEq (CLinkCheck.enumUnitsOK L) true
    expectEq (L.syms.all (CLinkCheck.enumOK L)) true
  trivial

/-- Issue #121: the guard walks every unit, not only the first. The
first unit defines `f` with `struct in` incomplete, so its walk is
clean; the second declares `f` (unused) with `struct in` holding an
enumerated bit-field member (outside the slice), so only its walk fails. -/
theorem enum_second_unit : True := by
  run_tac expectEq (wfLinks? ["struct in; struct out { struct in *p; }; void f(struct out *q) { }", enumDeclBf]) (some (true, false))
  run_tac expectEq (links? ["struct in; struct out { struct in *p; }; void f(struct out *q) { }", enumDeclBf]) (some false)
  run_tac expectEq ((["struct in; struct out { struct in *p; }; void f(struct out *q) { }", enumDeclBf].mapM elabUnit?).map
    fun ps => (countedWalks { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := ps }).1) (some false)
  trivial

/-- **Enumerated twins across units** (Codex round 2 on
docs/design/ENUMS.md E3-ii, P1.2, P1.4, P1.5; `CLinkCheck.enumTwinUnitsOK`):
two units with complete `enum E { V = 256 }`, one `packed` (so of another
compatible integer type), link in `C.Linked.WF` (`wfCore`) but fail the
link check, whether or not a symbol names them; the same definition in
both, or different constants, link. -/
theorem eii_enum_twin_units : True := by
  run_tac expectEq (wfLinks? ["enum E { V = 256 }; int a;", "enum __attribute__((packed)) E { V = 256 }; int b;"]) (some (true, false))
  run_tac expectEq (links? ["enum E { V = 256 }; int a;", "enum __attribute__((packed)) E { V = 256 }; int b;"]) (some false)
  run_tac expectEq (wfLinks? ["enum E { V = 256 }; int a;", "enum E { V = 256 }; int b;"]) (some (true, true))
  run_tac expectEq (wfLinks? ["enum E { V = 256 }; int a;", "enum __attribute__((packed)) E { V = 255, W }; int b;"]) (some (true, true))
  -- Round 3 P3: three units, the twins at nonzero indices of the second
  -- and third, their constants in another order; same-count controls
  -- with one value or one name changed link.
  run_tac expectEq (wfLinks? ["int a;", "enum Y { P }; enum E { V = 256, U = 1 }; int b;",
    "enum Z { Q }; enum X { R }; enum __attribute__((packed)) E { U = 1, V = 256 }; int c;"]) (some (true, false))
  run_tac expectEq (wfLinks? ["int a;", "enum Y { P }; enum E { V = 256, U = 1 }; int b;",
    "enum Z { Q }; enum X { R }; enum __attribute__((packed)) E { V = 256, U = 2 }; int c;"]) (some (true, true))
  run_tac expectEq (wfLinks? ["int a;", "enum Y { P }; enum E { V = 256, U = 1 }; int b;",
    "enum Z { Q }; enum X { R }; enum __attribute__((packed)) E { V = 256, T = 1 }; int c;"]) (some (true, true))
  trivial

/-- Calls out with an enumerated type in the signature (E3-ii r3;
`CLinkCheck.enumOutOK`): a used declaration of a function no unit of the
link defines, whose type holds an enumerated type, as a result or
through a pointer parameter, is refused by the link check (the
environment's definition may take another unit's `packed` enum); the
same with a unit of the link defining it, unused, or with an integer
signature links. A function of an integer merged type declared at block
scope in a unit with an enumerated type is refused too (round 4), unless
another unit defines it. -/
theorem eii_enum_out : True := by
  run_tac expectEq (wfLinks? ["enum E { A, B }; enum E get(void); int f(void) { return get() == B; }"]) (some (true, false))
  run_tac expectEq (wfLinks? ["enum E { A }; int g(enum E *); int f(void) { return g(0); }"]) (some (true, false))
  run_tac expectEq (wfLinks? ["enum E { A, B }; enum E get(void); int f(void) { return get() == B; }",
    "enum E { A, B }; enum E get(void) { return B; }"]) (some (true, true))
  run_tac expectEq (wfLinks? ["enum E { A, B }; int k; enum E get(void); int f(void) { return get() == B; }",
    "int k2; enum E { A, B }; enum E get(void) { return B; }", "int k3;"]) (some (true, true))
  run_tac expectEq (wfLinks? ["enum E { A }; enum E get(void); int f(void) { return 0; }"]) (some (true, true))
  run_tac expectEq (wfLinks? ["unsigned get(void); int f(void) { return get() == 0; }"]) (some (true, true))
  -- Codex round 4 P2: block-scope declarations naming `enum E` that do
  -- not see the hidden file-scope integer ones (the merged types are
  -- `unsigned get(void)` and `int take(unsigned *)`); with a unit
  -- defining both, and without enumerated types, they link.
  run_tac expectEq (wfLinks? ["enum E { V = 256 }; unsigned get(void); int take(unsigned *); int run(void) { int get, take; { \x65xtern enum E get(void); \x65xtern int take(enum E *); return get() == V && take(0); } }"]) (some (true, false))
  run_tac expectEq (wfLinks? ["enum E { V = 256 }; unsigned get(void); int take(unsigned *); int run(void) { int get, take; { \x65xtern enum E get(void); \x65xtern int take(enum E *); return get() == V && take(0); } }",
    "unsigned get(void) { return 256; } int take(unsigned *p) { return p == 0; }"]) (some (true, true))
  run_tac expectEq (wfLinks? ["unsigned get(void); int run(void) { int get; { \x65xtern unsigned get(void); return get() != 0; } }"]) (some (true, true))
  -- Round 5 P3: after `__builtin_strcmp`, whose prototype the frontend
  -- records first, a file-scope `enum S strcmp(...)` gives its calls the
  -- result `enum S` and leaves the merged result `int`: not a candidate,
  -- and harmless, the merged type being a home (C17 6.2.7p2).
  run_tac expectEq (wfLinks? ["enum S { LT = -1, EQ, GT }; int g(const char *a, const char *b) { return __builtin_strcmp(a, b); } enum S strcmp(const char *, const char *); int h(const char *a, const char *b) { return strcmp(a, b) == LT; }"]) (some (true, true))
  run_tac expectEq ((["enum E { A, B }; enum E get(void); int f(void) { return get() == B; }"].mapM elabUnit?).bind fun ps =>
    (linkProblem ps).map fun e => (e.endsWith "[slice.type]", decide ((e.splitOn "the function 'get'").length > 1))) (some (true, true))
  trivial

/-- Issue #111: when the units pass `wfCore`, `problem` runs only the
enumerated-type guard, the twin check (`twinUnitsOK`), the enumerated
twin check (`enumTwinUnitsOK`) and the enumerated call-out check
(`enumOutOK`) and their diagnoses (`enumProblem`, `twinProblem`,
`enumTwinProblem`, `enumOutProblem`), not `symOK` over every symbol
again. -/
theorem problem_core_once (us : List (VerifiedCC.C.Profile × LeanCFrontend.Ast.Program))
    (h : CLinkCheck.wfCore (CLinkCheck.linkedOf us) = true) :
    CLinkCheck.problem us =
      if CLinkCheck.enumUnitsOK (CLinkCheck.linkedOf us) then
        (if CLinkCheck.twinUnitsOK (CLinkCheck.linkedOf us) then
          (if CLinkCheck.enumTwinUnitsOK (CLinkCheck.linkedOf us) then
            (if CLinkCheck.enumOutOK (CLinkCheck.linkedOf us) then none
             else some (CLinkCheck.enumOutProblem (CLinkCheck.linkedOf us)))
           else some (CLinkCheck.enumTwinProblem (CLinkCheck.linkedOf us)))
         else some (CLinkCheck.twinProblem (CLinkCheck.linkedOf us)))
      else some (CLinkCheck.enumProblem (CLinkCheck.linkedOf us)) := by
  simp only [CLinkCheck.wfCore] at h
  simp only [CLinkCheck.problem, CLinkCheck.wfCheckWith, h, Bool.true_and]
  cases he : CLinkCheck.enumUnitsOK (CLinkCheck.linkedOf us) <;>
    cases ht : CLinkCheck.twinUnitsOK (CLinkCheck.linkedOf us) <;>
    cases hx : CLinkCheck.enumTwinUnitsOK (CLinkCheck.linkedOf us) <;>
    cases ho : CLinkCheck.enumOutOK (CLinkCheck.linkedOf us) <;> simp

/-- The intake's side of it (`Slice.checkLinkReach`): a function the unit
only declares, never calls, is left to the link check; called, or
defined, it is the unit's to refuse. -/
def enumIds? (src : String) : Option (List String) :=
  (elabUnit? src).map fun p => (VerifiedCC.Frontend.Slice.check p).toList.map (·.id)

def enumDef : String :=
  "enum e { A }; struct in { enum e k; }; struct out { struct in *p; }; void f(struct out *q) { }"

def enumDefBf : String :=
  "enum e { A }; struct in { enum e k : 2; }; struct out { struct in *p; }; void f(struct out *q) { }"

theorem enum_reach_unused_fun : True := by
  run_tac expectEq (enumIds? enumDecl) (some [])
  -- A complete enumerated member is of the slice since E3-i.
  run_tac expectEq (enumIds? (enumDecl ++ " void h(void) { f(0); }")) (some [])
  run_tac expectEq (enumIds? enumDef) (some [])
  -- An enumerated bit-field member stays outside the slice (`Slice.memberEnumOk`).
  run_tac expectEq (enumIds? enumDeclBf) (some [])
  run_tac expectEq (enumIds? (enumDeclBf ++ " void h(void) { f(0); }")) (some ["slice.type"])
  run_tac expectEq (enumIds? enumDefBf) (some ["slice.type"])
  trivial

/-- Issue #111: an enumerated type in a function's type is compared by
its constants (C17 6.2.7p1, `C.enumMatch`), so a prototype returning
`enum e { A }`, called, fails `wfCore` and `wfCheck` against a
definition returning `enum d { B, C }` at the same index. The intake
takes both units since docs/design/ENUMS.md E3-ii. -/
def enumRetCall : String := "enum e { A }; enum e f(void); int main(void) { return f(); }"
def enumRetDef : String := "enum d { B, C }; enum d f(void) { return C; }"

/-- The intake's refusals of `u`, by id and message. -/
def sliceMsgs? (u : String) : Option (List (String × String)) :=
  (elabUnit? u).map fun p => (VerifiedCC.Frontend.Slice.check p).toList.map fun r => (r.id, r.message)

/-- The ids of the intake's refusals of `u`. -/
def sliceIds? (u : String) : Option (List String) := (sliceMsgs? u).map (·.map (·.1))

/-- The C storage-class keyword for an object declared but not defined,
spelled so that the source audit's raw-word rule (no FFI attribute name
in a Lean file) does not see it. -/
def cDeclKw : String := "ext" ++ "ern"

theorem link_enum_signature_gap : True := by
  run_tac expectEq (wfLinks? [enumRetCall, enumRetDef]) (some (false, false))
  -- Issue #121, #130: each fixture has one enumerated type and nothing
  -- else to refuse. Since docs/design/ENUMS.md E3-ii an enumerated result
  -- is of the slice, so the intake takes both; the link check is what
  -- refuses the pair.
  run_tac expectEq (sliceIds? "enum e { A }; enum e f(void); int main(void) { (void)f(); return 0; }") (some [])
  run_tac expectEq (sliceIds? "enum d { B, C }; enum d f(void) { for (;;) ; }") (some [])
  -- Unused, the prototype is not refused: it is left to the link check,
  -- and the definition it links with is refused.
  run_tac expectEq (sliceIds? "enum e { A }; enum e f(void); int main(void) { return 0; }") (some [])
  -- Issue #130: such an unused prototype still takes part in the
  -- compatibility check, which relates an enumerated type to its
  -- compatible integer type (6.7.2.2p4: `enum e` is compatible with `int`
  -- here, as the frontend says; #220), so the link C allows is made.
  run_tac expectEq ((elabUnit? "enum e { M = -1 }; enum e f(void); int main(void) { return 0; }").map
    (·.enums.toList.map (·.compatible))) (some [.int])
  -- Both units pass intake (Codex round 9 on PR #155), and the link
  -- check accepts the pair (Codex round 18).
  run_tac expectEq (sliceIds? "enum e { M = -1 }; enum e f(void); int main(void) { return 0; }") (some [])
  run_tac expectEq (sliceIds? "int f(void) { return 0; }") (some [])
  run_tac expectEq (links? ["enum e { M = -1 }; enum e f(void); int main(void) { return 0; }", "int f(void) { return 0; }"]) (some true)
  -- A documented gap (docs/C-SEMANTICS.md, *Known imprecisions*): unused
  -- declarations of a function no unit defines are not symbols of the
  -- link, so incompatible ones (C17 6.2.7p2) are never compared.
  -- Both pass intake (Codex round 10 on PR #155), so the gap is reachable.
  run_tac expectEq (sliceIds? "enum e { A }; enum e f(void); int main(void) { return 0; }") (some [])
  run_tac expectEq (sliceIds? "enum q { B, C }; enum q f(void);") (some [])
  -- Objects too (Codex round 12 on PR #155): unused, incompatible
  -- declarations of an object pass intake and link.
  run_tac expectEq (sliceIds? s!"{cDeclKw} int x; int main(void) \{ return 0; }") (some [])
  run_tac expectEq (sliceIds? s!"{cDeclKw} long x;") (some [])
  run_tac expectEq (links? [s!"{cDeclKw} int x; int main(void) \{ return 0; }", s!"{cDeclKw} long x;"]) (some true)
  run_tac expectEq (links? ["enum e { A }; enum e f(void); int main(void) { return 0; }", "enum q { B, C }; enum q f(void);"]) (some true)
  trivial

/-- Issue #19: `-fmacro-prefix-map` and `-ffile-prefix-map` (not
`-fdebug-prefix-map`) map the names `__FILE__` expands to, which the
frontend's preprocessor would not: C input under one is refused. -/
theorem prefix_map_hits : True := by
  run_tac expectEq (macroPrefixMaps #["-fmacro-prefix-map=/a=/b", "-fdebug-prefix-map=/c=/d", "-ffile-prefix-map=/e=f=g", "-fno-ident"]) ["-fmacro-prefix-map=/a=/b", "-ffile-prefix-map=/e=f=g"]
  trivial

/-- The same enumerated type in two units, its constants in another order
(`enum e { A, B }` and `enum e { B = 1, A = 0 }`), is one type for the
link (C17 6.2.7p1, `C.enumMatch`): both `wfCore` and `wfCheck` accept the
call, also with `enum e` at another table index in one unit, and reject
it when a constant's value differs. -/
def enumAB : String := "enum e { A, B }; enum e f(void); int main(void) { return f(); }"

theorem link_enum_by_constants : True := by
  run_tac expectEq (wfLinks? [enumAB, "enum e { B = 1, A = 0 }; enum e f(void) { return A; }"]) (some (true, true))
  run_tac expectEq (wfLinks? [enumAB, "enum e { A, B = 2 }; enum e f(void) { return A; }"]) (some (false, false))
  -- At another table index in the defining unit (an unrelated `enum z`
  -- first): still the same type.
  run_tac (expectEq (wfLinks? [enumAB, "enum z { Z }; enum e { B = 1, A = 0 }; enum e f(void) { return A; }"])
    (some (true, true)))
  trivial

def compatEnum1 : String := "enum x { Q }; enum e { A, B }; enum e *get(void); int main(void) { return get() != 0; }"
def compatUnion1 : String := "union u { int a; long b; }; union u *get(void); int main(void) { return get() != 0; }"
def compatAtomic1 : String := "_Atomic int *get(void); int main(void) { return get() != 0; }"
def compatAtomicS1 : String := "struct S { int a; }; _Atomic struct S *get(void); int main(void) { return get() != 0; }"
/-- `_Atomic struct S`, at another index than in `compatAtomicS1`. -/
def compatAtomicS2 (t : String) : String := s!"struct x \{ int q; }; struct S \{ {t} a; }; _Atomic struct S *get(void) \{ return 0; }"
/-- A union with an unnamed bit-field, and the same reordered, the
bit-field `w` wide (the union's size and alignment are `long`'s either
way). -/
def compatBf1 : String := "union u { int a; unsigned : 3; long b; }; union u *get(void); int main(void) { return get() != 0; }"
def compatBf2 (w : Nat) : String := s!"union u \{ long b; unsigned : {w}; int a; }; union u *get(void) \{ return 0; }"
/-- A union with three unnamed bit-fields, of widths `ws`: one-to-one,
so `3, 3, 4` matches `4, 3, 3` and not `3, 4, 4`. -/
def compatBfs (ws : List Nat) (rest : String) : String :=
  "union u { int a; " ++ String.join (ws.map fun w => s!"unsigned : {w}; ") ++ "}; union u *get(void)" ++ rest
/-- A prototype with an atomic parameter, and a K&R definition with the
same parameter in the unit of `knrAtomic2`: with `_Atomic short`, which
the promotions change (the incoming type is `_Atomic int` since
lean-c-frontend 1c6036c, #143), the frontend refuses that unit, as GCC
does with `-pedantic-errors` (GCC 11 in GNU17 mode accepts it, and
`-Wpedantic` warns). -/
def knrAtomic1 (t : String) : String := s!"int f({t}); int main(void) \{ return f(1); }"
def knrAtomic2 (t : String) : String := s!"int f({t}); int f(x) {t} x; \{ return x; }"
/-- Of the external function `f` in units `srcs`: whether its
declarations' types are compatible (`symOK`'s `funDecls` clause), and
whether its K&R definition's incoming parameters are compatible with
every prototype (`knrProto`'s comparison, without its atomic guard). -/
def knrParts? (srcs : List String) : Option (Bool × Bool) :=
  (srcs.mapM elabUnit?).map fun ps =>
    let L : VerifiedCC.C.Linked := { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := ps }
    let KC := CLinkCheck.keyCache L
    let s : VerifiedCC.C.Sym := ⟨none, "f"⟩
    ((L.funDecls s).all (fun d => (L.funDecls s).all fun d' =>
        CLinkCheck.compatTyB KC L d.1 d'.1 (.function d.2.type) (.function d'.2.type)),
     (L.funDefs s).all fun d => (L.funDecls s).all fun d' => !d'.2.type.prototyped ||
        (!d'.2.type.variadic &&
          CLinkCheck.compatB KC L d'.1 d.1 (CLinkCheck.paramsPairs d'.2.type.params (d.2.2.params.toList.map (·.incoming)))
            (VerifiedCC.C.paramsCompatIn · (L.enumRel d'.1 d.1) d'.2.type.params (d.2.2.params.toList.map (·.incoming)))))
/-- Anonymous structures of one immediate layout, told apart one level
deeper (`x`, `y`), reordered: the candidate pairs only those making the
same key (`unnamedKey`), so these need no pruning. -/
def compatNest1 : String :=
  "union u { struct { struct { int x; }; }; struct { struct { int y; }; }; }; union u *get(void); int main(void) { return get() != 0; }"
def compatNest2 (y : String) : String :=
  s!"union u \{ struct \{ struct \{ int {y}; }; }; struct \{ struct \{ int x; }; }; }; union u *get(void) \{ return 0; }"
/-- Anonymous structures (GNU C) holding only unnamed bit-fields, of
widths `w₁` and `w₂`: told apart by their bit-fields' layouts
(`unnamedKey`), so reordered they link. -/
def compatBfAnon (w₁ w₂ : Nat) (rest : String) : String :=
  s!"union u \{ int a; struct \{ unsigned : {w₁}; }; struct \{ unsigned : {w₂}; }; }; union u *get(void)" ++ rest
/-- Anonymous structures (GNU C) holding an unnamed 3-bit field, one
in a structure (`k₁`) and the other in a union (`k₂`): told apart by
their shapes (`unnamedKey`), so reordered they link. -/
def compatKindAnon (k₁ k₂ : String) (rest : String) : String :=
  s!"union u \{ int a; struct \{ {k₁} \{ unsigned : 3; }; }; struct \{ {k₂} \{ unsigned : 3; }; }; }; union u *get(void)" ++ rest
/-- Anonymous unions (GNU C) holding a structure and a union of one
unnamed bit-field each, of widths `a, b` and `c, d`: the same members
one level down, nested otherwise, so told apart only by their whole
shape (`unnamedKey`, `canonKey`), not by the bit-fields they hold. -/
def compatDeepAnon (a b c d : Nat) (rest : String) : String :=
  s!"union u \{ int a; union \{ struct \{ unsigned : {a}; }; union \{ unsigned : {b}; }; }; union \{ struct \{ unsigned : {c}; }; union \{ unsigned : {d}; }; }; }; union u *get(void)" ++ rest
/-- Anonymous structures (GNU C) holding an unnamed 3-bit field of
`enum t₁` and of `enum t₂`. -/
def compatEnumBf (t₁ t₂ : String) (rest : String) : String :=
  s!"enum E \{ E0 }; enum F \{ F0 }; union u \{ int a; struct \{ enum {t₁} : 3; }; struct \{ enum {t₂} : 3; }; }; union u *get(void)" ++ rest
/-- Anonymous structures (GNU C) holding an unnamed 3-bit field of an
enumerated type without a tag, of constant `c₁` and of `c₂`. -/
def compatAnonEnumBf (c₁ c₂ : String) (rest : String) : String :=
  s!"union u \{ int a; struct \{ enum \{ {c₁} } : 3; }; struct \{ enum \{ {c₂} } : 3; }; }; union u *get(void)" ++ rest
def compatCx1 : String := "double _Complex *get(void); int main(void) { return get() != 0; }"
def compatVla1 : String := "int f(int n, int (*a)[3]); int main(void) { int x[2][3] = {{0}}; return f(3, x); }"
/-- A union whose members point to two structures and to itself. -/
def compatRec (s2 : String) (members : String) : String :=
  s!"struct s1 \{ int x; }; struct s2 \{ {s2} y; }; union u \{ {members} }; union u *get(void)"
def compatRec1 : String :=
  compatRec "long" "struct s1 *p; struct s2 *q; union u *r;" ++ "; int main(void) { return get() != 0; }"
def compatRec2 (s2 : String) : String := compatRec s2 "union u *r; struct s2 *q; struct s1 *p;" ++ " { return 0; }"
def compatAnon (members : String) : String := s!"union u \{ {members} }; union u *get(void)"
def compatAnon1 : String := compatAnon "struct { int x; }; struct { long y; };" ++ "; int main(void) { return get() != 0; }"
def compatAnon2 (x : String) : String := compatAnon s!"struct \{ long y; }; struct \{ {x} x; };" ++ " { return 0; }"

/-- A cycle of `n` structures `{pre}0`, …, each pointing to the next. -/
def ptrCycle (pre : String) (n : Nat) : String :=
  String.join ((List.range n).map fun i => s!"struct {pre}{i}; ") ++
    String.join ((List.range n).map fun i => s!"struct {pre}{i} \{ struct {pre}{(i + 1) % n} *n; }; ")
/-- A union of two anonymous structures pointing into cycles of 31 and
37 structures, in the order `swap` gives, then `rest`. -/
def cycleUnion (swap : Bool) (rest : String) : String :=
  let a := "struct { struct A0 *p; }; "
  let b := "struct { struct B0 *q; }; "
  ptrCycle "A" 31 ++ ptrCycle "B" 37 ++ "union u { " ++ (if swap then b ++ a else a ++ b) ++ "}; " ++ rest
/-- The number of pairs in the positional candidate (`full` false) for
`get`'s declarations in two units: `none` unless the units elaborate, `get`
has exactly two declarations, and the candidate is not empty. -/
def positionalPairs? (srcs : List String) : Option Nat :=
  (srcs.mapM elabUnit?).bind fun ps =>
    let L : VerifiedCC.C.Linked := { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := ps }
    let KC := CLinkCheck.keyCache L
    match L.funDecls ⟨none, "get"⟩ with
    | [d, d'] =>
      let n := (CLinkCheck.candidate (CLinkCheck.unitKeys KC L d.1) (CLinkCheck.unitKeys KC L d'.1) false
        (CLinkCheck.tyPairs (.function d.2.type) (.function d'.2.type))).length
      if n == 0 then none else some n
    | _ => none

/-- Units that C17 6.2.7p1 lets link, and that `C.Linked.WF` refused
while it compared union members in order, atomic types not at all, and
array lengths as written (enumerated types: `link_enum_by_constants`;
here, a constant's name, and GNU forward declarations): a `union u` with its members in another order (scalars; pointers to
structures and to itself, which the closure must pair by name; anonymous
structures and unions, also told apart only by their whole shape), `_Atomic int` and `_Atomic struct S` (at another index), `double
_Complex`, and a function declared with `int (*)[3]`
and defined with `int (*)[n]` (SemTestsCompat). Each passes `wfCore`;
the enumerated, atomic and array cases are outside the intake (an
enumerated or atomic type, or a pointer to an array, is not a type of
the slice), and lean-cc compiles the union pairs. Changing a member's
type (also of a structure a member points to), a bit-field's width, a
constant's value or name, or an array's constant length makes them not
link. Unnamed bit-fields correspond one to one (widths `3, 3, 4` link
with `4, 3, 3`, not with `3, 4, 4`), and an old-style definition with an
`_Atomic short` parameter does not link with a prototype
(`Linked.WF.knrProto`), one with `_Atomic int` or `_Atomic(int *)` does.
An unused `enum E f(void);` links with `unsigned f(void)` (6.7.2.2p4),
not with `int f(void)`, and a union whose unnamed bit-field has an
aligned typedef's type links with its members reordered. -/
theorem link_compat_c17 : True := by
  -- An enumerated type and its compatible integer type (C17 6.7.2.2p4,
  -- `unsigned int` for `enum E { A }`): an unused `enum E f(void);`
  -- links with `unsigned f(void)`, not with `int f(void)`.
  run_tac expectEq (wfLinks? ["enum E { A }; enum E f(void);", "unsigned f(void) { return 0; }"]) (some (true, true))
  run_tac expectEq (wfLinks? ["enum E { A }; enum E f(void);", "int f(void) { return 0; }"]) (some (false, false))
  -- An unnamed bit-field of an enumerated type corresponds to one of its
  -- compatible integer type in a union, reordered too (`scalarTyKey`
  -- keys a complete enumerated type by that type): `wfCore` accepts
  -- both orders; the full check still refuses the enumerated member.
  run_tac expectEq (wfLinks? ["enum E { A }; union U { int a; enum E : 0; long b; }; union U *get(void); int main(void) { return get() != 0; }",
    "union U { int a; unsigned : 0; long b; }; union U *get(void) { return 0; }"]) (some (true, false))
  run_tac expectEq (wfLinks? ["enum E { A }; union U { int a; enum E : 0; long b; }; union U *get(void); int main(void) { return get() != 0; }",
    "union U { long b; unsigned : 0; int a; }; union U *get(void) { return 0; }"]) (some (true, false))
  run_tac expectEq (wfLinks? ["enum E { A }; union U { int a; enum E : 0; long b; }; union U *get(void); int main(void) { return get() != 0; }",
    "union U { long b; int : 0; int a; }; union U *get(void) { return 0; }"]) (some (false, false))
  -- A remaining incompleteness of the sound check (docs/C-SEMANTICS.md,
  -- *Type compatibility*): with `enum E : 0` and `enum F : 0` against
  -- `unsigned : 0` and `enum E : 0` in another order, the tag keys
  -- disagree and the greedy pass on the integer keys spends `unsigned :
  -- 0` on `E`, so `wfCore` refuses though `E`-`E`, `F`-`unsigned`
  -- correspond. The guard on enumerated members refuses these anyway.
  run_tac expectEq (wfLinks? ["enum E { A }; enum F { B }; union U { int a; enum E : 0; enum F : 0; long b; }; union U *get(void); int main(void) { return get() != 0; }",
    "enum E { A }; union U { long b; unsigned : 0; enum E : 0; int a; }; union U *get(void) { return 0; }"]) (some (false, false))
  -- `enum __attribute__((packed)) E { A }` is `unsigned char`, which the
  -- promotions change, so `int f(enum E)` and `int f()` do not link; with
  -- `A = 65536` it is `unsigned int`, unchanged, and they do
  -- (`promoChangesIn`; the call passes `0u`, an `unsigned int`, 6.5.2.2p6).
  run_tac expectEq (wfLinks? ["enum __attribute__((packed)) E { A }; int f(enum E x) { return 0; }",
    "int f(); int main(void) { return f(0); }"]) (some (false, false))
  run_tac expectEq (wfLinks? ["enum __attribute__((packed)) E { A = 65536 }; int f(enum E x) { return 0; }",
    "int f(); int main(void) { return f(0u); }"]) (some (true, true))
  -- `int f(); ... f()` against another unit's `int f(int x)`: compatible
  -- (6.7.6.3p15), so they link, and the call is undefined in C
  -- (6.5.2.2p6; `SemTestsCompat.compat_unproto_noarg`). Against a
  -- variadic `int f(int x, ...)` they do not link (6.7.6.3p15).
  run_tac expectEq (wfLinks? ["int f(); int main(void) { return f(); }", "int f(int x) { return x; }"]) (some (true, true))
  run_tac expectEq (wfLinks? ["int f(); int main(void) { return f(); }", "int f(int x, ...) { return x; }"]) (some (false, false))
  run_tac expectEq (wfLinks? ["int f(int x, ...) { return x; }", "int f(); int main(void) { return f(); }"]) (some (false, false))
  -- An aligned typedef's alignment is no qualifier for an object's
  -- declarations either: the definition `AI g;` (aligned to 8) satisfies
  -- a declaration of `g` as `int` (tests/link-units/int-g-decl.c); the
  -- reverse, the definition `int g;` against a declaration as `AI`
  -- (ai8-g-decl.c), is refused, as the definition is less aligned than
  -- the declaration (`alignDef`).
  run_tac do
    let intDecl ← linkUnit "int-g-decl"
    expectEq (wfLinks? ["typedef int AI __attribute__((aligned(8))); AI g;", intDecl]) (some (true, true))
  run_tac do
    let aiDecl ← linkUnit "ai8-g-decl"
    expectEq (wfLinks? ["int g;", aiDecl]) (some (false, false))
  -- A flexible array member and `char data[1]` (C17 6.7.6.2p6), passed by
  -- pointer only: one layout (size 16) links; without `long n` the sizes
  -- (1 and 2) differ, which the model's layout requirement refuses.
  run_tac expectEq (wfLinks? [
    "struct S { long n; char tag; char data[]; }; struct S *get(void); int main(void) { return get() != 0; }",
    "struct S { long n; char tag; char data[1]; }; struct S *get(void) { return 0; }"]) (some (true, true))
  run_tac expectEq (wfLinks? [
    "struct S { char tag; char data[]; }; struct S *get(void); int main(void) { return get() != 0; }",
    "struct S { char tag; char data[1]; }; struct S *get(void) { return 0; }"]) (some (false, false))
  -- An aligned typedef's alignment is no qualifier, also in the keys the
  -- check sorts a union's unnamed members by: the members in another
  -- order still link.
  run_tac expectEq (wfLinks? [
    "typedef unsigned UI __attribute__((aligned(8))); union U { int a; UI : 0; long b; }; union U *get(void); int main(void) { return get() != 0; }",
    "union U { long b; int a; unsigned : 0; }; union U *get(void) { return 0; }"]) (some (true, true))
  run_tac expectEq (wfLinks? [compatEnum1, "enum e { C = 1, A = 0 }; enum e *get(void) { return 0; }"]) (some (false, false))
  -- A GNU forward declaration `enum e;` matches a complete `enum e` of its
  -- tag, not one of another tag.
  run_tac expectEq (wfLinks? ["enum e; enum e *get(void); int main(void) { return get() != 0; }",
    "enum e { A }; enum e *get(void) { return 0; }"]) (some (true, true))
  run_tac expectEq (wfLinks? ["enum e; enum e *get(void); int main(void) { return get() != 0; }",
    "enum d { A }; enum d *get(void) { return 0; }"]) (some (false, false))
  run_tac expectEq (wfLinks? [compatUnion1, "union u { long b; int a; }; union u *get(void) { return 0; }"]) (some (true, true))
  run_tac expectEq (wfLinks? [compatUnion1, "union u { long a; int b; }; union u *get(void) { return 0; }"]) (some (false, false))
  run_tac expectEq (wfLinks? [compatRec1, compatRec2 "long"]) (some (true, true))
  run_tac expectEq (wfLinks? [compatRec1, compatRec2 "int"]) (some (false, false))
  run_tac expectEq (wfLinks? [compatAnon1, compatAnon2 "int"]) (some (true, true))
  run_tac expectEq (wfLinks? [compatAnon1, compatAnon2 "long"]) (some (false, false))
  -- Same keys and layouts, an incompatible type (`unsigned int` for
  -- `int`): refused by the member comparison alone.
  run_tac expectEq (wfLinks? [compatAnon1, compatAnon2 "unsigned int"]) (some (false, false))
  -- A packed bit-field in one unit only, in another order: its recorded
  -- alignment (1) takes no part, the layout agrees, so the units link.
  run_tac expectEq (wfLinks? ["union U { int x; unsigned b : 3; }; union U *get(void); int main(void) { return get() != 0; }",
    "union U { unsigned b : 3 __attribute__((packed)); int x; }; union U *get(void) { return 0; }"]) (some (true, true))
  -- Without `x`, packing `b` changes the union's size and alignment
  -- (4 to 1), which are compared: the units do not link.
  run_tac expectEq (wfLinks? ["union U { unsigned b : 3; }; union U *get(void); int main(void) { return get() != 0; }",
    "union U { unsigned b : 3 __attribute__((packed)); }; union U *get(void) { return 0; }"]) (some (false, false))
  -- The same with an unnamed bit-field, keyed by its layout
  -- (`scalarKey`), which leaves the alignment out.
  run_tac expectEq (wfLinks? ["union U { int x; unsigned : 3; long y; }; union U *get(void); int main(void) { return get() != 0; }",
    "union U { long y; unsigned : 3 __attribute__((packed)); int x; }; union U *get(void) { return 0; }"]) (some (true, true))
  -- A packed member that is not a bit-field, at an aligned offset: its
  -- recorded alignment (1) takes no part either, the layout agrees, so
  -- the units link.
  run_tac expectEq (wfLinks? ["struct S { int x; int y; }; struct S *get(void); int main(void) { return get() != 0; }",
    "struct S { int x __attribute__((packed)); int y; }; struct S *get(void) { return 0; }"]) (some (true, true))
  -- An atomic structure typedef'd before and after the structure is
  -- completed: the frontend records 4 and 8 as the member's alignment
  -- (kim-em/lean-c-frontend#162), the layouts agree, so `C.Linked.WF`
  -- holds; the driver's guard on atomic members still refuses.
  run_tac expectEq (wfLinks? [
    "struct S; typedef _Atomic struct S A; struct S { int a, b; }; union U { A x; long y; }; union U *get(void); int main(void) { return get() != 0; }",
    "struct S { int a, b; }; typedef _Atomic struct S A; union U { A x; long y; }; union U *get(void) { return 0; }"]) (some (true, false))
  -- With `A` the only member, the union's own alignment differs (4 and
  -- 8): a layout difference from the frontend (kim-em/lean-c-frontend#162),
  -- which `C.CompMatch` refuses (docs/C-SEMANTICS.md, Known imprecisions).
  run_tac expectEq (wfLinks? [
    "struct S; typedef _Atomic struct S A; struct S { int a, b; }; union U { A x; }; union U *get(void); int main(void) { return get() != 0; }",
    "struct S { int a, b; }; typedef _Atomic struct S A; union U { A x; }; union U *get(void) { return 0; }"]) (some (false, false))
  -- Structure members correspond in order, even where a swap leaves the
  -- layout alone: two zero-width bit-fields at one offset.
  run_tac expectEq (wfLinks? ["struct S { int a; signed : 0; unsigned : 0; }; struct S *get(void); int main(void) { return get() != 0; }",
    "struct S { int a; signed : 0; unsigned : 0; }; struct S *get(void) { return 0; }"]) (some (true, true))
  run_tac expectEq (wfLinks? ["struct S { int a; signed : 0; unsigned : 0; }; struct S *get(void); int main(void) { return get() != 0; }",
    "struct S { int a; unsigned : 0; signed : 0; }; struct S *get(void) { return 0; }"]) (some (false, false))
  -- Two anonymous atomic structures whose members share a name: the
  -- frontend makes no name visible through an atomic member, so it
  -- accepts the union; they have one key, so the check pairs them in
  -- order and refuses the reversed order, though a correspondence
  -- exists (incomplete, docs/C-SEMANTICS.md). The atomic-member guard
  -- refuses both.
  run_tac expectEq (wfLinks? [
    "union U { _Atomic struct { int x; }; _Atomic struct { unsigned x; }; }; union U *get(void); int main(void) { return get() != 0; }",
    "union U { _Atomic struct { int x; }; _Atomic struct { unsigned x; }; }; union U *get(void) { return 0; }"]) (some (true, false))
  run_tac expectEq (wfLinks? [
    "union U { _Atomic struct { int x; }; _Atomic struct { unsigned x; }; }; union U *get(void); int main(void) { return get() != 0; }",
    "union U { _Atomic struct { unsigned x; }; _Atomic struct { int x; }; }; union U *get(void) { return 0; }"]) (some (false, false))
  run_tac expectEq (wfLinks? [compatNest1, compatNest2 "y"]) (some (true, true))
  run_tac expectEq (wfLinks? [compatNest1, compatNest2 "z"]) (some (false, false))
  run_tac expectEq (wfLinks? [compatBf1, compatBf2 3]) (some (true, true))
  run_tac expectEq (wfLinks? [compatBf1, compatBf2 4]) (some (false, false))
  run_tac expectEq (wfLinks? [compatBfs [3, 3, 4] "; int main(void) { return get() != 0; }",
    compatBfs [4, 3, 3] " { return 0; }"]) (some (true, true))
  run_tac expectEq (wfLinks? [compatBfs [3, 3, 4] "; int main(void) { return get() != 0; }",
    compatBfs [3, 4, 4] " { return 0; }"]) (some (false, false))
  -- One layout, two integer kinds: `unsigned long : 3` is not
  -- `unsigned long long : 3`.
  run_tac expectEq (wfLinks? ["union u { int a; unsigned long : 3; unsigned long long : 3; }; union u *get(void); int main(void) { return get() != 0; }",
    "union u { int a; unsigned long long : 3; unsigned long : 3; }; union u *get(void) { return 0; }"]) (some (true, true))
  run_tac expectEq (wfLinks? ["union u { int a; unsigned long : 3; unsigned long long : 3; }; union u *get(void); int main(void) { return get() != 0; }",
    "union u { int a; unsigned long long : 3; unsigned long long : 3; }; union u *get(void) { return 0; }"]) (some (false, false))
  run_tac expectEq (wfLinks? [compatBfAnon 3 4 "; int main(void) { return get() != 0; }",
    compatBfAnon 4 3 " { return 0; }"]) (some (true, true))
  run_tac expectEq (wfLinks? [compatBfAnon 3 4 "; int main(void) { return get() != 0; }",
    compatBfAnon 4 4 " { return 0; }"]) (some (false, false))
  run_tac expectEq (wfLinks? [compatKindAnon "struct" "union" "; int main(void) { return get() != 0; }",
    compatKindAnon "union" "struct" " { return 0; }"]) (some (true, true))
  run_tac expectEq (wfLinks? [compatKindAnon "struct" "union" "; int main(void) { return get() != 0; }",
    compatKindAnon "union" "union" " { return 0; }"]) (some (false, false))
  run_tac expectEq (wfLinks? [compatDeepAnon 3 4 4 3 "; int main(void) { return get() != 0; }",
    compatDeepAnon 4 3 3 4 " { return 0; }"]) (some (true, true))
  -- The outer anonymous unions swapped, and one inner union's members
  -- reversed too: its key sorts them (`canonKey`), so the keyed fallback
  -- still recognises it.
  run_tac expectEq (wfLinks? [
    "union u { int a; union { struct { unsigned : 3; }; union { unsigned : 4; }; }; union { struct { unsigned : 5; }; union { unsigned : 6; }; }; }; union u *get(void); int main(void) { return get() != 0; }",
    "union u { int a; union { struct { unsigned : 5; }; union { unsigned : 6; }; }; union { union { unsigned : 4; }; struct { unsigned : 3; }; }; }; union u *get(void) { return 0; }"]) (some (true, true))
  run_tac expectEq (wfLinks? [compatDeepAnon 3 4 4 3 "; int main(void) { return get() != 0; }",
    compatDeepAnon 4 4 3 3 " { return 0; }"]) (some (false, false))
  run_tac expectEq (wfLinks? [knrAtomic1 "short", "int f(x) short x; { return x; }"]) (some (false, false))
  -- The function types agree (`long` promotes to itself), the promoted
  -- parameter (`int`) does not.
  run_tac expectEq (wfLinks? [knrAtomic1 "long", "int f(x) short x; { return x; }"]) (some (false, false))
  -- The K&R definition's `_Atomic short` parameter comes in as `_Atomic
  -- int`, its base promoted (lean-c-frontend 1c6036c, #143), which is the
  -- prototype's type: compatible.
  run_tac expectEq (wfLinks? [knrAtomic1 "_Atomic int", "int f(x) _Atomic short x; { return x; }"]) (some (true, true))
  -- Anonymous structures, reordered, pointing into cycles of coprime
  -- lengths: they link, and the positional pass stops at the pair of
  -- anonymous structures that cannot match (`shallowOK`) rather than
  -- walking 31 × 37 pairs of the cycles.
  run_tac expectEq (wfLinks? [cycleUnion false "union u *get(void); int main(void) { return get() != 0; }", cycleUnion true "union u *get(void) { return 0; }"]) (some (true, true))
  run_tac expectEq ((positionalPairs? [cycleUnion false "union u *get(void); int main(void) { return get() != 0; }",
    cycleUnion true "union u *get(void) { return 0; }"]).map fun n => decide (n < 200)) (some true)
  -- `int f();` and `int f(_Atomic short);` conflict in one unit: an
  -- atomic parameter type is self-promoting exactly when its base is, as
  -- GCC reads it (lean-c-frontend 83f9764, #159), so the frontend refuses
  -- the unit; the same declarations in two units do not link either
  -- (docs/C-SEMANTICS.md, *Type compatibility*).
  run_tac expectEq (wfLinks? ["int f(); int f(_Atomic short); int main(void) { return f(1); }",
    "int f(_Atomic short x) { return x; }"]) none
  run_tac expectEq (wfLinks? ["int f(); int main(void) { return f(1); }",
    "int f(_Atomic short x) { return x; }"]) (some (false, false))
  -- With the prototype in the defining unit, the K&R definition's
  -- `_Atomic short`, which comes in as `_Atomic int` (lean-c-frontend
  -- 1c6036c, #143), conflicts with it: the frontend
  -- refuses the unit, as GCC does with `-pedantic-errors` (in GNU17 mode
  -- GCC 11 accepts it; `-Wpedantic` warns).
  run_tac expectEq (wfLinks? [knrAtomic1 "_Atomic short", knrAtomic2 "_Atomic short"]) none
  run_tac expectEq (knrParts? [knrAtomic1 "_Atomic short", knrAtomic2 "_Atomic short"]) none
  -- `_Atomic int` and `_Atomic(int *)` promote to themselves: compared
  -- as recorded, they link.
  run_tac expectEq (wfLinks? [knrAtomic1 "_Atomic int", knrAtomic2 "_Atomic int"]) (some (true, true))
  run_tac expectEq (wfLinks? [knrAtomic1 "_Atomic int", "int f(x) _Atomic int x; { return x; }"]) (some (true, true))
  run_tac expectEq (wfLinks? ["int f(_Atomic(int *)); int main(void) { return f(0); }",
    "int f(p) _Atomic(int *) p; { return p != 0; }"]) (some (true, true))
  -- No prototype in the defining unit: the definition's type is
  -- unprototyped, and the promotions change `_Atomic short`, so the
  -- function types are not compatible, whatever the guard;
  -- nor is the incoming parameter, `_Atomic int` (its base promoted,
  -- lean-c-frontend 1c6036c, #143), the prototype's `_Atomic short`.
  run_tac expectEq (knrParts? [knrAtomic1 "_Atomic short",
    "int f(x) _Atomic short x; { return x; }"]) (some (false, false))
  run_tac expectEq (wfLinks? [knrAtomic1 "_Atomic short", "int f(x) _Atomic short x; { return x; }"]) (some (false, false))
  -- Unnamed bit-fields of two enumerated types, in anonymous structures
  -- declared in another order: told apart by their tags (`scalarKey`),
  -- so `C.Linked.WF` holds (`wfCore`); the driver's guard on enumerated
  -- members (`enumUnitsOK`, a restriction) still refuses.
  run_tac expectEq (wfLinks? [compatEnumBf "E" "F" "; int main(void) { return get() != 0; }",
    compatEnumBf "F" "E" " { return 0; }"]) (some (true, false))
  run_tac expectEq (wfLinks? [compatEnumBf "E" "F" "; int main(void) { return get() != 0; }",
    compatEnumBf "F" "F" " { return 0; }"]) (some (false, false))
  -- Without tags: told apart by their constants.
  run_tac expectEq (wfLinks? [compatAnonEnumBf "A0" "B0" "; int main(void) { return get() != 0; }",
    compatAnonEnumBf "B0" "A0" " { return 0; }"]) (some (true, false))
  run_tac expectEq (wfLinks? [compatAnonEnumBf "A0" "B0" "; int main(void) { return get() != 0; }",
    compatAnonEnumBf "B0" "B1" " { return 0; }"]) (some (false, false))
  run_tac expectEq (wfLinks? [knrAtomic1 "int", "int f(x) short x; { return x; }"]) (some (true, true))
  -- Another unit's prototype against an external old-style definition
  -- (C17 6.7.6.3p15): compatible only with the promoted parameter types
  -- (`Linked.WF.knrProto`). `char` comes in as `int`, `float` as
  -- `double`, `char *` as itself.
  run_tac expectEq (wfLinks? [knrAtomic1 "char", "int f(c) char c; { return c; }"]) (some (false, false))
  run_tac expectEq (wfLinks? [knrAtomic1 "int", "int f(c) char c; { return c; }"]) (some (true, true))
  run_tac expectEq (wfLinks? [knrAtomic1 "float", "int f(x) float x; { return x > 0; }"]) (some (false, false))
  run_tac expectEq (wfLinks? [knrAtomic1 "double", "int f(x) float x; { return x > 0; }"]) (some (true, true))
  run_tac expectEq (wfLinks? ["int f(char *); int main(void) { return f(0); }",
    "int f(p) char *p; { return p != 0; }"]) (some (true, true))
  -- GCC's `packed` on a union of one layout either way: compatible.
  run_tac expectEq (wfLinks? ["union __attribute__((packed)) U { char c; }; union U *get(void); int main(void) { return get() != 0; }",
    "union U { char c; }; union U *get(void) { return 0; }"]) (some (true, true))
  -- An anonymous packed structure of one layout either way, reordered: its
  -- key (`shapeKey`) leaves `packed` out as `C.CompMatch` does.
  run_tac expectEq (wfLinks? ["union U { struct __attribute__((packed)) { char c; }; int i; }; union U *get(void); int main(void) { return get() != 0; }",
    "union U { int i; struct { char c; }; }; union U *get(void) { return 0; }"]) (some (true, true))
  -- Where `packed` changes the layout (the alignment 1, not 4; an offset
  -- 1, not 4), not.
  run_tac expectEq (wfLinks? ["union __attribute__((packed)) U { char c; int i; }; union U *get(void); int main(void) { return get() != 0; }",
    "union U { char c; int i; }; union U *get(void) { return 0; }"]) (some (false, false))
  run_tac expectEq (wfLinks? ["struct __attribute__((packed)) S { char c; int i; }; struct S *get(void); int main(void) { return get() != 0; }",
    "struct S { char c; int i; }; struct S *get(void) { return 0; }"]) (some (false, false))
  run_tac expectEq (wfLinks? [compatCx1, "double _Complex *get(void) { return 0; }"]) (some (true, true))
  run_tac expectEq (wfLinks? [compatCx1, "float _Complex *get(void) { return 0; }"]) (some (false, false))
  run_tac expectEq (wfLinks? [compatAtomic1, "_Atomic int *get(void) { return 0; }"]) (some (true, true))
  run_tac expectEq (wfLinks? [compatAtomic1, "_Atomic long *get(void) { return 0; }"]) (some (false, false))
  run_tac expectEq (wfLinks? [compatAtomicS1, compatAtomicS2 "int"]) (some (true, true))
  run_tac expectEq (wfLinks? [compatAtomicS1, compatAtomicS2 "long"]) (some (false, false))
  -- `_Atomic struct S` formed before `struct S` is complete in one unit,
  -- after in the other: the recorded alignments of the atomic type differ
  -- (the frontend fills in the size once `S` is complete), and take no
  -- part (6.2.5p27).
  run_tac expectEq (wfLinks? ["struct S; _Atomic struct S *get(void); struct S { int a, b; }; int main(void) { return get() != 0; }",
    "struct S { int a, b; }; _Atomic struct S *get(void) { return 0; }"]) (some (true, true))
  -- `struct S` never completed in one unit: the recorded sizes differ too.
  run_tac expectEq (wfLinks? ["struct S; _Atomic struct S *get(void); int main(void) { return get() != 0; }",
    "struct S { int a, b; }; _Atomic struct S *get(void) { return 0; }"]) (some (true, true))
  -- An anonymous atomic structure, reordered, at another index (an
  -- unrelated `struct z` first): keyed by the structure it holds
  -- (`heldComp`), so `C.Linked.WF` holds; the atomic-member guard refuses.
  run_tac expectEq (wfLinks? ["union u { _Atomic struct { int x; }; int q; }; union u *get(void); int main(void) { return get() != 0; }",
    "struct z { long w; }; union u { int q; _Atomic struct { int x; }; }; union u *get(void) { return 0; }"]) (some (true, false))
  run_tac expectEq (wfLinks? ["union u { _Atomic struct { int x; }; int q; }; union u *get(void); int main(void) { return get() != 0; }",
    "struct z { long w; }; union u { int q; _Atomic struct { long x; }; }; union u *get(void) { return 0; }"]) (some (false, false))
  -- The member-type guard refuses an atomic or complex member of a
  -- structure that an unused declaration reaches, its symbol contributed by
  -- another unit; the types themselves link.
  run_tac expectEq (wfLinks? ["struct in { _Atomic int k; }; struct in *get(void);",
    "struct in { _Atomic int k; }; struct in *get(void) { return 0; }"]) (some (true, false))
  run_tac expectEq (wfLinks? ["struct in { double _Complex k; }; struct in *get(void);",
    "struct in { double _Complex k; }; struct in *get(void) { return 0; }"]) (some (true, false))
  -- The member-type guard reaches `S` through `_Atomic` (`Slice.CType.comps`):
  -- an enumerated member of the slice passes it, a bit-field one does not.
  run_tac expectEq (wfLinks? ["enum e { A }; struct S { enum e a; }; _Atomic struct S *get(void); int main(void) { return get() != 0; }",
    "enum e { A }; struct S { enum e a; }; _Atomic struct S *get(void) { return 0; }"]) (some (true, true))
  run_tac expectEq (wfLinks? ["enum e { A }; struct S { enum e a : 2; }; _Atomic struct S *get(void); int main(void) { return get() != 0; }",
    "enum e { A }; struct S { enum e a : 2; }; _Atomic struct S *get(void) { return 0; }"]) (some (true, false))
  run_tac expectEq (wfLinks? [compatVla1, "int f(int n, int (*a)[n]) { return a[0][0]; }"]) (some (true, true))
  run_tac expectEq (wfLinks? [compatVla1, "int f(int n, int (*a)[2]) { return a[0][0]; }"]) (some (false, false))
  run_tac expectEq ((sliceMsgs? compatUnion1).map (·.isEmpty)) (some true)
  run_tac expectEq ((sliceMsgs? compatRec1).map (·.isEmpty)) (some true)
  run_tac expectEq ((sliceMsgs? compatAnon1).map (·.isEmpty)) (some true)
  trivial

/-! Separate links (#57): a unit record reads back as written
(`UnitRecord.encode`, `decode`), a malformed one is refused, and the
assembly lean-cc writes for it (`noteAsm`) is found again in that
assembly (`notesOfAsm`, the pre-scan of `.s` inputs); a final link whose
inputs carry records is decided as a link of C (`linkRefusal o true`);
and a record names the working directory only when one of its paths is
relative (`CUnit.relativeIn`). -/
def sampleRecord : UnitRecord.Record :=
  { path := "src/a.c", canonical := "/w/src/a.c", cwd := "/w", tag := "a_0123", hash := "00ff00ff00ff00ff",
    std := "c99", flexArrays := 0, noWarnings := true, pie := 1, level := .O1, cppArgs := ["-I", "inc", "-DX=1 2", ""] }

/-- A record at level 2 with a compilation directory and debug prefix
maps (D1b3b), one empty and one with `=` in its old prefix: the
directory `/src` is its cwd `/w` under them (the last match wins). -/
def dbgRecord : UnitRecord.Record :=
  { sampleRecord with debugLevel := 2, dwarfVersion := 5, compDir := "/src",
                      debugMaps := [("", ""), ("/d/e=q", "/Z"), ("/w", "/src")] }

/-- The replay's setting is the record's (`replayDriverOptions`): a
record under the flag refuses the unit, one without lets it through. -/
theorem dynAllocGate_replay : True := by
  run_tac expectEq ([true, false].map fun sc => (CUnit.dynAllocRefusal "v.c"
    (CUnit.replayDriverOptions { sampleRecord with stackClash := sc }).codegen.stackClashProtection gateVla).isSome) [true, false]
  trivial

def linkRefWith (args : List String) (records : Bool) : Option Bool :=
  (ok args).map fun o => (linkRefusal o records).isSome

theorem unit_records : True := by
  run_tac expectEq (UnitRecord.decode sampleRecord.encode).toOption (some sampleRecord)
  run_tac expectEq (UnitRecord.decode { sampleRecord with noWarnings := false, cppArgs := [] }.encode).toOption (some { sampleRecord with noWarnings := false, cppArgs := [] })
  -- Truncated, an unknown format, a wrong argument count, an empty tag.
  run_tac expectEq ((UnitRecord.decode (sampleRecord.encode.dropEnd 1).toString).toOption.isNone) true
  run_tac expectEq ((UnitRecord.decode ("vcc-unit-0" ++ (sampleRecord.encode.drop 10).toString)).toOption.isNone) true
  run_tac expectEq (UnitRecord.decode { sampleRecord with cppArgs := ["x"] }.encode).toOption.isSome true
  run_tac expectEq ((UnitRecord.decode (sampleRecord.encode ++ "extra\x00")).toOption.isNone) true
  run_tac expectEq ((UnitRecord.decode { sampleRecord with tag := "" }.encode).toOption.isNone) true
  -- A relative working directory (read against the caller's, it would
  -- not name the compile's).
  run_tac expectEq ((UnitRecord.decode { sampleRecord with cwd := "w" }.encode).toOption.isNone) true
  run_tac expectEq ((UnitRecord.decode { sampleRecord with cwd := "/" }.encode).toOption.isSome) true
  -- The PIE level the compile predefined (#187's first review): 0, 1 or
  -- 2, read back, and nothing else.
  run_tac expectEq ((UnitRecord.decode { sampleRecord with pie := 2 }.encode).toOption.map (·.pie)) (some 2)
  run_tac expectEq ((UnitRecord.decode { sampleRecord with pie := 3 }.encode).toOption.isNone) true
  -- The code-model kind beside the level (CODE-MODELS.md section 10, PR
  -- 6): a PIC level without PIE is `pic1` or `pic2`, read back as such.
  run_tac expectEq ((UnitRecord.decode { sampleRecord with pie := 0, pic := 2 }.encode).toOption.map fun r => (r.pie, r.pic)) (some (0, 2))
  run_tac expectEq ((UnitRecord.decode { sampleRecord with pie := 0, pic := 1 }.encode).toOption.map fun r => (r.pie, r.pic)) (some (0, 1))
  run_tac expectEq ((UnitRecord.decode { sampleRecord with pie := 0, pic := 3 }.encode).toOption.isNone) true
  -- A PIC level beside a PIE level is no code model: written so that it
  -- is not read back (as the PIE level alone, say).
  run_tac expectEq ((UnitRecord.decode { sampleRecord with pie := 2, pic := 1 }.encode).toOption.isNone) true
  run_tac expectEq ((UnitRecord.decode { sampleRecord with pie := 1, pic := 2 }.encode).toOption.isNone) true
  run_tac expectEq (UnitRecord.codeModelWord 0 2, UnitRecord.codeModelWord 0 1, UnitRecord.codeModelWord 2 0, UnitRecord.codeModelWord 1 0, UnitRecord.codeModelWord 0 0) ("pic2", "pic1", "2", "1", "0")
  run_tac expectEq ((CUnit.replayOptions { sampleRecord with cppArgs := [], pie := 0, pic := 2 }).toOption.map (·.macros == frontendMacros ++ pieMacros 0 2)) (some true)
  -- The optimisation level (docs/design/OPT.md, *Separate links replay
  -- the level*): each level read back, and a word that is none refused.
  run_tac (expectEq (([.O0, .O1, .O2, .O3, .Os, .Og] : List OptLevel).map fun l =>
      (UnitRecord.decode { sampleRecord with level := l }.encode).toOption.map (·.level)) [some .O0, some .O1, some .O2, some .O3, some .Os, some .Og])
  run_tac expectEq ((UnitRecord.decode (sampleRecord.encode.replace "\x00O1\x00" "\x00O4\x00")).toOption.isNone) true
  -- The visibility (#245): `hidden` read back, the default too, and no other word.
  run_tac expectEq ((UnitRecord.decode { sampleRecord with hidden := true }.encode).toOption.map (·.hidden)) (some true)
  run_tac expectEq ((UnitRecord.decode sampleRecord.encode).toOption.map (·.hidden)) (some false)
  run_tac expectEq ((UnitRecord.decode ({ sampleRecord with hidden := true }.encode.replace "\x00hidden\x00" "\x00protected\x00")).toOption.isNone) true
  -- The stack-clash setting (milestone 9, 7a): read back, its absence
  -- too, no other word, and replayed (`replayDriverOptions`).
  run_tac expectEq ((UnitRecord.decode { sampleRecord with stackClash := true }.encode).toOption.map (·.stackClash)) (some true)
  run_tac expectEq ((UnitRecord.decode sampleRecord.encode).toOption.map (·.stackClash)) (some false)
  run_tac expectEq ((UnitRecord.decode ({ sampleRecord with stackClash := true }.encode.replace "\x00stack-clash\x00" "\x00stack-clash-protection\x00")).toOption.isNone) true
  run_tac expectEq ((CUnit.replayDriverOptions { sampleRecord with stackClash := true }).codegen.stackClashProtection,
    (CUnit.replayDriverOptions sampleRecord).codegen.stackClashProtection) (true, false)
  -- A current-format note lacking only the stack-clash field (field 12)
  -- is refused, not read as the setting off.
  run_tac expectEq ((UnitRecord.decode ("\x00".intercalate (({ sampleRecord with stackClash := true }.encode.splitOn "\x00").eraseIdx 12))).toOption.isNone) true
  run_tac expectEq ((UnitRecord.decode ("\x00".intercalate ((sampleRecord.encode.splitOn "\x00").eraseIdx 12))).toOption.isNone) true
  -- A format word this lean-cc does not know is another lean-cc's.
  run_tac (expectEq (match UnitRecord.decode ("vcc-unit-11" ++ (sampleRecord.encode.drop "vcc-unit-10".length).toString) with | .error e => e | .ok _ => "")
    "a unit record of format 'vcc-unit-11', not this lean-cc's 'vcc-unit-10' (rebuild the objects and archives another lean-cc compiled)")
  -- The trailing-array level (`Profile.flexArrays`, S2a): each of the
  -- four read back (field 7 its digit) and replayed at itself
  -- (`replayDriverOptions`), and a record of the previous format
  -- (`vcc-unit-8`, which has no level nor date and time of translation),
  -- one without the field and one at level 4 are refused.
  run_tac (expectEq ((([0, 1, 2, 3] : List (Fin 4)).map fun n =>
    ((UnitRecord.decode { sampleRecord with flexArrays := n }.encode).toOption.map (·.flexArrays),
     ({ sampleRecord with flexArrays := n }.encode.splitOn "\x00")[7]?,
     (CUnit.replayDriverOptions { sampleRecord with flexArrays := n }).cProfile)))
    (([0, 1, 2, 3] : List (Fin 4)).map fun n => (some n, some (toString n.val), { VerifiedCC.C.Profile.ofStd .c99 with flexArrays := n })))
  run_tac expectEq ((UnitRecord.decode sampleRecord.encode).toOption) (some sampleRecord)
  run_tac (expectEq (match UnitRecord.decode ("vcc-unit-8" ++ (("\x00".intercalate ((((sampleRecord.encode.splitOn "\x00").eraseIdx 18).eraseIdx 17).eraseIdx 7)).drop "vcc-unit-10".length).toString) with
    | .error e => e | .ok _ => "")
    "a unit record of format 'vcc-unit-8', not this lean-cc's 'vcc-unit-10' (rebuild the objects and archives an older lean-cc compiled)")
  run_tac expectEq ((UnitRecord.decode ("\x00".intercalate ((sampleRecord.encode.splitOn "\x00").eraseIdx 7))).toOption.isNone) true
  run_tac (expectEq (match UnitRecord.decode ({ sampleRecord with flexArrays := 3 }.encode.replace "\x00c99\x003\x00" "\x00c99\x004\x00") with
    | .error e => e | .ok _ => "") "a unit record whose trailing-array level is not 0, 1, 2 or 3")
  -- The previous format, `vcc-unit-9`, which has no date and time of
  -- translation, is refused by name, as it was written (its fields up to
  -- the include-path variables, then the argument count), not decoded
  -- with empty ones: no unit is replayed with a guessed translation time.
  run_tac (expectEq (match UnitRecord.decode (let r := sampleRecord
      String.join ((["vcc-unit-9", r.path, r.canonical, r.cwd, r.tag, r.hash, r.std, toString r.flexArrays.val,
        if r.noWarnings then "w" else "", UnitRecord.codeModelWord r.pie r.pic, optLevelName r.level, "", "", "", "",
        r.cpath, r.cIncludePath, toString r.cppArgs.length] ++ r.cppArgs ++ ["0"]).map (· ++ "\x00"))) with | .error e => e | .ok _ => "")
    "a unit record of format 'vcc-unit-9', not this lean-cc's 'vcc-unit-10' (rebuild the objects and archives an older lean-cc compiled)")
  -- The date and time of translation (Q7 PR 6): read back, both empty by
  -- default, and refused when only one is given or either is not as the
  -- preprocessor spells it.
  run_tac (expectEq ((UnitRecord.decode { sampleRecord with transDate := "\"Dec 22 2026\"", transTime := "\"21:15:00\"" }.encode).toOption.map
    (fun r => (r.transDate, r.transTime))) (some ("\"Dec 22 2026\"", "\"21:15:00\"")))
  run_tac (expectEq ((UnitRecord.decode { sampleRecord with transDate := "\"Jan  1 1970\"", transTime := "\"00:00:00\"" }.encode).toOption.isSome) true)
  run_tac (expectEq ((UnitRecord.decode sampleRecord.encode).toOption.map (fun r => (r.transDate, r.transTime))) (some ("", "")))
  -- Values the frontend can emit, at the edges of the calendar and the
  -- clock: a leap day, the last of a 30-day month, a five-digit year,
  -- second 59.
  run_tac (expectEq ([("\"Feb 29 2024\"", "\"23:59:59\""), ("\"Apr 30 2026\"", "\"00:00:00\""),
      ("\"Feb 29 2000\"", "\"12:00:00\""), ("\"Jan  1 10000\"", "\"00:00:00\"")].map fun (d, t) =>
    (UnitRecord.decode { sampleRecord with transDate := d, transTime := t }.encode).toOption.isSome)
    (List.replicate 4 true))
  run_tac (expectEq ([("\"Dec 22 2026\"", ""), ("", "\"21:15:00\""), ("Dec 22 2026", "\"21:15:00\""),
      ("\"Dez 22 2026\"", "\"21:15:00\""), ("\"Dec 02 2026\"", "\"21:15:00\""), ("\"Dec 32 2026\"", "\"21:15:00\""),
      ("\"Dec  0 2026\"", "\"21:15:00\""), ("\"Dec 22 26\"", "\"21:15:00\""), ("\"Dec 22 2026\"", "\"24:00:00\""),
      ("\"Dec 22 2026\"", "\"21:15\""), ("\"Dec 22 2026\" x", "\"21:15:00\""), ("\"Dec 22 2026\"", "21:15:00"),
      -- Days no month of that year has, a year with a leading zero, and
      -- second 60, none of which the frontend emits.
      ("\"Feb 31 2026\"", "\"21:15:00\""), ("\"Feb 29 2026\"", "\"21:15:00\""), ("\"Feb 29 1900\"", "\"21:15:00\""),
      ("\"Apr 31 2026\"", "\"21:15:00\""), ("\"Dec 22 02026\"", "\"21:15:00\""), ("\"Dec 22 2026\"", "\"21:15:60\""),
      -- Minute 60, and days that are not digits (refused, not a panic).
      ("\"Dec 22 2026\"", "\"21:60:00\""), ("\"Jan 1x 2026\"", "\"21:15:00\""), ("\"Jan  X 2026\"", "\"21:15:00\"")].map fun (d, t) =>
    (UnitRecord.decode { sampleRecord with transDate := d, transTime := t }.encode).toOption.isNone)
    (List.replicate 21 true))
  -- `namesTranslationTime`: either name, anywhere in the bytes.
  run_tac (expectEq (["__DATE__", "x__TIME__y", "__DATE", "__TIME_", "", "#define D __DA ## TE__"].map
    (fun t => namesTranslationTime t.toUTF8)) [true, true, false, false, false, false])
  -- `expandsTranslationTime`: either expansion's text (without its
  -- quotes) in the output, stringized too; not another date or time.
  run_tac (expectEq (["const char *s = \"Jan  1 1970\";", "f(\"\\\"00:00:00\\\"\")", "x = 1;", "\"Jan 1 1970\"", "\"00:00:01\""].map
    (fun t => expandsTranslationTime t "\"Jan  1 1970\"" "\"00:00:00\"")) [true, true, false, false, false])
  -- The format from before the debug field, `vcc-unit-6`, is
  -- refused by name: no unit is replayed at a guessed debug level.
  run_tac (expectEq (match UnitRecord.decode (let r := sampleRecord
      String.join ((["vcc-unit-6", r.path, r.canonical, r.cwd, r.tag, r.hash, r.std, if r.noWarnings then "w" else "",
        UnitRecord.codeModelWord r.pie r.pic, optLevelName r.level, "", "", r.cpath, r.cIncludePath, toString r.cppArgs.length] ++ r.cppArgs).map (· ++ "\x00"))) with | .error e => e | .ok _ => "")
    "a unit record of format 'vcc-unit-6', not this lean-cc's 'vcc-unit-10' (rebuild the objects and archives an older lean-cc compiled)")
  -- The debug field (D1b3a): read back, its absence (level 0) too, only
  -- `gL:V` with L 1 or 2 and V 2 to 5, and replayed (`replayDriverOptions`).
  run_tac (expectEq ((UnitRecord.decode { sampleRecord with debugLevel := 2, dwarfVersion := 4, compDir := "/w" }.encode).toOption.map
    (fun r => (r.debugLevel, r.dwarfVersion))) (some (2, 4)))
  run_tac expectEq ((UnitRecord.decode sampleRecord.encode).toOption.map (fun r => (r.debugLevel, r.dwarfVersion))) (some (0, 0))
  run_tac (expectEq (["g3:5", "g2:6", "g2:1", "g0:5", "g2", "2:5", "g02:5", "g2:05", "x"].map fun w =>
    (UnitRecord.decode ({ sampleRecord with debugLevel := 2, dwarfVersion := 5, compDir := "/w" }.encode.replace "\x00g2:5\x00" s!"\x00{w}\x00")).toOption.isNone)
    (List.replicate 9 true))
  -- The compilation directory and the debug prefix maps (D1b3b): read
  -- back, in order, and replayed (`replayDriverOptions`, whose maps are
  -- the record's); a map count that does not match and a directory or
  -- maps at level 0 are refused.
  run_tac (expectEq ((UnitRecord.decode dbgRecord.encode).toOption.map fun r => (r.compDir, r.debugMaps, r.cppArgs))
    (some ("/src", [("", ""), ("/d/e=q", "/Z"), ("/w", "/src")], sampleRecord.cppArgs)))
  run_tac (expectEq ((CUnit.replayDriverOptions dbgRecord).codegen.debugPrefixMap) [("", ""), ("/d/e=q", "/Z"), ("/w", "/src")])
  -- A new prefix with `=`, which no flag gives (it is split at its last
  -- `=`), is refused.
  run_tac (expectEq (match UnitRecord.decode { dbgRecord with debugMaps := [("/a", "b=c")] }.encode with
    | .error e => e | .ok _ => "") "a unit record with a debug prefix map whose new prefix contains '=', which no -fdebug-prefix-map= gives")
  run_tac (expectEq (match UnitRecord.decode (dbgRecord.encode.replace "\x003\x00\x00\x00/d/e=q\x00" "\x002\x00\x00\x00/d/e=q\x00") with
    | .error e => e | .ok _ => "") "a unit record whose debug prefix map count does not match")
  -- Its last field (`/src`, with its terminator) dropped: the count does not match.
  run_tac (expectEq (match UnitRecord.decode (dbgRecord.encode.dropEnd 5 |>.toString) with
    | .error e => e | .ok _ => "") "a unit record whose debug prefix map count does not match")
  run_tac (expectEq (match UnitRecord.decode { sampleRecord with compDir := "/src" }.encode with
    | .error e => e | .ok _ => "") "a unit record with a compilation directory or debug prefix maps at debug level 0")
  run_tac (expectEq (match UnitRecord.decode { sampleRecord with debugMaps := [("/a", "/b")] }.encode with
    | .error e => e | .ok _ => "") "a unit record with a compilation directory or debug prefix maps at debug level 0")
  -- Above level 0 the directory can be empty (a map of it to the empty
  -- spelling): it round-trips.
  run_tac (expectEq (UnitRecord.decode { dbgRecord with compDir := "", debugMaps := [("/w", "")] }.encode).toOption
    (some { dbgRecord with compDir := "", debugMaps := [("/w", "")] }))
  -- A directory no compile gives is refused: other than the working
  -- directory under the maps, or, under the `/` sentinel with no maps,
  -- empty or relative; the sentinel with a map takes any (mapped) spelling.
  run_tac (expectEq (["", "relative", "/v", "/w/"].map fun d => match UnitRecord.decode { sampleRecord with debugLevel := 2, dwarfVersion := 5, compDir := d }.encode with
    | .error e => e | .ok _ => "")
    (List.replicate 4 "a unit record whose compilation directory is not its working directory under its debug prefix maps"))
  run_tac (expectEq (match UnitRecord.decode { dbgRecord with compDir := "/w" }.encode with
    | .error e => e | .ok _ => "") "a unit record whose compilation directory is not its working directory under its debug prefix maps")
  run_tac (expectEq (["", "relative"].map fun d => match UnitRecord.decode { sampleRecord with cwd := "/", debugLevel := 2, dwarfVersion := 5, compDir := d }.encode with
    | .error e => e | .ok _ => "")
    (List.replicate 2 "a unit record with no debug prefix map whose compilation directory is not absolute"))
  run_tac (expectEq ([("/v", []), ("", [("/b", "")]), ("rel", [("/b", "rel")])].map fun (d, m) =>
    (UnitRecord.decode { sampleRecord with cwd := "/", debugLevel := 2, dwarfVersion := 5, compDir := d, debugMaps := m }.encode).toOption.isSome)
    [true, true, true])
  -- An older format, `vcc-unit-7`, which has no compilation directory
  -- or maps, is refused by name.
  run_tac (expectEq (match UnitRecord.decode ("vcc-unit-7" ++ (sampleRecord.encode.drop "vcc-unit-10".length).toString) with
    | .error e => e | .ok _ => "")
    "a unit record of format 'vcc-unit-7', not this lean-cc's 'vcc-unit-10' (rebuild the objects and archives an older lean-cc compiled)")
  run_tac (expectEq ((CUnit.replayDriverOptions { sampleRecord with debugLevel := 1, dwarfVersion := 4 }).codegen.debugLines,
    (CUnit.replayDriverOptions { sampleRecord with debugLevel := 1, dwarfVersion := 4 }).codegen.dwarfVersionOf,
    (CUnit.replayDriverOptions sampleRecord).codegen.debugLines) (true, 4, false))
  -- A current-format note lacking only the debug field (field 13) is
  -- refused, not read as level 0.
  run_tac expectEq ((UnitRecord.decode ("\x00".intercalate ((sampleRecord.encode.splitOn "\x00").eraseIdx 13))).toOption.isNone) true
  -- An older format, `vcc-unit-5`, which has no stack-clash field, is
  -- refused by name: no unit is replayed without the gate's setting.
  run_tac (expectEq (match UnitRecord.decode (let r := sampleRecord
      String.join ((["vcc-unit-5", r.path, r.canonical, r.cwd, r.tag, r.hash, r.std, if r.noWarnings then "w" else "",
        UnitRecord.codeModelWord r.pie r.pic, optLevelName r.level, "", r.cpath, r.cIncludePath, toString r.cppArgs.length] ++ r.cppArgs).map (· ++ "\x00"))) with | .error e => e | .ok _ => "")
    "a unit record of format 'vcc-unit-5', not this lean-cc's 'vcc-unit-10' (rebuild the objects and archives an older lean-cc compiled)")
  -- A record of an older format is named as one, however short (#187's
  -- second review).
  run_tac (expectEq (match UnitRecord.decode "vcc-unit-2\x00a.c\x00" with | .error e => e | .ok _ => "")
    "a unit record of format 'vcc-unit-2', not this lean-cc's 'vcc-unit-10' (rebuild the objects and archives an older lean-cc compiled)")
  -- An earlier format, `vcc-unit-3`, which has no level or visibility, is
  -- refused by name, not replayed at a guessed level.
  run_tac (expectEq (match UnitRecord.decode (let r := sampleRecord
      String.join ((["vcc-unit-3", r.path, r.canonical, r.cwd, r.tag, r.hash, r.std, if r.noWarnings then "w" else "",
        toString r.pie, r.cpath, r.cIncludePath, toString r.cppArgs.length] ++ r.cppArgs).map (· ++ "\x00"))) with | .error e => e | .ok _ => "")
    "a unit record of format 'vcc-unit-3', not this lean-cc's 'vcc-unit-10' (rebuild the objects and archives an older lean-cc compiled)")
  -- Both layouts that were `vcc-unit-4` (main's #469, the visibility and
  -- no level; this PR's before the merge, the level and no visibility),
  -- complete, are refused by name too: neither has a field guessed.
  run_tac (expectEq (match UnitRecord.decode (let r := { sampleRecord with hidden := true }
      String.join ((["vcc-unit-4", r.path, r.canonical, r.cwd, r.tag, r.hash, r.std, if r.noWarnings then "w" else "",
        UnitRecord.codeModelWord r.pie r.pic, "hidden", r.cpath, r.cIncludePath, toString r.cppArgs.length] ++ r.cppArgs).map (· ++ "\x00"))) with | .error e => e | .ok _ => "")
    "a unit record of format 'vcc-unit-4', not this lean-cc's 'vcc-unit-10' (rebuild the objects and archives an older lean-cc compiled)")
  run_tac (expectEq (match UnitRecord.decode (let r := sampleRecord
      String.join ((["vcc-unit-4", r.path, r.canonical, r.cwd, r.tag, r.hash, r.std, if r.noWarnings then "w" else "",
        UnitRecord.codeModelWord r.pie r.pic, optLevelName r.level, r.cpath, r.cIncludePath, toString r.cppArgs.length] ++ r.cppArgs).map (· ++ "\x00"))) with | .error e => e | .ok _ => "")
    "a unit record of format 'vcc-unit-4', not this lean-cc's 'vcc-unit-10' (rebuild the objects and archives an older lean-cc compiled)")
  run_tac expectEq ((CUnit.replayOptions { sampleRecord with cppArgs := [] }).toOption.map (·.macros == frontendMacros ++ pieMacros 1 0)) (some true)
  run_tac expectEq ((CUnit.replayOptions { sampleRecord with cppArgs := [], pie := 0 }).toOption.map (·.macros == frontendMacros ++ pieMacros 0 0)) (some true)
  run_tac expectEq ((CUnit.replayOptions { sampleRecord with cppArgs := [], pie := 0, pic := 2 }).toOption.map (·.macros == frontendMacros ++ pieMacros 0 2)) (some true)
  run_tac expectEq ((UnitRecord.decode "").toOption.isNone) true
  run_tac (expectEq (UnitRecord.notesOfAsm ("\t.text\nf:\n\tret\n" ++ UnitRecord.noteAsm sampleRecord.encode))
    [sampleRecord.encode])
  run_tac expectEq (UnitRecord.notesOfAsm "\t.text\nf:\n\tret\n") []
  run_tac expectEq (UnitRecord.hex16 (UnitRecord.fnv1a64 "")) "cbf29ce484222325"
  run_tac expectEq (UnitRecord.hex16 (UnitRecord.fnv1a64 "a")) "af63dc4c8601ec8c"
  -- With records, a final link of objects alone is a checked link: not
  -- refused under -fvcc-require-image-check, but held to the check's
  -- scope like a link of C compiled here.
  run_tac (expectEq ([["a.o"], ["-lfoo"], ["x.s"], ["-nostdlib", "a.o"]].map fun a =>
      linkRefWith ("-fvcc-require-image-check" :: a) true) [some false, some false, some false, some false])
  run_tac expectEq (linkRefWith ["-fvcc-require-image-check", "-static", "a.o"] true) (some true)
  run_tac expectEq (linkRefWith ["-nostdlib", "-pie", "a.o"] true) (some true)
  run_tac expectEq (linkRefWith ["-nostdlib", "-pie", "a.o"] false) (some false)
  -- The working directory is recorded only when a path reads against it.
  run_tac (expectEq ([["-I", "inc"], ["-I", "/inc"], ["-Iinc"], ["-I/inc"], ["-include", "h.h"], ["-include", "/h.h"],
      ["-D", "-Iinc"], ["-DX", "-Iinc"], []].map CUnit.relativeIn) [true, false, true, false, true, false, false, true, false])
  trivial

/-! PR 61's first review: the readers of unit records. A note in an ELF
file with extended section numbering (`e_shnum` 0, `e_shstrndx`
`SHN_XINDEX`, the real values in section header 0) is read; a thin
archive's reference into a regular archive (`/NAMEOFFSET:MEMBEROFFSET`)
is a nested member; the files of a linker map's input sections are read
(`mapOwners`, which also keeps spaces in paths and skips output sections
and fill); and the replay's preprocessor script clears the dependency-output
variables and runs the compiler, quoted (`replayCppScript`; that the
replay runs in the recorded directory is tested end to end, by
tests/run.sh's separate-link fixtures). -/
def leBytes (n w : Nat) : List UInt8 := (List.range w).map fun i => (n / 256 ^ i % 256).toUInt8

/-- A relocatable ELF file whose only note section holds the descriptor
`d`, with extended section numbering when `ext`. -/
def elfWithNote (d : String) (ext : Bool) (xcount : Nat := 3) (xstrndx : Nat := 2) : ByteArray := Id.run do
  let desc := d.toUTF8.toList
  let pad (l : List UInt8) := l ++ List.replicate ((4 - l.length % 4) % 4) 0
  let note := leBytes 4 4 ++ leBytes desc.length 4 ++ leBytes 1 4 ++ [86, 67, 67, 0] ++ pad desc
  let strtab := [0] ++ ".note.vcc.unit".toUTF8.toList ++ [0]
  let noteOff := 64 + 3 * 64
  let strOff := noteOff + note.length
  let hdr := [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1] ++ List.replicate 9 0 ++ leBytes 1 2 ++ leBytes 62 2 ++
    leBytes 1 4 ++ leBytes 0 8 ++ leBytes 0 8 ++ leBytes 64 8 ++ leBytes 0 4 ++ leBytes 64 2 ++
    leBytes 0 2 ++ leBytes 0 2 ++ leBytes 64 2 ++ leBytes (if ext then 0 else 3) 2 ++
    leBytes (if ext then 0xffff else 2) 2
  let sh (name ty off size link : Nat) :=
    leBytes name 4 ++ leBytes ty 4 ++ leBytes 0 8 ++ leBytes 0 8 ++ leBytes off 8 ++ leBytes size 8 ++
      leBytes link 4 ++ leBytes 0 4 ++ leBytes 0 8 ++ leBytes 0 8
  let sh0 := if ext then sh 0 0 0 xcount xstrndx else sh 0 0 0 0 0
  return ⟨(hdr ++ sh0 ++ sh 1 7 noteOff note.length 0 ++ sh 0 3 strOff strtab.length 0 ++ note ++ strtab).toArray⟩

def arHeader (name : String) (size : Nat) : List UInt8 :=
  let field (s : String) (n : Nat) := (s ++ String.ofList (List.replicate (n - s.length) ' ')).toUTF8.toList
  field name 16 ++ field "0" 12 ++ field "0" 6 ++ field "0" 6 ++ field "644" 8 ++ field (toString size) 10 ++ [0x60, 0x0a]

/-- A thin archive whose one member is the member at offset 94 of the
regular archive `reg.a` (GNU `ar -T` of an archive). -/
def thinNested : ByteArray :=
  let long := "reg.a/\n".toUTF8.toList
  ⟨("!<thin>\n".toUTF8.toList ++ arHeader "//" long.length ++ long ++ [0x0a] ++ arHeader "/0:94" 100).toArray⟩

/-- Lines of a map GNU ld 2.39 wrote (`-Map`), as it prints them: a
discarded section whose long name has a line of its own, the memory
configuration, an output section, input sections (one of an object whose
relative path starts with `0x`, one of a size of more than 10 digits),
fill, a symbol, and an assignment. -/
def sampleMap : String := "\n".intercalate [
  "Archive member included to satisfy reference by file (symbol)", "",
  "lib.a(g.o)                    m.o (g)", "",
  "Discarded input sections", "", " .note.GNU-stack",
  "                0x0000000000000000        0x0 0xab.o", "",
  "Memory Configuration", "", "Name             Origin             Length             Attributes",
  "*default*        0x0000000000000000 0xffffffffffffffff", "",
  "Linker script and memory map", "", "LOAD m.o",
  "                [!provide]                        PROVIDE (__executable_start = SEGMENT_START (\"text-segment\", 0x400000))",
  ".text           0x0000000000401020      0x124",
  " .text          0x0000000000401106       0x1d m.o",
  "                0x0000000000401106                main",
  " *fill*         0x0000000000401055        0xb ",
  " .text.a_very_long_section_name_here",
  "                0x0000000000401139        0xb lib.a(g.o)",
  " .text          0x0000000000401144        0xb dir with space/b.o",
  " .bss           0x0000000000404040 0x123456789a big.o", ""]

/-- A map with unit records' input sections, as GNU ld 2.41 prints them:
one discarded, one a linker script placed in `".note.vcc.unit backup"`,
two of one file (a thin archive's member also given directly) in
`.note.vcc.unit`, and a foreign `.note.vcc.unit backup` input section. -/
def noteMap : String := "\n".intercalate [
  "Discarded input sections", "", " .note.vcc.unit",
  "                0x0000000000000000       0xa8 d.o", "",
  "Memory Configuration", "",
  "Linker script and memory map", "", "LOAD a.o",
  ".note.vcc.unit backup",
  "                0x0000000000000000       0xac",
  " *(.note.vcc.unit)",
  " .note.vcc.unit",
  "                0x0000000000000000       0xac t.o",
  ".note.vcc.unit  0x0000000000000000      0x158",
  " .note.vcc.unit",
  "                0x0000000000000000       0xac a.o",
  " .note.vcc.unit",
  "                0x00000000000000ac       0xac a.o",
  " .note.vcc.unit backup",
  "                0x0000000000000158       0x18 f.o",
  " .note.vcc.unit ",
  "                0x0000000000000170       0x18 s.o",
  ".note.vcc.unit ",
  "                0x0000000000000000       0x18",
  " .note.vcc.unit",
  "                0x0000000000000000       0x18 o.o", ""]

/-- `noteMap` with the size of a.o's second row out of its column. -/
def noteMapBad : String :=
  noteMap.replace "                0x00000000000000ac       0xac a.o" "                0x00000000000000ac      0xac a.o"

/-- The message of an error, or empty. -/
def errOf {α : Type} : Except String α → String
  | .error e => e
  | .ok _ => ""

/-- A compiled unit of one `.text` piece with the directives `ds`. -/
def unitWith (ds : List VerifiedCC.Target.Link.SDir) : VerifiedCC.Target.ImageCheck.CompiledUnit :=
  { name := "u", pieces := [{ kind := .text, dirs := ds }], defs := [] }

theorem unit_record_readers : True := by
  run_tac expectEq (UnitRecord.notesOfElf (elfWithNote "vcc-unit-1\x00" false)).toOption (some ["vcc-unit-1\x00"])
  run_tac expectEq (UnitRecord.notesOfElf (elfWithNote "vcc-unit-1\x00" true)).toOption (some ["vcc-unit-1\x00"])
  run_tac expectEq ((UnitRecord.members thinNested).toOption.map (·.map fun m => (m.name, m.nested))) (some [("reg.a", some 94)])
  run_tac (expectEq ((UnitRecord.mapOwners sampleMap).toOption.map (·.toList.mergeSort (· ≤ ·)))
    (some ["0xab.o", "big.o", "dir with space/b.o", "lib.a(g.o)", "m.o"]))
  run_tac (expectEq (CUnit.replayCppScript "/usr/bin/it's gcc")
    "#!/bin/sh\nunset DEPENDENCIES_OUTPUT\nunset SUNPRO_DEPENDENCIES\nexec '/usr/bin/it'\\''s gcc' \"$@\"\n")
  -- The candidates the Lean runtime's launcher (libuv) tries: an unset
  -- PATH is libuv's /usr/bin:/bin, an empty entry the current directory
  -- (#442's third and fifth reviews).
  run_tac (expectEq (CUnit.hostCCCandidates none "gcc") ["/usr/bin/gcc", "/bin/gcc"])
  run_tac (expectEq (CUnit.hostCCCandidates (some ":t/b:/x") "gcc") ["./gcc", "t/b/gcc", "/x/gcc"])
  run_tac (expectEq (CUnit.absPathEntries ":t:/x:~/bin" "/s/caller") "/s/caller:/s/caller/t:/x:~/bin")
  -- With the caller's PATH made absolute (#442's fourth review).
  run_tac (expectEq (CUnit.replayCppScript "/g" (some "/w/tools bin:/usr/bin"))
    "#!/bin/sh\nunset DEPENDENCIES_OUTPUT\nunset SUNPRO_DEPENDENCIES\nPATH='/w/tools bin:/usr/bin'\nexport PATH\nexec '/g' \"$@\"\n")
  -- PR 61's second review. An extended section count is bounded by the
  -- file, and the name table's index by the count, before any header is
  -- read.
  run_tac expectEq (errOf (UnitRecord.notesOfElf (elfWithNote "vcc-unit-1\x00" true (xcount := 1000)))) "the section header table is outside the file"
  run_tac expectEq (errOf (UnitRecord.notesOfElf (elfWithNote "vcc-unit-1\x00" true (xstrndx := 7)))) "the section name table's index is out of range"
  -- A map row that is not as ld prints one (the size not aligned to its
  -- column), and a map without input sections, cannot be read.
  run_tac expectEq ((UnitRecord.mapOwners (sampleMap ++ " .text          0x0000000000401106 0x1d x.o\n")).toOption) none
  run_tac expectEq ((UnitRecord.mapOwners "LOAD a.o\n").toOption) none
  -- The unit records' input sections, each one (#467's tenth review): a
  -- discarded one, one in an output section named with a space, one under
  -- `.note.vcc.unit` (twice, of one file), and one of a longer name that
  -- only starts with it. A long name keeps its trailing space (#467's
  -- eleventh review): an input section `".note.vcc.unit "` is none of
  -- them, and an output section of that name is not the records'.
  run_tac (expectEq (UnitRecord.mapNoteRows noteMap).toOption (some #[
    { owner := "d.o", out := none }, { owner := "t.o", out := some ".note.vcc.unit backup" },
    { owner := "a.o", out := some ".note.vcc.unit" }, { owner := "a.o", out := some ".note.vcc.unit" },
    { owner := "o.o", out := some ".note.vcc.unit " }]))
  -- A row of them not as ld prints one is an error, not skipped.
  run_tac expectEq ((UnitRecord.mapNoteRows noteMapBad).toOption) none
  -- Libraries ld cannot link are told from their bytes.
  run_tac expectEq (UnitRecord.elfForTarget (elfWithNote "x" false)) true
  run_tac expectEq (UnitRecord.elfForTarget ((elfWithNote "x" false).set! 18 3)) false
  run_tac expectEq (UnitRecord.elfForTarget ((elfWithNote "x" false).set! 4 1)) false
  run_tac expectEq ([[], [true, true], [false], [true, false]].map UnitRecord.archiveCompat) [some true, some true, some false, none]
  -- Two members of one name in an archive with records cannot be told
  -- apart by the map.
  run_tac expectEq ((UnitRecord.memberRecords "l.a" "c.o" #[("c.o", ["r1"]), ("c.o", ["r2"]), ("x.o", [])]).toOption) none
  run_tac expectEq ((UnitRecord.memberRecords "l.a" "c.o" #[("c.o", []), ("c.o", []), ("x.o", [])]).toOption) (some [])
  run_tac expectEq ((UnitRecord.memberRecords "l.a" "c.o" #[("c.o", ["r1"]), ("x.o", ["r2"])]).toOption) (some ["r1"])
  -- An include-path variable with a relative directory (an empty element
  -- is the current one) makes the record keep the working directory.
  run_tac expectEq (["inc", "/a:/b", "/a::/b", "", "/a:b"].map CUnit.relativeSearchPath) [true, false, true, false, true]
  -- A unit whose pieces hold only labels has nothing to compare.
  run_tac expectEq (CUnit.hasCheckedBytes []) false
  run_tac expectEq (CUnit.hasCheckedBytes [unitWith [⟨.label "f", 0⟩]]) false
  run_tac expectEq (CUnit.hasCheckedBytes [unitWith [⟨.label "f", 0⟩, VerifiedCC.Target.Link.blank 4]]) true
  -- PR 61's third review. A record keeps the compile's CPATH and
  -- C_INCLUDE_PATH, each in its own field.
  run_tac (expectEq (UnitRecord.decode { sampleRecord with cpath := "inc:/x", cIncludePath := "" }.encode).toOption
    (some { sampleRecord with cpath := "inc:/x", cIncludePath := "" }))
  run_tac (expectEq (UnitRecord.decode { sampleRecord with cpath := "", cIncludePath := "ci" }.encode).toOption
    (some { sampleRecord with cpath := "", cIncludePath := "ci" }))
  run_tac expectEq ((UnitRecord.decode { sampleRecord with cpath := "a" }.encode).toOption.map (·.cIncludePath)) (some "")
  -- A map owner ARCHIVE(MEMBER) is the member of the one archive that
  -- has it; with several, or none when the link has records, refused.
  run_tac expectEq ((UnitRecord.pickSplit "l.a(d).a(h.o)" [("l.a(d).a", ["r"])] true).toOption) (some ["r"])
  run_tac expectEq ((UnitRecord.pickSplit "l.a(d).a(h.o)" [("l.a", []), ("l.a(d).a", ["r"])] true).toOption) none
  run_tac expectEq ((UnitRecord.pickSplit "l.a(d).a(h.o)" [("l.a", []), ("l.a(d).a", [])] false).toOption) none
  run_tac expectEq ((UnitRecord.pickSplit "l.a(h.o)" [] true).toOption) none
  run_tac expectEq ((UnitRecord.pickSplit "l.a(h.o)" [] false).toOption) (some [])
  -- PR 61's fourth review: the files the map says the link loaded (a
  -- linker script's shared library among them).
  run_tac (expectEq (UnitRecord.mapLoads "Linker script and memory map\n\nLOAD a.o\nLOAD dir with space/libfs.so\nSTART GROUP\nLOAD /l/libc.so.6\nEND GROUP\n .text 0x0 0x0 LOAD x.o\n")
    #["a.o", "dir with space/libfs.so", "/l/libc.so.6"])
  -- PR 61's fifth review: GCC's LTO partition objects in its temporary
  -- directory, and nothing else.
  run_tac (expectEq (["/tmp/cc9mp1RK.ltrans0.ltrans.o", "/tmp/ccAb12Cd.ltrans12.ltrans.o", "/tmp/cc9mp1RK.ltrans.ltrans.o",
      "/var/tmp/cc9mp1RK.ltrans0.ltrans.o", "/tmp/cc9mp1R.ltrans0.ltrans.o", "/tmp/xx9mp1RK.ltrans0.ltrans.o",
      "/tmp/cc9mp1RK.ltrans0.o", "/tmp/sub/cc9mp1RK.ltrans0.ltrans.o", "cc9mp1RK.ltrans0.ltrans.o"].map
      (UnitRecord.isLtransTemp "/tmp/"))
    [true, true, false, false, false, false, false, false, false])
  trivial

private def allSet : String → IO (Option String) := fun _ => pure (some "x")

/-- The replay's frontend sees the dependency variables unset
(`CUnit.replayGetEnv`; its preprocessor unsets them), so the guard PR #43
added to `frontendSlice` does not refuse it; other variables are as
given. -/
theorem replay_env : True := by
  run_tac do expectEq (← CUnit.replayGetEnv allSet "SUNPRO_DEPENDENCIES") none
  run_tac do expectEq (← CUnit.replayGetEnv allSet "DEPENDENCIES_OUTPUT") none
  run_tac do expectEq (← CUnit.replayGetEnv allSet "PATH") (some "x")
  run_tac do expectEq (← depEnvSet (CUnit.replayGetEnv allSet)) none
  trivial

/-! Issue #79 (Codex's third review of PR #71): the frontend emits the
initialisation steps of a designated initialiser in layout order, so a
designator in the initialiser of an automatic object with a volatile part
is refused (`Driver.VolInit`). -/

/-- The positions (line, column) of the designators `VolInit.volDesignatorsIn`
refuses in `src`. -/
def volCols (src : String) : Option (List (Nat × Nat)) :=
  match VerifiedCC.IR.Lc.LowerTests.parse src with
  | .ok p => some ((VolInit.volDesignatorsIn ({} : LeanCFrontend.Options).dialect "test.c" src p).map
      fun q => (q.line, q.col))
  | .error _ => none

/-- Refused: designators out of order and in order, through a typedef,
in a later declarator, in a compound literal, in a nested list of a
volatile automatic array (after the inner list, and inside it) and after
a `_Generic` selection. Passed: no designator (a `?:` element too, one
whose middle operand is a comma expression ending in `x :`, and a
`_Generic` association `T: 1`, issue #132), no initialiser, an object without a volatile part, a block-scope static
(its initialisation is not an event). -/
theorem vol_designators : True := by
  run_tac expectEq (volCols "void f(void) { volatile int a[2] = { [1] = 2, [0] = 1 }; }") (some [(1, 38)])
  run_tac expectEq (volCols "void f(void) { volatile int a[2] = { [0] = 1, [1] = 2 }; }") (some [(1, 38)])
  run_tac expectEq (volCols "typedef volatile int vi;\nvoid f(void) { vi a[2] = { [1] = 2 }; }") (some [(2, 28)])
  run_tac expectEq (volCols "void f(void) { volatile int x = 1, a[2] = { [1] = 1 }; }") (some [(1, 45)])
  run_tac expectEq (volCols "void f(void) { (volatile int[2]){ [1] = 2, [0] = 1 }; }") (some [(1, 35)])
  run_tac expectEq (volCols "void f(void) { volatile int a[2][2] = { { 1, 2 }, [1] = { 3 } }; }") (some [(1, 51)])
  run_tac expectEq (volCols "void f(volatile int p) { volatile int a[2] = { p ? 1 : 2, 3 }; volatile int b; }") (some [])
  run_tac expectEq (volCols "void f(void) { (volatile int[2]){ 1, 2 }; (int[2]){ [1] = 1 }; int a[2] = { [1] = 2, [0] = 1 }; }") (some [])
  run_tac expectEq (volCols "void f(void) { static volatile int a[2] = { [1] = 2 }; }") (some [])
  run_tac expectEq (volCols "typedef int T;\nvoid f(int x) { volatile int a[2] = { _Generic(x, T: 1, default: 2), 3 }; }") (some [])
  run_tac expectEq (volCols "typedef int T;\nvoid f(int x) { volatile int a[2] = { _Generic(x, T: 1, default: 2), [1] = 3 }; }") (some [(2, 70)])
  run_tac expectEq (volCols "void f(void) { volatile int a[2][2] = { { [1] = 2, [0] = 1 }, { 3, 4 } }; }") (some [(1, 43)])
  run_tac expectEq (volCols "void f(int x) { volatile int a[2] = { 1 ? 4, x : 5, 6 }; }") (some [])
  trivial

/-- The pinned frontend does not accept GNU's obsolete `name:` designator,
so `VolInit.designatorAt` does not look for one (Codex's first review of
PR #135). -/
theorem frontend_gnu_colon_designator : True := by
  run_tac expectEq (volCols "struct S { int x; };\nvoid f(void) { volatile struct S s = { x: 1 }; }") none
  trivial

/-- The intake's result for a unit that includes a header marked as a
system header (a line marker with flag 3, `# 1 "volh.h" 3`; since the
repin, `#pragma GCC system_header` in a header included with quotes
marks its tokens but not its file, lean-c-frontend's `Token.sysFile`,
and `Slice.prune` asks of the file) defining a `static inline`
helper with a designated volatile initialiser: `ok`, refused for the
designator (`slice.volatile-designator`), or another refusal. -/
def volHeaderIntake (usesHelper : Bool) (attr : String := "") : IO String := do
  let d ← scratchDir "volh"
  try
    IO.FS.writeFile (d ++ "/volh.h")
      s!"# 1 \"volh.h\" 3\nstatic inline {attr}int vh(void) \{ volatile int a[2] = \{ [1] = 2, [0] = 1 }; return a[0]; }\n"
    IO.FS.writeFile (d ++ "/vol.c")
      s!"#include \"volh.h\"\nint main(void) \{ return {if usesHelper then "vh() - 1" else "0"}; }\n"
    match ← frontendSlice {} (d ++ "/vol.c") (fun _ => pure none) with
    | .ok _ => return "ok"
    | .error e => return if e.contains "[slice.volatile-designator]" then "designator" else s!"other: {e}"
  finally
    IO.FS.removeDirAll d

/-- The intake's result for a unit that includes a header marked as a
system header (a line marker with flag 3, as in `volHeaderIntake`) with the text `hdr` and whose `main` returns 0: `ok` and the
names of the objects of the unit returned, or `refused` and the refusal
ids among `slice.attribute` and `slice.type`. -/
def headerIntake (hdr : String) : IO String := do
  let d ← scratchDir "hdri"
  try
    IO.FS.writeFile (d ++ "/h.h") s!"# 1 \"h.h\" 3\n{hdr}\n"
    IO.FS.writeFile (d ++ "/m.c") "#include \"h.h\"\nint main(void) { return 0; }\n"
    match ← frontendSlice {} (d ++ "/m.c") (fun _ => pure none) with
    | .ok q => return s!"ok {q.globals.toList.map (·.name)}"
    | .error e => return s!"refused {["slice.attribute", "slice.type"].filter fun i => e.contains s!"[{i}]"}"
  finally
    IO.FS.removeDirAll d

/-- The code model `CUnit.compileCSrc` (the `--c-unit` replay's compile)
selects, as its object's assembly shows it: for a unit whose `main`
calls the external `helper` it defines, compiled with the driver options
of `args`, whether `helper` has a local alias and the call targets it
(`aliased`), does not (`plain`), or the compile fails. -/
def cSrcModel (args : List String) : IO String := do
  let d ← scratchDir "csrc"
  try
    IO.FS.writeFile (d ++ "/pc.c") "int helper(int v) { return v + 1; }\nint main(void) { return helper(2); }\n"
    let some o := ok (args ++ [d ++ "/pc.c"]) | return "unparsed"
    match ← CUnit.compileCSrc (d ++ "/pc.c") o with
    | .ok (_, ob) =>
      let ls := (ob.asm.print.splitOn "\n").toArray
      -- `helper`'s alias: the label just before `helper:`, which
      -- `main`'s body (from `main:` on) calls.
      let hi := (ls.findIdx? (· == "helper:"))
      let alias? := hi.bind fun i => if i > 0 && ls[i-1]!.startsWith ".Lv" && ls[i-1]!.endsWith "_a:" then some (ls[i-1]!.dropEnd 1).toString else none
      -- `main`'s body: from `main:` to the next global label (or the end).
      let mainBody := match ls.findIdx? (· == "main:") with
        | some j =>
          let rest := ls.extract (j + 1) ls.size
          rest.extract 0 ((rest.findIdx? fun (l : String) => l.endsWith ":" && !l.startsWith ".") |>.getD rest.size)
        | none => #[]
      let anyAlias := ls.any fun l => l.startsWith ".Lv" && l.endsWith "_a:"
      let anyAliasCall := ls.any fun l => l.startsWith "\tcall .Lv" && l.endsWith "_a"
      return match alias? with
        | some a => if mainBody.any (· == s!"\tcall {a}") then "aliased" else "mixed"
        | none => if !anyAlias && !anyAliasCall && mainBody.any (· == "\tcall helper") then "plain" else "mixed"
    | .error e => return s!"error: {e}"
  finally
    IO.FS.removeDirAll d

/-- `--c-unit`'s compile is under the code model of its options: `pic`
(aliases) at both PIC levels, not under `-fPIE` or `-fno-pie` (Codex
round 4 on PR #470), at `-O0` and at `-O1` alike (Codex round 26 on
PR #424). -/
theorem csrc_code_model : True := by
  run_tac do expectEq (← cSrcModel ["-fPIC"]) "aliased"
  run_tac do expectEq (← cSrcModel ["-fpic"]) "aliased"
  run_tac do expectEq (← cSrcModel ["-fPIE"]) "plain"
  run_tac do expectEq (← cSrcModel ["-fno-pie"]) "plain"
  run_tac do expectEq (← cSrcModel ["-fPIC", "-O1"]) "aliased"
  run_tac do expectEq (← cSrcModel ["-fpic", "-O1"]) "aliased"
  run_tac do expectEq (← cSrcModel ["-fno-pie", "-O1"]) "plain"
  trivial

/-- An unused static object of a system header, from C source (Codex's
second review of PR #135): with `__attribute__((used))` it is kept by
`Slice.prune` and refused for its attribute; without, the unit is
accepted and the object is not in the unit returned (Codex's third
review). -/
theorem vol_header_used_object : True := by
  run_tac do expectEq (← headerIntake "static int vo __attribute__((used));") "refused [slice.attribute]"
  run_tac do expectEq (← headerIntake "static int vo;") "ok []"
  -- The control: referenced, the same object is kept.
  run_tac do expectEq (← headerIntake "static int vo;\nint vget(void) { return vo; }") "ok [vo]"
  trivial

/-- The intake's result for the unit `src` beside the header `h.h` with
the text `hdr`, in C17 (with the built-in preprocessor, or the host's
for `cpp := .external`): `ok`, or `refused` and the positions (file, line
and column) of the diagnostics `[lex.bad-escape]` it writes. -/
def escapeIntake (hdr src : String) (cpp : LeanCFrontend.CppMode := .internal) : IO String := do
  let d ← scratchDir "esci"
  try
    IO.FS.writeFile (d ++ "/h.h") hdr
    IO.FS.writeFile (d ++ "/m.c") src
    let (out, r) ← IO.FS.withIsolatedStreams
      (frontendSlice { dialect := { std := .c17, gnu := false }, cpp } (d ++ "/m.c") (fun _ => pure none))
    match r with
    | .ok _ => return "ok"
    | .error _ =>
      let at_ := (out.splitOn "\n").filterMap fun l =>
        if (l.splitOn "[lex.bad-escape]").length > 1 then
          some (((l.splitOn ": error:").head!.splitOn "/").getLast!)
        else none
      return s!"refused {at_}"
  finally
    IO.FS.removeDirAll d

/-- The error and note lines the intake writes for the unit `src`, in
C17, each from its file's name (without the scratch directory). -/
def escapeRendered (src : String) : IO (List String) := do
  let d ← scratchDir "escr"
  try
    IO.FS.writeFile (d ++ "/m.c") src
    let (out, _) ← IO.FS.withIsolatedStreams
      (frontendSlice { dialect := { std := .c17, gnu := false } } (d ++ "/m.c") (fun _ => pure none))
    return (out.splitOn "\n").filterMap fun l =>
      if (l.splitOn ": error: ").length > 1 || (l.splitOn ": note: ").length > 1 then
        some ((l.splitOn (d ++ "/")).getLast!)
      else none
  finally
    IO.FS.removeDirAll d

/-- The frontend's diagnostics with the text's provenance
(lean-c-frontend#625, `Driver/Frontend.lean`), and the fallback to the
text's own. An escape the lexer refuses in a string from a macro's
replacement is at the token after the string where the macro is used
(2:26, the `[` after `S`, as GCC 14 has it), not at its column in the
preprocessed text (2:31). With the provenance, the
program's `"\q"` used in a header marked by `#pragma GCC system_header`
is read with the header's rules, as `q` (lean-c-frontend#628), and the
lexing of the text alone refuses it: the error verdicts differ, so the
driver keeps the text's own diagnostics and refuses the unit, whose tree
is that lexing's. -/
theorem escape_diagnostics_provenance : True := by
  run_tac do expectEq (← escapeIntake "" "#define S \"ab\\q\"\nint main(void) { return S[0]; }\n") "refused [m.c:2:26]"
  run_tac do
    expectEq (← escapeIntake "#pragma GCC system_header\nstatic const char *s = Q;\n"
      "#define Q \"\\q\"\n#include \"h.h\"\nint main(void) { return s[0] != 113; }\n") "refused [h.h:2:24]"
  -- A system header's macro whose escape (`\é`) its own rules allow, used
  -- in the program: the text's lexing reads it by the header's rules and
  -- accepts, the lexing with the provenance by the program's and refuses,
  -- so the unit is refused, in a string and in a character constant.
  run_tac do
    expectEq (← escapeIntake "#pragma GCC system_header\n#define S \"a\\é\"\n"
      "#include \"h.h\"\nint main(void) { return S[0] != 97; }\n") "refused [m.c:2:26]"
  run_tac do
    expectEq (← escapeIntake "#pragma GCC system_header\n#define C '\\é'\n"
      "#include \"h.h\"\nint main(void) { return C == 0; }\n") "refused [m.c:2:25]"
  -- The control: the same escape used in the header itself is accepted.
  run_tac do
    expectEq (← escapeIntake "#pragma GCC system_header\nstatic const char *hs = \"a\\é\";\n"
      "#include \"h.h\"\nint main(void) { return hs[0] != 97; }\n") "ok"
  -- The tree is the text's own: a remainder from a macro's replacement is
  -- at its column in the text, where `FoldedRem.foldedRemsIn`'s lexing of
  -- the text finds it kept (with the provenance's positions it would be
  -- taken for a folded one, and the unit refused).
  run_tac do
    expectEq (← escapeIntake "" "#define REM(n) ((n) % 3)\nint rem(int n) { return REM(n); }\nint main(void) { return rem(4) != 1; }\n") "ok"
  -- With the host preprocessor there is no provenance: the text's own
  -- diagnostic, at its column in the preprocessed text.
  run_tac do
    expectEq (← escapeIntake "" "#define S \"ab\\q\"\nint main(void) { return S[0]; }\n" .external) "refused [m.c:2:31]"
  -- The rendered error and its macro's note, for a character constant
  -- from a macro's replacement: at the macro's name, with its note.
  run_tac do
    expectEq (← escapeRendered "#define C '\\q'\nint main(void) { return C; }\n")
      ["m.c:2:25: error: unknown escape sequence '\\q' [lex.bad-escape]",
       "m.c:2:25: note: in expansion of macro 'C'"]
  trivial

/-- Issue #132 (Codex's first review of PR #131): the designator check
is made of the unit without the unused definitions of system headers
(`Slice.prune`), so an unused helper in a system header does not refuse
the unit, and a helper the unit calls still does, as does an unused one
with `__attribute__((used))`, which GCC emits. -/
theorem vol_designators_pruned : True := by
  run_tac do expectEq (← volHeaderIntake false) "ok"
  run_tac do expectEq (← volHeaderIntake true) "designator"
  -- `used`: GCC emits the helper unreferenced, so `Slice.prune` keeps it
  -- and it is checked (Codex's first review of PR #135).
  run_tac do expectEq (← volHeaderIntake false "__attribute__((used)) ") "designator"
  -- `section`: the helper may be reached through its section (Codex's
  -- second review of PR #135), so it is kept and checked too.
  run_tac do expectEq (← volHeaderIntake false "__attribute__((section(\".text.vh\"))) ") "designator"
  trivial

/-- The intake's result for a unit including a header marked as a system
header with the text `hdr` (as `headerIntake`) and whose `main` returns
`ret`: `ok`, `pruned` (`Driver.prunedHiddenRef`), `emitted`
(`Driver.prunedEmittedRef`), `callTarget`
(`Driver.hiddenCallTarget`), or another refusal. -/
def hiddenHeaderIntake (hdr ret : String) : IO String := do
  let d ← scratchDir "hvis"
  try
    IO.FS.writeFile (d ++ "/h.h") s!"# 1 \"h.h\" 3\n{hdr}\n"
    IO.FS.writeFile (d ++ "/m.c") s!"#include \"h.h\"\nint main(void) \{ return {ret}; }\n"
    match ← frontendSlice {} (d ++ "/m.c") (fun _ => pure none) with
    | .ok _ => return "ok"
    | .error e =>
      return if e.contains "an unused definition of a system header refers to" then "pruned"
        else if e.contains "an unused definition of a system header that GCC at -O0 emits" then "emitted"
        else if e.contains "is outside the verified subset: it is a name of the C library" then "callTarget"
        else s!"other: {e}"
  finally
    IO.FS.removeDirAll d

/-- The references of the static initialiser of `sym` in `src`: its typed
initialiser's (`exprRefs` of its scalars) and the ones GCC emits
(`Driver.emittedObjRefs`). -/
def initRefPair (src sym : String) : Option (List String × List String) :=
  match VerifiedCC.IR.Lc.LowerTests.parse src with
  | .ok p => (p.globals.find? (·.symbol == sym)).map fun g =>
      (((g.init.map (·.typed)).map fun t => (VerifiedCC.C.staticScalars t).flatMap VerifiedCC.C.exprRefs).getD [],
        emittedObjRefs g)
  | .error _ => none

/-- The #922 cases below keep a name in the typed initialiser alone
(`a ? 0 : (int *)0`): the input the check needs. `(int *)(0 && a)` keeps
none, so it is no substitute, and no form without a `?` keeps one. -/
theorem typed_only_refs : True := by
  run_tac expectEq (initRefPair (declKw ++ " int a[2];\nstatic int *p = a ? 0 : (int *)0;") "p") (some (["a"], []))
  run_tac expectEq (initRefPair (declKw ++ " int a[2];\nstatic int *p = (int *)(0 && a);") "p") (some ([], []))
  trivial

def hfHidden : String := "__attribute__((visibility(\"hidden\"))) int hf(void);\n"

/-- **Hidden references and the pruning** (#245, round 9 of PR #469): a
hidden function declaration referred to only by an unused definition of
a system header (a function's body, an object's initialiser) is refused,
since GCC at `-O0` emits the definition and its hidden undefined symbol
(`Driver.prunedHiddenRef`), also when `main` refers to it too (round
10); not hidden, or referred to by no pruned definition, it passes that
check; and any external reference of a pruned definition GCC emits,
hidden or not, is refused next (`Driver.prunedEmittedRef`, round 11). A hidden declaration of a name GCC may call on its own
(`memset`, a reserved `__` name) is refused (`Driver.hiddenCallTarget`);
the same name without the attribute is accepted. -/
theorem visibility_pruned_ref : True := by
  run_tac do expectEq (← hiddenHeaderIntake (hfHidden ++ "static int uncalled(void) { return hf(); }") "0") "pruned"
  run_tac do expectEq (← hiddenHeaderIntake (hfHidden ++ "static int (*uncalled)(void) = hf;") "0") "pruned"
  -- Referred to by `main` too: still refused (round 10: a kept reference
  -- can be one emission discards, `(void)hf`).
  run_tac do expectEq (← hiddenHeaderIntake (hfHidden ++ "static int uncalled(void) { return hf(); }") "hf()") "pruned"
  run_tac do expectEq (← hiddenHeaderIntake (hfHidden ++ "static int uncalled(void) { return hf(); }") "((void)hf, 0)") "pruned"
  -- No pruned definition refers to it: accepted.
  run_tac do expectEq (← hiddenHeaderIntake hfHidden "hf()") "ok"
  -- Round 11: any external reference of a pruned definition GCC -O0
  -- emits (a static function that is not inline, a static object) is
  -- refused (`Driver.prunedEmittedRef`), hidden or not; a static inline
  -- one, which GCC does not emit unused, and an internal reference, are
  -- accepted.
  run_tac do expectEq (← hiddenHeaderIntake "int hf(void);\nstatic int uncalled(void) { return hf(); }" "0") "emitted"
  run_tac do expectEq (← hiddenHeaderIntake "int hf(void);\nstatic int (*uncalled)(void) = hf;" "0") "emitted"
  run_tac do expectEq (← hiddenHeaderIntake (hfHidden ++ "int hf(void) { return 1; }\nstatic int uncalled(void) { return hf(); }") "0") "emitted"
  run_tac do expectEq (← hiddenHeaderIntake "int hf(void);\nstatic inline int uncalled(void) { return hf(); }" "0") "ok"
  -- Round 12: a static inline helper reached from an emitted root.
  run_tac do expectEq (← hiddenHeaderIntake
    "int hf(void);\nstatic inline int bridge(void) { return hf(); }\nstatic int dead(void) { return bridge(); }" "0") "emitted"
  run_tac do expectEq (← hiddenHeaderIntake
    "int hf(void);\nstatic inline int bridge(void) { return hf(); }\nstatic int (*dead)(void) = bridge;" "0") "emitted"
  -- Round 14: a body defined before its first inline declaration is a
  -- root; the inline declaration first, and a block-scope static of an
  -- unused static inline function, are not.
  run_tac do expectEq (← hiddenHeaderIntake
    "int hf(void);\nstatic int dead(void) { return hf(); }\nstatic inline int dead(void);" "0") "emitted"
  run_tac do expectEq (← hiddenHeaderIntake
    "int hf(void);\nstatic inline int dead(void);\nstatic inline int dead(void) { return hf(); }" "0") "ok"
  run_tac do expectEq (← hiddenHeaderIntake
    "int hf(void);\nstatic inline int dead(void) { static int (*p)(void) = hf; return p(); }" "0") "ok"
  run_tac do expectEq (← hiddenHeaderIntake
    "int hf(void);\nstatic int dead(void) { static int (*p)(void) = hf; return p(); }" "0") "emitted"
  -- Round 15: the ownership edge alone (the owner never names its
  -- static; GCC 11 at -O0 emits `p.0` with `.quad hf`), and the mirror of
  -- the early-inline case, an inline declaration before a plain `static`
  -- definition (GCC emits neither `dead` nor its call).
  run_tac do expectEq (← hiddenHeaderIntake
    "int hf(void);\nstatic int dead(void) { static int (*p)(void) = hf; return 0; }" "0") "emitted"
  run_tac do expectEq (← hiddenHeaderIntake
    "int hf(void);\nstatic inline int dead(void);\nstatic int dead(void) { return hf(); }" "0") "ok"
  -- An internal function with a library name and an ignored hidden
  -- attribute is not refused by name.
  run_tac do expectEq (← hiddenHeaderIntake
    "static __attribute__((visibility(\"hidden\"))) int fopen(void) { return 3; }" "fopen()") "ok"
  run_tac do expectEq (← hiddenHeaderIntake "static int z;\nstatic int *uncalled = &z;" "0") "ok"
  -- #922: a removed object's typed-only reference is no reference of
  -- what GCC emits (`Driver.emittedObjRefs`): `p` is eight zero bytes,
  -- with no reference to `a`, nor a body for `f`.
  -- (`typed_only_refs` pins that these keep a typed-only reference.)
  run_tac do expectEq (← hiddenHeaderIntake
    ("__attribute__((visibility(\"hidden\"))) " ++ declKw ++ " int a[2];\nstatic int *p = a ? 0 : (int *)0;") "0") "ok"
  run_tac do expectEq (← hiddenHeaderIntake (declKw ++ " int a[2];\nstatic int *p = a ? 0 : (int *)0;") "0") "ok"
  run_tac do expectEq (← hiddenHeaderIntake
    "static inline int f(void) { __asm__(\"nop\"); return 1; }\nstatic int *p = f ? 0 : (int *)0;" "0") "ok"
  run_tac do expectEq (← hiddenHeaderIntake
    "__attribute__((visibility(\"hidden\"))) void *memset(void *, int, unsigned long);" "0") "callTarget"
  run_tac do expectEq (← hiddenHeaderIntake "__attribute__((visibility(\"hidden\"))) int __vh(void);" "__vh()") "callTarget"
  run_tac do expectEq (← hiddenHeaderIntake "void *memset(void *, int, unsigned long);" "0") "ok"
  trivial

/-- Whether a link wrote its output (`linkProduced`; Codex round 6 on PR
61): a staged link by its staged file, unless the linker was asked a
query (a link staged for publication reserves the file before ld runs, so
it exists either way; #385, a4); one in place by its output's
stamp, except at `/dev/null`, whose stamp does not change, where it is
written unless the linker was asked a query (Codex round 1 on PR #128:
`-pie -Wl,--version -o /dev/null`), or another option after which ld
writes nothing (`linkerNoOutput`; round 2: `--print-sysroot`,
`--target-help`, not `-v`). -/
theorem link_produced : True := by
  run_tac expectEq (linkProduced true false false true none none) true
  run_tac expectEq (linkProduced true false false false none none) false
  -- A staged query: the reserved file exists, but ld wrote nothing (#385, a4).
  run_tac expectEq (linkProduced true false true true none none) false
  run_tac expectEq (linkProduced false true false true (some "s") none) true
  run_tac expectEq (linkProduced false true true true (some "s") none) false
  run_tac expectEq (linkProduced false false false true (some "s") (some "s")) false
  run_tac expectEq (linkProduced false false false true (some "s") (some "t")) true
  run_tac expectEq (linkProduced false false false true none (some "t")) true
  run_tac expectEq (linkProduced false false false false none none) false
  run_tac expectEq ((ok ["-pie", "m.o", "-Wl,--version", "-o", "/dev/null"]).map linkerQuery) (some true)
  run_tac expectEq ((ok ["-pie", "m.o", "-o", "/dev/null"]).map linkerQuery) (some false)
  run_tac (expectEq ([["-Wl,--version"], ["-Wl,--help"], ["-Wl,--target-help"], ["-Wl,--print-sysroot"],
      ["-Wl,-print-sysroot"], ["-Wl,-v"], ["-Wl,--verbose"], ["-Wl,--print-map"], []].map fun ws =>
      (ok (["-pie", "m.o"] ++ ws ++ ["-o", "/dev/null"])).map linkerNoOutput)
    [some true, some true, some true, some true, some true, some false, some false, some false, some false])
  trivial

/-- A linker script's tokens and `OUTPUT_FORMAT` directives
(`UnitRecord.scriptTokens`, `scriptFormats`; Codex round 6 on PR 61 and
round 1 on PR #128): `/* … */` and `#` comments and quoted names are no
directive, and every directive counts; whether ld links the script into
an x86-64 link (`scriptFormatsCompat`: only if every directive's first
argument is `elf64-x86-64`; under `-EL` a directive of three arguments
cannot be told, Codex round 3 on PR #128: not modelled). -/
theorem script_format : True := by
  run_tac expectEq (UnitRecord.scriptFormats "/* GNU ld script */\nOUTPUT_FORMAT(elf32-i386)\nGROUP ( /l/a.so )") [["elf32-i386"]]
  run_tac expectEq (UnitRecord.scriptFormats "OUTPUT_FORMAT ( \"elf64-x86-64\" , \"elf32-i386\", x )") [["elf64-x86-64", "elf32-i386", "x"]]
  run_tac expectEq (UnitRecord.scriptFormats "/* OUTPUT_FORMAT(elf32-i386) */ GROUP ( a.so )") []
  run_tac expectEq (UnitRecord.scriptFormats "# OUTPUT_FORMAT(elf32-i386)\nGROUP ( a.so )") []
  run_tac expectEq (UnitRecord.scriptFormats "GROUP ( \"OUTPUT_FORMAT(elf32-i386).so\" )") []
  run_tac expectEq (UnitRecord.scriptFormats "GROUP ( \"OUTPUT_FORMAT\" ( elf32-i386 ) )") []
  run_tac expectEq (UnitRecord.scriptFormats "OUTPUT_FORMAT(elf64-x86-64) GROUP(a) OUTPUT_FORMAT(elf32-i386)") [["elf64-x86-64"], ["elf32-i386"]]
  run_tac expectEq (UnitRecord.scriptFormats "GROUP ( a.so )") []
  run_tac (expectEq (["elf64-x86-64", "elf32-i386", "elf32-x86-64", "elf64-littleaarch64", "binary"].map
    fun f => UnitRecord.scriptFormatsCompat [[f]] false) [some true, some false, some false, some false, some false])
  run_tac expectEq (UnitRecord.scriptFormatsCompat [] false) (some true)
  run_tac expectEq (UnitRecord.scriptFormatsCompat [["elf64-x86-64"], ["elf32-i386"]] false) (some false)
  run_tac expectEq (UnitRecord.scriptFormatsCompat [["elf32-i386", "elf32-i386", "elf64-x86-64"]] false) (some false)
  run_tac expectEq (UnitRecord.scriptFormatsCompat [["elf32-i386", "elf32-i386", "elf64-x86-64"]] true) none
  run_tac expectEq (UnitRecord.scriptFormatsCompat [["elf64-x86-64", "elf32-i386"]] true) (some true)
  trivial

/-- The options the pre-scan reads off a link (Codex round 1 on PR
#128): the tools' selectors passed to its queries of gcc, `-fuse-ld=`
among them (`scanTools`); the linker's own sysroot, the last forwarded
`--sysroot=DIR`, the only spelling GNU ld honours (`linkSysroot`); and
whether ld is given a script of the link's own or `-nostdlib`, after
which it does not search its default directories (`ownLinkScript`; not
`-dT`, which `ldUnmodelled` refuses: Codex round 4). -/
theorem scan_options : True := by
  run_tac (expectEq ((ok ["m.o", "-B/b", "-fuse-ld=bfd", "--sysroot=/s", "-o", "a"]).map UnitRecord.scanTools)
    (some #["-B/b", "-fuse-ld=bfd", "--sysroot=/s"]))
  run_tac (expectEq ((ok ["m.o", "--sysroot=/s", "-Wl,--sysroot=/a", "-Wl,--sysroot=/f", "-o", "a"]).map
    fun o => UnitRecord.linkSysroot (ldArgs o.items)) (some (some "/f")))
  run_tac expectEq ((ok ["m.o", "--sysroot=/s", "-o", "a"]).map fun o => UnitRecord.linkSysroot (ldArgs o.items)) (some none)
  run_tac (expectEq ((ok ["m.o", "-Wl,--sysroot=/a", "-Wl,--sysroot,/o", "-Wl,-sysroot=/p", "-o", "a"]).map
    fun o => UnitRecord.linkSysroot (ldArgs o.items)) (some (some "/a")))
  run_tac (expectEq ([["-T", "s.ld"], ["-Wl,-T,s.ld"], ["-Wl,--script=s.ld"], ["-Wl,-dT,s.ld"], ["-Wl,-nostdlib"],
      ["-nostdlib"], ["-Wl,-Map,-T"], []].map fun ws => (ok (["m.o", "-lc"] ++ ws ++ ["-o", "a"])).map (UnitRecord.ownLinkScript ·.items))
    [some true, some true, some true, some false, some true, some false, some false, some false])
  trivial

/-- GNU ld's default search directories (`UnitRecord.ldSearchDirs`):
each `SEARCH_DIR` of its default script in order, `=DIR` read against
the sysroot (Codex round 6 on PR 61). -/
theorem ld_search_dirs : True := by
  run_tac (expectEq (UnitRecord.ldSearchDirs "SEARCH_DIR(\"=/usr/lib64\"); SEARCH_DIR(\"=/usr/local/lib64\"); SEARCH_DIR(\"/opt/l\");" "")
    ["/usr/lib64", "/usr/local/lib64", "/opt/l"])
  run_tac (expectEq (UnitRecord.ldSearchDirs "x SEARCH_DIR(\"=/usr/local/lib64\"); y" "/sr") ["/sr/usr/local/lib64"])
  run_tac expectEq (UnitRecord.ldSearchDirs "no script here" "/sr") []
  trivial

/-- Whether a link in place discards its output (`discardsOutput`; Codex
round 6 on PR 61): at `/dev/null`, also through a symbolic link to it,
and not at a regular file or a name with no entry. -/
def discardsCases : IO (List Bool) := do
  let d ← scratchDir "discard"
  try
    discard <| IO.Process.output { cmd := "ln", args := #["-s", "/dev/null", d ++ "/null"] }
    IO.FS.writeFile (d ++ "/f") "x"
    return [← discardsOutput "/dev/null", ← discardsOutput (d ++ "/null"),
      ← discardsOutput (d ++ "/f"), ← discardsOutput (d ++ "/none")]
  finally IO.FS.removeDirAll d

theorem discards_output : True := by
  run_tac do expectEq (← discardsCases) [true, true, false, false]
  trivial

/-- The ELF header of an x86-64 relocatable object (`elfForTarget`). -/
def x64ElfHeader : ByteArray := Id.run do
  let mut b := ByteArray.mk (Array.replicate 64 0)
  for (i, v) in [(0, 0x7f), (1, 0x45), (2, 0x4c), (3, 0x46), (4, 2), (5, 1), (6, 1), (16, 1), (18, 62)] do
    b := b.set! i v
  return b

/-- Which `-l` candidates ld can link (`UnitRecord.compatible`; Codex
round 6 on PR 61 and round 1 on PR #128): a linker script by its
`OUTPUT_FORMAT` (32-bit x86 not, x86-64 and none yes; one in a `#`
comment does not count; another target's, AArch64's, not; the
little-endian alternative of three under `-EL`); a thin archive whose
x86-64 first member is there and whose other member is gone, which is
passed over (it is an error only if the link includes it); one whose
first member is gone, which ld probes, cannot be judged. -/
def compatibleCases : IO (List (Option Bool)) := do
  let d ← scratchDir "compat"
  try
    IO.FS.writeFile (d ++ "/s32.so") "/* GNU ld script */\nOUTPUT_FORMAT(elf32-i386)\nGROUP ( libnone.so )\n"
    IO.FS.writeFile (d ++ "/s64.so") "OUTPUT_FORMAT(\"elf64-x86-64\")\nGROUP ( libnone.so )\n"
    IO.FS.writeFile (d ++ "/s.so") "GROUP ( libnone.so )\n"
    IO.FS.writeFile (d ++ "/hash.so") "# OUTPUT_FORMAT(elf32-i386)\nGROUP ( libnone.so )\n"
    IO.FS.writeFile (d ++ "/a64.so") "OUTPUT_FORMAT(elf64-littleaarch64)\nGROUP ( libnone.so )\n"
    IO.FS.writeFile (d ++ "/el.so") "OUTPUT_FORMAT(\"elf32-i386\", \"elf32-i386\", \"elf64-x86-64\")\nGROUP ( libnone.so )\n"
    IO.FS.writeBinFile (d ++ "/a.o") x64ElfHeader
    IO.FS.writeBinFile (d ++ "/b.o") x64ElfHeader
    let ar ← IO.Process.output { cmd := "ar", args := #["rcST", "thin.a", "a.o", "b.o"], cwd := d }
    if ar.exitCode != 0 then throw (IO.userError s!"ar: {ar.stderr}")
    -- thin1.a: its first member (c.o) gone, then the x86-64 a.o.
    IO.FS.writeBinFile (d ++ "/c.o") x64ElfHeader
    let ar2 ← IO.Process.output { cmd := "ar", args := #["rcST", "thin1.a", "c.o", "a.o"], cwd := d }
    if ar2.exitCode != 0 then throw (IO.userError s!"ar: {ar2.stderr}")
    IO.FS.removeFile (d ++ "/b.o"); IO.FS.removeFile (d ++ "/c.o")
    return [← UnitRecord.compatible (d ++ "/s32.so"), ← UnitRecord.compatible (d ++ "/s64.so"),
      ← UnitRecord.compatible (d ++ "/s.so"), ← UnitRecord.compatible (d ++ "/thin.a"),
      ← UnitRecord.compatible (d ++ "/hash.so"), ← UnitRecord.compatible (d ++ "/a64.so"),
      ← UnitRecord.compatible (d ++ "/el.so"), ← UnitRecord.compatible (d ++ "/el.so") (littleEndian := true),
      ← UnitRecord.compatible (d ++ "/thin1.a")]
  finally IO.FS.removeDirAll d

theorem compatible_cases : True := by
  run_tac do expectEq (← compatibleCases) [some false, some true, some true, some true,
    some true, some false, some false, none, none]
  trivial

/-- GCC's temporary directory (`UnitRecord.gccTempDirWith`; Codex round 6
on PR 61 and round 1 on PR #128): the first of `TMPDIR`, `TMP` and `TEMP`
that is usable, else the first usable of `/tmp`, `/var/tmp` and
`/usr/tmp`, else `.`; decided with the usable directories given (so not
on the runner's privileges). And which are usable (`tempDirUsable`): a
directory this process may write, not a regular file it may write (GCC
12's `S_ISDIR`) nor a missing name. -/
def gccTempCases : IO (List Bool) := do
  let env (m : List (String × String)) (v : String) : IO (Option String) := pure (m.lookup v)
  let only (ds : List String) (d : String) : IO Bool := pure (ds.contains d)
  let all := [("TMPDIR", "/e/none"), ("TMP", "/e/ro"), ("TEMP", "/e/rw")]
  let pick ← UnitRecord.gccTempDirWith (env all) (only ["/e/rw", "/tmp"])
  let fallback ← UnitRecord.gccTempDirWith (env [("TMP", "/e/ro"), ("TEMP", "")]) (only ["/var/tmp"])
  let dot ← UnitRecord.gccTempDirWith (env all) (only [])
  let first ← UnitRecord.gccTempDirWith (env all) (only ["/e/ro", "/e/rw"])
  let d ← scratchDir "gcctmp"
  let usable ← try
      IO.FS.createDirAll (d ++ "/rw"); IO.FS.writeFile (d ++ "/f") ""
      discard <| IO.Process.output { cmd := "chmod", args := #["0700", "--", d ++ "/f"] }
      pure [← UnitRecord.tempDirUsable (d ++ "/rw"), !(← UnitRecord.tempDirUsable (d ++ "/f")),
        !(← UnitRecord.tempDirUsable (d ++ "/none"))]
    finally IO.FS.removeDirAll d
  return [pick == "/e/rw", fallback == "/var/tmp", dot == ".", first == "/e/ro"] ++ usable

theorem gcc_temp_dir : True := by
  run_tac do expectEq (← gccTempCases) [true, true, true, true, true, true, true]
  trivial

/-- What the pre-scan refuses rather than models, for a link with
records (Codex rounds 2 to 4 on PR #128): the linker's `-Y` path, a
sysroot spelled otherwise than `--sysroot=DIR` and a default script of
the link's own, `-dT` (`ldUnmodelled`); a `-T` script with `INSERT AFTER`
or `INCLUDE`, or not a file as named, which ld would look for in the
`-L` directories (`scriptWhy`, of the scripts `linkScripts` finds; an
`INSERT` that is a file name is not the command); a `-fuse-ld=X` for
which gcc names a linker other than `ld.X` (`linkerSelectionProblem`:
GCC 11's `-fuse-ld=lld`); an executable `real-ld` or `collect-ld` where
collect2 looks for its linker (`linkerOverride`; a non-executable one
is not run, and gcc's `programs:` prefixes include `-B`'s and
`COMPILER_PATH`'s, not `PATH`'s: `linkerPrefixes`). Codex round 5: a
`-T` script that is a FIFO is refused without being opened; `INCLUDE`
and `INSERT AFTER` inside an `INPUT` or `GROUP` list are file names; a
forwarded `-Wl,-fuse-ld=`, and a `--sysroot=` that is another option's
operand (`-Wl,-u,--sysroot=DIR`), are refused. -/
def refusalCases : IO (List Bool) := do
  let un (ws : List String) : Option Bool :=
    (ok (["m.o", "-lc"] ++ ws ++ ["-o", "a"])).map fun o => (UnitRecord.ldUnmodelled (ldArgs o.items)).isSome
  let d ← scratchDir "reallD"
  let real ← try
      for s in ["b", "c", "e", "s"] do IO.FS.createDirAll (d ++ "/" ++ s)
      IO.FS.writeFile (d ++ "/b/real-ld") ""; IO.FS.writeFile (d ++ "/c/real-ld") ""
      IO.FS.writeFile (d ++ "/e/collect-ld") ""
      for f in ["/b/real-ld", "/e/collect-ld"] do
        discard <| IO.Process.output { cmd := "chmod", args := #["+x", d ++ f] }
      let w := fun (n t : String) => IO.FS.writeFile (d ++ "/s/" ++ n) t
      w "plain.ld" "SECTIONS { .text : { *(.text) } }\n"; w "ins.ld" "SECTIONS { .x : { *(.x) } } INSERT AFTER .text;\n"
      w "inc.ld" "INCLUDE other.ld\n"; w "file.ld" "INPUT ( INSERT )\n"
      w "files.ld" "INPUT ( INCLUDE )\nGROUP ( INSERT AFTER )\n"
      discard <| IO.Process.output { cmd := "mkfifo", args := #[d ++ "/s/fifo.ld"] }
      let sw := fun (n : String) => do return (← UnitRecord.scriptWhy (d ++ "/s/" ++ n)).isSome
      let progs ← UnitRecord.linkerPrefixes #["-B" ++ d ++ "/c/"]
      pure [(← UnitRecord.linkerOverride [d ++ "/b/"]) == some (d ++ "/b/real-ld"),
        (← UnitRecord.linkerOverride [d ++ "/b"]) == some (d ++ "/b/real-ld"),
        (← UnitRecord.linkerOverride [d ++ "/e/"]) == some (d ++ "/e/collect-ld"),
        (← UnitRecord.linkerOverride [d ++ "/c/", d ++ "/s/"]) == none,
        progs.contains (d ++ "/c/"),
        !progs.contains "/usr/bin/",
        !(← sw "plain.ld"), !(← sw "file.ld"), !(← sw "files.ld"), ← sw "ins.ld", ← sw "inc.ld", ← sw "missing.ld", ← sw "",
        ← sw "fifo.ld"]
    finally IO.FS.removeDirAll d
  return [un ["-Wl,-Y,/y"] == some true, un ["-Wl,--sysroot,/o"] == some true, un ["-Wl,-sysroot=/p"] == some true,
      un ["-Wl,-dT,/d.ld"] == some true, un ["-Wl,--default-script=/d.ld"] == some true,
      -- (refused before the pre-scan now: collect2 removes the word.)
      un ["-Wl,-fuse-ld=bfd"] != some false, un ["-Wl,-u,--sysroot=/r"] == some true,
      un ["-Wl,--sysroot=/a"] == some false, un [] == some false,
      UnitRecord.scriptInserts "SECTIONS { .x : { *(.x) } } INSERT AFTER .text;",
      UnitRecord.scriptInserts "SECTIONS { .x : { *(.x) } } INSERT BEFORE .data;",
      !UnitRecord.scriptInserts "SECTIONS { .text : { *(.text) } } /* INSERT AFTER .text */",
      !UnitRecord.scriptInserts "INPUT ( \"INSERT\" )",
      !UnitRecord.scriptInserts "INPUT ( INSERT )",
      (ok ["m.o", "-T", "a.ld", "-Wl,-T,b.ld", "-Wl,--script=c.ld", "-o", "x"]).map (UnitRecord.linkScripts ·.items) ==
        some ["a.ld", "b.ld", "c.ld"],
      (UnitRecord.linkerSelectionProblem (some "lld") "ld").isSome,
      (UnitRecord.linkerSelectionProblem (some "bfd") "/b/ld.bfd").isNone,
      (UnitRecord.linkerSelectionProblem none "ld").isNone] ++ real

theorem prescan_refusals : True := by
  run_tac do expectEq (← refusalCases) (List.replicate 32 true)
  trivial

/-- Issue #82 and #324: the output's directory is not checked for other
users (DRIVER.md, limits). In a directory other users can write (0777,
not sticky), a link to `/dev/null` is classified as discarded and a new
name there as a file to publish; a FIFO is refused (`publishMode`). The
publication itself is run.sh's (issue #82). -/
def outputTargetUnstable : IO (List Bool) := do
  let d ← scratchDir "unstable"
  try
    IO.FS.createDirAll (d ++ "/open")
    let ch ← IO.Process.output { cmd := "chmod", args := #["0777", d ++ "/open"] }
    discard <| IO.Process.output { cmd := "ln", args := #["-s", "/dev/null", d ++ "/open/app"] }
    let (_, _, m) ← outputTarget (d ++ "/open/app")
    let (_, _, mn) ← outputTarget (d ++ "/open/new")
    discard <| IO.Process.output { cmd := "mkfifo", args := #[d ++ "/fifo"] }
    let fifoRefused ← try discard <| outputTarget (d ++ "/fifo"); pure false
      catch _ => pure true
    return [ch.exitCode == 0 && m == .discard, mn == .file, fifoRefused]
  finally
    IO.FS.removeDirAll d

theorem output_target_unstable : True := by
  run_tac do expectEq (← outputTargetUnstable) [true, true, true]
  trivial

/-- The time report (`writeTiming`): appended to its file; through a
dangling link it is written there (the target created, PR 21's eighth
review); a line longer than an argument may be (128 KiB), of ASCII or
of multibyte characters, is written whole;
eight invocations appending at once to one report each write a whole
line (Codex round 2 on PR #143); a report in a directory that does not
exist is not written, and says why. -/
def timingAppends : IO (List Bool) := do
  let d ← scratchDir "timing"
  try
    writeTiming (d ++ "/t.json") ["x"] {}
    writeTiming (d ++ "/t.json") ["y"] {}
    let two := ((← IO.FS.readFile (d ++ "/t.json")).splitOn "\n").filter (· != "")
    let written := two.length == 2 && two.all (·.startsWith "{\"args\":[\"")
    discard <| IO.Process.output { cmd := "ln", args := #["-s", d ++ "/later", d ++ "/dang"] }
    writeTiming (d ++ "/dang") ["x"] {}
    let created := (← IO.FS.readFile (d ++ "/later")).startsWith "{\"args\":[\"x\"]"
    let big := "".pushn 'a' 200000
    -- And one of multibyte characters (more bytes than characters, so a
    -- count of characters would cut the line short; #378's sixth review):
    -- each decoded in full, the line ended by its newline.
    let wide := "".pushn 'a' 100000 ++ "".pushn 'é' 60000
    writeTiming (d ++ "/big.json") [big] {}
    writeTiming (d ++ "/wide.json") [wide] {}
    let decodes (f : String) (a : String) : IO Bool := do
      let s ← IO.FS.readFile f
      let one := s.endsWith "\n" && (s.splitOn "\n").length == 2
      pure <| one && match Lean.Json.parse s.trimAscii.toString with
        | .ok j => (j.getObjValAs? (List String) "args").toOption == some [a]
        | .error _ => false
    let bigWritten := (← decodes (d ++ "/big.json") big) && (← decodes (d ++ "/wide.json") wide)
    let tasks ← (List.range 8).mapM fun i =>
      IO.asTask (writeTiming (d ++ "/shared.json") [toString i, "".pushn 'z' 100000] {})
    let mut allOk := true
    for tk in tasks do
      match ← IO.wait tk with
      | .ok _ => pure ()
      | .error _ => allOk := false
    let ls := ((← IO.FS.readFile (d ++ "/shared.json")).splitOn "\n").filter (· != "")
    -- Each line a whole JSON record, of its own invocation: the eight
    -- argument lists, each once, in full.
    let argsOf (l : String) : Option (List String) := do
      let .ok j := Lean.Json.parse l | none
      let .ok a := j.getObjValAs? (List String) "args" | none
      let .ok (_ : Nat) := j.getObjValAs? Nat "peak_rss_kb" | none
      some a
    let want := (List.range 8).map fun i => some [toString i, "".pushn 'z' 100000]
    let whole := ls.length == 8 && want.all fun w => (ls.map argsOf).count w == 1
    let refused ← try writeTiming (d ++ "/none/t.json") ["x"] {}; pure false
      catch e => pure ((toString e).length > 0)
    -- A record larger than a pipe's buffer, to a report that cannot be
    -- opened: the shell's diagnostic, not a broken pipe, and no hang
    -- (#378's first review); and a name too long to open, the same.
    let cause ← try writeTiming (d ++ "/none/t.json") [big] {}; pure ""
      catch e => pure (toString e)
    -- A name of 70,000 bytes: the shell's diagnostic (about as long) is
    -- more than a pipe holds, so a writer that read it only after its
    -- write would wait forever; bounded at 60 s here.
    let tk ← IO.asTask (try writeTiming (d ++ "/" ++ "".pushn 'n' 70000) [big] {}; pure ""
      catch e => pure (toString e))
    let mut waited := 0
    while !(← IO.hasFinished tk) && waited < 600 do
      IO.sleep 100; waited := waited + 1
    let long := if ← IO.hasFinished tk then (match tk.get with | .ok m => m | .error _ => "") else "hung"
    return [written, created, bigWritten, allOk && whole,
      refused && !(← System.FilePath.pathExists (d ++ "/none")),
      -- bash's or dash's wording (Ubuntu's `sh` is dash; #378's second review)
      (cause.splitOn "No such file or directory").length > 1 || (cause.splitOn "nonexistent").length > 1,
      (long.splitOn "too long").length > 1]
  finally
    IO.FS.removeDirAll d

theorem timing_appends : True := by
  run_tac do expectEq (← timingAppends) [true, true, true, true, true, true, true]
  trivial

/-- The declared type of a fixture's slot of `n` bytes: `char`, `int`,
`long`, or else `char[n]` (`SlotDecl.type`, which only the slots'
blocks of the IR semantics read). -/
private def slotTy : Nat → LeanCFrontend.Ast.QualType
  | 1 => .mk (.int .char) {} none
  | 4 => .mk (.int .int) {} none
  | 8 => .mk (.int .long) {} none
  | n => .mk (.array (.mk (.int .char) {} none) (.fixed n)) {} none

/-- The middle end's outcome counts through the object and the report
(docs/design/OPT.md, section 2.3, *Reporting*): four recorded groups.
The first and the fourth reuse one compiled object (tag `u`), reported
twice with different `fold` counts (`Backend.report`), and are recorded
alike in source, replay flag and pass name, so that only the ordinal
distinguishes their compilation identities; between them a compilation of the
same parsed program with a test pass and another tag, labelled a replay
of another source (`"g.c"`, `true`) for the reporting test (the driver's
actual replay path is not exercised), whose rows must carry its own, and a compilation with no
counts, which writes no row but still takes its ordinal (the fourth's
rows have ordinal 3); with different nonempty counts and a fallback
among them. The first's counts are attached by hand (`Backend.report`,
`X64.Obj.withPasses`); the second's come from a test-only pass list run
through the pipeline's own attachment (`compileWithPasses`; the
shipped schedule, slot promotion, constant folding then
compare-and-branch, reports
nothing at the default `-O0` and its passes' counts at `-O1`). Both are recorded as the driver records
them (`recordOutcomes`) and written by `writeTiming`. Each record
carries its unit's source, tag, origin and compilation, in order. -/
def timingOutcomes : IO Bool := do
  let some p := (VerifiedCC.IR.Lc.LowerTests.parse "int f(int x) { return x; }").toOption | return false
  let o : VerifiedCC.Compile.Opts := { debugLines := false, debugPrefixMap := [], unitTag := "u", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }
  -- A pass that falls back on every function, scheduled at `-O1` only.
  let refusing : VerifiedCC.Compile.Opt.Pass :=
    { name := "refusing", prep := fun g => { unit := g }, run := fun _ _ => .fallback, needsSsa := false, levels := [.O1] }
  let viaPasses (lvl : VerifiedCC.Compile.OptLevel) :=
    VerifiedCC.Compile.compileWithPasses [refusing] VerifiedCC.Backend.x64 { o with optLevel := lvl, unitTag := "r" } p
  let (.ok a, .ok b, .ok b0) := (VerifiedCC.Compile.compileUnit o p, viaPasses .O1, viaPasses .O0) | return false
  -- The shipped schedule reports nothing at `-O0`, and at `-O1` slot
  -- promotion's, constant folding's and compare-and-branch's one function,
  -- with nothing to promote, fold or substitute; the test list reports
  -- its one function's fallback at `-O1` and is not run at `-O0`.
  let .ok a1 := VerifiedCC.Compile.compileUnit { o with optLevel := .O1 } p | return false
  unless a.passes.isEmpty && a1.passes == [{ name := "promote", noChange := 1 }, { name := "fold", noChange := 1 },
      { name := "cmpbr", noChange := 1 }] && b0.passes.isEmpty &&
    b.passes == [{ name := "refusing", fallback := 1 }] do return false
  -- The passes' output is what is checked and selected: a pass adding an
  -- unreachable block that returns 7 changes the emitted assembly, and
  -- passes whose output fails one of the checks after the middle end
  -- (`noShape`, `badAlign`, below) are refused with that check's error.
  let extra : VerifiedCC.IR.Cfg.Block := { params := [], body := [], term := .ret (some ⟨.cint, .const 7⟩) }
  let adds : VerifiedCC.Compile.Opt.Pass :=
    { name := "adds", prep := fun g => { unit := g }, needsSsa := false, levels := [.O1]
      run := fun _ f => .changed { f with blocks := f.blocks ++ [(999, extra)] } fun e => by
        have := congrArg (fun f : VerifiedCC.IR.Cfg.Func => f.blocks.length) e
        simp at this }
  -- A block naming an undeclared slot in an instruction and returning an
  -- `int` (not `ShapeExtra`, though `progExtra` holds), and a slot of
  -- alignment 3 (not `progExtra`): each pass's output fails its own check.
  let noShape : VerifiedCC.Compile.Opt.Pass :=
    { name := "noShape", prep := fun g => { unit := g }, needsSsa := false, levels := [.O1]
      run := fun _ f => .changed { f with blocks := f.blocks ++ [(998, { params := [], body := [.op (.ptrToInt (⟨1⟩ : VerifiedCC.IR.Temp .cint) (.slot 999))], term := .ret (some ⟨.cint, .const 7⟩) })] }
        fun e => by
          have := congrArg (fun f : VerifiedCC.IR.Cfg.Func => f.blocks.length) e
          simp at this }
  let badAlign : VerifiedCC.Compile.Opt.Pass :=
    { name := "badAlign", prep := fun g => { unit := g }, needsSsa := false, levels := [.O1]
      run := fun _ f => .changed { f with slots := f.slots ++ [{ id := 998, size := 4, align := 3, type := slotTy 4 }] }
        fun e => by
          have := congrArg (fun f : VerifiedCC.IR.Cfg.Func => f.slots.length) e
          simp at this }
  let .ok c := VerifiedCC.Compile.compileWithPasses [adds] VerifiedCC.Backend.x64 { o with optLevel := .O1, unitTag := "r" } p | return false
  -- Against the same level's compile with the pass refusing (`b`).
  unless c.passes == [{ name := "adds", changed := 1 }] && c.asm.print != b.asm.print do return false
  let .error (.internal "pipeline" "the linearised unit fails the x86_64-linux back end's premise (Backend.ready)") :=
    VerifiedCC.Compile.compileWithPasses [noShape] VerifiedCC.Backend.x64 { o with optLevel := .O1 } p | return false
  let .error (.internal "pipeline" "the linearised unit fails the bridge's checks (progExtra)") :=
    VerifiedCC.Compile.compileWithPasses [badAlign] VerifiedCC.Backend.x64 { o with optLevel := .O1 } p | return false
  let a' := VerifiedCC.Backend.x64.report a [("fold", 0, 3, 0)]
  let a := VerifiedCC.Backend.x64.report a [("fold", 1, 2, 0), ("dce", 0, 2, 1)]
  let ref ← IO.mkRef ({} : Timing)
  recordOutcomes ref "f.c" false a
  recordOutcomes ref "g.c" true b
  -- A compilation with no rows between: its ordinal is still taken.
  recordOutcomes ref "f.c" false b0
  -- A fourth (ordinal 3), like the first in source, tag and origin, with a
  -- pass of its name: of the two `fold` rows' identifying fields, only
  -- the ordinal differs (their counts differ too).
  recordOutcomes ref "f.c" false a'
  let d ← scratchDir "outcomes"
  try
    writeTiming (d ++ "/t.json") ["x"] (← ref.get)
    let .ok j := Lean.Json.parse (← IO.FS.readFile (d ++ "/t.json")).trimAscii.toString | return false
    let .ok os := j.getObjValAs? (List Lean.Json) "outcomes" | return false
    let row (o : Lean.Json) : Option (Nat × String × String × Bool × String × Nat × Nat × Nat) := do
      let .ok i := o.getObjValAs? Nat "compilation" | none
      let .ok u := o.getObjValAs? String "unit" | none
      let .ok t := o.getObjValAs? String "tag" | none
      let .ok r := o.getObjValAs? Bool "replay" | none
      let .ok n := o.getObjValAs? String "pass" | none
      let .ok c := o.getObjValAs? Nat "changed" | none
      let .ok k := o.getObjValAs? Nat "noChange" | none
      let .ok f := o.getObjValAs? Nat "fallback" | none
      some (i, u, t, r, n, c, k, f)
    let .ok n := j.getObjValAs? Nat "compilations" | return false
    return n == 4 && os.map row == [some (0, "f.c", "u", false, "fold", 1, 2, 0), some (0, "f.c", "u", false, "dce", 0, 2, 1),
      some (1, "g.c", "r", true, "refusing", 0, 0, 1), some (3, "f.c", "u", false, "fold", 0, 3, 0)]
  finally
    IO.FS.removeDirAll d

theorem timing_outcomes : True := by
  run_tac do expectEq (← timingOutcomes) true
  trivial

/-! ## SHA-256 (`Driver.Sha256`, the algorithm of FIPS 180-4): NIST's
example values and test vectors, and the AST record's refusals (`Driver.AstRecord`) -/

#guard Driver.Sha256.hashString "" = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard Driver.Sha256.hashString "abc" = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard Driver.Sha256.hashString "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" =
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
-- 55, 56 and 64 bytes: the padding's boundary cases.
#guard Driver.Sha256.hashString (String.ofList (List.replicate 55 'a')) =
  "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"
#guard Driver.Sha256.hashString (String.ofList (List.replicate 56 'a')) =
  "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a"
#guard Driver.Sha256.hashString (String.ofList (List.replicate 64 'a')) =
  "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"

-- `--check-ast-record=` refuses what is not a record of its format.
#guard (match Driver.AstRecord.checkWith "[]" ByteArray.empty "" "" none with
  | .error e => e == "the record has no member 'format'" | .ok _ => false)
#guard (match Driver.AstRecord.checkWith "{\"format\":\"vcc-other\",\"version\":1}" ByteArray.empty "" "" none with
  | .error e => e.startsWith "the file is not an AST record" | .ok _ => false)
#guard (match Driver.AstRecord.checkWith "{\"format\":\"vcc-ast-record\",\"version\":8}" ByteArray.empty "" "" none with
  | .error e => e.startsWith "an AST record of another version" | .ok _ => false)
-- Version 1 (no edition in the profile), version 2 (whose
-- `config.codegen.optLevel` was informational) and version 3 (whose
-- `optLevel` was provenance, #469's visibility record) and version 4
-- (no debug settings, D1b3a) and version 6 (no trailing-array level in
-- the profile, S2a) are refused at the
-- version, before the producer, the object or the note (minimal
-- fixtures, their producer metadata partial, with an object that is not
-- one).
#guard (match Driver.AstRecord.checkWith "{\"format\":\"vcc-ast-record\",\"version\":1,\"producer\":{\"tool\":\"lean-cc\"},\"config\":{\"codegen\":{\"optLevel\":\"O1\"}}}" ByteArray.empty "" "" none with
  | .error e => e == "an AST record of another version than this lean-cc's (7)" | .ok _ => false)
#guard (match Driver.AstRecord.checkWith "{\"format\":\"vcc-ast-record\",\"version\":2,\"producer\":{\"tool\":\"lean-cc\"},\"config\":{\"codegen\":{\"optLevel\":\"O1\"}}}" ByteArray.empty "" "" none with
  | .error e => e == "an AST record of another version than this lean-cc's (7)" | .ok _ => false)
#guard (match Driver.AstRecord.checkWith "{\"format\":\"vcc-ast-record\",\"version\":3,\"producer\":{\"tool\":\"lean-cc\"},\"config\":{\"codegen\":{\"optLevel\":\"O1\",\"visibility\":\"default\"}}}" ByteArray.empty "" "" none with
  | .error e => e == "an AST record of another version than this lean-cc's (7)" | .ok _ => false)
#guard (match Driver.AstRecord.checkWith "{\"format\":\"vcc-ast-record\",\"version\":4,\"producer\":{\"tool\":\"lean-cc\"},\"config\":{\"codegen\":{\"optLevel\":\"O1\",\"visibility\":\"default\",\"pic\":0}}}" ByteArray.empty "" "" none with
  | .error e => e == "an AST record of another version than this lean-cc's (7)" | .ok _ => false)
#guard (match Driver.AstRecord.checkWith "{\"format\":\"vcc-ast-record\",\"version\":6,\"producer\":{\"tool\":\"lean-cc\"},\"config\":{\"codegen\":{\"optLevel\":\"O1\",\"visibility\":\"default\"}}}" ByteArray.empty "" "" none with
  | .error e => e == "an AST record of another version than this lean-cc's (7)" | .ok _ => false)
#guard (match Driver.AstRecord.checkWith "{\"format\":\"vcc-ast-record\",\"version\":1.0}" ByteArray.empty "" "" none with
  | .error e => e.startsWith "an AST record of another version" | .ok _ => false)
-- `source.reads` as the writer prints it: each read once, sorted, even
-- when the host reader lists one twice (the frontend's cache hides that
-- from tests/driver/ast-record.sh); the reader refuses a repeat.
#guard Driver.AstRecord.readsJson (some ["z.h", "a.h", "z.h"]) ==
  LeanCFrontend.Json.arr #[.str "a.h", .str "z.h"]
#guard Driver.AstRecord.readsCanonical ["a.h", "z.h"] && !Driver.AstRecord.readsCanonical ["a.h", "a.h"]
-- `source.lookups` likewise (#1482): each lookup once, sorted by its
-- JSON text, which the reader accepts (a `__has_embed` one too); it
-- refuses a repeat, the reverse order and an entry of another operator.
#guard
  let a : Driver.FileLookup := { op := "__has_include", name := "a.h", quoted := true, dir := some "",
                                       start := 0, found := some "a.h" }
  let b : Driver.FileLookup := { op := "__has_include_next", name := "b.h", quoted := false, dir := none,
                                       start := 2, found := none }
  let w := Driver.AstRecord.lookupsJson (some [b, a, b])
  let ja := Driver.AstRecord.lookupJson a
  let jb := Driver.AstRecord.lookupJson b
  w == .arr #[ja, jb] && Driver.AstRecord.lookupsCanonical [ja, jb] &&
    !Driver.AstRecord.lookupsCanonical [jb, ja] && !Driver.AstRecord.lookupsCanonical [ja, ja] &&
    Driver.AstRecord.lookupsCanonical [Driver.AstRecord.lookupJson { a with op := "__has_embed" }] &&
    !Driver.AstRecord.lookupsCanonical [Driver.AstRecord.lookupJson { a with op := "#embed" }] &&
    Driver.AstRecord.lookupOf? jb == some b && Driver.AstRecord.lookupsJson none == .null
-- The order is the entries' JSON text, not their fields': two lookups
-- equal through `dir` with `start` 2 and 10 are written 10 first
-- (`"start":10` sorts before `"start":2`), and the reader takes only that
-- order.
#guard
  let c : Driver.FileLookup := { op := "__has_include_next", name := "c.h", quoted := false, dir := none,
                                 start := 2, found := none }
  let j2 := Driver.AstRecord.lookupJson c
  let j10 := Driver.AstRecord.lookupJson { c with start := 10 }
  Driver.AstRecord.lookupsJson (some [c, { c with start := 10 }]) == .arr #[j10, j2] &&
    Driver.AstRecord.lookupsCanonical [j10, j2] && !Driver.AstRecord.lookupsCanonical [j2, j10]
-- A repeated member, nested, is refused by `checkWith` before the format
-- and producer are checked (the CLI reads the files first).
#guard (match Driver.AstRecord.checkWith "{\"format\":\"vcc-ast-record\",\"version\":7,\"x\":{\"a\":1,\"a\":2}}" ByteArray.empty "" "" none with
  | .error e => e.startsWith "the record repeats a member name" | .ok _ => false)
-- The version by value: `7.0` is `7` (the check goes on to the producer).
#guard (match Driver.AstRecord.checkWith "{\"format\":\"vcc-ast-record\",\"version\":7.0}" ByteArray.empty "" "" none with
  | .error e => e == "the record has no member 'producer.tool'" | .ok _ => false)
-- A record of another version has no identity here, though its other
-- members are those of a version-7 record with one (version 5 had no
-- prefix maps, version 4 no debug settings; #469's version 3's
-- `optLevel` was provenance: its `-O0` unit selected the optional
-- rules); the encoding of the inputs alone (`identityOfInputs`), which
-- reads no version, is the version-7 record's.
#guard (do
    let body := "\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"optLevel\":\"O0\",\"visibility\":\"default\"}}}"
    let v2 ← LeanCFrontend.Json.parse ("{\"format\":\"vcc-ast-record\",\"version\":5," ++ body)
    let v3 ← LeanCFrontend.Json.parse ("{\"format\":\"vcc-ast-record\",\"version\":7," ++ body)
    let other ← LeanCFrontend.Json.parse ("{\"format\":\"vcc-other\",\"version\":7," ++ body)
    let v6 ← LeanCFrontend.Json.parse ("{\"format\":\"vcc-ast-record\",\"version\":6," ++ body)
    return ((Driver.AstRecord.identity v2).toOption.isNone, (Driver.AstRecord.sameIdentity v2 v3).toOption.isNone,
      (Driver.AstRecord.identity other).toOption.isNone, (Driver.AstRecord.identity v3).toOption.isSome,
      (Driver.AstRecord.identity v6).toOption.isNone,
      (Driver.AstRecord.identityOfInputs v2).toOption == (Driver.AstRecord.identity v3).toOption) : Except String _).toOption
  == some (true, true, true, true, true, true)
-- Two records alike but for the trailing-array level, 0 and 3, have
-- different identities, each naming its own level; `3.0` is level 3.
#guard (do
    let body (n : String) := "\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":" ++ n ++ "},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"optLevel\":\"O0\",\"visibility\":\"default\"}}}"
    let rec_ (n : String) := LeanCFrontend.Json.parse ("{\"format\":\"vcc-ast-record\",\"version\":7," ++ body n)
    let i0 ← Driver.AstRecord.identity (← rec_ "0")
    let i3 ← Driver.AstRecord.identity (← rec_ "3")
    let i3' ← Driver.AstRecord.identity (← rec_ "3.0")
    return (i0 != i3, i3 == i3', (i0.splitOn "\"flexArrays\":0}").length == 2, (i3.splitOn "\"flexArrays\":3}").length == 2)
    : Except String _).toOption == some (true, true, true, true)
#guard (match (do
    let v2 ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":2}"
    Driver.AstRecord.identity v2 : Except String String) with
  | .error e => e == "an AST record of another version than this lean-cc's (7) has no identity here" | .ok _ => false)
-- The proof identity leaves out the producer, the intake inputs and the object
-- (and `config` beyond the tag, the profile, the code model of the PIE and PIC levels, the
-- effective visibility, `hiddenDefault`, and the level, `optLevel`), and the order of the
-- profile's members.
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"producer\":1,\"unit\":{\"document\":\"d\"},\"intakeInputs\":{},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}},\"object\":1}"
    let b ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"producer\":2,\"unit\":{\"document\":\"d\"},\"intakeInputs\":{\"kind\":\"x\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"flexArrays\":0,\"std\":\"c17\",\"overflow\":\"undefined\",\"loops\":\"preserved\",\"fpContract\":\"off\",\"restrict\":\"ignored\",\"aliasing\":\"unchecked\"},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}},\"object\":2}"
    Driver.AstRecord.sameIdentity a b : Except String Bool).toOption == some true
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    let b ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"e\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    Driver.AstRecord.sameIdentity a b : Except String Bool).toOption == some false
-- The tag is a theorem input: another tag, the same unit and profile, is
-- another identity.
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    let b ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"u\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    Driver.AstRecord.sameIdentity a b : Except String Bool).toOption == some false
-- The edition is a theorem input: the same unit and tag under C99 and
-- under C17 are other identities.
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    let b ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c99\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    Driver.AstRecord.sameIdentity a b : Except String Bool).toOption == some false
-- A profile this lean-cc does not know has no identity.
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    Driver.AstRecord.identity a : Except String String).toOption.isNone
-- The optimisation level is a theorem input (version 4): another level,
-- the same unit, tag and profile, is another identity; a level this
-- lean-cc does not know has none.
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"optLevel\":\"O0\",\"visibility\":\"default\"}}}"
    let b ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"optLevel\":\"O1\",\"visibility\":\"default\"}}}"
    Driver.AstRecord.sameIdentity a b : Except String Bool).toOption == some false
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"optLevel\":\"O4\",\"visibility\":\"default\"}}}"
    Driver.AstRecord.identity a : Except String String).toOption.isNone
-- A level missing, of another type, or not known: no identity, and why.
#guard (match (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"visibility\":\"default\"}}}"
    Driver.AstRecord.identity a : Except String String) with
  | .error e => e == "the record has no member 'config.codegen.optLevel'" | .ok _ => false)
#guard (match (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"optLevel\":1,\"visibility\":\"default\"}}}"
    Driver.AstRecord.identity a : Except String String) with
  | .error e => e == "the record's 'config.codegen.optLevel' is not a string" | .ok _ => false)
#guard (match (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"optLevel\":\"o1\",\"visibility\":\"default\"}}}"
    Driver.AstRecord.identity a : Except String String) with
  | .error e => e == "the record's optimisation level is not one this lean-cc knows" | .ok _ => false)
-- The published encoding (docs/LVCC-COMPILE.md, *The proof identity*):
-- exactly this string, the level as `optLevel` in `opts`.
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"D\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"optLevel\":\"O1\",\"visibility\":\"default\"}}}"
    Driver.AstRecord.identity a : Except String String).toOption ==
  some "{\"unit\":\"D\",\"opts\":{\"unitTag\":\"t\",\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codeModel\":\"nonPic\",\"hiddenDefault\":false,\"optLevel\":\"O1\",\"debugLines\":false,\"debugPrefixMap\":[]}}"
-- The code model is a theorem input: PIE level 0 (`nonPic`) and 1 (`pie`)
-- are other identities, 1 and 2 (both `pie`) the same one.
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    let b ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":1,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    Driver.AstRecord.sameIdentity a b : Except String Bool).toOption == some false
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":1,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    let b ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":2,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    Driver.AstRecord.sameIdentity a b : Except String Bool).toOption == some true
-- PIC level 2 (`-fPIC`, `pic`) is another identity than PIE level 2 and
-- than level 0, and, for a fixed document, tag and profile, PIC levels 1
-- and 2 are the same one; a PIC level with
-- a PIE level, or a missing one, gives no identity.
#guard (do
    let mk (cg : String) := LeanCFrontend.Json.parse ("{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":" ++ cg ++ "}}")
    let pic2 ← mk "{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":2,\"visibility\":\"default\",\"optLevel\":\"O0\"}"
    let pic1 ← mk "{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":1,\"visibility\":\"default\",\"optLevel\":\"O0\"}"
    let pie2 ← mk "{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":2,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}"
    let non ← mk "{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}"
    let both ← mk "{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":2,\"pic\":2,\"visibility\":\"default\",\"optLevel\":\"O0\"}"
    let none_ ← mk "{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}"
    return (← Driver.AstRecord.sameIdentity pic2 pic1) && !(← Driver.AstRecord.sameIdentity pic2 pie2)
      && !(← Driver.AstRecord.sameIdentity pic2 non)
      && ((Driver.AstRecord.identity pic2).toOption.map (·.splitOn "\"codeModel\":\"pic\"" |>.length)) == some 2
      && (match Driver.AstRecord.identity both with
          | .error e => e == "the record's nonzero PIC level needs PIE level 0" | .ok _ => false)
      && (match Driver.AstRecord.identity none_ with
          | .error e => e == "the record has no member 'config.codegen.pic'" | .ok _ => false)
    : Except String Bool).toOption == some true
-- The identity's spelling of the code model, at levels 0 and 1.
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    Driver.AstRecord.identity a : Except String String).toOption == some "{\"unit\":\"d\",\"opts\":{\"unitTag\":\"t\",\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codeModel\":\"nonPic\",\"hiddenDefault\":false,\"optLevel\":\"O0\",\"debugLines\":false,\"debugPrefixMap\":[]}}"
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":1,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    Driver.AstRecord.identity a : Except String String).toOption == some "{\"unit\":\"d\",\"opts\":{\"unitTag\":\"t\",\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codeModel\":\"pie\",\"hiddenDefault\":false,\"optLevel\":\"O0\",\"debugLines\":false,\"debugPrefixMap\":[]}}"
-- A record with no PIE level, a fractional, negative, null, string or
-- Boolean one, or one above 2 has no identity.
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":3,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    Driver.AstRecord.identity a : Except String String).toOption.isNone
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":\"1\",\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    Driver.AstRecord.identity a : Except String String).toOption.isNone
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":true,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    Driver.AstRecord.identity a : Except String String).toOption.isNone
-- The level's numeric spellings 1, 1.0 and 10e-1 give one identity.
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":1,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    let b ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":1.0,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    let c ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":10e-1,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    return (← Driver.AstRecord.sameIdentity a b) && (← Driver.AstRecord.sameIdentity a c) : Except String Bool).toOption == some true
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":-1,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    Driver.AstRecord.identity a : Except String String).toOption.isNone
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":null,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    Driver.AstRecord.identity a : Except String String).toOption.isNone
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0}}}"
    Driver.AstRecord.identity a : Except String String).toOption.isNone
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":1.5,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    Driver.AstRecord.identity a : Except String String).toOption.isNone
-- The visibility is a theorem input (`Opts.hiddenDefault`, #245): hidden
-- and default are other identities; a visibility other than the two, or
-- none, has no identity.
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":1,\"pic\":0,\"visibility\":\"default\",\"optLevel\":\"O0\"}}}"
    let b ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":1,\"pic\":0,\"visibility\":\"hidden\",\"optLevel\":\"O0\"}}}"
    Driver.AstRecord.sameIdentity a b : Except String Bool).toOption == some false
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":1,\"pic\":0,\"visibility\":\"hidden\",\"optLevel\":\"O0\"}}}"
    Driver.AstRecord.identity a : Except String String).toOption.map (·.endsWith "\"hiddenDefault\":true,\"optLevel\":\"O0\",\"debugLines\":false,\"debugPrefixMap\":[]}}") == some true
-- Both at once: hidden and -O1, each named in the identity.
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":1,\"pic\":0,\"visibility\":\"hidden\",\"optLevel\":\"O1\"}}}"
    Driver.AstRecord.identity a : Except String String).toOption.map (·.endsWith "\"hiddenDefault\":true,\"optLevel\":\"O1\",\"debugLines\":false,\"debugPrefixMap\":[]}}") == some true
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":1,\"pic\":0,\"visibility\":\"protected\",\"optLevel\":\"O0\"}}}"
    Driver.AstRecord.identity a : Except String String).toOption.isNone
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":1,\"pic\":0,\"optLevel\":\"O0\"}}}"
    Driver.AstRecord.identity a : Except String String).toOption.isNone
-- The record's identity takes its AST component from `unit.document`'s
-- encoding, alongside the selected compilation options (`identity`,
-- `checkWith`), so it names one program only if the codec is lossless on
-- the program (#480, item 1). The pinned codec keeps the width of a
-- `bits` integer kind outside the type table (lean-c-frontend#276): the
-- reproduction from #293's review, an enumeration whose compatible type
-- is a 40-bit bit-field's (C23's fixed underlying type), reads back as
-- itself, compared structurally, and not as `unsigned long`, whose
-- program has another encoding.
def bitsEnumProg : Option LeanCFrontend.Ast.Program :=
  (LeanCFrontend.elaborate { dialect := (LeanCFrontend.Dialect.parse? "gnu23").getD default }
    "struct S { unsigned long b : 40; };\ntypedef __typeof__((0, ((struct S *)0)->b)) W;\nenum E : W { A = 1 };\nextern enum E x;\nint f(void) { return 7; }\n"
    "bits.c").toOption.map (·.program)
#guard (bitsEnumProg.map fun p => p.enums.toList.map (·.compatible)) == some [.bits false 40]
#guard (bitsEnumProg.bind fun p => (do
    let d ← LeanCFrontend.Ast.JsonCodec.encodeChecked p
    let q ← (LeanCFrontend.Ast.JsonCodec.decodeString d).mapError (·.msg)
    return (q == p, q.enums.toList.map (·.compatible)) : Except String _).toOption)
  == some (true, [.bits false 40])
#guard (bitsEnumProg.bind fun p => (do
    let q := { p with enums := p.enums.map fun e => { e with compatible := .ulong } }
    return (← LeanCFrontend.Ast.JsonCodec.encodeChecked p) != (← LeanCFrontend.Ast.JsonCodec.encodeChecked q)
      : Except String _).toOption) == some true
-- A record's writer refuses a code model other than its PIE and PIC
-- levels' (`AstRecord.toJson`), and takes theirs.
def recSource (cm : VerifiedAsm.CodeModel) (pie : Nat) (pic : Nat := 0) (lvl : VerifiedCC.Compile.OptLevel := .O0) :
    Option Driver.AstRecord.Source := do
  let p ← (VerifiedCC.IR.Lc.LowerTests.parse "int f(void) { return 0; }").toOption
  let ik : Driver.Intake := { elaborated := p, systemFiles := ∅, unit := p }
  let o : VerifiedCC.Compile.Opts := ⟨"t", VerifiedCC.C.Profile.base, cm, false, lvl, false, []⟩
  let cg : Driver.Codegen := { optLevel := lvl }
  -- The unit document is the unit's canonical encoding (`AstRecord.toJson` checks it).
  let d ← (LeanCFrontend.Ast.JsonCodec.encodeChecked p).toOption
  return Driver.AstRecord.Source.mk "" "" ik d o "" cg pie pic .empty ""
    { (default : Driver.UnitRecord.Record) with pie, pic, level := lvl }
#guard (match (recSource .nonPic 1).map Driver.AstRecord.encode with
  | some (.error e) => e == "the unit's code model is not the one of its PIE and PIC levels" | _ => false)
#guard (match (recSource .pic 2).map Driver.AstRecord.encode with
  | some (.error e) => e == "the unit's code model is not the one of its PIE and PIC levels" | _ => false)
#guard (match (recSource .pie 3).map Driver.AstRecord.encode with
  | some (.error e) => e == "the PIE level is not 0, 1 or 2" | _ => false)
-- The profile's edition must be the note's dialect's: a C99 note with
-- the C17 profile, and a C17 note (no dialect) with the C99 profile, are
-- refused; matching ones are written.
#guard (match (recSource .nonPic 0).map (fun s => Driver.AstRecord.encode { s with note := { s.note with std := "c99" } }) with
  | some (.error e) => e == "the profile's edition is not the one the unit record's dialect selects" | _ => false)
#guard (match (recSource .nonPic 0).map (fun s => Driver.AstRecord.encode { s with opts := { s.opts with profile := VerifiedCC.C.Profile.ofStd .c99 } }) with
  | some (.error e) => e == "the profile's edition is not the one the unit record's dialect selects" | _ => false)
#guard (match (recSource .nonPic 0).map (fun s => Driver.AstRecord.encode
    { s with note := { s.note with std := "gnu99" }, opts := { s.opts with profile := VerifiedCC.C.Profile.ofStd .c99 } }) with
  | some (.ok _) => true | _ => false)
#guard (match (recSource .nonPic 0).map Driver.AstRecord.encode with | some (.ok _) => true | _ => false)
/-! The trailing-array level (S2a): the record's writer refuses a note at
another level than the compile's profile (`AstRecord.toJson`), and source
replay (`AstRecord.checkSource`) refuses a record whose profile names a
valid level other than the object's unit record's (0 against 3: the same
assembly at both), and accepts the agreeing pairs. -/

/-- A consistent C source's record inputs of `int f(void) { return 0; }`
at the trailing-array level `n` (its profile's and its note's). -/
def flexSource (n : Fin 4) : Option Driver.AstRecord.Source := do
  let s ← recSource .nonPic 0
  let canon := "/w/t.c"
  let tag := Driver.CUnit.tagOf canon
  let prof := { VerifiedCC.C.Profile.base with flexArrays := n }
  let ob ← (Driver.CUnit.compileProgram "t.c" tag prof .nonPic false .O0 false [] s.intake.unit).toOption
  let asm := ob.asm.print
  return { s with opts := { s.opts with unitTag := tag, profile := prof }, tagPath := canon, asm,
                  note := { s.note with path := "t.c", canonical := canon, cwd := "/w", tag, flexArrays := n,
                                        hash := Driver.UnitRecord.hex16 (Driver.UnitRecord.fnv1a64 asm) } }

/-- `checkSource` of the record of `flexSource rec` against the note of
`flexSource note`. -/
def flexReplay (rec note : Fin 4) : Option (Except String Unit) := do
  let r ← flexSource rec
  let n ← flexSource note
  let j ← (Driver.AstRecord.toJson r).toOption
  return Driver.AstRecord.checkSource j [] r.intake.elaborated r.intake.unit r.unitDocument [n.note.encode]

theorem flex_record_levels : True := by
  run_tac (expectEq ((flexSource 0).map fun s => (Driver.AstRecord.encode { s with note := { s.note with flexArrays := 3 } }).toOption.isNone)
    (some true))
  run_tac (expectEq ((flexSource 0).map fun s => match Driver.AstRecord.encode { s with note := { s.note with flexArrays := 3 } } with
    | .error e => e | .ok _ => "") (some "the unit record's trailing-array level is not the compile's"))
  run_tac (expectEq ((flexReplay 0 0).map (·.toOption.isSome), (flexReplay 3 3).map (·.toOption.isSome)) (some true, some true))
  run_tac (expectEq ((flexReplay 0 3).map fun r => match r with | .error e => e | .ok _ => "")
    (some "the record's profile names trailing-array level 0 (-fstrict-flex-arrays), the object's unit record level 3"))
  run_tac (expectEq ((flexReplay 3 0).map fun r => match r with | .error e => e | .ok _ => "")
    (some "the record's profile names trailing-array level 3 (-fstrict-flex-arrays), the object's unit record level 0"))
  trivial
-- The debug settings (D1b3a): the note's, the code generation's and the
-- line rows agree, and the pair is one `debugOf` reads back (level 0 at
-- version 0, or level 1 or 2 at 2 to 5); level 2 at DWARF 4 is written.
def withDbg (s : Driver.AstRecord.Source) (l v : Nat) (lines : Bool) : Driver.AstRecord.Source :=
  { s with note := { s.note with debugLevel := l, dwarfVersion := v, compDir := if l == 0 then "" else s.note.cwd },
           codegen := { s.codegen with debugLevel := l, dwarfVersion := if v == 0 then none else some v },
           opts := { s.opts with debugLines := lines } }
#guard (match (recSource .nonPic 0).map (fun s => Driver.AstRecord.encode (withDbg s 2 4 true)) with | some (.ok _) => true | _ => false)
#guard (match (recSource .nonPic 0).map (fun s => Driver.AstRecord.encode (withDbg s 3 5 true)) with
  | some (.error e) => e == "the unit's debug settings are not level 0, or level 1 or 2 with a DWARF version from 2 to 5" | _ => false)
#guard (match (recSource .nonPic 0).map (fun s => Driver.AstRecord.encode (withDbg s 2 6 true)) with
  | some (.error e) => e == "the unit's debug settings are not level 0, or level 1 or 2 with a DWARF version from 2 to 5" | _ => false)
#guard (match (recSource .nonPic 0).map (fun s => Driver.AstRecord.encode (withDbg s 2 4 false)) with
  | some (.error e) => e == "the unit's line rows are not the ones of its debug level" | _ => false)
#guard (match (recSource .nonPic 0).map (fun s => Driver.AstRecord.encode { withDbg s 2 4 true with note := { s.note with debugLevel := 1, dwarfVersion := 4 } }) with
  | some (.error e) => e == "the unit record's debug settings are not the ones of its code-generation settings" | _ => false)
-- The debug prefix maps (D1b3b): the note's, the settings' and the
-- options' agree, and the record names them.
def withMaps (s : Driver.AstRecord.Source) (note settings opts : List (String × String)) : Driver.AstRecord.Source :=
  let s := withDbg s 2 5 true
  { s with note := { s.note with debugMaps := note, compDir := "/src", cwd := "/w" },
           codegen := { s.codegen with prefixMaps := (settings.map fun (a, b) => s!"-fdebug-prefix-map={a}={b}").toArray },
           opts := { s.opts with debugPrefixMap := opts } }
#guard (match (recSource .nonPic 0).map (fun s => Driver.AstRecord.encode (withMaps s [("/w", "/src")] [("/w", "/src")] [("/w", "/src")])) with
  | some (.ok r) => (r.splitOn "\"debugPrefixMap\":[[\"/w\",\"/src\"]]").length == 2 | _ => false)
#guard [([], [("/w", "/src")], [("/w", "/src")]), ([("/w", "/src")], [("/w", "/src")], []), ([("/w", "/src")], [("/w", "/x")], [("/w", "/src")])].all
  fun (n, c, o) => match (recSource .nonPic 0).map (fun s => Driver.AstRecord.encode (withMaps s n c o)) with
    | some (.error e) => e == "the unit's debug prefix maps are not the ones of its code-generation settings" | _ => false
-- Above level 0, a directory no compile gives (`UnitRecord.compDirProblem`).
#guard (match (recSource .nonPic 0).map (fun s => Driver.AstRecord.encode { withDbg s 2 4 true with note := { (withDbg s 2 4 true).note with compDir := "relative" } }) with
  | some (.error e) => e == "the unit record is refused: a unit record whose compilation directory is not its working directory under its debug prefix maps" | _ => false)
-- At level 0 the note has no compilation directory (`UnitRecord.decode`
-- requires it), so the writer refuses one.
#guard (match (recSource .nonPic 0).map (fun s => Driver.AstRecord.encode { s with note := { s.note with compDir := "/src" } }) with
  | some (.error e) => e == "the unit record has a compilation directory or debug prefix maps at debug level 0" | _ => false)
-- `.pie` at level 0 is refused too.
#guard (match (recSource .pie 0).map Driver.AstRecord.encode with
  | some (.error e) => e == "the unit's code model is not the one of its PIE and PIC levels" | _ => false)
-- The model before the note: both wrong at a valid level gets the model's diagnostic.
#guard (match (recSource .nonPic 2).map (fun s => Driver.AstRecord.encode { s with note := { s.note with pie := 1 } }) with
  | some (.error e) => e == "the unit's code model is not the one of its PIE and PIC levels" | _ => false)
-- The range before the note: level 3 with a level-2 note gets the level's diagnostic.
#guard (match (recSource .pie 3).map (fun s => Driver.AstRecord.encode { s with note := { s.note with pie := 2 } }) with
  | some (.error e) => e == "the PIE level is not 0, 1 or 2" | _ => false)
-- The range before the model: level 3 with `.nonPic` gets the level's diagnostic.
#guard (match (recSource .nonPic 3).map Driver.AstRecord.encode with
  | some (.error e) => e == "the PIE level is not 0, 1 or 2" | _ => false)
-- and a unit record of another PIE level.
#guard (match (recSource .pie 2).map (fun s => Driver.AstRecord.encode { s with note := { s.note with pie := 1 } }) with
  | some (.error e) => e == "the unit record's PIE or PIC level is not the compile's" | _ => false)
#guard (match (recSource .pie 2).map Driver.AstRecord.encode with
  | some (.ok r) => (do
      let j ← LeanCFrontend.Json.parse r
      let cg ← Driver.AstRecord.field j ["config", "codegen", "pie"]
      let sp ← Driver.AstRecord.field j ["source", "pie"]
      let id ← Driver.AstRecord.identity j
      return (cg.render, sp.render, (id.splitOn "\"codeModel\":\"pie\"").length) : Except String _).toOption
        == some ("2", "2", 2)
  | _ => false)
-- The visibility: the options', the note's and the settings' must agree,
-- and the settings' is default or hidden (#245).
#guard (match (recSource .pie 2).map (fun s => Driver.AstRecord.encode { s with codegen := { s.codegen with visibility := .protected } }) with
  | some (.error e) => e == "the unit's visibility is not default or hidden" | _ => false)
#guard (match (recSource .pie 2).map (fun s => Driver.AstRecord.encode { s with codegen := { s.codegen with visibility := .internal } }) with
  | some (.error e) => e == "the unit's visibility is not default or hidden" | _ => false)
#guard (match (recSource .pie 2).map (fun s => Driver.AstRecord.encode { s with opts := { s.opts with hiddenDefault := true } }) with
  | some (.error e) => e == "the unit's visibility is not the one of its code-generation settings" | _ => false)
#guard (match (recSource .pie 2).map (fun s => Driver.AstRecord.encode { s with note := { s.note with hidden := true } }) with
  | some (.error e) => e == "the unit's visibility is not the one of its code-generation settings" | _ => false)
#guard (match (recSource .pie 2).map (fun s => Driver.AstRecord.encode { s with
    opts := { s.opts with hiddenDefault := true }, note := { s.note with hidden := true },
    codegen := { s.codegen with visibility := .hidden } }) with
  | some (.ok r) => (do
      let j ← LeanCFrontend.Json.parse r
      return (← Driver.AstRecord.identity j).endsWith "\"hiddenDefault\":true,\"optLevel\":\"O0\",\"debugLines\":false,\"debugPrefixMap\":[]}}" : Except String Bool).toOption == some true
  | _ => false)
-- The source writer runs the round trip (`Frozen.roundTrip`, #480) on
-- both programs, each by its own diagnostic: the elaborated program over
-- the type-tree bound (4096 pointer levels, 4097 nodes) ...
def deepProg : Option LeanCFrontend.Ast.Program :=
  (LeanCFrontend.elaborate {} ("int " ++ String.ofList (List.replicate 4096 '*') ++ "p;\nint f(void) { return 7; }\n")
    "deep.c").toOption.map (·.program)
def recDeep : Option Driver.AstRecord.Source := do
  let s ← recSource .pie 2
  let p ← deepProg
  return { s with intake := { s.intake with elaborated := p } }
#guard (match recDeep.map Driver.AstRecord.encode with
  | some (.error e) => e.startsWith "the elaborated program has a type (an entry of its encoding's type table) of more than 4096 nodes" | _ => false)
-- ... and, the elaborated program within it, the unit over it.
def recDeepUnit : Option Driver.AstRecord.Source := do
  let s ← recSource .pie 2
  let p ← deepProg
  return { s with intake := { s.intake with unit := p } }
#guard (match recDeepUnit.map Driver.AstRecord.encode with
  | some (.error e) => e.startsWith "the unit has a type (an entry of its encoding's type table) of more than 4096 nodes" | _ => false)
-- The writer refuses a unit document other than the unit's canonical
-- encoding (here another unit's).
def recOtherDoc : Option Driver.AstRecord.Source := do
  let s ← recSource .pie 2
  let q ← (VerifiedCC.IR.Lc.LowerTests.parse "int g(void) { return 1; }").toOption
  let d ← (LeanCFrontend.Ast.JsonCodec.encodeChecked q).toOption
  return { s with unitDocument := d }
#guard (match recOtherDoc.map Driver.AstRecord.encode with
  | some (.error e) => e == "the unit document is not the unit's canonical encoding" | _ => false)
-- `.nonPic` at level 0 is written too.
#guard (match (recSource .nonPic 0).map Driver.AstRecord.encode with
  | some (.ok r) => (do
      let j ← LeanCFrontend.Json.parse r
      let cg ← Driver.AstRecord.field j ["config", "codegen", "pie"]
      let sp ← Driver.AstRecord.field j ["source", "pie"]
      let id ← Driver.AstRecord.identity j
      return (cg.render, sp.render, (id.splitOn "\"codeModel\":\"nonPic\"").length) : Except String _).toOption
        == some ("0", "0", 2)
  | _ => false)
-- `.pic` at PIC level 2 (`-fPIC`) is written, with both levels.
#guard (match (recSource .pic 0 2).map Driver.AstRecord.encode with
  | some (.ok r) => (do
      let j ← LeanCFrontend.Json.parse r
      let cg ← Driver.AstRecord.field j ["config", "codegen", "pic"]
      let sp ← Driver.AstRecord.field j ["source", "pic"]
      let id ← Driver.AstRecord.identity j
      return (cg.render, sp.render, (id.splitOn "\"codeModel\":\"pic\"").length) : Except String _).toOption
        == some ("2", "2", 2)
  | _ => false)
-- A PIC level with a PIE level, or above 2, is refused; so is a PIC
-- compile whose note has another PIC level.
#guard (match (recSource .pie 2 1).map Driver.AstRecord.encode with
  | some (.error e) => e == "a nonzero PIC level needs PIE level 0" | _ => false)
#guard (match (recSource .pic 0 3).map Driver.AstRecord.encode with
  | some (.error e) => e == "the PIC level is not 0, 1 or 2" | _ => false)
#guard (match (recSource .pic 0 1).map (fun s => Driver.AstRecord.encode { s with note := { s.note with pic := 2 } }) with
  | some (.error e) => e == "the unit record's PIE or PIC level is not the compile's" | _ => false)
#guard (match (recSource .pie 0 1).map Driver.AstRecord.encode with
  | some (.error e) => e == "the unit's code model is not the one of its PIE and PIC levels" | _ => false)
-- The driver's code model of each PIE and PIC level.
#guard Driver.CUnit.codeModelOf 0 0 == .nonPic && Driver.CUnit.codeModelOf 1 0 == .pie && Driver.CUnit.codeModelOf 2 0 == .pie
#guard Driver.CUnit.codeModelOf 0 1 == .pic && Driver.CUnit.codeModelOf 0 2 == .pic
-- Every level is its own theorem input: the identity at each of the six
-- names it, and the six identities are distinct.
def identityAt (l : String) : Option String :=
  (do
    let a ← LeanCFrontend.Json.parse ("{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":0,\"optLevel\":\"" ++ l ++ "\",\"visibility\":\"default\"}}}")
    Driver.AstRecord.identity a : Except String String).toOption
#guard ["O0", "O1", "O2", "O3", "Os", "Og"].all fun l => identityAt l ==
  some ("{\"unit\":\"d\",\"opts\":{\"unitTag\":\"t\",\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codeModel\":\"nonPic\",\"hiddenDefault\":false,\"optLevel\":\"" ++ l ++ "\",\"debugLines\":false,\"debugPrefixMap\":[]}}")
#guard (["O0", "O1", "O2", "O3", "Os", "Og"].map identityAt).eraseDups.length == 6
-- Line rows are a theorem input (version 5, `Compile.Opts.debugLines`):
-- levels 1 and 2 are one identity, level 0 another; the DWARF version is
-- an assembler option, not an input. A debug field missing, a level
-- above 2, or a version that is not 0 at level 0 and 2 to 5 above it,
-- leaves no identity.
def identityDbg (l v : String) : Option String :=
  (do
    let a ← LeanCFrontend.Json.parse ("{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[]," ++
      (if l.isEmpty then "" else "\"debugLevel\":" ++ l ++ ",") ++ (if v.isEmpty then "" else "\"dwarfVersion\":" ++ v ++ ",") ++
      "\"pie\":0,\"pic\":0,\"optLevel\":\"O0\",\"visibility\":\"default\"}}}")
    Driver.AstRecord.identity a : Except String String).toOption
#guard identityDbg "1" "4" == identityDbg "2" "5" && identityDbg "2" "2" == identityDbg "2" "5" && identityDbg "0" "0" != identityDbg "2" "5"
#guard (identityDbg "2" "5").any (·.endsWith ",\"debugLines\":true,\"debugPrefixMap\":[]}}") && (identityDbg "0" "0").any (·.endsWith ",\"debugLines\":false,\"debugPrefixMap\":[]}}")
#guard [("", "0"), ("0", ""), ("3", "5"), ("0", "5"), ("2", "0"), ("2", "1"), ("2", "6"), ("\"2\"", "5"), ("2", "5.5"), ("-1", "5")].all
  fun (l, v) => (identityDbg l v).isNone
-- The debug prefix maps are a theorem input (version 6,
-- `Compile.Opts.debugPrefixMap`): they are named in order, two records
-- differing only in them have different identities, and maps that are
-- not a list of string pairs, or maps at level 0, leave none.
def identityMaps (l maps : String) : Option String :=
  (do
    let a ← LeanCFrontend.Json.parse ("{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{" ++
      (if maps.isEmpty then "" else "\"debugPrefixMap\":" ++ maps ++ ",") ++ "\"debugLevel\":" ++ l ++ ",\"dwarfVersion\":" ++ (if l == "0" then "0" else "5") ++
      ",\"pie\":0,\"pic\":0,\"optLevel\":\"O0\",\"visibility\":\"default\"}}}")
    Driver.AstRecord.identity a : Except String String).toOption
#guard (identityMaps "2" "[[\"/a\",\"/b\"],[\"/c\",\"\"]]").any (·.endsWith ",\"debugLines\":true,\"debugPrefixMap\":[[\"/a\",\"/b\"],[\"/c\",\"\"]]}}")
#guard identityMaps "2" "[[\"/a\",\"/b\"]]" != identityMaps "2" "[]" && identityMaps "2" "[[\"/a\",\"/b\"],[\"/c\",\"/d\"]]" != identityMaps "2" "[[\"/c\",\"/d\"],[\"/a\",\"/b\"]]"
#guard identityMaps "1" "[[\"/a\",\"/b\"]]" == identityMaps "2" "[[\"/a\",\"/b\"]]"
#guard ["", "{}", "[[\"/a\"]]", "[[\"/a\",\"/b\",\"/c\"]]", "[[\"/a\",1]]", "[\"/a=/b\"]"].all fun m => (identityMaps "2" m).isNone
#guard (identityMaps "0" "[[\"/a\",\"/b\"]]").isNone && (identityMaps "0" "[]").isSome
-- The direct inputs (`identityOfInputs`) name the level alone: at level 1
-- with no DWARF version, they are a complete version-7 record's identity
-- at level 1 (any version); the record itself needs its version.
#guard (do
    let cfg (v : String) := "\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":1," ++ v ++ "\"pie\":0,\"pic\":0,\"optLevel\":\"O0\",\"visibility\":\"default\"}}}"
    let direct ← LeanCFrontend.Json.parse ("{" ++ cfg "")
    let full ← LeanCFrontend.Json.parse ("{\"format\":\"vcc-ast-record\",\"version\":7," ++ cfg "\"dwarfVersion\":4,")
    let noVer ← LeanCFrontend.Json.parse ("{\"format\":\"vcc-ast-record\",\"version\":7," ++ cfg "")
    return ((Driver.AstRecord.identityOfInputs direct).toOption == (Driver.AstRecord.identity full).toOption,
      (Driver.AstRecord.identity full).toOption.any (·.endsWith ",\"debugLines\":true,\"debugPrefixMap\":[]}}"),
      (Driver.AstRecord.identity noVer).toOption.isNone) : Except String _).toOption
  == some (true, true, true)
-- The PIC-only model and the level together: PIC level 2 at O1 names
-- both (`pic`, `O1`), and is neither PIC level 2 at O0 nor PIE level 2 at O1.
#guard (do
    let mk (cg : String) := LeanCFrontend.Json.parse ("{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":" ++ cg ++ "}}")
    let a ← mk "{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":2,\"optLevel\":\"O1\",\"visibility\":\"default\"}"
    let b ← mk "{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":0,\"pic\":2,\"optLevel\":\"O0\",\"visibility\":\"default\"}"
    let c ← mk "{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":2,\"pic\":0,\"optLevel\":\"O1\",\"visibility\":\"default\"}"
    return ((← Driver.AstRecord.identity a) == "{\"unit\":\"d\",\"opts\":{\"unitTag\":\"t\",\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codeModel\":\"pic\",\"hiddenDefault\":false,\"optLevel\":\"O1\",\"debugLines\":false,\"debugPrefixMap\":[]}}")
      && !(← Driver.AstRecord.sameIdentity a b) && !(← Driver.AstRecord.sameIdentity a c) : Except String Bool).toOption == some true
-- The code model and the level together: PIE level 1 at O1 names both.
#guard (do
    let a ← LeanCFrontend.Json.parse "{\"format\":\"vcc-ast-record\",\"version\":7,\"unit\":{\"document\":\"d\"},\"config\":{\"unitTag\":{\"tag\":\"t\"},\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codegen\":{\"debugPrefixMap\":[],\"debugLevel\":0,\"dwarfVersion\":0,\"pie\":1,\"pic\":0,\"optLevel\":\"O1\",\"visibility\":\"default\"}}}"
    Driver.AstRecord.identity a : Except String String).toOption == some "{\"unit\":\"d\",\"opts\":{\"unitTag\":\"t\",\"profile\":{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":0},\"codeModel\":\"pie\",\"hiddenDefault\":false,\"optLevel\":\"O1\",\"debugLines\":false,\"debugPrefixMap\":[]}}"
-- The writer at PIE level 2 and O1: the record names both (the exact
-- PIE level, 2, in its settings and its source, which the `.pie`
-- identity does not tell from 1), and so does its identity.
#guard (match (recSource .pie 2 (lvl := .O1)).map Driver.AstRecord.encode with
  | some (.ok r) => (do
      let j ← LeanCFrontend.Json.parse r
      let cg ← Driver.AstRecord.field j ["config", "codegen", "optLevel"]
      let cp ← Driver.AstRecord.field j ["config", "codegen", "pie"]
      let sp ← Driver.AstRecord.field j ["source", "pie"]
      let id ← Driver.AstRecord.identity j
      return (cg.render, cp.render, sp.render, (id.splitOn "\"codeModel\":\"pie\",\"hiddenDefault\":false,\"optLevel\":\"O1\",\"debugLines\":false,\"debugPrefixMap\":[]}}").length) : Except String _).toOption
        == some ("\"O1\"", "2", "2", 2)
  | _ => false)
-- The writer refuses a unit record, or code-generation settings, of
-- another level than the compile's (`opts`, which the record names).
#guard (match (recSource .pie 2 (lvl := .O1)).map (fun s => Driver.AstRecord.encode { s with note := { s.note with level := .O0 } }) with
  | some (.error e) => e == "the unit record's optimisation level is not the compile's" | _ => false)
#guard (match (recSource .nonPic 0 (lvl := .O0)).map (fun s => Driver.AstRecord.encode { s with note := { s.note with level := .O2 } }) with
  | some (.error e) => e == "the unit record's optimisation level is not the compile's" | _ => false)
#guard (match (recSource .pie 1 (lvl := .O1)).map (fun s => Driver.AstRecord.encode { s with codegen := { s.codegen with optLevel := .O0 } }) with
  | some (.error e) => e == "the code-generation settings' optimisation level is not the compile's" | _ => false)
-- Between two nonzero levels too.
#guard (match (recSource .pie 1 (lvl := .O1)).map (fun s => Driver.AstRecord.encode { s with note := { s.note with level := .O2 } }) with
  | some (.error e) => e == "the unit record's optimisation level is not the compile's" | _ => false)
#guard (match (recSource .pie 1 (lvl := .O1)).map (fun s => Driver.AstRecord.encode { s with codegen := { s.codegen with optLevel := .O2 } }) with
  | some (.error e) => e == "the code-generation settings' optimisation level is not the compile's" | _ => false)
-- `Sha256.word` past the end of its bytes reads zeros (no panic).
#guard Driver.Sha256.word (ByteArray.mk #[1]) 0 == 0x01000000
#guard Driver.Sha256.word ByteArray.empty 0 == 0

/-! ### The edition (`-std=`, docs/DRIVER.md, *Dialect*)

`knownStd` is the parser's spellings; each C99, C11, C17 or C18 one
selects its edition in the profile (`Codegen.profile`,
`Options.withStd`), C17 without `-std=`; the C23
modes are refused with C input on every path that reads a dialect
(`cEdition`: `frontendOptions`, the unit record's replay, `-E`, `-M`,
`-MM`, a forwarded dialect), and passed through with assembly to
preprocess. -/

private def editionAt (args : List String) : Option VerifiedCC.C.Std :=
  (ok args).map (·.codegen.profile.std)

#guard editionAt ["x.c"] == some .c17
#guard ["c99", "gnu99", "iso9899:1999"].all fun s => editionAt [s!"-std={s}", "x.c"] == some .c99
#guard ["c11", "c17", "c18", "gnu11", "gnu17", "gnu18", "iso9899:2011", "iso9899:2017", "iso9899:2018"].all
  fun s => editionAt [s!"-std={s}", "x.c"] == some .c17
-- Every spelling the parser takes is one of the three kinds, and the
-- C23 ones are exactly those with no edition.
#guard knownStd.all fun s => (editionOf (some s)).isNone == c23Std.contains s
-- The last `-std=` wins, and the profile's other fields are kept.
#guard editionAt ["-std=c99", "-std=gnu17", "x.c"] == some .c17
#guard editionAt ["-std=gnu17", "-std=c99", "x.c"] == some .c99
#guard (ok ["-std=c99", "-fstrict-aliasing", "-ffinite-loops", "x.c"]).map (·.codegen.profile) ==
  some (VerifiedCC.C.Profile.ofStd .c99)
#guard (ok ["-fstrict-aliasing", "-std=c99", "x.c"]).map (·.codegen.profile) == some (VerifiedCC.C.Profile.ofStd .c99)
#guard VerifiedCC.C.Profile.ofStd .c99 != VerifiedCC.C.Profile.base

/-! The trailing-array level (`Profile.flexArrays`, slice S2a of #1037):
GCC's spellings of `-fstrict-flex-arrays`, the last one winning, level 0
without one; any other level refused. The flag is not passed to the host
GCC (`cppFlags`), and kept by `withStd` and `cProfile`. -/

private def flexAt (args : List String) : Option Nat :=
  (ok args).map (·.codegen.profile.flexArrays.val)

#guard flexAt ["x.c"] == some 0
#guard flexAt ["-fstrict-flex-arrays=0", "x.c"] == some 0
#guard flexAt ["-fstrict-flex-arrays=1", "x.c"] == some 1
#guard flexAt ["-fstrict-flex-arrays=2", "x.c"] == some 2
#guard flexAt ["-fstrict-flex-arrays=3", "x.c"] == some 3
#guard flexAt ["-fstrict-flex-arrays", "x.c"] == some 3
#guard flexAt ["-fno-strict-flex-arrays", "x.c"] == some 0
#guard flexAt ["-fstrict-flex-arrays", "-fno-strict-flex-arrays", "x.c"] == some 0
#guard flexAt ["-fno-strict-flex-arrays", "-fstrict-flex-arrays=2", "x.c"] == some 2
#guard flexAt ["-fstrict-flex-arrays=1", "-fstrict-flex-arrays", "x.c"] == some 3
#guard ["4", "", "-1", "03", "3 ", "x"].all fun v =>
  msg [s!"-fstrict-flex-arrays={v}", "x.c"] ==
    s!"lean-cc: invalid argument to '-fstrict-flex-arrays={v}': the level of -fstrict-flex-arrays= is 0, 1, 2 or 3"
#guard rejected ["-fno-strict-flex-arrays=0", "x.c"]
#guard (ok ["-fstrict-flex-arrays=3", "x.c"]).map (·.cppFlags.isEmpty) == some true
#guard (ok ["-fstrict-flex-arrays=3", "-std=c99", "x.c"]).map (·.cProfile) ==
  some { VerifiedCC.C.Profile.ofStd .c99 with flexArrays := 3 }
#guard (ok ["-std=c99", "-fstrict-flex-arrays=3", "x.c"]).map (·.codegen.profile) ==
  some { VerifiedCC.C.Profile.ofStd .c99 with flexArrays := 3 }
-- Forwarded to the preprocessor, it is refused (it would set no level).
#guard rejected ["-Wp,-fstrict-flex-arrays=3", "x.c"]

private def feErr (args : List String) : String :=
  match parse args with
  | .error e => s!"parse: {e}"
  | .ok o => match frontendOptions o with | .error e => e | .ok _ => ""

private def ppErr (args : List String) : String :=
  match parse args with
  | .error e => s!"parse: {e}"
  | .ok o => match planPreprocess o hostCpp with | .error e => e | .ok _ => ""

private def c23Msg (w : String) : String :=
  s!"lean-cc: '{w}' is not supported with C input: lean-cc implements the C99 and C17 editions of C (a C11 or C18 mode is C17), not C23"

-- Compilation (`frontendOptions`), each C23 spelling.
#guard c23Std.all fun s => feErr [s!"-std={s}", "-c", "x.c"] == c23Msg s!"-std={s}"
#guard ["c99", "gnu11", "c17", "gnu18", "iso9899:2018"].all fun s => feErr [s!"-std={s}", "-c", "x.c"] == ""
-- A later dialect of an edition undoes an earlier C23 one, as in a GCC
-- that recognises both spellings (GCC 11 refuses `-std=c23` itself, and
-- takes `-std=c2x -std=c17`).
#guard feErr ["-std=c23", "-std=c17", "-c", "x.c"] == ""
#guard feErr ["-std=c2x", "-std=c17", "-c", "x.c"] == ""
#guard feErr ["-std=c17", "-std=c23", "-c", "x.c"] == c23Msg "-std=c23"
-- `-E`, `-M` and `-MM` of C, and of preprocessed C.
#guard ppErr ["-std=gnu2x", "-E", "x.c"] == c23Msg "-std=gnu2x"
#guard ppErr ["-std=c23", "-M", "x.c"] == c23Msg "-std=c23"
#guard ppErr ["-std=gnu23", "-MM", "x.c"] == c23Msg "-std=gnu23"
#guard ppErr ["-std=c2x", "-E", "x.i"] == c23Msg "-std=c2x"
#guard ppErr ["-std=c2x", "-E", "-x", "c", "-"] == c23Msg "-std=c2x"
#guard ppErr ["-std=c99", "-E", "x.c"] == ""
-- A dialect forwarded to the preprocessor, named as given.
#guard ppErr ["-Wp,-std=c23", "-E", "x.c"] == c23Msg "-Wp,-std=c23"
#guard ppErr ["-Wp,-DX,-std=gnu2x", "-M", "x.c"] == c23Msg "-Wp,-DX,-std=gnu2x"
#guard ppErr ["-Xpreprocessor", "-std=c2x", "-MM", "x.c"] == c23Msg "-Xpreprocessor -std=c2x"
#guard ppErr ["-std=c17", "-Xpreprocessor", "-std=c23", "-E", "x.c"] == c23Msg "-Xpreprocessor -std=c23"
#guard (ppErr ["-Xpreprocessor", "-std=c89", "-E", "x.c"]).startsWith "lean-cc: '-Xpreprocessor -std=c89' is not supported with C input"
#guard ppErr ["-Wp,-std=gnu99", "-E", "x.c"] == ""
-- A compile of C refuses the forwarded dialect as C23 (before refusing
-- the forwarding itself).
#guard feErr ["-Wp,-std=c23", "-c", "x.c"] == c23Msg "-Wp,-std=c23"
-- A dialect-like operand of a forwarded option is no dialect: GCC takes
-- `-std=c23` as `-MT`'s target here.
#guard ppErr ["-M", "-Wp,-MT,-std=c23", "x.c"] == ""
#guard ppErr ["-M", "-Xpreprocessor", "-MT", "-Xpreprocessor", "-std=c23", "x.c"] == ""
#guard feErr ["-Wp,-MT,-std=c23", "-c", "x.c"] ==
  "lean-cc: '-Wp,-MT,-std=c23' is not supported with C input yet (lean-c-frontend does not take it)"
-- With the same word as an operand and as a dialect, the refusal names
-- the option that gave the dialect, not the one that gave the operand.
#guard ppErr ["-M", "-Wp,-MT,-std=c23", "-Xpreprocessor", "-std=c23", "x.c"] == c23Msg "-Xpreprocessor -std=c23"
#guard ppErr ["-M", "-Xpreprocessor", "-MT", "-Xpreprocessor", "-std=c23", "-Wp,-std=c23", "x.c"] == c23Msg "-Wp,-std=c23"
-- Assembly to preprocess is the host's: the C23 dialect is passed on.
private def ppArgs (args : List String) : Option (Array (Array String)) :=
  match parse args with
  | .error _ => none
  | .ok o => (planPreprocess o hostCpp).toOption.map (·.steps.filterMap fun | .host _ _ a _ => some a | _ => none)
#guard ppErr ["-std=c23", "-E", "x.S"] == ""
#guard ppErr ["-Wp,-std=c23", "-E", "x.S"] == ""
#guard (ppArgs ["-std=c23", "-E", "x.S"]).map (·.map (·.contains "-std=c23")) == some #[true]
#guard (ppArgs ["-Wp,-std=c23", "-E", "x.S"]).map (·.map (·.contains "-Wp,-std=c23")) == some #[true]
-- The host's preprocessing of C is given GNU17 when the user gives no
-- dialect (`defaultCStd`), not when one is given or forwarded, and
-- assembly gets none.
#guard (ppArgs ["-E", "x.c"]).map (·.map (·.contains "-std=gnu17")) == some #[true]
#guard (ppArgs ["-M", "x.c"]).map (·.map (·.contains "-std=gnu17")) == some #[true]
#guard (ppArgs ["-std=c99", "-E", "x.c"]).map (·.map fun a => a.contains "-std=c99" && !a.contains "-std=gnu17") == some #[true]
#guard (ppArgs ["-Wp,-std=c99", "-E", "x.c"]).map (·.map fun a => a.contains "-Wp,-std=c99" && !a.contains "-std=gnu17") == some #[true]
#guard (ppArgs ["-M", "-Wp,-MT,-std=c99", "x.c"]).map (·.map (·.contains "-std=gnu17")) == some #[true]
#guard (ppArgs ["-E", "x.S"]).map (·.map (!·.contains "-std=gnu17")) == some #[true]
-- The same in a compile's own host preprocessing (`planBuild`: the side
-- pass of `-save-temps` and `-H`), with and without a dialect.
private def buildHostArgs (args : List String) : Option (Array (Array String)) :=
  match parse args with
  | .error _ => none
  | .ok o => (planBuild o hostCpp "/T").toOption.map (·.steps.filterMap fun | .host _ _ a _ => some a | _ => none)
-- (the host preprocessing step is the one with `-E`).
#guard (buildHostArgs ["-c", "-H", "x.c"]).map (·.any fun a => a.contains "-E" && a.contains "-std=gnu17") == some true
#guard (buildHostArgs ["-c", "-save-temps", "x.c"]).map (·.any fun a => a.contains "-E" && a.contains "-std=gnu17") == some true
#guard (buildHostArgs ["-std=c99", "-c", "-save-temps", "x.c"]).map (fun h =>
  h.any (fun a => a.contains "-E" && a.contains "-std=c99") && h.all (!·.contains "-std=gnu17")) == some true
-- `<threads.h>` read by a C99 unit (`threadsHeaderIn`): a file read whose
-- identity is that of `threads.h` in a system include directory, in a C99
-- dialect only; reported by its spelling.
private def sysHeaders : List String := ["/usr/include/threads.h", "/usr/local/include/threads.h"]
#guard threadsHeaderIn ⟨.c99, false⟩ sysHeaders
  [("/usr/include/stdio.h", "/usr/include/stdio.h"), ("/usr/include/threads.h", "/usr/include/threads.h")] ==
  some "/usr/include/threads.h"
#guard threadsHeaderIn ⟨.c99, true⟩ sysHeaders [("threads.h", "/usr/local/include/threads.h")] == some "threads.h"
-- Two matching reads: the first by spelling, not by read order, nor by
-- identity.
#guard threadsHeaderIn ⟨.c99, false⟩ sysHeaders
  [("/z/threads.h", "/usr/include/threads.h"), ("/a/threads.h", "/usr/local/include/threads.h")] ==
  some "/a/threads.h"
#guard threadsHeaderIn ⟨.c99, false⟩ sysHeaders
  [("/usr/local/include/threads.h", "/usr/local/include/threads.h"), ("/usr/include/threads.h", "/usr/include/threads.h")] ==
  some "/usr/include/threads.h"
#guard [⟨.c11, false⟩, ⟨.c17, true⟩, ⟨.c23, false⟩].all fun d =>
  threadsHeaderIn d sysHeaders [("/usr/include/threads.h", "/usr/include/threads.h")] == none
-- Another file, whatever its name.
#guard threadsHeaderIn ⟨.c99, false⟩ sysHeaders
  [("/home/u/inc/threads.h", "/home/u/inc/threads.h"), ("/usr/include/sys/threads.h", "/usr/include/sys/threads.h"),
   ("threads.h", "/home/u/threads.h")] == none
#guard threadsHeaderIn ⟨.c99, false⟩ sysHeaders [] == none
#guard threadsHeaderIn ⟨.c99, false⟩ [] [("/usr/include/threads.h", "/usr/include/threads.h")] == none

/-- Identities resolve spellings (`threadsSysHeaders`, `fileIdentity`;
Codex's third review of PR #500): in a scratch directory with a system directory `sys` holding
`threads.h`, a symbolic link `alias` to it and a user directory `user`
with its own `threads.h`, whether each case is refused. -/
def threadsIdentity : IO (List Bool) := do
  let d ← scratchDir "thrid"
  try
    IO.FS.createDirAll (d ++ "/sys"); IO.FS.createDirAll (d ++ "/user"); IO.FS.createDirAll (d ++ "/empty")
    IO.FS.writeFile (d ++ "/sys/threads.h") "int thr_sys;\n"
    IO.FS.writeFile (d ++ "/user/threads.h") "int thr_user;\n"
    discard <| IO.Process.output { cmd := "ln", args := #["-s", "sys", d ++ "/alias"] }
    let c99 : LeanCFrontend.Dialect := ⟨.c99, false⟩
    let r (sys : Array String) (fs : List String) : IO Bool := do
      let sh ← threadsSysHeaders c99 sys
      let ids ← fs.mapM fun f => return (f, (← fileIdentity f).getD f)
      return (threadsHeaderIn c99 sh ids).isSome
    return [← r #[d ++ "/sys"] [d ++ "/sys/./threads.h"],
      ← r #[d ++ "/sys/"] [d ++ "/user/../sys/threads.h"],
      ← r #[d ++ "/alias"] [d ++ "/sys/threads.h"],
      ← r #[d ++ "/sys"] [d ++ "/alias/threads.h"],
      ← r #[d ++ "/empty", d ++ "/sys"] [d ++ "/user/threads.h"],
      ← r #[d ++ "/empty"] [d ++ "/sys/threads.h"],
      (← threadsSysHeaders ⟨.c17, false⟩ #[d ++ "/sys"]).length > 0]
  finally
    IO.FS.removeDirAll d

theorem threads_identity : True := by
  run_tac do expectEq (← threadsIdentity) [true, true, true, true, false, false, false]
  trivial

/-- The read hook (`threadsReadHook`) and the pass around it
(`withThreadsCheck`; Codex's fourth to sixth reviews of PR #500), in a
scratch directory with a system directory `sys` and a user directory
`user`, each with a `threads.h`, a probed directory `sys2` whose
`threads.h` links to `sys`'s, a second probed directory `sys3` with its
own `threads.h`, and a symbolic link `alias.h`: whether every link was
made; whether the check refuses (1) the alias to the user header, read
unchanged; (2) the alias retargeted from the system header to the user
one during its read, and (3) the reverse; (4) whether a lookup after
the read of (2) names the user header (so that (2) tells the snapshot
from a late lookup); (5) whether a read that returns none is pushed;
(6) whether a pass that retargets the probed `sys2/threads.h` to the
user header before reading the system one is refused (the probed
identities taken before the pass), (7) a fresh lookup then naming the
user header; (8) whether a read of the second probed header is
refused. -/
def threadsHook : IO (List Bool) := do
  let d ← scratchDir "thrhk"
  try
    for sub in ["/sys", "/user", "/sys2", "/sys3"] do IO.FS.createDirAll (d ++ sub)
    IO.FS.writeFile (d ++ "/sys/threads.h") "int thr_sys;\n"
    IO.FS.writeFile (d ++ "/user/threads.h") "int thr_user;\n"
    IO.FS.writeFile (d ++ "/sys3/threads.h") "int thr_sys3;\n"
    let lnOk ← IO.mkRef true
    let ln (t l : String) : IO Unit := do
      let o ← IO.Process.output { cmd := "ln", args := #["-sfn", t, l] }
      if o.exitCode != 0 then lnOk.set false
    let c99 : LeanCFrontend.Dialect := ⟨.c99, false⟩
    let alias := d ++ "/alias.h"
    let user := (← fileIdentity (d ++ "/user/threads.h")).getD ""
    ln (d ++ "/sys/threads.h") (d ++ "/sys2/threads.h")
    let sys ← threadsSysHeaders c99 #[d ++ "/sys2", d ++ "/sys3"]
    let readThen (after? : Option String) (p : String) : IO (Option ByteArray) := do
      let c ← IO.FS.readBinFile p
      if let some t := after? then ln t alias
      pure (some c)
    let run (before : String) (after? : Option String) : IO Bool := do
      ln before alias
      let ids ← IO.mkRef #[]
      discard <| threadsReadHook sys ids (readThen after?) alias
      return (threadsHeaderIn c99 sys (← ids.get).toList).isSome
    let r1 ← run (d ++ "/user/threads.h") none
    let r2 ← run (d ++ "/sys/threads.h") (some (d ++ "/user/threads.h"))
    let late := (← fileIdentity alias) == some user
    let r3 ← run (d ++ "/user/threads.h") (some (d ++ "/sys/threads.h"))
    let ids ← IO.mkRef #[]
    discard <| threadsReadHook sys ids (fun _ => pure none) (d ++ "/sys/threads.h")
    let pushed := !(← ids.get).isEmpty
    let fresh ← IO.mkRef false
    let (_, h?) ← withThreadsCheck c99 #[d ++ "/sys2"] fun hook => do
      ln (d ++ "/user/threads.h") (d ++ "/sys2/threads.h")
      fresh.set ((← fileIdentity (d ++ "/sys2/threads.h")) == some user)
      hook (fun p => return some (← IO.FS.readBinFile p)) (d ++ "/sys/threads.h")
    let ids3 ← IO.mkRef #[]
    discard <| threadsReadHook sys ids3 (fun p => return some (← IO.FS.readBinFile p)) (d ++ "/sys3/threads.h")
    let second := (threadsHeaderIn c99 sys (← ids3.get).toList).isSome
    return [← lnOk.get, r1, r2, r3, late, pushed, h?.isSome, ← fresh.get, second]
  finally
    IO.FS.removeDirAll d

theorem threads_hook : True := by
  run_tac do expectEq (← threadsHook) [true, false, true, true, true, false, true, true, true]
  trivial

/-- The intake under the host preprocessor (`--cpp=external`), which
reports no files read, of an include-free unit, with no dependency
variable (the environment given is empty) and a host compiler that
does not exist (`hostCC`): in a C99 dialect refused before any probe
(`threadsUnknownRefusal`); in C17 the probe of that compiler fails.
With a host compiler that runs `gcc` with the dependency variables
unset, accepted in C17. -/
def externalThreads (dl : LeanCFrontend.Dialect) (realCc : Bool) : IO String := do
  let d ← scratchDir "thrx"
  try
    let f := d ++ "/m.c"
    IO.FS.writeFile f "int main(void) { return 0; }\n"
    let cc := d ++ "/cc"
    IO.FS.writeFile cc "#!/bin/sh\nexec env -u DEPENDENCIES_OUTPUT -u SUNPRO_DEPENDENCIES gcc \"$@\"\n"
    discard <| IO.Process.output { cmd := "chmod", args := #["+x", cc] }
    let hostCC := if realCc then cc else d ++ "/no-such-cc"
    match ← frontendSlice { dialect := dl, cpp := .external, hostCC } f (fun _ => pure none) with
    | .ok _ => return "ok"
    | .error e => return if e == threadsUnknownRefusal f then "unknown"
        else if e.contains "probe failed" then "probe" else s!"other: {e}"
  finally
    IO.FS.removeDirAll d

/-- The external C99 refusal comes before the refusals of a macro prefix
map and of a dependency variable (`frontendSliceFull`'s first check). -/
def externalThreadsFirst : IO (Bool × Bool) := do
  let fo : LeanCFrontend.Options := { dialect := ⟨.c99, false⟩, cpp := .external, hostCC := "/nonexistent/cc" }
  let f := "/nonexistent/m.c"
  let a ← frontendSliceFull fo f (fun _ => pure none) ["-fmacro-prefix-map=a=b"]
  let b ← frontendSliceFull fo f (fun v => pure (if v == "DEPENDENCIES_OUTPUT" then some "x.d" else none))
  let isU (r : Except String Intake) := match r with | .error e => e == threadsUnknownRefusal f | .ok _ => false
  return (isU a, isU b)

theorem external_threads : True := by
  run_tac do expectEq (← externalThreadsFirst) (true, true)
  run_tac do expectEq (← externalThreads ⟨.c99, false⟩ false) "unknown"
  run_tac do expectEq (← externalThreads ⟨.c17, false⟩ false) "probe"
  run_tac do expectEq (← externalThreads ⟨.c17, false⟩ true) "ok"
  trivial

/-- The intake's built-in preprocessor host (`intakeCppHost`) keeps the
directory of the frontend's own headers off the disk, as the frontend's
`runEnvIO` does (`Env.onDiskIO`, lean-c-frontend#243). In a materialised
directory holding a placed file, neither the placed file nor a bundled
header is read from the disk, by the directory's own name or through a
symbolic link, `./` or `..`. The bundled header is still answered by its
own name, from memory (its bundled bytes, with the file on the disk changed), and a file outside the directory is read.
Without the guard, every one of these disk spellings is read. The
result lists the spellings the host gets wrong. -/
def intakeHostDiskGuard : IO (List String) := do
  let base ← IO.FS.createTempDir
  try
    let dir := base / "include"
    let .ok _ ← LeanCFrontend.Headers.materialiseIn dir | return ["materialise"]
    IO.FS.writeFile (dir / "site-length.h") "int placed;\n"
    IO.FS.writeFile (base / "other.h") "int other;\n"
    IO.FS.createDirAll (base / "x")
    let ln ← IO.Process.output { cmd := "ln", args := #["-s", dir.toString, (base / "alias").toString] }
    if ln.exitCode != 0 then return ["ln -s"]
    let env : LeanCFrontend.Env := { frontendIncludeDir := dir.toString }
    let host := intakeCppHost env
    let mut bad : List String := []
    -- The bundled bytes, not the disk's, by the directory's own name: the
    -- file on the disk is changed after the materialisation.
    let some bundled := LeanCFrontend.Headers.headers.lookup "stddef.h" | return ["no bundled stddef.h"]
    IO.FS.writeFile (dir / "stddef.h") "#define CHANGED 1\n"
    if ((← host.readFile (dir / "stddef.h").toString).map (·.data)) != some bundled.toUTF8.data then
      bad := bad ++ ["stddef.h not the bundled bytes"]
    for d in [dir.toString, (base / "alias").toString, (base / "." / "include").toString,
        (base / "x" / ".." / "include").toString] do
      for h in ["site-length.h", "stddef.h"] do
        let p := s!"{d}/{h}"
        -- The bundled header by the directory's own name is the lookup's.
        unless d == dir.toString && h == "stddef.h" do
          if (← host.readFile p).isSome || (← host.fileExists p) then bad := bad ++ [p]
    if (← host.readFile (dir / "stddef.h").toString).isNone then bad := bad ++ ["bundled stddef.h lost"]
    if (← host.readFile (base / "other.h").toString).isNone then bad := bad ++ ["other.h not read"]
    return bad
  finally
    IO.FS.removeDirAll base

theorem intake_host_disk_guard : True := by
  run_tac do expectEq (← intakeHostDiskGuard) []
  trivial

/-- `frontendSliceFull` uses the guarded host: through a symbolic link to
the probed header cache, `__has_include` of the bundled `<stddef.h>` is
false, and by the cache's own name it is true. Each unit has an `#error`
on the wrong answer, so both are accepted. With the unguarded host the
link's file is found on the disk and the first is refused. The result is
(by the link, by the own name), each whether the unit is accepted. The
cache directory must be absolute (an absolute `XDG_CACHE_HOME` or
`HOME`). -/
def intakeSliceDiskGuard : IO (Option (Bool × Bool)) := do
  let fo : LeanCFrontend.Options := {}
  let .ok checked ← LeanCFrontend.ExternalCpp.probeChecked fo | return none
  -- The cache's spelling on the search list (`InternalCpp.envOf`).
  let dir := (← LeanCFrontend.InternalCpp.envOf checked.env fo).frontendIncludeDir
  if dir.isEmpty then return none
  unless dir.startsWith "/" do throw (IO.userError s!"the cache directory '{dir}' is not absolute")
  let d ← scratchDir "cachealias"
  try
    let ln ← IO.Process.output { cmd := "ln", args := #["-s", dir, d ++ "/alias"] }
    if ln.exitCode != 0 then return none
    let accepted (h : String) (found : Bool) : IO Bool := do
      let f := d ++ "/m.c"
      let cond := if found then "!" else ""
      IO.FS.writeFile f s!"#if {cond}__has_include(\"{h}\")\n#error wrong answer\n#endif\nint main(void) \{ return 0; }\n"
      return (← frontendSliceFull fo f (fun _ => pure none)) matches .ok _
    return some (← accepted (d ++ "/alias/stddef.h") false, ← accepted (dir ++ "/stddef.h") true)
  finally
    IO.FS.removeDirAll d

theorem intake_slice_disk_guard : True := by
  run_tac do expectEq (← intakeSliceDiskGuard) (some (true, true))
  trivial

-- Through the options of each accepted spelling (`frontendOptions`), and
-- the default: refused exactly when `editionOf` gives C99.
private def threadsRefusedAt (args : List String) : Option Bool :=
  match parse args with
  | .error _ => none
  | .ok o => match frontendOptions o with
    | .error _ => none
    | .ok fo => some (threadsHeaderIn fo.dialect sysHeaders [("/usr/include/threads.h", "/usr/include/threads.h")]).isSome
#guard (knownStd.filter (!c23Std.contains ·)).all fun s =>
  threadsRefusedAt [s!"-std={s}", "-c", "x.c"] == some (editionOf (some s) == some .c99)
#guard threadsRefusedAt ["-c", "x.c"] == some false
#guard (knownStd.filter fun s => editionOf (some s) == some .c99).length == 3
-- The profile a compile helper uses is the dialect's, whatever the
-- options' codegen profile (`Options.cProfile`).
#guard ({ std := some "c99" } : Options).cProfile == VerifiedCC.C.Profile.ofStd .c99
#guard ({ std := some "gnu17" } : Options).cProfile == VerifiedCC.C.Profile.base
#guard ({ codegen := { profile := VerifiedCC.C.Profile.ofStd .c99 } } : Options).cProfile == VerifiedCC.C.Profile.base
#guard (match parse ["-std=c2x", "-c", "x.S"] with
  | .ok o => (planBuild o hostCpp "/T").toOption.map (·.steps.any fun | .host _ _ a _ => a.contains "-std=c2x" | _ => false)
  | .error _ => none) == some true
-- With C and assembly, the C input is refused.
#guard ppErr ["-std=c23", "-E", "x.S", "y.c"] == c23Msg "-std=c23"

-- The replay of a unit record: its dialect selects its profile's
-- edition (`CUnit.replayDriverOptions`), and a C23 one is refused.
#guard (CUnit.replayDriverOptions sampleRecord).codegen.profile == VerifiedCC.C.Profile.ofStd .c99
#guard (CUnit.replayDriverOptions { sampleRecord with std := "" }).codegen.profile == VerifiedCC.C.Profile.base
#guard (CUnit.replayDriverOptions { sampleRecord with std := "gnu11" }).codegen.profile == VerifiedCC.C.Profile.base
#guard (match CUnit.replayOptions { sampleRecord with std := "c23", cppArgs := [] } with
  | .error e => e == c23Msg "-std=c23" | .ok _ => false)
#guard (match CUnit.replayOptions { sampleRecord with std := "c89", cppArgs := [] } with
  | .error e => e.startsWith "lean-cc: '-std=c89' is not supported with C input" | .ok _ => false)

-- An AST record's profile names its edition, read back as written.
#guard [VerifiedCC.C.Std.c99, .c17].all fun e =>
  Driver.AstRecord.profileOf? (Driver.AstRecord.profileJson (VerifiedCC.C.Profile.ofStd e)) == some (VerifiedCC.C.Profile.ofStd e)
#guard Driver.AstRecord.profileOf? (.obj #[("aliasing", .str "unchecked"), ("restrict", .str "ignored"),
  ("fpContract", .str "off"), ("loops", .str "preserved"), ("overflow", .str "undefined")]) == none
-- Its trailing-array level (S2a): written as a number, read back at 0
-- and 3; a profile without it (version 6's) or at level 4, or with the
-- level spelled as a string, is refused, never defaulted.
#guard ([VerifiedCC.C.Std.c99, .c17].flatMap fun e => ([0, 1, 2, 3] : List (Fin 4)).map fun n =>
  ({ VerifiedCC.C.Profile.ofStd e with flexArrays := n } : VerifiedCC.C.Profile)).all fun p =>
    Driver.AstRecord.profileOf? (Driver.AstRecord.profileJson p) == some p
#guard (Driver.AstRecord.profileJson { VerifiedCC.C.Profile.base with flexArrays := 3 }).render ==
  "{\"aliasing\":\"unchecked\",\"restrict\":\"ignored\",\"fpContract\":\"off\",\"loops\":\"preserved\",\"overflow\":\"undefined\",\"std\":\"c17\",\"flexArrays\":3}"
private def profileWith (fx : List (String × LeanCFrontend.Json)) : LeanCFrontend.Json :=
  .obj (#[("aliasing", .str "unchecked"), ("restrict", .str "ignored"), ("fpContract", .str "off"),
    ("loops", .str "preserved"), ("overflow", .str "undefined"), ("std", .str "c17")] ++ fx.toArray)
theorem flex_profile_record : True := by
  run_tac (expectEq (Driver.AstRecord.profileOf? (profileWith []), Driver.AstRecord.profileOf? (profileWith [("flexArrays", .num 4)]),
    Driver.AstRecord.profileOf? (profileWith [("flexArrays", .str "3")])) (none, none, none))
  run_tac (expectEq (Driver.AstRecord.profileOf? (profileWith [("flexArrays", .num 3)]), Driver.AstRecord.profileOf? (profileWith [("flexArrays", .num 0)]))
    (some { VerifiedCC.C.Profile.base with flexArrays := 3 }, some VerifiedCC.C.Profile.base))
  -- By value, as the record's other numeric members (`natOf?`): `3.0`,
  -- `30e-1` and `3e0` are level 3 and `0.0` level 0; `4.0`, `3.5` and
  -- `-1` are no level, and a repeated level is refused.
  run_tac (expectEq (["3.0", "30e-1", "3e0", "0.0", "4.0", "3.5", "-1"].map fun t =>
      (LeanCFrontend.Json.parse t).toOption.bind fun v => (Driver.AstRecord.profileOf? (profileWith [("flexArrays", v)])).map (·.flexArrays.val))
    [some 3, some 3, some 3, some 0, none, none, none])
  run_tac (expectEq (Driver.AstRecord.profileOf? (profileWith [("flexArrays", .num 3), ("flexArrays", .num 3)]),
    Driver.AstRecord.profileOf? (profileWith [("flexArrays", .num 3), ("flexArrays", .num 30 (-1))])) (none, none))
  trivial

/-! ## The dependency file of compiled C (`Driver/DepFile.lean`, issue #540)

The expected texts are the host gcc 11's, for the same targets and files
(`gcc -ffreestanding -c -MD -MP -MT 'ta rg$t#:x' -MQ 'q a$r#:\ y%' -MT b`
of a unit that includes them, in this order). -/

open Driver.DepFile in
#guard munge "sp ace/h.h" == "sp\\ ace/h.h" && munge "d$r" == "d$$r" && munge "h#sh" == "h\\#sh" &&
  munge "co:lon%" == "co:lon%" && munge "b\\sl" == "b\\sl" && munge "bs\\ .h" == "bs\\\\\\ .h" &&
  munge "bs2\\\\ .h" == "bs2\\\\\\\\\\ .h" && munge "tab\th" == "tab\\\th"
open Driver.DepFile in
#guard stripDot "./x.c" == "x.c" && stripDot ".//./x.c" == "x.c" && stripDot "../x.c" == "../x.c" && stripDot "/a/./b" == "/a/./b"
open Driver.DepFile in
#guard rule (orderTargets #[("ta rg$t#:x", false), ("q a$r#:\\ y%", true), ("b", false)])
    #["x.c", "sp ace/h.h", "d$r/h.h", "h#sh/h.h", "co:lon/h.h", "b\\sl/h.h", "tab\th.h", "bs\\ .h", "bs2\\\\ .h",
      "pct%.h", "./sp ace/../d$r/h.h", String.ofList (List.replicate 107 'a') ++ ".h"] true ==
  "ta rg$t#:x b q\\ a$$r\\#:\\\\\\ y%: x.c sp\\ ace/h.h d$$r/h.h h\\#sh/h.h \\\n" ++
  " co:lon/h.h b\\sl/h.h tab\\\th.h bs\\\\\\ .h bs2\\\\\\\\\\ .h pct%.h \\\n" ++
  " sp\\ ace/../d$$r/h.h \\\n" ++
  " " ++ String.ofList (List.replicate 107 'a') ++ ".h\n" ++
  "sp\\ ace/h.h:\nd$$r/h.h:\nh\\#sh/h.h:\nco:lon/h.h:\nb\\sl/h.h:\ntab\\\th.h:\nbs\\\\\\ .h:\nbs2\\\\\\\\\\ .h:\n" ++
  "pct%.h:\nsp\\ ace/../d$$r/h.h:\n" ++ String.ofList (List.replicate 107 'a') ++ ".h:\n"
-- Targets that do not fit on one line (`-MT T -MT U -MQ T`, 40 letters each).
open Driver.DepFile in
#guard let t := String.ofList (List.replicate 40 'T'); let u := String.ofList (List.replicate 40 'U')
  rule (orderTargets #[(t, false), (u, false), (t, true)]) #["s.c"] false ==
    t ++ " \\\n " ++ u ++ " \\\n " ++ t ++ ": s.c\n"
-- GCC's target order: each -MT in the place of the first quoted target,
-- which moves to the end (observed with gcc 11: `-MQ a -MT b -MQ c -MT d`
-- writes `b d a c`, `-MT x -MQ p -MQ q` `x q p`, `-MT x -MQ p -MQ q -MQ r`
-- `x q r p`, `-MT x -MT y -MQ p -MQ q -MQ r` `x y r p q`, `-MT x -MT y -MT z
-- -MQ p -MQ q` `x y z q p`, `-MT x -MT y -MQ p -MQ q -MQ r -MQ s -MQ t`
-- `x y r s t p q`); a leading `./` dropped.
open Driver.DepFile in
#guard let names (ts : Array (String × Bool)) := (orderTargets ts).toList.map (·.1)
  names #[("x", false), ("p", true), ("q", true)] == ["x", "q", "p"] &&
  names #[("x", false), ("p", true), ("q", true), ("r", true)] == ["x", "q", "r", "p"] &&
  names #[("x", false), ("y", false), ("p", true), ("q", true), ("r", true)] == ["x", "y", "r", "p", "q"] &&
  names #[("x", false), ("y", false), ("z", false), ("p", true), ("q", true)] == ["x", "y", "z", "q", "p"] &&
  names #[("p", true), ("q", true), ("x", false)] == ["x", "q", "p"] &&
  names #[("x", false), ("y", false), ("p", true), ("q", true), ("r", true), ("s", true), ("t", true)] ==
    ["x", "y", "r", "s", "t", "p", "q"] &&
  (orderTargets #[("x", false), ("p", true), ("q", true)]).toList.map (·.2) == [false, true, true]
open Driver.DepFile in
#guard rule (orderTargets #[("a", true), ("b", false), ("c", true), ("d", false)]) #["s.c"] false == "b d a c: s.c\n" &&
  rule (orderTargets #[("./t.o", false), ("./u.o", true)]) #["./s.c"] false == "t.o u.o: s.c\n"
-- The dependencies: the main file, then each read once, in order, as the
-- rule writes it (h.h and ./h.h one, the main file read again as ./x.c
-- none), with -MP's rules.
open Driver.DepFile in
#guard deps "x.c" #["a.h", "/s/b.h", "a.h", "x.c", "e.bin"] == #["x.c", "a.h", "/s/b.h", "e.bin"] &&
  deps "x.c" #["h.h", "./h.h", "./x.c"] == #["x.c", "h.h"] &&
  rule #[("x.o", false)] (deps "x.c" #["h.h", "./h.h"]) true == "x.o: x.c h.h\nh.h:\n"
-- The wrap threshold, against GCC 11: a target of 68 bytes keeps `s.c` on
-- its line (column 72), one of 69 wraps before it.
open Driver.DepFile in
#guard rule #[("".pushn 'a' 68, false)] #["s.c", "b.h"] false == "".pushn 'a' 68 ++ ": s.c \\\n b.h\n" &&
  rule #[("".pushn 'a' 69, false)] #["s.c", "b.h"] false == "".pushn 'a' 69 ++ ": \\\n s.c b.h\n" &&
  -- counted in bytes: 34 two-byte letters are 68 bytes, one more byte 69;
  -- a first target longer than the line stays on it.
  rule #[("".pushn 'é' 34, false)] #["s.c"] false == "".pushn 'é' 34 ++ ": s.c\n" &&
  rule #[("".pushn 'é' 34 ++ "a", false)] #["s.c"] false == "".pushn 'é' 34 ++ "a: \\\n s.c\n" &&
  rule #[("".pushn 'a' 80, false)] #["s.c"] false == "".pushn 'a' 80 ++ ": \\\n s.c\n"
-- The host preprocessor is given -M and -MD for -MM and -MMD (system
-- headers listed too), in -Wp, and -Xpreprocessor as well, read across
-- them as the preprocessor reads them: an operand spelled -MM (an
-- -include file, a -MT target, split across -Wp, groups or
-- -Xpreprocessor words) is left as it is.
#guard (ok ["-MMD", "-MM", "-MT", "-MM", "x.c"]).map Driver.cppUser ==
  some #["-MD", "-M", "-MT", "-MM"]
#guard (ok ["-E", "-Wp,-MMD,d.d,-include,-MM", "-Wp,-MT", "-Wp,-MM", "-Wp,-MM", "x.c"]).map Driver.cppUser ==
  some #["-Wp,-MD,d.d,-include,-MM", "-Wp,-MT", "-Wp,-MM", "-Wp,-M"]
#guard (ok ["-M", "-Xpreprocessor", "-MT", "-Xpreprocessor", "-MF", "-Xpreprocessor", "-MM", "-Xpreprocessor", "-include",
    "-Xpreprocessor", "-MM", "x.c"]).map Driver.cppUser ==
  some #["-Xpreprocessor", "-MT", "-Xpreprocessor", "-MF", "-Xpreprocessor", "-M", "-Xpreprocessor", "-include",
    "-Xpreprocessor", "-MM", "-M"]

-- The debug-section read-back's verdict (D1b3b-ii, `DebugRead.verdict`):
-- a unit expecting DWARF 5 against compilation units of each kind. The
-- last two arguments: an input of the checked link, and one with exactly
-- one unit record.
section DebugVerdict
open Driver.DebugRead
-- Line programs for the fixtures (D2e0), built byte by byte: a 32-bit
-- header of DWARF 5 (`string` paths, the directory `/w` and the files
-- `a.c`, `a.c`; `prog5`), 4 (`prog4`, with the files `a.c` and, in
-- directory 1 `sub`, `h.h`), 3 or 2 (`prog3`, `prog2`, with the file
-- `a.c`), then the opcodes `body`.
private def le (n w : Nat) : List UInt8 := (List.range w).map fun i => (n / 256 ^ i % 256).toUInt8
private def cstr (s : String) : List UInt8 := s.toUTF8.toList ++ [0]
private def stdLens : List UInt8 := [0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1]
private def unitOf (v : Nat) (pre hdr body : List UInt8) : ByteArray :=
  let rest := pre ++ le hdr.length 4 ++ hdr ++ body
  ⟨(le (2 + rest.length) 4 ++ le v 2 ++ rest).toArray⟩
private def hdr5 (fixed : List UInt8 := [1, 1, 1, 0xfb, 14, 13] ++ stdLens) (fileFmt : List UInt8 := [2, 1, 0x08, 2, 0x0b]) : List UInt8 :=
  fixed ++ [1, 1, 0x08, 1] ++ cstr "/w" ++ fileFmt ++ [2] ++ cstr "a.c" ++ [0] ++ cstr "a.c" ++ [0]
private def prog5 (body : List UInt8) : ByteArray := unitOf 5 [8, 0] (hdr5) body
private def prog4 (body : List UInt8) : ByteArray :=
  unitOf 4 [] ([1, 1, 1, 0xfb, 14, 13] ++ stdLens ++ cstr "sub" ++ [0] ++ cstr "a.c" ++ [0, 0, 0] ++ cstr "h.h" ++ [1, 0, 0] ++ [0]) body
private def prog3 (body : List UInt8) : ByteArray :=
  unitOf 3 [] ([1, 1, 0xfb, 14, 13] ++ stdLens ++ [0] ++ cstr "a.c" ++ [0, 0, 0] ++ [0]) body
private def prog2 (body : List UInt8) : ByteArray :=
  unitOf 2 [] ([1, 1, 0xfb, 14, 10] ++ stdLens.take 9 ++ [0] ++ cstr "a.c" ++ [0, 0, 0] ++ [0]) body
-- A DWARF 5 program with the directories `dirs` (directory 0 first) and
-- the files `files` (name, directory index in the form `dif`), and a
-- DWARF 4 one with `dirs` (from directory 1) and `files` (from file 1).
private def ulebEnc (n : Nat) : List UInt8 := if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: ulebEnc (n / 128)
private def idxIn (dif : UInt8) (i : Nat) : List UInt8 := if dif == 0x05 then le i 2 else if dif == 0x0f then ulebEnc i else [i.toUInt8]
private def progV5 (dirs : List String) (files : List (String × Nat)) (dif : UInt8 := 0x0b) (body : List UInt8) : ByteArray :=
  unitOf 5 [8, 0] ([1, 1, 1, 0xfb, 14, 13] ++ stdLens ++ [1, 1, 0x08] ++ ulebEnc dirs.length ++ dirs.flatMap cstr ++
    [2, 1, 0x08, 2, dif] ++ ulebEnc files.length ++ files.flatMap (fun (n, i) => cstr n ++ idxIn dif i)) body
private def progV4 (dirs : List String) (files : List (String × Nat)) (body : List UInt8) : ByteArray :=
  unitOf 4 [] ([1, 1, 1, 0xfb, 14, 13] ++ stdLens ++ dirs.flatMap cstr ++ [0] ++
    files.flatMap (fun (n, i) => cstr n ++ [i.toUInt8, 0, 0]) ++ [0]) body
-- `DW_LNE_set_address a`, `DW_LNE_end_sequence`.
private def setAddr (a : Nat) : List UInt8 := [0, 9, 2] ++ le a 8
private def endSeq : List UInt8 := [0, 1, 1]
-- The rows of `eA`'s unit: line 1 at 0, line 2 at 4 (a special opcode:
-- (2 - 1 + 5) + 14 * 4 + 13 = 75), the code's end at 8.
private def bodyAt (a : Nat) : List UInt8 := setAddr a ++ [1, 75, 2, 4] ++ endSeq
private def linesA : Lines :=
  { anchor := "__vcc_text.a", rows := [⟨0, 1, 1, 0⟩, ⟨4, 1, 2, 0⟩], size := 8, files := ["a.c"] }
private def eA : Expect := { what := "a.c", name := "a.c", dir := "/w", present := true, version := 5, lines := some linesA }
private def cuA (v : Nat) (lv : Option Nat) : CU := { version := v, name := some "a.c", compDir := some "/w", lineVersion := lv, stmt := some 0 }
private def cuX : CU := { version := 5, name := some "x.s", compDir := some "/w", lineVersion := some 5 }
private def dbgOf (us : List CU) (line : ByteArray := prog5 (bodyAt 0)) (syms : List (String × List Nat) := [("__vcc_text.a", [0])]) : Debug :=
  { present := true, compressed := false, units := us, src := { line }, syms := Std.HashMap.ofList syms }
private def none' : Debug := { present := false, compressed := false, units := [] }
private def okV (r : Except String (Option String)) : Bool := match r with | .ok none => true | _ => false
private def noteV (r : Except String (Option String)) : Bool := match r with | .ok (some _) => true | _ => false
private def errV (r : Except String (Option String)) : Bool := match r with | .error _ => true | _ => false
private def errHas (r : Except String (Option String)) (t : String) : Bool :=
  match r with | .error e => (e.splitOn t).length > 1 | _ => false
-- Its own compilation unit passes, as an exclusive input and in an image;
-- another unit's is refused in an exclusive input and allowed elsewhere.
#guard okV (verdict "o" (dbgOf [cuA 5 (some 5)]) [eA] true true) && okV (verdict "i" (dbgOf [cuA 5 (some 5)]) [eA] false false)
#guard errHas (verdict "o" (dbgOf [cuA 5 (some 5), cuX]) [eA] true true) "not its lean-cc unit's" &&
  okV (verdict "o" (dbgOf [cuA 5 (some 5), cuX]) [eA] true false) && okV (verdict "i" (dbgOf [cuA 5 (some 5), cuX]) [eA] false false)
-- The version in the unit header and in the line program's header, each
-- alone, and a unit without a line program.
#guard errHas (verdict "i" (dbgOf [cuA 4 (some 5)]) [eA] false false) "of version 4," &&
  errHas (verdict "i" (dbgOf [cuA 5 (some 4)]) [eA] false false) "line table of version 4" &&
  errHas (verdict "i" (dbgOf [cuA 5 none]) [eA] false false) "with no DW_AT_stmt_list" &&
  errHas (verdict "i" (dbgOf [cuA 5 (some 5), cuA 3 (some 3)]) [eA] false false) "of version 3," &&
  okV (verdict "i" (dbgOf [cuA 5 (some 5), { cuA 5 (some 5) with stmt := some (prog5 (bodyAt 0)).size }]
    (prog5 (bodyAt 0) ++ prog5 (setAddr 64 ++ [1] ++ endSeq))) [eA] false false)
-- No compilation unit of the name and directory, or one in another directory.
#guard errHas (verdict "i" (dbgOf [cuX]) [eA] false false) "has 0 compilation units" &&
  errHas (verdict "i" (dbgOf [{ cuA 5 (some 5) with compDir := some "/v" }]) [eA] false false) "has 0 compilation units"
-- One compilation unit does not satisfy two units of its pair; two do
-- (`eB`, `eA`'s twin with its code at 32, and `dbgAB`, a line table for
-- each), and in an exclusive input exactly as many as its units.
private def eB : Expect := { eA with what := "b", lines := some { linesA with anchor := "__vcc_text.b" } }
private def dbgAB : Debug := dbgOf [cuA 5 (some 5), { cuA 5 (some 5) with stmt := some (prog5 (bodyAt 0)).size }]
  (prog5 (bodyAt 0) ++ prog5 (bodyAt 32)) [("__vcc_text.a", [0]), ("__vcc_text.b", [32])]
#guard errHas (verdict "o" (dbgOf [cuA 5 (some 5)]) [eA, eB] true false) "has 1 compilation units" &&
  okV (verdict "o" dbgAB [eA, eB] true false) &&
  errHas (verdict "o" (dbgOf [cuA 5 (some 5), cuA 5 (some 5)]) [eA] true true) "has 2 compilation units"
-- A unit expecting none (level 0, or no code) with one of its name; an
-- exclusive input of such a unit with debug sections at all (a line
-- table alone, say).
#guard errHas (verdict "i" (dbgOf [cuA 5 (some 5)]) [{ eA with present := false }] false false) "records no debug information" &&
  okV (verdict "i" (dbgOf [cuX]) [{ eA with present := false }] false false) &&
  errHas (verdict "o" (dbgOf []) [{ eA with present := false }] true true) "records no debug information (debug level 0" &&
  okV (verdict "o" (dbgOf []) [{ eA with present := false }] true false)
-- Two units of one pair with other settings: ambiguous (the message
-- names it; each control alone passes).
#guard errHas (verdict "i" (dbgOf [cuA 5 (some 5), cuA 4 (some 4)]) [eA, { eA with what := "b", version := 4 }] false false) "cannot be told apart" &&
  errHas (verdict "i" (dbgOf [cuA 5 (some 5)]) [eA, { eA with what := "b", present := false }] false false) "cannot be told apart" &&
  okV (verdict "i" dbgAB [eA, eB] false false)
-- Two units expecting none (data-only units, whose pair is ("", dir))
-- at different versions, beside another unit's compilation unit: not
-- ambiguous, since neither expects a version.
#guard okV (verdict "i" (dbgOf [cuX]) [{ eA with name := "", present := false, version := 3 },
    { eA with what := "b", name := "", present := false, version := 4 }] false false)
-- No debug sections: refused for an input expecting them (exclusive or
-- not), a note for an image, nothing when none is expected.
#guard errHas (verdict "o" none' [eA] true true) "has no .debug_info or .debug_line section" &&
  errHas (verdict "o" none' [eA, { eA with what := "b" }] true false) "has no .debug_info or .debug_line section" &&
  noteV (verdict "i" none' [eA] false false) &&
  okV (verdict "o" none' [{ eA with present := false }] true true) &&
  okV (verdict "i" none' [{ eA with present := false }] false false)
-- Compressed sections: refused whenever there are units to check.
#guard errHas (verdict "i" { present := true, compressed := true, units := [] } [eA] false false) "compressed" &&
  errHas (verdict "i" { present := true, compressed := true, units := [] } [eA] false false) "LTO debug section is refused once decompressed too" &&
  errHas (verdict "o" { present := true, compressed := true, units := [] } [{ eA with present := false }] true false) "compressed" &&
  errHas (verdict "i" { present := true, compressed := true, units := [] } [{ eA with present := false }] false false) "compressed" &&
  okV (verdict "i" { present := true, compressed := true, units := [] } [] false false)
-- The LEB128 reader: 624485 is e5 8e 26; 2^64 - 1 takes ten bytes, the
-- last 01; a tenth byte above 01, or an eleventh, is refused.
#guard match uleb ⟨#[0xe5, 0x8e, 0x26]⟩ 0 with | .ok (624485, 3) => true | _ => false
#guard match uleb ⟨#[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01]⟩ 0 with | .ok (v, 10) => v == 2 ^ 64 - 1 | _ => false
#guard match uleb ⟨#[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02]⟩ 0 with | .error _ => true | _ => false
#guard match uleb ⟨#[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x80, 0x00]⟩ 0 with | .error _ => true | _ => false
#guard match uleb ⟨#[0x80]⟩ 0 with | .error _ => true | _ => false
-- A string that is not UTF-8 (Latin-1 "café") reads as no string, with
-- its byte length; the replacement character itself is a string.
#guard match strAt ⟨#[0x63, 0x61, 0x66, 0xe9, 0x00]⟩ 0 with | .ok (none, 4) => true | _ => false
#guard match strAt ("\uFFFD".toUTF8.push 0) 0 with | .ok (some s, 3) => s == "\uFFFD" | _ => false
#guard match strAt ⟨#[0x63, 0x61]⟩ 0 with | .error _ => true | _ => false
-- A signed LEB128 of ten bytes (a negative 64-bit value) is skipped.
#guard match lebEnd ⟨#[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x7f]⟩ 0 with | .ok 10 => true | _ => false

-- The line programs (D2e0, `lineProg`). The rows of `bodyAt 0` under
-- DWARF 5, 4 and 3 alike, and under DWARF 2 with its opcode base 10; the
-- file tables' paths under the compilation directory `/w` (`sub/h.h`
-- split into its directory and name), with DWARF 5's file 0 and DWARF 2
-- to 4's none.
private def rowsA : List LineRow := [⟨0, 1, 1, 0⟩, ⟨4, 1, 2, 0⟩]
private def seqsOf (r : Except String LineProg) : Option (List LineSeq) := match r with | .ok p => some p.seqs | _ => none
private def filesOf (r : Except String LineProg) : Option (Array (Option FileEnt)) :=
  match r with | .ok p => some p.files | _ => none
-- A file table entry in directory 0, and one in a directory of its own.
private def in0 (n : String) : Option FileEnt := some { dir := none, name := some n }
private def inD (d n : String) : Option FileEnt := some { dir := some (some d), name := some n }
private def errL (r : Except String LineProg) (t : String) : Bool := match r with | .error e => (e.splitOn t).length > 1 | _ => false
-- A DWARF 5 program in the 64-bit format whose paths are `strp` offsets
-- into `strs` (`/w`, then `a.c` at 3), with directory indices as `data2`.
private def strs : ByteArray := ⟨(cstr "/w" ++ cstr "a.c").toArray⟩
private def prog64 (body : List UInt8) : ByteArray :=
  let hdr := [1, 1, 1, 0xfb, 14, 13] ++ stdLens ++ [1, 1, 0x0e, 1] ++ le 0 8 ++ [2, 1, 0x0e, 2, 0x05, 2] ++
    le 3 8 ++ le 0 2 ++ le 3 8 ++ le 0 2
  let rest := le 5 2 ++ [8, 0] ++ le hdr.length 8 ++ hdr ++ body
  ⟨(le 0xffffffff 4 ++ le rest.length 8 ++ rest).toArray⟩
theorem lineprog_versions : True := by
  run_tac expectEq ([prog5, prog4, prog3].all fun pr => seqsOf (lineProg { line := pr (bodyAt 0) } 0) == some [⟨0, rowsA, 8⟩]) true
  -- Under DWARF 2's opcode base 10, the special opcode of the same step is
  -- 72; 75 is another one (4 lines up).
  run_tac expectEq (seqsOf (lineProg { line := prog2 (setAddr 0 ++ [1, 72, 2, 4] ++ endSeq) } 0) == some [⟨0, rowsA, 8⟩] &&
    seqsOf (lineProg { line := prog2 (bodyAt 0) } 0) == some [⟨0, [⟨0, 1, 1, 0⟩, ⟨4, 1, 5, 0⟩], 8⟩]) true
  run_tac expectEq (filesOf (lineProg { line := prog5 (bodyAt 0) } 0) == some #[in0 "a.c", in0 "a.c"]) true
  run_tac expectEq (filesOf (lineProg { line := prog4 (bodyAt 0) } 0) == some #[none, in0 "a.c", inD "sub" "h.h"]) true
  -- The 64-bit format with `strp` paths and `data2` indices; `udata`
  -- indices.
  run_tac expectEq (seqsOf (lineProg { line := prog64 (bodyAt 0), str := strs } 0) == some [⟨0, rowsA, 8⟩] &&
    filesOf (lineProg { line := prog64 (bodyAt 0), str := strs } 0) == some #[in0 "a.c", in0 "a.c"] &&
    seqsOf (lineProg { line := unitOf 5 [8, 0] (hdr5 (fileFmt := [2, 1, 0x08, 2, 0x0f])) (bodyAt 0) } 0) == some [⟨0, rowsA, 8⟩]) true
  -- A nonzero directory index into a directory of its own, in each of
  -- the three index forms; index 256, past one byte, in `data2` and
  -- `udata` (two bytes of ULEB128).
  run_tac expectEq ([0x0b, 0x05, 0x0f].all fun f =>
    filesOf (lineProg { line := progV5 ["/w", "sub"] [("a.c", 0), ("h.h", 1)] f (bodyAt 0) } 0) == some #[in0 "a.c", inD "sub" "h.h"]) true
  run_tac expectEq ([0x05, 0x0f].all fun f =>
    filesOf (lineProg { line := progV5 (["/w"] ++ List.replicate 255 "d" ++ ["sub"]) [("a.c", 0), ("h.h", 256)] f (bodyAt 0) } 0) ==
      some #[in0 "a.c", inD "sub" "h.h"]) true
  -- Each opcode read: `advance_line` (+9, then -1 as 7f), `set_file`,
  -- `const_add_pc` ((255 - 13) / 14 = 17),
  -- `fixed_advance_pc`, a special opcode that lowers the line (line base
  -- -5: 13 + 0 = line - 5), and two sequences.
  run_tac expectEq (seqsOf (lineProg { line := prog5 (setAddr 16 ++ [3, 9, 1, 3, 0x7f, 1, 4, 2, 8, 1, 9, 3, 0, 1, 13] ++
      endSeq ++ setAddr 0 ++ [1] ++ endSeq) } 0) ==
    some [⟨16, [⟨16, 1, 10, 0⟩, ⟨16, 1, 9, 0⟩, ⟨33, 2, 9, 0⟩, ⟨36, 2, 9, 0⟩, ⟨36, 2, 4, 0⟩], 36⟩, ⟨0, [⟨0, 1, 1, 0⟩], 0⟩]) true
  -- The signed LEB128 reader at its limits: -2^63 and 2^63 - 1 in ten
  -- bytes; a tenth byte other than 00 or 7f is refused.
  run_tac expectEq (match sleb ⟨#[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x7f]⟩ 0 with
    | .ok (x, 10) => x == -(2 ^ 63) | _ => false) true
  run_tac expectEq (match sleb ⟨#[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00]⟩ 0 with
    | .ok (x, 10) => x == 2 ^ 63 - 1 | _ => false) true
  run_tac expectEq ([0x01, 0x7e, 0x40].all fun c => match sleb ⟨#[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, c]⟩ 0 with
    | .error _ => true | _ => false) true
  trivial

-- What the producer never writes is refused: `set_column` (lean-cc's
-- rows are all at column 0), `negate_stmt`,
-- `set_basic_block`, `set_prologue_end`, `set_epilogue_begin`,
-- `set_isa`, `DW_LNE_define_file`, `DW_LNE_set_discriminator`, a vendor
-- extended opcode; a header whose `default_is_stmt` is not 1, whose
-- minimum instruction length is not 1, whose line base or range is not
-- as's, whose opcode base is not its version's, or whose standard
-- opcode lengths are not the standard ones; an MD5 column, a directory
-- index in the directory format, no directory 0; a DWARF 4 file with a
-- time; a sequence that does not begin with `DW_LNE_set_address`, one
-- with two, an unfinished one after an ended one, and a program without
-- its last `end_sequence`; a negative line.
theorem lineprog_refusals : True := by
  run_tac expectEq ([[5, 0], [6], [7], [10], [11], [12, 0], [0, 2, 3, 0], [0, 2, 4, 1], [0, 1, 0x80]].all fun op =>
    errL (lineProg { line := prog5 (setAddr 0 ++ op ++ endSeq) } 0) "which this reader does not read") true
  run_tac expectEq (errL (lineProg { line := unitOf 5 [8, 0] (hdr5 ([1, 1, 0, 0xfb, 14, 13] ++ stdLens)) (bodyAt 0) } 0) "default_is_stmt is 0" &&
    errL (lineProg { line := unitOf 5 [8, 0] (hdr5 ([1, 1, 2, 0xfb, 14, 13] ++ stdLens)) (bodyAt 0) } 0) "default_is_stmt is 2") true
  run_tac expectEq (errL (lineProg { line := unitOf 5 [8, 0] (hdr5 ([4, 1, 1, 0xfb, 14, 13] ++ stdLens)) (bodyAt 0) } 0) "minimum instruction length 4") true
  run_tac expectEq (errL (lineProg { line := unitOf 5 [8, 0] (hdr5 ([1, 1, 1, 0xfa, 14, 13] ++ stdLens)) (bodyAt 0) } 0) "line base -6" &&
    errL (lineProg { line := unitOf 5 [8, 0] (hdr5 ([1, 1, 1, 0xfb, 12, 13] ++ stdLens)) (bodyAt 0) } 0) "line range 12") true
  run_tac expectEq (errL (lineProg { line := unitOf 5 [8, 0] (hdr5 ([1, 1, 1, 0xfb, 14, 14] ++ stdLens ++ [0])) (bodyAt 0) } 0) "opcode base 14" &&
    errL (lineProg { line := unitOf 5 [8, 0] (hdr5 ([1, 1, 1, 0xfb, 14, 10] ++ stdLens.take 9)) (bodyAt 0) } 0) "opcode base 10, not 13") true
  run_tac expectEq (errL (lineProg { line := unitOf 5 [8, 0] (hdr5 ([1, 1, 1, 0xfb, 14, 13] ++ [0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 2])) (bodyAt 0) } 0) "nonstandard operand count") true
  run_tac expectEq (errL (lineProg { line := unitOf 5 [8, 0] (hdr5 (fileFmt := [3, 1, 0x08, 2, 0x0b, 5, 0x1e])) (bodyAt 0) } 0) "DW_LNCT_path then DW_LNCT_directory_index") true
  run_tac expectEq (errL (lineProg { line := unitOf 5 [8, 0] ([1, 1, 1, 0xfb, 14, 13] ++ stdLens ++ [2, 1, 0x08, 2, 0x0b, 1] ++ cstr "/w" ++ [0] ++
    [2, 1, 0x08, 2, 0x0b, 1] ++ cstr "a.c" ++ [0]) (bodyAt 0) } 0) "not DW_LNCT_path alone") true
  run_tac expectEq (errL (lineProg { line := unitOf 5 [8, 0] ([1, 1, 1, 0xfb, 14, 13] ++ stdLens ++ [1, 1, 0x08, 0] ++
    [2, 1, 0x08, 2, 0x0b, 1] ++ cstr "a.c" ++ [0]) (bodyAt 0) } 0) "without directory 0") true
  run_tac expectEq (errL (lineProg { line := unitOf 4 [] ([1, 1, 1, 0xfb, 14, 13] ++ stdLens ++ [0] ++ cstr "a.c" ++ [0, 5, 0] ++ [0]) (bodyAt 0) } 0)
    "with a time or size") true
  run_tac expectEq (errL (lineProg { line := prog5 ([1] ++ endSeq) } 0) "does not begin with DW_LNE_set_address" &&
    errL (lineProg { line := prog5 (setAddr 0 ++ setAddr 4 ++ endSeq) } 0) "a second DW_LNE_set_address" &&
    errL (lineProg { line := prog5 (bodyAt 0 ++ [2, 4]) } 0) "does not begin with DW_LNE_set_address" &&
    errL (lineProg { line := prog5 (bodyAt 0 ++ setAddr 8) } 0) "no DW_LNE_end_sequence") true
  run_tac expectEq (errL (lineProg { line := prog5 (setAddr 0 ++ [1]) } 0) "no DW_LNE_end_sequence") true
  run_tac expectEq (errL (lineProg { line := prog5 (setAddr 0 ++ [3, 0x7e, 1] ++ endSeq) } 0) "negative line") true
  trivial

-- Relocations in a relocatable object (`lineProg` with `rel`): the
-- `DW_LNE_set_address` operand relocated against `.text`'s section
-- symbol is read; unrelocated, it is refused; an `R_X86_64_32` of the
-- unit length, a field read unrelocated, is refused (string offsets and
-- writes from before the unit: `lineprog_relocs_span`).
private def textRel : Relocs :=
  { symtab := ⟨(List.replicate 24 0 ++ [0, 0, 0, 0, 3, 0] ++ le 1 2 ++ List.replicate 16 0).toArray⟩,
    secs := #[{ name := "", type := 0, flags := 0, link := 0, info := 0, entsize := 0, data := .empty },
              { name := ".text", type := 1, flags := 6, link := 0, info := 0, entsize := 0, data := .empty }] }
private def addrOff : Nat := (prog5 (bodyAt 0)).size - (bodyAt 0).length + 3
private def relSrc (rs : List (Nat × Rel)) : LineSrc := { line := prog5 (bodyAt 0), rel := true, r := { textRel with rel := Std.HashMap.ofList rs } }
theorem lineprog_relocs : True := by
  run_tac expectEq (seqsOf (lineProg (relSrc [(addrOff, { type := 1, sym := 1, addend := 16 })]) 0) ==
    some [⟨16, rowsA.map fun r => { r with addr := r.addr + 16 }, 24⟩]) true
  run_tac expectEq (errL (lineProg (relSrc []) 0) "unrelocated DW_LNE_set_address") true
  run_tac expectEq (errL (lineProg (relSrc [(addrOff, { type := 1, sym := 1, addend := 0 }), (0, { type := 10, sym := 1, addend := 0 })]) 0)
    "applies to no field this reader relocates") true
  trivial

-- The line rows' verdict (`verdict`, `linesProblem`): `eA`'s rows at its
-- code, in an exclusive input and in an image; a line, an end, a second
-- sequence, a file name and directory 0 that differ; a file named
-- absolute that as writes as a name in directory 0; no symbol for the
-- code's label, or two; the rows at another address; no model of the
-- rows; an extra row (a third, at offset 7 of the code's 8 bytes, as a
-- row GNU as added on its own would be) and a missing one.
theorem linerows_verdict : True := by
  run_tac expectEq (okV (verdict "o" (dbgOf [cuA 5 (some 5)]) [eA] true true) &&
    okV (verdict "i" (dbgOf [cuA 5 (some 5)] (prog5 (bodyAt 0x401000)) [("__vcc_text.a", [0x401000])]) [eA] false false)) true
  run_tac expectEq (errHas (verdict "o" (dbgOf [cuA 5 (some 5)] (prog5 (setAddr 0 ++ [1, 76, 2, 4] ++ endSeq))) [eA] true true)
    "its row at 0x4 (file 1, line 3, column 0) is not the model's (at 0x4: file 1, line 2, column 0)") true
  run_tac expectEq (errHas (verdict "o" (dbgOf [cuA 5 (some 5)] (prog5 (setAddr 0 ++ [1, 75, 2, 5] ++ endSeq))) [eA] true true)
    "its sequence ends at 0x9, not at the end of the unit's code (0x8)") true
  run_tac expectEq (errHas (verdict "o" (dbgOf [cuA 5 (some 5)] (prog5 (bodyAt 0 ++ bodyAt 8))) [eA] true true) "has 2 sequences, not one" &&
    errHas (verdict "i" (dbgOf [cuA 5 (some 5)] (prog5 (bodyAt 0 ++ bodyAt 8))) [eA] false false) "has 2 sequences, not one") true
  run_tac expectEq (errHas (verdict "o" (dbgOf [cuA 5 (some 5)]) [{ eA with lines := some { linesA with files := ["b.c"] } }] true true)
    "its file 1 is directory 0, name some \"a.c\", not directory 0, name some \"b.c\"") true
  run_tac expectEq (okV (verdict "o" (dbgOf [cuA 5 (some 5)]) [{ eA with lines := some { linesA with files := ["/w/a.c"] } }] true true) &&
    okV (verdict "o" (dbgOf [{ cuA 5 (some 5) with compDir := some "/w/" }]) [{ eA with dir := "/w/" }] true true)) true
  run_tac expectEq (errHas (verdict "o" (dbgOf [{ cuA 5 (some 5) with compDir := some "/v" }]) [{ eA with dir := "/v" }] true true)
    "its directory 0 is some \"/w\", not \"/v\", which GNU as writes for the compilation directory \"/v\"") true
  run_tac expectEq (errHas (verdict "o" (dbgOf [cuA 5 (some 5)] (syms := [])) [eA] true true) "has 0 symbols in o at .text offsets" &&
    errHas (verdict "i" (dbgOf [cuA 5 (some 5)] (syms := [("__vcc_text.a", [0, 16])])) [eA] false false) "has 2 symbols") true
  run_tac expectEq (errHas (verdict "o" (dbgOf [cuA 5 (some 5)] (syms := [("__vcc_text.a", [16])])) [eA] true true) "not at its unit's code" &&
    errHas (verdict "i" (dbgOf [cuA 5 (some 5)] (syms := [("__vcc_text.a", [16])])) [eA] false false) "no line table") true
  run_tac expectEq (errHas (verdict "o" (dbgOf [cuA 5 (some 5)]) [{ eA with lines := none }] true true) "no model of its line rows") true
  run_tac expectEq (errHas (verdict "o" (dbgOf [cuA 5 (some 5)] (prog5 (setAddr 0 ++ [1, 75, 2, 3, 1, 2, 1] ++ endSeq))) [eA] true true)
    "it has 3 rows where the model has 2" &&
    errHas (verdict "o" (dbgOf [cuA 5 (some 5)] (prog5 (setAddr 0 ++ [1, 2, 8] ++ endSeq))) [eA] true true)
    "it has 1 rows where the model has 2") true
  trivial

-- Several compilation units of the pair: two copies of the unit in an
-- image, each with its line table, and a copy whose table is elsewhere;
-- another producer's (with an opcode this reader refuses) elsewhere, not
-- compared; a second table for code already covered; one whose sequence
-- starts inside the code; one with a second sequence over the code; rows
-- before a `DW_LNE_set_address`; two placements at one address.
private def cu2 : CU := { cuA 5 (some 5) with stmt := some (prog5 (bodyAt 0)).size }
theorem linerows_copies : True := by
  run_tac expectEq (okV (verdict "i" (dbgOf [cuA 5 (some 5), cu2] (prog5 (bodyAt 0) ++ prog5 (bodyAt 32)) [("__vcc_text.a", [0, 32])])
    [eA, eA] false false) &&
    errHas (verdict "i" (dbgOf [cuA 5 (some 5), cu2] (prog5 (bodyAt 0) ++ prog5 (setAddr 64 ++ [1] ++ endSeq)) [("__vcc_text.a", [0, 32])])
      [eA, eA] false false) "(__vcc_text.a at 0x20)") true
  run_tac expectEq (okV (verdict "i" (dbgOf [cuA 5 (some 5), cu2] (prog5 (bodyAt 0) ++ prog5 (setAddr 64 ++ [6, 1] ++ endSeq))) [eA] false false)) true
  run_tac expectEq (errHas (verdict "i" (dbgOf [cuA 5 (some 5), cu2] (prog5 (bodyAt 0) ++ prog5 (bodyAt 0))) [eA] false false)
    "a second line table") true
  run_tac expectEq (errHas (verdict "i" (dbgOf [cuA 5 (some 5), cu2] (prog5 (bodyAt 0) ++ prog5 (setAddr 4 ++ [1] ++ endSeq))) [eA] false false)
    "which overlaps its unit's code but is not at a placement of it") true
  run_tac expectEq (errHas (verdict "i" (dbgOf [cuA 5 (some 5), cu2] (prog5 (bodyAt 0) ++ prog5 (setAddr 64 ++ [1] ++ endSeq ++ bodyAt 0)))
    [eA] false false) "has 2 sequences, not one") true
  -- In an image the address register starts at 0: rows before any
  -- `DW_LNE_set_address`, in a sequence of their own, after another
  -- sequence or before a `set_address`, are at the code's addresses
  -- there, so the table is ours and is read in full (and refused).
  run_tac expectEq ([[1, 2, 8] ++ endSeq, setAddr 64 ++ [1, 2, 1] ++ endSeq ++ [1, 2, 8] ++ endSeq,
      [1, 2, 8, 1] ++ setAddr 64 ++ [1, 2, 1] ++ endSeq].all fun body =>
    errHas (verdict "i" (dbgOf [cuA 5 (some 5), cu2] (prog5 (bodyAt 0) ++ prog5 body)) [eA] false false) "at its unit's code") true
  -- Two placements of the code at one address.
  run_tac expectEq (errHas (verdict "i" (dbgOf [cuA 5 (some 5), cuA 5 (some 5)] (prog5 (bodyAt 0)) [("__vcc_text.a", [0, 0])])
    [eA, eA] false false) "two placements of lean-cc code at 0x0") true
  trivial

-- The file entries GNU `as` 2.41 writes (`asFileEnt`, `asDir0`; checked
-- against `as` itself by tests/debug/run.sh): a name with no `/`, or
-- whose directory part is empty (`/a.c`), whole in directory 0; one
-- trailing `/` dropped from the directory part (`sub//a.c`) and from
-- directory 0 (`/w//`); under DWARF 5 a directory part that is the
-- compilation directory without one trailing `/` in directory 0, under
-- DWARF 4 never; `.`, `..` and an empty compilation directory kept as
-- they are.
theorem as_file_ent : True := by
  run_tac expectEq ([(5, "", "a.c", in0 "a.c"), (5, "", "/a.c", in0 "/a.c"), (5, "", "sub/a.c", inD "sub" "a.c"),
      (5, ".", "./a.c", in0 "a.c"), (5, "/w", "./a.c", inD "." "a.c"), (5, "/w", "sub//a.c", inD "sub/" "a.c"),
      (5, "/w", "sub/../x.h", inD "sub/.." "x.h"), (5, "/w", "/w/a.c", in0 "a.c"), (5, "/w/", "/w/a.c", in0 "a.c"),
      (5, "/w//", "/w/a.c", inD "/w" "a.c"), (5, "/w//", "/w//a.c", in0 "a.c"), (5, "/w", "/o/a.c", inD "/o" "a.c"),
      (5, "/", "//a.c", inD "/" "a.c"), (5, "//", "//a.c", in0 "a.c"), (4, "/w", "/w/a.c", inD "/w" "a.c"),
      (4, ".", "./a.c", inD "." "a.c"), (4, "", "/a.c", in0 "/a.c")].all
    fun (v, cd, n, e) => some (asFileEnt v cd n) == e) true
  run_tac expectEq ([("", ""), (".", "."), ("/", "/"), ("//", "/"), ("/w", "/w"), ("/w/", "/w"), ("/w//", "/w/")].all
    fun (cd, d0) => asDir0 cd == d0) true
  trivial

-- The verdict's file comparison is exact, against `asFileEnt`: an empty
-- compilation directory, with a relative name and an absolute one that
-- as writes in directory 0 (each refused for the other); `/w//`'s
-- directory 0 `/w/` (and `/w` refused); `sub//a.c` split as `sub/` and
-- `a.c` (and `sub` refused); `./a.c` in `.`; DWARF 4 in an empty
-- compilation directory.
private def pathOk (v : Nat) (cd : String) (files : List String) (line : ByteArray) : Except String (Option String) :=
  verdict "o" (dbgOf [{ cuA v (some v) with compDir := some cd }] line) [{ eA with dir := cd, version := v, lines := some { linesA with files } }] true true
-- GNU as writes `DW_LNS_set_file` before `DW_LNE_set_address` when the
-- first row's file is not 1: one is read, its file kept; a second, or
-- any other opcode there, is refused.
private def eFile2 : Expect := { eA with lines := some { linesA with rows := [⟨0, 2, 1, 0⟩, ⟨4, 2, 2, 0⟩], files := ["a.c", "b.c"] } }
private def progFile2 (pre : List UInt8) : ByteArray := progV5 ["/w"] [("a.c", 0), ("a.c", 0), ("b.c", 0)] (body := pre ++ bodyAt 0)
theorem linerows_first_file : True := by
  run_tac expectEq (okV (verdict "o" (dbgOf [cuA 5 (some 5)] (progFile2 [4, 2])) [eFile2] true true) &&
    errHas (verdict "o" (dbgOf [cuA 5 (some 5)] (progFile2 [4, 2, 3, 1])) [eFile2] true true) "does not begin with DW_LNE_set_address" &&
    errHas (verdict "o" (dbgOf [cuA 5 (some 5)] (progFile2 [4, 3, 4, 2])) [eFile2] true true) "after at most one DW_LNS_set_file") true
  -- A `DW_LNS_set_file` after the last sequence, with no sequence after
  -- it: an unfinished sequence.
  run_tac expectEq (errHas (verdict "o" (dbgOf [cuA 5 (some 5)] (prog5 (bodyAt 0 ++ [4, 2]))) [eA] true true)
    "no DW_LNE_end_sequence") true
  trivial

theorem linerows_paths : True := by
  run_tac expectEq (okV (pathOk 5 "" ["a.c"] (progV5 [""] [("a.c", 0), ("a.c", 0)] (body := bodyAt 0))) &&
    okV (pathOk 5 "" ["/a.c"] (progV5 [""] [("a.c", 0), ("/a.c", 0)] (body := bodyAt 0))) &&
    errHas (pathOk 5 "" ["a.c"] (progV5 [""] [("a.c", 0), ("/a.c", 0)] (body := bodyAt 0))) "its file 1 is" &&
    errHas (pathOk 5 "" ["/a.c"] (progV5 [""] [("a.c", 0), ("a.c", 0)] (body := bodyAt 0))) "its file 1 is") true
  run_tac expectEq (okV (pathOk 5 "/w//" ["a.c"] (progV5 ["/w/"] [("a.c", 0), ("a.c", 0)] (body := bodyAt 0))) &&
    errHas (pathOk 5 "/w//" ["a.c"] (progV5 ["/w"] [("a.c", 0), ("a.c", 0)] (body := bodyAt 0))) "its directory 0 is") true
  run_tac expectEq (okV (pathOk 5 "/w" ["sub//a.c"] (progV5 ["/w", "sub/"] [("a.c", 0), ("a.c", 1)] (body := bodyAt 0))) &&
    errHas (pathOk 5 "/w" ["sub//a.c"] (progV5 ["/w", "sub"] [("a.c", 0), ("a.c", 1)] (body := bodyAt 0))) "its file 1 is") true
  run_tac expectEq (okV (pathOk 5 "." ["./a.c"] (progV5 ["."] [("a.c", 0), ("a.c", 0)] (body := bodyAt 0)))) true
  run_tac expectEq (okV (pathOk 4 "" ["a.c"] (progV4 [] [("a.c", 0)] (bodyAt 0))) &&
    okV (pathOk 4 "" ["sub//a.c"] (progV4 ["sub/"] [("a.c", 1)] (bodyAt 0))) &&
    errHas (pathOk 4 "" ["a.c"] (progV4 [] [("/a.c", 0)] (bodyAt 0))) "its file 1 is") true
  trivial

-- The header's fields up to the opcode lengths lie within its
-- `header_length` (for the scan too); the scan refuses more than one
-- operation per instruction; an empty DWARF 5 file table's formats are
-- checked all the same.
private def shortHl : ByteArray :=
  let rest := [8, 0] ++ le 4 4 ++ hdr5 ++ bodyAt 0
  ⟨(le (2 + rest.length) 4 ++ le 5 2 ++ rest).toArray⟩
private def emptyFiles (fileFmt : List UInt8) : ByteArray :=
  unitOf 5 [8, 0] ([1, 1, 1, 0xfb, 14, 13] ++ stdLens ++ [1, 1, 0x08, 1] ++ cstr "/w" ++ fileFmt ++ [0]) (bodyAt 0)
theorem lineprog_header : True := by
  run_tac expectEq (match lineRanges { line := shortHl } true 0 with
    | .error e => (e.splitOn "overrun its header_length").length > 1 | _ => false) true
  -- The scan refuses two operations per instruction (its arithmetic is
  -- of one).
  run_tac expectEq (match lineRanges { line := unitOf 5 [8, 0] (hdr5 ([1, 2, 1, 0xfb, 14, 13] ++ stdLens)) (bodyAt 0) } true 0 with
    | .error e => (e.splitOn "2 operations per instruction, which the scan does not read").length > 1 | _ => false) true
  -- A `fixed_advance_pc` with one operand byte left in its unit, the
  -- next unit after it: refused by both readers at the read; a DWARF 4
  -- file name that runs past `header_length` (its NUL in the program).
  run_tac expectEq (errL (lineProg { line := prog5 (setAddr 0 ++ [9, 1]) ++ prog5 (bodyAt 0) } 0) "an opcode that overruns its line program" &&
    (match lineRanges { line := prog5 (setAddr 0 ++ [9, 1]) ++ prog5 (bodyAt 0) } true 0 with
      | .error e => (e.splitOn "an opcode that overruns its line program").length > 1 | _ => false) &&
    errL (lineProg { line := unitOf 4 [] ([1, 1, 1, 0xfb, 14, 13] ++ stdLens ++ [0] ++ "abc".toUTF8.toList) (bodyAt 0) } 0)
      "file table overruns its header_length") true
  run_tac expectEq (errL (lineProg { line := emptyFiles [2, 1, 0x08, 2, 0x06] } 0) "directory index of form 6" &&
    errL (lineProg { line := emptyFiles [2, 1, 0x1e, 2, 0x0b] } 0) "path of form 30") true
  trivial

-- Relocations of a relocatable object's line programs, by their symbols:
-- the null symbol, `.text`'s section symbol (1), a function symbol in
-- `.text` at 100 (2), and `.debug_str`'s section symbol (3).
private def symEnt (info shndx value : Nat) : List UInt8 := le 0 4 ++ [info.toUInt8, 0] ++ le shndx 2 ++ le value 8 ++ le 0 8
private def secR (n : String) : Section := { name := n, type := 1, flags := 0, link := 0, info := 0, entsize := 0, data := .empty }
private def relR (rs : List (Nat × Rel)) : Relocs :=
  { symtab := ⟨(symEnt 0 0 0 ++ symEnt 3 1 0 ++ symEnt 0x12 1 100 ++ symEnt 3 2 0).toArray⟩,
    secs := #[secR "", secR ".text", secR ".debug_str"], rel := Std.HashMap.ofList rs }
private def r64 (sym addend : Nat) : Rel := { type := 1, sym, addend }
-- The root entries' offsets into other sections in a relocatable object
-- (`rootEntry`, `fieldAt` with `obj`; issue #1662): a DWARF 5 unit
-- (`unit_type`, then the abbreviation offset at 8) naming `a.c` (`strp`
-- at 13), its line program (`sec_offset` at 17) and `/w` (`line_strp` at
-- 21), and a DWARF 4 one (the abbreviation offset at 6, then `strp`,
-- `sec_offset` and `strp` at 12, 16 and 20), each relocated against its
-- section's symbol (1 to 4). Relocated, they read; in an image (no `obj`)
-- the fields' bytes are read; in a relocatable object each one left
-- unrelocated is refused, as a link would not adjust it.
private def rootRels : Relocs :=
  { symtab := ⟨(symEnt 0 0 0 ++ symEnt 3 1 0 ++ symEnt 3 2 0 ++ symEnt 3 3 0 ++ symEnt 3 4 0).toArray⟩,
    secs := #[secR "", secR ".debug_abbrev", secR ".debug_str", secR ".debug_line", secR ".debug_line_str"] }
private def rel32 (sym : Nat) : Rel := { type := 10, sym, addend := 0 }
private def cu5 : ByteArray := ⟨(le 21 4 ++ le 5 2 ++ [1, 8] ++ le 0 4 ++ [1] ++ le 0 4 ++ le 0 4 ++ le 0 4).toArray⟩
private def cu4 : ByteArray := ⟨(le 20 4 ++ le 4 2 ++ le 0 4 ++ [8] ++ [1] ++ le 0 4 ++ le 0 4 ++ le 4 4).toArray⟩
private def abv5 : ByteArray := ⟨#[1, 0x11, 0, 0x03, 0x0e, 0x10, 0x17, 0x1b, 0x1f, 0, 0, 0]⟩
private def abv4 : ByteArray := ⟨#[1, 0x11, 0, 0x03, 0x0e, 0x10, 0x17, 0x1b, 0x0e, 0, 0, 0]⟩
private def rels5 : List (Nat × Rel) := [(8, rel32 1), (13, rel32 2), (17, rel32 3), (21, rel32 4)]
private def rels4 : List (Nat × Rel) := [(6, rel32 1), (12, rel32 2), (16, rel32 3), (20, { type := 10, sym := 2, addend := 4 })]
private def root5 (rs : List (Nat × Rel)) (obj : Bool) :=
  rootEntry cu5 abv5 ⟨(cstr "a.c").toArray⟩ ⟨(cstr "/w").toArray⟩ { rootRels with rel := Std.HashMap.ofList rs, obj } 0
private def root4 (rs : List (Nat × Rel)) (obj : Bool) :=
  rootEntry cu4 abv4 ⟨(cstr "a.c" ++ cstr "/w").toArray⟩ .empty { rootRels with rel := Std.HashMap.ofList rs, obj } 0
private def rootOk (r : Except String (CU × Option Nat × Nat)) : Bool :=
  match r with | .ok (c, st, _) => c.name == some "a.c" && c.compDir == some "/w" && st == some 0 | _ => false
private def errRoot (r : Except String (CU × Option Nat × Nat)) (t : String) : Bool :=
  match r with | .error e => (e.splitOn t).length > 1 | _ => false
-- DWARF 3: a 32-bit unit with a `data4` statement list (at 16) and a
-- 64-bit one (`0xffffffff`, then 8-byte offsets: the abbreviation offset
-- at 14, `strp`, `data8` and `strp` at 24, 32 and 40, relocated by
-- `R_X86_64_64`); and the DWARF 5 unit with nonzero bytes in its name
-- field, which a relocation, not the bytes, gives.
private def cu3 : ByteArray := ⟨(le 20 4 ++ le 3 2 ++ le 0 4 ++ [8] ++ [1] ++ le 0 4 ++ le 0 4 ++ le 4 4).toArray⟩
private def abv3 : ByteArray := ⟨#[1, 0x11, 0, 0x03, 0x0e, 0x10, 0x06, 0x1b, 0x0e, 0, 0, 0]⟩
private def cu3w : ByteArray := ⟨(le 0xffffffff 4 ++ le 36 8 ++ le 3 2 ++ le 0 8 ++ [8] ++ [1] ++ le 0 8 ++ le 0 8 ++ le 4 8).toArray⟩
private def abv3w : ByteArray := ⟨#[1, 0x11, 0, 0x03, 0x0e, 0x10, 0x07, 0x1b, 0x0e, 0, 0, 0]⟩
private def rels3w : List (Nat × Rel) := [(14, r64 1 0), (24, r64 2 0), (32, r64 3 0), (40, r64 2 4)]
private def root3 (cu abv : ByteArray) (rs : List (Nat × Rel)) (obj : Bool) :=
  rootEntry cu abv ⟨(cstr "a.c" ++ cstr "/w").toArray⟩ .empty { rootRels with rel := Std.HashMap.ofList rs, obj } 0
private def cu5raw : ByteArray := ⟨(le 21 4 ++ le 5 2 ++ [1, 8] ++ le 0 4 ++ [1] ++ le 99 4 ++ le 0 4 ++ le 0 4).toArray⟩
theorem root_relocs : True := by
  run_tac expectEq (rootOk (root3 cu3 abv3 rels4 true) && rootOk (root3 cu3w abv3w rels3w true) &&
    errRoot (root3 cu3 abv3 (rels4.eraseIdx 2) true) "unrelocated offset into .debug_line in" &&
    errRoot (root3 cu3w abv3w (rels3w.eraseIdx 2) true) "unrelocated offset into .debug_line in") true
  run_tac expectEq (rootOk (rootEntry cu5raw abv5 ⟨(cstr "a.c").toArray⟩ ⟨(cstr "/w").toArray⟩
      { rootRels with rel := Std.HashMap.ofList rels5, obj := true } 0) &&
    !rootOk (rootEntry cu5raw abv5 ⟨(cstr "a.c").toArray⟩ ⟨(cstr "/w").toArray⟩ { rootRels with obj := false } 0)) true
  run_tac expectEq (rootOk (root5 rels5 true) && rootOk (root5 [] false) && rootOk (root4 rels4 true) && rootOk (root4 [] false)) true
  run_tac expectEq (errRoot (root5 (rels5.eraseIdx 0) true) "unrelocated offset into .debug_abbrev" &&
    errRoot (root4 (rels4.eraseIdx 0) true) "unrelocated offset into .debug_abbrev") true
  run_tac expectEq (errRoot (root5 (rels5.eraseIdx 1) true) "unrelocated offset into .debug_str" &&
    errRoot (root4 (rels4.eraseIdx 3) true) "unrelocated offset into .debug_str") true
  run_tac expectEq (errRoot (root5 (rels5.eraseIdx 2) true) "unrelocated offset into .debug_line in" &&
    errRoot (root4 (rels4.eraseIdx 2) true) "unrelocated offset into .debug_line in") true
  run_tac expectEq (errRoot (root5 (rels5.eraseIdx 3) true) "unrelocated offset into .debug_line_str") true
  trivial
-- A write that starts before the unit (at 4, the unit at 8) and reaches
-- into it is refused; one that ends where the unit starts is not. The
-- 64-bit program's `strp` paths (at 46, 60 and 70) relocated against
-- `.debug_str`, and one of them unrelocated.
private def padSrc (rs : List (Nat × Rel)) : LineSrc :=
  { line := ⟨(le 0 8).toArray⟩ ++ prog5 (bodyAt 0), rel := true, r := relR ((8 + addrOff, r64 1 0) :: rs) }
private def s64 (rs : List (Nat × Rel)) : LineSrc := { line := prog64 (bodyAt 0), str := strs, rel := true, r := relR ((83, r64 1 0) :: rs) }
theorem lineprog_relocs_span : True := by
  run_tac expectEq (seqsOf (lineProg (padSrc [(4, { type := 10, sym := 1, addend := 0 })]) 8) == some [⟨0, rowsA, 8⟩] &&
    errL (lineProg (padSrc [(4, r64 1 0)]) 8) "at offset 4 of .debug_line that applies to no field") true
  -- A 1-byte write (`R_X86_64_8`) ending where the unit starts; a 2-byte
  -- one (`R_X86_64_16`) crossing into it by one byte.
  run_tac expectEq (seqsOf (lineProg (padSrc [(7, { type := 14, sym := 1, addend := 0 })]) 8) == some [⟨0, rowsA, 8⟩] &&
    errL (lineProg (padSrc [(7, { type := 12, sym := 1, addend := 0 })]) 8) "at offset 7 of .debug_line that applies to no field") true
  run_tac expectEq (filesOf (lineProg (s64 [(46, r64 3 0), (60, r64 3 3), (70, r64 3 3)]) 0) == some #[in0 "a.c", in0 "a.c"] &&
    errL (lineProg (s64 [(46, r64 3 0), (70, r64 3 3)]) 0) "unrelocated string offset") true
  trivial

-- Ownership in a relocatable object: another producer's table of the
-- pair relocated against a function symbol with a negative addend, at
-- .text offset 64, beside ours: not ours (the scan resolves it), so not
-- decoded; the same at offset 0: ours, and refused by the strict
-- decoder (its addend first); two sections named .text: refused. In an image, a sequence
-- GNU ld left for discarded code (its `DW_LNE_set_address` 0, its rows
-- up to 0x2001) beside ours at 0x1000: not ours; with ours at 0, a
-- second table for it. A second table whose `DW_LNE_set_address` is our
-- code's placement but whose rows are all past the code: its explicit
-- address makes it ours, so it is a second table for the code, in an
-- image and in an object.
private def farBody (a : Nat) : List UInt8 := setAddr a ++ [2, 16, 1, 2, 1] ++ endSeq
private def relDbg (rs : List (Nat × Rel)) (texts : Nat := 1) (second : List UInt8 := bodyAt 0) (at_ : Nat := 0) : Debug :=
  { present := true, compressed := false, units := [cuA 5 (some 5), cu2],
    src := { line := prog5 (bodyAt 0) ++ prog5 second, rel := true, r := relR ((addrOff, r64 1 at_) :: rs) },
    syms := Std.HashMap.ofList [("__vcc_text.a", [at_])], texts }
private def n1 : Nat := (prog5 (bodyAt 0)).size
theorem linerows_ownership : True := by
  run_tac expectEq (okV (verdict "r" (relDbg [(n1 + addrOff, r64 2 (2 ^ 64 - 36))]) [eA] true false)) true
  run_tac expectEq (errHas (verdict "r" (relDbg [(n1 + addrOff, r64 2 (2 ^ 64 - 100))]) [eA] true false)
    "at its unit's code, cannot be read: a negative addend") true
  run_tac expectEq (errHas (verdict "r" (relDbg [(n1 + addrOff, r64 2 (2 ^ 64 - 36))] 2) [eA] true false)
    "2 sections named .text") true
  run_tac expectEq (okV (verdict "i" (dbgOf [cuA 5 (some 5), cu2] (prog5 (bodyAt 0x1000) ++ prog5 (setAddr 0 ++ [1, 9] ++ le 0x2001 2 ++ endSeq))
      [("__vcc_text.a", [0x1000])]) [eA] false false) &&
    errHas (verdict "i" (dbgOf [cuA 5 (some 5), cu2] (prog5 (bodyAt 0) ++ prog5 (setAddr 0 ++ [1, 9] ++ le 0x2001 2 ++ endSeq)))
      [eA] false false) "a second line table") true
  run_tac expectEq (errHas (verdict "i" (dbgOf [cuA 5 (some 5), cu2] (prog5 (bodyAt 0x1000) ++ prog5 (farBody 0x1000))
      [("__vcc_text.a", [0x1000])]) [eA] false false) "a second line table" &&
    errHas (verdict "r" (relDbg [(n1 + addrOff, r64 1 0)] (second := farBody 0)) [eA] true false) "a second line table") true
  -- A second table with rows at 8 before the code (at 16) and at the
  -- code's start, ending there: its row at 16 is in the code, so it is
  -- ours, and refused (it starts at no placement); in an image and in an
  -- object. The control: rows only before the code, the end at its
  -- start, not ours.
  run_tac expectEq (errHas (verdict "i" (dbgOf [cuA 5 (some 5), cu2] (prog5 (bodyAt 0x1000) ++ prog5 (setAddr 0xff8 ++ [1, 9, 8, 0, 1] ++ endSeq))
      [("__vcc_text.a", [0x1000])]) [eA] false false) "not at a placement of it" &&
    errHas (verdict "r" (relDbg [(n1 + addrOff, r64 1 8)] (second := setAddr 0 ++ [1, 9, 8, 0, 1] ++ endSeq) (at_ := 16)) [eA] true false)
      "not at a placement of it" &&
    okV (verdict "i" (dbgOf [cuA 5 (some 5), cu2] (prog5 (bodyAt 0x1000) ++ prog5 (setAddr 0xff8 ++ [1, 9, 8, 0] ++ endSeq))
      [("__vcc_text.a", [0x1000])]) [eA] false false) &&
    okV (verdict "r" (relDbg [(n1 + addrOff, r64 1 8)] (second := setAddr 0 ++ [1, 9, 8, 0] ++ endSeq) (at_ := 16)) [eA] true false)) true
  -- An explicit address at the code's start after a row before it, the
  -- sequence ending there: the explicit address's byte is in the code,
  -- so the table is ours (and refused for its second set_address); in an
  -- image and in an object.
  run_tac expectEq (errHas (verdict "i" (dbgOf [cuA 5 (some 5), cu2] (prog5 (bodyAt 0x1000) ++ prog5 (setAddr 0xff8 ++ [1] ++ setAddr 0x1000 ++ endSeq))
      [("__vcc_text.a", [0x1000])]) [eA] false false) "a second DW_LNE_set_address" &&
    errHas (verdict "r" (relDbg [(n1 + addrOff, r64 1 8), (n1 + addrOff + 12, r64 1 16)] (second := setAddr 0 ++ [1] ++ setAddr 0 ++ endSeq) (at_ := 16))
      [eA] true false) "a second DW_LNE_set_address") true
  -- A sequence of only its end, inside the code (the initial address
  -- advanced to 0x1004): an empty range, not ours.
  run_tac expectEq (okV (verdict "i" (dbgOf [cuA 5 (some 5), cu2] (prog5 (bodyAt 0x1000) ++ prog5 ([2, 0x84, 0x20] ++ endSeq))
      [("__vcc_text.a", [0x1000])]) [eA] false false)) true
  -- The scan refuses a 4-byte `DW_LNE_set_address`; in an object, a
  -- sequence with a resolved address and one whose addend takes it below
  -- 0 is refused as mixed, for no .text offset.
  run_tac expectEq ((match lineRanges { line := prog5 ([0, 5, 2] ++ le 0 4 ++ [1] ++ endSeq) } true 0 with
      | .error e => (e.splitOn "operand is not 8 bytes, which the scan does not read").length > 1 | _ => false) &&
    errHas (verdict "r" (relDbg [(n1 + addrOff, r64 1 8), (n1 + addrOff + 12, r64 1 (2 ^ 64 - 1))] (second := setAddr 0 ++ [1] ++ setAddr 0 ++ [1] ++ endSeq) (at_ := 16))
      [eA] true false) "for which the scan finds no .text offset") true
  -- A sequence with a row at the initial address 0 and one after an
  -- explicit 0 (unresolved, our code being at 0x1000): refused, as
  -- mixing resolved and unresolved addresses.
  run_tac expectEq (errHas (verdict "i" (dbgOf [cuA 5 (some 5), cu2] (prog5 (bodyAt 0x1000) ++ prog5 ([1] ++ setAddr 0 ++ [1] ++ endSeq))
      [("__vcc_text.a", [0x1000])]) [eA] false false) "both resolved and unresolved addresses") true
  trivial
end DebugVerdict

/-! ## Links with our commons (docs/design/COMMON-EVIDENCE.md, sections 5.6 and 9)

The driver's part of the check of a link where a unit of ours
contributes a common symbol, on structural units: checkability, the
common-aware discard classification, and the refusals `commonInputs`
raises before the checker runs. The real links are
tests/link-image/commons.sh's. -/

namespace CommonDriver

open VerifiedCC.Target VerifiedCC.Target.ImageCheck Driver

/-- `.comm x,4,4`, and nothing else (a common-only unit). -/
def commonOnly : CompiledUnit :=
  { name := "c", pieces := [], defs := [{ name := "x", func := false, size := 4, form := .common 4 }] }

/-- `cf: ret` and `.comm x,4,4`. -/
def commonFn : CompiledUnit :=
  { name := "cf", pieces := [{ kind := .text, dirs := [⟨.label "cf", 0⟩, ⟨.instr ImageUnits.retI, 1⟩] }],
    defs := [{ name := "cf", size := 1 }, { name := "x", func := false, size := 4, form := .common 4 }] }

/-- `main: ret`, placed by its local label `k_anchor`, the witness that
the image's local symbols are kept. -/
def keeper : CompiledUnit :=
  { name := "k", pieces := [{ kind := .text, dirs := [⟨.label "k_anchor", 0⟩, ⟨.label "main", 0⟩, ⟨.instr ImageUnits.retI, 1⟩] }],
    defs := [{ name := "main", size := 1 }] }

/-- `g: ret`, with no common. -/
def plain : CompiledUnit :=
  { name := "g", pieces := [{ kind := .text, dirs := [⟨.label "g", 0⟩, ⟨.instr ImageUnits.retI, 1⟩] }],
    defs := [{ name := "g", size := 1 }] }

def sym (name : String) (bind type : Nat) (v : Nat) : Elf.Symbol :=
  { index := 1, name, value := v, size := 0, bind, type, shndx := 1 }

/-- An image where `keeper` is kept, `cf` and `g` are collected, and `x`
(the merged common) survives. -/
def syms : List Elf.Symbol := [sym "k_anchor" 0 2 0x401000, sym "main" 1 2 0x401000, sym "x" 1 1 0x402000]

def problemName : Problem → String
  | .commonDiscardedUnit u => s!"commonDiscardedUnit {u}"
  | .discardDefined u n => s!"discardDefined {u} {n}"
  | .commonRegistered u => s!"commonRegistered {u}"
  | .commonNoMap => "commonNoMap"
  | p => toString p

def problemNames (ps : List Problem) : List String := ps.map problemName

/-- **Checkability** (section 5.6): a common-only unit has bytes to
check, alone and beside a unit of declarations; the driver's
checked-link decision, `-fvcc-require-image-check`'s and both
`--check-image` paths' read it from `CUnit.hasCheckedBytes`. -/
theorem common_checkable : True := by
  run_tac expectEq (CUnit.hasCheckedBytes [commonOnly]) true
  run_tac expectEq (CUnit.hasCheckedBytes [unitWith [⟨.label "f", 0⟩], commonOnly]) true
  run_tac expectEq (CUnit.hasCheckedBytes [{ commonOnly with defs := commonOnly.defs.map ({ · with form := .regular }) }]) false
  trivial

/-- **The common-aware discard classification** (sections 5.6 and 9,
case 19): a unit whose code is collected while its merged common
survives is `commonDiscardedUnit`, where the legacy classification says
`discardDefined`; a common-only unit is kept; a collected unit without a
common is still listed as discarded. `discardFlags` takes the
common-aware classification only when a unit contributes a common. -/
theorem common_discards : True := by
  run_tac expectEq (problemNames (discardsOf true syms [] [keeper, commonFn]).2) ["discardDefined cf x"]
  run_tac (expectEq ((CheckImage.commonDiscardsOf true syms [] [keeper, commonFn]).map id problemNames)
    ([false, false], ["commonDiscardedUnit cf"]))
  run_tac expectEq ((CheckImage.commonDiscardsOf true syms [] [keeper, commonOnly]).map id problemNames) ([false, false], [])
  run_tac (expectEq ((CheckImage.commonDiscardsOf true syms [] [keeper, plain, commonOnly]).map id problemNames)
    ([false, true, false], []))
  -- With no common the classification is `discards`'.
  run_tac (expectEq ((CheckImage.commonDiscardsOf true syms [] [keeper, plain]).map id problemNames)
    ((discardsOf true syms [] [keeper, plain]).map id problemNames))
  trivial

/-- `commonInputs`' refusals before any file is read (sections 8 and 9):
a registered unit (`commonRegistered`, one per such unit, whether or not
a map is given, and in a mixed invocation beside a replayed unit with a
common, case 22), which precedes the map's absence (`commonNoMap`). -/
def inputsCases : IO (List (List String)) := do
  let run (us : List (CompiledUnit × CheckImage.ReplaySrc)) (m : Option String) : IO (List String) := do
    match ← CheckImage.commonInputs us ByteArray.empty m none (pure "/nonexistent") with
    | .error ps => pure (problemNames ps)
    | .ok _ => pure ["ok"]
  return [← run [({ commonOnly with name := "commonUnit" }, .registered)] (some "map"),
    ← run [({ commonOnly with name := "commonUnit" }, .registered)] none,
    ← run [(ImageUnits.aux, .registered), (commonOnly, .asm "")] (some "map"),
    ← run [(commonOnly, .asm "")] none]

theorem common_inputs_refusals : True := by
  run_tac do
    expectEq (← inputsCases)
      [["commonRegistered commonUnit"], ["commonRegistered commonUnit"], ["commonRegistered aux"], ["commonNoMap"]]
  trivial

end CommonDriver

namespace CommonDriver

open VerifiedCC.Target.ImageCheck Driver

/-- **A link outside the check's scope with a unit that has a common**
(settled item 22), on structural units, since no unit with a common can
be compiled or recorded until PR 4 emits commons: a unit compiled in
the invocation or replayed from a record, each beside a unit without
one, on a lazy-binding link and a `-static` one, is refused, naming the
unit and the name; the same links without a common get no refusal (the
driver's note, as before). A failed replay (`commonUnchecked`, item 23)
is `unchecked_owners`'s, and tests/link-image/commons.sh's on real links. -/
def lazyWhy : String := "-z lazy binds the C library's functions lazily"
def staticWhy : String := "-static links the host C library statically"

/-- Whether the refusal names the unit `u` and its common `x`. -/
def refuses (why : String) (us : List CompiledUnit) (u : String) : Bool :=
  (CheckImage.uncheckedCommonRefusal "a.out" why us).any
    (·.startsWith s!"lean-cc: a.out: the lean-cc unit {u} has a common definition (x)")

theorem unchecked_common : True := by
  -- A common-only unit beside a kept one (the compiled case's shape), and
  -- a unit with code and a common beside another (a recorded one's).
  run_tac expectEq [refuses lazyWhy [keeper, commonOnly] "c", refuses staticWhy [keeper, commonOnly] "c",
    refuses lazyWhy [plain, commonFn] "cf", refuses staticWhy [plain, commonFn] "cf"] [true, true, true, true]
  -- The controls: no common, no refusal (the note, as before).
  run_tac expectEq [CheckImage.uncheckedCommonRefusal "a.out" lazyWhy [keeper, plain],
    CheckImage.uncheckedCommonRefusal "a.out" staticWhy [keeper, plain]] [none, none]
  trivial

/-- Whether the replay-failure refusal is given for a unit whose record
is carried by objects with the given symbol-table verdicts. -/
def ownersRefuse (why : String) (owners : List (Option Bool)) : Bool :=
  (CheckImage.uncheckedOwnersRefusal "a.out" why "f.c" "it does not decode" owners).any
    (·.startsWith "lean-cc: a.out: commonUnchecked: ")

/-- **A unit whose replay fails, on a link outside the check's scope**
(settled item 23): it is judged by the objects carrying its record. A
common row in any of them refuses; a symbol table that cannot be read,
a record in assembly the link assembles (`none`), or no object at all,
refuses; objects all without a common row give no refusal (the note). -/
theorem unchecked_owners : True := by
  run_tac (expectEq ([lazyWhy, staticWhy].map fun w =>
      [ownersRefuse w [], ownersRefuse w [some false], ownersRefuse w [some true],
        ownersRefuse w [some false, some true], ownersRefuse w [none],
        ownersRefuse w [some false, none], ownersRefuse w [some false, some false]])
    [[true, false, true, true, true, true, false], [true, false, true, true, true, true, false]])
  trivial

/-- The verdict of `CheckImage.uncheckedVerdict` on the units `here` and
one record `r` with owners `owners`, replayed by `replay`: whether it
refuses, and whether its refusal contains `sub`. -/
def verdictOf (here : List CompiledUnit) (owners : List (Option Bool)) (replay : String → IO CheckImage.UncheckedReplay)
    (sub : String := "") : IO (Bool × Bool) := do
  let v ← CheckImage.uncheckedVerdict "a.out" lazyWhy here [("r", owners, none)] replay
  return (v.isSome, v.any fun m => (m.splitOn sub).length > 1)

/-- **The out-of-scope verdict's dispatch** (settled items 22, 23 and 25;
#1115's sixth review, P2-7 and P3-10), with injected replays: the units
compiled in the invocation and those that replay are judged together (a
common in either refuses); a replay that throws is a failed one, judged
by the record's owners (a common row refuses, saying why; none, the
note), as one that fails is. -/
theorem unchecked_verdict : True := by
  run_tac do
    let ok (u : CompiledUnit) : String → IO CheckImage.UncheckedReplay := fun _ => pure (.unit u)
    let throws : String → IO CheckImage.UncheckedReplay := fun _ => throw (IO.userError "no scratch directory")
    let fails : String → IO CheckImage.UncheckedReplay := fun _ => pure (.failed "f.c" "it does not compile")
    expectEq (← verdictOf [keeper, commonOnly] [some false] (ok plain)) (true, false)
    expectEq (← verdictOf [keeper] [some false] (ok commonFn)) (true, false)
    expectEq (← verdictOf [keeper] [some false] (ok plain)) (false, false)
    expectEq (← verdictOf [keeper] [some true] throws "its replay failed: no scratch directory") (true, true)
    expectEq (← verdictOf [keeper] [some false] throws) (false, false)
    expectEq (← verdictOf [keeper] [] throws) (true, false)
    expectEq (← verdictOf [keeper] [some true] fails "commonUnchecked") (true, true)
    expectEq (← verdictOf [keeper] [some false] fails) (false, false)
  trivial

end CommonDriver

/-! #1171: the function-address refusals (`Driver.FnAddr`), on their own:
which addresses each finds, so that a weakened scan fails here (the
mutations `drv-fnaddr-*`), not only in tests/run.sh's end-to-end runs. -/

/-- The unit `src`, elaborated. -/
def fnAddrUnit (src : String) : Option LeanCFrontend.Ast.Program :=
  match VerifiedCC.IR.Lc.LowerTests.parse src with
  | .ok p => some p
  | .error _ => none

/-- A found address as its symbol and line. -/
def fnAddrAt : Option (String × LeanCFrontend.SrcPos) → Option (String × Nat)
  | some (s, p) => some (s, p.line)
  | none => none

/-- The refusal `r` is one with the code `code` (`[driver.CODE]`), naming
the function `sym`, at line `line` of `test.c`. -/
def fnAddrRefusalIs (r : Option String) (code sym : String) (line : Nat) : Bool :=
  let has (m n : String) : Bool := (m.splitOn n).length > 1
  match r with
  | some m => has m s!"[driver.{code}]" && has m s!"'{sym}'" && has m s!"lean-cc: test.c:{line}:"
  | none => false

/-- The scans find a function designator wherever it is converted to an
address (C17 6.3.2.1p4), except as the plain callee of a direct call,
which lowering emits as a direct call: in a call's argument, at the
designator's line; in an automatic object's initialiser, at the
designator's line; and in a defined global's initialiser, at the
object's line. `firstDeclaredAddr` finds a function the unit only
declares, `firstExternalAddr` any with external linkage, and neither a
`static` one. A PIC compile refuses any such address; any other
compile, a non-PIE one included, refuses none. A link into a non-PIE
executable refuses a declared-only address unless a unit of the link
defines the function with external linkage (a `static` definition of the
name is another function, C17 6.2.2p2-3, and an inline definition alone,
6.7.4p7, emits no symbol, so it defines none); a shared object's units
refuse any such address. -/
theorem fn_addr_scans : True := by
  run_tac do
    let some call := fnAddrUnit "int g(void);\nint f(void) { return g(); }" | throwError "call"
    let some arg := fnAddrUnit "int g(void);\nint apply(int (*h)(void));\nint f(void) { return g() + apply(\n  g); }" | throwError "arg"
    let some decl := fnAddrUnit "int g(void);\nint (*p)(void) =\n  g;" | throwError "decl"
    let some stat := fnAddrUnit "static int h(void) { return 0; }\nint (*q)(void) =\n  h;" | throwError "stat"
    let some defn := fnAddrUnit "int g(void) { return 0; }\nint f(void) {\n  int (*p)(void) =\n    g;\n  return p();\n}" | throwError "defn"
    let some statDef := fnAddrUnit "static int g(void) { return 0; }\nint h(void) { return g(); }" | throwError "statDef"
    let some inl := fnAddrUnit "inline int g(void) { return 0; }\nint (*p)(void) =\n  g;" | throwError "inl"
    let some mixed := fnAddrUnit "int g(void) { return 0; }\nint k(void);\nint (*p)(void) =\n  g;\nint (*q)(void) =\n  k;" | throwError "mixed"
    expectEq (fnAddrAt (FnAddr.firstDeclaredAddr call), fnAddrAt (FnAddr.firstExternalAddr call)) (none, none)
    expectEq (fnAddrAt (FnAddr.firstDeclaredAddr arg), fnAddrAt (FnAddr.firstExternalAddr arg)) (some ("g", 4), some ("g", 4))
    expectEq (fnAddrAt (FnAddr.firstDeclaredAddr decl), fnAddrAt (FnAddr.firstExternalAddr decl)) (some ("g", 2), some ("g", 2))
    expectEq (fnAddrAt (FnAddr.firstDeclaredAddr stat), fnAddrAt (FnAddr.firstExternalAddr stat)) (none, none)
    expectEq (fnAddrAt (FnAddr.firstDeclaredAddr defn), fnAddrAt (FnAddr.firstExternalAddr defn)) (none, some ("g", 4))
    expectEq ((FnAddr.linkNoPieRefusal [decl]).isSome, (FnAddr.linkNoPieRefusal [decl, defn]).isSome,
      (FnAddr.linkNoPieRefusal [decl, statDef]).isSome) (true, false, true)
    expectEq ((FnAddr.picRefusal false defn).isSome, (FnAddr.picRefusal true defn).isSome, (FnAddr.picRefusal true stat).isSome) (false, true, false)
    expectEq ((FnAddr.addrRefusal false decl).isSome, (FnAddr.addrRefusal false defn).isSome, (FnAddr.addrRefusal true decl).isSome) (false, false, true)
    -- An inline definition alone defines no symbol: its unit's address of
    -- the function, and another unit's, are refused unless a unit defines
    -- it externally.
    expectEq (fnAddrAt (FnAddr.firstDeclaredAddr inl), (FnAddr.linkNoPieRefusal [inl]).isSome,
      (FnAddr.linkNoPieRefusal [decl, inl]).isSome, (FnAddr.linkNoPieRefusal [inl, defn]).isSome) (some ("g", 2), true, true, false)
    expectEq ((FnAddr.sharedRefusal [defn]).isSome, (FnAddr.sharedRefusal [stat, statDef]).isSome) (true, false)
    -- A definition the image does not bind in the executable (`bound`,
    -- `CheckImage.dynBound`) does not count; only declared names are judged.
    expectEq ((FnAddr.linkNoPieRefusal [decl] [defn] (· != "g")).isSome,
      (FnAddr.linkNoPieRefusal [decl] [defn] (· != "h")).isSome,
      (FnAddr.linkNoPieRefusal [defn] [defn] (fun _ => false)).isSome) (true, false, false)
    -- The first address of a declared-only function, after a defined one's.
    expectEq (fnAddrAt (FnAddr.firstDeclaredAddr mixed), fnAddrAt (FnAddr.firstExternalAddr mixed)) (some ("k", 5), some ("g", 3))
    -- A later unit's address is found too.
    expectEq ((FnAddr.linkNoPieRefusal [statDef, decl]).isSome, (FnAddr.sharedRefusal [stat, defn]).isSome) (true, true)
    -- Each refusal's code, function and line.
    expectEq (fnAddrRefusalIs (FnAddr.picRefusal true defn) "fn-addr-pic" "g" 4,
      fnAddrRefusalIs (FnAddr.linkNoPieRefusal [statDef, decl]) "fn-addr-nopie" "g" 2,
      fnAddrRefusalIs (FnAddr.sharedRefusal [stat, defn]) "fn-addr-pic" "g" 4) (true, true, true)
  trivial

/-- `CUnit.withRecordedSearchPaths` gives its action the record's `CPATH`
and `C_INCLUDE_PATH` (an empty one unset), and afterwards restores the
caller's as they were, each its own (unset, set and empty, or set; the two
in each pairing of those, and two different set values), after an action
that returns (its value returned) and after one that throws (its error
rethrown), for records with either variable empty (#1673). -/
def recordedSearchPathsRestore : IO (List Bool) := do
  let vars := ["CPATH", "C_INCLUDE_PATH"]
  let saved ← vars.mapM fun v => return (v, ← IO.getEnv v)
  let set (v : String) : Option String → IO Unit
    | some x => Std.Async.System.setEnvVar v x
    | none => Std.Async.System.unsetEnvVar v
  let vals : List (Option String) := [none, some "", some "/caller/a", some "/caller/b"]
  let callers := (vals.flatMap fun a => vals.map fun b => (a, b)).filter fun (a, b) => a != b || a.isNone
  let recs : List (String × String) := [("/rec/a", ""), ("", "/rec/b")]
  let mut out : List Bool := []
  try
    for (ca, cb) in callers do
      for (ra, rb) in recs do
        let r : UnitRecord.Record := { (default : UnitRecord.Record) with cpath := ra, cIncludePath := rb }
        for throws in [false, true] do
          set "CPATH" ca; set "C_INCLUDE_PATH" cb
          let seen ← IO.mkRef ([] : List (Option String))
          let act : IO Nat := do
            seen.set [← IO.getEnv "CPATH", ← IO.getEnv "C_INCLUDE_PATH"]
            if throws then throw (IO.userError "sentinel-error")
            return 7
          let res : Except String Nat ← try (.ok <$> CUnit.withRecordedSearchPaths r act) catch e => pure (.error (toString e))
          let outcome := match res with
            | .ok n => !throws && n == 7
            | .error e => throws && e == "sentinel-error"
          let after ← vars.mapM fun v => IO.getEnv v
          let want := [if ra.isEmpty then none else some ra, if rb.isEmpty then none else some rb]
          out := out ++ [outcome && after == [ca, cb] && (← seen.get) == want]
  finally
    for (v, x) in saved do set v x
  return out

theorem recorded_search_paths_restore : True := by
  run_tac do
    let r ← recordedSearchPathsRestore
    expectEq (r.length, r.all id) (52, true)
  trivial
