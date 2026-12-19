/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Ok
import VerifiedCC.Backend.X64.Emit

/-!
# Regression tests of selection's float-free check

`FuncExtra.check` refuses a function with a floating operation, or a
floating type where the ABI would pass it (`funcFltFree`), which the
pipeline does not take yet. Lowered C never has
one (`lin_fltFree`), so these hand-built CFGs are the only test of the
refusal. Each refused function differs from an accepted one only in its
floating part:

* `call_sse_refused`: a call whose result is of class SSE (a `double`);
* `ret_nested_flt_refused`: an `int` return whose value contains a
  floating operation nested inside an integer one;
* `flt_load_store_accepted`: a `double` copied by a load and a store,
  which select at its width, as an integer of that width, passes;
* `mx_flt_sig_refused`: at the `Mx` boundary, `Mx.Func.check` refuses a
  function with a `double` parameter, a `double` result, or both, whose arguments and result emission would
  pass in the INTEGER registers, and accepts `long(long)`; and emission's
  `unitChecks` refuses such a declaration (`mx_flt_decl_refused`), and
  `emit` itself refuses a unit defining such a function and accepts one
  defining `long f(long)`;
* `mx_flt_instr_accepted`: `long f(long)` with an integer `mov` in a
  second block passes `unitChecks` and `emit`, and so does every form of
  every floating instruction there instead (each format, operator,
  comparison, integer width and signedness), integer signatures
  throughout: emission has a sequence for each (`SCtx.instr`). The list
  has all 60 forms, each once; each emits code, and the SSE ones SSE
  instructions.

Ordinary regression tests: the compiler is outside the mutation scope
(docs/design/MUTATIONS.md).
-/

namespace VerifiedCC.Proof.Select.OkTests

open VerifiedCC.IR VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Select

def intSig : Sig := { params := [], ret := some .cint }
def dblSig : Sig := { params := [], ret := some (.flt .f64) }

def ret0 : Cfg.Term := .ret (some ⟨_, .const (s := true) (w := .b32) 0⟩)

/-- A one-block function returning `int`, with one 8-byte slot. -/
def fn1 (body : List Cfg.Inst) (term : Cfg.Term) : Cfg.Func :=
  { name := ⟨"f", false⟩, sig := intSig, slots := [{ id := 0, size := 8, align := 8, volatile := [] }], params := [],
    entry := 0, blocks := [(0, { params := [], body := body, term := term })] }

/-- `g()`, its result kept in temporary 0 of type `t`. -/
def callG (t : Sty) (sig : Sig) : Cfg.Inst := .op (.call (some ⟨t, ⟨0⟩⟩) (.direct ⟨"g", false⟩) sig [])

theorem call_sse_refused :
    FuncExtra.check (fn1 [callG .cint intSig] ret0) = true ∧
    FuncExtra.check (fn1 [callG (.flt .f64) dblSig] ret0) = false := by decide

/-- `return 0 + !!1.0;` refused, `return 0 + !!1;` accepted. -/
theorem ret_nested_flt_refused :
    FuncExtra.check (fn1 [] (.ret (some ⟨_, .bin .add (.const (s := true) (w := .b32) 0)
      (.lnot (.lnot (.const (s := true) (w := .b32) 1)))⟩))) = true ∧
    FuncExtra.check (fn1 [] (.ret (some ⟨_, .bin .add (.const (s := true) (w := .b32) 0)
      (.ftruth (.fconst (f := .f64) 0x3FF0000000000000))⟩))) = false := by decide

/-- `double d = *p; *p = d;` (slot 0) passes. -/
theorem flt_load_store_accepted :
    FuncExtra.check (fn1 [.op (.load (t := .flt .f64) ⟨0⟩ (.slot 0) 8 false),
      .op (.store (.slot 0) (.temp (t := .flt .f64) ⟨0⟩) 8)] ret0) = true := by decide

/-- `long`, the INTEGER-class type of the tests, and `double`. -/
abbrev L : Sty := .int .b64 true
abbrev D : Sty := .flt .f64

/-- `r f(p x) { return x; }` in `Mx`. -/
def mxId (p r : Sty) : Mx.Func :=
  { name := ⟨"f", false⟩, sig := { params := [p], ret := some r }, slots := [], params := [(.b64, ⟨0⟩)],
    entry := 0, blocks := [(0, { params := [], body := [], term := .ret (some (.b64, ⟨0⟩)) })] }

/-- A floating parameter alone, a floating result alone, or both, is
refused. -/
theorem mx_flt_sig_refused :
    (mxId L L).check = true ∧ (mxId D L).check = false ∧ (mxId L D).check = false ∧
      (mxId D D).check = false := by decide

/-- A unit declaring `r g(p)`, defining nothing. -/
def declUnit (p r : Sty) : Mx.Unit :=
  { target := "x86_64-linux", globals := [], decls := [{ name := ⟨"g", false⟩, sig := { params := [p], ret := some r } }],
    funcs := [] }

theorem mx_flt_decl_refused :
    unitChecks (declUnit L L) [] = true ∧ unitChecks (declUnit D L) [] = false ∧
      unitChecks (declUnit L D) [] = false ∧ unitChecks (declUnit D D) [] = false := by decide

/-- A unit defining `mxId p r`. -/
def defUnit (p r : Sty) : Mx.Unit := { target := "x86_64-linux", globals := [], decls := [], funcs := [mxId p r] }

#guard (emit { unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } (defUnit L L) spillAll).toOption.isSome
#guard (emit { unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } (defUnit D L) spillAll).toOption.isNone
#guard (emit { unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } (defUnit L D) spillAll).toOption.isNone
#guard (emit { unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } (defUnit D D) spillAll).toOption.isNone

/-- `mxId L L` with the instruction `i` in a second block, reached from
the entry block: integer signatures throughout. -/
def instrUnit (i : Mx.Instr) : Mx.Unit :=
  { target := "x86_64-linux", globals := [], decls := [],
    funcs := [{ mxId L L with
      blocks := [(0, { params := [], body := [], term := .jmp ⟨1, []⟩ }),
        (1, { params := [], body := [i], term := .ret (some (.b64, ⟨0⟩)) })] }] }

/-- Every form of every floating instruction. -/
def fltInstrs : List Mx.Instr :=
  let fs : List C.FFmt := [.f32, .f64]
  let ws : List IR.Bits := [.b8, .b16, .b32, .b64]
  let ss := [true, false]
  (fs.flatMap fun f => [IR.FBin.add, .sub, .mul, .div].map fun op => .fbin f op ⟨0⟩ ⟨0⟩ ⟨0⟩) ++
  (fs.map fun f => .fneg f ⟨0⟩ ⟨0⟩) ++
  (fs.flatMap fun f => fs.map fun f' => .fcvt f f' ⟨0⟩ ⟨0⟩) ++
  (fs.flatMap fun f => ws.flatMap fun w => ss.map fun s => .itof w s f ⟨0⟩ ⟨0⟩) ++
  (fs.flatMap fun f => ws.flatMap fun w => ss.map fun s => .ftoi f w s ⟨0⟩ ⟨0⟩) ++
  (fs.flatMap fun f => [IR.Cmp.eq, .ne, .lt, .le, .gt, .ge].map fun op => .fsetcc f op ⟨0⟩ ⟨0⟩ ⟨0⟩) ++
  (fs.map fun f => .ftest f ⟨0⟩ ⟨0⟩)

theorem fltInstrs_length : fltInstrs.length = 60 := by decide

theorem fltInstrs_nodup : fltInstrs.Nodup := by decide

/-- The unit of `instrUnit` with an empty second block. -/
def emptyUnit : Mx.Unit :=
  { target := "x86_64-linux", globals := [], decls := [],
    funcs := [{ mxId L L with
      blocks := [(0, { params := [], body := [], term := .jmp ⟨1, []⟩ }),
        (1, { params := [], body := [], term := .ret (some (.b64, ⟨0⟩)) })] }] }

/-- The emitted directives of a unit (`spillAll`), and its SSE instructions. -/
def emittedDirs (u : Mx.Unit) : List Directive :=
  (emitUnit { unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } u spillAll).sections.flatMap
    fun s => s.dirs.map (·.directive)

def isSseDir : Directive → Bool
  | .instr (.avx ..) => true
  | _ => false

-- Every floating instruction emits code, and every one but a sign flip and a
-- same-format conversion emits SSE instructions.
#guard fltInstrs.all fun i => (emittedDirs emptyUnit).length < (emittedDirs (instrUnit i)).length
#guard fltInstrs.all fun i =>
  match i with
  | .fneg .. => true
  | .fcvt f f' .. => (f == f') || (emittedDirs (instrUnit i)).any isSseDir
  | _ => (emittedDirs (instrUnit i)).any isSseDir
#guard !(emittedDirs (instrUnit (.fneg .f64 ⟨0⟩ ⟨0⟩))).any isSseDir

theorem mx_flt_instr_accepted :
    unitChecks (instrUnit (.mov .b64 ⟨0⟩ (.reg ⟨0⟩))) [] = true ∧
      fltInstrs.all (fun i => unitChecks (instrUnit i) []) = true := by decide

#guard (emit { unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }
  (instrUnit (.mov .b64 ⟨0⟩ (.reg ⟨0⟩))) spillAll).toOption.isSome
#guard fltInstrs.all fun i =>
  (emit { unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } (instrUnit i) spillAll).toOption.isSome

end VerifiedCC.Proof.Select.OkTests
