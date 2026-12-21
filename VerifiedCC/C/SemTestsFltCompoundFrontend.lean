/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsFloatFrontend

/-!
# Floating compound assignment and `++`/`--` at the frontend boundary

`Red.fcompound` and `Red.fincDec` take the computation type, the kind
and the two conversions from the frontend's `compoundAssign` and
`incDec` nodes. These tests run the pinned frontend on the expressions of
`SemTestsFltCompound` and check those fields:

* `d += 1.5` computes in `double`, with `usualArith` to it and `assign`
  back; so does `i += 1.5` for an `int i` (C11 6.5.16.2p3, 6.3.1.8: the
  common real type is `double`), and `f += 1.0` for a `float f`, whose
  value converts to `double` and back;
* `f *= 2` computes in `float`, its right operand the `int` `2` converted
  to `float`;
* `_Bool b; b += 0.5` converts back with `assign`, not `toBool`; the
  semantics converts it by `toBool` (`fltBack`,
  `SemTestsFltCompound.fcompound_bool_step`);
* `x -= 1.0f` for a `long long x` computes in `float`;
* `d++` and `--f` compute in the operand's own type;
* `d %= 2.0` and `i <<= 1.0` are rejected (constraints of 6.5.16.2p2 with
  6.5.5p2, 6.5.7p2).

The checks run in the interpreter when the file is elaborated
(`run_tac`), so a failure is an error inside the test.
-/

namespace VerifiedCC.C.SemTestsFltCompoundFrontend

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.C.SemTestsFloatFrontend

def tyN : CType → String
  | .float .float => "float"
  | .float .double => "double"
  | .int .int => "int"
  | .int .bool => "_Bool"
  | .int .llong => "llong"
  | _ => "?"

/-- The shape of a compound assignment or `++`/`--`: the operator, the
kind, the left operand's type, the right operand, the computation type
and the two conversions. -/
partial def sh (e : Ast.Expr) : String :=
  match e.node with
  | .var _ => "x"
  | .intConst v => s!"{v}"
  | .floatConst (.binary32 b) => s!"f{b.toNat}"
  | .floatConst (.binary64 b) => s!"f{b.toNat}"
  | .conv .lvalue x _ _ _ => s!"lv({sh x})"
  | .conv k x _ _ _ => s!"{short (reprStr k)}({sh x}):{tyN e.ty.ty}"
  | .compoundAssign op k l r ct tc fc _ =>
    s!"{short (reprStr op)}.{short (reprStr k)}({sh l}:{tyN l.ty.ty}, {sh r}; {tyN ct.ty}, {short (reprStr tc)}, {short (reprStr fc)})"
  | .incDec pre inc l k ct _ => s!"incDec.{pre}.{inc}.{short (reprStr k)}({sh l}:{tyN l.ty.ty}; {tyN ct.ty})"
  | _ => "?"

/-- The shape of the first expression statement of `f`. -/
def stmtShape (src : String) : Except String String :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      match ss.toList.findSome? fun | .expr e => some e | _ => none with
      | some e => .ok (sh e)
      | none => .error "no expression statement"
    | _ => .error "no function f with a block body"

def expect (src want : String) : TacticM Unit :=
  match stmtShape src with
  | .ok s => unless s == want do throwError m!"got {s}, want {want}"
  | .error e => throwError m!"{e}"

def expectRejected (src : String) : TacticM Unit :=
  match parse src with
  | .error _ => pure ()
  | .ok _ => throwError m!"accepted: {src}"

/-- `d += 1.5` (`f4609434218613702656` is `1.5`'s bit pattern): in `double`. -/
theorem frontend_double_add : True := by
  run_tac do
    expect "void f(void) { double x = 0; x += 1.5; }"
      "add.double(x:double, f4609434218613702656; double, usualArith, assign)"
  trivial

/-- `i += 1.5`: in `double`, `i` converted to it and the sum back to `int`
(`SemTestsFltCompound.fcompound_int_trunc`). -/
theorem frontend_int_add : True := by
  run_tac do
    expect "void f(void) { int x = 0; x += 1.5; }"
      "add.double(x:int, f4609434218613702656; double, usualArith, assign)"
  trivial

/-- `f += 1.0`: in `double` (`1.0` is a `double` constant), `f` widened and
the sum narrowed (`SemTestsFltCompound.fcompound_float_rounds`). -/
theorem frontend_float_add_double : True := by
  run_tac do
    expect "void f(void) { float x = 0; x += 1.0; }"
      "add.double(x:float, f4607182418800017408; double, usualArith, assign)"
  trivial

/-- `f *= 2`: in `float`, the `int` `2` converted to `float`. -/
theorem frontend_float_mul_int : True := by
  run_tac do
    expect "void f(void) { float x = 0; x *= 2; }"
      "mul.float(x:float, usualArith(2):float; float, usualArith, assign)"
  trivial

/-- `b += 0.5` for a `_Bool b`: the conversion back is `assign`, not
`toBool` (which `fltBack` supplies). -/
theorem frontend_bool_add : True := by
  run_tac do
    expect "void f(void) { _Bool x = 0; x += 0.5; }"
      "add.double(x:_Bool, f4602678819172646912; double, usualArith, assign)"
  trivial

/-- `x -= 1.0f` for a `long long x`: in `float` (6.3.1.8p1), so `x` is
rounded to `float` first (6.3.1.4p2). -/
theorem frontend_llong_sub_float : True := by
  run_tac do
    expect "void f(void) { long long x = 0; x -= 1.0f; }"
      "sub.float(x:llong, f1065353216; float, usualArith, assign)"
  trivial

/-- `d++`: in `double`, the operand's type. -/
theorem frontend_double_inc : True := by
  run_tac expect "void f(void) { double x = 0; x++; }" "incDec.false.true.double(x:double; double)"
  trivial

/-- `--f`: in `float`. -/
theorem frontend_float_predec : True := by
  run_tac expect "void f(void) { float x = 0; --x; }" "incDec.true.false.float(x:float; float)"
  trivial

/-- `d %= 2.0` and `i <<= 1.0` are constraint violations. -/
theorem frontend_rejected : True := by
  run_tac do
    expectRejected "void f(void) { double x = 0; x %= 2.0; }"
    expectRejected "void f(void) { int x = 0; x <<= 1.0; }"
  trivial

end VerifiedCC.C.SemTestsFltCompoundFrontend
