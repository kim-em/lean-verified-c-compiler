/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsVolatileFrontend

/-!
# Volatile read-modify-write at the frontend boundary

`C.VolRMW` gives the compound assignment and `++`/`--` of a volatile
lvalue a read and a write. These tests run the pinned frontend on C
source and check that it gives these expressions the nodes `VolRMW`
covers: an integer `v += 3`, `v++`, `--v` as `compoundAssign` or `incDec`
with a volatile integer left operand and an integer computation type,
`p++` and `p += 2` on `int *volatile p` as `ptrIncDec` and
`ptrCompoundAssign`. A floating compound assignment to a volatile `double`
has a floating kind, which `C.VolRMWRedex` excludes (outside the
semantics). The checks run when the file is elaborated (`run_tac`).
-/

namespace VerifiedCC.C.SemTestsVolRMWFrontend

open Lean Elab Tactic
open CFrontend CFrontend.Ast VerifiedCC.C VerifiedCC.C.SemTestsVolatileFrontend

/-- The read-modify-write form of an expression statement, as
`C.VolRMWRedex` classifies it once its operands are evaluated. -/
def rmwForm (e : Ast.Expr) : String :=
  match e.node with
  | .compoundAssign _ k l _ ct _ _ _ =>
    if l.ty.quals.volatile && (arithIntOf k).isSome && (match l.ty.ty, ct.ty with
        | .int _, .int _ => true | _, _ => false) then "int" else "none"
  | .incDec _ _ l k ct _ =>
    if l.ty.quals.volatile && (arithIntOf k).isSome && (match l.ty.ty, ct.ty with
        | .int _, .int _ => true | _, _ => false) then "int" else "none"
  | .ptrCompoundAssign l .. | .ptrIncDec _ _ l _ => if l.ty.quals.volatile then "ptr" else "none"
  | _ => "none"

/-- The forms of the expression statements of `f`. -/
def formsOf (src : String) : Except String (List String) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      .ok (ss.toList.filterMap fun | .expr e => some (rmwForm e) | _ => none)
    | _ => .error "no function f with a block body"

/-- **The frontend gives volatile compound assignments and `++`/`--` the
nodes `VolRMW` covers,** with the volatile left operand unconverted (one
read, the rule's; `frontend_rmw_no_extra_read`). -/
theorem frontend_rmw_forms : True := by
  run_tac do
    expectOk (formsOf ("volatile int v; volatile unsigned char c; int *volatile p; int x; " ++
      "void f(void) { v += 3; v++; --v; c += 200; p++; p += 2; x += 1; }"))
      ["int", "int", "int", "int", "ptr", "ptr", "none"]
  trivial

/-- **A floating compound assignment to a volatile object is not one:**
its kind is floating, so it stays outside the semantics. -/
theorem frontend_rmw_float_outside : True := by
  run_tac do
    expectOk (formsOf "volatile double d; void f(void) { d += 1.0; d++; }") ["none", "none"]
  trivial

/-- **The left operand is not converted:** `v += 3` and `v++` have no
lvalue conversion of `v` (the read is the rule's own, `VolRMW`), so
there is no second read; `v += v` has one, of the right operand. -/
theorem frontend_rmw_no_extra_read : True := by
  run_tac do
    expectOk (readsOf "volatile int v; void f(void) { v += 3; v++; v += v; }") [0, 0, 1]
  trivial

end VerifiedCC.C.SemTestsVolRMWFrontend
