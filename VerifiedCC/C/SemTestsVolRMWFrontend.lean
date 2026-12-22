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
has a floating kind, and so has `v *= 1.5` on a volatile `int` (its
computation type is `double`), which `C.VolRMWRedex` excludes (outside
the semantics; `redexesOf` decides `C.VolRMWRedex`, `rmwB_iff`). The checks run when the file is elaborated (`run_tac`).
-/

namespace VerifiedCC.C.SemTestsVolRMWFrontend

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.C.SemTestsVolatileFrontend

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
  | .vmPtrCompoundAssign l .. | .vmPtrIncDec _ _ l _ => if l.ty.quals.volatile then "vmptr" else "none"
  | _ => "none"

/-- `C.VolRMWRedex` as a test (`rmwB_iff`). -/
def rmwB (T : Target) (es : Array EnumInfo) : RExpr → Bool
  | .op (.compoundAssign _ k l _ ct _ _ _) _ [.loc _ _, .val _ _] | .op (.incDec _ _ l k ct _) _ [.loc _ _] =>
      l.ty.quals.volatile && (accessOf T es l.ty).isSome && (arithIntOf k).isSome &&
        (match l.ty.ty with | .int _ => true | _ => false) && (match ct.ty with | .int _ => true | _ => false)
  | .op (.ptrCompoundAssign l ..) _ [.loc _ _, .val _ _] | .op (.ptrIncDec _ _ l _) _ [.loc _ _]
  | .op (.vmPtrCompoundAssign l ..) _ [.loc _ _, .val _ _, .val _ _]
  | .op (.vmPtrIncDec _ _ l _) _ [.loc _ _, .val _ _] =>
      l.ty.quals.volatile && (accessOf T es l.ty).isSome
  | _ => false

theorem int_test (t : CType) : (match t with | .int _ => true | _ => false) = true ↔ ∃ k, t = .int k := by
  cases t <;> simp

/-- `rmwB` decides `C.VolRMWRedex`. -/
theorem rmwB_iff (T : Target) (es : Array EnumInfo) (r : RExpr) : VolRMWRedex T es r ↔ rmwB T es r = true := by
  unfold VolRMWRedex rmwB
  split <;> simp [int_test, Bool.and_eq_true, Option.isSome_iff_exists, and_assoc]

/-- The redex of an expression statement once its operands are
evaluated (an object at offset 0 of block 0, an `int` operand of 1, and
for a pointer to a VLA the element size, 12). -/
def evaluated (e : Ast.Expr) : RExpr :=
  match e.node with
  | n@(.compoundAssign ..) | n@(.ptrCompoundAssign ..) => .op n e.ty [.loc (.blk 0 0 .whole) [], .val (.int 1) []]
  | n@(.vmPtrCompoundAssign ..) => .op n e.ty [.loc (.blk 0 0 .whole) [], .val (.int 1) [], .val (.int 12) []]
  | n@(.vmPtrIncDec ..) => .op n e.ty [.loc (.blk 0 0 .whole) [], .val (.int 12) []]
  | n => .op n e.ty [.loc (.blk 0 0 .whole) []]

/-- Whether `C.VolRMWRedex` holds of each expression statement of `f`,
evaluated (`rmwB_iff`). -/
def redexesOf (src : String) : Except String (List Bool) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      .ok (ss.toList.filterMap fun | .expr e => some (rmwB Target.x86_64_linux p.enums (evaluated e)) | _ => none)
    | _ => .error "no function f with a block body"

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
    -- a volatile pointer to a VLA: the VLA nodes, redexes of `VolRMW` (`vmPtrIncDec`,
    -- `vmPtrCompound`); a non-volatile one is not
    let vm := "void f(int n) { int (*volatile p)[n] = 0; int (*q)[n] = 0; p++; p += 2; --p; q++; }"
    expectOk (formsOf vm) ["vmptr", "vmptr", "vmptr", "none"]
    expectOk (redexesOf vm) [true, true, true, false]
  trivial

/-- **A floating compound assignment to a volatile object is not one:**
its kind is floating, so it stays outside the semantics. -/
theorem frontend_rmw_float_outside : True := by
  run_tac do
    expectOk (formsOf "volatile double d; volatile int v; void f(void) { d += 1.0; d++; v *= 1.5; }")
      ["none", "none", "none"]
    expectOk (redexesOf "volatile double d; volatile int v; void f(void) { d += 1.0; d++; v *= 1.5; v += 1; v++; }")
      [false, false, false, true, true]
  trivial

/-- **The left operand is not converted:** `v += 3` and `v++` have no
lvalue conversion of `v` (the read is the rule's own, `VolRMW`), so
there is no second read; `v += v` has one, of the right operand. -/
theorem frontend_rmw_no_extra_read : True := by
  run_tac do
    expectOk (readsOf "volatile int v; void f(void) { v += 3; v++; v += v; }") [0, 0, 1]
  trivial

/-- The number of `++`/`--` nodes in `e`. -/
partial def incDecs (e : Ast.Expr) : Nat :=
  let here := match e.node with
    | .incDec .. | .ptrIncDec .. => 1
    | _ => 0
  here + ((operands e.node).map incDecs).sum

/-- For each expression statement of `f` that is a compound assignment:
the `++`/`--` nodes in its left operand and in the whole statement. -/
def lhsIncDecsOf (src : String) : Except String (List (Nat × Nat)) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      .ok (ss.toList.filterMap fun
        | .expr e => match e.node with
          | .compoundAssign _ _ l .. => some (incDecs l, incDecs e)
          | _ => none
        | _ => none)
    | _ => .error "no function f with a block body"

/-- **A left operand with a side effect is evaluated once** (C11
6.5.16.2p3): in `a[i++] += 3` with volatile elements, the frontend's node
has the only `i++` in its left operand, an operand that the semantics
evaluates once, to a location (`kidsOf`, `Plug`), which `VolRMW` both
reads and writes (`SemTestsVolRMW.vol_add_only`: both events at one
address). -/
theorem frontend_rmw_lhs_once : True := by
  run_tac do
    expectOk (lhsIncDecsOf "volatile int a[4]; int i; void f(void) { a[i++] += 3; }") [(1, 1)]
    expectOk (formsOf "volatile int a[4]; int i; void f(void) { a[i++] += 3; }") ["int"]
  trivial

end VerifiedCC.C.SemTestsVolRMWFrontend
