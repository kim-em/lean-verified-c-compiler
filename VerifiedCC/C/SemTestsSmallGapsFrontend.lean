/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import VerifiedCCSpec.Frontend.Slice
import LeanCFrontend.Frontend
import Lean.Elab.Tactic

/-!
# Small constructs at the frontend boundary

The rules of docs/C-SEMANTICS.md, *Small constructs*, match the shapes
the frontend gives these constructs. These tests run the pinned frontend
on C source and check the shapes:

* `nullptr` is the constant 0 of type `nullptr_t`, a null pointer
  constant assigned to a `nullptr_t` object a `nullToPointer` conversion
  to `nullptr_t`, and `nullptr == nullptr` a pointer comparison of two
  `nullptr_t` operands (`Red.cmpNullptr`, `Red.assignNullptr`;
  `frontend_nullptr`);
* GNU `i += p` is `intPtrAddAssign` with the pointer's element size and
  a `pointerToInt` conversion back (`Red.intPtrAdd`; `frontend_intPtrAdd`);
* a range designator with side effects stores through one temporary,
  `__range.N` with no source name (`isRangeTempVar`), assigned by the
  first step of the list and read by the others (`Step.initStore`;
  `frontend_range_temp`);
* `#pragma` in a body is `Stmt.pragma`, `STDC FENV_ACCESS` included,
  which `pragmaNoop` excludes (`Step.pragmaS`; `frontend_pragma`);
* `_Noreturn`, `__attribute__((noreturn))` and `[[noreturn]]` set
  `FunctionDecl.noreturn` (`Step.retNoreturnUB`; `frontend_noreturn`);
* `(int *)p` and `(struct S)s` are `cast` conversions to the operand's
  own type (`Conv.castPtr`, `Red.castAgg`; `frontend_identity_cast`),
  also for pointers to atomic and complex types (`frontend_identity_cast_atomic`);
* `__int128` to `double` and `float` to `__int128` are `assign`
  conversions between the types (`Conv.wideToFlt`, `Conv.fltToWide`;
  `frontend_wide_flt`).

The checks run in the interpreter when the file is elaborated
(`run_tac`), so a failure is an error inside the test.
-/

namespace VerifiedCC.C.SemTestsSmallGapsFrontend

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- Parse and elaborate a C source in C23 (`c23`), GNU's permissive
mode (`perm`, which accepts `i += p`) or the default dialect: its
program, or the identifiers of its error diagnostics. -/
def parse (mode : String) (src : String) : Except (List String) Ast.Program :=
  let opts : LeanCFrontend.Options := match mode with
    | "c23" => { dialect := ⟨.c23, true⟩ }
    | "perm" => { permissive := true }
    | _ => {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

/-- The declaration of `f` with a body. -/
def fOf (mode src : String) : Except String (FunctionDecl × FunctionBody) :=
  match parse mode src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (fun d => d.name == "f" && d.body.isSome) with
    | some d => match d.body with
      | some b => .ok (d, b)
      | none => .error "no body"
    | none => .error "no function f"

/-- The statements of `f`'s block body. -/
def stmtsOf (mode src : String) : Except String (List Stmt) := do
  let (_, b) ← fOf mode src
  match b.body with
  | .block _ ss => return ss.toList
  | _ => throw "no block body"

def expectOk {α : Type} [BEq α] [Repr α] (r : Except String α) (want : α) : TacticM Unit :=
  match r with
  | .ok a => unless a == want do throwError m!"got {repr a}, want {repr want}"
  | .error e => throwError m!"{e}"

def isNullptr (e : Ast.Expr) : Bool := match e.ty.ty with
  | .nullptr => true
  | _ => false

/-- The shapes of the statements of
`nt x; x = 0; return nullptr == nullptr;` (`nt` is `nullptr_t`). -/
def nullptrShapes (ss : List Stmt) : List Bool := ss.map fun
  | .init _ steps => steps.isEmpty
  | .expr (.mk (.assign l (.mk (.conv .nullToPointer (.mk (.intConst 0) _ _ _) _ _ _) rt _ _)) _ _ _) =>
    isNullptr l && match rt.ty with
      | .nullptr => true
      | _ => false
  | .ret (some (.mk (.cmp .eq .pointer a b _) _ _ _)) =>
    isNullptr a && isNullptr b && match a.node, b.node with
      | .intConst 0, .intConst 0 => true
      | _, _ => false
  | _ => false

theorem frontend_nullptr : True := by
  run_tac do
    expectOk ((stmtsOf "c23"
      "typedef typeof(nullptr) nt; int f(void) { nt x; x = 0; return nullptr == nullptr; }").map nullptrShapes)
      [true, true, true]
  trivial

/-- `i += p`: the element size and the conversion back to `i`'s type. -/
def intPtrAddShape : Stmt → Option (Nat × Bool)
  | .expr (.mk (.intPtrAddAssign l _ sz fc) _ _ _) =>
    some (sz, (match l.ty.ty with | .int .long => true | _ => false) && match fc with
      | .pointerToInt => true
      | _ => false)
  | _ => none

theorem frontend_intPtrAdd : True := by
  run_tac do
    expectOk ((stmtsOf "perm" "long f(int *p) { long i = 1; i += p; return i; }").map
      fun ss => ss.filterMap intPtrAddShape) [(4, true)]
  trivial

/-- The element a store step of `a` writes (`none` for another step). -/
def storeElem : InitStep → Option Nat
  | .store path _ => match path.toList with
    | [.element i] => some i
    | _ => none
  | _ => none

/-- The range temporaries of `f`, and for the steps of the `init` of `a`:
the elements its store steps write, in order, whether the first assigns
a temporary, and whether every later one shares a temporary with it. -/
def rangeShape (d : FunctionBody) (ss : List Stmt) : Nat × List (Option Nat) × Bool × Bool :=
  let temps := d.locals.toList.filter isRangeTempVar
  let isT := fun t => temps.any (·.name == t)
  match ss.findSome? (fun | .init "a" steps => some steps.toList | _ => none) with
  | some (st :: rest) =>
    (temps.length, (st :: rest).map storeElem,
      (match st with
        | .store _ (.mk (.assign (.mk (.var (.local t)) _ _ _) _) _ _ _) => isT t
        | _ => false),
      rest.all fun st' => InitStep.namesLocalL (fun t => isT t && InitStep.namesLocalL (· == t) [st]) [st'])
  | _ => (temps.length, [], false, false)

/-- `[0 ... 2] = g()`: one temporary, three stores (elements 0, 1 and
2), the first assigning the temporary and the other two reading it. -/
theorem frontend_range_temp : True := by
  run_tac do
    let src := "int g(void); int f(void) { int a[3] = {[0 ... 2] = g()}; return a[1]; }"
    expectOk (do let (_, b) ← fOf "" src; let ss ← stmtsOf "" src; return rangeShape b ss)
      (1, [some 0, some 1, some 2], true, true)
  trivial

def isPragma : Stmt → Bool
  | .pragma _ => true
  | _ => false

/-- Whether a statement is a pragma that is a no-op (`pragmaNoop`). -/
def noopPragma? : Stmt → Option Bool
  | .pragma d => some (pragmaNoop d)
  | _ => none

theorem frontend_pragma : True := by
  run_tac do
    expectOk ((stmtsOf "" "void f(void) {\n#pragma GCC ivdep\n for (;;);\n#pragma GCC unroll 4\n for (;;); }").map
      fun ss => ss.map isPragma) [true, false, true, false]
    -- `STDC FENV_ACCESS` is a pragma too, and no no-op; `STDC FP_CONTRACT` is.
    expectOk ((stmtsOf "" "double f(double x) {\n#pragma STDC FENV_ACCESS ON\n#pragma STDC FP_CONTRACT OFF\n return x + 1; }").map
      fun ss => ss.filterMap noopPragma?) [false, true]
    -- An `STDC` pragma the frontend ignores whose name starts with `FENV`
    -- is a no-op.
    expectOk ((stmtsOf "" "double f(double x) {\n#pragma STDC FENV_OTHER ON\n return x + 1; }").map
      fun ss => ss.filterMap noopPragma?) [true]
    -- A tab between the words: the frontend keeps it in the text, and
    -- `pragmaWords` reads the words as its elaborator does.
    expectOk ((stmtsOf "" "double f(double x) {\n#pragma STDC\tFENV_ACCESS ON\n return x + 1; }").map
      fun ss => ss.filterMap noopPragma?) [false]
    for t in ["STDC\tFENV_ACCESS  ON", "  GCC unroll(4) ", "STDC FENV_ROUND FE_UPWARD", "", "lean_cfront inert x"] do
      expectOk (.ok (pragmaWords t)) (Pragma.words t)
  trivial

theorem frontend_noreturn : True := by
  run_tac do
    expectOk ((fOf "" "_Noreturn void f(void) { for (;;); }").map (·.1.noreturn)) true
    expectOk ((fOf "" "__attribute__((noreturn)) void f(void) { for (;;); }").map (·.1.noreturn)) true
    expectOk ((fOf "c23" "[[noreturn]] void f(void) { for (;;); }").map (·.1.noreturn)) true
    expectOk ((fOf "" "void f(void) { }").map (·.1.noreturn)) false
  trivial

/-- The case the intake lets through (docs/C-SEMANTICS.md, *Small
constructs*): one unit has an unused `_Noreturn` prototype of `f`, and
another defines `f` without the specifier. Both pass the intake's slice
check (`Slice.check`), and in their link `f`'s definition is a
`_Noreturn` function (`Linked.NoreturnFn`), which this test asserts. As
a consequence of that classification, falling off its end (the body's
end reached, a return with no value, `Step.nullStop`) is undefined
(`Step.retNoreturnUB`, C17 6.7.4p8); this test does not run the body,
and the return rule is tested in VerifiedCC/C/SemTestsSmallGaps.lean. -/
theorem frontend_noreturn_cross_unit : True := by
  run_tac do
    let r : Except String (Bool × Bool × Bool × Bool) := do
      let p₁ ← (parse "" "_Noreturn void f(void); int main(void) { return 0; }").mapError toString
      let p₂ ← (parse "" "void f(void) { }").mapError toString
      let L : Linked := { target := Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := [p₁, p₂] }
      match L.funDefs ⟨none, "f"⟩ with
      | [(_, d, _)] => return ((VerifiedCC.Frontend.Slice.check p₁).isEmpty,
          (VerifiedCC.Frontend.Slice.check p₂).isEmpty, d.noreturn, @decide (L.NoreturnFn d) (by unfold Linked.NoreturnFn; infer_instance))
      | _ => throw "not one definition of f"
    expectOk r (true, true, false, true)
  trivial

/-- A `cast` conversion to the type of its operand, a pointer or a
structure. -/
def identityCast : Stmt → Option Bool
  | .ret (some (.mk (.conv .cast e _ _ _) ty _ _)) => some (match e.ty.ty, ty.ty with
    | .pointer q, .pointer q' => qtCompat q q'
    | .composite c, .composite c' => c == c'
    | _, _ => false)
  | _ => none

theorem frontend_identity_cast : True := by
  run_tac do
    expectOk ((stmtsOf "" "int *f(int *p) { return (int *)p; }").map fun ss => ss.filterMap identityCast) [true]
    expectOk ((stmtsOf "" "struct S { int a; }; struct S f(struct S s) { return (struct S)s; }").map
      fun ss => ss.filterMap identityCast) [true]
  trivial

/-- The conversion of a `return`'s value: its kind and its source and
destination types. -/
def retConv : Stmt → Option (ConvKind × CType × CType)
  | .ret (some (.mk (.conv k e _ _ _) ty _ _)) => some (k, e.ty.ty, ty.ty)
  | _ => none

theorem frontend_wide_flt : True := by
  run_tac do
    expectOk ((stmtsOf "" "double f(__int128 x) { return x; }").map fun ss => ss.filterMap retConv)
      [(.assign, .int .int128, .float .double)]
    expectOk ((stmtsOf "" "unsigned __int128 f(float g) { return g; }").map fun ss => ss.filterMap retConv)
      [(.assign, .float .float, .int .uint128)]
  trivial

/-- `(_Atomic(int) *)p` and `(double _Complex *)p` on a pointer of that
type are `cast` conversions whose source and destination types are equal,
also up to a `typedef` name (`CType.same`), so compatible (`tyCompat`,
`Conv.castPtr`). -/
theorem frontend_identity_cast_atomic : True := by
  run_tac do
    let same := fun (ss : List Stmt) => ss.filterMap retConv |>.map fun (k, a, b) => (k == .cast, a == b)
    expectOk ((stmtsOf "" "_Atomic(int) *f(_Atomic(int) *p) { return (_Atomic(int) *)p; }").map same) [(true, true)]
    expectOk ((stmtsOf "" "double _Complex *f(double _Complex *p) { return (double _Complex *)p; }").map same)
      [(true, true)]
    -- Through a `typedef` name: the types are the same up to spelling.
    let sameUpTo := fun (ss : List Stmt) => ss.filterMap retConv |>.map fun (k, a, b) => (k == .cast, CType.same a b)
    expectOk ((stmtsOf "" "typedef _Atomic(int) A; _Atomic(int) *f(A *p) { return (_Atomic(int) *)p; }").map sameUpTo)
      [(true, true)]
  trivial

end VerifiedCC.C.SemTestsSmallGapsFrontend
