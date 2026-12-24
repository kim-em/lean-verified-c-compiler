/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean.Elab.Tactic
import VerifiedCCSpec.Frontend.Typed
import LeanCFrontend.Frontend

/-! Unit tests of `Typed`'s `atom` flag (docs/design/ATOMICS.md, PR A5-2):
the value forms of the atomic operations it types at `atom := true`, and
the forms it refuses there, as completeness limits of the lowering.

* **Typed at `atom := true`**: an atomic load (an `_Atomic` object's
  lvalue conversion, `__atomic_load_n`), store (assignment,
  `__atomic_store_n`), exchange (`__atomic_exchange_n`), the integer
  read-modify-writes `+ - & | ^` (compound assignment, `++`/`--`, the
  fetch builtins), the thread and signal fences, of integer and pointer
  objects (`_Bool` too, but for a read-modify-write), and the
  initialisation of an `_Atomic` object (`_Atomic int x = 5;`, at its
  non-atomic type).
* **Refused there**: the buffer forms (GCC's `__atomic_load`,
  `__atomic_store`, `__atomic_exchange`), compare-exchange, GCC's nand,
  a read-modify-write of a pointer, of a floating object or of a
  `_Bool`, any operation on a volatile object, a read-modify-write whose
  computation type is narrower than the object's type or whose
  conversions are not those of `Typed.atomConv`, a load with a store
  order and a store with a load order, a fence of a type other than
  `void`.
* **At `atom := false`** every one of these is refused, as before A5-2.

The source-level tests check the whole unit (`Typed.checkAt true p false
true atom`); the raw-node tests (`node`) check one node of the unit
`ctxSrc`, for the forms the frontend never produces (an invalid order, a
narrower computation type, other conversions). Each theorem is the named
test of mutations of `scripts/mutation_check.py` (docs/design/MUTATIONS.md,
*Atomics A5-2*). This module imports no proof, so that a mutant the
proofs would also reject is still killed by its named test. -/

namespace VerifiedCC.AtomTypedTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend

open Lean Elab Tactic in
def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

/-- Parse and elaborate a C source without preprocessing. -/
def parse (src : String) : Except String Ast.Program :=
  let opts : Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error s!"parse: {(ds.map (·.render)).toList}" else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error s!"elaborate: {(ds.map (·.render)).toList}" else .ok p

/-- Whether the unit is typed with floats and volatile lvalues admitted,
at `atom`; the frontend's error otherwise. -/
def typed (src : String) (atom : Bool) : String :=
  match parse src with
  | .ok p => toString (Typed.checkAt true p false true atom)
  | .error e => e

/-- Typed at `atom := true` and not at `atom := false`. -/
def onlyAtom (src : String) : String :=
  match parse src with
  | .ok p => s!"{Typed.checkAt true p false true true} {Typed.checkAt true p false true false}"
  | .error e => e

/-! ### Source-level: typed at `atom := true` only -/

/-- The supported loads. -/
theorem atom_load_typed : True := by
  run_tac do
    for s in ["_Atomic int g; int f(void) { return g; }",
        "_Atomic unsigned char c; int f(void) { return c; }",
        "_Atomic _Bool b; _Bool f(void) { return b; }",
        "_Atomic(int *) q; int *f(void) { return q; }",
        "int f(int *p) { return __atomic_load_n(p, 2); }",
        "long f(long *p) { return __atomic_load_n(p, 0); }"] do
      expectEq (s, onlyAtom s) (s, "true false")
  trivial

/-- The supported stores. -/
theorem atom_store_typed : True := by
  run_tac do
    for s in ["_Atomic int g; void f(void) { g = 3; }",
        "_Atomic int g; int f(void) { return g = 4; }",
        "_Atomic(int *) q; void f(int *r) { q = r; }",
        "void f(int *p) { __atomic_store_n(p, 1, 3); }"] do
      expectEq (s, onlyAtom s) (s, "true false")
  trivial

/-- The supported exchanges. -/
theorem atom_xchg_typed : True := by
  run_tac do
    for s in ["int f(int *p) { return __atomic_exchange_n(p, 1, 5); }",
        "_Bool f(_Bool *p) { return __atomic_exchange_n(p, 1, 5); }",
        "int *f(int **p, int *q) { return __atomic_exchange_n(p, q, 5); }"] do
      expectEq (s, onlyAtom s) (s, "true false")
  trivial

/-- The supported read-modify-writes: compound assignment and `++`/`--`
(computed in the promoted type), the fetch builtins (in the unsigned
type of the promoted type), on objects as wide as that type or
narrower. -/
theorem atom_rmw_typed : True := by
  run_tac do
    for s in ["_Atomic int g; int f(void) { return g += 2; }",
        "_Atomic int g; int f(void) { return g++; }",
        "_Atomic long h; long f(void) { return --h; }",
        "_Atomic unsigned char c; int f(void) { return c -= 1; }",
        "_Atomic short s; int f(void) { return s ^= 3; }",
        "int f(int *p) { return __atomic_fetch_add(p, 1, 5); }",
        "unsigned f(unsigned *p) { return __atomic_and_fetch(p, 6, 0); }",
        "long f(long *p) { return __atomic_fetch_or(p, 1, 2); }",
        "char f(char *p) { return __atomic_sub_fetch(p, 1, 5); }"] do
      expectEq (s, onlyAtom s) (s, "true false")
  trivial

/-- The fences. -/
theorem atom_fence_typed : True := by
  run_tac do
    for s in ["void f(void) { __atomic_thread_fence(5); }", "void f(void) { __atomic_signal_fence(0); }",
        "void f(void) { __atomic_thread_fence(4); }", "void f(void) { __atomic_signal_fence(4); }",
        "void f(void) { __atomic_thread_fence(2); }", "void f(void) { __atomic_signal_fence(3); }"] do
      expectEq (s, onlyAtom s) (s, "true false")
  trivial

/-- The initialisation of an `_Atomic` object, at its non-atomic type. -/
theorem atom_init_typed : True := by
  run_tac do
    for s in ["void f(void) { _Atomic int x = 5; }", "int f(void) { _Atomic int x = 5; return x; }",
        "void f(void) { _Atomic long a[2] = {1, 2}; }"] do
      expectEq (s, onlyAtom s) (s, "true false")
  trivial

/-- The supported integer forms are typed at every value of `floats` and
`vol` (not only the ones `typed` fixes). -/
theorem atom_flags_typed : True := by
  run_tac do
    for s in ["_Atomic int g; int f(void) { return g; }", "_Atomic int g; void f(void) { g = 3; }",
        "int f(int *p) { return __atomic_exchange_n(p, 1, 5); }", "_Atomic int g; int f(void) { return g += 1; }",
        "void f(void) { __atomic_thread_fence(5); }", "void f(void) { _Atomic int x = 5; }"] do
      match parse s with
      | .ok p =>
        for fl in [false, true] do
          for vo in [false, true] do
            expectEq (s, fl, vo, Typed.checkAt fl p false vo true) (s, fl, vo, true)
      | .error e => throwError e
  trivial

/-! ### Source-level: refused at `atom := true` too -/

/-- The explicit initialiser of a volatile `_Atomic` subobject, directly,
as an array element, or through an enclosing volatile object, is refused
in both store branches and at both values of `vol` (`atomVolInit`, as
`Lower.initStep` refuses it);
the non-volatile controls are typed. -/
theorem atom_init_volatile_refused : True := by
  run_tac do
    for (s, want) in [("void f(void) { volatile _Atomic int x = 5; }", false),
        ("void f(void) { volatile _Atomic int a[2] = {1, 2}; }", false),
        ("struct I { _Atomic int x; }; struct O { volatile struct I i; }; void f(void) { struct O o = {{5}}; }", false),
        ("struct I { _Atomic int x; }; void f(void) { volatile struct I i = {5}; }", false),
        ("struct I { _Atomic int x; }; struct O { struct I i; }; void f(void) { struct O o = {{5}}; }", true),
        ("void f(void) { _Atomic int a[2] = {1, 2}; }", true)] do
      match parse s with
      | .ok p =>
        for fl in [false, true] do
          for vo in [false, true] do
            expectEq (s, fl, vo, Typed.checkAt fl p false vo true) (s, fl, vo, want)
      | .error e => throwError e
  trivial

/-- The buffer forms, compare-exchange and GCC's nand. -/
theorem atom_forms_refused : True := by
  run_tac do
    for s in ["void f(int *p, int *q) { __atomic_load(p, q, 5); }",
        "void f(int *p, int *q) { __atomic_store(p, q, 5); }",
        "void f(int *p, int *q, int *r) { __atomic_exchange(p, q, r, 5); }",
        "_Bool f(int *p, int *e) { return __atomic_compare_exchange_n(p, e, 1, 0, 5, 5); }",
        "int f(int *p) { return __atomic_nand_fetch(p, 5, 5); }",
        "int f(int *p) { return __atomic_fetch_nand(p, 5, 5); }"] do
      expectEq (s, typed s true) (s, "false")
  trivial

/-- A read-modify-write of a pointer, of a floating object, of a
`_Bool`; a load of a floating object. -/
theorem atom_rmw_types_refused : True := by
  run_tac do
    for s in ["_Atomic(int *) p; int *f(void) { return p++; }",
        "_Atomic(int *) p; int *f(void) { return p += 2; }",
        "int *f(int **p) { return __atomic_fetch_add(p, 4, 5); }",
        "_Atomic double d; double f(void) { return d += 1.0; }",
        "_Atomic double d; double f(void) { return d; }",
        "_Atomic _Bool b; int f(void) { return b += 1; }",
        "_Atomic _Bool b; int f(void) { return b++; }",
        "_Atomic _Bool b; int f(void) { return b |= 1; }",
        "_Atomic int x; int f(void) { return x += 0.5; }"] do
      expectEq (s, typed s true) (s, "false")
  trivial

/-- Every operation on a volatile object. -/
theorem atom_volatile_refused : True := by
  run_tac do
    for s in ["volatile _Atomic int v; int f(void) { return v; }",
        "volatile _Atomic int v; void f(void) { v = 1; }",
        "volatile _Atomic int v; int f(void) { return v += 1; }",
        "int f(volatile int *p) { return __atomic_load_n(p, 5); }",
        "void f(volatile int *p) { __atomic_store_n(p, 1, 5); }",
        "int f(volatile int *p) { return __atomic_exchange_n(p, 1, 5); }",
        "int f(volatile int *p) { return __atomic_fetch_add(p, 1, 5); }"] do
      expectEq (s, typed s true) (s, "false")
  trivial

/-- Every operation on an `_Atomic` enumerated object, and an atomic
read-modify-write whose computation type is an enumerated one: admitting
them, with tests, is A5-4's (docs/design/ATOMICS.md). -/
theorem atom_enum_refused : True := by
  run_tac do
    for s in ["enum E { A, B }; _Atomic enum E e; int f(void) { return e; }",
        "enum E { A, B }; _Atomic enum E e; void f(void) { e = B; }",
        "enum E { A, B }; _Atomic enum E e; int f(void) { return e += 1; }",
        "enum E { A, B }; _Atomic enum E e; int f(void) { return e++; }",
        "enum E { A, B }; int f(enum E *p) { return __atomic_load_n(p, 5); }",
        "enum E { A, B }; void f(enum E *p) { __atomic_store_n(p, B, 5); }",
        "enum E { A, B }; int f(enum E *p) { return __atomic_exchange_n(p, A, 5); }",
        "enum E { A, B }; int f(enum E *p) { return __atomic_fetch_add(p, 1, 5); }"] do
      expectEq (s, typed s true) (s, "false")
  trivial

/-! ### Raw nodes of the unit `ctxSrc` -/

def ctxSrc : String := "_Atomic int g; _Atomic _Bool b; _Atomic(int *) q;"

def X : Typed.Ctx := match parse ctxSrc with
  | .ok p => { P := p, vars := [] }
  | .error _ => { P := default, vars := [] }

def iInt : QualType := .mk (.int .int) {} none
def sInt : QualType := .mk (.int .short) {} none
def uInt : QualType := .mk (.int .uint) {} none
def bTy : QualType := .mk (.int .bool) {} none
def voidQ : QualType := .mk .void {} none
def aInt : QualType := .mk (.atomic (.int .int) 4 4) {} none
def aBool : QualType := .mk (.atomic (.int .bool) 1 1) {} none
def gA : Expr := .mk (.var (.global "g" none)) aInt .lvalue default
def bA : Expr := .mk (.var (.global "b" none)) aBool .lvalue default
def one (t : QualType) : Expr := .mk (.intConst 1) t .rvalue default

/-- The node `n` of type `ty`, typed at `atom` (floats and volatile
lvalues admitted). -/
def node (ty : QualType) (n : ExprNode) (atom : Bool := true) : Bool := Typed.node' X ty n true false true atom

def allOrders : List MemOrder := [.relaxed, .consume, .acquire, .release, .acqRel, .seqCst]

/-- The orders of a load and a store (C17 7.17.7.2p2, 7.17.7.1p2). -/
theorem atom_orders : True := by
  run_tac do
    expectEq (parse ctxSrc).toOption.isSome true
    expectEq (allOrders.map fun o => node iInt (.atomicLoad gA o false))
      [true, true, true, false, false, true]
    expectEq (allOrders.map fun o => node voidQ (.atomicStore gA (one iInt) o false))
      [true, false, false, true, false, true]
    -- The exchange and the read-modify-write take every order.
    expectEq (allOrders.map fun o => node iInt (.atomicExchange gA (one iInt) o false)) (allOrders.map fun _ => true)
    expectEq (allOrders.map fun o => node iInt (.atomicRMW (.arith .add (.signed 32) iInt .usualArith .assign) gA
      (one iInt) true o)) (allOrders.map fun _ => true)
  trivial

/-- The results: a store's is `void` or the object's type; a load's,
exchange's and read-modify-write's the object's; a fence's `void`. -/
theorem atom_results : True := by
  run_tac do
    expectEq (node iInt (.atomicStore gA (one iInt) .seqCst false)) true
    expectEq (node sInt (.atomicStore gA (one iInt) .seqCst false)) false
    expectEq (node sInt (.atomicLoad gA .seqCst false)) false
    expectEq (node sInt (.atomicExchange gA (one iInt) .seqCst false)) false
    expectEq (node voidQ (.atomicStore gA (one sInt) .seqCst false)) false
    expectEq (node sInt (.atomicRMW (.arith .add (.signed 32) iInt .usualArith .assign) gA (one iInt) true .seqCst))
      false
    expectEq (node voidQ (.atomicFence .seqCst), node voidQ (.atomicSignalFence .seqCst)) (true, true)
    expectEq (node iInt (.atomicFence .seqCst), node iInt (.atomicSignalFence .seqCst)) (false, false)
  trivial

/-- The buffer forms, as raw nodes. -/
theorem atom_buffer_refused : True := by
  run_tac do
    expectEq (node iInt (.atomicLoad gA .seqCst true), node voidQ (.atomicStore gA (one iInt) .seqCst true),
      node iInt (.atomicExchange gA (one iInt) .seqCst true)) (false, false, false)
    expectEq (node iInt (.atomicRMW (.arith .add (.signed 32) iInt .usualArith .assign true) gA (one iInt) true .seqCst))
      false
  trivial

/-- A read-modify-write's computation type: at least as wide as the
object's type (not `short` for an `int`), an integer type other than
`_Bool`, of its arithmetic kind; its conversions those of
`Typed.atomConv`; its operator one of `+ - & | ^`; and the `_Bool`
object refused. -/
theorem atom_rmw_shape : True := by
  run_tac do
    let rmw (op : ArithOp) (k : ArithKind) (ct : QualType) (c₁ c₂ : ConvKind) (obj : Expr := gA) (ty : QualType := iInt) :=
      node ty (.atomicRMW (.arith op k ct c₁ c₂) obj (one ct) true .seqCst)
    -- Accepted: the compound assignment's and the fetch builtins' shapes.
    expectEq [rmw .add (.signed 32) iInt .usualArith .assign, rmw .sub (.signed 32) iInt .intPromotion .assign,
      rmw .bitXor (.unsigned 32) uInt .assign .assign, rmw .bitAnd (.signed 32) iInt .usualArith .assign,
      rmw .bitOr (.signed 32) iInt .usualArith .assign] [true, true, true, true, true]
    -- A narrower computation type.
    expectEq (rmw .add (.signed 16) sInt .usualArith .assign) false
    -- The conversions.
    expectEq [rmw .add (.signed 32) iInt .cast .assign, rmw .add (.signed 32) iInt .usualArith .cast,
      rmw .add (.signed 32) iInt .usualArith .usualArith, rmw .add (.signed 32) iInt .usualArith .toBool,
      rmw .add (.signed 32) iInt .toBool .assign] [false, false, false, false, false]
    -- The kind and the computation type.
    expectEq [rmw .add (.unsigned 32) iInt .usualArith .assign, rmw .add (.unsigned 8) bTy .usualArith .assign]
      [false, false]
    -- The operators with no locked instruction.
    expectEq [rmw .mul (.signed 32) iInt .usualArith .assign, rmw .shl (.signed 32) iInt .usualArith .assign,
      rmw .div (.signed 32) iInt .usualArith .assign] [false, false, false]
    -- A `_Bool` object.
    expectEq (rmw .add (.signed 32) iInt .usualArith .assign bA bTy) false
    -- GCC's nand.
    expectEq (node iInt (.atomicRMW (.nand (.unsigned 32) uInt .assign .assign) gA (one uInt) true .seqCst)) false
  trivial

/-- At `atom := false`, every arm refuses. -/
theorem atom_false_refused : True := by
  run_tac do
    expectEq [node iInt (.atomicLoad gA .seqCst false) false,
      node voidQ (.atomicStore gA (one iInt) .seqCst false) false,
      node iInt (.atomicExchange gA (one iInt) .seqCst false) false,
      node iInt (.atomicRMW (.arith .add (.signed 32) iInt .usualArith .assign) gA (one iInt) true .seqCst) false,
      node voidQ (.atomicFence .seqCst) false, node voidQ (.atomicSignalFence .seqCst) false]
      [false, false, false, false, false, false]
  trivial

end VerifiedCC.AtomTypedTests
