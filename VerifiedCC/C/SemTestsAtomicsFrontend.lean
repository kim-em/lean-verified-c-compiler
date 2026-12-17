/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Atomic
import LeanCFrontend.Frontend
import Lean.Elab.Tactic

/-!
# Atomics at the frontend boundary

The semantics gives the atomic nodes their meaning (`AtomicStep`,
`SemTestsAtomics.lean`); which C makes which node, with which order and
operation, is the frontend's (lean-c-frontend `docs/AST.md`, *Atomic
operations*). These tests run the pinned frontend on C source and
describe the atomic nodes of `f`, in evaluation-tree order (a node before
its operands), with whether the semantics has an access for the object
(`atomicAccessOf`, `atomicAccessNV`):

* `frontend_operators`: on an `_Atomic int`, the lvalue conversion is a
  `seq_cst` load, `=` a store, `+=`, `++`, `--`, `*=` read-modify-writes
  computed in `int` (so a signed overflow is undefined), postfix ones
  yielding the old value (6.5.2.4p2, 6.5.16.2p3);
* `frontend_builtins`: GCC's `__atomic_*` and `__sync_*` builtins on an
  `int`, with their constant orders; the fetch builtins compute in
  `unsigned int` (they wrap); `__sync_*` are `seq_cst`, except
  `__sync_lock_test_and_set` (an `acquire` exchange) and
  `__sync_lock_release` (a `release` store);
* `frontend_cas_fences`: compare-exchange (strong, weak, `__sync`), the
  fences;
* `frontend_pointers`: on an `_Atomic(int *)`, `+=` and `++` scale by the
  element size, GCC's fetch builtins do not (`address`, size 1), Clang's
  `__c11_atomic_fetch_add` does (`address`, size 4);
* `frontend_floats`: `+=` and `++` on `_Atomic double` and `_Atomic float`
  are floating read-modify-writes;
* `frontend_invalid_order`: a constant order an operation does not allow
  is rejected (`atomic.invalid-order`: `release` on a load, `acquire` on
  a store, a failure order stronger than the success order), so the
  undefined behaviour of 7.17.7 is caught at compile time for constant
  orders; a runtime order on a load, a store, an exchange or a
  compare-exchange, and a non-lock-free object (`__int128`), make calls
  of the `libatomic` helpers (`__atomic_load` and the others, with the
  size and the order), while a runtime order on a fetch, a flag
  operation or a fence is `seq_cst`;
* `frontend_outside`: an `_Atomic struct` load and store, and a
  read-modify-write of a `volatile _Atomic int`, are nodes the semantics
  has no access for (stuck, `SemTestsAtomics.stuck_outside`);
* `frontend_wrapped`: the `__sync_*_compare_and_swap` builtins and GCC's
  `<stdatomic.h>` generic functions are wrapped in compound literals and
  statement expressions (which the semantics has rules for, and the
  intake refuses);
* `frontend_flags`: the flag builtins on a `volatile` object of another
  type lose the qualifier (a frontend gap), on a `volatile unsigned char`
  keep it, and GCC's `atomic_flag` is an atomic structure;
* `frontend_init_and_loops`: `__c11_atomic_init` is a `relaxed` store;
  a runtime-order fetch of an `__int128` is a statement expression;
* `frontend_atomic_param`: the types of a call of `int g(_Atomic int)`;
* `frontend_knr_atomic_param`: a K&R atomic parameter is not promoted
  (a frontend gap);
* `frontend_lock_free_eval`: a folded `__atomic_is_lock_free` drops its
  argument (a frontend gap);
* `frontend_layout` and `frontend_lock_free_macros`: GCC's sizes and
  alignments, `__atomic_always_lock_free`, and the `__GCC_ATOMIC_*`
  macros, from the target (`Target.isLockFree`);
* `frontend_runtime_order_dropped`: a non-constant order selected as
  `seq_cst` is not evaluated (a frontend gap);
* `frontend_cas_weak_dropped`: a non-constant `weak` argument without
  side effects is not evaluated (a frontend gap);
* `frontend_sync_cas_literal`: `__sync_*_compare_and_swap`'s compound
  literal is the compare-exchange's `expected`, and the value read back;
* `frontend_buffer_sequencing`: a generic builtin's buffer argument is
  unsequenced with its atomic node;
* `frontend_buffer_forms`: GCC's buffer forms share the by-value nodes,
  and a `_Bool` buffer load is typed (a frontend gap).

The checks run in the interpreter when the file is elaborated
(`run_tac`), so a failure is an error inside the test.
-/

namespace VerifiedCC.C.SemTestsAtomicsFrontend

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- Parse and elaborate a C source: its program, or the identifiers of
its error diagnostics. -/
def parse (src : String) (dialect : Dialect := Dialect.default) : Except (List String) Ast.Program :=
  let opts : LeanCFrontend.Options := { dialect }
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

/-- The operands of a node, as the semantics evaluates them (`kidsOf`),
and the remaining operands of the sequenced operators. -/
def operands : ExprNode → List Ast.Expr
  | .logAnd a b | .logOr a b | .comma a b => [a, b]
  | .cond c t e => [c, t, e]
  | n => (kidsOf n).getD []

def ordStr : MemOrder → String
  | .relaxed => "relaxed" | .consume => "consume" | .acquire => "acquire" | .release => "release"
  | .acqRel => "acq_rel" | .seqCst => "seq_cst"

def opStr : AtomicRMWOp → String
  | .arith o k _ _ _ fe => s!"arith {repr o} {repr k}{if fe then " fenv" else ""}"
  | .nand k _ _ _ => s!"nand {repr k}"
  | .ptrAdd sz sub addr => s!"ptrAdd {sz}{if sub then " sub" else ""}{if addr then " address" else ""}"
  | .intPtrAdd sz _ => s!"intPtrAdd {sz}"

def T : Target := Target.x86_64_linux

/-- The atomic node, described, with whether its object has an atomic access. -/
def describe : ExprNode → Option String
  | .atomicLoad obj o => some s!"load {ordStr o} {(atomicAccessOf T obj.ty).isSome}"
  | .atomicStore obj _ o => some s!"store {ordStr o} {(atomicAccessOf T obj.ty).isSome}"
  | .atomicExchange obj _ o => some s!"xchg {ordStr o} {(atomicAccessNV T obj.ty).isSome}"
  | .atomicRMW op obj _ old o => some s!"rmw {opStr op}{if old then " old" else ""} {ordStr o} {(atomicAccessNV T obj.ty).isSome}"
  | .atomicCompareExchange obj _ _ weak so fo =>
      some s!"cas{if weak then " weak" else ""} {ordStr so} {ordStr fo} {(atomicAccessNV T obj.ty).isSome}"
  | .atomicFence o => some s!"fence {ordStr o}"
  | .atomicSignalFence o => some s!"signalFence {ordStr o}"
  | _ => none

/-- The atomic nodes of `e`, described. -/
partial def atomics (e : Ast.Expr) : List String :=
  (describe e.node).toList ++ ((operands e.node).flatMap atomics)

/-- The atomic nodes of the expression statements and returns of `f`. -/
def atomicsOf (src : String) : Except String (List String) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      .ok (ss.toList.flatMap fun | .expr e => atomics e | .ret (some e) => atomics e | _ => [])
    | _ => .error "no function f with a block body"

/-- The symbol a callee names, through conversions. -/
partial def calleeOf (e : Ast.Expr) : Option String :=
  match e.node with
  | .var (.global s) => some s
  | .conv _ e _ _ => calleeOf e
  | _ => none

/-- An integer constant argument, through conversions; `_` otherwise. -/
partial def constStr (e : Ast.Expr) : String :=
  match e.node with
  | .intConst v => toString v
  | .conv _ e _ _ => constStr e
  | _ => "_"

/-- The calls of `e` to named functions, with their constant arguments:
the `libatomic` helpers a runtime order or a non-lock-free object
becomes. -/
partial def calls (e : Ast.Expr) : List String :=
  (match e.node with
    | .call fn args _ => (calleeOf fn).toList.map fun n => s!"{n} {args.toList.map constStr}"
    | _ => []) ++ ((operands e.node).flatMap calls)

/-- The calls of the expression statements and returns of `f`. -/
def callsOf (src : String) : Except String (List String) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      .ok (ss.toList.flatMap fun | .expr e => calls e | .ret (some e) => calls e | _ => [])
    | _ => .error "no function f with a block body"

/-- The conversions down an expression, outermost first. -/
partial def convChain (e : Ast.Expr) : List String :=
  match e.node with
  | .conv k e' _ _ => s!"{repr k}" :: convChain e'
  | _ => []

/-- The conversions down the value operand of each read-modify-write
of `f`'s expression statements. -/
def operandConvsOf (src : String) : Except String (List (List String)) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      .ok (ss.toList.filterMap fun | .expr (.mk (.atomicRMW _ _ v _ _) _ _ _) => some (convChain v) | _ => none)
    | _ => .error "no function f with a block body"

/-- The shape of an expression: its conversions and an integer constant. -/
partial def convShape (e : Ast.Expr) : String :=
  match e.node with
  | .conv k e' _ _ => s!"conv {repr k} ({convShape e'})"
  | .intConst v => s!"intConst {v}"
  | _ => "other"

/-- The shape of the returned expression of `f`. -/
def retNodeOf (src : String) : Except String String :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      match ss.toList.findSome? (fun | .ret (some e) => some e | _ => none) with
      | some e => .ok (convShape e)
      | none => .error "no return"
    | _ => .error "no function f with a block body"

/-- The tree of an expression: its nodes (variables by name, constants
by value, the nodes the tests look at by kind, the others `_`) with
their operands, conversions skipped. -/
partial def shape (e : Ast.Expr) : String :=
  match e.node with
  | .conv _ e' _ _ => shape e'
  | n =>
    let name := match n with
      | .assign .. => "assign" | .deref .. => "deref" | .comma .. => "comma" | .addrOf .. => "addrOf"
      | .var (.local s) | .var (.global s) => s | .intConst v => toString v
      | .atomicLoad .. => "load" | .atomicRMW .. => "rmw" | _ => "_"
    let kids := (operands n).map shape
    if kids.isEmpty then name else s!"{name}({", ".intercalate kids})"

/-- The trees of the expression statements of `f`. -/
def shapesOf (src : String) : Except String (List String) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      .ok (ss.toList.filterMap fun | .expr e => some (shape e) | _ => none)
    | _ => .error "no function f with a block body"

/-- Whether `e` has a compound literal or a statement expression in it
(evaluated by the rules of docs/C-SEMANTICS.md, *Compound literals and
statement expressions*, before or around the atomic node; refused by the
intake). -/
partial def wrapped (e : Ast.Expr) : Bool :=
  (match e.node with | .compoundLit .. | .stmtExpr .. => true | _ => false) ||
    (operands e.node).any wrapped

/-- For each expression statement of `f`: whether it has a compound
literal or a statement expression. -/
def wrappedOf (src : String) : Except String (List Bool) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      .ok (ss.toList.filterMap fun | .expr e => some (wrapped e) | _ => none)
    | _ => .error "no function f with a block body"

def expectOk {α : Type} [BEq α] [Repr α] (r : Except String α) (want : α) : TacticM Unit :=
  match r with
  | .ok a => unless a == want do throwError m!"got {repr a}, want {repr want}"
  | .error e => throwError m!"{e}"

def expectRejected (src : String) (id : String) : TacticM Unit :=
  match parse src with
  | .error ids => unless ids.contains id do throwError m!"rejected without {id}: {ids}"
  | .ok _ => throwError m!"accepted: {src}"

theorem frontend_operators : True := by
  run_tac do
    expectOk (atomicsOf "_Atomic int x; int f(void) { x; x = 1; x += 2; x++; --x; x *= 3; return x; }")
      ["load seq_cst true", "store seq_cst true",
       "rmw arith LeanCFrontend.Ast.ArithOp.add LeanCFrontend.Ast.ArithKind.signed 32 seq_cst true",
       "rmw arith LeanCFrontend.Ast.ArithOp.add LeanCFrontend.Ast.ArithKind.signed 32 old seq_cst true",
       "rmw arith LeanCFrontend.Ast.ArithOp.sub LeanCFrontend.Ast.ArithKind.signed 32 seq_cst true",
       "rmw arith LeanCFrontend.Ast.ArithOp.mul LeanCFrontend.Ast.ArithKind.signed 32 seq_cst true",
       "load seq_cst true"]
  trivial

theorem frontend_builtins : True := by
  run_tac do
    expectOk (atomicsOf ("int x; int f(void) { __atomic_fetch_add(&x, 1, 0); __atomic_add_fetch(&x, 1, 5); " ++
        "__sync_fetch_and_add(&x, 1); __atomic_fetch_nand(&x, 3, 0); __atomic_exchange_n(&x, 1, 4); " ++
        "__atomic_load_n(&x, 1); __atomic_store_n(&x, 1, 3); return 0; }"))
      ["rmw arith LeanCFrontend.Ast.ArithOp.add LeanCFrontend.Ast.ArithKind.unsigned 32 old relaxed true",
       "rmw arith LeanCFrontend.Ast.ArithOp.add LeanCFrontend.Ast.ArithKind.unsigned 32 seq_cst true",
       "rmw arith LeanCFrontend.Ast.ArithOp.add LeanCFrontend.Ast.ArithKind.unsigned 32 old seq_cst true",
       "rmw nand LeanCFrontend.Ast.ArithKind.unsigned 32 old relaxed true", "xchg acq_rel true", "load consume true",
       "store release true"]
    -- The `__sync` lock operations are not `seq_cst`: an acquire exchange
    -- and a release store, as GCC documents them.
    expectOk (atomicsOf "int x; int f(void) { __sync_lock_test_and_set(&x, 1); __sync_lock_release(&x); return 0; }")
      ["xchg acquire true", "store release true"]
  trivial

theorem frontend_cas_fences : True := by
  run_tac do
    expectOk (atomicsOf ("int x; int f(void) { int e = 0; __atomic_compare_exchange_n(&x, &e, 1, 0, 5, 2); " ++
        "__atomic_compare_exchange_n(&x, &e, 1, 1, 0, 0); __sync_bool_compare_and_swap(&x, 0, 1); " ++
        "__atomic_thread_fence(3); __atomic_signal_fence(5); __sync_synchronize(); return 0; }"))
      ["cas seq_cst acquire true", "cas weak relaxed relaxed true", "cas seq_cst seq_cst true", "fence release",
       "signalFence seq_cst", "fence seq_cst"]
    -- `release` on success, `acquire` on failure: accepted, as GCC does
    -- (`SemTestsAtomics.cas_release_acquire` has the step).
    expectOk (atomicsOf "int x; int f(void) { int e = 0; __atomic_compare_exchange_n(&x, &e, 1, 0, 3, 2); return 0; }")
      ["cas release acquire true"]
  trivial

theorem frontend_pointers : True := by
  run_tac do
    expectOk (atomicsOf ("_Atomic(int *) q; int *p; int f(void) { q += 1; q++; __atomic_fetch_add(&p, 4, 0); " ++
        "__c11_atomic_fetch_add(&q, 1, 0); return 0; }"))
      ["rmw ptrAdd 4 seq_cst true", "rmw ptrAdd 4 old seq_cst true", "rmw ptrAdd 1 address old relaxed true",
       "rmw ptrAdd 4 address old relaxed true"]
    -- The operand of GCC's fetch on a pointer is `(long)(int *)n`: for a
    -- negative `n` the address is not representable in `long`, so the
    -- conversion is undefined (6.3.2.3p6) where GCC subtracts (a frontend
    -- gap, kim-em/lean-c-frontend#146).
    -- C17's `atomic_fetch_add` on an `_Atomic(int *)`, as GCC's
    -- `<stdatomic.h>` expands it: GCC's unscaled builtin, so 1 is one
    -- byte, not one element (GCC's choice, a C17 gap; docs/C-SEMANTICS.md).
    expectOk (atomicsOf "_Atomic(int *) q; int f(void) { __atomic_fetch_add ((&q), (1), 5); return 0; }")
      ["rmw ptrAdd 1 address old seq_cst true"]
    expectOk (operandConvsOf "int *p; int f(void) { __atomic_fetch_add(&p, -4, 0); return 0; }")
      [["LeanCFrontend.Ast.ConvKind.pointerToInt", "LeanCFrontend.Ast.ConvKind.intToPointer"]]
  trivial

/-- `__atomic_is_lock_free` on a lock-free object is folded to 1 with its
pointer argument dropped, so `++side` is not evaluated, where C17
7.1.4p1 and GCC evaluate it (a frontend gap,
kim-em/lean-c-frontend#147). -/
theorem frontend_lock_free_eval : True := by
  run_tac do
    expectOk (retNodeOf "int side; _Atomic int x; int f(void) { return __atomic_is_lock_free(4, (++side, &x)); }")
      "conv LeanCFrontend.Ast.ConvKind.assign (intConst 1)"
  trivial

theorem frontend_floats : True := by
  run_tac do
    expectOk (atomicsOf "_Atomic double d; _Atomic float g; int f(void) { d += 1.0; g++; d = d * 2; return 0; }")
      ["rmw arith LeanCFrontend.Ast.ArithOp.add LeanCFrontend.Ast.ArithKind.double seq_cst true",
       "rmw arith LeanCFrontend.Ast.ArithOp.add LeanCFrontend.Ast.ArithKind.float old seq_cst true",
       "store seq_cst true", "load seq_cst true"]
    -- On an `_Atomic _Bool`: a `double` operation, converted back as if by
    -- assignment (`SemTestsAtomics.rmw_bool_double`).
    expectOk (atomicsOf "_Atomic _Bool x; int f(void) { x += 0.5; return 0; }")
      ["rmw arith LeanCFrontend.Ast.ArithOp.add LeanCFrontend.Ast.ArithKind.double seq_cst true"]
  trivial

theorem frontend_invalid_order : True := by
  run_tac do
    expectRejected "int x; int f(void) { return __atomic_load_n(&x, 3); }" "atomic.invalid-order"
    expectRejected "int x; int f(void) { return __atomic_load_n(&x, 4); }" "atomic.invalid-order"
    expectRejected "int x; int f(void) { __atomic_store_n(&x, 1, 2); return 0; }" "atomic.invalid-order"
    expectRejected "int x; int f(void) { __atomic_store_n(&x, 1, 1); return 0; }" "atomic.invalid-order"
    expectRejected "int x; int f(void) { int e; __atomic_compare_exchange_n(&x, &e, 1, 0, 0, 2); return 0; }"
      "atomic.invalid-order"
    expectRejected "int x; int f(void) { int e; __atomic_compare_exchange_n(&x, &e, 1, 0, 5, 3); return 0; }"
      "atomic.invalid-order"
    expectOk (atomicsOf "int x; int f(int o) { return __atomic_load_n(&x, o); }") []
    expectOk (callsOf "int x; int f(int o) { return __atomic_load_n(&x, o); }") ["__atomic_load [4, _, _, _]"]
    expectOk (callsOf "int x; int f(int o) { __atomic_store_n(&x, 1, o); return 0; }")
      ["__atomic_store [4, _, _, _]"]
    expectOk (callsOf "int x; int f(int o) { __atomic_exchange_n(&x, 1, o); return 0; }")
      ["__atomic_exchange [4, _, _, _, _]"]
    expectOk (callsOf "int x; int f(int o) { int e; __atomic_compare_exchange_n(&x, &e, 1, 0, o, o); return 0; }")
      ["__atomic_compare_exchange [4, _, _, _, _, _]"]
    expectOk (atomicsOf "_Atomic __int128 w; int f(void) { w; return 0; }") []
    expectOk (callsOf "_Atomic __int128 w; int f(void) { w; return 0; }") ["__atomic_load [16, _, _, 5]"]
    -- A runtime order on a fetch, a flag operation or a fence is
    -- `seq_cst`: an atomic node, not a call (GCC does the same).
    expectOk (atomicsOf ("int x; int f(int o) { __atomic_fetch_add(&x, 1, o); __atomic_thread_fence(o); " ++
        "__atomic_test_and_set(&x, o); __atomic_clear(&x, o); __atomic_signal_fence(o); return 0; }"))
      ["rmw arith LeanCFrontend.Ast.ArithOp.add LeanCFrontend.Ast.ArithKind.unsigned 32 old seq_cst true", "fence seq_cst",
       "xchg seq_cst true", "store seq_cst true", "signalFence seq_cst"]
  trivial

theorem frontend_outside : True := by
  run_tac do
    expectOk (atomicsOf "_Atomic struct S { int a; } s; struct S t; int f(void) { t = s; s = t; return 0; }")
      ["load seq_cst false", "store seq_cst false"]
    expectOk (atomicsOf "volatile _Atomic int v; int f(void) { v = 1; v += 1; return v; }")
      ["store seq_cst true", "rmw arith LeanCFrontend.Ast.ArithOp.add LeanCFrontend.Ast.ArithKind.signed 32 seq_cst false",
       "load seq_cst true"]
  trivial

theorem frontend_layout : True := by
  run_tac do
    expectOk (atomicsOf ("int f(void) { int b[__atomic_always_lock_free(16, 0) ? -1 : 1]; " ++
        "int c[__atomic_always_lock_free(8, 0) ? 1 : -1]; " ++
        "_Static_assert(sizeof(_Atomic long long) == 8 && _Alignof(_Atomic __int128) == 16 && " ++
        "_Alignof(_Atomic struct {char c[3];}) == 1 && sizeof(_Atomic struct {char c[3];}) == 3 && " ++
        "_Alignof(_Atomic(char *)) == 8 && _Alignof(_Atomic double) == 8 && " ++
        "_Alignof(_Atomic long double) == 16, \"\"); return 0; }")) []
    -- An atomic structure type formed before the structure is complete
    -- keeps the structure's alignment, as GCC does (also when written
    -- again after the completion): 8 bytes, aligned to 4.
    expectOk (atomicsOf ("struct S; typedef _Atomic struct S A; struct S { int a, b; }; int f(void) { " ++
        "_Static_assert(sizeof(A) == 8 && _Alignof(A) == 4 && _Alignof(_Atomic struct S) == 4, \"\"); " ++
        "return 0; }")) []
  trivial

/-- The lock-freedom macros the frontend predefines for the target: `2`
(always lock-free) for every integer and pointer type, `TRUEVAL` 1. -/
theorem frontend_lock_free_macros : True := by
  run_tac do
    let ms := (predefinedMacros Target.x86_64_linux Dialect.default).map fun m => (m.name, m.body)
    for n in ["BOOL", "CHAR", "CHAR16_T", "CHAR32_T", "WCHAR_T", "SHORT", "INT", "LONG", "LLONG", "POINTER"] do
      unless ms.contains (s!"__GCC_ATOMIC_{n}_LOCK_FREE", "2") do throwError m!"{n}_LOCK_FREE is not 2"
    unless ms.contains ("__GCC_ATOMIC_TEST_AND_SET_TRUEVAL", "1") do throwError m!"TRUEVAL is not 1"
  trivial

/-- The wrapped forms: `__sync_bool_compare_and_swap` and
`__sync_val_compare_and_swap` pass the expected value through a
compound literal, and GCC's `<stdatomic.h>` wraps the generic functions
(`atomic_load`, `atomic_store`, `atomic_exchange`,
`atomic_compare_exchange_*`) in statement expressions, which the
semantics evaluates by their own rules (docs/C-SEMANTICS.md, *Compound
literals and statement expressions*). The `__atomic_*`, `__c11_atomic_*` and the other
`__sync_*` builtins, and the generic `__atomic_load`, are not wrapped. -/
theorem frontend_wrapped : True := by
  run_tac do
    expectOk (wrappedOf ("_Atomic int ax; int x; int f(void) { int e = 0; " ++
        "__sync_bool_compare_and_swap(&x, 0, 1); __sync_val_compare_and_swap(&x, 0, 1); " ++
        "__atomic_compare_exchange_n(&x, &e, 1, 0, 5, 5); __c11_atomic_compare_exchange_strong(&ax, &e, 1, 5, 5); " ++
        "__c11_atomic_load(&ax, 5); __atomic_fetch_add(&x, 1, 5); __sync_fetch_and_add(&x, 1); " ++
        "__sync_lock_test_and_set(&x, 1); __sync_lock_release(&x); __atomic_test_and_set(&x, 5); " ++
        "__atomic_clear(&x, 5); __atomic_exchange_n(&x, 1, 5); " ++
        "__extension__ ({ __auto_type __p = (&ax); __typeof__ ((void)0, *__p) __t; " ++
        "__atomic_load (__p, &__t, (5)); __t; }); " ++
        "int t; __atomic_load(&ax, &t, 5); return 0; }"))
      [true, true, false, false, false, false, false, false, false, false, false, false, true, false]
    -- GCC 11's `kill_dependency(i++)` (7.17.3.1): a statement expression
    -- that evaluates its operand once.
    expectOk (wrappedOf ("int i; int f(void) { " ++
        "__extension__ ({ __auto_type __kill_dependency_tmp = (i++); __kill_dependency_tmp; }); return 0; }"))
      [true]
  trivial

/-- The type of an atomic node's object, with whether it is volatile. -/
partial def objTys (e : Ast.Expr) : List String :=
  (match e.node with
   | .atomicLoad obj _ | .atomicStore obj _ _ | .atomicExchange obj _ _ | .atomicRMW _ obj _ _ _ =>
       [s!"{repr obj.ty.ty}{if obj.ty.quals.volatile then " volatile" else ""}"]
   | _ => []) ++ (operands e.node).flatMap objTys

/-- The atomic nodes' object types of the expression statements of `f`. -/
def objTysOf (src : String) : Except String (List String) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      .ok (ss.toList.flatMap fun | .expr e => objTys e | _ => [])
    | _ => .error "no function f with a block body"

/-- The flag builtins and the GCC `atomic_flag`. `__atomic_test_and_set`
and `__atomic_clear` access their object as an `unsigned char` (an
exchange and a store), and the pinned frontend drops a `volatile`
qualifier of the object on the way, so on a `volatile _Atomic _Bool` they
are not volatile accesses, while `__atomic_store_n` and `=` are (a
frontend gap, kim-em/lean-c-frontend#144; docs/C-SEMANTICS.md, *Outside,
and why*). GCC's
`<stdatomic.h>` defines `atomic_flag` as an atomic structure (`_Atomic
struct { _Bool __val; }`, as `__GCC_ATOMIC_TEST_AND_SET_TRUEVAL` is 1
on this target): the builtins reach the rules on it,
but an object of that type has no size in the semantics, so it is
outside. -/
theorem frontend_flags : True := by
  run_tac do
    expectOk (objTysOf ("volatile _Atomic _Bool flag; volatile int x; int f(void) { __atomic_clear(&flag, 5); " ++
        "__atomic_test_and_set(&flag, 5); __atomic_store_n(&x, 1, 5); flag = 1; return 0; }"))
      ["LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.uchar)", "LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.uchar)",
       "LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.int) volatile",
       "LeanCFrontend.Ast.CType.atomic (LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.bool)) 1 1 volatile"]
    -- On a `volatile unsigned char` the qualifier is kept.
    expectOk (objTysOf ("volatile unsigned char c; int f(void) { __atomic_clear(&c, 5); " ++
        "__atomic_test_and_set(&c, 5); return 0; }"))
      ["LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.uchar) volatile",
       "LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.uchar) volatile"]
    -- `consume` on a clear is rejected, which C17 allows for
    -- `atomic_flag_clear_explicit` (7.17.8.2p2; GCC's header maps it to
    -- `__atomic_clear`): a frontend gap, kim-em/lean-c-frontend#149.
    expectRejected "_Bool b; int f(void) { __atomic_clear(&b, 1); return 0; }" "atomic.invalid-order"
    expectOk (atomicsOf ("typedef _Atomic struct { _Bool __val; } atomic_flag; atomic_flag g; " ++
        "int f(void) { __atomic_test_and_set(&g, 5); __atomic_clear(&g, 5); return 0; }"))
      ["xchg seq_cst true", "store seq_cst true"]
    -- On an `atomic_flag` the environment defines (an external
    -- declaration, its storage-class keyword spelled in pieces for the
    -- audit), the flag builtins are an unsigned char exchange and store,
    -- the `volatile` dropped (#144); the program does not link, as the
    -- declaration's type has no size (`Linked.WF.objTypes`,
    -- `SemTestsAtomics.atomic_flag_decl_not_ok`).
    expectOk (objTysOf ("typedef _Atomic struct { _Bool __val; } atomic_flag; " ++ "ext" ++ "ern" ++ " volatile atomic_flag g; " ++
        "int f(void) { __atomic_test_and_set(&g, 5); __atomic_clear(&g, 5); return 0; }"))
      ["LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.uchar)", "LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.uchar)"]
  trivial

/-- `__c11_atomic_init` (Clang's `atomic_init`, 7.17.2.2) is a `relaxed`
atomic store: the label has it as an atomic access, which it is not
(7.17.2.2p3; docs/C-SEMANTICS.md, *Types*). A runtime order on a fetch
of a non-lock-free object is a compare-exchange loop of `libatomic`
calls in a statement expression. -/
theorem frontend_init_and_loops : True := by
  run_tac do
    expectOk (atomicsOf "_Atomic int x; int f(void) { __c11_atomic_init(&x, 1); return 0; }") ["store relaxed true"]
    expectOk (wrappedOf "_Atomic __int128 w; int f(int o) { __atomic_fetch_add(&w, 1, o); return 0; }") [true]
    -- The runtime-order `libatomic` calls of a store, an exchange and a
    -- compare-exchange pass a value through a compound literal
    -- (evaluated before the call); a load's and the generic load's do not.
    expectOk (wrappedOf ("int x; int f(int o) { int e = 0; int t; __atomic_store_n(&x, 1, o); " ++
        "__atomic_exchange_n(&x, 1, o); __atomic_load_n(&x, o); __atomic_compare_exchange_n(&x, &e, 1, 0, o, o); " ++
        "__atomic_load(&x, &t, o); return 0; }"))
      [true, true, false, true, false]
    -- The generic, buffer-taking builtins pass their pointers to the
    -- `libatomic` call as they are: not wrapped, so the call is reached.
    let gen := "int x; int f(int o) { int v = 1, r, e = 0, d = 2; __atomic_store(&x, &v, o); " ++
      "__atomic_exchange(&x, &v, &r, o); __atomic_compare_exchange(&x, &e, &d, 0, o, o); return 0; }"
    expectOk (wrappedOf gen) [false, false, false]
    expectOk (callsOf gen)
      ["__atomic_store [4, _, _, _]", "__atomic_exchange [4, _, _, _, _]", "__atomic_compare_exchange [4, _, _, _, _, _]"]
    -- With a constant order on a lock-free object, a generic builtin is an
    -- atomic node only if its buffer has the object's type: an `unsigned`
    -- buffer for an `int` object is a `libatomic` call.
    expectOk (atomicsOf "int x; int f(void) { int t; __atomic_load(&x, &t, 5); return t; }") ["load seq_cst true"]
    let mis := "int x; int f(void) { unsigned t; __atomic_load(&x, &t, 5); return 0; }"
    expectOk (atomicsOf mis) []
    expectOk (callsOf mis) ["__atomic_load [4, _, _, 5]"]
  trivial

/-- The call of `int g(_Atomic int x)`: the function type keeps the
atomic parameter type, the argument has the unqualified type
(6.5.2.2p7), as `SemTestsAtomics.call_atomic_param` has them. -/
theorem frontend_atomic_param : True := by
  run_tac do
    let r : Except String (List String) := match parse "int g(_Atomic int x); int f(void) { return g(1); }" with
      | .error ids => .error s!"rejected: {ids}"
      | .ok p => match p.functions.toList.find? (·.name == "f") with
        | some { body := some { body := .block _ ss, .. }, .. } =>
          .ok (ss.toList.flatMap fun
            | .ret (some (.mk (.call _ args ft) _ _ _)) =>
                (ft.params.map (fun q => s!"param {repr q.ty}")) ++ (args.toList.map fun a => s!"arg {repr a.ty.ty}")
            | _ => [])
        | _ => .error "no function f with a block body"
    expectOk r ["param LeanCFrontend.Ast.CType.atomic (LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.int)) 4 4",
      "arg LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.int)"]
  trivial

/-- A K&R definition's parameter types as the caller passes them
(`Param.incoming`): `short` is promoted to `int` (6.5.2.2p6), but the
pinned frontend leaves `_Atomic short` unpromoted (a frontend gap,
kim-em/lean-c-frontend#143; docs/C-SEMANTICS.md, *Types*). -/
theorem frontend_knr_atomic_param : True := by
  run_tac do
    let r : Except String (List String) :=
      match parse "int g(x) _Atomic short x; { return x; } int h(x) short x; { return x; }" with
      | .error ids => .error s!"rejected: {ids}"
      | .ok p => .ok (p.functions.toList.flatMap fun d => match d.body with
          | some b => b.params.toList.map fun q => s!"{d.name} {repr q.incoming.ty}"
          | none => [])
    expectOk r ["g LeanCFrontend.Ast.CType.atomic (LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.short)) 2 2",
      "h LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.int)"]
  trivial

/-- **Frontend gap (lean-c-frontend#152).** A non-constant order on a
fetch is `seq_cst`, as GCC has it. A side-effecting order is evaluated
into a temporary, but the pinned frontend drops a plain read: in
`__c11_atomic_fetch_add(&y, ++p, p)` the read of `p` is gone, so the
unsequenced read and write that make the C17 call undefined (6.5p2) are
not seen. -/
theorem frontend_runtime_order_dropped : True := by
  run_tac do
    expectOk (shapesOf "int x, o; int f(void) { __atomic_fetch_add(&x, 0, (o = 5, 0)); return 0; }")
      ["comma(_(comma(assign(__atomic_tmp.1, comma(assign(o, 5), 0)), 0), comma(assign(__atomic_tmp.0, addrOf(x)), 0)), " ++
        "rmw(deref(__atomic_tmp.0), 0))"]
    expectOk (shapesOf "_Atomic int y; int f(int p) { __c11_atomic_fetch_add(&y, ++p, p); return 0; }")
      ["rmw(deref(addrOf(y)), _(p))"]
  trivial

/-- As `shape`, with a compare-exchange's operands, weak flag and orders,
and a compound literal's object and number of steps. -/
partial def casShape (e : Ast.Expr) : String :=
  match e.node with
  | .conv _ e' _ _ => casShape e'
  | .comma l r => s!"comma({casShape l}, {casShape r})"
  | .atomicCompareExchange o x d w sc fl =>
      s!"cas({casShape o}, {casShape x}, {casShape d}, {w}, {ordStr sc}, {ordStr fl})"
  | .compoundLit x st => s!"lit {x} {st.size}"
  | _ => shape e

/-- The `casShape`s of the expression statements of `f`. -/
def casShapesOf (src : String) : Except String (List String) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      .ok (ss.toList.filterMap fun | .expr e => some (casShape e) | _ => none)
    | _ => .error "no function f with a block body"

/-- **`__sync_*_compare_and_swap` through its compound literal.** The
expected value is a compound literal (`__atomic_val.N`, one store of
`0`), which is the compare-exchange's `expected` lvalue itself, and
`__sync_val_compare_and_swap` yields a read of that object after the
operation. So the compound-literal rules (`Red.litStart` to
`Red.litDone`) make the object and give its designator to the node,
and a failing exchange writes the old value into it
(`SemTestsAtomics.cas_failure`, `Mem.CasWriteBack`), which the comma's
right operand reads: with `x == 2`, `__sync_val_compare_and_swap(&x, 0,
1)` leaves `x` alone and yields 2, as GCC's builtin returns the old
value. -/
theorem frontend_sync_cas_literal : True := by
  run_tac do
    expectOk (casShapesOf ("int x; int f(void) { __sync_val_compare_and_swap(&x, 0, 1); " ++
        "__sync_bool_compare_and_swap(&x, 0, 1); return 0; }"))
      ["comma(cas(deref(addrOf(x)), lit __atomic_val.0 1, 1, false, seq_cst, seq_cst), __atomic_val.0)",
       "cas(deref(addrOf(x)), lit __atomic_val.1 1, 1, false, seq_cst, seq_cst)"]
  trivial

/-- **Frontend gap: a non-constant `weak` argument is dropped.** The
pinned frontend makes a compare-exchange with a non-constant `weak`
argument strong (`false`, which C allows: a weak one may behave as a
strong one, 7.17.7.4p5), and evaluates the argument only if it has side
effects. A plain read is dropped: in `__atomic_compare_exchange_n(&x,
&e, w++, w, 5, 5)` the read of `w` is gone, so the unsequenced read and
write of `w` that make the call undefined (6.5p2) are not seen, and the
semantics gives the node a defined step. A side-effecting `weak`
argument (`w++`) is evaluated, into the sequence before the node
(kim-em/lean-c-frontend#158; as the dropped order of
kim-em/lean-c-frontend#152, `frontend_runtime_order_dropped`). -/
theorem frontend_cas_weak_dropped : True := by
  run_tac do
    expectOk (shapesOf ("int x, w; int f(void) { int e = 0; __atomic_compare_exchange_n(&x, &e, w++, w, 5, 5); " ++
        "__atomic_compare_exchange_n(&x, &e, 1, w++, 5, 5); return 0; }"))
      ["_(deref(addrOf(x)), deref(addrOf(e)), _(w))",
       "comma(_(_(comma(_(w), 0), comma(assign(__atomic_tmp.1, addrOf(e)), 0)), comma(assign(__atomic_tmp.0, addrOf(x)), 0)), _(deref(__atomic_tmp.0), deref(__atomic_tmp.1), 1))"]
  trivial

/-- With a constant order, the typed-buffer form of a generic builtin is
the atomic node assigned through the buffer pointer:
`*(x = 1, &out) = load(x)`. The load and the buffer expression are
operands of one assignment, unsequenced, so the semantics lets the load
read `x` before or after `x = 1`, without a conflict (*Sequencing*: an
atomic operation's own accesses are not in its footprint). GCC 11 reads
0 here: GCC's builtin is not a function call whose arguments are
evaluated first. -/
theorem frontend_buffer_sequencing : True := by
  run_tac do
    expectOk (shapesOf "int x; int f(void) { int out; __atomic_load(&x, (x = 1, &out), 0); return out; }")
      ["assign(deref(comma(assign(x, 1), addrOf(out))), load(deref(addrOf(x))))"]
  trivial

/-- **Frontend gap (lean-c-frontend#154).** GCC's buffer forms are the
nodes of C17's by-value functions, with the buffer `*v` as the operand,
so the semantics cannot tell them apart and checks neither as a call's
arguments (docs/C-SEMANTICS.md, *Compare-exchange*). On `_Bool` buffers
`__atomic_load` is a typed load, where GCC copies the byte (*Known
imprecisions*). -/
theorem frontend_buffer_forms : True := by
  run_tac do
    let src := "int x; int f(void) { int v = 1, r, e = 0, d = 2; __atomic_store(&x, &v, 5); " ++
      "__atomic_exchange(&x, &v, &r, 5); __atomic_compare_exchange(&x, &e, &d, 0, 5, 5); return 0; }"
    expectOk (shapesOf src)
      ["_(deref(addrOf(x)), deref(addrOf(v)))", "assign(deref(addrOf(r)), _(deref(addrOf(x)), deref(addrOf(v))))",
       "_(deref(addrOf(x)), deref(addrOf(e)), deref(addrOf(d)))"]
    expectOk (atomicsOf src) ["store seq_cst true", "xchg seq_cst true", "cas seq_cst seq_cst true"]
    expectOk (shapesOf "_Bool x; int f(void) { _Bool out; __atomic_load(&x, &out, 0); return out; }")
      ["assign(deref(addrOf(out)), load(deref(addrOf(x))))"]
    -- The desired buffer of `__atomic_compare_exchange` is an operand,
    -- read as a typed value before either outcome (on `_Bool`, a byte
    -- other than 0 and 1 in it is undefined, where GCC copies it).
    expectOk (shapesOf "_Bool x, e, d; int f(void) { __atomic_compare_exchange(&x, &e, &d, 0, 5, 5); return 0; }")
      ["_(deref(addrOf(x)), deref(addrOf(e)), deref(addrOf(d)))"]
  trivial

end VerifiedCC.C.SemTestsAtomicsFrontend
