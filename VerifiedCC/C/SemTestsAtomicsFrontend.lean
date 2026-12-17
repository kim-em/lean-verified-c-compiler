/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Atomic
import LeanCFrontend.Frontend
import VerifiedCCSpec.Frontend.Slice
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
* `frontend_flags`: the flag builtins keep a `volatile` qualifier of
  their object, and GCC's `atomic_flag` is an atomic structure;
* `frontend_init_and_loops`: `__c11_atomic_init` is a `relaxed` store;
  a runtime-order fetch of an `__int128` is a statement expression;
* `frontend_atomic_param`: the types of a call of `int g(_Atomic int)`;
* `frontend_knr_atomic_param`: a K&R atomic parameter's base is promoted;
* `frontend_lock_free_eval`: a folded `__atomic_is_lock_free` evaluates
  a side-effecting argument where GCC does (`(++side, &x)`, not `p++`);
* `frontend_layout` and `frontend_lock_free_macros`: GCC's sizes and
  alignments, `__atomic_always_lock_free`, and the `__GCC_ATOMIC_*`
  macros, from the target (`Target.isLockFree`);
* `frontend_runtime_order_evaluated`: a non-constant order selected as
  `seq_cst` is evaluated;
* `frontend_cas_weak_evaluated`: a non-constant `weak` argument of
  `__atomic_compare_exchange_n`, or of the generic builtin at a size of
  1, 2, 4, 8 or 16 bytes, is evaluated (GCC's unsized `libatomic` call,
  at another size, drops it);
* `frontend_sync_cas_literal`: `__sync_*_compare_and_swap`'s compound
  literal is the compare-exchange's `expected`, and
  `__sync_val_compare_and_swap` is a write-back form;
* `frontend_buffer_sequencing`: a generic builtin's buffer argument is
  unsequenced with its atomic node;
* `frontend_buffer_forms`: GCC's buffer forms that the frontend
  elaborates as atomic nodes (lock-free, constant order, matching
  buffer type) have `buffer` set, which the semantics has no rule for
  yet; a runtime order or a mismatched buffer is a `libatomic` call.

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

/-- The ids of the warnings the frontend gives `src`. -/
def warningsOf (src : String) : List String :=
  let opts : LeanCFrontend.Options := { dialect := Dialect.default }
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  let (_, ds') := Elab.elaborate opts sys tu
  ((ds ++ ds').filter (·.severity == .warning)).toList.map (·.id)

/-- The operands of a node, as the semantics evaluates them (`kidsOf`),
and the remaining operands of the sequenced operators, and of the buffer
forms of the atomic nodes, which have no rule (`kidsOf` has none for
them; docs/C-SEMANTICS.md, *Atomic operations*). -/
def operands : ExprNode → List Ast.Expr
  | .logAnd a b | .logOr a b | .comma a b => [a, b]
  | .cond c t e => [c, t, e]
  | .atomicLoad x _ true => [x]
  | .atomicStore x v _ true | .atomicExchange x v _ true => [x, v]
  | .atomicCompareExchange x e d _ _ _ true _ | .atomicCompareExchange x e d _ _ _ _ true => [x, e, d]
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

/-- ` buffer` for a buffer form (GCC's generic builtins, which copy bytes). -/
def bufStr (b : Bool) : String := if b then " buffer" else ""

/-- The atomic node, described, with whether its object has an atomic access
(and ` buffer` for a buffer form, ` writeBack` for `__sync_val_compare_and_swap`). -/
def describe : ExprNode → Option String
  | .atomicLoad obj o b => some s!"load {ordStr o} {(atomicAccessOf T obj.ty).isSome}{bufStr b}"
  | .atomicStore obj _ o b => some s!"store {ordStr o} {(atomicAccessOf T obj.ty).isSome}{bufStr b}"
  | .atomicExchange obj _ o b => some s!"xchg {ordStr o} {(atomicAccessOf T obj.ty).isSome}{bufStr b}"
  | .atomicRMW op obj _ old o => some s!"rmw {opStr op}{if old then " old" else ""} {ordStr o} {(atomicAccessNV T obj.ty).isSome}"
  | .atomicCompareExchange obj _ _ weak so fo b wb =>
      some s!"cas{if weak then " weak" else ""} {ordStr so} {ordStr fo} {(atomicAccessNV T obj.ty).isSome}{bufStr b}{if wb then " writeBack" else ""}"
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

/-- The shape of an expression: its conversions and an integer constant. -/
partial def convShape (e : Ast.Expr) : String :=
  match e.node with
  | .conv k e' _ _ => s!"conv {repr k} ({convShape e'})"
  | .intConst v => s!"intConst {v}"
  | _ => "other"

/-- The conversions down an expression, outermost first, each with the
type it converts to, then the operand they convert, with its type. -/
partial def convChain (e : Ast.Expr) : List String :=
  match e.node with
  | .conv k e' _ _ => s!"{repr k} to {repr e.ty.ty}" :: convChain e'
  | .unary _ _ x => [s!"unary {repr e.ty.ty} of {convShape x}"]
  | _ => [s!"{convShape e} : {repr e.ty.ty}"]

/-- The conversions down the value operand of each read-modify-write
of `f`'s expression statements. -/
def operandConvsOf (src : String) : Except String (List (List String)) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      .ok (ss.toList.filterMap fun | .expr (.mk (.atomicRMW _ _ v _ _) _ _ _) => some (convChain v) | _ => none)
    | _ => .error "no function f with a block body"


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
their operands: an lvalue conversion as `rd(...)`, the other conversions
skipped. -/
partial def shape (e : Ast.Expr) : String :=
  match e.node with
  | .conv .lvalue e' _ _ => s!"rd({shape e'})"
  | .conv _ e' _ _ => shape e'
  | n =>
    let name := match n with
      | .incDec pre inc .. => s!"{if pre then "pre" else "post"}{if inc then "inc" else "dec"}"
      | .unary .. => "unary"
      | .assign .. => "assign" | .deref .. => "deref" | .comma .. => "comma" | .addrOf .. => "addrOf"
      | .var (.local s) | .var (.global s) => s | .intConst v => toString v
      | .atomicLoad _ _ false => "load" | .atomicRMW .. => "rmw"
      | .atomicLoad _ _ true => "loadBuffer" | .atomicStore _ _ _ true => "storeBuffer"
      | .atomicExchange _ _ _ true => "xchgBuffer" | .atomicCompareExchange _ _ _ _ _ _ true _ => "casBuffer"
      | .atomicCompareExchange _ _ _ _ _ _ _ true => "casWriteBack" | _ => "_"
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
    -- The operand of GCC's fetch on a pointer converts to `size_t`
    -- directly (a cast), so a negative `n` is no pointer converted to
    -- `long` (6.3.2.3p6; kim-em/lean-c-frontend#146, fixed in 83f9764).
    -- C17's `atomic_fetch_add` on an `_Atomic(int *)`, as GCC's
    -- `<stdatomic.h>` expands it: GCC's unscaled builtin, so 1 is one
    -- byte, not one element (GCC's choice, a C17 gap; docs/C-SEMANTICS.md).
    expectOk (atomicsOf "_Atomic(int *) q; int f(void) { __atomic_fetch_add ((&q), (1), 5); return 0; }")
      ["rmw ptrAdd 1 address old seq_cst true"]
    expectOk (operandConvsOf "int *p; int f(void) { __atomic_fetch_add(&p, -4, 0); return 0; }")
      [["LeanCFrontend.Ast.ConvKind.cast to LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.ulong)",
        "unary LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.int) of intConst 4"]]
  trivial

/-- The `shape` of the expression `f` returns. -/
def retShapeOf (src : String) : Except String String :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      match ss.toList.findSome? (fun | .ret (some e) => some e | _ => none) with
      | some e => .ok (shape e)
      | none => .error "no return"
    | _ => .error "no function f with a block body"

/-- `__atomic_is_lock_free` on a lock-free object is folded to 1, as
`((void)p, 1)` when its pointer argument has side effects that GCC
evaluates (the frontend's `lockFreeEvaluated`), so `++side` of
`(++side, &x)` is evaluated, as GCC 11 has it (kim-em/lean-c-frontend#147,
fixed in 83f9764). GCC, and the frontend after it, does not evaluate
every such argument: `__atomic_is_lock_free(4, p++)` folds to 1 with no
increment. C17 7.1.4p1 would have the generic `atomic_is_lock_free`
(7.17.5.1) evaluate its argument always, but GCC's `<stdatomic.h>`
defines it as this builtin, so the two cannot be told apart. -/
theorem frontend_lock_free_eval : True := by
  run_tac do
    expectOk (retNodeOf "int side; _Atomic int x; int f(void) { return __atomic_is_lock_free(4, (++side, &x)); }")
      "conv LeanCFrontend.Ast.ConvKind.assign (other)"
    expectOk (retShapeOf "int side; _Atomic int x; int f(void) { return __atomic_is_lock_free(4, (++side, &x)); }")
      "comma(comma(preinc(side), addrOf(x)), 1)"
    expectOk (retShapeOf "int *p; int f(void) { return __atomic_is_lock_free(4, p++); }") "1"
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
   | .atomicLoad obj _ _ | .atomicStore obj _ _ _ | .atomicExchange obj _ _ _ | .atomicRMW _ obj _ _ _ =>
       [s!"{repr obj.ty.ty}{if obj.ty.quals.volatile then " volatile" else ""}"]
   | _ => []) ++ (operands e.node).flatMap objTys

/-- The incoming types of `f`'s parameters. -/
def incomingOf (src : String) : Except String (List String) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some b, .. } => .ok (b.params.toList.map fun pa => toString (repr pa.incoming.ty))
    | _ => .error "no function f with a body"

/-- **A K&R `_Atomic _Bool` parameter's incoming type is `_Atomic int`**
(lean-c-frontend#143: the base promoted, 6.5.2.2p6, `_Atomic` kept),
which `entryVal` converts from (`SemTestsAtomics.knr_atomic_bool_bind_atomic_incoming`). -/
theorem frontend_knr_atomic_incoming : True := by
  run_tac do
    expectOk (incomingOf "int f(b) _Atomic _Bool b; { return b; }")
      ["LeanCFrontend.Ast.CType.atomic (LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.int)) 4 4"]
  trivial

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
exchange and a store) that keeps a `volatile` qualifier of the object, so
on a `volatile _Atomic _Bool` they are volatile accesses, as
`__atomic_store_n` and `=` are (kim-em/lean-c-frontend#144, fixed in
83f9764). GCC's
`<stdatomic.h>` defines `atomic_flag` as an atomic structure (`_Atomic
struct { _Bool __val; }`, as `__GCC_ATOMIC_TEST_AND_SET_TRUEVAL` is 1
on this target): the builtins access it through a `volatile unsigned
char` (lean-c-frontend#177), a store and an exchange the rules have
volatile accesses for (`AtomicVolStep.store`, `AtomicVolStep.exchange`);
an object of that type has no size in the semantics anyway, so it is
outside. -/
theorem frontend_flags : True := by
  run_tac do
    expectOk (objTysOf ("volatile _Atomic _Bool flag; volatile int x; int f(void) { __atomic_clear(&flag, 5); " ++
        "__atomic_test_and_set(&flag, 5); __atomic_store_n(&x, 1, 5); flag = 1; return 0; }"))
      ["LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.uchar) volatile",
       "LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.uchar) volatile",
       "LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.int) volatile",
       "LeanCFrontend.Ast.CType.atomic (LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.bool)) 1 1 volatile"]
    -- On a `volatile unsigned char` the qualifier is kept.
    expectOk (objTysOf ("volatile unsigned char c; int f(void) { __atomic_clear(&c, 5); " ++
        "__atomic_test_and_set(&c, 5); return 0; }"))
      ["LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.uchar) volatile",
       "LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.uchar) volatile"]
    -- `consume` on a clear of an `atomic_flag`, which C17 allows for
    -- `atomic_flag_clear_explicit` (7.17.8.2p2; GCC's header maps it to
    -- `__atomic_clear`), is a `seq_cst` store with a warning, as GCC has it
    -- (kim-em/lean-c-frontend#149, fixed in 83f9764). The frontend takes
    -- any object of a structure type for a flag here, so a direct
    -- `__atomic_clear(&s, 1)` with `struct S { unsigned char c; } s` takes
    -- the same path; on a scalar (`_Bool`, `unsigned char`) `consume` is a
    -- frontend error, where GCC warns and emits the clear.
    expectOk (atomicsOf ("typedef _Atomic struct { _Bool __val; } atomic_flag; atomic_flag g; " ++
        "int f(void) { __atomic_clear(&g, 1); return 0; }")) ["store seq_cst true"]
    unless warningsOf ("typedef _Atomic struct { _Bool __val; } atomic_flag; atomic_flag g; " ++
        "int f(void) { __atomic_clear(&g, 1); return 0; }") == ["atomic.clear-consume"] do
      throwError "the clear of an atomic_flag with consume gives no atomic.clear-consume warning"
    expectRejected "_Bool b; int f(void) { __atomic_clear(&b, 1); return 0; }" "atomic.invalid-order"
    expectOk (atomicsOf ("typedef _Atomic struct { _Bool __val; } atomic_flag; atomic_flag g; " ++
        "int f(void) { __atomic_test_and_set(&g, 5); __atomic_clear(&g, 5); return 0; }"))
      ["xchg seq_cst true", "store seq_cst true"]
    -- On an `atomic_flag` the environment defines (an external
    -- declaration, its storage-class keyword spelled in pieces for the
    -- audit), the flag builtins are a `volatile unsigned char` exchange
    -- and store (an `atomic_flag` access is volatile, as the standard
    -- operations take a `volatile atomic_flag *`, lean-c-frontend#177); the program does not link, as the
    -- declaration's type has no size (`Linked.WF.objTypes`,
    -- `SemTestsAtomics.atomic_flag_decl_not_ok`).
    expectOk (objTysOf ("typedef _Atomic struct { _Bool __val; } atomic_flag; " ++ "ext" ++ "ern" ++ " volatile atomic_flag g; " ++
        "int f(void) { __atomic_test_and_set(&g, 5); __atomic_clear(&g, 5); return 0; }"))
      ["LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.uchar) volatile",
       "LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.uchar) volatile"]
  trivial

/-- `__atomic_test_and_set` on a plain `unsigned char x`: through `&x` a
non-volatile byte exchange, and through `(void *)&x` a volatile one (a
`void *` may hide a volatile flag, lean-c-frontend#177; GCC's builtin
takes a `volatile void *`). Both step (`SemTestsAtomics.tas_plain_steps`,
`tas_void_steps`). -/
theorem frontend_test_and_set_void : True := by
  run_tac do
    expectOk (objTysOf "unsigned char x; int f(void) { __atomic_test_and_set((void *)&x, 0); return 0; }")
      ["LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.uchar) volatile"]
    expectOk (objTysOf "unsigned char x; int f(void) { __atomic_test_and_set(&x, 0); return 0; }")
      ["LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.uchar)"]
    expectOk (atomicsOf "unsigned char x; int f(void) { __atomic_test_and_set((void *)&x, 0); return 0; }")
      ["xchg relaxed true"]
    -- The builtin's value is the old byte converted to `_Bool`
    -- (`conv .toBool` of the exchange, as for C17 7.17.8.1p3's
    -- `atomic_flag_test_and_set`), the exchange storing 1.
    let .ok p := parse "unsigned char x; _Bool f(void) { return __atomic_test_and_set((void *)&x, 0); }"
      | throwError "rejected"
    let some { body := some { body := .block _ ss, .. }, .. } := p.functions.toList.find? (·.name == "f")
      | throwError "no f"
    let ok := ss.toList.any fun
      | .ret (some ⟨.conv .toBool ⟨.atomicExchange _ ⟨.intConst 1, _, _, _⟩ .relaxed false, _, _, _⟩ _ _, _, _, _⟩) => true
      | _ => false
    unless ok do throwError "the test-and-set is not the toBool of a relaxed exchange with 1"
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
    -- atomic node, its buffer form (`buffer`, which the semantics has no
    -- rule for), only if its buffer has the object's type: an `unsigned`
    -- buffer for an `int` object is a `libatomic` call.
    expectOk (atomicsOf "int x; int f(void) { int t; __atomic_load(&x, &t, 5); return t; }") ["load seq_cst true buffer"]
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
(`Param.incoming`): `short` is promoted to `int` (6.5.2.2p6), and
`_Atomic short` to `_Atomic int`, its base promoted
(kim-em/lean-c-frontend#143, fixed in 1c6036c; `knrPromote`). -/
theorem frontend_knr_atomic_param : True := by
  run_tac do
    let r : Except String (List String) :=
      match parse "int g(x) _Atomic short x; { return x; } int h(x) short x; { return x; }" with
      | .error ids => .error s!"rejected: {ids}"
      | .ok p => .ok (p.functions.toList.flatMap fun d => match d.body with
          | some b => b.params.toList.map fun q => s!"{d.name} {repr q.incoming.ty}"
          | none => [])
    expectOk r ["g LeanCFrontend.Ast.CType.atomic (LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.int)) 4 4",
      "h LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.int)"]
  trivial

/-- A non-constant order on a fetch is `seq_cst`, as GCC has it, and is
evaluated into a temporary, a plain read too, unsequenced with the other
operands: in `__c11_atomic_fetch_add(&y, ++p, p)` the read of `p` and the
write of `++p` are both there, so the semantics sees the unsequenced
read and write that make the C17 call undefined (6.5p2)
(kim-em/lean-c-frontend#152, fixed in 83f9764). -/
theorem frontend_runtime_order_evaluated : True := by
  run_tac do
    expectOk (shapesOf "int x, o; int f(void) { __atomic_fetch_add(&x, 0, (o = 5, 0)); return 0; }")
      ["comma(_(comma(assign(__atomic_tmp.1, comma(assign(o, 5), 0)), 0), comma(assign(__atomic_tmp.0, addrOf(x)), 0)), " ++
        "rmw(deref(rd(__atomic_tmp.0)), 0))"]
    expectOk (shapesOf "_Atomic int y; int f(int p) { __c11_atomic_fetch_add(&y, ++p, p); return 0; }")
      ["comma(_(_(comma(assign(__atomic_tmp.2, rd(p)), 0), comma(assign(__atomic_tmp.1, preinc(p)), 0)), " ++
        "comma(assign(__atomic_tmp.0, addrOf(y)), 0)), rmw(deref(rd(__atomic_tmp.0)), rd(__atomic_tmp.1)))"]
  trivial

/-- As `shape`, with a compare-exchange's operands, weak flag and orders,
and a compound literal's object and the values of its steps. -/
partial def casShape (e : Ast.Expr) : String :=
  match e.node with
  | .conv .lvalue e' _ _ => s!"rd({casShape e'})"
  | .conv _ e' _ _ => casShape e'
  | .comma l r => s!"comma({casShape l}, {casShape r})"
  | .atomicCompareExchange o x d w sc fl b wb =>
      s!"cas({casShape o}, {casShape x}, {casShape d}, {w}, {ordStr sc}, {ordStr fl}{bufStr b}{if wb then " writeBack" else ""})"
  | .compoundLit x st => s!"lit {x} [{", ".intercalate (st.toList.map fun | .store _ v => casShape v | _ => "step")}]"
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
`__sync_val_compare_and_swap`, a write-back compare-exchange
(`writeBack`, lean-c-frontend 88eb88a, part of #163, which
`AtomicStep.casOkWB` and `casFail` step), yields a read of that object
after the operation.
For `__sync_bool_compare_and_swap`, a value-form compare-exchange, the
compound-literal rules (`Red.litStart` to `Red.litDone`) make the object
and give its designator to the node, and a failing exchange writes the
old value into it (`SemTestsAtomics.cas_failure`, `Mem.CasWriteBack`). -/
theorem frontend_sync_cas_literal : True := by
  run_tac do
    expectOk (casShapesOf ("int x; int f(void) { __sync_val_compare_and_swap(&x, 0, 1); " ++
        "__sync_bool_compare_and_swap(&x, 0, 1); return 0; }"))
      ["comma(cas(deref(addrOf(x)), lit __atomic_val.0 [0], 1, false, seq_cst, seq_cst writeBack), rd(__atomic_val.0))",
       "cas(deref(addrOf(x)), lit __atomic_val.1 [0], 1, false, seq_cst, seq_cst)"]
  trivial

/-- **A non-constant `weak` argument is evaluated.** The frontend makes
a compare-exchange with a non-constant `weak` argument
(`__atomic_compare_exchange_n`, or the generic builtin at a size of 1,
2, 4, 8 or 16 bytes; at another size GCC's unsized `libatomic` call
drops the argument, as the frontend does) strong (`false`,
which C allows: a weak one may behave as a strong one, 7.17.7.4p5), and
evaluates the argument for its side effects, its value discarded,
unsequenced with the other operands (each saved in a temporary): in
`__atomic_compare_exchange_n(&x, &e, w++, w, 5, 5)` the read of `w` (the
`weak` argument, `rd(w)`) and the write of `w++` (`desired`, `postinc(w)`)
are both there, so the
semantics sees the unsequenced read and write of `w` that make the call
undefined (6.5p2) (kim-em/lean-c-frontend#158, fixed in 83f9764; as the
order of `frontend_runtime_order_evaluated`). -/
theorem frontend_cas_weak_evaluated : True := by
  run_tac do
    expectOk (shapesOf ("int x, w; int f(void) { int e = 0; __atomic_compare_exchange_n(&x, &e, w++, w, 5, 5); " ++
        "__atomic_compare_exchange_n(&x, &e, 1, w++, 5, 5); return 0; }"))
      ["comma(_(_(_(comma(rd(w), 0), comma(assign(__atomic_tmp.2, postinc(w)), 0)), comma(assign(__atomic_tmp.1, addrOf(e)), 0)), " ++
          "comma(assign(__atomic_tmp.0, addrOf(x)), 0)), _(deref(rd(__atomic_tmp.0)), deref(rd(__atomic_tmp.1)), rd(__atomic_tmp.2)))",
       "comma(_(_(comma(postinc(w), 0), comma(assign(__atomic_tmp.4, addrOf(e)), 0)), comma(assign(__atomic_tmp.3, addrOf(x)), 0)), " ++
          "_(deref(rd(__atomic_tmp.3)), deref(rd(__atomic_tmp.4)), 1))"]
    -- Both strong (`weak` false).
    expectOk (atomicsOf ("int x, w; int f(void) { int e = 0; __atomic_compare_exchange_n(&x, &e, w++, w, 5, 5); " ++
        "__atomic_compare_exchange_n(&x, &e, 1, w++, 5, 5); return 0; }"))
      ["cas seq_cst seq_cst true", "cas seq_cst seq_cst true"]
  trivial

/-- With a constant order, the typed-buffer form of a generic builtin is
its buffer form of the atomic node (`buffer`) assigned through the buffer
pointer: `*(x = 1, &out) = loadBuffer(x)`. The load and the buffer
expression are operands of one assignment, unsequenced. The semantics has
no rule for the buffer forms yet (docs/C-SEMANTICS.md, *Atomic
operations*), so this records the frontend's shape only. GCC 11 reads 0
here: GCC's builtin is not a function call whose arguments are evaluated
first. -/
theorem frontend_buffer_sequencing : True := by
  run_tac do
    expectOk (shapesOf "int x; int f(void) { int out; __atomic_load(&x, (x = 1, &out), 0); return out; }")
      ["assign(deref(comma(assign(x, 1), addrOf(out))), loadBuffer(deref(addrOf(x))))"]
  trivial

/-- GCC's buffer forms, where the frontend elaborates them as atomic
nodes (a lock-free size, a constant order, a buffer of the object's
type; otherwise a `libatomic` call, which the call rule steps), are the
nodes of C17's by-value functions with `buffer` set and the buffer `*v`
as the operand
(kim-em/lean-c-frontend#154, fixed in 1c6036c), so they are told apart
from the value forms. The semantics has no rule for them yet
(`kidsOf` has none; docs/C-SEMANTICS.md, *Atomic operations*): a program
reaching one is stuck, and the intake refuses every atomic operation
(`slice.atomic`). -/
theorem frontend_buffer_forms : True := by
  run_tac do
    let src := "int x; int f(void) { int v = 1, r, e = 0, d = 2; __atomic_store(&x, &v, 5); " ++
      "__atomic_exchange(&x, &v, &r, 5); __atomic_compare_exchange(&x, &e, &d, 0, 5, 5); return 0; }"
    expectOk (shapesOf src)
      ["storeBuffer(deref(addrOf(x)), rd(deref(addrOf(v))))",
       "assign(deref(addrOf(r)), xchgBuffer(deref(addrOf(x)), rd(deref(addrOf(v)))))",
       "casBuffer(deref(addrOf(x)), deref(addrOf(e)), rd(deref(addrOf(d))))"]
    expectOk (atomicsOf src) ["store seq_cst true buffer", "xchg seq_cst true buffer", "cas seq_cst seq_cst true buffer"]
    expectOk (shapesOf "_Bool x; int f(void) { _Bool out; __atomic_load(&x, &out, 0); return out; }")
      ["assign(deref(addrOf(out)), loadBuffer(deref(addrOf(x))))"]
    expectOk (shapesOf "_Bool x, e, d; int f(void) { __atomic_compare_exchange(&x, &e, &d, 0, 5, 5); return 0; }")
      ["casBuffer(deref(addrOf(x)), deref(addrOf(e)), rd(deref(addrOf(d))))"]
    -- The intake refuses them (`slice.atomic`), the load form too.
    for src' in [src, "int x; int f(void) { int out; __atomic_load(&x, &out, 5); return out; }"] do
      let .ok p := parse src' | throwError "rejected"
      let ids := (VerifiedCC.Frontend.Slice.check p).map (·.id)
      unless ids.contains "slice.atomic" do throwError m!"intake: {ids}"
  trivial

end VerifiedCC.C.SemTestsAtomicsFrontend
