/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.LowerTestsVolatile
import VerifiedCC.IR.Lc.SemTests
import VerifiedCC.Proof.Lower.AtomSim

/-!
# Tests of the lowering of the atomic operations (docs/design/ATOMICS.md, A5-1)

The value forms of the atomic operations on scalar `_Atomic` integers and
pointers lower to `aload`, `astore`, `armw` and `afence`
(`Lower.rvalueNode`), and `_Atomic` objects (globals, locals, arrays,
members, static initialisers) lower as their non-atomic types do. The
intake refuses every atomic node until A6, so the sources are lowered
without the source predicates (`Lower.unit`), and the lowered unit must
pass the Lc checks (`Lc.Unit.check`). The frontend's preprocessor has no
`<stdatomic.h>` here, so the generic functions are written as the GCC
builtins they expand to.
-/

namespace VerifiedCC.IR.Lc.LowerTestsAtomic

open LeanCFrontend VerifiedCC.IR VerifiedCC.Compile VerifiedCC.IR.Lc.LowerTests
open VerifiedCC.IR.Lc.LowerTestsVolatile (styS eF)

def ordS : LeanCFrontend.Ast.MemOrder → String := LeanCFrontend.Ast.MemOrder.name

def opS : ARmwOp → String
  | .xchg => "xchg" | .add => "add" | .sub => "sub" | .and => "and" | .or => "or" | .xor => "xor"

/-- How an atomic read reads (`LoadKind`), `plain` spelled out. -/
def akS : LoadKind → String
  | .plain => " plain"
  | k => LowerTestsVolatile.kindS k

def acc : Lc.Stmt → List String
  | .instr (.aload (t := t) x p al o k) => [s!"t{x.idx} := aload {styS t} @{eF p} al{al} {ordS o}{akS k}"]
  | .instr (.astore (t := t) p v al o) => [s!"astore {styS t} @{eF p} {eF v} al{al} {ordS o}"]
  | .instr (.armw (t := t) op x p v al o k) =>
    [s!"t{x.idx} := armw {opS op} {styS t} @{eF p} {eF v} al{al} {ordS o}{akS k}"]
  | .instr (.afence o) => [s!"afence {ordS o}"]
  | .instr (.asfence o) => [s!"asfence {ordS o}"]
  | .seq a b => acc a ++ acc b
  | .ite c a b => [s!"if {eF c}"] ++ acc a ++ ["else"] ++ acc b ++ ["end"]
  | .block b => ["block"] ++ acc b ++ ["end"]
  | .loop b => ["loop"] ++ acc b ++ ["end"]
  | .scope sl b => [s!"scope {sl}"] ++ acc b ++ ["end"]
  | .label l b => [s!"label {l}"] ++ acc b ++ ["end"]
  | .switch e b => [s!"switch {eF e}"] ++ acc b ++ ["end"]
  | .case l lo hi b => [s!"case {l} {lo}..{hi}"] ++ acc b ++ ["end"]
  | .dflt l b => [s!"default {l}"] ++ acc b ++ ["end"]
  | s => LowerTestsVolatile.acc s

def accOf (src : String) (fl : Bool := false) (f : String := "f") : List String :=
  match parse src with
  | .error e => [e]
  | .ok p => match Lower.unit Target.x86_64_linux p fl with
    | .ok u => if !u.check then ["Lc check failed"] else
      match u.funcs.find? (·.name.name == f) with
      | some fn => acc fn.body
      | none => ["no function"]
    | .error (.internal _ m) => [s!"internal: {m}"]
    | .error e => [reprStr e]

/-! ### Loads and stores: `aload` and `astore` at the object's type, alignment and order -/

-- The lvalue conversion of an `_Atomic` object is a `seq_cst` load
-- (C17 6.3.2.1p2), simple assignment a `seq_cst` store whose value is
-- the stored one (6.5.16.1).
#guard accOf "_Atomic int g; int f(void) { g = 3; return g = 4; }" =
  ["scope []", "astore i32 @&g 3:i32 al4 seq_cst", "astore i32 @&g 4:i32 al4 seq_cst", "ret 4:i32", "end"]
#guard accOf "_Atomic int g = 7; static _Atomic long h = 9; int f(void) { static _Atomic int s = 4; return g + s; }" =
  ["scope []", "t0 := aload i32 @&g al4 seq_cst char", "t1 := aload i32 @&s.f.0 al4 seq_cst char", "t2 := (t0 + t1)", "ret t2", "end"]
-- The builtins keep their order; `__atomic_store_n` has no value.
#guard accOf "int f(int *p) { return __atomic_load_n(p, 0); }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := aload i32 @t0 al4 relaxed char", "ret t1", "end"]
#guard accOf "void f(int *p) { __atomic_store_n(p, 1, 3); }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := i32(1:i32)", "astore i32 @t0 t1 al4 release", "end"]
-- An element of an `_Atomic` array, a member of a structure.
#guard accOf "_Atomic long a[4]; long f(int i) { return a[i]; }" =
  ["scope []", "t0 := load i32 @&slot0 al4 char", "t1 := i64(t0)", "t2 := ptrAdd &a t1 x8 whole none",
   "t3 := aload i64 @t2 al8 seq_cst char", "ret t3", "end"]
-- Pointers: an object pointer, and a pointer to a function (read at
-- `Chunk.fnPtr`, the kind `fnPtr`).
#guard accOf "_Atomic(int *) p; int *f(int *q) { return p = q; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "astore ptr @&p t0 al8 seq_cst", "ret t0", "end"]
-- The read's kind is an ordinary read's (`readKind`): an object whose
-- chunk picks (an integer's, `unsigned char`'s included, a pointer's) is
-- read `char`, picking an indeterminate byte as `Mem.ALoad` (`Mem.LoadV`)
-- does; a `_Bool`, whose chunk does not pick, `plain`, though its IR type
-- is `unsigned char`'s; a pointer to a function `fnptr`.
#guard accOf "_Atomic unsigned char c; int f(void) { return c; }" =
  ["scope []", "t0 := aload u8 @&c al1 seq_cst char", "t1 := i32(t0)", "ret t1", "end"]
#guard accOf "_Atomic(int *) p; int *f(void) { return p; }" =
  ["scope []", "t0 := aload ptr @&p al8 seq_cst char", "ret t0", "end"]
#guard accOf "_Atomic(int *) p; int *f(int *q) { return __atomic_exchange_n(&p, q, 5); }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := armw xchg ptr @&p t0 al8 seq_cst char", "ret t1", "end"]
#guard accOf "_Atomic _Bool b; _Bool f(void) { return __atomic_exchange_n(&b, 1, 5); }" =
  ["scope []", "t0 := u8((1:i32 != 0:i32))", "t1 := armw xchg u8 @&b t0 al1 seq_cst plain", "ret t1", "end"]
#guard accOf "typedef int (*fp)(void); _Atomic fp q; fp f(void) { return q; }" =
  ["scope []", "t0 := aload ptr @&q al8 seq_cst fnptr", "ret t0", "end"]
-- A `_Bool` is loaded and stored (its arithmetic and bitwise
-- read-modify-writes are refused, below; its exchange is supported).
#guard accOf "_Atomic _Bool b; int f(void) { b = 1; return b; }" =
  ["scope []", "t0 := u8((1:i32 != 0:i32))", "astore u8 @&b t0 al1 seq_cst", "t1 := aload u8 @&b al1 seq_cst plain",
   "t2 := i32(t1)", "ret t2", "end"]

/-! ### Exchange and read-modify-writes: `armw` -/

#guard accOf "_Atomic int g; int f(void) { return __atomic_exchange_n(&g, 5, 5); }" =
  ["scope []", "t0 := i32(5:i32)", "t1 := armw xchg i32 @&g t0 al4 seq_cst char", "ret t1", "end"]
#guard accOf "int f(int *p) { return __atomic_exchange_n(p, 5, 0); }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := i32(5:i32)", "t2 := armw xchg i32 @t0 t1 al4 relaxed char", "ret t2",
   "end"]
-- A fetch builtin computes in the unsigned type (the frontend's
-- conversion `u32`); the operand is converted to the object's type and
-- the old value is the result.
#guard accOf "_Atomic int g; int f(void) { return __atomic_fetch_sub(&g, 5, 2); }" =
  ["scope []", "t0 := i32(5:i32)", "t1 := u32(t0)", "t2 := i32(t1)", "t3 := armw sub i32 @&g t2 al4 acquire char", "ret t3",
   "end"]
#guard accOf "_Atomic long long x; long long f(void) { return __atomic_fetch_or(&x, 1, 5) + __atomic_fetch_xor(&x, 2, 5) + __atomic_fetch_and(&x, 3, 5); }" =
  ["scope []", "t0 := i64(1:i32)", "t1 := u64(t0)", "t2 := i64(t1)", "t3 := armw or i64 @&x t2 al8 seq_cst char",
   "t4 := i64(2:i32)", "t5 := u64(t4)", "t6 := i64(t5)", "t7 := armw xor i64 @&x t6 al8 seq_cst char", "t8 := (t3 + t7)",
   "t9 := i64(3:i32)", "t10 := u64(t9)", "t11 := i64(t10)", "t12 := armw and i64 @&x t11 al8 seq_cst char",
   "t13 := (t8 + t12)", "ret t13", "end"]
-- Compound assignment and `__atomic_add_fetch`: the new value, computed
-- again from the old one as C computes it (the computation type, then
-- back to the object's), after the `armw`.
#guard accOf "_Atomic int g; int f(void) { return g += 5; }" =
  ["scope []", "t0 := i32(5:i32)", "t1 := armw add i32 @&g t0 al4 seq_cst char", "t2 := i32(t1)", "t3 := (t2 + 5:i32)",
   "t4 := i32(t3)", "ret t4", "end"]
#guard accOf "_Atomic short g; int f(void) { return g -= 5; }" =
  ["scope []", "t0 := i16(5:i32)", "t1 := armw sub i16 @&g t0 al2 seq_cst char", "t2 := i32(t1)", "t3 := (t2 - 5:i32)",
   "t4 := i16(t3)", "t5 := i32(t4)", "ret t5", "end"]
#guard accOf "_Atomic unsigned char c; int f(void) { return c += 200; }" =
  ["scope []", "t0 := u8(200:i32)", "t1 := armw add u8 @&c t0 al1 seq_cst char", "t2 := i32(t1)", "t3 := (t2 + 200:i32)",
   "t4 := u8(t3)", "t5 := i32(t4)", "ret t5", "end"]
#guard accOf "_Atomic unsigned g; unsigned f(void) { g |= 1; g &= 2; return g ^= 3; }" =
  ["scope []", "t0 := u32(1:i32)", "t1 := u32(t0)", "t2 := armw or u32 @&g t1 al4 seq_cst char", "t3 := u32(t2)",
   "t4 := (t3 | t0)", "t5 := u32(t4)", "t6 := u32(2:i32)", "t7 := u32(t6)", "t8 := armw and u32 @&g t7 al4 seq_cst char",
   "t9 := u32(t8)", "t10 := (t9 & t6)", "t11 := u32(t10)", "t12 := u32(3:i32)", "t13 := u32(t12)",
   "t14 := armw xor u32 @&g t13 al4 seq_cst char", "t15 := u32(t14)", "t16 := (t15 ^ t12)", "t17 := u32(t16)", "ret t17",
   "end"]
#guard accOf "int f(int *p) { return __atomic_add_fetch(p, 5, 5); }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := i32(5:i32)", "t2 := u32(t1)", "t3 := i32(t2)",
   "t4 := armw add i32 @t0 t3 al4 seq_cst char", "t5 := u32(t4)", "t6 := (t5 + t2)", "t7 := i32(t6)", "ret t7", "end"]
-- Postfix `++` of a member: the old value.
#guard accOf "struct S { int y; _Atomic int x; } s; int f(void) { return s.x++; }" =
  ["scope []", "t0 := ptrAdd &s 4:i64 x1 whole (some 8)", "t1 := i32(1:i32)", "t2 := armw add i32 @t0 t1 al4 seq_cst char",
   "ret t2", "end"]

/-! ### Fences -/

-- `atomic_thread_fence` is `afence` at its order; `atomic_signal_fence`
-- is `asfence` at its order, which selection drops (docs/design/ATOMICS.md
-- section 2, docs/design/CONCURRENCY.md 7.1).
#guard accOf "void f(void) { __atomic_thread_fence(5); __atomic_thread_fence(0); __atomic_signal_fence(5); __atomic_signal_fence(0); }" =
  ["scope []", "afence seq_cst", "afence relaxed", "asfence seq_cst", "asfence relaxed", "end"]
-- Each order of the signal fence is kept.
#guard accOf "void f(void) { __atomic_signal_fence(0); __atomic_signal_fence(1); __atomic_signal_fence(2); __atomic_signal_fence(3); __atomic_signal_fence(4); __atomic_signal_fence(5); }" =
  ["scope []", "asfence relaxed", "asfence consume", "asfence acquire", "asfence release", "asfence acq_rel",
   "asfence seq_cst", "end"]

/-! ### Automatic `_Atomic` objects: initialised at the non-atomic type (`init`) -/

#guard accOf "int f(void) { _Atomic int x = 3; return x; }" =
  ["scope [0]", "init i32 @&slot0 3:i32 al4", "t0 := aload i32 @&slot0 al4 seq_cst char", "ret t0", "end"]
#guard accOf "int f(void) { _Atomic int a[2] = {1, 2}; _Atomic int z; _Atomic int y = {0}; return a[1] + z; }" =
  ["scope [0, 1, 2]", "init i32 @&slot0 1:i32 al4", "t0 := ptrAdd &slot0 4:i64 x1 whole none", "init i32 @t0 2:i32 al4",
   "init i32 @&slot2 0:i32 al4", "t1 := i64(1:i32)", "t2 := ptrAdd &slot0 t1 x4 whole none",
   "t3 := aload i32 @t2 al4 seq_cst char", "t4 := aload i32 @&slot1 al4 seq_cst char", "t5 := (t3 + t4)", "ret t5", "end"]
#guard accOf "struct T { _Atomic int x; int y; }; int f(void) { struct T t = {5, 6}; return t.x; }" =
  ["scope [0]", "t0 := 0:i64", "loop", "if (t0 < 8:i64)", "else", "exit 0", "end", "t1 := ptrAdd &slot0 t0 x1 whole none",
   "init u8 @t1 0:u8 al1", "t0 := (t0 + 1:i64)", "end", "init i32 @&slot0 5:i32 al4",
   "t2 := ptrAdd &slot0 4:i64 x1 whole none", "init i32 @t2 6:i32 al4", "t3 := ptrAdd &slot0 0:i64 x1 whole (some 8)",
   "t4 := aload i32 @t3 al4 seq_cst char", "ret t4", "end"]

/-! ### Refused: completeness limits (internal errors of the lowering) -/

-- A read-modify-write with no locked instruction (`*=`, shifts: A7's
-- `cmpxchg` loop), of a `_Bool`, GCC's nand.
#guard accOf "_Atomic int g; int f(void) { return g *= 2; }" =
  ["internal: an atomic read-modify-write outside the lowering's scope"]
#guard accOf "_Atomic int g; int f(void) { return g <<= 1; }" =
  ["internal: an atomic read-modify-write outside the lowering's scope"]
#guard accOf "_Atomic _Bool b; int f(void) { return b += 1; }" = ["internal: an atomic read-modify-write of a _Bool"]
#guard accOf "int f(int *p) { return __atomic_nand_fetch(p, 5, 5); }" = ["internal: an expression outside the lowering's scope"]
-- A pointer read-modify-write other than exchange.
#guard accOf "_Atomic(int *) p; int *f(void) { return p++; }" = ["internal: an expression outside the lowering's scope"]
-- A floating atomic object, a volatile one.
#guard accOf "_Atomic double d; double f(void) { return d; }" true =
  ["internal: an atomic access outside the lowering's scalar types"]
#guard accOf "int f(volatile _Atomic int *p) { return *p; }" =
  ["internal: an atomic access outside the lowering's scalar types"]
-- The explicit initialiser of a volatile atomic object (the intake
-- refuses the unit too; ATOMICS.md 1.4).
#guard accOf "void f(void) { const volatile _Atomic int x = 3; }" =
  ["internal: an initialiser of a volatile atomic object"]
#guard accOf "void f(void) { volatile _Atomic int a[2] = {1, 2}; }" =
  ["internal: an initialiser of a volatile atomic object"]
-- Volatile through the enclosing object (C17 6.5.2.3p3).
#guard accOf "struct S { _Atomic int x; }; void f(void) { volatile struct S s = {3}; }" =
  ["internal: an initialiser of a volatile atomic object"]
-- Compare-exchange, GCC's buffer forms.
#guard accOf "int f(_Atomic int *p) { int e = 0; return __c11_atomic_compare_exchange_strong(p, &e, 1, 5, 5); }" =
  ["internal: an expression outside the lowering's scope"]
#guard accOf "void f(int *p, int *q) { __atomic_load(p, q, 5); }" = ["internal: an expression outside the lowering's scope"]

/-- The lowering of the node `n` of type `ty` alone, with one local `x`
(slot 0), whose type is the one the node's operands carry: its code, or
the internal error. -/
def nodeOf (n : Ast.ExprNode) (ty : Ast.QualType) : List String :=
  let X : Lower.ECtx := { T := Target.x86_64_linux, P := default, slotOf := fun s => if s = "x" then some 0 else none }
  match (Lower.rvalueNode X ty n).run {} with
  | .ok (_, s) => s.out.toList.flatMap acc
  | .error (.internal _ m) => [s!"internal: {m}"]
  | .error e => [reprStr e]

/-- `_Atomic int`, and an lvalue `x` of it. -/
def aInt : Ast.QualType := .mk (.atomic (.int .int) 4 4) {} none
def xA : Ast.Expr := .mk (.var (.local "x")) aInt .lvalue default
def iInt : Ast.QualType := .mk (.int .int) {} none

-- An order the operation does not allow is the source's undefined
-- behaviour, which the lowering never emits (the frontend rejects it
-- in source, `atomic.invalid-order`).
#guard nodeOf (.atomicLoad xA .seqCst false) iInt = ["t0 := aload i32 @&slot0 al4 seq_cst char"]
#guard nodeOf (.atomicLoad xA .release false) iInt =
  ["internal: an atomic load with memory_order_release, which a load does not allow"]
#guard nodeOf (.atomicLoad xA .acqRel false) iInt =
  ["internal: an atomic load with memory_order_acq_rel, which a load does not allow"]
#guard nodeOf (.atomicStore xA (.mk (.intConst 1) iInt .rvalue default) .acquire false) (.mk .void {} none) =
  ["internal: an atomic store with memory_order_acquire, which a store does not allow"]
#guard nodeOf (.atomicStore xA (.mk (.intConst 1) iInt .rvalue default) .acqRel false) (.mk .void {} none) =
  ["internal: an atomic store with memory_order_acq_rel, which a store does not allow"]
#guard nodeOf (.atomicStore xA (.mk (.intConst 1) iInt .rvalue default) .consume false) (.mk .void {} none) =
  ["internal: an atomic store with memory_order_consume, which a store does not allow"]
#guard nodeOf (.atomicStore xA (.mk (.intConst 1) iInt .rvalue default) .release false) (.mk .void {} none) =
  ["astore i32 @&slot0 1:i32 al4 release"]
-- A read-modify-write whose computation type is narrower than the
-- object's is refused (C's computation types never are: the integer
-- promotions, or the fetch builtins' unsigned type of the promoted type:
-- at least the object's width).
#guard nodeOf (.atomicRMW (.arith .add (.signed 8) (.mk (.int .schar) {} none) .usualArith .assign false) xA
  (.mk (.intConst 1) (.mk (.int .schar) {} none) .rvalue default) true .seqCst) iInt =
  ["internal: an atomic read-modify-write in a narrower type"]
#guard nodeOf (.atomicRMW (.arith .add (.signed 32) iInt .usualArith .assign false) xA
  (.mk (.intConst 1) iInt .rvalue default) true .seqCst) iInt =
  ["t0 := i32(1:i32)", "t1 := armw add i32 @&slot0 t0 al4 seq_cst char"]
-- The buffer form of a load is refused.
#guard nodeOf (.atomicLoad xA .seqCst true) iInt = ["internal: an expression outside the lowering's scope"]

-- Floating read-modify-writes: of a floating object, and of an integer
-- one in a floating computation type (the object passes `atomAcc`; the
-- computation type does not).
#guard accOf "_Atomic double d; double f(void) { return d += 0.5; }" true =
  ["internal: an atomic read-modify-write outside the lowering's scope"]
#guard accOf "_Atomic int x; int f(void) { return x += 0.5; }" true =
  ["internal: an atomic read-modify-write outside the lowering's scope"]
-- The buffer forms of a store and an exchange are refused; an `acq_rel`
-- exchange is accepted.
#guard nodeOf (.atomicStore xA (.mk (.intConst 1) iInt .rvalue default) .seqCst true) (.mk .void {} none) =
  ["internal: an expression outside the lowering's scope"]
#guard nodeOf (.atomicExchange xA (.mk (.intConst 1) iInt .rvalue default) .seqCst true) (.mk .void {} none) =
  ["internal: an expression outside the lowering's scope"]
#guard nodeOf (.atomicExchange xA (.mk (.intConst 1) iInt .rvalue default) .acqRel false) iInt =
  ["t0 := armw xchg i32 @&slot0 1:i32 al4 acq_rel char"]

/-! ### The intake still refuses atomics (until A6) -/

/-- `lowerSrc`'s outcome, briefly. -/
def outcome (src : String) : String := match lowerSrc src with | .ok _ => "ok" | .error e => e

#guard outcome "_Atomic int g; int f(void) { return g += 1; }" = "rejected [slice.type, slice.atomic]"
#guard outcome "int f(int *p) { return __atomic_load_n(p, 0); }" = "rejected [slice.atomic]"
#guard outcome "void f(void) { __atomic_signal_fence(5); }" = "rejected [slice.atomic]"

/-! ### The lowered operations against C's (`AtomSim`)

A 16-byte ordinary object (no volatile byte, `SemTests.bytesObj`), at 16:
the lowered `aload` of an `_Atomic _Bool` at offset 4 whose byte is 2
steps, and C's load is undefined (`aload_sim`: the target's `_Bool` is
one byte holding 0 or 1, so 2 is a trap representation, C17 6.2.6.1p5);
the lowered `__c11_atomic_fetch_add` is C's (`armw_rmw_sim`). -/

namespace E2E

open VerifiedCC.C (Mem)
open VerifiedCC.Proof.Lower (AtomNoStep aload_sim armw_rmw_sim KindR)

abbrev a : C.Act := C.SemTests.ctxA.act
abbrev L : C.Linked := C.SemTestsVolatile.L

def G : Cfg.Ctx := { sym := fun _ => none, slot := fun _ => none }
def ρ : Cfg.Temps := Cfg.Temps.init.set ⟨.ptr, ⟨0⟩⟩ (.ptr (.blk 0 4 .whole))

def ordTy : C.DeclTy := .declared (Lc.SemTests.bytesObj fun _ => false)
def memAt (c : Nat → C.AByte) : Mem := C.SemTestsVolatile.mem 16 c ordTy

theorem novol {c : Nat → C.AByte} {n : Nat} (h : 4 + n ≤ 16) : NoVolHit (memAt c) 0 4 n := fun blk hb => by
  simp only [memAt, C.SemTestsVolatile.mem, ↓reduceIte, Option.some.injEq] at hb; subst hb
  exact Lc.SemTests.bytes_noVolBits _ rfl rfl h (fun _ _ _ _ => rfl)

theorem minv (c : Nat → C.AByte) : C.MInv (memAt c) where
  bounded b hb := by
    have : b ≠ 0 := by rintro rfl; simp [memAt, C.SemTestsVolatile.mem] at hb
    simp [memAt, C.SemTestsVolatile.mem, this]
  died b blk' hb _ := by
    by_cases h : b = 0
    · subst h; simp only [memAt, C.SemTestsVolatile.mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; rfl
    · simp [memAt, C.SemTestsVolatile.mem, h] at hb
  consistent := by
    refine ⟨fun _ => 16, fun b blk' hb => ?_, fun b b' _ _ hne hb hb' _ _ => ?_, fun c hc => by
      simp [memAt, C.SemTestsVolatile.mem] at hc⟩
    · by_cases h : b = 0
      · subst h; simp only [memAt, C.SemTestsVolatile.mem, ↓reduceIte, Option.some.injEq] at hb; subst hb
        simp [C.SemTestsVolatile.blk, Mem.addrBound, C.Block.Fits]
      · simp [memAt, C.SemTestsVolatile.mem, h] at hb
    · by_cases h : b = 0
      · subst h
        by_cases h' : b' = 0
        · exact absurd h'.symm hne
        · simp [memAt, C.SemTestsVolatile.mem, h'] at hb'
      · simp [memAt, C.SemTestsVolatile.mem, h] at hb

theorem objPos (c : Nat → C.AByte) : Proof.CStep.ObjPos (memAt c) := fun b blk' hb _ _ => by
  by_cases h : b = 0
  · subst h; simp only [memAt, C.SemTestsVolatile.mem, ↓reduceIte, Option.some.injEq] at hb; subst hb
    simp [C.SemTestsVolatile.blk]
  · simp [memAt, C.SemTestsVolatile.mem, h] at hb

/-! #### An `_Atomic _Bool` byte of 2 -/

def aBool : Ast.QualType := .mk (.atomic (.int .bool) 1 1) {} none
def bA : Ast.Expr := .mk (.var (.global "b")) aBool .lvalue default
def bTy : Ast.QualType := .mk (.int .bool) {} none
def byte2 : Nat → C.AByte := fun i => if i = 4 then .int 2 else .int 0

theorem accB : Lower.atomAcc L.target (L.enums a.unit) aBool = some (.int .b8 false, 1, .plain) := by decide

def bload : Instr := .aload (t := .int .b8 false) ⟨1⟩ (.temp (t := .ptr) ⟨0⟩) 1 .seqCst .plain
def cbload : C.RExpr := .op (.atomicLoad bA .seqCst false) bTy [.loc (.blk 0 4 .whole) []]

theorem resolveAt {c : Nat → C.AByte} {n al : Nat} (hn : 4 + n ≤ 16) (hal : 20 % al = 0) :
    (memAt c).Resolve (.blk 0 4 .whole) n al 0 4 :=
  .blk rfl rfl rfl (by simpa [C.SemTestsVolatile.blk] using hn) (C.SemTestsVolatile.aligned0 rfl rfl hal)

/-- **The lowered load of the `_Bool` steps**, reading 2. -/
theorem bload_steps : ∃ m', InstrStep G ρ bload (memAt byte2) (ρ.set ⟨.int .b8 false, ⟨1⟩⟩ (.int 2)) m' :=
  ⟨_, .aload rfl (C.Mem.Load.mk (resolveAt (by decide) (by decide)) rfl
    (.int (C.SemTestsVolatile.exposeInts _ [2]) rfl)) (novol (by decide))⟩

/-- **And C's load of it is undefined** (`AtomNoStep`, the memory part
of `Step.atomicUB`'s premises): the target's `_Bool` holds only 0 and 1,
so the byte 2 is a trap representation (C17 6.2.6.1p5). -/
theorem bload_ub : AtomNoStep L a cbload (memAt byte2) := by
  obtain ⟨m', h⟩ := bload_steps
  obtain ⟨v, hv, hc | hub⟩ := aload_sim (L := L) (a := a) (fl := false) (obj := bA) (fp := []) (ty := bTy) accB rfl (minv _) (objPos _) rfl h
  · exfalso
    obtain ⟨_, hs, -⟩ := hc
    have hv' : v = .int 2 := by
      have := congrFun hv ⟨.int .b8 false, ⟨1⟩⟩
      simpa [Cfg.Temps.set] using this.symm
    subst hv'
    cases hs with
    | load _ hacc hl =>
      rw [show C.atomicAccessOf L.target (L.enums a.unit) bA.ty = some (.bool, 1) by decide] at hacc
      cases hacc
      rcases VerifiedCC.Proof.Lower.load_bool_val (hl.load_of_nonPick rfl) with h₀ | ⟨z, hz, hz'⟩
      · cases h₀
      · have : (z.toNat : Int) = 2 := (C.Val.int.inj hz).symm
        omega
  · exact hub

/-! #### `__c11_atomic_fetch_add(p, 1, 5)` on an `_Atomic int`

The frontend's fetch builtins compute in the unsigned type of the
object's promoted type, `unsigned int` here, the operand converted to it
and the old value and the result converted by assignment, so they wrap
(C17 7.17.7.5p3). The lowering converts the operand to the object's type
(three `set`s: the frontend's conversions of `1` to `int`, then to
`unsigned int`, and the lowering's to the object's `int`), then `armw
add`. Its run steps on the object holding 7, yielding 7 and leaving 8,
and on `INT_MAX`, yielding `INT_MAX` and leaving `INT_MIN`; each is C's
fetch. -/

def uInt : Ast.QualType := .mk (.int .uint) {} none

theorem accI : Lower.atomAcc L.target (L.enums a.unit) aInt = some (.int .b32 true, 4, .char) := by decide

/-- The fetch's operation, as the frontend elaborates it (below). -/
def faOp : Ast.AtomicRMWOp := .arith .add (.unsigned 32) uInt .assign .assign false

def faSrc : String := "int f(_Atomic int *p) { return __c11_atomic_fetch_add(p, 1, 5); }"

/-- The first atomic read-modify-write node of the return statement of `f`, through conversions. -/
partial def rmwOf (e : Ast.Expr) : Option (Ast.AtomicRMWOp × Ast.QualType × Bool × Ast.MemOrder) :=
  match e.node with
  | .atomicRMW op obj _ old o => some (op, obj.ty, old, o)
  | .conv _ e' _ _ _ => rmwOf e'
  | _ => none

def faFront : Option (Ast.AtomicRMWOp × Ast.QualType × Bool × Ast.MemOrder) :=
  match parse faSrc with
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      ss.toList.findSome? fun | .ret (some e) => rmwOf e | _ => none
    | _ => none
  | .error _ => none

-- The fixture's operation, object type, result and order are the frontend's.
#guard reprStr faFront = reprStr (some (faOp, aInt, true, Ast.MemOrder.seqCst))

def fs1 : Instr := .set (⟨1⟩ : Temp (.int .b32 true)) (.conv (.const (w := .b32) (s := true) 1))
def fs2 : Instr := .set (⟨2⟩ : Temp (.int .b32 false)) (.conv (.temp (⟨1⟩ : Temp (.int .b32 true))))
def fs3 : Instr := .set (⟨3⟩ : Temp (.int .b32 true)) (.conv (.temp (⟨2⟩ : Temp (.int .b32 false))))
def fadd : Instr := .armw .add (⟨4⟩ : Temp (.int .b32 true)) (.temp (t := .ptr) ⟨0⟩) (.temp ⟨3⟩) 4 .seqCst .char

-- They are the lowered code, after the load of `p` into `t0`.
#guard accOf faSrc = ["scope []", "t0 := load ptr @&slot0 al8 char"] ++
  ([fs1, fs2, fs3, fadd].flatMap fun i => acc (.instr i)) ++ ["ret t4", "end"]

/-- C's fetch, with its object at `.blk 0 4` and its operand 1. -/
def cfadd : C.RExpr :=
  .op (.atomicRMW faOp xA (.mk (.intConst 1) uInt .rvalue default) true .seqCst) iInt
    [.loc (.blk 0 4 .whole) [], .val (.int 1) []]

def ρ₃ : Cfg.Temps :=
  ((ρ.set ⟨.int .b32 true, ⟨1⟩⟩ (.int 1)).set ⟨.int .b32 false, ⟨2⟩⟩ (.int 1)).set ⟨.int .b32 true, ⟨3⟩⟩ (.int 1)

/-- The three conversions step, to `ρ₃`. -/
theorem fsets {m : Mem} : ∃ ρ₁ ρ₂, InstrStep G ρ fs1 m ρ₁ m ∧ InstrStep G ρ₁ fs2 m ρ₂ m ∧ InstrStep G ρ₂ fs3 m ρ₃ m :=
  ⟨_, _, .set (by simp [Expr.eval, IR.asInt]; rfl), .set (by simp [Expr.eval, Cfg.Temps.set, IR.asInt]; rfl),
    .set (by simp [Expr.eval, Cfg.Temps.set, IR.asInt]; rfl)⟩

/-- The run of the lowered fetch on an object reading `x`, whose locked
add gives `z`, stored: the old value `x`, and C's fetch, with the same
memory, when the unsigned addition gives `zc` and `z` is its conversion
back. -/
theorem fadd_run {c : Nat → C.AByte} {x zc : Int} {m₁ m₂ : Mem}
    (hl : (memAt c).LoadV (.int 4 true) 4 (.blk 0 4 .whole) 0 4 m₁ (.int x))
    (hz : ARmwOp.add.apply (.int .b32 true) (.int x) (.int 1) = some (.int (convTo .b32 true zc)))
    (hs : m₁.Store (.int 4 true) 4 (.blk 0 4 .whole) (.int (convTo .b32 true zc)) 0 4 m₂)
    (hzc : C.intArith .add false 32 (convTo .b32 false x) 1 = some zc) :
    InstrStep G ρ₃ fadd (memAt c) (ρ₃.set ⟨.int .b32 true, ⟨4⟩⟩ (.int x)) m₂ ∧
      ∃ acc, C.AtomicStep ⟨L, a⟩ cfadd (memAt c) acc (.val (.int x) []) m₂ ∧ ¬ acc.VolHit (memAt c) := by
  have h : InstrStep G ρ₃ fadd (memAt c) (ρ₃.set ⟨.int .b32 true, ⟨4⟩⟩ (.int x)) m₂ :=
    .armw rfl rfl hl hz hs (novol (by decide))
  refine ⟨h, ?_⟩
  obtain ⟨xi, hxi, hc, -⟩ := armw_rmw_sim (L := L) (a := a) (fl := false) (obj := xA) (old := true)
    (val := .mk (.intConst 1) uInt .rvalue default) (ty := iInt) (op := .add) (k := .unsigned 32) (ct := uInt)
    (wc := .b32) (sc := false) (tc := .assign) (fc := .assign) (f₁ := []) (f₂ := []) (yb := 1)
    accI rfl rfl (by decide) (by decide) (Nat.le_refl _) (KindR.unsigned (w := .b32))
    (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr (.inl rfl))))
    LowerTestsVolatile.E2E.noConflict_nil (minv _) (objPos _) rfl rfl h
  have : xi = x := by
    have := congrFun hxi ⟨.int .b32 true, ⟨4⟩⟩
    simpa [Cfg.Temps.set] using this.symm
  subst this
  exact hc zc hzc

/-- The object at `.blk 0 4`, holding the four little-endian bytes `bs`. -/
def holding (bs : List (BitVec 8)) : Nat → C.AByte := fun i => if 4 ≤ i ∧ i < 8 then .int (bs.getD (i - 4) 0) else .int 0

theorem load_holding (bs : List (BitVec 8)) (hb : bs.length = 4) :
    (memAt (holding bs)).Load (.int 4 true) 4 (.blk 0 4 .whole) 0 4
      ((memAt (holding bs)).commit (.blk 0 4 .whole) true) (.int (C.intOfBytes true bs)) := by
  match bs, hb with
  | [b₀, b₁, b₂, b₃], _ =>
    exact .mk (resolveAt (by decide) (by decide)) rfl (.int (C.SemTestsVolatile.exposeInts _ [b₀, b₁, b₂, b₃]) rfl)

theorem constFree_ord (c : Nat → C.AByte) : (C.SemTestsVolatile.blk 16 c ordTy).constFree = true := by
  simp only [C.Block.constFree, C.SemTestsVolatile.blk, ordTy]; decide +kernel

theorem store_holding (bs bs' : List (BitVec 8)) (v : Int) (he : C.Mem.encode (.int 4 true) (.int v) = some (bs'.map C.AByte.int)) :
    ((memAt (holding bs)).commit (.blk 0 4 .whole) true).Store (.int 4 true) 4 (.blk 0 4 .whole) (.int v) 0 4
      ((memAt (holding bs)).update 0 (C.Mem.setBytes (C.SemTestsVolatile.blk 16 (holding bs) ordTy) 4 (bs'.map C.AByte.int))) :=
  .mk (.blk rfl rfl rfl (by simp [C.SemTestsVolatile.blk, C.Chunk.size]) (C.SemTestsVolatile.aligned0 rfl rfl (by decide))) rfl
    (C.Block.writableBytes_of_constFree rfl (constFree_ord _) _ _) he

/-- **On 7: the lowered fetch steps, yielding 7 and leaving 8, and is C's**,
an access that hits no volatile bit (`¬ VolHit`, the no-hit premise of
C's `Step.atomic`). -/
theorem fadd_seven : ∃ m₂, InstrStep G ρ₃ fadd (memAt (holding [7, 0, 0, 0]))
      (ρ₃.set ⟨.int .b32 true, ⟨4⟩⟩ (.int 7)) m₂ ∧
    (∃ blk, m₂.blocks 0 = some blk ∧ C.Mem.getBytes blk 4 4 = ([8, 0, 0, 0] : List (BitVec 8)).map .int) ∧
    ∃ acc, C.AtomicStep ⟨L, a⟩ cfadd (memAt (holding [7, 0, 0, 0])) acc (.val (.int 7) []) m₂ ∧
      ¬ acc.VolHit (memAt (holding [7, 0, 0, 0])) := by
  have h := fadd_run (zc := 8) (.ofLoad (load_holding [7, 0, 0, 0] rfl) (by simp)) (by decide)
    (store_holding [7, 0, 0, 0] [8, 0, 0, 0] _ (by decide)) (by decide)
  exact ⟨_, h.1, ⟨_, rfl, by decide⟩, h.2⟩

/-- **On `INT_MAX`: it yields `INT_MAX` and leaves `INT_MIN`**, as C's
unsigned computation wraps (7.17.7.5p3; `x++` would be undefined,
6.5p5). -/
theorem fadd_intMax : ∃ m₂, InstrStep G ρ₃ fadd (memAt (holding [0xff, 0xff, 0xff, 0x7f]))
      (ρ₃.set ⟨.int .b32 true, ⟨4⟩⟩ (.int 2147483647)) m₂ ∧
    (∃ blk, m₂.blocks 0 = some blk ∧ C.Mem.getBytes blk 4 4 = ([0, 0, 0, 0x80] : List (BitVec 8)).map .int) ∧
    ∃ acc, C.AtomicStep ⟨L, a⟩ cfadd (memAt (holding [0xff, 0xff, 0xff, 0x7f])) acc (.val (.int 2147483647) []) m₂ ∧
      ¬ acc.VolHit (memAt (holding [0xff, 0xff, 0xff, 0x7f])) := by
  have h := fadd_run (zc := 2147483648) (.ofLoad (load_holding [0xff, 0xff, 0xff, 0x7f] rfl) (by simp)) (by decide)
    (store_holding [0xff, 0xff, 0xff, 0x7f] [0, 0, 0, 0x80] _ (by decide)) (by decide)
  exact ⟨_, h.1, ⟨_, rfl, by decide⟩, h.2⟩

end E2E

end VerifiedCC.IR.Lc.LowerTestsAtomic
