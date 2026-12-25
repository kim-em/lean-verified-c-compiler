/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.LowerTestsVolatile

/-!
# Tests of the lowering of bit-field accesses (docs/design/BITFIELDS.md, BF-4a)

The lowering makes a read of a bit-field member a `bfload` of the
field, of its declared type; an assignment a `bfstore` of the converted
value followed by a `bfload` of the stored value (the read-back, which
gives the assignment's value); a compound assignment a `bfload`, the
operation in the computation type, and the store with its read-back;
`++` and `--` the same, with the old value for the postfix forms
(`Lower.bfAcc`, `bfLoadI`, `bfStoreI`, `bfCompoundI`, `bfIncDecI`). A
volatile field, or a field of a volatile object, is refused, as is a
field whose declared type is outside the lowering's integer types, and
a read-modify-write whose computation type is.

These sources are lowered without the source predicates (`Lower.unit`):
the intake refuses every bit-field access, and the public `Typed.check`
pins `bf := false` (BF-3 types the accesses at `bf := true`; BF-5 lifts
both), which the last section checks.
-/

namespace VerifiedCC.IR.Lc.LowerTestsBitfield

open LeanCFrontend VerifiedCC.IR VerifiedCC.Compile VerifiedCC.IR.Lc.LowerTests
open VerifiedCC.IR.Lc.LowerTestsVolatile (styS)

/-- A field's layout: its unit's offset and size, bit position, width
and signedness. -/
def bfS (bf : Ast.BitFieldLayout) : String :=
  s!"[{bf.unitOffset}/{bf.unitSize} @{bf.bitPos} w{bf.width}{if bf.signed then "s" else "u"}]"

/-- An IR expression, every temporary with its type (`Lc` names a
temporary by its index and its type): constants with their type,
slot and symbol addresses, the integer operators, conversions with the
type converted to, and the conversions between floating and integer
types; other floating forms as `?`. -/
def eT {t : Sty} : Expr t → String
  | .temp (t := t) x => s!"t{x.idx}:{styS t}"
  | @Expr.const w s v => s!"{if s then toString v.toInt else toString v.toNat}:{styS (.int w s)}"
  | .bin op a b => s!"({eT a} {LowerTestsVolatile.binS op} {eT b})"
  | @Expr.conv _ w' _ s' a => s!"{styS (.int w' s')}({eT a})"
  | .cmp op a b => s!"({eT a} {LowerTestsVolatile.cmpS op} {eT b})"
  | .shift op a n => s!"({eT a} {match op with | .shl => "<<" | .shr => ">>"} {eT n})"
  | .lnot a => s!"!{eT a}"
  | .un .neg a => s!"-{eT a}"
  | .un .not a => s!"~{eT a}"
  | .sym g => s!"&{g.name}"
  | .slot s => s!"&slot{s}"
  | .null => "null"
  | @Expr.ftoi _ w s a => s!"ftoi:{styS (.int w s)}({eT a})"
  | @Expr.itof _ _ _ a => s!"itof({eT a})"
  | _ => "?"

/-- A call's callee. -/
def calleeT : Callee → String
  | .direct f => f.name
  | .indirect p => s!"*{eT p}"

/-- The statements of a lowered body, one line per instruction: the
bit-field accesses with the value's type, their field and the
composite's size; `load` and `store` with their type, address and
alignment (not the load's kind); `set`; `ptrAdd` with its index and
scale (not its `whole` hint); calls with their callee and arguments;
other instructions as `instr`. Every temporary is printed with its
type (`eT`). -/
def acc : Lc.Stmt → List String
  | .instr (.bfload (w := w) (s := s) x p bf sz) =>
    [s!"t{x.idx}:{styS (.int w s)} := bfload @{eT p} {bfS bf} sz{sz}"]
  | .instr (.bfstore p v bf sz i) =>
    [s!"bfstore @{eT p} {eT v} {bfS bf} sz{sz}{if i then " init" else ""}"]
  | .instr (.load (t := t) x p al _) => [s!"t{x.idx}:{styS t} := load @{eT p} al{al}"]
  | .instr (.store p v al) => [s!"store @{eT p} {eT v} al{al}"]
  | .instr (.set (t := t) x e) => [s!"t{x.idx}:{styS t} := {eT e}"]
  | .instr (.ptrAdd x p k sc _) => [s!"t{x.idx}:ptr := ptrAdd {eT p} {eT k} x{sc}"]
  | .instr (.call none f _ as) => [s!"call {calleeT f}({", ".intercalate (as.map (eT ·.2))})"]
  | .instr (.call (some ⟨t, x⟩) f _ as) =>
    [s!"t{x.idx}:{styS t} := call {calleeT f}({", ".intercalate (as.map (eT ·.2))})"]
  | .instr _ => ["instr"]
  | .ret (some ⟨_, e⟩) => [s!"ret {eT e}"]
  | .ret none => ["ret"]
  | .seq a b => acc a ++ acc b
  | .scope sl b => [s!"scope {sl}"] ++ acc b ++ ["end"]
  | .skip => []
  | _ => ["stmt"]

/-- `acc` of function `f`, lowered at the flag `fl` without the source
predicates, if the unit passes the Lc checks; an error's message
otherwise. -/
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

/-- `accOf` at both flags, if they agree; both otherwise. -/
def accBoth (src : String) : List String :=
  let a := accOf src false
  let b := accOf src true
  if a == b then a else a ++ ["--- floats"] ++ b


/-- A structure with an unsigned field, a plain `int` one (signed,
docs/PROFILE.md) and a wide one. -/
def T1 := "struct b { unsigned x : 3; int y : 5; unsigned long z : 40; }; "

/-- The fixture of the evaluation-order tests: a field of a structure
member of a structure reached through a call, updated by an operand
that is a call. -/
def T2 := "struct o { int k; struct b nested; }; struct o *base(void); int rhs(void); "


/-! ### Reads: `bfload` of the field, of its declared type

The layout is the frontend's (`[unit offset/unit size @bit position,
width, signedness]`), the size that of the structure or union. -/
#guard accBoth (T1 ++ "int f(struct b *p) { return p->x; }") =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:u32 := bfload @t0:ptr [0/4 @0 w3u] sz8", "t2:i32 := i32(t1:u32)", "ret t2:i32", "end"]
#guard accBoth (T1 ++ "int f(struct b *p) { return p->y; }") =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:i32 := bfload @t0:ptr [0/4 @3 w5s] sz8", "ret t1:i32", "end"]
#guard accBoth (T1 ++ "long f(struct b *p) { return p->z; }") =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:u64 := bfload @t0:ptr [0/8 @8 w40u] sz8", "t2:i64 := i64(t1:u64)", "ret t2:i64", "end"]
-- A field after a plain member; a field of a union.
#guard accBoth "struct c { int a; int y : 7; }; int f(struct c *p) { return p->y; }" =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:i32 := bfload @t0:ptr [4/4 @0 w7s] sz8", "ret t1:i32", "end"]
#guard accBoth "union u { unsigned x : 4; int a; }; int f(union u *p) { return p->x; }" =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:u32 := bfload @t0:ptr [0/4 @0 w4u] sz4", "t2:i32 := i32(t1:u32)", "ret t2:i32", "end"]
-- A `_Bool` field and an enumerated one (lowered; `Typed` types
-- neither, BF-7 and BF-8), a full-width one.
#guard accBoth "struct d { _Bool b : 1; }; int f(struct d *p) { return p->b; }" =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:u8 := bfload @t0:ptr [0/1 @0 w1u] sz1", "t2:i32 := i32(t1:u8)", "ret t2:i32", "end"]
#guard accBoth "enum E { A, B }; struct i { enum E e : 2; }; int f(struct i *p) { return p->e; }" =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:u32 := bfload @t0:ptr [0/4 @0 w2u] sz4", "t2:i32 := i32(t1:u32)", "ret t2:i32", "end"]
#guard accBoth "struct g { unsigned long a : 1; unsigned long w : 64; }; long f(struct g *p) { return p->w; }" =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:u64 := bfload @t0:ptr [8/8 @0 w64u] sz16", "t2:i64 := i64(t1:u64)", "ret t2:i64", "end"]
-- A packed 64-bit field at bit 1 spans 9 bytes: the lowering emits the
-- access, and the unit is refused before selection by `ShapeExtra.check`
-- (`Select.scaleOkB`, the range guard `Rules.BfSel`; BF-2).
#guard accBoth "struct __attribute__((packed)) h { unsigned a : 1; unsigned long w : 64; }; long f(struct h *p) { return p->w; }" =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:u64 := bfload @t0:ptr [0/9 @1 w64u] sz9", "t2:i64 := i64(t1:u64)", "ret t2:i64", "end"]

/-! ### Assignments: `bfstore` of the converted value, then its read-back

The assignment's value is the field's after the store (C17 6.5.16p3),
read back by a `bfload`. -/
#guard accBoth (T1 ++ "void f(struct b *p) { p->x = 9; }") =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:u32 := u32(9:i32)", "bfstore @t0:ptr t1:u32 [0/4 @0 w3u] sz8", "t2:u32 := bfload @t0:ptr [0/4 @0 w3u] sz8", "end"]
#guard accBoth (T1 ++ "int f(struct b *p) { return p->y = 100; }") =
  ["scope []", "t0:ptr := load @&slot0 al8", "bfstore @t0:ptr 100:i32 [0/4 @3 w5s] sz8", "t1:i32 := bfload @t0:ptr [0/4 @3 w5s] sz8", "ret t1:i32", "end"]
#guard accBoth (T1 ++ "int f(struct b *p, long v) { return p->x = v; }") =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:i64 := load @&slot1 al8", "t2:u32 := u32(t1:i64)", "bfstore @t0:ptr t2:u32 [0/4 @0 w3u] sz8", "t3:u32 := bfload @t0:ptr [0/4 @0 w3u] sz8", "t4:i32 := i32(t3:u32)", "ret t4:i32", "end"]
#guard accBoth (T1 ++ "long f(struct b *p) { return p->z = 1; }") =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:u64 := u64(1:i32)", "bfstore @t0:ptr t1:u64 [0/8 @8 w40u] sz8", "t2:u64 := bfload @t0:ptr [0/8 @8 w40u] sz8", "t3:i64 := i64(t2:u64)", "ret t3:i64", "end"]
-- A field copied to a field of the same type: the value read is stored
-- as it is, with no arithmetic or conversion (an indeterminate one is
-- copied, `Red.bfAssignIndet`), and read back separately.
#guard accBoth "struct b2 { unsigned a : 3; unsigned c : 5; }; int f(struct b2 *p) { return p->c = p->a; }" =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:ptr := load @&slot0 al8", "t2:u32 := bfload @t1:ptr [0/4 @0 w3u] sz4", "bfstore @t0:ptr t2:u32 [0/4 @3 w5u] sz4", "t3:u32 := bfload @t0:ptr [0/4 @3 w5u] sz4", "t4:i32 := i32(t3:u32)", "ret t4:i32", "end"]
-- A floating value assigned is converted to the field's type first
-- (`ftoi`), and that value stored (C17 6.3.1.4p1).
#guard accOf (T1 ++ "void f(struct b *p, double d) { p->x = d; }") true =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:flt := load @&slot1 al8", "t2:u32 := ftoi:u32(t1:flt)", "bfstore @t0:ptr t2:u32 [0/4 @0 w3u] sz8", "t3:u32 := bfload @t0:ptr [0/4 @0 w3u] sz8", "end"]

/-! ### Compound assignments, `++` and `--`: in the computation type

The field is read, converted to the computation type, operated on,
converted back and stored; the value is the read-back, or the old value
for the postfix forms. -/
#guard accBoth (T1 ++ "int f(struct b *p) { return p->x += 5; }") =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:u32 := bfload @t0:ptr [0/4 @0 w3u] sz8", "t2:i32 := i32(t1:u32)", "t3:i32 := (t2:i32 + 5:i32)", "t4:u32 := u32(t3:i32)", "bfstore @t0:ptr t4:u32 [0/4 @0 w3u] sz8", "t5:u32 := bfload @t0:ptr [0/4 @0 w3u] sz8", "t6:i32 := i32(t5:u32)", "ret t6:i32", "end"]
-- The right operand is evaluated before the field is read.
#guard accBoth (T1 ++ "long f(struct b *p, long v) { return p->y *= v; }") =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:i64 := load @&slot1 al8", "t2:i32 := bfload @t0:ptr [0/4 @3 w5s] sz8", "t3:i64 := i64(t2:i32)", "t4:i64 := (t3:i64 * t1:i64)", "t5:i32 := i32(t4:i64)", "bfstore @t0:ptr t5:i32 [0/4 @3 w5s] sz8", "t6:i32 := bfload @t0:ptr [0/4 @3 w5s] sz8", "t7:i64 := i64(t6:i32)", "ret t7:i64", "end"]
-- The designator is evaluated once, then the right operand (a call),
-- then the field is read (C17 6.5.16.2p3).
#guard accBoth (T1 ++ T2 ++ "int f(void) { return base()->nested.y += rhs(); }") =
  ["scope []", "t0:ptr := call base()", "t1:ptr := ptrAdd t0:ptr 8:i64 x1", "t2:i32 := call rhs()", "t3:i32 := bfload @t1:ptr [0/4 @3 w5s] sz8", "t4:i32 := i32(t3:i32)", "t5:i32 := (t4:i32 + t2:i32)", "t6:i32 := i32(t5:i32)", "bfstore @t1:ptr t6:i32 [0/4 @3 w5s] sz8", "t7:i32 := bfload @t1:ptr [0/4 @3 w5s] sz8", "ret t7:i32", "end"]
-- A shift keeps its count's own type (C17 6.5.7p3).
#guard accBoth (T1 ++ "int f(struct b *p, unsigned long n) { return p->x <<= n; }") =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:u64 := load @&slot1 al8", "t2:u32 := bfload @t0:ptr [0/4 @0 w3u] sz8", "t3:i32 := i32(t2:u32)", "t4:i32 := (t3:i32 << t1:u64)", "t5:u32 := u32(t4:i32)", "bfstore @t0:ptr t5:u32 [0/4 @0 w3u] sz8", "t6:u32 := bfload @t0:ptr [0/4 @0 w3u] sz8", "t7:i32 := i32(t6:u32)", "ret t7:i32", "end"]
-- Each of `++` and `--`, prefix and postfix: the prefix forms give the
-- read-back, the postfix ones the value read first.
#guard accBoth (T1 ++ "int f(struct b *p) { return p->x++; }") =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:u32 := bfload @t0:ptr [0/4 @0 w3u] sz8", "t2:i32 := i32(t1:u32)", "t3:i32 := (t2:i32 + 1:i32)", "t4:u32 := u32(t3:i32)", "bfstore @t0:ptr t4:u32 [0/4 @0 w3u] sz8", "t5:u32 := bfload @t0:ptr [0/4 @0 w3u] sz8", "t6:i32 := i32(t1:u32)", "ret t6:i32", "end"]
#guard accBoth (T1 ++ "int f(struct b *p) { return ++p->x; }") =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:u32 := bfload @t0:ptr [0/4 @0 w3u] sz8", "t2:i32 := i32(t1:u32)", "t3:i32 := (t2:i32 + 1:i32)", "t4:u32 := u32(t3:i32)", "bfstore @t0:ptr t4:u32 [0/4 @0 w3u] sz8", "t5:u32 := bfload @t0:ptr [0/4 @0 w3u] sz8", "t6:i32 := i32(t5:u32)", "ret t6:i32", "end"]
#guard accBoth (T1 ++ "int f(struct b *p) { return --p->y; }") =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:i32 := bfload @t0:ptr [0/4 @3 w5s] sz8", "t2:i32 := i32(t1:i32)", "t3:i32 := (t2:i32 - 1:i32)", "t4:i32 := i32(t3:i32)", "bfstore @t0:ptr t4:i32 [0/4 @3 w5s] sz8", "t5:i32 := bfload @t0:ptr [0/4 @3 w5s] sz8", "ret t5:i32", "end"]
#guard accBoth (T1 ++ "int f(struct b *p) { return p->y--; }") =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:i32 := bfload @t0:ptr [0/4 @3 w5s] sz8", "t2:i32 := i32(t1:i32)", "t3:i32 := (t2:i32 - 1:i32)", "t4:i32 := i32(t3:i32)", "bfstore @t0:ptr t4:i32 [0/4 @3 w5s] sz8", "t5:i32 := bfload @t0:ptr [0/4 @3 w5s] sz8", "ret t1:i32", "end"]
-- A 32-bit `unsigned long` field computes in `unsigned int`.
#guard accBoth "struct g { unsigned long z : 32; }; long f(struct g *p) { return p->z++; }" =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:u64 := bfload @t0:ptr [0/8 @0 w32u] sz8", "t2:u32 := u32(t1:u64)", "t3:u32 := (t2:u32 + 1:u32)", "t4:u64 := u64(t3:u32)", "bfstore @t0:ptr t4:u64 [0/8 @0 w32u] sz8", "t5:u64 := bfload @t0:ptr [0/8 @0 w32u] sz8", "t6:i64 := i64(t1:u64)", "ret t6:i64", "end"]
-- These fields wider than `int`'s compute in the frontend's type of the
-- field (`IntKind.bits`), outside the lowering's types (a completeness
-- limit): its `++`, and a compound assignment whose other operand is
-- `int`.
#guard accBoth (T1 ++ "long f(struct b *p) { return p->z++; }") = ["internal: a type outside the lowering's scalar types"]
#guard accBoth (T1 ++ "long f(struct b *p) { return p->z += 1; }") = ["internal: a type outside the lowering's scalar types"]
#guard accBoth "struct g { long z : 33; }; long f(struct g *p) { return p->z++; }" = ["internal: a type outside the lowering's scalar types"]
-- The controls: a full-width field keeps its declared type, and the
-- usual arithmetic conversions give a wide field and an `unsigned long`
-- `unsigned long` (C17 6.3.1.1p2, 6.3.1.8p1).
#guard accBoth "struct g { unsigned long x : 64; }; long f(struct g *p) { return p->x++; }" =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:u64 := bfload @t0:ptr [0/8 @0 w64u] sz8", "t2:u64 := u64(t1:u64)", "t3:u64 := (t2:u64 + 1:u64)", "t4:u64 := u64(t3:u64)", "bfstore @t0:ptr t4:u64 [0/8 @0 w64u] sz8", "t5:u64 := bfload @t0:ptr [0/8 @0 w64u] sz8", "t6:i64 := i64(t1:u64)", "ret t6:i64", "end"]
#guard accBoth (T1 ++ "long f(struct b *p, unsigned long v) { return p->z += v; }") =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:u64 := load @&slot1 al8", "t2:u64 := bfload @t0:ptr [0/8 @8 w40u] sz8", "t3:u64 := u64(t2:u64)", "t4:u64 := (t3:u64 + t1:u64)", "t5:u64 := u64(t4:u64)", "bfstore @t0:ptr t5:u64 [0/8 @8 w40u] sz8", "t6:u64 := bfload @t0:ptr [0/8 @8 w40u] sz8", "t7:i64 := i64(t6:u64)", "ret t7:i64", "end"]
-- A `_Bool` field's read-modify-writes convert back by narrowing, not by
-- `toBool`, as a plain `_Bool`'s do (`Lower.loadI`): the source
-- predicates keep them out (`Slice.notBoolTy`, and `Typed.bfMemberOk`
-- types no `_Bool` field; BF-7 admits them).
#guard accBoth "struct d { _Bool b : 1; }; int f(struct d *p) { return p->b += 2; }" =
  ["scope []", "t0:ptr := load @&slot0 al8", "t1:u8 := bfload @t0:ptr [0/1 @0 w1u] sz1", "t2:i32 := i32(t1:u8)", "t3:i32 := (t2:i32 + 2:i32)", "t4:u8 := u8(t3:i32)", "bfstore @t0:ptr t4:u8 [0/1 @0 w1u] sz1", "t5:u8 := bfload @t0:ptr [0/1 @0 w1u] sz1", "t6:i32 := i32(t5:u8)", "ret t6:i32", "end"]
#guard rejections "struct d { _Bool b : 1; }; int f(struct d *p) { return p->b += 2; }" = ["slice.expr", "slice.expr"]

/-! ### Refused: volatile fields and objects, floating compound
assignments, a declared type outside the lowering's -/

def bfOut : List String := ["internal: a bit-field access outside the lowering's scope"]

#guard accBoth "struct e { volatile unsigned x : 3; }; void f(struct e *p) { p->x = 1; }" = bfOut
#guard accBoth (T1 ++ "int f(volatile struct b *p) { return p->x; }") = bfOut
#guard accBoth (T1 ++ "void f(volatile struct b *p) { p->x += 1; }") = bfOut
#guard accBoth (T1 ++ "void f(volatile struct b *p) { p->x++; }") = bfOut
#guard accOf (T1 ++ "void f(struct b *p) { p->x += 1.5; }") true =
  ["internal: a compound assignment to a bit-field in a floating type"]
#guard accOf (T1 ++ "void f(struct b *p) { p->x += 1.5; }") false = ["internal: an expression outside the lowering's scope"]
#guard accBoth "struct w { unsigned __int128 x : 3; }; int f(struct w *p) { return p->x; }" = bfOut

/-! ### The store's value, read back

The lowered store and read-back are `C.Mem.BFWrite` and `BFRead`
(`InstrStep.bfstore`, `bfload`): over the bytes that hold the field,
`C.bfMerge` then `C.bfValue`. For `int y : 5` at bit 3, storing 16 reads
back -16 (GCC reduces modulo `2 ^ 5`, docs/PROFILE.md), and the
neighbouring bits survive. -/

/-- `T1`'s field `y`. -/
def bfY : Ast.BitFieldLayout := { unitOffset := 0, unitSize := 4, bitPos := 3, width := 5, signed := true }


#guard C.bfValue bfY (C.bfMerge bfY [0xff, 0xff] 16) = -16
#guard C.bfValue bfY (C.bfMerge bfY [0xff, 0xff] 100) = 4
#guard C.bfMerge bfY [0xff, 0xff] 16 = [0x87, 0xff]
#guard C.bfMerge bfY [0x00, 0x00] (-1) = [0xf8, 0x00]


/-! ### Through the source predicates

The intake refuses every bit-field access (`slice.expr`). BF-3 types the
access at `bf := true` (`Typed.checkAt`), and the public `Typed.check`
pins `bf := false` (BF-5 lifts both). -/

/-- `Typed.checkAt` at `bf := true` (with floats and `vol`, as
`Typed.check`), and `Typed.check`. -/
def typedBf (src : String) : Option (Bool × Bool) :=
  match parse src with
  | .ok p => some (Frontend.Typed.checkAt true p false true false true, Frontend.Typed.check p)
  | .error _ => none

#guard rejections (T1 ++ "int f(struct b *p) { return p->x; }") = ["slice.expr"]
#guard typedBf (T1 ++ "int f(struct b *p) { return p->x; }") = some (true, false)

end VerifiedCC.IR.Lc.LowerTestsBitfield
