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
field whose declared type is outside the lowering's integer types.

These sources are lowered without the source predicates (`Lower.unit`):
`Typed` types no bit-field member until BF-5, which the last section
checks.
-/

namespace VerifiedCC.IR.Lc.LowerTestsBitfield

open LeanCFrontend VerifiedCC.IR VerifiedCC.Compile VerifiedCC.IR.Lc.LowerTests
open VerifiedCC.IR.Lc.LowerTestsVolatile (styS eF)

/-- A field's layout: its unit's offset and size, bit position, width
and signedness. -/
def bfS (bf : Ast.BitFieldLayout) : String :=
  s!"[{bf.unitOffset}/{bf.unitSize} @{bf.bitPos} w{bf.width}{if bf.signed then "s" else "u"}]"

/-- The statements of a lowered body, one line per instruction: the
bit-field accesses with their field, the composite's size and the
value's type; plain accesses and `set`s as in `LowerTestsVolatile.acc`;
other instructions as `instr`. -/
def acc : Lc.Stmt → List String
  | .instr (.bfload (w := w) (s := s) x p bf sz) =>
    [s!"t{x.idx} := bfload {styS (.int w s)} @{eF p} {bfS bf} sz{sz}"]
  | .instr (.bfstore (w := w) (s := s) p v bf sz i) =>
    [s!"bfstore {styS (.int w s)} @{eF p} {eF v} {bfS bf} sz{sz}{if i then " init" else ""}"]
  | .instr (.load (t := t) x p al _) => [s!"t{x.idx} := load {styS t} @{eF p} al{al}"]
  | .instr (.store (t := t) p v al) => [s!"store {styS t} @{eF p} {eF v} al{al}"]
  | .instr (.set x e) => [s!"t{x.idx} := {eF e}"]
  | .instr (.ptrAdd x p k sc _) => [s!"t{x.idx} := ptrAdd {eF p} {eF k} x{sc}"]
  | .instr _ => ["instr"]
  | .ret (some ⟨_, e⟩) => [s!"ret {eF e}"]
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

/-! ### Reads: `bfload` of the field, of its declared type

The layout is the frontend's (`[unit offset/unit size @bit position,
width, signedness]`), the size that of the structure or union. -/

#guard accBoth (T1 ++ "int f(struct b *p) { return p->x; }") =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := bfload u32 @t0 [0/4 @0 w3u] sz8", "t2 := i32(t1)", "ret t2", "end"]
#guard accBoth (T1 ++ "int f(struct b *p) { return p->y; }") =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := bfload i32 @t0 [0/4 @3 w5s] sz8", "ret t1", "end"]
#guard accBoth (T1 ++ "long f(struct b *p) { return p->z; }") =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := bfload u64 @t0 [0/8 @8 w40u] sz8", "t2 := i64(t1)", "ret t2", "end"]
-- A field after a plain member; a field of a union.
#guard accBoth "struct c { int a; int y : 7; }; int f(struct c *p) { return p->y; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := bfload i32 @t0 [4/4 @0 w7s] sz8", "ret t1", "end"]
#guard accBoth "union u { unsigned x : 4; int a; }; int f(union u *p) { return p->x; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := bfload u32 @t0 [0/4 @0 w4u] sz4", "t2 := i32(t1)", "ret t2", "end"]
-- A `_Bool` field and an enumerated one (lowered; `Typed` types
-- neither, BF-7 and BF-8), a full-width one.
#guard accBoth "struct d { _Bool b : 1; }; int f(struct d *p) { return p->b; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := bfload u8 @t0 [0/1 @0 w1u] sz1", "t2 := i32(t1)", "ret t2", "end"]
#guard accBoth "enum E { A, B }; struct i { enum E e : 2; }; int f(struct i *p) { return p->e; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := bfload u32 @t0 [0/4 @0 w2u] sz4", "t2 := i32(t1)", "ret t2", "end"]
#guard accBoth "struct g { unsigned long a : 1; unsigned long w : 64; }; long f(struct g *p) { return p->w; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := bfload u64 @t0 [8/8 @0 w64u] sz16", "t2 := i64(t1)", "ret t2", "end"]
-- A packed 64-bit field at bit 1 spans 9 bytes: the lowering emits the
-- access, which selection refuses (BF-2, `Rules.bfLoadRule`).
#guard accBoth "struct __attribute__((packed)) h { unsigned a : 1; unsigned long w : 64; }; long f(struct h *p) { return p->w; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := bfload u64 @t0 [0/9 @1 w64u] sz9", "t2 := i64(t1)", "ret t2", "end"]

/-! ### Assignments: `bfstore` of the converted value, then its read-back

The assignment's value is the field's after the store (C17 6.5.16p3),
read back by a `bfload`. -/

#guard accBoth (T1 ++ "void f(struct b *p) { p->x = 9; }") =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := u32(9:i32)", "bfstore u32 @t0 t1 [0/4 @0 w3u] sz8",
   "t2 := bfload u32 @t0 [0/4 @0 w3u] sz8", "end"]
#guard accBoth (T1 ++ "int f(struct b *p) { return p->y = 100; }") =
  ["scope []", "t0 := load ptr @&slot0 al8", "bfstore i32 @t0 100:i32 [0/4 @3 w5s] sz8",
   "t1 := bfload i32 @t0 [0/4 @3 w5s] sz8", "ret t1", "end"]
#guard accBoth (T1 ++ "int f(struct b *p, long v) { return p->x = v; }") =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := load i64 @&slot1 al8", "t2 := u32(t1)",
   "bfstore u32 @t0 t2 [0/4 @0 w3u] sz8", "t3 := bfload u32 @t0 [0/4 @0 w3u] sz8", "t4 := i32(t3)", "ret t4", "end"]
#guard accBoth (T1 ++ "long f(struct b *p) { return p->z = 1; }") =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := u64(1:i32)", "bfstore u64 @t0 t1 [0/8 @8 w40u] sz8",
   "t2 := bfload u64 @t0 [0/8 @8 w40u] sz8", "t3 := i64(t2)", "ret t3", "end"]

/-! ### Compound assignments, `++` and `--`: in the computation type

The field is read, converted to the computation type, operated on,
converted back and stored; the value is the read-back, or the old value
for the postfix forms. -/

#guard accBoth (T1 ++ "int f(struct b *p) { return p->x += 5; }") =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := bfload u32 @t0 [0/4 @0 w3u] sz8", "t2 := i32(t1)",
   "t3 := (t2 + 5:i32)", "t4 := u32(t3)", "bfstore u32 @t0 t4 [0/4 @0 w3u] sz8", "t5 := bfload u32 @t0 [0/4 @0 w3u] sz8",
   "t6 := i32(t5)", "ret t6", "end"]
-- The right operand is evaluated before the field is read.
#guard accBoth (T1 ++ "long f(struct b *p, long v) { return p->y *= v; }") =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := load i64 @&slot1 al8", "t2 := bfload i32 @t0 [0/4 @3 w5s] sz8",
   "t3 := i64(t2)", "t4 := (t3 * t1)", "t5 := i32(t4)", "bfstore i32 @t0 t5 [0/4 @3 w5s] sz8",
   "t6 := bfload i32 @t0 [0/4 @3 w5s] sz8", "t7 := i64(t6)", "ret t7", "end"]
#guard accBoth (T1 ++ "int f(struct b *p) { return p->x++; }") =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := bfload u32 @t0 [0/4 @0 w3u] sz8", "t2 := i32(t1)",
   "t3 := (t2 + 1:i32)", "t4 := u32(t3)", "bfstore u32 @t0 t4 [0/4 @0 w3u] sz8", "t5 := bfload u32 @t0 [0/4 @0 w3u] sz8",
   "t6 := i32(t1)", "ret t6", "end"]
#guard accBoth (T1 ++ "int f(struct b *p) { return --p->y; }") =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := bfload i32 @t0 [0/4 @3 w5s] sz8", "t2 := i32(t1)",
   "t3 := (t2 - 1:i32)", "t4 := i32(t3)", "bfstore i32 @t0 t4 [0/4 @3 w5s] sz8", "t5 := bfload i32 @t0 [0/4 @3 w5s] sz8",
   "ret t5", "end"]
-- A 32-bit `unsigned long` field computes in `unsigned int`.
#guard accBoth "struct g { unsigned long z : 32; }; long f(struct g *p) { return p->z++; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := bfload u64 @t0 [0/8 @0 w32u] sz8", "t2 := u32(t1)",
   "t3 := (t2 + 1:u32)", "t4 := u64(t3)", "bfstore u64 @t0 t4 [0/8 @0 w32u] sz8",
   "t5 := bfload u64 @t0 [0/8 @0 w32u] sz8", "t6 := i64(t1)", "ret t6", "end"]
-- A field wider than `int`'s computes in the frontend's type of the
-- field, which is outside the lowering's types (a completeness limit).
#guard accBoth (T1 ++ "long f(struct b *p) { return p->z++; }") = ["internal: a type outside the lowering's scalar types"]
#guard accBoth (T1 ++ "long f(struct b *p) { return p->z += 1; }") = ["internal: a type outside the lowering's scalar types"]
#guard accBoth "struct g { long z : 33; }; long f(struct g *p) { return p->z++; }" =
  ["internal: a type outside the lowering's scalar types"]
-- A `_Bool` field's read-modify-writes convert back by narrowing, not by
-- `toBool`, as a plain `_Bool`'s do (`Lower.loadI`): the source
-- predicates keep them out (`Slice.notBoolTy`, and `Typed.bfMemberOk`
-- types no `_Bool` field; BF-7 admits them).
#guard accBoth "struct d { _Bool b : 1; }; int f(struct d *p) { return p->b += 2; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := bfload u8 @t0 [0/1 @0 w1u] sz1", "t2 := i32(t1)",
   "t3 := (t2 + 2:i32)", "t4 := u8(t3)", "bfstore u8 @t0 t4 [0/1 @0 w1u] sz1", "t5 := bfload u8 @t0 [0/1 @0 w1u] sz1",
   "t6 := i32(t5)", "ret t6", "end"]
#guard rejections "struct d { _Bool b : 1; }; int f(struct d *p) { return p->b += 2; }" = ["slice.expr", "slice.expr"]

/-! ### Refused: volatile fields and objects, floating compound assignments -/

def bfOut : List String := ["internal: a bit-field access outside the lowering's scope"]

#guard accBoth "struct e { volatile unsigned x : 3; }; void f(struct e *p) { p->x = 1; }" = bfOut
#guard accBoth (T1 ++ "int f(volatile struct b *p) { return p->x; }") = bfOut
#guard accBoth (T1 ++ "void f(volatile struct b *p) { p->x += 1; }") = bfOut
#guard accBoth (T1 ++ "void f(volatile struct b *p) { p->x++; }") = bfOut
#guard accOf (T1 ++ "void f(struct b *p) { p->x += 1.5; }") true =
  ["internal: a compound assignment to a bit-field in a floating type"]
#guard accOf (T1 ++ "void f(struct b *p) { p->x += 1.5; }") false =
  ["internal: an expression outside the lowering's scope"]
-- A floating value assigned is converted to the field's type first.
#guard accOf (T1 ++ "void f(struct b *p, double d) { p->x = d; }") true =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := load flt @&slot1 al8", "t2 := ?",
   "bfstore u32 @t0 t2 [0/4 @0 w3u] sz8", "t3 := bfload u32 @t0 [0/4 @0 w3u] sz8", "end"]

/-! ### Through the source predicates: no bit-field member is typed yet

`Typed` types none at any flag (BF-5 admits them). -/

#guard typedFlags (T1 ++ "int f(struct b *p) { return p->x; }") = some [false, false, false, false, false, false, false, false]

end VerifiedCC.IR.Lc.LowerTestsBitfield
