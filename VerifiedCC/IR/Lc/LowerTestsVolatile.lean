/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.LowerTests

/-!
# Tests of the lowering of volatile accesses (volatile part (c), c-2a-iii)

The lowering makes an access through a volatile-qualified lvalue a
volatile access (`vload`, `vstore`), whatever object the lvalue
designates. Sources are lowered without the source predicates
(`Lower.unit`), which refuse every volatile lvalue for now (`Typed`).
-/

namespace VerifiedCC.IR.Lc.LowerTestsVolatile

open LeanCFrontend VerifiedCC.IR VerifiedCC.Compile VerifiedCC.IR.Lc.LowerTests

/-- An IR type, briefly. -/
def styS : Sty → String
  | .int w s => s!"{if s then "i" else "u"}{w.n}"
  | .ptr => "ptr"
  | .flt _ => "flt"

def kindS : LoadKind → String
  | .plain => ""
  | .char => " char"
  | .fnPtr => " fnptr"

/-- The memory accesses and value flow of a lowered body: each access
with its type, alignment and kind, the temporary it defines and the
address and value it uses. -/
def acc : Lc.Stmt → List String
  | .instr (.load (t := t) x p al k) => [s!"t{x.idx} := load {styS t} @{eNum p} al{al}{kindS k}"]
  | .instr (.vload (t := t) x p al k) => [s!"t{x.idx} := vload {styS t} @{eNum p} al{al}{kindS k}"]
  | .instr (.store (t := t) p v al) => [s!"store {styS t} @{eNum p} {eNum v} al{al}"]
  | .instr (.vstore (t := t) p v al) => [s!"vstore {styS t} @{eNum p} {eNum v} al{al}"]
  | .instr (.init (t := t) _ v _) => [s!"init {styS t} {eNum v}"]
  | .instr (.set x e) => [s!"t{x.idx} := {eShape e}"]
  | .instr (.ptrAdd x p _ sc _) => [s!"t{x.idx} := ptrAdd {eNum p} {sc}"]
  | .instr (.farith ..) => ["farith"]
  | .ret (some ⟨_, e⟩) => [s!"ret {eNum e}"]
  | .ret none => ["ret"]
  | .seq a b => acc a ++ acc b
  | .block b | .scope _ b => acc b
  | _ => []

/-- `acc` of function `f`, lowered at the flag `fl` without the source
predicates; an error's message otherwise. -/
def accOf (src : String) (fl : Bool := false) (f : String := "f") : List String :=
  match parse src with
  | .error e => [e]
  | .ok p => match Lower.unit Target.x86_64_linux p fl with
    | .ok u => match u.funcs.find? (·.name.name == f) with
      | some fn => acc fn.body
      | none => ["no function"]
    | .error (.internal _ m) => [s!"internal: {m}"]
    | .error e => [reprStr e]

-- Volatile part (c) lowering tests (c-2a-iii). Each expected list
-- names the access, its IR type, address temporary, alignment and kind.

/-! ### Reads: `vload` at the type's width and kind, as `load` chooses -/

#guard accOf "int f(volatile int *p) { return *p; }" =
  ["t0 := load ptr @e al8", "t1 := vload i32 @t0 al4", "ret t1"]
-- The same without `volatile`: a plain `load`.
#guard accOf "int f(int *p) { return *p; }" =
  ["t0 := load ptr @e al8", "t1 := load i32 @t0 al4", "ret t1"]
-- Widths and kinds: a signed character read as a character, an unsigned
-- short, a long, a `_Bool` (a plain byte), an unsigned character.
#guard accOf "int f(volatile signed char *a, volatile unsigned short *b, volatile long *c, volatile _Bool *d, volatile unsigned char *e) { return *a + *b + *c + *d + *e; }" =
  ["t0 := load ptr @e al8", "t1 := vload i8 @t0 al1 char", "t2 := conv(t)", "t3 := load ptr @e al8",
   "t4 := vload u16 @t3 al2", "t5 := conv(t)", "t6 := e", "t7 := conv(t)", "t8 := load ptr @e al8",
   "t9 := vload i64 @t8 al8", "t10 := e", "t11 := load ptr @e al8", "t12 := vload u8 @t11 al1", "t13 := conv(t)",
   "t14 := conv(t)", "t15 := e", "t16 := load ptr @e al8", "t17 := vload u8 @t16 al1 char", "t18 := conv(t)",
   "t19 := conv(t)", "t20 := e", "t21 := conv(t)", "ret t21"]
-- A volatile pointer object, read through; the object it points to is
-- not volatile, so the second read is plain.
#guard accOf "int f(int * volatile *pp) { return **pp; }" =
  ["t0 := load ptr @e al8", "t1 := vload ptr @t0 al8", "t2 := load i32 @t1 al4", "ret t2"]
-- A volatile lvalue of a non-volatile object (C-defined): a volatile
-- access all the same.
#guard accOf "int f(void) { int x = 1; return *(volatile int *)&x; }" =
  ["init i32 k", "t0 := vload i32 @e al4", "ret t0"]
-- A discarded read still reads (`v;`, `(void)v;`).
#guard accOf "void f(volatile int *p) { *p; }" = ["t0 := load ptr @e al8", "t1 := vload i32 @t0 al4"]
#guard accOf "void f(volatile int *p) { (void)*p; }" = ["t0 := load ptr @e al8", "t1 := vload i32 @t0 al4"]

/-! ### Simple assignment: `vstore` -/

#guard accOf "void f(volatile short *p, short v) { *p = v; }" =
  ["t0 := load ptr @e al8", "t1 := load i16 @e al2", "vstore i16 @t0 t1 al2"]
-- Its value is the value stored, not read again.
#guard accOf "int f(volatile int *p) { return *p = 3; }" =
  ["t0 := load ptr @e al8", "vstore i32 @t0 k al4", "ret k"]

/-! ### Read-modify-write: decision 26's order

The right operand first (`*q`, read at `t2`), then the read of the
object (`t3`), the computation, and the write. -/

#guard accOf "void f(volatile int *p, volatile int *q) { *p += *q; }" =
  ["t0 := load ptr @e al8", "t1 := load ptr @e al8", "t2 := vload i32 @t1 al4", "t3 := vload i32 @t0 al4",
   "t4 := conv(t)", "t5 := e", "t6 := conv(t)", "vstore i32 @t0 t6 al4"]
-- Postfix: the value read; prefix: the value stored.
#guard accOf "int f(volatile int *p) { return (*p)++; }" =
  ["t0 := load ptr @e al8", "t1 := vload i32 @t0 al4", "t2 := conv(t)", "t3 := e", "t4 := conv(t)",
   "vstore i32 @t0 t4 al4", "ret t1"]
#guard accOf "int f(volatile int *p) { return ++*p; }" =
  ["t0 := load ptr @e al8", "t1 := vload i32 @t0 al4", "t2 := conv(t)", "t3 := e", "t4 := conv(t)",
   "vstore i32 @t0 t4 al4", "ret t4"]
#guard accOf "int f(volatile unsigned char *p) { return --*p; }" =
  ["t0 := load ptr @e al8", "t1 := vload u8 @t0 al1 char", "t2 := conv(t)", "t3 := e", "t4 := conv(t)",
   "vstore u8 @t0 t4 al1", "t5 := conv(t)", "ret t5"]
-- On a volatile pointer object.
#guard accOf "void f(int * volatile *pp) { *pp += 2; }" =
  ["t0 := load ptr @e al8", "t1 := vload ptr @t0 al8", "t2 := conv(c)", "t3 := ptrAdd t1 4", "vstore ptr @t0 t3 al8"]
#guard accOf "int *f(int * volatile *pp) { return (*pp)++; }" =
  ["t0 := load ptr @e al8", "t1 := vload ptr @t0 al8", "t2 := ptrAdd t1 4", "vstore ptr @t0 t2 al8", "ret t1"]
#guard accOf "int *f(int * volatile *pp) { return --*pp; }" =
  ["t0 := load ptr @e al8", "t1 := vload ptr @t0 al8", "t2 := ptrAdd t1 4", "vstore ptr @t0 t2 al8", "ret t2"]

/-! ### Refused: floating, aggregate, function-pointer and bit-field accesses -/

def volScalar : List String := ["internal: a volatile access outside the lowering's scalar types"]

#guard accOf "double f(volatile double *p) { return *p; }" true = volScalar
#guard accOf "void f(volatile double *p) { *p = 1.0; }" true = volScalar
#guard accOf "void f(volatile float *p) { (*p)++; }" true = volScalar
#guard accOf "void f(volatile int *p) { *p += 1.5; }" true =
  ["internal: a volatile compound assignment in a floating type"]
#guard accOf "struct s { int a; int b; }; void f(volatile struct s *p, struct s *q) { *p = *q; }" =
  ["internal: a volatile structure assignment"]
#guard accOf "struct s { int a; int b; }; void f(struct s *p, volatile struct s *q) { *p = *q; }" =
  ["internal: a volatile structure assignment"]
#guard accOf "typedef void fn(void); fn *f(fn * volatile *pp) { return *pp; }" = volScalar
#guard accOf "typedef void fn(void); void f(fn * volatile *pp, fn *g) { *pp = g; }" = volScalar
-- Bit-fields are outside the lowering, volatile or not.
#guard accOf "struct b { volatile unsigned x : 3; }; int f(struct b *p) { return p->x; }" =
  ["internal: an lvalue outside the lowering's scope"]

end VerifiedCC.IR.Lc.LowerTestsVolatile
