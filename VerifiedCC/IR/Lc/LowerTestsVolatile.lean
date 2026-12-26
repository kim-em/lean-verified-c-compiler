/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.LowerTests
import VerifiedCC.C.SemTestsVolatile
import VerifiedCC.Proof.Lower.VolSim
import VerifiedCC.Proof.Lower.ExprInit

/-!
# Tests of the lowering of volatile accesses (volatile part (c), c-2a-iii)

The lowering makes an access through a volatile-qualified lvalue a
volatile access (`vload`, `vstore`), whatever object the lvalue
designates. Most sources here are lowered without the source predicates
(`Lower.unit`); the source predicates refuse every volatile lvalue for
now (`Typed`), which the last section checks through `lower`.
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
  | .entry => " entry"

def cmpS : Cmp → String
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

def binS : IntBin → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .rem => "%"
  | .and => "&" | .or => "|" | .xor => "^"

/-- An IR expression: temporaries, constants with their type (signed
ones as integers), slot and symbol addresses, null, the integer
operators (arithmetic, shifts, comparisons with their predicate,
negation, complement, `!`), conversions with the type converted to,
floating constants (their bits) and truth values; other floating forms
as `?`. -/
def eF {t : Sty} : Expr t → String
  | .temp x => s!"t{x.idx}"
  | @Expr.const w s v => s!"{if s then toString v.toInt else toString v.toNat}:{styS (.int w s)}"
  | .bin op a b => s!"({eF a} {binS op} {eF b})"
  | @Expr.conv _ w' _ s' a => s!"{styS (.int w' s')}({eF a})"
  | .cmp op a b => s!"({eF a} {cmpS op} {eF b})"
  | .shift op a n => s!"({eF a} {match op with | .shl => "<<" | .shr => ">>"} {eF n})"
  | .lnot a => s!"!{eF a}"
  | .un .neg a => s!"-{eF a}"
  | .un .not a => s!"~{eF a}"
  | .sym g => s!"&{g.name}"
  | .slot s => s!"&slot{s}"
  | .null => "null"
  | .fconst b => s!"f{b.toNat}"
  | .ftruth a => s!"ftruth({eF a})"
  | _ => "?"

/-- A call's callee. -/
def calleeS : Callee → String
  | .direct f => f.name
  | .indirect p => s!"*{eF p}"

/-- The statements of a lowered body, one line per instruction: an
access with its type, address, value, alignment and kind; a `set` with
its expression; `ptrAdd` with its index, scale and `whole` hint; a call
with its callee and arguments; other instructions as `instr`. Every
control form is kept, with its body between it and `end`. -/
def acc : Lc.Stmt → List String
  | .instr (.load (t := t) x p al k) => [s!"t{x.idx} := load {styS t} @{eF p} al{al}{kindS k}"]
  | .instr (.vload (t := t) x p al k) => [s!"t{x.idx} := vload {styS t} @{eF p} al{al}{kindS k}"]
  | .instr (.store (t := t) p v al) => [s!"store {styS t} @{eF p} {eF v} al{al}"]
  | .instr (.vstore (t := t) p v al) => [s!"vstore {styS t} @{eF p} {eF v} al{al}"]
  | .instr (.init (t := t) p v al) => [s!"init {styS t} @{eF p} {eF v} al{al}"]
  | .instr (.set x e) => [s!"t{x.idx} := {eF e}"]
  | .instr (.ptrAdd x p k sc wh) => [s!"t{x.idx} := ptrAdd {eF p} {eF k} x{sc} whole {wh}"]
  | .instr (.ptrTruth x p) => [s!"t{x.idx} := truth {eF p}"]
  | .instr (.call none f _ as) => [s!"call {calleeS f}({", ".intercalate (as.map (eF ·.2))})"]
  | .instr (.call (some ⟨_, x⟩) f _ as) => [s!"t{x.idx} := call {calleeS f}({", ".intercalate (as.map (eF ·.2))})"]
  | .instr _ => ["instr"]
  | .ret (some ⟨_, e⟩) => [s!"ret {eF e}"]
  | .ret none => ["ret"]
  | .seq a b => acc a ++ acc b
  | .ite c a b => [s!"if {eF c}"] ++ acc a ++ ["else"] ++ acc b ++ ["end"]
  | .block b => ["block"] ++ acc b ++ ["end"]
  | .loop b => ["loop"] ++ acc b ++ ["end"]
  | .scope sl b => [s!"scope {sl}"] ++ acc b ++ ["end"]
  | .label l b => [s!"label {l}"] ++ acc b ++ ["end"]
  | .switch e b => [s!"switch {eF e}"] ++ acc b ++ ["end"]
  | .case l lo hi b => [s!"case {l} {lo}..{hi}"] ++ acc b ++ ["end"]
  | .dflt l b => [s!"default {l}"] ++ acc b ++ ["end"]
  | .exit n => [s!"exit {n}"]
  | .goto l _ => [s!"goto {l}"]
  | .trap => ["trap"]
  | .skip => []
  | _ => ["stmt"]

/-- `acc` of function `f`, lowered at the flag `fl` without the source
predicates, if the unit passes the Lc checks (`Lc.Unit.check`); an
error's message otherwise. -/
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

-- Volatile part (c) lowering tests (c-2a-iii).

/-! ### Reads: `vload` at the type's width and kind, as `load` chooses

Each test runs at both flags (`accBoth`), which agree. -/

#guard accBoth "int f(volatile int *p) { return *p; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := vload i32 @t0 al4 char", "ret t1", "end"]
-- The same without `volatile`: a plain `load`.
#guard accBoth "int f(int *p) { return *p; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := load i32 @t0 al4 char", "ret t1", "end"]
-- Widths and kinds: a signed character read as a character, an unsigned
-- short, a long, a `_Bool` (a plain byte), an unsigned character.
#guard accBoth "int f(volatile signed char *a, volatile unsigned short *b, volatile long *c, volatile _Bool *d, volatile unsigned char *e) { return *a + *b + *c + *d + *e; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := vload i8 @t0 al1 char", "t2 := i32(t1)", "t3 := load ptr @&slot1 al8 char",
   "t4 := vload u16 @t3 al2 char", "t5 := i32(t4)", "t6 := (t2 + t5)", "t7 := i64(t6)", "t8 := load ptr @&slot2 al8 char",
   "t9 := vload i64 @t8 al8 char", "t10 := (t7 + t9)", "t11 := load ptr @&slot3 al8 char", "t12 := vload u8 @t11 al1",
   "t13 := i32(t12)", "t14 := i64(t13)", "t15 := (t10 + t14)", "t16 := load ptr @&slot4 al8 char",
   "t17 := vload u8 @t16 al1 char", "t18 := i32(t17)", "t19 := i64(t18)", "t20 := (t15 + t19)", "t21 := i32(t20)",
   "ret t21", "end"]
-- A volatile pointer object, read through; the object it points to is
-- not volatile, so the second read is plain.
#guard accBoth "int f(int * volatile *pp) { return **pp; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := vload ptr @t0 al8 char", "t2 := load i32 @t1 al4 char", "ret t2", "end"]
-- A volatile lvalue of a non-volatile object (C-defined): a volatile
-- access all the same.
#guard accBoth "int f(void) { int x = 1; return *(volatile int *)&x; }" =
  ["scope [0]", "init i32 @&slot0 1:i32 al4", "t0 := vload i32 @&slot0 al4 char", "ret t0", "end"]
-- A discarded read still reads (`v;`, `(void)v;`).
#guard accBoth "void f(volatile int *p) { *p; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := vload i32 @t0 al4 char", "end"]
#guard accBoth "void f(volatile int *p) { (void)*p; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := vload i32 @t0 al4 char", "end"]
-- Only where evaluated: under the branch of `&&` and of `?:` that
-- evaluates it, and not at all as the operand of `sizeof`.
#guard accBoth "int f(int c, volatile int *p) { return c && *p; }" =
  ["scope []", "t0 := load i32 @&slot0 al4 char", "if t0", "t2 := load ptr @&slot1 al8 char", "t3 := vload i32 @t2 al4 char",
   "t1 := (t3 != 0:i32)", "else", "t1 := 0:i32", "end", "ret t1", "end"]
#guard accBoth "int f(int c, volatile int *p, volatile int *q) { return c ? *p : *q; }" =
  ["scope []", "t0 := load i32 @&slot0 al4 char", "if t0", "t2 := load ptr @&slot1 al8 char", "t3 := vload i32 @t2 al4 char", "t1 := t3",
   "else", "t4 := load ptr @&slot2 al8 char", "t5 := vload i32 @t4 al4 char", "t1 := t5", "end", "ret t1", "end"]
#guard accBoth "int f(int c, volatile int *p) { return c || *p; }" =
  ["scope []", "t0 := load i32 @&slot0 al4 char", "if t0", "t1 := 1:i32", "else", "t2 := load ptr @&slot1 al8 char",
   "t3 := vload i32 @t2 al4 char", "t1 := (t3 != 0:i32)", "end", "ret t1", "end"]
#guard accBoth "unsigned long f(volatile int *p) { return sizeof *p; }" =
  ["scope []", "ret 4:u64", "end"]
-- Forming an address reads nothing.
#guard accBoth "volatile int *f(volatile int *p) { return &*p; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "ret t0", "end"]
-- A named volatile object, read in a discarded expression and as the
-- left operand of a comma.
#guard accBoth "int f(void) { volatile int v; v = 7; v; (void)v; return (v, 0); }" =
  ["scope [0]", "vstore i32 @&slot0 7:i32 al4", "t0 := vload i32 @&slot0 al4 char", "t1 := vload i32 @&slot0 al4 char",
   "t2 := vload i32 @&slot0 al4 char", "ret 0:i32", "end"]
-- The qualifier of each lvalue: a member inherits its structure's;
-- both reads of `**pp` are volatile; a cast-qualified lvalue of a
-- plain object is written and updated volatilely.
#guard accBoth "struct S { int x; int y; }; int f(volatile struct S *p) { return p->y; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := ptrAdd t0 4:i64 x1 whole (some 8)", "t2 := vload i32 @t1 al4 char",
   "ret t2", "end"]
#guard accBoth "int f(volatile int * volatile *pp) { return **pp; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := vload ptr @t0 al8 char", "t2 := vload i32 @t1 al4 char", "ret t2", "end"]
#guard accBoth "void f(int *p) { *(volatile int *)p = 5; *(volatile int *)p += 1; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "vstore i32 @t0 5:i32 al4", "t1 := load ptr @&slot0 al8 char",
   "t2 := vload i32 @t1 al4 char", "t3 := i32(t2)", "t4 := (t3 + 1:i32)", "t5 := i32(t4)", "vstore i32 @t1 t5 al4", "end"]

/-! ### Simple assignment: `vstore` of the converted value, which is the
expression's value (not read again) -/

#guard accBoth "void f(volatile short *p, short v) { *p = v; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := load i16 @&slot1 al2 char", "vstore i16 @t0 t1 al2", "end"]
#guard accBoth "int f(volatile int *p) { return *p = 3; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "vstore i32 @t0 3:i32 al4", "ret 3:i32", "end"]
-- To a `_Bool`: 256 converts to 1 (`cmp(256, 0)`); to a pointer: null.
#guard accBoth "int f(volatile _Bool *p) { return *p = 256; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := u8((256:i32 != 0:i32))", "vstore u8 @t0 t1 al1", "t2 := i32(t1)",
   "ret t2", "end"]
#guard accBoth "int *f(int * volatile *p) { return *p = 0; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "vstore ptr @t0 null al8", "ret null", "end"]
-- To a `_Bool` from a pointer (null is 0) and, with floats, from a
-- `double`.
#guard accBoth "int f(volatile _Bool *b, int *q) { return *b = q; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := load ptr @&slot1 al8 char", "t2 := truth t1", "t3 := u8((t2 != 0:i32))",
   "vstore u8 @t0 t3 al1", "t4 := i32(t3)", "ret t4", "end"]
#guard accOf "int f(volatile _Bool *b) { return *b = 0.5; }" true =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := u8((ftruth(f4602678819172646912) != 0:i32))", "vstore u8 @t0 t1 al1",
   "t2 := i32(t1)", "ret t2", "end"]

/-! ### Read-modify-write: decision 26's order

The designator first (`p`, once), the right operand (`*q`, read at `t2`;
a call at `t1`), then the read of the object, the computation, and the
write. The value of a compound assignment and of a prefix `++`/`--` is
the value stored; of a postfix one, the value read. -/

#guard accBoth "int f(volatile int *p, volatile int *q) { return *p += *q; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := load ptr @&slot1 al8 char", "t2 := vload i32 @t1 al4 char",
   "t3 := vload i32 @t0 al4 char", "t4 := i32(t3)", "t5 := (t4 + t2)", "t6 := i32(t5)", "vstore i32 @t0 t6 al4", "ret t6",
   "end"]
#guard accBoth "int g(void); int f(volatile int *p) { return *p += g(); }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := call g()", "t2 := vload i32 @t0 al4 char", "t3 := i32(t2)",
   "t4 := (t3 + t1)", "t5 := i32(t4)", "vstore i32 @t0 t5 al4", "ret t5", "end"]
#guard accBoth "int f(volatile int *p) { return *p -= 5; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := vload i32 @t0 al4 char", "t2 := i32(t1)", "t3 := (t2 - 5:i32)",
   "t4 := i32(t3)", "vstore i32 @t0 t4 al4", "ret t4", "end"]
-- Narrowing to the object's width: a character read, the promoted
-- addition, a byte store, whose value is the expression's.
#guard accBoth "int f(volatile unsigned char *p) { return *p += 200; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := vload u8 @t0 al1 char", "t2 := i32(t1)", "t3 := (t2 + 200:i32)",
   "t4 := u8(t3)", "vstore u8 @t0 t4 al1", "t5 := i32(t4)", "ret t5", "end"]
-- Shifts, both ways, by a count of another type.
#guard accBoth "int f(volatile int *p, long n) { return *p <<= n; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := load i64 @&slot1 al8 char", "t2 := vload i32 @t0 al4 char", "t3 := i32(t2)",
   "t4 := (t3 << t1)", "t5 := i32(t4)", "vstore i32 @t0 t5 al4", "ret t5", "end"]
#guard accBoth "int f(volatile int *p, long n) { return *p >>= n; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := load i64 @&slot1 al8 char", "t2 := vload i32 @t0 al4 char", "t3 := i32(t2)",
   "t4 := (t3 >> t1)", "t5 := i32(t4)", "vstore i32 @t0 t5 al4", "ret t5", "end"]
-- The right operand's call, with its argument, before the read.
#guard accBoth "int g(volatile int *); int f(volatile int *p) { return *p += g(p); }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := load ptr @&slot0 al8 char", "t2 := call g(t1)", "t3 := vload i32 @t0 al4 char",
   "t4 := i32(t3)", "t5 := (t4 + t2)", "t6 := i32(t5)", "vstore i32 @t0 t6 al4", "ret t6", "end"]
-- A designator with a side effect is evaluated once: `(*pp)++` updates
-- `*pp` before the read, and the read and the write use its old value.
#guard accBoth "void f(volatile int **pp) { *(*pp)++ += 1; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := load ptr @t0 al8 char", "t2 := ptrAdd t1 1:i64 x4 whole none",
   "store ptr @t0 t2 al8", "t3 := vload i32 @t1 al4 char", "t4 := i32(t3)", "t5 := (t4 + 1:i32)", "t6 := i32(t5)",
   "vstore i32 @t1 t6 al4", "end"]
#guard accBoth "int f(volatile int *p) { return (*p)++; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := vload i32 @t0 al4 char", "t2 := i32(t1)", "t3 := (t2 + 1:i32)",
   "t4 := i32(t3)", "vstore i32 @t0 t4 al4", "ret t1", "end"]
#guard accBoth "int f(volatile int *p) { return ++*p; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := vload i32 @t0 al4 char", "t2 := i32(t1)", "t3 := (t2 + 1:i32)",
   "t4 := i32(t3)", "vstore i32 @t0 t4 al4", "ret t4", "end"]
#guard accBoth "int f(volatile int *p) { return (*p)--; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := vload i32 @t0 al4 char", "t2 := i32(t1)", "t3 := (t2 - 1:i32)",
   "t4 := i32(t3)", "vstore i32 @t0 t4 al4", "ret t1", "end"]
#guard accBoth "int f(volatile unsigned char *p) { return --*p; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := vload u8 @t0 al1 char", "t2 := i32(t1)", "t3 := (t2 - 1:i32)",
   "t4 := u8(t3)", "vstore u8 @t0 t4 al1", "t5 := i32(t4)", "ret t5", "end"]
-- On a volatile pointer object: the index is read before the object.
#guard accBoth "int *f(int * volatile *pp) { return *pp += 2; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := vload ptr @t0 al8 char", "t2 := i64(2:i32)",
   "t3 := ptrAdd t1 t2 x4 whole none", "vstore ptr @t0 t3 al8", "ret t3", "end"]
#guard accBoth "int *f(int * volatile *pp, volatile int *i) { return *pp -= *i; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := load ptr @&slot1 al8 char", "t2 := vload i32 @t1 al4 char",
   "t3 := vload ptr @t0 al8 char", "t4 := i64(t2)", "t5 := -t4", "t6 := ptrAdd t3 t5 x4 whole none", "vstore ptr @t0 t6 al8",
   "ret t6", "end"]
#guard accBoth "int *f(int * volatile *pp) { return (*pp)++; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := vload ptr @t0 al8 char", "t2 := ptrAdd t1 1:i64 x4 whole none",
   "vstore ptr @t0 t2 al8", "ret t1", "end"]
#guard accBoth "int *f(int * volatile *pp) { return --*pp; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := vload ptr @t0 al8 char", "t2 := ptrAdd t1 -1:i64 x4 whole none",
   "vstore ptr @t0 t2 al8", "ret t2", "end"]
#guard accBoth "int *f(int * volatile *pp) { return ++*pp; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := vload ptr @t0 al8 char", "t2 := ptrAdd t1 1:i64 x4 whole none",
   "vstore ptr @t0 t2 al8", "ret t2", "end"]
#guard accBoth "int *f(int * volatile *pp) { return (*pp)--; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := vload ptr @t0 al8 char", "t2 := ptrAdd t1 -1:i64 x4 whole none",
   "vstore ptr @t0 t2 al8", "ret t1", "end"]

/-! ### Refused: floating, aggregate, function-pointer and bit-field
accesses, and read-modify-writes of a `_Bool` -/

def volScalar : List String := ["internal: a volatile access outside the lowering's scalar types"]
def volBool : List String := ["internal: a volatile read-modify-write of a _Bool"]
def volAgg : List String := ["internal: a volatile structure or union assignment"]

#guard accOf "double f(volatile double *p) { return *p; }" true = volScalar
#guard accOf "void f(volatile double *p) { *p = 1.0; }" true = volScalar
#guard accOf "void f(volatile float *p) { (*p)++; }" true = volScalar
#guard accOf "void f(volatile int *p) { *p += 1.5; }" true =
  ["internal: a volatile compound assignment in a floating type"]
-- Overlaps: a floating destination meets the access-type refusal
-- first, a `_Bool` one the read-modify-write refusal; without floats, the
-- floating forms are refused by the types.
#guard accOf "void f(volatile float *p) { *p += 1.0f; }" true = volScalar
#guard accOf "void f(volatile _Bool *p) { *p += 1.5; }" true = volBool
#guard accOf "double f(volatile double *p) { return *p; }" false =
  ["internal: the function 'f' has a type outside the lowering's"]
#guard accOf "void f(volatile int *p) { *p += 1.5; }" false =
  ["internal: an expression outside the lowering's scope"]
-- `_Bool`: the integer read-modify-writes would narrow, not convert to 1.
#guard accBoth "int f(volatile _Bool *p) { return *p += 256; }" = volBool
#guard accBoth "int f(volatile _Bool *p) { return ++*p; }" = volBool
#guard accBoth "int f(volatile _Bool *p) { return (*p)--; }" = volBool
-- Structure and union copies, either side volatile.
#guard accBoth "struct s { int a; int b; }; void f(volatile struct s *p, struct s *q) { *p = *q; }" =
  volAgg
#guard accBoth "struct s { int a; int b; }; void f(struct s *p, volatile struct s *q) { *p = *q; }" =
  volAgg
#guard accBoth "union u { int a; unsigned b; }; void f(volatile union u *p, union u *q) { *p = *q; }" =
  volAgg
#guard accBoth "union u { int a; unsigned b; }; void f(union u *p, volatile union u *q) { *p = *q; }" =
  volAgg
#guard accBoth "typedef void fn(void); fn *f(fn * volatile *pp) { return *pp; }" = volScalar
#guard accBoth "typedef void fn(void); void f(fn * volatile *pp, fn *g) { *pp = g; }" = volScalar
-- GNU arithmetic on a volatile function pointer.
#guard accBoth "typedef void fn(void); void f(fn * volatile *pp) { (*pp)++; }" = volScalar
#guard accBoth "typedef void fn(void); void f(fn * volatile *pp) { *pp += 1; }" = volScalar
-- An overflow builtin storing through a volatile lvalue (`Red.overflow`
-- takes a non-volatile one).
#guard accBoth "int f(volatile int *p) { return __builtin_add_overflow(1, 2, p); }" =
  ["internal: an overflow builtin storing through a volatile lvalue"]
-- Structure-or-union wording of the other aggregate refusals.
#guard accBoth "union U { int a; unsigned b; }; void f(int c, volatile union U *p, union U *q, union U *r) { *p = c ? *q : *r; }" =
  ["internal: a structure or union assignment from a value that is not an lvalue"]
-- A volatile bit-field is outside the lowering (`Lower.bfAcc`: the C
-- rules ask a non-volatile field; BF-4a lowers the supported accesses
-- through non-volatile designators of non-volatile objects).
#guard accBoth "struct b { volatile unsigned x : 3; }; int f(struct b *p) { return p->x; }" =
  ["internal: a bit-field access outside the lowering's scope"]

/-! ### Through the source predicates (`lower`): a volatile read through a
pointer to volatile lowers (#1190 (a)), as its plain twin does; a volatile
read-modify-write stays rejected (#1346) -/

#guard rejections "int f(volatile int *p) { return *p; }" = []
#guard (lowerSrc "int f(volatile int *p) { return *p; }").isOk = true
#guard (lowerSrc "int f(int *p) { return *p; }").isOk = true

/-- `acc` of function `f` lowered through the source predicates
(`lowerSrc`); the error's message otherwise. -/
def accPub (src : String) (f : String := "f") : List String :=
  match lowerSrc src with
  | .ok u => match u.funcs.find? (·.name.name == f) with
    | some fn => acc fn.body
    | none => ["no function"]
  | .error m => [m]

-- Through the source predicates, a store and a read through `p` are a
-- `vstore` and a `vload`; a function that only casts, advances, compares
-- and returns pointers to volatile makes ordinary accesses of its pointer
-- slots and no volatile one.
#guard accPub "int f(volatile int *p) { *p = 7; return *p; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "vstore i32 @t0 7:i32 al4", "t1 := load ptr @&slot0 al8 char",
   "t2 := vload i32 @t1 al4 char", "ret t2", "end"]
#guard accPub "volatile int *f(volatile int *p, volatile int *q) { volatile char *c = (volatile char *)p; p = p + 1; if (p == q) return (volatile int *)c; return p; }" =
  ["scope [2]", "t0 := load ptr @&slot0 al8 char", "init ptr @&slot2 t0 al8", "t1 := load ptr @&slot0 al8 char",
   "t2 := i64(1:i32)", "t3 := ptrAdd t1 t2 x4 whole none", "store ptr @&slot0 t3 al8", "t4 := load ptr @&slot0 al8 char",
   "t5 := load ptr @&slot1 al8 char", "instr", "if t6", "t7 := load ptr @&slot2 al8 char", "ret t7", "else", "end",
   "t8 := load ptr @&slot0 al8 char", "ret t8", "end"]
-- An identity cast of `p`, its conversion to `_Bool` (C17 6.3.1.2) and
-- its passing to a callee (6.5.2.2p7): the loads are of the pointer
-- slots (and of `b`'s), none of the pointee, and no access is volatile.
#guard accPub "int h(volatile int *p); int f(volatile int *p) { volatile int *q = (volatile int *)p; _Bool b = q; return h(q) + b; }" =
  ["scope [1, 2]", "t0 := load ptr @&slot0 al8 char", "init ptr @&slot1 t0 al8", "t1 := load ptr @&slot1 al8 char",
   "t2 := truth t1", "t3 := u8((t2 != 0:i32))", "init u8 @&slot2 t3 al1", "t4 := load ptr @&slot1 al8 char",
   "t5 := call h(t4)", "t6 := load u8 @&slot2 al1", "t7 := i32(t6)", "t8 := (t5 + t7)", "ret t8", "end"]
-- A pointer to volatile as the result of a call through a function
-- pointer (`LowerTests`' typing guards): the load of the function
-- pointer and of the argument's slot are ordinary, the call indirect,
-- and the read through the result a `vload`; as a trailing argument of
-- a variadic call, an ordinary load of its slot passed as it is.
#guard accPub "volatile int *g(volatile int *x) { return x + 1; } int f(volatile int *q) { volatile int *(*p)(volatile int *) = g; return *p(q); }" =
  ["scope [1]", "init ptr @&slot1 &g al8", "t0 := load ptr @&slot1 al8 fnptr", "t1 := load ptr @&slot0 al8 char",
   "t2 := call *t0(t1)", "t3 := vload i32 @t2 al4 char", "ret t3", "end"]
#guard accPub "int g(int n, ...); int f(volatile int *p) { return g(1, p); }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := call g(1:i32, t0)", "ret t1", "end"]
-- Both at once, through `int (*)(volatile int *, ...)`: `p` as the named
-- argument and as the trailing one, each an ordinary load of its slot.
#guard accPub "int g(volatile int *p, ...); int f(volatile int *p) { int (*fp)(volatile int *, ...) = g; return fp(p, p); }" =
  ["scope [1]", "init ptr @&slot1 &g al8", "t0 := load ptr @&slot1 al8 fnptr", "t1 := load ptr @&slot0 al8 char",
   "t2 := load ptr @&slot0 al8 char", "t3 := call *t0(t1, t2)", "ret t3", "end"]
-- `(*pp)++` of `volatile int **pp`: the lvalue updated, `*pp`, is an
-- ordinary pointer slot, so an ordinary load and store (the refused
-- read-modify-write is of a volatile lvalue at the end of the chain).
#guard accPub "void f(volatile int **pp) { (*pp)++; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := load ptr @t0 al8 char", "t2 := ptrAdd t1 1:i64 x4 whole none",
   "store ptr @t0 t2 al8", "end"]
#guard rejections "void f(volatile int *p) { *p += 1; }" = ["slice.volatile"]
#guard (lowerSrc "void f(volatile int *p) { *p += 1; }").isOk = false

/-! ### Refused at `vol := true`: bit-fields and compound literals

The accesses c-2a-ii's `VolAccAt` does not cover (#1225) stay refused at
every flag (`typedFlags`: `floats`, `vla`, `vol`), `vol := true`
included: `Typed` types no bit-field member or compound literal node
(`typed_not_uncovered`). `va_start` and `va_end` are typed since
varargs-defs PR 1b, `va_arg` since PR 2 and `va_copy` since PR 3, at the
flags their function's other code is (`VolAccAt` covers `va_start`'s
store, `OrdAccess.va`, `va_arg`'s accesses, `OrdAccess.vaArg`, and
`va_copy`'s, `OrdAccess.vaCopy`). The
plain controls are refused too: these are completeness limits of the
slice, not volatile-specific refusals; a volatile scalar is typed at
`vol := true` (the last control). -/

-- A volatile bit-field, read and written; a bit-field of a volatile
-- structure; the plain bit-field.
#guard typedFlags "struct b { volatile unsigned x : 3; }; int f(struct b *p) { return p->x; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "struct b { volatile unsigned x : 3; }; void f(struct b *p) { p->x = 1; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "struct b { unsigned x : 3; }; int f(volatile struct b *p) { return p->x; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "struct b { unsigned x : 3; }; void f(volatile struct b *p) { p->x = 1; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "struct b { unsigned x : 3; }; int f(struct b *p) { return p->x; }" = some [false, false, false, false, false, false, false, false]
-- `va_list`. A volatile `va_list` object is refused at every flag by its
-- declaration alone (its initialisation: the zero of an object with
-- volatile parts), so no typed program has one. Each operation is
-- typed where the control is, at `vol := true` too, beside a volatile
-- array that the control types there (`va_copy` since varargs-defs PR 3).
#guard typedFlags "int f(int n, ...) { volatile __builtin_va_list ap; return n; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "int f(int n, ...) { __builtin_va_list ap, aq; volatile int k[1] = {1}; return k[0]; }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "int f(int n, ...) { __builtin_va_list ap, aq; volatile int k[1] = {1}; __builtin_va_start(ap, n); return k[0]; }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "int f(int n, ...) { __builtin_va_list ap, aq; volatile int k[1] = {1}; return k[0] + __builtin_va_arg(ap, int); }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "int f(int n, ...) { __builtin_va_list ap, aq; volatile int k[1] = {1}; __builtin_va_end(ap); return k[0]; }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "int f(int n, ...) { __builtin_va_list ap, aq; volatile int k[1] = {1}; __builtin_va_copy(aq, ap); return k[0]; }" = some [false, true, false, false, false, true, false, false]
-- The C17 sequence, each list started and ended (7.16.1), is typed too.
#guard typedFlags "int f(int n, ...) { __builtin_va_list ap, aq; volatile int k[1] = {1}; __builtin_va_start(ap, n); __builtin_va_copy(aq, ap); int x = __builtin_va_arg(aq, int); __builtin_va_end(aq); __builtin_va_end(ap); return k[0] + x; }" = some [false, true, false, false, false, true, false, false]
-- Compound literals: volatile, of a structure with a volatile member, and
-- plain.
#guard typedFlags "int f(void) { return (volatile int){1}; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "struct S { volatile int a; }; int f(void) { return (struct S){1}.a; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "int f(void) { int *p = &(int){1}; return *p; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "int f(void) { return (int){1}; }" = some [false, false, false, false, false, false, false, false]
-- The control: a volatile array element, typed at `vol := true` only.
#guard typedFlags "int f(void) { volatile int a[2] = {1, 2}; return a[0]; }" = some [false, true, false, false, false, true, false, false]

/-! ### End to end: `*p = 7; return *p;` (c-2a-iii-2)

Through `volatile int *p` the lowering makes a `vstore` and a `vload`.
With the pointer at offset 4 of a volatile object placed at 16
(`C.SemTestsVolatile.mem`), each has a step, every step of each has the
event C's access has (address 20, the value 7), the memory and value
C's has, and C has that step (`vstore_volStep`, `vload_volStep`). The
mutants: no step of either has the event with another value; an
indeterminate value stored gives the lowered store any bits, and C's
store is undefined (`vstore_sim`'s `VolUBAt`); a never-written object
read picks its bytes, in the lowered read as in C's (`Mem.LoadV.wide`),
so for any bytes picked both have the same step, with the same event;
an unsettled write of the bytes pending in the designator's footprint
makes C's read undefined though the lowered read steps (`vload_sim`'s
`VolUBAt`), and a pending read does not. -/

#guard accBoth "int f(volatile int *p) { *p = 7; return *p; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "vstore i32 @t0 7:i32 al4", "t1 := load ptr @&slot0 al8 char",
   "t2 := vload i32 @t1 al4 char", "ret t2", "end"]

namespace E2E

open VerifiedCC.C (Mem Event VolStep WriteClash NoConflict)
open VerifiedCC.C.SemTestsVolatile (mem blk zeros seven undefs vI2 vintTy lv rv resolve4 aligned0)
open VerifiedCC.Proof.Lower (VolUBAt vload_volStep vstore_volStep vload_sim vstore_sim)

/-- The activation the tests' volatile steps run in (any one: the enum table plays no part for `int`). -/
abbrev a : C.Act := C.SemTests.ctxA.act

abbrev L : C.Linked := C.SemTestsVolatile.L

def G : Cfg.Ctx := { sym := fun _ => none, slot := fun _ => none }

/-- `t0` and `t1` hold `p`, the address of offset 4 of block 0. -/
def ρ : Cfg.Temps := (Cfg.Temps.init.set ⟨.ptr, ⟨0⟩⟩ (.ptr (.blk 0 4 .whole))).set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 4 .whole))

/-- The lowered `*p = 7` (`vstore i32 @t0 7:i32 al4`) and `*p`
(`t2 := vload i32 @t1 al4 char`). -/
def vs (v : Expr (.int .b32 true)) : Instr := .vstore (.temp (t := .ptr) ⟨0⟩) v 4
def vl : Instr := .vload (t := .int .b32 true) ⟨2⟩ (.temp (t := .ptr) ⟨1⟩) 4 (Lower.readKind C.SemTestsVolatile.T #[] vintTy)

def seven32 : Expr (.int .b32 true) := .const (BitVec.ofInt 32 7)

/-- C's redexes: `*p = 7` and `*p`. -/
def cStore (v : C.Val) : C.RExpr := C.SemTestsVolatile.vstore v []
def cLoad : C.RExpr := C.SemTestsVolatile.vload

theorem noConflict_nil : NoConflict [[], []] := by
  rintro i j f g - hf hg ⟨x, hx, -⟩
  match i, hf with
  | 0, hf => simp at hf; subst hf; simp at hx
  | 1, hf => simp at hf; subst hf; simp at hx

theorem noClash_nil {a : C.Touch} : ¬ WriteClash [] a := by
  rintro ⟨x, hx, -⟩; simp at hx

/-- The event's address: the access at offset 4 of block 0, placed at 16. -/
theorem base_of_reveal {m₁ m₂ : Mem} {blk' : C.Block} {base : Nat} (hb : m₁.blocks 0 = some blk')
    (ha : blk'.addr = some 16) (hr : m₁.Reveal 0 m₂ base) : base = 16 ∧ m₂ = m₁ := by
  cases hr with
  | known hb' _ ha' => rw [hb] at hb'; cases hb'; rw [ha] at ha'; cases ha'; exact ⟨rfl, rfl⟩
  | fresh hb' _ ha' => rw [hb] at hb'; cases hb'; rw [ha] at ha'; cases ha'

/-- **The lowered `*p = 7` steps.** -/
theorem e2e_store_steps : ∃ m', VolInstrStep G ρ (vs seven32) (mem 8 zeros vI2)
    (.vol true 20 (.mk 32 (BitVec.ofInt 32 7))) ρ m' :=
  ⟨_, .store (q := .blk 0 4 .whole) (v := .int 7) (b := 0) (off := 4) (base := 16) rfl rfl
    (.mk (resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl)
    (.known rfl rfl rfl) .int⟩

/-- **Every step of the lowered `*p = 7` is C's `v = 7`, with its event**:
the write of 7 at 20, the same memory, and the temporaries unchanged. -/
theorem e2e_store {ev : Event} {ρ' : Cfg.Temps} {m' : Mem}
    (h : VolInstrStep G ρ (vs seven32) (mem 8 zeros vI2) ev ρ' m') :
    ρ' = ρ ∧ ev = .vol true 20 (.mk 32 (BitVec.ofInt 32 7)) ∧ ∃ r', VolStep L a (cStore (.int 7)) (mem 8 zeros vI2) ev r' m' := by
  obtain ⟨rfl, b, off, m₁, base, m₂, bits, hst, hr, hvv, rfl, hstep⟩ :=
    vstore_volStep (L := L) (a := a) (fl := false) (l := lv vintTy) (r := rv C.SemTestsVolatile.intTy) (ty := C.SemTestsVolatile.intTy) (f₁ := []) (f₂ := [])
      (q := .blk 0 4 .whole) (v := .int 7) rfl rfl (.inl rfl) rfl rfl rfl rfl h
  refine ⟨rfl, ?_, _, hstep trivial noConflict_nil noClash_nil⟩
  cases hst with
  | mk hres hb _ _ =>
    obtain ⟨rfl, rfl⟩ := Proof.CStep.resolve_det (resolve4 (contents := zeros) (ty := vI2) (Nat.le_refl _)) hres
    simp only [mem, ↓reduceIte, Option.some.injEq] at hb
    subst hb
    obtain ⟨rfl, rfl⟩ := base_of_reveal rfl rfl hr
    cases hvv with
    | int => rfl
    | indet hn => exact absurd trivial hn

/-- Mutant: no step of the lowered `*p = 7` writes 8. -/
theorem e2e_store_not8 {ρ' : Cfg.Temps} {m' : Mem} :
    ¬ VolInstrStep G ρ (vs seven32) (mem 8 zeros vI2) (.vol true 20 (.mk 32 (BitVec.ofInt 32 8))) ρ' m' := fun h => by
  have := (e2e_store h).2.1
  simp at this

/-- The value of `t3`, never assigned: indeterminate. -/
def t3 : Expr (.int .b32 true) := .temp ⟨3⟩

/-- Mutant: **storing an indeterminate value**: the lowered store steps
with any bits, and C's `v = x` is undefined (`vstore_sim`'s `VolUBAt`:
no step of C's has an event value, `C.SemTestsVolatile.vol_store_indet_ub`). -/
theorem e2e_store_indet (x : BitVec 32) :
    (∃ m', VolInstrStep G ρ (vs t3) (mem 8 zeros vI2) (.vol true 20 (.mk 32 x)) ρ m') ∧
      VolUBAt L a (cStore .undef) (mem 8 zeros vI2) := by
  have hs : VolInstrStep G ρ (vs t3) (mem 8 zeros vI2) (.vol true 20 (.mk 32 x)) ρ _ :=
    .store (q := .blk 0 4 .whole) (v := .undef) (b := 0) (off := 4) (base := 16) rfl rfl
      (.mk (resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl)
      (.known rfl rfl rfl) (.indet id)
  refine ⟨⟨_, hs⟩, ?_⟩
  rcases (vstore_sim (L := L) (a := a) (fl := false) (l := lv vintTy) (r := rv C.SemTestsVolatile.intTy) (ty := C.SemTestsVolatile.intTy) (f₁ := []) (f₂ := [])
      (q := .blk 0 4 .whole) rfl rfl (.inl rfl) rfl rfl rfl rfl hs).2 with ⟨_, _, hc⟩ | hub
  · exact absurd hc (C.SemTestsVolatile.vol_store_indet_ub _ _ _)
  · exact hub

/-- **The lowered `*p` steps**, reading 7. -/
theorem e2e_load_steps : ∃ m', VolInstrStep G ρ vl (mem 8 seven vI2)
    (.vol false 20 (.mk 32 (BitVec.ofInt 32 7))) (ρ.set ⟨.int .b32 true, ⟨2⟩⟩ (.int 7)) m' :=
  ⟨_, .load (q := .blk 0 4 .whole) (b := 0) (off := 4) (base := 16) nofun rfl
    (Mem.LoadV.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl C.SemTestsVolatile.decode7) (by simp))
    (C.SemTestsVolatile.reveal16 (off := 4)) .int⟩

theorem exposeInts_det {m m' : Mem} : ∀ l : List (BitVec 8), Mem.ExposeFrags m (l.map .int) m' → m' = m
  | [], h => by cases h; rfl
  | _ :: l, h => by
    cases h with
    | other _ h => exact exposeInts_det l h

/-- **Every step of the lowered `*p` is C's read of `v`, with its event**:
the read of 7 at 20, the temporary set to 7, the same memory. -/
theorem e2e_load {ev : Event} {ρ' : Cfg.Temps} {m' : Mem} (h : VolInstrStep G ρ vl (mem 8 seven vI2) ev ρ' m') :
    ev = .vol false 20 (.mk 32 (BitVec.ofInt 32 7)) ∧ ρ' = ρ.set ⟨.int .b32 true, ⟨2⟩⟩ (.int 7) ∧
      ∃ r', VolStep L a cLoad (mem 8 seven vI2) ev r' m' := by
  obtain ⟨b, off, m₁, v, base, m₂, bits, hlv, hr, hvv, rfl, rfl, hstep⟩ :=
    vload_volStep (L := L) (a := a) (e := lv vintTy) (fl := false) (cst := false) (fe := false) (rp := [])
      (ty := C.SemTestsVolatile.intTy) (fp := []) (q := .blk 0 4 .whole) rfl rfl rfl rfl rfl h
  have key : b = 0 ∧ off = 4 ∧ m₁ = mem 8 seven vI2 ∧ v = .int 7 := by
    cases hlv with
    | wide _ hl₁ _ hp _ =>
      cases hl₁ with
      | mk hr _ _ =>
        cases hr
        cases hp with
        | mk hb _ _ hex =>
          obtain ⟨i, -, hu⟩ := hex
          simp only [mem, ↓reduceIte, Option.some.injEq] at hb
          subst hb
          simp only [blk, seven] at hu; split at hu <;> cases hu
    | other _ hl =>
      cases hl with
      | mk hres hb hd =>
        cases hres
        simp only [mem, ↓reduceIte, Option.some.injEq] at hb
        subst hb
        have hd' : Mem.Decode ((mem 8 seven vI2).commit (.blk 0 4 .whole) true) (.int 4 true)
            (([7, 0, 0, 0] : List (BitVec 8)).map .int) m₁ v := hd
        cases hd' with
        | int he hi =>
          simp [Mem.intBytes, Mem.intByte] at hi; subst hi
          exact ⟨rfl, rfl, exposeInts_det _ he, rfl⟩
        | indet _ _ _ hi => simp [Mem.intBytes, Mem.intByte] at hi
  obtain ⟨rfl, rfl, rfl, rfl⟩ := key
  obtain ⟨rfl, rfl⟩ := base_of_reveal rfl rfl hr
  cases hvv with
  | int => exact ⟨rfl, rfl, _, hstep trivial noClash_nil⟩
  | indet hn => exact absurd trivial hn

/-- Mutant: no step of the lowered `*p` reads 8. -/
theorem e2e_load_not8 {ρ' : Cfg.Temps} {m' : Mem} :
    ¬ VolInstrStep G ρ vl (mem 8 seven vI2) (.vol false 20 (.mk 32 (BitVec.ofInt 32 8))) ρ' m' := fun h => by
  have := (e2e_load h).1
  simp at this

/-- The written object: a placement at 16, a memory invariant. -/
theorem consistent7 : (mem 8 seven vI2).Consistent (fun _ => 16) := by
  refine ⟨fun b blk' hb => ?_, fun b b' _ _ hne hb hb' _ _ => ?_, fun c hc => by simp [mem] at hc⟩
  · by_cases h : b = 0
    · subst h; simp only [mem, ↓reduceIte, Option.some.injEq] at hb; subst hb
      simp [blk, Mem.addrBound, C.Block.Fits]
    · simp [mem, h] at hb
  · by_cases h : b = 0
    · subst h
      by_cases h' : b' = 0
      · exact absurd h'.symm hne
      · simp [mem, h'] at hb'
    · simp [mem, h] at hb

theorem minv7 : C.MInv (mem 8 seven vI2) where
  bounded b hb := by
    have : b ≠ 0 := by rintro rfl; simp [mem] at hb
    simp [mem, this]
  died b blk' hb _ := by
    by_cases h : b = 0
    · subst h; simp only [mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; rfl
    · simp [mem, h] at hb
  consistent := ⟨_, consistent7⟩

theorem objPos7 : Proof.CStep.ObjPos (mem 8 seven vI2) := fun b blk' hb _ _ => by
  by_cases h : b = 0
  · subst h; simp only [mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; decide
  · simp [mem, h] at hb

/-- An unsettled write of `*p`'s bytes, pending in its designator's
evaluation (as the increment's write of `a[0]` is in the read of
`a[a[0]++]` with `a[0]` zero, C17 6.5p2). -/
def wTouch (w : Bool) : C.Touch :=
  ⟨w, 0, 4, 4, false, false, false, C.touchKind (.int 4 true) (lv vintTy)⟩

/-- `*p` resolves at offset 4 of block 0, whatever the object holds. -/
theorem loadV_at {c : Nat → C.AByte} {b off : Nat} {m₁ : Mem} {v : C.Val}
    (h : (mem 8 c vI2).LoadV (.int 4 true) 4 (.blk 0 4 .whole) b off m₁ v) : b = 0 ∧ off = 4 := by
  obtain ⟨_, _, hl⟩ := h.toLoad
  cases hl with
  | mk hres _ _ => cases hres; exact ⟨rfl, rfl⟩

/-- C's `*p` with an unsettled write of its bytes in its designator's
footprint has no step: the read clashes with the write. -/
theorem clash_noStep : ¬ ∃ ev r' m', VolStep L a (.op (.conv .lvalue (lv vintTy) false false [])
    C.SemTestsVolatile.intTy [.loc (.blk 0 4 .whole) [wTouch true]]) (mem 8 seven vI2) ev r' m' := by
  rintro ⟨ev, r', m', hc⟩
  cases hc with
  | load _ hacc hl hwc =>
    cases hacc
    obtain ⟨rfl, rfl⟩ := loadV_at hl
    exact hwc ⟨wTouch true, List.mem_singleton_self _, rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, Iff.rfl⟩⟩

/-- **`vload_sim`'s undefined branch, end to end**: the lowered `*p`
steps (`e2e_load_steps`), but C's read, with an unsettled write of the
same bytes in its designator's footprint, clashes with it (C17 6.5p2),
so C has no step and the access is undefined (`VolUBAt`). -/
theorem e2e_load_clash_ub : VolUBAt L a (.op (.conv .lvalue (lv vintTy) false false []) C.SemTestsVolatile.intTy
    [.loc (.blk 0 4 .whole) [wTouch true]]) (mem 8 seven vI2) := by
  obtain ⟨m', h⟩ := e2e_load_steps
  rcases vload_sim (L := L) (a := a) (e := lv vintTy) (fl := false) (cst := false) (fe := false) (rp := [])
      (ty := C.SemTestsVolatile.intTy) (fp := [wTouch true]) (q := .blk 0 4 .whole) minv7 objPos7 rfl rfl rfl rfl rfl h with
    ⟨_, _, _, -, hc⟩ | hub
  · exact absurd ⟨_, _, _, hc⟩ clash_noStep
  · exact hub

/-- Mutant: **only a write clashes**: a pending read of the same bytes
gives C's `*p` its step, as the lowered one has (`e2e_load_clash_ub`
needs the write). -/
theorem e2e_load_read_steps {ev : Event} {ρ' : Cfg.Temps} {m' : Mem} (h : VolInstrStep G ρ vl (mem 8 seven vI2) ev ρ' m') :
    ∃ r', VolStep L a (.op (.conv .lvalue (lv vintTy) false false []) C.SemTestsVolatile.intTy
      [.loc (.blk 0 4 .whole) [wTouch false]]) (mem 8 seven vI2) ev r' m' := by
  obtain ⟨-, -, _, hc⟩ := e2e_load h
  cases hc with
  | load hv hacc hl _ hr ha =>
    exact ⟨_, .load hv hacc hl (fun ⟨x, hx, hw, _⟩ => by
      simp only [List.mem_singleton] at hx; subst hx; exact absurd hw (by simp [wTouch])) hr ha⟩

/-- An unsettled write and a read of `v[0]`, the scalar beside `*p`. -/
def oTouch (w : Bool) : C.Touch :=
  ⟨w, 0, 0, 4, false, false, false, C.touchKind (.int 4 true) (lv vintTy)⟩

/-- C's `v = 7` (`cStore`'s redex with footprints `f₁`, `f₂`). -/
def cStoreFp (f₁ f₂ : C.Footprint) : C.RExpr :=
  .op (.assign (lv vintTy) (rv C.SemTestsVolatile.intTy)) C.SemTestsVolatile.intTy [.loc (.blk 0 4 .whole) f₁, .val (.int 7) f₂]

/-- Where C's `v = 7` with footprints `f₁`, `f₂` has no step, it is
undefined (`VolUBAt`), from the lowered `*p = 7`'s step
(`e2e_store_steps`) through `vstore_sim`. -/
theorem store_sim_at (f₁ f₂ : C.Footprint) (hno : ¬ ∃ ev r' m', VolStep L a (cStoreFp f₁ f₂) (mem 8 zeros vI2) ev r' m') :
    VolUBAt L a (cStoreFp f₁ f₂) (mem 8 zeros vI2) := by
  obtain ⟨m', h⟩ := e2e_store_steps
  rcases (vstore_sim (L := L) (a := a) (fl := false) (l := lv vintTy) (r := rv C.SemTestsVolatile.intTy)
      (ty := C.SemTestsVolatile.intTy) (f₁ := f₁) (f₂ := f₂) (q := .blk 0 4 .whole) rfl rfl (.inl rfl) rfl rfl rfl rfl h).2 with
    ⟨_, _, hc⟩ | hub
  · exact absurd ⟨_, _, _, hc⟩ hno
  · exact hub

/-- `*p = 7` resolves at offset 4 of block 0. -/
theorem store_at {c : Nat → C.AByte} {v : C.Val} {b off : Nat} {m₁ : Mem}
    (h : (mem 8 c vI2).Store (.int 4 true) 4 (.blk 0 4 .whole) v b off m₁) : b = 0 ∧ off = 4 := by
  cases h with
  | mk hres _ _ _ => cases hres; exact ⟨rfl, rfl⟩

/-- **`vstore_sim`'s undefined branch, by a write clash**: an unsettled
write of `*p`'s bytes pending in the designator's footprint (C17 6.5p2). -/
theorem e2e_store_clash_ub : VolUBAt L a (cStoreFp [wTouch true] []) (mem 8 zeros vI2) :=
  store_sim_at _ _ fun ⟨_, _, _, hc⟩ => by
    cases hc with
    | store _ hacc _ hst hwc =>
      cases hacc
      obtain ⟨rfl, rfl⟩ := store_at hst
      exact hwc ⟨wTouch true, by simp, rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, Iff.rfl⟩⟩

/-- **`vstore_sim`'s undefined branch, by a conflict of the operands**:
the designator writes `v[0]` and the right operand reads it,
unsequenced (C17 6.5p2); neither touches `*p`'s bytes. -/
theorem e2e_store_conflict_ub : VolUBAt L a (cStoreFp [oTouch true] [oTouch false]) (mem 8 zeros vI2) :=
  store_sim_at _ _ fun ⟨_, _, _, hc⟩ => by
    cases hc with
    | store _ _ hnc =>
      exact hnc 0 1 _ _ (by decide) rfl rfl
        ⟨oTouch true, by simp, oTouch false, by simp, ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, Iff.rfl⟩⟩, .inl rfl⟩

/-- Mutant: **with neither, C's `*p = 7` steps**: both operands only
read `v[0]`. -/
theorem e2e_store_reads_steps : ∃ ev r' m', VolStep L a (cStoreFp [oTouch false] [oTouch false]) (mem 8 zeros vI2) ev r' m' := by
  obtain ⟨m', h⟩ := e2e_store_steps
  obtain ⟨-, b, off, m₁, base, m₂, bits, hst, hr, hvv, -, hstep⟩ :=
    vstore_volStep (L := L) (a := a) (fl := false) (l := lv vintTy) (r := rv C.SemTestsVolatile.intTy) (ty := C.SemTestsVolatile.intTy)
      (f₁ := [oTouch false]) (f₂ := [oTouch false]) (q := .blk 0 4 .whole) (v := .int 7) rfl rfl (.inl rfl) rfl rfl rfl rfl h
  cases hvv with
  | int =>
    refine ⟨_, _, _, hstep trivial ?_ ?_⟩
    · rintro i j f g - hf hg ⟨x, hx, y, hy, -, hw⟩
      match i, j, hf, hg with
      | 0, 0, hf, hg | 0, 1, hf, hg | 1, 0, hf, hg | 1, 1, hf, hg =>
        simp at hf hg; subst hf hg; simp at hx hy; subst hx hy; simp [oTouch] at hw
    · rintro ⟨x, hx, hw, -⟩; simp at hx; rcases hx with rfl | rfl <;> simp [oTouch] at hw
  | indet hn => exact absurd trivial hn

/-- The write of `*p`'s bytes, settled: sequenced before the access (as
`v[(v[1]++, 1)]`'s increment, C17 6.5.17p2). -/
def sTouch : C.Touch := ⟨true, 0, 4, 4, true, false, false, C.touchKind (.int 4 true) (lv vintTy)⟩

/-- Mutant: **only an unsettled write clashes**: with the write settled,
C's `*p` steps, as the lowered one does. -/
theorem e2e_load_settled_steps {ev : Event} {ρ' : Cfg.Temps} {m' : Mem}
    (h : VolInstrStep G ρ vl (mem 8 seven vI2) ev ρ' m') :
    ∃ r', VolStep L a (.op (.conv .lvalue (lv vintTy) false false []) C.SemTestsVolatile.intTy
      [.loc (.blk 0 4 .whole) [sTouch]]) (mem 8 seven vI2) ev r' m' := by
  obtain ⟨-, -, _, hc⟩ := e2e_load h
  cases hc with
  | load hv hacc hl _ hr ha =>
    exact ⟨_, .load hv hacc hl (fun ⟨x, hx, _, hs, _⟩ => by
      simp only [List.mem_singleton] at hx; subst hx; simp [sTouch] at hs) hr ha⟩

/-- **The right operand's write clashes too**: `v = (v = 1)`'s inner
store pending in `f₂`, with `f₁` empty (C17 6.5.16p3). -/
theorem e2e_store_clash_right_ub : VolUBAt L a (cStoreFp [] [wTouch true]) (mem 8 zeros vI2) :=
  store_sim_at _ _ fun ⟨_, _, _, hc⟩ => by
    cases hc with
    | store _ hacc _ hst hwc =>
      cases hacc
      obtain ⟨rfl, rfl⟩ := store_at hst
      exact hwc ⟨wTouch true, by simp, rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, Iff.rfl⟩⟩

/-- The conflict fixture has no write clash: `e2e_store_conflict_ub`
fails by `NoConflict` alone, its write being of `v[0]`, not `*p`. -/
theorem conflict_no_clash (r : Bool) (k : C.TouchKind) :
    ¬ WriteClash ([oTouch true] ++ [oTouch false]) ⟨true, 0, 4, 4, false, false, r, k⟩ := by
  rintro ⟨x, hx, hw, -, hsame⟩
  simp only [List.singleton_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · simp [oTouch, C.Touch.Same] at hsame
  · simp [oTouch] at hw

theorem undefs_bytes : Mem.getBytes (blk 8 undefs vI2) 4 4 = [.undef, .undef, .undef, .undef] := rfl

theorem exposeUndefs (m : Mem) : Mem.ExposeFrags m [.undef, .undef, .undef, .undef] m :=
  .other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h)
    (.other (fun _ _ h => by cases h) .nil)))

theorem exposeInts (m : Mem) (l : List (BitVec 8)) : Mem.ExposeFrags m (l.map .int) m := by
  induction l with
  | nil => exact .nil
  | cons _ _ ih => exact .other (fun _ _ h => nomatch h) ih

theorem intBytes_ints (m : Mem) : ∀ l : List (BitVec 8), m.intBytes (l.map .int) = some l
  | [] => rfl
  | x :: l => by
    have ih := intBytes_ints m l
    simp only [Mem.intBytes] at ih ⊢
    simp [List.mapM_cons, Mem.intByte, ih]

/-- The never-written object once the read picks `ys` for its bytes 4 to 7. -/
def memP (ys : List (BitVec 8)) : Mem :=
  (mem 8 undefs vI2).update 0 (Mem.setBytes (blk 8 undefs vI2) 4 (Mem.fillUndef (Mem.getBytes (blk 8 undefs vI2) 4 4) ys))

/-- **The lowered `*p` of the never-written object picks, as C's does**
(`Mem.LoadV.wide`): for any bytes `y0` to `y3`, the lowered read steps
with their integer as its value and its event's bits, and C's read has
that step, with that event and memory (`vload_volStep`). -/
theorem e2e_load_pick (y0 y1 y2 y3 : BitVec 8) :
    ∃ base m', VolInstrStep G ρ vl (mem 8 undefs vI2)
      (.vol false (base + 4) (.mk 32 (BitVec.ofInt 32 (C.intOfBytes true [y0, y1, y2, y3]))))
      (ρ.set ⟨.int .b32 true, ⟨2⟩⟩ (.int (C.intOfBytes true [y0, y1, y2, y3]))) m' ∧
      ∃ r', VolStep L a cLoad (mem 8 undefs vI2)
        (.vol false (base + 4) (.mk 32 (BitVec.ofInt 32 (C.intOfBytes true [y0, y1, y2, y3])))) r' m' := by
  have h₁ : (mem 8 undefs vI2).Load (.int 4 true) 4 (.blk 0 4 .whole) 0 4 _
      (.mixed ((Mem.getBytes (blk 8 undefs vI2) 4 4).map (Mem.intAByte (mem 8 undefs vI2)))) :=
    .mk (resolve4 (Nat.le_refl _)) rfl
      (.indet (m := (mem 8 undefs vI2).commit (.blk 0 4 .whole) true) (c := .int 4 true)
        (bs := Mem.getBytes (blk 8 undefs vI2) 4 4) (by simp) (by simp)
        (by rw [undefs_bytes]; exact exposeUndefs _) (by rw [undefs_bytes]; rfl))
  have h₂ : (memP [y0, y1, y2, y3]).Load (.int 4 true) 4 (.blk 0 4 .whole) 0 4 (memP [y0, y1, y2, y3])
      (.int (C.intOfBytes true [y0, y1, y2, y3])) :=
    .mk (.blk rfl rfl rfl (Nat.le_refl _)
        (aligned0 (bk := Mem.setBytes (blk 8 undefs vI2) 4
          (Mem.fillUndef (Mem.getBytes (blk 8 undefs vI2) 4 4) [y0, y1, y2, y3])) rfl rfl (by decide))) rfl
      (by change Mem.Decode (memP [y0, y1, y2, y3]) (.int 4 true) ([y0, y1, y2, y3].map .int) (memP [y0, y1, y2, y3]) _
          exact .int (exposeInts _ _) (intBytes_ints _ _))
  obtain ⟨m₁, base, hr⟩ := C.SemTestsVolatile.reveal_update_known (m := mem 8 undefs vI2) (b := 0)
    (bk := blk 8 undefs vI2) (off := 4)
    (bs := Mem.fillUndef (Mem.getBytes (blk 8 undefs vI2) 4 4) [y0, y1, y2, y3]) rfl rfl
  have hs : VolInstrStep G ρ vl (mem 8 undefs vI2)
      (.vol false (base + 4) (.mk 32 (BitVec.ofInt 32 (C.intOfBytes true [y0, y1, y2, y3]))))
      (ρ.set ⟨.int .b32 true, ⟨2⟩⟩ (.int (C.intOfBytes true [y0, y1, y2, y3]))) m₁ :=
    .load (q := .blk 0 4 .whole) (b := 0) (off := 4) (base := base) nofun rfl
      (.wide (xs := [y0, y1, y2, y3]) rfl h₁ (by simp [Cfg.chunkOf, Bits.bytes, Bits.n, C.Chunk.size]) (.mk rfl rfl rfl ⟨0, Nat.zero_lt_succ _, rfl⟩) h₂) hr .int
  refine ⟨base, m₁, hs, ?_⟩
  obtain ⟨b, off, m₁', v, base', m₂, bits, -, -, hvv, -, hρ, hstep⟩ :=
    vload_volStep (L := L) (a := a) (e := lv vintTy) (fl := false) (cst := false) (fe := false) (rp := [])
      (ty := C.SemTestsVolatile.intTy) (fp := []) (q := .blk 0 4 .whole) rfl rfl rfl rfl rfl hs
  have hv : v = .int (C.intOfBytes true [y0, y1, y2, y3]) := by
    have := congrFun hρ ⟨.int .b32 true, ⟨2⟩⟩
    simp only [Cfg.Temps.set, ite_true] at this
    exact this.symm
  subst hv
  exact ⟨_, hstep trivial noClash_nil⟩

/-- Mutant: **the pick is any bytes**: picking 0 and 1 gives the lowered
`*p` the values 0 and 1, with events of those bits (each C's). -/
theorem e2e_load_pick_any :
    (∃ base m', VolInstrStep G ρ vl (mem 8 undefs vI2) (.vol false (base + 4) (.mk 32 (BitVec.ofInt 32 0)))
      (ρ.set ⟨.int .b32 true, ⟨2⟩⟩ (.int 0)) m') ∧
      ∃ base m', VolInstrStep G ρ vl (mem 8 undefs vI2) (.vol false (base + 4) (.mk 32 (BitVec.ofInt 32 1)))
        (ρ.set ⟨.int .b32 true, ⟨2⟩⟩ (.int 1)) m' := by
  obtain ⟨base, m', h, -⟩ := e2e_load_pick 0 0 0 0
  obtain ⟨base', m'', h', -⟩ := e2e_load_pick 1 0 0 0
  exact ⟨⟨base, m', h⟩, base', m'', h'⟩

end E2E

/-! ### Volatile automatic objects (c-2a-iii-2d)

For the scalar types the lowering supports (`volOk`: integers and object
pointers), the initialisation of a volatile scalar subobject of an
automatic object by a `.store` step is a `vstore` into its slot
(`Lower.initI`; `C.Step.initVol`, a volatile write with its event), in
the order of the initialiser's steps, and reads and writes through the
object's volatile-qualified scalar lvalues are `vload` and `vstore`;
other volatile scalar types (floating, function pointers) are refused,
as the fixtures below show. A non-volatile scalar subobject's
initialiser is `init` as before. The
object's slot keeps its declared type, `volatile` included
(`SlotDecl.type`), which is what makes a plain access to it undefined in
Lc (`NoVolHit`). They are lowered here without the source predicates
(`Lower.unit`): the intake admits some of them since the third volatile
flip (`Slice.checkLocal`, `Slice.compInitStep`: integer scalars other
than `_Bool` and fixed arrays of them, initialised by stores), not the
others. -/

/-- Of a type: `volatile` on no array type at any depth (`noArrVol`), and
the innermost element's own qualifier (`leafVol`). -/
def noArrVol : Ast.QualType → Bool
  | .mk (.array e _) q _ => !q.volatile && noArrVol e
  | _ => true
def leafVol : Ast.QualType → Bool
  | .mk (.array e _) _ _ => leafVol e
  | q => q.quals.volatile

/-- The slots of the source's lowered functions (`Lower.unit`), at the
floats flag `fl := false` and at `fl := true`: each one's id, whether its
declared type is volatile itself, and its innermost element's qualifier
(`leafVol`). -/
def slotVol (src : String) : List (List (Nat × Bool × Bool)) := match parse src with
  | .error _ => []
  | .ok p => [false, true].map fun fl => match Lower.unit Target.x86_64_linux p fl with
    | .ok u => u.funcs.flatMap fun fn => fn.slots.map fun d => (d.id, d.type.quals.volatile, leafVol d.type)
    | .error _ => []

#guard accBoth "int f(void) { volatile int x = 3; return x; }" =
  ["scope [0]", "vstore i32 @&slot0 3:i32 al4", "t0 := vload i32 @&slot0 al4 char", "ret t0", "end"]
-- An array: its elements' stores in order, then the accesses.
#guard accBoth "int f(void) { volatile int a[2] = {1, 2}; a[1] = a[0]; return a[1]; }" =
  ["scope [0]", "vstore i32 @&slot0 1:i32 al4", "t0 := ptrAdd &slot0 4:i64 x1 whole none", "vstore i32 @t0 2:i32 al4",
   "t1 := i64(1:i32)", "t2 := ptrAdd &slot0 t1 x4 whole none", "t3 := i64(0:i32)",
   "t4 := ptrAdd &slot0 t3 x4 whole none", "t5 := vload i32 @t4 al4 char", "vstore i32 @t2 t5 al4", "t6 := i64(1:i32)",
   "t7 := ptrAdd &slot0 t6 x4 whole none", "t8 := vload i32 @t7 al4 char", "ret t8", "end"]
-- The slots keep `volatile`: on the scalar's type, and on the array's
-- element (the array type itself carries none, C17 6.7.3p10); the
-- non-volatile control's slot has none; at both floats flags.
#guard slotVol "int f(void) { volatile int x = 3; return x; }" = List.replicate 2 [(0, true, true)]
#guard slotVol "int f(void) { volatile int a[2] = {1, 2}; a[1] = a[0]; return a[1]; }" = List.replicate 2 [(0, false, true)]
#guard slotVol "int f(void) { int x = 3; return x; }" = List.replicate 2 [(0, false, false)]
-- The stores follow the initialiser's steps, not the elements' offsets
-- (C17 6.7.9p19 orders the explicit initialisations), and each store
-- comes just after its value's evaluation, which is this lowering's
-- choice (p23 leaves the evaluations' order unspecified, so `h()` could
-- be evaluated first and its value held): `a[1]`'s call and store, then
-- `a[0]`'s. (The source predicates refuse the
-- designators; `Lower.unit` does not check them.)
#guard accBoth "int g(void); int h(void); int f(void) { volatile int a[2] = {[1] = g(), [0] = h()}; return 0; }" =
  ["scope [0]", "t0 := call g()", "t1 := ptrAdd &slot0 4:i64 x1 whole none", "vstore i32 @t1 t0 al4", "t2 := call h()",
   "vstore i32 @&slot0 t2 al4", "ret 0:i32", "end"]
-- The initialiser's value is converted first (a character, a `long`),
-- and read from a parameter, which is not volatile.
#guard accBoth "int f(int c) { volatile unsigned char b = c; volatile long l = b; return l; }" =
  ["scope [1, 2]", "t0 := load i32 @&slot0 al4 char", "t1 := u8(t0)", "vstore u8 @&slot1 t1 al1",
   "t2 := vload u8 @&slot1 al1 char", "t3 := i64(t2)", "vstore i64 @&slot2 t3 al8", "t4 := vload i64 @&slot2 al8 char",
   "t5 := i32(t4)", "ret t5", "end"]
-- The same without `volatile`: `init` and plain loads.
#guard accBoth "int f(void) { int x = 3; return x; }" =
  ["scope [0]", "init i32 @&slot0 3:i32 al4", "t0 := load i32 @&slot0 al4 char", "ret t0", "end"]
-- A volatile pointer object's initialisation (a null pointer constant,
-- C17 6.3.2.3p3) is a `vstore` at `ptr`; a volatile function pointer's is
-- refused, as its accesses are (`volOk`).
#guard accBoth "int f(void) { int *volatile p = 0; return 0; }" =
  ["scope [0]", "vstore ptr @&slot0 null al8", "ret 0:i32", "end"]
#guard accBoth "void g(void); int f(void) { void (*volatile p)(void) = g; return 0; }" =
  ["internal: a volatile initialisation outside the lowering's scalar types"]
-- A volatile floating object's initialisation is refused, as its
-- accesses are (`volOk`); `Typed` refuses it at every flag (below).
#guard accOf "double f(void) { volatile double d = 1.0; return d; }" true =
  ["internal: a volatile initialisation outside the lowering's scalar types"]
-- A function whose result is in memory: the result pointer is the entry
-- temporary 0 (kept for the `return`), with no load at entry, then the
-- volatile object's `vstore`, then the result object's initialisation (a
-- whole zero, then its members).
#guard accBoth "struct S { long a, b, c; }; struct S f(void) { volatile int x = 3; struct S r = {1, 2, 3}; return r; }" =
  ["scope [0, 1]", "vstore i32 @&slot0 3:i32 al4", "t1 := 0:i64", "loop",
   "if (t1 < 24:i64)", "else", "exit 0", "end", "t2 := ptrAdd &slot1 t1 x1 whole none", "init u8 @t2 0:u8 al1",
   "t1 := (t1 + 1:i64)", "end", "t3 := i64(1:i32)", "init i64 @&slot1 t3 al8", "t4 := i64(2:i32)",
   "t5 := ptrAdd &slot1 8:i64 x1 whole none", "init i64 @t5 t4 al8", "t6 := i64(3:i32)",
   "t7 := ptrAdd &slot1 16:i64 x1 whole none", "init i64 @t7 t6 al8", "instr", "ret t0", "end"]

/-- Whether `Typed` accepts `src`, with floats, at `vol := false` and at
`vol := true`. -/
def typedV (src : String) : List Bool := match parse src with
  | .ok p => [false, true].map fun vo => Frontend.Typed.checkAt true p false vo
  | .error _ => []

-- An initialised volatile automatic object, and an array of them with an
-- initialiser for each element, are typed at `vol := true` only; so is
-- the scalar's initialiser alone.
#guard typedV "int f(void) { volatile int x = 3; return x; }" = [false, true]
#guard typedV "void f(void) { volatile int x = 3; }" = [false, true]
#guard typedV "int f(void) { volatile int a[2] = {1, 2}; a[1] = a[0]; return a[1]; }" = [false, true]
#guard typedV "int f(void) { volatile int a[3] = {1}; return a[2]; }" = [false, false]
#guard typedV "int f(void) { volatile char s[3] = \"ab\"; return s[0]; }" = [false, false]
-- The result-in-memory function above is typed at `vol := true`.
#guard typedV "struct S { long a, b, c; }; struct S f(void) { volatile int x = 3; struct S r = {1, 2, 3}; return r; }" =
  [false, true]
-- A volatile `double`'s initialiser alone is refused at both flags; a
-- plain one is typed (both with floats).
#guard typedV "void f(void) { volatile double d = 1.0; }" = [false, false]
#guard typedV "void f(void) { double d = 1.0; }" = [true, true]

/-- A subobject path, by its element indices and member numbers. -/
def pathS (p : Array Ast.SubobjectStep) : String :=
  toString (p.toList.map fun | .element i => s!"[{i}]" | .member _ i => s!".{i}")

/-- Each initialiser step of the source's definitions, and whether
`Typed.initStep` accepts it at the floats flag `fl`, at `vol := false` and
at `vol := true`. Only the `.init` statements directly in a function's
body block are visited (enough for the fixtures here), with their steps
as `C.initPre` gives them: a leading whole zero for a structure, a union
or an array containing one, none for an array of scalars. -/
def initTyped (src : String) (fl : Bool) : List (String × List Bool) := match parse src with
  | .ok p => (p.functions.toList.filterMap (·.body)).flatMap fun b =>
      let X : Frontend.Typed.Ctx := { P := p, vars := b.params.toList.map (·.var) ++ b.locals.toList }
      match b.body with
      | .block _ ss => ss.toList.flatMap fun s => match s with
        | .init x steps => match X.varTy x with
          | some ty => (C.initPre ty steps).map fun st =>
              (match st with
                | .store p _ => s!"store {pathS p}"
                | .zero p => s!"zero {pathS p}"
                | .string p _ n => s!"string {pathS p} {n}",
               [false, true].map fun vo => Frontend.Typed.initStep X ty st fl false vo)
          | none => []
        | _ => []
      | _ => []
  | .error _ => []

-- The steps themselves: the zero steps of an array's omitted elements
-- (C17 6.7.9p10, p21) are refused at both flags when the elements are
-- volatile (`C.hasVolatile`) and typed when they are not, the explicit
-- store at `vol := true` only; a string step into a volatile array is
-- refused at both flags (`Slice.strArrOk`), into a plain one typed. So
-- the lowering's plain zero and string stores (`init`) meet no volatile
-- scalar or array subobject of a typed program (completeness limits: C
-- makes each element's zero a volatile write, `Step.initZeroVol`, and
-- has no rule for the string). `C.hasVolatile` does not look through
-- structure members, so this does not cover an omitted member with a
-- volatile field; the intake excludes such objects today, and the third
-- flip must keep them out (docs/design/VOLATILE.md). At both floats flags.
#guard [false, true].map (initTyped "void f(void) { volatile int a[3] = {1}; }") = List.replicate 2
  [("store [[0]]", [false, true]), ("zero [[1]]", [false, false]), ("zero [[2]]", [false, false])]
#guard [false, true].map (initTyped "void f(void) { int a[3] = {1}; }") = List.replicate 2
  [("store [[0]]", [true, true]), ("zero [[1]]", [true, true]), ("zero [[2]]", [true, true])]
#guard [false, true].map (initTyped "void f(void) { volatile char s[3] = \"ab\"; }") = List.replicate 2
  [("string [] 3", [false, false])]
#guard [false, true].map (initTyped "void f(void) { char s[3] = \"ab\"; }") = List.replicate 2
  [("string [] 3", [true, true])]

/-- For each array local of the source's definitions: `noArrVol` and `leafVol`. -/
def arrVol (src : String) : List (Bool × Bool) := match parse src with
  | .ok p => (p.functions.toList.filterMap (·.body)).flatMap fun b => b.locals.toList.filterMap fun v =>
      match v.type with
      | .mk (.array _ _) _ _ => some (noArrVol v.type, leafVol v.type)
      | _ => none
  | .error _ => []

-- The frontend puts an array's `volatile` on its elements (C17 6.7.3p10),
-- written on the declaration, through a typedef of the array type, on a
-- typedef of it, and for an array of arrays: no array type carries it
-- itself, so C's `initVol` (by the element's qualifier) and the object's
-- volatile bits agree for these shapes.
#guard arrVol "int f(void) { volatile int a[2] = {1, 2}; return a[0]; }" = [(true, true)]
#guard arrVol "typedef int A[2]; int f(void) { volatile A a = {1, 2}; return a[0]; }" = [(true, true)]
#guard arrVol "typedef int A[2]; typedef volatile A B; int f(void) { B a = {1, 2}; return a[0]; }" = [(true, true)]
#guard arrVol "int f(void) { volatile int a[2][2] = {1, 2, 3, 4}; return a[0][0]; }" = [(true, true)]

-- Volatile parameters (c-2a-iii-2d-1b). A function with a volatile
-- parameter is entered at `C.volEntry` (`C.CallStep.internalVol`): each
-- volatile parameter, in order, is initialised from its binding, then the
-- body runs. The lowering lowers that block (`Lower.entryStmt`), so each
-- initialisation is an `entry` read of the parameter's slot (C's
-- `EntryRead`, with no event; `IR.LoadOk` asks only that it be of a slot)
-- and a `vstore` back into it, the volatile write `C.Step.initVol` makes.
-- The `.init` of a parameter's name needs no special case: the name is a
-- local of the function's context, at its slot.
#guard accBoth "void f(volatile int x) { x = 1; }" =
  ["scope []", "t0 := load i32 @&slot0 al4 entry", "vstore i32 @&slot0 t0 al4", "scope []",
    "vstore i32 @&slot0 1:i32 al4", "end", "end"]
-- In parameter order, the plain parameter `a` skipped.
#guard accBoth "int f(int a, volatile int x, volatile char c) { return a + x + c; }" =
  ["scope []", "t0 := load i32 @&slot1 al4 entry", "vstore i32 @&slot1 t0 al4", "t1 := load i8 @&slot2 al1 entry",
    "vstore i8 @&slot2 t1 al1", "scope []", "t2 := load i32 @&slot0 al4 char", "t3 := vload i32 @&slot1 al4 char",
    "t4 := (t2 + t3)", "t5 := vload i8 @&slot2 al1 char", "t6 := i32(t5)", "t7 := (t4 + t6)", "ret t7", "end", "end"]
-- A volatile pointer parameter.
#guard accBoth "int f(volatile int x, int *volatile p) { return x + *p; }" =
  ["scope []", "t0 := load i32 @&slot0 al4 entry", "vstore i32 @&slot0 t0 al4", "t1 := load ptr @&slot1 al8 entry",
    "vstore ptr @&slot1 t1 al8", "scope []", "t2 := vload i32 @&slot0 al4 char", "t3 := vload ptr @&slot1 al8 char",
    "t4 := load i32 @t3 al4 char", "t5 := (t2 + t4)", "ret t5", "end", "end"]
-- A result returned in memory: the result pointer is the entry temporary
-- 0 (`funcMem`), with no load at entry, so the prologue comes first.
#guard accBoth "struct S { long a, b, c; }; struct S f(volatile int x) { struct S r = {x, 2, 3}; return r; }" =
  ["scope []", "t1 := load i32 @&slot0 al4 entry", "vstore i32 @&slot0 t1 al4",
    "scope [1]", "t2 := 0:i64", "loop", "if (t2 < 24:i64)", "else", "exit 0", "end",
    "t3 := ptrAdd &slot1 t2 x1 whole none", "init u8 @t3 0:u8 al1", "t2 := (t2 + 1:i64)", "end",
    "t4 := vload i32 @&slot0 al4 char", "t5 := i64(t4)", "init i64 @&slot1 t5 al8", "t6 := i64(2:i32)",
    "t7 := ptrAdd &slot1 8:i64 x1 whole none", "init i64 @t7 t6 al8", "t8 := i64(3:i32)",
    "t9 := ptrAdd &slot1 16:i64 x1 whole none", "init i64 @t9 t8 al8", "instr", "ret t0", "end", "end"]
-- The body's labels and `case`s keep their numbers inside the entry block.
#guard accBoth "int f(volatile int x) { goto l; l: return x; }" =
  ["scope []", "t0 := load i32 @&slot0 al4 entry", "vstore i32 @&slot0 t0 al4", "scope []", "goto 0", "label 0",
    "t1 := vload i32 @&slot0 al4 char", "ret t1", "end", "end", "end"]
#guard accBoth "int f(volatile int x) { switch (x) { case 1: return 2; } return x; }" =
  ["scope []", "t0 := load i32 @&slot0 al4 entry", "vstore i32 @&slot0 t0 al4", "scope []",
    "t1 := vload i32 @&slot0 al4 char", "switch t1", "scope []", "case 0 1..1", "ret 2:i32", "end", "end", "end",
    "t2 := vload i32 @&slot0 al4 char", "ret t2", "end", "end"]
-- Controls: a plain parameter, and a pointer to volatile (the parameter
-- itself is not volatile), are entered at the body, with no `entry` read.
#guard accBoth "void f(int x) { x = 1; }" = ["scope []", "store i32 @&slot0 1:i32 al4", "end"]
#guard accBoth "int f(volatile int *p) { return *p; }" =
  ["scope []", "t0 := load ptr @&slot0 al8 char", "t1 := vload i32 @t0 al4 char", "ret t1", "end"]
-- The two volatile-parameter definitions `void f(volatile int x) { x = 1; }`
-- and `int f(int a, volatile int x, volatile char c) { ... }`, and the
-- other fixtures above (the volatile pointer parameter, the memory
-- result, the `goto`, the `switch`), are typed at `vol := true` only.
#guard typedV "void f(volatile int x) { x = 1; }" = [false, true]
#guard typedV "int f(int a, volatile int x, volatile char c) { return a + x + c; }" = [false, true]
#guard typedV "int f(volatile int x, int *volatile p) { return x + *p; }" = [false, true]
#guard typedV "struct S { long a, b, c; }; struct S f(volatile int x) { struct S r = {x, 2, 3}; return r; }" = [false, true]
#guard typedV "int f(volatile int x) { goto l; l: return x; }" = [false, true]
#guard typedV "int f(volatile int x) { switch (x) { case 1: return 2; } return x; }" = [false, true]
-- So are the fixtures below: the bare two-parameter prologue, the mixed
-- parameter list, the variadic definition, the `goto` into a nested
-- scope, and the two multiline position fixtures.
#guard typedV "int f(volatile int x, volatile char c) { return x + c; }" = [false, true]
#guard typedV "int f(volatile int x, int a, volatile int y) { return x + a + y; }" = [false, true]
#guard typedV "int f(volatile int x, ...) { return x; }" = [false, true]
#guard typedV "int f(volatile int x) { goto in; { int y; in: y = x; return y; } }" = [false, true]
#guard typedV "int f(\n  volatile int x,\n  volatile int y)\n{\n  return x + y;\n}" = [false, true]
#guard typedV "struct S { long a, b, c; };\nstruct S f(\n  volatile int x,\n  volatile char c)\n{\n  struct S r = {x, c, 3};\n  return r;\n}" = [false, true]
-- The parameter's qualifier alone needs `vol := true`: an empty body.
#guard typedV "void f(volatile int x) {}" = [false, true]
#guard typedV "void f(int x) {}" = [true, true]

/-- Every `entry` read of a lowered statement is an ordinary `load` whose
operand is literally a slot's address (`&slotN`), and the number of
them; a `vload` marked `entry` fails the scan. The literal `&slotN` is a
property of the lowering (it reads the parameter's slot by name),
stronger than `IR.LoadOk`, which asks only that the resolved block be
one of the activation's slots. -/
def entryReads : Lc.Stmt → Bool × Nat
  | .instr (.load _ p _ .entry) => (match p with | .slot _ => true | _ => false, 1)
  | .instr (.vload _ _ _ .entry) => (false, 1)
  | .seq a b | .ite _ a b =>
    let (x, n) := entryReads a
    let (y, k) := entryReads b
    (x && y, n + k)
  | .block b | .loop b | .scope _ b | .label _ b | .switch _ b | .case _ _ _ b | .dflt _ b | .dynExit _ b => entryReads b
  | _ => (true, 0)

/-- `entryReads` of function `f` of `src`, lowered at the flag `fl`. -/
def entryReadsOf (fl : Bool) (src : String) : Option (Bool × Nat) :=
  match parse src with
  | .error _ => none
  | .ok p => match Lower.unit Target.x86_64_linux p fl with
    | .ok u => (u.funcs.find? (·.name.name == "f")).map (entryReads ·.body)
    | .error _ => none

-- `entry` reads are of slots only, one per volatile parameter; none for a
-- function without one, whatever its volatile accesses.
#guard [false, true].map (entryReadsOf · "int f(int a, volatile int x, volatile char c) { return a + x + c; }") =
  [some (true, 2), some (true, 2)]
#guard [false, true].map (entryReadsOf · "int f(volatile int x, int *volatile p) { return x + *p; }") =
  [some (true, 2), some (true, 2)]
#guard [false, true].map (entryReadsOf · "struct S { long a, b, c; }; struct S f(volatile int x) { struct S r = {x, 2, 3}; return r; }") =
  [some (true, 1), some (true, 1)]
#guard [false, true].map (entryReadsOf · "int f(volatile int *p, int x) { volatile int y = x; return *p + y; }") =
  [some (true, 0), some (true, 0)]
-- A read-modify-write of a volatile parameter reads it by `readKind`, a
-- `vload`, not `entry`: `x++`, `x += 2` and `--x` lower through the
-- read-modify-write branches, which call `readKind` directly, and the
-- lvalue conversion of `return x`, which `convKind` classifies, is
-- unmarked and of `x` at its declared volatile type. The only `entry`
-- read is the prologue's.
#guard [false, true].map (entryReadsOf · "int f(volatile int x) { x++; x += 2; --x; return x; }") =
  [some (true, 1), some (true, 1)]

/-- The memory instructions of a lowered statement, in structural order
(an `ite`'s two arms concatenated in syntax order), each with the slot it
addresses (`?` for an address that is not a literal slot): `load.k@s`
and `vload.k@s` with their load kind `k`, `store@s`, `vstore@s`,
`init@s`, the other memory instructions by name (`copy`, the atomic
ones, `va_*`, `call`), and the statements that call or
allocate (`callMem`, `endFull`, `dynAlloc`, `dynFree`, `alloca`). -/
def slotAccs : Lc.Stmt → List String
  | .instr (.load _ p _ k) => [s!"load.{kindName k}@{slotName p}"]
  | .instr (.vload _ p _ k) => [s!"vload.{kindName k}@{slotName p}"]
  | .instr (.store p _ _) => [s!"store@{slotName p}"]
  | .instr (.vstore p _ _) => [s!"vstore@{slotName p}"]
  | .instr (.init p _ _) => [s!"init@{slotName p}"]
  | .instr (.copy ..) => ["copy"]
  | .instr (.aload ..) => ["aload"]
  | .instr (.astore ..) => ["astore"]
  | .instr (.armw ..) => ["armw"]
  | .instr (.vaStart ..) => ["va_start"]
  | .instr (.vaEnd ..) => ["va_end"]
  | .instr (.vaArg ..) => ["va_arg"]
  | .instr (.vaCopy ..) => ["va_copy"]
  | .instr (.call ..) => ["call"]
  | .callMem .. => ["callMem"]
  | .endFull => ["endFull"]
  | .dynAlloc .. => ["dynAlloc"]
  | .dynFree .. => ["dynFree"]
  | .alloca .. => ["alloca"]
  | .seq a b | .ite _ a b => slotAccs a ++ slotAccs b
  | .block b | .loop b | .scope _ b | .label _ b | .switch _ b | .case _ _ _ b | .dflt _ b | .dynExit _ b => slotAccs b
  | _ => []
where
  slotName : IR.Expr .ptr → String
    | .slot n => s!"{n}"
    | _ => "?"
  kindName : IR.LoadKind → String
    | .plain => "plain"
    | .char => "char"
    | .fnPtr => "fnPtr"
    | .entry => "entry"

/-- `slotAccs` of function `f` of `src`, lowered at the flag `fl`. -/
def slotAccsOf (fl : Bool) (src : String) : Option (List String) :=
  match parse src with
  | .error _ => none
  | .ok p => match Lower.unit Target.x86_64_linux p fl with
    | .ok u => (u.funcs.find? (·.name.name == "f")).map (slotAccs ·.body)
    | .error _ => none

-- The whole lowered body, in order, at both flags (`accOf`): which access
-- belongs to which source operation (`x++` adds 1, `x += 2` adds 2,
-- `--x` subtracts 1), and no jump or other statement among them.
#guard [false, true].map (accOf "int f(volatile int x) { x++; x += 2; --x; return x; }" ·) = List.replicate 2
  ["scope []", "t0 := load i32 @&slot0 al4 entry", "vstore i32 @&slot0 t0 al4", "scope []",
   "t1 := vload i32 @&slot0 al4 char", "t2 := i32(t1)", "t3 := (t2 + 1:i32)", "t4 := i32(t3)",
   "vstore i32 @&slot0 t4 al4", "t5 := vload i32 @&slot0 al4 char", "t6 := i32(t5)", "t7 := (t6 + 2:i32)",
   "t8 := i32(t7)", "vstore i32 @&slot0 t8 al4", "t9 := vload i32 @&slot0 al4 char", "t10 := i32(t9)",
   "t11 := (t10 - 1:i32)", "t12 := i32(t11)", "vstore i32 @&slot0 t12 al4", "t13 := vload i32 @&slot0 al4 char",
   "ret t13", "end", "end"]
-- The same function, instruction by instruction: the prologue's `entry`
-- load and its `vstore` (the parameter's initialisation, `C.volEntry`),
-- then each read-modify-write's `vload` (kind `char`) and `vstore` of
-- slot 0, then `return x`'s `vload`. No RMW read is an ordinary load,
-- none is missing, and there is no other memory instruction.
#guard [false, true].map (slotAccsOf · "int f(volatile int x) { x++; x += 2; --x; return x; }") =
  [some ["load.entry@0", "vstore@0", "vload.char@0", "vstore@0", "vload.char@0", "vstore@0", "vload.char@0", "vstore@0",
     "vload.char@0"],
   some ["load.entry@0", "vstore@0", "vload.char@0", "vstore@0", "vload.char@0", "vstore@0", "vload.char@0", "vstore@0",
     "vload.char@0"]]
-- #1679: a K&R definition's volatile parameter, received as the
-- unqualified `int` and unused in the body, is initialised at entry as a
-- prototyped one is: the prologue's `entry` load and its `vstore`, the
-- only memory instructions, and the same lowered body, which passes the
-- Lc check (`accOf` gives the body only then).
#guard [false, true].map (slotAccsOf · "void f(x) volatile int x; { }") =
  [some ["load.entry@0", "vstore@0"], some ["load.entry@0", "vstore@0"]]
#guard [false, true].map (accOf "void f(x) volatile int x; { }" ·) = [false, true].map (accOf "void f(volatile int x) { }" ·)
#guard [false, true].map (fun fl => (accOf "void f(x) volatile int x; { }" fl).take 3) = List.replicate 2
  ["scope []", "t0 := load i32 @&slot0 al4 entry", "vstore i32 @&slot0 t0 al4"]
#guard [false, true].map (entryReadsOf · "int f(a, x) int a; volatile long x; { return a; }") = [some (true, 1), some (true, 1)]
-- Its whole body: the 64-bit entry load and `vstore` are of `x`'s slot
-- (1), and the body's `return a` an ordinary load of `a`'s (0).
#guard [false, true].map (accOf "int f(a, x) int a; volatile long x; { return a; }" ·) = List.replicate 2
  ["scope []", "t0 := load i64 @&slot1 al8 entry", "vstore i64 @&slot1 t0 al8", "scope []",
   "t1 := load i32 @&slot0 al4 char", "ret t1", "end", "end"]
-- These K&R definitions are in the slice (since #1679) at both flags, so
-- the guards above are of admitted programs.
#guard ["void f(x) volatile int x; { }", "int f(a, x) int a; volatile long x; { return a; }"].all fun src =>
  [false, true].all fun fl => match parse src with
    | .ok p => (Frontend.Slice.checkAt fl p).isEmpty
    | .error _ => false
-- The scan rejects an ordinary `entry` load whose operand is not a
-- literal slot address (here a temporary) ...
#guard entryReads (.instr (.load (t := .int .b32 true) ⟨2⟩ (.temp ⟨1⟩) 4 .entry)) = (false, 1)
-- ... and a `vload` marked `entry`, whatever its operand.
#guard entryReads (.instr (.vload (t := .int .b32 true) ⟨0⟩ (.slot 0) 4 .entry)) = (false, 1)
#guard entryReads (.instr (.vload (t := .int .b32 true) ⟨2⟩ (.temp ⟨1⟩) 4 .entry)) = (false, 1)
#guard entryReads (.seq (.instr (.load (t := .int .b32 true) ⟨0⟩ (.slot 0) 4 .entry))
  (.instr (.vload (t := .int .b32 true) ⟨1⟩ (.slot 0) 4 .entry))) = (false, 2)

-- A plain parameter between two volatile ones: entry pairs for slots 0
-- and 2, in that order, none for slot 1.
#guard accBoth "int f(volatile int x, int a, volatile int y) { return x + a + y; }" =
  ["scope []", "t0 := load i32 @&slot0 al4 entry", "vstore i32 @&slot0 t0 al4", "t1 := load i32 @&slot2 al4 entry",
    "vstore i32 @&slot2 t1 al4", "scope []", "t2 := vload i32 @&slot0 al4 char", "t3 := load i32 @&slot1 al4 char",
    "t4 := (t2 + t3)", "t5 := vload i32 @&slot2 al4 char", "t6 := (t4 + t5)", "ret t6", "end", "end"]

/-- Function `f` of `src`, lowered at the flag `fl`. -/
def fnOf (src : String) (fl : Bool := false) : Option Lc.Func := match parse src with
  | .error _ => none
  | .ok p => match Lower.unit Target.x86_64_linux p fl with
    | .ok u => u.funcs.find? (·.name.name == "f")
    | .error _ => none

-- The memory-result fixture above receives its result pointer in the
-- entry temporary 0 (`resParam`), which its `ret t0` returns, at both flags.
#guard [false, true].map (fun fl => (fnOf "struct S { long a, b, c; }; struct S f(volatile int x) { struct S r = {x, 2, 3}; return r; }" fl).map (·.resParam)) =
  [some (some ⟨.ptr, ⟨0⟩⟩), some (some ⟨.ptr, ⟨0⟩⟩)]

-- A variadic definition (C's `internalVa` also enters at `volEntry`): the
-- named parameter's entry pair, and the variadic entry record kept, as
-- for the plain control.
#guard accBoth "int f(volatile int x, ...) { return x; }" =
  ["scope []", "t0 := load i32 @&slot0 al4 entry", "vstore i32 @&slot0 t0 al4", "scope []",
    "t1 := vload i32 @&slot0 al4 char", "ret t1", "end", "end"]
#guard [false, true].map (fun fl => (fnOf "int f(volatile int x, ...) { return x; }" fl).map (·.va)) =
  [some (some (8, 48, 0)), some (some (8, 48, 0))]
#guard (fnOf "int f(int x, ...) { return x; }").map (·.va) = some (some (8, 48, 0))

/-- The `goto`s of a lowered statement, each with its label and path. -/
def gotos : Lc.Stmt → List (Nat × List (List SlotId))
  | .goto l p => [(l, p)]
  | .seq a b | .ite _ a b => gotos a ++ gotos b
  | .block b | .loop b | .scope _ b | .label _ b | .switch _ b | .case _ _ _ b | .dflt _ b | .dynExit _ b => gotos b
  | _ => []

-- A `goto` into the scope of `y`, whose type is not variably modified
-- (C17 6.8.6.1p1 forbids only that case), inside the
-- entry block: the target's path is the entry block's scope, the body's,
-- then `y`'s (slot 1).
#guard accBoth "int f(volatile int x) { goto in; { int y; in: y = x; return y; } }" =
  ["scope []", "t0 := load i32 @&slot0 al4 entry", "vstore i32 @&slot0 t0 al4", "scope []", "goto 0", "scope [1]",
    "label 0", "t1 := vload i32 @&slot0 al4 char", "store i32 @&slot1 t1 al4", "end", "t2 := load i32 @&slot1 al4 char",
    "ret t2", "end", "end", "end"]
#guard [false, true].map (fun fl => (fnOf "int f(volatile int x) { goto in; { int y; in: y = x; return y; } }" fl).map (gotos ·.body)) =
  [some [(0, [[], [], [1]])], some [(0, [[], [], [1]])]]

/-- The nodes of a lowered statement in pre-order (`Lc.Stmt.size`), an
instruction or other leaf as `acc` prints it, a compound one as `none`. -/
def nodes : Lc.Stmt → List (Option String)
  | .seq a b | .ite _ a b => none :: (nodes a ++ nodes b)
  | .block b | .loop b | .scope _ b | .label _ b | .case _ _ _ b | .dflt _ b | .switch _ b | .dynExit _ b => none :: nodes b
  | s => [(acc s).head?]

/-- Each leaf of a lowered function's body with its position's line. -/
def instrLines (f : Lc.Func) : List (String × Nat) :=
  ((nodes f.body).zip (f.pos.map (·.line))).filterMap fun (s, l) => s.map (·, l)

-- Positions of the entry code (`LowerPos.sitePos` of `entrySrc`): each
-- entry pair has its parameter's line (2, 3), the body its own (5); the
-- definition is at line 1.
#guard (fnOf "int f(\n  volatile int x,\n  volatile int y)\n{\n  return x + y;\n}").map
    (fun f => (f.pos.length == f.body.size, f.declPos.map (·.line), instrLines f)) =
  some (true, some 1,
    [("t0 := load i32 @&slot0 al4 entry", 2), ("vstore i32 @&slot0 t0 al4", 2), ("t1 := load i32 @&slot1 al4 entry", 3),
      ("vstore i32 @&slot1 t1 al4", 3), ("t2 := vload i32 @&slot0 al4 char", 5),
      ("t3 := vload i32 @&slot1 al4 char", 5), ("t4 := (t2 + t3)", 5), ("ret t4", 5)])
-- With a result in memory (`funcMem`): the result pointer is the entry
-- temporary 0, with no instruction; the entry pairs have their
-- parameters' lines (3, 4), the body's code its own (6, 7).
#guard (fnOf "struct S { long a, b, c; };\nstruct S f(\n  volatile int x,\n  volatile char c)\n{\n  struct S r = {x, c, 3};\n  return r;\n}").map
    (fun f => (f.pos.length == f.body.size, f.declPos.map (·.line), instrLines f)) =
  some (true, some 2,
    [("t1 := load i32 @&slot0 al4 entry", 3), ("vstore i32 @&slot0 t1 al4", 3),
      ("t2 := load i8 @&slot1 al1 entry", 4), ("vstore i8 @&slot1 t2 al1", 4), ("t3 := 0:i64", 6), ("exit 0", 6),
      ("t4 := ptrAdd &slot2 t3 x1 whole none", 6), ("init u8 @t4 0:u8 al1", 6), ("t3 := (t3 + 1:i64)", 6),
      ("t5 := vload i32 @&slot0 al4 char", 6), ("t6 := i64(t5)", 6), ("init i64 @&slot2 t6 al8", 6),
      ("t7 := vload i8 @&slot1 al1 char", 6), ("t8 := i64(t7)", 6), ("t9 := ptrAdd &slot2 8:i64 x1 whole none", 6),
      ("init i64 @t9 t8 al8", 6), ("t10 := i64(3:i32)", 6), ("t11 := ptrAdd &slot2 16:i64 x1 whole none", 6),
      ("init i64 @t11 t10 al8", 6), ("instr", 7), ("ret t0", 7)])
-- Its result pointer is the entry temporary 0 (`resParam`), at both flags.
#guard [false, true].map (fun fl => (fnOf "struct S { long a, b, c; };\nstruct S f(\n  volatile int x,\n  volatile char c)\n{\n  struct S r = {x, c, 3};\n  return r;\n}" fl).map (·.resParam)) =
  [some (some ⟨.ptr, ⟨0⟩⟩), some (some ⟨.ptr, ⟨0⟩⟩)]

/-! ### The prologue of a lowered function, run (`Lc`)

The entry code of `int f(volatile int x, volatile char c)`: each
parameter's `entry` read of its slot (no event) and its `vstore` back
(a volatile write). What is checked:

* the lowering's printed prologue, at each flag separately, is that of
  `prologue`, a statement built by hand; and the lowered function's
  parameter list, slots and declarations are `x` at slot 0 (an `int`,
  4 bytes) and `c` at slot 1 (a `char`, 1 byte), both volatile, with no
  temp entry parameter, so binding the arguments in order allocates
  slot 0's block, then slot 1's (`G`'s slot map, for a memory with no
  block before them);
* `lc_vol_param_prologue`: `prologue` has a ten-step `Lc` trace, in the
  memory `m₀` bound by hand to `3` (block 0, placed at 16) and `5`
  (block 1, placed at 32), whose two event-labelled steps are, in order,
  a 32-bit write of 3 at 16 and an 8-bit write of 5 at 32;
* `ldX_silent`, `ldC_silent`: each entry read has no event-labelled step
  at all, from any state at it. -/

namespace Prologue

open VerifiedCC.C (Mem Block Event)

def ldX : Instr := .load (t := .int .b32 true) ⟨0⟩ (.slot 0) 4 .entry
def stX : Instr := .vstore (.slot 0) (.temp (t := .int .b32 true) ⟨0⟩) 4
def ldC : Instr := .load (t := .int .b8 true) ⟨1⟩ (.slot 1) 1 .entry
def stC : Instr := .vstore (.slot 1) (.temp (t := .int .b8 true) ⟨1⟩) 1

/-- The prologue: `x`'s initialisation, then `c`'s. -/
def prologue : Lc.Stmt := .seq (.seq (.instr ldX) (.instr stX)) (.seq (.instr ldC) (.instr stC))

#guard acc prologue = ["t0 := load i32 @&slot0 al4 entry", "vstore i32 @&slot0 t0 al4",
  "t1 := load i8 @&slot1 al1 entry", "vstore i8 @&slot1 t1 al1"]
#guard [false, true].map (fun fl => (accOf "int f(volatile int x, volatile char c) { return x + c; }" fl).take 5) =
  [("scope []" :: acc prologue), ("scope []" :: acc prologue)]
/-- The parameter list (slot, IR type), whether there is no temp entry
parameter, and the slots (id, size, alignment, volatile) of `f`. -/
def paramShape (f : Lc.Func) : List (Nat × String) × Bool × List (Nat × Nat × Nat × Bool) :=
  (f.params.map (fun p => (p.1, styS p.2)), f.resParam.isNone,
    f.slots.map fun d => (d.id, d.size, d.align, d.type.quals.volatile))

#guard [false, true].map (fun fl => (fnOf "int f(volatile int x, volatile char c) { return x + c; }" fl).map paramShape) ==
  [some ([(0, "i32"), (1, "i8")], true, [(0, 4, 4, true), (1, 1, 1, true)]),
   some ([(0, "i32"), (1, "i8")], true, [(0, 4, 4, true), (1, 1, 1, true)])]

/-- The parameters' blocks, of their declared types: `x`'s a `volatile
int` holding 3, `c`'s a `volatile char` holding 5. -/
def bX : Block := C.SemTestsVolatile.blk 4 (fun i => if i = 0 then .int 3 else .int 0)
  (C.SemTests.fixTy (C.SemTests.fxQ .int { volatile := true }))
def bC : Block := { C.SemTestsVolatile.blk 1 (fun _ => .int 5) (C.SemTests.fixTy (C.SemTests.fxQ .char { volatile := true })) with
  align := 1, addr := some 32 }

def m₀ : Mem :=
  { blocks := fun b => if b = 0 then some bX else if b = 1 then some bC else none, next := 2, clock := 1,
    retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

def G : Cfg.Ctx := { sym := fun _ => none, slot := fun s => if s = 0 then some 0 else if s = 1 then some 1 else none }

theorem ldX_step (X : Cfg.Ctx) (hX : X.slot = G.slot) (ρ : Cfg.Temps) :
    InstrStep X ρ ldX m₀ (ρ.set ⟨.int .b32 true, ⟨0⟩⟩ (.int 3)) m₀ :=
  .load (q := .blk 0 0 .whole) (b := 0) (off := 0) (by simp [Expr.eval, hX, G])
    (Mem.LoadV.ofLoad (.mk (.blk rfl rfl rfl (by decide) (C.SemTestsVolatile.aligned0 rfl rfl (by decide))) rfl
      (.int (ints := [3, 0, 0, 0]) (C.SemTestsVolatile.exposeInts _ [3, 0, 0, 0]) rfl)) (by simp))
    ⟨0, by rw [hX]; rfl⟩

theorem ldC_step (X : Cfg.Ctx) (hX : X.slot = G.slot) (ρ : Cfg.Temps) (m : Mem) (hb : m.blocks 1 = some bC) :
    InstrStep X ρ ldC m (ρ.set ⟨.int .b8 true, ⟨1⟩⟩ (.int 5)) m :=
  .load (q := .blk 1 0 .whole) (b := 1) (off := 0) (by simp [Expr.eval, hX, G])
    (Mem.LoadV.ofLoad (.mk (.blk hb rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) hb
      (.int (ints := [5]) (C.SemTestsVolatile.exposeInts _ [5]) rfl)) (by simp))
    ⟨1, by rw [hX]; rfl⟩

theorem stX_step (X : Cfg.Ctx) (hX : X.slot = G.slot) (ρ : Cfg.Temps) :
    ∃ m₁, VolInstrStep X (ρ.set ⟨.int .b32 true, ⟨0⟩⟩ (.int 3)) stX m₀ (.vol true 16 (.mk 32 (BitVec.ofInt 32 3)))
      (ρ.set ⟨.int .b32 true, ⟨0⟩⟩ (.int 3)) m₁ ∧ m₁.blocks 1 = some bC :=
  ⟨_, .store (q := .blk 0 0 .whole) (v := .int 3) (b := 0) (off := 0) (base := 16) (by simp [Expr.eval, hX, G])
    (by simp [Expr.eval, Cfg.Temps.set])
    (.mk (.blk rfl rfl rfl (by decide) (C.SemTestsVolatile.aligned0 rfl rfl (by decide))) rfl (by writable_bytes) rfl)
    (.known rfl rfl rfl) .int, rfl⟩

theorem stC_step (X : Cfg.Ctx) (hX : X.slot = G.slot) (ρ : Cfg.Temps) (m : Mem) (hb : m.blocks 1 = some bC) :
    ∃ m₂, VolInstrStep X (ρ.set ⟨.int .b8 true, ⟨1⟩⟩ (.int 5)) stC m (.vol true 32 (.mk 8 (BitVec.ofInt 8 5)))
      (ρ.set ⟨.int .b8 true, ⟨1⟩⟩ (.int 5)) m₂ :=
  ⟨_, .store (q := .blk 1 0 .whole) (v := .int 5) (b := 1) (off := 0) (base := 32) (by simp [Expr.eval, hX, G])
    (by simp [Expr.eval, Cfg.Temps.set])
    (.mk (.blk hb rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) hb (by writable_bytes) rfl)
    (.known (blk := Mem.setBytes bC 0 ((C.bytesOfInt Bits.b8.bytes 5).map .int)) (by simp [Mem.update, Mem.commit]) rfl rfl) .int⟩

/-- **`prologue` has a ten-step trace**, from an activation whose slots
are `G`'s, in the hand-bound memory `m₀`: the reads (steps 3 and 8) and
the statement steps are labelled `none`; the two `vstore`s (steps 5 and
10) make, in order, the 32-bit write of 3 at 16 and the 8-bit write of 5
at 32, recorded in that order. (That the reads have no event-labelled
step at all is `ldX_silent` and `ldC_silent`.) -/
theorem lc_vol_param_prologue {E : C.EnvSpec} {log : List Event} (a : Lc.Act) (k : Lc.Cont) (stk : List Lc.Frame)
    (hc : (a.ctx []).slot = G.slot) :
    ∃ (s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ : Lc.State) (a' : Lc.Act) (m' : Mem),
      Lc.Step [] E log (.stmt prologue k a stk m₀) none s₁ ∧ Lc.Step [] E log s₁ none s₂ ∧
      Lc.Step [] E log s₂ none s₃ ∧ Lc.Step [] E log s₃ none s₄ ∧
      Lc.Step [] E log s₄ (some (.vol true 16 (.mk 32 (BitVec.ofInt 32 3)))) s₅ ∧
      Lc.Step [] E log s₅ none s₆ ∧ Lc.Step [] E log s₆ none s₇ ∧ Lc.Step [] E log s₇ none s₈ ∧
      Lc.Step [] E log s₈ none s₉ ∧
      Lc.Step [] E log s₉ (some (.vol true 32 (.mk 8 (BitVec.ofInt 8 5))))
        (.stmt .skip k a' (Lc.recordEv (Lc.recordEv stk (.vol true 16 (.mk 32 (BitVec.ofInt 32 3))))
          (.vol true 32 (.mk 8 (BitVec.ofInt 8 5)))) m') := by
  obtain ⟨m₁, hsX, hb₁⟩ := stX_step ({ a with temps := a.temps.set ⟨.int .b32 true, ⟨0⟩⟩ (.int 3) }.ctx []) hc a.temps
  obtain ⟨m₂, hsC⟩ := stC_step ({ a with temps := (a.temps.set ⟨.int .b32 true, ⟨0⟩⟩ (.int 3)).set ⟨.int .b8 true, ⟨1⟩⟩ (.int 5) }.ctx [])
    hc (a.temps.set ⟨.int .b32 true, ⟨0⟩⟩ (.int 3)) m₁ hb₁
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, .seq, .seq, .instr (ldX_step _ hc _), .skipSeq, .vol hsX, .skipSeq, .seq,
    .instr (ldC_step _ hc _ _ hb₁), .skipSeq, .vol hsC⟩

/-- **The first entry read is silent**: from any state at it, `ldX` has
no event-labelled step (it is an ordinary `load`: not a volatile
access, not a call). -/
theorem ldX_silent {E : C.EnvSpec} {log : List Event} (a : Lc.Act) (k : Lc.Cont) (stk : List Lc.Frame) (m : Mem) :
    ¬ ∃ ev s', Lc.Step [] E log (.stmt (.instr ldX) k a stk m) (some ev) s' := by
  rintro ⟨ev, s', h⟩
  cases h with
  | vol hv => cases hv
  | atomVol hv => cases hv
  | call hc => cases hc

/-- **The second entry read is silent**, as `ldX_silent`. -/
theorem ldC_silent {E : C.EnvSpec} {log : List Event} (a : Lc.Act) (k : Lc.Cont) (stk : List Lc.Frame) (m : Mem) :
    ¬ ∃ ev s', Lc.Step [] E log (.stmt (.instr ldC) k a stk m) (some ev) s' := by
  rintro ⟨ev, s', h⟩
  cases h with
  | vol hv => cases hv
  | atomVol hv => cases hv
  | call hc => cases hc

/-! #### C's entry of the same function, against the prologue (iii-2d-2d)

`C.volEntry` of a synthetic activation with the same two parameter
declarations as `int f(volatile int x, volatile char c)` (`bodyXC`, whose
body is empty: only the entry prefix is compared), with `x` in block 0
and `c` in block 1 of the same memory `m₀`: the block of the prologue, then each parameter's initialisation
from its bound value, read through the parameter's type without
`volatile` (`C.paramRead`, no event: the lowering's `entry` read, S2),
and its volatile write (`Step.initVol`, the lowering's `vstore`, S1).
Its two event-labelled steps are `lc_vol_param_prologue`'s, in the same
order: the 32-bit write of 3 at 16, then the 8-bit write of 5 at 32
(`c_vol_param_prologue`, `vol_param_prologue_events`). -/

open VerifiedCC.C.SemTestsVolatile (L aligned0 exposeInts noConflict_le1)

def vInt : Ast.QualType := .mk (.int .int) { volatile := true } none
def vChar : Ast.QualType := .mk (.int .char) { volatile := true } none
def pX : Ast.Param := { var := { name := "x", type := vInt, align := 4, loc := default }, incoming := vInt }
def pC : Ast.Param := { var := { name := "c", type := vChar, align := 1, loc := default }, incoming := vChar }
def bodyXC : Ast.FunctionBody := { params := #[pX, pC], locals := #[], body := .block #[] #[] }
def actXC : C.Act :=
  { unit := 0, fn := default, body := bodyXC, locals := fun v => if v = "x" then some 0 else if v = "c" then some 1 else none,
    va := none }

def evX : Event := .vol true 16 (.mk 32 (BitVec.ofInt 32 3))
def evC : Event := .vol true 32 (.mk 8 (BitVec.ofInt 8 5))

/-- **C's entry of `f`**: eighteen steps from `volEntry bodyXC` to the
body, every one labelled `none` but the two `initVol`s (steps 8 and 16),
labelled `evX` then `evC`. -/
theorem c_vol_param_prologue {E : C.EnvSpec} {log : List Event} (k : C.Cont) :
    ∃ (s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇ : C.State) (m' : Mem),
      C.Step L E log (.stmt (C.volEntry bodyXC) k actXC [] m₀) none s₁ ∧ C.Step L E log s₁ none s₂ ∧
      C.Step L E log s₂ none s₃ ∧ C.Step L E log s₃ none s₄ ∧ C.Step L E log s₄ none s₅ ∧ C.Step L E log s₅ none s₆ ∧
      C.Step L E log s₆ none s₇ ∧ C.Step L E log s₇ (some evX) s₈ ∧ C.Step L E log s₈ none s₉ ∧
      C.Step L E log s₉ none s₁₀ ∧ C.Step L E log s₁₀ none s₁₁ ∧ C.Step L E log s₁₁ none s₁₂ ∧
      C.Step L E log s₁₂ none s₁₃ ∧ C.Step L E log s₁₃ none s₁₄ ∧ C.Step L E log s₁₄ none s₁₅ ∧
      C.Step L E log s₁₅ (some evC) s₁₆ ∧ C.Step L E log s₁₆ none s₁₇ ∧
      C.Step L E log s₁₇ none (.stmt bodyXC.body (.seq [] (.endBlock [] k)) actXC [] m') := by
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .block .nil, .nullSeq,
    .initS (b := 0) (lv := pX.var) rfl rfl (.inl rfl), .initStore rfl,
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) .here)
      (.unfold (n := .conv .lvalue _ true false []) (cat := .rvalue) rfl),
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 0) rfl .here)) (.localVar rfl),
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) .here)
      (.load (c := .int 4 true) (al := 4) (b := 0) (off := 0) rfl rfl
        (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl
          (.int (ints := [3, 0, 0, 0]) (exposeInts _ [3, 0, 0, 0]) rfl)) (by simp)) (by simp [C.WriteClash])),
    .initVol (c := .int 4 true) (al := 4) (base := 16) rfl rfl
      (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl rfl) (.known rfl rfl rfl) (.int rfl),
    .initNil, .nullSeq,
    .initS (b := 1) (lv := pC.var) rfl rfl (.inl rfl), .initStore rfl,
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) .here)
      (.unfold (n := .conv .lvalue _ true false []) (cat := .rvalue) rfl),
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 0) rfl .here)) (.localVar rfl),
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) .here)
      (.load (c := .int 1 true) (al := 1) (b := 1) (off := 0) rfl rfl
        (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
          (.int (ints := [5]) (exposeInts _ [5]) rfl)) (by simp)) (by simp [C.WriteClash])),
    .initVol (c := .int 1 true) (al := 1) (base := 32) rfl rfl
      (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl rfl) (.known rfl rfl rfl) (.int rfl),
    .initNil, .nullSeq⟩

/-- **Both entry reads of the C trace are `C.EntryRead`** (`x`'s at
block 0, `c`'s at block 1, in `actXC`), so `RedUB.volObj`, which asks
`¬ C.EntryRead`, makes neither undefined: the trace's loads are the only
steps of those redexes' rules that apply. -/
theorem c_entry_reads :
    C.EntryRead ⟨L, actXC⟩ (.op (.conv .lvalue (.mk (.var (.local "x")) (.mk (.int .int) {} none) .lvalue default) true false [])
      (.mk (.int .int) {} none) [.loc (.blk 0 0 .whole) []]) ∧
    C.EntryRead ⟨L, actXC⟩ (.op (.conv .lvalue (.mk (.var (.local "c")) (.mk (.int .char) {} none) .lvalue default) true false [])
      (.mk (.int .char) {} none) [.loc (.blk 1 0 .whole) []]) :=
  ⟨⟨pX, by simp [actXC, bodyXC], rfl, rfl, rfl⟩, ⟨pC, by simp [actXC, bodyXC], rfl, rfl, rfl⟩⟩

/-- **The same events, in the same order**: from the same memory, the
lowered prologue's ten-step trace and C's eighteen-step trace from
`volEntry bodyXC` to its body (each connected, every other step
labelled `none`) each make exactly the volatile writes `evX` then
`evC`; both entry reads are silent (`ldX_silent`, `ldC_silent`). -/
theorem vol_param_prologue_events {E : C.EnvSpec} {log : List Event} (a : Lc.Act) (K : Lc.Cont) (stk : List Lc.Frame)
    (hc : (a.ctx []).slot = G.slot) (k : C.Cont) :
    (∃ (s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ : Lc.State) (a' : Lc.Act) (m' : Mem),
      Lc.Step [] E log (.stmt prologue K a stk m₀) none s₁ ∧ Lc.Step [] E log s₁ none s₂ ∧
      Lc.Step [] E log s₂ none s₃ ∧ Lc.Step [] E log s₃ none s₄ ∧ Lc.Step [] E log s₄ (some evX) s₅ ∧
      Lc.Step [] E log s₅ none s₆ ∧ Lc.Step [] E log s₆ none s₇ ∧ Lc.Step [] E log s₇ none s₈ ∧
      Lc.Step [] E log s₈ none s₉ ∧
      Lc.Step [] E log s₉ (some evC) (.stmt .skip K a' (Lc.recordEv (Lc.recordEv stk evX) evC) m')) ∧
    (∃ (s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ s₁₇ : C.State) (m' : Mem),
      C.Step L E log (.stmt (C.volEntry bodyXC) k actXC [] m₀) none s₁ ∧ C.Step L E log s₁ none s₂ ∧
      C.Step L E log s₂ none s₃ ∧ C.Step L E log s₃ none s₄ ∧ C.Step L E log s₄ none s₅ ∧ C.Step L E log s₅ none s₆ ∧
      C.Step L E log s₆ none s₇ ∧ C.Step L E log s₇ (some evX) s₈ ∧ C.Step L E log s₈ none s₉ ∧
      C.Step L E log s₉ none s₁₀ ∧ C.Step L E log s₁₀ none s₁₁ ∧ C.Step L E log s₁₁ none s₁₂ ∧
      C.Step L E log s₁₂ none s₁₃ ∧ C.Step L E log s₁₃ none s₁₄ ∧ C.Step L E log s₁₄ none s₁₅ ∧
      C.Step L E log s₁₅ (some evC) s₁₆ ∧ C.Step L E log s₁₆ none s₁₇ ∧
      C.Step L E log s₁₇ none (.stmt bodyXC.body (.seq [] (.endBlock [] k)) actXC [] m')) :=
  ⟨lc_vol_param_prologue a K stk hc, c_vol_param_prologue k⟩

end Prologue

/-! ### Initialising a volatile automatic object (iii-2d-2c)

Instruction-level correspondence tests for `C.Step.initVol` (the
simulation's `initVol_step`), on `volatile int a[2] = {7, 7};` in slot 0:
block 0 of 8 bytes, placed at 16. The lowered initialising stores
(`initInstr`) take the two address paths of `done_init`:
* `a[0]`, at offset 0: `vstore i32 @&slot0 7:i32 al4`, whose step is the
  event, the write of 7 at 16;
* `a[1]`, at offset 4: first `t0 := ptrAdd @&slot0 4` (`OffR.pos`), a silent
  instruction step (`InstrStep`, no event), whose every step sets `t0` to
  the element's address and keeps the memory; then `vstore i32 @t0 7:i32
  al4`, the write of 7 at 20.

Every step of each `vstore` is C's initialisation of the element with the
same event (`cInit_of_vstore`, through the store half the assignment
shares, `vstore_half`, at `vintTy.ty.nonAtomic`). C's initialisation of
`a[1]` records no write of 8 (`c_init_not8`). The undefined cases are
separated: past the object's end the store fails, the lowered `vstore` has
no step and C's initialisation is undefined by `initUB`; an indeterminate
value is stored by the lowered `vstore` with any bits, and C's
initialisation, which does store it, has no event value and is undefined by
`initVolUB`. The type equality `initVol` needs is `initTy_vol`'s, at both
flags; `initTy` refuses a volatile floating and a volatile atomic type at
both flags. -/

namespace E2EInit

open VerifiedCC.C (Mem Event)
open VerifiedCC.C.SemTestsVolatile (mem zeros vI2 vintTy aligned0 resolve4)
open E2E (seven32 a L t3)

/-- Slot 0 is block 0. -/
def Gs : Cfg.Ctx := { sym := fun _ => none, slot := fun s => if s = 0 then some 0 else none }

def ρ₀ : Cfg.Temps := Cfg.Temps.init

/-- `t0` holds `&a[1]`, after the address step. -/
def ρ₁ : Cfg.Temps := ρ₀.set ⟨.ptr, ⟨0⟩⟩ (.ptr (.blk 0 4 .whole))

/-- `t0` holds a pointer past the end of `a`. -/
def ρ₈ : Cfg.Temps := ρ₀.set ⟨.ptr, ⟨0⟩⟩ (.ptr (.blk 0 8 .whole))

/-- The lowered initialisations: `a[0]` stores to the slot; `a[1]`
computes its address into `t0`, then stores through it. -/
def vsSlot (v : Expr (.int .b32 true)) : Instr := .vstore (.slot 0) v 4
def pa1 : Instr := .ptrAdd ⟨0⟩ (.slot 0) (Lower.constOf .b64 true ((4 : Nat) : Int)) 1 none
def vsTemp (v : Expr (.int .b32 true)) : Instr := .vstore (.temp ⟨0⟩) v 4

/-- C's initialiser of the `volatile int` at offset `off` of block 0 with
value `v`. -/
abbrev cInit (v : C.Val) (off : Nat) (k : C.Cont) (stk : List C.Frame) : C.State :=
  .expr (.val v []) (.init 0 off vintTy) k a stk (mem 8 zeros vI2)

theorem resolve0 : (mem 8 zeros vI2).Resolve (.blk 0 0 .whole) 4 4 0 0 :=
  .blk rfl rfl rfl (by simp [C.SemTestsVolatile.blk]) (aligned0 rfl rfl (by decide))

/-- **A step of a lowered initialising `vstore` of 7 is C's initialisation**,
with the same event and memory. -/
theorem cInit_of_vstore {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {pa : Expr .ptr} {off : Nat} {ev : Event} {m' : Mem}
    (hp : pa.eval G ρ = some (.ptr (.blk 0 off .whole)))
    (h : VolInstrStep G ρ (.vstore pa seven32 4) (mem 8 zeros vI2) ev ρ' m') :
    ρ' = ρ ∧ ∀ (E : C.EnvSpec) log k stk, C.Step L E log (cInit (.int 7) off k stk) (some ev)
      (.stmt .null k a (C.recordEv stk ev) m') := by
  obtain ⟨rfl, b, off', m₁, base, m₂, bits, hst, hr, rfl, habi, -⟩ :=
    Proof.Lower.vstore_half (T := L.target) (es := L.enums a.unit) (τ := vintTy.ty.nonAtomic) (fl := false)
      (kd := .plain) (.inl rfl) rfl rfl hp rfl h
  obtain ⟨rfl, rfl⟩ := Proof.Lower.store_blk hst
  exact ⟨rfl, fun _ _ _ _ => .initVol rfl rfl (Proof.Lower.store_initialise hst) hr (habi trivial)⟩

/-- **`a[0]`: the store is the event.** The lowered `vstore` into the slot
steps with the write of 7 at 16, and that step is C's initialisation of
`a[0]`. -/
theorem init_a0 : ∃ m', VolInstrStep Gs ρ₀ (vsSlot seven32) (mem 8 zeros vI2)
      (.vol true 16 (.mk 32 (BitVec.ofInt 32 7))) ρ₀ m' ∧
    ∀ (E : C.EnvSpec) log k stk, C.Step L E log (cInit (.int 7) 0 k stk)
      (some (.vol true 16 (.mk 32 (BitVec.ofInt 32 7)))) (.stmt .null k a (C.recordEv stk (.vol true 16 (.mk 32 (BitVec.ofInt 32 7)))) m') := by
  have h : VolInstrStep Gs ρ₀ (vsSlot seven32) (mem 8 zeros vI2) (.vol true 16 (.mk 32 (BitVec.ofInt 32 7))) ρ₀ _ :=
    .store (q := .blk 0 0 .whole) (v := .int 7) (b := 0) (off := 0) (base := 16) rfl rfl
      (.mk resolve0 rfl (by writable_bytes) rfl) (.known rfl rfl rfl) .int
  exact ⟨_, h, (cInit_of_vstore rfl h).2⟩

theorem init4 : (mem 8 zeros vI2).Initialise (.int 4 true) 4 (.blk 0 4 .whole) (.int 7) 0 4
    (((mem 8 zeros vI2).commit (.blk 0 4 .whole) true).update 0
      (Mem.setBytes (C.SemTestsVolatile.blk 8 zeros vI2) 4 (([7, 0, 0, 0] : List (BitVec 8)).map .int))) :=
  .mk (resolve4 (Nat.le_refl _)) rfl rfl

/-- **`a[1]`: the address step is silent.** The lowered `ptrAdd` has an
instruction step (no event), and every step of it sets `t0` to `&a[1]`
and keeps the memory. -/
theorem init_a1_addr : InstrStep Gs ρ₀ pa1 (mem 8 zeros vI2) ρ₁ (mem 8 zeros vI2) ∧
    ∀ ρ' m', InstrStep Gs ρ₀ pa1 (mem 8 zeros vI2) ρ' m' → ρ' = ρ₁ ∧ m' = mem 8 zeros vI2 := by
  have hpa : (mem 8 zeros vI2).PtrAdd ((mem 8 zeros vI2).norm (.blk 0 0 .whole)) ((4 : Nat) * (1 : Nat) : Int)
      (.blk 0 4 .whole) := by
    simpa [Mem.norm] using Proof.Lower.ptrAdd_of_initialise init4
  have hk : (Lower.constOf .b64 true (4 : Nat)).eval Gs ρ₀ = some (.int (4 : Nat)) :=
    Proof.Lower.eval_constOf_off (by decide)
  have hs : InstrStep Gs ρ₀ pa1 (mem 8 zeros vI2) ρ₁ ((mem 8 zeros vI2).commitAdd (.blk 0 0 .whole) ((4 : Nat) * (1 : Nat))) :=
    .ptrAdd rfl hk (fun _ h => by cases h) hpa
  rw [Proof.Lower.commitAdd_blk] at hs
  refine ⟨hs, fun ρ' m' h => ?_⟩
  cases h with
  | ptrAdd hs' hk' _ hpa' =>
    cases hs'
    rw [hk] at hk'; cases hk'
    cases Proof.Lower.ptrAdd_det hpa hpa'
    exact ⟨rfl, Proof.Lower.commitAdd_blk _ _ _ _⟩

/-- **`a[1]`: then the store is the event.** The lowered `vstore` through
`t0` steps with the write of 7 at 20, and that step is C's initialisation
of `a[1]`. -/
theorem init_a1 : ∃ m', VolInstrStep Gs ρ₁ (vsTemp seven32) (mem 8 zeros vI2)
      (.vol true 20 (.mk 32 (BitVec.ofInt 32 7))) ρ₁ m' ∧
    ∀ (E : C.EnvSpec) log k stk, C.Step L E log (cInit (.int 7) 4 k stk)
      (some (.vol true 20 (.mk 32 (BitVec.ofInt 32 7)))) (.stmt .null k a (C.recordEv stk (.vol true 20 (.mk 32 (BitVec.ofInt 32 7)))) m') := by
  have h : VolInstrStep Gs ρ₁ (vsTemp seven32) (mem 8 zeros vI2) (.vol true 20 (.mk 32 (BitVec.ofInt 32 7))) ρ₁ _ :=
    .store (q := .blk 0 4 .whole) (v := .int 7) (b := 0) (off := 4) (base := 16) rfl rfl
      (.mk (resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl) (.known rfl rfl rfl) .int
  exact ⟨_, h, (cInit_of_vstore rfl h).2⟩

/-- Mutant: **C's initialisation of `a[1]` records no write of 8.** -/
theorem c_init_not8 {E : C.EnvSpec} {log k stk} {s' : C.State} :
    ¬ C.Step L E log (cInit (.int 7) 4 k stk) (some (.vol true 20 (.mk 32 (BitVec.ofInt 32 8)))) s' := by
  intro h
  cases h with
  | initVol _ _ _ _ ha =>
    obtain ⟨hd, x, hx, hvv⟩ := Proof.Lower.volVal_of_volAbi (T := L.target) (fl := false) (t := .int .b32 true)
      (k := .plain) rfl rfl ha
    cases hvv with
    | int =>
      simp only [C.AbiVal.mk.injEq] at hx
      have h87 : BitVec.ofInt 32 8 = BitVec.ofInt 32 7 := eq_of_heq hx.2
      exact absurd h87 (by decide)
    | indet h => exact h hd
  | vol _ hp hv => cases hp <;> cases hv
  | atomicVol _ hp hv _ => cases hp <;> cases hv
  | call _ hc _ => cases hc <;> simp_all

/-- **Past the end of `a`, the store fails**: the lowered `vstore` has no
step, and C's initialisation is undefined by `initUB` (no `Initialise`). -/
theorem init_past_end :
    (¬ ∃ ev ρ' m', VolInstrStep Gs ρ₈ (vsTemp seven32) (mem 8 zeros vI2) ev ρ' m') ∧
      ∀ (E : C.EnvSpec) log k stk, C.Step L E log (cInit (.int 7) 8 k stk) none .wrong := by
  have hno : ¬ ∃ m₁, (mem 8 zeros vI2).Initialise (.int 4 true) 4 (.blk 0 8 .whole) (.int 7) 0 8 m₁ := by
    rintro ⟨_, h⟩
    cases h with
    | mk hr _ _ =>
      cases hr with
      | blk hb _ _ hs _ =>
        simp only [mem, ↓reduceIte, Option.some.injEq] at hb
        subst hb
        exact absurd hs (by decide)
  refine ⟨fun ⟨_, _, _, h⟩ => ?_, fun _ _ _ _ => .initUB rfl hno⟩
  obtain ⟨-, b, off, m₁, -, -, -, hst, -⟩ :=
    Proof.Lower.vstore_half (T := L.target) (es := L.enums a.unit) (τ := vintTy.ty) (fl := false)
      (kd := .plain) (q := .blk 0 8 .whole) (.inl rfl) rfl rfl rfl rfl h
  obtain ⟨rfl, rfl⟩ := Proof.Lower.store_blk hst
  exact hno ⟨_, Proof.Lower.store_initialise hst⟩

/-- **An indeterminate value**: the lowered `vstore` of `a[1]` stores it
with any bits, and C's initialisation, whose store succeeds, has no event
value for it: undefined by `initVolUB`, not `initUB`. -/
theorem init_indet (x : BitVec 32) :
    (∃ m', VolInstrStep Gs ρ₁ (vsTemp t3) (mem 8 zeros vI2) (.vol true 20 (.mk 32 x)) ρ₁ m') ∧
      (∃ m₁, (mem 8 zeros vI2).Initialise (.int 4 true) 4 (.blk 0 4 .whole) .undef 0 4 m₁) ∧
      ∀ (E : C.EnvSpec) log k stk, C.Step L E log (cInit .undef 4 k stk) none .wrong := by
  refine ⟨⟨_, .store (q := .blk 0 4 .whole) (v := .undef) (b := 0) (off := 4) (base := 16) rfl rfl
      (.mk (resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl) (.known rfl rfl rfl) (.indet id)⟩,
    ⟨_, .mk (resolve4 (Nat.le_refl _)) rfl rfl⟩, fun _ _ _ _ => .initVolUB rfl rfl id ?_⟩
  rintro ⟨_, _, _, _, _, _, _, ha⟩
  cases ha

/-- The non-atomic type equality for a `volatile int` initialiser, at
both flags. -/
theorem vint_nonAtomic : vintTy.ty.nonAtomic = vintTy.ty ∧ Lower.volOk (.int .b32 true) .plain = true :=
  Proof.Lower.initTy_vol (es := #[]) (fl := false) (by decide) rfl rfl

theorem vint_nonAtomic_fl : vintTy.ty.nonAtomic = vintTy.ty ∧ Lower.volOk (.int .b32 true) .plain = true :=
  Proof.Lower.initTy_vol (es := #[]) (fl := true) (by decide) rfl rfl

/-- `volatile double`, `volatile float` and `volatile _Atomic int`. -/
def vdblTy : Ast.QualType := .mk (.float .double) { volatile := true } none
def vfltTy : Ast.QualType := .mk (.float .float) { volatile := true } none
def vatomTy : Ast.QualType := .mk (.atomic (.int .int) 4 4) { volatile := true } none

/-- `initTy` refuses them at both flags, so no volatile initialiser the
simulation matches is floating or atomic. -/
example : Proof.Lower.initTy #[] false vdblTy = false ∧ Proof.Lower.initTy #[] true vdblTy = false := by decide
example : Proof.Lower.initTy #[] false vfltTy = false ∧ Proof.Lower.initTy #[] true vfltTy = false := by decide
example : Proof.Lower.initTy #[] false vatomTy = false ∧ Proof.Lower.initTy #[] true vatomTy = false := by decide

end E2EInit

end VerifiedCC.IR.Lc.LowerTestsVolatile
