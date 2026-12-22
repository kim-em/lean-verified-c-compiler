/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.LowerTests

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
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := vload i32 @t0 al4 char", "ret t1", "end"]
-- The same without `volatile`: a plain `load`.
#guard accBoth "int f(int *p) { return *p; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := load i32 @t0 al4 char", "ret t1", "end"]
-- Widths and kinds: a signed character read as a character, an unsigned
-- short, a long, a `_Bool` (a plain byte), an unsigned character.
#guard accBoth "int f(volatile signed char *a, volatile unsigned short *b, volatile long *c, volatile _Bool *d, volatile unsigned char *e) { return *a + *b + *c + *d + *e; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := vload i8 @t0 al1 char", "t2 := i32(t1)", "t3 := load ptr @&slot1 al8",
   "t4 := vload u16 @t3 al2 char", "t5 := i32(t4)", "t6 := (t2 + t5)", "t7 := i64(t6)", "t8 := load ptr @&slot2 al8",
   "t9 := vload i64 @t8 al8 char", "t10 := (t7 + t9)", "t11 := load ptr @&slot3 al8", "t12 := vload u8 @t11 al1",
   "t13 := i32(t12)", "t14 := i64(t13)", "t15 := (t10 + t14)", "t16 := load ptr @&slot4 al8",
   "t17 := vload u8 @t16 al1 char", "t18 := i32(t17)", "t19 := i64(t18)", "t20 := (t15 + t19)", "t21 := i32(t20)",
   "ret t21", "end"]
-- A volatile pointer object, read through; the object it points to is
-- not volatile, so the second read is plain.
#guard accBoth "int f(int * volatile *pp) { return **pp; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := vload ptr @t0 al8", "t2 := load i32 @t1 al4 char", "ret t2", "end"]
-- A volatile lvalue of a non-volatile object (C-defined): a volatile
-- access all the same.
#guard accBoth "int f(void) { int x = 1; return *(volatile int *)&x; }" =
  ["scope [0]", "init i32 @&slot0 1:i32 al4", "t0 := vload i32 @&slot0 al4 char", "ret t0", "end"]
-- A discarded read still reads (`v;`, `(void)v;`).
#guard accBoth "void f(volatile int *p) { *p; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := vload i32 @t0 al4 char", "end"]
#guard accBoth "void f(volatile int *p) { (void)*p; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := vload i32 @t0 al4 char", "end"]
-- Only where evaluated: under the branch of `&&` and of `?:` that
-- evaluates it, and not at all as the operand of `sizeof`.
#guard accBoth "int f(int c, volatile int *p) { return c && *p; }" =
  ["scope []", "t0 := load i32 @&slot0 al4 char", "if t0", "t2 := load ptr @&slot1 al8", "t3 := vload i32 @t2 al4 char",
   "t1 := (t3 != 0:i32)", "else", "t1 := 0:i32", "end", "ret t1", "end"]
#guard accBoth "int f(int c, volatile int *p, volatile int *q) { return c ? *p : *q; }" =
  ["scope []", "t0 := load i32 @&slot0 al4 char", "if t0", "t2 := load ptr @&slot1 al8", "t3 := vload i32 @t2 al4 char", "t1 := t3",
   "else", "t4 := load ptr @&slot2 al8", "t5 := vload i32 @t4 al4 char", "t1 := t5", "end", "ret t1", "end"]
#guard accBoth "int f(int c, volatile int *p) { return c || *p; }" =
  ["scope []", "t0 := load i32 @&slot0 al4 char", "if t0", "t1 := 1:i32", "else", "t2 := load ptr @&slot1 al8",
   "t3 := vload i32 @t2 al4 char", "t1 := (t3 != 0:i32)", "end", "ret t1", "end"]
#guard accBoth "unsigned long f(volatile int *p) { return sizeof *p; }" =
  ["scope []", "ret 4:u64", "end"]
-- Forming an address reads nothing.
#guard accBoth "volatile int *f(volatile int *p) { return &*p; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "ret t0", "end"]
-- A named volatile object, read in a discarded expression and as the
-- left operand of a comma.
#guard accBoth "int f(void) { volatile int v; v = 7; v; (void)v; return (v, 0); }" =
  ["scope [0]", "vstore i32 @&slot0 7:i32 al4", "t0 := vload i32 @&slot0 al4 char", "t1 := vload i32 @&slot0 al4 char",
   "t2 := vload i32 @&slot0 al4 char", "ret 0:i32", "end"]
-- The qualifier of each lvalue: a member inherits its structure's;
-- both reads of `**pp` are volatile; a cast-qualified lvalue of a
-- plain object is written and updated volatilely.
#guard accBoth "struct S { int x; int y; }; int f(volatile struct S *p) { return p->y; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := ptrAdd t0 4:i64 x1 whole (some 8)", "t2 := vload i32 @t1 al4 char",
   "ret t2", "end"]
#guard accBoth "int f(volatile int * volatile *pp) { return **pp; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := vload ptr @t0 al8", "t2 := vload i32 @t1 al4 char", "ret t2", "end"]
#guard accBoth "void f(int *p) { *(volatile int *)p = 5; *(volatile int *)p += 1; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "vstore i32 @t0 5:i32 al4", "t1 := load ptr @&slot0 al8",
   "t2 := vload i32 @t1 al4 char", "t3 := i32(t2)", "t4 := (t3 + 1:i32)", "t5 := i32(t4)", "vstore i32 @t1 t5 al4", "end"]

/-! ### Simple assignment: `vstore` of the converted value, which is the
expression's value (not read again) -/

#guard accBoth "void f(volatile short *p, short v) { *p = v; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := load i16 @&slot1 al2 char", "vstore i16 @t0 t1 al2", "end"]
#guard accBoth "int f(volatile int *p) { return *p = 3; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "vstore i32 @t0 3:i32 al4", "ret 3:i32", "end"]
-- To a `_Bool`: 256 converts to 1 (`cmp(256, 0)`); to a pointer: null.
#guard accBoth "int f(volatile _Bool *p) { return *p = 256; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := u8((256:i32 != 0:i32))", "vstore u8 @t0 t1 al1", "t2 := i32(t1)",
   "ret t2", "end"]
#guard accBoth "int *f(int * volatile *p) { return *p = 0; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "vstore ptr @t0 null al8", "ret null", "end"]
-- To a `_Bool` from a pointer (null is 0) and, with floats, from a
-- `double`.
#guard accBoth "int f(volatile _Bool *b, int *q) { return *b = q; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := load ptr @&slot1 al8", "t2 := truth t1", "t3 := u8((t2 != 0:i32))",
   "vstore u8 @t0 t3 al1", "t4 := i32(t3)", "ret t4", "end"]
#guard accOf "int f(volatile _Bool *b) { return *b = 0.5; }" true =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := u8((ftruth(f4602678819172646912) != 0:i32))", "vstore u8 @t0 t1 al1",
   "t2 := i32(t1)", "ret t2", "end"]

/-! ### Read-modify-write: decision 26's order

The designator first (`p`, once), the right operand (`*q`, read at `t2`;
a call at `t1`), then the read of the object, the computation, and the
write. The value of a compound assignment and of a prefix `++`/`--` is
the value stored; of a postfix one, the value read. -/

#guard accBoth "int f(volatile int *p, volatile int *q) { return *p += *q; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := load ptr @&slot1 al8", "t2 := vload i32 @t1 al4 char",
   "t3 := vload i32 @t0 al4 char", "t4 := i32(t3)", "t5 := (t4 + t2)", "t6 := i32(t5)", "vstore i32 @t0 t6 al4", "ret t6",
   "end"]
#guard accBoth "int g(void); int f(volatile int *p) { return *p += g(); }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := call g()", "t2 := vload i32 @t0 al4 char", "t3 := i32(t2)",
   "t4 := (t3 + t1)", "t5 := i32(t4)", "vstore i32 @t0 t5 al4", "ret t5", "end"]
#guard accBoth "int f(volatile int *p) { return *p -= 5; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := vload i32 @t0 al4 char", "t2 := i32(t1)", "t3 := (t2 - 5:i32)",
   "t4 := i32(t3)", "vstore i32 @t0 t4 al4", "ret t4", "end"]
-- Narrowing to the object's width: a character read, the promoted
-- addition, a byte store, whose value is the expression's.
#guard accBoth "int f(volatile unsigned char *p) { return *p += 200; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := vload u8 @t0 al1 char", "t2 := i32(t1)", "t3 := (t2 + 200:i32)",
   "t4 := u8(t3)", "vstore u8 @t0 t4 al1", "t5 := i32(t4)", "ret t5", "end"]
-- Shifts, both ways, by a count of another type.
#guard accBoth "int f(volatile int *p, long n) { return *p <<= n; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := load i64 @&slot1 al8 char", "t2 := vload i32 @t0 al4 char", "t3 := i32(t2)",
   "t4 := (t3 << t1)", "t5 := i32(t4)", "vstore i32 @t0 t5 al4", "ret t5", "end"]
#guard accBoth "int f(volatile int *p, long n) { return *p >>= n; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := load i64 @&slot1 al8 char", "t2 := vload i32 @t0 al4 char", "t3 := i32(t2)",
   "t4 := (t3 >> t1)", "t5 := i32(t4)", "vstore i32 @t0 t5 al4", "ret t5", "end"]
-- The right operand's call, with its argument, before the read.
#guard accBoth "int g(volatile int *); int f(volatile int *p) { return *p += g(p); }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := load ptr @&slot0 al8", "t2 := call g(t1)", "t3 := vload i32 @t0 al4 char",
   "t4 := i32(t3)", "t5 := (t4 + t2)", "t6 := i32(t5)", "vstore i32 @t0 t6 al4", "ret t6", "end"]
-- A designator with a side effect is evaluated once: `(*pp)++` updates
-- `*pp` before the read, and the read and the write use its old value.
#guard accBoth "void f(volatile int **pp) { *(*pp)++ += 1; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := load ptr @t0 al8", "t2 := ptrAdd t1 1:i64 x4 whole none",
   "store ptr @t0 t2 al8", "t3 := vload i32 @t1 al4 char", "t4 := i32(t3)", "t5 := (t4 + 1:i32)", "t6 := i32(t5)",
   "vstore i32 @t1 t6 al4", "end"]
#guard accBoth "int f(volatile int *p) { return (*p)++; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := vload i32 @t0 al4 char", "t2 := i32(t1)", "t3 := (t2 + 1:i32)",
   "t4 := i32(t3)", "vstore i32 @t0 t4 al4", "ret t1", "end"]
#guard accBoth "int f(volatile int *p) { return ++*p; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := vload i32 @t0 al4 char", "t2 := i32(t1)", "t3 := (t2 + 1:i32)",
   "t4 := i32(t3)", "vstore i32 @t0 t4 al4", "ret t4", "end"]
#guard accBoth "int f(volatile int *p) { return (*p)--; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := vload i32 @t0 al4 char", "t2 := i32(t1)", "t3 := (t2 - 1:i32)",
   "t4 := i32(t3)", "vstore i32 @t0 t4 al4", "ret t1", "end"]
#guard accBoth "int f(volatile unsigned char *p) { return --*p; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := vload u8 @t0 al1 char", "t2 := i32(t1)", "t3 := (t2 - 1:i32)",
   "t4 := u8(t3)", "vstore u8 @t0 t4 al1", "t5 := i32(t4)", "ret t5", "end"]
-- On a volatile pointer object: the index is read before the object.
#guard accBoth "int *f(int * volatile *pp) { return *pp += 2; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := vload ptr @t0 al8", "t2 := i64(2:i32)",
   "t3 := ptrAdd t1 t2 x4 whole none", "vstore ptr @t0 t3 al8", "ret t3", "end"]
#guard accBoth "int *f(int * volatile *pp, volatile int *i) { return *pp -= *i; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := load ptr @&slot1 al8", "t2 := vload i32 @t1 al4 char",
   "t3 := vload ptr @t0 al8", "t4 := i64(t2)", "t5 := -t4", "t6 := ptrAdd t3 t5 x4 whole none", "vstore ptr @t0 t6 al8",
   "ret t6", "end"]
#guard accBoth "int *f(int * volatile *pp) { return (*pp)++; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := vload ptr @t0 al8", "t2 := ptrAdd t1 1:i64 x4 whole none",
   "vstore ptr @t0 t2 al8", "ret t1", "end"]
#guard accBoth "int *f(int * volatile *pp) { return --*pp; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := vload ptr @t0 al8", "t2 := ptrAdd t1 -1:i64 x4 whole none",
   "vstore ptr @t0 t2 al8", "ret t2", "end"]
#guard accBoth "int *f(int * volatile *pp) { return ++*pp; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := vload ptr @t0 al8", "t2 := ptrAdd t1 1:i64 x4 whole none",
   "vstore ptr @t0 t2 al8", "ret t2", "end"]
#guard accBoth "int *f(int * volatile *pp) { return (*pp)--; }" =
  ["scope []", "t0 := load ptr @&slot0 al8", "t1 := vload ptr @t0 al8", "t2 := ptrAdd t1 -1:i64 x4 whole none",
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
-- Bit-fields are outside the lowering, volatile or not.
#guard accBoth "struct b { volatile unsigned x : 3; }; int f(struct b *p) { return p->x; }" =
  ["internal: an lvalue outside the lowering's scope"]

/-! ### Through the source predicates (`lower`): a volatile read is
rejected, its plain twin lowers -/

#guard rejections "int f(volatile int *p) { return *p; }" =
  ["slice.type", "slice.type", "slice.type", "slice.type"]
#guard (lowerSrc "int f(volatile int *p) { return *p; }").isOk = false
#guard (lowerSrc "int f(int *p) { return *p; }").isOk = true

end VerifiedCC.IR.Lc.LowerTestsVolatile
