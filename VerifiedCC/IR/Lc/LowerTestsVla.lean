/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.LowerTestsVolatile

/-!
# Tests of the lowering of the storage-free variably modified forms

Milestone 9, PR 2a (docs/design/VLA.md section 10): the lowering of
`vlaBound`, `vlaBoundExpr`, `vlaSizeof`, `vmDecl`, `vmStatic` and the
`vmPtr*` nodes, on frontend-produced ASTs (the frontend's default
options: the driver's `profile.vla` is not involved), lowered without
the source predicates (`Lower.unit`). Each lowered body passes the Lc
checks (`Lc.Unit.check`). The intake still refuses all of them
(`slice.vla`, the last section), so no accepted unit's lowering changes.
The VLA objects (`vlaAlloc`, `vlaFree`, `vlaExit`) are PR 3's.
-/

namespace VerifiedCC.IR.Lc.LowerTestsVla

open LeanCFrontend VerifiedCC.IR VerifiedCC.Compile VerifiedCC.IR.Lc.LowerTests
open VerifiedCC.IR.Lc.LowerTestsVolatile (acc styS kindS cmpS binS)

/-- An IR type, with a floating type's format (`styS` prints both as
`flt`). -/
def styT : Sty → String
  | .flt .f32 => "f32"
  | .flt .f64 => "f64"
  | t => styS t

/-- `eF` with every temporary's type (`t3:u64`): Lc keys a temporary by
its type and number, so a use at another type than its definition's
reads another temporary. -/
def eT {t : Sty} : Expr t → String
  | .temp (t := t) x => s!"t{x.idx}:{styT t}"
  | @Expr.const w s v => s!"{if s then toString v.toInt else toString v.toNat}:{styS (.int w s)}"
  | .bin op a b => s!"({eT a} {binS op} {eT b})"
  | @Expr.conv _ w' _ s' a => s!"{styS (.int w' s')}({eT a})"
  | .cmp op a b => s!"({eT a} {cmpS op} {eT b})"
  | .shift op a n => s!"({eT a} {match op with | .shl => "<<" | .shr => ">>"} {eT n})"
  | .lnot a => s!"!{eT a}"
  | .un .neg a => s!"-{eT a}"
  | .un .not a => s!"~{eT a}"
  | .sym g => s!"&{g.name}"
  | .slot s => s!"&slot{s}"
  | .null => "null"
  | .fconst b => s!"f{b.toNat}"
  | .ftruth a => s!"ftruth({eT a})"
  | _ => "?"

/-- `acc` with typed temporaries (`eT`), floating formats (`styT`) and
the dynamic pointer instructions: `ptrAddDyn` with its index, direction
and stride, `ptrDiffDyn` with its stride. A defined temporary is printed
with its type too. -/
def accV : Lc.Stmt → List String
  | .instr (.load (t := t) x p al k) => [s!"t{x.idx}:{styT t} := load @{eT p} al{al}{kindS k}"]
  | .instr (.vload (t := t) x p al k) => [s!"t{x.idx}:{styT t} := vload @{eT p} al{al}{kindS k}"]
  | .instr (.store (t := t) p v al) => [s!"store {styT t} @{eT p} {eT v} al{al}"]
  | .instr (.vstore (t := t) p v al) => [s!"vstore {styT t} @{eT p} {eT v} al{al}"]
  | .instr (.init (t := t) p v al) => [s!"init {styT t} @{eT p} {eT v} al{al}"]
  | .instr (.set (t := t) x e) => [s!"t{x.idx}:{styT t} := {eT e}"]
  | .instr (.ptrAdd x p k sc wh) => [s!"t{x.idx}:ptr := ptrAdd {eT p} {eT k} x{sc} whole {wh}"]
  | .instr (.ptrAddDyn x p k sub st) => [s!"t{x.idx}:ptr := ptrAddDyn {eT p} {eT k} sub {sub} stride {eT st}"]
  | .instr (.ptrDiffDyn x p q st) => [s!"t{x.idx}:i64 := ptrDiffDyn {eT p} {eT q} stride {eT st}"]
  | .instr (.ptrCmp x op p q) => [s!"t{x.idx}:i32 := ptrCmp ({eT p} {cmpS op} {eT q})"]
  | .instr (.ptrTruth x p) => [s!"t{x.idx}:i32 := truth {eT p}"]
  | .instr _ => ["instr"]
  | .ret (some ⟨_, e⟩) => [s!"ret {eT e}"]
  | .ret none => ["ret"]
  | .seq a b => accV a ++ accV b
  | .ite c a b => [s!"if {eT c}"] ++ accV a ++ ["else"] ++ accV b ++ ["end"]
  | .block b => ["block"] ++ accV b ++ ["end"]
  | .loop b => ["loop"] ++ accV b ++ ["end"]
  | .scope sl b => [s!"scope {sl}"] ++ accV b ++ ["end"]
  | .label l b => [s!"label {l}"] ++ accV b ++ ["end"]
  | .switch e b => [s!"switch {eT e}"] ++ accV b ++ ["end"]
  | .case l lo hi b => [s!"case {l} {lo}..{hi}"] ++ accV b ++ ["end"]
  | .dflt l b => [s!"default {l}"] ++ accV b ++ ["end"]
  | s => acc s

/-- `accV` of function `f`, lowered at the flag `fl` without the source
predicates, if the unit passes the Lc checks; an error's message
otherwise. -/
def accVOf (src : String) (fl : Bool := false) (f : String := "f") : List String :=
  match parse src with
  | .error e => [e]
  | .ok p => match Lower.unit Target.x86_64_linux p fl with
    | .ok u => if !u.check then ["Lc check failed"] else
      match u.funcs.find? (·.name.name == f) with
      | some fn => accV fn.body
      | none => ["no function"]
    | .error (.internal _ m) => [s!"internal: {m}"]
    | .error e => [reprStr e]

/-- `accVOf` at both flags, if they agree; both otherwise. -/
def accVBoth (src : String) : List String :=
  let a := accVOf src false
  let b := accVOf src true
  if a == b then a else a ++ ["--- floats"] ++ b

/-! ### Bounds and `sizeof`

A bound's value, converted to `size_t`, initialises its hidden bound
object (`init`, not `store`: `Step.vlaBoundV`, `Red.vlaBoundL`). -/

-- A declarator's bound (`vlaBound`, here a typedef's), then `sizeof` of
-- the type (`vlaSizeof`): the canonical size, which reads the bound.
#guard accVBoth "unsigned long f(int n) { typedef int Row[n]; return sizeof(Row); }" =
  ["scope [1]", "t0:i32 := load @&slot0 al4 char", "init u64 @&slot1 u64(t0:i32) al8", "t1:u64 := load @&slot1 al8 char",
  "t2:u64 := (t1:u64 * 4:u64)", "ret t2:u64", "end"]
-- A type name's bound (`vlaBoundExpr`): the `init`, then the expression
-- that uses the type, after the operand to its left.
#guard accVBoth "unsigned long f(int n) { return 1 + sizeof(int[n]); }" =
  ["scope [1]", "t0:u64 := u64(1:i32)", "t1:i32 := load @&slot0 al4 char", "init u64 @&slot1 u64(t1:i32) al8",
  "t2:u64 := load @&slot1 al8 char", "t3:u64 := (t2:u64 * 4:u64)", "t4:u64 := (t0:u64 + t3:u64)", "ret t4:u64", "end"]
-- A type name's bound in a cast: the `init`, then the cast's operand
-- (the load of `q`), whose value the comparison consumes.
#guard accVBoth "int f(int n, void *q) { return (int (*)[n])q == 0; }" =
  ["scope [2]", "t0:i32 := load @&slot0 al4 char", "init u64 @&slot2 u64(t0:i32) al8", "t1:ptr := load @&slot1 al8 char",
  "t2:i32 := ptrCmp (t1:ptr == null)", "ret t2:i32", "end"]
-- Two bounds in each type, each its own hidden object: four `init`s,
-- the typedef's two, then the type name's two, each pair with its inner
-- dimension's bound first (the pinned frontend's order).
#guard accVBoth "int f(int n, int m) { typedef int M[n][m]; return sizeof(M) == sizeof(int[m][n]); }" =
  ["scope [2, 3, 4, 5]", "t0:i32 := load @&slot1 al4 char", "init u64 @&slot2 u64(t0:i32) al8",
  "t1:i32 := load @&slot0 al4 char", "init u64 @&slot3 u64(t1:i32) al8", "t2:u64 := load @&slot3 al8 char",
  "t3:u64 := load @&slot2 al8 char", "t4:u64 := (t3:u64 * 4:u64)", "t5:u64 := (t2:u64 * t4:u64)",
  "t6:i32 := load @&slot0 al4 char", "init u64 @&slot4 u64(t6:i32) al8", "t7:i32 := load @&slot1 al4 char",
  "init u64 @&slot5 u64(t7:i32) al8", "t8:u64 := load @&slot5 al8 char", "t9:u64 := load @&slot4 al8 char",
  "t10:u64 := (t9:u64 * 4:u64)", "t11:u64 := (t8:u64 * t10:u64)", "t12:i32 := (t5:u64 == t11:u64)", "ret t12:i32",
  "end"]

/-! ### Pointer arithmetic on a pointer to a variable length array

The operands, then the element size (`Red.vmStride`,
`Red.vmCompoundStride`, `Red.vmIncDecStride`), whose reads of the saved
bounds come after them; the index at its own type and signedness
(`Red.vmPtrAdd`: not converted to `ptrdiff_t`). -/

-- `p[i]`: `ptrAddDyn` by the `int` index, then the fixed inner `ptrAdd`.
#guard accVBoth "int f(int n, int (*p)[n], int i) { return p[i][0]; }" =
  ["scope [3]", "t0:i32 := load @&slot0 al4 char", "init u64 @&slot3 u64(t0:i32) al8", "t1:ptr := load @&slot1 al8 char",
  "t2:i32 := load @&slot2 al4 char", "t3:u64 := load @&slot3 al8 char", "t4:u64 := (t3:u64 * 4:u64)",
  "t5:ptr := ptrAddDyn t1:ptr t2:i32 sub false stride t4:u64", "t6:i64 := i64(0:i32)",
  "t7:ptr := ptrAdd t5:ptr t6:i64 x4 whole none", "t8:i32 := load @t7:ptr al4 char", "ret t8:i32", "end"]
-- A negative `int` index, and `p - i` with an `unsigned long` index: the
-- subtraction is `sub`, the index unconverted (C17 6.5.6p8).
#guard accVBoth "int f(int n, int (*p)[n], unsigned long i) { return p[-1][0] + (p - i)[0][0]; }" =
  ["scope [3]", "t0:i32 := load @&slot0 al4 char", "init u64 @&slot3 u64(t0:i32) al8", "t1:ptr := load @&slot1 al8 char",
  "t2:i32 := -1:i32", "t3:u64 := load @&slot3 al8 char", "t4:u64 := (t3:u64 * 4:u64)",
  "t5:ptr := ptrAddDyn t1:ptr t2:i32 sub false stride t4:u64", "t6:i64 := i64(0:i32)",
  "t7:ptr := ptrAdd t5:ptr t6:i64 x4 whole none", "t8:i32 := load @t7:ptr al4 char", "t9:ptr := load @&slot1 al8 char",
  "t10:u64 := load @&slot2 al8 char", "t11:u64 := load @&slot3 al8 char", "t12:u64 := (t11:u64 * 4:u64)",
  "t13:ptr := ptrAddDyn t9:ptr t10:u64 sub true stride t12:u64", "t14:u64 := load @&slot3 al8 char",
  "t15:u64 := (t14:u64 * 4:u64)", "t16:ptr := ptrAddDyn t13:ptr 0:i32 sub false stride t15:u64",
  "t17:i64 := i64(0:i32)", "t18:ptr := ptrAdd t16:ptr t17:i64 x4 whole none", "t19:i32 := load @t18:ptr al4 char",
  "t20:i32 := (t8:i32 + t19:i32)", "ret t20:i32", "end"]
-- With `floats`, a `double` element: 8 bytes, so a row stride of `8 * n`.
#guard accVOf "double f(int n, double (*p)[n], int i) { return p[i][0]; }" true =
  ["scope [3]", "t0:i32 := load @&slot0 al4 char", "init u64 @&slot3 u64(t0:i32) al8", "t1:ptr := load @&slot1 al8 char",
  "t2:i32 := load @&slot2 al4 char", "t3:u64 := load @&slot3 al8 char", "t4:u64 := (t3:u64 * 8:u64)",
  "t5:ptr := ptrAddDyn t1:ptr t2:i32 sub false stride t4:u64", "t6:i64 := i64(0:i32)",
  "t7:ptr := ptrAdd t5:ptr t6:i64 x8 whole none", "t8:f64 := load @t7:ptr al8 char", "ret t8:f64", "end"]
-- A difference (`vmPtrDiff`): both operands, the stride, then `ptrDiffDyn`.
#guard accVBoth "long f(int n, int (*p)[n], int (*q)[n]) { return p - q; }" =
  ["scope [3, 4]", "t0:i32 := load @&slot0 al4 char", "init u64 @&slot3 u64(t0:i32) al8",
  "t1:i32 := load @&slot0 al4 char", "init u64 @&slot4 u64(t1:i32) al8", "t2:ptr := load @&slot1 al8 char",
  "t3:ptr := load @&slot2 al8 char", "t4:u64 := load @&slot3 al8 char", "t5:u64 := (t4:u64 * 4:u64)",
  "t6:i64 := ptrDiffDyn t2:ptr t3:ptr stride t5:u64", "ret t6:i64", "end"]
-- `+=` and `-=` (`vmPtrCompound`): the designator and the index, the
-- stride, then the read, `ptrAddDyn` and the write.
#guard accVBoth "void f(int n, int (*p)[n], unsigned long i) { p += i; p -= 1; }" =
  ["scope [3]", "t0:i32 := load @&slot0 al4 char", "init u64 @&slot3 u64(t0:i32) al8", "t1:u64 := load @&slot2 al8 char",
  "t2:u64 := load @&slot3 al8 char", "t3:u64 := (t2:u64 * 4:u64)", "t4:ptr := load @&slot1 al8 char",
  "t5:ptr := ptrAddDyn t4:ptr t1:u64 sub false stride t3:u64", "store ptr @&slot1 t5:ptr al8",
  "t6:u64 := load @&slot3 al8 char", "t7:u64 := (t6:u64 * 4:u64)", "t8:ptr := load @&slot1 al8 char",
  "t9:ptr := ptrAddDyn t8:ptr 1:i32 sub true stride t7:u64", "store ptr @&slot1 t9:ptr al8", "end"]
-- The used results of `+=` and `-=`: the new pointer, the `ptrAddDyn`
-- destination, is both stored back and written through `o` and `w`
-- (C17 6.5.16p3, 6.5.16.2p3).
#guard accVBoth "void f(int n, int (*p)[n], int i, int (**o)[n], int (**w)[n]) { *o = (p += i); *w = (p -= i); }" =
  ["scope [5, 6, 7]", "t0:i32 := load @&slot0 al4 char", "init u64 @&slot5 u64(t0:i32) al8",
  "t1:i32 := load @&slot0 al4 char", "init u64 @&slot6 u64(t1:i32) al8", "t2:i32 := load @&slot0 al4 char",
  "init u64 @&slot7 u64(t2:i32) al8", "t3:ptr := load @&slot3 al8 char", "t4:i32 := load @&slot2 al4 char",
  "t5:u64 := load @&slot5 al8 char", "t6:u64 := (t5:u64 * 4:u64)", "t7:ptr := load @&slot1 al8 char",
  "t8:ptr := ptrAddDyn t7:ptr t4:i32 sub false stride t6:u64", "store ptr @&slot1 t8:ptr al8",
  "store ptr @t3:ptr t8:ptr al8", "t9:ptr := load @&slot4 al8 char", "t10:i32 := load @&slot2 al4 char",
  "t11:u64 := load @&slot5 al8 char", "t12:u64 := (t11:u64 * 4:u64)", "t13:ptr := load @&slot1 al8 char",
  "t14:ptr := ptrAddDyn t13:ptr t10:i32 sub true stride t12:u64", "store ptr @&slot1 t14:ptr al8",
  "store ptr @t9:ptr t14:ptr al8", "end"]
-- `++` and `--` (`vmPtrIncDec`), each direction, prefix and postfix: the
-- used results are pinned, `*o = p++` stores the old pointer (`t6`) and
-- `*w = ++p` the new one (`t12`), C17 6.5.2.4p2, 6.5.3.1p2.
#guard accVBoth "void f(int n, int (*p)[n], int (**o)[n], int (**w)[n]) { *o = p++; *w = ++p; p--; --p; }" =
  ["scope [4, 5, 6]", "t0:i32 := load @&slot0 al4 char", "init u64 @&slot4 u64(t0:i32) al8",
  "t1:i32 := load @&slot0 al4 char", "init u64 @&slot5 u64(t1:i32) al8", "t2:i32 := load @&slot0 al4 char",
  "init u64 @&slot6 u64(t2:i32) al8", "t3:ptr := load @&slot2 al8 char", "t4:u64 := load @&slot4 al8 char",
  "t5:u64 := (t4:u64 * 4:u64)", "t6:ptr := load @&slot1 al8 char",
  "t7:ptr := ptrAddDyn t6:ptr 1:i32 sub false stride t5:u64", "store ptr @&slot1 t7:ptr al8",
  "store ptr @t3:ptr t6:ptr al8", "t8:ptr := load @&slot3 al8 char", "t9:u64 := load @&slot4 al8 char",
  "t10:u64 := (t9:u64 * 4:u64)", "t11:ptr := load @&slot1 al8 char",
  "t12:ptr := ptrAddDyn t11:ptr 1:i32 sub false stride t10:u64", "store ptr @&slot1 t12:ptr al8",
  "store ptr @t8:ptr t12:ptr al8", "t13:u64 := load @&slot4 al8 char", "t14:u64 := (t13:u64 * 4:u64)",
  "t15:ptr := load @&slot1 al8 char", "t16:ptr := ptrAddDyn t15:ptr 1:i32 sub true stride t14:u64",
  "store ptr @&slot1 t16:ptr al8", "t17:u64 := load @&slot4 al8 char", "t18:u64 := (t17:u64 * 4:u64)",
  "t19:ptr := load @&slot1 al8 char", "t20:ptr := ptrAddDyn t19:ptr 1:i32 sub true stride t18:u64",
  "store ptr @&slot1 t20:ptr al8", "end"]
-- The used results of `--`: `*o = p--` writes the old pointer, `*w = --p`
-- the new one.
#guard accVBoth "void f(int n, int (*p)[n], int (**o)[n], int (**w)[n]) { *o = p--; *w = --p; }" =
  ["scope [4, 5, 6]", "t0:i32 := load @&slot0 al4 char", "init u64 @&slot4 u64(t0:i32) al8",
  "t1:i32 := load @&slot0 al4 char", "init u64 @&slot5 u64(t1:i32) al8", "t2:i32 := load @&slot0 al4 char",
  "init u64 @&slot6 u64(t2:i32) al8", "t3:ptr := load @&slot2 al8 char", "t4:u64 := load @&slot4 al8 char",
  "t5:u64 := (t4:u64 * 4:u64)", "t6:ptr := load @&slot1 al8 char",
  "t7:ptr := ptrAddDyn t6:ptr 1:i32 sub true stride t5:u64", "store ptr @&slot1 t7:ptr al8",
  "store ptr @t3:ptr t6:ptr al8", "t8:ptr := load @&slot3 al8 char", "t9:u64 := load @&slot4 al8 char",
  "t10:u64 := (t9:u64 * 4:u64)", "t11:ptr := load @&slot1 al8 char",
  "t12:ptr := ptrAddDyn t11:ptr 1:i32 sub true stride t10:u64", "store ptr @&slot1 t12:ptr al8",
  "store ptr @t8:ptr t12:ptr al8", "end"]
-- An operand whose own type name sets the bound its stride reads: the
-- cast's `init`, then the stride's load of that slot (`Red.vlaBoundL`
-- before `Red.vmStride`).
#guard accVBoth "int f(int n, void *q, int i) { return ((int (*)[n])q)[i][0]; }" =
  ["scope [3]", "t0:i32 := load @&slot0 al4 char", "init u64 @&slot3 u64(t0:i32) al8", "t1:ptr := load @&slot1 al8 char",
  "t2:i32 := load @&slot2 al4 char", "t3:u64 := load @&slot3 al8 char", "t4:u64 := (t3:u64 * 4:u64)",
  "t5:ptr := ptrAddDyn t1:ptr t2:i32 sub false stride t4:u64", "t6:i64 := i64(0:i32)",
  "t7:ptr := ptrAdd t5:ptr t6:i64 x4 whole none", "t8:i32 := load @t7:ptr al4 char", "ret t8:i32", "end"]
#guard accVBoth "long f(int n, void *q, void *r) { return (int (*)[n])q - (int (*)[n])r; }" =
  ["scope [3, 4]", "t0:i32 := load @&slot0 al4 char", "init u64 @&slot3 u64(t0:i32) al8",
  "t1:ptr := load @&slot1 al8 char", "t2:i32 := load @&slot0 al4 char", "init u64 @&slot4 u64(t2:i32) al8",
  "t3:ptr := load @&slot2 al8 char", "t4:u64 := load @&slot3 al8 char", "t5:u64 := (t4:u64 * 4:u64)",
  "t6:i64 := ptrDiffDyn t1:ptr t3:ptr stride t5:u64", "ret t6:i64", "end"]
-- An update whose designator sets the bound: one evaluation of the
-- designator, its `init`, then the stride reading that slot.
#guard accVBoth "void f(int n, void *q, int i) { *(int (**)[n])q += i; }" =
  ["scope [3]", "t0:i32 := load @&slot0 al4 char", "init u64 @&slot3 u64(t0:i32) al8", "t1:ptr := load @&slot1 al8 char",
  "t2:i32 := load @&slot2 al4 char", "t3:u64 := load @&slot3 al8 char", "t4:u64 := (t3:u64 * 4:u64)",
  "t5:ptr := load @t1:ptr al8 char", "t6:ptr := ptrAddDyn t5:ptr t2:i32 sub false stride t4:u64",
  "store ptr @t1:ptr t6:ptr al8", "end"]
#guard accVBoth "void f(int n, void *q) { (*(int (**)[n])q)++; }" =
  ["scope [2]", "t0:i32 := load @&slot0 al4 char", "init u64 @&slot2 u64(t0:i32) al8", "t1:ptr := load @&slot1 al8 char",
  "t2:u64 := load @&slot2 al8 char", "t3:u64 := (t2:u64 * 4:u64)", "t4:ptr := load @t1:ptr al8 char",
  "t5:ptr := ptrAddDyn t4:ptr 1:i32 sub false stride t3:u64", "store ptr @t1:ptr t5:ptr al8", "end"]
-- An update of a volatile pointer object is refused (the C rules,
-- `Red.vmPtrCompound` and `Red.vmPtrIncDec`, ask a non-volatile one).
#guard accVBoth "void f(int n, int (* volatile *pp)[n]) { (*pp)++; }" =
  ["internal: a variably modified pointer update of a volatile object"]
#guard accVBoth "void f(int n, int (* volatile *pp)[n]) { *pp += 1; }" =
  ["internal: a variably modified pointer update of a volatile object"]

/-! ### Declarations that allocate nothing

`vmDecl` and `vmStatic` lower to no code (`Step.vmDeclS`,
`Step.vmStaticS`). -/

#guard accVBoth "int f(int n) { int (*p)[n] = 0; return p == 0; }" =
  ["scope [1, 2]", "t0:i32 := load @&slot0 al4 char", "init u64 @&slot1 u64(t0:i32) al8", "init ptr @&slot2 null al8",
  "t1:ptr := load @&slot2 al8 char", "t2:i32 := ptrCmp (t1:ptr == null)", "ret t2:i32", "end"]
#guard accVBoth "int f(int n) { static int (*p)[n]; return p == 0; }" =
  ["scope [1]", "t0:i32 := load @&slot0 al4 char", "init u64 @&slot1 u64(t0:i32) al8", "t1:ptr := load @&p.f.0 al8 char",
  "t2:i32 := ptrCmp (t1:ptr == null)", "ret t2:i32", "end"]

/-! ### What is not lowered yet, and the intake -/

-- A VLA object is PR 3's: its slot has no static size.
#guard accVBoth "int f(int n) { int a[n]; return 0; }" = ["internal: the object 'a' has a type of no size"]
-- The intake refuses every VLA node (`slice.vla`) before the lowering.
#guard (match lowerSrc "unsigned long f(int n) { typedef int Row[n]; return sizeof(Row); }" with
  | .ok _ => "ok" | .error e => e) = "rejected [slice.vla, slice.vla]"

end VerifiedCC.IR.Lc.LowerTestsVla
