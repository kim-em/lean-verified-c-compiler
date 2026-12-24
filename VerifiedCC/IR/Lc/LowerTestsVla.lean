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
open VerifiedCC.IR.Lc.LowerTestsVolatile (acc eF)

/-- `acc` with the dynamic pointer instructions: `ptrAddDyn` with its
index, direction and stride, `ptrDiffDyn` with its stride. -/
def accV : Lc.Stmt → List String
  | .instr (.ptrAddDyn x p k sub st) => [s!"t{x.idx} := ptrAddDyn {eF p} {eF k} sub {sub} stride {eF st}"]
  | .instr (.ptrDiffDyn x p q st) => [s!"t{x.idx} := ptrDiffDyn {eF p} {eF q} stride {eF st}"]
  | .seq a b => accV a ++ accV b
  | .ite c a b => [s!"if {eF c}"] ++ accV a ++ ["else"] ++ accV b ++ ["end"]
  | .block b => ["block"] ++ accV b ++ ["end"]
  | .loop b => ["loop"] ++ accV b ++ ["end"]
  | .scope sl b => [s!"scope {sl}"] ++ accV b ++ ["end"]
  | .label l b => [s!"label {l}"] ++ accV b ++ ["end"]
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
  ["scope [1]", "t0 := load i32 @&slot0 al4 char", "init u64 @&slot1 u64(t0) al8", "t1 := load u64 @&slot1 al8 char",
   "t2 := (t1 * 4:u64)", "ret t2", "end"]
-- A type name's bound (`vlaBoundExpr`): the `init`, then the expression
-- that uses the type, after the operand to its left.
#guard accVBoth "unsigned long f(int n) { return 1 + sizeof(int[n]); }" =
  ["scope [1]", "t0 := u64(1:i32)", "t1 := load i32 @&slot0 al4 char", "init u64 @&slot1 u64(t1) al8",
   "t2 := load u64 @&slot1 al8 char", "t3 := (t2 * 4:u64)", "t4 := (t0 + t3)", "ret t4", "end"]
-- A type name's bound in a cast: the `init`, then the cast's operand.
#guard accVBoth "int f(int n) { return (int (*)[n])0 == 0; }" =
  ["scope [1]", "t0 := load i32 @&slot0 al4 char", "init u64 @&slot1 u64(t0) al8", "instr", "ret t1", "end"]
-- Two bounds, each its own hidden object, in the order of the type names.
#guard accVBoth "int f(int n, int m) { typedef int M[n][m]; return sizeof(M) == sizeof(int[m][n]); }" =
  ["scope [2, 3, 4, 5]", "t0 := load i32 @&slot1 al4 char", "init u64 @&slot2 u64(t0) al8",
   "t1 := load i32 @&slot0 al4 char", "init u64 @&slot3 u64(t1) al8", "t2 := load u64 @&slot3 al8 char",
   "t3 := load u64 @&slot2 al8 char", "t4 := (t3 * 4:u64)", "t5 := (t2 * t4)", "t6 := load i32 @&slot0 al4 char",
   "init u64 @&slot4 u64(t6) al8", "t7 := load i32 @&slot1 al4 char", "init u64 @&slot5 u64(t7) al8",
   "t8 := load u64 @&slot5 al8 char", "t9 := load u64 @&slot4 al8 char", "t10 := (t9 * 4:u64)", "t11 := (t8 * t10)",
   "t12 := (t5 == t11)", "ret t12", "end"]

/-! ### Pointer arithmetic on a pointer to a variable length array

The operands, then the element size (`Red.vmStride`,
`Red.vmCompoundStride`, `Red.vmIncDecStride`), whose reads of the saved
bounds come after them; the index at its own type and signedness
(`Red.vmPtrAdd`: not converted to `ptrdiff_t`). -/

-- `p[i]`: `ptrAddDyn` by the `int` index, then the fixed inner `ptrAdd`.
#guard accVBoth "int f(int n, int (*p)[n], int i) { return p[i][0]; }" =
  ["scope [3]", "t0 := load i32 @&slot0 al4 char", "init u64 @&slot3 u64(t0) al8", "t1 := load ptr @&slot1 al8 char",
   "t2 := load i32 @&slot2 al4 char", "t3 := load u64 @&slot3 al8 char", "t4 := (t3 * 4:u64)",
   "t5 := ptrAddDyn t1 t2 sub false stride t4", "t6 := i64(0:i32)", "t7 := ptrAdd t5 t6 x4 whole none",
   "t8 := load i32 @t7 al4 char", "ret t8", "end"]
-- A negative `int` index, and `p - i` with an `unsigned long` index: the
-- subtraction is `sub`, the index unconverted (C17 6.5.6p8).
#guard accVBoth "int f(int n, int (*p)[n], unsigned long i) { return p[-1][0] + (p - i)[0][0]; }" =
  ["scope [3]", "t0 := load i32 @&slot0 al4 char", "init u64 @&slot3 u64(t0) al8", "t1 := load ptr @&slot1 al8 char",
   "t2 := -1:i32", "t3 := load u64 @&slot3 al8 char", "t4 := (t3 * 4:u64)", "t5 := ptrAddDyn t1 t2 sub false stride t4",
   "t6 := i64(0:i32)", "t7 := ptrAdd t5 t6 x4 whole none", "t8 := load i32 @t7 al4 char",
   "t9 := load ptr @&slot1 al8 char", "t10 := load u64 @&slot2 al8 char", "t11 := load u64 @&slot3 al8 char",
   "t12 := (t11 * 4:u64)", "t13 := ptrAddDyn t9 t10 sub true stride t12", "t14 := load u64 @&slot3 al8 char",
   "t15 := (t14 * 4:u64)", "t16 := ptrAddDyn t13 0:i32 sub false stride t15", "t17 := i64(0:i32)",
   "t18 := ptrAdd t16 t17 x4 whole none", "t19 := load i32 @t18 al4 char", "t20 := (t8 + t19)", "ret t20", "end"]
-- With `floats`, a `double` element: a stride of 8 bytes a column.
#guard accVOf "double f(int n, double (*p)[n], int i) { return p[i][0]; }" true =
  ["scope [3]", "t0 := load i32 @&slot0 al4 char", "init u64 @&slot3 u64(t0) al8", "t1 := load ptr @&slot1 al8 char",
   "t2 := load i32 @&slot2 al4 char", "t3 := load u64 @&slot3 al8 char", "t4 := (t3 * 8:u64)",
   "t5 := ptrAddDyn t1 t2 sub false stride t4", "t6 := i64(0:i32)", "t7 := ptrAdd t5 t6 x8 whole none",
   "t8 := load flt @t7 al8 char", "ret t8", "end"]
-- A difference (`vmPtrDiff`): both operands, the stride, then `ptrDiffDyn`.
#guard accVBoth "long f(int n, int (*p)[n], int (*q)[n]) { return p - q; }" =
  ["scope [3, 4]", "t0 := load i32 @&slot0 al4 char", "init u64 @&slot3 u64(t0) al8", "t1 := load i32 @&slot0 al4 char",
   "init u64 @&slot4 u64(t1) al8", "t2 := load ptr @&slot1 al8 char", "t3 := load ptr @&slot2 al8 char",
   "t4 := load u64 @&slot3 al8 char", "t5 := (t4 * 4:u64)", "t6 := ptrDiffDyn t2 t3 stride t5", "ret t6", "end"]
-- `+=` and `-=` (`vmPtrCompound`): the designator and the index, the
-- stride, then the read, `ptrAddDyn` and the write.
#guard accVBoth "void f(int n, int (*p)[n], unsigned long i) { p += i; p -= 1; }" =
  ["scope [3]", "t0 := load i32 @&slot0 al4 char", "init u64 @&slot3 u64(t0) al8", "t1 := load u64 @&slot2 al8 char",
   "t2 := load u64 @&slot3 al8 char", "t3 := (t2 * 4:u64)", "t4 := load ptr @&slot1 al8 char",
   "t5 := ptrAddDyn t4 t1 sub false stride t3", "store ptr @&slot1 t5 al8", "t6 := load u64 @&slot3 al8 char",
   "t7 := (t6 * 4:u64)", "t8 := load ptr @&slot1 al8 char", "t9 := ptrAddDyn t8 1:i32 sub true stride t7",
   "store ptr @&slot1 t9 al8", "end"]
-- `++` and `--` (`vmPtrIncDec`), each direction, prefix and postfix: the
-- used results are pinned, `*o = p++` stores the old pointer (`t6`) and
-- `*w = ++p` the new one (`t12`), C17 6.5.2.4p2, 6.5.3.1p2.
#guard accVBoth "void f(int n, int (*p)[n], int (**o)[n], int (**w)[n]) { *o = p++; *w = ++p; p--; --p; }" =
  ["scope [4, 5, 6]", "t0 := load i32 @&slot0 al4 char", "init u64 @&slot4 u64(t0) al8",
   "t1 := load i32 @&slot0 al4 char", "init u64 @&slot5 u64(t1) al8", "t2 := load i32 @&slot0 al4 char",
   "init u64 @&slot6 u64(t2) al8", "t3 := load ptr @&slot2 al8 char", "t4 := load u64 @&slot4 al8 char",
   "t5 := (t4 * 4:u64)", "t6 := load ptr @&slot1 al8 char", "t7 := ptrAddDyn t6 1:i32 sub false stride t5",
   "store ptr @&slot1 t7 al8", "store ptr @t3 t6 al8", "t8 := load ptr @&slot3 al8 char",
   "t9 := load u64 @&slot4 al8 char", "t10 := (t9 * 4:u64)", "t11 := load ptr @&slot1 al8 char",
   "t12 := ptrAddDyn t11 1:i32 sub false stride t10", "store ptr @&slot1 t12 al8", "store ptr @t8 t12 al8",
   "t13 := load u64 @&slot4 al8 char", "t14 := (t13 * 4:u64)", "t15 := load ptr @&slot1 al8 char",
   "t16 := ptrAddDyn t15 1:i32 sub true stride t14", "store ptr @&slot1 t16 al8", "t17 := load u64 @&slot4 al8 char",
   "t18 := (t17 * 4:u64)", "t19 := load ptr @&slot1 al8 char", "t20 := ptrAddDyn t19 1:i32 sub true stride t18",
   "store ptr @&slot1 t20 al8", "end"]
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
  ["scope [1, 2]", "t0 := load i32 @&slot0 al4 char", "init u64 @&slot1 u64(t0) al8", "init ptr @&slot2 null al8",
   "t1 := load ptr @&slot2 al8 char", "instr", "ret t2", "end"]
#guard accVBoth "int f(int n) { static int (*p)[n]; return p == 0; }" =
  ["scope [1]", "t0 := load i32 @&slot0 al4 char", "init u64 @&slot1 u64(t0) al8", "t1 := load ptr @&p.f.0 al8 char",
   "instr", "ret t2", "end"]

/-! ### What is not lowered yet, and the intake -/

-- A VLA object is PR 3's: its slot has no static size.
#guard accVBoth "int f(int n) { int a[n]; return 0; }" = ["internal: the object 'a' has a type of no size"]
-- The intake refuses every VLA node (`slice.vla`) before the lowering.
#guard (match lowerSrc "unsigned long f(int n) { typedef int Row[n]; return sizeof(Row); }" with
  | .ok _ => "ok" | .error e => e) = "rejected [slice.vla, slice.vla]"

end VerifiedCC.IR.Lc.LowerTestsVla
