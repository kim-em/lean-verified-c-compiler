/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsR1

/-!
# Regression tests of the C semantics: the overflow-checking builtins

Definitions-only tests, like the earlier `SemTests*.lean` (whose fixtures
they reuse), of `__builtin_add_overflow`, `__builtin_sub_overflow` and
`__builtin_mul_overflow` (`Red.overflow`; GCC's manual, *Integer Overflow
Builtins*); `scripts/mutation_check.py` checks that they reject their
mutations:

* the values: `ovf_values` (the infinitely precise result, wrapped into
  the type of `*p`, and whether it fit), at the 32- and 64-bit edges, with
  operands of mixed signs and a narrow target;
* the step: `ovf_add_step` (the flag, the stored value, the operands'
  accesses settled), `ovf_unsigned_step`;
* undefined stores: `ovf_null_ub` (a null pointer), `ovf_readonly_ub`;
* the slice: `ovf_inSlice`, `ovf_unfolds`, `ovf_volatile_stuck`;
* the operands are unsequenced with each other: `ovf_operands_conflict_ub`,
  and with the destination, `ovf_dest_conflict_ub`;
* the store is a callee's access, indeterminately sequenced:
  `ovf_assign_same_ok` (`x = __builtin_add_overflow(1, 2, &x)` is
  defined), `ovf_both_orders` (in `x + __builtin_add_overflow(1, 2, &x)`,
  the read of `x` may come before or after the store).
-/

namespace VerifiedCC.C.SemTestsOverflow

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1

def boolTy : QualType := .mk (.int .bool) {} none
def uintTy : QualType := .mk (.int .uint) {} none
def uptrTy : QualType := .mk (.pointer uintTy) {} none
def vintTy : QualType := .mk (.int .int) { volatile := true } none
def vptrTy : QualType := .mk (.pointer vintTy) {} none
def cintTy : QualType := .mk (.int .int) { const := true } none

/-- The third operand, a pointer of type `pt` (only its type matters to
`ovfTarget`). -/
def pArg (pt : QualType) : Ast.Expr := .mk (.var (.local "p")) pt .rvalue default

/-- `__builtin_<o>_overflow(_, _, p)` with `p` of type `pt`. -/
def ovfN (o : OverflowOp) (pt : QualType := ptrTy) : ExprNode :=
  .builtin (.overflow o) ⟨[ex (.intConst 0), ex (.intConst 0), pArg pt]⟩ "" false

/-- The redex with evaluated operands `x`, `y` and `p`. -/
def ovfR (o : OverflowOp) (x y : Int) (p : Ptr) (fp : Footprint := []) (pt : QualType := ptrTy) : RExpr :=
  .op (ovfN o pt) boolTy [.val (.int x) fp, .val (.int y) [], .val (.ptr p) []]

theorem exposeInts (m : Mem) : ∀ l : List (BitVec 8), Mem.ExposeFrags m (l.map .int) m
  | [] => .nil
  | _ :: l => .other (fun _ _ h => by cases h) (exposeInts m l)

/-- Operands of which at most the first accesses memory do not conflict. -/
theorem noConflict_first (f : Footprint) : NoConflict [f, [], []] := by
  rintro (_ | _ | _ | i) (_ | _ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all

theorem noConflict_nil_right (f : Footprint) : NoConflict [f, []] := by
  rintro (_ | _ | i) (_ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all

/-! ### Values -/

/-- The infinitely precise result (`ovfOp`) wrapped into the type of `*p`
(`convInt`), and whether it fit (`InRange`). -/
theorem ovf_values :
    -- `int`: `INT_MAX + 1` wraps to `INT_MIN`, and does not fit.
    (¬ InRange T .int (ovfOp .add 2147483647 1) ∧ convInt T .int (ovfOp .add 2147483647 1) = -2147483648 ∧
      InRange T .int (ovfOp .add 2147483646 1)) ∧
    -- `unsigned`: `0 - 1` wraps.
    (¬ InRange T .uint (ovfOp .sub 0 1) ∧ convInt T .uint (ovfOp .sub 0 1) = 4294967295) ∧
    -- Mixed signs: `-1 + 1` fits an `unsigned`, `-5 + 3` does not; an
    -- unsigned operand above `INT_MAX` minus one fits an `int`.
    (InRange T .uint (ovfOp .add (-1) 1) ∧ ¬ InRange T .uint (ovfOp .add (-5) 3) ∧
      convInt T .uint (ovfOp .add (-5) 3) = 4294967294 ∧ InRange T .int (ovfOp .sub 4294967295 4294967295) ∧
      ¬ InRange T .int (ovfOp .sub 2147483648 0)) ∧
    -- Products: `-1 * INT_MIN` does not fit an `int`, fits a `long`.
    (¬ InRange T .int (ovfOp .mul (-1) (-2147483648)) ∧ InRange T .long (ovfOp .mul (-1) (-2147483648)) ∧
      convInt T .int (ovfOp .mul 65536 65537) = 65536) ∧
    -- 64 bits.
    (¬ InRange T .ulong (ovfOp .add 18446744073709551615 1) ∧ convInt T .ulong (ovfOp .add 18446744073709551615 1) = 0 ∧
      ¬ InRange T .long (ovfOp .sub (-9223372036854775808) 1) ∧
      convInt T .long (ovfOp .sub (-9223372036854775808) 1) = 9223372036854775807 ∧
      ¬ InRange T .ulong (ovfOp .mul 4294967296 4294967296) ∧ convInt T .ulong (ovfOp .mul 4294967296 4294967296) = 0 ∧
      InRange T .ulong (ovfOp .mul 4294967295 4294967297) ∧
      ¬ InRange T .long (ovfOp .mul (-9223372036854775808) (-1)) ∧
      InRange T .long (ovfOp .mul (-9223372036854775808) 1) ∧
      ¬ InRange T .ulong (ovfOp .mul (-1) 1) ∧ convInt T .ulong (ovfOp .mul (-1) 1) = 18446744073709551615 ∧
      ¬ InRange T .ullong (ovfOp .mul 18446744073709551615 18446744073709551615) ∧
      convInt T .ullong (ovfOp .mul 18446744073709551615 18446744073709551615) = 1) ∧
    -- A narrow target.
    (¬ InRange T .schar (ovfOp .add 100 28) ∧ convInt T .schar (ovfOp .add 100 28) = -128 ∧
      InRange T .ushort (ovfOp .mul 255 257)) := by
  decide

/-! ### Steps -/

/-- `__builtin_add_overflow(INT_MAX, 1, &i)` with `i` an `int` at block 0:
the value is 1 (it did not fit), the store makes `i` `INT_MIN`, and the
operands' accesses are settled when the builtin returns. -/
theorem ovf_add_step :
    ∃ m', Red ctxA (ovfR .add 2147483647 1 (.blk 0 0 .whole) [⟨false, 0, 4, 4, false, false, false, .plain⟩]) intObj
        (.val (.int 1) [⟨false, 0, 4, 4, true, true, false, .plain⟩]) m' ∧
      ∃ m'', m'.Load (.int 4 true) 4 (.blk 0 0 .whole) 0 0 m'' (.int (-2147483648)) := by
  unfold ovfR
  refine ⟨_, .overflow (k := .int) (pq := intTy) (c := .int 4 true) (al := 4) (b := 0) (off := 0) rfl rfl rfl
    (noConflict_first _)
    (.mk (.blk rfl rfl .whole rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl (by writable_bytes) rfl), ?_⟩
  exact ⟨_, .mk (.blk rfl rfl .whole rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl
    (.int (ints := [0, 0, 0, 128]) (exposeInts _ [0, 0, 0, 128]) rfl)⟩

/-- `__builtin_sub_overflow(0, 1, &u)` with `u` an `unsigned int`: it
wraps to `UINT_MAX`, so the value is 1. -/
theorem ovf_unsigned_step :
    ∃ m', Red ctxA (ovfR .sub 0 1 (.blk 0 0 .whole) [] uptrTy) intObj (.val (.int 1) []) m' ∧
      ∃ m'', m'.Load (.int 4 false) 4 (.blk 0 0 .whole) 0 0 m'' (.int 4294967295) := by
  unfold ovfR
  refine ⟨_, .overflow (k := .uint) (pq := uintTy) (c := .int 4 false) (al := 4) (b := 0) (off := 0) rfl rfl rfl
    (noConflict_first _)
    (.mk (.blk rfl rfl .whole rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl (by writable_bytes) rfl), ?_⟩
  exact ⟨_, .mk (.blk rfl rfl .whole rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl
    (.int (ints := [255, 255, 255, 255]) (exposeInts _ [255, 255, 255, 255]) rfl)⟩

/-! ### Undefined stores -/

/-- The builtin is in the slice when `*p` is a non-volatile integer
object (`NodeInSlice`). -/
theorem ovf_inSlice (o : OverflowOp) : NodeInSlice T (ovfN o) boolTy ∧ NodeInSlice T (ovfN o uptrTy) boolTy :=
  ⟨⟨.int, intTy, rfl, rfl, rfl⟩, ⟨.uint, uintTy, rfl, rfl, rfl⟩⟩

/-- The builtin unfolds to its three operands (`builtinKids`). -/
theorem ovf_unfolds (o : OverflowOp) :
    kidsOf (ovfN o) = some [ex (.intConst 0), ex (.intConst 0), pArg ptrTy] := rfl

/-- `__builtin_add_overflow(i++, i, p)` is undefined (C17 6.5p2): the
operands are unsequenced with each other, as a call's arguments are. -/
theorem ovf_operands_conflict_ub (m m' : Mem) (r : RExpr) :
    ¬ Red ctxA (.op (ovfN .add) boolTy [.val (.int 0) [⟨true, 0, 0, 4, false, false, false, .plain⟩], .val (.int 1) [⟨false, 0, 0, 4, false, false, false, .plain⟩],
      .val (.ptr (.blk 0 4 .whole)) []]) m r m' := by
  intro h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | overflow _ _ _ hnc _ =>
    exact hnc 0 1 _ _ (by decide) rfl rfl (by unfold Conflict Touch.Same; decide)

/-- `__builtin_add_overflow(i++, 1, &out[i])` is undefined (C17 6.5p2):
evaluating the destination reads `i`, unsequenced with the increment's
write of it. -/
theorem ovf_dest_conflict_ub (m m' : Mem) (r : RExpr) :
    ¬ Red ctxA (.op (ovfN .add) boolTy [.val (.int 0) [⟨true, 0, 0, 4, false, false, false, .plain⟩], .val (.int 1) [],
      .val (.ptr (.blk 1 0 .whole)) [⟨false, 0, 0, 4, false, false, false, .plain⟩]]) m r m' := by
  intro h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | overflow _ _ _ hnc _ =>
    exact hnc 0 2 _ _ (by decide) rfl rfl (by unfold Conflict Touch.Same; decide)

/-- `__builtin_add_overflow(1, 2, (int *)0)` is undefined: the store has
no object (`Mem.Store`), and the redex is in the slice. -/
theorem ovf_null_ub (m : Mem) :
    RedInSlice T (ovfR .add 1 2 (.addr 0)) ∧ ¬ ∃ r m', Red ctxA (ovfR .add 1 2 (.addr 0)) m r m' := by
  refine ⟨⟨by simp [RExpr.done], (ovf_inSlice .add).1⟩, ?_⟩
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | overflow _ _ _ _ hs =>
    cases hs with
    | mk hr _ _ _ => cases hr

/-- A read-only object (here an unrevealed `int` defined `const`, written
through a pointer converted from `const int *`). -/
def roObj : Mem := mem1 (blk0 (fixTy (fxArr (fxQ .int { const := true }) 2)) 8 4 (.object false) .unit none false)

/-- Storing the result into a read-only object is undefined (C11 6.7.3p6). -/
theorem ovf_readonly_ub : ¬ ∃ r m', Red ctxA (ovfR .add 1 2 (.blk 0 0 .whole)) roObj r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | overflow _ _ _ _ hs =>
    cases hs with
    | mk hr hb hw _ =>
      cases hr
      simp only [roObj, mem1, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      exact absurd hw.1 (by decide)

/-- A pointer to a volatile object is outside the slice: the store would
be a volatile access, which this slice does not give its event. With the
operands evaluated, the redex is stuck (`RedInSlice` fails), not
undefined. -/
theorem ovf_volatile_stuck : ¬ RedInSlice T (ovfR .add 1 2 (.blk 0 0 .whole) [] vptrTy) := by
  rintro ⟨-, k, pq, h, hv, -⟩
  simp only [ovfTarget, pArg, vptrTy, vintTy] at h
  cases h
  cases hv

/-! ### The store is a callee's access -/

/-- `i = __builtin_add_overflow(1, 2, &i)` is defined: the builtin's
value has the operands' (settled) accesses only, not its store, so the
assignment's store does not clash with it (`WriteClash`). -/
theorem ovf_assign_same_ok :
    ∃ m₁, Red ctxA (ovfR .add 1 2 (.blk 0 0 .whole)) intObj (.val (.int 0) []) m₁ ∧
      ∃ r m₂, Red ctxA (.op assignNode intTy [.loc (.blk 0 0 .whole) [], .val (.int 0) []]) m₁ r m₂ := by
  unfold ovfR
  refine ⟨_, .overflow (k := .int) (pq := intTy) (c := .int 4 true) (al := 4) (b := 0) (off := 0) rfl rfl rfl
    (noConflict_first _)
    (.mk (.blk rfl rfl .whole rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl (by writable_bytes) rfl), ?_⟩
  refine ⟨_, _, .assign rfl rfl (noConflict_nil_left _) (.mk (.blk rfl rfl .whole rfl (by decide)
    (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl (by writable_bytes) rfl) ?_⟩
  unfold WriteClash Touch.Same
  decide

/-- The lvalue `i`, an `int` at block 0. -/
def iL : Ast.Expr := .mk (.var (.local "i")) intTy .lvalue default

/-- The read of `i`. -/
def ldR : RExpr := .op (.conv .lvalue iL false false []) intTy [.loc (.blk 0 0 .whole) []]

def rdI : Footprint := [⟨false, 0, 0, 4, false, false, false, .plain⟩]

/-- `i + __builtin_add_overflow(1, 2, &i)`, with `&i` evaluated. -/
def bothE : RExpr := .op plusNode intTy [ldR, ovfR .add 1 2 (.blk 0 0 .whole)]

/-- The memory after `__builtin_add_overflow(1, 2, &i)` stores 3 into `i`. -/
def mI3 : Mem :=
  (intObj.commit (.blk 0 0 .whole) true).update 0
    (Mem.setBytes (blk0 (fxInts 2) 8 4 (.object true) .unit none false) 0 ((bytesOfInt 4 3).map .int))

/-- **Both orders**: in `i + __builtin_add_overflow(1, 2, &i)` (with `i`
at 0), the read of `i` may come before the builtin's store, giving 0, or
after it, giving 3 (C17 6.5.2.2p10: the call is indeterminately
sequenced with the read, not unsequenced, so neither is undefined). -/
theorem ovf_both_orders :
      -- The read first.
      (Plug bothE ldR (.val (.int 0) rdI) (.op plusNode intTy [.val (.int 0) rdI, ovfR .add 1 2 (.blk 0 0 .whole)]) ∧
        (∃ m, Red ctxA ldR intObj (.val (.int 0) rdI) m ∧ m = intObj) ∧
        Plug (.op plusNode intTy [.val (.int 0) rdI, ovfR .add 1 2 (.blk 0 0 .whole)]) (ovfR .add 1 2 (.blk 0 0 .whole))
          (.val (.int 0) []) (.op plusNode intTy [.val (.int 0) rdI, .val (.int 0) []]) ∧
        Red ctxA (ovfR .add 1 2 (.blk 0 0 .whole)) intObj (.val (.int 0) []) mI3 ∧
        Red ctxA (.op plusNode intTy [.val (.int 0) rdI, .val (.int 0) []]) mI3 (.val (.int 0) (rdI ++ [])) mI3) ∧
      -- The store first.
      (Plug bothE (ovfR .add 1 2 (.blk 0 0 .whole)) (.val (.int 0) []) (.op plusNode intTy [ldR, .val (.int 0) []]) ∧
        Plug (.op plusNode intTy [ldR, .val (.int 0) []]) ldR (.val (.int 3) rdI)
          (.op plusNode intTy [.val (.int 3) rdI, .val (.int 0) []]) ∧
        ∃ m₂, Red ctxA ldR mI3 (.val (.int 3) rdI) m₂ ∧
          Red ctxA (.op plusNode intTy [.val (.int 3) rdI, .val (.int 0) []]) m₂ (.val (.int 3) (rdI ++ [])) m₂) := by
  have hov : Red ctxA (ovfR .add 1 2 (.blk 0 0 .whole)) intObj (.val (.int 0) []) mI3 := by
    unfold ovfR
    exact .overflow (k := .int) (pq := intTy) (c := .int 4 true) (al := 4) (b := 0) (off := 0) rfl rfl rfl
      (noConflict_first _)
      (.mk (.blk rfl rfl .whole rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl (by writable_bytes) rfl)
  refine ⟨⟨.kid (i := 0) rfl .here, ⟨_, .load (c := .int 4 true) (al := 4) rfl rfl
      (.ofLoad (.mk (.blk rfl rfl .whole rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl
        (.int (ints := [0, 0, 0, 0]) (exposeInts _ [0, 0, 0, 0]) rfl)) (by simp)) (by simp [WriteClash]), rfl⟩,
    .kid (i := 1) rfl .here, hov, .arith rfl (noConflict_nil_right _) rfl⟩,
    .kid (i := 1) rfl .here, .kid (i := 0) rfl .here, _, .load (c := .int 4 true) (al := 4) rfl rfl
      (.ofLoad (.mk (.blk rfl rfl .whole rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl
        (.int (ints := [3, 0, 0, 0]) (exposeInts _ [3, 0, 0, 0]) rfl)) (by simp)) (by simp [WriteClash]), .arith rfl (noConflict_nil_right _) rfl⟩

end VerifiedCC.C.SemTestsOverflow
