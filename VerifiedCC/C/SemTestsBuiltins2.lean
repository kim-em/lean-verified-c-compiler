/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsOverflow
import VerifiedCC.C.SemTestsVolatileFrontend

/-!
# Regression tests of the C semantics: the remaining builtins

Tests of `__builtin_object_size` and `__builtin_dynamic_object_size`
(`Red.objectSize`, `objSizeUnknown`), of the overflow predicates
`__builtin_add_overflow_p` and the others (`Red.overflowP`, `FitsBits`),
of the contract shape of the checking functions `__memcpy_chk` and the
others (`Contract.chk`), and of what the pinned frontend does with the
builtins it resolves itself (`__builtin_expect`, `__builtin_constant_p`)
or refuses (`__builtin_assume_aligned`, `__builtin_prefetch`), and of
`__builtin_fabs` and `__builtin_sqrt` (`Red.fltBuiltin`).
`scripts/mutation_check.py` checks that they reject their mutations:

* object sizes: `objsize_values`, `objsize_step` (the unknown answer, the
  operand not evaluated, no access), `objsize_only_step` (no other
  step, and no unfolding), `objsize_dynamic`;
* overflow predicates: `ovfp_values` (the ranges at their edges, and a
  3-bit bit-field's), `ovfp_step`, `ovfp_unsigned_step`, `ovfp_no_store`,
  `ovfp_conflict_ub`, `ovfp_kids` (`c` is not evaluated; one with a side
  effect is stuck), `ovfp_kids_order`;
* the checking functions: `chk_table`, `chk_baseArgs`,
  `chk_unknown_never_fires` (with `(size_t)-1` the contract is the
  unchecked function's), `chk_proj`, `chk_fires_aborts`, `chk_call_aborts`
  (through `Step`), `chk_fits_no_abort`,
  `chk_content_known`, `chk_content_zero`, `chk_strcat_zero`, `chk_snprintf_flag`, `chk_flag`;
* `__builtin_fabs` and `__builtin_sqrt`: `fabs_values` (exact, sign
  bit only), `sqrt_values` (rounding, signed zero, infinity, NaNs),
  `fabs_step`, `sqrt_domain`, `sqrt_step` (a domain error is stuck),
  `sqrt_indet_ub` (an indeterminate operand is undefined),
  `fltb_indet_ub`, `fltb_kids`;
* at the frontend boundary (checked when the file is elaborated):
  `frontend_object_size`, `frontend_overflow_p`, `frontend_chk_call`,
  `frontend_expect_constant_p`, `frontend_refused`,
  `frontend_float_builtins`, `frontend_unevaluated_refs` (`nodeRefs`; refused),
  `frontend_chk_va_list`, `chk_home`, `frontend_overflow_p_witness`.
-/

namespace VerifiedCC.C.SemTestsBuiltins2

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsOverflow

def sizeTy : QualType := .mk (.int .ulong) {} none
def cvpTy : QualType := .mk (.pointer (.mk .void { const := true } none)) {} none

/-- `p++`, of type `const void *` after its conversion: an operand with a
side effect, whose evaluation would write `p`. -/
def pInc : Ast.Expr :=
  .mk (.incDec false true (.mk (.var (.local "p")) ptrTy .lvalue default) (.signed 32) intTy false) cvpTy .rvalue default

/-- `__builtin_object_size(p++, t)`, or the dynamic form. -/
def osE (t : Nat) (dyn : Bool := false) : Ast.Expr :=
  .mk (.builtin (.objectSize t dyn) ⟨[pInc]⟩ "" false) sizeTy .rvalue default

/-! ### Object sizes -/

/-- The unknown answer: `(size_t)-1` for types 0 and 1, 0 for 2 and 3;
the frontend gives no other type. -/
theorem objsize_values :
    objSizeUnknown T .ulong 0 = some 18446744073709551615 ∧ objSizeUnknown T .ulong 1 = some 18446744073709551615 ∧
      objSizeUnknown T .ulong 2 = some 0 ∧ objSizeUnknown T .ulong 3 = some 0 ∧
      objSizeUnknown T .ulong 4 = none := by
  decide

/-- `__builtin_object_size(p++, 0)` is `(size_t)-1`, and `(p++, 2)` is 0,
in one step that evaluates nothing: the value has no access and the
memory is unchanged (GCC evaluates no side effect of the operand). -/
theorem objsize_step (m : Mem) :
    Red ctxA (.src (osE 0)) m (.val (.int 18446744073709551615) []) m ∧
      Red ctxA (.src (osE 2)) m (.val (.int 0) []) m :=
  ⟨.objectSize (k := .ulong) rfl (by decide), .objectSize (k := .ulong) rfl (by decide)⟩

/-- It is the only step: the operand is not unfolded (`kidsOf` gives
none), so its increment never happens, and the answer is always the
unknown one. -/
theorem objsize_only_step (m m' : Mem) (r : RExpr) :
    kidsOf (osE 1).node = none ∧
      (Red ctxA (.src (osE 1)) m r m' → r = .val (.int 18446744073709551615) [] ∧ m' = m) := by
  refine ⟨rfl, fun h => ?_⟩
  cases h with
  | objectSize hk hv =>
    cases hk
    rw [show objSizeUnknown ctxA.L.target .ulong 1 = some 18446744073709551615 by decide] at hv
    cases hv; exact ⟨rfl, rfl⟩
  | unfold hk => cases hk
  | vmUnfold hk => cases hk
  | allocaUnfold hb => cases hb

/-- `__builtin_dynamic_object_size` gives the same answers, and does not
evaluate its operand either: it is its only step. -/
theorem objsize_dynamic (m m' : Mem) (r : RExpr) :
    Red ctxA (.src (osE 1 true)) m (.val (.int 18446744073709551615) []) m ∧
      Red ctxA (.src (osE 3 true)) m (.val (.int 0) []) m ∧ kidsOf (osE 0 true).node = none ∧
      (Red ctxA (.src (osE 3 true)) m r m' → r = .val (.int 0) [] ∧ m' = m) := by
  refine ⟨.objectSize (k := .ulong) rfl (by decide), .objectSize (k := .ulong) rfl (by decide), rfl, fun h => ?_⟩
  cases h with
  | objectSize hk hv =>
    cases hk
    rw [show objSizeUnknown ctxA.L.target .ulong 3 = some 0 by decide] at hv
    cases hv; exact ⟨rfl, rfl⟩
  | unfold hk => cases hk
  | vmUnfold hk => cases hk
  | allocaUnfold hb => cases hb

/-! ### Overflow predicates -/

/-- The ranges, at their edges: 32-bit signed and unsigned, and the
3-bit signed range of an `int x : 3` bit-field. -/
theorem ovfp_values :
    (FitsBits true 32 (ovfOp .add 2147483646 1) ∧ ¬ FitsBits true 32 (ovfOp .add 2147483647 1) ∧
      FitsBits true 32 (ovfOp .sub (-2147483647) 1) ∧ ¬ FitsBits true 32 (ovfOp .sub (-2147483648) 1)) ∧
    (FitsBits false 32 (ovfOp .add 4294967294 1) ∧ ¬ FitsBits false 32 (ovfOp .add 4294967295 1) ∧
      FitsBits false 32 (ovfOp .sub 1 1) ∧ ¬ FitsBits false 32 (ovfOp .sub 0 1)) ∧
    (FitsBits true 3 (ovfOp .add 2 1) ∧ ¬ FitsBits true 3 (ovfOp .add 3 1) ∧
      FitsBits true 3 (ovfOp .mul (-2) 2) ∧ ¬ FitsBits true 3 (ovfOp .mul (-5) 1)) ∧
    (FitsBits false 64 (ovfOp .mul 4294967295 4294967297) ∧ ¬ FitsBits false 64 (ovfOp .mul 4294967296 4294967296)) := by
  decide

/-- `__builtin_<o>_overflow_p(0, 0, c)` for a `signed` `w`-bit `c`, with
an effect-free `c`. -/
def ovfpN (o : OverflowOp) (sg : Bool) (w : Nat) (c : Ast.Expr := ex (.intConst 0)) : ExprNode :=
  .builtin (.overflowP o sg w) ⟨[ex (.intConst 0), ex (.intConst 0), c]⟩ "" false

/-- `__builtin_add_overflow_p(INT_MAX, 1, (int)0)`: 1, it does not fit;
the operands' accesses are settled when the builtin returns. -/
theorem ovfp_step (m : Mem) :
    Red ctxA (.op (ovfpN .add true 32) boolTy [.val (.int 2147483647) [⟨false, 0, 0, 4, false, false, false, .plain⟩], .val (.int 1) []]) m
      (.val (.int 1) [⟨false, 0, 0, 4, true, true, false, .plain⟩]) m :=
  .overflowP (noConflict_nil_right _)

/-- `__builtin_mul_overflow_p(65535, 65537, (unsigned)0)`: 0, it fits. -/
theorem ovfp_unsigned_step (m : Mem) :
    Red ctxA (.op (ovfpN .mul false 32) boolTy [.val (.int 65535) [], .val (.int 65537) []]) m (.val (.int 0) []) m :=
  .overflowP (noConflict_nil_right _)

/-- Nothing is stored: every step leaves the memory as it was, and the
value is whether the result did not fit. -/
theorem ovfp_no_store (m m' : Mem) (r : RExpr) :
    Red ctxA (.op (ovfpN .sub false 32) boolTy [.val (.int 0) [], .val (.int 1) []]) m r m' →
      r = .val (.int 1) [] ∧ m' = m := by
  intro h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | overflowP _ => exact ⟨rfl, rfl⟩
  | vmStride hk => simp [vmStride, ovfpN] at hk

/-- `__builtin_add_overflow_p(i++, i, 0)` is undefined (C17 6.5p2): the
operands are unsequenced, and the redex is in the slice. -/
theorem ovfp_conflict_ub (m : Mem) :
    let r : RExpr := .op (ovfpN .add true 32) boolTy [.val (.int 0) [⟨true, 0, 0, 4, false, false, false, .plain⟩], .val (.int 1) [⟨false, 0, 0, 4, false, false, false, .plain⟩]]
    RedInSlice T #[] r ∧ ¬ ∃ r' m', Red ctxA r m r' m' := by
  refine ⟨⟨by simp [RExpr.done], trivial⟩, ?_⟩
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | overflowP hnc => exact hnc 0 1 _ _ (by decide) rfl rfl (by unfold Conflict Touch.Same; decide)
  | vmStride hk => simp [vmStride, ovfpN] at hk

/-- `c` is not evaluated: the builtin unfolds to `a` and `b` only. A `c`
with a side effect (`i++`) is outside the semantics: the node does not
unfold, so an execution that reaches it is stuck. -/
theorem ovfp_kids (m m' : Mem) (r : RExpr) :
    kidsOf (ovfpN .add true 32) = some [ex (.intConst 0), ex (.intConst 0)] ∧
      kidsOf (ovfpN .add true 32 (ex incNode)) = none ∧
      ¬ Red ctxA (.src (.mk (ovfpN .add true 32 (ex incNode)) boolTy .rvalue default)) m r m' := by
  have hf : (ex (.intConst 0)).effectFree = true := by rw [Expr.effectFree]; rfl
  have hi : (ex incNode).effectFree = false := by rw [Expr.effectFree]; rfl
  refine ⟨by simp only [kidsOf, builtinKids, ovfpN, hf]; rfl, by simp only [kidsOf, builtinKids, ovfpN, hi]; rfl,
    fun h => ?_⟩
  cases h with
  | unfold hk => simp only [kidsOf, builtinKids, ovfpN, hi] at hk; cases hk
  | vmUnfold hk => cases hk
  | allocaUnfold hb => cases hb

/-- The children are the first two operands, in order: for
`__builtin_sub_overflow_p(1, 2, (int)0)` they are `1` then `2`, so the
rule computes `1 - 2`. -/
theorem ovfp_kids_order :
    kidsOf (.builtin (.overflowP .sub true 32) ⟨[ex (.intConst 1), ex (.intConst 2), ex (.intConst 0)]⟩ "" false) =
      some [ex (.intConst 1), ex (.intConst 2)] := by
  have hf : (ex (.intConst 0)).effectFree = true := by rw [Expr.effectFree]; rfl
  simp only [kidsOf, builtinKids, hf]; rfl

/-! ### The checking functions -/

theorem chk_table :
    chkSpec? "__memcpy_chk" = some ⟨"memcpy", some (3, .arg 2), none⟩ ∧
      chkSpec? "__strcpy_chk" = some ⟨"strcpy", some (2, .content), none⟩ ∧
      chkSpec? "__snprintf_chk" = some ⟨"snprintf", some (3, .arg 1), some 2⟩ ∧
      chkSpec? "__sprintf_chk" = some ⟨"sprintf", some (2, .zeroFirst), some 1⟩ ∧
      chkSpec? "__printf_chk" = some ⟨"printf", none, some 0⟩ ∧ chkSpec? "memcpy" = none ∧
      -- Every checking function the frontend gives a prototype, in its
      -- alphabetical order, with its unchecked function and positions.
      LeanCFrontend.Ast.chkBuiltinNames.map chkSpec? = [
        some ⟨"memcpy", some (3, .arg 2), none⟩, some ⟨"memmove", some (3, .arg 2), none⟩,
        some ⟨"mempcpy", some (3, .arg 2), none⟩, some ⟨"memset", some (3, .arg 2), none⟩,
        some ⟨"printf", none, some 0⟩, some ⟨"snprintf", some (3, .arg 1), some 2⟩,
        some ⟨"sprintf", some (2, .zeroFirst), some 1⟩, some ⟨"stpcpy", some (2, .content), none⟩,
        some ⟨"stpncpy", some (3, .arg 2), none⟩, some ⟨"strcat", some (2, .zeroFirst), none⟩,
        some ⟨"strcpy", some (2, .content), none⟩, some ⟨"strncat", some (3, .zeroFirst), none⟩,
        some ⟨"strncpy", some (3, .arg 2), none⟩, some ⟨"vprintf", none, some 0⟩,
        some ⟨"vsnprintf", some (3, .arg 1), some 2⟩, some ⟨"vsprintf", some (2, .zeroFirst), some 1⟩] := by
  decide

def memcpyK : ChkSpec := ⟨"memcpy", some (3, .arg 2), none⟩
def strcpyK : ChkSpec := ⟨"strcpy", some (2, .content), none⟩
def sprintfK : ChkSpec := ⟨"sprintf", some (2, .zeroFirst), some 1⟩
def strcatK : ChkSpec := ⟨"strcat", some (2, .zeroFirst), none⟩
def strncatK : ChkSpec := ⟨"strncat", some (3, .zeroFirst), none⟩
def snprintfK : ChkSpec := ⟨"snprintf", some (3, .arg 1), some 2⟩

/-- The unchecked function's arguments: without `os`, and without
`flag`. -/
theorem chk_baseArgs :
    memcpyK.baseArgs [10, 11, 12, 13] = [10, 11, 12] ∧
      snprintfK.baseArgs [10, 11, 12, 13, 14, 15] = [10, 11, 14, 15] ∧
      sprintfK.baseArgs [10, 11, 12, 13, 14] = [10, 13, 14] ∧
      (⟨"printf", none, some 0⟩ : ChkSpec).baseArgs [10, 11, 12] = [11, 12] := by
  decide

def a64 (n : Nat) : AbiVal := .mk 64 (BitVec.ofNat 64 n)
def a32 (n : Nat) : AbiVal := .mk 32 (BitVec.ofNat 32 n)

variable (V₀ V : SharedView)

/-- **With the unknown size the check never fires**: the contract of
`__memcpy_chk(d, s, n, (size_t)-1)`, of `__strcpy_chk(d, s, (size_t)-1)`
and of `__sprintf_chk(s, 0, (size_t)-1, fmt)` is that of the unchecked
function on its own arguments (GCC calls the unchecked function then): its precondition, its responses
and its divergence, at each edition. -/
theorem chk_unknown_never_fires (c : Contract) (ty : Nat × FunType) (std : Std) (log hist : List Event) (ev : Event)
    (d s n f : Nat) (hn64 : n < 2 ^ 64) :
    ((c.chk memcpyK ty).allowed std log [a64 d, a64 s, a64 n, a64 sizeUnknown] hist V₀ V ev ↔
        c.allowed std (chkProjLog log) [a64 d, a64 s, a64 n] (chkProjLog hist) V₀ V ev) ∧
      ((c.chk memcpyK ty).pre std log [.int d, .int s, .int n, .int sizeUnknown] V ↔
        c.pre std (chkProjLog log) [.int d, .int s, .int n] V) ∧
      ((c.chk strcpyK ty).allowed std log [a64 d, a64 s, a64 sizeUnknown] hist V₀ V ev ↔ c.allowed std (chkProjLog log) [a64 d, a64 s] (chkProjLog hist) V₀ V ev) ∧
      ((c.chk sprintfK ty).allowed std log [a64 d, a32 0, a64 sizeUnknown, a64 f] hist V₀ V ev ↔
        c.allowed std (chkProjLog log) [a64 d, a64 f] (chkProjLog hist) V₀ V ev) ∧
      ((c.chk memcpyK ty).diverge std log [a64 d, a64 s, a64 n, a64 sizeUnknown] hist ↔
        c.diverge std (chkProjLog log) [a64 d, a64 s, a64 n] (chkProjLog hist)) := by
  have ha (x : Nat) : abiNat (a64 x) = x % 2 ^ 64 := by simp [abiNat, a64]
  have h1 : abiNat (a64 n) ≤ sizeUnknown := by rw [ha]; unfold sizeUnknown; omega
  have h2 : ¬ sizeUnknown < abiNat (a64 n) := by omega
  have h3 : ¬ ((sizeUnknown : Nat) : Int) < (n : Int) := by unfold sizeUnknown; omega
  have h4 : abiNat (a64 sizeUnknown) = sizeUnknown := by rw [ha]; rfl
  have h5 : abiNat (a32 0) = 0 := rfl
  have h6 : sizeUnknown ≠ 0 := by unfold sizeUnknown; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Contract.chk, ChkSpec.Fires, ChkSpec.FiresV, ChkSpec.MayFire, ChkSpec.baseArgs, ChkSpec.extra, memcpyK,
      strcpyK, sprintfK, List.zipIdx, h1, h2, h3, h4, h5, h6]

/-- The unchecked function's contract sees the call of a checking function
as the call of the unchecked function, with its own arguments; other
events are kept. -/
theorem chk_proj :
    chkProjLog [.extCall "__memcpy_chk" [a64 1, a64 2, a64 3, a64 4] 0x7f10, .extCall "f" [a64 5] 0x7f20,
        .extCall "__snprintf_chk" [a64 1, a64 2, a32 0, a64 4, a64 5] 0x7f30, .extRet none []] =
      [.extCall "memcpy" [a64 1, a64 2, a64 3] 0x7f10, .extCall "f" [a64 5] 0x7f20,
        .extCall "snprintf" [a64 1, a64 2, a64 5] 0x7f30, .extRet none []] := by
  rfl

/-- `__memcpy_chk(d, s, 8, 4)`: the destination would overflow, so the
call is defined whatever `memcpy` requires, and its only response is
an abort, after output only. -/
theorem chk_fires_aborts (c : Contract) (ty : Nat × FunType) (log hist : List Event) :
    let args := [a64 16, a64 32, a64 8, a64 4]
    (({ c with pre := fun _ _ _ _ => False }.chk memcpyK ty).pre .c17 log [.int 16, .int 32, .int 8, .int 4] V) ∧
      (c.chk memcpyK ty).allowed .c17 log args hist V₀ V (.abort [.output 2 42]) ∧
      ¬ (c.chk memcpyK ty).allowed .c17 log args hist V₀ V (.abort [.write 16 0]) ∧
      ¬ (c.chk memcpyK ty).allowed .c17 log args hist V₀ V (.extRet (some (a64 16)) []) ∧
      ¬ (c.chk memcpyK ty).diverge .c17 log args hist := by
  simp [Contract.chk, ChkSpec.Fires, ChkSpec.FiresV, memcpyK, abiNat, a64, ChkAbort]

/-- Through the semantics: with `__memcpy_chk(d, s, 8, 4)` pending (its
ABI arguments, the pointers as 64-bit values) and the environment's
contract `Contract.chk c memcpyK ty`, the environment may abort the
program (`Step.abort`), and any return (`Step.extRet`) is a violation of
the environment (`Step.envBad`), whatever `memcpy`'s contract allows. -/
theorem chk_call_aborts (L : Linked) (E : EnvSpec) (log hist : List Event) (c : Contract) (ty : Nat × FunType)
    (rt : QualType) (e : RExpr) (ec : ExprCont) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
    (hE : E.contract "__memcpy_chk" = c.chk memcpyK ty) :
    let s := State.wait (.pending "__memcpy_chk" [a64 16, a64 32, a64 8, a64 4] hist rt e ec k a :: stk) m
    Step L E log s (some (.abort [])) .halted ∧
      ∀ r ops s', Step L E log s (some (.extRet r ops)) s' → s' = .envWrong := by
  refine ⟨.abort (by simp [ContractOK, hE, Contract.chk, ChkSpec.Fires, memcpyK, abiNat, a64, ChkAbort]) .nil, ?_⟩
  intro r ops s' h
  cases h <;> first | rfl | (simp_all [ContractOK, Contract.chk, ChkSpec.Fires, memcpyK, abiNat, a64, ChkAbort]; done)

/-- `__memcpy_chk(d, s, 4, 4)`: the copy fits, so it may not abort unless
`memcpy` may; it behaves as `memcpy` does. -/
theorem chk_fits_no_abort (ty : Nat × FunType) (log hist : List Event) :
    let c : Contract := { allowed := fun _ _ _ _ _ _ ev => ∃ v ops, ev = .extRet v ops }
    ¬ (c.chk memcpyK ty).allowed .c17 log [a64 16, a64 32, a64 4, a64 4] hist V₀ V (.abort []) ∧
      (c.chk memcpyK ty).allowed .c17 log [a64 16, a64 32, a64 4, a64 4] hist V₀ V (.extRet (some (a64 16)) []) := by
  simp [Contract.chk, ChkSpec.Fires, ChkSpec.MayFire, memcpyK, abiNat, a64]

/-- `__strcpy_chk(d, s, 4)`: decided by the length of `s`, which the
arguments do not give, so it may abort or behave as `strcpy`; with the
unknown size it may not abort (`chk_unknown_never_fires`). Work done
before a late abort is carried on the abort (`ChkLate`). The
precondition is `strcpy`'s: an overflowing copy is not credited. -/
theorem chk_content_known (ty : Nat × FunType) (log hist : List Event) :
    let c : Contract := { allowed := fun _ _ _ _ _ _ ev => ∃ v ops, ev = .extRet v ops, pre := fun _ _ _ _ => False }
    (c.chk strcpyK ty).allowed .c17 log [a64 16, a64 32, a64 4] hist V₀ V (.abort []) ∧
      -- A late check may abort after work, carried on the abort itself.
      (c.chk strcpyK ty).allowed .c17 log [a64 16, a64 32, a64 4] hist V₀ V (.abort [.write 16 65]) ∧
      -- The work is not a separate response: an `envStep` that `strcpy`'s
      -- contract forbids is not allowed, whatever the history, so no
      -- operation allowed only on the abort path can be followed by a
      -- return.
      ¬ (c.chk strcpyK ty).allowed .c17 log [a64 16, a64 32, a64 4] hist V₀ V (.envStep [.write 16 65]) ∧
      ¬ (c.chk strcpyK ty).allowed .c17 log [a64 16, a64 32, a64 sizeUnknown] hist V₀ V (.abort []) ∧
      ¬ (c.chk strcpyK ty).allowed .c17 log [a64 16, a64 32, a64 sizeUnknown] hist V₀ V (.envStep []) ∧
      ¬ (c.chk strcpyK ty).pre .c17 log [.int 16, .int 32, .int 4] V := by
  simp [Contract.chk, ChkSpec.Fires, ChkSpec.FiresV, ChkSpec.MayFire, strcpyK, abiNat, a64, ChkLate, sizeUnknown]

/-- An `os` of 0. `__sprintf_chk(d, 0, 0, fmt)` refuses it before it
reads the format (`ChkNeed.zeroFirst`, as `strcat` and `strncat` do): the call is defined, and may only
abort early, not return nor abort after work. `__strcpy_chk(d, s, 0)`
reads `s` before it compares (`ChkNeed.content`): the precondition stays
`strcpy`'s, and an abort may come late, after work. -/
theorem chk_content_zero (ty : Nat × FunType) (log hist : List Event) :
    let c : Contract := { allowed := fun _ _ _ _ _ _ ev => ∃ v ops, ev = .extRet v ops, pre := fun _ _ _ _ => False }
    (c.chk sprintfK ty).pre .c17 log [.int 16, .int 0, .int 0, .int 64] V ∧
      (c.chk sprintfK ty).allowed .c17 log [a64 16, a32 0, a64 0, a64 64] hist V₀ V (.abort []) ∧
      ¬ (c.chk sprintfK ty).allowed .c17 log [a64 16, a32 0, a64 0, a64 64] hist V₀ V (.extRet (some (a32 0)) []) ∧
      ¬ (c.chk sprintfK ty).allowed .c17 log [a64 16, a32 0, a64 0, a64 64] hist V₀ V (.abort [.write 16 0]) ∧
      ¬ (c.chk strcpyK ty).pre .c17 log [.int 16, .int 32, .int 0] V ∧
      (c.chk strcpyK ty).allowed .c17 log [a64 16, a64 32, a64 0] hist V₀ V (.abort [.write 16 0]) ∧
      (c.chk strcpyK ty).allowed .c17 log [a64 16, a64 32, a64 0] hist V₀ V (.extRet (some (a64 16)) []) := by
  simp [Contract.chk, ChkSpec.Fires, ChkSpec.FiresV, ChkSpec.MayFire, strcpyK, sprintfK, abiNat, a32, a64, ChkAbort,
    ChkLate, sizeUnknown]

/-- `__strncat_chk(d, s, 0, 0)` and `__strcat_chk(d, s, 0)`: refused
before either string is read (`ChkNeed.zeroFirst`), even with `n` 0, so
the call is defined whatever `strncat` requires, and only an early abort
is allowed; unlike `__strcpy_chk` (`chk_content_zero`). -/
theorem chk_strcat_zero (ty : Nat × FunType) (log hist : List Event) :
    let c : Contract := { allowed := fun _ _ _ _ _ _ ev => ∃ v ops, ev = .extRet v ops, pre := fun _ _ _ _ => False }
    chkSpec? "__strncat_chk" = some strncatK ∧ chkSpec? "__strcat_chk" = some strcatK ∧
      (c.chk strncatK ty).pre .c17 log [.int 16, .int 32, .int 0, .int 0] V ∧
      ¬ (c.chk strncatK ty).allowed .c17 log [a64 16, a64 32, a64 0, a64 0] hist V₀ V (.extRet (some (a64 16)) []) ∧
      ¬ (c.chk strncatK ty).allowed .c17 log [a64 16, a64 32, a64 0, a64 0] hist V₀ V (.abort [.write 16 0]) ∧
      (c.chk strncatK ty).allowed .c17 log [a64 16, a64 32, a64 0, a64 0] hist V₀ V (.abort []) ∧
      (c.chk strcatK ty).pre .c17 log [.int 16, .int 32, .int 0] V ∧
      ¬ (c.chk strcatK ty).allowed .c17 log [a64 16, a64 32, a64 0] hist V₀ V (.extRet (some (a64 16)) []) := by
  refine ⟨rfl, rfl, ?_⟩
  simp [Contract.chk, ChkSpec.Fires, ChkSpec.FiresV, ChkSpec.MayFire, strncatK, strcatK, abiNat, a64, ChkAbort,
    ChkLate, sizeUnknown]

/-- `__snprintf_chk(d, n, flag, os, fmt)`: the size check and the flag
check are separate. With `os` unknown and `flag` 1 the call may still
abort late; with `flag` 0 it may not. When the size check fires
(`os < n`), only an early abort is allowed, whatever `flag` is. -/
theorem chk_snprintf_flag (ty : Nat × FunType) (log hist : List Event) :
    let c : Contract := { allowed := fun _ _ _ _ _ _ ev => ∃ v ops, ev = .extRet v ops }
    (c.chk snprintfK ty).allowed .c17 log [a64 16, a64 8, a32 1, a64 sizeUnknown, a64 64] hist V₀ V (.abort [.write 16 65]) ∧
      ¬ (c.chk snprintfK ty).allowed .c17 log [a64 16, a64 8, a32 0, a64 sizeUnknown, a64 64] hist V₀ V (.abort []) ∧
      (c.chk snprintfK ty).allowed .c17 log [a64 16, a64 8, a32 1, a64 4, a64 64] hist V₀ V (.abort []) ∧
      ¬ (c.chk snprintfK ty).allowed .c17 log [a64 16, a64 8, a32 1, a64 4, a64 64] hist V₀ V (.abort [.write 16 65]) ∧
      ¬ (c.chk snprintfK ty).allowed .c17 log [a64 16, a64 8, a32 1, a64 4, a64 64] hist V₀ V (.extRet (some (a32 0)) []) := by
  simp [Contract.chk, ChkSpec.Fires, ChkSpec.MayFire, snprintfK, abiNat, a32, a64, ChkAbort, ChkLate, sizeUnknown]

/-- A nonzero `flag` may ask for further checks: `__printf_chk(1, fmt)`
may abort, `__printf_chk(0, fmt)` behaves as `printf`. -/
theorem chk_flag (ty : Nat × FunType) (log hist : List Event) :
    let c : Contract := { allowed := fun _ _ _ _ _ _ ev => ∃ v ops, ev = .extRet v ops }
    let k : ChkSpec := ⟨"printf", none, some 0⟩
    (c.chk k ty).allowed .c17 log [a32 1, a64 64] hist V₀ V (.abort []) ∧
      ¬ (c.chk k ty).allowed .c17 log [a32 0, a64 64] hist V₀ V (.abort []) ∧ (c.chk k ty).type = some ty := by
  simp [Contract.chk, ChkSpec.Fires, ChkSpec.MayFire, abiNat, a32, a64, ChkLate]

/-! ### At the frontend boundary -/

/-- The top-level expressions (expression statements and returned values)
of `f`, or the identifiers of the frontend's errors. -/
def exprsOf (src : String) : Except String (List Ast.Expr) :=
  match SemTestsVolatileFrontend.parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      .ok (ss.toList.filterMap fun | .expr e => some e | .ret (some e) => some e | _ => none)
    | _ => .error "no function f with a block body"

/-- `e` without the conversions around it. -/
def strip : Ast.Expr → Ast.Expr
  | .mk (.conv _ e _ _ _) _ _ _ => strip e
  | e => e

def firstExpr (src : String) : TacticM Ast.Expr :=
  match exprsOf src with
  | .ok (e :: _) => pure (strip e)
  | .ok [] => throwError "no expression"
  | .error e => throwError m!"{e}"

/-- `__builtin_object_size(p++, 0)` and `__builtin_dynamic_object_size(p,
3)` are `objectSize` nodes of type `unsigned long` (`size_t`) with one
operand, which `kidsOf` does not unfold (`Red.objectSize` steps the node
as a whole), so `p++` is not evaluated. -/
theorem frontend_object_size : True := by
  run_tac do
    let e ← firstExpr "unsigned long f(char *p) { return __builtin_object_size(p++, 0); }"
    match e.node with
    | .builtin (.objectSize 0 false) args _ _ =>
      unless e.ty.ty == .int .ulong && args.size == 1 && !(args[0]!).effectFree && (kidsOf e.node).isNone do
        throwError m!"unexpected {repr e}"
    | _ => throwError m!"not an objectSize node: {repr e}"
    let e ← firstExpr "unsigned long f(char *p) { return __builtin_dynamic_object_size(p, 3); }"
    match e.node with
    | .builtin (.objectSize 3 true) _ _ _ => pure ()
    | _ => throwError m!"not a dynamic objectSize node: {repr e}"
  trivial

/-- `__builtin_add_overflow_p(a, b, (int)0)` is `overflowP add true 32`,
which unfolds to `a` and `b`; with an `int x : 3` bit-field as `c` the
range is 3 bits; `c = i++` has a side effect, and so has `c = *p` for a
`volatile int *p` (a volatile access, C17 5.1.2.3p6), so the node is
stuck. -/
theorem frontend_overflow_p : True := by
  run_tac do
    let e ← firstExpr "int f(int a, int b) { return __builtin_add_overflow_p(a, b, (int)0); }"
    match e.node with
    | .builtin (.overflowP .add true 32) _ _ _ =>
      match kidsOf e.node with
      | some [x, y] =>
        match x.node, y.node with
        | .conv .lvalue (.mk (.var (.local "a")) ..) .., .conv .lvalue (.mk (.var (.local "b")) ..) .. => pure ()
        | _, _ => throwError m!"kids not a, b in order: {repr e}"
      | _ => throwError m!"kids {repr e}"
    | _ => throwError m!"not overflowP add true 32: {repr e}"
    let e ← firstExpr "struct s { int x : 3; } v; int f(int a) { return __builtin_mul_overflow_p(a, 2, v.x); }"
    match e.node with
    | .builtin (.overflowP .mul true 3) _ _ _ => pure ()
    | _ => throwError m!"not overflowP mul true 3: {repr e}"
    let e ← firstExpr "int f(int a, unsigned i) { return __builtin_sub_overflow_p(a, 1, i++); }"
    match e.node with
    | .builtin (.overflowP .sub false 32) _ _ _ =>
      unless (kidsOf e.node).isNone do throwError m!"a c with a side effect unfolds: {repr e}"
    | _ => throwError m!"not overflowP sub false 32: {repr e}"
    let e ← firstExpr "int f(int a, volatile int *p) { return __builtin_add_overflow_p(a, 1, *p); }"
    match e.node with
    | .builtin (.overflowP .add true 32) _ _ _ =>
      unless (kidsOf e.node).isNone do throwError m!"a volatile read as c unfolds: {repr e}"
    | _ => throwError m!"not overflowP add true 32: {repr e}"
  trivial

/-- `__builtin___memcpy_chk(d, s, n, __builtin_object_size(d, 0))` is a
call of the function `__memcpy_chk` with four arguments, the last the
`objectSize` node: an ordinary call, whose contract is `Contract.chk`. -/
theorem frontend_chk_call : True := by
  run_tac do
    let e ← firstExpr
      "void *f(void *d, const void *s, unsigned long n) { return __builtin___memcpy_chk(d, s, n, __builtin_object_size(d, 0)); }"
    match e.node with
    | .call f args _ _ =>
      unless (strip f).node == .var (.global "__memcpy_chk") do throwError m!"callee {repr f}"
      unless args.size == 4 do throwError m!"{args.size} arguments"
      match (strip args[3]!).node with
      | .builtin (.objectSize 0 false) _ _ _ => pure ()
      | _ => throwError m!"the size is not an objectSize node: {repr args[3]!}"
    | _ => throwError m!"not a call of __memcpy_chk: {repr e}"
  trivial

/-- `__builtin___vsnprintf_chk(d, n, 0, os, fmt, ap)` is a call of
`__vsnprintf_chk` whose prototype's last parameter is the adjusted
`va_list`, a pointer to the unit's `struct __va_list_tag`: the prototype
refers to a composite of the unit's table, which is why the contract's
type carries its home unit (`Contract.type`, `Contract.chk`). -/
theorem frontend_chk_va_list : True := by
  run_tac do
    let e ← firstExpr ("int f(char *d, unsigned long n, const char *fmt, __builtin_va_list ap) " ++
      "{ return __builtin___vsnprintf_chk(d, n, 0, __builtin_object_size(d, 0), fmt, ap); }")
    match e.node with
    | .call f _ _ _ =>
      unless (strip f).node == .var (.global "__vsnprintf_chk") do throwError m!"callee {repr f}"
      match (strip f).ty.ty with
      | .function (.mk _ ps _ _) =>
        match ps.getLast? with
        | some (.mk (.pointer (.mk (.composite _) _ _)) _ _) => pure ()
        | _ => throwError m!"last parameter is not a pointer to a composite: {repr ps}"
      | t => throwError m!"callee type {repr t}"
    | _ => throwError m!"not a call of __vsnprintf_chk: {repr e}"
  trivial

/-- The home unit is the contract's: for a checking function whose
contract is `Contract.chk c k (h₀, t₀)`, a call is defined only with the
definition `(h₀, t₀)` (`ExtDefOK`), so the prototype's `va_list`
structure (`frontend_chk_va_list`) is read in the table of `h₀`, not of
the caller, and a home that differs is rejected. -/
theorem chk_home (L : Linked) (E : EnvSpec) (sym : String) (h h₀ : Nat) (t t₀ : FunType) (knr : Bool)
    (c : Contract) (k : ChkSpec) (hE : E.contract sym = c.chk k (h₀, t₀)) :
    ExtDefOK L E sym h t knr → h = h₀ ∧ t = t₀ := by
  intro hd
  have := hd.2.2.2.1 h₀ t₀ (by rw [hE]; rfl)
  exact ⟨this.1, this.2.1⟩

/-- In a context that needs a constant, an overflow predicate is folded
when `a` and `b` are integer constant expressions; its witness `c` need
not be one, only effect-free, as its value is not read: the static
initialiser `__builtin_add_overflow_p(2147483647, 1, x)` with `x` a
variable is folded to the constant 1. -/
theorem frontend_overflow_p_witness : True := by
  run_tac do
    match SemTestsVolatileFrontend.parse
        "int x; int y = __builtin_add_overflow_p(2147483647, 1, x); int f(void) { return y; }" with
    | .error ids => throwError m!"rejected: {ids}"
    | .ok p =>
      match p.globals.toList.find? (·.symbol == "y") with
      | some g =>
        unless (repr g.init).pretty.contains "intConst 1" do throwError m!"not folded to 1: {repr g.init}"
      | none => throwError "no y"
  trivial

/-- `__builtin_expect(x, 1)` is `x` converted to `long`, with `x`
evaluated; `__builtin_constant_p` is an integer constant: 1 for a
constant the frontend folds, 0 otherwise, without evaluating its
operand (`x++` leaves no node). -/
theorem frontend_expect_constant_p : True := by
  run_tac do
    match exprsOf "long f(int x) { return __builtin_expect(x, 1); }" with
    | .ok [.mk (.conv _ (.mk (.conv .lvalue (.mk (.var (.local _)) _ _ _) _ _ _) _ _ _) _ _ _) ty _ _] =>
      unless ty.ty == .int .long do throwError m!"type {repr ty}"
    | r => throwError m!"__builtin_expect: {repr (r.map (·.map (·.node)))}"
    for (src, want) in [("int f(int x) { return __builtin_constant_p(x); }", 0),
        ("int f(int x) { return __builtin_constant_p(x++); }", 0),
        ("int f(void) { return __builtin_constant_p(3); }", 1)] do
      match exprsOf src with
      | .ok [e] => match (strip e).node with
        | .intConst v => unless v == want do throwError m!"{src}: {v}"
        | _ => throwError m!"{src}: not a constant: {repr e}"
      | _ => throwError m!"{src}: rejected"
  trivial

/-- At the linking boundary, an operand that is not evaluated still refers
to the symbols it names (`nodeRefs`), so that its declarations are
checked for compatibility across units (C17 6.2.7p2):
`__builtin_object_size(&s, 0)` and the witness `t` of
`__builtin_add_overflow_p(a, 1, t)` make `s` and `t` symbols of the unit
(`unitSyms`), as the evaluated `a` is. GCC emits no reference for them;
an object of incomplete type named only there (`s` here) leaves the
program without an initial state (`Linked.WF`): refused. -/
theorem frontend_unevaluated_refs : True := by
  run_tac do
    let ex := "ext" ++ "ern"
    let src := s!"struct S; {ex} struct S s; {ex} int t; {ex} int a;\n" ++
      "unsigned long f(void) { return __builtin_object_size(&s, 0) + __builtin_add_overflow_p(a, 1, t); }"
    match SemTestsVolatileFrontend.parse src with
    | .error ids => throwError m!"rejected: {ids}"
    | .ok p =>
      let syms := (unitSyms 0 p).map (·.name)
      unless syms.contains "a" && syms.contains "s" && syms.contains "t" do
        throwError m!"unitSyms: {repr syms}"
  trivial

/-- The frontend refuses `__builtin_assume_aligned` and
`__builtin_prefetch` (`unsupported.builtin`), so the semantics has no
rule for them. -/
theorem frontend_refused : True := by
  run_tac do
    for src in ["void *f(void *p) { return __builtin_assume_aligned(p, 16); }",
        "void f(void *p) { __builtin_prefetch(p); }"] do
      match SemTestsVolatileFrontend.parse src with
      | .error ids => unless ids.contains "unsupported.builtin" do throwError m!"{src}: {ids}"
      | .ok _ => throwError m!"{src}: accepted"
  trivial

/-! ### Floating builtins (`__builtin_fabs`, `__builtin_sqrt`) -/

def dblTy : QualType := .mk (.float .double) {} none
def zero64 : BitVec 64 := 0
def negZero64 : BitVec 64 := 0x8000000000000000
def one64 : BitVec 64 := 0x3FF0000000000000
def negOne64 : BitVec 64 := 0xBFF0000000000000
def two64 : BitVec 64 := 0x4000000000000000
def four64 : BitVec 64 := 0x4010000000000000
def three64 : BitVec 64 := 0x4008000000000000
/-- `sqrt(3.0)` correctly rounded: 1.7320508075688772. -/
def sqrt3 : BitVec 64 := 0x3FFBB67AE8584CAA
def inf64 : BitVec 64 := 0x7FF0000000000000
def negInf64 : BitVec 64 := 0xFFF0000000000000
def qnan64 : BitVec 64 := 0x7FF8000000000000
def negQnan64 : BitVec 64 := 0xFFF8000000000000
/-- A quiet NaN with a payload, negative. -/
def negQnanP : BitVec 64 := 0xFFF8000000000123
def snan64 : BitVec 64 := 0x7FF0000000000001
def negSnan64 : BitVec 64 := 0xFFF0000000000001

/-- `__builtin_fabs(x)` or `__builtin_sqrt(x)`, on an operand `x`. -/
def fltbN (b : Builtin) : ExprNode := .builtin b ⟨[.mk (.var (.local "x")) dblTy .rvalue default]⟩ "" false

/-- `fabs` is exact: the sign bit cleared, and nothing else changed, also
for a NaN (its payload kept) and a signalling NaN (it stays signalling). -/
theorem fabs_values :
    X86Float.C.Double.UnPermitted .fabs (.ofBits negZero64) (.ofBits zero64) ∧ ¬ X86Float.C.Double.UnPermitted .fabs (.ofBits negZero64) (.ofBits negZero64) ∧
      X86Float.C.Double.UnPermitted .fabs (.ofBits negOne64) (.ofBits one64) ∧ X86Float.C.Double.UnPermitted .fabs (.ofBits negInf64) (.ofBits inf64) ∧
      X86Float.C.Double.UnPermitted .fabs (.ofBits negQnanP) (.ofBits 0x7FF8000000000123) ∧
      ¬ X86Float.C.Double.UnPermitted .fabs (.ofBits negQnanP) (.ofBits qnan64) ∧
      X86Float.C.Double.UnPermitted .fabs (.ofBits negSnan64) (.ofBits snan64) ∧ ¬ X86Float.C.Double.UnPermitted .fabs (.ofBits negSnan64) (.ofBits qnan64) := by
  decide +kernel

/-- `sqrt` is correctly rounded; `sqrt(-0.0)` is `-0.0` (F.10.4.5), and
`sqrt(+inf)` is `+inf`; a negative operand gives any quiet NaN, of either
sign, and no number (F.10.4.5: "invalid"); a signalling NaN anything. -/
theorem sqrt_values :
    X86Float.C.Double.UnPermitted .sqrt (.ofBits four64) (.ofBits two64) ∧ ¬ X86Float.C.Double.UnPermitted .sqrt (.ofBits four64) (.ofBits four64) ∧
      X86Float.C.Double.UnPermitted .sqrt (.ofBits three64) (.ofBits sqrt3) ∧ ¬ X86Float.C.Double.UnPermitted .sqrt (.ofBits three64) (.ofBits (sqrt3 + 1)) ∧
      X86Float.C.Double.UnPermitted .sqrt (.ofBits negZero64) (.ofBits negZero64) ∧ ¬ X86Float.C.Double.UnPermitted .sqrt (.ofBits negZero64) (.ofBits zero64) ∧
      X86Float.C.Double.UnPermitted .sqrt (.ofBits inf64) (.ofBits inf64) ∧
      X86Float.C.Double.UnPermitted .sqrt (.ofBits negOne64) (.ofBits qnan64) ∧ X86Float.C.Double.UnPermitted .sqrt (.ofBits negOne64) (.ofBits negQnan64) ∧
      ¬ X86Float.C.Double.UnPermitted .sqrt (.ofBits negOne64) (.ofBits zero64) ∧
      X86Float.C.Double.UnPermitted .sqrt (.ofBits negInf64) (.ofBits negQnan64) ∧
      X86Float.C.Double.UnPermitted .sqrt (.ofBits snan64) (.ofBits one64) := by
  decide +kernel

/-- `__builtin_fabs(-0.0)` steps to `+0.0`, settling the operand's
accesses, and to nothing else; the memory is unchanged. -/
theorem fabs_step (m m' : Mem) (r : RExpr) :
    Red ctxA (.op (fltbN .fabs) dblTy [.val (.f64 negZero64) [⟨false, 0, 0, 8, false, false, false, .plain⟩]]) m
        (.val (.f64 zero64) [⟨false, 0, 0, 8, true, true, false, .plain⟩]) m ∧
      (Red ctxA (.op (fltbN .fabs) dblTy [.val (.f64 negZero64) []]) m r m' → r = .val (.f64 zero64) [] ∧ m' = m) := by
  refine ⟨.fltBuiltin rfl (fun h => by cases h) (by decide +kernel) rfl, fun h => ?_⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | fltBuiltin hb _ hp =>
    cases hb
    simp only [X86Float.C.Double.UnPermitted, IEEEFloat.F64.toBits_ofBits, IEEEFloat.C.UnOp.Permitted, IEEEFloat.C.UnOp.PermittedBy,
      IEEEFloat.C.UnOp.isExact, ↓reduceIte] at hp
    subst hp
    have : IEEEFloat.C.UnOp.ref .binary64 .fabs negZero64 = zero64 := BitVec.eq_of_toNat_eq (by decide +kernel)
    rw [this]; exact ⟨rfl, rfl⟩

/-- `sqrt` has a domain error exactly on a negative operand other than
`-0.0`, `-inf` included; a NaN has none (C17 7.12.7.5p2). -/
theorem sqrt_domain :
    sqrtDomainError negOne64 = true ∧ sqrtDomainError negInf64 = true ∧ sqrtDomainError negZero64 = false ∧
      sqrtDomainError negQnan64 = false ∧ sqrtDomainError four64 = false ∧ sqrtDomainError zero64 = false := by
  decide +kernel

/-- `__builtin_sqrt(4.0)` steps to `2.0`, and to nothing else;
`__builtin_sqrt(NaN)` to any quiet NaN. `__builtin_sqrt(-1.0)`, a domain
error that sets `errno`, has no step and is not a redex of the slice: it
is stuck, outside the semantics, not undefined (no `RedWrong`). -/
theorem sqrt_step (m : Mem) :
    Red ctxA (.op (fltbN .sqrt) dblTy [.val (.f64 four64) []]) m (.val (.f64 two64) []) m ∧
      Red ctxA (.op (fltbN .sqrt) dblTy [.val (.f64 qnan64) []]) m (.val (.f64 negQnan64) []) m ∧
      (∀ r m', Red ctxA (.op (fltbN .sqrt) dblTy [.val (.f64 four64) []]) m r m' → r = .val (.f64 two64) [] ∧ m' = m) ∧
      (¬ ∃ r m', Red ctxA (.op (fltbN .sqrt) dblTy [.val (.f64 negOne64) []]) m r m') ∧
      ¬ RedInSlice T #[] (.op (fltbN .sqrt) dblTy [.val (.f64 negOne64) []]) ∧
      ¬ RedWrong ctxA (.op (fltbN .sqrt) dblTy [.val (.f64 negOne64) []]) m := by
  refine ⟨.fltBuiltin rfl (fun _ => by decide +kernel) (by decide +kernel) rfl,
    .fltBuiltin rfl (fun _ => by decide +kernel) (by decide +kernel) rfl, ?_, ?_, ?_, ?_⟩
  · intro r m' h
    cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | fltBuiltin hb _ hp =>
      cases hb
      simp only [X86Float.C.Double.UnPermitted, IEEEFloat.F64.toBits_ofBits, IEEEFloat.C.UnOp.Permitted, IEEEFloat.C.UnOp.PermittedBy,
        IEEEFloat.C.UnOp.isExact] at hp
      have hs : IEEEFloat.Bits.isSNaN (f := .binary64) four64 = false := by decide +kernel
      have hn : IEEEFloat.Bits.isNaN (f := .binary64) two64 = false := by decide +kernel
      have href : IEEEFloat.C.UnOp.ref .binary64 .sqrt four64 = two64 :=
        BitVec.eq_of_toNat_eq (by decide +kernel)
      simp only [href, hs, Bool.false_eq_true, ↓reduceIte] at hp
      exact ⟨congrArg (fun b => RExpr.val (.f64 b) []) (hp.1 hn), rfl⟩
  · rintro ⟨r, m', h⟩
    cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | fltBuiltin hb hd _ => exact absurd (hd rfl) (by decide +kernel)
  · rintro ⟨-, h⟩; simp [NodeInSlice, fltbN, bitWidthOk] at h
  · rintro (⟨⟨-, h⟩, -⟩ | h)
    · simp [NodeInSlice, fltbN, bitWidthOk] at h
    · cases h with
      | placed _ hin _ => simp [RedInSlice, NodeInSlice, fltbN, bitWidthOk] at hin
      | picked _ _ _ hin _ => simp [RedInSlice, NodeInSlice, fltbN, bitWidthOk] at hin
      | sqrtOperand hv => exact hv _ rfl
      | nullptrAccess hn _ _ => simp [NullptrRedex, fltbN] at hn
      | bitField _ hb _ => cases hb
      | volObj ha => simp [accessed, fltbN] at ha
      | volBitField ha => simp [bfAccessed, fltbN] at ha
      | volVa ha => simp [vaAccessed, fltbN] at ha
      | volAgg ha => simp [accessed, fltbN] at ha

/-- `__builtin_sqrt` on an indeterminate operand (an uninitialised
`double`, read as `.undef` or `.mixed`) is undefined, as `fabs` on one
is (`fltb_indet_ub`), although `sqrt` is not in the slice
(`RedUB.sqrtOperand`). -/
theorem sqrt_indet_ub (m : Mem) :
    RedWrong ctxA (.op (fltbN .sqrt) dblTy [.val .undef []]) m ∧
      RedWrong ctxA (.op (fltbN .sqrt) dblTy [.val (.mixed []) []]) m ∧
      ¬ ∃ r m', Red ctxA (.op (fltbN .sqrt) dblTy [.val .undef []]) m r m' :=
  ⟨.inr (.sqrtOperand fun _ h => by cases h), .inr (.sqrtOperand fun _ h => by cases h),
    fun ⟨_, _, h⟩ => by cases h with | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)⟩

/-- An indeterminate operand of `fabs` has no step: the redex is in the
slice, so this is undefined (C17 6.2.4p6, as for any use of it). -/
theorem fltb_indet_ub (m : Mem) :
    RedInSlice T #[] (.op (fltbN .fabs) dblTy [.val .undef []]) ∧
      ¬ ∃ r m', Red ctxA (.op (fltbN .fabs) dblTy [.val .undef []]) m r m' := by
  refine ⟨⟨by simp [RExpr.done], rfl⟩, ?_⟩
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)

/-- `__builtin_fabsf(x)`, the `fabs` node at `float` (lean-c-frontend#230). -/
def fabsfN : ExprNode :=
  .builtin .fabs ⟨[.mk (.var (.local "x")) (.mk (.float .float) {} none) .rvalue default]⟩ "" false

/-- `__builtin_fabsl(x)`, the `fabs` node at `long double`. -/
def fabslN : ExprNode :=
  .builtin .fabs ⟨[.mk (.var (.local "x")) (.mk (.float .longDouble) {} none) .rvalue default]⟩ "" false

/-- A `fabs` node at another type than `double` (`fabsf`, `fabsl`) has no
step whatever its operand's value, a `.f64` included (a `long double` of
`double`'s format, `Target.x86_64_linux_ldbl64`), no undefinedness of its
own (`RedUB`), and is not in the slice (`NodeInSlice` asks `fabs` for
`double`): stuck, outside the semantics, not undefined. -/
theorem fabs_off_double_stuck (X : Ctx) {args nm fe} {ty : QualType} (hty : ty.ty ≠ .float .double)
    (v : Val) (fp : Footprint) (m : Mem) :
    (¬ ∃ r m', Red X (.op (.builtin .fabs args nm fe) ty [.val v fp]) m r m') ∧
      ¬ RedUB X (.op (.builtin .fabs args nm fe) ty [.val v fp]) m ∧
      ¬ RedInSlice X.L.target (X.L.enums X.act.unit) (.op (.builtin .fabs args nm fe) ty [.val v fp]) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, m', h⟩
    cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | fltBuiltin _ _ _ hd => exact hty hd
    | builtin hb => simp [bitBuiltin] at hb
  · intro h
    have hns : ¬ RedInSlice X.L.target (X.L.enums X.act.unit) (.op (.builtin .fabs args nm fe) ty [.val v fp]) := by
      rintro ⟨-, h⟩
      exact hty h
    cases h with
    | placed _ hs _ => exact hns hs
    | nullptrAccess hn _ _ => exact hn
    | bitField _ hb _ => cases hb
    | volObj ha => simp [accessed] at ha
    | picked _ _ _ hs _ => exact hns hs
    | volBitField ha => simp [bfAccessed] at ha
    | volVa ha => simp [vaAccessed] at ha
    | volAgg ha => simp [accessed] at ha
  · rintro ⟨-, h⟩
    exact hty h

/-- `fabsf` and `fabsl` (on every operand value): stuck. -/
theorem fabsf_fabsl_stuck (X : Ctx) (v : Val) (fp : Footprint) (m : Mem) :
    ((¬ ∃ r m', Red X (.op fabsfN (.mk (.float .float) {} none) [.val v fp]) m r m') ∧
      ¬ RedUB X (.op fabsfN (.mk (.float .float) {} none) [.val v fp]) m) ∧
    ((¬ ∃ r m', Red X (.op fabslN (.mk (.float .longDouble) {} none) [.val v fp]) m r m') ∧
      ¬ RedUB X (.op fabslN (.mk (.float .longDouble) {} none) [.val v fp]) m) :=
  ⟨⟨(fabs_off_double_stuck X (fun h => by cases h) v fp m).1, (fabs_off_double_stuck X (fun h => by cases h) v fp m).2.1⟩,
    ⟨(fabs_off_double_stuck X (fun h => by cases h) v fp m).1, (fabs_off_double_stuck X (fun h => by cases h) v fp m).2.1⟩⟩

/-- The operand-evaluation boundary of the nodes without a rule: `kidsOf`
unfolds `fabs`'s operand at every type, `fabsf`'s and `fabsl`'s included
(it is evaluated first, and may itself be undefined or stuck; only once it
is a value is the node stuck, `fabs_off_double_stuck`), but not the operands
of `__builtin_copysign`, the roundings to an integral value or the
elementwise minimum and maximum. -/
theorem nodes_without_rule_kids :
    kidsOf fabsfN = some [.mk (.var (.local "x")) (.mk (.float .float) {} none) .rvalue default] ∧
      kidsOf fabslN = some [.mk (.var (.local "x")) (.mk (.float .longDouble) {} none) .rvalue default] ∧
      (∀ args nm fe, kidsOf (.builtin .copysign args nm fe) = none) ∧
      (∀ o args nm fe, kidsOf (.builtin (.toIntegral o) args nm fe) = none) ∧
      (∀ o args nm fe, kidsOf (.builtin (.elementwise o) args nm fe) = none) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> intros <;> rfl

/-- `__builtin_copysign`, the roundings to an integral value and the
elementwise minimum and maximum (lean-c-frontend#230, #195) are stuck as
source expressions, before any operand is evaluated: no `Red` step, no
`RedUB`, and the node is not in `NodeInSlice` (at any type). -/
theorem nodes_without_rule_stuck (X : Ctx) (b : Builtin)
    (hb : b = .copysign ∨ (∃ o, b = .toIntegral o) ∨ ∃ o, b = .elementwise o)
    (args : Array Ast.Expr) (nm : String) (fe : Bool) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (m : Mem) :
    ¬ NodeInSlice X.L.target (X.L.enums X.act.unit) (.builtin b args nm fe) ty ∧
      (¬ ∃ r m', Red X (.src (.mk (.builtin b args nm fe) ty cat loc)) m r m') ∧
      ¬ RedUB X (.src (.mk (.builtin b args nm fe) ty cat loc)) m := by
  rcases hb with rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩ <;> refine ⟨fun h => by simp [NodeInSlice, bitWidthOk] at h, ?_, ?_⟩ <;>
    first
    | (rintro ⟨r, m', h⟩
       cases h with
       | unfold hk => cases hk
       | vmUnfold hk => cases hk
       | allocaUnfold hb => cases hb)
    | (intro h
       cases h with
       | placed _ hs _ => exact hs
       | nullptrAccess hn _ _ => exact hn
       | bitField _ hb _ => cases hb
       | picked _ _ _ hs _ => exact hs
       | volObj ha => simp [accessed] at ha
       | volBitField ha => simp [bfAccessed] at ha
       | volVa ha => simp [vaAccessed] at ha
       | volAgg ha => simp [accessed] at ha)

/-- The aligned forms of the frontend's `Builtin.alloca` node
(`__builtin_alloca_with_align` and `__builtin_alloca_with_align_and_max`,
lean-c-frontend#365) have no rule: they are not in the slice, `kidsOf`
does not unfold them, and they are neither a step nor undefined. The
semantics' alloca rules are for the plain node (`IsAlloca`,
`Red.allocaUnfold`; `SemTestsVla.alloca_boundary`). -/
theorem alloca_node_stuck (X : Ctx) (al : Nat) (mx : Option Nat)
    (args : Array Ast.Expr) (nm : String) (fe : Bool) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (m : Mem) :
    ¬ NodeInSlice X.L.target (X.L.enums X.act.unit) (.builtin (.alloca (some al) mx) args nm fe) ty ∧
      (¬ ∃ r m', Red X (.src (.mk (.builtin (.alloca (some al) mx) args nm fe) ty cat loc)) m r m') ∧
      ¬ RedUB X (.src (.mk (.builtin (.alloca (some al) mx) args nm fe) ty cat loc)) m := by
  refine ⟨fun h => by simp [NodeInSlice, bitWidthOk] at h, ?_, ?_⟩
  · rintro ⟨r, m', h⟩
    cases h with
    | unfold hk => cases hk
    | vmUnfold hk => cases hk
    | allocaUnfold hb => cases hb
  · intro h
    cases h with
    | placed _ hs _ => exact hs
    | nullptrAccess hn _ _ => exact hn
    | bitField _ hb _ => cases hb
    | picked _ _ _ hs _ => exact hs
    | volObj ha => simp [accessed] at ha
    | volBitField ha => simp [bfAccessed] at ha
    | volVa ha => simp [vaAccessed] at ha
    | volAgg ha => simp [accessed] at ha

/-- The operand boundary at the level of `Step`. Under a `fabsf` whose
operand has been unfolded, an undefined operand redex (in the slice, with
no step; for `__builtin_fabsf(*(float *)0)`, the load through the null
pointer, C17 6.5.3.2p4) makes the execution undefined (`Step.exprUB`
through `Plug.kid`) before the builtin is reached. Under a source
`copysign`, no position but the node itself is evaluable: `Plug` reaches
nothing inside, so an operand's undefinedness is never reached there. -/
theorem nodes_without_rule_operand_boundary (L : Linked) (E : EnvSpec) (log : List Event) (c : ExprCont)
    (k : Cont) (a : Act) (stk : List Frame) (m : Mem) (r : RExpr)
    (hs : RedInSlice L.target (L.enums a.unit) r) (hn : ¬ ∃ r' m', Red ⟨L, a⟩ r m r' m')
    (args : Array Ast.Expr) (nm : String) (fe : Bool) (ty : QualType) (cat : ValueCat) (loc : SrcPos) :
    Step L E log (.expr (.op fabsfN (.mk (.float .float) {} none) [r]) c k a stk m) none .wrong ∧
      ∀ r₀ r' e', Plug (.src (.mk (.builtin .copysign args nm fe) ty cat loc)) r₀ r' e' →
        r₀ = .src (.mk (.builtin .copysign args nm fe) ty cat loc) := by
  refine ⟨.exprUB (r' := .val .void []) (.kid (i := 0) rfl .here) hs hn, ?_⟩
  intro r₀ r' e' h
  cases h
  rfl

/-- Both builtins unfold to their operand; `fltBuiltinOp` maps each to its
own operation. -/
theorem fltb_kids :
    kidsOf (fltbN .fabs) = some [.mk (.var (.local "x")) dblTy .rvalue default] ∧
      kidsOf (fltbN .sqrt) = some [.mk (.var (.local "x")) dblTy .rvalue default] ∧
      fltBuiltinOp .fabs = some .fabs ∧ fltBuiltinOp .sqrt = some .sqrt ∧ fltBuiltinOp .memcpy = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- At the frontend: `__builtin_fabs(f)` of a `float` converts it to
`double`; `__builtin_inf()`, `__builtin_huge_valf()` and
`__builtin_nan("")` are constants (positive infinity, the default quiet
NaN, positive), which `Red.floatConst` evaluates; `__builtin_fabsf(f)` is
the `fabs` node at `float` and `__builtin_copysign` a node of its own
(lean-c-frontend#230), neither of which `Red.fltBuiltin` steps
(`NodeInSlice` asks `fabs` for `double`); direct calls of
`__builtin_sqrtf`, `__builtin_fmin` and `__builtin_fmax` with no visible
declaration are refused (`unsupported.builtin`). -/
theorem frontend_float_builtins : True := by
  run_tac do
    let e ← firstExpr "double f(float x) { return __builtin_fabs(x); }"
    match e.node with
    | .builtin .fabs args _ _ =>
      unless e.ty.ty == .float .double && args.size == 1 && (args[0]!).ty.ty == .float .double do
        throwError m!"types {repr e}"
    | _ => throwError m!"not fabs: {repr e}"
    let e ← firstExpr "double f(double x) { return __builtin_sqrt(x); }"
    match e.node with
    | .builtin .sqrt _ _ _ => pure ()
    | _ => throwError m!"not sqrt: {repr e}"
    for (src, want) in [("double f(void) { return __builtin_inf(); }", FloatBits.binary64 0x7FF0000000000000),
        ("double f(void) { return __builtin_huge_val(); }", .binary64 0x7FF0000000000000),
        ("double f(void) { return __builtin_nan(\"\"); }", .binary64 0x7FF8000000000000),
        ("float f(void) { return __builtin_huge_valf(); }", .binary32 0x7F800000),
        ("float f(void) { return __builtin_nanf(\"\"); }", .binary32 0x7FC00000)] do
      match (← firstExpr src).node with
      | .floatConst n => unless n == want do throwError m!"{src}: {repr n}"
      | n => throwError m!"{src}: {repr n}"
    let e ← firstExpr "float f(float x) { return __builtin_fabsf(x); }"
    match e.node with
    | .builtin .fabs args _ _ =>
      unless e.ty.ty == .float .float && args.size == 1 && (args[0]!).ty.ty == .float .float do
        throwError m!"types {repr e}"
    | _ => throwError m!"not fabsf: {repr e}"
    -- `fabsl` (C17 7.12.7.2p1): the `fabs` node at `long double`, with a
    -- `long double` operand, also on the target whose `long double` is
    -- binary64 (`fabslN`'s shape; the type stays distinct there).
    for tgt in [Target.x86_64_linux, Target.x86_64_linux_ldbl64] do
      let src := "long double f(long double x) { return __builtin_fabsl(x); }"
      let opts : LeanCFrontend.Options := { target := tgt }
      let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
      if ds.any (·.severity == .error) then throwError "fabsl: parse"
      let (p, ds) := Elab.elaborate opts sys tu
      if ds.any (·.severity == .error) then throwError "fabsl: elaboration"
      match p.functions.toList.find? (·.name == "f") with
      | some { body := some { body := .block _ #[.ret (some e)], .. }, .. } =>
        match (strip e).node with
        | .builtin .fabs args _ _ =>
          unless (strip e).ty.ty == .float .longDouble && args.size == 1 && (args[0]!).ty.ty == .float .longDouble do
            throwError m!"fabsl types {repr e}"
        | _ => throwError m!"not fabsl: {repr e}"
      | _ => throwError "fabsl: no return"
    let e ← firstExpr "double f(double x, double y) { return __builtin_copysign(x, y); }"
    match e.node with
    | .builtin .copysign _ _ _ => pure ()
    | _ => throwError m!"not copysign: {repr e}"
    for src in ["float f(float x) { return __builtin_sqrtf(x); }",
        "double f(double x, double y) { return __builtin_fmin(x, y); }",
        "double f(double x, double y) { return __builtin_fmax(x, y); }"] do
      match SemTestsVolatileFrontend.parse src with
      | .error ids => unless ids.contains "unsupported.builtin" do throwError m!"{src}: {ids}"
      | .ok _ => throwError m!"{src}: accepted"
  trivial

end VerifiedCC.C.SemTestsBuiltins2
