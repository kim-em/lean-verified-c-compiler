/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.Sem
import VerifiedCC.C.SemTests
import VerifiedCC.IR.Cfg.SemTests
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.VolFacts
import VerifiedCC.C.VolChecks
import VerifiedCC.C.SemTestsWritable
import VerifiedCC.C.SemTestsBitfields

/-!
# Regression tests of the `Lc` semantics, independent of any proof

These tests import only the definitions (`IR/Expr/Sem.lean`,
`IR/Instr/Sem.lean`, `IR/Lc.lean`, `IR/Lc/Sem.lean`), like
`C/SemTests.lean` for the C semantics. They are ordinary regression
tests: the compiler's IRs are outside the mutation scope, covered by the
proofs against the C semantics (docs/design/MUTATIONS.md). They test:

* expressions: `lc_add_overflow_ub`, `lc_unsigned_wraps`,
  `lc_const_signedness`, `lc_conv_wraps`, `lc_indet_operand_ub`,
  `lc_shift_count_type` (`Expr.eval`, `constVal`, `convTo`);
* floating: `lc_ftoi_truncates`, `lc_ftoi_range`, `lc_ftoi_f32_u64`, `lc_fcmp_nan`, `lc_fneg_ftruth`,
  `lc_itof`, `lc_itof_signedness`, `lc_flt_format` (`Expr.eval`, `fltToIntS`, `intToFltS`), `lc_farith_add`,
  `lc_farith_sub`, `lc_farith_nan_choice` (`InstrStep.farith`), `lc_fconv_demote`, `lc_fconv_overflow`, `lc_fconv_same_exact`
  (`InstrStep.fconv`);
* instructions: `lc_ptrAdd_scaled`, `lc_ptrAdd_member_small`, `lc_ptrAdd_member_negative`,
  `lc_ptrAdd_member_one_past`, `lc_ptrAdd_member_commits`, `lc_ptrAdd_member_beyond`,
  `lc_ptrAdd_member_zero_size`, `lc_ptrAdd_member_committed_lo`,
  `lc_ptrAdd_member_at_size` (`InstrStep.ptrAdd`),
  `lc_store_load` (`InstrStep.store`, `InstrStep.load`), `lc_load_fnPtr` (`LoadAt`: a marked
  load reads C's chunk of a pointer to a function),
  `lc_init_const` (`InstrStep.init`, `InstrStep.store`), `lc_init_not_slot` (`InstrStep.init`), `lc_slot_const_typed` (`AllocSlots`),
  `lc_ptrToInt_high_placement_ub`, `lc_ptrToInt_placed` (`InstrStep.ptrToInt`);
* dynamic slots and `alloca` (milestone 9): `lc_dynAlloc`, `lc_dynAlloc_zero`,
  `lc_dynAlloc_indet_ub` (`Step.dynAlloc`, `Step.dynAllocUB`, `allocDyn`),
  `lc_dynFree` (`Step.dynFree`), `lc_dynExit` (`Step.dynExit`), `lc_alloca`,
  `lc_alloca_indet_ub` (`Step.alloca`, `Cont.addBase`, `Step.allocaUB`),
  `lc_ptrAddDyn_unsigned_index`, `lc_ptrAddDyn_zero_stride`, `lc_ptrAddDyn_sub`
  (`InstrStep.ptrAddDyn`), `lc_ptrDiffDyn` (`InstrStep.ptrDiffDyn`);
  `lc_dynAlloc_fail_size`, `lc_unplaceable_ub` (a size that does not
  evaluate, an undeclared slot stuck, a block no placement holds),
  `lc_dynFree_two`, `lc_dynExit_frees`, `lc_dynExit_dead_stuck` (the
  free order, the wrapper's frees and its liveness premise),
  `lc_alloca_zero_fallthrough` (two one-byte blocks, freed in order at
  the fall off the end), `lc_ptrAddDyn_exact_product`,
  `lc_ptrAddDyn_commits`, `lc_ptrDiffDyn_zero_reversed`,
  `lc_ptrDiffDyn_commits` (the exact product, the class commitment, the
  positive-stride condition alone, a negative quotient);
  `lc_dynExit_ret`, `lc_dynExit_unbound_stuck` (the wrapped return
  freeing `a` before `x`; a slot with no instance stuck),
  `lc_alloca_fail_size` (a failed size, not a size of 0),
  `lc_dynAlloc_rebinds` (a new instance after the old one's end),
  `lc_ptrDiffDyn_distinct`, `lc_ptrDiffDyn_range` (distinct objects; the
  `ptrdiff_t` range at `2 ^ 63` and `-2 ^ 63`), `lc_ptrAddDyn_zero_amb`,
  `lc_ptrAddDyn_null` (a zero displacement keeps the ambiguity; none from
  null); `lc_dynFree_dead_steps` (`dynFree` of a dead binding steps,
  restamping the death, where `dynExit` is stuck), `lc_fits_boundary`
  (`Mem.addrBound - 16` fits, one more byte does not, for `dynAlloc` and
  `alloca`), `lc_ptrAddDyn_zero_end`, `lc_ptrAddDyn_sub_zero`,
  `lc_ptrDiffDyn_big_stride` (a zero displacement keeps a one-past
  pointer, and `p - 1` at a zero stride keeps a live `p`; the stride
  `2 ^ 63` is positive), `cfg_ret_combined` (`Cfg.Step` with `instrSem`: a return
  with `first`, an `alloca` block and a static scope live, the value
  read from the array);
* atomic operations (milestone 9, docs/design/ATOMICS.md): `lc_astore_aload`
  (`InstrStep.astore`, `InstrStep.aload`), `lc_armw_apply` (`ARmwOp.apply`:
  wrapping, the bitwise operations, exchange of a pointer, no integer
  result from a pointer or an indeterminate value), `lc_armw_add`
  (`InstrStep.armw`: the old value, the new one stored), `lc_astore_const`,
  `lc_armw_ptr_add` (no step), `lc_armw_undef` (no step on an
  indeterminate old value), `lc_armw_frag` (a pointer's fragment read as
  an integer byte), `lc_aload_load` (an atomic read is an
  ordinary `load`'s of its kind, `LoadAt`), `lc_aload_fnPtr`,
  `lc_armw_xchg_fnPtr` (`LoadKind.fnPtr`: C's chunk of a pointer to a
  function), `lc_afence` (`InstrStep.afence`),
  `lc_atomic_isAtomic` (`Instr.isAtomic`);
* bit-fields (docs/design/BITFIELDS.md, BF-1): `lc_bf_value_merge` (`C.bfValue`,
  `C.bfMerge`: the field's bits, signed or not, the others kept),
  `lc_bf_storeVal` (`BFStoreVal`: an integer as it is, an indeterminate
  value as any value of the field's width), `lc_bfstore_bfload`
  (`InstrStep.bfstore` merges the field into its byte, the next byte
  kept, `InstrStep.bfload` reads it back), `lc_bf_resolve` (the whole
  structure resolved, at alignment 1; `BFOk`), `lc_bf_indet` (an
  indeterminate field read, an indeterminate value stored),
  `lc_bfinit_const` (`InstrStep.bfinit` writes a `const` object's field,
  only in a slot; `InstrStep.bfstore` has no step),
  `lc_bfstore_mask_writable` (writability of the field's bits only),
  `lc_bf_isBf` (`Instr.isBf`);
* the varargs builtins (varargs-defs PR 1b-i): `lc_vaStart_vaEnd`
  (`InstrStep.vaStart` sets the structure from the frame, `InstrStep.vaEnd`
  steps by the mark), `lc_vaStart_needs_frame`, `lc_vaEnd_unstarted` (no
  step), `lc_va_isVa` (`Instr.isVa`);
* control: `lc_exit_frees` (`Cont.exitOut`), `lc_scopes_order`
  (`Cont.scopes`), `lc_fall_off_void` (`Step.skipStop`), `lc_idle_needs_contract`
  (`Step.envIdle`), `lc_idle_forbidden_envBad` (no finite violation);
* the environment's calls: `lc_callIn_by_address` (`CallInTarget`),
  `lc_callIn_resParam` (a temp entry parameter, `Func.resParam`;
  `lc_callIn_resParam_not_wrong`: not also undefined; `lc_call_resParam_enters`:
  an internal call into one and a slot parameter),
  `lc_envStep_unchecked`, `lc_extRet_unchecked` (`Step.envStep`,
  `Step.extRet`: no library clause is checked);
* symbols: `lc_resolve` (`symOfRef`, `syms`, `resolve`);
* well-formedness: `lc_ok_exit_depth`, `lc_ok_slot_once`,
  `lc_ok_accepts` (`Stmt.check`, `Func.check`).
-/

namespace VerifiedCC.IR.Lc.SemTests

open VerifiedCC.IR VerifiedCC.C VerifiedCC.IR.Lc
open LeanCFrontend

abbrev T : Target := Target.x86_64_linux

/-- A context with no symbols or slots. -/
def ctx : Cfg.Ctx := { sym := fun _ => none, slot := fun _ => none }

/-- No temporary assigned. -/
abbrev ρ₀ : Cfg.Temps := Cfg.Temps.init

def ci (v : Int) : Expr .cint := .const (BitVec.ofInt 32 v)

/-! ### Expressions -/

/-- `INT_MAX + 1` at `int` has no value (C11 6.5p5); `INT_MAX + 0` is
`INT_MAX`. -/
theorem lc_add_overflow_ub : (Expr.bin .add (ci 2147483647) (ci 1)).eval ctx ρ₀ = none ∧
    (Expr.bin .add (ci 2147483647) (ci 0)).eval ctx ρ₀ = some (.int 2147483647) := by decide

/-- `UINT_MAX + 1u` is `0` (C11 6.2.5p9). -/
theorem lc_unsigned_wraps :
    (Expr.bin (s := false) (w := .b32) .add (.const (BitVec.ofNat 32 4294967295)) (.const 1)).eval
      ctx ρ₀ = some (.int 0) := by decide

/-- The constant with all bits set is `-1` at `int` and `UINT_MAX` at
`unsigned int`. -/
theorem lc_const_signedness :
    (Expr.const (s := true) (w := .b32) (BitVec.allOnes 32)).eval ctx ρ₀ = some (.int (-1)) ∧
    (Expr.const (s := false) (w := .b32) (BitVec.allOnes 32)).eval ctx ρ₀ = some (.int 4294967295) := by
  decide

/-- `(signed char)200` is `-56`, `(unsigned char)-1` is `255` (C11
6.3.1.3; the profile's reduction modulo `2^N`). -/
theorem lc_conv_wraps :
    (Expr.conv (w' := .b8) (s' := true) (ci 200)).eval ctx ρ₀ = some (.int (-56)) ∧
    (Expr.conv (w' := .b8) (s' := false) (ci (-1))).eval ctx ρ₀ = some (.int 255) := by decide

/-- An operator on an indeterminate temporary has no value, but reading
the temporary does (copying is defined). -/
theorem lc_indet_operand_ub :
    (Expr.bin .add (.temp ⟨0⟩) (ci 1)).eval ctx ρ₀ = none ∧
    (Expr.temp (t := .cint) ⟨0⟩).eval ctx ρ₀ = some .undef ∧
    (Expr.bin .add (.temp ⟨0⟩) (ci 1)).eval ctx (ρ₀.set ⟨.cint, ⟨0⟩⟩ (.int 41)) = some (.int 42) := by decide

/-- A shift's count has its own type: `1 << 31u` is `INT_MIN` at `int`
(GCC's two's complement, c17-137), `1u << 31` is `2^31`; a count of 32
is undefined (6.5.7p3), and so is a 64-bit count of `2^32 + 1`, not
narrowed to the left operand's width, while a 64-bit count of 1 shifts
`-1` to -2, and a signed 64-bit count of `-2^32` is undefined, not
narrowed to 0. -/
theorem lc_shift_count_type :
    (Expr.shift .shl (ci 1) (Expr.const (s := false) (w := .b32) 31)).eval ctx ρ₀ = some (.int (-2147483648)) ∧
    (Expr.shift (s := false) (w := .b32) .shl (.const 1) (ci 31)).eval ctx ρ₀ = some (.int 2147483648) ∧
    (Expr.shift (s := false) (w := .b32) .shl (.const 1) (ci 32)).eval ctx ρ₀ = none ∧
    (Expr.shift .shl (ci 1) (Expr.const (s := false) (w := .b64) 4294967297)).eval ctx ρ₀ = none ∧
    (Expr.shift .shl (ci (-1)) (Expr.const (s := false) (w := .b64) 1)).eval ctx ρ₀ = some (.int (-2)) ∧
    (Expr.shift .shl (ci 1) (Expr.const (s := true) (w := .b64) (BitVec.ofInt 64 (-4294967296)))).eval ctx ρ₀ = none := by decide

/-! ### Floating expressions and instructions -/

/-- A `double` constant by its bits. -/
def cd (b : BitVec 64) : Expr (.flt .f64) := .fconst b

/-- A conversion to `int` (`unsigned int`) truncates toward zero, and is
undefined when the truncated value is out of range, or for a NaN
(C11 6.3.1.4p1): `(int)1.75` is 1, `(int)-1.75` is -1, `(unsigned)-0.5`
is 0, `(unsigned)-1.0`, `(int)1e10` and `(int)NaN` have no value. -/
theorem lc_ftoi_truncates :
    (Expr.ftoi (w := .b32) (s := true) (cd 0x3FFC000000000000)).eval ctx ρ₀ = some (.int 1) ∧
    (Expr.ftoi (w := .b32) (s := true) (cd 0xBFFC000000000000)).eval ctx ρ₀ = some (.int (-1)) ∧
    (Expr.ftoi (w := .b32) (s := false) (cd 0xBFE0000000000000)).eval ctx ρ₀ = some (.int 0) ∧
    (Expr.ftoi (w := .b32) (s := false) (cd 0xBFF0000000000000)).eval ctx ρ₀ = none ∧
    (Expr.ftoi (w := .b32) (s := true) (cd 0x4202A05F20000000)).eval ctx ρ₀ = none ∧
    (Expr.ftoi (w := .b32) (s := true) (cd 0x7FF8000000000000)).eval ctx ρ₀ = none := by
  decide +kernel

/-- The range of a conversion to an integer type is the destination's
(C11 6.3.1.4p1: the truncated value must be representable): at `int`,
`2147483647.0` and `-2147483648.0` convert, `2147483648.0` and
`-2147483649.0` do not; at `signed char`, `127.0` and `-128.5` (to -128)
convert, `128.0` does not. -/
theorem lc_ftoi_range :
    (Expr.ftoi (w := .b32) (s := true) (cd 0x41DFFFFFFFC00000)).eval ctx ρ₀ = some (.int 2147483647) ∧
    (Expr.ftoi (w := .b32) (s := true) (cd 0x41E0000000000000)).eval ctx ρ₀ = none ∧
    (Expr.ftoi (w := .b32) (s := true) (cd 0xC1E0000000000000)).eval ctx ρ₀ = some (.int (-2147483648)) ∧
    (Expr.ftoi (w := .b32) (s := true) (cd 0xC1E0000000200000)).eval ctx ρ₀ = none ∧
    (Expr.ftoi (w := .b8) (s := true) (cd 0x405FC00000000000)).eval ctx ρ₀ = some (.int 127) ∧
    (Expr.ftoi (w := .b8) (s := true) (cd 0xC060100000000000)).eval ctx ρ₀ = some (.int (-128)) ∧
    (Expr.ftoi (w := .b8) (s := true) (cd 0x4060000000000000)).eval ctx ρ₀ = none := by
  decide +kernel

/-- From `float`, at `unsigned long`: `0x1.fffffep63f` (the largest
`float` below 2^64) converts, `0x1p64f` does not (C11 6.3.1.4p1). -/
theorem lc_ftoi_f32_u64 :
    (Expr.ftoi (w := .b64) (s := false) (Expr.fconst (f := .f32) 0x5F7FFFFF)).eval ctx ρ₀ =
      some (.int 18446742974197923840) ∧
    (Expr.ftoi (w := .b64) (s := false) (Expr.fconst (f := .f32) 0x5F800000)).eval ctx ρ₀ = none := by
  decide +kernel

/-- Comparisons with a NaN are unordered (C11 7.12.14, IEEE 754 5.11):
`NaN == NaN` and `NaN < NaN` are 0, `NaN != NaN` is 1; `-0.0 == +0.0`
is 1. -/
theorem lc_fcmp_nan :
    (Expr.fcmp .eq (cd 0x7FF8000000000000) (cd 0x7FF8000000000000)).eval ctx ρ₀ = some (.int 0) ∧
    (Expr.fcmp .lt (cd 0x7FF8000000000000) (cd 0x7FF8000000000000)).eval ctx ρ₀ = some (.int 0) ∧
    (Expr.fcmp .ne (cd 0x7FF8000000000000) (cd 0x7FF8000000000000)).eval ctx ρ₀ = some (.int 1) ∧
    (Expr.fcmp .eq (cd 0x8000000000000000) (cd 0)).eval ctx ρ₀ = some (.int 1) := by
  decide +kernel

/-- Unary minus flips the sign bit: `-(+0.0)` is `-0.0` (C11 6.5.3.3p3),
never `0 - x`. A floating value is true when it compares unequal to 0
(6.3.1.2p1, 6.5.3.3p5): `-0.0` is false, a NaN true. -/
theorem lc_fneg_ftruth :
    (Expr.fneg (cd 0)).eval ctx ρ₀ = some (.f64 0x8000000000000000) ∧
    (Expr.ftruth (cd 0x8000000000000000)).eval ctx ρ₀ = some (.int 0) ∧
    (Expr.ftruth (cd 0x7FF8000000000000)).eval ctx ρ₀ = some (.int 1) := by
  decide +kernel

/-- An integer converts exactly when it can (C11 6.3.1.4p2): `(double)3`
is 3.0. An inexact conversion may give either adjacent value, chosen in
an implementation-defined manner; this dialect rounds to nearest, so
`(float)4294967295u` is `0x1p32f`. -/
theorem lc_itof :
    (Expr.itof (f := .f64) (ci 3)).eval ctx ρ₀ = some (.f64 0x4008000000000000) ∧
    (Expr.itof (f := .f32) (Expr.const (s := false) (w := .b32) (BitVec.allOnes 32))).eval ctx ρ₀ =
      some (.f32 0x4F800000) := by
  decide +kernel

/-- The conversion reads the integer with its signedness: the 64 bits
`0x8000000000000000` are `-2^63` signed and `2^63` unsigned (C11
6.3.1.4p2; both exact in `double`). -/
theorem lc_itof_signedness :
    (Expr.itof (f := .f64) (Expr.const (s := true) (w := .b64) 0x8000000000000000)).eval ctx ρ₀ =
      some (.f64 0xC3E0000000000000) ∧
    (Expr.itof (f := .f64) (Expr.const (s := false) (w := .b64) 0x8000000000000000)).eval ctx ρ₀ =
      some (.f64 0x43E0000000000000) := by
  decide +kernel

/-- A floating operation's operand must be of its format: a `float`
temporary read at `double` has no value. -/
theorem lc_flt_format :
    (Expr.ftruth (f := .f64) (.temp ⟨0⟩)).eval ctx (ρ₀.set ⟨.flt .f64, ⟨0⟩⟩ (.f32 0x3F800000)) = none := by
  decide +kernel

/-- `1.0 + 2.0` is `3.0` (`InstrStep.farith`, as `C.FltArith`). -/
theorem lc_farith_add (m : Mem) :
    InstrStep ctx ρ₀ (.farith ⟨0⟩ .add (cd 0x3FF0000000000000) (cd 0x4000000000000000)) m
      (ρ₀.set ⟨.flt .f64, ⟨0⟩⟩ (.f64 0x4008000000000000)) m :=
  .farith rfl rfl (.f64 rfl (by decide +kernel))

/-- `0.0 / 0.0` may give either of two different quiet NaNs, the x86
default NaN `0xFFF8000000000000` and `0x7FF8000000000000`: the block
semantics is the C view's relation, not one machine's result
(`InstrStep.farith`, as `C.FltArith`; C11 F.2.1, FLOATS.md F3). -/
theorem lc_farith_nan_choice (m : Mem) :
    InstrStep ctx ρ₀ (.farith ⟨0⟩ .div (cd 0) (cd 0)) m (ρ₀.set ⟨.flt .f64, ⟨0⟩⟩ (.f64 0xFFF8000000000000)) m ∧
    InstrStep ctx ρ₀ (.farith ⟨0⟩ .div (cd 0) (cd 0)) m (ρ₀.set ⟨.flt .f64, ⟨0⟩⟩ (.f64 0x7FF8000000000000)) m :=
  ⟨.farith rfl rfl (.f64 rfl (by decide +kernel)), .farith rfl rfl (.f64 rfl (by decide +kernel))⟩

/-- `1.0 - 2.0` is `-1.0`: the operands are taken in order
(`InstrStep.farith`, as `C.FltArith`). -/
theorem lc_farith_sub (m : Mem) :
    InstrStep ctx ρ₀ (.farith ⟨0⟩ .sub (cd 0x3FF0000000000000) (cd 0x4000000000000000)) m
      (ρ₀.set ⟨.flt .f64, ⟨0⟩⟩ (.f64 0xBFF0000000000000)) m :=
  .farith rfl rfl (.f64 rfl (by decide +kernel))

/-- `(float)0.1` is `0x3DCCCCCD`: C11 6.3.1.5p1 permits either adjacent
`float` for an inexact demotion, chosen in an implementation-defined
manner; this dialect rounds to nearest (`InstrStep.fconv`, as
`C.FltConv`). -/
theorem lc_fconv_demote (m : Mem) :
    InstrStep ctx ρ₀ (.fconv (f' := .f32) ⟨0⟩ (cd 0x3FB999999999999A)) m
      (ρ₀.set ⟨.flt .f32, ⟨0⟩⟩ (.f32 0x3DCCCCCD)) m :=
  .fconv rfl (.f64f32 (by decide +kernel))

/-- A finite `double` beyond `float`'s range narrows to an infinity:
`(float)1e300` is `+inf`. C11 6.3.1.5p1 leaves it undefined; Annex F
(F.3: IEEE 754's conversion, overflow to infinity under rounding to
nearest) defines it, and the dialect follows Annex F
(`InstrStep.fconv`, as `C.FltConv`). -/
theorem lc_fconv_overflow (m : Mem) :
    InstrStep ctx ρ₀ (.fconv (f' := .f32) ⟨0⟩ (cd 0x7E37E43C8800759C)) m
      (ρ₀.set ⟨.flt .f32, ⟨0⟩⟩ (.f32 0x7F800000)) m :=
  .fconv rfl (.f64f32 (by decide +kernel))

/-- A conversion to the same format copies every bit, a signalling NaN's
payload included. C17 does not require this (6.5.4p6 only removes excess
range and precision); it is the dialect's guarantee (docs/PROFILE.md,
*NaN results*; FLOATS.md F3, F9): `(double)x` of a signalling NaN is that
NaN, not a quieted one (`InstrStep.fconv`, as `C.FltConv`). -/
theorem lc_fconv_same_exact (m : Mem) :
    InstrStep ctx ρ₀ (.fconv (f' := .f64) ⟨0⟩ (cd 0x7FF4000000000001)) m
      (ρ₀.set ⟨.flt .f64, ⟨0⟩⟩ (.f64 0x7FF4000000000001)) m ∧
    ∀ ρ' m', InstrStep ctx ρ₀ (.fconv (f' := .f64) ⟨0⟩ (cd 0x7FF4000000000001)) m ρ' m' →
      ρ' ⟨.flt .f64, ⟨0⟩⟩ = .f64 0x7FF4000000000001 :=
  ⟨.fconv rfl (.f64f64 (by
      unfold IEEEFloat.C.ConvertPermitted IEEEFloat.C.ConvertPermittedBy; simp only [↓reduceDIte]; rfl)),
    fun ρ' m' h => by
      cases h with
      | fconv he hc =>
        cases he
        cases hc with
        | f64f64 hp =>
          unfold IEEEFloat.C.ConvertPermitted IEEEFloat.C.ConvertPermittedBy at hp
          simp only [↓reduceDIte] at hp
          subst hp
          simp [Cfg.Temps.set]⟩

/-! ### Instructions -/

/-- `int`, `const int`. -/
def intQ : LeanCFrontend.Ast.QualType := .mk (.int .int) {} none
def cintQ : LeanCFrontend.Ast.QualType := .mk (.int .int) { const := true } none

/-- A live, unrevealed 16-byte object (an `int[4]`), block 0, aligned to
4. -/
def arr : Block :=
  { size := 16, align := 4, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := 0, died := none, kind := .object true, owner := .unit,
    ty := ({} : ObjTables).declTy 0 (.mk (.array intQ (.fixed 4)) {} none) }

def memArr : Mem := { blocks := fun b => if b = 0 then some arr else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- A block declared of a type with no volatile qualifier and no
structure or union, as `arr`'s `int[4]`, has no volatile bit. -/
theorem declTy_noVol {blk : Block} {t : LeanCFrontend.Ast.QualType} (h : blk.ty = ({} : ObjTables).declTy 0 t)
    (j k : Nat) (hv : hasVolatile t = false := by decide) (ht : topComps t = [] := by decide) :
    ¬ blk.VolatileAt j k :=
  TyNoVol.block (VolFree.tyNoVol_noComp hv ht) h j k

/-- Slot 0 is block 0. -/
def ctxArr : Cfg.Ctx := { sym := fun _ => none, slot := fun s => if s = 0 then some 0 else none }

/-- Temporary 1 holds `&a[1]`. -/
abbrev ρ₁ : Cfg.Temps := ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 4 .whole))

def off (v : Int) : Expr .offset := .const (BitVec.ofInt 64 v)

/-- `&a[0] + 2` on `int a[4]` is `a + 8` (C11 6.5.6p8: scaled by the
element size). -/
theorem lc_ptrAdd_scaled :
    InstrStep ctxArr ρ₀ (.ptrAdd ⟨1⟩ (.slot 0) (off 2) 4 none) memArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 8 .whole))) memArr := by
  have h := InstrStep.ptrAdd (X := ctxArr) (ρ := ρ₀) (x := ⟨1⟩) (p := .slot 0) (k := off 2) (scale := 4) (whole := none)
    (m := memArr) (q := .blk 0 0 .whole) (n := 2) (q' := .blk 0 8 .whole) (by decide) (by decide) (fun _ h => by cases h)
    (.blk (blk := arr) (by simp [memArr]) rfl rfl (by decide) (by decide) (by decide))
  exact h

/-- Block 1 of `memAmb`: a live, unrevealed `int`. -/
def arrInt : Block := { arr with size := 4, ty := ({} : ObjTables).declTy 0 intQ }

/-- Block 0 of 16 bytes and block 1 of 4 (an `int`) just after it, and temporary 1
holding a pointer ambiguous between them (one past block 0, or the start
of block 1). -/

def memAmb : Mem :=
  { blocks := fun b => if b = 0 then some arr else if b = 1 then some arrInt else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

abbrev ρAmb : Cfg.Temps := ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.amb 0 1 0 .whole))

/-- The `ptrAdd` of a member at offset 0 of a 16-byte structure
(`whole = some 16`) through the ambiguous pointer has no step, as
`Red.member` has none: no whole structure fits from it in either block,
although the offset 0 itself does. -/
theorem lc_ptrAdd_member_small :
    ¬ ∃ ρ' m', InstrStep ctxArr ρAmb (.ptrAdd ⟨2⟩ (.temp ⟨1⟩) (off 0) 1 (some 16)) memAmb ρ' m' := by
  rintro ⟨ρ', m', h⟩
  cases h with
  | ptrAdd hp _ hw _ =>
    have e : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr ρAmb = some (.ptr (.amb 0 1 0 .whole)) := by decide
    rw [e] at hp; cases hp
    obtain ⟨-, ⟨q, hq⟩, -⟩ := hw 16 rfl
    have hn : memAmb.norm (.amb 0 1 0 .whole) = .amb 0 1 0 .whole := by simp [Mem.norm, Mem.choiceOf, memAmb, Mem.aliveB, arr, arrInt]
    rw [hn] at hq
    cases hq with
    | ambUp hb _ _ h₂ => simp [memAmb] at hb; subst hb; simp [arrInt] at h₂
    | ambDown _ _ h₁ => simp at h₁

/-- Two adjacent blocks of 16 bytes, and temporary 1 ambiguous between
them. -/
def memAmb2 : Mem :=
  { blocks := fun b => if b = 0 ∨ b = 1 then some arr else none, next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- A member `ptrAdd` with a negative offset has no step, even where the
whole object fits after the pointer and the offset fits before it: the
result and the commitment would be in different blocks. -/
theorem lc_ptrAdd_member_negative :
    ¬ ∃ ρ' m', InstrStep ctxArr ρAmb (.ptrAdd ⟨2⟩ (.temp ⟨1⟩) (off (-1)) 1 (some 16)) memAmb2 ρ' m' := by
  rintro ⟨ρ', m', h⟩
  cases h with
  | ptrAdd _ hk hw _ =>
    have e : (off (-1)).eval ctxArr ρAmb = some (.int (-1)) := by decide
    rw [e] at hk; cases hk
    exact absurd (hw 16 rfl).2.2.1 (by decide)

/-- Through the ambiguous pointer between two 16-byte blocks, the member
`ptrAdd` at offset 0 of a 16-byte structure commits it to the block after
it, as `Red.member` does; a plain `+ 0` leaves it unresolved. -/
theorem lc_ptrAdd_member_commits :
    InstrStep ctxArr ρAmb (.ptrAdd ⟨2⟩ (.temp ⟨1⟩) (off 0) 1 (some 16)) memAmb2
      (ρAmb.set ⟨.ptr, ⟨2⟩⟩ (.ptr (.amb 0 1 0 .whole))) (memAmb2.commitAdd (.amb 0 1 0 .whole) 16) ∧
    (memAmb2.commitAdd (.amb 0 1 0 .whole) 16).ambChoice 0 = some true ∧
    InstrStep ctxArr ρAmb (.ptrAdd ⟨2⟩ (.temp ⟨1⟩) (off 0) 1 none) memAmb2
      (ρAmb.set ⟨.ptr, ⟨2⟩⟩ (.ptr (.amb 0 1 0 .whole))) memAmb2 := by
  have hn : memAmb2.norm (.amb 0 1 0 .whole) = .amb 0 1 0 .whole := by simp [Mem.norm, Mem.choiceOf, memAmb2, Mem.aliveB, arr]
  have hz : memAmb2.PtrAdd (memAmb2.norm (.amb 0 1 0 .whole)) (0 * (1 : Nat)) (.amb 0 1 0 .whole) := by
    rw [hn]; exact .ambZero ⟨arr, by simp [memAmb2], rfl⟩
  have hp : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr ρAmb = some (.ptr (.amb 0 1 0 .whole)) := by decide
  have hk : (off 0).eval ctxArr ρAmb = some (.int 0) := by decide
  refine ⟨?_, by simp [Mem.commitAdd, Mem.commit, Mem.choiceOf, memAmb2], ?_⟩
  · have h := InstrStep.ptrAdd (x := ⟨2⟩) (whole := some 16) hp hk
      (fun sz h => by
        cases h
        exact ⟨by decide, ⟨_, by rw [hn]; exact .ambUp (blk := arr) (by simp [memAmb2]) rfl (by decide) (by decide)⟩,
          by decide, by decide⟩) hz
    exact h
  · have h := InstrStep.ptrAdd (x := ⟨2⟩) (whole := none) hp hk (fun _ h => by cases h) hz
    simpa [ptrAddCommit, Mem.commitAdd] using h

/-- A live, revealed, exposed 16-byte object at `a`. -/
def blkAt (a : Nat) : Block := { arr with addr := some a, exposed := true }

/-- A synthetic fixture: three adjacent exposed objects, blocks 0, 1 and 2
at `0x100`, `0x110` and `0x120`, with the counter, representatives and
choices installed directly, standing for four issued identifiers
(`ambNext = 4`): 0 and 1 at the boundary of blocks 0 and 1, 2 and 3 at
that of 1 and 2, with 3 linked to 2; `ch` supplies the choice entries
(it may put one under a nonrepresentative, which no link-and-commit
history leaves). -/
def irM (ch : Nat → Option Bool) : Mem :=
  { blocks := fun b => if b = 0 then some (blkAt 0x100) else if b = 1 then some (blkAt 0x110)
      else if b = 2 then some (blkAt 0x120) else none,
    next := 3, clock := 3, retMasks := [], handoffViews := [], ambNext := 4, ambChoice := ch, vaSlots := fun _ _ => none,
    ambRep := fun k => if k = 3 then 2 else k, vaLive := fun _ _ => false }

/-- Temporaries 1, 2, 4 and 5 holding `.amb 0 1 0 .whole`, `.amb 0 1 1 .whole`,
`.amb 1 2 2 .whole` and `.amb 1 2 3 .whole`. -/
abbrev ρI : Cfg.Temps :=
  ((ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.amb 0 1 0 .whole))).set ⟨.ptr, ⟨2⟩⟩ (.ptr (.amb 0 1 1 .whole))
    |>.set ⟨.ptr, ⟨4⟩⟩ (.ptr (.amb 1 2 2 .whole))).set ⟨.ptr, ⟨5⟩⟩ (.ptr (.amb 1 2 3 .whole))

theorem ρI_eval :
    (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr ρI = some (.ptr (.amb 0 1 0 .whole)) ∧
      (Expr.temp (t := .ptr) ⟨2⟩).eval ctxArr ρI = some (.ptr (.amb 0 1 1 .whole)) ∧
      (Expr.temp (t := .ptr) ⟨4⟩).eval ctxArr ρI = some (.ptr (.amb 1 2 2 .whole)) ∧
      (Expr.temp (t := .ptr) ⟨5⟩).eval ctxArr ρI = some (.ptr (.amb 1 2 3 .whole)) := by decide

theorem irM_live (ch : Nat → Option Bool) (b : BlockId) (hb : b = 0 ∨ b = 1 ∨ b = 2) : (irM ch).isLiveObject b := by
  rcases hb with rfl | rfl | rfl <;> exact ⟨_, rfl, rfl, rfl⟩

/-- **`ptrCmp` and `ptrDiff` (`InstrStep.ptrRel`, `InstrStep.ptrDiff`) on two distinct ambiguities with the same
candidates** (`Mem.SameObj.ambLink`, as `Red.ptrRel` and `Red.ptrDiff`):
witnessed steps with `<` 0, `<=` 1 and the difference 0, each of whose
memories links the two identifiers, so a later choice through either is read through the
other: the upper through 1 is read through 0, the lower through 0 through
1. -/
theorem lc_amb_link :
    InstrStep ctxArr ρI (.ptrCmp ⟨3⟩ .lt (.temp ⟨1⟩) (.temp ⟨2⟩)) (irM fun _ => none)
      (ρI.set ⟨.cint, ⟨3⟩⟩ (.int 0)) ((irM fun _ => none).link 0 1) ∧
    InstrStep ctxArr ρI (.ptrCmp ⟨3⟩ .le (.temp ⟨1⟩) (.temp ⟨2⟩)) (irM fun _ => none)
      (ρI.set ⟨.cint, ⟨3⟩⟩ (.int 1)) ((irM fun _ => none).link 0 1) ∧
    InstrStep ctxArr ρI (.ptrDiff ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨2⟩) 4) (irM fun _ => none)
      (ρI.set ⟨.offset, ⟨3⟩⟩ (.int 0)) ((irM fun _ => none).link 0 1) ∧
    (((irM fun _ => none).link 0 1).commit (.amb 0 1 1 .whole) true).choiceOf 0 = some true ∧
    (((irM fun _ => none).link 0 1).commit (.amb 0 1 0 .whole) false).choiceOf 1 = some false := by
  have hs : (irM fun _ => none).SameObj ((irM fun _ => none).norm (.amb 0 1 0 .whole)) ((irM fun _ => none).norm (.amb 0 1 1 .whole))
      ((irM fun _ => none).link 0 1) 1 0 0 := by
    have h0 : (irM fun _ => none).norm (.amb 0 1 0 .whole) = .amb 0 1 0 .whole := by
      simp [Mem.norm, Mem.choiceOf, irM, Mem.aliveB, blkAt, arr]
    have h1 : (irM fun _ => none).norm (.amb 0 1 1 .whole) = .amb 0 1 1 .whole := by
      simp [Mem.norm, Mem.choiceOf, irM, Mem.aliveB, blkAt, arr]
    rw [h0, h1]; exact .ambLink (by decide) rfl rfl (irM_live _ 1 (by simp))
  refine ⟨.ptrRel (o₁ := 0) (o₂ := 0) (by decide) ρI_eval.1 ρI_eval.2.1 hs,
    .ptrRel (o₁ := 0) (o₂ := 0) (by decide) ρI_eval.1 ρI_eval.2.1 hs,
    .ptrDiff (o₁ := 0) (o₂ := 0) ρI_eval.1 ρI_eval.2.1 hs (by decide) (by decide) (by decide),
    by simp [Mem.link, Mem.commit, Mem.choiceOf, irM], by simp [Mem.link, Mem.commit, Mem.choiceOf, irM]⟩

/-- **The crossed rule in IR**: the start of block 1 (`.amb 0 1 0 .whole`) minus
one past it (`.amb 1 2 2 .whole`, linked to 3) is `-4` elements of 4 bytes, and
the step commits both classes to block 1, the alias 3 included
(`Mem.SameObj.ambUpLow`). -/
theorem lc_amb_crossed :
    InstrStep ctxArr ρI (.ptrDiff ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨4⟩) 4) (irM fun _ => none)
      (ρI.set ⟨.offset, ⟨3⟩⟩ (.int (-4)))
      (((irM fun _ => none).commit (.amb 0 1 0 .whole) true).commit (.amb 1 2 2 .whole) false) ∧
    (((irM fun _ => none).commit (.amb 0 1 0 .whole) true).commit (.amb 1 2 2 .whole) false).choiceOf 0 = some true ∧
    (((irM fun _ => none).commit (.amb 0 1 0 .whole) true).commit (.amb 1 2 2 .whole) false).choiceOf 2 = some false ∧
    (((irM fun _ => none).commit (.amb 0 1 0 .whole) true).commit (.amb 1 2 2 .whole) false).choiceOf 3 = some false := by
  have h0 : (irM fun _ => none).norm (.amb 0 1 0 .whole) = .amb 0 1 0 .whole := by
    simp [Mem.norm, Mem.choiceOf, irM, Mem.aliveB, blkAt, arr]
  have h4 : (irM fun _ => none).norm (.amb 1 2 2 .whole) = .amb 1 2 2 .whole := by
    simp [Mem.norm, Mem.choiceOf, irM, Mem.aliveB, blkAt, arr]
  have hs : (irM fun _ => none).SameObj ((irM fun _ => none).norm (.amb 0 1 0 .whole)) ((irM fun _ => none).norm (.amb 1 2 2 .whole))
      (((irM fun _ => none).commit (.amb 0 1 0 .whole) true).commit (.amb 1 2 2 .whole) false) 1 0 16 := by
    rw [h0, h4]; exact .ambUpLow (by decide) rfl rfl (by decide) (irM_live _ 1 (by simp))
  refine ⟨.ptrDiff (o₁ := 0) (o₂ := 16) ρI_eval.1 ρI_eval.2.2.1 hs (by decide) (by decide) (by decide), ?_, ?_, ?_⟩ <;>
    simp [Mem.commit, Mem.choiceOf, irM]

/-- **The crossed rule in IR, relational**: witnessed steps with the start
of block 1 `<` one past it 1, and 0 in the other order, each witness's
memory committing both classes to block 1 (`ambUpLow`, `ambLowUp`). -/
theorem lc_amb_crossed_rel :
    InstrStep ctxArr ρI (.ptrCmp ⟨3⟩ .lt (.temp ⟨1⟩) (.temp ⟨4⟩)) (irM fun _ => none)
      (ρI.set ⟨.cint, ⟨3⟩⟩ (.int 1))
      (((irM fun _ => none).commit (.amb 0 1 0 .whole) true).commit (.amb 1 2 2 .whole) false) ∧
    InstrStep ctxArr ρI (.ptrCmp ⟨3⟩ .lt (.temp ⟨4⟩) (.temp ⟨1⟩)) (irM fun _ => none)
      (ρI.set ⟨.cint, ⟨3⟩⟩ (.int 0))
      (((irM fun _ => none).commit (.amb 1 2 2 .whole) false).commit (.amb 0 1 0 .whole) true) ∧
    (((irM fun _ => none).commit (.amb 1 2 2 .whole) false).commit (.amb 0 1 0 .whole) true).choiceOf 0 = some true ∧
    (((irM fun _ => none).commit (.amb 1 2 2 .whole) false).commit (.amb 0 1 0 .whole) true).choiceOf 3 = some false := by
  have h0 : (irM fun _ => none).norm (.amb 0 1 0 .whole) = .amb 0 1 0 .whole := by
    simp [Mem.norm, Mem.choiceOf, irM, Mem.aliveB, blkAt, arr]
  have h4 : (irM fun _ => none).norm (.amb 1 2 2 .whole) = .amb 1 2 2 .whole := by
    simp [Mem.norm, Mem.choiceOf, irM, Mem.aliveB, blkAt, arr]
  refine ⟨.ptrRel (o₁ := 0) (o₂ := 16) (by decide) ρI_eval.1 ρI_eval.2.2.1
      (by rw [h0, h4]; exact .ambUpLow (by decide) rfl rfl (by decide) (irM_live _ 1 (by simp))),
    .ptrRel (o₁ := 16) (o₂ := 0) (by decide) ρI_eval.2.2.1 ρI_eval.1
      (by rw [h0, h4]; exact .ambLowUp (by decide) rfl rfl (by decide) (irM_live _ 1 (by simp))), ?_, ?_⟩ <;>
    simp [Mem.commit, Mem.choiceOf, irM]

/-- **Committed apart, in IR**: identifiers 0 and 1, same candidates,
unlinked, 0 committed to block 1 and 1 to block 0: `<` and the difference
have no step. -/
theorem lc_amb_apart (ρ' : Cfg.Temps) (m' : Mem) :
    ¬ InstrStep ctxArr ρI (.ptrCmp ⟨3⟩ .lt (.temp ⟨1⟩) (.temp ⟨2⟩))
      (irM fun k => if k = 0 then some true else if k = 1 then some false else none) ρ' m' ∧
    ¬ InstrStep ctxArr ρI (.ptrDiff ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨2⟩) 4)
      (irM fun k => if k = 0 then some true else if k = 1 then some false else none) ρ' m' := by
  constructor <;> intro h
  · cases h with
    | ptrEq ho => simp at ho
    | ptrRel _ hp hq hs =>
      rw [ρI_eval.1] at hp; rw [ρI_eval.2.1] at hq; cases hp; cases hq
      simp [Mem.norm, Mem.choiceOf, Mem.blockSize, irM, blkAt, arr] at hs
      cases hs
  · cases h with
    | ptrDiff hp hq hs =>
      rw [ρI_eval.1] at hp; rw [ρI_eval.2.1] at hq; cases hp; cases hq
      simp [Mem.norm, Mem.choiceOf, Mem.blockSize, irM, blkAt, arr] at hs
      cases hs

/-- **Aliases already committed, in IR**: with the class of 2 and 3
committed to block 1 (one past it), `.amb 0 1 0 .whole < .amb 1 2 3 .whole` is 1 and
commits 0 to block 1; committed to block 2, the pair has no step. -/
theorem lc_amb_alias :
    InstrStep ctxArr ρI (.ptrCmp ⟨3⟩ .lt (.temp ⟨1⟩) (.temp ⟨5⟩)) (irM fun k => if k = 2 then some false else none)
      (ρI.set ⟨.cint, ⟨3⟩⟩ (.int 1)) ((irM fun k => if k = 2 then some false else none).commit (.amb 0 1 0 .whole) true) ∧
    ¬ ∃ ρ' m', InstrStep ctxArr ρI (.ptrCmp ⟨3⟩ .lt (.temp ⟨1⟩) (.temp ⟨5⟩))
      (irM fun k => if k = 2 then some true else none) ρ' m' := by
  constructor
  · have h0 : (irM fun k => if k = 2 then some false else none).norm (.amb 0 1 0 .whole) = .amb 0 1 0 .whole := by
      simp [Mem.norm, Mem.choiceOf, irM, Mem.aliveB, blkAt, arr]
    have h5 : (irM fun k => if k = 2 then some false else none).norm (.amb 1 2 3 .whole) = .blk 1 16 .whole := by
      simp [Mem.norm, Mem.choiceOf, Mem.blockSize, irM, blkAt, arr]
    exact .ptrRel (o₁ := 0) (o₂ := 16) (by decide) ρI_eval.1 ρI_eval.2.2.2
      (by rw [h0, h5]; exact .ambSecond (irM_live _ 1 (by simp)))
  · rintro ⟨ρ', m', h⟩
    cases h with
    | ptrEq ho => simp at ho
    | ptrRel _ hp hq hs =>
      rw [ρI_eval.1] at hp; rw [ρI_eval.2.2.2] at hq; cases hp; cases hq
      simp [Mem.norm, Mem.choiceOf, irM, Mem.aliveB, blkAt, arr] at hs
      cases hs

/-- `irM` with block 0 read-only: `.amb 0 1 0 .whole` is a valid destination of
an empty copy only at the start of block 1. -/
def blkRO : Block := { blkAt 0x100 with kind := .object false }

abbrev irZ : Mem :=
  { irM (fun _ => none) with
    blocks := (fun b => if b = 0 then some blkRO else (irM fun _ => none).blocks b) }

/-- **`copyZero` takes the pick `Red.memcpyZero` takes**, in every step:
`*p := *p` for 0 bytes with `p` the ambiguity `.amb 0 1 0 .whole` between the
read-only block 0 and the writable block 1 records the upper choice for
the destination (`Mem.ZeroPick.hi`), and the rule's premises normalise
the source after it (`InstrStep.copyZero`); the theorem shows that the
copy steps and that every step records exactly the upper choice. -/
theorem lc_copyZero_pick :
    InstrStep ctxArr ρI (.copy (.temp ⟨1⟩) (.temp ⟨1⟩) 0 []) irZ ρI (irZ.commit (.amb 0 1 0 .whole) true) ∧
      ∀ ρ' m', InstrStep ctxArr ρI (.copy (.temp ⟨1⟩) (.temp ⟨1⟩) 0 []) irZ ρ' m' →
        m' = irZ.commit (.amb 0 1 0 .whole) true := by
  have hn : irZ.norm (.amb 0 1 0 .whole) = .amb 0 1 0 .whole := by
    simp [Mem.norm, Mem.choiceOf, irM, Mem.aliveB, blkAt, blkRO, arr]
  have h1 : (irZ.commit (.amb 0 1 0 .whole) true).norm (.amb 0 1 0 .whole) = .blk 1 0 .whole := by
    simp [Mem.norm, Mem.commit, Mem.choiceOf, irM]
  have bad : ¬ Mem.ZeroDst irZ (.amb 0 1 0 .whole) 0 := fun ⟨_, _, hb, hw⟩ => by
    simp at hb; subst hb; simp [blkRO, Block.isWritable] at hw
  have ok : Mem.ZeroDst irZ (.amb 0 1 0 .whole) 1 := ⟨.ambHi rfl rfl rfl, _, rfl, by zero_dst⟩
  refine ⟨.copyZero ρI_eval.1 ρI_eval.1 (by rw [hn]; exact .hi bad ok)
    (by rw [h1]; exact .blk (.blk rfl rfl rfl (by decide))), fun ρ' m' h => ?_⟩
  cases h with
  | copy hpos => exact absurd hpos (by decide)
  | copyZero hd hs hZd hZs =>
    rw [ρI_eval.1] at hd hs; cases hd; cases hs
    rw [hn] at hZd
    cases hZd with
    | both h₁ => exact absurd h₁ bad
    | lo h₁ => exact absurd h₁ bad
    | hi => rw [h1] at hZs; cases hZs; rfl

/-- `irM` with block 1 read-only: `.amb 0 1 0 .whole` is a valid destination of
an empty copy only just past block 0. -/
abbrev irZlo : Mem :=
  { irM (fun _ => none) with
    blocks := (fun b => if b = 1 then some { blkAt 0x110 with kind := .object false } else (irM fun _ => none).blocks b) }

/-- **`copyZero` takes the lower pick too**, in every step: `*p := *p`
for 0 bytes with `p` the ambiguity `.amb 0 1 0 .whole` between the writable
block 0 and the read-only block 1 records the lower choice for the
destination (`Mem.ZeroPick.lo`), and the source, normalised after it, is
just past block 0, a valid source under the model's one-past reading
(`memcpy_zero_same_amb_lo`). -/
theorem lc_copyZero_pick_lo :
    InstrStep ctxArr ρI (.copy (.temp ⟨1⟩) (.temp ⟨1⟩) 0 []) irZlo ρI (irZlo.commit (.amb 0 1 0 .whole) false) ∧
      ∀ ρ' m', InstrStep ctxArr ρI (.copy (.temp ⟨1⟩) (.temp ⟨1⟩) 0 []) irZlo ρ' m' →
        m' = irZlo.commit (.amb 0 1 0 .whole) false := by
  have hn : irZlo.norm (.amb 0 1 0 .whole) = .amb 0 1 0 .whole := by
    simp [Mem.norm, Mem.choiceOf, irM, Mem.aliveB, blkAt, arr]
  have h1 : (irZlo.commit (.amb 0 1 0 .whole) false).norm (.amb 0 1 0 .whole) = .blk 0 16 .whole := by
    simp [Mem.norm, Mem.commit, Mem.choiceOf, Mem.blockSize, irM, blkAt, arr]
  have bad : ¬ Mem.ZeroDst irZlo (.amb 0 1 0 .whole) 1 := fun ⟨_, _, hb, hw⟩ => by
    simp at hb; subst hb; simp [Block.isWritable] at hw
  have ok : Mem.ZeroDst irZlo (.amb 0 1 0 .whole) 0 := ⟨.ambLo rfl rfl rfl, _, rfl, by zero_dst⟩
  refine ⟨.copyZero ρI_eval.1 ρI_eval.1 (by rw [hn]; exact .lo ok bad)
    (by rw [h1]; exact .blk (.blk (blk := blkAt 0x100) rfl rfl rfl (by decide))), fun ρ' m' h => ?_⟩
  cases h with
  | copy hpos => exact absurd hpos (by decide)
  | copyZero hd hs hZd hZs =>
    rw [ρI_eval.1] at hd hs; cases hd; cases hs
    rw [hn] at hZd
    cases hZd with
    | both _ h₂ => exact absurd h₂ bad
    | lo => rw [h1] at hZs; cases hZs; rfl
    | hi h _ => exact absurd ok h

/-- **`copyZero`'s source needs no writability**, in every step: `*q :=
*p` for 0 bytes with the destination `q` the ambiguity `.amb 1 2 2 .whole`
between the writable blocks 1 and 2 and the source `p` the ambiguity
`.amb 0 1 0 .whole` between the read-only block 0 and the writable block 1:
both are valid under both candidates, so neither is picked and the
memory is unchanged (`Red.memcpyZero`, `memcpy_zero_src_keeps_amb`). -/
theorem lc_copyZero_src_keeps :
    InstrStep ctxArr ρI (.copy (.temp ⟨4⟩) (.temp ⟨1⟩) 0 []) irZ ρI irZ ∧
      ∀ ρ' m', InstrStep ctxArr ρI (.copy (.temp ⟨4⟩) (.temp ⟨1⟩) 0 []) irZ ρ' m' → m' = irZ := by
  have hn : irZ.norm (.amb 0 1 0 .whole) = .amb 0 1 0 .whole := by
    simp [Mem.norm, Mem.choiceOf, irM, Mem.aliveB, blkAt, blkRO, arr]
  have h4 : irZ.norm (.amb 1 2 2 .whole) = .amb 1 2 2 .whole := by
    simp [Mem.norm, Mem.choiceOf, irM, Mem.aliveB, blkAt, arr]
  have d1 : Mem.ZeroDst irZ (.amb 1 2 2 .whole) 1 := ⟨.ambLo rfl rfl rfl, _, rfl, by zero_dst⟩
  have d2 : Mem.ZeroDst irZ (.amb 1 2 2 .whole) 2 := ⟨.ambHi rfl rfl rfl, _, rfl, by zero_dst⟩
  have s0 : Mem.ZeroArg irZ (.amb 0 1 0 .whole) 0 := .ambLo rfl rfl rfl
  have s1 : Mem.ZeroArg irZ (.amb 0 1 0 .whole) 1 := .ambHi rfl rfl rfl
  refine ⟨.copyZero ρI_eval.2.2.1 ρI_eval.1 (by rw [h4]; exact .both (b := 1) d1 d2 (.inl rfl))
    (by rw [hn]; exact .both (b := 0) s0 s1 (.inl rfl)), fun ρ' m' h => ?_⟩
  cases h with
  | copy hpos => exact absurd hpos (by decide)
  | copyZero hd hs hZd hZs =>
    rw [ρI_eval.2.2.1] at hd; rw [ρI_eval.1] at hs; cases hd; cases hs
    rw [h4] at hZd
    cases hZd with
    | both =>
      rw [hn] at hZs
      cases hZs with
      | both => rfl
      | lo _ h => exact absurd s1 h
      | hi h _ => exact absurd s0 h
    | lo _ h => exact absurd d2 h
    | hi h _ => exact absurd d1 h

/-- `irZ` with block 1 read-only too: only block 2 is writable. -/
abbrev irZ2 : Mem :=
  { irZ with blocks := (fun b => if b = 1 then some { blkAt 0x110 with kind := .object false } else irZ.blocks b) }

/-- **`copyZero` takes a source whose candidates are both read-only**,
in every step: `*q := *p` for 0 bytes with the destination `q`
`.amb 1 2 2 .whole` (valid only at the start of the writable block 2, so its
upper choice is recorded) and the source `p` `.amb 0 1 0 .whole` between the
read-only blocks 0 and 1, valid under both and left unpicked
(`memcpy_zero_src_keeps_amb` for a C step, `memcpy_zero_src_two_ro` for
every step). -/
theorem lc_copyZero_src_readonly :
    InstrStep ctxArr ρI (.copy (.temp ⟨4⟩) (.temp ⟨1⟩) 0 []) irZ2 ρI (irZ2.commit (.amb 1 2 2 .whole) true) ∧
      ∀ ρ' m', InstrStep ctxArr ρI (.copy (.temp ⟨4⟩) (.temp ⟨1⟩) 0 []) irZ2 ρ' m' →
        m' = irZ2.commit (.amb 1 2 2 .whole) true := by
  have h4 : irZ2.norm (.amb 1 2 2 .whole) = .amb 1 2 2 .whole := by
    simp [Mem.norm, Mem.choiceOf, irM, Mem.aliveB, blkAt, blkRO, arr]
  have hn : (irZ2.commit (.amb 1 2 2 .whole) true).norm (.amb 0 1 0 .whole) = .amb 0 1 0 .whole := by
    simp [Mem.norm, Mem.commit, Mem.choiceOf, irM, Mem.aliveB, blkAt, blkRO, arr]
  have bad : ¬ Mem.ZeroDst irZ2 (.amb 1 2 2 .whole) 1 := fun ⟨_, _, hb, hw⟩ => by
    simp at hb; subst hb; simp [Block.isWritable] at hw
  have ok : Mem.ZeroDst irZ2 (.amb 1 2 2 .whole) 2 := ⟨.ambHi rfl rfl rfl, _, rfl, by zero_dst⟩
  have s0 : Mem.ZeroArg (irZ2.commit (.amb 1 2 2 .whole) true) (.amb 0 1 0 .whole) 0 := .ambLo rfl rfl rfl
  have s1 : Mem.ZeroArg (irZ2.commit (.amb 1 2 2 .whole) true) (.amb 0 1 0 .whole) 1 := .ambHi rfl rfl rfl
  refine ⟨.copyZero ρI_eval.2.2.1 ρI_eval.1 (by rw [h4]; exact .hi bad ok)
    (by rw [hn]; exact .both (b := 0) s0 s1 (.inl rfl)), fun ρ' m' h => ?_⟩
  cases h with
  | copy hpos => exact absurd hpos (by decide)
  | copyZero hd hs hZd hZs =>
    rw [ρI_eval.2.2.1] at hd; rw [ρI_eval.1] at hs; cases hd; cases hs
    rw [h4] at hZd
    cases hZd with
    | both h₁ => exact absurd h₁ bad
    | lo h₁ => exact absurd h₁ bad
    | hi =>
      rw [hn] at hZs
      cases hZs with
      | both => rfl
      | lo _ h => exact absurd s1 h
      | hi h _ => exact absurd s0 h

/-- A member `ptrAdd` with an offset beyond the structure has no step,
although the block it is in is large enough: the member is in the
structure (`Red.member`). -/
theorem lc_ptrAdd_member_beyond :
    ¬ ∃ ρ' m', InstrStep ctxArr ρ₁ (.ptrAdd ⟨2⟩ (.temp ⟨1⟩) (off 8) 1 (some 4)) memArr ρ' m' := by
  rintro ⟨ρ', m', h⟩
  cases h with
  | ptrAdd _ hk hw _ =>
    have e : (off 8).eval ctxArr ρ₁ = some (.int 8) := by decide
    rw [e] at hk; cases hk
    exact absurd (hw 4 rfl).2.2.2 (by decide)

/-- A pointer one past the end of block 0 (temporary 1): plus 0 has a
step as plain arithmetic, but none as the address of a member of a
16-byte structure, which does not fit there. -/
abbrev ρPast : Cfg.Temps := ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 16 .whole))

theorem lc_ptrAdd_member_one_past :
    InstrStep ctxArr ρPast (.ptrAdd ⟨2⟩ (.temp ⟨1⟩) (off 0) 1 none) memArr
      (ρPast.set ⟨.ptr, ⟨2⟩⟩ (.ptr (.blk 0 16 .whole))) memArr ∧
    ¬ ∃ ρ' m', InstrStep ctxArr ρPast (.ptrAdd ⟨2⟩ (.temp ⟨1⟩) (off 0) 1 (some 16)) memArr ρ' m' := by
  refine ⟨?_, ?_⟩
  · have h := InstrStep.ptrAdd (X := ctxArr) (ρ := ρPast) (x := ⟨2⟩) (p := .temp ⟨1⟩) (k := off 0) (scale := 1)
      (whole := none) (m := memArr) (q := .blk 0 16 .whole) (n := 0) (q' := .blk 0 16 .whole) (by decide) (by decide)
      (fun _ h => by cases h) (.blk (blk := arr) (by simp [memArr]) rfl rfl (by decide) (by decide) (by decide))
    exact h
  · rintro ⟨ρ', m', h⟩
    cases h with
    | ptrAdd hp _ hw _ =>
      have e : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr ρPast = some (.ptr (.blk 0 16 .whole)) := by decide
      rw [e] at hp; cases hp
      obtain ⟨-, ⟨q, hq⟩, -⟩ := hw 16 rfl
      cases hq with
      | blk hb _ _ _ _ h₂ => simp [memArr] at hb; subst hb; simp [arr] at h₂

/-- A member hint of size 0 has no step (the lowering gives none for a
structure of size 0, `memberWhole`). -/
theorem lc_ptrAdd_member_zero_size :
    ¬ ∃ ρ' m', InstrStep ctxArr ρPast (.ptrAdd ⟨2⟩ (.temp ⟨1⟩) (off 0) 1 (some 0)) memArr ρ' m' := by
  rintro ⟨ρ', m', h⟩
  cases h with
  | ptrAdd _ _ hw _ => exact absurd (hw 0 rfl).1 (by decide)

/-- The ambiguous pointer of `memAmb2` already committed to the block
before it (one past its end). -/
def memAmb2Lo : Mem := memAmb2.commit (.amb 0 1 0 .whole) false

/-- Once committed to the earlier block, the ambiguous pointer is one
past its end, and a member `ptrAdd` at offset 0 has no step, although a
whole structure would fit in the later block: the check is of the
pointer as memory resolves it (`Mem.norm`), and does not reopen the
choice. -/
theorem lc_ptrAdd_member_committed_lo :
    ¬ ∃ ρ' m', InstrStep ctxArr ρAmb (.ptrAdd ⟨2⟩ (.temp ⟨1⟩) (off 0) 1 (some 16)) memAmb2Lo ρ' m' := by
  rintro ⟨ρ', m', h⟩
  cases h with
  | ptrAdd hp _ hw _ =>
    have e : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr ρAmb = some (.ptr (.amb 0 1 0 .whole)) := by decide
    rw [e] at hp; cases hp
    obtain ⟨-, ⟨q, hq⟩, -⟩ := hw 16 rfl
    have hn : memAmb2Lo.norm (.amb 0 1 0 .whole) = .blk 0 16 .whole := by
      simp [Mem.norm, Mem.choiceOf, memAmb2Lo, Mem.commit, memAmb2, Mem.blockSize, arr]
    rw [hn] at hq
    cases hq with
    | blk hb _ _ _ _ h₂ => simp [memAmb2Lo, Mem.commit, Mem.choiceOf, memAmb2] at hb; subst hb; simp [arr] at h₂

/-- A member `ptrAdd` may reach the end of its structure (a flexible
array member, at offset `whole`): `&a[0] + 16` with `whole = some 16`
steps to one past the 16-byte block. -/
theorem lc_ptrAdd_member_at_size :
    InstrStep ctxArr ρ₀ (.ptrAdd ⟨2⟩ (.slot 0) (off 16) 1 (some 16)) memArr
      (ρ₀.set ⟨.ptr, ⟨2⟩⟩ (.ptr (.blk 0 16 .whole))) memArr := by
  have h := InstrStep.ptrAdd (X := ctxArr) (ρ := ρ₀) (x := ⟨2⟩) (p := .slot 0) (k := off 16) (scale := 1)
    (whole := some 16) (m := memArr) (q := .blk 0 0 .whole) (n := 16) (q' := .blk 0 16 .whole) (by decide) (by decide)
    (fun _ h => by
      cases h
      exact ⟨by decide, ⟨_, .blk (blk := arr) (by simp [memArr]) rfl rfl (by decide) (by decide) (by decide)⟩,
        by decide, by decide⟩)
    (.blk (blk := arr) (by simp [memArr]) rfl rfl (by decide) (by decide) (by decide))
  simpa [ptrAddCommit, Mem.commitAdd, Mem.commit] using h

/-- Every consistent placement puts block 0 of `memArr` at a multiple of
4. -/
theorem memArr_aligned (o : Nat) (h : 4 ∣ o) : Mem.Aligned memArr (.blk 0 o .whole) 4 := by
  intro pl ⟨hc, _⟩
  have := (hc.1 0 arr (by simp [memArr])).1
  simp only [arr] at this
  simp only [Ptr.loc, Mem.locOf]
  omega

/-- `memArr` after storing `int 7` at `a[1]`. -/
def memArr' : Mem := memArr.update 0 (Mem.setBytes arr 4 ((bytesOfInt 4 7).map .int))

/-- `*t1 = 7` with `t1 = &a[1]` stores the four bytes of 7 at offset 4
(`Mem.Store`), and `t2 = *t1` then reads `7` back (`Mem.Load`). -/
theorem lc_store_load :
    InstrStep ctxArr ρ₁ (.store (.temp (t := .ptr) ⟨1⟩) (ci 7) 4) memArr ρ₁ memArr' ∧
    ∃ v, InstrStep ctxArr ρ₁ (.load (t := .cint) ⟨2⟩ (.temp ⟨1⟩) 4 .plain) memArr' (ρ₁.set ⟨.cint, ⟨2⟩⟩ v) memArr' ∧ v = .int 7 := by
  refine ⟨.store (q := .blk 0 4 .whole) (v := .int 7) (by decide) (by decide)
    (.mk (blk := arr) (.blk (blk := arr) (by simp [memArr]) rfl rfl (by decide) (memArr_aligned 4 (by decide)))
      (by simp [memArr]) (by writable_bytes) rfl) (.of_none fun blk h => by simp [memArr] at h; subst h; exact fun j k => declTy_noVol rfl j k), ?_⟩
  have hb : memArr'.blocks 0 = some (Mem.setBytes arr 4 ((bytesOfInt 4 7).map .int)) := by
    simp [memArr', Mem.update]
  have hal : Mem.Aligned memArr' (.blk 0 4 .whole) 4 := by
    intro pl ⟨hc, _⟩
    have := (hc.1 0 _ hb).1
    simp only [Mem.setBytes, arr] at this
    simp only [Ptr.loc, Mem.locOf]
    omega
  refine ⟨_, .load (q := .blk 0 4 .whole) (by decide) (Mem.Load.mk (.blk hb rfl rfl (by decide) hal) hb (.int (ints := [7, 0, 0, 0]) ?_ ?_))
    (.of_none fun blk h => by rw [hb] at h; cases h; exact fun j k => declTy_noVol rfl j k), ?_⟩
  · exact .other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h)
      (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) .nil)))
  · rfl
  · decide

/-- A read-only (`const`) `int[4]`, block 0. -/
def arrRO : Block :=
  { arr with kind := .object false, ty := ({} : ObjTables).declTy 0 (.mk (.array cintQ (.fixed 4)) {} none) }

def memRO : Mem := { blocks := fun b => if b = 0 then some arrRO else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- A `const int[4]`, block 0, of kind `object true`, as `AllocSlots`
allocates a `const` slot (`lc_slot_const_typed`): writable storage whose
bytes are `const` by its declared type (`C.Block.ConstAt`). -/
def arrC : Block := { arr with ty := ({} : ObjTables).declTy 0 (.mk (.array cintQ (.fixed 4)) {} none) }

def memC : Mem := { blocks := fun b => if b = 0 then some arrC else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- **The initialisation of a `const` object writes its bytes**
(`InstrStep.init`, `Mem.Initialise`, as the C semantics' `Step.initV`),
**but a store at the same offset has no step** (`InstrStep.store`,
`Mem.Store`: modifying a `const` object is undefined, C11 6.7.3p6): the
storage is writable (`object true`), so the store is refused for the
`const` bits of its declared type alone. -/
theorem lc_init_const :
    InstrStep ctxArr ρ₁ (.init (.temp (t := .ptr) ⟨1⟩) (ci 7) 4) memC ρ₁
      (memC.update 0 (Mem.setBytes arrC 4 ((bytesOfInt 4 7).map .int))) ∧
    ¬ ∃ ρ' m', InstrStep ctxArr ρ₁ (.store (.temp (t := .ptr) ⟨1⟩) (ci 7) 4) memC ρ' m' := by
  have hal : Mem.Aligned memC (.blk 0 4 .whole) 4 := by
    intro pl ⟨hc, _⟩
    have := (hc.1 0 arrC (by simp [memC])).1
    simp only [arrC, arr] at this
    simp only [Ptr.loc, Mem.locOf]
    omega
  refine ⟨.init (q := .blk 0 4 .whole) (v := .int 7) (by decide) (by decide)
    (.mk (blk := arrC) (.blk (blk := arrC) (by simp [memC]) rfl rfl (by decide) hal) (by simp [memC]) rfl)
    (s := 0) rfl (.of_none fun blk h => by simp [memC] at h; subst h; exact fun j k => declTy_noVol rfl j k), ?_⟩
  rintro ⟨ρ', m', h⟩
  cases h with
  | store hp _ hs =>
    simp only [Expr.eval, ρ₁, Cfg.Temps.set] at hp
    cases hp
    cases hs with
    | mk hr hb hw _ =>
      have : memC.norm (.blk 0 4 .whole) = .blk 0 4 .whole := rfl
      rw [this] at hr
      cases hr with
      | blk hb' =>
        simp only [memC, ite_true, Option.some.injEq] at hb' hb
        subst hb'
        subst hb
        exact Block.not_writableBytes_of_constAt (blk := arrC) (j := 4) (k := 0) (by decide) (by decide) (by decide)
          ⟨by decide, C.constAt_array1 (m := 4) (e := cintQ) (qa := {}) (w := none) rfl
            (by intro c h; cases h) (by intro e l h; cases h) (sz := 4) (by decide +kernel) rfl (by decide) (by decide)⟩ hw

/-- An initialisation of an object that is not the current instance of
one of the activation's slots has no step (`InstrStep.init`: the
compiled `init` is a plain store, sound only in the stack), even where
the same `Mem.Initialise` succeeds with the object as a slot
(`lc_init_const`). -/
theorem lc_init_not_slot :
    ¬ ∃ ρ' m', InstrStep ctx ρ₁ (.init (.temp (t := .ptr) ⟨1⟩) (ci 7) 4) memRO ρ' m' := by
  rintro ⟨ρ', m', h⟩
  cases h with
  | init _ _ _ hs => simp [ctx] at hs

/-- A slot of a `const` object is allocated as the C semantics'
`AllocLocals` allocates it: `object true`, with its declared type, which
makes its bytes read-only (`C.Block.ConstAt`). -/
theorem lc_slot_const_typed {σ' : Slots} {m' : Mem} {bs : List BlockId}
    (h : AllocSlots [⟨0, 4, 4, false, cintQ⟩] (({} : ObjTables).declTy 0) (fun _ => none) memArr [0] σ' m' bs) :
    ∃ b blk, bs = [b] ∧ m'.blocks b = some blk ∧ blk.kind = .object true ∧
      blk.ty = ({} : ObjTables).declTy 0 cintQ := by
  cases h with
  | cons hd _ h =>
    cases h with
    | nil =>
      simp only [slotDecl, List.find?, beq_self_eq_true, Option.some.injEq] at hd
      subst hd
      exact ⟨_, _, rfl, rfl, rfl, rfl⟩

/-! ### Control -/

/-- Scope `[2]` inside a `block` inside scope `[1]` inside a `loop` inside
scope `[0]`. -/
def kNest : Cont := .scope [2] (.block (.scope [1] (.loop .skip (.scope [0] .stop))))

/-- `exit 0` frees the innermost scope and leaves the `block`; `exit 1`
also frees scope `[1]` and leaves the `loop`; `exit 2` leaves nothing
that encloses it. -/
theorem lc_exit_frees : kNest.exitOut 0 = some ([2], .scope [1] (.loop .skip (.scope [0] .stop))) ∧
    kNest.exitOut 1 = some ([2, 1], .scope [0] .stop) ∧ kNest.exitOut 2 = none := ⟨rfl, rfl, rfl⟩

/-- A return frees every open scope, innermost first. -/
theorem lc_scopes_order : kNest.scopes = [2, 1, 0] := rfl

def fnInt : Func :=
  { name := ⟨"f", false⟩, sig := { params := [], ret := some .cint }, slots := [], params := [], body := .skip }

def fnVoid : Func := { fnInt with sig := { params := [], ret := none } }

/-- Falling off the end of a function returns no value (`.void`), also
from a non-`void` one (C11 6.9.1p12, the C semantics' `nullStop`); the
call is defined, and so is discarding its result in a caller (only a use
of the value is undefined). -/
theorem lc_fall_off_void (E : EnvSpec) (m : Mem) (k : Cont) (a : Act) :
    Step [] E [] (.stmt .skip .stop (Act.start 0 fnInt []) [] m) none (.ret .void .stop (Act.start 0 fnInt []) [] m) ∧
    Step [] E [] (.stmt .skip .stop (Act.start 0 fnVoid []) [] m) none (.ret .void .stop (Act.start 0 fnVoid []) [] m) ∧
    Step [] E [] (.ret .void .stop (Act.start 0 fnInt []) [.internal none k a] m) none (.stmt .skip k a [] m) :=
  ⟨.skipStop, .skipStop, .retInternal (by simp [Val.Indet])⟩

/-! ### Symbols: two units, each with an external `x` and its own static `s` -/

def u0 : Lc.Unit where
  target := "x86_64-linux"
  syms := [⟨"x", false⟩, ⟨"s", true⟩]
  globals := []
  decls := []
  funcs := []

def u1 : Lc.Unit where
  target := "x86_64-linux"
  syms := [⟨"s", true⟩, ⟨"x", false⟩]
  globals := []
  decls := []
  funcs := []

/-- `x` is one block for both units (C11 6.2.2p2); each `static s` is
its unit's own (6.2.2p3); the order is the C semantics' (`C.Linked.syms`). -/
theorem lc_resolve : syms [u0, u1] = [⟨none, "x"⟩, ⟨some 0, "s"⟩, ⟨some 1, "s"⟩] ∧
    resolve [u0, u1] 0 ⟨"x", false⟩ = some 0 ∧ resolve [u0, u1] 1 ⟨"x", false⟩ = some 0 ∧
    resolve [u0, u1] 0 ⟨"s", true⟩ = some 1 ∧ resolve [u0, u1] 1 ⟨"s", true⟩ = some 2 := by decide

/-! ### Well-formedness -/

/-- `exit n` must leave only enclosing constructs. -/
theorem lc_ok_exit_depth : Stmt.check none 0 (.loop (.exit 0)) = true ∧
    Stmt.check none 0 (.loop (.exit 1)) = false ∧ Stmt.check none 0 (.block (.loop (.exit 1))) = true := by decide

def slot0 : SlotDecl := ⟨0, 4, 4, false, intQ⟩

def fnScope (params : List (SlotId × Sty)) : Func :=
  { name := ⟨"g", false⟩, sig := { params := params.map (·.2), ret := none }, slots := [slot0], params,
    body := .scope [0] (.ret none) }

/-- A slot is bound once: not by both the parameters and a scope. -/
theorem lc_ok_slot_once : (fnScope []).check = true ∧ (fnScope [(0, .cint)]).check = false := by decide

/-- A call must agree with its signature, a return with the result
type. -/
theorem lc_ok_accepts :
    Stmt.check none 0 (.instr (.call none (.direct ⟨"h", false⟩) { params := [.cint], ret := none } [⟨.cint, ci 1⟩])) = true ∧
    Stmt.check none 0 (.instr (.call none (.direct ⟨"h", false⟩) { params := [.ptr], ret := none } [⟨.cint, ci 1⟩])) = false ∧
    Stmt.check (some .cint) 0 (.ret none) = false := by decide

/-! ### The environment's silent step -/

/-- An environment whose contracts allow no silent divergence. -/
def noIdle : EnvSpec := { contract := fun _ => { diverge := fun _ _ _ _ => False } }

/-- During an external call, the environment computes silently whatever
the call's contract says (`C.Contract.diverge` is the environment's
obligation, as the C semantics' `envIdle`: a forbidden divergence is a
silent divergence, which permits only a silently diverging target). -/
theorem lc_idle_needs_contract (m : Mem) (a : Act) :
    Step [] noIdle [] (.wait [.pending "f" [] [] none none .stop a] m) none
      (.wait [.pending "f" [] [] none none .stop a] m) ∧
    Step [] EnvSpec.any [] (.wait [.pending "f" [] [] none none .stop a] m) none
      (.wait [.pending "f" [] [] none none .stop a] m) :=
  ⟨.envIdle, .envIdle⟩

/-! ### The environment's operations during a call, and the trace -/

/-- An environment whose contracts allow no response. -/
def noResp : EnvSpec := { contract := fun _ => { allowed := fun _ _ _ _ _ _ _ => False } }

/-- During an external call, the environment makes operations and keeps
control, the call still pending, whatever the call's contract allows:
`Lc` does not check the library clauses, which the C semantics reads at
the calling unit's edition (`C.Step.envStep`; where C's fails, C's
environment has broken its contract, `C.EnvViolation`). The operations
are recorded in the call's history. -/
theorem lc_envStep_unchecked (m : Mem) (a : Act) :
    Step [] noResp [] (.wait [.pending "f" [] [] none none .stop a] m) (some (.envStep []))
      (.wait [.pending "f" [] [.envStep []] none none .stop a] m) :=
  .envStep .nil

/-- An environment whose contracts allow a response only as the first
event of the execution. -/
def firstOnly : EnvSpec := { contract := fun _ => { allowed := fun _ log _ _ _ _ _ => log = [] } }

/-- `Lc` accepts the same return of an external call on either trace
(it checks no library clause): after an earlier event, which
`firstOnly` forbids, as before it. -/
theorem lc_extRet_unchecked (m : Mem) (a : Act) :
    Step [] firstOnly [] (.wait [.pending "f" [] [] none none .stop a] m) (some (.extRet none []))
      (.stmt .skip .stop a [] m.popView) ∧
    Step [] firstOnly [.envStep []] (.wait [.pending "f" [] [] none none .stop a] m)
      (some (.extRet none [])) (.stmt .skip .stop a [] m.popView) :=
  ⟨.extRet .nil .void (C.RetBreach.nil _),
    .extRet .nil .void (by simp [C.RetBreach, C.activeCalls, C.ActiveCall.next])⟩

/-! ### Pointer-to-integer conversion -/

/-- A live `int`, block 0, aligned to 4, at `addr` if revealed. -/
def obj (addr : Option Nat) : Block :=
  { size := 4, align := 4, contents := fun _ => .undef, alive := true, addr, exposed := false,
    born := 0, died := none, kind := .object true, owner := .unit, ty := ({} : ObjTables).declTy 0 intQ }

def memObj (addr : Option Nat) : Mem := { blocks := fun b => if b = 0 then some (obj addr) else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- Temporary 1 holds a pointer to block 0. -/
abbrev ρp : Cfg.Temps := ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 0 .whole))

theorem memObj_consistent (a : Nat) (h₁ : a % 4 = 0) (h₂ : 0 < a) (h₃ : a + 4 ≤ Mem.addrBound) :
    Mem.Consistent (memObj none) (fun _ => a) := by
  refine ⟨fun b blk' hb => ?_, fun b b' blk₁ blk₂ hne hb hb' _ _ => ?_, fun c hc => by simp [memObj] at hc⟩
  · by_cases h : b = 0
    · subst h; simp only [memObj, ↓reduceIte, Option.some.injEq] at hb; subst hb
      exact Block.placed_of_le h₁ h₂ h₃ (by simp [obj])
    · simp [memObj, h] at hb
  · by_cases h : b = 0
    · by_cases h' : b' = 0
      · exact absurd (h.trans h'.symm) hne
      · simp [memObj, h'] at hb'
    · simp [memObj, h] at hb

/-- `(int)p` for `p` pointing to an object not yet placed is undefined:
the placement at `2 ^ 32` is consistent and gives an address `int`
cannot represent (C11 6.3.2.3p6), though a placement at 8 would fit (as
the C semantics' `RedUB.ptrToIntRange`). -/
theorem lc_ptrToInt_high_placement_ub :
    ¬ ∃ ρ' m', InstrStep ctx ρp (.ptrToInt (⟨2⟩ : Temp .cint) (.temp ⟨1⟩)) (memObj none) ρ' m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | ptrToInt hev _ _ hall =>
    have h1 : Expr.eval ctx ρp (Expr.temp (⟨1⟩ : Temp .ptr)) = some (.ptr (.blk 0 0 .whole)) := by decide
    rw [h1] at hev; cases hev
    have hp := hall _ _ (.blk (b := 0) (off := 0) (a := 4294967296) rfl (by decide)
      (.mk (.fresh rfl rfl rfl ⟨by decide, by decide, by decide,
        fun b' _ _ hne hb _ _ => by simp [memObj, hne] at hb,
        ⟨_, Mem.placement_of_bounded (memObj_consistent 4294967296 (by decide) (by decide) (by decide))
          (fun b _ hb => by
            simp only [memObj] at hb; split at hb
            · cases hb; simp [obj, Mem.addrBound]
            · cases hb), rfl⟩⟩) rfl))
    exact absurd hp (by decide)

/-- `(int)p` for `p` pointing to an object placed at 8 converts to 8. -/
theorem lc_ptrToInt_placed :
    ∃ m', InstrStep ctx ρp (.ptrToInt (⟨2⟩ : Temp .cint) (.temp ⟨1⟩)) (memObj (some 8))
      (ρp.set ⟨_, (⟨2⟩ : Temp .cint)⟩ (.int 8)) m' := by
  refine ⟨_, .ptrToInt (pv := .blk 0 0 .whole) (a := BitVec.ofNat 64 (8 + 0)) (by decide) (by simp [Mem.LivePtr, Mem.norm, Mem.isAlive, memObj, obj])
    (.blk rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) ?_⟩
  intro m'' a' h
  cases h with
  | blk hb _ he =>
    cases he with
    | mk hr _ =>
      cases hr with
      | known hb' _ ha => simp [memObj, obj] at hb'; subst hb'; simp at ha; subst ha; decide
      | fresh hb' _ ha => simp [memObj, obj] at hb'; subst hb'; simp at ha

/-! ### After the C semantics' fourth review -/

/-- Silent divergence the call's contract forbids is no finite contract
violation: no silent step reaches `envWrong` (PR 21's second review: it
would excuse a return the environment then makes). -/
theorem lc_idle_forbidden_envBad (m : Mem) (a : Act) :
    ¬ Step [] noIdle [] (.wait [.pending "f" [] [] none none .stop a] m) none .envWrong :=
  fun h => by cases h

/-- A function `f` with no parameters that returns. -/
def fnF : Func := { name := ⟨"f", false⟩, sig := { params := [], ret := none }, slots := [], params := [], body := .ret none }

def unitF : Lc.Unit := { target := "x86_64-linux", syms := [⟨"f", false⟩], globals := [], decls := [], funcs := [fnF] }

/-- `f`'s function block, shared, revealed at address 100. -/
def blkF : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := some 100, exposed := true,
    born := 0, died := none, shared := true, kind := .function (some 0) "f", owner := .unit, ty := .untyped }

def memF : Mem := { blocks := fun b => if b = 0 then some blkF else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- The environment calls a function by its address (`C.CallInTarget`):
a call-in at 100 runs `f`, one at 200 runs nothing. -/
theorem lc_callIn_by_address :
    CallInTarget [unitF] memF 100 0 fnF ∧ ¬ ∃ u fn, CallInTarget [unitF] memF 200 u fn := by
  refine ⟨⟨0, _, "f", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨u, fn, b, blk, f, hb, -, -, ha, -⟩
  by_cases h : b = 0
  · subst h; simp only [memF, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [blkF] at ha
  · simp [memF, h] at hb

/-- `f` receiving its pointer argument in temporary 0, a temp entry
parameter (`Func.resParam`), and no slot parameter. -/
def fnR : Func := { fnF with sig := { params := [.ptr], ret := none }, resParam := some ⟨.ptr, ⟨0⟩⟩ }
def unitR : Lc.Unit := { unitF with funcs := [fnR] }

/-- **A call in to a temp entry parameter**: the environment calls `f` at
100 with a pointer; `f`'s body starts with the pointer in temporary 0, no
slot bound and no block allocated: the memory is exactly the result of
reading the pointer (`OfAbi.ptr`, which advances the ambiguity counter,
`Mem.bumpAmb`), with `next` unchanged. -/
theorem lc_callIn_resParam (a : BitVec 64) (p : C.Ptr) (h : memF.IntToPtr a p) :
    Step [unitR] EnvSpec.any [] (.wait [] memF) (some (.callIn 100 [.mk 64 a] [] 0 0))
      (.stmt fnR.body (.scope [] .stop) { Act.start 0 fnR [.ptr p] with slots := fun _ => none } [] memF.bumpAmb) ∧
    (Act.start 0 fnR [.ptr p]).temps ⟨.ptr, ⟨0⟩⟩ = .ptr p ∧ memF.bumpAmb.next = memF.next :=
  ⟨.callIn (u := 0) (fn := fnR) (m₁ := memF) (m₂ := memF.bumpAmb) (vs := [.ptr p]) (σ' := fun _ => none) (bs := [])
    (by trivial) ⟨0, _, "f", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ .nil (.cons (.ptr h) .nil) .nil
    (fun ⟨_, _, _, _, _, _, _, h, _⟩ => by omega),
    by simp [fnR, Act.start, Cfg.Temps.start, Cfg.Temps.setAll, Cfg.Temps.set], rfl⟩

/-- **The same call in is not undefined**: `callInUB` needs the slot
parameters' binding of the arguments after the head (`Func.slotArgs`:
none) to fail, and binding no parameter succeeds. -/
theorem lc_callIn_resParam_not_wrong (a : BitVec 64) :
    ¬ Step [unitR] EnvSpec.any [] (.wait [] memF) (some (.callIn 100 [.mk 64 a] [] 0 0)) .wrong := by
  intro hs
  cases hs with
  | callInUB _ ht _ hv hnb _ =>
    obtain ⟨_, _, _, _, _, _, _, _, hf, _⟩ := ht
    have hfn : ∀ u sym fn, funcIn [unitR] u sym = some fn → fn = fnR := by
      intro u sym fn hfn
      unfold funcIn at hfn
      rcases u with _ | u
      · simp only [List.getElem?_cons_zero, unitR, List.find?] at hfn
        split at hfn <;> cases hfn; rfl
      · simp at hfn
    cases hfn _ _ _ hf
    cases hv with
    | cons _ hv => cases hv with
      | nil => exact hnb ⟨_, _, _, .nil⟩

/-! ### An internal call into a temp entry parameter -/

/-- `g`, as `void g(void *p, int a)` in `Lc`: `p` in temporary 0, a temp
entry parameter, and `a` in slot 0 (`Cfg.SemTests.slotI`). -/
def gRL : Func :=
  { name := ⟨"g", false⟩, sig := { params := [.ptr, .cint], ret := none }, slots := [Cfg.SemTests.slotI],
    params := [(0, .cint)], resParam := some ⟨.ptr, ⟨0⟩⟩, body := .ret none }

def unitGRL : Lc.Unit :=
  { target := "x86_64-linux", syms := [⟨"h", false⟩, ⟨"g", false⟩], globals := [], decls := [], funcs := [gRL] }

def callerGRL : Act := Act.start 0 gRL []

/-- `Cfg.SemTests.memGH` (`h`, block 0; `g`, block 1) with slot 0's
instance allocated (block 2). -/
def memGRL : Mem × BlockId :=
  Cfg.SemTests.memGH.alloc 4 4 (gRL.tables.declTy 0 Cfg.SemTests.slotI.type) (.object true) .unit false

theorem memGRL_consistent : ∃ pl, Mem.Consistent memGRL.1 pl := by
  refine ⟨_, Cfg.SemTests.consistent_fin _ 3 (by decide) rfl (fun b hb => ?_) (fun b blk hb => ?_)⟩
  · have h₀ : b ≠ 0 := by omega
    have h₁ : b ≠ 1 := by omega
    have h₂ : b ≠ 2 := by omega
    simp [memGRL, Cfg.SemTests.memGH, Mem.alloc, Mem.update, Mem.empty, h₀, h₁, h₂]
  · by_cases h₀ : b = 0
    · subst h₀; simp [memGRL, Cfg.SemTests.memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
    by_cases h₁ : b = 1
    · subst h₁; simp [memGRL, Cfg.SemTests.memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
    by_cases h₂ : b = 2
    · subst h₂; simp [memGRL, Cfg.SemTests.memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
    simp [memGRL, Cfg.SemTests.memGH, Mem.alloc, Mem.update, Mem.empty, h₀, h₁, h₂] at hb

/-- **An internal call into a temp entry parameter and a slot** (the `Lc`
counterpart of `Cfg.SemTests.call_resParam_enters`): the IR call of `g`
with the address of `g`'s function block (block 1) and 5 starts `gRL`
with that pointer in temporary 0 and 5 in slot 0, whose instance (block
2, holding 5's bytes) is the call's one allocation. -/
theorem lc_call_resParam_enters (E : EnvSpec) :
    ∃ a' m'', Step [unitGRL] E [] (.stmt (.instr (.call none (.direct ⟨"g", false⟩) gRL.sig
        [⟨.ptr, .sym ⟨"g", false⟩⟩, ⟨.cint, .const 5⟩])) .stop callerGRL [] Cfg.SemTests.memGH) none
      (.stmt gRL.body (.scope [2] .stop) a' [.internal none .stop callerGRL] m'') ∧
      a'.fn = gRL ∧ a'.temps ⟨.ptr, ⟨0⟩⟩ = .ptr (.blk 1 0 .whole) ∧ a'.slots 0 = some 2 ∧
      m''.next = Cfg.SemTests.memGH.next + 1 ∧
      ((m''.blocks 2).map fun b => (List.range 4).map b.contents) = some ((C.bytesOfInt Bits.b32.bytes 5).map .int) := by
  obtain ⟨pl, hpl⟩ := memGRL_consistent
  have hb2 : memGRL.1.blocks 2 = some _ := rfl
  have hal : Mem.Aligned memGRL.1 (.blk 2 0 .whole) 4 := fun pl' hc => by
    have h := (hc.1.1 2 _ hb2).1
    simp only [Mem.locOf]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_zero 4))
  have hbind : BindParams gRL.slots (gRL.tables.declTy 0) (fun _ => none) Cfg.SemTests.memGH gRL.params [.int 5] _ _ [2] :=
    .cons (d := Cfg.SemTests.slotI) rfl ⟨pl, hpl⟩ (.mk (.blk hb2 rfl rfl (by decide) hal) hb2 rfl) .nil
  refine ⟨_, _, .call (.internal (v := .ptr (.blk 1 0 .whole)) (b := 1) (vs := [.ptr (.blk 1 0 .whole), .int 5]) (u := 0)
    (sym := "g") (fn := gRL) ?_ ?_ ⟨_, _, rfl, ⟨_, rfl⟩, rfl, rfl, rfl⟩ rfl (by simp [SigFits, gRL])
    (by simp [Val.Indet]) hbind .plain), rfl, ?_, rfl, rfl, ?_⟩
  · rfl
  · rfl
  · simp [Act.start, Cfg.Temps.start, Cfg.Temps.setAll, Cfg.Temps.set, gRL]
  · decide


/-- A unit declaring `void h(void)`. -/
def unitDeclH : Lc.Unit :=
  { target := "x86_64-linux", syms := [⟨"h", false⟩], globals := [], decls := [⟨⟨"h", false⟩, { params := [], ret := none }, false⟩], funcs := [] }

/-- **An external call agrees with the declarations** (`ExtSigOK`, lane
E6): a call of `h` with another signature than its declaration's is no
step (it is undefined, `callUB`), as in C for a call through an
incompatible type (C17 6.2.7p2, 6.5.2.2p9). Signatures are compared
literally, marks included (`Sig`), so one that differs only in a mark
that means nothing is another signature too: that case is the IR's own
rule, with no C counterpart, as no lowered call has such a mark. -/
theorem lc_ext_sig_mismatch (log : List Event) (a : Act) (k : Cont) (stk : List Frame) (m : Mem)
    (dst : Option ATemp) (f : Callee) (sig : Sig) (args : List AExpr) (abis : List AbiVal) (s' : State)
    (hs : sig ≠ { params := [], ret := none }) :
    ¬ CallStep [unitDeclH] log a k stk m (.call dst f sig args) (some (.extCall "h" abis 0)) s' := by
  intro h
  cases h with
  | external _ _ _ hx => exact hs (hx _ (List.mem_map_of_mem (List.mem_singleton_self unitDeclH)) _ (List.mem_singleton_self _) rfl).symm

/-! ### `trap` (milestone 4, `__builtin_trap()`) -/

/-- `trap` steps to `trapped`, the LTS's trap, which is not final. -/
theorem lc_trap {us : List Lc.Unit} {E : EnvSpec} {lg : List Event} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} :
    (Lc.lts us E).step (.stmt .trap k a stk m, lg) none (.trapped, lg) ∧ (Lc.lts us E).trap (.trapped, lg) ∧
      ¬ (Lc.lts us E).final (.trapped, lg) :=
  ⟨⟨.trap, by simp⟩, trivial, fun h => h⟩

/-- A marked load (`LoadKind.fnPtr`) at the IR type `ptr` reads C's chunk
of a pointer to a function (`Chunk.fnPtr`), so it decodes as C does,
the fallbacks included (`Mem.Decode.fnInts`: the function exposed at the
address the bytes spell if there is one, else the bare address;
`Mem.Decode.fnIndet`); an unmarked one reads the chunk of its IR type. -/
theorem lc_load_fnPtr (m : Mem) : LoadAt .fnPtr m (Cfg.chunkOf .ptr) = Mem.LoadV m .fnPtr ∧
    LoadAt .plain m (Cfg.chunkOf .ptr) = Mem.Load m .ptr := ⟨rfl, rfl⟩

/-! ### Volatile event values (`VolVal`) -/

/-- `memArr` with block 0 placed at `0x1000`. -/
def memArrA : Mem := memArr.update 0 { arr with addr := some 0x1000 }

/-- An integer's event bits are its pattern at the type's width: `-1` at
`signed char` is `0xff` (two's complement, the profile's representation,
C17 6.2.6.2p2), and in no other memory or bits
(`indet` is only for values with no event value). -/
theorem lc_volVal_int : VolVal memArr (.int .b8 true) (.int (-1)) memArr 0xff ∧
    ∀ m' x, VolVal memArr (.int .b8 true) (.int (-1)) m' x → m' = memArr ∧ x = 0xff :=
  ⟨.int, fun _ _ h => by cases h with | int => exact ⟨rfl, rfl⟩ | indet h => exact absurd trivial h⟩

/-- A pointer's are its address, its block revealed: `&a[1]` with `a`
at `0x1000` is `0x1004`, not the block's `0x1000`. -/
theorem lc_volVal_ptr : VolVal memArrA .ptr (.ptr (.blk 0 4 .whole)) memArrA 0x1004 :=
  .ptr (p := .blk 0 4 .whole) (by simp [Mem.norm, Mem.LivePtr, Mem.isAlive, memArrA, memArr, Mem.update, arr])
    (by simpa [Mem.norm] using Mem.RevealPtr.blk (.known (blk := { arr with addr := some 0x1000 })
      (by simp [memArrA, memArr, Mem.update]) rfl rfl))
    (by simp [Mem.norm, Mem.ptrAddr, memArrA, memArr, Mem.update, arr])

/-- ... and only those bits, with no other memory: `indet` does not
apply to a live pointer. -/
theorem lc_volVal_ptr_only (m' : Mem) (x : BitVec 64) (h : VolVal memArrA .ptr (.ptr (.blk 0 4 .whole)) m' x) :
    m' = memArrA ∧ x = 0x1004 := by
  cases h with
  | ptr _ hr ha =>
    simp only [Mem.norm] at hr ha
    rcases hr with ⟨hr'⟩
    rcases hr' with ⟨hb, -, -⟩ | ⟨hb, -, hadr, -⟩
    · simp [Mem.ptrAddr, memArrA, memArr, Mem.update, arr] at ha
      subst ha; exact ⟨rfl, rfl⟩
    · simp [memArrA, memArr, Mem.update] at hb; subst hb; simp at hadr
  | indet h => exact absurd (by simp [VolDef, Mem.norm, Mem.LivePtr, Mem.isAlive, memArrA, memArr, Mem.update, arr]) h

/-- A null pointer's bits are zero (the profile's null pointer, C17
6.3.2.3p3), with no block placed, and nothing else. -/
theorem lc_volVal_null : VolVal memArr .ptr (.ptr (.addr 0)) memArr 0 ∧
    ∀ m' x, VolVal memArr .ptr (.ptr (.addr 0)) m' x → m' = memArr ∧ x = 0 := by
  refine ⟨.ptr (p := .addr 0) trivial .addr rfl, fun m' x h => ?_⟩
  cases h with
  | ptr _ hr ha =>
    simp only [Mem.norm] at hr ha
    cases hr
    simp only [Mem.ptrAddr, Option.some.injEq] at ha
    subst ha; exact ⟨rfl, rfl⟩
  | indet h => exact absurd trivial h

/-- An unplaced block is placed by the event's reveal: `&a[1]` with `a`
not yet placed has the bits `0x1004` with `a` placed at `0x1000`, and
`a` stays unexposed (the reveal is not an exposure). -/
theorem lc_volVal_ptr_fresh : VolVal memArr .ptr (.ptr (.blk 0 4 .whole))
      (memArr.update 0 { arr with addr := some 0x1000 }) 0x1004 ∧
    ((memArr.update 0 { arr with addr := some 0x1000 }).blocks 0).map (·.exposed) = some false := by
  refine ⟨.ptr (p := .blk 0 4 .whole) (by simp [Mem.norm, Mem.LivePtr, Mem.isAlive, memArr, arr])
    (by simpa [Mem.norm] using Mem.RevealPtr.blk (Mem.Reveal.fresh (m := memArr) (b := 0) (blk := arr) (a := 0x1000) rfl rfl rfl
      ⟨by decide, by decide, by decide, fun b' blk' a' hne hb' _ _ => (by
        have h0 : memArr.blocks b' = none := ite_eq_right_iff.2 fun h => absurd h hne
        rw [h0] at hb'; cases hb'),
        _, (C.SemTests.placement_one arr 0x1000 (by decide) (by decide) (by decide) (by simp [arr]) :
          Mem.Placement (C.SemTests.mem1 arr) _), rfl⟩))
    (by simp [Mem.norm, Mem.ptrAddr, Mem.update, arr]), by simp [Mem.update, arr]⟩

/-- Every result of that event value leaves `a` unexposed: no rule of
`VolVal` exposes the block it reveals. -/
theorem lc_volVal_ptr_unexposed (m' : Mem) (x : BitVec 64) (h : VolVal memArr .ptr (.ptr (.blk 0 4 .whole)) m' x) :
    (m'.blocks 0).map (·.exposed) = some false := by
  cases h with
  | ptr _ hr _ =>
    simp only [Mem.norm] at hr
    rcases hr with ⟨hr'⟩
    rcases hr' with ⟨hb, -, -⟩ | ⟨hb, -, -, -⟩
    · rfl
    · simp [memArr] at hb; subst hb; simp [Mem.update, arr]
  | indet => rfl

/-- `a` after `a[1] = 7`: `memArr'` is the one-block memory of its new
bytes. -/
def arr7 : Block := Mem.setBytes arr 4 ((bytesOfInt 4 7).map .int)

theorem memArr'_eq : memArr' = C.SemTests.mem1 arr7 := by
  simp only [memArr', Mem.update, memArr, C.SemTests.mem1, arr7]
  congr 1; funext b; by_cases h : b = 0 <;> simp [h]

/-- A volatile store `*t1 = 7` with `t1 = &a[1]` and `a` unplaced: it
writes the bytes of 7 at offset 4 (`Mem.Store`), places `a` (here at
`0x1000`), and its event is a write of 7's bits at `0x1004`, the base
plus the offset (C17 6.5.16.1p2, 6.7.3p7). -/
theorem lc_vstore_event :
    VolInstrStep ctxArr ρ₁ (.vstore (.temp (t := .ptr) ⟨1⟩) (ci 7) 4) memArr
      (.vol true (0x1000 + 4) (.mk 32 (BitVec.ofInt 32 7))) ρ₁ (memArr'.update 0 { arr7 with addr := some 0x1000 }) := by
  refine .store (q := .blk 0 4 .whole) (v := .int 7) (b := 0) (off := 4) (by decide) (by decide)
    (.mk (blk := arr) (.blk (blk := arr) (by simp [memArr]) rfl rfl (by decide) (memArr_aligned 4 (by decide)))
      (by simp [memArr]) (by writable_bytes) rfl)
    (Mem.Reveal.fresh (m := memArr') (b := 0) (blk := arr7) (a := 0x1000) (by simp [memArr', Mem.update, arr7]) rfl rfl
      ⟨by decide, by decide, by decide, fun b' blk' a' hne hb' _ _ => (by
        have h0 : memArr'.blocks b' = none := by simp [memArr', Mem.update, memArr, hne]
        rw [h0] at hb'; cases hb'),
        _, (memArr'_eq ▸ C.SemTests.placement_one arr7 0x1000 (by decide) (by decide) (by decide)
          (by simp [arr7, Mem.setBytes, arr]) : Mem.Placement memArr' _), rfl⟩)
    .int

/-! #### A `volatile` array: volatile accesses step, plain ones do not -/

/-- `volatile int[4]`. -/
def vint4 : LeanCFrontend.Ast.QualType :=
  .mk (.array (.mk (.int .int) { volatile := true } none) (.fixed 4)) {} none

/-- A live, unrevealed `volatile int[4]`, block 0, of kind `object true`:
the size, kind and declared type of the block a dynamic slot of
template `volatile int[•]` gets with `[4]` (`varr_dyn`). -/
def varr : Block := { arr with ty := ({} : ObjTables).declTy 0 vint4 }

theorem varr_dyn :
    ((allocDyn Mem.empty 16 (.object true) (({} : ObjTables).declTy 0 vint4)).1.blocks 0).map
      (fun b => (b.size, b.kind, b.ty)) = some (varr.size, varr.kind, varr.ty) := rfl

def memVD : Mem := C.SemTests.mem1 varr
def varr7 : Block := Mem.setBytes varr 4 ((bytesOfInt 4 7).map .int)
def memVD' : Mem := memVD.update 0 varr7
/-- After the volatile store: `a[1]` holds 7, `a` placed at `0x1000`. -/
def memVDs : Mem := memVD'.update 0 { varr7 with addr := some 0x1000 }

theorem memVD'_eq : memVD' = C.SemTests.mem1 varr7 := by
  simp only [memVD', Mem.update, memVD, C.SemTests.mem1]
  congr 1; funext b; by_cases h : b = 0 <;> simp [h]

theorem memVD_aligned (o : Nat) (h : 4 ∣ o) : Mem.Aligned memVD (.blk 0 o .whole) 4 := by
  intro pl ⟨hc, _⟩
  have := (hc.1 0 varr (by simp [memVD, C.SemTests.mem1])).1
  simp only [varr, arr] at this
  simp only [Ptr.loc, Mem.locOf]
  omega

/-- **A volatile store initialises the `volatile` array** (C17
6.5.16.1p2, 6.7.3p7 in N2176, p6 in N1570): `*t1 = 7` with `t1 = &a[1]`
writes 7 and places `a` (at `0x1000`), its event a write of 7's bits at
`0x1004`. -/
theorem lc_vol_arr_vstore :
    VolInstrStep ctxArr ρ₁ (.vstore (.temp (t := .ptr) ⟨1⟩) (ci 7) 4) memVD
      (.vol true (0x1000 + 4) (.mk 32 (BitVec.ofInt 32 7))) ρ₁ memVDs := by
  refine .store (q := .blk 0 4 .whole) (v := .int 7) (b := 0) (off := 4) (by decide) (by decide)
    (.mk (blk := varr) (.blk (blk := varr) (by simp [memVD, C.SemTests.mem1]) rfl rfl (by decide) (memVD_aligned 4 (by decide)))
      (by simp [memVD, C.SemTests.mem1]) (by writable_bytes) rfl)
    (Mem.Reveal.fresh (m := memVD') (b := 0) (blk := varr7) (a := 0x1000) (by simp [memVD', Mem.update, varr7]) rfl rfl
      ⟨by decide, by decide, by decide, fun b' blk' a' hne hb' _ _ => (by
        have h0 : memVD'.blocks b' = none := by simp [memVD', Mem.update, memVD, C.SemTests.mem1, hne]
        rw [h0] at hb'; cases hb'),
        _, (memVD'_eq ▸ C.SemTests.placement_one varr7 0x1000 (by decide) (by decide) (by decide)
          (by simp [varr7, Mem.setBytes, varr, arr]) : Mem.Placement memVD' _), rfl⟩)
    .int

theorem memVDs_block : memVDs.blocks 0 = some { varr7 with addr := some 0x1000 } := by simp [memVDs, Mem.update]

/-- **A plain load from it has no step** (the access is through a
non-volatile-qualified lvalue; the bytes it reads hit volatile bits,
`NoVolHit`) ... -/
theorem lc_vol_arr_plain_load_none :
    ¬ ∃ ρ' m', InstrStep ctxArr ρ₁ (.load (t := .cint) ⟨2⟩ (.temp ⟨1⟩) 4 .plain) memVDs ρ' m' := by
  rintro ⟨ρ', m', h⟩
  cases h with
  | load hp hL hv =>
    simp only [Expr.eval, ρ₁, Cfg.Temps.set] at hp
    cases hp
    cases hL with
    | mk hr hb _ =>
      have : memVDs.norm (.blk 0 4 .whole) = .blk 0 4 .whole := rfl
      rw [this] at hr
      cases hr with
      | blk hb' =>
        rw [memVDs_block] at hb'; cases hb'
        exact hv _ hb (C.Block.volBits_of_volAtB 4 0 (by decide) (by decide) (C.VolFacts.getLsbD_255 (by decide))
          (by rw [memVDs_block] at hb; cases hb; decide +kernel))

/-- ... and a volatile load reads 7 back, its event a read of 7's bits
at `0x1004`. -/
theorem lc_vol_arr_vload :
    VolInstrStep ctxArr ρ₁ (.vload (t := .cint) ⟨2⟩ (.temp (t := .ptr) ⟨1⟩) 4 .plain) memVDs
      (.vol false (0x1000 + 4) (.mk 32 (BitVec.ofInt 32 7))) (ρ₁.set ⟨.cint, ⟨2⟩⟩ (.int 7)) memVDs := by
  have hal : Mem.Aligned memVDs (.blk 0 4 .whole) 4 := by
    intro pl ⟨hc, _⟩
    have := (hc.1 0 _ memVDs_block).1
    simp only [Mem.setBytes, varr7, varr, arr] at this
    simp only [Ptr.loc, Mem.locOf]
    omega
  refine .load (q := .blk 0 4 .whole) (b := 0) (off := 4) nofun (by decide)
    (Mem.Load.mk (.blk memVDs_block rfl rfl (by decide) hal) memVDs_block (.int (ints := [7, 0, 0, 0]) ?_ ?_))
    (Mem.Reveal.known memVDs_block rfl rfl) .int
  · exact .other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h)
      (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) .nil)))
  · rfl

/-- A volatile access one internal frame above a pending external call
records its event in that call's history, after what is there (as
`C.Step.vol`), and in no other frame's. -/
theorem lc_vol_records {i : Instr} {k k₁ k₂ k₃ : Cont} {a a₁ a₂ a₃ : Act} {m m' : Mem} {ev e₀ e₁ : Event}
    {ρ' : Cfg.Temps} {E : EnvSpec} {log : List Event} (h : VolInstrStep (a.ctx []) a.temps i m ev ρ' m') :
    Lc.Step [] E log (.stmt (.instr i) k a [.internal none k₁ a₁, .pending "f" [] [e₀] none none k₂ a₂,
        .pending "g" [] [e₁] none none k₃ a₃] m) (some ev)
      (.stmt .skip k { a with temps := ρ' } [.internal none k₁ a₁, .pending "f" [] [e₀, ev] none none k₂ a₂,
        .pending "g" [] [e₁] none none k₃ a₃] m') :=
  .vol h

/-! ### Failed volatile accesses go wrong by `volUB`, and only they -/

/-- `*t1 = 7` (`t1 = &a[1]`), and `t2 := *t1`. -/
def vsRO : Instr := .vstore (.temp (t := .ptr) ⟨1⟩) (ci 7) 4
def vlE : Instr := .vload (t := .cint) ⟨2⟩ (.temp (t := .ptr) ⟨1⟩) 4 .plain

/-- A memory with no block. -/
def memE : Mem := { memArr with blocks := fun _ => none }

/-- The volatile store into the `const` array has no step (`Mem.Store`:
C17 6.7.3p6), as the plain store's (`lc_init_const`) ... -/
theorem lc_vstore_ro_none : ¬ ∃ ev ρ' m', VolInstrStep ctxArr ρ₁ vsRO memRO ev ρ' m' := by
  rintro ⟨ev, ρ', m', h⟩
  cases h with
  | store hp _ hs _ _ =>
    simp only [Expr.eval, ρ₁, Cfg.Temps.set] at hp
    cases hp
    cases hs with
    | mk hr hb hw _ =>
      have : memRO.norm (.blk 0 4 .whole) = .blk 0 4 .whole := rfl
      rw [this] at hr
      cases hr with
      | blk hb' =>
        simp only [memRO, ite_true, Option.some.injEq] at hb' hb
        subst hb'
        subst hb
        exact absurd hw.1 (by simp [arrRO, Block.isWritable])

/-- ... nor has a volatile load of an object that does not exist
(C17 6.5.3.2p4) ... -/
theorem lc_vload_none : ¬ ∃ ev ρ' m', VolInstrStep ctxArr ρ₁ vlE memE ev ρ' m' := by
  rintro ⟨ev, ρ', m', h⟩
  cases h with
  | load _ _ hL _ _ => cases hL with | mk _ hb _ => simp [memE] at hb

/-- ... so each goes wrong, by `volUB` ... -/
theorem lc_vol_fail_wrong {a : Act} {k : Cont} {stk : List Frame} {E : EnvSpec} {log : List Event}
    (hc : a.ctx [] = ctxArr) (ht : a.temps = ρ₁) :
    Lc.Step [] E log (.stmt (.instr vsRO) k a stk memRO) none .wrong ∧
    Lc.Step [] E log (.stmt (.instr vlE) k a stk memE) none .wrong :=
  ⟨.volUB rfl (by rw [hc, ht]; exact lc_vstore_ro_none), .volUB rfl (by rw [hc, ht]; exact lc_vload_none)⟩

/-- ... while the defined store into the writable array
(`lc_vstore_event`) has no silent step to `.wrong`: not `instrUB` (it is
volatile), not `volUB` (it has a step). -/
theorem lc_vstore_not_wrong {a : Act} {k : Cont} {stk : List Frame} {E : EnvSpec} {log : List Event}
    (hc : a.ctx [] = ctxArr) (ht : a.temps = ρ₁) :
    ¬ Lc.Step [] E log (.stmt (.instr vsRO) k a stk memArr) none .wrong := by
  intro h
  cases h with
  | instrUB _ hv _ => cases hv
  | vaArgPlacedUB hva => cases hva
  | volUB _ hn => rw [hc, ht] at hn; exact hn ⟨_, _, _, lc_vstore_event⟩
  | call hcs => cases hcs
  | callUB hcl _ => cases hcl

/-- A `double`'s are its bits, at 64, and nothing else; so are a
`float`'s, at 32. -/
theorem lc_volVal_f64 (b : BitVec 64) : VolVal memArr (.flt .f64) (.f64 b) memArr b ∧
    ∀ m' x, VolVal memArr (.flt .f64) (.f64 b) m' x → m' = memArr ∧ x = b :=
  ⟨.f64, fun _ _ h => by cases h with | f64 => exact ⟨rfl, rfl⟩ | indet h => exact absurd trivial h⟩
theorem lc_volVal_f32 (b : BitVec 32) : VolVal memArr (.flt .f32) (.f32 b) memArr b ∧
    ∀ m' x, VolVal memArr (.flt .f32) (.f32 b) m' x → m' = memArr ∧ x = b :=
  ⟨.f32, fun _ _ h => by cases h with | f32 => exact ⟨rfl, rfl⟩ | indet h => exact absurd trivial h⟩

/-- An indeterminate value has any bits (`indet`; the source access is
undefined, `C.VolAbi` giving it none). -/
theorem lc_volVal_undef (x : BitVec 32) : VolVal memArr (.int .b32 true) .undef memArr x :=
  .indet (by simp [VolDef])

/-- The volatile load of `lc_vol_arr_vload` marked `entry` has no step,
in any context: with no slot, and also in `ctxArr`, whose slot 0 is the
block read, where the same `vload` marked `plain` steps
(`lc_vol_arr_vload`). The `entry` marker is for an ordinary `load`
(`InstrStep.load`, `IR.LoadOk`), and `VolInstrStep.load` rejects it, so
it neither reads by the slot rule nor makes an event. The rule is
shared by Lc and block Cfg. -/
theorem lc_vload_entry_none (X : Cfg.Ctx) :
    ¬ ∃ ev ρ' m', VolInstrStep X ρ₁
      (.vload (t := .cint) ⟨2⟩ (.temp (t := .ptr) ⟨1⟩) 4 .entry) memVDs ev ρ' m' := by
  rintro ⟨_, _, _, h⟩
  cases h with
  | load hk => exact hk rfl

/-! ### An ordinary access other than an entry read is undefined on a volatile byte (`NoVolHit`)

An entry read (`LoadKind.entry`) asks `LoadOk`'s slot condition instead;
its tests have their own subsection below.

A 16-byte block declared as a structure of sixteen `char` members
(`bytesComp`) whose members 4 to 7 are `volatile`: the volatile bits of
`struct { int a; volatile int b; int c, d; }` on the target (a
stand-alone `int[4]` cannot declare them: its elements share one
qualification, C17 6.7.6.2p1, 6.7.3p10, N1570's p9). By the IR rule
(`NoVolHit`, `C.Block.VolBits`), an ordinary load, store or
initialisation of the second word has no step, nor has an 8-byte load
from offset 0 that reaches into it or one from offset 2 that covers it
with ordinary first and last bytes; the 4-byte loads of the first and
third words step. With only byte 5 volatile, the store and the
initialisation at offset 4, whose first and last bytes are ordinary,
still have none. A copy from the volatile word to an ordinary one, or
from an ordinary one to it, has none either, each stopped by its own
operand's `NoVolHit`. So a widened or speculated access that reaches a
volatile byte goes wrong. -/

/-- `struct { char c0; …; char c15; }`, entry 0 of its table, member
`ci` `volatile` when `v i`: a 16-byte structure whose volatile bits are
the bytes `v` picks. -/
def bytesComp (v : Nat → Bool) : Ast.Composite :=
  { tag := none, isUnion := false,
    members := ((List.range 16).map fun i =>
      ({ name := none, type := .mk (.int .char) { volatile := v i } none, offset := i } : Ast.Member)).toArray,
    size := 16, align := 1, complete := true, hasFlexibleArray := false, packed := false }

/-- Its object type. -/
def bytesObj (v : Nat → Bool) : ObjType :=
  { target := .x86_64_linux, unit := 0, comps := #[bytesComp v], enums := #[], type := .mk (.composite 0) {} none }

/-- A bit of a byte of a block of type `bytesObj v` is volatile exactly
when `v` picks its byte (`flat_volatileAt`, `flat_not_volatileAt`). -/
theorem bytes_volatileAt (v : Nat → Bool) {blk : Block} (hty : blk.ty = .declared (bytesObj v))
    (hs : blk.size = 16) {j k : Nat} (hj : j < 16) (hk : k < 8) : blk.VolatileAt j k ↔ v j = true := by
  unfold Block.VolatileAt
  rw [hty, hs]
  show j < 16 ∧ VolatileAt .empty (bytesObj v) 16 j k ↔ v j = true
  have hm : ∀ i, (bytesComp v).members[i]? = if i < 16 then some
      ({ name := none, type := .mk (.int .char) { volatile := v i } none, offset := i } : Ast.Member) else none := by
    intro i; simp [bytesComp]; split <;> simp_all
  have hmj := hm j; simp only [hj, ↓reduceIte] at hmj
  have hsz : (bytesObj v).size (.int .char) = some 1 := rfl
  constructor
  · rintro ⟨-, h⟩
    cases hv : v j
    · exact absurd h (flat_not_volatileAt (O := bytesObj v) rfl rfl hmj rfl (fun _ h => by cases h) (fun _ _ h => by cases h) hsz
      (Nat.le_refl j) (Nat.lt_succ_self j) hk (by show (v j || false) = false; simp [hv]))
    · rfl
  · intro hv
    refine ⟨hj, flat_volatileAt (O := bytesObj v) (d := bytesComp v) rfl rfl ?_ rfl
      (by first | (intro h; cases h) | decide | simp [ObjType.size, bytesObj, typedSize, layoutSize, compSize, bytesComp]) hmj hsz (Nat.le_refl j) (Nat.lt_succ_self j) hk ?_
      (by show (v j || false) = true; simp [hv])⟩
    · intro mb hmb
      simp only [bytesComp, List.mem_toArray, List.mem_map, List.mem_range] at hmb
      obtain ⟨i, -, rfl⟩ := hmb
      exact ⟨rfl, fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
    · intro i' mb' s' hm' hs' h1 h2
      rw [hm] at hm'; split at hm' <;> cases hm'
      change (bytesObj v).size (.int .char) = some s' at hs'; rw [hsz] at hs'; cases hs'; simp at h1 h2; omega
/-- So a byte access to such a block touches a volatile bit
(`Block.VolBits`) exactly when one of its bytes is picked. -/
theorem bytes_volBits (v : Nat → Bool) {blk : Block} (hty : blk.ty = .declared (bytesObj v))
    (hs : blk.size = 16) {off n : Nat} (h : off + n ≤ 16) :
    blk.VolBits off n (fun _ => 255) ↔ ∃ j, off ≤ j ∧ j < off + n ∧ v j = true := by
  constructor
  · rintro ⟨j, k, h1, h2, hk, hv⟩
    exact ⟨j, h1, h2, (bytes_volatileAt v hty hs (by omega) (BitVec.lt_of_getLsbD hk)).1 hv⟩
  · rintro ⟨j, h1, h2, hv⟩
    exact ⟨j, 0, h1, h2, by show (255 : BitVec 8).getLsbD 0 = true; decide, (bytes_volatileAt v hty hs (by omega) (by decide)).2 hv⟩

/-- An access none of whose bytes is picked touches no volatile bit. -/
theorem bytes_noVolBits (v : Nat → Bool) {blk : Block} (hty : blk.ty = .declared (bytesObj v))
    (hs : blk.size = 16) {off n : Nat} (h : off + n ≤ 16)
    (hv : ∀ j < 16, off ≤ j → j < off + n → v j = false) : ¬ blk.VolBits off n (fun _ => 255) := by
  intro hb
  obtain ⟨j, h1, h2, hj⟩ := (bytes_volBits v hty hs h).1 hb
  rw [hv j (by omega) h1 h2] at hj; cases hj

/-- `arr` holding `int 7` in its first and third words, declared of
type `bytesObj` with bytes `[4, 8)` volatile. -/
def arrV : Block :=
  { Mem.setBytes (Mem.setBytes arr 0 ((bytesOfInt 4 7).map .int)) 8 ((bytesOfInt 4 7).map .int) with
    ty := .declared (bytesObj fun j => decide (4 ≤ j ∧ j < 8)) }

def memV : Mem := { memArr with blocks := fun b => if b = 0 then some arrV else none }

theorem memV_aligned (off : Nat) (h : off % 4 = 0) : Mem.Aligned memV (.blk 0 off .whole) 4 := by
  intro pl ⟨hc, _⟩
  have := (hc.1 0 arrV (by simp [memV])).1
  simp only [arrV, Mem.setBytes, arr] at this
  simp only [Ptr.loc, Mem.locOf]
  omega

/-- The ordinary load of the second word, which is volatile, has no step. -/
theorem lc_load_volatile_stuck :
    ¬ ∃ ρ' m', InstrStep ctxArr ρ₁ (.load (t := .cint) ⟨2⟩ (.temp ⟨1⟩) 4 .plain) memV ρ' m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | load he hl hnv =>
    have hq : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr ρ₁ = some (.ptr (.blk 0 4 .whole)) := by decide
    rw [hq] at he; cases he
    cases hl with
    | mk hr _ _ =>
      cases hr
      exact hnv arrV (by simp [memV]) ((bytes_volBits _ rfl rfl (by decide)).2 ⟨4, by decide, by decide, by decide⟩)

/-- The ordinary load of its neighbour, the first word, steps, reading `7`. -/
theorem lc_load_beside_volatile :
    ∃ v, InstrStep ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 0 .whole))) (.load (t := .cint) ⟨2⟩ (.temp ⟨1⟩) 4 .plain) memV (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 0 .whole)) |>.set ⟨.cint, ⟨2⟩⟩ v) memV ∧ v = .int 7 := by
  have hb : memV.blocks 0 = some arrV := by simp [memV]
  refine ⟨_, .load (q := .blk 0 0 .whole) (by decide) (Mem.Load.mk (.blk hb rfl rfl (by decide) (memV_aligned 0 rfl)) hb (.int (ints := [7, 0, 0, 0]) ?_ ?_)) ?_, ?_⟩
  · exact .other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h)
      (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) .nil)))
  · rfl
  · intro blk h
    rw [hb] at h; cases h
    exact bytes_noVolBits _ rfl rfl (by decide) (by decide)
  · decide

/-- The 8-byte ordinary load from offset 0, whose last four bytes are
the volatile word's, has no step: the whole span is checked, not its
first byte. -/
theorem lc_load_wide_volatile_stuck :
    ¬ ∃ ρ' m', InstrStep ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 0 .whole))) (.load (t := .int .b64 true) ⟨2⟩ (.temp ⟨1⟩) 4 .plain) memV ρ' m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | load he hl hnv =>
    have hq : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 0 .whole))) = some (.ptr (.blk 0 0 .whole)) := by decide
    rw [hq] at he; cases he
    cases hl with
    | mk hr _ _ =>
      cases hr
      exact hnv arrV (by simp [memV]) ((bytes_volBits _ rfl rfl (by decide)).2 ⟨4, by decide, by decide, by decide⟩)

/-- The ordinary store to the second word has no step. -/
theorem lc_store_volatile_stuck :
    ¬ ∃ ρ' m', InstrStep ctxArr ρ₁ (.store (.temp (t := .ptr) ⟨1⟩) (ci 7) 4) memV ρ' m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | store he _ hst hnv =>
    have hq : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr ρ₁ = some (.ptr (.blk 0 4 .whole)) := by decide
    rw [hq] at he; cases he
    cases hst with
    | mk hr _ _ _ =>
      cases hr
      exact hnv arrV (by simp [memV]) ((bytes_volBits _ rfl rfl (by decide)).2 ⟨4, by decide, by decide, by decide⟩)

/-- The ordinary initialisation of the second word (slot 0's block) has
no step. -/
theorem lc_init_volatile_stuck :
    ¬ ∃ ρ' m', InstrStep ctxArr ρ₁ (.init (.temp (t := .ptr) ⟨1⟩) (ci 7) 4) memV ρ' m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | init he _ hi _ hnv =>
    have hq : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr ρ₁ = some (.ptr (.blk 0 4 .whole)) := by decide
    rw [hq] at he; cases he
    cases hi with
    | mk hr _ _ =>
      cases hr
      exact hnv arrV (by simp [memV]) ((bytes_volBits _ rfl rfl (by decide)).2 ⟨4, by decide, by decide, by decide⟩)

/-- Temporaries 1 and 3 hold `&a[0]` and `&a[1]`: the first word,
ordinary, and the second, volatile. -/
abbrev ρcp : Cfg.Temps := (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 0 .whole))).set ⟨.ptr, ⟨3⟩⟩ (.ptr (.blk 0 4 .whole))

/-- **A copy from the volatile word to the ordinary one has no step**,
stopped by its source's `NoVolHit`: the destination's holds. -/
theorem lc_copy_from_volatile_stuck :
    (¬ ∃ ρ' m', InstrStep ctxArr ρcp (.copy (.temp ⟨1⟩) (.temp ⟨3⟩) 4 []) memV ρ' m') ∧ NoVolHit memV 0 0 4 := by
  refine ⟨?_, fun blk h => ?_⟩
  · rintro ⟨_, _, h⟩
    cases h with
    | copy _ _ hd hs _ hrs _ _ _ _ _ hnvs =>
      have hq : (Expr.temp (t := .ptr) ⟨3⟩).eval ctxArr ρcp = some (.ptr (.blk 0 4 .whole)) := by decide
      rw [hq] at hs; cases hs
      cases hrs
      exact hnvs arrV (by simp [memV]) ((bytes_volBits _ rfl rfl (by decide)).2 ⟨4, by decide, by decide, by decide⟩)
  · simp only [memV, ↓reduceIte, Option.some.injEq] at h; subst h
    exact bytes_noVolBits _ rfl rfl (by decide) (by decide)

/-- **And one from the ordinary word to the volatile one**, stopped by
its destination's `NoVolHit`: the source's holds. -/
theorem lc_copy_to_volatile_stuck :
    (¬ ∃ ρ' m', InstrStep ctxArr ρcp (.copy (.temp ⟨3⟩) (.temp ⟨1⟩) 4 []) memV ρ' m') ∧ NoVolHit memV 0 0 4 := by
  refine ⟨?_, lc_copy_from_volatile_stuck.2⟩
  rintro ⟨_, _, h⟩
  cases h with
  | copy _ _ hd hs hrd _ _ _ _ _ hnvd _ =>
    have hq : (Expr.temp (t := .ptr) ⟨3⟩).eval ctxArr ρcp = some (.ptr (.blk 0 4 .whole)) := by decide
    rw [hq] at hd; cases hd
    cases hrd
    exact hnvd arrV (by simp [memV]) ((bytes_volBits _ rfl rfl (by decide)).2 ⟨4, by decide, by decide, by decide⟩)

/-- The store and the initialisation would otherwise step: the second
word is writable, in bounds and aligned, so only `NoVolHit` stops them. -/
theorem lc_volatile_word_otherwise_ok :
    memV.Store (Cfg.chunkOf .cint) 4 (.blk 0 4 .whole) (.int 7) 0 4 (memV.update 0 (Mem.setBytes arrV 4 ((bytesOfInt 4 7).map .int))) ∧
    memV.Initialise (Cfg.chunkOf .cint) 4 (.blk 0 4 .whole) (.int 7) 0 4 (memV.update 0 (Mem.setBytes arrV 4 ((bytesOfInt 4 7).map .int))) := by
  have hb : memV.blocks 0 = some arrV := by simp [memV]
  exact ⟨.mk (.blk hb rfl rfl (by decide) (memV_aligned 4 rfl)) hb (by writable_bytes) rfl, .mk (.blk hb rfl rfl (by decide) (memV_aligned 4 rfl)) hb rfl⟩

/-- The 8-byte ordinary load from offset 2 (alignment 1), whose first
and last bytes are ordinary and whose middle covers the volatile word,
has no step. -/
theorem lc_load_interior_volatile_stuck :
    ¬ ∃ ρ' m', InstrStep ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 2 .whole))) (.load (t := .int .b64 true) ⟨2⟩ (.temp ⟨1⟩) 1 .plain) memV ρ' m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | load he hl hnv =>
    have hq : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 2 .whole))) = some (.ptr (.blk 0 2 .whole)) := by decide
    rw [hq] at he; cases he
    cases hl with
    | mk hr _ _ =>
      cases hr
      exact hnv arrV (by simp [memV]) ((bytes_volBits _ rfl rfl (by decide)).2 ⟨4, by decide, by decide, by decide⟩)

/-- The ordinary load of the third word, just past the volatile one,
steps, reading `7`. -/
theorem lc_load_after_volatile :
    ∃ v, InstrStep ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 8 .whole))) (.load (t := .cint) ⟨2⟩ (.temp ⟨1⟩) 4 .plain) memV (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 8 .whole)) |>.set ⟨.cint, ⟨2⟩⟩ v) memV ∧ v = .int 7 := by
  have hb : memV.blocks 0 = some arrV := by simp [memV]
  refine ⟨_, .load (q := .blk 0 8 .whole) (by decide) (Mem.Load.mk (.blk hb rfl rfl (by decide) (memV_aligned 8 rfl)) hb (.int (ints := [7, 0, 0, 0]) ?_ ?_)) ?_, ?_⟩
  · exact .other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h)
      (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) .nil)))
  · rfl
  · intro blk h
    rw [hb] at h; cases h
    exact bytes_noVolBits _ rfl rfl (by decide) (by decide)
  · decide

/-- `arr` declared of type `bytesObj` with only byte 5 volatile. -/
def arrV5 : Block := { arr with ty := .declared (bytesObj fun j => decide (j = 5)) }

def memV5 : Mem := { memArr with blocks := fun b => if b = 0 then some arrV5 else none }

/-- The ordinary store to offset 4, whose first and last bytes are
ordinary, has no step: byte 5 is volatile. -/
theorem lc_store_partial_volatile_stuck :
    ¬ ∃ ρ' m', InstrStep ctxArr ρ₁ (.store (.temp (t := .ptr) ⟨1⟩) (ci 7) 4) memV5 ρ' m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | store he _ hst hnv =>
    have hq : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr ρ₁ = some (.ptr (.blk 0 4 .whole)) := by decide
    rw [hq] at he; cases he
    cases hst with
    | mk hr _ _ _ =>
      cases hr
      exact hnv arrV5 (by simp [memV5]) ((bytes_volBits _ rfl rfl (by decide)).2 ⟨5, by decide, by decide, by decide⟩)

/-- The ordinary initialisation at offset 4 has no step either. -/
theorem lc_init_partial_volatile_stuck :
    ¬ ∃ ρ' m', InstrStep ctxArr ρ₁ (.init (.temp (t := .ptr) ⟨1⟩) (ci 7) 4) memV5 ρ' m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | init he _ hi _ hnv =>
    have hq : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr ρ₁ = some (.ptr (.blk 0 4 .whole)) := by decide
    rw [hq] at he; cases he
    cases hi with
    | mk hr _ _ =>
      cases hr
      exact hnv arrV5 (by simp [memV5]) ((bytes_volBits _ rfl rfl (by decide)).2 ⟨5, by decide, by decide, by decide⟩)

/-- Those two would otherwise step: their `Mem.Store` and
`Mem.Initialise` premises hold. -/
theorem lc_partial_word_otherwise_ok :
    memV5.Store (Cfg.chunkOf .cint) 4 (.blk 0 4 .whole) (.int 7) 0 4 (memV5.update 0 (Mem.setBytes arrV5 4 ((bytesOfInt 4 7).map .int))) ∧
    memV5.Initialise (Cfg.chunkOf .cint) 4 (.blk 0 4 .whole) (.int 7) 0 4 (memV5.update 0 (Mem.setBytes arrV5 4 ((bytesOfInt 4 7).map .int))) := by
  have hb : memV5.blocks 0 = some arrV5 := by simp [memV5]
  have hal : Mem.Aligned memV5 (.blk 0 4 .whole) 4 := by
    intro pl ⟨hc, _⟩
    have := (hc.1 0 arrV5 hb).1
    simp only [arrV5, arr] at this
    simp only [Ptr.loc, Mem.locOf]
    omega
  exact ⟨.mk (.blk hb rfl rfl (by decide) hal) hb (by writable_bytes) rfl, .mk (.blk hb rfl rfl (by decide) hal) hb rfl⟩

/-- A read through `.blk b₀ o₀ .whole` resolves to block `b₀` at `o₀`, for each
load kind. -/
theorem loadAt_blk {ch : LoadKind} {m : Mem} {c : Chunk} {al b₀ o₀ b off : Nat} {m' : Mem} {v : Val}
    (h : LoadAt ch m c al (.blk b₀ o₀ .whole) b off m' v) : b = b₀ ∧ off = o₀ := by
  have hl : ∀ {c m' v}, Mem.Load m c al (.blk b₀ o₀ .whole) b off m' v → b = b₀ ∧ off = o₀ := by
    intro _ _ _ h; cases h with | mk hr _ _ => cases hr; exact ⟨rfl, rfl⟩
  have hv : ∀ {c m' v}, Mem.LoadV m c al (.blk b₀ o₀ .whole) b off m' v → b = b₀ ∧ off = o₀ := by
    intro _ _ _ h
    cases h with
    | other _ h => exact hl h
    | wide _ h => exact hl h
    | char h =>
      cases h with
      | load h _ => exact hl h
      | regLike h _ _ => exact hl h
      | undef h _ _ => exact hl h
      | pick h _ _ _ => exact hl h
  cases ch with
  | plain => exact hl h
  | fnPtr =>
    rcases h.fnPtr_cases with h | h
    · exact hv h
    · exact hl h
  | char | entry => exact hv h

/-- The 8-byte load of a pointer to a function (`LoadKind.fnPtr`) from
offset 0, which reaches into the volatile word, has no step, though its
bytes decode (`Mem.Load`, `Mem.Decode.fnIndet`: they are neither a whole
pointer nor all determinate; the load's `Mem.LoadV` would pick bytes 4
to 7, since #839). -/
theorem lc_load_fnPtr_volatile_stuck :
    Mem.Load memV .fnPtr 4 (.blk 0 0 .whole) 0 0 memV (.mixed ((Mem.getBytes arrV 0 8).map memV.intAByte)) ∧
    ¬ ∃ ρ' m', InstrStep ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 0 .whole))) (.load (t := .ptr) ⟨2⟩ (.temp ⟨1⟩) 4 .fnPtr) memV ρ' m' := by
  have hb : memV.blocks 0 = some arrV := by simp [memV]
  refine ⟨Mem.Load.mk (.blk hb rfl rfl (by decide) (memV_aligned 0 rfl)) hb (.fnIndet ?_ ?_ ?_), ?_⟩
  · decide
  · exact .other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) .nil)))))))
  · decide
  · rintro ⟨_, _, h⟩
    cases h with
    | load he hl hnv =>
      have hq : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 0 .whole))) = some (.ptr (.blk 0 0 .whole)) := by decide
      rw [hq] at he; cases he
      obtain ⟨rfl, rfl⟩ := loadAt_blk hl
      exact hnv arrV hb ((bytes_volBits _ rfl rfl (by decide)).2 ⟨4, by decide, by decide, by decide⟩)

/-- `arr` holding `int 7` in its second word, declared of type
`bytesObj` with only byte 5 volatile. -/
def arrV5c : Block :=
  { Mem.setBytes arr 4 ((bytesOfInt 4 7).map .int) with ty := .declared (bytesObj fun j => decide (j = 5)) }

def memV5c : Mem := { memArr with blocks := fun b => if b = 0 then some arrV5c else none }

/-- The character load (`LoadKind.char`) of byte 5, which is volatile and
holds a determinate `0`, has no step, though its read alone is defined
(`Mem.LoadChar.load`); the character load of byte 4 beside it steps. -/
theorem lc_load_char_volatile_stuck :
    LoadAt .char memV5c (Cfg.chunkOf (.int .b8 true)) 1 (.blk 0 5 .whole) 0 5 memV5c (.int 0) ∧
    ¬ (∃ ρ' m', InstrStep ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 5 .whole))) (.load (t := .int .b8 true) ⟨2⟩ (.temp ⟨1⟩) 1 .char) memV5c ρ' m') ∧
    InstrStep ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 4 .whole))) (.load (t := .int .b8 true) ⟨2⟩ (.temp ⟨1⟩) 1 .char) memV5c ((ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 4 .whole))).set ⟨.int .b8 true, ⟨2⟩⟩ (.int 7)) memV5c := by
  have hb : memV5c.blocks 0 = some arrV5c := by simp [memV5c]
  have hal : ∀ o, Mem.Aligned memV5c (.blk 0 o .whole) 1 := by
    intro o pl ⟨hc, _⟩
    simp only [Mem.locOf]
    omega
  refine ⟨.char (.load (Mem.Load.mk (.blk hb rfl rfl (by decide) (hal 5)) hb (.int (ints := [0]) (.other (fun _ _ h => by cases h) .nil) rfl)) (by decide)), ?_, ?_⟩
  · rintro ⟨_, _, h⟩
    cases h with
    | load he hl hnv =>
      have hq : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 5 .whole))) = some (.ptr (.blk 0 5 .whole)) := by decide
      rw [hq] at he; cases he
      obtain ⟨rfl, rfl⟩ := loadAt_blk hl
      exact hnv arrV5c hb ((bytes_volBits _ rfl rfl (by decide)).2 ⟨5, by decide, by decide, by decide⟩)
  · refine .load (q := .blk 0 4 .whole) (by decide) (.char (.load (Mem.Load.mk (.blk hb rfl rfl (by decide) (hal 4)) hb (.int (ints := [7]) (.other (fun _ _ h => by cases h) .nil) rfl)) (by decide))) ?_
    intro blk h
    rw [hb] at h; cases h
    exact bytes_noVolBits _ rfl rfl (by decide) (by decide)

/-! ### An entry read asks only that it be of a slot (`LoadOk`) -/

/-- **An entry read** (`LoadKind.entry`) of byte 5 of `memV5c`, a block-IR
test of the resolved-slot condition (`IR.LoadOk`), which is broader
than C's `EntryRead`: the read is of an interior byte, through a
temporary, not the generated read of a named parameter. Byte 5 is
volatile; the read steps, reading `0`, in an activation whose slot 0 is block 0
(`IR.LoadOk`): the character load there has none
(`lc_load_char_volatile_stuck`). In a context where no slot is block 0
it has none: an entry read is valid only at a slot. -/
theorem lc_load_entry_slot :
    InstrStep ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 5 .whole))) (.load (t := .int .b8 true) ⟨2⟩ (.temp ⟨1⟩) 1 .entry) memV5c ((ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 5 .whole))).set ⟨.int .b8 true, ⟨2⟩⟩ (.int 0)) memV5c ∧
    ¬ ∃ ρ' m', InstrStep { ctxArr with slot := fun _ => none } (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 5 .whole))) (.load (t := .int .b8 true) ⟨2⟩ (.temp ⟨1⟩) 1 .entry) memV5c ρ' m' := by
  have hb : memV5c.blocks 0 = some arrV5c := by simp [memV5c]
  have hal : ∀ o, Mem.Aligned memV5c (.blk 0 o .whole) 1 := by
    intro o pl ⟨hc, _⟩
    simp only [Mem.locOf]
    omega
  refine ⟨.load (q := .blk 0 5 .whole) (by decide) (.char (.load (Mem.Load.mk (.blk hb rfl rfl (by decide) (hal 5)) hb (.int (ints := [0]) (.other (fun _ _ h => by cases h) .nil) rfl)) (by decide))) ⟨0, rfl⟩, ?_⟩
  rintro ⟨_, _, h⟩
  cases h with
  | load _ _ hok =>
    obtain ⟨_, hs⟩ := hok
    cases hs

/-- `memV5c` with a second live block, `arr`, at block 1. -/
def memV5c2 : Mem := { memArr with blocks := fun b => if b = 0 then some arrV5c else if b = 1 then some arr else none }

/-- The other corners of the slot condition, in `memV5c2`: an entry read
of byte 4, beside the volatile byte 5 and not volatile itself, steps in
an activation whose slot 3 is block 0, reading `7` (slot membership
suffices, whatever the volatile bits, and the slot's number need not be
its block's); in an activation whose only slot is the other live block
(slot 0 is block 1), the entry read of block 0 has no step (a populated
slot map, even of a live block, does not suffice). -/
theorem lc_load_entry_slot_corners :
    InstrStep { ctxArr with slot := fun s => if s = 3 then some 0 else none } (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 4 .whole))) (.load (t := .int .b8 true) ⟨2⟩ (.temp ⟨1⟩) 1 .entry) memV5c2 ((ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 4 .whole))).set ⟨.int .b8 true, ⟨2⟩⟩ (.int 7)) memV5c2 ∧
    ¬ ∃ ρ' m', InstrStep { ctxArr with slot := fun s => if s = 0 then some 1 else none } (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 4 .whole))) (.load (t := .int .b8 true) ⟨2⟩ (.temp ⟨1⟩) 1 .entry) memV5c2 ρ' m' := by
  have hb : memV5c2.blocks 0 = some arrV5c := by simp [memV5c2]
  have hal : ∀ o, Mem.Aligned memV5c2 (.blk 0 o .whole) 1 := by
    intro o pl ⟨hc, _⟩
    simp only [Mem.locOf]
    omega
  refine ⟨.load (q := .blk 0 4 .whole) (by decide) (.char (.load (Mem.Load.mk (.blk hb rfl rfl (by decide) (hal 4)) hb (.int (ints := [7]) (.other (fun _ _ h => by cases h) .nil) rfl)) (by decide))) ⟨3, rfl⟩, ?_⟩
  rintro ⟨_, _, h⟩
  cases h with
  | load he hl hok =>
    have hq : (Expr.temp (t := .ptr) ⟨1⟩).eval { ctxArr with slot := fun s => if s = 0 then some 1 else none }
        (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 4 .whole))) = some (.ptr (.blk 0 4 .whole)) := by decide
    rw [hq] at he; cases he
    obtain ⟨rfl, rfl⟩ := loadAt_blk hl
    obtain ⟨s, hs⟩ := hok
    by_cases h0 : s = 0
    · subst h0; cases hs
    · simp [h0] at hs

/-- Slot membership is not all an entry read asks: its read must still
be valid (`Mem.LoadV`). In `ctxArr`, whose slot 0 is block 0, the entry
read one byte past the end of the 16-byte block has no step. -/
theorem lc_load_entry_past_end :
    ¬ ∃ ρ' m', InstrStep ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 16 .whole))) (.load (t := .int .b8 true) ⟨2⟩ (.temp ⟨1⟩) 1 .entry) memV5c ρ' m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | load he hl _ =>
    have hq : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 16 .whole))) = some (.ptr (.blk 0 16 .whole)) := by decide
    rw [hq] at he; cases he
    obtain ⟨_, _, hL⟩ := Mem.LoadV.toLoad hl
    cases hL with
    | mk hr hb _ =>
      have : memV5c.norm (.blk 0 16 .whole) = .blk 0 16 .whole := rfl
      rw [this] at hr
      cases hr with
      | blk hb' _ _ hsz _ =>
        have h0 : memV5c.blocks 0 = some arrV5c := by simp [memV5c]
        rw [h0] at hb'; cases hb'
        simp [arrV5c, Mem.setBytes, arr, Cfg.chunkOf] at hsz
        exact absurd hsz (by decide)

/-! ### An ordinary access other than an entry read on a volatile byte, continued -/

/-- The ordinary store and initialisation of `9` into the first word of
`memV` (which holds `7`), disjoint from its volatile word, step: the check is of the access's
bytes, not of the whole block. -/
theorem lc_store_init_beside_volatile :
    InstrStep ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 0 .whole))) (.store (.temp (t := .ptr) ⟨1⟩) (ci 9) 4) memV (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 0 .whole))) (memV.update 0 (Mem.setBytes arrV 0 ((bytesOfInt 4 9).map .int))) ∧
    InstrStep ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 0 .whole))) (.init (.temp (t := .ptr) ⟨1⟩) (ci 9) 4) memV (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 0 .whole))) (memV.update 0 (Mem.setBytes arrV 0 ((bytesOfInt 4 9).map .int))) := by
  have hb : memV.blocks 0 = some arrV := by simp [memV]
  have hnv : NoVolHit memV 0 0 4 := by
    intro blk h
    rw [hb] at h; cases h
    exact bytes_noVolBits _ rfl rfl (by decide) (by decide)
  exact ⟨.store (q := .blk 0 0 .whole) (v := .int 9) (by decide) (by decide) (.mk (.blk hb rfl rfl (by decide) (memV_aligned 0 rfl)) hb (by writable_bytes) rfl) hnv,
    .init (q := .blk 0 0 .whole) (v := .int 9) (s := 0) (by decide) (by decide) (.mk (.blk hb rfl rfl (by decide) (memV_aligned 0 rfl)) hb rfl) rfl hnv⟩

/-- The ordinary 4-byte load of the second word of `memV5c`, which holds
a determinate `7` and whose byte 5 is volatile, has no step, though its
read alone is defined. -/
theorem lc_load_determinate_volatile_stuck :
    LoadAt .plain memV5c (Cfg.chunkOf .cint) 4 (.blk 0 4 .whole) 0 4 memV5c (.int 7) ∧
    ¬ ∃ ρ' m', InstrStep ctxArr ρ₁ (.load (t := .cint) ⟨2⟩ (.temp ⟨1⟩) 4 .plain) memV5c ρ' m' := by
  have hb : memV5c.blocks 0 = some arrV5c := by simp [memV5c]
  have hal : Mem.Aligned memV5c (.blk 0 4 .whole) 4 := by
    intro pl ⟨hc, _⟩
    have := (hc.1 0 arrV5c hb).1
    simp only [arrV5c, Mem.setBytes, arr] at this
    simp only [Ptr.loc, Mem.locOf]
    omega
  refine ⟨Mem.Load.mk (.blk hb rfl rfl (by decide) hal) hb (.int (ints := [7, 0, 0, 0]) ?_ rfl), ?_⟩
  · exact .other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h)
      (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) .nil)))
  · rintro ⟨_, _, h⟩
    cases h with
    | load he hl hnv =>
      have hq : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr ρ₁ = some (.ptr (.blk 0 4 .whole)) := by decide
      rw [hq] at he; cases he
      obtain ⟨rfl, rfl⟩ := loadAt_blk hl
      exact hnv arrV5c hb ((bytes_volBits _ rfl rfl (by decide)).2 ⟨5, by decide, by decide, by decide⟩)

/-- The character load of byte 5 of `memV5`, volatile and indeterminate,
whose read alone picks a value and writes it back (`LoadChar.pick`),
has no step. -/
theorem lc_load_char_pick_volatile_stuck :
    LoadAt .char memV5 (Cfg.chunkOf (.int .b8 true)) 1 (.blk 0 5 .whole) 0 5 (memV5.update 0 (Mem.setBytes arrV5 5 [.int 0])) (.int (intOfBytes true [0])) ∧
    ¬ ∃ ρ' m', InstrStep ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 5 .whole))) (.load (t := .int .b8 true) ⟨2⟩ (.temp ⟨1⟩) 1 .char) memV5 ρ' m' := by
  have hb : memV5.blocks 0 = some arrV5 := by simp [memV5]
  have hal : Mem.Aligned memV5 (.blk 0 5 .whole) 1 := by
    intro pl ⟨hc, _⟩
    simp only [Mem.locOf]
    omega
  refine ⟨.char (.pick (Mem.Load.mk (.blk hb rfl rfl (by decide) hal) hb (.indet (by decide) (by decide) ?_ rfl)) hb rfl rfl), ?_⟩
  · exact .other (fun _ _ h => by cases h) .nil
  · rintro ⟨_, _, h⟩
    cases h with
    | load he hl hnv =>
      have hq : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 5 .whole))) = some (.ptr (.blk 0 5 .whole)) := by decide
      rw [hq] at he; cases he
      obtain ⟨rfl, rfl⟩ := loadAt_blk hl
      exact hnv arrV5 hb ((bytes_volBits _ rfl rfl (by decide)).2 ⟨5, by decide, by decide, by decide⟩)

/-- The eight bytes of the pointer `&a[0]`. -/
def frs : List AByte := (List.range 8).map fun i => (.frag (.blk 0 0 .whole) i : AByte)

/-- `arr` holding a whole pointer in each of its two 8-byte halves,
declared of type `bytesObj` with byte 4 (in the first) volatile. -/
def arrFp : Block :=
  { Mem.setBytes (Mem.setBytes arr 0 frs) 8 frs with ty := .declared (bytesObj fun j => decide (j = 4)) }

def memFp : Mem := { memArr with blocks := fun b => if b = 0 then some arrFp else none }

theorem memFp_aligned (off : Nat) (h : off % 4 = 0) : Mem.Aligned memFp (.blk 0 off .whole) 4 := by
  intro pl ⟨hc, _⟩
  have := (hc.1 0 arrFp (by simp [memFp])).1
  simp only [arrFp, Mem.setBytes, arr] at this
  simp only [Ptr.loc, Mem.locOf]
  omega

/-- A `.fnPtr` load of the whole pointer in the first half, which holds
the volatile byte 4, has no step, though its read alone is defined
(`Mem.Decode.fnWhole`); the same load of the second half steps. -/
theorem lc_load_fnPtr_whole_volatile :
    LoadAt .fnPtr memFp (Cfg.chunkOf .ptr) 4 (.blk 0 0 .whole) 0 0 memFp (.ptr (.blk 0 0 .whole)) ∧
    (¬ ∃ ρ' m', InstrStep ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 0 .whole))) (.load (t := .ptr) ⟨2⟩ (.temp ⟨1⟩) 4 .fnPtr) memFp ρ' m') ∧
    InstrStep ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 8 .whole))) (.load (t := .ptr) ⟨2⟩ (.temp ⟨1⟩) 4 .fnPtr) memFp ((ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 8 .whole))).set ⟨.ptr, ⟨2⟩⟩ (.ptr (.blk 0 0 .whole))) memFp := by
  have hb : memFp.blocks 0 = some arrFp := by simp [memFp]
  refine ⟨.ofLoad (Mem.Load.mk (.blk hb rfl rfl (by decide) (memFp_aligned 0 rfl)) hb (.fnWhole (by decide +kernel))) (by simp), ?_, ?_⟩
  · rintro ⟨_, _, h⟩
    cases h with
    | load he hl hnv =>
      have hq : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 0 .whole))) = some (.ptr (.blk 0 0 .whole)) := by decide
      rw [hq] at he; cases he
      obtain ⟨rfl, rfl⟩ := loadAt_blk hl
      exact hnv arrFp hb ((bytes_volBits _ rfl rfl (by decide)).2 ⟨4, by decide, by decide, by decide⟩)
  · refine .load (q := .blk 0 8 .whole) (by decide) (.ofLoad (Mem.Load.mk (.blk hb rfl rfl (by decide) (memFp_aligned 8 rfl)) hb (.fnWhole (by decide +kernel))) (by simp)) ?_
    intro blk h
    rw [hb] at h; cases h
    exact bytes_noVolBits _ rfl rfl (by decide) (by decide)

/-- `arr` declared of type `bytesObj` with two separated volatile
ranges, bytes `[0, 4)` and `[8, 12)`, as `struct { volatile int a; int b;
volatile int c; int d; }` has. -/
def arr2 : Block := { arr with ty := .declared (bytesObj fun j => decide (j < 4 ∨ (8 ≤ j ∧ j < 12))) }

def mem2 : Mem := { memArr with blocks := fun b => if b = 0 then some arr2 else none }

/-- An access to the third word hits the second range; one to the second
word hits neither. -/
theorem lc_noVolHit_two_ranges : ¬ NoVolHit mem2 0 8 4 ∧ NoVolHit mem2 0 4 4 := by
  have hb : mem2.blocks 0 = some arr2 := by simp [mem2]
  refine ⟨fun h => h arr2 hb ((bytes_volBits _ rfl rfl (by decide)).2 ⟨8, by decide, by decide, by decide⟩), ?_⟩
  intro blk h
  rw [hb] at h; cases h
  exact bytes_noVolBits _ rfl rfl (by decide) (by decide)

/-! ### Dynamic slots and `alloca` (milestone 9) -/

/-- A size: a constant of type `size_t`. -/
def szc (v : Nat) : Expr .size := .const (BitVec.ofNat 64 v)

/-- A function declaring the dynamic slots 3 (the byte template) and 10
(`unsigned char[•][•]`, `Cfg.SemTests.uc2N`). -/
def fnDyn : Func := { fnInt with dyns := [{ id := 3 }, { id := 10, type := Cfg.SemTests.uc2N }] }

def aDyn : Act := Act.start 0 fnDyn []

/-- `dynAlloc 3 4` begins the lifetime of a new instance of slot 3 (as C's
`vlaAllocV`): a block of 4 bytes at 16 (`allocDyn`), an `object true`
of the declared type `unsigned char[4]` (the byte template's instance,
`DynDecl.bytes`), which the activation now gives to slot 3. -/
theorem lc_dynAlloc (E : EnvSpec) (k : Cont) :
    Step [] E [] (.stmt (.dynAlloc 3 (szc 4) [szc 4]) k aDyn [] Mem.empty) none
      (.stmt .skip k { aDyn with slots := aDyn.slots.bind 3 0 } [] (allocDyn Mem.empty 4 (.object true) (Cfg.SemTests.dT 4)).1) ∧
    ((allocDyn Mem.empty 4 (.object true) (Cfg.SemTests.dT 4)).1.blocks 0).map (fun b => (b.size, b.align, b.kind)) = some (4, 16, .object true) :=
  ⟨.dynAlloc (sz := 4) (d := { id := 3 }) (by decide) rfl rfl rfl ⟨_, Cfg.SemTests.allocDyn_consistent 4 _ (by decide)⟩, rfl⟩

/-- A request of no bytes allocates one (`C.vlaBytes`). -/
theorem lc_dynAlloc_zero (E : EnvSpec) (k : Cont) :
    Step [] E [] (.stmt (.dynAlloc 3 (szc 0) [szc 0]) k aDyn [] Mem.empty) none
      (.stmt .skip k { aDyn with slots := aDyn.slots.bind 3 0 } [] (allocDyn Mem.empty 0 (.object true) (Cfg.SemTests.dT 0)).1) ∧
    ((allocDyn Mem.empty 0 (.object true) (Cfg.SemTests.dT 0)).1.blocks 0).map (·.size) = some 1 :=
  ⟨.dynAlloc (sz := 0) (d := { id := 3 }) (by decide) rfl rfl rfl ⟨_, Cfg.SemTests.allocDyn_consistent 0 _ (by decide)⟩, rfl⟩

/-- An indeterminate size is undefined (as C's `vlaAllocUB`). -/
theorem lc_dynAlloc_indet_ub (E : EnvSpec) (k : Cont) (m : Mem) :
    Step [] E [] (.stmt (.dynAlloc 3 (.temp ⟨0⟩) [.temp ⟨0⟩]) k aDyn [] m) none .wrong :=
  .dynAllocUB (d := { id := 3 }) rfl fun ⟨_, _, _, h, _⟩ => by cases h

/-- A memory where slot 3's instance, block 0, is a live 4-byte object:
a writable dynamic allocation with no declared type (`allocDyn`, kind
`object true`). -/
def mDyn : Mem := (allocDyn Mem.empty 4 (.object true)).1

def aDyn0 : Act := { aDyn with slots := fun s => if s = 3 then some 0 else none }

theorem mDyn_live : mDyn.isLiveObject 0 := ⟨_, rfl, rfl, rfl⟩

/-- `dynFree [3]` ends the lifetime of slot 3's instance (C's
`vlaFreeS`); with no instance it has no step. -/
theorem lc_dynFree (E : EnvSpec) (k : Cont) :
    Step [] E [] (.stmt (.dynFree [3]) k aDyn0 [] mDyn) none (.stmt .skip k aDyn0 [] (mDyn.freeAll [0])) ∧
    (mDyn.freeAll [0]).aliveB 0 = false ∧
    ∀ l s', ¬ Step [] E [] (.stmt (.dynFree [3]) k aDyn [] mDyn) l s' :=
  ⟨.dynFree rfl, rfl, fun _ _ h => by cases h with | dynFree h => cases h⟩

/-- `dynExit [3] (exit 0)` makes slot 3's instance the innermost scope of
the continuation (C's `vlaExitS`), so the `exit` frees it with the
scopes it leaves. -/
theorem lc_dynExit (E : EnvSpec) :
    Step [] E [] (.stmt (.dynExit [3] (.exit 0)) (.scope [1] (.block .stop)) aDyn0 [] mDyn) none
      (.stmt (.exit 0) (.scope [0] (.scope [1] (.block .stop))) aDyn0 [] mDyn) ∧
    (Cont.scope [0] (.scope [1] (.block .stop))).exitOut 0 = some ([0, 1], .stop) :=
  ⟨.dynExit rfl (by simp; exact mDyn_live), rfl⟩

/-- `x := alloca(4)` (C's `Step.alloca`): a new writable block, its pointer
in `x`, added to the outermost scope (the parameters', `Cont.addBase`),
so it dies last, when the activation returns. -/
theorem lc_alloca (E : EnvSpec) :
    Step [] E [] (.stmt (.alloca ⟨5⟩ (szc 4)) (.scope [2] (.block (.scope [1] .stop))) aDyn [] Mem.empty) none
      (.stmt .skip (.scope [2] (.block (.scope [1, 0] .stop)))
        { aDyn with temps := aDyn.temps.set ⟨.ptr, ⟨5⟩⟩ (.ptr (.blk 0 0 .whole)) } [] (allocDyn Mem.empty 4 (.object true)).1) ∧
    (Cont.scope [2] (.block (.scope [1, 0] .stop))).scopes = [2, 1, 0] :=
  ⟨.alloca (sz := 4) (by decide) ⟨_, Cfg.SemTests.allocDyn_consistent 4 _ (by decide)⟩, rfl⟩

/-- An `alloca` of an indeterminate size is undefined (as C's `allocaUB`). -/
theorem lc_alloca_indet_ub (E : EnvSpec) (k : Cont) (m : Mem) :
    Step [] E [] (.stmt (.alloca ⟨5⟩ (.temp ⟨0⟩)) k aDyn [] m) none .wrong :=
  .allocaUB fun ⟨_, h, _⟩ => by cases h

/-- `&a[1] + k * 4` with the run-time stride 4 (`ptrAddDyn`, as C's
`vmPtrAdd`): the one 32-bit pattern `0xFFFFFFFF`, as an IR constant of
type `int`, represents `-1` (two's complement, C17 6.2.6.2), giving
`&a[0]`, but as one of type `unsigned int` represents `UINT_MAX`, beyond
the array: no step. (The C token `0xFFFFFFFF` itself has type `unsigned
int` on this target, C17 6.4.4.1p5; no conversion is involved here.) -/
theorem lc_ptrAddDyn_unsigned_index :
    (∃ m', InstrStep ctxArr ρ₁ (.ptrAddDyn ⟨2⟩ (.temp ⟨1⟩) (.const (s := true) (w := .b32) (BitVec.allOnes 32)) false (szc 4))
      memArr (ρ₁.set ⟨.ptr, ⟨2⟩⟩ (.ptr (.blk 0 0 .whole))) m') ∧
    ¬ ∃ ρ' m', InstrStep ctxArr ρ₁ (.ptrAddDyn ⟨2⟩ (.temp ⟨1⟩) (.const (s := false) (w := .b32) (BitVec.allOnes 32)) false (szc 4))
      memArr ρ' m' := by
  refine ⟨⟨_, InstrStep.ptrAddDyn (q := .blk 0 4 .whole) (n := -1) (sz := 4) (by decide) (by decide) (by decide)
    (.blk (blk := arr) (by simp [memArr]) rfl rfl (by decide) (by decide) (by decide))⟩, ?_⟩
  rintro ⟨ρ', m', h⟩
  cases h with
  | ptrAddDyn hp hk hs hadd =>
    have e1 : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr ρ₁ = some (.ptr (.blk 0 4 .whole)) := by decide
    have e2 : (Expr.const (s := false) (w := .b32) (BitVec.allOnes 32)).eval ctxArr ρ₁ = some (.int 4294967295) := by decide
    have e3 : (szc 4).eval ctxArr ρ₁ = some (.int 4) := by decide
    rw [e1] at hp; rw [e2] at hk; rw [e3] at hs
    cases hp; cases hk; cases hs
    cases hadd with
    | blk hb _ _ _ _ h₂ => simp [memArr] at hb; subst hb; simp [arr] at h₂

/-- A stride that wraps to 0 at `size_t` (`2 ^ 63 * 2`) moves the pointer
by nothing, whatever the index. -/
theorem lc_ptrAddDyn_zero_stride :
    ∃ m', InstrStep ctxArr ρ₁ (.ptrAddDyn ⟨2⟩ (.temp ⟨1⟩) (ci 3) false (.bin .mul (szc (2 ^ 63)) (szc 2)))
      memArr (ρ₁.set ⟨.ptr, ⟨2⟩⟩ (.ptr (.blk 0 4 .whole))) m' :=
  ⟨_, InstrStep.ptrAddDyn (q := .blk 0 4 .whole) (n := 3) (sz := 0) (by decide) (by decide) (by decide)
    (.blk (blk := arr) (by simp [memArr]) rfl rfl (by decide) (by decide) (by decide))⟩

/-- `sub`: `&a[2] - 1` with the stride 4 is `&a[1]`. -/
theorem lc_ptrAddDyn_sub :
    ∃ m', InstrStep ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 8 .whole))) (.ptrAddDyn ⟨2⟩ (.temp ⟨1⟩) (ci 1) true (szc 4))
      memArr ((ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 8 .whole))).set ⟨.ptr, ⟨2⟩⟩ (.ptr (.blk 0 4 .whole))) m' :=
  ⟨_, InstrStep.ptrAddDyn (q := .blk 0 8 .whole) (n := 1) (sz := 4) (by decide) (by decide) (by decide)
    (.blk (blk := arr) (by simp [memArr]) rfl rfl (by decide) (by decide) (by decide))⟩

/-- Temporaries 1 and 2 hold `&a[2]` and `&a[0]`. -/
abbrev ρ₂ : Cfg.Temps := (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 8 .whole))).set ⟨.ptr, ⟨2⟩⟩ (.ptr (.blk 0 0 .whole))

theorem memArr_live : memArr.isLiveObject 0 := ⟨arr, by simp [memArr], rfl, rfl⟩

/-- `(&a[2] - &a[0]) / stride` (`ptrDiffDyn`, as C's `vmPtrDiff`): 2 at
the stride 4; no step at the stride 3, which does not divide the 8 bytes,
nor at the stride 0. -/
theorem lc_ptrDiffDyn :
    InstrStep ctxArr ρ₂ (.ptrDiffDyn ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨2⟩) (szc 4)) memArr (ρ₂.set ⟨.offset, ⟨3⟩⟩ (.int 2)) memArr ∧
    ¬ (∃ ρ' m', InstrStep ctxArr ρ₂ (.ptrDiffDyn ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨2⟩) (szc 3)) memArr ρ' m') ∧
    ¬ (∃ ρ' m', InstrStep ctxArr ρ₂ (.ptrDiffDyn ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨2⟩) (szc 0)) memArr ρ' m') := by
  have e1 : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr ρ₂ = some (.ptr (.blk 0 8 .whole)) := by decide
  have e2 : (Expr.temp (t := .ptr) ⟨2⟩).eval ctxArr ρ₂ = some (.ptr (.blk 0 0 .whole)) := by decide
  refine ⟨InstrStep.ptrDiffDyn (o₁ := 8) (o₂ := 0) (sz := 4) e1 e2 (by decide) (.blk memArr_live) (by decide) (by decide)
    (by decide), ?_, ?_⟩ <;> rintro ⟨ρ', m', h⟩ <;> cases h with
  | ptrDiffDyn hp hq hs hso hpos hmod _ =>
    rw [e1] at hp; rw [e2] at hq
    cases hp; cases hq
    first
      | (have e3 : (szc 3).eval ctxArr ρ₂ = some (.int 3) := by decide
         rw [e3] at hs; cases hs; cases hso; exact absurd hmod (by decide))
      | (have e3 : (szc 0).eval ctxArr ρ₂ = some (.int 0) := by decide
         rw [e3] at hs; cases hs; exact absurd hpos (by decide))

/-! #### Milestone 9: more allocation, cleanup, `alloca` and pointer cases -/

/-- A size whose evaluation fails: `1 / 0` at `size_t` (C17 6.5.5p5). -/
def szFail : Expr .size := .bin .div (szc 1) (szc 0)

theorem szFail_eval : szFail.eval (aDyn.ctx []) aDyn.temps = none := by decide

/-- A declared dynamic allocation whose size does not evaluate is
undefined; an undeclared slot has no step, whatever its size. -/
theorem lc_dynAlloc_fail_size (E : EnvSpec) (k : Cont) (m : Mem) (l : Option Event) (s' : State) :
    Step [] E [] (.stmt (.dynAlloc 3 szFail [szFail]) k aDyn [] m) none .wrong ∧
      ¬ Step [] E [] (.stmt (.dynAlloc 5 szFail [szFail]) k aDyn [] m) l s' ∧
      ¬ Step [] E [] (.stmt (.dynAlloc 5 (szc 4) [szc 4]) k aDyn [] m) l s' := by
  refine ⟨.dynAllocUB (d := { id := 3 }) rfl fun ⟨_, _, _, h, _⟩ => ?_, fun h => ?_, fun h => ?_⟩
  · rw [szFail_eval] at h; cases h
  all_goals cases h with
    | dynAlloc _ hd _ _ _ => cases hd
    | dynAllocUB hd _ => cases hd

/-- A valid size with a dimension that is indeterminate (`.undef`) or
does not evaluate (`1 / 0`, the production evaluator, `szFail_eval`): a
declared dynamic allocation is undefined (`evalDims` fails); an
undeclared slot has no step, even then. -/
theorem lc_dynAlloc_bad_dim (E : EnvSpec) (k : Cont) (m : Mem) (l : Option Event) (s' : State) :
    Step [] E [] (.stmt (.dynAlloc 3 (szc 4) [.temp ⟨0⟩]) k aDyn [] m) none .wrong ∧
      Step [] E [] (.stmt (.dynAlloc 3 (szc 4) [szFail]) k aDyn [] m) none .wrong ∧
      ¬ Step [] E [] (.stmt (.dynAlloc 5 (szc 4) [.temp ⟨0⟩]) k aDyn [] m) l s' ∧
      ¬ Step [] E [] (.stmt (.dynAlloc 5 (szc 4) [szFail]) k aDyn [] m) l s' := by
  refine ⟨.dynAllocUB (d := { id := 3 }) rfl fun ⟨_, _, _, _, h, _⟩ => ?_,
    .dynAllocUB (d := { id := 3 }) rfl fun ⟨_, _, _, _, h, _⟩ => ?_, fun h => ?_, fun h => ?_⟩
  · cases h
  · simp only [evalDims, szFail_eval] at h; cases h
  all_goals cases h with
    | dynAlloc _ hd _ _ _ => cases hd
    | dynAllocUB hd _ => cases hd

/-- A failing dimension after one that evaluates: slot 10
(`unsigned char[•][•]`) of 6 bytes with `[2, 1 / 0]` (the production
evaluator, `szFail_eval`) is undefined; the undeclared slot 5 has no
step, even then. -/
theorem lc_dynAlloc_bad_second_dim (E : EnvSpec) (k : Cont) (m : Mem) (l : Option Event) (s' : State) :
    Step [] E [] (.stmt (.dynAlloc 10 (szc 6) [szc 2, szFail]) k aDyn [] m) none .wrong ∧
      ¬ Step [] E [] (.stmt (.dynAlloc 5 (szc 6) [szc 2, szFail]) k aDyn [] m) l s' := by
  refine ⟨.dynAllocUB (d := { id := 10, type := Cfg.SemTests.uc2N }) rfl fun ⟨_, _, _, _, h, _⟩ => ?_, fun h => ?_⟩
  · rw [evalDims_none (ev := Expr.eval (aDyn.ctx []) aDyn.temps) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      szFail_eval] at h; cases h
  · cases h with
    | dynAlloc _ hd _ _ _ => cases hd
    | dynAllocUB hd _ => cases hd

/-- A block no placement can hold (`2 ^ 64 - 1` bytes) is undefined, for
`dynAlloc` and `alloca` alike. -/
theorem lc_unplaceable_ub (E : EnvSpec) (k : Cont) (m : Mem) :
    Step [] E [] (.stmt (.dynAlloc 3 (szc (2 ^ 64 - 1)) [szc (2 ^ 64 - 1)]) k aDyn [] m) none .wrong ∧
      Step [] E [] (.stmt (.alloca ⟨5⟩ (szc (2 ^ 64 - 1))) k aDyn [] m) none .wrong := by
  have e : (szc (2 ^ 64 - 1)).eval (aDyn.ctx []) aDyn.temps = some (.int (2 ^ 64 - 1)) := by decide
  refine ⟨.dynAllocUB (d := { id := 3 }) rfl ?_, .allocaUB ?_⟩
  · rintro ⟨n, _, _, hn, -, -, pl, hpl, -⟩
    rw [e] at hn; cases hn
    have := (hpl m.next _ (by simp [allocDyn, Mem.alloc, Mem.update]; rfl)).2.2.1.2.1
    simp only [C.vlaBytes, Mem.addrBound, DynDecl.align] at this; omega
  · rintro ⟨n, hn, pl, hpl, -⟩
    rw [e] at hn; cases hn
    have := (hpl m.next _ (by simp [allocDyn, Mem.alloc, Mem.update]; rfl)).2.2.1.2.1
    simp only [C.vlaBytes, Mem.addrBound, DynDecl.align] at this; omega

/-- A function declaring the writable dynamic slots 3 and 4, and the
static slot 0. -/
def fnDynW : Func := { fnInt with slots := [slot0], dyns := [{ id := 3 }, { id := 4 }] }

/-- Slots 3 and 4 with live instances, blocks 0 and 1 (`Cfg.SemTests.mD2`,
two writable `allocDyn` blocks, as `dynAlloc` makes them for `fnDynW`). -/
def aD2 : Act := { Act.start 0 fnDynW [] with slots := fun s => if s = 3 then some 0 else if s = 4 then some 1 else none }

/-- `dynFree` ends the instances in its list's order, not by block
number: `dynFree [4, 3]` kills block 1 at clock 2, then block 0 at 3;
`dynFree [3, 4]` the reverse. -/
theorem lc_dynFree_two (E : EnvSpec) (k : Cont) :
    ∃ m₁ m₂, Step [] E [] (.stmt (.dynFree [4, 3]) k aD2 [] Cfg.SemTests.mD2) none (.stmt .skip k aD2 [] m₁) ∧
      Step [] E [] (.stmt (.dynFree [3, 4]) k aD2 [] Cfg.SemTests.mD2) none (.stmt .skip k aD2 [] m₂) ∧
      (m₁.blocks 1).bind (·.died) = some 2 ∧ (m₁.blocks 0).bind (·.died) = some 3 ∧
      (m₂.blocks 0).bind (·.died) = some 2 ∧ (m₂.blocks 1).bind (·.died) = some 3 :=
  ⟨_, _, .dynFree rfl, .dynFree rfl, by decide, by decide, by decide, by decide⟩

theorem mD2_live (b : BlockId) (hb : b = 0 ∨ b = 1) : Cfg.SemTests.mD2.isLiveObject b := by
  rcases hb with rfl | rfl <;> exact ⟨_, rfl, rfl, rfl⟩

/-- `dynExit [3, 4] (exit 0)`: the instances become the innermost scope,
and the `exit` frees them with the scopes it leaves, in the wrapper's
order (block 0 at clock 2, block 1 at 3); `dynExit [4, 3]` the reverse,
not by block number. -/
theorem lc_dynExit_frees (E : EnvSpec) :
    ∃ m₁ m₂, Step [] E [] (.stmt (.dynExit [3, 4] (.exit 0)) (.block .stop) aD2 [] Cfg.SemTests.mD2) none
        (.stmt (.exit 0) (.scope [0, 1] (.block .stop)) aD2 [] Cfg.SemTests.mD2) ∧
      Step [] E [] (.stmt (.exit 0) (.scope [0, 1] (.block .stop)) aD2 [] Cfg.SemTests.mD2) none (.stmt .skip .stop aD2 [] m₁) ∧
      (m₁.blocks 0).bind (·.died) = some 2 ∧ (m₁.blocks 1).bind (·.died) = some 3 ∧
      Step [] E [] (.stmt (.dynExit [4, 3] (.exit 0)) (.block .stop) aD2 [] Cfg.SemTests.mD2) none
        (.stmt (.exit 0) (.scope [1, 0] (.block .stop)) aD2 [] Cfg.SemTests.mD2) ∧
      Step [] E [] (.stmt (.exit 0) (.scope [1, 0] (.block .stop)) aD2 [] Cfg.SemTests.mD2) none (.stmt .skip .stop aD2 [] m₂) ∧
      (m₂.blocks 1).bind (·.died) = some 2 ∧ (m₂.blocks 0).bind (·.died) = some 3 :=
  ⟨_, _, .dynExit rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact fun b hb => mD2_live b hb),
    .exit rfl, by decide, by decide,
    .dynExit rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro b (rfl | rfl) <;> exact mD2_live _ (by simp)),
    .exit rfl, by decide, by decide⟩

/-- A slot still bound to an instance that a `dynFree` ended has no
`dynExit` step: the wrapper needs live instances. -/
theorem lc_dynExit_dead_stuck (E : EnvSpec) (l : Option Event) (s' : State) :
    ¬ Step [] E [] (.stmt (.dynExit [3] (.exit 0)) (.block .stop) aD2 [] (Cfg.SemTests.mD2.freeAll [0])) l s' := by
  intro h
  cases h with
  | dynExit hm hl =>
    cases hm
    obtain ⟨blk, hb, ha, -⟩ := hl 0 (by simp)
    simp [Mem.freeAll, Mem.free, Mem.update, Cfg.SemTests.mD2, allocDyn, Mem.alloc, Mem.empty] at hb
    subst hb; simp at ha

/-- Two zero-byte `alloca`s after block 0, a stand-in for a parameter's
instance placed by hand in the base scope (`aDyn` has no parameters and
binds no slot): two distinct live one-byte blocks at the end of that
scope; falling off the end frees the scope in order (block 0 at clock 3,
then the `alloca` blocks, 4 and 5) before the return. -/
theorem lc_alloca_zero_fallthrough (E : EnvSpec) :
    ∃ m', Step [] E [] (.stmt (.alloca ⟨5⟩ (szc 0)) (.seq (.alloca ⟨5⟩ (szc 0)) (.scope [0] .stop)) aDyn [] Cfg.SemTests.mem1)
        none (.stmt .skip (.seq (.alloca ⟨5⟩ (szc 0)) (.scope [0, 1] .stop))
          { aDyn with temps := aDyn.temps.set ⟨.ptr, ⟨5⟩⟩ (.ptr (.blk 1 0 .whole)) } [] Cfg.SemTests.mZ1) ∧
      Step [] E [] (.stmt (.alloca ⟨5⟩ (szc 0)) (.scope [0, 1] .stop) { aDyn with temps := aDyn.temps.set ⟨.ptr, ⟨5⟩⟩ (.ptr (.blk 1 0 .whole)) } []
          Cfg.SemTests.mZ1) none
        (.stmt .skip (.scope [0, 1, 2] .stop)
          { aDyn with temps := (aDyn.temps.set ⟨.ptr, ⟨5⟩⟩ (.ptr (.blk 1 0 .whole))).set ⟨.ptr, ⟨5⟩⟩ (.ptr (.blk 2 0 .whole)) } [] Cfg.SemTests.mZ2) ∧
      Step [] E [] (.stmt .skip (.scope [0, 1, 2] .stop)
          { aDyn with temps := (aDyn.temps.set ⟨.ptr, ⟨5⟩⟩ (.ptr (.blk 1 0 .whole))).set ⟨.ptr, ⟨5⟩⟩ (.ptr (.blk 2 0 .whole)) } [] Cfg.SemTests.mZ2)
        none (.stmt .skip .stop
          { aDyn with temps := (aDyn.temps.set ⟨.ptr, ⟨5⟩⟩ (.ptr (.blk 1 0 .whole))).set ⟨.ptr, ⟨5⟩⟩ (.ptr (.blk 2 0 .whole)) } [] m') ∧
      (Cfg.SemTests.mZ2.blocks 1).map (fun b => (b.size, b.alive)) = some (1, true) ∧
      (Cfg.SemTests.mZ2.blocks 2).map (fun b => (b.size, b.alive)) = some (1, true) ∧
      (m'.blocks 0).bind (·.died) = some 3 ∧ (m'.blocks 1).bind (·.died) = some 4 ∧ (m'.blocks 2).bind (·.died) = some 5 :=
  ⟨_, .alloca (sz := 0) (by decide)
      ⟨_, Cfg.SemTests.consistent_spread (Cfg.SemTests.spread_mem1.allocDyn (by decide) _)⟩,
    .alloca (sz := 0) (by decide)
      ⟨_, Cfg.SemTests.consistent_spread ((Cfg.SemTests.spread_mem1.allocDyn (by decide) _).allocDyn (by decide) _)⟩,
    .skipScope, by decide, by decide, by decide, by decide, by decide⟩

/-- The displacement is the exact product: index `2 ^ 63` at the stride
2 is `2 ^ 64` bytes, beyond the array (a wrapped 64-bit product would be
0, leaving the pointer unchanged): no step. -/
theorem lc_ptrAddDyn_exact_product :
    ¬ ∃ ρ' m', InstrStep ctxArr ρ₁ (.ptrAddDyn ⟨2⟩ (.temp ⟨1⟩) (szc (2 ^ 63)) false (szc 2)) memArr ρ' m' := by
  rintro ⟨ρ', m', h⟩
  cases h with
  | ptrAddDyn hp hk hs hadd =>
    have e1 : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr ρ₁ = some (.ptr (.blk 0 4 .whole)) := by decide
    have e2 : (szc (2 ^ 63)).eval ctxArr ρ₁ = some (.int (2 ^ 63)) := by decide
    have e3 : (szc 2).eval ctxArr ρ₁ = some (.int 2) := by decide
    rw [e1] at hp; rw [e2] at hk; rw [e3] at hs
    cases hp; cases hk; cases hs
    cases hadd with
    | blk hb _ _ _ _ h₂ => simp [memArr] at hb; subst hb; simp [arr] at h₂

theorem memAmb_norm : memAmb.norm (.amb 0 1 0 .whole) = .amb 0 1 0 .whole := by
  simp [Mem.norm, Mem.choiceOf, memAmb, Mem.aliveB, arr, arrInt]

/-- Through the pointer ambiguous between one past block 0 and the start
of block 1, `+ 1` at the stride 2 is 2 bytes into block 1, and commits
the pointer's class to block 1 (`commitAdd`, as C's `vmPtrAdd`). -/
theorem lc_ptrAddDyn_commits :
    InstrStep ctxArr ρAmb (.ptrAddDyn ⟨2⟩ (.temp ⟨1⟩) (ci 1) false (szc 2)) memAmb
      (ρAmb.set ⟨.ptr, ⟨2⟩⟩ (.ptr (.blk 1 2 .whole))) (memAmb.commitAdd (.amb 0 1 0 .whole) 2) ∧
    (memAmb.commitAdd (.amb 0 1 0 .whole) 2).ambChoice 0 = some true :=
  ⟨InstrStep.ptrAddDyn (q := .amb 0 1 0 .whole) (n := 1) (sz := 2) (by decide) (by decide) (by decide)
    (by rw [memAmb_norm]; exact .ambUp (blk := arrInt) (by simp [memAmb]) rfl (by decide) (by decide)),
    by simp [Mem.commitAdd, Mem.commit, Mem.choiceOf, memAmb]⟩

/-- `(&a[2] - &a[2]) / 0`: no step, by the positive-stride condition alone
(the byte difference 0 is divisible by anything); `(&a[0] - &a[2]) / 4`
is `-2`. -/
theorem lc_ptrDiffDyn_zero_reversed :
    ¬ (∃ ρ' m', InstrStep ctxArr ρ₂ (.ptrDiffDyn ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨1⟩) (szc 0)) memArr ρ' m') ∧
    InstrStep ctxArr ρ₂ (.ptrDiffDyn ⟨3⟩ (.temp ⟨2⟩) (.temp ⟨1⟩) (szc 4)) memArr (ρ₂.set ⟨.offset, ⟨3⟩⟩ (.int (-2))) memArr := by
  have e1 : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr ρ₂ = some (.ptr (.blk 0 8 .whole)) := by decide
  have e2 : (Expr.temp (t := .ptr) ⟨2⟩).eval ctxArr ρ₂ = some (.ptr (.blk 0 0 .whole)) := by decide
  refine ⟨?_, InstrStep.ptrDiffDyn (o₁ := 0) (o₂ := 8) (sz := 4) e2 e1 (by decide) (.blk memArr_live) (by decide)
    (by decide) (by decide)⟩
  rintro ⟨ρ', m', h⟩
  cases h with
  | ptrDiffDyn _ _ hs _ hpos _ _ =>
    have e3 : (szc 0).eval ctxArr ρ₂ = some (.int 0) := by decide
    rw [e3] at hs; cases hs; exact absurd hpos (by decide)

/-- Temporary 1 ambiguous between blocks 0 and 1 of `memAmb`, temporary
2 at byte 4 of block 1. -/
abbrev ρAmb2 : Cfg.Temps := ρAmb.set ⟨.ptr, ⟨2⟩⟩ (.ptr (.blk 1 4 .whole))

theorem memAmb_live1 : memAmb.isLiveObject 1 := ⟨arrInt, by simp [memAmb], rfl, rfl⟩

/-- The difference of the ambiguous pointer and a pointer into block 1
resolves it to the start of block 1 (`SameObj.ambSecond`, the memory
committed): `(0 - 4) / 4 = -1`. -/
theorem lc_ptrDiffDyn_commits :
    InstrStep ctxArr ρAmb2 (.ptrDiffDyn ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨2⟩) (szc 4)) memAmb
      (ρAmb2.set ⟨.offset, ⟨3⟩⟩ (.int (-1))) (memAmb.commit (.amb 0 1 0 .whole) true) :=
  InstrStep.ptrDiffDyn (pv := .amb 0 1 0 .whole) (qv := .blk 1 4 .whole) (o₁ := 0) (o₂ := 4) (sz := 4) (bk := 1) (by decide) (by decide) (by decide)
    (by rw [memAmb_norm]; exact .ambSecond memAmb_live1) (by decide) (by decide) (by decide)

/-! #### Milestone 9: the wrapped return, rebinding, failed sizes and pointer ranges -/

/-- `int a[n]; { int x = 1; return x; }` (docs/design/VLA.md section 4.2):
`a`, slot 3, is block 0, `x`, slot 0, block 1 (`Cfg.SemTests.memAX`). -/
def aAX : Act := { Act.start 0 fnDynW [] with slots := fun s => if s = 3 then some 0 else if s = 0 then some 1 else none }

theorem memAX_live0 : Cfg.SemTests.memAX.isLiveObject 0 := ⟨_, rfl, rfl, rfl⟩

/-- The return leaves `a`'s scope, so the wrapper `dynExit [3]` makes `a`'s
instance the innermost scope (`x`'s block, then the parameters', outside
it); the value is evaluated, and the return frees `a` (clock 2) before
`x` (clock 3), as C's `vlaExitS` and `retInternal` do (C17 6.2.4p7,
6.8.6.4p3). -/
theorem lc_dynExit_ret (E : EnvSpec) (k₀ : Cont) (a₀ : Act) :
    ∃ m', Step [] E [] (.stmt (.dynExit [3] (.ret (some ⟨_, ci 1⟩))) (.scope [1] (.scope [] .stop)) aAX
          [.internal none k₀ a₀] Cfg.SemTests.memAX) none
        (.stmt (.ret (some ⟨_, ci 1⟩)) (.scope [0] (.scope [1] (.scope [] .stop))) aAX [.internal none k₀ a₀] Cfg.SemTests.memAX) ∧
      Step [] E [] (.stmt (.ret (some ⟨_, ci 1⟩)) (.scope [0] (.scope [1] (.scope [] .stop))) aAX [.internal none k₀ a₀]
          Cfg.SemTests.memAX) none
        (.ret (.int 1) (.scope [0] (.scope [1] (.scope [] .stop))) aAX [.internal none k₀ a₀] Cfg.SemTests.memAX) ∧
      Step [] E [] (.ret (.int 1) (.scope [0] (.scope [1] (.scope [] .stop))) aAX [.internal none k₀ a₀] Cfg.SemTests.memAX)
        none (.stmt .skip k₀ (a₀.setDst none (.int 1)) [] m') ∧
      (m'.blocks 0).bind (·.died) = some 2 ∧ (m'.blocks 1).bind (·.died) = some 3 :=
  ⟨_, .dynExit rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro b rfl; exact memAX_live0),
    .retSome (by decide), .retInternal (by simp [Val.Indet]),
    by simp [Cont.scopes, aAX, Act.start, Cfg.SemTests.memAX, allocDyn, Mem.freeAll, Mem.free, Mem.alloc, Mem.update, Mem.empty],
    by simp [Cont.scopes, aAX, Act.start, Cfg.SemTests.memAX, allocDyn, Mem.freeAll, Mem.free, Mem.alloc, Mem.update, Mem.empty]⟩

/-- A `dynExit` naming a slot with no instance has no step (the
activation binds no block to it: `ss.mapM a.slots` fails). -/
theorem lc_dynExit_unbound_stuck (E : EnvSpec) (k : Cont) (l : Option Event) (s' : State) :
    ¬ Step [] E [] (.stmt (.dynExit [3] (.exit 0)) k aDyn [] mDyn) l s' := by
  intro h
  cases h with
  | dynExit hm _ => cases hm

/-- An `alloca` whose size does not evaluate (`1 / 0`) is undefined, and
has no successful step: a failed evaluation is not a size of 0. -/
theorem lc_alloca_fail_size (E : EnvSpec) (k : Cont) (m : Mem) (k' : Cont) (a' : Act) (m' : Mem) :
    Step [] E [] (.stmt (.alloca ⟨5⟩ szFail) k aDyn [] m) none .wrong ∧
      ¬ Step [] E [] (.stmt (.alloca ⟨5⟩ szFail) k aDyn [] m) none (.stmt .skip k' a' [] m') :=
  ⟨.allocaUB fun ⟨_, h, _⟩ => (by rw [szFail_eval] at h; cases h),
    fun h => by cases h with | alloca hv _ => rw [szFail_eval] at hv; cases hv⟩

/-- The memories after slot 3's first instance (block 0) was allocated,
then freed, then a second allocated (block 1). -/
def mLR1 : Mem := (allocDyn Mem.empty 4 (.object true) (Cfg.SemTests.dT 4)).1
def mLR2 : Mem := mLR1.freeAll [0]
def mLR3 : Mem := (allocDyn mLR2 4 (.object true) (Cfg.SemTests.dT 4)).1

/-- Executing a VLA declaration again after its instance's end (C17
6.2.4p7): `dynAlloc 3`, `dynFree [3]`, `dynAlloc 3` rebinds slot 3 to the
new block 1, the dead block 0 left behind. -/
theorem lc_dynAlloc_rebinds (E : EnvSpec) (k : Cont) :
    ∃ a₁ a₂, Step [] E [] (.stmt (.dynAlloc 3 (szc 4) [szc 4]) k aDyn [] Mem.empty) none (.stmt .skip k a₁ [] mLR1) ∧
      Step [] E [] (.stmt (.dynFree [3]) k a₁ [] mLR1) none (.stmt .skip k a₁ [] mLR2) ∧
      Step [] E [] (.stmt (.dynAlloc 3 (szc 4) [szc 4]) k a₁ [] mLR2) none (.stmt .skip k a₂ [] mLR3) ∧
      a₁.slots 3 = some 0 ∧ a₂.slots 3 = some 1 ∧ mLR3.aliveB 0 = false ∧ mLR3.aliveB 1 = true :=
  ⟨_, _, .dynAlloc (sz := 4) (d := { id := 3 }) (by decide) rfl rfl rfl
      ⟨_, Cfg.SemTests.consistent_spread (Cfg.SemTests.spread_empty.allocDyn (by decide) _)⟩,
    .dynFree rfl,
    .dynAlloc (sz := 4) (d := { id := 3 }) (by decide) rfl rfl rfl
      ⟨_, Cfg.SemTests.consistent_spread ((Cfg.SemTests.spread_empty.allocDyn (by decide) _).freeAll [0] |>.allocDyn
        (by decide) _)⟩,
    rfl, rfl, rfl, rfl⟩

/-- **Each instance has its own shape** (C17 6.2.4p7, 6.7.6.2p5): slot
10 allocated with `[2, 3]`, freed, and allocated again with `[3, 2]`:
the new block 1 is `unsigned char[3][2]`, the dead block 0 keeps
`unsigned char[2][3]` (`Cfg.SemTests.mS1`, `mS2`, `mS3`). -/
theorem lc_dynAlloc_rebinds_shapes (E : EnvSpec) (k : Cont) :
    ∃ a₁ a₂, Step [] E [] (.stmt (.dynAlloc 10 (szc 6) [szc 2, szc 3]) k aDyn [] Mem.empty) none
        (.stmt .skip k a₁ [] Cfg.SemTests.mS1) ∧
      Step [] E [] (.stmt (.dynFree [10]) k a₁ [] Cfg.SemTests.mS1) none (.stmt .skip k a₁ [] Cfg.SemTests.mS2) ∧
      Step [] E [] (.stmt (.dynAlloc 10 (szc 6) [szc 3, szc 2]) k a₁ [] Cfg.SemTests.mS2) none
        (.stmt .skip k a₂ [] Cfg.SemTests.mS3) ∧
      a₁.slots 10 = some 0 ∧ a₂.slots 10 = some 1 ∧ Cfg.SemTests.mS3.aliveB 0 = false ∧
      (Cfg.SemTests.mS3.blocks 0).map (·.ty) = some (({} : ObjTables).declTy 0 (Cfg.SemTests.uc2 2 3)) ∧
      (Cfg.SemTests.mS3.blocks 1).map (·.ty) = some (({} : ObjTables).declTy 0 (Cfg.SemTests.uc2 3 2)) :=
  ⟨_, _, .dynAlloc (sz := 6) (d := { id := 10, type := Cfg.SemTests.uc2N }) (ds := [2, 3]) (by decide) rfl (by decide) (by decide)
      ⟨_, Cfg.SemTests.consistent_spread (Cfg.SemTests.spread_empty.allocDyn (by decide) _)⟩,
    .dynFree rfl,
    .dynAlloc (sz := 6) (d := { id := 10, type := Cfg.SemTests.uc2N }) (ds := [3, 2]) (by decide) rfl (by decide) (by decide)
      ⟨_, Cfg.SemTests.consistent_spread ((Cfg.SemTests.spread_empty.allocDyn (by decide) _).freeAll [0] |>.allocDyn
        (by decide) _)⟩,
    rfl, rfl, rfl, rfl, rfl⟩

/-- Temporaries 1 and 2 at byte 2 of the distinct live blocks 0 and 1 of
`memAmb`. -/
abbrev ρDist : Cfg.Temps := (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 2 .whole))).set ⟨.ptr, ⟨2⟩⟩ (.ptr (.blk 1 2 .whole))

/-- Equal offsets in distinct objects have no difference (C17 6.5.6p9):
no step, although the byte difference would be 0. -/
theorem lc_ptrDiffDyn_distinct :
    ¬ ∃ ρ' m', InstrStep ctxArr ρDist (.ptrDiffDyn ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨2⟩) (szc 1)) memAmb ρ' m' := by
  rintro ⟨ρ', m', h⟩
  cases h with
  | ptrDiffDyn hp hq _ hso _ _ _ =>
    have e1 : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr ρDist = some (.ptr (.blk 0 2 .whole)) := by decide
    have e2 : (Expr.temp (t := .ptr) ⟨2⟩).eval ctxArr ρDist = some (.ptr (.blk 1 2 .whole)) := by decide
    rw [e1] at hp; rw [e2] at hq
    cases hp; cases hq
    cases hso

/-- A block of `2 ^ 63` bytes. Not consistent (the address space is
`2 ^ 47` bytes, `Mem.addrBound`), which `InstrStep` does not ask: the
range of the result is then `ptrDiffDyn`'s own premise. -/
def memBig : Mem := { memArr with blocks := fun b => if b = 0 then some { arr with size := 2 ^ 63 } else none }

theorem memBig_live : memBig.isLiveObject 0 := ⟨_, rfl, rfl, rfl⟩

/-- Temporaries 1 and 2 at the end and the start of `memBig`'s block. -/
abbrev ρBig : Cfg.Temps := (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 (2 ^ 63) .whole))).set ⟨.ptr, ⟨2⟩⟩ (.ptr (.blk 0 0 .whole))

/-- At the stride 1, the difference `2 ^ 63` is beyond `ptrdiff_t`: no
step (C17 6.5.6p9); the reversed difference, `-2 ^ 63`, fits. -/
theorem lc_ptrDiffDyn_range :
    ¬ (∃ ρ' m', InstrStep ctxArr ρBig (.ptrDiffDyn ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨2⟩) (szc 1)) memBig ρ' m') ∧
    InstrStep ctxArr ρBig (.ptrDiffDyn ⟨3⟩ (.temp ⟨2⟩) (.temp ⟨1⟩) (szc 1)) memBig
      (ρBig.set ⟨.offset, ⟨3⟩⟩ (.int (-2 ^ 63))) memBig := by
  have e1 : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr ρBig = some (.ptr (.blk 0 (2 ^ 63) .whole)) := by decide
  have e2 : (Expr.temp (t := .ptr) ⟨2⟩).eval ctxArr ρBig = some (.ptr (.blk 0 0 .whole)) := by decide
  have e3 : (szc 1).eval ctxArr ρBig = some (.int 1) := by decide
  refine ⟨?_, ?_⟩
  · rintro ⟨ρ', m', h⟩
    cases h with
    | ptrDiffDyn hp hq hs hso _ _ hfit =>
      rw [e1] at hp; rw [e2] at hq; rw [e3] at hs
      cases hp; cases hq; cases hs
      cases hso
      exact absurd hfit (by decide)
  · have h := InstrStep.ptrDiffDyn (X := ctxArr) (ρ := ρBig) (x := ⟨3⟩) (p := .temp ⟨2⟩) (q := .temp ⟨1⟩) (stride := szc 1)
      (o₁ := 0) (o₂ := 2 ^ 63) (sz := 1) e2 e1 e3 (.blk memBig_live) (by decide) (by decide) (by decide)
    have e : (((0 : Nat) : Int) - ((2 ^ 63 : Nat) : Int)) / 1 = -2 ^ 63 := by decide
    rwa [e] at h

/-- A zero displacement (index 3 at the stride 0) through the pointer
ambiguous between one past block 0 and the start of block 1 leaves it
ambiguous, the memory unchanged (`PtrAdd.ambZero`, no commitment); every
step does so. -/
theorem lc_ptrAddDyn_zero_amb :
    InstrStep ctxArr ρAmb (.ptrAddDyn ⟨2⟩ (.temp ⟨1⟩) (ci 3) false (szc 0)) memAmb
      (ρAmb.set ⟨.ptr, ⟨2⟩⟩ (.ptr (.amb 0 1 0 .whole))) memAmb ∧
    ∀ ρ' m', InstrStep ctxArr ρAmb (.ptrAddDyn ⟨2⟩ (.temp ⟨1⟩) (ci 3) false (szc 0)) memAmb ρ' m' →
      ρ' = ρAmb.set ⟨.ptr, ⟨2⟩⟩ (.ptr (.amb 0 1 0 .whole)) ∧ m' = memAmb := by
  have e1 : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr ρAmb = some (.ptr (.amb 0 1 0 .whole)) := by decide
  have e2 : (ci 3).eval ctxArr ρAmb = some (.int 3) := by decide
  have e3 : (szc 0).eval ctxArr ρAmb = some (.int 0) := by decide
  have ez : (if false = true then -(3 : Int) else 3) * 0 = 0 := by decide
  refine ⟨?_, fun ρ' m' h => ?_⟩
  · have h := InstrStep.ptrAddDyn (X := ctxArr) (ρ := ρAmb) (x := ⟨2⟩) (sub := false) (m := memAmb) (q := .amb 0 1 0 .whole)
      (n := 3) (sz := 0) (q' := .amb 0 1 0 .whole) e1 e2 e3
      (by rw [memAmb_norm, ez]; exact .ambZero ⟨_, rfl, rfl⟩)
    simpa only [ez, Mem.commitAdd, ↓reduceIte] using h
  · cases h with
    | ptrAddDyn hp hk hs hadd =>
      rw [e1] at hp; rw [e2] at hk; rw [e3] at hs
      cases hp; cases hk; cases hs
      rw [memAmb_norm, ez] at hadd
      simp only [ez, Mem.commitAdd, ↓reduceIte]
      cases hadd with
      | ambZero _ => exact ⟨rfl, trivial⟩
      | ambUp _ _ hk _ => exact absurd hk (by decide)
      | ambDown _ _ hk _ => exact absurd hk (by decide)

/-- The same zero displacement from a null pointer has no step: it points
into no object (C17 6.5.6p8). -/
theorem lc_ptrAddDyn_null :
    ¬ ∃ ρ' m', InstrStep ctxArr ρAmb (.ptrAddDyn ⟨2⟩ .null (ci 3) false (szc 0)) memAmb ρ' m' := by
  rintro ⟨ρ', m', h⟩
  cases h with
  | ptrAddDyn hp _ _ hadd =>
    have e : (Expr.null).eval ctxArr ρAmb = some (.ptr (.addr 0)) := by decide
    rw [e] at hp; cases hp
    cases hadd

/-! #### Milestone 9: the dead binding, the placement cutoff, boundary pointers and the combined return -/

/-- Unlike `dynExit` (`lc_dynExit_dead_stuck`), `dynFree` of a slot still
bound to the instance a `dynFree` ended steps (as C's `vlaFreeS`): it
frees the dead block again, which stamps its death again (clock 3, the
first `dynFree` having stamped 2). -/
theorem lc_dynFree_dead_steps (E : EnvSpec) (k : Cont) :
    Step [] E [] (.stmt (.dynFree [3]) k aD2 [] (Cfg.SemTests.mD2.freeAll [0])) none
        (.stmt .skip k aD2 [] ((Cfg.SemTests.mD2.freeAll [0]).freeAll [0])) ∧
      ((Cfg.SemTests.mD2.freeAll [0]).blocks 0).bind (·.died) = some 2 ∧
      (((Cfg.SemTests.mD2.freeAll [0]).freeAll [0]).blocks 0).bind (·.died) = some 3 :=
  ⟨.dynFree rfl, by decide, by decide⟩

/-- The last size that fits the address space from the empty memory,
`Mem.addrBound - 16` (at the first address of alignment 16), and the
first that does not, for `dynAlloc` and `alloca` (the model's
address-space restriction, docs/C-SEMANTICS.md, *Restrictions*). -/
theorem lc_fits_boundary (E : EnvSpec) (k : Cont) :
    (∃ s', Step [] E [] (.stmt (.dynAlloc 3 (szc (Mem.addrBound - 16)) [szc (Mem.addrBound - 16)]) k aDyn [] Mem.empty) none s' ∧ s' ≠ .wrong) ∧
      Step [] E [] (.stmt (.dynAlloc 3 (szc (Mem.addrBound - 15)) [szc (Mem.addrBound - 15)]) k aDyn [] Mem.empty) none .wrong ∧
      (∃ s', Step [] E [] (.stmt (.alloca ⟨5⟩ (szc (Mem.addrBound - 16))) k aDyn [] Mem.empty) none s' ∧ s' ≠ .wrong) ∧
      Step [] E [] (.stmt (.alloca ⟨5⟩ (szc (Mem.addrBound - 15))) k aDyn [] Mem.empty) none .wrong := by
  have e : (szc (Mem.addrBound - 15)).eval (aDyn.ctx []) aDyn.temps = some (.int (Mem.addrBound - 15 : Nat)) := by decide
  refine ⟨⟨_, .dynAlloc (sz := (Mem.addrBound - 16 : Nat)) (d := { id := 3 }) (by decide) rfl rfl rfl
      ⟨_, Cfg.SemTests.allocDyn_consistent _ _ (by decide)⟩, fun h => by cases h⟩,
    .dynAllocUB (d := { id := 3 }) rfl ?_,
    ⟨_, .alloca (sz := (Mem.addrBound - 16 : Nat)) (by decide) ⟨_, Cfg.SemTests.allocDyn_consistent _ _ (by decide)⟩,
      fun h => by cases h⟩,
    .allocaUB ?_⟩
  · rintro ⟨n, _, _, hn, -, -, pl, hpl, -⟩
    rw [e] at hn; cases hn
    have := (hpl Mem.empty.next _ (by simp [allocDyn, Mem.alloc, Mem.update]; rfl)).2.2.1.2.1
    simp only [C.vlaBytes, Mem.addrBound, DynDecl.align] at this; omega
  · rintro ⟨n, hn, pl, hpl, -⟩
    rw [e] at hn; cases hn
    have := (hpl Mem.empty.next _ (by simp [allocDyn, Mem.alloc, Mem.update]; rfl)).2.2.1.2.1
    simp only [C.vlaBytes, Mem.addrBound, DynDecl.align] at this; omega

/-- Temporary 1 one past the end of `a` (`&a[4]`). -/
abbrev ρEnd : Cfg.Temps := ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 16 .whole))

/-- A zero displacement (index 3 at the stride 0) from the live one-past
pointer `&a[4]` keeps it (C17 6.5.6p8: one past the end is in range),
though from null it has no step (`lc_ptrAddDyn_null`). -/
theorem lc_ptrAddDyn_zero_end :
    InstrStep ctxArr ρEnd (.ptrAddDyn ⟨2⟩ (.temp ⟨1⟩) (ci 3) false (szc 0)) memArr
      (ρEnd.set ⟨.ptr, ⟨2⟩⟩ (.ptr (.blk 0 16 .whole))) memArr := by
  have h := InstrStep.ptrAddDyn (X := ctxArr) (ρ := ρEnd) (x := ⟨2⟩) (p := .temp ⟨1⟩) (k := ci 3) (sub := false) (stride := szc 0)
    (m := memArr) (q := .blk 0 16 .whole) (n := 3) (sz := 0) (by decide) (by decide) (by decide)
    (.blk (blk := arr) (by simp [memArr]) rfl rfl (by decide) (by decide) (by decide))
  simpa [Mem.commitAdd] using h

/-- Pointer minus integer at a zero stride (`sub`, `&a[2] - 1 * 0`)
gives the live `p` back with the memory unchanged, as for addition. -/
theorem lc_ptrAddDyn_sub_zero :
    InstrStep ctxArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 8 .whole))) (.ptrAddDyn ⟨2⟩ (.temp ⟨1⟩) (ci 1) true (szc 0)) memArr
      ((ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 8 .whole))).set ⟨.ptr, ⟨2⟩⟩ (.ptr (.blk 0 8 .whole))) memArr := by
  have h := InstrStep.ptrAddDyn (X := ctxArr) (ρ := ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 8 .whole))) (x := ⟨2⟩)
    (p := .temp ⟨1⟩) (k := ci 1) (sub := true) (stride := szc 0)
    (m := memArr) (q := .blk 0 8 .whole) (n := 1) (sz := 0) (by decide) (by decide) (by decide)
    (.blk (blk := arr) (by simp [memArr]) rfl rfl (by decide) (by decide) (by decide))
  simpa [Mem.commitAdd] using h

/-- `(p - p) / stride` at the stride `2 ^ 63` is 0: the stride is a
`size_t` value, positive, not the negative `ptrdiff_t` of its bits. -/
theorem lc_ptrDiffDyn_big_stride :
    InstrStep ctxArr ρ₂ (.ptrDiffDyn ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨1⟩) (szc (2 ^ 63))) memArr (ρ₂.set ⟨.offset, ⟨3⟩⟩ (.int 0)) memArr := by
  have e1 : (Expr.temp (t := .ptr) ⟨1⟩).eval ctxArr ρ₂ = some (.ptr (.blk 0 8 .whole)) := by decide
  have h := InstrStep.ptrDiffDyn (X := ctxArr) (ρ := ρ₂) (x := ⟨3⟩) (stride := szc (2 ^ 63)) (o₁ := 8) (o₂ := 8)
    (sz := 2 ^ 63) e1 e1 (by decide) (.blk memArr_live) (by decide) (by decide) (by decide)
  simpa using h

/-! ##### `Cfg`'s combined return, with the shared instruction rules -/

/-- `unsigned char f(void)` with the static slot 0 (`Cfg.SemTests.fn`)
and the writable dynamic slot 3. -/
def fnC : Cfg.Func := { Cfg.SemTests.fn { params := [], ret := some (.int .b8 false) } [] with dyns := [{ id := 3 }] }

def tC : Temp (.int .b8 false) := ⟨9⟩

/-- `p = alloca(1); unsigned char a[1]; { int x; a[0] = 7; return a[0]; }`:
the `alloca` block first (block 0), then `a` (slot 3, block 1), then `x`
(slot 0, block 2); a store into `a` and a load from it; a return
leaving `a`'s scope (`first = [3]`). -/
def bodyC : List Cfg.Inst :=
  [.alloca Cfg.SemTests.xp (szc 1), .dynAlloc 3 (szc 1) [szc 1], .alloc [0],
    .op (.store (.slot 3) (.const (s := false) (w := .b8) 7) 1), .op (.load tC (.slot 3) 1 .plain)]

/-- **A return with `first`, an `alloca` block and a static scope live**
(docs/design/VLA.md section 6): the value 7 is read from the live array
and given to the caller; then `a` dies (clock 3), then `x` (4), then the
`alloca` block (5) (C17 6.2.4p7, 6.8.6.4p2–3). -/
theorem cfg_ret_combined (E : EnvSpec) :
    ∃ (s₁ s₂ s₃ s₄ s₅ : Cfg.State) (m' : Mem),
      Cfg.Step instrSem [] E [] (.run bodyC (.ret (some ⟨_, .temp tC⟩) [3]) (Cfg.SemTests.act fnC Cfg.Temps.init)
        [.internal (some ⟨_, tC⟩) [] (.ret none) Cfg.SemTests.caller] Mem.empty) none s₁ ∧
      Cfg.Step instrSem [] E [] s₁ none s₂ ∧ Cfg.Step instrSem [] E [] s₂ none s₃ ∧
      Cfg.Step instrSem [] E [] s₃ none s₄ ∧ Cfg.Step instrSem [] E [] s₄ none s₅ ∧
      Cfg.Step instrSem [] E [] s₅ none
        (.run [] (.ret none) (Cfg.SemTests.caller.setDst (some ⟨_, tC⟩) (.int 7)) [] m') ∧
      (m'.blocks 1).bind (·.died) = some 3 ∧ (m'.blocks 2).bind (·.died) = some 4 ∧
      (m'.blocks 0).bind (·.died) = some 5 := by
  have hal : ∀ (m : Mem) (b : BlockId), Mem.Aligned m (.blk b 0 .whole) 1 := fun _ _ _ _ => Nat.mod_one _
  refine ⟨_, _, _, _, _, _,
    .alloca (sz := 1) rfl ⟨_, Cfg.SemTests.consistent_spread (Cfg.SemTests.spread_empty.allocDyn (by decide) _)⟩,
    .dynAlloc (sz := 1) (d := { id := 3 }) rfl rfl rfl rfl
      ⟨_, Cfg.SemTests.consistent_spread ((Cfg.SemTests.spread_empty.allocDyn (by decide) _).allocDyn (by decide) _)⟩,
    .alloc (.cons rfl ⟨_, Cfg.SemTests.consistent_spread
      (((Cfg.SemTests.spread_empty.allocDyn (by decide) _).allocDyn (by decide) _).alloc (by decide) (by decide)
        (by decide) _ _ _ _)⟩ .nil),
    .op rfl rfl (InstrStep.store (q := .blk 1 0 .whole) (v := .int 7) rfl rfl
      (.mk (.blk rfl rfl rfl (by decide) (hal _ _)) rfl (by writable_bytes) rfl)
      (.of_none fun _ h => by injection h with h; subst h; exact Block.not_volatileAt_of_volFree (by decide +kernel))),
    .op rfl rfl (InstrStep.load (q := .blk 1 0 .whole) rfl
      (Mem.Load.mk (.blk rfl rfl rfl (by decide) (hal _ _)) rfl (.int (ints := [7]) (.other (fun _ _ h => by cases h) .nil) rfl))
      (.of_none fun _ h => by injection h with h; subst h; exact Block.not_volatileAt_of_volFree (by decide +kernel))),
    .retInternal rfl (by simp [Val.Indet]), ?_, ?_, ?_⟩ <;> decide

/-! ### Atomic operations (milestone 9, docs/design/ATOMICS.md) -/

/-- `atomic_store(t1, 7)` then `atomic_load(t1)` with `t1 = &a[1]`: the
atomic store writes the four bytes of 7 at offset 4 (`InstrStep.astore`,
`Mem.Store`, as `Mem.AStore`), and the atomic load reads `7` back
(`InstrStep.aload`, here of kind `plain`, `Mem.Load`): a `seq_cst` store and a
relaxed load, whose orders the sequential rules ignore. -/
theorem lc_astore_aload :
    InstrStep ctxArr ρ₁ (.astore (.temp (t := .ptr) ⟨1⟩) (ci 7) 4 .seqCst) memArr ρ₁ memArr' ∧
    ∃ v, InstrStep ctxArr ρ₁ (.aload (t := .cint) ⟨2⟩ (.temp ⟨1⟩) 4 .relaxed .plain) memArr' (ρ₁.set ⟨.cint, ⟨2⟩⟩ v)
      memArr' ∧ v = .int 7 := by
  have hst : ∀ {ρ' m'}, InstrStep ctxArr ρ₁ (.store (.temp (t := .ptr) ⟨1⟩) (ci 7) 4) memArr ρ' m' →
      InstrStep ctxArr ρ₁ (.astore (.temp (t := .ptr) ⟨1⟩) (ci 7) 4 .seqCst) memArr ρ' m' := by
    intro ρ' m' h; cases h with | store hp he hS hnv => exact .astore hp he hS hnv
  have hld : ∀ {ρ' m'}, InstrStep ctxArr ρ₁ (.load (t := .cint) ⟨2⟩ (.temp ⟨1⟩) 4 .plain) memArr' ρ' m' →
      InstrStep ctxArr ρ₁ (.aload (t := .cint) ⟨2⟩ (.temp ⟨1⟩) 4 .relaxed .plain) memArr' ρ' m' := by
    intro ρ' m' h; cases h with | load hp hL hnv => exact .aload hp hL hnv
  obtain ⟨hs, v, hl, hv⟩ := lc_store_load
  exact ⟨hst hs, v, hld hl, hv⟩

/-- A read-modify-write's new value (`ARmwOp.apply`) wraps at the
object's width, as the locked instructions do: `INT_MAX + 1` is
`INT_MIN` and `0 - 1` on an `unsigned char` is 255; the bitwise
operations act on the two's-complement bits (`-1 & 5 = 5`); `xchg`
installs the operand, whatever its type, a pointer included. An
integer operation on a value that is no integer has no result. -/
theorem lc_armw_apply :
    ARmwOp.add.apply .cint (.int 2147483647) (.int 1) = some (.int (-2147483648)) ∧
    ARmwOp.sub.apply (.int .b8 false) (.int 0) (.int 1) = some (.int 255) ∧
    ARmwOp.and.apply .cint (.int (-1)) (.int 5) = some (.int 5) ∧
    ARmwOp.or.apply .cint (.int 8) (.int 5) = some (.int 13) ∧
    ARmwOp.xor.apply .cint (.int (-1)) (.int 5) = some (.int (-6)) ∧
    ARmwOp.xchg.apply .ptr (.ptr (.blk 0 0 .whole)) (.ptr (.blk 0 4 .whole)) = some (.ptr (.blk 0 4 .whole)) ∧
    ARmwOp.add.apply .ptr (.ptr (.blk 0 0 .whole)) (.ptr (.blk 0 4 .whole)) = none ∧
    ARmwOp.add.apply .cint .undef (.int 1) = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩ <;> decide

/-- `atomic_fetch_add(t1, 5)` on `a[1] = 7`: the old value 7 in `t3`,
and 12 stored, in one step (`InstrStep.armw`: the read, then the write,
nothing between them; read as the lowering reads an `int`, `char`,
`Mem.LoadV`). -/
theorem lc_armw_add :
    InstrStep ctxArr ρ₁ (.armw .add (t := .cint) ⟨3⟩ (.temp ⟨1⟩) (ci 5) 4 .seqCst .char) memArr'
      (ρ₁.set ⟨.cint, ⟨3⟩⟩ (.int 7)) (memArr'.update 0 (Mem.setBytes (Mem.setBytes arr 4 ((bytesOfInt 4 7).map .int)) 4
        ((bytesOfInt 4 12).map .int))) := by
  have hb : memArr'.blocks 0 = some (Mem.setBytes arr 4 ((bytesOfInt 4 7).map .int)) := by
    simp [memArr', Mem.update]
  have hal : Mem.Aligned memArr' (.blk 0 4 .whole) 4 := by
    intro pl ⟨hc, _⟩
    have := (hc.1 0 _ hb).1
    simp only [Mem.setBytes, arr] at this
    simp only [Ptr.loc, Mem.locOf]
    omega
  refine .armw (q := .blk 0 4 .whole) (y := .int 5) (v := .int 7) (z := .int 12) (by decide) (by decide)
    (Mem.LoadV.ofLoad (Mem.Load.mk (.blk hb rfl rfl (by decide) hal) hb (.int (ints := [7, 0, 0, 0]) ?_ ?_))
      (by simp)) (by decide)
    (.mk (blk := Mem.setBytes arr 4 ((bytesOfInt 4 7).map .int)) (.blk hb rfl rfl (by decide) hal) hb
      (by writable_bytes) rfl)
    (.of_none fun blk h => by rw [hb] at h; cases h; exact fun j k => declTy_noVol rfl j k)
  · exact .other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h)
      (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) .nil)))
  · rfl

/-- An atomic store into a read-only (`const`) object has no step, as an
ordinary store into it has none (`lc_init_const`; C11 6.7.3p6). -/
theorem lc_astore_const :
    ¬ ∃ ρ' m', InstrStep ctxArr ρ₁ (.astore (.temp (t := .ptr) ⟨1⟩) (ci 7) 4 .relaxed) memC ρ' m' := by
  rintro ⟨ρ', m', h⟩
  cases h with
  | astore hp he hS hnv => exact lc_init_const.2 ⟨_, _, .store hp he hS hnv⟩

/-- An integer read-modify-write on a pointer object has no step
(`ARmwOp.apply` gives no new value), whatever the memory: of the
read-modify-writes, only an exchange applies to a pointer
(`lc_armw_apply`). -/
theorem lc_armw_ptr_add (m : Mem) :
    ¬ ∃ ρ' m', InstrStep ctxArr ρ₁ (.armw .add (t := .ptr) ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨1⟩) 8 .seqCst .char) m ρ' m' := by
  rintro ⟨ρ', m', h⟩
  cases h with
  | armw _ _ _ ha => simp [ARmwOp.apply] at ha

/-- An atomic read is the read of an ordinary `load` of its kind
(`LoadAt`; `Mem.ALoad` is `Mem.LoadV`, as an ordinary read): of every
kind the lowering gives one (`readKind`, never `entry`), an atomic load
steps exactly as the `load` of that kind. -/
theorem lc_aload_load {X ρ} {t : Sty} {x : Temp t} {p : Expr .ptr} {al o k m ρ' m'} (hk : k ≠ .entry) :
    InstrStep X ρ (.aload x p al o k) m ρ' m' ↔ InstrStep X ρ (.load x p al k) m ρ' m' := by
  constructor <;> intro h
  · cases h with | aload hp hL hnv => exact .load hp hL (.of_noVolHit hk hnv)
  · cases h with | load hp hL hok => exact .aload hp hL (hok.noVolHit hk)

/-- An atomic read of an object of a pointer-to-function type (kind
`fnPtr`) reads C's chunk of one (`fnChunk`, `Chunk.fnPtr`), as C's
`AtomicStep.load` and `AtomicStep.exchange` read it (`atomicAccessOf`),
so it decodes as C does: a `Mem.LoadV` at `Chunk.fnPtr`, picking an
indeterminate byte as C's read does (#839). -/
theorem lc_aload_fnPtr {X ρ} {x : Temp .ptr} {p : Expr .ptr} {al o m ρ' m'} :
    InstrStep X ρ (.aload x p al o .fnPtr) m ρ' m' ↔ ∃ q b off v, p.eval X ρ = some (.ptr q) ∧
      m.LoadV .fnPtr al q b off m' v ∧ NoVolHit m b off (Cfg.chunkOf .ptr).size ∧ ρ' = ρ.set ⟨_, x⟩ v := by
  refine ⟨fun h => ?_, fun ⟨_, _, _, _, hp, hL, hnv, e⟩ => e ▸ .aload hp hL hnv⟩
  cases h with | aload hp hL hnv => exact ⟨_, _, _, _, hp, hL, hnv, rfl⟩

/-- An exchange on an object of a pointer-to-function type (`fnPtr`) gives
the old value as the marked atomic load reads it (`lc_aload_fnPtr`):
its result and the read's memory are that load's. -/
theorem lc_armw_xchg_fnPtr {X ρ} {x : Temp .ptr} {p e : Expr .ptr} {al o m ρ' m₂} :
    InstrStep X ρ (.armw .xchg x p e al o .fnPtr) m ρ' m₂ → ∃ m₁, InstrStep X ρ (.aload x p al o .fnPtr) m ρ' m₁ := by
  intro h
  cases h with | armw hp _ hL _ _ hnv => exact ⟨_, .aload hp hL hnv⟩

/-- A fence steps and changes nothing (`InstrStep.afence`). -/
theorem lc_afence : InstrStep ctxArr ρ₁ (.afence .seqCst) memArr ρ₁ memArr := .afence

/-- A read-modify-write of kind `plain` (`Mem.Load`, no pick) whose old value is not an integer has no step
for an integer operation: here `a[1]` of `memArr` was never written,
so its bytes are indeterminate and read as no integer (`Mem.Decode.indet`),
and `ARmwOp.apply` gives no new value (`lc_armw_apply`). The source is
undefined; the flat machine still adds the words its bytes spell
(`IR.ARmwOp.bits`, in `IR/Cfg/Flat.lean`), which refines it. -/
theorem lc_armw_undef :
    ¬ ∃ ρ' m', InstrStep ctxArr ρ₁ (.armw .add (t := .cint) ⟨3⟩ (.temp ⟨1⟩) (ci 5) 4 .seqCst .plain) memArr ρ' m' := by
  rintro ⟨ρ', m', h⟩
  cases h with
  | @armw _ _ _ _ _ _ _ _ _ _ _ _ _ _ v _ _ _ _ hL hA _ _ =>
    cases v with
    | int a =>
      cases hL with
      | @mk blk _ _ _ hb hD =>
        have harr : blk = arr := by
          unfold memArr at hb; dsimp only at hb; split at hb
          · cases hb; rfl
          · cases hb
        subst harr
        generalize hv : (Val.int a) = V at hD
        cases hD with
        | int _ hib =>
          have h4 : (Cfg.chunkOf Sty.cint).size = 4 := rfl
          rw [h4] at hib
          simp [Mem.getBytes, arr, Mem.intBytes, Mem.intByte, List.range, List.range.loop, List.mapM_cons] at hib
        | indet _ _ _ _ => split at hv <;> cases hv
    | _ => simp [ARmwOp.apply] at hA

/-- A block whose first byte is the first fragment of a pointer to
itself, at address 0x1234, read through a byte-sized view of it (the
block keeps `arr`'s `int[4]`; an access of a character type, C17
6.5p7). -/
def fragBlk : Block :=
  { arr with contents := fun i => if i = 0 then .frag (.blk 0 0 .whole) 0 else .int 0, addr := some 0x1234 }

def memFrag : Mem := { memArr with blocks := fun b => if b = 0 then some fragBlk else none }

/-- Temporary 1 holds `&a[0]`. -/
abbrev ρF : Cfg.Temps := ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 0 .whole))

/-- A read-modify-write whose old value is a pointer's fragment read as
an integer is defined: the byte reads as the address's byte, 0x34
(exposing the block, `Mem.ExposeFrags.fragLive`), and the memory after
it holds `0x35` there, with the block exposed, as the flat machine,
which holds the address's bytes, computes it. -/
theorem lc_armw_frag :
    ∃ m', InstrStep ctxArr ρF (.armw .add (t := .int .b8 false) ⟨3⟩ (.temp ⟨1⟩) (.const (w := .b8) (s := false) 1) 1
      .seqCst .char) memFrag (ρF.set ⟨.int .b8 false, ⟨3⟩⟩ (.int 0x34)) m' := by
  have hb : memFrag.blocks 0 = some fragBlk := by simp [memFrag]
  let mE : Mem := memFrag.update 0 { fragBlk with exposed := true }
  have hbE : mE.blocks 0 = some { fragBlk with exposed := true } := rfl
  have hal : ∀ M : Mem, M.blocks 0 = some fragBlk ∨ M.blocks 0 = some { fragBlk with exposed := true } →
      Mem.Aligned M (.blk 0 0 .whole) 1 := by
    intro M _ pl _; exact Nat.mod_one _
  refine ⟨_, .armw (q := .blk 0 0 .whole) (y := .int 1) (v := .int 0x34) (z := .int 0x35) (by decide) (by decide)
    (Mem.LoadV.ofLoad (Mem.Load.mk (.blk hb rfl rfl (by decide) (hal _ (.inl hb))) hb (.int (m' := mE) (ints := [0x34]) ?_ ?_))
      (by simp)) (by decide)
    (.mk (blk := { fragBlk with exposed := true }) (.blk hbE rfl rfl (by decide) (hal _ (.inr hbE))) hbE
      (by writable_bytes) rfl)
    (.of_none fun blk h => by rw [hb] at h; cases h; exact fun j k => declTy_noVol rfl j k)⟩
  · exact .fragLive ⟨fragBlk, hb, rfl⟩ (.blk hb (Nat.zero_le _) (.mk (.known hb rfl rfl) hb)) .nil
  · rfl

/-- The atomic operations are told apart from the ordinary ones
(`Instr.isAtomic`). Since docs/design/ATOMICS.md's PR A4 selection's
proof sends the ones it accepts to `Select.item_atom`, but for a fence
weaker than `seq_cst` (such as the `relaxed` one here), which
`Select.itemOK` erases. Since PR A4d a bitwise read-modify-write whose
typed destination is write-only (`Select.wonlyB`, asked by
`Select.scaleOkB`) goes to `Select.item_alock`; the checker refuses the
other bitwise ones. The flat
machine runs them since PR A2 (`Bridge.FlatTests`). -/
theorem lc_atomic_isAtomic :
    (Instr.aload (t := .cint) ⟨2⟩ (.temp ⟨1⟩) 4 .seqCst .char).isAtomic = true ∧
    (Instr.afence .relaxed).isAtomic = true ∧
    (Instr.load (t := .cint) ⟨2⟩ (.temp ⟨1⟩) 4 .plain).isAtomic = false :=
  ⟨rfl, rfl, rfl⟩

/-! ### The varargs builtins (varargs-defs PR 1b-i)

`va_start` and `va_end` as the C semantics' `Red.vaStart` and `Red.vaEnd`
(`InstrStep.vaStart`, `InstrStep.vaEnd`): a `va_list` structure of 24
bytes, aligned to 8, at temporary 1; the frame of a variadic activation
in the context (`Cfg.Ctx.va`). -/

/-- A 24-byte object, aligned to 8, of no declared type (as the areas). -/
def vaObj : Block :=
  { size := 24, align := 8, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := 0, died := none, kind := .object true, owner := .unit, ty := .untyped }

def memVaObj : Mem := { memArr with blocks := fun b => if b = 0 then some vaObj else none }

/-- A variadic activation's frame: areas `R = 1`, `O = 2`, one named
INTEGER parameter (`gp_offset` 8, `fp_offset` 48), overflow offset 0. -/
def vfT : VaFrame := ⟨1, 2, 8, 48, 0⟩

def ctxVa : Cfg.Ctx := { ctxArr with va := some vfT }

abbrev ρVa : Cfg.Temps := ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 0 .whole))

theorem memVaObj_aligned : Mem.Aligned memVaObj (.blk 0 0 .whole) 8 := by
  intro pl ⟨hc, _⟩
  have := (hc.1 0 vaObj (by simp [memVaObj])).1
  simp only [vaObj] at this
  simp only [Ptr.loc, Mem.locOf]
  omega

theorem vaObj_writable : vaObj.WritableBytes 0 vaListSize := by
  refine ⟨rfl, fun j k _ _ _ h => ?_⟩
  simp [Block.ConstAt, vaObj] at h

theorem memVaObj_resolve : Mem.Resolve memVaObj (memVaObj.norm (.blk 0 0 .whole)) vaListSize 8 0 0 :=
  .blk (blk := vaObj) (by simp [memVaObj]) rfl rfl (by decide) memVaObj_aligned

/-- The memory after `va_start`: the structure holds `vaListBytes`
(`gp_offset`, `fp_offset`, then pointers to `O` and `R`), marked started. -/
def memVaStarted : Mem :=
  ((memVaObj.commit (.blk 0 0 .whole) true).setAt 0 0 (vaListBytes vfT)).setLive 0 0 true

/-- `va_start` in a variadic activation sets the structure and marks it
(`InstrStep.vaStart`), and `va_end` on it then steps by the mark
(`Mem.vaLive`), keeping its bytes and clearing the mark. -/
theorem lc_vaStart_vaEnd :
    InstrStep ctxVa ρVa (.vaStart (.temp ⟨1⟩)) memVaObj ρVa memVaStarted ∧
      memVaStarted.vaLive 0 0 = true ∧
      InstrStep ctxVa ρVa (.vaEnd (.temp ⟨1⟩)) memVaStarted ρVa
        ((memVaStarted.commit (.blk 0 0 .whole) true).setLive 0 0 false) := by
  have hst : InstrStep ctxVa ρVa (.vaStart (.temp ⟨1⟩)) memVaObj ρVa memVaStarted :=
    .vaStart rfl (by decide) memVaObj_resolve (by simp [memVaObj]) vaObj_writable
      (NoVolHit.of_none fun blk h j k hv => by
        simp only [memVaObj, ↓reduceIte, Option.some.injEq] at h; subst h
        simp [Block.VolatileAt, vaObj] at hv)
  have hlive : memVaStarted.vaLive 0 0 = true := by simp [memVaStarted, Mem.setLive]
  refine ⟨hst, hlive, ?_⟩
  have hb : memVaStarted.blocks 0 = some (Mem.setBytes vaObj 0 (vaListBytes vfT)) := by
    simp [memVaStarted, Mem.setLive, Mem.setAt, Mem.commit, memVaObj, Mem.update]
  have hal : Mem.Aligned memVaStarted (.blk 0 0 .whole) 8 := by
    intro pl ⟨hc, _⟩
    have := (hc.1 0 _ hb).1
    simp only [Mem.setBytes, vaObj] at this
    simp only [Ptr.loc, Mem.locOf]
    omega
  refine .vaEnd (by decide) (.blk hb (by simp [Mem.setBytes, vaObj]) (by simp [Mem.setBytes, vaObj, Block.isObject])
    (by simp [Mem.setBytes, vaObj, vaListSize]) hal) hb ?_ (.inl hlive)
  refine ⟨rfl, fun j k _ _ _ h => ?_⟩
  simp [Block.ConstAt, Mem.setBytes, vaObj] at h

/-- Outside a variadic activation (`Cfg.Ctx.va = none`) `va_start` has
no step, whatever the memory, as `Red.vaStart` has none (C17 7.16.1.4p4:
undefined). -/
theorem lc_vaStart_needs_frame (m : Mem) :
    ¬ ∃ ρ' m', InstrStep ctxArr ρVa (.vaStart (.temp ⟨1⟩)) m ρ' m' := by
  rintro ⟨ρ', m', h⟩
  cases h with | vaStart hva => cases hva

/-- `va_end` on a structure neither marked started nor reading as a
started `va_list` (its bytes indeterminate) has no step (C17 7.16.1.3p2:
undefined). -/
theorem lc_vaEnd_unstarted :
    ¬ ∃ ρ' m', InstrStep ctxVa ρVa (.vaEnd (.temp ⟨1⟩)) memVaObj ρ' m' := by
  rintro ⟨ρ', m', h⟩
  cases h with
  | vaEnd hp hr hb hw hl =>
    rcases hl with h | ⟨m₁, gp, ovf, reg, hg, -⟩
    · simp [memVaObj, memArr] at h
    · cases hg with
      | mk hR hb' hd =>
        cases hp
        simp [memVaObj] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        cases hR
        cases hd <;> simp_all [Mem.getBytes, vaObj, Mem.intBytes, Mem.intByte, List.range_succ]

/-- The varargs builtins are told apart (`Instr.isVa`) from the
instructions tiled as ordinary ones (`Select.selInstr` dispatches on
their constructors to their own rules); they are not atomic, so the
bridge's `StaticInst` accepts them, `scaleOkB` accepts them by its own
match (`Proof.Select.OkTests.va_accepted`), and the flat semantics runs
them (`Bridge.FlatTests.vaStart_writes`, `Bridge.FlatTests.vaEnd_noop`). -/
theorem lc_va_isVa :
    (Instr.vaStart (.temp ⟨1⟩)).isVa = true ∧ (Instr.vaStart (.temp ⟨1⟩)).isAtomic = false ∧
    (Instr.vaEnd (.temp ⟨1⟩)).isVa = true ∧ (Instr.vaEnd (.temp ⟨1⟩)).isAtomic = false ∧
    (Instr.afence .relaxed).isVa = false ∧
    (Instr.load (t := .cint) ⟨2⟩ (.temp ⟨1⟩) 4 .plain).isVa = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Calls whose result is returned in memory (Quake Q5 PR C2-low) -/

/-- `g`, as `struct big g(void)` in `Lc`, with a 24-byte result returned
in memory: its result object's address in temporary 0, the temp entry
parameter (`Func.resParam`); no slots. -/
def gML : Func :=
  { name := ⟨"g", false⟩, sig := { params := [.ptr], ret := some .ptr }, slots := [], params := [],
    resParam := some ⟨.ptr, ⟨0⟩⟩, body := .ret none }

def unitGML : Lc.Unit := { unitGRL with funcs := [gML] }

def callerGML : Act := Act.start 0 gML []

/-- `Cfg.SemTests.memGH` with the result object allocated (block 2). -/
def memGML : Mem := (Cfg.SemTests.memGH.alloc 24 8 .untyped (.object true) .unit false).1

/-- `memGML` has a placement (the premise of `CallMemStep.internal`). -/
theorem memGML_consistent : ∃ pl, Mem.Consistent memGML pl := by
  refine ⟨_, Cfg.SemTests.consistent_fin _ 3 (by decide) rfl (fun b hb => ?_) (fun b blk hb => ?_)⟩
  · have h₀ : b ≠ 0 := by omega
    have h₁ : b ≠ 1 := by omega
    have h₂ : b ≠ 2 := by omega
    simp [memGML, Cfg.SemTests.memGH, Mem.alloc, Mem.update, Mem.empty, h₀, h₁, h₂]
  · by_cases h₀ : b = 0
    · subst h₀; simp [memGML, Cfg.SemTests.memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
    by_cases h₁ : b = 1
    · subst h₁; simp [memGML, Cfg.SemTests.memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
    by_cases h₂ : b = 2
    · subst h₂; simp [memGML, Cfg.SemTests.memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
    simp [memGML, Cfg.SemTests.memGH, Mem.alloc, Mem.update, Mem.empty, h₀, h₁, h₂] at hb

/-- **`callMem` allocates the result object and enters the callee** (C's
`CallStep.internalMem`): block 2, the call's one allocation, of the
result's size and alignment and no declared type, is the value of `g`'s
temp entry parameter; the caller's frame has its address in the result
temporary 7 and lists it as a temporary object of the full expression
(`Act.withRes`). -/
theorem lc_callMem_enters (E : EnvSpec) :
    Step [unitGML] E [] (.stmt (.callMem ⟨7⟩ (.direct ⟨"g", false⟩) gML.sig 24 8 []) .stop callerGML []
        Cfg.SemTests.memGH) none
      (.stmt gML.body (.scope [] .stop) (Act.start 0 gML [.ptr (.blk 2 0 .whole)])
        [.internal none .stop (callerGML.withRes ⟨7⟩ 2)] memGML) ∧
    (callerGML.withRes ⟨7⟩ 2).temps ⟨.ptr, ⟨7⟩⟩ = .ptr (.blk 2 0 .whole) ∧ (callerGML.withRes ⟨7⟩ 2).tmps = [2] ∧
    ((memGML.blocks 2).map fun b => (b.size, b.align, b.alive)) = some (24, 8, true) := by
  refine ⟨.callMem (.internal (v := .ptr (.blk 1 0 .whole)) (b := 1) (vs := []) (u := 0) (sym := "g") (fn := gML)
    rfl rfl ⟨_, _, rfl, ⟨_, rfl⟩, rfl, rfl, rfl⟩ rfl rfl rfl (by simp) rfl memGML_consistent .nil), ?_, rfl, ?_⟩
  · simp [Act.withRes, callerGML, Act.start, Cfg.Temps.start, Cfg.Temps.setAll, Cfg.Temps.set]
  · rfl

/-- **`endFull` frees the full expression's result objects** (C's
`Step.tmpsEnd`) and clears the list. -/
theorem lc_endFull_frees (E : EnvSpec) (k : Cont) :
    Step [unitGML] E [] (.stmt .endFull k (callerGML.withRes ⟨7⟩ 2) [] memGML) none
      (.stmt .skip k { callerGML.withRes ⟨7⟩ 2 with tmps := [] } [] (memGML.freeAll [2])) ∧
    memGML.aliveB 2 = true ∧ (memGML.freeAll [2]).aliveB 2 = false :=
  ⟨.endFull, rfl, rfl⟩

/-- **A return frees the result objects no `endFull` freed**, after the
scopes' blocks (C's activation base, `C.Cont.addBase`): a return of the
activation with block 2 pending, as after a jump out of its full
expression, frees block 2. -/
theorem lc_ret_frees_tmps (E : EnvSpec) :
    Step [unitGML] E [] (.ret .void (.scope [] .stop) (callerGML.withRes ⟨7⟩ 2) [.internal none .stop callerGML] memGML)
      none (.stmt .skip .stop (callerGML.setDst none .void) [] (memGML.freeAll ([] ++ [2]))) ∧
    (memGML.freeAll ([] ++ [2])).aliveB 2 = false :=
  ⟨.retInternal (by simp [Val.Indet]), rfl⟩

/-- **`callMem; endFull; nxt` in sequence**: the call enters `g`, `g`'s
missing return resumes the caller after the call with the result object
still live (C17 6.9.1p12: the discarded result is not used), `endFull`
frees it, and `nxt` runs in the caller with no result object pending. -/
theorem lc_callMem_endFull_seq (E : EnvSpec) (nxt : Stmt) :
    ∃ m' : Mem, Sem.Star (lts [unitGML] E)
      (.stmt (.seq (.callMem ⟨7⟩ (.direct ⟨"g", false⟩) gML.sig 24 8 []) (.seq .endFull nxt)) .stop callerGML []
        Cfg.SemTests.memGH, [])
      [] (.stmt nxt .stop { callerGML.withRes ⟨7⟩ 2 with tmps := [] } [] m', []) ∧ m'.aliveB 2 = false := by
  apply Exists.intro
  constructor
  · refine .step (l := none) (s' := (_, [])) ⟨.seq, rfl⟩ ?_
    refine .step (l := none) (s' := (_, [])) ⟨.callMem (.internal (v := .ptr (.blk 1 0 .whole)) (b := 1)
      (vs := []) (u := 0) (sym := "g") (fn := gML) rfl rfl ⟨_, _, rfl, ⟨_, rfl⟩, rfl, rfl, rfl⟩ rfl rfl rfl
      (by simp) rfl memGML_consistent .nil), rfl⟩ ?_
    refine .step (l := none) (s' := (_, [])) ⟨.retNone, rfl⟩ ?_
    refine .step (l := none) (s' := (_, [])) ⟨.retInternal (v := .void) (by simp [Val.Indet]), rfl⟩ ?_
    refine .step (l := none) (s' := (_, [])) ⟨.skipSeq, rfl⟩ ?_
    refine .step (l := none) (s' := (_, [])) ⟨.seq, rfl⟩ ?_
    refine .step (l := none) (s' := (_, [])) ⟨.endFull, rfl⟩ ?_
    refine .step (l := none) (s' := (_, [])) ⟨.skipSeq, rfl⟩ ?_
    exact .refl _
  · rfl

/-- A `callMem` with no callee (an undeclared symbol) is undefined
(`Step.callMemUB`, as `callUB`). -/
theorem lc_callMem_undeclared_ub (E : EnvSpec) :
    Step [unitGML] E [] (.stmt (.callMem ⟨7⟩ (.direct ⟨"nope", false⟩) gML.sig 24 8 []) .stop callerGML []
      Cfg.SemTests.memGH) none .wrong :=
  .callMemUB fun ⟨_, _, h⟩ => by
    cases h with
    | internal hv => cases hv
    | external hv => cases hv
    | placeRefused hv => cases hv
    | placeMemRefused hv => cases hv

/-! ### Bit-fields (docs/design/BITFIELDS.md, BF-1) -/

/-- `unsigned f : 3` at bits 4 to 6 of the first byte of a 4-byte
structure. -/
def bfU : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 4, 4, 3, false⟩
/-- The same field, signed. -/
def bfS : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 4, 4, 3, true⟩

/-- A field's value and a store's merge (`C.bfValue`, `C.bfMerge`, which
`InstrStep.bfload` and `bfstore` read and write through `Mem.BFRead` and
`Mem.BFWrite`): the byte `0x57` holds 5 at bits 4 to 6, which the signed
field reads as `-3`; storing 13 into the byte `0x07` keeps its other bits
and writes 13 modulo 8, which is 5; storing 0 into `0xff` clears the
field's bits only. -/
theorem lc_bf_value_merge :
    bfValue bfU [0x57] = 5 ∧ bfValue bfS [0x57] = -3 ∧ bfMerge bfU [0x07] 13 = [0x57] ∧
      bfMerge bfU [0xff] 0 = [0x8f] := by decide

/-- The value a bit-field store writes (`BFStoreVal`): an integer is
written as it is (`Mem.BFWrite` reduces it to the field's width); an
indeterminate value lets the store write any value of the field's
width, and no other. -/
theorem lc_bf_storeVal :
    BFStoreVal bfU (.int 13) 13 ∧ ¬ BFStoreVal bfU (.int 13) 5 ∧ BFStoreVal bfU .undef 5 ∧
      ¬ BFStoreVal bfU .undef 13 := by
  unfold BFStoreVal; decide

/-- Every value of `bfU` fits an `int` temporary (`InstrStep.bfload`'s
premise). -/
theorem bfU_fits (ints : List (BitVec 8)) : Sty.IntFits .b32 true (bfValue bfU ints) := by
  have h : natOfBytes ints / 2 ^ 4 % 2 ^ 3 < 2 ^ 3 := Nat.mod_lt _ (by decide)
  show FitsSigned 32 ((natOfBytes ints / 2 ^ 4 % 2 ^ 3 : Nat) : Int)
  unfold FitsSigned; omega

/-- `memArr` with `a[1] = 0x0907`: byte 4 is 7, byte 5 is 9. -/
def memArr9 : Mem := memArr.update 0 (Mem.setBytes arr 4 ((bytesOfInt 4 0x0907).map .int))

/-- `p->f := 5`, then `x := p->f`, with `p = &a[1]`, whose first byte is
7 and second 9 (`memArr9`): the store merges 5 into bits 4 to 6 of the
first byte (`InstrStep.bfstore`, `Mem.BFWrite`), which becomes `0x57`,
the bits outside the field kept and the next byte untouched; the load
reads 5 back (`InstrStep.bfload`, `Mem.BFRead`). -/
theorem lc_bfstore_bfload :
    ∃ m', InstrStep ctxArr ρ₁ (.bfstore (.temp (t := .ptr) ⟨1⟩) (ci 5) bfU 4 false) memArr9 ρ₁ m' ∧
      (∃ blk, m'.blocks 0 = some blk ∧ blk.contents 4 = .int 0x57 ∧ blk.contents 5 = .int 9) ∧
      ∃ v m'', InstrStep ctxArr ρ₁ (.bfload (w := .b32) (s := true) ⟨2⟩ (.temp ⟨1⟩) bfU 4) m'
        (ρ₁.set ⟨.cint, ⟨2⟩⟩ v) m'' ∧ v = .int 5 := by
  have hb : memArr9.blocks 0 = some (Mem.setBytes arr 4 ((bytesOfInt 4 0x0907).map .int)) := by
    simp [memArr9, Mem.update]
  have hal : ∀ (m : Mem) p, Mem.Aligned m p 1 := fun _ _ _ _ => Nat.mod_one _
  refine ⟨_, .bfstore (q := .blk 0 4 .whole) (v := .int 5) (x := 5) ⟨by decide, by decide⟩ (by decide) (by decide) (.inl rfl)
    (.blk hb rfl rfl (by decide) (hal _ _)) hb (by bf_writable)
    (.of_none fun blk h => by rw [hb] at h; cases h; exact fun j k => declTy_noVol rfl j k)
    (.mk (fill := [0]) hb (.other (fun _ _ h => by cases h) .nil) hb rfl), ⟨_, rfl, ?_, ?_⟩, ?_⟩
  · decide
  · decide
  · refine ⟨_, _, .bfload (q := .blk 0 4 .whole) (b := 0) (o := 4) ⟨by decide, by decide⟩ bfU_fits (by decide)
      (.blk rfl rfl rfl (by decide) (hal _ _))
      (.of_none fun blk h => by cases h; exact fun j k => declTy_noVol rfl j k)
      (.mk rfl (.other (fun _ _ h => by cases h) .nil)), ?_⟩
    decide

/-- Temporary 1 holds `&a[0] + o` (`ρAt`), or the address 0 (`ρNull`);
`memDead`: `a` dead. -/
abbrev ρAt (o : Nat) : Cfg.Temps := ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 o .whole))
abbrev ρNull : Cfg.Temps := ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.addr 0))
def memDead : Mem := memArr.update 0 { arr with alive := false }

/-- **The access resolves the whole structure or union, at alignment 1**
(`Mem.Resolve`, as `C.BFAt`): a 4-byte structure at the unaligned offset
5 is read; one at offset 14, whose field's byte is within the block but
whose last two bytes are not, has no load, store or initialisation; nor
has a field whose bytes are not within the structure (`BFOk`), nor one
through a pointer that is no block's (an address, as a null pointer) or
into a dead object. -/
theorem lc_bf_resolve :
    (∃ v m', InstrStep ctxArr (ρAt 5) (.bfload (w := .b32) (s := true) ⟨2⟩ (.temp ⟨1⟩) bfU 4) memArr'
      ((ρAt 5).set ⟨.cint, ⟨2⟩⟩ v) m') ∧
    (¬ ∃ ρ' m', InstrStep ctxArr (ρAt 14) (.bfload (w := .b32) (s := true) ⟨2⟩ (.temp ⟨1⟩) bfU 4) memArr' ρ' m') ∧
    (¬ ∃ ρ' m', InstrStep ctxArr (ρAt 14) (.bfstore (.temp (t := .ptr) ⟨1⟩) (ci 5) bfU 4 false) memArr' ρ' m') ∧
    (¬ ∃ ρ' m', InstrStep ctxArr (ρAt 14) (.bfstore (.temp (t := .ptr) ⟨1⟩) (ci 5) bfU 4 true) memArr' ρ' m') ∧
    (¬ ∃ ρ' m', InstrStep ctxArr (ρAt 4) (.bfload (w := .b32) (s := true) ⟨2⟩ (.temp ⟨1⟩) bfU 0) memArr' ρ' m') ∧
    (¬ ∃ ρ' m', InstrStep ctxArr ρNull (.bfload (w := .b32) (s := true) ⟨2⟩ (.temp ⟨1⟩) bfU 4) memArr' ρ' m') ∧
    (¬ ∃ ρ' m', InstrStep ctxArr ρ₁ (.bfload (w := .b32) (s := true) ⟨2⟩ (.temp ⟨1⟩) bfU 4) memDead ρ' m') := by
  have hb : memArr'.blocks 0 = some (Mem.setBytes arr 4 ((bytesOfInt 4 7).map .int)) := by
    simp [memArr', Mem.update]
  have hn : ∀ o, memArr'.norm (.blk 0 o .whole) = .blk 0 o .whole := fun _ => rfl
  have short : ∀ {sz b o}, memArr'.Resolve (.blk 0 14 .whole) sz 1 b o → sz = 4 → False := by
    intro sz b o hr hs
    cases hr with
    | blk hb' _ _ hle =>
      rw [hb] at hb'; cases hb'
      simp [Mem.setBytes, arr] at hle; omega
  refine ⟨⟨_, _, .bfload (q := .blk 0 5 .whole) (b := 0) (o := 5) ⟨by decide, by decide⟩ bfU_fits (by decide)
      (.blk hb rfl rfl (by decide) fun _ _ => Nat.mod_one _)
      (.of_none fun blk h => by rw [hb] at h; cases h; exact fun j k => declTy_noVol rfl j k)
      (.mk hb (.other (fun _ _ h => by cases h) .nil))⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨ρ', m', h⟩
    cases h with
    | bfload _ _ hp hr =>
      simp only [Expr.eval, ρAt, Cfg.Temps.set] at hp; cases hp
      rw [hn] at hr; exact short hr rfl
  · rintro ⟨ρ', m', h⟩
    cases h with
    | bfstore _ hp _ _ hr =>
      simp only [Expr.eval, ρAt, Cfg.Temps.set] at hp; cases hp
      rw [hn] at hr; exact short hr rfl
  · rintro ⟨ρ', m', h⟩
    cases h with
    | bfinit _ hp _ _ hr =>
      simp only [Expr.eval, ρAt, Cfg.Temps.set] at hp; cases hp
      rw [hn] at hr; exact short hr rfl
  · rintro ⟨ρ', m', h⟩
    cases h with
    | bfload hok => exact absurd hok.2 (by decide)
  · rintro ⟨ρ', m', h⟩
    cases h with
    | bfload _ _ hp hr =>
      simp only [Expr.eval, ρNull, Cfg.Temps.set] at hp; cases hp
      have : memArr'.norm (.addr 0) = .addr 0 := rfl
      rw [this] at hr; cases hr
  · rintro ⟨ρ', m', h⟩
    cases h with
    | bfload _ _ hp hr =>
      simp only [Expr.eval, ρ₁, Cfg.Temps.set] at hp; cases hp
      have : memDead.norm (.blk 0 4 .whole) = .blk 0 4 .whole := rfl
      rw [this] at hr
      cases hr with
      | blk hb' hal =>
        simp only [memDead, Mem.update, ↓reduceIte, Option.some.injEq] at hb'
        subst hb'; exact absurd hal (by decide)

/-- Temporary 3 holds an indeterminate `int`. -/
abbrev ρU : Cfg.Temps := ρ₁.set ⟨.cint, ⟨3⟩⟩ .undef

/-- **Indeterminate fields** (`Mem.BFRead`, `Mem.BFWrite`): the field of
the uninitialised `a[1]` (`memArr`) reads as indeterminate, and the
store of an indeterminate value (`BFStoreVal`) may write any value of the
field's width, here 3 (the field's byte becomes `0x30`, its other bits,
indeterminate before, taking the chosen `fill`). -/
theorem lc_bf_indet :
    (∃ v m', InstrStep ctxArr ρ₁ (.bfload (w := .b32) (s := true) ⟨2⟩ (.temp ⟨1⟩) bfU 4) memArr
      (ρ₁.set ⟨.cint, ⟨2⟩⟩ v) m' ∧ v = .undef) ∧
    ∃ m', InstrStep ctxArr ρU (.bfstore (.temp (t := .ptr) ⟨1⟩) (.temp (t := .cint) ⟨3⟩) bfU 4 false) memArr ρU m' ∧
      ∃ blk, m'.blocks 0 = some blk ∧ blk.contents 4 = .int 0x30 := by
  have hb : memArr.blocks 0 = some arr := by simp [memArr]
  have hal : ∀ (m : Mem) p, Mem.Aligned m p 1 := fun _ _ _ _ => Nat.mod_one _
  refine ⟨⟨_, _, .bfload (q := .blk 0 4 .whole) (b := 0) (o := 4) ⟨by decide, by decide⟩ bfU_fits (by decide)
      (.blk hb rfl rfl (by decide) (hal _ _))
      (.of_none fun blk h => by rw [hb] at h; cases h; exact fun j k => declTy_noVol rfl j k)
      (.mk hb (.other (fun _ _ h => by cases h) .nil)), ?_⟩,
    _, .bfstore (q := .blk 0 4 .whole) (v := .undef) (x := 3) ⟨by decide, by decide⟩ (by decide) (by decide)
      (.inr ⟨rfl, by decide⟩) (.blk hb rfl rfl (by decide) (hal _ _)) hb (by bf_writable)
      (.of_none fun blk h => by rw [hb] at h; cases h; exact fun j k => declTy_noVol rfl j k)
      (.mk (fill := [0]) hb (.other (fun _ _ h => by cases h) .nil) hb rfl), _, rfl, ?_⟩
  · decide
  · decide

/-- **The initialisation of a `const` object's bit-field writes it**
(`InstrStep.bfinit`, as `Step.initBFV`): 5 at bits 4 to 6 of the
uninitialised byte, its other bits taking the chosen `fill`, 0; **but a
store to it has no step** (`InstrStep.bfstore`: `Block.BFWritable`, C17
6.7.3p6): the storage is writable (`object true`), so the store is
refused for the `const` bits of the field alone. Nor is there an
initialisation of an object that is no slot of the activation
(`bfinit`, as `init`). -/
theorem lc_bfinit_const :
    (∃ m', InstrStep ctxArr ρ₁ (.bfstore (.temp (t := .ptr) ⟨1⟩) (ci 5) bfU 4 true) memC ρ₁ m' ∧
      ∃ blk, m'.blocks 0 = some blk ∧ blk.contents 4 = .int 0x50) ∧
    (¬ ∃ ρ' m', InstrStep ctxArr ρ₁ (.bfstore (.temp (t := .ptr) ⟨1⟩) (ci 5) bfU 4 false) memC ρ' m') ∧
    ¬ ∃ ρ' m', InstrStep ctx ρ₁ (.bfstore (.temp (t := .ptr) ⟨1⟩) (ci 5) bfU 4 true) memC ρ' m' := by
  have hb : memC.blocks 0 = some arrC := by simp [memC]
  refine ⟨⟨_, .bfinit (q := .blk 0 4 .whole) (v := .int 5) (x := 5) (sl := 0) ⟨by decide, by decide⟩ (by decide) (by decide)
    (.inl rfl) (.blk hb rfl rfl (by decide) fun _ _ => Nat.mod_one _) rfl
    (.of_none fun blk h => by rw [hb] at h; cases h; exact fun j k => declTy_noVol rfl j k)
    (.mk (fill := [0]) hb (.other (fun _ _ h => by cases h) .nil) hb rfl), _, rfl, by decide⟩, ?_, ?_⟩
  · rintro ⟨ρ', m', h⟩
    cases h with
    | bfstore _ hp _ _ hr hb' hw =>
      simp only [Expr.eval, ρ₁, Cfg.Temps.set] at hp
      cases hp
      have : memC.norm (.blk 0 4 .whole) = .blk 0 4 .whole := rfl
      rw [this] at hr
      cases hr with
      | blk hb'' =>
        rw [hb] at hb'; cases hb'
        exact hw.2 4 4 (Nat.le_refl _) (by decide) (by decide)
          ⟨by decide, C.constAt_array1 (m := 4) (e := cintQ) (qa := {}) (w := none) rfl
            (by intro c h; cases h) (by intro e l h; cases h) (sz := 4) (by decide +kernel) rfl (by decide) (by decide)⟩
  · rintro ⟨ρ', m', h⟩
    cases h with
    | bfinit _ _ _ _ _ hs => simp [ctx] at hs

/-- `struct B { const unsigned a : 3; unsigned b : 4; }`
(`C.SemTestsWritable.bBlk`) at block 0, and temporary 1 holding its
address. -/
abbrev memB : Mem := C.SemTests.mem1 C.SemTestsWritable.bBlk
abbrev ρB : Cfg.Temps := ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 0 .whole))

theorem memB_noVol : ∀ blk, memB.blocks 0 = some blk → ∀ j k, ¬ blk.VolatileAt j k := by
  intro blk h j k
  simp only [memB, C.SemTests.mem1, ↓reduceIte, Option.some.injEq] at h
  subst h
  refine Block.not_volatileAt_byte (fun k hk => ?_) k
  by_cases hj : j < 4
  · have : ∀ j < 4, ∀ k < 8, C.SemTestsWritable.bBlk.noVolAtB j k = true := by decide +kernel
    exact this j hj k hk
  · simp [Block.noVolAtB, C.SemTestsWritable.bBlk, C.SemTestsWritable.wblk, hj]

/-- **A bit-field store asks writability of the field's bits only**
(`Block.BFWritable`, C17 6.7.3p6): `b`, sharing its byte with the
`const` bit-field `a`, is stored, while a byte store at the same byte has
no step. -/
theorem lc_bfstore_mask_writable :
    (∃ m', InstrStep ctxArr ρB (.bfstore (.temp (t := .ptr) ⟨1⟩) (ci 5) (C.SemTestsTyped.bfL 0 3 4) 4 false)
      memB ρB m') ∧
    ¬ ∃ ρ' m', InstrStep ctxArr ρB (.store (.temp (t := .ptr) ⟨1⟩) (.const (w := .b8) (s := false) 5) 1) memB ρ' m' := by
  have hb : memB.blocks 0 = some C.SemTestsWritable.bBlk := by simp [memB, C.SemTests.mem1]
  refine ⟨⟨_, .bfstore (q := .blk 0 0 .whole) (v := .int 5) (x := 5) ⟨by decide, by decide⟩ (by decide) (by decide)
    (.inl rfl) (.blk hb rfl rfl (by decide) fun _ _ => Nat.mod_one _) hb C.SemTestsWritable.bf_writable_b
    (.of_none fun blk h => memB_noVol blk h)
    (.mk (fill := [0]) hb (.other (fun _ _ h => by cases h) .nil) hb rfl)⟩, ?_⟩
  rintro ⟨ρ', m', h⟩
  cases h with
  | store hp _ hs =>
    simp only [Expr.eval, ρB, Cfg.Temps.set] at hp
    cases hp
    cases hs with
    | mk hr hb' hw _ =>
      have : memB.norm (.blk 0 0 .whole) = .blk 0 0 .whole := rfl
      rw [this] at hr
      cases hr with
      | blk hb'' =>
        rw [hb] at hb'; cases hb'
        have hcs : (Cfg.chunkOf (Sty.int Bits.b8 false)).size = 1 := rfl
        have h255 : ∀ k < 8, (255 : BitVec 8).getLsbD k = true := by decide
        refine C.SemTestsWritable.not_bf_writable_a ⟨hw.1, fun j k h1 h2 hm hc => ?_⟩
        have hj : j = 0 := by simp [bfCoverOff, bfCoverLen, C.SemTestsTyped.bfL] at h1 h2; omega
        subst hj
        exact hw.2 0 k (Nat.le_refl _) (by rw [hcs]; omega) (h255 k (C.SemTestsWritable.bf_mask_bit hm)) hc

/-- **A bit-field access exposes the pointer fragments it reads**, as
`Mem.BFRead` and `Mem.BFWrite` do (`C.SemTestsBitfields.bf_read_frag`,
`bf_write_frag`, `bf_write_full_no_expose`), through the instructions:
in `C.SemTestsR3.fragMem₁`, whose block 0 starts with a fragment of a
pointer to block 1, the signed 3-bit field over that byte reads its low
bits, `-4`, the field's least value, and exposes block 1; a store to a
field keeping some of the byte's bits exposes it too, and one to a field
filling the byte does not. -/
theorem lc_bf_frag_expose :
    (∀ ρ' m', InstrStep ctxArr ρB (.bfload (w := .b32) (s := true) ⟨2⟩ (.temp ⟨1⟩) C.SemTestsBitfields.bfA 1)
      C.SemTestsR3.fragMem₁ ρ' m' → ρ' = ρB.set ⟨.cint, ⟨2⟩⟩ (.int (-4)) ∧ m' = C.SemTestsR3.fragMem₂) ∧
    (∀ m', InstrStep ctxArr ρB (.bfstore (.temp (t := .ptr) ⟨1⟩) (ci 0) C.SemTestsBitfields.bfB 1 false)
      C.SemTestsR3.fragMem₁ ρB m' → m'.blocks 1 = C.SemTestsR3.fragMem₂.blocks 1) ∧
    (∀ m', InstrStep ctxArr ρB (.bfstore (.temp (t := .ptr) ⟨1⟩) (ci 0) C.SemTestsBitfields.bf8 1 false)
      C.SemTestsR3.fragMem₁ ρB m' → m'.blocks 1 = C.SemTestsR3.fragMem₁.blocks 1) := by
  have hn : C.SemTestsR3.fragMem₁.norm (.blk 0 0 .whole) = .blk 0 0 .whole := rfl
  have hx : ∀ {x : Int}, BFStoreVal C.SemTestsBitfields.bfB (.int 0) x → x = 0 := by
    intro x h; rcases h with h | ⟨h, -⟩ <;> cases h; rfl
  have hx8 : ∀ {x : Int}, BFStoreVal C.SemTestsBitfields.bf8 (.int 0) x → x = 0 := by
    intro x h; rcases h with h | ⟨h, -⟩ <;> cases h; rfl
  refine ⟨fun ρ' m' h => ?_, fun m' h => ?_, fun m' h => ?_⟩
  · cases h with
    | bfload _ _ hp hr _ hB =>
      simp only [Expr.eval, ρB, Cfg.Temps.set] at hp; cases hp
      rw [hn] at hr
      cases hr with
      | blk =>
        obtain ⟨h1, h2⟩ := (C.SemTestsBitfields.bf_read_frag _ _).1 hB
        exact ⟨by rw [h2], h1⟩
  · cases h with
    | bfstore _ hp he hsv hr _ _ _ hB =>
      simp only [Expr.eval, ρB, Cfg.Temps.set] at hp; cases hp
      simp only [Expr.eval, ci] at he; cases he
      obtain rfl := hx hsv
      rw [hn] at hr
      cases hr with
      | blk => exact (C.SemTestsBitfields.bf_write_frag _ hB).2.2
  · cases h with
    | bfstore _ hp he hsv hr _ _ _ hB =>
      simp only [Expr.eval, ρB, Cfg.Temps.set] at hp; cases hp
      simp only [Expr.eval, ci] at he; cases he
      obtain rfl := hx8 hsv
      rw [hn] at hr
      cases hr with
      | blk => exact (C.SemTestsBitfields.bf_write_full_no_expose _ hB).2.1

/-- `Instr.isBf`: the bit-field accesses, which selection lowers by their
own fixed rules (docs/design/BITFIELDS.md, BF-2). -/
theorem lc_bf_isBf :
    (Instr.bfload (w := .b32) (s := true) ⟨2⟩ (.temp ⟨1⟩) bfU 4).isBf = true ∧
      (Instr.bfstore (.temp (t := .ptr) ⟨1⟩) (ci 5) bfU 4 false).isBf = true ∧
      (Instr.bfstore (.temp (t := .ptr) ⟨1⟩) (ci 5) bfU 4 true).isBf = true ∧
      (Instr.store (.temp (t := .ptr) ⟨1⟩) (ci 7) 4).isBf = false := ⟨rfl, rfl, rfl, rfl⟩

end VerifiedCC.IR.Lc.SemTests
