/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Closed

/-!
# Semantics tests of floating point (milestone 4, the floats slice)

One test, or a positive and a negative one, per rule of
`docs/C-SEMANTICS.md`, *Floating point*, on concrete bit patterns. Like
`SemTests.lean`, they import only the definitions. The C view's
arithmetic is over `Rat`, so the tests evaluate it with `decide +kernel`
(plain `decide` gets stuck on it).
-/

namespace VerifiedCC.C.SemTestsFloat

open CFrontend CFrontend.Ast

abbrev T : Target := Target.x86_64_linux

/-! ### Bit patterns -/

def zero64 : BitVec 64 := 0
def negZero64 : BitVec 64 := 0x8000000000000000
def one64 : BitVec 64 := 0x3FF0000000000000
def negOne64 : BitVec 64 := 0xBFF0000000000000
def negInf64 : BitVec 64 := 0xFFF0000000000000
def inf64 : BitVec 64 := 0x7FF0000000000000
/-- The positive quiet NaN with zero payload, and the negative one (x86's
default NaN). -/
def qnan64 : BitVec 64 := 0x7FF8000000000000
def negQnan64 : BitVec 64 := 0xFFF8000000000000
/-- A signalling NaN (quiet bit clear, payload 1). -/
def snan64 : BitVec 64 := 0x7FF0000000000001
def intMax64 : BitVec 64 := 0x41DFFFFFFFC00000  -- 2147483647.0
def two31 : BitVec 64 := 0x41E0000000000000     -- 2147483648.0
def negPoint9 : BitVec 64 := 0xBFECCCCCCCCCCCCD -- -0.9
def three100 : BitVec 64 := 0x4072C00000000000  -- 300.0
def e300 : BitVec 64 := 0x7E37E43C8800759C      -- 1e300
def inf32 : BitVec 32 := 0x7F800000
def two24 : BitVec 32 := 0x4B800000             -- 16777216.0f
def two64 : BitVec 64 := 0x43F0000000000000     -- 2^64
def half64 : BitVec 64 := 0x3FE0000000000000    -- 0.5
def negTwoPt5f : BitVec 32 := 0xC0200000         -- -2.5f
def two31f : BitVec 32 := 0x4F000000             -- 2147483648.0f
def qnan32 : BitVec 32 := 0x7FC00000
def negQnan32 : BitVec 32 := 0xFFC00000
def oneF : BitVec 32 := 0x3F800000               -- 1.0f

/-! ### Types -/

/-- `float` and `double` are binary32 and binary64, 4 and 8 bytes, with
their chunks; `long double` has no values, so no size, alignment or
chunk here (C17 6.2.5p10, F.2; docs/PROFILE.md, *Data model*). -/
theorem layout :
    sizeOf T (.float .float) = some 4 ∧ sizeOf T (.float .double) = some 8 ∧
      alignOf T (.float .double) = some 8 ∧ sizeOf T (.float .longDouble) = none ∧
      chunkOf T (.float .float) = some (.flt .f32) ∧ chunkOf T (.float .double) = some (.flt .f64) ∧
      chunkOf T (.float .longDouble) = none ∧ abiWidth T (.float .double) = none := by
  decide

/-! ### Conversions to integers (C17 6.3.1.4p1) -/

/-- Truncation toward zero where the result is in range; undefined (`none`)
out of range, including the narrow types, and for NaNs and infinities
(4p2). `(unsigned)-0.9` is `0` (the footnote's range `(-1, UINT_MAX+1)`). -/
theorem toInt_boundaries :
    fltToInt T .int .f64 (.f64 intMax64) = some 2147483647 ∧ fltToInt T .int .f64 (.f64 two31) = none ∧
      fltToInt T .uint .f64 (.f64 two31) = some 2147483648 ∧
      fltToInt T .uint .f64 (.f64 negPoint9) = some 0 ∧ fltToInt T .uint .f64 (.f64 negOne64) = none ∧
      fltToInt T .schar .f64 (.f64 three100) = none ∧ fltToInt T .short .f64 (.f64 three100) = some 300 ∧
      fltToInt T .long .f64 (.f64 qnan64) = none ∧ fltToInt T .long .f64 (.f64 inf64) = none ∧
      fltToInt T .ulong .f64 (.f64 two64) = none := by
  decide +kernel

/-- `(int)2147483648.0` has no conversion: undefined (6.3.1.4p1). -/
theorem conv_toInt_ub (m m' : Mem) (v : Val) :
    ¬ Conv T m .cast (.float .double) (.int .int) (.f64 two31) m' v := by
  intro h
  cases h with
  | fltToFlt _ _ _ hd => cases hd
  | fltToInt _ hs hf hd _ _ hr =>
    cases hs; cases hd
    have e : fltFmt T .double = some .f64 := rfl
    rw [e] at hf; cases hf
    have e' : fltToInt T .int .f64 (.f64 two31) = none := by decide +kernel
    rw [e'] at hr; cases hr
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- The binary32 branch: `(int)-2.5f` is `-2` (toward zero), `(int)2^31f`
has no value (out of range) and `(unsigned)2^31f` is `2147483648`. -/
theorem toInt_float_boundaries :
    fltToInt T .int .f32 (.f32 negTwoPt5f) = some (-2) ∧ fltToInt T .int .f32 (.f32 two31f) = none ∧
      fltToInt T .uint .f32 (.f32 two31f) = some 2147483648 := by
  decide +kernel

/-- So `(int)-2.5f` converts, to `-2`, and `(int)2147483648.0f` has no
conversion: undefined (6.3.1.4p1). -/
theorem conv_float_toInt (m m' : Mem) (v : Val) :
    Conv T m .cast (.float .float) (.int .int) (.f32 negTwoPt5f) m (.int (-2)) ∧
      ¬ Conv T m .cast (.float .float) (.int .int) (.f32 two31f) m' v := by
  refine ⟨.fltToInt (.inr rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel), fun h => ?_⟩
  cases h with
  | fltToFlt _ _ _ hd => cases hd
  | fltToInt _ hs hf hd _ _ hr =>
    cases hs; cases hd
    have e : fltFmt T .float = some .f32 := rfl
    rw [e] at hf; cases hf
    have e' : fltToInt T .int .f32 (.f32 two31f) = none := by decide +kernel
    rw [e'] at hr; cases hr
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- `(unsigned)-0.9` converts, to `0`. -/
theorem conv_toUnsigned_defined (m : Mem) :
    Conv T m .cast (.float .double) (.int .uint) (.f64 negPoint9) m (.int 0) :=
  .fltToInt (.inr rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel)

/-- A conversion to `_Bool` is a comparison with 0 (6.3.1.2, `toBool`),
not a truncation: no `(_Bool)0.5` is `0`. -/
theorem conv_toBool_not_trunc (m m' : Mem) :
    ¬ Conv T m .cast (.float .double) (.int .bool) (.f64 half64) m' (.int 0) := by
  intro h
  cases h with
  | fltToInt _ _ _ hd hb _ => cases hd; exact hb rfl
  | fltToFlt _ _ _ hd => cases hd
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- The `.toBool` conversion (the frontend's for `(_Bool)x`,
`SemTestsFloatFrontend.frontend_toBool`) compares with zero (6.3.1.2):
`0.5` and a NaN are `1`, `-0.0` is `0`. -/
theorem conv_toBool_values (m : Mem) :
    Conv T m .toBool (.float .double) (.int .bool) (.f64 half64) m (.int 1) ∧
      Conv T m .toBool (.float .double) (.int .bool) (.f64 qnan64) m (.int 1) ∧
      Conv T m .toBool (.float .double) (.int .bool) (.f64 negZero64) m (.int 0) := by
  refine ⟨.toBool (t := true) ?_, .toBool (t := true) ?_, .toBool (t := false) ?_⟩ <;>
    simp only [truth] <;> decide +kernel

/-- The usual arithmetic conversions never convert a floating operand to
an integer type (6.3.1.8p1: the common real type of a floating operand is
floating). -/
theorem usualArith_not_toInt (m m' : Mem) (v : Val) :
    ¬ Conv T m .usualArith (.float .double) (.int .int) (.f64 one64) m' v := by
  intro h
  cases h with
  | fltToInt hk => rcases hk with h | h <;> cases h
  | fltToFlt _ _ _ hd => cases hd
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- A conversion of a floating value to `_Bool` is not in the slice as a
truncating conversion (`toBool` is). -/
theorem slice_toBool_not_trunc : ¬ ConvInSlice T .cast (.float .double) (.int .bool) := by
  simp [ConvInSlice, CplxConvInSlice, IsCplx, cplxFmt, IsFlt, IsInt64, fltFmt]

/-! ### Conversions from integers (6.3.1.4p2) -/

/-- Rounded to nearest, ties to even: `16777217` to `float` is
`16777216.0f`; `ULONG_MAX` to `double` is `2^64`; `-1` is exact. -/
theorem fromInt :
    intToFlt T .int .f32 16777217 = .f32 two24 ∧ intToFlt T .ulong .f64 18446744073709551615 = .f64 two64 ∧
      intToFlt T .int .f64 (-1) = .f64 negOne64 := by
  decide +kernel

/-- A `__int128` operand has no conversion to a floating type here (it
is outside the slice, so stuck, not undefined): the 64-bit conversions do
not cover it, and `2^64` must not become `0.0`. -/
theorem int128_toFlt_none (m m' : Mem) (v : Val) :
    ¬ Conv T m .cast (.int .int128) (.float .double) (.int (2 ^ 64)) m' v := by
  intro h
  cases h with
  | int _ _ hd => cases hd
  | intToFlt _ hs hw => cases hs; exact absurd hw (by decide)
  | fltToInt _ hs => cases hs
  | fltToFlt _ hs => cases hs
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- Nor has a floating value a conversion to `__int128` (outside the
slice, as the other direction): `(__int128)1.0` does not step. -/
theorem toInt128_none (m m' : Mem) (v : Val) :
    ¬ Conv T m .cast (.float .double) (.int .int128) (.f64 one64) m' v := by
  intro h
  cases h with
  | fltToInt _ _ _ hd _ hw => cases hd; exact absurd hw (by decide)
  | fltToFlt _ _ _ hd => cases hd
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-! ### Comparisons and truth values (6.5.8, 6.5.9, 6.3.1.2) -/

/-- Every ordered comparison with a NaN is false, so `!(NaN < 1)` is true
while `NaN >= 1` is false (F.9.3); `NaN != NaN`; `-0.0 == 0.0`. -/
theorem compare :
    fltCmp .f64 .lt (.f64 qnan64) (.f64 one64) = some false ∧
      fltCmp .f64 .ge (.f64 qnan64) (.f64 one64) = some false ∧
      fltCmp .f64 .ne (.f64 qnan64) (.f64 qnan64) = some true ∧
      fltCmp .f64 .eq (.f64 qnan64) (.f64 qnan64) = some false ∧
      fltCmp .f64 .eq (.f64 negZero64) (.f64 zero64) = some true ∧
      fltCmp .f64 .lt (.f64 negInf64) (.f64 zero64) = some true := by
  decide +kernel

/-- A NaN is true and `-0.0` false as a condition (6.3.1.2). -/
theorem truth_float (m : Mem) :
    truth m (.f64 qnan64) = some true ∧ truth m (.f64 negZero64) = some false ∧
      truth m (.f32 0) = some false := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [truth] <;> decide +kernel

/-! ### Arithmetic (6.5.5, 6.5.6, F.3) -/

/-- `%` has no floating form (a constraint, 6.5.5p2): a floating `%` is
not a node of the slice. -/
theorem slice_no_fmod (a b : Ast.Expr) (ty : QualType) : ¬ NodeInSlice T (.arith .rem .double a b false) ty := by
  simp [NodeInSlice, arithIntOf, fltBinOp]

/-- Where no operand is a signalling NaN, no `fmin`/`fmax` tie arises and
the reference result is not a NaN, the C view permits exactly the
reference result. -/
theorem permitted_det {op : IEEEFloat.C.BinOp} {a b r : BitVec 64}
    (hs : (IEEEFloat.Bits.isSNaN (f := IEEEFloat.Format.binary64) a ||
      IEEEFloat.Bits.isSNaN (f := IEEEFloat.Format.binary64) b) = false)
    (hz : op.zeroTie (f := IEEEFloat.Format.binary64) a b = false)
    (hx : IEEEFloat.Bits.isNaN (f := IEEEFloat.Format.binary64) (IEEEFloat.C.BinOp.ref IEEEFloat.Format.binary64 op a b) = false) :
    X86Float.C.Double.BinPermitted op a b r ↔ r = IEEEFloat.C.BinOp.ref IEEEFloat.Format.binary64 op a b := by
  simp only [X86Float.C.Double.BinPermitted, IEEEFloat.C.BinOp.Permitted, IEEEFloat.C.BinOp.PermittedBy, hs, hz,
    Bool.false_eq_true, ↓reduceIte, IEEEFloat.C.QuietRel, hx, forall_const]
  constructor
  · exact fun h => h.1
  · intro h; exact ⟨h, fun h' => absurd h' (by simp)⟩

/-- `1.0 / -0.0` is defined, and is `-∞` (F.3; not the undefined
behaviour of 6.5.5p5), so `1 / -0.0 < 0`. -/
theorem div_negZero (r : Val) : FltArith .f64 .div (.f64 one64) (.f64 negZero64) r ↔ r = .f64 negInf64 := by
  have href : IEEEFloat.C.BinOp.ref .binary64 .div one64 negZero64 = negInf64 :=
    BitVec.eq_of_toNat_eq (by decide +kernel)
  constructor
  · intro h
    cases h with
    | f64 hop hp =>
      simp only [fltBinOp, Option.some.injEq] at hop; subst hop
      rw [permitted_det (by decide +kernel) (by decide) (by rw [href]; decide +kernel), href] at hp
      rw [hp]
  · rintro rfl
    exact .f64 rfl ((permitted_det (by decide +kernel) (by decide) (by rw [href]; decide +kernel)).2 href.symm)

/-- `0.0 / 0.0` permits every quiet NaN, of either sign (x86 gives the
negative one at run time, GCC folds the positive one), and no number. -/
theorem zero_div_zero :
    FltArith .f64 .div (.f64 zero64) (.f64 zero64) (.f64 qnan64) ∧
      FltArith .f64 .div (.f64 zero64) (.f64 zero64) (.f64 negQnan64) ∧
      ¬ FltArith .f64 .div (.f64 zero64) (.f64 zero64) (.f64 zero64) := by
  refine ⟨.f64 rfl (by decide +kernel), .f64 rfl (by decide +kernel), ?_⟩
  intro h
  cases h with
  | f64 hop hp =>
    simp only [fltBinOp, Option.some.injEq] at hop; subst hop
    exact absurd hp (by decide +kernel)

/-- So does `0.0f / 0.0f`, in binary32. -/
theorem zero_div_zero_float :
    FltArith .f32 .div (.f32 0) (.f32 0) (.f32 0x7FC00000) ∧
      FltArith .f32 .div (.f32 0) (.f32 0) (.f32 0xFFC00000) ∧
      ¬ FltArith .f32 .div (.f32 0) (.f32 0) (.f32 0) := by
  refine ⟨.f32 rfl (by decide +kernel), .f32 rfl (by decide +kernel), ?_⟩
  intro h
  cases h with
  | f32 hop hp =>
    simp only [fltBinOp, Option.some.injEq] at hop; subst hop
    exact absurd hp (by decide +kernel)

/-- `-x` through the expression rule (`Red.fneg`): `-(+0.0f)` is `-0.0f`
and `-(+0.0)` is `-0.0`, in their own formats, and nothing else. -/
theorem fneg_zero (X : Ctx) (hX : X.L.target = T) (e : Ast.Expr) (m m' : Mem) (r : RExpr) :
    Red X (.op (.unary .neg .float e) (.mk (.float .float) {} none) [.val (.f32 0) []]) m (.val (.f32 0x80000000) []) m ∧
      Red X (.op (.unary .neg .double e) (.mk (.float .double) {} none) [.val (.f64 zero64) []]) m (.val (.f64 negZero64) []) m ∧
      (Red X (.op (.unary .neg .double e) (.mk (.float .double) {} none) [.val (.f64 zero64) []]) m r m' → r = .val (.f64 negZero64) []) := by
  have e₁ : arithFltOf X.L.target .float = some .f32 := by rw [hX]; rfl
  have e₂ : arithFltOf X.L.target .double = some .f64 := by rw [hX]; rfl
  refine ⟨.fneg e₁ (by decide +kernel), .fneg e₂ (by decide +kernel), fun h => ?_⟩
  cases h with
  | fneg hk hn =>
    rw [e₂] at hk; cases hk
    have : fltNeg .f64 (.f64 zero64) = some (.f64 negZero64) := by decide +kernel
    rw [this] at hn; cases hn; rfl
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- A `float` unary minus has no step on a binary64 operand: the format
is the node's kind (`arithFltOf`), not the operand's. -/
theorem fneg_mismatch (X : Ctx) (hX : X.L.target = T) (e : Ast.Expr) (m m' : Mem) (r : RExpr) :
    ¬ Red X (.op (.unary .neg .float e) (.mk (.float .float) {} none) [.val (.f64 zero64) []]) m r m' := by
  intro h
  have e₁ : arithFltOf X.L.target .float = some .f32 := by rw [hX]; rfl
  cases h with
  | fneg hk hn =>
    rw [e₁] at hk; cases hk
    simp [fltNeg] at hn
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- A signalling-NaN operand permits any result (F.2.1, the C view's
reading): `sNaN + 1.0` may be `0.0` or `1.0`, so both outcomes of
`sNaN + 1.0 == 0.0` are reachable. Not undefined. -/
theorem snan_any :
    FltArith .f64 .add (.f64 snan64) (.f64 one64) (.f64 zero64) ∧
      FltArith .f64 .add (.f64 snan64) (.f64 one64) (.f64 one64) := by
  exact ⟨.f64 rfl (by decide +kernel), .f64 rfl (by decide +kernel)⟩

/-- Unary minus flips the sign bit (6.5.3.3p3): `-(+0.0)` is `-0.0`, while
`0.0 - 0.0` is `+0.0` only, so `-x` is not `0 - x`. It is exact on a
signalling NaN too. -/
theorem neg_not_sub (r : Val) :
    fltNeg .f64 (.f64 zero64) = some (.f64 negZero64) ∧ fltNeg .f64 (.f64 snan64) = some (.f64 0xFFF0000000000001) ∧
      (FltArith .f64 .sub (.f64 zero64) (.f64 zero64) r → r = .f64 zero64) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have href : IEEEFloat.C.BinOp.ref .binary64 .sub zero64 zero64 = zero64 :=
    BitVec.eq_of_toNat_eq (by decide +kernel)
  intro h
  cases h with
  | f64 hop hp =>
    simp only [fltBinOp, Option.some.injEq] at hop; subst hop
    rw [permitted_det (by decide +kernel) (by decide) (by rw [href]; decide +kernel), href] at hp
    rw [hp]

/-! ### Evaluation -/

def dblTy : QualType := .mk (.float .double) {} none
def intQT : QualType := .mk (.int .int) {} none

/-- A `double` constant is the frontend's bit pattern, as a `double`
(6.4.4.2): its format is its type's, and a binary32 pattern under
`double` has no rule. -/
theorem floatConst_double (X : Ctx) (hX : X.L.target = T) (n : BitVec 64) (b : BitVec 32) (c : ValueCat)
    (l : SrcPos) (m m' : Mem) (r : RExpr) :
    (Red X (.src (.mk (.floatConst (.binary64 n)) dblTy c l)) m r m' → r = .val (.f64 n) []) ∧
      ¬ Red X (.src (.mk (.floatConst (.binary32 b)) dblTy c l)) m r m' := by
  have e : fltFmt T .double = some .f64 := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases h with
    | floatConst hty hf hv =>
      cases hty
      rw [hX, e] at hf; cases hf; cases hv; rfl
    | unfold hk => simp [kidsOf] at hk
  · cases h with
    | floatConst hty hf hv =>
      cases hty
      rw [hX, e] at hf; cases hf; cases hv
    | unfold hk => simp [kidsOf] at hk

/-- An unsequenced write and read of the same `double` object in the two
operands of `+` are undefined (6.5p2), as for integers. -/
theorem farith_conflict_ub (X : Ctx) (a b : Ast.Expr) (m : Mem) :
    ¬ ∃ r' m', Red X (.op (.arith .add .double a b false) dblTy
      [.val (.f64 one64) [⟨true, 0, 0, 8, false, false, .plain⟩], .val (.f64 one64) [⟨false, 0, 0, 8, false, false, .plain⟩]]) m r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | farith _ hnc _ =>
    exact hnc 0 1 _ _ (by decide) rfl rfl (by unfold Conflict Touch.Same; decide)
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

def fltQT : QualType := .mk (.float .float) {} none
def one32 : BitVec 32 := 0x3F800000

/-- `float` arithmetic rounds to binary32 (F.3, `FLT_EVAL_METHOD == 0`):
`16777216.0f + 1.0f` is `16777216.0f` through the expression rule, and
the comparison of the sum with `16777216.0f` is `1`. -/
theorem farith_float_rounds (X : Ctx) (hX : X.L.target = T) (a b : Ast.Expr) (m m' : Mem) (r : RExpr)
    (h : Red X (.op (.arith .add .float a b false) fltQT [.val (.f32 two24) [], .val (.f32 one32) []]) m r m') :
    r = .val (.f32 two24) [] := by
  have href : IEEEFloat.C.BinOp.ref .binary32 .add two24 one32 = two24 :=
    BitVec.eq_of_toNat_eq (by decide +kernel)
  cases h with
  | farith hk _ ha =>
    rw [hX] at hk
    have e : arithFltOf T .float = some .f32 := rfl
    rw [e] at hk; cases hk
    cases ha with
    | f32 hop hp =>
      simp only [fltBinOp, Option.some.injEq] at hop; subst hop
      simp only [X86Float.C.Single.BinPermitted, IEEEFloat.C.BinOp.Permitted, IEEEFloat.C.BinOp.PermittedBy,
        IEEEFloat.C.QuietRel] at hp
      have hs : (IEEEFloat.Bits.isSNaN (f := IEEEFloat.Format.binary32) two24 ||
          IEEEFloat.Bits.isSNaN (f := IEEEFloat.Format.binary32) one32) = false := by decide +kernel
      have hz : IEEEFloat.C.BinOp.zeroTie (f := IEEEFloat.Format.binary32) .add two24 one32 = false := by decide
      have hx : IEEEFloat.Bits.isNaN (f := IEEEFloat.Format.binary32) (IEEEFloat.C.BinOp.ref .binary32 .add two24 one32)
          = false := by rw [href]; decide +kernel
      simp only [hs, hz, hx, Bool.false_eq_true, ↓reduceIte, forall_const] at hp
      rw [hp.1, href]; rfl
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- ... and the addition takes that step. -/
theorem farith_float_steps (X : Ctx) (hX : X.L.target = T) (a b : Ast.Expr) (m : Mem) :
    Red X (.op (.arith .add .float a b false) fltQT [.val (.f32 two24) [], .val (.f32 one32) []]) m
      (.val (.f32 two24) []) m := by
  have href : IEEEFloat.C.BinOp.ref .binary32 .add two24 one32 = two24 :=
    BitVec.eq_of_toNat_eq (by decide +kernel)
  have e : arithFltOf X.L.target .float = some .f32 := by rw [hX]; rfl
  have hnc : NoConflict [[], []] := by
    intro i j f g _ hi _ hc
    obtain ⟨x, hx, -⟩ := hc
    have : f = [] := by rcases i with _ | _ | i <;> simp at hi <;> exact hi
    subst this; cases hx
  refine .farith (f₁ := []) (f₂ := []) e hnc (.f32 rfl ?_)
  simp only [X86Float.C.Single.BinPermitted, IEEEFloat.C.BinOp.Permitted, IEEEFloat.C.BinOp.PermittedBy,
    IEEEFloat.C.QuietRel]
  have hs : (IEEEFloat.Bits.isSNaN (f := IEEEFloat.Format.binary32) two24 ||
      IEEEFloat.Bits.isSNaN (f := IEEEFloat.Format.binary32) one32) = false := by decide +kernel
  have hz : IEEEFloat.C.BinOp.zeroTie (f := IEEEFloat.Format.binary32) .add two24 one32 = false := by decide
  have hn : IEEEFloat.Bits.isNaN (f := IEEEFloat.Format.binary32) two24 = false := by decide +kernel
  simp only [hs, hz, Bool.false_eq_true, ↓reduceIte, href, hn]
  exact ⟨fun _ => rfl, fun h => by cases h⟩

def onePt5 : BitVec 32 := 0x3FC00000
def two32 : BitVec 32 := 0x40000000
def three32 : BitVec 32 := 0x40400000

/-- `1.5f * 2.0f` is `3.0f` through the expression rule (not `3.5f`, the
sum). -/
theorem farith_float_mul (X : Ctx) (hX : X.L.target = T) (a b : Ast.Expr) (m : Mem) :
    Red X (.op (.arith .mul .float a b false) fltQT [.val (.f32 onePt5) [], .val (.f32 two32) []]) m
      (.val (.f32 three32) []) m := by
  have href : IEEEFloat.C.BinOp.ref .binary32 .mul onePt5 two32 = three32 :=
    BitVec.eq_of_toNat_eq (by decide +kernel)
  have e : arithFltOf X.L.target .float = some .f32 := by rw [hX]; rfl
  have hnc : NoConflict [[], []] := by
    intro i j f g _ hi _ hc
    obtain ⟨x, hx, -⟩ := hc
    have : f = [] := by rcases i with _ | _ | i <;> simp at hi <;> exact hi
    subst this; cases hx
  refine .farith (f₁ := []) (f₂ := []) e hnc (.f32 rfl ?_)
  simp only [X86Float.C.Single.BinPermitted, IEEEFloat.C.BinOp.Permitted, IEEEFloat.C.BinOp.PermittedBy,
    IEEEFloat.C.QuietRel]
  have hs : (IEEEFloat.Bits.isSNaN (f := IEEEFloat.Format.binary32) onePt5 ||
      IEEEFloat.Bits.isSNaN (f := IEEEFloat.Format.binary32) two32) = false := by decide +kernel
  have hz : IEEEFloat.C.BinOp.zeroTie (f := IEEEFloat.Format.binary32) .mul onePt5 two32 = false := by
    decide
  have hn : IEEEFloat.Bits.isNaN (f := IEEEFloat.Format.binary32) three32 = false := by decide +kernel
  simp only [hs, hz, Bool.false_eq_true, ↓reduceIte, href, hn]
  exact ⟨fun _ => rfl, fun h => by cases h⟩

theorem cmpFlt_float_eq (X : Ctx) (hX : X.L.target = T) (a b : Ast.Expr) (m : Mem) :
    Red X (.op (.cmp .eq .float a b false) intQT [.val (.f32 two24) [], .val (.f32 two24) []]) m
      (.val (.int 1) []) m := by
  have e : cmpFltOf X.L.target .float = some .f32 := by rw [hX]; rfl
  have hnc : NoConflict [[], []] := by
    intro i j f g _ hi _ hc
    obtain ⟨x, hx, -⟩ := hc
    have : f = [] := by rcases i with _ | _ | i <;> simp at hi <;> exact hi
    subst this; cases hx
  exact .cmpFlt (o := .eq) (t := true) e hnc (by decide +kernel)

/-- So are those in the operands of `<`. -/
theorem cmpFlt_conflict_ub (X : Ctx) (a b : Ast.Expr) (m : Mem) :
    ¬ ∃ r' m', Red X (.op (.cmp .lt .double a b false) intQT
      [.val (.f64 one64) [⟨true, 0, 0, 8, false, false, .plain⟩], .val (.f64 one64) [⟨false, 0, 0, 8, false, false, .plain⟩]]) m r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | cmpFlt _ hnc _ =>
    exact hnc 0 1 _ _ (by decide) rfl rfl (by unfold Conflict Touch.Same; decide)
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-! ### The frontend's mixed expressions

The semantics' side of `SemTestsFloatFrontend`: for `float x =
16777216.0f`, the frontend makes `x + 1 == x` a `float` sum of `x` and
`1` converted to `float`, compared in `float`, and `x + 1.0 != x` a
`double` sum and comparison of `x` converted to `double`. -/

def dblQT : QualType := .mk (.float .double) {} none
def two24d : BitVec 64 := 0x4170000000000000    -- 16777216.0
def two24p1d : BitVec 64 := 0x4170000010000000  -- 16777217.0

/-- `x + 1 == x`: `1` converts to `1.0f` (6.3.1.8, `Conv.intToFlt`); the
`float` sum is `16777216.0f` (`farith_float_steps`) and `==` gives `1`
(`cmpFlt_float_eq`). -/
theorem mixed_float_conv (m : Mem) : Conv T m .usualArith (.int .int) (.float .float) (.int 1) m (.f32 one32) :=
  .intToFlt (.inl rfl) rfl (by decide) rfl rfl (by decide +kernel)

/-- `x + 1.0 != x`: `x` widens exactly to `16777216.0` (`Conv.fltToFlt`),
the `double` sum is `16777217.0`, exact, and `!=` gives `1`. -/
theorem mixed_double (X : Ctx) (hX : X.L.target = T) (a b : Ast.Expr) (m : Mem) :
    Conv T m .usualArith (.float .float) (.float .double) (.f32 two24) m (.f64 two24d) ∧
      Red X (.op (.arith .add .double a b false) dblQT [.val (.f64 two24d) [], .val (.f64 one64) []]) m
        (.val (.f64 two24p1d) []) m ∧
      Red X (.op (.cmp .ne .double a b false) intQT [.val (.f64 two24p1d) [], .val (.f64 two24d) []]) m
        (.val (.int 1) []) m := by
  have hnc : NoConflict [[], []] := by
    intro i j f g _ hi _ hc
    obtain ⟨x, hx, -⟩ := hc
    have : f = [] := by rcases i with _ | _ | i <;> simp at hi <;> exact hi
    subst this; cases hx
  have href : IEEEFloat.C.BinOp.ref .binary64 .add two24d one64 = two24p1d :=
    BitVec.eq_of_toNat_eq (by decide +kernel)
  have ea : arithFltOf X.L.target .double = some .f64 := by rw [hX]; rfl
  have ec : cmpFltOf X.L.target .double = some .f64 := by rw [hX]; rfl
  refine ⟨.fltToFlt (.inl rfl) rfl rfl rfl rfl (.f32f64 (by decide +kernel)), ?_, ?_⟩
  · exact .farith (f₁ := []) (f₂ := []) ea hnc
      (.f64 rfl ((permitted_det (by decide +kernel) (by decide) (by rw [href]; decide +kernel)).2 href.symm))
  · exact .cmpFlt (o := .ne) (t := true) ec hnc (by decide +kernel)

/-- A `float` argument of a call without a prototype is promoted to
`double` (C11 6.5.2.2p6, the frontend's `.defaultArgPromotion` node,
`SemTestsFloatFrontend.frontend_promote_float`): `2^24` becomes the
binary64 `2^24`, exactly. -/
theorem promote_float (m : Mem) :
    Conv T m .defaultArgPromotion (.float .float) (.float .double) (.f32 two24) m (.f64 two24d) :=
  .fltToFlt (.inr (.inr (.inr rfl))) rfl rfl rfl rfl (.f32f64 (by decide +kernel))

/-! ### Conversions between the formats (6.3.1.5) -/

/-- `(float)1e300` is `+∞`, not undefined (F.3); a cast to the same type
keeps a signalling NaN's bits (6.5.4; IEEE 754-2019 §5.5.1). -/
theorem convert :
    FltConv .f64 .f32 (.f64 e300) (.f32 inf32) ∧
      ∀ r, FltConv .f64 .f64 (.f64 snan64) r → r = .f64 snan64 := by
  refine ⟨.f64f32 (by decide +kernel), fun r h => ?_⟩
  cases h with
  | f64f64 hp =>
    simp only [IEEEFloat.C.ConvertPermitted, IEEEFloat.C.ConvertPermittedBy, ↓reduceDIte] at hp
    rw [hp]

/-- A quiet NaN changing format may become a quiet NaN of either sign
(the sign of a NaN is not specified, 6.2.6.1, F.3), but not a number:
`(double)NaNf` and `(float)NaN`. -/
theorem convert_nan :
    FltConv .f32 .f64 (.f32 qnan32) (.f64 qnan64) ∧ FltConv .f32 .f64 (.f32 qnan32) (.f64 negQnan64) ∧
      ¬ FltConv .f32 .f64 (.f32 qnan32) (.f64 one64) ∧
      FltConv .f64 .f32 (.f64 qnan64) (.f32 qnan32) ∧ FltConv .f64 .f32 (.f64 qnan64) (.f32 negQnan32) ∧
      ¬ FltConv .f64 .f32 (.f64 qnan64) (.f32 oneF) := by
  refine ⟨.f32f64 (by decide +kernel), .f32f64 (by decide +kernel), fun h => ?_,
    .f64f32 (by decide +kernel), .f64f32 (by decide +kernel), fun h => ?_⟩
  · cases h with
    | f32f64 hp => exact absurd hp (by decide +kernel)
  · cases h with
    | f64f32 hp => exact absurd hp (by decide +kernel)

/-! ### Representation (6.2.6.1) -/

/-- A NaN's bits survive a store and a load: the bytes are the
little-endian bit pattern, read back unchanged, sign and payload
included. -/
theorem nan_bytes :
    Mem.encode (.flt .f64) (.f64 snan64) = some ((bytesOfInt 8 snan64.toNat).map .int) ∧
      fltOfBytes .f64 (bytesOfInt 8 snan64.toNat) = .f64 snan64 ∧
      fltOfBytes .f64 (bytesOfInt 8 negQnan64.toNat) = .f64 negQnan64 ∧
      fltOfBytes .f32 (bytesOfInt 4 (0xFFC00001 : BitVec 32).toNat) = .f32 0xFFC00001 := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> decide

/-- A load of a `double` decodes the bytes as the bit pattern, through
the decoding rule (`Decode.flt`): a negative NaN with a payload reads
back unchanged. -/
theorem decode_nan (m m' : Mem) (v : Val)
    (h : Mem.Decode m (.flt .f64) ([0x01, 0, 0, 0, 0, 0, 0xF8, 0xFF].map .int) m' v) :
    v = .f64 0xFFF8000000000001 := by
  have e : ∀ m'' : Mem, Mem.intBytes m'' ([0x01, 0, 0, 0, 0, 0, 0xF8, 0xFF].map .int) =
      some [0x01, 0, 0, 0, 0, 0, 0xF8, 0xFF] := fun _ => rfl
  cases h with
  | flt _ hi => rw [e] at hi; cases hi; decide
  | indet _ _ _ hi => rw [e] at hi; cases hi

/-- A volatile access of a `double` is an event with its bit pattern
(docs/C-SEMANTICS.md, *Volatile accesses*): a NaN's included, and no
other value. -/
theorem vol_double_bits (m m' : Mem) (av : AbiVal) (h : VolAbi T m (.float .double) (.f64 negQnan64) m' av) :
    av = .mk 64 negQnan64 := by
  cases h; rfl

/-- The implicit zero of a volatile `double` element (the second of
`volatile double a[2] = {1.0};`) is a volatile write of 64 zero bits at
the element's address (`Step.initZeroVol`, 6.7.9p10). -/
theorem initZeroVol_double (L : Linked) (E : EnvSpec) (log : List Event) (hT : L.target = T)
    {b ty steps i path k a stk m off sty n blk m₁ base} (hs : steps[i]? = some (.zero path))
    (hsub : subobject L.target (L.comps a.unit) ty path.toList = some (off, sty)) (hd : sty.ty = .float .double)
    (hv : sty.quals.volatile = true) (hall : ∀ st ∈ steps.take i, volStep L.target (L.comps a.unit) ty st = false)
    (hn : objSize L.target (L.comps a.unit) sty.ty = some n) (hb : m.blocks b = some blk) (ha : blk.alive)
    (hle : off + n ≤ blk.size) (hr : (m.update b (Mem.setBytes blk off (List.replicate n (.int 0)))).Reveal b m₁ base) :
    Step L E log (.stmt .null (.initRest b ty steps k) a stk m) (some (.vol true (base + off) (.mk 64 0)))
      (.stmt .null (.initRest b ty (steps.eraseIdx i) k) a (recordEv stk (.vol true (base + off) (.mk 64 0))) m₁) :=
  .initZeroVol hs hsub hv (by rw [hd]; exact id) hall hn hb ha hle (by rw [hd, hT]; rfl) hr

/-- The calls and returns outside the domain are those passing a type
with no ABI value, `long double` (`noAbiTy`; `Step.callUB`,
`Step.retOutUB`); `float` and `double` have one. -/
theorem noAbiTy_cases :
    noAbiTy T (.float .longDouble) = true ∧ noAbiTy T (.float .double) = false ∧
      noAbiTy T (.float .float) = false ∧ noAbiTy T (.int .int) = false ∧ noAbiTy T .void = false := by
  decide

/-- `Step.callUB` makes a call undefined only when it is not outside
the domain (`FltCallOut`; docs/C-SEMANTICS.md, *Floating point*). -/
theorem callUB_notFlt (L : Linked) (E : EnvSpec) (log : List Event) {e fn args fty ty kids r' e' c k a stk m}
    (hp : Plug e (.op (.call fn args fty) ty kids) r' e') (ho : ¬ FltCallOut L E log a.unit m args fty kids)
    (hk : ∀ k ∈ kids, k.done.isSome) (hc : ¬ ∃ l s, CallStep L E log e c k a stk m l s) :
    Step L E log (.expr e c k a stk m) none .wrong :=
  .callUB hp ho hk hc

/-- A call to a function of the environment with a `long double`
argument, which the call could make but for it, is outside the domain. -/
theorem fltCallOut_ext_arg (L : Linked) (E : EnvSpec) (log : List Event) (u₀ : Nat) (m : Mem) (x : Ast.Expr)
    (hfx : noAbiTy L.target x.ty.ty = true) (fty : FunType)
    {kids p vs fps b blk} (hk : valsOf kids = some (.ptr p :: vs, fps)) (hnc : NoConflict fps)
    (hn : m.norm p = .blk b 0) (hb : m.blocks b = some blk) (ha : blk.alive = true) (hpass : ∀ v ∈ vs, Passable m v ∧ v ≠ .void)
    (hkd : blk.kind = .function none "f") {t knr} (hx : ExtCallOK L E m u₀ "f" fty [x.ty.ty] vs t knr)
    (hpre : (E.contract "f").pre log vs m.envView) :
    FltCallOut L E log u₀ m #[x] fty kids :=
  ⟨p, vs, fps, b, blk, hk, hnc, hn, hb, ha, hpass, .inl ⟨"f", t, knr, hkd, hx, hpre, .inl ⟨x, by simp, hfx⟩⟩⟩

/-- So is one with a `long double` result. -/
theorem fltCallOut_ext_ret (L : Linked) (E : EnvSpec) (log : List Event) (u₀ : Nat) (m : Mem) (fty : FunType)
    (hr : noAbiTy L.target fty.ret.ty = true)
    {kids p vs fps b blk} (hk : valsOf kids = some (.ptr p :: vs, fps)) (hnc : NoConflict fps)
    (hn : m.norm p = .blk b 0) (hb : m.blocks b = some blk) (ha : blk.alive = true) (hpass : ∀ v ∈ vs, Passable m v ∧ v ≠ .void)
    (hkd : blk.kind = .function none "f") {t knr} (hx : ExtCallOK L E m u₀ "f" fty [] vs t knr)
    (hpre : (E.contract "f").pre log vs m.envView) :
    FltCallOut L E log u₀ m #[] fty kids :=
  ⟨p, vs, fps, b, blk, hk, hnc, hn, hb, ha, hpass, .inl ⟨"f", t, knr, hkd, hx, hpre, .inr hr⟩⟩

/-- But not a call to the environment's function through a type no
definition of it is compatible with: `((int (*)(double))g)(1.0)` for
`int g(int)` defined by the environment is undefined (6.5.2.2p9). -/
theorem not_fltCallOut_ext_incompat (L : Linked) (E : EnvSpec) (log : List Event) (u₀ : Nat) (m : Mem)
    (args : Array Ast.Expr) (fty : FunType) {kids p vs fps b blk} (hk : valsOf kids = some (.ptr p :: vs, fps))
    (hn : m.norm p = .blk b 0) (hb : m.blocks b = some blk) (hkd : blk.kind = .function none "g")
    (hx : ∀ t knr, ¬ ExtCallOK L E m u₀ "g" fty (args.toList.map (·.ty.ty)) vs t knr) :
    ¬ FltCallOut L E log u₀ m args fty kids := by
  rintro ⟨p', vs', fps', b', blk', hk', -, hn', hb', -, -, ⟨sym', t, knr, hs, hx', hp', -⟩ | ⟨u', sym', -, -, hs, -⟩⟩
  all_goals
    rw [hk] at hk'
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hk'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk'
    rw [hn] at hn'; cases hn'
    rw [hb] at hb'; cases hb'
    rw [hkd] at hs
  all_goals cases hs
  exact hx t knr hx'

/-- Nor one whose precondition fails, which stays undefined (the
library's clause). -/
theorem not_fltCallOut_ext_pre (L : Linked) (E : EnvSpec) (log : List Event) (u₀ : Nat) (m : Mem)
    (args : Array Ast.Expr) (fty : FunType) {kids p vs fps b blk} (hk : valsOf kids = some (.ptr p :: vs, fps))
    (hn : m.norm p = .blk b 0) (hb : m.blocks b = some blk) (hkd : blk.kind = .function none "g")
    (hpre : ¬ (E.contract "g").pre log vs m.envView) :
    ¬ FltCallOut L E log u₀ m args fty kids := by
  rintro ⟨p', vs', fps', b', blk', hk', -, hn', hb', -, -, ⟨sym', t, knr, hs, hx', hp', -⟩ | ⟨u', sym', -, -, hs, -⟩⟩
  all_goals
    rw [hk] at hk'
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hk'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk'
    rw [hn] at hn'; cases hn'
    rw [hb] at hb'; cases hb'
    rw [hkd] at hs
  all_goals cases hs
  exact hpre hp'

/-- Nor any call with an argument that cannot be passed (indeterminate,
or a dangling pointer), which stays undefined. -/
theorem not_fltCallOut_indet (L : Linked) (E : EnvSpec) (log : List Event) (u₀ : Nat) (m : Mem)
    (args : Array Ast.Expr) (fty : FunType) {kids p vs fps} (hk : valsOf kids = some (.ptr p :: vs, fps))
    (hv : ∃ v ∈ vs, ¬ Passable m v) : ¬ FltCallOut L E log u₀ m args fty kids := by
  rintro ⟨p', vs', fps', -, -, hk', -, -, -, -, hpass, -⟩
  rw [hk] at hk'
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hk'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk'
  obtain ⟨v, hv, hnp⟩ := hv
  exact hnp (hpass v hv).1

/-- Nor one with the missing value of a non-`void` function that fell off
its end as an argument, whose use is undefined (6.9.1p12): `g(bad())`
for `int bad(void) {}` and `double g(int)` defined by the environment. -/
theorem not_fltCallOut_void (L : Linked) (E : EnvSpec) (log : List Event) (u₀ : Nat) (m : Mem)
    (args : Array Ast.Expr) (fty : FunType) {kids p vs fps} (hk : valsOf kids = some (.ptr p :: vs, fps))
    (hv : Val.void ∈ vs) : ¬ FltCallOut L E log u₀ m args fty kids := by
  rintro ⟨p', vs', fps', -, -, hk', -, -, -, -, hpass, -⟩
  rw [hk] at hk'
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hk'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk'
  exact (hpass _ hv).2 rfl

/-- Nor one with conflicting unsequenced operands, which stays
undefined. -/
theorem not_fltCallOut_conflict (L : Linked) (E : EnvSpec) (log : List Event) (u₀ : Nat) (m : Mem)
    (args : Array Ast.Expr) (fty : FunType) {kids p vs fps} (hk : valsOf kids = some (.ptr p :: vs, fps))
    (hc : ¬ NoConflict fps) : ¬ FltCallOut L E log u₀ m args fty kids := by
  rintro ⟨p', vs', fps', -, -, hk', hnc, -⟩
  rw [hk] at hk'
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hk'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk'
  exact hc hnc

/-- A call, with compatible types and agreeing arguments, to a
definition of the units with an old-style `float` parameter (incoming
`double`) is outside the domain. -/
theorem fltCallOut_knr (L : Linked) (E : EnvSpec) (log : List Event) (u₀ : Nat) (m : Mem) (args : Array Ast.Expr)
    (fty : FunType) {kids p vs fps b blk} (hk : valsOf kids = some (.ptr p :: vs, fps)) (hnc : NoConflict fps)
    (hn : m.norm p = .blk b 0) (hb : m.blocks b = some blk) (ha : blk.alive = true) (hpass : ∀ v ∈ vs, Passable m v ∧ v ≠ .void)
    {u sym d body} (hkd : blk.kind = .function (some u) sym)
    (hd : L.funDefIn u sym = some (d, body)) (hc : L.CompatTy u u₀ (.function d.type) (.function fty))
    (hargs : ArgsOK L.target (L.CompatTy u₀ u) (!fty.prototyped && body.knr) d.type.variadic
      (args.toList.map (·.ty.ty)) (body.params.toList.map (·.incoming.ty)) vs)
    (hpl : ∃ vs' a' m' bs, BindParams L (Act.start u d body) m body.params.toList vs' a' m' bs)
    (q : Param) (hq : q ∈ body.params.toList)
    (hf : q.var.type.ty = .float .float) (hi : q.incoming.ty = .float .double) :
    FltCallOut L E log u₀ m args fty kids :=
  ⟨p, vs, fps, b, blk, hk, hnc, hn, hb, ha, hpass, .inr ⟨u, sym, d, body, hkd, hd, hc, hargs, hpl, q, hq,
    by rw [hf]; rfl, by rw [hf, hi]; exact fun h => by cases h⟩⟩

/-- But not one through an incompatible type, which stays undefined:
`((long (*)(double))g)(1.0)` for `int g(x) float x; ...` (6.5.2.2p9). -/
theorem not_fltCallOut_knr_incompat (L : Linked) (E : EnvSpec) (log : List Event) (u₀ : Nat) (m : Mem)
    (args : Array Ast.Expr) (fty : FunType)
    {kids p vs fps b blk u sym d body} (hk : valsOf kids = some (.ptr p :: vs, fps)) (hn : m.norm p = .blk b 0)
    (hb : m.blocks b = some blk) (hkd : blk.kind = .function (some u) sym)
    (hd : L.funDefIn u sym = some (d, body)) (hc : ¬ L.CompatTy u u₀ (.function d.type) (.function fty)) :
    ¬ FltCallOut L E log u₀ m args fty kids := by
  rintro ⟨p', vs', fps', b', blk', hk', -, hn', hb', -, -, ⟨sym', -, -, hs, -⟩ | ⟨u', sym', d', body', hs, hd', hc', -⟩⟩
  all_goals
    rw [hk] at hk'
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hk'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk'
    rw [hn] at hn'; cases hn'
    rw [hb] at hb'; cases hb'
    rw [hkd] at hs
  all_goals cases hs
  rw [hd] at hd'; cases hd'
  exact hc hc'

/-- Nor one whose arguments do not agree with the parameters (6.5.2.2p6),
which also stays undefined. -/
theorem not_fltCallOut_knr_args (L : Linked) (E : EnvSpec) (log : List Event) (u₀ : Nat) (m : Mem)
    (args : Array Ast.Expr) (fty : FunType)
    {kids p vs fps b blk u sym d body} (hk : valsOf kids = some (.ptr p :: vs, fps)) (hn : m.norm p = .blk b 0)
    (hb : m.blocks b = some blk) (hkd : blk.kind = .function (some u) sym)
    (hd : L.funDefIn u sym = some (d, body))
    (hargs : ¬ ArgsOK L.target (L.CompatTy u₀ u) (!fty.prototyped && body.knr) d.type.variadic
      (args.toList.map (·.ty.ty)) (body.params.toList.map (·.incoming.ty)) vs) :
    ¬ FltCallOut L E log u₀ m args fty kids := by
  rintro ⟨p', vs', fps', b', blk', hk', -, hn', hb', -, -, ⟨sym', -, -, hs, -⟩ | ⟨u', sym', d', body', hs, hd', -, ha', -⟩⟩
  all_goals
    rw [hk] at hk'
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hk'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk'
    rw [hn] at hn'; cases hn'
    rw [hb] at hb'; cases hb'
    rw [hkd] at hs
  all_goals cases hs
  rw [hd] at hd'; cases hd'
  exact hargs ha'

/-- Nor one whose parameters cannot be placed, for any arguments (an
explicit restriction), which stays undefined. -/
theorem not_fltCallOut_knr_place (L : Linked) (E : EnvSpec) (log : List Event) (u₀ : Nat) (m : Mem)
    (args : Array Ast.Expr) (fty : FunType)
    {kids p vs fps b blk u sym d body} (hk : valsOf kids = some (.ptr p :: vs, fps)) (hn : m.norm p = .blk b 0)
    (hb : m.blocks b = some blk) (hkd : blk.kind = .function (some u) sym)
    (hd : L.funDefIn u sym = some (d, body))
    (hpl : ¬ ∃ vs' a' m' bs, BindParams L (Act.start u d body) m body.params.toList vs' a' m' bs) :
    ¬ FltCallOut L E log u₀ m args fty kids := by
  rintro ⟨p', vs', fps', b', blk', hk', -, hn', hb', -, -, ⟨sym', -, -, hs, -⟩ |
    ⟨u', sym', d', body', hs, hd', -, -, hpl', -⟩⟩
  all_goals
    rw [hk] at hk'
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hk'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk'
    rw [hn] at hn'; cases hn'
    rw [hb] at hb'; cases hb'
    rw [hkd] at hs
  all_goals cases hs
  rw [hd] at hd'; cases hd'
  exact hpl hpl'

/-- **No undefined behaviour at a call outside the domain**: an
expression whose redexes are all calls outside the domain
(`FltCallOut`), with no other undefined behaviour in it, has no step to
`.wrong`; it is stuck. -/
theorem fltCallOut_no_ub (L : Linked) (E : EnvSpec) (log : List Event) {e c k a stk m}
    (hv : ∀ v fp, e ≠ .val v fp)
    (hr : ∀ r r' e', Plug e r r' e' → ¬ RedInSlice L.target r ∧ ¬ RedUB ⟨L, a⟩ r m ∧ ¬ VolRedex L.target r)
    (hc : ∀ n ty kids r' e', Plug e (.op n ty kids) r' e' → ¬ KidsConflict kids)
    (hout : ∀ fn args fty ty kids r' e', Plug e (.op (.call fn args fty) ty kids) r' e' →
      FltCallOut L E log a.unit m args fty kids) :
    ¬ Step L E log (.expr e c k a stk m) none .wrong := by
  intro h
  generalize hs : State.expr e c k a stk m = s at h
  generalize hw : State.wrong = w at h
  cases h with
  | exprUB hp hin _ => cases hs; exact (hr _ _ _ hp).1 hin
  | exprUBSome hp hu => cases hs; exact (hr _ _ _ hp).2.1 hu
  | exprConflictUB hp hk => cases hs; exact hc _ _ _ _ _ hp hk
  | volUB hp hvr _ _ => cases hs; exact (hr _ _ _ hp).2.2 hvr
  | callUB hp ho _ _ => cases hs; exact ho (hout _ _ _ _ _ _ _ hp)
  | call _ hcs => subst hw; cases hcs
  | _ => first | (cases hs; done) | (cases hw; done) | (cases hs; exact hv _ _ rfl)

/-- **No call to the environment with a `long double` result**: if
every call at an evaluable position of `e` has such a result type, `e`
has no call step with an event. -/
theorem external_flt_no_call (L : Linked) (E : EnvSpec) (log : List Event) {e c k a stk m ev s}
    (hall : ∀ fn args fty ty kids x e', Plug e (.op (.call fn args fty) ty kids) x e' →
      noAbiTy L.target fty.ret.ty = true) :
    ¬ CallStep L E log e c k a stk m (some ev) s := by
  intro h
  cases h with
  | external hp _ _ _ _ _ _ _ hr =>
    rw [hall _ _ _ _ _ _ _ hp] at hr; cases hr

/-- **No undefined behaviour returning a `long double` to the
environment**: a passable value of that result type, returned to the
environment, has no step to `.wrong`. -/
theorem retOut_flt_no_ub (L : Linked) (E : EnvSpec) (log : List Event) {v k a m}
    (hf : noAbiTy L.target a.fn.type.ret.ty = true) (hp : Passable m v) :
    ¬ Step L E log (.ret v k a [] m) none .wrong := by
  intro h
  cases h with
  | retOutUB _ hg _ =>
    rcases hg with hg | hg
    · rw [hf] at hg; cases hg
    · exact hg hp

/-- A store of a negative NaN with a payload, loaded back: its bytes
(`Mem.encode`) decode (`Decode.flt`) to the same value. -/
theorem nan_round_trip (m : Mem) :
    Mem.encode (.flt .f64) (.f64 0xFFF8000000000001) =
        some ((bytesOfInt 8 (0xFFF8000000000001 : BitVec 64).toNat).map .int) ∧
      Mem.Decode m (.flt .f64) ((bytesOfInt 8 (0xFFF8000000000001 : BitVec 64).toNat).map .int) m
        (.f64 0xFFF8000000000001) := by
  refine ⟨rfl, ?_⟩
  have hv : fltOfBytes .f64 (bytesOfInt 8 (0xFFF8000000000001 : BitVec 64).toNat) = .f64 0xFFF8000000000001 := by
    decide
  have hx : ∀ (ns : List (BitVec 8)), Mem.ExposeFrags m (ns.map .int) m := by
    intro ns
    induction ns with
    | nil => exact .nil
    | cons n ns ih => exact .other (b := .int n) (fun _ _ h => by cases h) ih
  rw [← hv]
  exact .flt (hx _) rfl

/-- A call to a definition of the units with no old-style `float`
parameter is not outside the domain, even with a `double` argument: so
`((int (*)(double))g)(1.0)`, for `int g(int)`, which has no call step
(6.5.2.2p9), is undefined (`Step.callUB`). -/
theorem not_fltCallOut_internal (L : Linked) (E : EnvSpec) (log : List Event) (u₀ : Nat) (m : Mem)
    (args : Array Ast.Expr) (fty : FunType) (_hx : ∃ x ∈ args.toList, isFltTy x.ty.ty = true)
    {kids p vs fps b blk u sym d body} (hk : valsOf kids = some (.ptr p :: vs, fps)) (hn : m.norm p = .blk b 0)
    (hb : m.blocks b = some blk) (hkd : blk.kind = .function (some u) sym)
    (hd : L.funDefIn u sym = some (d, body))
    (hpar : ∀ q ∈ body.params.toList, isFltTy q.var.type.ty = true → q.incoming.ty = q.var.type.ty) :
    ¬ FltCallOut L E log u₀ m args fty kids := by
  rintro ⟨p', vs', fps', b', blk', hk', -, hn', hb', -, -, ⟨sym', -, -, hs, -⟩ |
    ⟨u', sym', d', body', hs, hd', -, -, -, q, hq, hf, hi⟩⟩
  all_goals
    rw [hk] at hk'
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hk'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk'
    rw [hn] at hn'; cases hn'
    rw [hb] at hb'; cases hb'
    rw [hkd] at hs
  all_goals cases hs
  rw [hd] at hd'; cases hd'
  exact hi (hpar q hq hf)

/-- The environment calling a function of the units with a `long double`
parameter is outside the domain, not its violation: arguments that can
be read but for those (`ArgsReadable`) do not make the call
`envBad` (`EnvViolation`), unless the contract or the operations are
violated. -/
theorem callIn_flt_not_bad (L : Linked) (E : EnvSpec) (log : List Event) {stk m f args ops u d body}
    (hnb : ¬ m.EnvBadOps E.imageArea ops) (hc : ContractOK E log stk (.callIn f args ops))
    (ht : CallInTarget L m f u d body)
    (huniq : ∀ u' d' body', CallInTarget L m f u' d' body' → body' = body)
    (hr : ∀ m₁, m.EnvOps E.imageArea ops m₁ → ArgsReadable L.target m₁ (body.params.toList.map (·.incoming.ty)) args) :
    ¬ EnvViolation L E log stk m (.callIn f args ops) := by
  rintro (hbad | ⟨m₁, hops, hnc | hnt | ⟨u', d', body', ht', hnr⟩⟩)
  · exact hnb hbad
  · exact hnc hc
  · exact hnt ⟨u, d, body, ht⟩
  · cases huniq u' d' body' ht'
    exact hnr (hr m₁ hops)

/-- So a `long double` argument is not read, but an `int` one is: for
parameters `(int, long double)`, the argument list `[i, x]` is readable
with `i` any 32-bit value, and the empty list is not (the number of
arguments is checked), so that call is the environment's violation. -/
theorem callIn_flt_readable (L : Linked) (hT : L.target = T) (E : EnvSpec) (log : List Event)
    {stk m f ops u d body m₁} (i : BitVec 32) (x : AbiVal) (hops : m.EnvOps E.imageArea ops m₁)
    (ht : CallInTarget L m f u d body) (hp : body.params.toList.map (·.incoming.ty) = [.int .int, .float .longDouble]) :
    ArgsReadable L.target m₁ [.int .int, .float .longDouble] [.mk 32 i, x] ∧
      EnvViolation L E log stk m (.callIn f [] ops) := by
  refine ⟨?_, .inr ⟨m₁, hops, .inr (.inr ⟨u, d, body, ht, by rw [hp]; simp [ArgsReadable]⟩)⟩⟩
  have hi : noAbiTy L.target (.int .int) = false := rfl
  have hl : noAbiTy L.target (.float .longDouble) = true := by rw [hT]; decide
  simp only [ArgsReadable, hi, hl, Bool.false_eq_true, ↓reduceIte, and_true]
  exact ⟨_, _, OfAbi.int (n := 4) (by decide) rfl (by rw [hT]; rfl)⟩

/-- A `double` argument is read, from an SSE value only: for parameters
`(int, double)`, `[i, .sse 64 x]` is readable, and `[i, .mk 64 x]`, an
INTEGER value where an SSE one is due, is the environment's violation. -/
theorem callIn_dbl_readable (L : Linked) (hT : L.target = T) (E : EnvSpec) (log : List Event)
    {stk m f ops u d body m₁} (i : BitVec 32) (x : BitVec 64) (hops : m.EnvOps E.imageArea ops m₁)
    (ht : CallInTarget L m f u d body) (hp : body.params.toList.map (·.incoming.ty) = [.int .int, .float .double]) :
    OfAbiList L.target m₁ [.int .int, .float .double] [.mk 32 i, .sse 64 x] m₁ [.int i.toInt, .f64 x] ∧
      ArgsReadable L.target m₁ [.int .int, .float .double] [.mk 32 i, .sse 64 x] ∧
      EnvViolation L E log stk m (.callIn f [.mk 32 i, .mk 64 x] ops) := by
  have hi : noAbiTy L.target (.int .int) = false := rfl
  have hd : noAbiTy L.target (.float .double) = false := by rw [hT]; decide
  refine ⟨.cons (OfAbi.int (n := 4) (by decide) rfl (by rw [hT]; rfl)) (.cons (.f64 (by rw [hT]; rfl)) .nil),
    ?_, .inr ⟨m₁, hops, .inr (.inr ⟨u, d, body, ht, ?_⟩)⟩⟩
  · simp only [ArgsReadable, hi, hd, Bool.false_eq_true, ↓reduceIte]
    exact ⟨m₁, _, OfAbi.int (n := 4) (by decide) rfl (by rw [hT]; rfl), m₁, _, .f64 (by rw [hT]; rfl), trivial⟩
  rw [hp]
  simp only [ArgsReadable, hi, hd, Bool.false_eq_true, ↓reduceIte, and_true, not_exists, not_and]
  intro m₂ v _ m₃ v' h
  cases h

/-- **A callback whose arguments cannot be read has no step to undefined
behaviour**: `Step.callInUB` needs them read (a callback into a function
with a `long double` parameter is outside the domain; one whose other
arguments are not readable is the environment's violation,
`EnvViolation.callIn`). -/
theorem callIn_flt_no_ub (L : Linked) (E : EnvSpec) (log : List Event) {stk m f args ops}
    (hno : ∀ u d body m₁, CallInTarget L m f u d body → m.EnvOps E.imageArea ops m₁ →
      ¬ ∃ m₂ vs, OfAbiList L.target m₁ (body.params.toList.map (·.incoming.ty)) args m₂ vs) :
    ¬ Step L E log (.wait stk m) (some (.callIn f args ops)) .wrong := by
  intro h
  cases h with
  | callInUB _ ht hops hv _ _ => exact hno _ _ _ _ ht hops ⟨_, _, hv⟩

/-- **A callback into a definition with an old-style `float` parameter
has no step to undefined behaviour** when some values can be placed in
its parameters (`int g(x) float x; ...`, called by the environment with
a `double`): its promoted argument does not convert yet (`entryVal`), so
the callback is outside the domain, as such a call from the units is
(`FltCallOut`). -/
theorem callIn_knr_float_no_ub (L : Linked) (E : EnvSpec) (log : List Event) {stk m f args ops}
    (hknr : ∀ u d body, CallInTarget L m f u d body →
      ∃ q ∈ body.params.toList, q.var.type.ty = .float .float ∧ q.incoming.ty = .float .double)
    (hplace : ∀ u d body m₁ m₂ vs, CallInTarget L m f u d body → m.EnvOps E.imageArea ops m₁ →
      OfAbiList L.target m₁ (body.params.toList.map (·.incoming.ty)) args m₂ vs →
      ∃ vs' a' m₃ bs, BindParams L (Act.start u d body) m₂ body.params.toList vs' a' m₃ bs) :
    ¬ Step L E log (.wait stk m) (some (.callIn f args ops)) .wrong := by
  intro h
  cases h with
  | callInUB _ ht hops hab hk _ =>
    obtain ⟨q, hq, hv, hi⟩ := hknr _ _ _ ht
    have := hk (hplace _ _ _ _ _ _ ht hops hab) q hq (by rw [hv]; rfl)
    rw [hv, hi] at this; cases this

/-- **A callback into a definition with an old-style `float` parameter
does not enter its body**: the promoted `double` argument, unconverted
(`entryVal`), cannot be stored in the `float` parameter, so `BindParams`
(and with it `Step.callIn`) has no instance for it. With
`callIn_knr_float_no_ub` and the argument readable (`callIn_dbl_readable`'s
`ArgsReadable`), the callback has no transition: it is outside the
domain until the entry conversion is relational. -/
theorem bindParams_knr_float (L : Linked) (hT : L.target = T) {a m q a' m' bs} (x : BitVec 64)
    (hv : q.var.type.ty = .float .float) (hi : q.incoming.ty = .float .double) :
    ¬ BindParams L a m [q] [.f64 x] a' m' bs := by
  intro h
  cases h with
  | cons _ hacc _ hin _ =>
    simp only [hv, hi, entryVal] at hin
    simp only [accessOf, hv, hT] at hacc
    obtain ⟨_, _, _, _⟩ := hacc
    cases hin with
    | mk _ _ he => cases he

/-- **A callback into a definition with an old-style `float` parameter
whose parameters no values can be placed in is undefined**, as for any
other definition: the missing conversion is not what fails. -/
theorem callIn_knr_float_unplaceable_ub (L : Linked) (E : EnvSpec) (log : List Event)
    {stk m f args ops u d body m₁ m₂ vs} (hc : ContractOK E log stk (.callIn f args ops))
    (ht : CallInTarget L m f u d body) (hops : m.EnvOps E.imageArea ops m₁)
    (hv : OfAbiList L.target m₁ (body.params.toList.map (·.incoming.ty)) args m₂ vs)
    (hno : ∀ vs', ¬ ∃ a' m₃ bs, BindParams L (Act.start u d body) m₂ body.params.toList vs' a' m₃ bs) :
    Step L E log (.wait stk m) (some (.callIn f args ops)) .wrong := by
  have hk : (∃ vs' a' m₃ bs, BindParams L (Act.start u d body) m₂ body.params.toList vs' a' m₃ bs) →
      ∀ q ∈ body.params.toList, isFltTy q.var.type.ty = true → q.incoming.ty = q.var.type.ty :=
    fun ⟨vs', h⟩ => absurd h (hno vs')
  exact .callInUB hc ht hops hv hk (hno vs)

def ldQT : QualType := .mk (.float .longDouble) {} none

/-- **A callback into `int f(long double x)` has no step to undefined
behaviour**: no `long double` argument can be read (`OfAbi`), so
`Step.callInUB` does not apply. The callback is outside the domain. -/
theorem callIn_ldouble_no_ub (L : Linked) (hT : L.target = T) (E : EnvSpec) (log : List Event) {stk m f args ops}
    (hld : ∀ u d body, CallInTarget L m f u d body →
      ∃ q, body.params.toList = [q] ∧ q.incoming.ty = .float .longDouble ∧ q.var.type = ldQT) :
    ¬ Step L E log (.wait stk m) (some (.callIn f args ops)) .wrong := by
  intro h
  cases h with
  | callInUB _ ht _ hv _ _ =>
    obtain ⟨q, hq, hi, -⟩ := hld _ _ _ ht
    rw [hq] at hv
    simp only [List.map_cons, List.map_nil, hi] at hv
    cases hv with
    | cons ha _ =>
      cases ha with
      | f32 h => rw [hT] at h; cases h
      | f64 h => rw [hT] at h; cases h

/-- A prototyped `float` parameter is bound as any scalar is
(`BindParams`): it has a size and an access (a binary32 chunk of 4 bytes,
aligned to 4), its argument is assigned unchanged (`entryVal`), and the
value stored is its bit pattern, a negative zero's sign included. -/
theorem bind_float_param (x : BitVec 32) :
    sizeOf T (.float .float) = some 4 ∧ accessOf T fltQT = some (.flt .f32, 4) ∧
      entryVal T (.float .float) (.float .float) (.f32 x) = .f32 x ∧
      Mem.encode (.flt .f32) (.f32 0x80000000) = some ([0, 0, 0, 0x80].map .int) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- `static float x = -0.0f;` (the frontend's item, as
`SemTestsFloatFrontend.frontend_static_negzero` checks) starts as the four
bytes of `-0.0f`, the sign bit set (6.7.9p10). -/
theorem init_float_negzero (L : Linked) (u : Nat) :
    initItemBytes L u (.float32 0x80000000) = some ([0, 0, 0, 0x80].map .int) := by
  simp only [initItemBytes]; decide

/-- `CallStep.external`'s result premise excludes only a `long double`
result (`noAbiTy`, a floating-only exclusion: it says nothing of other
types, whose ABI values `ToAbi` and the target's slots decide). -/
theorem external_notFlt (L : Linked) (E : EnvSpec) (log : List Event)
    {e c k a stk m fn args fty ty kids e' p vs fps b blk sym t knr m₁ abis m₂}
    (hp : Plug e (.op (.call fn args fty) ty kids) (.hole fps.flatten) e')
    (hv : valsOf kids = some (.ptr p :: vs, fps)) (hnc : NoConflict fps) (hn : m.norm p = .blk b 0)
    (hb : m.blocks b = some blk) (ha : blk.alive) (hkd : blk.kind = .function none sym)
    (hx : ExtCallOK L E m a.unit sym fty (args.toList.map (·.ty.ty)) vs t knr) (hr : noAbiTy L.target fty.ret.ty = false)
    (hpre : (E.contract sym).pre log vs m.envView)
    (hta : ToAbiList L.target m ((args.toList.map (·.ty.ty)).zip vs) m₁ abis) (hl : abis.length = vs.length)
    (hcl : m₁.ExposeClosure vs m₂) :
    CallStep L E log e c k a stk m (some (.extCall sym abis))
      (.wait (.pending sym abis [] fty.ret e' c k a :: stk) (m₂.bindExt sym t knr)) :=
  .external hp hv hnc hn hb ha hkd hx hr hpre hta hl hcl

/-- `Step.retOutUB` makes a return to the environment undefined when the
function's result is not a `long double` (`noAbiTy`, a floating-only
exclusion) and the value cannot be passed ... -/
theorem retOutUB_notFlt (L : Linked) (E : EnvSpec) (log : List Event) {v k a stk m}
    (hn : ∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk') (ht : noAbiTy L.target a.fn.type.ret.ty = false)
    (hr : ¬ ∃ m₁ r, ToAbiRet L m a.fn.type.ret.ty v m₁ r) : Step L E log (.ret v k a stk m) none .wrong :=
  .retOutUB hn (.inl ht) hr

/-- ... and, whatever the result type, when the value cannot be passed:
returning an indeterminate `long double` to the environment is
undefined. -/
theorem retOutUB_indet (L : Linked) (E : EnvSpec) (log : List Event) {v k a stk m}
    (hn : ∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk') (hi : ¬ Passable m v)
    (hr : ¬ ∃ m₁ r, ToAbiRet L m a.fn.type.ret.ty v m₁ r) : Step L E log (.ret v k a stk m) none .wrong :=
  .retOutUB hn (.inr hi) hr

/-! ### Floating values at the boundary (the C side of the ABI) -/

/-- A `float` or `double` becomes an SSE value of its bit pattern,
unchanged: a negative NaN with a payload keeps both (`ToAbi`). -/
theorem toAbi_flt (m : Mem) :
    ToAbi T m (.float .double) (.f64 0xFFF8000000000001) m (.sse 64 0xFFF8000000000001) ∧
      ToAbi T m (.float .float) (.f32 0x80000000) m (.sse 32 0x80000000) :=
  ⟨.f64 rfl, .f32 rfl⟩

/-- The SSE value of a `double` is its bit pattern only: not an INTEGER
value of the same bits, not another pattern, and a `float` value is not
a `double` one. -/
theorem toAbi_flt_only (m m' : Mem) (a : AbiVal) (h : ToAbi T m (.float .double) (.f64 one64) m' a) :
    a = .sse 64 one64 ∧ m' = m := by
  cases h with
  | f64 => exact ⟨rfl, rfl⟩

/-- A `float` value is not passed as a `double`, nor a `double` value as
a `float`: the value's format must be its type's. -/
theorem toAbi_flt_width (m m' : Mem) (a : AbiVal) (b32 : BitVec 32) (b64 : BitVec 64) :
    ¬ ToAbi T m (.float .double) (.f32 b32) m' a ∧ ¬ ToAbi T m (.float .float) (.f64 b64) m' a := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases h with
    | f32 h => cases h
  · cases h with
    | f64 h => cases h

/-- A `long double` has no ABI value (`noAbiTy`). -/
theorem toAbi_ldouble (m m' : Mem) (v : Val) (a : AbiVal) : ¬ ToAbi T m (.float .longDouble) v m' a := by
  intro h
  cases h with
  | f32 h => cases h
  | f64 h => cases h

/-- On a target whose `long double` has the format of a `double`
(`x86_64_linux_ldbl64`), a `long double` still has no ABI value: it is a
distinct type of class X87 (`abiFmt`), as the target's slots have it
(`Target.Open.abiSlot`). -/
theorem toAbi_ldouble_ldbl64 (m m' : Mem) (v : Val) (a : AbiVal) (b : BitVec 64) :
    fltFmt CFrontend.Target.x86_64_linux_ldbl64 .longDouble = some .f64 ∧
      ¬ ToAbi CFrontend.Target.x86_64_linux_ldbl64 m (.float .longDouble) v m' a ∧
      (∀ v', ¬ OfAbi CFrontend.Target.x86_64_linux_ldbl64 m (.float .longDouble) (.sse 64 b) m' v') ∧
      noAbiTy CFrontend.Target.x86_64_linux_ldbl64 (.float .longDouble) = true := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · intro h; cases h with
    | f32 h => cases h
    | f64 h => cases h
  · intro v' h; cases h with
    | f64 h => cases h

/-- An SSE value of a `double`'s width is a `double` of that bit pattern,
any pattern (a signalling NaN included, unchanged: the dialect's
choice, docs/PROFILE.md, *NaN results*, not F.2's); a `float`
reads 32 bits. -/
theorem ofAbi_flt (m : Mem) :
    OfAbi T m (.float .double) (.sse 64 snan64) m (.f64 snan64) ∧
      OfAbi T m (.float .float) (.sse 32 negQnan32) m (.f32 negQnan32) :=
  ⟨.f64 rfl, .f32 rfl⟩

/-- An INTEGER value is no `double`, an SSE value no `int` or pointer,
and an SSE value of the other width no `float`. -/
theorem ofAbi_class_mismatch (m m' : Mem) (v : Val) (x : BitVec 64) (y : BitVec 32) :
    ¬ OfAbi T m (.float .double) (.mk 64 x) m' v ∧ ¬ OfAbi T m (.int .long) (.sse 64 x) m' v ∧
      ¬ OfAbi T m (.pointer ⟨.void, {}, none⟩) (.sse 64 x) m' v ∧ ¬ OfAbi T m (.float .float) (.sse 64 x) m' v ∧
      ¬ OfAbi T m (.float .double) (.sse 32 y) m' v := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> cases h <;>
    first | (rename_i h; cases h) | skip

/-- A `double` or `float` function that reached its closing `}`
returns any SSE bits of its width to the environment
(`ToAbiRet.missingFlt`, C17 6.9.1p12: only a use of the value is
undefined). -/
theorem toAbiRet_missing_dbl (L : Linked) (hT : L.target = T) (m : Mem) (x : BitVec 64) (y : BitVec 32) :
    ToAbiRet L m (.float .double) .void m (some (.sse 64 x)) ∧
      ToAbiRet L m (.float .float) .void m (some (.sse 32 y)) :=
  ⟨.missingFlt (f := .f64) (by rw [hT]; rfl), .missingFlt (f := .f32) (by rw [hT]; rfl)⟩

/-- **A call to the environment with a `double` argument and result is
made** (`CallStep.external`): its event carries the argument's SSE
value. -/
theorem external_dbl (L : Linked) (hT : L.target = T) (E : EnvSpec) (log : List Event)
    {e c k a stk m fn args fty ty kids e' p fps b blk sym t knr m₂} (x : BitVec 64)
    (hp : Plug e (.op (.call fn args fty) ty kids) (.hole fps.flatten) e')
    (hv : valsOf kids = some (.ptr p :: [.f64 x], fps)) (hnc : NoConflict fps) (hn : m.norm p = .blk b 0)
    (hb : m.blocks b = some blk) (ha : blk.alive) (hkd : blk.kind = .function none sym)
    (hargs : args.toList.map (·.ty.ty) = [.float .double]) (hr : fty.ret.ty = .float .double)
    (hx : ExtCallOK L E m a.unit sym fty (args.toList.map (·.ty.ty)) [.f64 x] t knr)
    (hpre : (E.contract sym).pre log [.f64 x] m.envView) (hcl : m.ExposeClosure [.f64 x] m₂) :
    CallStep L E log e c k a stk m (some (.extCall sym [.sse 64 x]))
      (.wait (.pending sym [.sse 64 x] [] fty.ret e' c k a :: stk) (m₂.bindExt sym t knr)) := by
  refine .external hp hv hnc hn hb ha hkd hx (by rw [hr, hT]; decide) hpre ?_ rfl hcl
  rw [hargs]
  exact .cons (.f64 (by rw [hT]; rfl)) .nil

/-- **A `double` function returns to the environment** with its result's
SSE value, its bits unchanged (`Step.retOut`). -/
theorem retOut_dbl (L : Linked) (hT : L.target = T) (E : EnvSpec) (log : List Event)
    {k a stk m m₃} (x : BitVec 64) (hs : ∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk')
    (hr : a.fn.type.ret.ty = .float .double) (hcl : (m.freeAll k.scopes).ExposeClosure [.f64 x] m₃) :
    Step L E log (.ret (.f64 x) k a stk m) (some (.retOut (some (.sse 64 x))))
      (.wait (recordEv stk (.retOut (some (.sse 64 x)))) m₃) := by
  refine .retOut hs ?_ hcl
  rw [hr]
  exact .val (.f64 (by rw [hT]; rfl))

/-- **The environment's `double` result resumes the pending call** with
exactly the returned bits (`Step.extRet`). -/
theorem extRet_dbl (L : Linked) (hT : L.target = T) (E : EnvSpec) (log : List Event)
    {f args hist rt e c k a stk m ops m₁ fp e'} (x : BitVec 64)
    (hal : (E.contract f).allowed log args hist (.extRet (some (.sse 64 x)) ops))
    (hops : m.EnvOps E.imageArea ops m₁) (hr : rt.ty = .float .double)
    (hp : Plug e (.hole fp) (.val (.f64 x) fp.settleCall) e') :
    Step L E log (.wait (.pending f args hist rt e c k a :: stk) m) (some (.extRet (some (.sse 64 x)) ops))
      (.expr e' c k a stk m₁) := by
  refine .extRet hal hops ?_ hp
  rw [hr]
  exact .val (.f64 (by rw [hT]; rfl))

/-- **A callback into `int g(double)` with an SSE argument is made**
(`Step.callIn`): the parameter is bound to the argument's bits. -/
theorem callIn_dbl (L : Linked) (hT : L.target = T) (E : EnvSpec) (log : List Event)
    {stk m f ops u d body m₁ a' m₃ bs} (x : BitVec 64) (hc : ContractOK E log stk (.callIn f [.sse 64 x] ops))
    (ht : CallInTarget L m f u d body) (hops : m.EnvOps E.imageArea ops m₁)
    (hp : body.params.toList.map (·.incoming.ty) = [.float .double]) (hvol : hasVolParam body = false)
    (hb : BindParams L (Act.start u d body) m₁ body.params.toList [.f64 x] a' m₃ bs) :
    Step L E log (.wait stk m) (some (.callIn f [.sse 64 x] ops))
      (.stmt body.body (.endBlock bs .stop) a' (recordEv stk (.callIn f [.sse 64 x] ops)) m₃) := by
  refine .callIn hc ht hops ?_ hvol hb
  rw [hp]
  exact .cons (.f64 (by rw [hT]; rfl)) .nil

/-- A `double` initialiser's bytes are its bit pattern, little-endian
(6.7.9p10, 6.2.6.1). -/
theorem init_double_bytes (L : Linked) (u : Nat) :
    initItemBytes L u (.float64 0x3FF0000000000001) =
      some ([0x01, 0, 0, 0, 0, 0, 0xF0, 0x3F].map .int) := by
  simp only [initItemBytes]; decide

end VerifiedCC.C.SemTestsFloat
