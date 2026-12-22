/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsFloat
import VerifiedCC.C.SemTestsFloatFrontend
import VerifiedCC.C.SemTestsSmallGapsFrontend

/-!
# Conversions between enumerated types and the floating types

`Red.convEnumFlt` and `RedUB.enumFlt` (docs/C-SEMANTICS.md, *Enumerated
types and the floating types*): a conversion between an enumerated type
and a floating type is the one between the enumerated type's compatible
integer type (C17 6.7.2.2p4, `enumCompat`) and the floating type
(6.3.1.4). Definitions-only, on concrete bit patterns, like
`SemTestsFloat`, with a unit whose enum table has an `enum U`
compatible with `unsigned int`, an `enum S` with `int`, a packed `enum P`
with `unsigned char`, an incomplete `enum F`, C23 `enum B : bool` and
`enum W : __int128`.

* to the floating type: `enum_to_double`, `enum_to_float_rounds`,
  `enum_uintmax_to_double`, `senum_to_double`, `wenum_to_double`,
  `benum_to_double`;
* from it: `double_to_enum`, `negPoint9_to_enum`, `double_to_senum`,
  `double_to_penum`, `double_to_wenum`;
* undefined (6.3.1.4p1: out of the compatible type's range, or a NaN;
  an indeterminate value): `negOne_to_enum_ub`, `two32_to_enum_ub`,
  `nan_to_enum_ub`, `undef_to_enum_ub`, `two56_to_penum_ub`;
* defined, so not undefined: `enum_to_double_not_ub`;
* the activation's unit's table: `unit1_to_enum`, `unit1_to_enum_ub`;
* outside the slice (stuck, not undefined): the incomplete `enum F`
  (`incomplete_enum_no_step`, `incomplete_enum_stuck`), `enum B : bool`
  from a floating type (`benum_no_step`, `benum_from_double_stuck`), the conversion kinds `Conv` has no
  floating rule for (`convEnumFlt_kinds`, `enumFlt_ub_kinds`,
  `promotion_not_enumFlt`);
* explicit casts (`fromCast`): `explicit_casts`;
* the frontend: `frontend_enum_float_conv`, `frontend_enum_cast_flag`,
  `frontend_enum_compat`.
-/

namespace VerifiedCC.C.SemTestsEnumFloat

variable {P : LeanCFrontend.Ast.Program}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

abbrev T : Target := Target.x86_64_linux

/-! ### The unit -/

def eU : EnumInfo :=
  { tag := some "U", compatible := .uint, fixedUnderlying := false, enumerators := #[("A", 0), ("B", 1)], complete := true }
def eS : EnumInfo :=
  { tag := some "S", compatible := .int, fixedUnderlying := false, enumerators := #[("M", -1), ("N", 0)], complete := true }
def eP : EnumInfo :=
  { tag := some "P", compatible := .uchar, fixedUnderlying := false, enumerators := #[("PA", 0)], complete := true }
def eF : EnumInfo :=
  { tag := some "F", compatible := .uint, fixedUnderlying := false, enumerators := #[], complete := false }
def eB : EnumInfo :=
  { tag := some "B", compatible := .bool, fixedUnderlying := true, enumerators := #[("BF", 0), ("BT", 1)], complete := true }
def eW : EnumInfo :=
  { tag := some "W", compatible := .int128, fixedUnderlying := true, enumerators := #[("X", 0)], complete := true }

/-- `enum U` is entry 0, `S` 1, `P` 2, `F` 3, `B` 4, `W` 5. -/
def unitE : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[eU, eS, eP, eF, eB, eW]
  strings := #[]
  globals := #[]
  functions := #[]

def LE : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitE] }

def ctxE : Ctx := ⟨LE, Act.start 0 default default⟩

def qt (t : CType) : QualType := .mk t {} none

/-- The operand, of type `t` (only its type matters: it is evaluated). -/
def rv (t : CType) : Ast.Expr := .mk (.var (.local "x")) (qt t) .rvalue default

/-- The conversion node `(dst)x` by kind `k`, with `x` of type `src`
evaluated to `v`. -/
def cv (k : ConvKind) (src dst : CType) (v : Val) : RExpr :=
  .op (.conv k (rv src) false false []) (qt dst) [.val v []]

/-! ### Bit patterns -/

def two64 : BitVec 64 := 0x4000000000000000        -- 2.0
def twoPt9 : BitVec 64 := 0x4007333333333333       -- 2.9
def negTwoPt5 : BitVec 64 := 0xC004000000000000    -- -2.5
def uintMaxD : BitVec 64 := 0x41EFFFFFFFE00000     -- 4294967295.0
def two32D : BitVec 64 := 0x41F0000000000000       -- 2^32
def p255 : BitVec 64 := 0x406FF00000000000         -- 255.5
def two56D : BitVec 64 := 0x4070000000000000       -- 256.0
def e30 : BitVec 64 := 0x46293E5939A08CEA          -- 1e30
def two24f : BitVec 32 := 0x4B800000               -- 2^24
def one64 : BitVec 64 := SemTestsFloat.one64

/-! ### To the floating type (C17 6.3.1.4p2) -/

/-- `(double)e` for an `enum U` `e` holding `2`: `2.0`, by its
compatible type `unsigned int` (`Conv.intToFlt`). -/
theorem enum_to_double (m : Mem) :
    Red ctxE (cv .cast (.enum 0) (.float .double) (.int 2)) m (.val (.f64 two64) []) m :=
  .convEnumFlt (by decide) rfl (.intToFlt (.inr (.inr rfl)) rfl (by decide) rfl rfl (by decide +kernel))

/-- `float f = e;` for an `enum U` `e` holding `16777217`: rounded to
nearest, ties to even, `16777216.0f` (`0x1p+24`, as GCC gives). -/
theorem enum_to_float_rounds (m : Mem) :
    Red ctxE (cv .assign (.enum 0) (.float .float) (.int 16777217)) m (.val (.f32 two24f) []) m :=
  .convEnumFlt (by decide) rfl (.intToFlt (.inr (.inl rfl)) rfl (by decide) rfl rfl (by decide +kernel))

/-- `(double)e` for an `enum U` `e` holding `4294967295`: the value is `unsigned int`'s, so
`4294967295.0` (`0x1.fffffffep+31`, as GCC), not `-1.0`. -/
theorem enum_uintmax_to_double (m : Mem) :
    Red ctxE (cv .cast (.enum 0) (.float .double) (.int 4294967295)) m (.val (.f64 uintMaxD) []) m :=
  .convEnumFlt (by decide) rfl (.intToFlt (.inr (.inr rfl)) rfl (by decide) rfl rfl (by decide +kernel))

/-- `(double)e` for an `enum S { M = -1, N }` `e` holding `-1` (`enum S` is
compatible with `int`): `-1.0`. (The constant `M` itself has type `int`,
C17 6.7.2.2p3.) -/
theorem senum_to_double (m : Mem) :
    Red ctxE (cv .cast (.enum 1) (.float .double) (.int (-1))) m (.val (.f64 SemTestsFloat.negOne64) []) m :=
  .convEnumFlt (by decide) rfl (.intToFlt (.inr (.inr rfl)) rfl (by decide) rfl rfl (by decide +kernel))

/-- C23 `enum W : __int128`: `2^64` converts to `2^64` by the 128-bit
conversion (`Conv.wideToFlt`). -/
theorem wenum_to_double (m : Mem) :
    Red ctxE (cv .assign (.enum 5) (.float .double) (.int (2 ^ 64))) m
      (.val (.f64 SemTestsFloat.two64) []) m :=
  .convEnumFlt (by decide) rfl (.wideToFlt (.inr (.inl rfl)) rfl (by decide) rfl rfl (by decide +kernel))

/-- C23 `enum B : bool`: `BT` converts to `1.0`. -/
theorem benum_to_double (m : Mem) :
    Red ctxE (cv .cast (.enum 4) (.float .double) (.int 1)) m (.val (.f64 one64) []) m :=
  .convEnumFlt (by decide) rfl (.intToFlt (.inr (.inr rfl)) rfl (by decide) rfl rfl (by decide +kernel))

/-! ### From the floating type (C17 6.3.1.4p1) -/

/-- `enum U e = 2.9;`: truncated toward zero, `2` (as GCC). -/
theorem double_to_enum (m : Mem) :
    Red ctxE (cv .assign (.float .double) (.enum 0) (.f64 twoPt9)) m (.val (.int 2) []) m :=
  .convEnumFlt (by decide) rfl (.fltToInt (.inl rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel))

/-- `(enum U)-0.9`: `0`, defined: the range of `unsigned int` is the
footnote's `(-1, UINT_MAX + 1)` (as GCC gives `0`). -/
theorem negPoint9_to_enum (m : Mem) :
    Red ctxE (cv .cast (.float .double) (.enum 0) (.f64 SemTestsFloat.negPoint9)) m (.val (.int 0) []) m :=
  .convEnumFlt (by decide) rfl (.fltToInt (.inr rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel))

/-- `(enum S)-2.5`: `-2`, in `int`'s range. -/
theorem double_to_senum (m : Mem) :
    Red ctxE (cv .cast (.float .double) (.enum 1) (.f64 negTwoPt5)) m (.val (.int (-2)) []) m :=
  .convEnumFlt (by decide) rfl (.fltToInt (.inr rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel))

/-- A packed `enum P`, compatible with `unsigned char`: `255.5` gives
`255` (as GCC). -/
theorem double_to_penum (m : Mem) :
    Red ctxE (cv .assign (.float .double) (.enum 2) (.f64 p255)) m (.val (.int 255) []) m :=
  .convEnumFlt (by decide) rfl (.fltToInt (.inl rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel))

/-- `enum W : __int128`: `1.0` gives `1` (`Conv.fltToWide`). -/
theorem double_to_wenum (m : Mem) :
    Red ctxE (cv .assign (.float .double) (.enum 5) (.f64 one64)) m (.val (.int 1) []) m :=
  .convEnumFlt (by decide) rfl (.fltToWide (.inl rfl) rfl rfl rfl (by decide) (by decide +kernel))

def twoPt9f : BitVec 32 := 0x4039999A             -- 2.9f

/-- The frontend's explicit casts carry `fromCast := true`
(`frontend_enum_cast_flag`): `(enum U)2.9f` with that flag is `2`, from
`float`, and `(float)e` of it is `2.0f`, as in `(float)(enum U)2.9f`. -/
theorem explicit_casts (m : Mem) :
    Red ctxE (.op (.conv .cast (rv (.float .float)) true false []) (qt (.enum 0)) [.val (.f32 twoPt9f) []]) m
      (.val (.int 2) []) m ∧
    Red ctxE (.op (.conv .cast (rv (.enum 0)) true false []) (qt (.float .float)) [.val (.int 2) []]) m
      (.val (.f32 0x40000000) []) m :=
  ⟨.convEnumFlt (by decide) rfl (.fltToInt (.inr rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel)),
    .convEnumFlt (by decide) rfl (.intToFlt (.inr (.inr rfl)) rfl (by decide) rfl rfl (by decide +kernel))⟩

/-! ### Undefined (C17 6.3.1.4p1) -/

theorem flt_dbl : IsFlt T (.float .double) := by unfold IsFlt; decide

/-- `Conv` has no rule from a floating type to an enumerated type by
`assign` or `cast`: its floating rules are to the integer types. -/
theorem no_conv_to_enum {k : ConvKind} {fk : FloatKind} {i : Nat} {m m' : Mem} {v v' : Val}
    (hk : k = .assign ∨ k = .cast) : ¬ Conv T P m k (.float fk) (.enum i) v m' v' := by
  intro h
  rcases hk with rfl | rfl <;> cases h <;> simp_all

/-- A `double`-to-enumerated conversion by `assign` or `cast` of `x`, in
a context `X` on the target `T`, for an enumerated type `i` whose
compatible type in the activation's unit is `ek` (at most 64 bits), has
no step if `fltToInt` gives none: the only rule is `convEnumFlt`,
through `Conv.fltToInt` at `ek`. -/
theorem flt_to_enum_no_step_in {X : Ctx} (hX : X.L.target = T) {k : ConvKind} {i : Nat} {ek : IntKind}
    {x : Val} {m : Mem} (hk : k = .assign ∨ k = .cast) (hi : enumCompat (X.L.enums X.act.unit) i = some ek)
    (hw : T.intWidth ek ≤ 64) (hn : fltToInt T ek .f64 x = none) :
    ¬ ∃ r' m', Red X (cv k (.float .double) (.enum i) x) m r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc => rw [hX] at hc; exact no_conv_to_enum hk hc
  | convQualImplicit => rcases hk with h | h <;> cases h
  | convEnumFlt _ hs hc =>
    have e : enumFltConvTys (X.L.enums X.act.unit) (rv (.float .double)).ty.ty (qt (.enum i)).ty =
        some (.float .double, .int ek) := by
      show (enumCompat (X.L.enums X.act.unit) i).map _ = _
      rw [hi]; rfl
    rw [e] at hs; cases hs
    rw [hX] at hc
    cases hc with
    | fltToInt _ hs hf hd _ _ hr =>
      cases hs; cases hd
      rw [show fltFmt T .double = some .f64 from rfl] at hf; cases hf
      rw [hn] at hr; cases hr
    | fltToWide _ hs _ hd hw' => cases hd; exact absurd hw (Nat.not_le.2 hw')
    | _ => simp_all
  | castAgg hty => cases hty

theorem flt_to_enum_no_step {k : ConvKind} {i : Nat} {ek : IntKind} {x : Val} {m : Mem}
    (hk : k = .assign ∨ k = .cast) (hi : enumCompat unitE.enums i = some ek) (hw : T.intWidth ek ≤ 64)
    (hn : fltToInt T ek .f64 x = none) :
    ¬ ∃ r' m', Red ctxE (cv k (.float .double) (.enum i) x) m r' m' :=
  flt_to_enum_no_step_in rfl hk hi hw hn

/-- The `double`-to-`unsigned int` conversion, of the slice by kind
`assign` or `cast`. -/
theorem uint_inSlice (k : ConvKind) (hk : k = .assign ∨ k = .cast) :
    ConvInSlice T #[] k (.float .double) (.int .uint) := by
  have h64 : IsInt64 T (.int .uint) := by unfold IsInt64; decide
  rcases hk with rfl | rfl
  · exact .inr (.inr (.inl ⟨.inl rfl, flt_dbl, h64, fun h => by cases h⟩))
  · exact .inr (.inr (.inl ⟨.inr rfl, flt_dbl, h64, fun h => by cases h⟩))

/-- `(enum U)-1.0`: `-1` is not in `unsigned int`'s range, undefined
(as for `(unsigned)-1.0`). -/
theorem negOne_to_enum_ub (m : Mem) :
    RedUB ctxE (cv .cast (.float .double) (.enum 0) (.f64 SemTestsFloat.negOne64)) m :=
  .enumFlt (by decide) rfl (uint_inSlice _ (.inr rfl)) (flt_to_enum_no_step (.inr rfl) rfl (by decide) (by decide +kernel))

/-- `enum U e = 0x1p32;`: `2^32` is out of `unsigned int`'s range. -/
theorem two32_to_enum_ub (m : Mem) :
    RedUB ctxE (cv .assign (.float .double) (.enum 0) (.f64 two32D)) m :=
  .enumFlt (by decide) rfl (uint_inSlice _ (.inl rfl)) (flt_to_enum_no_step (.inl rfl) rfl (by decide) (by decide +kernel))

/-- `(enum U)NAN`: a NaN converts to no integer (C17 6.3.1.4p1). -/
theorem nan_to_enum_ub (m : Mem) :
    RedUB ctxE (cv .cast (.float .double) (.enum 0) (.f64 SemTestsFloat.qnan64)) m :=
  .enumFlt (by decide) rfl (uint_inSlice _ (.inr rfl)) (flt_to_enum_no_step (.inr rfl) rfl (by decide) (by decide +kernel))

/-- An indeterminate `double` converted to `enum U`: undefined, as to
`unsigned int`. -/
theorem undef_to_enum_ub (m : Mem) :
    RedUB ctxE (cv .cast (.float .double) (.enum 0) .undef) m :=
  .enumFlt (by decide) rfl (uint_inSlice _ (.inr rfl)) (flt_to_enum_no_step (.inr rfl) rfl (by decide) rfl)

/-- The packed `enum P`: `256.0` is out of `unsigned char`'s range,
although `int`'s would hold it. -/
theorem two56_to_penum_ub (m : Mem) :
    RedUB ctxE (cv .assign (.float .double) (.enum 2) (.f64 two56D)) m := by
  have h64 : IsInt64 T (.int .uchar) := by unfold IsInt64; decide
  exact .enumFlt (by decide) rfl (.inr (.inr (.inl ⟨.inl rfl, flt_dbl, h64, fun h => by cases h⟩)))
    (flt_to_enum_no_step (.inl rfl) rfl (by decide) (by decide +kernel))

/-! ### Outside the slice -/

/-- No step from `double` to the incomplete `enum F` by `assign` or
`cast`. -/
theorem incomplete_enum_no_step {k : ConvKind} (hk : k = .assign ∨ k = .cast) (m : Mem) :
    ¬ ∃ r' m', Red ctxE (cv k (.float .double) (.enum 3) (.f64 one64)) m r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc => exact no_conv_to_enum hk hc
  | convEnumFlt _ hs => cases hs

/-- No step from `double` to `enum B : bool` by `assign` or `cast`:
`Conv.fltToInt` excludes `_Bool`. -/
theorem benum_no_step {k : ConvKind} (hk : k = .assign ∨ k = .cast) (m : Mem) :
    ¬ ∃ r' m', Red ctxE (cv k (.float .double) (.enum 4) (.f64 one64)) m r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc => exact no_conv_to_enum hk hc
  | convEnumFlt _ hs hc =>
    cases hs
    rcases hk with rfl | rfl <;>
    · cases hc with
      | fltToInt _ _ _ hd hb => cases hd; exact hb rfl
      | fltToWide _ _ _ hd hw => cases hd; exact absurd hw (by decide)
      | _ => simp_all

/-- A conversion to or from the incomplete `enum F` has no rule
(`incomplete_enum_no_step`) and is not undefined: stuck (GCC refuses it, "conversion to incomplete type";
the frontend accepts it, `frontend_enum_compat`). -/
theorem incomplete_enum_stuck (m : Mem) :
    enumFltConvTys unitE.enums (.float .double) (.enum 3) = none ∧
      enumFltConvTys unitE.enums (.enum 3) (.float .double) = none ∧
      ¬ RedUB ctxE (cv .cast (.float .double) (.enum 3) (.f64 one64)) m := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  cases h with
  | enumFlt _ hs => cases hs
  | placed _ hs =>
    exact absurd hs.2 (show ¬ ConvInSlice T #[] .cast (.float .double) (.enum 3) by
      simp [ConvInSlice, IsInt64, IsWideInt, IsFlt, CastSame, CplxConvInSlice, IsCplx])
  | nullptrAccess hn => simp [NullptrRedex, cv] at hn
  | picked _ hr => simp [RedReadsChar, readTarget, cv] at hr
  | bitField _ hb => cases hb
  | volObj ha => simp [accessed, cv] at ha
  | volBitField ha => simp [bfAccessed, cv] at ha
  | volVa ha => simp [vaAccessed, cv] at ha
  | volAgg ha => simp [accessed, cv] at ha

/-- `enum B : bool` from `double`: the conversion is `_Bool`'s, which
`Conv` has by kind `toBool` only, not by `assign`, so it is outside the
slice: stuck (no step, `benum_no_step`, by `assign` or `cast`), not
undefined. -/
theorem benum_from_double_stuck (m : Mem) :
    enumFltConvTys unitE.enums (.float .double) (.enum 4) = some (.float .double, .int .bool) ∧
      ¬ ConvInSlice T #[] .assign (.float .double) (.int .bool) ∧
      ¬ RedUB ctxE (cv .assign (.float .double) (.enum 4) (.f64 one64)) m := by
  have hb : ¬ ConvInSlice T #[] .assign (.float .double) (.int .bool) := by
    simp [ConvInSlice, IsFlt, IsInt64, IsWideInt, CastSame, fltFmt, CplxConvInSlice, IsCplx]
    all_goals intros; decide
  refine ⟨rfl, hb, fun h => ?_⟩
  cases h with
  | enumFlt _ hs hin => cases hs; exact hb hin
  | placed _ hs =>
    exact absurd hs.2 (show ¬ ConvInSlice T #[] .assign (.float .double) (.enum 4) by
      simp [ConvInSlice, IsInt64, IsWideInt, IsFlt, CastSame, CplxConvInSlice, IsCplx])
  | nullptrAccess hn => simp [NullptrRedex, cv] at hn
  | picked _ hr => simp [RedReadsChar, readTarget, cv] at hr
  | bitField _ hb => cases hb
  | volObj ha => simp [accessed, cv] at ha
  | volBitField ha => simp [bfAccessed, cv] at ha
  | volVa ha => simp [vaAccessed, cv] at ha
  | volAgg ha => simp [accessed, cv] at ha

/-- A defined conversion is not undefined: `(double)e` for `e` holding
`2` steps (`enum_to_double`), so `RedUB.enumFlt` does not apply. -/
theorem enum_to_double_not_ub (m : Mem) :
    ¬ RedUB ctxE (cv .cast (.enum 0) (.float .double) (.int 2)) m := by
  intro h
  cases h with
  | enumFlt _ _ _ hn => exact hn ⟨_, _, enum_to_double m⟩
  | placed _ hs =>
    exact absurd hs.2 (show ¬ ConvInSlice T #[] .cast (.enum 0) (.float .double) by
      simp [ConvInSlice, IsInt64, IsWideInt, IsFlt, CastSame, CplxConvInSlice, IsCplx])
  | nullptrAccess hn => simp [NullptrRedex, cv] at hn
  | picked _ hr => simp [RedReadsChar, readTarget, cv] at hr
  | bitField _ hb => cases hb
  | volObj ha => simp [accessed, cv] at ha
  | volBitField ha => simp [bfAccessed, cv] at ha
  | volVa ha => simp [vaAccessed, cv] at ha
  | volAgg ha => simp [accessed, cv] at ha

/-- Only the kinds of `Conv`'s floating rules: a node tagged
`pointerToInt` from `double` to `enum U` (which the frontend never
gives) has no step for a pointer value, although `Conv.ptrToInt` would
convert one to `unsigned int`. -/
theorem convEnumFlt_kinds (m : Mem) (p : Ptr) :
    ¬ ∃ r' m', Red ctxE (cv .pointerToInt (.float .double) (.enum 0) (.ptr p)) m r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc => cases hc with
    | ptrToInt hd => cases hd
    | fltToInt hk | fltToWide hk => rcases hk with h | h <;> cases h
    | fltToFlt hk => rcases hk with h | h | h | h <;> cases h
    | fltToCplx hk | cplxToCplx hk => rcases hk with h | h | h <;> cases h
    | cplxToFlt hk | cplxToInt hk | cplxToWide hk => rcases hk with h | h <;> cases h
  | convEnumFlt hk => rcases hk with h | h | h <;> cases h

/-- The frontend promotes an enumerated operand of `e + 1.0` to its
compatible type first (`intPromotion`, then `usualArith` from `unsigned
int`: `frontend_enum_float_conv`); an `intPromotion` between an
enumerated and a floating type is no conversion of the slice. -/
theorem promotion_not_enumFlt :
    ¬ ConvInSlice T #[] .intPromotion (.int .uint) (.float .double) := by
  simp [ConvInSlice, IsFlt, IsInt64, IsWideInt, CastSame, fltFmt, CplxConvInSlice, IsCplx]

/-- `RedUB.enumFlt` has `Red.convEnumFlt`'s kinds: a `toBool` node from
`enum U` to `double` (which the frontend never gives) with an
indeterminate operand has no step, and is not undefined although its
conversion on `unsigned int` is of the slice (`ConvInSlice .toBool`
admits any scalar source). -/
theorem enumFlt_ub_kinds (m : Mem) :
    ConvInSlice T #[] .toBool (.int .uint) (.float .double) ∧
      ¬ RedUB ctxE (cv .toBool (.enum 0) (.float .double) .undef) m := by
  refine ⟨.inl trivial, fun h => ?_⟩
  cases h with
  | enumFlt hk => rcases hk with h | h | h <;> cases h
  | placed _ hs =>
    exact absurd hs.2 (show ¬ ConvInSlice T #[] .toBool (.enum 0) (.float .double) by
      simp [ConvInSlice, IsScalar])
  | nullptrAccess hn => simp [NullptrRedex, cv] at hn
  | picked _ hr => simp [RedReadsChar, readTarget, cv] at hr
  | bitField _ hb => cases hb
  | volObj ha => simp [accessed, cv] at ha
  | volBitField ha => simp [bfAccessed, cv] at ha
  | volVa ha => simp [vaAccessed, cv] at ha
  | volAgg ha => simp [accessed, cv] at ha

/-! ### The activation's unit -/

/-- A second unit whose entry 3 is a complete packed enumeration
(compatible with `unsigned char`), where unit 0's entry 3 is the
incomplete `enum F`. -/
def unitE2 : Program := { unitE with enums := #[eU, eS, eP, eP] }

def LE2 : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitE, unitE2] }

/-- An activation in unit 1. -/
def ctxE1 : Ctx := ⟨LE2, Act.start 1 default default⟩

/-- In unit 1, `(enum 3)255.5` is `255`: the enumerated type is read in
the activation's unit's table (unit 0's entry 3 is incomplete). -/
theorem unit1_to_enum (m : Mem) :
    Red ctxE1 (cv .cast (.float .double) (.enum 3) (.f64 p255)) m (.val (.int 255) []) m :=
  .convEnumFlt (by decide) rfl (.fltToInt (.inr rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel))

/-- In unit 1, `(enum 3)256.0` is undefined: out of `unsigned char`'s
range, by unit 1's table. -/
theorem unit1_to_enum_ub (m : Mem) :
    RedUB ctxE1 (cv .cast (.float .double) (.enum 3) (.f64 two56D)) m := by
  have h64 : IsInt64 T (.int .uchar) := by unfold IsInt64; decide
  exact .enumFlt (by decide) rfl (.inr (.inr (.inl ⟨.inr rfl, flt_dbl, h64, fun h => by cases h⟩)))
    (flt_to_enum_no_step_in rfl (.inr rfl) rfl (by decide) (by decide +kernel))

/-! ### The frontend -/

open Lean Elab Tactic in
/-- The conversion `f` returns, as its kind, source and result types. -/
def retConv (src : String) (mode := "") : Except String (ConvKind × CType × CType) :=
  match SemTestsSmallGapsFrontend.parse mode src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      match ss.toList.findSome? (fun | .ret (some e) => some e | _ => none : Ast.Stmt → Option Ast.Expr) with
      | some e => match e.node with
        | .conv k x _ _ _ => .ok (k, x.ty.ty, e.ty.ty)
        | _ => .error "no conversion returned"
      | none => .error "no return"
    | _ => .error "no function f with a block body"

open Lean Elab Tactic in
def expectConv (src : String) (k : ConvKind) (s d : CType) (mode := "") : TacticM Unit :=
  match retConv src mode with
  | .ok (k', s', d') => unless k' == k && s' == s && d' == d do throwError m!"unexpected conversion in {src}"
  | .error e => throwError m!"{e}"

/-- The conversions of the left operand of the arithmetic `f` returns:
the outer one's kind and type, and the inner one's kind and operand type. -/
def retArith (src : String) : Except String (ConvKind × CType × ConvKind × CType) :=
  match SemTestsFloatFrontend.parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      match ss.toList.findSome? (fun | .ret (some e) => some e | _ => none : Ast.Stmt → Option Ast.Expr) with
      | some e => match e.node with
        | .arith _ _ a _ _ => match a.node with
          | .conv k₁ b _ _ _ => match b.node with
            | .conv k₂ x _ _ _ => .ok (k₁, b.ty.ty, k₂, x.ty.ty)
            | _ => .error "no inner conversion"
          | _ => .error "no outer conversion"
        | _ => .error "no arithmetic returned"
      | none => .error "no return"
    | _ => .error "no function f with a block body"

/-- The frontend converts an enumerated value returned from a floating
function by `assign`, a floating one returned from an enumerated
function likewise, and casts by `cast`, with the enumerated type itself
(`.enum 0`) as the source or destination: the node `Red.convEnumFlt`
steps. In `e + 1.0` the enumerated operand is promoted to `unsigned int`
first (`intPromotion`), so the floating conversion is from `unsigned
int` (`usualArith`), an integer one. -/
theorem frontend_enum_float_conv : True := by
  run_tac do
    expectConv "enum E { A, B }; float f(enum E e) { return e; }" .assign (.enum 0) (.float .float)
    expectConv "enum E { A, B }; enum E f(double d) { return d; }" .assign (.float .double) (.enum 0)
    expectConv "enum E { A, B }; double f(enum E e) { return (double)e; }" .cast (.enum 0) (.float .double)
    expectConv "enum E { A, B }; enum E f(double d) { return (enum E)d; }" .cast (.float .double) (.enum 0)
    match retArith "enum E { A, B }; double f(enum E e) { return e + 1.0; }" with
    | .ok r => unless r == (.usualArith, .int .uint, .intPromotion, .enum 0) do throwError m!"e + 1.0: unexpected"
    | .error e => throwError m!"{e}"
  trivial

/-- `(float)(enum E)2.9f`, returned from a `float` function: both casts
are `cast` with `fromCast := true`, `float` to `enum E` inside and `enum
E` to `float` outside (the nodes of `explicit_casts`). -/
def castFlags (src : String) : Except String (Bool × CType × CType × Bool × CType) :=
  match SemTestsSmallGapsFrontend.parse "" src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      match ss.toList.findSome? (fun | .ret (some e) => some e | _ => none : Ast.Stmt → Option Ast.Expr) with
      | some e => match e.node with
        | .conv .cast x c₁ _ _ => match x.node with
          | .conv .cast y c₂ _ _ => .ok (c₁, x.ty.ty, y.ty.ty, c₂, e.ty.ty)
          | _ => .error "no inner cast"
        | _ => .error "no outer cast"
      | none => .error "no return"
    | _ => .error "no function f with a block body"

theorem frontend_enum_cast_flag : True := by
  run_tac do
    match castFlags "enum E { A, B }; float f(void) { return (float)(enum E)2.9f; }" with
    | .ok r => unless r == (true, .enum 0, .float .float, true, .float .float) do
        throwError m!"(float)(enum E)2.9f: unexpected {repr r}"
    | .error e => throwError m!"{e}"
  trivial

open Lean Elab Tactic in
/-- The compatible integer types and completeness the frontend gives:
`unsigned int` for nonnegative constants, `int` with a negative one,
`unsigned char` for a packed enumeration; a cast to an incomplete `enum F`
(a GNU forward declaration) the frontend refuses, as GCC does
(`conv.incomplete`, lean-c-frontend 1fc0531, #176); in C23, `enum B : bool` and `enum W
: __int128` with those compatible types, a `double` returned from an
`enum B` function converted by `assign` (not `toBool`:
`benum_from_double_stuck`). -/
theorem frontend_enum_compat : True := by
  run_tac do
    let check (src : String) (want : List (IntKind × Bool)) (mode := "") : TacticM Unit :=
      match SemTestsSmallGapsFrontend.parse mode src with
      | .ok p => unless p.enums.toList.map (fun e => (e.compatible, e.complete)) == want do
          throwError m!"unexpected enum table for {src}"
      | .error e => throwError m!"rejected: {e}"
    check "enum U { A, B }; double f(enum U e) { return e; }" [(.uint, true)]
    check "enum S { M = -1, N }; double f(enum S e) { return e; }" [(.int, true)]
    check "enum __attribute__((packed)) P { PA }; enum P f(double d) { return d; }" [(.uchar, true)]
    let rejects (src : String) : TacticM Unit :=
      match SemTestsSmallGapsFrontend.parse "" src with
      | .ok _ => throwError m!"accepted {src}"
      | .error e => unless e.contains "conv.incomplete" do throwError m!"rejected {src} without conv.incomplete: {e}"
    rejects "enum F; double f(double d) { return (enum F)d; }"
    -- Completed after the cast: refused too, as GCC does.
    rejects "enum F; double f(double d) { return (enum F)d; } enum F { A };"
    check "enum B : bool { BF, BT }; enum B f(double d) { return d; }" [(.bool, true)] "c23"
    expectConv "enum B : bool { BF, BT }; enum B f(double d) { return d; }" .assign (.float .double) (.enum 0) "c23"
    check "enum W : __int128 { X }; enum W f(double d) { return d; }" [(.int128, true)] "c23"
  trivial

end VerifiedCC.C.SemTestsEnumFloat
