/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsFloat
import VerifiedCC.C.SemTestsFloatFrontend
import VerifiedCC.C.SemTestsSmallGapsFrontend

/-!
# Conversions of the enumerated types

`Conv` and `ConvInSlice` read an enumerated type by its compatible
integer type (C17 6.7.2.2p4, `intKindIn`; docs/C-SEMANTICS.md,
*Conversions*, *Enumerated types*): an enumerated type is an integer
type (6.2.5p17), so its conversions are its compatible type's.
Definitions-only, on concrete bit patterns, like `SemTestsFloat`, with a
unit whose enum table has an `enum U` compatible with `unsigned int`, an
`enum S` with `int`, a packed `enum P` with `unsigned char`, an
incomplete `enum F`, C23 `enum B : bool` and `enum W : __int128`, and a
packed `enum C` with `signed char`.

* integers (6.3.1.3): `penum_from_int`, `cenum_from_int`,
  `enum_to_int`, `enum_to_enum`, `penum_promotion`, `benum_from_int`,
  `int_enum_inSlice`;
* `_Bool` (6.3.1.2): `enum_toBool`, `enum_toBool_inSlice`,
  `enum_toBool_undef_ub`, `incomplete_toBool_not_inSlice`;
* pointers (6.3.2.3p3, p5, p6): `null_to_enum`, `addr_to_penum`,
  `addr_to_penum_ub`, `enum_to_objPtr`, `enum_to_funPtr`,
  `ptr_enum_inSlice`;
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
* C23 `enum B : bool` from a floating type (`c17-1351-1`, the truth value,
  `Conv.toBoolEnum`): `benum_from_double`, `benum_from_double_inSlice`;
* outside the slice (stuck, not undefined): the incomplete `enum F`
  (`incomplete_enum_no_step`, `incomplete_enum_stuck`);
* explicit casts (`fromCast`): `explicit_casts`;
* the frontend: `frontend_enum_float_conv`, `frontend_enum_cast_flag`,
  `frontend_enum_compat`.
-/

namespace VerifiedCC.C.SemTestsEnumConv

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
def eC : EnumInfo :=
  { tag := some "C", compatible := .schar, fixedUnderlying := false, enumerators := #[("CM", -1)], complete := true }

/-- `enum U` is entry 0, `S` 1, `P` 2, `F` 3, `B` 4, `W` 5, `C` 6. -/
def unitE : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[eU, eS, eP, eF, eB, eW, eC]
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

/-- A conversion node `cv` over an evaluated `.val` operand, of a kind
other than `pointerToPointer` and with an operand that is not a
structure or union, has a step only by `Red.conv`. -/
theorem cv_no_step {X : Ctx} {k : ConvKind} {src dst : CType} {v : Val} {m : Mem}
    (hk : k ≠ .pointerToPointer) (hs : ∀ c, src ≠ .composite c)
    (hc : ∀ m' v', ¬ Conv X.L.target (X.L.prog X.act.unit) m k src dst v m' v') :
    ¬ ∃ r' m', Red X (cv k src dst v) m r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv h => exact hc _ _ h
  | convQualImplicit => exact hk rfl
  | castAgg hty => exact hs _ hty

/-- A conversion node of a kind other than `pointerToInt` (whose range
check `RedUB.ptrToIntRange` is another source of undefinedness) is
undefined only as a redex of the slice with no step at some placement
(`RedUB.placed`): its node is of the slice. -/
theorem cv_ub_inSlice {X : Ctx} {k : ConvKind} {src dst : CType} {v : Val} {m : Mem}
    (hk : k ≠ .pointerToInt) (h : RedUB X (cv k src dst v) m) :
    NodeInSlice X.L.target (X.L.enums X.act.unit) (.conv k (rv src) false false []) (qt dst) := by
  cases h with
  | ptrToIntRange => exact absurd rfl hk
  | placed _ hs => exact hs.2
  | nullptrAccess hn => simp [NullptrRedex, cv] at hn
  | picked _ hr => simp [RedReadsPick, readTarget, cv] at hr
  | bitField _ hb => cases hb
  | volObj ha => simp [accessed, cv] at ha
  | volBitField ha => simp [bfAccessed, cv] at ha
  | volVa ha => simp [vaAccessed, cv] at ha
  | volAgg ha => simp [accessed, cv] at ha

/-- A redex of the slice whose operand is evaluated and that has no step
is undefined (`RedUB.placed` with no placement). -/
theorem cv_ub {X : Ctx} {k : ConvKind} {src dst : CType} {v : Val} {m : Mem}
    (hs : NodeInSlice X.L.target (X.L.enums X.act.unit) (.conv k (rv src) false false []) (qt dst))
    (hn : ¬ ∃ r' m', Red X (cv k src dst v) m r' m') : RedUB X (cv k src dst v) m :=
  .placed .refl ⟨by simp [RExpr.done], hs⟩ hn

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

/-! ### The integer types (C17 6.3.1.3) -/

/-- `(enum P)300` for the packed `enum P`, compatible with `unsigned
char`: `44`, reduced modulo 256 (6.3.1.3p2), by cast and by assignment. -/
theorem penum_from_int (m : Mem) :
    Red ctxE (cv .cast (.int .int) (.enum 2) (.int 300)) m (.val (.int (convInt T .uchar 300)) []) m ∧
      Red ctxE (cv .assign (.int .int) (.enum 2) (.int 300)) m (.val (.int (convInt T .uchar 300)) []) m ∧
      convInt T .uchar 300 = 44 :=
  ⟨.conv (.int (.inr (.inr (.inr (.inr rfl)))) rfl rfl),
    .conv (.int (.inr (.inr (.inr (.inl rfl)))) rfl rfl), by decide⟩

/-- `(enum C)200` for a packed `enum C` compatible with `signed char`:
the implementation-defined result of 6.3.1.3p3, `-56`, as for `signed
char` (and as GCC). -/
theorem cenum_from_int (m : Mem) :
    Red ctxE (cv .cast (.int .int) (.enum 6) (.int 200)) m (.val (.int (convInt T .schar 200)) []) m ∧
      convInt T .schar 200 = -56 :=
  ⟨.conv (.int (.inr (.inr (.inr (.inr rfl)))) rfl rfl), by decide⟩

/-- `(int)e` for an `enum U` `e` holding `4294967295`: `-1`, as from
`unsigned int` (6.3.1.3p3); `(unsigned long)e` keeps `4294967295`. -/
theorem enum_to_int (m : Mem) :
    Red ctxE (cv .cast (.enum 0) (.int .int) (.int 4294967295)) m (.val (.int (convInt T .int 4294967295)) []) m ∧
      Red ctxE (cv .cast (.enum 0) (.int .ulong) (.int 4294967295)) m
        (.val (.int (convInt T .ulong 4294967295)) []) m ∧
      convInt T .int 4294967295 = -1 ∧ convInt T .ulong 4294967295 = 4294967295 :=
  ⟨.conv (.int (.inr (.inr (.inr (.inr rfl)))) rfl rfl),
    .conv (.int (.inr (.inr (.inr (.inr rfl)))) rfl rfl), by decide, by decide⟩

/-- `enum P p = u;` for an `enum U` `u` holding `300`: enum to enum,
`44`, by the destination's compatible type. -/
theorem enum_to_enum (m : Mem) :
    Red ctxE (cv .assign (.enum 0) (.enum 2) (.int 300)) m (.val (.int (convInt T .uchar 300)) []) m :=
  .conv (.int (.inr (.inr (.inr (.inl rfl)))) rfl rfl)

/-- The integer promotion of the packed `enum P` (6.3.1.1p2: its rank
is `unsigned char`'s), which the frontend emits as an `intPromotion` to
`int`: the value is kept. -/
theorem penum_promotion (m : Mem) :
    Red ctxE (cv .intPromotion (.enum 2) (.int .int) (.int 255)) m (.val (.int (convInt T .int 255)) []) m ∧
      convInt T .int 255 = 255 :=
  ⟨.conv (.int (.inl rfl) rfl rfl), by decide⟩

/-- `(enum B)2` for C23 `enum B : bool`: `1`, as the conversion to
`_Bool` (6.3.1.2; `convInt` at `bool`), as GCC gives. -/
theorem benum_from_int (m : Mem) :
    Red ctxE (cv .cast (.int .int) (.enum 4) (.int 2)) m (.val (.int (convInt T .bool 2)) []) m ∧
      convInt T .bool 2 = 1 :=
  ⟨.conv (.int (.inr (.inr (.inr (.inr rfl)))) rfl rfl), by decide⟩

/-- The integer conversions with an enumerated side are of the slice for
a complete type, and not for the incomplete `enum F`. -/
theorem int_enum_inSlice :
    ConvInSlice T unitE.enums .cast (.int .int) (.enum 2) ∧
      ConvInSlice T unitE.enums .intPromotion (.enum 2) (.int .int) ∧
      ConvInSlice T unitE.enums .assign (.enum 0) (.enum 2) ∧
      ¬ ConvInSlice T unitE.enums .cast (.int .int) (.enum 3) :=
  ⟨.inl ⟨⟨_, rfl⟩, _, rfl⟩, .inl ⟨⟨_, rfl⟩, _, rfl⟩, .inl ⟨⟨_, rfl⟩, _, rfl⟩, by
    simp [ConvInSlice, intKindIn, enumKind, unitE, eF, IsInt64, IsWideInt, IsFlt, IsBoolEnum, CastSame,
      CplxConvInSlice, IsCplx]⟩

/-! ### `_Bool` (C17 6.3.1.2) -/

/-- `(_Bool)e` for an `enum U` `e` holding `2`: `1`. -/
theorem enum_toBool (m : Mem) :
    Red ctxE (cv .toBool (.enum 0) (.int .bool) (.int 2)) m (.val (.int 1) []) m :=
  .conv (.toBool (t := true) rfl)

/-- `(_Bool)e` of a complete enumerated type is of the slice (`IsScalar`
by the compatible type). -/
theorem enum_toBool_inSlice : ConvInSlice T unitE.enums .toBool (.enum 0) (.int .bool) :=
  .inl (show (enumKind unitE.enums 0).isSome = true from rfl)

/-- `(_Bool)e` of an indeterminate `e`: undefined, as for its compatible
type (`RedUB.placed`), not stuck. -/
theorem enum_toBool_undef_ub (m : Mem) : RedUB ctxE (cv .toBool (.enum 0) (.int .bool) .undef) m :=
  cv_ub enum_toBool_inSlice (cv_no_step (by decide) (by simp) (fun _ _ h => by
    cases h <;> simp_all [truth]))

/-- The incomplete `enum F` is no scalar of the slice. -/
theorem incomplete_toBool_not_inSlice : ¬ ConvInSlice T unitE.enums .toBool (.enum 3) (.int .bool) := by
  simp [ConvInSlice, IsScalar, enumKind, unitE, eF]

/-! ### Pointers (C17 6.3.2.3) -/

/-- `(enum U)(void *)0`: `0`, the null pointer's address (6.3.2.3p6,
`Conv.ptrToInt`). -/
theorem null_to_enum (m : Mem) :
    Red ctxE (cv .pointerToInt (.pointer (qt .void)) (.enum 0) (.ptr (.addr 0))) m
      (.val (.int (0 : BitVec 64).toNat) []) m :=
  .conv (.ptrToInt rfl (by decide) trivial .addr (by decide))

/-- An address that the packed `enum P` (compatible with `unsigned char`)
represents converts to it: `200`. -/
theorem addr_to_penum (m : Mem) :
    Red ctxE (cv .pointerToInt (.pointer (qt .void)) (.enum 2) (.ptr (.addr 200))) m
      (.val (.int (200 : BitVec 64).toNat) []) m :=
  .conv (.ptrToInt rfl (by decide) trivial .addr (by decide))

/-- An address the packed `enum P` cannot represent: undefined (6.3.2.3p6,
`RedUB.ptrToIntRange` by the compatible type `unsigned char`), where
`unsigned int` (`enum U`) represents it. -/
theorem addr_to_penum_ub (m : Mem) :
    RedUB ctxE (cv .pointerToInt (.pointer (qt .void)) (.enum 2) (.ptr (.addr 300))) m ∧
      Red ctxE (cv .pointerToInt (.pointer (qt .void)) (.enum 0) (.ptr (.addr 300))) m
        (.val (.int (300 : BitVec 64).toNat) []) m :=
  ⟨.ptrToIntRange rfl (by decide) trivial .addr (by decide), .conv (.ptrToInt rfl (by decide) trivial .addr (by decide))⟩

/-- `(enum B)(void *)300` for the `bool`-backed `enum B`: `1`, the truth
value, and `(enum B)(void *)0`: `0` (`Conv.ptrToBool`, `c17-1351-1`), as GCC
14 gives, not the range check of `ptrToInt` (which excludes `bool`). -/
theorem addr_to_benum (m : Mem) :
    Red ctxE (cv .pointerToInt (.pointer (qt .void)) (.enum 4) (.ptr (.addr 300))) m (.val (.int 1) []) m ∧
      Red ctxE (cv .pointerToInt (.pointer (qt .void)) (.enum 4) (.ptr (.addr 0))) m (.val (.int 0) []) m :=
  ⟨.conv (.ptrToBool (t := true) rfl rfl rfl), .conv (.ptrToBool (t := false) rfl rfl rfl)⟩

/-- So that conversion is not undefined: an address out of `bool`'s range
is no `RedUB.ptrToIntRange` for it. -/
theorem addr_to_benum_not_ub (m : Mem) :
    ¬ RedUB ctxE (cv .pointerToInt (.pointer (qt .void)) (.enum 4) (.ptr (.addr 300))) m := by
  intro h
  cases h with
  | ptrToIntRange hk hb => exact hb (Option.some.inj hk.symm)
  | placed _ _ hn => exact hn ⟨_, _, (addr_to_benum _).1⟩
  | nullptrAccess hn => simp [NullptrRedex, cv] at hn
  | picked _ hr => simp [RedReadsPick, readTarget, cv] at hr
  | bitField _ hb => cases hb
  | volObj ha => simp [accessed, cv] at ha
  | volBitField ha => simp [bfAccessed, cv] at ha
  | volVa ha => simp [vaAccessed, cv] at ha
  | volAgg ha => simp [accessed, cv] at ha

/-- `(int *)e` and `(void (*)(void))e` for an `enum U` `e` holding `64`,
with nothing exposed there: an address with empty provenance (6.3.2.3p5,
`Conv.intToPtr`, `Conv.intToFunPtr`). -/
theorem enum_to_objPtr :
    Red ctxE (cv .intToPointer (.enum 0) (.pointer (qt (.int .int))) (.int 64)) Mem.empty
      (.val (.ptr (.addr (BitVec.ofInt 64 64))) []) Mem.empty.bumpAmb :=
  .conv (.intToPtr rfl (fun _ h => by cases h) (.none (fun _ _ _ h => by simp [Mem.Cand, Mem.empty] at h)))

theorem enum_to_funPtr :
    Red ctxE (cv .intToPointer (.enum 0) (.pointer (qt (.function (.mk (qt .void) [] false true)))) (.int 64))
      Mem.empty (.val (.ptr (.addr (BitVec.ofInt 64 64))) []) Mem.empty :=
  .conv (.intToFunPtr rfl rfl (.none (fun _ h => by simp [Mem.FunCand, Mem.empty] at h)))

/-- The pointer/enum conversions are of the slice for a complete
enumerated type, and not for the incomplete `enum F`. -/
theorem ptr_enum_inSlice :
    ConvInSlice T unitE.enums .pointerToInt (.pointer (qt .void)) (.enum 2) ∧
      ConvInSlice T unitE.enums .intToPointer (.enum 0) (.pointer (qt .void)) ∧
      ¬ ConvInSlice T unitE.enums .pointerToInt (.pointer (qt .void)) (.enum 3) ∧
      ¬ ConvInSlice T unitE.enums .intToPointer (.enum 3) (.pointer (qt .void)) :=
  ⟨⟨⟨_, rfl⟩, _, rfl⟩, ⟨⟨_, rfl⟩, _, rfl⟩, by simp [ConvInSlice, intKindIn, enumKind, unitE, eF],
    by simp [ConvInSlice, intKindIn, enumKind, unitE, eF]⟩

/-! ### To the floating type (C17 6.3.1.4p2) -/

/-- `(double)e` for an `enum U` `e` holding `2`: `2.0`, by its
compatible type `unsigned int` (`Conv.intToFlt`). -/
theorem enum_to_double (m : Mem) :
    Red ctxE (cv .cast (.enum 0) (.float .double) (.int 2)) m (.val (.f64 two64) []) m :=
  .conv (.intToFlt (.inr (.inr rfl)) rfl (by decide) rfl rfl (by decide +kernel))

/-- `float f = e;` for an `enum U` `e` holding `16777217`: rounded to
nearest, ties to even, `16777216.0f` (`0x1p+24`, as GCC gives). -/
theorem enum_to_float_rounds (m : Mem) :
    Red ctxE (cv .assign (.enum 0) (.float .float) (.int 16777217)) m (.val (.f32 two24f) []) m :=
  .conv (.intToFlt (.inr (.inl rfl)) rfl (by decide) rfl rfl (by decide +kernel))

/-- `(double)e` for an `enum U` `e` holding `4294967295`: the value is `unsigned int`'s, so
`4294967295.0` (`0x1.fffffffep+31`, as GCC), not `-1.0`. -/
theorem enum_uintmax_to_double (m : Mem) :
    Red ctxE (cv .cast (.enum 0) (.float .double) (.int 4294967295)) m (.val (.f64 uintMaxD) []) m :=
  .conv (.intToFlt (.inr (.inr rfl)) rfl (by decide) rfl rfl (by decide +kernel))

/-- `(double)e` for an `enum S { M = -1, N }` `e` holding `-1` (`enum S` is
compatible with `int`): `-1.0`. (The constant `M` itself has type `int`,
C17 6.7.2.2p3.) -/
theorem senum_to_double (m : Mem) :
    Red ctxE (cv .cast (.enum 1) (.float .double) (.int (-1))) m (.val (.f64 SemTestsFloat.negOne64) []) m :=
  .conv (.intToFlt (.inr (.inr rfl)) rfl (by decide) rfl rfl (by decide +kernel))

/-- C23 `enum W : __int128`: `2^64` converts to `2^64` by the 128-bit
conversion (`Conv.wideToFlt`). -/
theorem wenum_to_double (m : Mem) :
    Red ctxE (cv .assign (.enum 5) (.float .double) (.int (2 ^ 64))) m
      (.val (.f64 SemTestsFloat.two64) []) m :=
  .conv (.wideToFlt (.inr (.inl rfl)) rfl (by decide) rfl rfl (by decide +kernel))

/-- C23 `enum B : bool`: `BT` converts to `1.0`. -/
theorem benum_to_double (m : Mem) :
    Red ctxE (cv .cast (.enum 4) (.float .double) (.int 1)) m (.val (.f64 one64) []) m :=
  .conv (.intToFlt (.inr (.inr rfl)) rfl (by decide) rfl rfl (by decide +kernel))

/-! ### From the floating type (C17 6.3.1.4p1) -/

/-- `enum U e = 2.9;`: truncated toward zero, `2` (as GCC). -/
theorem double_to_enum (m : Mem) :
    Red ctxE (cv .assign (.float .double) (.enum 0) (.f64 twoPt9)) m (.val (.int 2) []) m :=
  .conv (.fltToInt (.inl rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel))

/-- `(enum U)-0.9`: `0`, defined: the range of `unsigned int` is the
footnote's `(-1, UINT_MAX + 1)` (as GCC gives `0`). -/
theorem negPoint9_to_enum (m : Mem) :
    Red ctxE (cv .cast (.float .double) (.enum 0) (.f64 SemTestsFloat.negPoint9)) m (.val (.int 0) []) m :=
  .conv (.fltToInt (.inr rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel))

/-- `(enum S)-2.5`: `-2`, in `int`'s range. -/
theorem double_to_senum (m : Mem) :
    Red ctxE (cv .cast (.float .double) (.enum 1) (.f64 negTwoPt5)) m (.val (.int (-2)) []) m :=
  .conv (.fltToInt (.inr rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel))

/-- A packed `enum P`, compatible with `unsigned char`: `255.5` gives
`255` (as GCC). -/
theorem double_to_penum (m : Mem) :
    Red ctxE (cv .assign (.float .double) (.enum 2) (.f64 p255)) m (.val (.int 255) []) m :=
  .conv (.fltToInt (.inl rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel))

/-- `enum W : __int128`: `1.0` gives `1` (`Conv.fltToWide`). -/
theorem double_to_wenum (m : Mem) :
    Red ctxE (cv .assign (.float .double) (.enum 5) (.f64 one64)) m (.val (.int 1) []) m :=
  .conv (.fltToWide (.inl rfl) rfl rfl rfl (by decide) (by decide +kernel))

def twoPt9f : BitVec 32 := 0x4039999A             -- 2.9f

/-- The frontend's explicit casts carry `fromCast := true`
(`frontend_enum_cast_flag`): `(enum U)2.9f` with that flag is `2`, from
`float`, and `(float)e` of it is `2.0f`, as in `(float)(enum U)2.9f`. -/
theorem explicit_casts (m : Mem) :
    Red ctxE (.op (.conv .cast (rv (.float .float)) true false []) (qt (.enum 0)) [.val (.f32 twoPt9f) []]) m
      (.val (.int 2) []) m ∧
    Red ctxE (.op (.conv .cast (rv (.enum 0)) true false []) (qt (.float .float)) [.val (.int 2) []]) m
      (.val (.f32 0x40000000) []) m :=
  ⟨.conv (.fltToInt (.inr rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel)),
    .conv (.intToFlt (.inr (.inr rfl)) rfl (by decide) rfl rfl (by decide +kernel))⟩

/-! ### Undefined (C17 6.3.1.4p1) -/

theorem flt_dbl : IsFlt T (.float .double) := by unfold IsFlt; decide

/-- A `double`-to-enumerated conversion by `assign` or `cast` of `x`, in
a context `X` on the target `T`, for an enumerated type `i` whose
compatible type in the activation's unit is `ek` (at most 64 bits, not
`_Bool`), has no step if `fltToInt` gives none: the only rule is
`Conv.fltToInt` at `ek`. -/
theorem flt_to_enum_no_step_in {X : Ctx} (hX : X.L.target = T) {k : ConvKind} {i : Nat} {ek : IntKind}
    {x : Val} {m : Mem} (hk : k = .assign ∨ k = .cast) (hi : enumKind (X.L.prog X.act.unit).enums i = some ek)
    (hb : ek ≠ .bool) (hw : T.intWidth ek ≤ 64) (hn : fltToInt T ek .f64 x = none) :
    ¬ ∃ r' m', Red X (cv k (.float .double) (.enum i) x) m r' m' := by
  refine cv_no_step (by rcases hk with rfl | rfl <;> decide) (by simp) fun m' v' hc => ?_
  rw [hX] at hc
  rcases hk with rfl | rfl <;>
  · cases hc with
    | fltToInt _ hs hf hd _ _ hr =>
      cases hs
      rw [show fltFmt T .double = some .f64 from rfl] at hf; cases hf
      simp only [intKindIn, hi, Option.some.injEq] at hd; subst hd
      rw [hn] at hr; cases hr
    | fltToWide _ hs _ hd hw' =>
      simp only [intKindIn, hi, Option.some.injEq] at hd; subst hd; exact absurd hw (Nat.not_le.2 hw')
    | toBoolEnum _ _ hd he => cases hd; rw [hi] at he; cases he; exact hb rfl
    | _ => simp_all [intKindIn]

theorem flt_to_enum_no_step {k : ConvKind} {i : Nat} {ek : IntKind} {x : Val} {m : Mem}
    (hk : k = .assign ∨ k = .cast) (hi : enumKind unitE.enums i = some ek) (hb : ek ≠ .bool)
    (hw : T.intWidth ek ≤ 64) (hn : fltToInt T ek .f64 x = none) :
    ¬ ∃ r' m', Red ctxE (cv k (.float .double) (.enum i) x) m r' m' :=
  flt_to_enum_no_step_in rfl hk hi hb hw hn

/-- The `double`-to-`enum U` conversion, of the slice by kind `assign` or
`cast` (as `double` to `unsigned int`). -/
theorem uenum_inSlice (k : ConvKind) (hk : k = .assign ∨ k = .cast) :
    ConvInSlice T unitE.enums k (.float .double) (.enum 0) := by
  have h64 : IsInt64 T unitE.enums (.enum 0) := by show T.intWidth _ ≤ 64; decide
  have hb : intKindIn unitE.enums (.enum 0) ≠ some .bool := by decide
  rcases hk with rfl | rfl
  · exact .inr (.inr (.inl ⟨.inl rfl, flt_dbl, h64, hb⟩))
  · exact .inr (.inr (.inl ⟨.inr rfl, flt_dbl, h64, hb⟩))

/-- `(enum U)-1.0`: `-1` is not in `unsigned int`'s range, undefined
(as for `(unsigned)-1.0`). -/
theorem negOne_to_enum_ub (m : Mem) :
    RedUB ctxE (cv .cast (.float .double) (.enum 0) (.f64 SemTestsFloat.negOne64)) m :=
  cv_ub (uenum_inSlice _ (.inr rfl)) (flt_to_enum_no_step (.inr rfl) rfl (by decide) (by decide) (by decide +kernel))

/-- `enum U e = 0x1p32;`: `2^32` is out of `unsigned int`'s range. -/
theorem two32_to_enum_ub (m : Mem) :
    RedUB ctxE (cv .assign (.float .double) (.enum 0) (.f64 two32D)) m :=
  cv_ub (uenum_inSlice _ (.inl rfl)) (flt_to_enum_no_step (.inl rfl) rfl (by decide) (by decide) (by decide +kernel))

/-- `(enum U)NAN`: a NaN converts to no integer (C17 6.3.1.4p1). -/
theorem nan_to_enum_ub (m : Mem) :
    RedUB ctxE (cv .cast (.float .double) (.enum 0) (.f64 SemTestsFloat.qnan64)) m :=
  cv_ub (uenum_inSlice _ (.inr rfl)) (flt_to_enum_no_step (.inr rfl) rfl (by decide) (by decide) (by decide +kernel))

/-- An indeterminate `double` converted to `enum U`: undefined, as to
`unsigned int`. -/
theorem undef_to_enum_ub (m : Mem) :
    RedUB ctxE (cv .cast (.float .double) (.enum 0) .undef) m :=
  cv_ub (uenum_inSlice _ (.inr rfl)) (flt_to_enum_no_step (.inr rfl) rfl (by decide) (by decide) rfl)

/-- The packed `enum P`: `256.0` is out of `unsigned char`'s range,
although `int`'s would hold it. -/
theorem two56_to_penum_ub (m : Mem) :
    RedUB ctxE (cv .assign (.float .double) (.enum 2) (.f64 two56D)) m := by
  have h64 : IsInt64 T unitE.enums (.enum 2) := by show T.intWidth _ ≤ 64; decide
  exact cv_ub (.inr (.inr (.inl ⟨.inl rfl, flt_dbl, h64, by decide⟩)))
    (flt_to_enum_no_step (.inl rfl) rfl (by decide) (by decide) (by decide +kernel))

/-- A defined conversion is not undefined: `(double)e` for `e` holding
`2` steps (`enum_to_double`). -/
theorem enum_to_double_not_ub (m : Mem) :
    ¬ RedUB ctxE (cv .cast (.enum 0) (.float .double) (.int 2)) m := by
  intro h
  cases h with
  | placed _ _ hn => exact hn ⟨_, _, enum_to_double _⟩
  | nullptrAccess hn => simp [NullptrRedex, cv] at hn
  | picked _ hr => simp [RedReadsPick, readTarget, cv] at hr
  | bitField _ hb => cases hb
  | volObj ha => simp [accessed, cv] at ha
  | volBitField ha => simp [bfAccessed, cv] at ha
  | volVa ha => simp [vaAccessed, cv] at ha
  | volAgg ha => simp [accessed, cv] at ha

/-! ### C23 `enum B : bool` from a floating type (`c17-1351-1`) -/

/-- `(enum B)0.5` and `enum B b = -0.0;`, and `(enum B)(0 + 1i)`: the
truth value (`Conv.toBoolEnum`), `1`, `0` and `1`, as GCC gives, not the
truncation of `fltToInt` (which excludes `_Bool`). -/
theorem benum_from_double (m : Mem) :
    Red ctxE (cv .cast (.float .double) (.enum 4) (.f64 SemTestsFloat.half64)) m (.val (.int 1) []) m ∧
      Red ctxE (cv .assign (.float .double) (.enum 4) (.f64 SemTestsFloat.negZero64)) m (.val (.int 0) []) m ∧
      Red ctxE (cv .cast (.complex .double) (.enum 4) (.c64 0 one64)) m (.val (.int 1) []) m :=
  ⟨.conv (.toBoolEnum (t := true) (.inr rfl) (.inl rfl) rfl rfl (by simp only [truth]; decide +kernel) rfl),
    .conv (.toBoolEnum (t := false) (.inl rfl) (.inl rfl) rfl rfl (by simp only [truth]; decide +kernel) rfl),
    .conv (.toBoolEnum (t := true) (.inr rfl) (.inr rfl) rfl rfl (by simp only [truth]; decide +kernel) rfl)⟩

/-- These conversions are of the slice, by `assign` and `cast`. -/
theorem benum_from_double_inSlice :
    ConvInSlice T unitE.enums .assign (.float .double) (.enum 4) ∧
      ConvInSlice T unitE.enums .cast (.complex .double) (.enum 4) := by
  have hc : IsCplx T (.complex .double) := by unfold IsCplx; decide
  exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.inl rfl, .inl flt_dbl, rfl⟩)))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.inr rfl, .inr hc, rfl⟩))))))⟩

/-! ### Outside the slice -/

/-- `Conv` has no conversion from a floating type to an enumerated type
that has no compatible type (an incomplete one). -/
theorem no_conv_to_incomplete {k : ConvKind} {fk : FloatKind} {i : Nat} {m m' : Mem} {v v' : Val}
    (hk : k = .assign ∨ k = .cast) (hi : enumKind P.enums i = none) :
    ¬ Conv T P m k (.float fk) (.enum i) v m' v' := by
  intro h
  rcases hk with rfl | rfl <;> cases h <;> simp_all [intKindIn]

/-- No step from `double` to the incomplete `enum F` by `assign` or
`cast`. -/
theorem incomplete_enum_no_step {k : ConvKind} (hk : k = .assign ∨ k = .cast) (m : Mem) :
    ¬ ∃ r' m', Red ctxE (cv k (.float .double) (.enum 3) (.f64 one64)) m r' m' :=
  cv_no_step (by rcases hk with rfl | rfl <;> decide) (by simp) fun _ _ hc => no_conv_to_incomplete hk rfl hc

/-- A `double` cast to the incomplete `enum F` has no rule
(`incomplete_enum_no_step`) and is not undefined: stuck (GCC refuses it,
"conversion to incomplete type"; the frontend too, `frontend_enum_compat`). -/
theorem incomplete_enum_stuck (m : Mem) :
    intKindIn unitE.enums (.enum 3) = none ∧
      ¬ RedUB ctxE (cv .cast (.float .double) (.enum 3) (.f64 one64)) m := by
  refine ⟨rfl, fun h => ?_⟩
  have hs : ConvInSlice T (ctxE.L.enums ctxE.act.unit) .cast (.float .double) (.enum 3) :=
    cv_ub_inSlice (by decide) h
  have hi : enumKind (ctxE.L.enums ctxE.act.unit) 3 = none := rfl
  simp [ConvInSlice, intKindIn, hi, IsInt64, IsWideInt, IsFlt, IsBoolEnum, CastSame, CplxConvInSlice,
    IsCplx] at hs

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
  .conv (.fltToInt (.inr rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel))

/-- In unit 1, `(enum 3)256.0` is undefined: out of `unsigned char`'s
range, by unit 1's table. -/
theorem unit1_to_enum_ub (m : Mem) :
    RedUB ctxE1 (cv .cast (.float .double) (.enum 3) (.f64 two56D)) m := by
  have h64 : IsInt64 T unitE2.enums (.enum 3) := by show T.intWidth _ ≤ 64; decide
  exact cv_ub (.inr (.inr (.inl ⟨.inr rfl, flt_dbl, h64, by decide⟩)))
    (flt_to_enum_no_step_in rfl (.inr rfl) rfl (by decide) (by decide) (by decide +kernel))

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
(`.enum 0`) as the source or destination: the node `Red.conv`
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
`benum_from_double`). -/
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

end VerifiedCC.C.SemTestsEnumConv
