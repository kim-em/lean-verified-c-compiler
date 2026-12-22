/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsFltCompound
import VerifiedCC.C.SemTestsFloatFrontend

/-!
# Boundary tests of the floating conversions of `__int128`

`Conv.wideToFlt` and `Conv.fltToWide` (docs/C-SEMANTICS.md, *Small
constructs*; `SemTestsSmallGaps.wide_toFlt`, `flt_toWide`) at the edges
of the 128-bit ranges: from the integer, the value rounded to nearest,
ties to even (C17 6.3.1.4p2, F.3), `+∞` for an `unsigned __int128` that
rounds to `2^128` as `float`; to the integer, the value truncated toward
zero, undefined out of range and for NaNs and infinities (6.3.1.4p1,
4p2). Definitions-only, on concrete bit patterns, like `SemTestsFloat`.

* from the integer: `fromInt128_double` (`2^64`, `±2^127`, `2^127 - 1`
  and `2^128 - 1` rounding up, ties to even above `2^64`),
  `fromInt128_float` (`2^127 - 1`, `-2^127`, `FLT_MAX` exact, the
  overflow threshold `2^128 - 2^103`, `2^128 - 1` to `+∞`),
  `conv_fromInt128`;
* to the integer: `toInt128_boundaries` (`±2^127`, the doubles next to
  them, `2^128`, `-0.9` and `-1.0` to unsigned, NaN, `±∞`),
  `toInt128_float_boundaries`, `conv_toInt128`, and undefined:
  `conv_toInt128_ub`, `conv_toUInt128_neg_ub`;
* the compound assignment: `__int128 x = 0; x += 0x1p64;` stores `2^64`
  (`fcompound_int128_step`), `x += 0x1p127` is undefined
  (`fcompound_int128_range_ub`);
* the frontend: `frontend_int128_conv`, `frontend_int128_compound`.
-/

namespace VerifiedCC.C.SemTestsInt128Float

variable {P : LeanCFrontend.Ast.Program}

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsFltCompound

abbrev T : Target := Target.x86_64_linux

/-! ### Bit patterns -/

def two64d : BitVec 64 := 0x43F0000000000000       -- 2^64
def two64p13d : BitVec 64 := 0x43F0000000000002    -- 2^64 + 2^13
def two127d : BitVec 64 := 0x47E0000000000000      -- 2^127
def negTwo127d : BitVec 64 := 0xC7E0000000000000   -- -2^127
def two128d : BitVec 64 := 0x47F0000000000000      -- 2^128
/-- The double below `2^127`, `2^127 - 2^74`, and the one below `-2^127`,
`-2^127 - 2^75`. -/
def below127d : BitVec 64 := 0x47DFFFFFFFFFFFFF
def belowNeg127d : BitVec 64 := 0xC7E0000000000001
/-- The double below `2^128`, `2^128 - 2^75`. -/
def below128d : BitVec 64 := 0x47EFFFFFFFFFFFFF
def two127f : BitVec 32 := 0x7F000000              -- 2^127
def negTwo127f : BitVec 32 := 0xFF000000           -- -2^127
def fltMax : BitVec 32 := 0x7F7FFFFF               -- 2^128 - 2^104
def two64f : BitVec 32 := 0x5F800000               -- 2^64

/-! ### From `__int128` (C17 6.3.1.4p2) -/

/-- To `double`: `2^64` is exact (not its low 64 bits, `0`); `-2^127`
(`INT128_MIN`) exact; `2^127 - 1` rounds to `2^127` and `2^128 - 1` to
`2^128` (no `double` between); ties to even: `2^64 + 2^11` is half way
between `2^64` and `2^64 + 2^12` and goes to `2^64`, `2^64 + 3·2^11` to
`2^64 + 2^13`; `2^127` is exact. -/
theorem fromInt128_double :
    wideIntToFlt .f64 (2 ^ 64) = .f64 two64d ∧
      wideIntToFlt .f64 (-2 ^ 127) = .f64 negTwo127d ∧
      wideIntToFlt .f64 (2 ^ 127 - 1) = .f64 two127d ∧
      wideIntToFlt .f64 (2 ^ 128 - 1) = .f64 two128d ∧
      wideIntToFlt .f64 (2 ^ 64 + 2 ^ 11) = .f64 two64d ∧
      wideIntToFlt .f64 (2 ^ 64 + 3 * 2 ^ 11) = .f64 two64p13d ∧
      wideIntToFlt .f64 (2 ^ 127) = .f64 two127d ∧
      wideIntToFlt .f64 (-1) = .f64 SemTestsFloat.negOne64 := by
  decide +kernel

/-- To `float`: `2^127 - 1` rounds to `2^127`, `-2^127` is exact, `2^64`
too; `FLT_MAX` (`2^128 - 2^104`) is exact, an unsigned value below the
midpoint `2^128 - 2^103` rounds to it, the midpoint itself goes to the
even `2^128`, which overflows to `+∞` (IEEE 754-2019 §7.4; defined, C17
5.2.4.2.2p5, F.1), and so does `2^128 - 1` (`UINT128_MAX`). -/
theorem fromInt128_float :
    wideIntToFlt .f32 (2 ^ 127 - 1) = .f32 two127f ∧
      wideIntToFlt .f32 (-2 ^ 127) = .f32 negTwo127f ∧
      wideIntToFlt .f32 (2 ^ 64) = .f32 two64f ∧
      wideIntToFlt .f32 (2 ^ 128 - 2 ^ 104) = .f32 fltMax ∧
      wideIntToFlt .f32 (2 ^ 128 - 2 ^ 103 - 1) = .f32 fltMax ∧
      wideIntToFlt .f32 (2 ^ 128 - 2 ^ 103) = .f32 SemTestsFloat.inf32 ∧
      wideIntToFlt .f32 (2 ^ 128 - 1) = .f32 SemTestsFloat.inf32 := by
  decide +kernel

/-- So `(double)x` for the `__int128` `x` with the value `2^64`, and
`(float)UINT128_MAX`, convert: to `2^64` and `+∞`. -/
theorem conv_fromInt128 (m : Mem) :
    Conv T P m .cast (.int .int128) (.float .double) (.int (2 ^ 64)) m (.f64 two64d) ∧
      Conv T P m .assign (.int .uint128) (.float .float) (.int (2 ^ 128 - 1)) m (.f32 SemTestsFloat.inf32) ∧
      Conv T P m .usualArith (.int .int128) (.float .double) (.int (-2 ^ 127)) m (.f64 negTwo127d) :=
  ⟨.wideToFlt (.inr (.inr rfl)) rfl (by decide) rfl rfl (by decide +kernel),
    .wideToFlt (.inr (.inl rfl)) rfl (by decide) rfl rfl (by decide +kernel),
    .wideToFlt (.inl rfl) rfl (by decide) rfl rfl (by decide +kernel)⟩

/-! ### To `__int128` (C17 6.3.1.4p1) -/

/-- Truncation toward zero in range, `none` (undefined) outside it and
for NaNs and infinities: `-2^127` is `INT128_MIN`, `2^127` is out of
range for `__int128` but not for `unsigned __int128`; the doubles next
to them are in range and out of it; `2^128` is out of range for
`unsigned __int128`, the double below it in; `(unsigned __int128)-0.9`
is `0` (the footnote's range `(-1, UINT128_MAX + 1)`), `-1.0` undefined. -/
theorem toInt128_boundaries :
    fltToInt T .int128 .f64 (.f64 negTwo127d) = some (-2 ^ 127) ∧
      fltToInt T .int128 .f64 (.f64 two127d) = none ∧
      fltToInt T .int128 .f64 (.f64 below127d) = some (2 ^ 127 - 2 ^ 74) ∧
      fltToInt T .int128 .f64 (.f64 belowNeg127d) = none ∧
      fltToInt T .uint128 .f64 (.f64 two127d) = some (2 ^ 127) ∧
      fltToInt T .uint128 .f64 (.f64 below128d) = some (2 ^ 128 - 2 ^ 75) ∧
      fltToInt T .uint128 .f64 (.f64 two128d) = none ∧
      fltToInt T .uint128 .f64 (.f64 SemTestsFloat.negPoint9) = some 0 ∧
      fltToInt T .uint128 .f64 (.f64 SemTestsFloat.negOne64) = none ∧
      fltToInt T .int128 .f64 (.f64 SemTestsFloat.two64) = some (2 ^ 64) ∧
      fltToInt T .int128 .f64 (.f64 SemTestsFloat.qnan64) = none ∧
      fltToInt T .uint128 .f64 (.f64 SemTestsFloat.qnan64) = none ∧
      fltToInt T .int128 .f64 (.f64 SemTestsFloat.inf64) = none ∧
      fltToInt T .int128 .f64 (.f64 SemTestsFloat.negInf64) = none ∧
      fltToInt T .uint128 .f64 (.f64 SemTestsFloat.inf64) = none := by
  decide +kernel

/-- From `float`: `-2.5f` truncates to `-2`, `2^127` is out of range for
`__int128` and in range for `unsigned __int128`, `-2^127` is
`INT128_MIN`; NaN and `+∞` undefined. -/
theorem toInt128_float_boundaries :
    fltToInt T .int128 .f32 (.f32 SemTestsFloat.negTwoPt5f) = some (-2) ∧
      fltToInt T .int128 .f32 (.f32 two127f) = none ∧
      fltToInt T .uint128 .f32 (.f32 two127f) = some (2 ^ 127) ∧
      fltToInt T .int128 .f32 (.f32 negTwo127f) = some (-2 ^ 127) ∧
      fltToInt T .int128 .f32 (.f32 SemTestsFloat.qnan32) = none ∧
      fltToInt T .uint128 .f32 (.f32 SemTestsFloat.inf32) = none := by
  decide +kernel

/-- So `(__int128)1.0` is `1` and `(unsigned __int128)0x1p127` is `2^127`. -/
theorem conv_toInt128 (m : Mem) :
    Conv T P m .cast (.float .double) (.int .int128) (.f64 SemTestsFloat.one64) m (.int 1) ∧
      Conv T P m .assign (.float .double) (.int .uint128) (.f64 two127d) m (.int (2 ^ 127)) :=
  ⟨.fltToWide (.inr rfl) rfl rfl rfl (by decide) (by decide +kernel),
    .fltToWide (.inl rfl) rfl rfl rfl (by decide) (by decide +kernel)⟩

/-- `(__int128)0x1p127` has no conversion: undefined (6.3.1.4p1). -/
theorem conv_toInt128_ub (m m' : Mem) (v : Val) :
    ¬ Conv T P m .cast (.float .double) (.int .int128) (.f64 two127d) m' v := by
  intro h
  cases h with
  | toBoolEnum hk hs hd => first | cases hd | (rcases hs with h | h <;> cases h) | (rcases hk with h | h <;> cases h)
  | fltToFlt _ _ _ hd => cases hd
  | fltToInt _ _ _ hd _ hw => cases hd; exact absurd hw (by decide)
  | fltToWide _ hs hf hd _ hr =>
    cases hs; cases hd
    rw [show fltFmt T .double = some .f64 from rfl] at hf; cases hf
    rw [show fltToInt T .int128 .f64 (.f64 two127d) = none by decide +kernel] at hr; cases hr
  | fltToCplx _ _ _ h | cplxToCplx _ h | cplxToFlt _ h | cplxToInt _ h | cplxToWide _ h => cases h

/-- `(unsigned __int128)-1.0f` and `(unsigned __int128)NAN` have no
conversion: undefined (6.3.1.4p1, 4p2). -/
theorem conv_toUInt128_neg_ub (m m' : Mem) (v : Val) :
    ¬ Conv T P m .cast (.float .float) (.int .uint128) (.f32 0xBF800000) m' v ∧
      ¬ Conv T P m .cast (.float .double) (.int .uint128) (.f64 SemTestsFloat.qnan64) m' v := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases h with
    | toBoolEnum hk hs hd => first | cases hd | (rcases hs with h | h <;> cases h) | (rcases hk with h | h <;> cases h)
    | fltToFlt _ _ _ hd => cases hd
    | fltToInt _ _ _ hd _ hw => cases hd; exact absurd hw (by decide)
    | fltToWide _ hs hf hd _ hr =>
      cases hs; cases hd
      rw [show fltFmt T .float = some .f32 from rfl] at hf; cases hf
      rw [show fltToInt T .uint128 .f32 (.f32 0xBF800000) = none by decide +kernel] at hr; cases hr
    | fltToCplx _ _ _ h | cplxToCplx _ h | cplxToFlt _ h | cplxToInt _ h | cplxToWide _ h => cases h
  · cases h with
    | toBoolEnum hk hs hd => first | cases hd | (rcases hs with h | h <;> cases h) | (rcases hk with h | h <;> cases h)
    | fltToFlt _ _ _ hd => cases hd
    | fltToInt _ _ _ hd _ hw => cases hd; exact absurd hw (by decide)
    | fltToWide _ hs hf hd _ hr =>
      cases hs; cases hd
      rw [show fltFmt T .double = some .f64 from rfl] at hf; cases hf
      rw [show fltToInt T .uint128 .f64 (.f64 SemTestsFloat.qnan64) = none by decide +kernel] at hr; cases hr
    | fltToCplx _ _ _ h | cplxToCplx _ h | cplxToFlt _ h | cplxToInt _ h | cplxToWide _ h => cases h

/-! ### Compound assignment -/

/-- 16 zero bytes, aligned to 16: the `__int128` `0`. -/
def xObj : Mem := mem1 (blk0 (fixTy (fxQ .int128)) 16 16 (.object true) .unit none false)

def zeros16 : List (BitVec 8) := List.replicate 16 0

theorem al16 : Mem.Aligned xObj (.blk 0 0 .whole) 16 := aligned_of _ _ _ 0 16 rfl (Nat.dvd_refl 16) (Nat.dvd_zero 16)

theorem load_x : xObj.Load (.int 16 true) 16 (.blk 0 0 .whole) 0 0 xObj (.int 0) :=
  .mk (.blk rfl rfl rfl (by decide) al16) rfl (.int (ints := zeros16) (exposeInts _ zeros16) rfl)

/-- Every `__int128` read of the object is that one. -/
theorem load_x_det {al b off m₁ x} (h : xObj.LoadV (.int 16 true) al (.blk 0 0 .whole) b off m₁ x) :
    b = 0 ∧ off = 0 ∧ m₁ = xObj ∧ x = .int 0 := by
  cases h with
  | wide _ _ _ hp _ =>
    cases hp with
    | mk hb _ _ hex =>
      obtain ⟨_, _, hu⟩ := hex
      simp only [xObj, mem1] at hb
      split at hb
      · cases hb; cases hu
      · cases hb
  | other _ h =>
  cases h with
  | mk hr hb hd =>
    cases hr with
    | blk hb₀ =>
      simp only [xObj, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
      have e : Mem.getBytes (blk0 (fixTy (fxQ .int128)) 16 16 (.object true) .unit none false) 0 (Chunk.int 16 true).size =
          zeros16.map .int := rfl
      rw [e] at hd
      cases hd with
      | int he hi =>
        have := exposeInts_det he; subst this
        rw [intBytes_ints] at hi; cases hi
        exact ⟨rfl, rfl, rfl, rfl⟩
      | indet _ _ he hi =>
        have := exposeInts_det he; subst this
        rw [intBytes_ints] at hi; cases hi

/-- `__int128 x = 0; x += 0x1p64;`: `0` converts to `+0.0`, the `double`
sum is `2^64`, and it converts back to the `__int128` `2^64`, which the
object then holds (beyond the low 64 bits). -/
theorem fcompound_int128_step :
    ∃ m', Red ctxA (.op (caN .add .double i128QT dQT) i128QT [.loc (.blk 0 0 .whole) [], .val (.f64 two64d) []]) xObj
      (.val (.int (2 ^ 64)) ([] ++ [] ++ [⟨false, 0, 0, 16, false, false, false, .plain⟩, ⟨true, 0, 0, 16, false, false, false, .plain⟩])) m' ∧
      ∃ m'', m'.Load (.int 16 true) 16 (.blk 0 0 .whole) 0 0 m'' (.int (2 ^ 64)) := by
  refine ⟨_, .fcompound (a := .f64 0) (z := .f64 two64d) rfl rfl (compoundNC_nil _ _) (.ofLoad load_x (by simp))
    (.wideToFlt (.inl rfl) rfl (by decide) rfl rfl (by decide +kernel)) rfl (.f64 rfl (by decide +kernel))
    (.fltToWide (.inl rfl) rfl rfl rfl (by decide) (by decide +kernel))
    (.mk (.blk rfl rfl rfl (by decide) al16) rfl (by writable_bytes) rfl) (noClash _), ?_⟩
  exact ⟨_, .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 16 rfl (Nat.dvd_refl 16) (Nat.dvd_zero 16))) rfl
    (.int (ints := [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])
      (exposeInts _ [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]) rfl)⟩

/-- `x += 0x1p127` with `x` at `0`: the `double` sum `2^127` is out of
the range of `__int128`, so converting it back is undefined
(6.3.1.4p1): the node is in the slice and has no step. -/
theorem fcompound_int128_range_ub :
    RedInSlice T #[] (.op (caN .add .double i128QT dQT) i128QT [.loc (.blk 0 0 .whole) [], .val (.f64 two127d) []]) ∧
      ¬ ∃ r' m', Red ctxA (.op (caN .add .double i128QT dQT) i128QT [.loc (.blk 0 0 .whole) [], .val (.f64 two127d) []])
        xObj r' m' := by
  refine ⟨⟨fun k hk => ?_, fcompound_int128_inSlice⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> rfl
  rintro ⟨_, _, h₀⟩
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _ h₀
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | fcompound _ hacc _ hl hc₁ hk ha hc₂ =>
    rw [show accessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lvx i128QT).ty = some (.int 16 true, 16) from rfl] at hacc; cases hacc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := load_x_det hl
    rw [show arithFltOf ctxA.L.target .double = some .f64 from rfl] at hk; cases hk
    cases hc₁ with
    | toBoolEnum hk hs hd => first | cases hd | (rcases hs with h | h <;> cases h) | (rcases hk with h | h <;> cases h)
    | intToFlt _ hs hw => cases hs; exact absurd hw (by decide)
    | wideToFlt _ hs _ hd hf hr =>
      cases hs; cases hd
      rw [show fltFmt ctxA.L.target .double = some .f64 from rfl] at hf; cases hf; subst hr
      rw [show wideIntToFlt .f64 0 = .f64 0 by decide +kernel] at ha
      have href : IEEEFloat.C.BinOp.ref .binary64 .add (0 : BitVec 64) two127d = two127d :=
        BitVec.eq_of_toNat_eq (by decide +kernel)
      cases ha with
      | f64 hop hp =>
        simp only [fltBinOp, Option.some.injEq] at hop; subst hop
        rw [SemTestsFloat.permitted_det (by decide +kernel) (by decide) (by rw [href]; decide +kernel), href] at hp
        subst hp
        cases hc₂ with
        | toBoolEnum hk hs hd => first | cases hd | (rcases hs with h | h <;> cases h) | (rcases hk with h | h <;> cases h)
        | fltToInt _ _ _ hd _ hw => cases hd; exact absurd hw (by decide)
        | fltToWide _ hs hf hd _ hr =>
          cases hs; cases hd
          rw [show fltFmt ctxA.L.target .double = some .f64 from rfl] at hf; cases hf
          rw [show fltToInt ctxA.L.target .int128 .f64 (.f64 two127d) = none by decide +kernel] at hr; cases hr
        | fltToFlt _ _ _ hd => cases hd
        | fltToCplx _ _ _ h | cplxToCplx _ h | cplxToFlt _ h | cplxToInt _ h | cplxToWide _ h => cases h
    | int _ _ hd => cases hd
    | fltToFlt _ hs => cases hs
    | fltToInt hk' => rcases hk' with h | h <;> cases h
    | fltToWide hk' => rcases hk' with h | h <;> cases h
    | intToCplx _ _ _ h | wideToCplx _ _ _ h | fltToCplx _ h | cplxToCplx _ h | cplxToFlt _ h | cplxToInt _ h | cplxToWide _ h => cases h

/-! ### The frontend -/

open Lean Elab Tactic in
/-- The conversion `f` returns, as its kind, source and result types. -/
def retConv (src : String) : Except String (ConvKind × CType × CType) :=
  match SemTestsFloatFrontend.parse src with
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
def expectConv (src : String) (k : ConvKind) (s d : CType) : TacticM Unit :=
  match retConv src with
  | .ok (k', s', d') => unless k' == k && s' == s && d' == d do throwError m!"unexpected conversion"
  | .error e => throwError m!"{e}"

/-- The frontend converts a `__int128` returned from a `double` function
by an `assign` conversion, a `double` returned from an `unsigned
__int128` one likewise, and `(__int128)d` by a `cast`: the kinds
`Conv.intToFlt` and `Conv.fltToInt` take. -/
theorem frontend_int128_conv : True := by
  run_tac do
    expectConv "double f(void) { __int128 x = 0; return x; }" .assign (.int .int128) (.float .double)
    expectConv "unsigned __int128 f(void) { double d = 1.0; return d; }" .assign (.float .double) (.int .uint128)
    expectConv "float f(void) { unsigned __int128 x = 0; return (float)x; }" .cast (.int .uint128) (.float .float)
    expectConv "__int128 f(void) { float d = 1.0f; return (__int128)d; }" .cast (.float .float) (.int .int128)
  trivial

open Lean Elab Tactic in
/-- The compound assignment of the first expression statement of `f`:
its kind, left operand's type, computation type and conversions. -/
def stmtCompound (src : String) : Except String (ArithKind × CType × CType × ConvKind × ConvKind) :=
  match SemTestsFloatFrontend.parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      match ss.toList.findSome? (fun | .expr e => some e | _ => none : Ast.Stmt → Option Ast.Expr) with
      | some e => match e.node with
        | .compoundAssign _ k l _ ct tc fc _ => .ok (k, l.ty.ty, ct.ty, tc, fc)
        | _ => .error "no compound assignment"
      | none => .error "no expression statement"
    | _ => .error "no function f with a block body"

/-- `__int128 x = 0; x += 0x1p64;`: the frontend computes in `double`,
converts `x` to it by `usualArith` and the sum back by `assign`, the
node `fcompound_int128_inSlice` has in the slice and
`fcompound_int128_step` steps. -/
theorem frontend_int128_compound : True := by
  run_tac do
    match stmtCompound "void f(void) { __int128 x = 0; x += 0x1p64; }" with
    | .ok (k, lt, ct, tc, fc) =>
      unless k == .double && lt == .int .int128 && ct == .float .double && tc == .usualArith && fc == .assign do
        throwError m!"unexpected compound assignment"
    | .error e => throwError m!"{e}"
  trivial

end VerifiedCC.C.SemTestsInt128Float
