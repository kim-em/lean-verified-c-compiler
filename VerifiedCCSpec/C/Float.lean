/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem
import LeanCFrontend.Ast.Program
import X86Float.C.Basic
import X86Float.C.Permitted

/-!
# Floating point: the C view of `float` and `double`

Every operation on a `float` or `double` value is `lean-hardware-float`'s
C view of it (PLAN.md, *The source semantics*: "every `float`/`double`
operation is `lean-x86-float`'s C view of it"; docs/C-SEMANTICS.md,
*Floating point*). This module states, once, what the C semantics and
the intermediate languages both use:

* the two formats (`FFmt`), and the format of a floating type on the
  target (`fltFmt`, from the frontend's `Target.floatFormat`);
* the operations that may produce a NaN, as **relations**: `+ - * /`
  (`FltArith`) and the conversions between the formats (`FltConv`). Each
  relates the operands to every result the C view permits
  (`X86Float.C.Single.BinPermitted`, `Double.BinPermitted`,
  `ConvertPermitted`): a non-NaN result is the correctly rounded one in
  the default environment, a NaN result any quiet NaN (any sign and
  payload), and anything at all if an operand is a signalling NaN (C11
  F.2.1, the C view's reading, confirmed in lean-hardware-float#47). The
  choice is made at the producing operation; the value is then data,
  preserved bit for bit (PLAN.md, *Nondeterminism*);
* the deterministic operations: negation (exact, a sign flip, signalling
  NaNs included: IEEE 754-2019 §5.5.1), the comparisons, the truth value,
  and the conversions from and to the integer types.

Overflow, division by zero and the invalid operations have the IEEE 754
results (C11 F.3, adopted as the dialect's own rules: the dialect does
not claim Annex F, docs/PROFILE.md), so none of them is undefined. A
conversion to an integer type other than `_Bool` whose value is out of
range, a NaN or an infinity, is undefined (C11 6.3.1.4p1: a NaN or an
infinity has no integral part that can be represented): `fltToInt` is
`none` there. Conversion to `_Bool` compares with zero instead (6.3.1.2,
`Conv.toBool`): a NaN or an infinity is `1`.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-! ### Formats -/

/-- The format of the floating type `k` on the target: `none` for a
format the dialect has no values of (`long double`'s on the default
target, x87 extended, or binary128 on AArch64). -/
def fltFmt (T : Target) (k : FloatKind) : Option FFmt :=
  match T.floatFormat k with
  | .binary32 => some .f32
  | .binary64 => some .f64
  | _ => none

/-- The format of a floating type's ABI value (the floats slice, the
ABI): its format, for `float` and `double` (class SSE, psABI §3.2.3);
none for `long double`, by the slice's policy (PLAN.md: `long double`
is out of scope), whatever its format: on the default target it is of
class X87 (an argument in memory, a result in `%st(0)`), and on a target
where it has the format of a `double` (`x86_64_linux_ldbl64`, GCC's
`-mlong-double-64`, which passes it as SSE) it is still excluded, a
distinct type (C17 6.2.5p10) the slice does not take. The C side (`ToAbi`, `OfAbi`, `noAbiTy`) and the
ABI shapes (`C.tyShape`) both use it. -/
def abiFmt (T : Target) : FloatKind → Option FFmt
  | .longDouble => none
  | k => fltFmt T k

/-- A floating type (`float`, `double`, `long double`) or a complex type
(`float _Complex`, ...). An atomic floating type is one too: its values
are its base's (docs/C-SEMANTICS.md, *Atomics*). -/
def isFltTy : CType → Bool
  | .float _ => true
  | .complex _ => true
  | .atomic b _ _ => isFltTy b
  | _ => false

/-- The temporary exclusion of floating types without an ABI format
(`abiFmt`): `long double`, excluded by the slice's policy (PLAN.md) on
every target (on the default one it is of class X87, psABI §3.2.3, and
the intake refuses its values, `Slice`). It concerns floating types only:
`false` for any other type, which says nothing of whether that type has
an ABI value (`ToAbi`, `OfAbi` decide that). The calls and returns
that pass one to or from the environment are outside the domain
(`FltCallOut`, `Step.retOutUB`; a call in, through `DefCovered`). The
complex types are excluded the same way for now (docs/C-SEMANTICS.md,
*Complex types*: the SysV classes of `float _Complex` and `double
_Complex` come later). -/
def noAbiTy (T : Target) : CType → Bool
  | .float k => (abiFmt T k).isNone
  | .complex _ => true
  -- Atomics: an atomic type is passed as its base (`CType.nonAtomic`).
  | .atomic b _ _ => noAbiTy T b
  | _ => false

/-- The format of a floating arithmetic kind (`none` for an integer one). -/
def arithFltOf (T : Target) : ArithKind → Option FFmt
  | .float => fltFmt T .float
  | .double => fltFmt T .double
  | _ => none

/-- The format of a floating comparison kind (`none` otherwise). -/
def cmpFltOf (T : Target) : CmpKind → Option FFmt
  | .float => fltFmt T .float
  | .double => fltFmt T .double
  | _ => none

/-- A floating constant (the frontend's bit pattern, C11 6.4.4.2, its
value converted by the frontend's literal conversion) as a value of the
format: `none` for a bit pattern of another format, which the frontend
does not give a constant of the format's type. -/
def fltConst : FFmt → FloatBits → Option Val
  | .f32, .binary32 b => some (.f32 b)
  | .f64, .binary64 b => some (.f64 b)
  | _, _ => none

/-! ### Arithmetic -/

/-- The C view's binary operation for an arithmetic operator: `+ - * /`
(C11 6.5.5, 6.5.6). The others have no floating form (constraints of
6.5.5p2, 6.5.7p2, 6.5.10–6.5.12). -/
def fltBinOp : ArithOp → Option IEEEFloat.C.BinOp
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .div => some .div
  | _ => none

/-- Floating arithmetic in format `f` (C11 6.5.5, 6.5.6, F.3): `r` is a
result the C view permits for `a op b`. Never undefined: division by
zero, overflow and invalid operations have their IEEE 754 results (F.3,
replacing the undefined behaviour of 6.5p5 and 6.5.5p5 for floating
operands, docs/C-SEMANTICS.md). The relation is never empty for operands
of the format: the x86 result is permitted (`X86Float.C.Double.x86_permitted`). -/
inductive FltArith : FFmt → ArithOp → Val → Val → Val → Prop
  | f32 {o op a b r} : fltBinOp o = some op → X86Float.C.Single.BinPermitted op (.ofBits a) (.ofBits b) (.ofBits r) →
      FltArith .f32 o (.f32 a) (.f32 b) (.f32 r)
  | f64 {o op a b r} : fltBinOp o = some op → X86Float.C.Double.BinPermitted op (.ofBits a) (.ofBits b) (.ofBits r) →
      FltArith .f64 o (.f64 a) (.f64 b) (.f64 r)

/-- Unary minus on a floating value (C11 6.5.3.3p3): the sign bit
flipped, NaNs included (IEEE 754-2019 §5.5.1 `negate`; the C view permits
exactly this result, `IEEEFloat.C.UnOp.permitted_neg_iff`). Never `0 - x`,
which is `+0` at `x = +0`. -/
def fltNeg : FFmt → Val → Option Val
  | .f32, .f32 a => some (.f32 (X86Float.C.Single.neg (.ofBits a)).toBits)
  | .f64, .f64 a => some (.f64 (X86Float.C.Double.neg (.ofBits a)).toBits)
  | _, _ => none

/-! ### Comparisons and truth values -/

/-- A comparison of floating values (C11 6.5.8p6, 6.5.9p3; F.3 and IEEE
754-2019 §5.11): every ordered comparison with a NaN is false, `!=` with
a NaN is true, and `-0.0 == +0.0`. -/
def fltCmp : FFmt → CmpOp → Val → Val → Option Bool
  | .f32, o, .f32 a, .f32 b => some <| match o with
    | .eq => X86Float.C.Single.eq (.ofBits a) (.ofBits b)
    | .ne => X86Float.C.Single.ne (.ofBits a) (.ofBits b)
    | .lt => X86Float.C.Single.lt (.ofBits a) (.ofBits b)
    | .gt => X86Float.C.Single.gt (.ofBits a) (.ofBits b)
    | .le => X86Float.C.Single.le (.ofBits a) (.ofBits b)
    | .ge => X86Float.C.Single.ge (.ofBits a) (.ofBits b)
  | .f64, o, .f64 a, .f64 b => some <| match o with
    | .eq => X86Float.C.Double.eq (.ofBits a) (.ofBits b)
    | .ne => X86Float.C.Double.ne (.ofBits a) (.ofBits b)
    | .lt => X86Float.C.Double.lt (.ofBits a) (.ofBits b)
    | .gt => X86Float.C.Double.gt (.ofBits a) (.ofBits b)
    | .le => X86Float.C.Double.le (.ofBits a) (.ofBits b)
    | .ge => X86Float.C.Double.ge (.ofBits a) (.ofBits b)
  | _, _, _, _ => none

/-- The truth value of a floating value (C11 6.3.1.2, 6.8.4.1p2: whether
it compares unequal to 0): a NaN is true, `-0.0` is false. -/
def fltTruth : Val → Option Bool
  | .f32 a => some (X86Float.C.Single.ne (.ofBits a) (.ofBits 0))
  | .f64 a => some (X86Float.C.Double.ne (.ofBits a) (.ofBits 0))
  | _ => none

/-! ### Conversions (C11 6.3.1.4, 6.3.1.5) -/

/-- An integer value `v` of type `k` converted to the format (C11
6.3.1.4p2): exact when representable, otherwise rounded to nearest, ties
to even (F.3; the implementation-defined choice of 6.3.1.4p2,
docs/PROFILE.md). Every integer of at most 64 bits is in range, so the
conversion is always defined. -/
def intToFlt (T : Target) (k : IntKind) : FFmt → Int → Val
  | .f32, v => .f32 (if T.isSigned k then (X86Float.C.Single.ofInt64 (.ofBitVec (BitVec.ofInt 64 v))).toBits
      else (X86Float.C.Single.ofUInt64 (.ofBitVec (BitVec.ofInt 64 v))).toBits)
  | .f64, v => .f64 (if T.isSigned k then (X86Float.C.Double.ofInt64 (.ofBitVec (BitVec.ofInt 64 v))).toBits
      else (X86Float.C.Double.ofUInt64 (.ofBitVec (BitVec.ofInt 64 v))).toBits)

/-- A floating value converted to the integer type `k` (C11 6.3.1.4p1):
the value truncated toward zero, if that is in the type's range; `none`
(undefined) otherwise, and for a NaN or an infinity (C11 6.3.1.4p1:
neither has an integral part that can be represented). Ordinary C, not Annex F's
unspecified value (F.4; docs/PROFILE.md, *Out-of-range float→integer
conversion*). The range is the type's: `(unsigned)-0.5` is `0`, defined
(6.3.1.4p1's footnote: the range of portable values is `(-1,
Utype_MAX + 1)`), and `(signed char)300.0` is undefined. -/
def fltToInt (T : Target) (k : IntKind) : FFmt → Val → Option Int
  | .f32, .f32 a => IEEEFloat.Spec.toInt? IEEEFloat.Format.binary32 (T.intMin k) (T.intMax k) a
  | .f64, .f64 a => IEEEFloat.Spec.toInt? IEEEFloat.Format.binary64 (T.intMin k) (T.intMax k) a
  | _, _ => none

/-- A conversion between the floating formats (C11 6.3.1.5): `r` is a
result the C view permits (`ConvertPermitted`). To the same format it is
the identity, bit for bit (6.5.4; IEEE 754-2019 §5.5.1 `copy`); `float`
to `double` is exact for numbers; `double` to `float` rounds to nearest
and overflows to an infinity (F.3, replacing the undefined behaviour of
6.3.1.5p1 for values out of range). A NaN gives any quiet NaN, a
signalling NaN anything (F.2.1). -/
inductive FltConv : FFmt → FFmt → Val → Val → Prop
  | f32f32 {a r} : IEEEFloat.C.ConvertPermitted IEEEFloat.Format.binary32 IEEEFloat.Format.binary32 a r →
      FltConv .f32 .f32 (.f32 a) (.f32 r)
  | f32f64 {a r} : X86Float.C.Single.ToDoublePermitted (.ofBits a) (.ofBits r) → FltConv .f32 .f64 (.f32 a) (.f64 r)
  | f64f32 {a r} : X86Float.C.Double.ToFloatPermitted (.ofBits a) (.ofBits r) → FltConv .f64 .f32 (.f64 a) (.f32 r)
  | f64f64 {a r} : IEEEFloat.C.ConvertPermitted IEEEFloat.Format.binary64 IEEEFloat.Format.binary64 a r →
      FltConv .f64 .f64 (.f64 a) (.f64 r)

end VerifiedCC.C
