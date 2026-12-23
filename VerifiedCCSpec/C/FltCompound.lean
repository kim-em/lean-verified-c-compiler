/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Value

/-!
# Floating compound assignment and `++`/`--`: the helper definitions

The definitions `Red.fcompound` and `Red.fincDec` use (docs/C-SEMANTICS.md,
*Floating compound assignment and `++`/`--`*): the constant `1` of each
format, and the nodes of the slice whose computation type is floating.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- `1.0` in the format (`0x3F800000`, `0x3FF0000000000000`): the
operand `++E` and `--E` add or subtract (C11 6.5.3.1p2: `++E` is
`E += 1`, and the usual arithmetic conversions make the `int` `1` the
floating `1.0` of the operand's type, exactly, 6.3.1.4p2). -/
def fltOne : FFmt → Val
  | .f32 => .f32 0x3F800000
  | .f64 => .f64 0x3FF0000000000000

/-- The conversion of a floating result back to `l`'s type `lt`: the
node's `fc`, except that to `_Bool` it is `toBool` (C11 6.3.1.2: a
comparison with 0). The frontend tags the conversion back of
`_Bool b; b += 0.5` `assign`, which for a floating value to `_Bool`
means that comparison (6.5.16.2p3 with 6.5.16.1p2), and the semantics
has it only as `toBool` (`Conv.fltToInt` excludes `_Bool`). -/
def fltBack (fc : ConvKind) : CType → ConvKind
  | .int .bool => .toBool
  | _ => fc

/-- A compound assignment `l op= r` of the slice with a floating
computation type `ct` (C11 6.5.16.2): `op` is `+ - * /` (p2: the others
need integer operands), the kind is the format of `ct`, and both
conversions, `tc` of `l`'s value to `ct` and `fltBack fc lt` of the
result back to `l`'s type `lt`, are conversions of the slice. So
`__int128 x; x += 1.0` is in the semantics' slice, through
`Conv.wideToFlt` and `Conv.fltToWide` (`fcompound_int128_inSlice`); the
compiler's intake still refuses `__int128` (`slice.type`). -/
def FltCompoundInSlice (T : Target) (es : Array EnumInfo) (o : ArithOp) (k : ArithKind) (lt ct : CType) (tc fc : ConvKind) : Prop :=
  (fltBinOp o).isSome ∧ (∃ fk f, ct = .float fk ∧ fltFmt T fk = some f ∧ arithFltOf T k = some f) ∧
    ConvInSlice T es tc lt ct ∧ ConvInSlice T es (fltBack fc lt) ct lt

/-- `++`/`--` of the slice on a floating lvalue of type `lt`: the
computation type is `lt` itself (the usual arithmetic conversions of a
floating type and `int`, 6.3.1.8p1), in its format. -/
def FltIncDecInSlice (T : Target) (k : ArithKind) (lt ct : CType) : Prop :=
  ∃ fk f, lt = .float fk ∧ ct = lt ∧ fltFmt T fk = some f ∧ arithFltOf T k = some f

end VerifiedCC.C
