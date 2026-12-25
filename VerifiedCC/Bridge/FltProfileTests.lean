/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.FlatTests
import AArch64Float.C.Permitted
import VerifiedCC.Backend.X64.RulesTests

/-!
# Tests of the profile's floating operations (docs/design/AARCH64.md, R7-i)

The flat semantics computes floating arithmetic and conversions between
the formats by the layout's profile (`Bridge.FlatProfile.flt`,
`IR.FltOps`), and the bridge asks only that each result be one the C view
permits (`IR.FltOps.OK`, a field of `FlatProfile.WF`). These tests use a
profile whose operations are not x86-64's, with x86-64's
(`IR.FltOps.x86_64`) as the control:

* **a default-NaN profile** (`dnOps`, a test fixture: the A64 operations
  of the `hardwarefloat` library with `FPCR.DN` set, so binary
  arithmetic and a conversion between different formats with a NaN
  result give the default NaN; a conversion to the same format is the
  identity, as x86-64's) is well formed (`dnOps_ok`, `dnProf_wf`), so
  the bridge's theorems cover it;
* **its results are the flat machine's** (`farith_dn_all`, `fconv_dn`):
  each of the four operators in both formats with a quiet NaN operand,
  and a narrowing and a widening of a quiet NaN, give the default NaN
  through `FAct.instr` under the profile and the operand's payload under
  x86-64's, so a residual `farithBits` or `fconvBits` in the flat step,
  for any operator or format, is caught;
* **and `Mx`'s** (`mx_fbin_dn`, `mx_fcvt_dn`): `Mx.exec`'s `fbin` and
  `fcvt` give the same results under each profile;
* **an ordinary result is the same** under both (`farith_dn_finite`).
-/

namespace VerifiedCC.Bridge.FltProfileTests

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Bridge VerifiedCC.Bridge.Flat
open VerifiedCC.Bridge.FlatTests
open VerifiedCC.Backend.X64

/-- Round to nearest, no flushing, default-NaN mode. -/
def dnEnv : AArch64Float.Env := { dn := true }

/-- The A64 floating operations in `dnEnv` (`fadd`, …, `fcvt`; a
conversion to the same format is no instruction, as x86-64's). A test
fixture, not AArch64's instance (F1's). -/
def dnOps : FltOps where
  arith op
    | .f32, a, b => AArch64Float.C.binEval dnEnv IEEEFloat.Format.binary32 op.cop a b
    | .f64, a, b => AArch64Float.C.binEval dnEnv IEEEFloat.Format.binary64 op.cop a b
  conv
    | .f32, .f32, a => a
    | .f64, .f64, a => a
    | .f32, .f64, a => AArch64Float.C.convertEval dnEnv IEEEFloat.Format.binary32 IEEEFloat.Format.binary64 a
    | .f64, .f32, a => AArch64Float.C.convertEval dnEnv IEEEFloat.Format.binary64 IEEEFloat.Format.binary32 a

/-- Its results are ones the C view permits (`AArch64Float.C.binEval_permitted`,
`convertEval_permitted`: whatever `DN`). -/
theorem dnOps_ok : dnOps.OK where
  arith op fm x y := by
    have hop : C.fltBinOp op.op = some op.cop := by cases op <;> rfl
    cases fm
    · exact .f32 hop (AArch64Float.C.binEval_permitted IEEEFloat.Format.binary32_wf dnEnv rfl
        (AArch64Float.C.noFlush_binary32 rfl) op.cop x y)
    · exact .f64 hop (AArch64Float.C.binEval_permitted IEEEFloat.Format.binary64_wf dnEnv rfl
        (AArch64Float.C.noFlush_binary64 rfl) op.cop x y)
  conv fm fm' x := by
    cases fm <;> cases fm'
    · exact .f32f32 (IEEEFloat.C.convertPermitted_self _)
    · exact .f32f64 (AArch64Float.C.convertEval_permitted IEEEFloat.Format.binary32_wf
        IEEEFloat.Format.binary64_wf (by decide) dnEnv rfl rfl rfl x)
    · exact .f64f32 (AArch64Float.C.convertEval_permitted IEEEFloat.Format.binary64_wf
        IEEEFloat.Format.binary32_wf (by decide) dnEnv rfl rfl rfl x)
    · exact .f64f64 (IEEEFloat.C.convertPermitted_self _)

/-- x86-64's profile with `dnOps`. -/
def dnProf : FlatProfile := { FlatProfile.x86_64 with flt := dnOps }

theorem dnProf_wf : dnProf.WF := ⟨by decide, by decide, dnOps_ok⟩

/-- `FlatTests.FL1` under `dnProf`. -/
def FLdn : FlatLayout := { FL1 with prof := dnProf }

/-- The flat machine's `x := a op b` in format `f`, under `FL`. -/
def farithAt (FL : FlatLayout) (f : C.FFmt) (op : FBin) (a b : BitVec f.bits) : Option (BitVec f.bits) :=
  (gAct.instr FL (fun _ => true) (fun _ => true) m1
    (.farith (⟨0⟩ : Temp (.flt f)) op (.fconst a) (.fconst b))).map (fun p => p.1.get (⟨0⟩ : Temp (.flt f)))

/-- The flat machine's `x := (f') a`, from format `f`, under `FL`. -/
def fconvAt (FL : FlatLayout) (f f' : C.FFmt) (a : BitVec f.bits) : Option (BitVec f'.bits) :=
  (gAct.instr FL (fun _ => true) (fun _ => true) m1
    (.fconv (⟨0⟩ : Temp (.flt f')) (.fconst (f := f) a))).map (fun p => p.1.get (⟨0⟩ : Temp (.flt f')))

/-- **A NaN operand gives the profile's NaN**: `qNaN(0x123) op 1.0`, for
each operator, in `float` and in `double`, is the default NaN under
`dnProf` and keeps the operand's payload under x86-64's (`addss`,
`subsd`, …). -/
theorem farith_dn_all :
    [FBin.add, .sub, .mul, .div].all (fun op =>
      farithAt FLdn .f32 op 0x7FC00123 0x3F800000 == some 0x7FC00000 &&
      farithAt FL1 .f32 op 0x7FC00123 0x3F800000 == some 0x7FC00123 &&
      farithAt FLdn .f64 op 0x7FF8000000000123 0x3FF0000000000000 == some 0x7FF8000000000000 &&
      farithAt FL1 .f64 op 0x7FF8000000000123 0x3FF0000000000000 == some 0x7FF8000000000123) = true := by
  decide +kernel

/-- **A conversion gives the profile's NaN**: narrowing the `double`
quiet NaN with payload `0x123 << 29`, and widening the `float` quiet NaN
with payload `0x123`, give the default NaN under `dnProf` and keep the
payload under x86-64's (`cvtsd2ss`, `cvtss2sd`); a conversion to the
same format keeps it under both. -/
theorem fconv_dn :
    fconvAt FLdn .f64 .f32 0x7FF8002460000000 = some 0x7FC00000 ∧
    fconvAt FL1 .f64 .f32 0x7FF8002460000000 = some 0x7FC00123 ∧
    fconvAt FLdn .f32 .f64 0x7FC00123 = some 0x7FF8000000000000 ∧
    fconvAt FL1 .f32 .f64 0x7FC00123 = some 0x7FF8002460000000 ∧
    fconvAt FLdn .f32 .f32 0x7FC00123 = some 0x7FC00123 := by decide +kernel

/-- `Mx`'s `fbin f op v2 v0 v1` from `v0 = a`, `v1 = b`, under `FL`: `v2`. -/
def mxFbin (FL : FlatLayout) (f : C.FFmt) (op : FBin) (a b : BitVec 64) : Option (BitVec 64) :=
  match Mx.exec [] FL (fun _ => false) (RulesTests.dummyAct (Mx.Regs.set (Mx.Regs.set (fun _ => 0) ⟨0⟩ a) ⟨1⟩ b))
      (fun _ => none) (.fbin f op ⟨2⟩ ⟨0⟩ ⟨1⟩) with
  | Mx.Res.ok (ρ, _) => some (ρ ⟨2⟩)
  | _ => none

/-- `Mx`'s `fcvt f f' v2 v0` from `v0 = a`, under `FL`: `v2`. -/
def mxFcvt (FL : FlatLayout) (f f' : C.FFmt) (a : BitVec 64) : Option (BitVec 64) :=
  match Mx.exec [] FL (fun _ => false) (RulesTests.dummyAct (Mx.Regs.set (fun _ => 0) ⟨0⟩ a))
      (fun _ => none) (.fcvt f f' ⟨2⟩ ⟨0⟩) with
  | Mx.Res.ok (ρ, _) => some (ρ ⟨2⟩)
  | _ => none

/-- **`Mx`'s `fbin` reads the profile**, as the flat machine does: for
each operator and format, the default NaN under `dnProf` and the
operand's payload under x86-64's (zero-extended to 64 bits). -/
theorem mx_fbin_dn :
    [FBin.add, .sub, .mul, .div].all (fun op =>
      mxFbin FLdn .f32 op 0x7FC00123 0x3F800000 == some 0x7FC00000 &&
      mxFbin FL1 .f32 op 0x7FC00123 0x3F800000 == some 0x7FC00123 &&
      mxFbin FLdn .f64 op 0x7FF8000000000123 0x3FF0000000000000 == some 0x7FF8000000000000 &&
      mxFbin FL1 .f64 op 0x7FF8000000000123 0x3FF0000000000000 == some 0x7FF8000000000123) = true := by
  decide +kernel

/-- **`Mx`'s `fcvt` reads the profile**, in both directions. -/
theorem mx_fcvt_dn :
    mxFcvt FLdn .f64 .f32 0x7FF8002460000000 = some 0x7FC00000 ∧
    mxFcvt FL1 .f64 .f32 0x7FF8002460000000 = some 0x7FC00123 ∧
    mxFcvt FLdn .f32 .f64 0x7FC00123 = some 0x7FF8000000000000 ∧
    mxFcvt FL1 .f32 .f64 0x7FC00123 = some 0x7FF8002460000000 := by decide +kernel

/-- `1.0 + 2.0` is `3.0` under both profiles. -/
theorem farith_dn_finite :
    (gAct.instr FLdn (fun _ => true) (fun _ => true) m1
      (.farith (⟨0⟩ : Temp (.flt .f64)) .add (.fconst 0x3FF0000000000000) (.fconst 0x4000000000000000))).map
      (fun p => p.1.get (⟨0⟩ : Temp (.flt .f64))) = some 0x4008000000000000 ∧
    (gAct.instr FL1 (fun _ => true) (fun _ => true) m1
      (.farith (⟨0⟩ : Temp (.flt .f64)) .add (.fconst 0x3FF0000000000000) (.fconst 0x4000000000000000))).map
      (fun p => p.1.get (⟨0⟩ : Temp (.flt .f64))) = some 0x4008000000000000 := by decide +kernel

end VerifiedCC.Bridge.FltProfileTests
