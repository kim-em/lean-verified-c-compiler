/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Expr.Sem
import VerifiedCCSpec.C.Value

/-!
# Flat evaluation of expressions

The meaning of `IR.Expr` below the memory bridge (`docs/design/COMPILER-
ARCH.md`, *The memory bridge*): a temporary of type `t` holds a bit
vector of `t.width` bits (an integer's two's-complement pattern, a
pointer's address), and an expression evaluates to one. Shared by the
flat `Cfg` semantics (`IR/Cfg/Flat.lean`) and lane D's selection proof.

The integer operators are the C semantics' (`C.intArith`, `C.intUnary`,
`C.cmpNum`) on the values the bit vectors denote at the type's
signedness, so that the bridge relates the two evaluations value by
value: a C integer `v` of type `.int w s` is the bit vector
`BitVec.ofInt w.n v` (and `v` is that vector read at signedness `s`).
Where the C operator is undefined (signed overflow, division by zero,
`INT_MIN / -1`, out-of-range shifts), flat evaluation has no result
either: the flat semantics goes wrong there, exactly where the block
semantics does, and the machine (whose division faults and whose shifts
mask) refines it.

Symbol and slot addresses come from the caller (`sym`, `slot`): the flat
semantics resolves them through the layout and the current frame.

Owner: lane C.
-/

namespace VerifiedCC.IR

/-- The number of bits of a value of type `t` below the bridge. -/
@[reducible] def Sty.width : Sty → Nat
  | .int w _ => w.n
  | .ptr => 64
  | .flt f => f.bits

/-- The value a bit vector denotes at signedness `s`. -/
def ival {n : Nat} (s : Bool) (x : BitVec n) : Int := if s then x.toInt else x.toNat

/-- Flat temporaries: every temporary of type `t` holds `t.width` bits.
Temporaries are named by their type and index (`Temp t`). -/
abbrev FTemps := (t : Sty) → Nat → BitVec t.width

/-- Every temporary zero (the flat semantics' temporaries are never
indeterminate; the bridge relates any value to an indeterminate one). -/
def FTemps.zero : FTemps := fun _ _ => 0

def FTemps.get (env : FTemps) {t : Sty} (x : Temp t) : BitVec t.width := env t x.idx

def FTemps.set (env : FTemps) {t : Sty} (x : Temp t) (v : BitVec t.width) : FTemps :=
  fun t' i => if h : t' = t ∧ i = x.idx then h.1 ▸ v else env t' i

/-- A flat value with its type. -/
abbrev FVal := Σ t : Sty, BitVec t.width

/-- A C `int` 0 or 1. -/
def boolBits (b : Bool) : BitVec 32 := if b then 1 else 0

/-! ### Floating values below the bridge (the floats slice)

A floating temporary holds its value's bit pattern, which is what the C
semantics' value is (`C.Val.f32`, `C.Val.f64`): the deterministic
floating operations are the C semantics' on the value of the bits
(`fltVal`). -/

/-- The bit pattern of a value of format `f`. -/
def fltBits : (f : C.FFmt) → C.Val → Option (BitVec f.bits)
  | .f32, .f32 b => some b
  | .f64, .f64 b => some b
  | _, _ => none

/-- The C view's operator of a floating arithmetic operator. -/
def FBin.cop : FBin → IEEEFloat.C.BinOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div

/-- Floating arithmetic below the bridge: the x86 result (`addss`,
`addsd`, …, in the default environment), one of the results the C view
permits (`X86Float.C.BinOp.eval_permitted`). -/
def farithBits (op : FBin) : (f : C.FFmt) → BitVec f.bits → BitVec f.bits → BitVec f.bits
  | .f32, a, b => X86Float.C.BinOp.eval IEEEFloat.Format.binary32 op.cop a b
  | .f64, a, b => X86Float.C.BinOp.eval IEEEFloat.Format.binary64 op.cop a b

/-- A conversion between the floating formats below the bridge: the
identity to the same format (no instruction), else the x86 result
(`cvtss2sd`, `cvtsd2ss`). -/
def fconvBits : (f f' : C.FFmt) → BitVec f.bits → BitVec f'.bits
  | .f32, .f32, a => a
  | .f64, .f64, a => a
  | .f32, .f64, a => (X86Float.C.Single.toDouble (IEEEFloat.F32.ofBits a)).toBits
  | .f64, .f32, a => (X86Float.C.Double.toFloat (IEEEFloat.F64.ofBits a)).toBits

/-- The flat semantics' floating arithmetic and conversions between the
floating formats: the target's choice among the results the C view
permits (`FltOps.OK`). The layout's profile supplies them
(`Bridge.FlatProfile.flt`; docs/design/AARCH64.md, R7-i). Integer-to-
floating conversion is not among them. C17 6.3.1.4p2 lets an inexact
in-range conversion give either adjacent value, chosen in an
implementation-defined manner; the C semantics fixes the repository's
choice as a function (`C.intToFlt`, round to nearest), and `intToFltS`
computes that same choice. -/
structure FltOps where
  arith : FBin → (f : C.FFmt) → BitVec f.bits → BitVec f.bits → BitVec f.bits
  conv : (f f' : C.FFmt) → BitVec f.bits → BitVec f'.bits

/-- x86-64's: `farithBits` and `fconvBits`. -/
def FltOps.x86_64 : FltOps := ⟨farithBits, fconvBits⟩

/-- Each result is one the C view permits (`C.FltArith`, `C.FltConv`). -/
structure FltOps.OK (F : FltOps) : Prop where
  arith : ∀ (op : FBin) (fm : C.FFmt) (x y : BitVec fm.bits),
    C.FltArith fm op.op (fltVal fm x) (fltVal fm y) (fltVal fm (F.arith op fm x y))
  conv : ∀ (fm fm' : C.FFmt) (x : BitVec fm.bits), C.FltConv fm fm' (fltVal fm x) (fltVal fm' (F.conv fm fm' x))

/-- The x86 results are permitted (`X86Float.C.BinOp.eval_permitted`,
`convertEval_permitted`, `IEEEFloat.C.convertPermitted_self`). -/
theorem FltOps.x86_64_ok : FltOps.x86_64.OK where
  arith op fm x y := by
    have hop : C.fltBinOp op.op = some op.cop := by cases op <;> rfl
    cases fm
    · exact .f32 hop (X86Float.C.BinOp.eval_permitted IEEEFloat.Format.binary32_wf op.cop x y)
    · exact .f64 hop (X86Float.C.BinOp.eval_permitted IEEEFloat.Format.binary64_wf op.cop x y)
  conv fm fm' x := by
    cases fm <;> cases fm'
    · exact .f32f32 (IEEEFloat.C.convertPermitted_self _)
    · exact .f32f64 (X86Float.C.convertEval_permitted IEEEFloat.Format.binary32 _ IEEEFloat.Format.binary64_wf (by decide) x)
    · exact .f64f32 (X86Float.C.convertEval_permitted IEEEFloat.Format.binary64 _ IEEEFloat.Format.binary32_wf (by decide) x)
    · exact .f64f64 (IEEEFloat.C.convertPermitted_self _)

/-- Flat evaluation. `none`: the C operator is undefined, or a symbol or
slot has no address. -/
def Expr.feval (sym : SymRef → Option Nat) (slot : SlotId → Option Nat) (env : FTemps) :
    {t : Sty} → Expr t → Option (BitVec t.width)
  | _, .temp x => some (env.get x)
  | _, .const v => some v
  | _, @Expr.bin w s op a b => do
      let x ← a.feval sym slot env
      let y ← b.feval sym slot env
      let r ← C.intArith op.op s w.n (ival s x) (ival s y)
      pure (BitVec.ofInt w.n r)
  | _, @Expr.shift w _ s s' op a n => do
      let x ← a.feval sym slot env
      let y ← n.feval sym slot env
      let r ← C.intArith op.op s w.n (ival s x) (ival s' y)
      pure (BitVec.ofInt w.n r)
  | _, @Expr.un w s op a => do
      let x ← a.feval sym slot env
      let r ← C.intUnary op.op s w.n (ival s x)
      pure (BitVec.ofInt w.n r)
  | _, @Expr.cmp _ s op a b => do
      let x ← a.feval sym slot env
      let y ← b.feval sym slot env
      pure (boolBits (C.cmpNum op.op (ival s x) (ival s y)))
  | _, @Expr.lnot _ s a => do
      let x ← a.feval sym slot env
      pure (boolBits (ival s x == 0))
  | _, @Expr.conv _ w' s _ a => do
      let x ← a.feval sym slot env
      pure (BitVec.ofInt w'.n (ival s x))
  | _, .sym g => (sym g).map (BitVec.ofNat 64)
  | _, .slot s => (slot s).map (BitVec.ofNat 64)
  | _, .null => some 0
  | _, .fconst b => some b
  | _, @Expr.fneg f a => do
      let x ← a.feval sym slot env
      fltBits f (← C.fltNeg f (fltVal f x))
  | _, @Expr.fcmp f op a b => do
      let x ← a.feval sym slot env
      let y ← b.feval sym slot env
      pure (boolBits (← C.fltCmp f op.op (fltVal f x) (fltVal f y)))
  | _, @Expr.ftruth f a => do
      let x ← a.feval sym slot env
      pure (boolBits (← C.fltTruth (fltVal f x)))
  | _, @Expr.itof _ s f a => do
      let x ← a.feval sym slot env
      fltBits f (intToFltS s f (ival s x))
  | _, @Expr.ftoi f w s a => do
      let x ← a.feval sym slot env
      let r ← fltToIntS w s f (fltVal f x)
      pure (BitVec.ofInt w.n r)

/-- Evaluate a list of expressions of any types. -/
def Expr.fevalList (sym : SymRef → Option Nat) (slot : SlotId → Option Nat) (env : FTemps) :
    List AExpr → Option (List FVal)
  | [] => some []
  | ⟨t, e⟩ :: es => do
      let v ← e.feval sym slot env
      let vs ← Expr.fevalList sym slot env es
      pure (⟨t, v⟩ :: vs)

end VerifiedCC.IR
