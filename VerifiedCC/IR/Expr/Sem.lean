/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Expr
import VerifiedCC.IR.Cfg.Sem

/-!
# Evaluation of `Expr` over the C semantics' values

`docs/design/COMPILER-ARCH.md`, *Lowering* (decision D2): the
target-neutral languages above the memory bridge (`Lc`, `Cfg` over block
memory) use the C semantics' values (`C.Val`) and memory (`C.Mem`)
unchanged, so the lowering and the linearisation relate equal values and
equal memories.

An expression is pure: it reads temporaries and names addresses, and
never touches memory. Its operators are the C semantics' operators at the
operand type, with the same undefined cases (`C.intArith`, `C.intUnary`:
signed overflow, division by zero, `INT_MIN / -1`, out-of-range shifts);
an operator whose operand is not an integer (an indeterminate value, a
pointer) has no value either. `Expr.eval` returns `none` exactly then,
and the instruction that evaluates the expression is undefined.

Evaluation is over the context and temporaries of `Cfg`'s instruction
rules (`Cfg.Ctx`, `Cfg.Temps`: a temporary is identified with its type,
one never assigned is indeterminate), so that `IR.instrSem`
(`IR/Instr/Sem.lean`) is the `Cfg.InstrSem` both `Lc` and `Cfg` run
on. Memory chunks are `Cfg.chunkOf`, as the C semantics' `C.chunkOf` of
the corresponding C type.

Owner: lane A.
-/

namespace VerifiedCC.IR

open VerifiedCC.C
open LeanCFrontend LeanCFrontend.Ast

/-! ### Scalar types and the C semantics -/

/-- The size of a value of type `t`, in bytes. (`Sty.size` is `size_t`,
`IR/Types.lean`.) -/
def Sty.bytes : Sty → Nat
  | .int w _ => w.bytes
  | .ptr => 8
  | .flt f => f.bytes

/-- The natural alignment of type `t` (its size, as on every planned
target). -/
def Sty.align (t : Sty) : Nat := t.bytes

/-- `v` is a value of the integer type `.int w s`. -/
def Sty.IntFits (w : Bits) (s : Bool) (v : Int) : Prop :=
  if s then FitsSigned w.n v else 0 ≤ v ∧ v < 2 ^ w.n

instance (w : Bits) (s : Bool) (v : Int) : Decidable (Sty.IntFits w s v) := by
  unfold Sty.IntFits; split <;> infer_instance

/-! ### Operators -/

/-- The C semantics' operator of a binary integer operator. -/
def IntBin.op : IntBin → ArithOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .rem => .rem
  | .and => .bitAnd | .or => .bitOr | .xor => .bitXor

def Shift.op : Shift → ArithOp
  | .shl => .shl | .shr => .shr

def IntUn.op : IntUn → UnaryArith
  | .neg => .neg | .not => .bitNot

def Cmp.op : Cmp → CmpOp
  | .eq => .eq | .ne => .ne | .lt => .lt | .le => .le | .gt => .gt | .ge => .ge

/-- The value of an integer constant of type `.int w s`: its bit pattern
read with the type's signedness (C11 6.2.6.2). -/
def constVal {w : Bits} (s : Bool) (v : BitVec w.n) : Int := if s then v.toInt else v.toNat

/-- Conversion of an integer to `.int w s` (C11 6.3.1.3: reduction modulo
`2 ^ N`, which the C semantics also fixes for the implementation-defined
signed case; `C.convInt` for every kind but `_Bool`). -/
def convTo (w : Bits) (s : Bool) (v : Int) : Int := if s then wrapS w.n v else wrapU w.n v

/-! ### The floating operations (the floats slice)

The C semantics' (`VerifiedCCSpec/C/Float.lean`) at the IR's types: the
integer type of a conversion is a width and a signedness, where the C
semantics has an integer kind (`C.intToFlt`, `C.fltToInt`), and a
floating operand must be a value of the expression's format. -/

/-- The value of a floating constant of format `f`: its bit pattern. -/
def fltVal : (f : FFmt) → BitVec f.bits → Val
  | .f32, b => .f32 b
  | .f64, b => .f64 b

/-- `v` is a value of format `f`. -/
def isFltOf : FFmt → Val → Bool
  | .f32, .f32 _ | .f64, .f64 _ => true
  | _, _ => false

/-- The floating arithmetic operator's C operator. -/
def FBin.op : FBin → ArithOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div

/-- An integer `v` of signedness `s` converted to format `f` (C11
6.3.1.4p2; `C.intToFlt`, of the integer kind with that signedness). -/
def intToFltS (s : Bool) : FFmt → Int → Val
  | .f32, v => .f32 (if s then (X86Float.C.Single.ofInt64 (.ofBitVec (BitVec.ofInt 64 v))).toBits
      else (X86Float.C.Single.ofUInt64 (.ofBitVec (BitVec.ofInt 64 v))).toBits)
  | .f64, v => .f64 (if s then (X86Float.C.Double.ofInt64 (.ofBitVec (BitVec.ofInt 64 v))).toBits
      else (X86Float.C.Double.ofUInt64 (.ofBitVec (BitVec.ofInt 64 v))).toBits)

/-- The smallest value of the integer type `.int w s`. -/
def Bits.min (w : Bits) (s : Bool) : Int := if s then -(2 ^ (w.n - 1) : Nat) else 0

/-- The largest value of the integer type `.int w s`. -/
def Bits.max (w : Bits) (s : Bool) : Nat := if s then 2 ^ (w.n - 1) - 1 else 2 ^ w.n - 1

/-- A floating value of format `f` converted to `.int w s` (C11
6.3.1.4p1; `C.fltToInt`): the value truncated toward zero if it is in the
type's range; `none` (undefined) otherwise, and for a NaN or an
infinity. -/
def fltToIntS (w : Bits) (s : Bool) : FFmt → Val → Option Int
  | .f32, .f32 a => IEEEFloat.Spec.toInt? IEEEFloat.Format.binary32 (w.min s) (w.max s) a
  | .f64, .f64 a => IEEEFloat.Spec.toInt? IEEEFloat.Format.binary64 (w.min s) (w.max s) a
  | _, _ => none

/-! ### Evaluation -/

/-- The integer an evaluated operand must be. -/
def asInt : Option Val → Option Int
  | some (.int v) => some v
  | _ => none

/-- Evaluate a pure expression. `none` is undefined behaviour of the
instruction that evaluates it: an operator's undefined case, or an operand
that is not an integer (an indeterminate value, C11 6.2.4p6, 6.3.2.1p2;
docs/C-SEMANTICS.md, *Uninitialised reads*), as in the C semantics, which
has no rule for such an operator; or a slot or symbol without a block
(which a well-formed program never has). A temporary is read as it is,
indeterminate or not: copying an indeterminate value is defined. -/
def Expr.eval (X : Cfg.Ctx) (ρ : Cfg.Temps) : {t : Sty} → Expr t → Option Val
  | t, .temp x => some (ρ ⟨t, x⟩)
  | _, .const (s := s) v => some (.int (constVal s v))
  | _, .bin (w := w) (s := s) op a b =>
      match asInt (a.eval X ρ), asInt (b.eval X ρ) with
      | some x, some y => (intArith op.op s w.n x y).map .int
      | _, _ => none
  | _, .shift (w := w) (s := s) op a n =>
      match asInt (a.eval X ρ), asInt (n.eval X ρ) with
      | some x, some y => (intArith op.op s w.n x y).map .int
      | _, _ => none
  | _, .un (w := w) (s := s) op a =>
      match asInt (a.eval X ρ) with
      | some x => (intUnary op.op s w.n x).map .int
      | none => none
  | _, .cmp op a b =>
      match asInt (a.eval X ρ), asInt (b.eval X ρ) with
      | some x, some y => some (.int (if cmpNum op.op x y then 1 else 0))
      | _, _ => none
  | _, .lnot a =>
      match asInt (a.eval X ρ) with
      | some x => some (.int (if x = 0 then 1 else 0))
      | none => none
  | _, .conv (w' := w') (s' := s') a =>
      match asInt (a.eval X ρ) with
      | some x => some (.int (convTo w' s' x))
      | none => none
  | _, .sym g => (X.sym g).map fun b => .ptr (.blk b 0 .whole)
  | _, .slot s => (X.slot s).map fun b => .ptr (.blk b 0 .whole)
  | _, .null => some (.ptr (.addr 0))
  | _, .fconst (f := f) b => some (fltVal f b)
  | _, .fneg (f := f) a => (a.eval X ρ).bind (fltNeg f)
  | _, .fcmp (f := f) op a b =>
      match a.eval X ρ, b.eval X ρ with
      | some x, some y => (fltCmp f op.op x y).map fun t => .int (if t then 1 else 0)
      | _, _ => none
  | _, .ftruth (f := f) a =>
      match a.eval X ρ with
      | some x => if isFltOf f x then (fltTruth x).map fun t => .int (if t then 1 else 0) else none
      | none => none
  | _, .itof (s := s) (f := f) a =>
      match asInt (a.eval X ρ) with
      | some x => some (intToFltS s f x)
      | none => none
  | _, .ftoi (f := f) (w := w) (s := s) a =>
      match a.eval X ρ with
      | some x => (fltToIntS w s f x).map .int
      | none => none

end VerifiedCC.IR
