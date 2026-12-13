/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Expr
import VerifiedCC.C.Value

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

The scalar types' memory chunks, alignments and C types are here too
(`Sty.chunk`, `Sty.align`, `Sty.ctype`), so that every language over
`C.Mem` accesses memory as the C semantics does.

Owner: lane A.
-/

namespace VerifiedCC.IR

open VerifiedCC.C
open LeanCFrontend LeanCFrontend.Ast

/-! ### Scalar types and the C semantics -/

/-- The memory chunk an object of type `t` is accessed with (as
`C.chunkOf` gives it for the corresponding C type). -/
def Sty.chunk : Sty → Chunk
  | .int w s => .int w.bytes s
  | .ptr => .ptr

/-- The size of a value of type `t`, in bytes. -/
def Sty.size : Sty → Nat
  | .int w _ => w.bytes
  | .ptr => 8

/-- The natural alignment of type `t` (its size, as on every planned
target). -/
def Sty.align (t : Sty) : Nat := t.size

/-- The C type of a scalar type, for the C semantics' conversions to and
from ABI values (`C.ToAbi`, `C.OfAbi`): the target's signed or unsigned
integer kind of that width, or a pointer (whose pointee does not matter
to either conversion). -/
def Sty.ctype (T : Target) : Sty → CType
  | .int w true => .int (T.intN w.n)
  | .int w false => .int (T.uintN w.n)
  | .ptr => .pointer (.mk .void {} none)

/-- The C type of a function result: `void` for `none`. -/
def Sty.retCType (T : Target) : Option Sty → CType
  | some t => t.ctype T
  | none => .void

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

/-! ### Evaluation -/

/-- The values of a function's temporaries, by index. A temporary never
assigned holds an indeterminate value. -/
abbrev Temps := Nat → Val

/-- Assign `v` to temporary `i`. -/
def Temps.set (ts : Temps) (i : Nat) (v : Val) : Temps := fun j => if j = i then v else ts j

/-- The empty assignment: every temporary indeterminate. -/
def Temps.empty : Temps := fun _ => .undef

/-- What evaluating an expression needs: the blocks of the unit's symbols
(as the C semantics resolves them), the blocks of the current instances of
the function's slots, and the temporaries. -/
structure EvalCtx where
  sym : SymRef → Option BlockId
  slot : SlotId → Option BlockId
  temps : Temps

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
def Expr.eval (X : EvalCtx) : {t : Sty} → Expr t → Option Val
  | _, .temp x => some (X.temps x.idx)
  | _, .const (s := s) v => some (.int (constVal s v))
  | _, .bin (w := w) (s := s) op a b =>
      match asInt (a.eval X), asInt (b.eval X) with
      | some x, some y => (intArith op.op s w.n x y).map .int
      | _, _ => none
  | _, .shift (w := w) (s := s) op a n =>
      match asInt (a.eval X), asInt (n.eval X) with
      | some x, some y => (intArith op.op s w.n x y).map .int
      | _, _ => none
  | _, .un (w := w) (s := s) op a =>
      match asInt (a.eval X) with
      | some x => (intUnary op.op s w.n x).map .int
      | none => none
  | _, .cmp op a b =>
      match asInt (a.eval X), asInt (b.eval X) with
      | some x, some y => some (.int (if cmpNum op.op x y then 1 else 0))
      | _, _ => none
  | _, .lnot a =>
      match asInt (a.eval X) with
      | some x => some (.int (if x = 0 then 1 else 0))
      | none => none
  | _, .conv (w' := w') (s' := s') a =>
      match asInt (a.eval X) with
      | some x => some (.int (convTo w' s' x))
      | none => none
  | _, .sym g => (X.sym g).map fun b => .ptr (.blk b 0)
  | _, .slot s => (X.slot s).map fun b => .ptr (.blk b 0)
  | _, .null => some (.ptr (.addr 0))

/-- Evaluate a typed expression of some type. -/
def AExpr.eval (X : EvalCtx) (e : AExpr) : Option Val := e.2.eval X

/-- Evaluate a list of expressions (all must have a value). -/
def evalList (X : EvalCtx) : List AExpr → Option (List Val)
  | [] => some []
  | e :: es => match e.eval X, evalList X es with
    | some v, some vs => some (v :: vs)
    | _, _ => none

end VerifiedCC.IR
