/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Types

/-!
# Pure expressions of the target-neutral intermediate languages

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`). `Expr t` is an
expression of scalar type `t`; the index makes ill-typed expressions
unrepresentable. Expressions read temporaries and name addresses; they
never touch memory. Everything that reads or writes memory, or that the
memory model must observe (loads, stores, pointer arithmetic and
comparison, pointer–integer conversions, the truth value of a pointer),
is an instruction, because in the C memory model each of these can be
undefined or can change the memory state (exposure, placement
constraints, ambiguity picks; docs/C-SEMANTICS.md, *Memory*).

The integer operators are the C semantics' (`C.intArith`, `C.intUnary`,
`C.convInt`) at the operand type, including their undefined cases
(signed overflow, division by zero, out-of-range shifts), so that the
lowering from C changes no value and later optimisations may rely on
the undefined cases. A wrapping variant is added when an optimisation
first needs one.

Owner: lane A. The semantics of `Expr` over C values (`Expr.eval`) is
lane A's (`IR/Expr/Sem.lean`), over flat values lane C's.
-/

namespace VerifiedCC.IR

/-- Binary integer operators; both operands and the result have one
integer type. Signedness comes from the type. -/
inductive IntBin where
  | add | sub | mul | div | rem | and | or | xor
  deriving DecidableEq, Repr

/-- Shifts: the left operand's type is the result's; the count has its
own integer type (C11 6.5.7p3: each operand is promoted separately). -/
inductive Shift where
  | shl | shr
  deriving DecidableEq, Repr

/-- Unary integer operators. -/
inductive IntUn where
  | neg | not
  deriving DecidableEq, Repr

/-- Comparisons, yielding the C `int` 0 or 1. -/
inductive Cmp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

/-- Pure expressions of type `t`. -/
inductive Expr : Sty → Type where
  | temp {t : Sty} (x : Temp t) : Expr t
  /-- An integer constant, as the bit pattern of its type (so it is
  representable by construction). -/
  | const {w : Bits} {s : Bool} (v : BitVec w.n) : Expr (.int w s)
  | bin {w : Bits} {s : Bool} (op : IntBin) (a b : Expr (.int w s)) : Expr (.int w s)
  | shift {w w' : Bits} {s s' : Bool} (op : Shift) (a : Expr (.int w s)) (n : Expr (.int w' s')) :
      Expr (.int w s)
  | un {w : Bits} {s : Bool} (op : IntUn) (a : Expr (.int w s)) : Expr (.int w s)
  | cmp {w : Bits} {s : Bool} (op : Cmp) (a b : Expr (.int w s)) : Expr .cint
  /-- `!a`, on an integer: 1 if `a` is 0, else 0. -/
  | lnot {w : Bits} {s : Bool} (a : Expr (.int w s)) : Expr .cint
  /-- Integer conversion (C11 6.3.1.3, the C semantics' `convInt`). -/
  | conv {w w' : Bits} {s s' : Bool} (a : Expr (.int w s)) : Expr (.int w' s')
  /-- The address of a symbol: its block at offset 0. -/
  | sym (g : SymRef) : Expr .ptr
  /-- The address of the current instance of a stack slot of the
  function. -/
  | slot (s : SlotId) : Expr .ptr
  /-- The null pointer. -/
  | null : Expr .ptr
  deriving Repr

/-- An expression of some type. -/
abbrev AExpr := Σ t : Sty, Expr t

end VerifiedCC.IR
