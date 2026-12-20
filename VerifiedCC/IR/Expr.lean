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
  -- The floats slice (docs/design/FLOATS.md, section 9): the
  -- deterministic floating operations. Those that may produce a NaN of the
  -- implementation's choice (arithmetic, conversions between the formats)
  -- are instructions (`Instr.farith`, `Instr.fconv`), so that evaluation
  -- stays a function.
  /-- A floating constant, as its bit pattern (C11 6.4.4.2; the
  frontend's literal conversion). -/
  | fconst {f : C.FFmt} (b : BitVec f.bits) : Expr (.flt f)
  /-- Unary minus on a floating value (C11 6.5.3.3p3): the sign bit
  flipped, NaNs included (`C.fltNeg`). -/
  | fneg {f : C.FFmt} (a : Expr (.flt f)) : Expr (.flt f)
  /-- A floating comparison (C11 6.5.8p6, 6.5.9p3, F.3; `C.fltCmp`),
  yielding the C `int` 0 or 1. -/
  | fcmp {f : C.FFmt} (op : Cmp) (a b : Expr (.flt f)) : Expr .cint
  /-- The truth value of a floating value (C11 6.3.1.2: `a != 0`;
  `C.fltTruth`), as the C `int` 0 or 1. -/
  | ftruth {f : C.FFmt} (a : Expr (.flt f)) : Expr .cint
  /-- Integer to floating (C11 6.3.1.4p2; `C.intToFlt`): always defined. -/
  | itof {w : Bits} {s : Bool} {f : C.FFmt} (a : Expr (.int w s)) : Expr (.flt f)
  /-- Floating to integer (`C.fltToInt`): undefined for a NaN or an
  infinity (C11 6.3.1.4p1: it has no integral part that can be
  represented), and when the
  truncated value is out of the type's range (C11 6.3.1.4p1).
  Not for a conversion to `_Bool`, whose IR type `.int .b8 false` is
  `unsigned char`'s: that conversion is `ftruth` (C11 6.3.1.2p1, 0.5 and
  a NaN give 1), an `int`, narrowed by `conv` to `.int .b8 false`;
  lowering must choose it from the C type, not from the IR type. -/
  | ftoi {f : C.FFmt} {w : Bits} {s : Bool} (a : Expr (.flt f)) : Expr (.int w s)
  deriving Repr

/-- An expression of some type. -/
abbrev AExpr := Σ t : Sty, Expr t

end VerifiedCC.IR
