/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.Mem
import LeanCFrontend.Ast.Program

/-!
# Types, integer arithmetic, conversions and ABI values

The pieces of the C semantics that depend on types: the scalar types of
the first slice (the integer types and pointers), their sizes, alignments
and memory chunks (from the frontend's `Target` record, never recomputed
here: lean-c-frontend `docs/INTERFACE.md`), the integer operators with
their undefined cases, the conversions of C11 6.3, and the translation of
values to and from the ABI-level values that cross the boundary with the
environment (`docs/C-SEMANTICS.md`, *Values*, *Integers*, *Conversions*,
*Events*).
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-! ### Scalar types -/

/-- The size in bytes of a scalar type of the slice. -/
def scalarSize (T : Target) : CType → Option Nat
  | .int k => some (T.intLayout k).size
  | .pointer _ => some T.pointer.size
  | _ => none

/-- The alignment in bytes of a scalar type of the slice. -/
def scalarAlign (T : Target) : CType → Option Nat
  | .int k => some (T.intLayout k).align
  | .pointer _ => some T.pointer.align
  | _ => none

/-- The size in bytes of an object type of the slice: a scalar, or a
one-dimensional array of a fixed number of scalars (C11 6.2.5p20: `n`
contiguous elements). -/
def sizeOf (T : Target) : CType → Option Nat
  | .array (.mk t _ _) (.fixed n) => (scalarSize T t).map (n * ·)
  | t => scalarSize T t

/-- The alignment of an object type of the slice (an array's is its
element type's). -/
def alignOf (T : Target) : CType → Option Nat
  | .array (.mk t _ _) (.fixed _) => scalarAlign T t
  | t => scalarAlign T t

/-- The memory chunk an object of this type is accessed with. -/
def chunkOf (T : Target) : CType → Option Chunk
  | .int .bool => some .bool
  | .int k => some (.int (T.intLayout k).size (T.isSigned k))
  | .pointer _ => some .ptr
  | _ => none

/-- `v` is a value of the integer type `k` (C11 6.2.5, 6.2.6.2). -/
def InRange (T : Target) (k : IntKind) (v : Int) : Prop := T.intMin k ≤ v ∧ v ≤ (T.intMax k : Int)

instance (T : Target) (k : IntKind) (v : Int) : Decidable (InRange T k v) := by
  unfold InRange; infer_instance

/-! ### Integer arithmetic

`ArithKind.signed w` and `.unsigned w` are the frontend's: the operation
is performed in that type, the operands already converted to it. `none`
means the operation is undefined. -/

/-- `x` fits a signed type of width `w`. -/
def FitsSigned (w : Nat) (x : Int) : Prop := -(2 ^ (w - 1) : Int) ≤ x ∧ x < 2 ^ (w - 1)

instance (w : Nat) (x : Int) : Decidable (FitsSigned w x) := by unfold FitsSigned; infer_instance

/-- Reduction modulo `2 ^ w` (C11 6.2.5p9: unsigned arithmetic cannot
overflow). -/
def wrapU (w : Nat) (x : Int) : Int := x % (2 ^ w : Int)

/-- The two's-complement reading of `x` modulo `2 ^ w`. -/
def wrapS (w : Nat) (x : Int) : Int := (BitVec.ofInt w x).toInt

/-- A signed result: defined only if representable (C11 6.5p5: an
exceptional condition, a result not in the range of representable
values, is undefined). -/
def checkS (w : Nat) (x : Int) : Option Int := if FitsSigned w x then some x else none

/-- The integer operators, in arithmetic `signed w` (`signed = true`) or
`unsigned w`. For shifts `b` is the right operand, of its own promoted
type. Undefined cases:
* signed overflow of `+`, `-`, `*` (C11 6.5p5);
* division or remainder by zero (6.5.5p5);
* a signed quotient that is not representable (`INT_MIN / -1`), which
  makes `%` undefined too (6.5.5p6);
* a shift by a negative amount or by at least the width (6.5.7p3);
* a left shift of a negative signed value, or one whose result is not
  representable (6.5.7p4).
Signed division truncates toward zero (6.5.5p6). A right shift of a
negative signed value is implementation-defined (6.5.7p5); the semantics
fixes an arithmetic shift (docs/C-SEMANTICS.md,
*Implementation-defined behaviour*). Bitwise operators act on the
two's-complement representation (6.2.6.2p2; every C23 integer type is
two's complement, and every type of the target is). -/
def intArith (op : ArithOp) (signed : Bool) (w : Nat) (a b : Int) : Option Int :=
  let bit (f : BitVec w → BitVec w → BitVec w) : Int :=
    let r := f (BitVec.ofInt w a) (BitVec.ofInt w b)
    if signed then r.toInt else r.toNat
  match op with
  | .add => if signed then checkS w (a + b) else some (wrapU w (a + b))
  | .sub => if signed then checkS w (a - b) else some (wrapU w (a - b))
  | .mul => if signed then checkS w (a * b) else some (wrapU w (a * b))
  | .div => if b = 0 then none else if signed then checkS w (a.tdiv b) else some (a / b)
  | .rem => if b = 0 then none else
      if signed then (if FitsSigned w (a.tdiv b) then some (a.tmod b) else none) else some (a % b)
  | .shl => if b < 0 ∨ (w : Int) ≤ b then none else
      if signed then (if a < 0 then none else checkS w (a * 2 ^ b.toNat))
      else some (wrapU w (a * 2 ^ b.toNat))
  | .shr => if b < 0 ∨ (w : Int) ≤ b then none else some (a / 2 ^ b.toNat)
  | .bitAnd => some (bit (· &&& ·))
  | .bitXor => some (bit (· ^^^ ·))
  | .bitOr => some (bit (· ||| ·))

/-- The arithmetic of an integer `ArithKind`: signedness and width. -/
def arithIntOf : ArithKind → Option (Bool × Nat)
  | .signed w => some (true, w)
  | .unsigned w => some (false, w)
  | _ => none

/-- Unary minus and complement (C11 6.5.3.3p3–4). Negating the most
negative signed value overflows (6.5p5). -/
def intUnary (op : UnaryArith) (signed : Bool) (w : Nat) (a : Int) : Option Int :=
  match op with
  | .neg => if signed then checkS w (-a) else some (wrapU w (-a))
  | .bitNot => let r := ~~~(BitVec.ofInt w a); some (if signed then r.toInt else r.toNat)

/-- A comparison of two numbers (C11 6.5.8p6, 6.5.9p3). -/
def cmpNum (op : CmpOp) (a b : Int) : Bool :=
  match op with
  | .lt => decide (a < b) | .gt => decide (b < a) | .le => decide (a ≤ b) | .ge => decide (b ≤ a)
  | .eq => decide (a = b) | .ne => decide (a ≠ b)

/-- Integer-to-integer conversion (C11 6.3.1.2, 6.3.1.3): to `_Bool`,
nonzero is 1; to an unsigned type, reduction modulo `2 ^ N` (6.3.1.3p2);
to a signed type, the value if representable, otherwise
implementation-defined (6.3.1.3p3), which the semantics fixes as
reduction modulo `2 ^ N` into the type's range (docs/C-SEMANTICS.md,
*Implementation-defined behaviour*). -/
def convInt (T : Target) (k : IntKind) (v : Int) : Int :=
  if k = .bool then (if v = 0 then 0 else 1)
  else if T.isSigned k then wrapS (T.intWidth k) v
  else wrapU (T.intWidth k) v

/-! ### Truth values -/

/-- The truth value of a scalar used as a condition, or as an operand of
`!`, `&&`, `||`, `?:` (C11 6.8.4.1p2, 6.8.5p4, 6.5.3.3p5, 6.5.13p3,
6.5.14p3, 6.5.15p4): whether it compares unequal to 0. Using an
indeterminate value, or a pointer to a dead object (C11 6.2.4p2), has no
truth value (undefined). -/
def truth (m : Mem) : Val → Option Bool
  | .int v => some (v != 0)
  | .ptr p => m.ptrTruth (m.norm p)
  | _ => none

/-! ### Conversions (C11 6.3) -/

/-- A scalar type of the slice: an integer type or a pointer type. -/
def IsScalar : CType → Prop
  | .int _ | .pointer _ => True
  | _ => False

/-- The conversions of the slice, as the frontend tags them
(`ConvKind`), from type `src` to type `dst`: `Conv T m k src dst v m' v'`.
Lvalue conversion and the decays are not value conversions; the
expression rules handle them. -/
inductive Conv (T : Target) (m : Mem) : ConvKind → CType → CType → Val → Mem → Val → Prop
  /-- Integer to integer (promotions, usual arithmetic conversions,
  default argument promotions, conversion as if by assignment, casts). -/
  | int {k src dst k₁ k₂ v} : k = .intPromotion ∨ k = .usualArith ∨ k = .defaultArgPromotion ∨
      k = .assign ∨ k = .cast → src = .int k₁ → dst = .int k₂ →
      Conv T m k src dst (.int v) m (.int (convInt T k₂ v))
  /-- A scalar to `_Bool` (C11 6.3.1.2): 0 if it compares equal to 0. -/
  | toBool {src dst v t} : truth m v = some t → Conv T m .toBool src dst v m (.int (if t then 1 else 0))
  /-- A null pointer constant to a pointer type (C11 6.3.2.3p3). -/
  | nullInt {src dst} : Conv T m .nullToPointer src dst (.int 0) m (.ptr (.addr 0))
  | nullPtr {src dst p} : Conv T m .nullToPointer src dst (.ptr p) m (.ptr p)
  /-- Pointer to integer (C11 6.3.2.3p6), exposing the provenance (TS
  6010). A result that is not representable in the integer type is
  undefined (6.3.2.3p6), so there is no rule for it; neither is there one
  for a pointer to a dead object (6.2.4p2). -/
  | ptrToInt {src dst k p m' a} : dst = .int k → m.LivePtr (m.norm p) → m.PtrToInt (m.norm p) m' a →
      InRange T k a.toNat → Conv T m .pointerToInt src dst (.ptr p) m' (.int a.toNat)
  /-- Integer to pointer (C11 6.3.2.3p5, implementation-defined; TS 6010
  PNVI-ae-udi): the integer's 64-bit pattern, with the provenance
  `Mem.IntToPtr` gives it. -/
  | intToPtr {src dst v p} : m.IntToPtr (BitVec.ofInt 64 v) p →
      Conv T m .intToPointer src dst (.int v) m.bumpAmb (.ptr p)
  /-- Pointer to pointer (C11 6.3.2.3p1, p2, p7): the value is unchanged.
  The alignment requirement of 6.3.2.3p7 is checked at the access
  (`Mem.Aligned`). -/
  | ptrToPtr {src dst p} : Conv T m .pointerToPointer src dst (.ptr p) m (.ptr p)
  /-- A cast to `void` discards the value (C11 6.3.2.2). -/
  | toVoid {src dst v} : Conv T m .toVoid src dst v m .void

/-- The conversions the slice covers: every conversion in this domain
either has a result (`Conv`) or is undefined. -/
def ConvInSlice (k : ConvKind) (src dst : CType) : Prop :=
  match k with
  | .intPromotion | .usualArith | .defaultArgPromotion | .assign | .cast =>
      (∃ k₁, src = .int k₁) ∧ ∃ k₂, dst = .int k₂
  | .toBool => IsScalar src
  | .nullToPointer => ∃ q, dst = .pointer q
  | .pointerToInt => (∃ q, src = .pointer q) ∧ ∃ k, dst = .int k
  | .intToPointer => (∃ k, src = .int k) ∧ ∃ q, dst = .pointer q
  | .pointerToPointer => (∃ q, src = .pointer q) ∧ ∃ q, dst = .pointer q
  | .toVoid => True
  | _ => False

/-! ### ABI-level values -/

/-- A value crossing the boundary with the environment, at the ABI level:
the `w` bits of an integer or pointer argument or result (an `int` is 32
bits, a pointer 64 bits as its address). -/
inductive AbiVal where
  | mk (w : Nat) (v : BitVec w)
  deriving DecidableEq, Repr

/-- The width in bits of the ABI value of a type of the slice. -/
def abiWidth (T : Target) (t : CType) : Option Nat := (scalarSize T t).map (8 * ·)

/-- A unit value of type `t` as an ABI value. A pointer becomes its
address, exposing its block (TS 6010: the environment may convert it).
An indeterminate value has none: passing one to the environment is
undefined (docs/C-SEMANTICS.md, *Restrictions*). -/
inductive ToAbi (T : Target) (m : Mem) : CType → Val → Mem → AbiVal → Prop
  | int {k v n} : scalarSize T (.int k) = some n → ToAbi T m (.int k) (.int v) m (.mk (8 * n) (BitVec.ofInt (8 * n) v))
  | ptr {q p m' a} : m.LivePtr (m.norm p) → m.PtrToInt (m.norm p) m' a → ToAbi T m (.pointer q) (.ptr p) m' (.mk 64 a)

/-- Convert a list of values (with their types). -/
inductive ToAbiList (T : Target) : Mem → List (CType × Val) → Mem → List AbiVal → Prop
  | nil {m} : ToAbiList T m [] m []
  | cons {m m₁ m' t v vs a as} : ToAbi T m t v m₁ a → ToAbiList T m₁ vs m' as →
      ToAbiList T m ((t, v) :: vs) m' (a :: as)

/-- An ABI value from the environment as a unit value of type `t`. The
width must be the type's; an integer is read with the type's signedness;
a `_Bool` must be 0 or 1 (otherwise the environment broke the ABI); a
pointer gets its provenance as by an integer-to-pointer conversion: the
environment passes addresses, and only exposed objects are found
(`Mem.IntToPtr`). -/
inductive OfAbi (T : Target) (m : Mem) : CType → AbiVal → Mem → Val → Prop
  | int {k n} {v : BitVec (8 * n)} : k ≠ .bool → scalarSize T (.int k) = some n →
      OfAbi T m (.int k) (.mk (8 * n) v) m (.int (if T.isSigned k then v.toInt else v.toNat))
  | bool {v : BitVec 8} : v.toNat ≤ 1 → OfAbi T m (.int .bool) (.mk 8 v) m (.int v.toNat)
  | ptr {q a p} : m.IntToPtr a p → OfAbi T m (.pointer q) (.mk 64 a) m.bumpAmb (.ptr p)

inductive OfAbiList (T : Target) : Mem → List CType → List AbiVal → Mem → List Val → Prop
  | nil {m} : OfAbiList T m [] [] m []
  | cons {m m₁ m' t ts a as v vs} : OfAbi T m t a m₁ v → OfAbiList T m₁ ts as m' vs →
      OfAbiList T m (t :: ts) (a :: as) m' (v :: vs)

end VerifiedCC.C
