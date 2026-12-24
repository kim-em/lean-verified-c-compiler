/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Slice
import VerifiedCCSpec.Frontend.Typed

/-! Unit tests of the integer-types slice of the intake (milestone 4,
docs/design/SLICES.md): which integer types are in (`Slice.intKindOk`),
which conversions between them (`Slice.checkConv`), and the typing facts
`Typed` states of constants, arithmetic, shifts and pointer arithmetic.
Each theorem is the named test of a mutation of `scripts/mutation_check.py`
(docs/design/MUTATIONS.md). -/

namespace VerifiedCC.IntsTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend

def pos0 : SrcPos := { file := "t.c", line := 1, col := 1 }
def qt (k : IntKind) : QualType := .mk (.int k) {} none
def ptrQ (k : IntKind) : QualType := .mk (.pointer (qt k)) {} none

/-- Every integer type but `_Bool` and the 128-bit ones is a slice type. -/
theorem int_kinds_in_slice :
    (Slice.QualType.slice? #[] (qt .char)).isSome = true ∧ (Slice.QualType.slice? #[] (qt .ullong)).isSome = true ∧
      (Slice.QualType.slice? #[] (qt .ushort)).isSome = true ∧ (Slice.QualType.slice? #[] (ptrQ .schar)).isSome = true := by
  decide

/-- `_Bool` is in the slice; `__int128` and `unsigned __int128` are not. -/
theorem bool_in_int128_outside :
    Slice.QualType.slice? #[] (qt .bool) = some (.int .bool) ∧ (Slice.QualType.slice? #[] (ptrQ .bool)).isSome = true ∧
      Slice.QualType.slice? #[] (qt .int128) = none ∧ Slice.QualType.slice? #[] (qt .uint128) = none := by
  decide

/-- Conversions between integer types are in the slice; a
`pointerToPointer` conversion between them (which the frontend never
makes) is not, nor an integer to `_Bool`. -/
theorem int_conversions :
    (Slice.checkConv #[] pos0 .usualArith (qt .int) (qt .ulong)).rejections.isEmpty = true ∧
      (Slice.checkConv #[] pos0 .cast (qt .llong) (qt .uchar)).rejections.isEmpty = true ∧
      (Slice.checkConv #[] pos0 .pointerToPointer (qt .int) (qt .long)).rejections.isEmpty = false ∧
      (Slice.checkConv #[] pos0 .cast (qt .int) (qt .bool)).rejections.isEmpty = false := by
  decide

/-- The flattened initialisers of globals: integers of 1, 2, 4 and 8
bytes. -/
theorem data_items :
    Slice.DataItem.inSlice (.int 1 5) = true ∧ Slice.DataItem.inSlice (.int 2 5) = true ∧ Slice.DataItem.inSlice (.int 16 5) = false := by
  decide

/-! ### `Typed` -/

/-- A function whose objects are `c` (`unsigned char`), `l` (`long`), `i`
(`int`) and `p` (`short *`). -/
def ctx : Typed.Ctx :=
  { P := default, vars := [{ name := "c", type := qt .uchar, align := 1, loc := pos0 },
                           { name := "l", type := qt .long, align := 8, loc := pos0 },
                           { name := "i", type := qt .int, align := 4, loc := pos0 },
                           { name := "p", type := ptrQ .short, align := 8, loc := pos0 }] }

def rd (x : String) (q : QualType) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) q .lvalue pos0) false false []) q .rvalue pos0
def cst (v : Int) (k : IntKind) : Expr := .mk (.intConst v) (qt k) .rvalue pos0
def typed1 (e : Expr) : Bool := Typed.expr ctx e

/-- A constant is a value of its type (C17 6.4.4.1p5): `255` is an
`unsigned char`, `256` is not; `-1` is no `unsigned long`. -/
theorem const_in_range :
    typed1 (cst 255 .uchar) = true ∧ typed1 (cst 256 .uchar) = false ∧ typed1 (cst (-1) .ulong) = false ∧
      typed1 (cst (-9223372036854775808) .long) = true := by
  decide

def arith (op : ArithOp) (k : ArithKind) (a b : Expr) (q : QualType) : Expr :=
  .mk (.arith op k a b false) q .rvalue pos0

/-- Arithmetic is made at the kind of its operands' type: `l + l` at
`signed 64`, not at `signed 32` nor at `unsigned 64`. -/
theorem arith_kind :
    typed1 (arith .add (.signed 64) (rd "l" (qt .long)) (rd "l" (qt .long)) (qt .long)) = true ∧
      typed1 (arith .add (.signed 32) (rd "l" (qt .long)) (rd "l" (qt .long)) (qt .long)) = false ∧
      typed1 (arith .add (.unsigned 64) (rd "l" (qt .long)) (rd "l" (qt .long)) (qt .long)) = false := by
  decide

/-- The operands of an arithmetic operator other than a shift have one
type (the usual arithmetic conversions); a shift's right operand has any
integer type (C17 6.5.7p3). -/
theorem right_operand :
    typed1 (arith .add (.signed 64) (rd "l" (qt .long)) (rd "i" (qt .int)) (qt .long)) = false ∧
      typed1 (arith .shl (.signed 64) (rd "l" (qt .long)) (rd "i" (qt .int)) (qt .long)) = true ∧
      typed1 (arith .shr (.signed 32) (rd "i" (qt .int)) (rd "l" (qt .long)) (qt .int)) = true := by
  decide

/-- A comparison is an `int` (C17 6.5.8p6, 6.5.9p3), whatever its
operands' type. -/
theorem cmp_is_int :
    typed1 (.mk (.cmp .lt (.signed 64) (rd "l" (qt .long)) (rd "l" (qt .long)) false) (qt .int) .rvalue pos0) = true ∧
      typed1 (.mk (.cmp .lt (.signed 64) (rd "l" (qt .long)) (rd "l" (qt .long)) false) (qt .long) .rvalue pos0) = false := by
  decide

/-- Pointer arithmetic with an index of any integer type, at a positive
element size: an index that does not fit `ptrdiff_t` is then undefined
in C, as the lowering's 64-bit arithmetic needs. -/
theorem ptr_add_index :
    typed1 (.mk (.ptrAdd (rd "p" (ptrQ .short)) (rd "c" (qt .uchar)) 2 false) (ptrQ .short) .rvalue pos0) = true ∧
      typed1 (.mk (.ptrAdd (rd "p" (ptrQ .short)) (rd "l" (qt .long)) 2 true) (ptrQ .short) .rvalue pos0) = true ∧
      typed1 (.mk (.ptrAdd (rd "p" (ptrQ .short)) (rd "l" (qt .long)) 0 false) (ptrQ .short) .rvalue pos0) = false := by
  decide

end VerifiedCC.IntsTests
