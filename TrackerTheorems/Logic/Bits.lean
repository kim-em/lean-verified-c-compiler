/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.PtrCells

/-!
# `unsigned` bit operations and reads of one block

(Sketch; the definition is normative.) The `unsigned` (32-bit) operations of `intArith` on values below
`2 ^ 32`, as operations on natural numbers: `|` and `^` (C17 6.5.12p4
and 6.5.11p4, on the unsigned representation, 6.2.6.2p1: `bitOr_nat`,
`bitXor_nat`),
and `<<` and `>>` by a count below the width, constant or not (6.5.7p3–5: the left
shift reduced modulo `2 ^ 32`, `intArith_shl_u32`; the right shift a
quotient, `intArith_shr_u32`). And the reads of a cell (`cellVal`,
`cellValAt`, `ptrCellAt`) and the predicate `CellAt` on its block and
access conditions (which holds of a fresh writable, nonvolatile local
whose bytes are still indeterminate, of the size and alignment it asks:
not of a `const unsigned x;`, whose block is read-only) depend only on its block (`cellVal_eqB` and the rest), and `bytesOfInt n v` emits `n` bytes
(`bytesInt_length`; `n` in bytes, 4 for a 32-bit `unsigned`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C

/-! ### `unsigned` bit operations -/

theorem bitOr_nat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofInt 32 (a : Int) ||| BitVec.ofInt 32 (b : Int)).toNat = a ||| b := by
  have e1 : BitVec.ofInt 32 (a : Int) = BitVec.ofNat 32 a := by simp
  have e2 : BitVec.ofInt 32 (b : Int) = BitVec.ofNat 32 b := by simp
  rw [e1, e2, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bitXor_nat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofInt 32 (a : Int) ^^^ BitVec.ofInt 32 (b : Int)).toNat = a ^^^ b := by
  have e1 : BitVec.ofInt 32 (a : Int) = BitVec.ofNat 32 a := by simp
  have e2 : BitVec.ofInt 32 (b : Int) = BitVec.ofNat 32 b := by simp
  rw [e1, e2, BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- **`s | t`** for `unsigned` operands below `2 ^ 32`. -/
theorem intArith_bitOr_u32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    intArith .bitOr false 32 (a : Int) (b : Int) = some ((a ||| b : Nat) : Int) := by
  simp only [intArith]; rw [bitOr_nat ha hb]; rfl

/-- **`s ^ t`** for `unsigned` operands below `2 ^ 32`. -/
theorem intArith_bitXor_u32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    intArith .bitXor false 32 (a : Int) (b : Int) = some ((a ^^^ b : Nat) : Int) := by
  simp only [intArith]; rw [bitXor_nat ha hb]; rfl

/-- **`s << r`**, `unsigned`, `r` below the width: `s * 2 ^ r` modulo
`2 ^ 32`. -/
theorem intArith_shl_u32 (s : Nat) {r : Nat} (hr : r < 32) :
    intArith .shl false 32 (s : Int) (r : Int) = some (((s <<< r) % 2 ^ 32 : Nat) : Int) := by
  simp only [intArith]
  split
  · omega
  simp only [Bool.false_eq_true, ↓reduceIte, wrapU, Int.toNat_natCast, Option.some.injEq]
  rw [Nat.shiftLeft_eq, Int.natCast_emod, Int.natCast_mul, Int.natCast_pow, Int.natCast_pow]
  rfl

/-- **`s >> r`**, `unsigned`, `r` below the width: `s / 2 ^ r`. -/
theorem intArith_shr_u32 (s : Nat) {r : Nat} (hr : r < 32) :
    intArith .shr false 32 (s : Int) (r : Int) = some ((s >>> r : Nat) : Int) := by
  simp only [intArith]
  split
  · omega
  rw [Int.toNat_natCast, Nat.shiftRight_eq_div_pow]
  push_cast
  rfl

/-! ### Reads that depend on one block -/

section
variable {m m' : Mem} {b : BlockId}

theorem cellVal_eqB (h : m'.blocks b = m.blocks b) (n : Nat) (s : Bool) (al : Nat) :
    cellVal m' b n s al = cellVal m b n s al := by simp only [cellVal, h]
theorem cellValAt_eqB (h : m'.blocks b = m.blocks b) (off n : Nat) (s : Bool) (al : Nat) :
    cellValAt m' b off n s al = cellValAt m b off n s al := by simp only [cellValAt, h]
theorem ptrCellAt_eqB (h : m'.blocks b = m.blocks b) (off al : Nat) :
    ptrCellAt m' b off al = ptrCellAt m b off al := by simp only [ptrCellAt, h]
theorem cellAt_eqB {n al : Nat} (h : m'.blocks b = m.blocks b) (hc : CellAt m b n al) : CellAt m' b n al := by
  obtain ⟨blk, hb, hok⟩ := hc; exact ⟨blk, h.trans hb, hok⟩
end

/-- `bytesOfInt n v` emits `n` bytes (`n` counts bytes, not bits: 4 for a
32-bit `unsigned`). -/
theorem bytesInt_length (n : Nat) (v : Int) : ((bytesOfInt n v).map VerifiedCC.Spike.AByte.int).length = n := by
  simp [bytesOfInt]

end VerifiedCC.Logic
