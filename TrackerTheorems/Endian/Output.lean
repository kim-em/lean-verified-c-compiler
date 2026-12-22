/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Hex

/-!
# endian: the output the program is meant to write

The specification of `endian.c` in Lean, with no reference to how the C
code computes it. `byteAt v k` is byte `k` of the 64-bit `v` stored
low byte first (x86-64's layout), `hex2 c` a byte's two hexadecimal
digits, `line0` the bytes of `0x0102030405060708` in memory order, two
digits each. `wordOf i` is `i * 0x9e3779b97f4a7c15` modulo `2 ^ 64`,
`sumBytes v` `sum_bytes`'s checksum of `v`'s bytes, from byte 7 down to
byte 0, `s * 31 + c` modulo `2 ^ 32`, and `totalTo n` the sum of the
first `n` checksums modulo `2 ^ 32`. `output` is line 0, a newline,
`totalTo 1000`'s 8 hexadecimal digits and a newline.

The statements state one fact about it, its line 0 (`output_line0`),
proved by computation on `line0` alone: the total, 1000 checksums, is
never evaluated.
-/

namespace TrackerTheorems.Endian

open TrackerTheorems.Common

/-- Byte `k` of `v` in memory, low byte first. -/
def byteAt (v k : Nat) : Nat := v / 2 ^ (8 * k) % 256

/-- A byte's two hexadecimal digits, high first. -/
def hex2 (c : Nat) : List Char := [hexDigit (c / 16), hexDigit (c % 16)]

/-- The word stored first. -/
def word0 : Nat := 0x0102030405060708

/-- The first `j` bytes of `word0`, two digits each. -/
def line0To (j : Nat) : List Char := (List.range j).flatMap fun k => hex2 (byteAt word0 k)

/-- **Line 0**: the 8 bytes of `word0` in memory order. -/
def line0 : List Char := line0To 8

/-- The word stored in pass `i` of the checksum loop. -/
def wordOf (i : Nat) : Nat := i * 0x9e3779b97f4a7c15 % 2 ^ 64

/-- One step of `sum_bytes`. -/
def sumStep (s c : Nat) : Nat := (s * 31 + c) % 2 ^ 32

/-- `sum_bytes` after `j` steps: over the bytes of `v` from byte 7 down to byte `8 - j`. -/
def sumFrom (v : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => sumStep (sumFrom v j) (byteAt v (7 - j))

/-- **`sum_bytes`'s checksum** of `v`'s 8 bytes. -/
def sumBytes (v : Nat) : Nat := sumFrom v 8

/-- The sum of the first `n` checksums, modulo `2 ^ 32`. -/
def totalTo : Nat → Nat
  | 0 => 0
  | n + 1 => (totalTo n + sumBytes (wordOf n)) % 2 ^ 32

/-- **The output the program is meant to write** (module documentation). -/
def output : List Char := line0 ++ ['\n'] ++ (hex8 (totalTo 1000) ++ ['\n'])

theorem line0_eq : line0 = "0807060504030201".toList := by decide +kernel

/-- **Line 0 of `output`** is `0807060504030201`: x86-64 stores
`0x0102030405060708` low byte first. -/
theorem output_line0 : Piece '\n' 0 "0807060504030201" output := by
  unfold Piece output
  rw [line0_eq, List.append_assoc]
  rw [show ['\n'] ++ (hex8 (totalTo 1000) ++ ['\n']) = '\n' :: (hex8 (totalTo 1000) ++ ['\n']) from rfl]
  rw [List.splitOn_append_cons_self_of_not_mem (by decide)]
  rfl

theorem bytes_append {a b : List Char} (ha : Bytes a) (hb : Bytes b) : Bytes (a ++ b) := by
  intro ch hch
  rcases List.mem_append.1 hch with h | h
  · exact ha ch h
  · exact hb ch h

theorem hexDigit_lt (d : Nat) : (hexDigit d).toNat < 256 := by
  unfold hexDigit
  by_cases h : d < 16
  · have : ∀ d, d < 16 → (hexChars.getD d '0').toNat < 256 := by decide
    exact this d h
  · have e : hexChars.getD d '0' = '0' := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp [hexChars]; omega)]; rfl
    rw [e]; decide

theorem hex8_bytes (v : Nat) : Bytes (hex8 v) := by
  intro ch h
  simp only [hex8, hexText, List.mem_map] at h
  obtain ⟨_, -, rfl⟩ := h
  exact hexDigit_lt _

/-- `output`'s characters are bytes. -/
theorem output_bytes : Bytes output := by
  refine bytes_append (bytes_append ?_ ?_) (bytes_append (hex8_bytes _) ?_)
  · rw [line0_eq]; unfold Bytes; decide
  · unfold Bytes; decide
  · unfold Bytes; decide

end TrackerTheorems.Endian
