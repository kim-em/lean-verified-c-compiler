/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Hex

/-!
# crc32: the output the program is meant to write

The specification of `crc32.c` in Lean, with no reference to how the C
code computes it: the CRC-32 of IEEE 802.3, reflected, with the
polynomial `0xedb88320`, computed a byte at a time through a table,
with the initial and final xor `0xffffffff`. All values are below
`2 ^ 32`, the 32-bit `unsigned` of the x86-64 Linux target (C17
6.2.5p9).

* `polyStep c` is one step of the bitwise division: `c >> 1`, xored
  with the polynomial when the low bit of `c` is set; `polyN k c` is `k`
  such steps, and `tableE i = polyN 8 i` the table's entry `i`.
* `crcStep c b` is the step for the byte `b`: the entry at the low 8
  bits of `c ^ b`, xored with `c >> 8`; `crcFold c bs` folds it over the
  bytes `bs` from `c`, and `crcBytes bs` is the CRC of `bs`, from
  `0xffffffff` and xored with it at the end.
* `checkBytes` is the codes of `"123456789"` (ASCII), and `bufBytes` the
  65536 bytes `bufByte i = (i * 7 + (i >> 8)) mod 256`.
* `output` is the CRC of each in hexadecimal (`Common.hex8`), each
  followed by a newline.

The statements state one fact about it: its line 0 is `cbf43926`
(`output_line0`), the standard check value of CRC-32. Its proof
evaluates the first line only (`line0_eq`: the table's entries at the
nine indices the fold reaches, and the fold over the nine bytes), not
the CRC of `bufBytes`: `output` is that line, a newline and the rest,
whatever the rest is.
-/

namespace TrackerTheorems.Crc32

open TrackerTheorems.Common

/-- The reflected polynomial of CRC-32 (IEEE 802.3). -/
abbrev poly : Nat := 0xedb88320

/-- **One step of the bitwise division**: `c & 1u ? 0xedb88320u ^ (c >> 1) : c >> 1`. -/
def polyStep (c : Nat) : Nat := if c &&& 1 ≠ 0 then poly ^^^ (c >>> 1) else c >>> 1

/-- `k` steps of the division from `c`. -/
def polyN : Nat → Nat → Nat
  | 0, c => c
  | k + 1, c => polyStep (polyN k c)

/-- **The table's entry `i`**: eight steps from `i`. -/
def tableE (i : Nat) : Nat := polyN 8 i

/-- **The step for the byte `b`** from `c`: `table[(c ^ b) & 0xffu] ^ (c >> 8)`. -/
def crcStep (c b : Nat) : Nat := tableE ((c ^^^ b) &&& 0xff) ^^^ (c >>> 8)

/-- The steps for the bytes `bs`, in order, from `c`. -/
def crcFold (c : Nat) (bs : List Nat) : Nat := bs.foldl crcStep c

/-- **The CRC-32 of the bytes `bs`**. -/
def crcBytes (bs : List Nat) : Nat := crcFold 0xffffffff bs ^^^ 0xffffffff

/-- The bytes of `"123456789"`, in ASCII. -/
def checkBytes : List Nat := "123456789".toList.map Char.toNat

/-- Byte `i` of the buffer: `(unsigned char)(i * 7 + (i >> 8))`. -/
def bufByte (i : Nat) : Nat := (i * 7 + (i >>> 8)) % 256

/-- The buffer's 65536 bytes. -/
def bufBytes : List Nat := (List.range 65536).map bufByte

/-- **The output the program is meant to write**: the CRC of
`"123456789"` and that of the buffer, in hexadecimal, each followed by a
newline. -/
def output : List Char := hex8 (crcBytes checkBytes) ++ '\n' :: (hex8 (crcBytes bufBytes) ++ ['\n'])

/-! ### Bounds -/

theorem polyStep_lt {c : Nat} (h : c < 2 ^ 32) : polyStep c < 2 ^ 32 := by
  have h1 : c >>> 1 < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
  unfold polyStep
  split
  · exact Nat.xor_lt_two_pow (by decide) h1
  · exact h1

theorem polyN_lt {c : Nat} (h : c < 2 ^ 32) : ∀ k, polyN k c < 2 ^ 32
  | 0 => h
  | k + 1 => polyStep_lt (polyN_lt h k)

theorem tableE_lt {i : Nat} (h : i < 2 ^ 32) : tableE i < 2 ^ 32 := polyN_lt h 8

theorem crcStep_lt (c b : Nat) (hc : c < 2 ^ 32) : crcStep c b < 2 ^ 32 := by
  have h1 : (c ^^^ b) &&& 0xff < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have h2 : c >>> 8 < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
  exact Nat.xor_lt_two_pow (tableE_lt h1) h2

theorem crcFold_lt : ∀ (bs : List Nat) {c : Nat}, c < 2 ^ 32 → crcFold c bs < 2 ^ 32
  | [], _, h => h
  | b :: bs, c, h => crcFold_lt bs (c := crcStep c b) (crcStep_lt c b h)

theorem crcBytes_lt (bs : List Nat) : crcBytes bs < 2 ^ 32 :=
  Nat.xor_lt_two_pow (crcFold_lt bs (by decide)) (by decide)

theorem crcFold_snoc (c : Nat) (bs : List Nat) (b : Nat) : crcFold c (bs ++ [b]) = crcStep (crcFold c bs) b := by
  simp [crcFold, List.foldl_append]

theorem bufByte_lt (i : Nat) : bufByte i < 256 := Nat.mod_lt _ (by decide)

theorem bufBytes_length : bufBytes.length = 65536 := by simp [bufBytes]

theorem checkBytes_length : checkBytes.length = 9 := by decide

/-! ### The fact -/

/-- **The first line**: the CRC of `"123456789"` is `cbf43926`, by
evaluation of the table's entries the fold reaches and of the fold. -/
theorem line0_eq : hex8 (crcBytes checkBytes) = "cbf43926".toList := by decide +kernel

/-- **Line 0 of `output`** is `cbf43926`, the CRC-32 of `"123456789"`. -/
theorem output_line0 : Piece '\n' 0 "cbf43926" output := by
  unfold Piece output
  rw [line0_eq, List.splitOn_append_cons_self, List.getElem?_append_left (by decide)]
  decide

/-! ### Bytes -/

theorem bytes_append {a b : List Char} (ha : Bytes a) (hb : Bytes b) : Bytes (a ++ b) := by
  intro ch hch
  rcases List.mem_append.1 hch with h | h
  · exact ha ch h
  · exact hb ch h

theorem bytes_hexText (ss : List Nat) (v : Nat) : Bytes (hexText ss v) := by
  intro ch h
  simp only [hexText, List.mem_map] at h
  obtain ⟨s, -, rfl⟩ := h
  unfold hexDigit
  rw [List.getD_eq_getElem?_getD]
  by_cases hd : (v >>> s) &&& 15 < 16
  · rw [List.getElem?_eq_getElem (by simpa [hexChars] using hd)]
    have : ∀ i : Fin 16, (hexChars[i.1]'(by simp [hexChars])).toNat < 256 := by decide
    exact this ⟨_, hd⟩
  · rw [List.getElem?_eq_none (by simp [hexChars]; omega)]
    decide

/-- `output`'s characters are bytes. -/
theorem output_bytes : Bytes output := by
  refine bytes_append (bytes_hexText _ _) ?_
  intro ch h
  simp only [List.mem_cons] at h
  rcases h with rfl | h
  · decide
  · rcases List.mem_append.1 h with h | h
    · exact bytes_hexText _ _ ch h
    · simp at h; subst h; decide

end TrackerTheorems.Crc32
