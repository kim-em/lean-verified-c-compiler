/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Hex
import TrackerTheorems.Common

/-!
# bytes: the output the program is meant to write

The specification of `bytes.c` in Lean, with no reference to how the C
code computes it. `byteAt k i` is byte `i` of the 64-bit `k` stored
little-endian (the low byte first, x86-64's layout), `fnvStep h c` one
step of FNV-1a on 32 bits, `(h ^ c) * 16777619` modulo `2 ^ 32`, and
`fnv k` the hash of the 8 bytes of `k`, from the offset basis
`2166136261`. `accTo n` is the exclusive-or of `fnv (k * 2654435761 mod
2 ^ 64)` for `k < n`. `output` is what `main` passes to `putchar`: the
hashes of 0 to 7 in 8 hexadecimal digits each (`Common.hex8`),
separated by spaces, a newline, then `accTo 200000` in the same form and
a newline.

The statements state one fact about it, its field 0 cut at spaces
(`output_piece0`: `9be17165`, the hash of eight zero bytes). Its proof
evaluates `fnv 0` only (`output_cons`); `accTo 200000` is never
evaluated.
-/

namespace TrackerTheorems.Bytes

open TrackerTheorems.Common

/-- Byte `i` of the 64-bit `k`, stored little-endian. -/
def byteAt (k i : Nat) : Nat := (k >>> (8 * i)) % 256

/-- One step of FNV-1a on 32 bits. -/
def fnvStep (h c : Nat) : Nat := (h ^^^ c) * 16777619 % 2 ^ 32

/-- FNV-1a of the first `n` bytes of `k`, from the offset basis. -/
def fnvTo (k : Nat) : Nat → Nat
  | 0 => 2166136261
  | n + 1 => fnvStep (fnvTo k n) (byteAt k n)

/-- **FNV-1a of the 8 bytes of `k`.** -/
def fnv (k : Nat) : Nat := fnvTo k 8

/-- The exclusive-or of the hashes of `k * 2654435761` (modulo
`2 ^ 64`) for `k < n`. -/
def accTo : Nat → Nat
  | 0 => 0
  | n + 1 => accTo n ^^^ fnv ((n * 2654435761) % 2 ^ 64)

/-- The first `n` hashes, each with its separator. -/
def hashes : Nat → List Char
  | 0 => []
  | n + 1 => hashes n ++ (hex8 (fnv n) ++ [if n = 7 then '\n' else ' '])

/-- **The output the program is meant to write** (module documentation). -/
def output : List Char := hashes 8 ++ (hex8 (accTo 200000) ++ ['\n'])

/-! ### The fact -/

theorem hashes_succ_eq (n : Nat) : hashes (n + 1) = hashes n ++ (hex8 (fnv n) ++ [if n = 7 then '\n' else ' ']) :=
  rfl

theorem hashes_prefix : ∀ n, ∃ r, hashes (n + 1) = hashes 1 ++ r
  | 0 => ⟨[], by simp⟩
  | n + 1 => by
    obtain ⟨r, h⟩ := hashes_prefix n
    exact ⟨r ++ (hex8 (fnv (n + 1)) ++ [if n + 1 = 7 then '\n' else ' ']), by
      rw [hashes_succ_eq (n + 1), h, List.append_assoc]⟩

/-- `output` from its first hash: `fnv 0`'s digits, a space, and the rest. -/
theorem output_cons : ∃ rest, output = hex8 (fnv 0) ++ ' ' :: rest := by
  obtain ⟨r, h⟩ := hashes_prefix 7
  refine ⟨r ++ (hex8 (accTo 200000) ++ ['\n']), ?_⟩
  have h1 : hashes 1 = hex8 (fnv 0) ++ [' '] := rfl
  rw [output, h, h1]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem fnv_zero : fnv 0 = 0x9be17165 := by decide

/-- **Field 0 of `output`**, cut at spaces, is `9be17165`: FNV-1a of
eight zero bytes. -/
theorem output_piece0 : Piece ' ' 0 "9be17165" output := by
  obtain ⟨rest, h⟩ := output_cons
  have hn : ' ' ∉ hex8 (fnv 0) := by rw [fnv_zero]; decide
  unfold Piece
  rw [h, List.splitOn_append_cons_self_of_not_mem hn]
  simp only [List.getElem?_cons_zero, Option.some.injEq]
  rw [fnv_zero]; decide

/-! ### Bytes -/

theorem bytes_append {a b : List Char} (ha : Bytes a) (hb : Bytes b) : Bytes (a ++ b) := by
  intro ch hch
  rcases List.mem_append.1 hch with h | h
  · exact ha ch h
  · exact hb ch h

theorem hexChars_bytes : ∀ c ∈ hexChars, c.toNat < 256 := by decide

theorem hexDigit_byte (d : Nat) : (hexDigit d).toNat < 256 := by
  unfold hexDigit
  rw [List.getD_eq_getElem?_getD]
  cases h : hexChars[d]? with
  | none => decide
  | some c => exact hexChars_bytes c (List.mem_of_getElem? h)

theorem hex8_bytes (v : Nat) : Bytes (hex8 v) := by
  intro ch h
  simp only [hex8, hexText, List.mem_map] at h
  obtain ⟨_, -, rfl⟩ := h
  exact hexDigit_byte _

theorem hashes_bytes : ∀ n, Bytes (hashes n)
  | 0 => by intro ch h; simp [hashes] at h
  | n + 1 => bytes_append (hashes_bytes n)
      (bytes_append (hex8_bytes _) (by intro ch h; simp at h; subst h; split <;> decide))

/-- `output`'s characters are bytes. -/
theorem output_bytes : Bytes output :=
  bytes_append (hashes_bytes 8) (bytes_append (hex8_bytes _) (by intro ch h; simp at h; subst h; decide))

end TrackerTheorems.Bytes
