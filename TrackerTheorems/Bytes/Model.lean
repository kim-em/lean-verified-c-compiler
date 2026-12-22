/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Math.Hex

/-!
# bytes: the model

The specification of `bytes.c` in Lean, with no reference to how the C
code computes it, and with no C semantics (docs/design/TRACKER-THEOREMS.md,
section 10.1). `byteAt k i` is byte `i` of the 64-bit `k` stored
little-endian (the low byte first, x86-64's layout), `fnvStep h c` one
step of FNV-1a on 32 bits, `(h ^ c) * 16777619` modulo `2 ^ 32`, and
`fnv k` the hash of the 8 bytes of `k`, from the offset basis
`2166136261`. `accTo n` is the exclusive-or of `fnv (k * 2654435761 mod
2 ^ 64)` for `k < n`. `output` is what `main` passes to `putchar`: the
hashes of 0 to 7 in 8 hexadecimal digits each (`Common.hex8`),
separated by spaces, a newline, then `accTo 200000` in the same form and
a newline; `outputS` is it as a string.

The statements state one fact about it, its field 0 cut at spaces
(`output_piece0`, `TrackerTheorems/Bytes/Math.lean`).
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

theorem hashes_succ_eq (n : Nat) : hashes (n + 1) = hashes n ++ (hex8 (fnv n) ++ [if n = 7 then '\n' else ' ']) :=
  rfl

/-- `output` as a string, the form the full description takes. -/
def outputS : String := String.ofList output

/-- `outputS`'s characters are `output`'s. -/
theorem outputS_toList : outputS.toList = output := String.toList_ofList

end TrackerTheorems.Bytes
