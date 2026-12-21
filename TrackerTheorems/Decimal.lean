/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Math.Decimal
import TrackerTheorems.Env
import TrackerTheorems.Common

/-!
# Decimal text, as the printers pass it to `putchar`

The characters a decimal printer passes to `putchar` are `decimal n`
and `signedDecimal v` (`TrackerTheorems/Math/Decimal.lean`, with the
facts about the texts themselves). These are the characters the usual
recursive printers pass to `putchar` (each call may fail to write its
byte, C17 7.21.7.3p3), for an argument whose negation is representable
(for the type's minimum, `v = -v` overflows, undefined behaviour, C17
6.5p5, after the call `putchar('-')`),

    if (v < 0) { putchar('-'); v = -v; }
    if (v >= 10) print(v / 10);
    putchar('0' + (int)(v % 10));

and the `int` argument `'0' + d` of the call for a digit `d` is the
digit's `charArg` (`charArg_digit`). Bytes appended to bytes are bytes
(`Bytes.append`).
-/

namespace TrackerTheorems.Common

/-- The `int` argument `'0' + d` of the call for the digit `d` is the
digit's character. -/
theorem charArg_digit {d : Nat} (h : d < 10) : charArg d.digitChar = BitVec.ofInt 32 (48 + d) := by
  rw [charArg, Nat.toNat_digitChar_of_lt_ten h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

/-- Bytes (`Bytes`) appended to bytes are bytes. -/
theorem Bytes.append {a b : List Char} (ha : Bytes a) (hb : Bytes b) : Bytes (a ++ b) := by
  intro ch hch
  rcases List.mem_append.1 hch with h | h
  · exact ha ch h
  · exact hb ch h

end TrackerTheorems.Common
