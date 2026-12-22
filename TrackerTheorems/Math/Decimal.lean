/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Text

/-!
# Decimal text, with no C semantics

`decimal n`, the digits of a natural number, most significant first,
with no leading zeros (`"0"` for 0), and `signedDecimal v`, those of an
integer's magnitude after a `-` for a negative one, with the facts the
printers' proofs recur on: a number below 10 is its one digit
(`decimal_lt`), a larger one the digits of `n / 10` then that of
`n % 10` (`decimal_ge`), and every character of `decimal n` is a byte
(`decimal_bytes`; bytes appended to bytes are bytes, `Text.Bytes.append`) and a digit (`isDigit_of_mem_decimal`), so it has no
space or newline (`space_not_mem_decimal`, `newline_not_mem_decimal`).
They are about numbers and characters only, so a row's model and math
modules use them without importing the C semantics
(docs/design/TRACKER-THEOREMS.md, section 10.1); they keep the namespace
`Common`, where the proofs name them. `TrackerTheorems/Decimal.lean`
adds the facts about the calls that pass them to `putchar`.
-/

namespace TrackerTheorems.Common

/-- **The decimal digits of `n`**, most significant first. -/
def decimal (n : Nat) : List Char := (toString n).toList

/-- **The decimal text of `v`**: `-` and the digits of `|v|` for a
negative `v`, the digits of `v` otherwise. -/
def signedDecimal (v : Int) : List Char := if v < 0 then '-' :: decimal v.natAbs else decimal v.toNat

theorem decimal_eq (n : Nat) : decimal n = Nat.toDigits 10 n := by
  simp [decimal, toString, Nat.toList_repr]

theorem decimal_lt {n : Nat} (h : n < 10) : decimal n = [n.digitChar] := by
  rw [decimal_eq, Nat.toDigits_of_lt_base h]

theorem decimal_ge {n : Nat} (h : 10 ≤ n) : decimal n = decimal (n / 10) ++ [(n % 10).digitChar] := by
  rw [decimal_eq, decimal_eq, Nat.toDigits_of_base_le (by decide) h]

theorem signedDecimal_neg {v : Int} (h : v < 0) : signedDecimal v = '-' :: decimal v.natAbs := by
  simp [signedDecimal, h]

theorem signedDecimal_nonneg {v : Int} (h : 0 ≤ v) : signedDecimal v = decimal v.toNat := by
  simp [signedDecimal, Int.not_lt.mpr h]

/-- The characters of a decimal text are bytes. -/
theorem decimal_bytes (n : Nat) : ∀ ch ∈ decimal n, ch.toNat < 256 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro ch hch
    by_cases h : n < 10
    · rw [decimal_lt h] at hch
      simp only [List.mem_singleton] at hch
      subst hch; rw [Nat.toNat_digitChar_of_lt_ten h]; omega
    · rw [decimal_ge (by omega)] at hch
      rcases List.mem_append.mp hch with hc | hc
      · exact ih (n / 10) (by omega) ch hc
      · simp only [List.mem_singleton] at hc
        subst hc; rw [Nat.toNat_digitChar_of_lt_ten (Nat.mod_lt _ (by decide))]; omega

/-- **The characters of a decimal text are digits** (`'0'` to `'9'`). -/
theorem isDigit_of_mem_decimal {n : Nat} {ch : Char} (h : ch ∈ decimal n) : ch.isDigit = true := by
  rw [decimal_eq] at h
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

/-- A decimal text has no space. -/
theorem space_not_mem_decimal (n : Nat) : ' ' ∉ decimal n :=
  fun h => absurd (isDigit_of_mem_decimal h) (by decide)

/-- A decimal text has no newline. -/
theorem newline_not_mem_decimal (n : Nat) : '\n' ∉ decimal n :=
  fun h => absurd (isDigit_of_mem_decimal h) (by decide)

end TrackerTheorems.Common

/-- Bytes (`Text.Bytes`) appended to bytes are bytes. -/
theorem TrackerTheorems.Text.Bytes.append {a b : List Char} (ha : Text.Bytes a) (hb : Text.Bytes b) :
    Text.Bytes (a ++ b) := by
  intro ch hch
  rcases List.mem_append.1 hch with h | h
  · exact ha ch h
  · exact hb ch h
