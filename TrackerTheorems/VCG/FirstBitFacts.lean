/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.FirstBit

/-!
# What `FIRSTBITNZ` finds

`fbN x` (`FirstBit.lean`, the model of nauty's `FIRSTBITNZ`) is, for
`0 < x < 2 ^ 64`, the position of a set bit of `x`, counted from the
most significant (nauty's bit order: position `i` is the bit of value
`2 ^ (63 - i)`): `fbN_spec`. So `x ^ bit[fbN x]` clears that bit
(`xor_fb`), which is how nauty's `TAKEBIT` walks a set's elements.
-/

namespace VerifiedCC.Logic.VCG

/-- `leftbit[j]` for a nonzero byte `j` is the position of a set bit,
from bit 7. -/
theorem lbN_spec {j : Nat} (h1 : 1 ≤ j) (h2 : j < 256) : lbN j ≤ 7 ∧ j.testBit (7 - lbN j) = true := by
  have := List.all_eq_true.mp (by decide +kernel :
    (List.range 256).all (fun y => y == 0 || (decide (lbN y ≤ 7) && y.testBit (7 - lbN y))) = true) j
    (List.mem_range.mpr h2)
  have hj : (j == 0) = false := by simp; omega
  simpa [hj] using this

/-- `FIRSTBITNZ`'s value is at most 64 (`c_bound`). -/
theorem fbN_le (x : Nat) : fbN x ≤ 64 := by
  unfold fbN
  have := lbN_le ((x >>> 56) &&& 255); have := lbN_le (x >>> 48); have := lbN_le (x >>> 40)
  have := lbN_le (x >>> 32); have := lbN_le (x >>> 24); have := lbN_le (x >>> 16); have := lbN_le (x >>> 8)
  have := lbN_le x
  split <;> (try split) <;> (try split) <;> omega

attribute [c_bound] fbN_le

/-- One branch of `FIRSTBITNZ`: `x`'s top set bit is among bits `s ..< s + 8`. -/
theorem fb_branch {x s c : Nat} (hc : c + s = 56) (h1 : 2 ^ s ≤ x) (h2 : x < 2 ^ (s + 8)) :
    c + lbN (x >>> s) < 64 ∧ x.testBit (63 - (c + lbN (x >>> s))) = true := by
  have hy1 : 1 ≤ x >>> s := by
    rw [Nat.shiftRight_eq_div_pow]; exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos s)).mpr (by omega)
  have hy2 : x >>> s < 256 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)]
    have e : 2 ^ (s + 8) = 256 * 2 ^ s := by rw [Nat.pow_add, Nat.mul_comm]
    omega
  obtain ⟨hl, ht⟩ := lbN_spec hy1 hy2
  refine ⟨by omega, ?_⟩
  have e : 63 - (c + lbN (x >>> s)) = s + (7 - lbN (x >>> s)) := by omega
  rw [e, ← Nat.testBit_shiftRight]; exact ht

/-- A nonzero mask test of `x` whose mask has no bit below `s`: `x ≥ 2 ^ s`. -/
theorem ge_of_and_ne {x M s : Nat} (h : x &&& M ≠ 0) (hM : ∀ i < s, M.testBit i = false) : 2 ^ s ≤ x := by
  refine Nat.not_lt.mp fun hx => h (Nat.eq_of_testBit_eq fun i => ?_)
  simp only [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < s
  · rw [hM i hi, Bool.and_false]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))), Bool.false_and]

/-- A zero mask test of `x < 2 ^ n` whose mask has the bits `k ..< n`: `x < 2 ^ k`. -/
theorem lt_of_and_eq {x n k M : Nat} (hx : x < 2 ^ n) (h : x &&& M = 0) (hM : ∀ i < n, k ≤ i → M.testBit i = true) :
    x < 2 ^ k :=
  lt_of_and_zero hx (by rw [h]; rfl) hM

/-- **`FIRSTBITNZ(x)`** (`fbN`) of `0 < x < 2 ^ 64` is a position of a set bit of `x`. -/
theorem fbN_spec {x : Nat} (h0 : x ≠ 0) (hx : x < 2 ^ 64) : fbN x < 64 ∧ x.testBit (63 - fbN x) = true := by
  unfold fbN
  split
  · rename_i hA
    have b32 : 2 ^ 32 ≤ x := ge_of_and_ne hA (by decide)
    split
    · rename_i hB
      have b48 : 2 ^ 48 ≤ x := ge_of_and_ne hB (by decide)
      split
      · rename_i hC
        have b56 : 2 ^ 56 ≤ x := ge_of_and_ne hC (by decide)
        have e : (x >>> 56) &&& 255 = x >>> 56 := by
          have : x >>> 56 < 2 ^ 8 := by
            rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 56)]; omega
          rw [show (255 : Nat) = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt this]
        rw [e]; exact fb_branch (by rfl) b56 hx
      · rename_i hC
        have u : x < 2 ^ 56 := lt_of_and_eq hx (by simpa using hC) (by decide)
        exact fb_branch (by rfl) b48 u
    · rename_i hB
      have u : x < 2 ^ 48 := lt_of_and_eq hx (by simpa using hB) (by decide)
      split
      · rename_i hD
        exact fb_branch (by rfl) (ge_of_and_ne hD (by decide)) u
      · rename_i hD
        exact fb_branch (by rfl) b32 (lt_of_and_eq u (by simpa using hD) (by decide))
  · rename_i hA
    have u : x < 2 ^ 32 := lt_of_and_eq hx (by simpa using hA) (by decide)
    split
    · rename_i hE
      have b16 : 2 ^ 16 ≤ x := ge_of_and_ne hE (by decide)
      split
      · rename_i hF
        exact fb_branch (by rfl) (ge_of_and_ne hF (by decide)) u
      · rename_i hF
        exact fb_branch (by rfl) b16 (lt_of_and_eq u (by simpa using hF) (by decide))
    · rename_i hE
      have u' : x < 2 ^ 16 := lt_of_and_eq u (by simpa using hE) (by decide)
      split
      · rename_i hG
        exact fb_branch (by rfl) (ge_of_and_ne hG (by decide)) u'
      · rename_i hG
        have h := fb_branch (x := x) (s := 0) (c := 56) rfl (by simpa using Nat.one_le_iff_ne_zero.mpr h0)
          (lt_of_and_eq u' (by simpa using hG) (by decide))
        simpa using h

/-- **Clearing the bit `FIRSTBITNZ` finds**: the bits of `x ^ 2 ^ (63 - fbN x)`
are `x`'s but that one, and the value is smaller. -/
theorem xor_fb {x : Nat} (h0 : x ≠ 0) (hx : x < 2 ^ 64) :
    (∀ i, (x ^^^ 2 ^ (63 - fbN x)).testBit i = (x.testBit i && i != 63 - fbN x)) ∧
      x ^^^ 2 ^ (63 - fbN x) < x ∧ x ^^^ 2 ^ (63 - fbN x) < 2 ^ 64 := by
  obtain ⟨hl, ht⟩ := fbN_spec h0 hx
  have hb : ∀ i, (x ^^^ 2 ^ (63 - fbN x)).testBit i = (x.testBit i && i != 63 - fbN x) := by
    intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases e : i = 63 - fbN x
    · subst e; simp [ht]
    · have : (63 - fbN x = i) = False := by simp; omega
      simp [this, e]
  refine ⟨hb, ?_, ?_⟩
  · -- `x` with its bit `63 - fbN x` cleared: a mask of `x`, other than `x`
    have hm : x ^^^ 2 ^ (63 - fbN x) = x &&& ((2 ^ 64 - 1) ^^^ 2 ^ (63 - fbN x)) := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [hb, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
      by_cases hi : i < 64
      · by_cases e : i = 63 - fbN x
        · subst e; simp [hi]
        · have : (63 - fbN x = i) = False := by simp; omega
          simp [this, e, hi]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]; simp
    have hle : x ^^^ 2 ^ (63 - fbN x) ≤ x := hm ▸ Nat.and_le_left
    have hne : x ^^^ 2 ^ (63 - fbN x) ≠ x := fun e => by
      have := hb (63 - fbN x); rw [e, ht] at this; simp at this
    omega
  · exact Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by omega) (by omega))

end VerifiedCC.Logic.VCG
