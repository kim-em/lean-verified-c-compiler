/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.MatchTemps

/-!
# Integer values in range of their lowered type

The match relation records that an integer-typed lowered result holds an
integer in range of its type (`MatchExpr.TyOK`, `Sty.IntFits`). The facts
it needs: the results of the lowered integer operators (`intFits_intArith`,
`intFits_intUnary`), conversions (`intFits_convTo`), constants
(`intFits_constVal`), truth values (`intFits_bool`) and bit patterns
(`intFits_bitvec`) are in range.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open VerifiedCC.IR LeanCFrontend.Ast

theorem bits_ge8 (w : Bits) : 8 ≤ w.n := by cases w <;> decide

theorem two_pow_pos (n : Nat) : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)

theorem two_pow_pred {n : Nat} (h : 1 ≤ n) : (2 : Int) ^ n = 2 * 2 ^ (n - 1) := by
  rw [show n = (n - 1) + 1 by omega, Int.pow_succ]; simp [Int.mul_comm]

theorem fitsSigned_toInt {n : Nat} (x : BitVec n) : C.FitsSigned n x.toInt := by
  unfold C.FitsSigned
  exact ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩

theorem intFits_bitvec (w : Bits) (s : Bool) (r : BitVec w.n) :
    Sty.IntFits w s (if s then r.toInt else (r.toNat : Int)) := by
  cases s
  · simp only [Sty.IntFits, Bool.false_eq_true, ite_false]
    exact ⟨by omega, by exact_mod_cast r.isLt⟩
  · simp only [Sty.IntFits, ite_true]; exact fitsSigned_toInt r

theorem wrapU_fits (n : Nat) (x : Int) : 0 ≤ C.wrapU n x ∧ C.wrapU n x < 2 ^ n := by
  have := two_pow_pos n
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ this⟩

theorem intFits_convTo (w : Bits) (s : Bool) (x : Int) : Sty.IntFits w s (convTo w s x) := by
  cases s
  · simp only [Sty.IntFits, convTo, Bool.false_eq_true, ite_false]; exact wrapU_fits _ x
  · simp only [Sty.IntFits, convTo, ite_true, C.wrapS]; exact fitsSigned_toInt _

theorem intFits_constVal {w : Bits} (s : Bool) (v : BitVec w.n) : Sty.IntFits w s (constVal s v) := by
  have := intFits_bitvec w s v
  cases s <;> simpa [constVal] using this

theorem intFits_bool (w : Bits) (s : Bool) (b : Bool) : Sty.IntFits w s (if b then 1 else 0) := by
  cases w <;> cases s <;> cases b <;> simp [Sty.IntFits, C.FitsSigned, Bits.n]

theorem intFits_ite (w : Bits) (s : Bool) (c : Prop) [Decidable c] : Sty.IntFits w s (if c then 1 else 0) := by
  by_cases h : c
  · simpa [h] using intFits_bool w s true
  · simpa [h] using intFits_bool w s false

theorem intFits_zero (w : Bits) (s : Bool) : Sty.IntFits w s 0 := by simpa using intFits_bool w s false

theorem intFits_one (w : Bits) (s : Bool) : Sty.IntFits w s 1 := by simpa using intFits_bool w s true

theorem intFits_checkS {w : Bits} {x z : Int} (h : C.checkS w.n x = some z) : Sty.IntFits w true z := by
  unfold C.checkS at h; split at h
  · cases h; simpa [Sty.IntFits]
  · cases h

theorem checkS_fits {n : Nat} {x z : Int} (h : C.checkS n x = some z) : C.FitsSigned n z := by
  unfold C.checkS at h; split at h
  · cases h; assumption
  · cases h

theorem wrapU_fits' {w : Bits} {x z : Int} (h : some (C.wrapU w.n x) = some z) : Sty.IntFits w false z := by
  cases h; exact wrapU_fits _ _

theorem wrapS_fits' (w : Bits) (x : Int) : Sty.IntFits w true (C.wrapS w.n x) := by
  simpa [C.wrapS] using intFits_bitvec w true (BitVec.ofInt w.n x)

theorem bit_fits (w : Bits) (s : Bool) {z : Int} (r : BitVec w.n) (h : some (if s then r.toInt else (r.toNat : Int)) = some z) :
    Sty.IntFits w s z := by
  cases h; exact intFits_bitvec w s r

/-- Floor division by a positive number keeps a value of the type in
range. -/
theorem ediv_fits {w : Bits} {s : Bool} {a d : Int} (ha : Sty.IntFits w s a) (hd : 0 < d) : Sty.IntFits w s (a / d) := by
  have h1 : 0 ≤ a → 0 ≤ a / d ∧ a / d ≤ a := fun h => ⟨Int.ediv_nonneg h (by omega), Int.ediv_le_self _ h⟩
  have h2 : a < 0 → a ≤ a / d ∧ a / d < 1 := fun h =>
    ⟨(Int.le_ediv_iff_mul_le hd).2 (by
        have := Int.mul_le_mul_of_nonpos_left (a := a) (b := d) (c := 1) (by omega) (by omega)
        simpa using this),
      Int.ediv_lt_of_lt_mul hd (by omega)⟩
  have hp := two_pow_pos (w.n - 1)
  cases s <;> simp only [Sty.IntFits, C.FitsSigned, Bool.false_eq_true, ite_false, ite_true] at ha ⊢ <;>
    by_cases h0 : 0 ≤ a
  all_goals first
    | (have := h1 h0; omega)
    | (have := h2 (by omega); omega)

/-- **The results of the integer operators** are in range of the type,
when the operands are (the shifted operand only, for a shift). -/
theorem intFits_intArith {op : ArithOp} {w : Bits} {s : Bool} {a b z : Int} (ha : Sty.IntFits w s a)
    (hb : Sty.IntFits w s b ∨ op = .shl ∨ op = .shr) (h : C.intArith op s w.n a b = some z) : Sty.IntFits w s z := by
  have hp := two_pow_pos (w.n - 1)
  have hp2 := two_pow_pred (n := w.n) (by have := bits_ge8 w; omega)
  unfold C.intArith at h
  cases op
  case add | sub | mul =>
    cases s
    · exact wrapU_fits' h
    · exact checkS_fits h
  case shl =>
    simp only at h; split at h
    · cases h
    · cases s
      · exact wrapU_fits' h
      · simp only [ite_true, Option.some.injEq] at h
        subst h; exact wrapS_fits' w _
  case shr =>
    simp only at h; split at h
    · cases h
    · cases h; exact ediv_fits ha (two_pow_pos _)
  case bitAnd | bitOr | bitXor => exact bit_fits w s _ h
  case div =>
    have hb' : Sty.IntFits w s b := by rcases hb with hb | hb | hb <;> first | exact hb | cases hb
    simp only at h; split at h
    · cases h
    · cases s
      · simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h; subst h
        simp only [Sty.IntFits, Bool.false_eq_true, ite_false] at ha hb' ⊢
        exact ⟨Int.ediv_nonneg ha.1 hb'.1, Int.lt_of_le_of_lt (Int.ediv_le_self _ ha.1) ha.2⟩
      · exact checkS_fits h
  case rem =>
    have hb' : Sty.IntFits w s b := by rcases hb with hb | hb | hb <;> first | exact hb | cases hb
    simp only at h; split at h
    · cases h
    · rename_i hb0
      cases s
      · simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h; subst h
        simp only [Sty.IntFits, Bool.false_eq_true, ite_false] at hb' ⊢
        exact ⟨Int.emod_nonneg _ hb0, Int.lt_of_lt_of_le (Int.emod_lt_of_pos _ (by omega)) (by omega)⟩
      · simp only [ite_true] at h; split at h
        · simp only [Option.some.injEq] at h; subst h
          simp only [Sty.IntFits, C.FitsSigned, ite_true] at hb' ⊢
          by_cases hbp : 0 < b
          · have := Int.tmod_lt_of_pos a hbp; have := Int.lt_tmod_of_pos a hbp; omega
          · rw [← Int.tmod_neg]
            have := Int.tmod_lt_of_pos a (b := -b) (by omega)
            have := Int.lt_tmod_of_pos a (b := -b) (by omega); omega
        · cases h

theorem intFits_intUnary {op : UnaryArith} {w : Bits} {s : Bool} {a z : Int}
    (h : C.intUnary op s w.n a = some z) : Sty.IntFits w s z := by
  unfold C.intUnary at h
  cases op
  · cases s
    · exact wrapU_fits' h
    · exact checkS_fits h
  · exact bit_fits w s _ h

/-! ### Loaded integers -/

theorem natOfBytes_lt : ∀ bs : List (BitVec 8), C.natOfBytes bs < 2 ^ (8 * bs.length)
  | [] => by simp [C.natOfBytes]
  | b :: bs => by
    have ih := natOfBytes_lt bs
    have hb := b.isLt
    have e : 2 ^ (8 * (b :: bs).length) = 2 ^ (8 * bs.length) * 256 := by
      rw [List.length_cons, show 8 * (bs.length + 1) = 8 * bs.length + 8 by omega, Nat.pow_add]
    rw [e]
    show b.toNat + 256 * C.natOfBytes bs < _
    have h2 : C.natOfBytes bs + 1 ≤ 2 ^ (8 * bs.length) := ih
    have h3 := Nat.mul_le_mul_left 256 h2
    rw [Nat.mul_comm (2 ^ _)]
    have : b.toNat < 256 := hb
    omega

theorem length_of_mapM {α β : Type} {g : α → Option β} : ∀ {l : List α} {bs : List β}, l.mapM g = some bs →
    bs.length = l.length
  | [], bs, h => by simp at h; subst h; rfl
  | a :: l, bs, h => by
    cases hg : g a with
    | none => simp [List.mapM_cons, hg] at h
    | some b =>
      cases hl : l.mapM g with
      | none => simp [List.mapM_cons, hg, hl] at h
      | some bs' =>
        simp [List.mapM_cons, hg, hl] at h; subst h
        simp [length_of_mapM hl]

theorem bytes_n (w : Bits) : 8 * w.bytes = w.n := by cases w <;> rfl

theorem intOfBytes_fits {w : Bits} {s : Bool} {ints : List (BitVec 8)} (h : ints.length = w.bytes) :
    Sty.IntFits w s (C.intOfBytes s ints) := by
  have e : 8 * ints.length = w.n := by rw [h, bytes_n]
  cases s
  · simp only [C.intOfBytes, Bool.false_eq_true, ite_false, Sty.IntFits]
    have := natOfBytes_lt ints
    rw [e] at this
    exact ⟨by omega, by exact_mod_cast this⟩
  · simp only [C.intOfBytes, ite_true, Sty.IntFits]
    rw [e]; exact fitsSigned_toInt _

end VerifiedCC.Proof.Lower
