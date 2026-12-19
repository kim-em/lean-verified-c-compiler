/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Expr.Flat
import VerifiedCC.Proof.Select.Expr

/-!
# Lane C's flat evaluation, where defined, is `flatVal`

`Expr.flat_eq_flatVal`: wherever lane C's flat evaluation of an
expression (`Expr.feval`, `IR/Expr/Flat.lean`) is defined, `flatVal` (the
specification of selection's tiles, `Proof/Select/Expr.lean`) is defined
too, with the same bits. `feval` is undefined where the C operator is
(signed overflow, division by zero, `INT_MIN / -1`, out-of-range shifts);
`flatVal` only where the machine faults or the shift count is out of
range, so the implication goes one way.

The two evaluations index widths differently (`Sty.width t` and
`(Mx.width t).n`, equal for each type but not for a variable one), so
values cross by `toW`.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx

/-! ### Integers and their bit patterns -/

theorem ofInt_ival {n : Nat} (s : Bool) (x : BitVec n) : BitVec.ofInt n (ival s x) = x := by
  cases s <;> simp [ival, BitVec.ofInt_toInt, BitVec.ofInt_natCast, BitVec.ofNat_toNat]

theorem ival_inj {n : Nat} (s : Bool) {x y : BitVec n} : ival s x = ival s y ↔ x = y := by
  cases s <;> simp [ival, BitVec.toInt_inj, Int.ofNat_inj, BitVec.toNat_inj]

theorem ival_eq_zero {n : Nat} (s : Bool) (x : BitVec n) : ival s x = 0 ↔ x = 0 := by
  have := ival_inj s (x := x) (y := 0)
  cases s <;> simp_all [ival]

theorem ofInt_wrapU (n : Nat) (z : Int) : BitVec.ofInt n (C.wrapU n z) = BitVec.ofInt n z := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, C.wrapU]
  have : ((2 : Int) ^ n) = ((2 ^ n : Nat) : Int) := by norm_cast
  rw [this, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]

theorem checkS_some {n : Nat} {z r : Int} (h : C.checkS n z = some r) : r = z ∧ C.FitsSigned n z := by
  unfold C.checkS at h; split at h <;> simp_all

theorem ofInt_sub {n : Nat} (x y : Int) : BitVec.ofInt n (x - y) = BitVec.ofInt n x - BitVec.ofInt n y := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

/-! ### Operators -/

theorem not_intMin_div {n : Nat} (hn : 0 < n) {x y : BitVec n} (h : C.FitsSigned n (x.toInt.tdiv y.toInt)) :
    ¬ (x = BitVec.intMin n ∧ y = BitVec.allOnes n) := by
  rintro ⟨rfl, rfl⟩
  have h1 : (BitVec.intMin n).toInt = -((2 ^ (n - 1) : Nat) : Int) := by
    rw [BitVec.toInt_intMin, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
  have h2 : (BitVec.allOnes n).toInt = -1 := by rw [BitVec.toInt_allOnes]; simp [hn]
  rw [h1, h2, Int.tdiv_neg, Int.neg_tdiv, Int.tdiv_one, Int.neg_neg] at h
  have := h.2
  push_cast at this
  omega

theorem sdiv_toInt {n : Nat} (hn : 0 < n) {x y : BitVec n} (h : C.FitsSigned n (x.toInt.tdiv y.toInt)) :
    (x.sdiv y).toInt = x.toInt.tdiv y.toInt := by
  apply BitVec.toInt_sdiv_of_ne_or_ne
  have := not_intMin_div hn h
  rw [BitVec.neg_one_eq_allOnes]
  by_cases hx : x = BitVec.intMin n
  · exact .inr fun hy => this ⟨hx, hy⟩
  · exact .inl hx

theorem binVal_of_arith {n : Nat} (hn : 0 < n) (s : Bool) (op : IntBin) (x y : BitVec n) (r : Int)
    (h : C.intArith op.op s n (ival s x) (ival s y) = some r) : binVal s op x y = some (BitVec.ofInt n r) := by
  cases op with
  | add =>
    simp only [IntBin.op, C.intArith] at h
    cases s
    · simp at h; subst h; simp [binVal, ofInt_wrapU, BitVec.ofInt_add, ofInt_ival]
    · simp at h; obtain ⟨rfl, -⟩ := checkS_some h; simp [binVal, BitVec.ofInt_add, ofInt_ival]
  | sub =>
    simp only [IntBin.op, C.intArith] at h
    cases s
    · simp at h; subst h; simp [binVal, ofInt_wrapU, ofInt_sub, ofInt_ival]
    · simp at h; obtain ⟨rfl, -⟩ := checkS_some h; simp [binVal, ofInt_sub, ofInt_ival]
  | mul =>
    simp only [IntBin.op, C.intArith] at h
    cases s
    · simp at h; subst h; simp [binVal, ofInt_wrapU, BitVec.ofInt_mul, ofInt_ival]
    · simp at h; obtain ⟨rfl, -⟩ := checkS_some h; simp [binVal, BitVec.ofInt_mul, ofInt_ival]
  | and | or | xor =>
    simp only [IntBin.op, C.intArith, ofInt_ival, Option.some.injEq] at h
    subst h
    exact congrArg some (ofInt_ival s _).symm
  | div =>
    simp only [IntBin.op, C.intArith] at h
    split at h; · simp at h
    rename_i hy0
    have hy : y ≠ 0 := fun e => hy0 ((ival_eq_zero s y).2 e)
    cases s
    · simp at h; subst h
      simp only [binVal, hy, Bool.false_eq_true, false_and, ↓reduceIte, ival]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [← Int.natCast_ediv, BitVec.ofInt_natCast, BitVec.toNat_ofNat, show (x.udiv y).toNat = (x / y).toNat from rfl, BitVec.toNat_udiv,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]
    · simp at h
      have ⟨hr, hf⟩ := checkS_some h
      subst hr
      simp only [ival, ↓reduceIte] at hf ⊢
      simp only [binVal, hy, true_and, ↓reduceIte, not_intMin_div hn hf, ← sdiv_toInt hn hf, BitVec.ofInt_toInt]
  | rem =>
    simp only [IntBin.op, C.intArith] at h
    split at h; · simp at h
    rename_i hy0
    have hy : y ≠ 0 := fun e => hy0 ((ival_eq_zero s y).2 e)
    cases s
    · simp at h; subst h
      simp only [binVal, hy, Bool.false_eq_true, false_and, ↓reduceIte, ival]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [← Int.natCast_emod, BitVec.ofInt_natCast, BitVec.toNat_ofNat, show (x.umod y).toNat = (x % y).toNat from rfl, BitVec.toNat_umod,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt)]
    · simp only [↓reduceIte, ival] at h
      split at h
      · rename_i hf
        simp at h; subst h
        simp only [binVal, hy, true_and, ↓reduceIte, not_intMin_div hn hf, ← BitVec.toInt_srem, BitVec.ofInt_toInt]
      · simp at h

theorem ival_nonneg {n : Nat} (s : Bool) (y : BitVec n) (h : 0 ≤ ival s y) :
    (s ∧ y.msb) = False ∧ ival s y = y.toNat := by
  cases s
  · simp [ival]
  · simp only [ival, ↓reduceIte] at h ⊢
    have hm : y.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.2 (BitVec.toInt_pos_iff.1 h)
    simp [hm, BitVec.toInt_eq_toNat_of_msb hm]

theorem count_of {n n' : Nat} (s' : Bool) (y : BitVec n') (hb : ¬ (ival s' y < 0 ∨ (n : Int) ≤ ival s' y)) :
    countVal s' y = some y.toNat ∧ ival s' y = y.toNat ∧ y.toNat < n := by
  have ⟨h1, h2⟩ := ival_nonneg s' y (by omega)
  refine ⟨?_, h2, by omega⟩
  simp only [countVal]
  simp [h1]

theorem ofNat_mul_pow {n : Nat} (x : BitVec n) (c : Nat) : BitVec.ofNat n (x.toNat * 2 ^ c) = x <<< c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem ofInt_wrapS (n : Nat) (z : Int) : BitVec.ofInt n (C.wrapS n z) = BitVec.ofInt n z := by
  unfold C.wrapS; exact BitVec.ofInt_toInt

theorem ofInt_toInt_mul_pow {n : Nat} (x : BitVec n) (c : Nat) : BitVec.ofInt n (x.toInt * 2 ^ c) = x <<< c := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow, show ((2 : Int) ^ c) = ((2 ^ c : Nat) : Int) by push_cast; rfl, BitVec.ofInt_natCast,
    BitVec.toNat_ofNat]

theorem ofNat_div_pow {n : Nat} (x : BitVec n) (c : Nat) : BitVec.ofNat n (x.toNat / 2 ^ c) = x >>> c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

/-- `flatVal`'s shift. -/
def shiftVal {n : Nat} (s : Bool) : Shift → BitVec n → Nat → BitVec n
  | .shl, x, c => x <<< c
  | .shr, x, c => if s then x.sshiftRight c else x >>> c

theorem shift_of_arith {n n' : Nat} (s s' : Bool) (op : Shift) (x : BitVec n) (y : BitVec n') (r : Int)
    (h : C.intArith op.op s n (ival s x) (ival s' y) = some r) :
    countVal s' y = some y.toNat ∧ y.toNat < n ∧
      shiftVal s op x y.toNat = BitVec.ofInt n r := by
  cases op with
  | shl =>
    simp only [Shift.op, C.intArith] at h
    split at h; · simp at h
    rename_i hb
    obtain ⟨hc, hv, hlt⟩ := count_of (n := n) s' y hb
    refine ⟨hc, hlt, ?_⟩
    rw [hv, Int.toNat_natCast] at h
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, ival] at h
      subst h
      rw [ofInt_wrapU, show ((x.toNat : Int) * 2 ^ y.toNat) = ((x.toNat * 2 ^ y.toNat : Nat) : Int) by push_cast; rfl,
        BitVec.ofInt_natCast, ofNat_mul_pow]; rfl
    · simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      rw [ofInt_wrapS, show ival true x = x.toInt from rfl, ofInt_toInt_mul_pow]; rfl
  | shr =>
    simp only [Shift.op, C.intArith] at h
    split at h; · simp at h
    rename_i hb
    obtain ⟨hc, hv, hlt⟩ := count_of (n := n) s' y hb
    refine ⟨hc, hlt, ?_⟩
    rw [hv, Int.toNat_natCast, Option.some.injEq] at h
    subst h
    cases s
    · simp only [shiftVal, Bool.false_eq_true, ↓reduceIte, ival]
      rw [show ((x.toNat : Int) / 2 ^ y.toNat) = ((x.toNat / 2 ^ y.toNat : Nat) : Int) by push_cast; rfl,
        BitVec.ofInt_natCast, ofNat_div_pow]
    · simp only [shiftVal, ↓reduceIte, ival]
      rw [← BitVec.ofInt_toInt (x := x.sshiftRight y.toNat), BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
      push_cast; rfl


/-- `flatVal`'s unary operators. -/
def unVal {n : Nat} : IntUn → BitVec n → BitVec n
  | .neg, x => - x
  | .not, x => ~~~ x

theorem un_of_arith {n : Nat} (s : Bool) (op : IntUn) (x : BitVec n) (r : Int)
    (h : C.intUnary op.op s n (ival s x) = some r) : unVal op x = BitVec.ofInt n r := by
  cases op with
  | neg =>
    simp only [IntUn.op, C.intUnary] at h
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h; rw [ofInt_wrapU, BitVec.ofInt_neg, ofInt_ival]; rfl
    · simp only [↓reduceIte] at h
      obtain ⟨rfl, -⟩ := checkS_some h
      rw [BitVec.ofInt_neg, ofInt_ival]; rfl
  | not =>
    simp only [IntUn.op, C.intUnary, ofInt_ival, Option.some.injEq] at h
    subst h
    exact (ofInt_ival s _).symm

theorem cmp_num {n : Nat} (s : Bool) (op : Cmp) (x y : BitVec n) :
    C.cmpNum op.op (ival s x) (ival s y) = cmpVal s op x y := by
  have e1 : decide (ival s x = ival s y) = (x == y) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]; exact ival_inj s
  cases op
  · exact e1
  · simp only [Cmp.op, C.cmpNum, cmpVal, decide_not, e1]; rfl
  all_goals cases s <;> simp only [Cmp.op, C.cmpNum, cmpVal, ival, ↓reduceIte, Bool.false_eq_true]
  all_goals first
    | exact (Bool.eq_iff_iff.2 (by rw [decide_eq_true_iff]; exact BitVec.slt_iff_toInt_lt.symm))
    | exact (Bool.eq_iff_iff.2 (by rw [decide_eq_true_iff]; exact BitVec.sle_iff_toInt_le.symm))
    | exact (Bool.eq_iff_iff.2 (by rw [decide_eq_true_iff, Int.ofNat_lt]; exact BitVec.ult_iff_toNat_lt.symm))
    | exact (Bool.eq_iff_iff.2 (by rw [decide_eq_true_iff, Int.ofNat_le]; exact BitVec.ule_iff_toNat_le.symm))

theorem lnot_num {n : Nat} (s : Bool) (x : BitVec n) : (ival s x == 0) = decide (x = 0) := by
  have := ival_eq_zero s x
  by_cases h : x = 0 <;> simp_all

theorem conv_ofInt {n m : Nat} (s : Bool) (x : BitVec n) :
    BitVec.ofInt m (ival s x) = if m ≤ n then x.setWidth m else if s then x.signExtend m else x.setWidth m := by
  cases s
  · simp [ival, BitVec.ofInt_natCast, BitVec.ofNat_toNat]
  · simp only [ival, ↓reduceIte]
    split
    · rename_i h; rw [← BitVec.signExtend_eq_setWidth_of_le x h]; rfl
    · rfl

/-! ### The theorem -/

theorem Expr.flat_eq_flatVal (sym : SymRef → Option Nat) (slot : SlotId → Option Nat) (env : FTemps) :
    ∀ {t : Sty} (e : Expr t) (v : BitVec t.width), e.feval sym slot env = some v →
      flatVal (ofFTemps env) ⟨slot, sym⟩ e = some (toW v) := by
  intro t e
  induction e with
  | temp x => intro v h; simp only [Expr.feval, Option.some.injEq] at h; subst h; rfl
  | const c => intro v h; simp only [Expr.feval, Option.some.injEq] at h; subst h; rfl
  | @bin w s op a b iha ihb =>
    intro v h
    simp only [Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, r, hr, rfl⟩ := h
    have hn : 0 < w.n := by cases w <;> decide
    simp only [flatVal, iha x hx, ihb y hy, Option.bind_eq_bind, Option.bind_some]
    exact binVal_of_arith hn s op x y r hr
  | @shift w w' s s' op a n iha ihn =>
    intro v h
    simp only [Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, r, hr, rfl⟩ := h
    obtain ⟨hc, hlt, he⟩ := shift_of_arith s s' op x y r hr
    simp only [flatVal, iha x hx, ihn y hy, Option.bind_eq_bind, Option.bind_some]
    have hc' : countVal s' (toW (t := .int w' s') y) = some y.toNat := hc
    simp only [hc', Option.bind_some, hlt, ↓reduceIte, ← he]
    cases op <;> rfl
  | @un w s op a iha =>
    intro v h
    simp only [Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, r, hr, rfl⟩ := h
    simp only [flatVal, iha x hx, Option.map_some]
    rw [← un_of_arith s op x r hr]
    cases op <;> rfl
  | @cmp w s op a b iha ihb =>
    intro v h
    simp only [Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    injection h with h; subst h
    simp only [flatVal, iha x hx, ihb y hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    have : cmpVal s op (toW (t := .int w s) x) (toW (t := .int w s) y) = C.cmpNum op.op (ival s x) (ival s y) :=
      (cmp_num s op x y).symm
    rw [this]; rfl
  | @lnot w s a iha =>
    intro v h
    simp only [Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨x, hx, h⟩ := h
    injection h with h; subst h
    simp only [flatVal, iha x hx, Option.map_some]
    have : (ival s x == 0) = decide (x = 0) := lnot_num s x
    simp only [boolBits, this]
    show some (if x = (0 : BitVec (Sty.int w s).width) then (1 : BitVec 32) else 0) = some (if decide (x = 0) then 1 else 0)
    by_cases hx0 : x = 0 <;> simp [hx0]
  | @conv w w' s s' a iha =>
    intro v h
    simp only [Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp only [flatVal, iha x hx, Option.map_some]
    exact congrArg some (conv_ofInt s x).symm
  | sym g => intro v h; exact h
  | slot s => intro v h; exact h
  | null => intro v h; simp only [Expr.feval, Option.some.injEq] at h; subst h; rfl
  | @fconst f b => intro v h; simp only [Expr.feval, Option.some.injEq] at h; subst h; rfl
  | @fneg f a iha =>
    intro v h
    simp only [Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, r, hr, hb⟩ := h
    simp only [flatVal, iha x hx, Option.bind_eq_bind, Option.bind_some, ofW_toW, hr, hb, Option.pure_def]
  | @fcmp f op a b iha ihb =>
    intro v h
    simp only [Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨x, hx, y, hy, c, hc, h⟩ := h
    injection h with h; subst h
    simp only [flatVal, iha x hx, ihb y hy, Option.bind_eq_bind, Option.bind_some, ofW_toW, hc, Option.pure_def]
    rfl
  | @ftruth f a iha =>
    intro v h
    simp only [Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨x, hx, c, hc, h⟩ := h
    injection h with h; subst h
    simp only [flatVal, iha x hx, Option.bind_eq_bind, Option.bind_some, ofW_toW, hc, Option.pure_def]
    rfl
  | @itof w s f a iha =>
    intro v h
    simp only [Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, hb⟩ := h
    simp only [flatVal, iha x hx, Option.bind_eq_bind, Option.bind_some, ofW_toW, hb, Option.pure_def]
  | @ftoi f w s a iha =>
    intro v h
    simp only [Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, r, hr, rfl⟩ := h
    simp only [flatVal, iha x hx, Option.bind_eq_bind, Option.bind_some, ofW_toW, hr, Option.pure_def]
    rfl

end VerifiedCC.Backend.X64.Select
