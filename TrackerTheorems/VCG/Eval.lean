/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Attr
import TrackerTheorems.VCG.Rules

/-!
# The value lemmas of `c_val`

Each lemma gives the value of one node from the values of its operands,
preferably in a simplified form (when none applies, the fallbacks
`cv_refl` and `wi_refl` keep `convInt` or `wrapInt` in the result): `x + y` for a signed sum in range (C17 6.5p5),
`(x + y) % 2 ^ w` for an unsigned one out of range (6.2.5p9), for a
right shift either a natural shift `((n >>> k : Nat) : Int)` (`ia_shr_n`,
a computed nonnegative operand) or `x / 2 ^ k` (`ia_shr`, which also
covers a negative signed operand by the target's arithmetic shift, an
implementation-defined choice of 6.5.7p5), the
bits of the operands as naturals for `&` of nonnegative operands in range
(otherwise the two's-complement reading of the bit vector, which can be
negative for signed operands). Conversions to an integer type
other than `_Bool` keep values in its range (6.3.1.3); to `_Bool`, zero
is 0 and any other value 1 (6.3.1.2p1). A conditional `c ? t : e` has the value
`if x ≠ 0 then zt else ze` (6.5.15p4), `zt` and `ze` the values of the
arms as the frontend elaborates them, converted to the result type
(6.5.15p5), evaluated as an expression of
`CS` (`CondEval.lean`).

The width facts of the x86-64 target are in the simp set `c_norm`.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

section
variable {X : Ctx} {m : Mem}

/-! ### Nodes -/

@[c_val] theorem ev_const {v : Int} {t : QualType} {cat : ValueCat} {l : SrcPos} :
    pureVal X m (.mk (.intConst v) t cat l) = some v := by simp [pureVal]

@[c_val] theorem ev_arith {o : ArithOp} {k : ArithKind} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat}
    {l : SrcPos} {s : Bool} {w : Nat} {x y z : Int} (ha : intTy a.ty = true) (hb : intTy b.ty = true)
    (hk : arithIntOf k = some (s, w)) (hx : pureVal X m a = some x) (hy : pureVal X m b = some y)
    (hz : intArith o s w x y = some z) : pureVal X m (.mk (.arith o k a b fe) ty cat l) = some z := by
  simp [pureVal, ha, hb, hk, hx, hy, hz]

@[c_val] theorem ev_cmp {o : CmpOp} {k : CmpKind} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat}
    {l : SrcPos} {x y : Int} (hk : cmpIsInt k = true) (ha : intTy a.ty = true) (hb : intTy b.ty = true)
    (hx : pureVal X m a = some x) (hy : pureVal X m b = some y) :
    pureVal X m (.mk (.cmp o k a b fe) ty cat l) = some (if cmpNum o x y then 1 else 0) := by
  simp [pureVal, hk, ha, hb, hx, hy]

@[c_val] theorem ev_conv {k : ConvKind} {e : Ast.Expr} {f₁ f₂ : Bool} {rp} {ty : QualType} {cat : ValueCat}
    {l : SrcPos} {k₂ : IntKind} {x z : Int} (hk' : k ≠ .lvalue) (hk : intConvKind k = true) (he : intTy e.ty = true)
    (hty : ty.ty = .int k₂) (hx : pureVal X m e = some x) (hz : convInt X.L.target k₂ x = z) :
    pureVal X m (.mk (.conv k e f₁ f₂ rp) ty cat l) = some z := by
  subst hz; cases k <;> simp_all [pureVal, intConvKind]

@[c_val] theorem ev_unary {op : UnaryArith} {k : ArithKind} {a : Ast.Expr} {ty : QualType} {cat : ValueCat}
    {l : SrcPos} {s : Bool} {w : Nat} {x z : Int} (ha : intTy a.ty = true) (hk : arithIntOf k = some (s, w))
    (hx : pureVal X m a = some x) (hz : intUnary op s w x = some z) :
    pureVal X m (.mk (.unary op k a) ty cat l) = some z := by
  simp [pureVal, ha, hk, hx, hz]

@[c_val] theorem ev_logNot {a : Ast.Expr} {ty : QualType} {cat : ValueCat} {l : SrcPos} {x : Int}
    (ha : intTy a.ty = true) (hx : pureVal X m a = some x) :
    pureVal X m (.mk (.logNot a) ty cat l) = some (if x = 0 then 1 else 0) := by
  simp [pureVal, ha, hx]

end

attribute [c_val] FrB.pureVal FrB.ptrVal pv_ptrIdx pv_globIdx
attribute [c_val_low] pv_ptrIdxI pv_globIdxI

/-! ### Integer arithmetic -/

@[c_val] theorem ia_add_s {w : Nat} {x y : Int} (h0 : -2 ^ (w - 1) ≤ x + y) (h1 : x + y < 2 ^ (w - 1)) :
    intArith .add true w x y = some (x + y) := by simp [intArith, checkS, FitsSigned, h0, h1]

@[c_val] theorem ia_sub_s {w : Nat} {x y : Int} (h0 : -2 ^ (w - 1) ≤ x - y) (h1 : x - y < 2 ^ (w - 1)) :
    intArith .sub true w x y = some (x - y) := by simp [intArith, checkS, FitsSigned, h0, h1]

@[c_val] theorem ia_mul_s {w : Nat} {x y : Int} (h0 : -2 ^ (w - 1) ≤ x * y) (h1 : x * y < 2 ^ (w - 1)) :
    intArith .mul true w x y = some (x * y) := by simp [intArith, checkS, FitsSigned, h0, h1]

@[c_val] theorem ia_add_u {w : Nat} {x y : Int} (h0 : 0 ≤ x + y) (h1 : x + y < 2 ^ w) :
    intArith .add false w x y = some (x + y) := by simp [intArith, wrapU_of_lt h0 h1]

@[c_val] theorem ia_sub_u {w : Nat} {x y : Int} (h0 : 0 ≤ x - y) (h1 : x - y < 2 ^ w) :
    intArith .sub false w x y = some (x - y) := by simp [intArith, wrapU_of_lt h0 h1]

@[c_val] theorem ia_mul_u {w : Nat} {x y : Int} (h0 : 0 ≤ x * y) (h1 : x * y < 2 ^ w) :
    intArith .mul false w x y = some (x * y) := by simp [intArith, wrapU_of_lt h0 h1]

@[c_val_low] theorem ia_add_uw {w : Nat} {x y : Int} : intArith .add false w x y = some ((x + y) % 2 ^ w) := by
  simp [intArith, wrapU]

@[c_val_low] theorem ia_sub_uw {w : Nat} {x y : Int} : intArith .sub false w x y = some ((x - y) % 2 ^ w) := by
  simp [intArith, wrapU]

@[c_val_low] theorem ia_mul_uw {w : Nat} {x y : Int} : intArith .mul false w x y = some ((x * y) % 2 ^ w) := by
  simp [intArith, wrapU]

@[c_val] theorem ia_div_u {w : Nat} {x y : Int} (hy : y ≠ 0) : intArith .div false w x y = some (x / y) := by
  simp [intArith, hy]

@[c_val] theorem ia_rem_u {w : Nat} {x y : Int} (hy : y ≠ 0) : intArith .rem false w x y = some (x % y) := by
  simp [intArith, hy]

@[c_val] theorem ia_div_s {w : Nat} {x y : Int} (hy : y ≠ 0) (h0 : -2 ^ (w - 1) ≤ x.tdiv y)
    (h1 : x.tdiv y < 2 ^ (w - 1)) : intArith .div true w x y = some (x.tdiv y) := by
  simp [intArith, hy, checkS, FitsSigned, h0, h1]

@[c_val] theorem ia_rem_s {w : Nat} {x y : Int} (hy : y ≠ 0) (h0 : -2 ^ (w - 1) ≤ x.tdiv y)
    (h1 : x.tdiv y < 2 ^ (w - 1)) : intArith .rem true w x y = some (x.tmod y) := by
  simp [intArith, hy, FitsSigned, h0, h1]

/-- `>>` of a nonnegative value: a natural. -/
@[c_val] theorem ia_shr_n {s : Bool} {w : Nat} {x y : Int} (hx : 0 ≤ x) (h0 : 0 ≤ y) (h1 : y < w) :
    intArith .shr s w x y = some ((x.toNat >>> y.toNat : Nat) : Int) := by
  simp only [intArith, show ¬ (y < 0 ∨ (w : Int) ≤ y) from by omega, ↓reduceIte, Nat.shiftRight_eq_div_pow]
  push_cast; rw [Int.toNat_of_nonneg hx]

@[c_val] theorem ia_shr {s : Bool} {w : Nat} {x y : Int} (h0 : 0 ≤ y) (h1 : y < w) :
    intArith .shr s w x y = some (x / 2 ^ y.toNat) := by
  simp only [intArith, show ¬ (y < 0 ∨ (w : Int) ≤ y) from by omega, ↓reduceIte]

/-- `<<`, signed, of a product that fits: a nonnegative operand, or a
negative one whose product is at least `-2 ^ (w - 1)` (GCC's reading). -/
@[c_val] theorem ia_shl_s {w : Nat} {x y : Int} (hw : 0 < w) (h0 : 0 ≤ y) (h1 : y < w)
    (hx : 0 ≤ x ∨ -2 ^ (w - 1) ≤ x * 2 ^ y.toNat)
    (hx' : x * 2 ^ y.toNat < 2 ^ (w - 1)) : intArith .shl true w x y = some (x * 2 ^ y.toNat) := by
  simp only [intArith, show ¬ (y < 0 ∨ (w : Int) ≤ y) from by omega, ↓reduceIte]; simp only [Option.some.injEq]
  refine wrapS_of_fits hw ?_ hx'
  rcases hx with hx | hx
  · have : (0 : Int) ≤ x * 2 ^ y.toNat := Int.mul_nonneg hx (Int.pow_nonneg (by decide))
    have : (0 : Int) ≤ 2 ^ (w - 1) := Int.pow_nonneg (by decide); omega
  · exact hx

@[c_val] theorem ia_shl_u {w : Nat} {x y : Int} (h0 : 0 ≤ y) (h1 : y < w) (hx : 0 ≤ x)
    (hx' : x * 2 ^ y.toNat < 2 ^ w) : intArith .shl false w x y = some (x * 2 ^ y.toNat) := by
  simp only [intArith, show ¬ (y < 0 ∨ (w : Int) ≤ y) from by omega, ↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  exact wrapU_of_lt (Int.mul_nonneg hx (Int.pow_nonneg (by decide))) hx'

/-- `<<`, unsigned, reduced modulo `2 ^ w` (C17 6.5.7p4). -/
@[c_val_low] theorem ia_shl_uw {w : Nat} {x y : Int} (h0 : 0 ≤ y) (h1 : y < w) :
    intArith .shl false w x y = some ((x * 2 ^ y.toNat) % 2 ^ w) := by
  simp only [intArith, show ¬ (y < 0 ∨ (w : Int) ≤ y) from by omega, ↓reduceIte]; simp [wrapU]

/-- `<<`, signed, GCC's reading of the reduced product (`intArith`). -/
@[c_val_low] theorem ia_shl_sw {w : Nat} {x y : Int} (h0 : 0 ≤ y) (h1 : y < w) :
    intArith .shl true w x y = some (wrapS w (x * 2 ^ y.toNat)) := by
  simp only [intArith, show ¬ (y < 0 ∨ (w : Int) ≤ y) from by omega, ↓reduceIte]

theorem bv_ofInt_nat {w a : Nat} (ha : a < 2 ^ w) : BitVec.ofInt w (a : Int) = BitVec.ofNat w a := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt ha]

/-- `&` of two naturals below `2 ^ w`, unsigned. -/
@[c_val] theorem ia_and_u {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    intArith .bitAnd false w (a : Int) (b : Int) = some ((a &&& b : Nat) : Int) := by
  simp only [intArith, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  rw [bv_ofInt_nat ha, bv_ofInt_nat hb, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- `&` of two naturals below `2 ^ (w - 1)`, signed. -/
@[c_val] theorem ia_and_s {w a b : Nat} (hw : 0 < w) (ha : a < 2 ^ (w - 1)) (hb : b < 2 ^ (w - 1)) :
    intArith .bitAnd true w (a : Int) (b : Int) = some ((a &&& b : Nat) : Int) := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have ha' : a < 2 ^ w := by omega
  have hb' : b < 2 ^ w := by omega
  simp only [intArith, ↓reduceIte, Option.some.injEq]
  rw [bv_ofInt_nat ha', bv_ofInt_nat hb', BitVec.toInt_eq_toNat_cond, BitVec.toNat_and, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb']
  have hle : a &&& b ≤ a := Nat.and_le_left
  split
  · rfl
  · omega

/-- `&` of two nonnegative integers in range, as naturals. -/
@[c_val_low] theorem ia_and_u' {w : Nat} {x y : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ w) (h0' : 0 ≤ y) (h1' : y < 2 ^ w) :
    intArith .bitAnd false w x y = some ((x.toNat &&& y.toNat : Nat) : Int) := by
  have e1 : x = ((x.toNat : Nat) : Int) := (Int.toNat_of_nonneg h0).symm
  have e2 : y = ((y.toNat : Nat) : Int) := (Int.toNat_of_nonneg h0').symm
  have hc : ((2 : Int) ^ w) = ((2 ^ w : Nat) : Int) := by push_cast; rfl
  have h := ia_and_u (w := w) (a := x.toNat) (b := y.toNat) (by omega) (by omega)
  rwa [← e1, ← e2] at h

/-- `&` of two nonnegative integers in range, signed, as naturals. -/
@[c_val_low] theorem ia_and_s' {w : Nat} {x y : Int} (hw : 0 < w) (h0 : 0 ≤ x) (h1 : x < 2 ^ (w - 1)) (h0' : 0 ≤ y)
    (h1' : y < 2 ^ (w - 1)) : intArith .bitAnd true w x y = some ((x.toNat &&& y.toNat : Nat) : Int) := by
  have e1 : x = ((x.toNat : Nat) : Int) := (Int.toNat_of_nonneg h0).symm
  have e2 : y = ((y.toNat : Nat) : Int) := (Int.toNat_of_nonneg h0').symm
  have hc : ((2 : Int) ^ (w - 1)) = ((2 ^ (w - 1) : Nat) : Int) := by push_cast; rfl
  have h := ia_and_s (w := w) (a := x.toNat) (b := y.toNat) hw (by omega) (by omega)
  rwa [← e1, ← e2] at h

/-- `|` of two naturals below `2 ^ w`, unsigned. -/
@[c_val] theorem ia_or_u {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    intArith .bitOr false w (a : Int) (b : Int) = some ((a ||| b : Nat) : Int) := by
  simp only [intArith, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  rw [bv_ofInt_nat ha, bv_ofInt_nat hb, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- `|` of two naturals below `2 ^ (w - 1)`, signed. -/
@[c_val] theorem ia_or_s {w a b : Nat} (hw : 0 < w) (ha : a < 2 ^ (w - 1)) (hb : b < 2 ^ (w - 1)) :
    intArith .bitOr true w (a : Int) (b : Int) = some ((a ||| b : Nat) : Int) := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have ha' : a < 2 ^ w := by omega
  have hb' : b < 2 ^ w := by omega
  simp only [intArith, ↓reduceIte, Option.some.injEq]
  rw [bv_ofInt_nat ha', bv_ofInt_nat hb', BitVec.toInt_eq_toNat_cond, BitVec.toNat_or, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb']
  have hle : a ||| b < 2 ^ (w - 1) := Nat.or_lt_two_pow ha hb
  split
  · rfl
  · omega

/-- `|` of two nonnegative integers in range, as naturals. -/
@[c_val_low] theorem ia_or_u' {w : Nat} {x y : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ w) (h0' : 0 ≤ y) (h1' : y < 2 ^ w) :
    intArith .bitOr false w x y = some ((x.toNat ||| y.toNat : Nat) : Int) := by
  have e1 : x = ((x.toNat : Nat) : Int) := (Int.toNat_of_nonneg h0).symm
  have e2 : y = ((y.toNat : Nat) : Int) := (Int.toNat_of_nonneg h0').symm
  have hc : ((2 : Int) ^ w) = ((2 ^ w : Nat) : Int) := by push_cast; rfl
  have h := ia_or_u (w := w) (a := x.toNat) (b := y.toNat) (by omega) (by omega)
  rwa [← e1, ← e2] at h

/-- `|` of two nonnegative integers in range, signed, as naturals. -/
@[c_val_low] theorem ia_or_s' {w : Nat} {x y : Int} (hw : 0 < w) (h0 : 0 ≤ x) (h1 : x < 2 ^ (w - 1)) (h0' : 0 ≤ y)
    (h1' : y < 2 ^ (w - 1)) : intArith .bitOr true w x y = some ((x.toNat ||| y.toNat : Nat) : Int) := by
  have e1 : x = ((x.toNat : Nat) : Int) := (Int.toNat_of_nonneg h0).symm
  have e2 : y = ((y.toNat : Nat) : Int) := (Int.toNat_of_nonneg h0').symm
  have hc : ((2 : Int) ^ (w - 1)) = ((2 ^ (w - 1) : Nat) : Int) := by push_cast; rfl
  have h := ia_or_s (w := w) (a := x.toNat) (b := y.toNat) hw (by omega) (by omega)
  rwa [← e1, ← e2] at h

/-- `^` of two naturals below `2 ^ w`, unsigned. -/
@[c_val] theorem ia_xor_u {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    intArith .bitXor false w (a : Int) (b : Int) = some ((a ^^^ b : Nat) : Int) := by
  simp only [intArith, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  rw [bv_ofInt_nat ha, bv_ofInt_nat hb, BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- `^` of two naturals below `2 ^ (w - 1)`, signed. -/
@[c_val] theorem ia_xor_s {w a b : Nat} (hw : 0 < w) (ha : a < 2 ^ (w - 1)) (hb : b < 2 ^ (w - 1)) :
    intArith .bitXor true w (a : Int) (b : Int) = some ((a ^^^ b : Nat) : Int) := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have ha' : a < 2 ^ w := by omega
  have hb' : b < 2 ^ w := by omega
  simp only [intArith, ↓reduceIte, Option.some.injEq]
  rw [bv_ofInt_nat ha', bv_ofInt_nat hb', BitVec.toInt_eq_toNat_cond, BitVec.toNat_xor, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb']
  have hle : a ^^^ b < 2 ^ (w - 1) := Nat.xor_lt_two_pow ha hb
  split
  · rfl
  · omega

/-- `^` of two nonnegative integers in range, as naturals. -/
@[c_val_low] theorem ia_xor_u' {w : Nat} {x y : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ w) (h0' : 0 ≤ y) (h1' : y < 2 ^ w) :
    intArith .bitXor false w x y = some ((x.toNat ^^^ y.toNat : Nat) : Int) := by
  have e1 : x = ((x.toNat : Nat) : Int) := (Int.toNat_of_nonneg h0).symm
  have e2 : y = ((y.toNat : Nat) : Int) := (Int.toNat_of_nonneg h0').symm
  have hc : ((2 : Int) ^ w) = ((2 ^ w : Nat) : Int) := by push_cast; rfl
  have h := ia_xor_u (w := w) (a := x.toNat) (b := y.toNat) (by omega) (by omega)
  rwa [← e1, ← e2] at h

/-- `^` of two nonnegative integers in range, signed, as naturals. -/
@[c_val_low] theorem ia_xor_s' {w : Nat} {x y : Int} (hw : 0 < w) (h0 : 0 ≤ x) (h1 : x < 2 ^ (w - 1)) (h0' : 0 ≤ y)
    (h1' : y < 2 ^ (w - 1)) : intArith .bitXor true w x y = some ((x.toNat ^^^ y.toNat : Nat) : Int) := by
  have e1 : x = ((x.toNat : Nat) : Int) := (Int.toNat_of_nonneg h0).symm
  have e2 : y = ((y.toNat : Nat) : Int) := (Int.toNat_of_nonneg h0').symm
  have hc : ((2 : Int) ^ (w - 1)) = ((2 ^ (w - 1) : Nat) : Int) := by push_cast; rfl
  have h := ia_xor_s (w := w) (a := x.toNat) (b := y.toNat) hw (by omega) (by omega)
  rwa [← e1, ← e2] at h

theorem bv_not_ofInt {w : Nat} (x : Int) : ~~~(BitVec.ofInt w x) = BitVec.ofInt w (-x - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_not, BitVec.toNat_ofInt]
  have hc : ((2 ^ w : Nat) : Int) = 2 ^ w := by push_cast; rfl
  rw [hc]
  have hM : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  have h0 := Int.emod_nonneg x (Int.ne_of_gt hM)
  have h1 := Int.emod_lt_of_pos x hM
  have e : (-x - 1) % 2 ^ w = 2 ^ w - 1 - x % 2 ^ w := by
    have hx := Int.emod_add_mul_ediv x (2 ^ w)
    rw [show -x - 1 = (2 ^ w - 1 - x % 2 ^ w) + 2 ^ w * (-(x / 2 ^ w) - 1) by
      rw [Int.mul_sub, Int.mul_neg]; omega]
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [e]
  omega

/-- `~x` of an operand in range, signed: `-x - 1`. -/
@[c_val] theorem iu_not_s {w : Nat} {x : Int} (hw : 0 < w) (h0 : -2 ^ (w - 1) ≤ -x - 1) (h1 : -x - 1 < 2 ^ (w - 1)) :
    intUnary .bitNot true w x = some (-x - 1) := by
  simp only [intUnary, ↓reduceIte, bv_not_ofInt]; exact congrArg some (wrapS_of_fits hw h0 h1)

/-- `~x` of an operand in range, unsigned: `2 ^ w - 1 - x`. -/
@[c_val] theorem iu_not_u {w : Nat} {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ w) :
    intUnary .bitNot false w x = some (2 ^ w - 1 - x) := by
  simp only [intUnary, Bool.false_eq_true, ↓reduceIte, bv_not_ofInt, BitVec.toNat_ofInt, Option.some.injEq]
  have hc : ((2 ^ w : Nat) : Int) = 2 ^ w := by push_cast; rfl
  rw [hc, show -x - 1 = (2 ^ w - 1 - x) + 2 ^ w * (-1) by omega, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_of_nonneg (by omega)]

@[c_val] theorem iu_neg_s {w : Nat} {x : Int} (h0 : -2 ^ (w - 1) ≤ -x) (h1 : -x < 2 ^ (w - 1)) :
    intUnary .neg true w x = some (-x) := by simp [intUnary, checkS, FitsSigned, h0, h1]

/-- The bitwise operators on any operands, by their representation
(`intArith`): fallbacks of the rules over naturals. -/
@[c_val_low] theorem ia_and_bv {s : Bool} {w : Nat} {x y z : Int}
    (hz : (let r := BitVec.ofInt w x &&& BitVec.ofInt w y; if s then r.toInt else (r.toNat : Int)) = z) :
    intArith .bitAnd s w x y = some z := by subst hz; rfl

@[c_val_low] theorem ia_xor_bv {s : Bool} {w : Nat} {x y z : Int}
    (hz : (let r := BitVec.ofInt w x ^^^ BitVec.ofInt w y; if s then r.toInt else (r.toNat : Int)) = z) :
    intArith .bitXor s w x y = some z := by subst hz; rfl

@[c_val_low] theorem ia_or_bv {s : Bool} {w : Nat} {x y z : Int}
    (hz : (let r := BitVec.ofInt w x ||| BitVec.ofInt w y; if s then r.toInt else (r.toNat : Int)) = z) :
    intArith .bitOr s w x y = some z := by subst hz; rfl

@[c_val_low] theorem iu_not_bv {s : Bool} {w : Nat} {x z : Int}
    (hz : (let r := ~~~(BitVec.ofInt w x); if s then r.toInt else (r.toNat : Int)) = z) :
    intUnary .bitNot s w x = some z := by subst hz; rfl

/-- Unary minus, unsigned: reduced modulo `2 ^ w` (C17 6.5.3.3p3, 6.2.5p9). -/
@[c_val_low] theorem iu_neg_uw {w : Nat} {x : Int} : intUnary .neg false w x = some ((-x) % 2 ^ w) := by
  simp [intUnary, wrapU]

/-! ### Conversions and stores -/

@[c_val] theorem cv_u {T : Target} {k : IntKind} {x : Int} (hb : k ≠ .bool) (hs : T.isSigned k = false) (h0 : 0 ≤ x)
    (h1 : x < 2 ^ T.intWidth k) : convInt T k x = x := convInt_unsigned hb hs h0 h1

@[c_val] theorem cv_s {T : Target} {k : IntKind} {x : Int} (hb : k ≠ .bool) (hs : T.isSigned k = true)
    (hw : 0 < T.intWidth k) (h0 : -2 ^ (T.intWidth k - 1) ≤ x) (h1 : x < 2 ^ (T.intWidth k - 1)) :
    convInt T k x = x := convInt_signed hb hs hw h0 h1

@[c_val_low] theorem cv_refl {T : Target} {k : IntKind} {x : Int} : convInt T k x = convInt T k x := rfl

@[c_val] theorem wi_s {n : Nat} {v : Int} (hn : 0 < n) (h0 : -2 ^ (8 * n - 1) ≤ v) (h1 : v < 2 ^ (8 * n - 1)) :
    wrapInt true n v = v := wrapInt_signed h0 h1 hn

@[c_val] theorem wi_u {n : Nat} {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ (8 * n)) : wrapInt false n v = v := by
  unfold wrapInt
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt]
  have hp : (0 : Int) < 2 ^ (8 * n) := Int.pow_pos (by decide)
  have e : v % ((2 : Nat) ^ (8 * n) : Nat) = v := by
    push_cast; exact Int.emod_eq_of_lt h0 h1
  rw [e, Int.toNat_of_nonneg h0]

@[c_val_low] theorem wi_refl {s : Bool} {n : Nat} {v : Int} : wrapInt s n v = wrapInt s n v := rfl

/-! ### Conditionals -/

section
variable {X : Ctx} {m : Mem}

/-- **`c ? t : e`** of an integer type. -/
@[c_val] theorem CS.cond' {c t e : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {x zt ze : Int}
    (hc : pureVal X m c = some x) (hty : ∃ k, ty.ty = .int k) (ht : x ≠ 0 → CS X m zt (.src t))
    (he : x = 0 → CS X m ze (.src e)) : CS X m (if x ≠ 0 then zt else ze) (.src (.mk (.cond c t e) ty cat loc)) := by
  refine CS.cond hc hty (fun hx => ?_) (fun hx => ?_)
  · simp only [ne_eq, hx, not_false_eq_true, ↓reduceIte]; exact ht hx
  · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte]; exact he hx

end

attribute [c_val] CS.asrc
attribute [c_val_low] CS.pure

/-! ### The x86-64 target -/

section
open Target in
@[c_norm] theorem x86_intWidth {k : IntKind} (hk : k ≠ .bool) :
    x86_64_linux.intWidth k = match k with
      | .bits _ w => max w 1
      | _ => 8 * (x86_64_linux.intLayout k).size := by
  cases k <;> first | (exact absurd rfl hk) | rfl
end

@[c_norm] theorem x86_w_int : Target.x86_64_linux.intWidth .int = 32 := rfl
@[c_norm] theorem x86_w_uint : Target.x86_64_linux.intWidth .uint = 32 := rfl
@[c_norm] theorem x86_w_long : Target.x86_64_linux.intWidth .long = 64 := rfl
@[c_norm] theorem x86_w_ulong : Target.x86_64_linux.intWidth .ulong = 64 := rfl
@[c_norm] theorem x86_w_llong : Target.x86_64_linux.intWidth .llong = 64 := rfl
@[c_norm] theorem x86_w_ullong : Target.x86_64_linux.intWidth .ullong = 64 := rfl
@[c_norm] theorem x86_w_short : Target.x86_64_linux.intWidth .short = 16 := rfl
@[c_norm] theorem x86_w_ushort : Target.x86_64_linux.intWidth .ushort = 16 := rfl
@[c_norm] theorem x86_w_char : Target.x86_64_linux.intWidth .char = 8 := rfl
@[c_norm] theorem x86_w_schar : Target.x86_64_linux.intWidth .schar = 8 := rfl
@[c_norm] theorem x86_w_uchar : Target.x86_64_linux.intWidth .uchar = 8 := rfl
@[c_norm] theorem x86_char_signed : Target.x86_64_linux.charSigned = true := rfl

attribute [c_norm] Target.isSigned Int.toNat_natCast Int.natCast_pow

end VerifiedCC.Logic.VCG
