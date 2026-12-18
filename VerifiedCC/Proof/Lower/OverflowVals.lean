/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Overflow
import VerifiedCC.IR.Expr.Sem
import VerifiedCC.IR.Cfg.Sem

/-!
# The values of the lowered overflow-checking builtins

The lowering of the overflow-checking builtins (`Compile.Overflow`) sets
`ovfLen o` temporaries in turn (eleven for an addition or subtraction,
fifteen for a multiplication). `ovfVal` is the value each gets, from the
operands `x` and `y`, and `ovfTy` its type; `ovf_eval` is that each
`set`'s expression evaluates to it, once the temporaries before it hold
theirs. The words of the result, `(hi, lo)`, are the exact result `R`
modulo `2 ^ 128` (`words_eq`; for a product, `hi_word` from the 32-bit
halves and `mul_words`). The two temporaries that matter:

* the stored value (temporary `rkOff o`) is `R` converted to the type of
  `*p` (`ovfVal_store`);
* the result (three after it) is 0 exactly if `R` is in that type's range
  (`ovfVal_flag`): the stored value's 128-bit form is `(hi, lo)` only if
  it is `R` itself, as `R` is in `[-2 ^ 127, 2 ^ 128 - 2 ^ 64)` and the
  stored value in `[-2 ^ 63, 2 ^ 64)`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open VerifiedCC.IR VerifiedCC.Compile LeanCFrontend.Ast

/-- `2 ^ 64`. -/
abbrev M64 : Int := 18446744073709551616

/-- The high word of a 64-bit-range operand. -/
def hiOf (z : Int) : Int := if z < 0 then M64 - 1 else 0

/-- `2 ^ 32`. -/
abbrev K32 : Int := 4294967296

/-- The number of temporaries the lowering of `o` sets. -/
def ovfLen (o : OverflowOp) : Nat := Overflow.rkOff o + 4

/-- The type of temporary `j` of the lowering of `o`: the stored value
at `rkOff o`, the `_Bool` result three after it, words otherwise. -/
def ovfTy (o : OverflowOp) (wk : Bits) (sk : Bool) (j : Nat) : Sty :=
  if j = Overflow.rkOff o then .int wk sk
  else if j = Overflow.rkOff o + 3 then .int .b8 false else .int .b64 false

/-- The low word of the result of an addition or subtraction. -/
def ovfLo (o : OverflowOp) (x y : Int) : Int :=
  match o with
  | .sub => (x % M64 - y % M64) % M64
  | _ => (x % M64 + y % M64) % M64

/-- The carry or borrow out of the low word. -/
def ovfCarry (o : OverflowOp) (x y : Int) : Int :=
  match o with
  | .sub => if x % M64 < y % M64 then 1 else 0
  | _ => if (x % M64 + y % M64) % M64 < x % M64 then 1 else 0

/-- The high word of the result of an addition or subtraction. -/
def ovfHi (o : OverflowOp) (x y : Int) : Int :=
  match o with
  | .sub => ((hiOf x - hiOf y) % M64 - ovfCarry o x y) % M64
  | _ => ((hiOf x + hiOf y) % M64 + ovfCarry o x y) % M64

/-- The products of the 32-bit halves of the low words of `x` and `y`
(`hx`, `hy`: the high half of each, else the low one). -/
def mulPart (hx hy : Bool) (x y : Int) : Int :=
  (if hx then x % M64 / K32 else x % M64 % K32) * (if hy then y % M64 / K32 else y % M64 % K32) % M64

/-- The middle column of the product of the low words. -/
def mulMid (x y : Int) : Int :=
  ((mulPart false false x y / K32 + mulPart false true x y % K32) % M64 + mulPart true false x y % K32) % M64

/-- The low word of a product. -/
def mulLo (x y : Int) : Int := x % M64 * (y % M64) % M64

/-- The high word of a product. -/
def mulHi (x y : Int) : Int :=
  (((((mulPart true true x y + mulPart false true x y / K32) % M64 + mulPart true false x y / K32) % M64
    + mulMid x y / K32) % M64 + hiOf x * (y % M64) % M64) % M64 + x % M64 * hiOf y % M64) % M64

/-- The low word of the result. -/
def wordLo (o : OverflowOp) (x y : Int) : Int :=
  match o with
  | .mul => mulLo x y
  | _ => ovfLo o x y

/-- The high word of the result. -/
def wordHi (o : OverflowOp) (x y : Int) : Int :=
  match o with
  | .mul => mulHi x y
  | _ => ovfHi o x y

/-- The values of the temporaries before the stored value. -/
def ovfPre (o : OverflowOp) (x y : Int) : Nat → Int
  | 0 => x % M64
  | 1 => hiOf x
  | 2 => y % M64
  | 3 => hiOf y
  | j + 4 =>
    match o, j with
    | .mul, 0 => mulPart false false x y
    | .mul, 1 => mulPart false true x y
    | .mul, 2 => mulPart true false x y
    | .mul, 3 => mulPart true true x y
    | .mul, 4 => mulMid x y
    | .mul, 5 => mulLo x y
    | .mul, _ => mulHi x y
    | _, 0 => ovfLo o x y
    | _, 1 => ovfCarry o x y
    | _, _ => ovfHi o x y

/-- The value of temporary `j` of the lowering of `o` on `x` and `y`,
storing to an object of type `.int wk sk`. -/
def ovfVal (o : OverflowOp) (x y : Int) (wk : Bits) (sk : Bool) (j : Nat) : Int :=
  if j < Overflow.rkOff o then ovfPre o x y j
  else if j = Overflow.rkOff o then convTo wk sk (wordLo o x y)
  else if j = Overflow.rkOff o + 1 then convTo wk sk (wordLo o x y) % M64
  else if j = Overflow.rkOff o + 2 then hiOf (convTo wk sk (wordLo o x y))
  else if wordLo o x y = convTo wk sk (wordLo o x y) % M64 ∧ wordHi o x y = hiOf (convTo wk sk (wordLo o x y))
    then 0 else 1

/-- The explicit form of a conversion. -/
theorem convTo_eq (w : Bits) (s : Bool) (z : Int) :
    convTo w s z = if s then (if z % 2 ^ w.n < 2 ^ (w.n - 1) then z % 2 ^ w.n else z % 2 ^ w.n - 2 ^ w.n)
      else z % 2 ^ w.n := by
  cases s
  · simp [convTo, C.wrapU]
  · simp only [convTo, C.wrapS, ite_true, BitVec.toInt_ofInt, Int.bmod]
    cases w <;> simp [Bits.n] <;> omega

/-- The 64-bit range of a lowered operand. -/
def In64 (z : Int) : Prop := -9223372036854775808 ≤ z ∧ z < M64

theorem in64_of_fits {w : Bits} {s : Bool} {z : Int} (h : Sty.IntFits w s z) : In64 z := by
  unfold Sty.IntFits at h; unfold In64 M64
  cases s <;> cases w <;> simp [Bits.n, C.FitsSigned] at h <;> omega

/-! ### The product's words -/

/-- A product from the 32-bit halves of its operands. -/
theorem split_mul (a b : Int) : a * b = (a / K32) * (b / K32) * M64
    + ((a % K32) * (b / K32) + (a / K32) * (b % K32)) * K32 + (a % K32) * (b % K32) := by
  have ha : a = a / K32 * K32 + a % K32 := by unfold K32; omega
  have hb : b = b / K32 * K32 + b % K32 := by unfold K32; omega
  generalize a / K32 = a1, a % K32 = a0, b / K32 = b1, b % K32 = b0 at ha hb
  subst ha hb; grind

theorem half_prod_lt {a b : Int} (ha : 0 ≤ a) (ha' : a < K32) (hb : 0 ≤ b) (hb' : b < K32) :
    0 ≤ a * b ∧ a * b < M64 := by
  refine ⟨Int.mul_nonneg ha hb, ?_⟩
  have := Int.mul_le_mul (show a ≤ K32 - 1 by omega) (show b ≤ K32 - 1 by omega) hb (by unfold K32 at *; omega)
  unfold K32 M64 at *; omega

/-- The high word of the product of two words, from the products of
their halves. -/
theorem hi_word (a b : Int) (ha : 0 ≤ a) (ha' : a < M64) (hb : 0 ≤ b) (hb' : b < M64) :
    (((a / K32 * (b / K32) % M64 + a % K32 * (b / K32) % M64 / K32) % M64
      + a / K32 * (b % K32) % M64 / K32) % M64
      + ((a % K32 * (b % K32) % M64 / K32 + a % K32 * (b / K32) % M64 % K32) % M64
        + a / K32 * (b % K32) % M64 % K32) % M64 / K32) % M64
    = a * b / M64 := by
  have h := split_mul a b
  unfold M64 at ha' hb'
  have p00 := half_prod_lt (a := a % K32) (b := b % K32) (by unfold K32; omega) (by unfold K32; omega)
    (by unfold K32; omega) (by unfold K32; omega)
  have p01 := half_prod_lt (a := a % K32) (b := b / K32) (by unfold K32; omega) (by unfold K32; omega)
    (by unfold K32; omega) (by unfold K32; omega)
  have p10 := half_prod_lt (a := a / K32) (b := b % K32) (by unfold K32; omega) (by unfold K32; omega)
    (by unfold K32; omega) (by unfold K32; omega)
  have p11 := half_prod_lt (a := a / K32) (b := b / K32) (by unfold K32; omega) (by unfold K32; omega)
    (by unfold K32; omega) (by unfold K32; omega)
  have hPlt := Int.mul_le_mul (show a ≤ M64 - 1 by unfold M64; omega) (show b ≤ M64 - 1 by unfold M64; omega) hb
    (by unfold M64; omega)
  have hP0 := Int.mul_nonneg ha hb
  generalize a / K32 * (b / K32) = q11 at *
  generalize a % K32 * (b / K32) = q01 at *
  generalize a / K32 * (b % K32) = q10 at *
  generalize a % K32 * (b % K32) = q00 at *
  generalize a * b = P at *
  rw [Int.emod_eq_of_lt p00.1 p00.2, Int.emod_eq_of_lt p01.1 p01.2, Int.emod_eq_of_lt p10.1 p10.2,
    Int.emod_eq_of_lt p11.1 p11.2]
  have e1 : (q00 / K32 + q01 % K32) % M64 = q00 / K32 + q01 % K32 := by unfold K32 M64 at *; omega
  rw [e1]
  have e2 : (q00 / K32 + q01 % K32 + q10 % K32) % M64 = q00 / K32 + q01 % K32 + q10 % K32 := by
    unfold K32 M64 at *; omega
  rw [e2]
  generalize hm : (q00 / K32 + q01 % K32 + q10 % K32) / K32 = mid
  have hm' : mid ≤ 2 := by unfold K32 M64 at *; omega
  have hq : P / M64 = q11 + q01 / K32 + q10 / K32 + mid := by unfold K32 M64 at *; omega
  rw [hq]
  unfold K32 M64 at *
  omega

/-- The product modulo `2 ^ 128`, from the operands' words. -/
theorem mul_words (x y : Int) (hx : In64 x) (hy : In64 y) :
    x % M64 * (y % M64) % M64 = x * y % M64 ∧
    ((x % M64 * (y % M64) / M64 + hiOf x * (y % M64) % M64) % M64 + x % M64 * hiOf y % M64) % M64
      = x * y / M64 % M64 := by
  unfold In64 at hx hy
  unfold hiOf
  by_cases hx0 : x < 0 <;> by_cases hy0 : y < 0 <;> simp only [hx0, hy0, ite_true, ite_false]
  · have ex : x % M64 = x + M64 := by unfold M64 at *; omega
    have ey : y % M64 = y + M64 := by unfold M64 at *; omega
    rw [ex, ey]
    have : (x + M64) * (y + M64) = x * y + (x + y + M64) * M64 := by grind
    rw [this]; generalize x * y = R; unfold M64 at *; omega
  · have ex : x % M64 = x + M64 := by unfold M64 at *; omega
    have ey : y % M64 = y := by unfold M64 at *; omega
    rw [ex, ey]
    have : (x + M64) * y = x * y + y * M64 := by grind
    rw [this]; generalize x * y = R; unfold M64 at *; omega
  · have ex : x % M64 = x := by unfold M64 at *; omega
    have ey : y % M64 = y + M64 := by unfold M64 at *; omega
    rw [ex, ey]
    have : x * (y + M64) = x * y + x * M64 := by grind
    rw [this]; generalize x * y = R; unfold M64 at *; omega
  · have ex : x % M64 = x := by unfold M64 at *; omega
    have ey : y % M64 = y := by unfold M64 at *; omega
    rw [ex, ey]; generalize x * y = R; unfold M64 at *; omega

/-- The range of a product of 64-bit-range operands. -/
theorem mul_range (x y : Int) (hx : In64 x) (hy : In64 y) :
    -170141183460469231722463931679029329920 ≤ x * y ∧ x * y ≤ 340282366920938463426481119284349108225 := by
  unfold In64 M64 at hx hy
  by_cases hx0 : 0 ≤ x <;> by_cases hy0 : 0 ≤ y
  · have := Int.mul_le_mul (show x ≤ 18446744073709551615 by omega) (show y ≤ 18446744073709551615 by omega)
      hy0 (by omega)
    have := Int.mul_nonneg hx0 hy0
    omega
  · have h1 := Int.mul_le_mul_of_nonneg_left (show y ≤ 0 by omega) hx0
    have h2 := Int.mul_le_mul_of_nonpos_right (show x ≤ 18446744073709551615 by omega) (show y ≤ 0 by omega)
    have h3 := Int.mul_le_mul_of_nonneg_left (show -9223372036854775808 ≤ y by omega)
      (show (0 : Int) ≤ 18446744073709551615 by omega)
    omega
  · have h1 := Int.mul_le_mul_of_nonneg_right (show x ≤ 0 by omega) hy0
    have h2 := Int.mul_le_mul_of_nonneg_right (show -9223372036854775808 ≤ x by omega) hy0
    have h3 := Int.mul_le_mul_of_nonneg_left (show y ≤ 18446744073709551615 by omega)
      (show (0 : Int) ≤ 9223372036854775808 by omega)
    omega
  · have := Int.mul_le_mul (show -x ≤ 9223372036854775808 by omega) (show -y ≤ 9223372036854775808 by omega)
      (by omega) (by omega)
    have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -y by omega)
    rw [Int.neg_mul_neg] at *
    omega

theorem mulLo_eq (x y : Int) (hx : In64 x) (hy : In64 y) : mulLo x y = x * y % M64 :=
  (mul_words x y hx hy).1

theorem mulHi_eq (x y : Int) (hx : In64 x) (hy : In64 y) : mulHi x y = x * y / M64 % M64 := by
  have h0 : 0 ≤ x % M64 := by unfold M64; omega
  have h1 : x % M64 < M64 := by unfold M64; omega
  have h2 : 0 ≤ y % M64 := by unfold M64; omega
  have h3 : y % M64 < M64 := by unfold M64; omega
  unfold mulHi mulMid mulPart
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [hi_word _ _ h0 h1 h2 h3]
  exact (mul_words x y hx hy).2

/-! ### The stored value and the result -/

/-- The words of the result: its low word, and its high word modulo
`2 ^ 128` (that is, `(hi, lo)` is the exact result modulo `2 ^ 128`). -/
theorem words_eq (o : OverflowOp) (x y : Int) (hx : In64 x) (hy : In64 y) :
    wordLo o x y = C.ovfOp o x y % M64 ∧ wordHi o x y = C.ovfOp o x y / M64 % M64 ∧
      -170141183460469231722463931679029329920 ≤ C.ovfOp o x y ∧
      C.ovfOp o x y ≤ 340282366920938463426481119284349108225 := by
  cases o
  case mul => exact ⟨mulLo_eq x y hx hy, mulHi_eq x y hx hy, mul_range x y hx hy⟩
  all_goals
    unfold In64 M64 at hx hy
    simp only [wordLo, wordHi, ovfLo, ovfHi, ovfCarry, hiOf, C.ovfOp, M64]
    refine ⟨by omega, by (repeat' split) <;> omega, by omega, by omega⟩

/-- **The stored value** is the exact result converted. -/
theorem ovfVal_store (o : OverflowOp) (x y : Int) (wk : Bits) (sk : Bool) (hx : In64 x) (hy : In64 y) :
    ovfVal o x y wk sk (Overflow.rkOff o) = convTo wk sk (C.ovfOp o x y) := by
  simp only [ovfVal, Nat.lt_irrefl, ite_false, ite_true]
  rw [(words_eq o x y hx hy).1]
  generalize C.ovfOp o x y = R
  simp only [convTo_eq, M64]
  cases wk <;> cases sk <;> simp [Bits.n] <;> omega

/-- **The result** is 0 exactly if the exact result is in range. -/
theorem ovfVal_flag (o : OverflowOp) (x y : Int) (wk : Bits) (sk : Bool) (hx : In64 x) (hy : In64 y) :
    ovfVal o x y wk sk (Overflow.rkOff o + 3) = if Sty.IntFits wk sk (C.ovfOp o x y) then 0 else 1 := by
  simp only [ovfVal, show ¬ Overflow.rkOff o + 3 < Overflow.rkOff o by omega,
    show Overflow.rkOff o + 3 ≠ Overflow.rkOff o by omega, show Overflow.rkOff o + 3 ≠ Overflow.rkOff o + 1 by omega,
    show Overflow.rkOff o + 3 ≠ Overflow.rkOff o + 2 by omega, ite_false]
  obtain ⟨hl, hh, r0, r1⟩ := words_eq o x y hx hy
  rw [hl, hh]
  generalize C.ovfOp o x y = R at *
  simp only [convTo_eq, hiOf, Sty.IntFits, C.FitsSigned, M64]
  cases wk <;> cases sk <;> simp [Bits.n] <;> omega

/-! ### The lowered `set`s evaluate to the values -/

/-- The temporaries from `n` below `n + i` hold their values. -/
def OvfDone (ρ : Cfg.Temps) (o : OverflowOp) (x y : Int) (wk : Bits) (sk : Bool) (n i : Nat) : Prop :=
  ∀ j < i, ρ ⟨ovfTy o wk sk j, ⟨n + j⟩⟩ = .int (ovfVal o x y wk sk j)

theorem convTo64 (z : Int) : convTo .b64 false z = z % M64 := by simp [convTo, C.wrapU, Bits.n, M64]

theorem convTo8 (z : Int) : convTo .b8 false z = z % 256 := by simp [convTo, C.wrapU, Bits.n]

theorem convTo32 (z : Int) : convTo .b32 false z = z % K32 := by simp [convTo, C.wrapU, Bits.n, K32]

theorem emod_K32_M64 (z : Int) : z % K32 % M64 = z % K32 := by unfold K32 M64; omega

/-- A temporary's value, at a type `t` its type reduces to. -/
theorem OvfDone.get {ρ : Cfg.Temps} {o : OverflowOp} {x y : Int} {wk : Bits} {sk : Bool} {n i : Nat}
    (h : OvfDone ρ o x y wk sk n i) (j : Nat) (hj : j < i) (t : Sty) (ht : ovfTy o wk sk j = t) :
    ρ ⟨t, ⟨n + j⟩⟩ = .int (ovfVal o x y wk sk j) := by
  subst ht; exact h j hj

/-- The `set`s of an addition or subtraction. -/
theorem ovf_eval_as {G : Cfg.Ctx} {ρ : Cfg.Temps} {o : OverflowOp} {wa : Bits} {sa : Bool} {wb : Bits} {sb : Bool}
    {ea : Expr (.int wa sa)} {eb : Expr (.int wb sb)} {wk : Bits} {sk : Bool} {n : Nat} {es : List AExpr}
    {x y : Int} (hs : Overflow.sets o ea eb wk sk n = some es) (ha : ea.eval G ρ = some (.int x))
    (hb : eb.eval G ρ = some (.int y)) {i : Nat} (ho : o ≠ .mul) (hi : i < ovfLen o) (hd : OvfDone ρ o x y wk sk n i) :
    ∃ e : Expr (ovfTy o wk sk i), es.drop i = ⟨ovfTy o wk sk i, e⟩ :: es.drop (i + 1) ∧
      e.eval G ρ = some (.int (ovfVal o x y wk sk i)) := by
  have g := hd.get
  clear hd
  cases o
  case mul => exact absurd rfl ho
  all_goals
    simp only [Overflow.sets, Option.some.injEq] at hs; subst hs
    simp only [ovfLen, Overflow.rkOff] at hi
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals try (exfalso; omega)
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals
    (try have h0 : ρ ⟨.int .b64 false, ⟨n⟩⟩ = _ := g 0 (by omega) _ rfl)
    (try have h1 := g 1 (by omega) (.int .b64 false) rfl)
    (try have h2 := g 2 (by omega) (.int .b64 false) rfl)
    (try have h3 := g 3 (by omega) (.int .b64 false) rfl)
    (try have h4 := g 4 (by omega) (.int .b64 false) rfl)
    (try have h5 := g 5 (by omega) (.int .b64 false) rfl)
    (try have h6 := g 6 (by omega) (.int .b64 false) rfl)
    (try have h7 := g 7 (by omega) (.int wk sk) rfl)
    (try have h8 := g 8 (by omega) (.int .b64 false) rfl)
    (try have h9 := g 9 (by omega) (.int .b64 false) rfl)
    clear g
    simp (config := { decide := true }) [Expr.eval, Overflow.lowOf, Overflow.highOf,
      BitOps.c64, IR.asInt, *, ovfTy, constVal, IntBin.op, Cmp.op, C.intArith,
      C.cmpNum, convTo64, convTo8, ovfVal, ovfPre, wordLo, wordHi, ovfLo, ovfHi, ovfCarry, hiOf, C.wrapU, Bits.n]
  all_goals (try simp only [M64] at *)
  all_goals ((repeat' split) <;> omega)

/-- The `set`s of a multiplication. -/
theorem ovf_eval_mul {G : Cfg.Ctx} {ρ : Cfg.Temps} {wa : Bits} {sa : Bool} {wb : Bits} {sb : Bool}
    {ea : Expr (.int wa sa)} {eb : Expr (.int wb sb)} {wk : Bits} {sk : Bool} {n : Nat} {es : List AExpr}
    {x y : Int} (hs : Overflow.sets .mul ea eb wk sk n = some es) (ha : ea.eval G ρ = some (.int x))
    (hb : eb.eval G ρ = some (.int y)) {i : Nat} (hi : i < ovfLen .mul) (hd : OvfDone ρ .mul x y wk sk n i) :
    ∃ e : Expr (ovfTy .mul wk sk i), es.drop i = ⟨ovfTy .mul wk sk i, e⟩ :: es.drop (i + 1) ∧
      e.eval G ρ = some (.int (ovfVal .mul x y wk sk i)) := by
  have g := hd.get
  clear hd
  simp only [Overflow.sets, Option.some.injEq] at hs; subst hs
  simp only [ovfLen, Overflow.rkOff] at hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  rotate_right; (· omega)
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals
    (try have h0 : ρ ⟨.int .b64 false, ⟨n⟩⟩ = _ := g 0 (by omega) _ rfl)
    (try have h1 := g 1 (by omega) (.int .b64 false) rfl)
    (try have h2 := g 2 (by omega) (.int .b64 false) rfl)
    (try have h3 := g 3 (by omega) (.int .b64 false) rfl)
    (try have h4 := g 4 (by omega) (.int .b64 false) rfl)
    (try have h5 := g 5 (by omega) (.int .b64 false) rfl)
    (try have h6 := g 6 (by omega) (.int .b64 false) rfl)
    (try have h7 := g 7 (by omega) (.int .b64 false) rfl)
    (try have h8 := g 8 (by omega) (.int .b64 false) rfl)
    (try have h9 := g 9 (by omega) (.int .b64 false) rfl)
    (try have h10 := g 10 (by omega) (.int .b64 false) rfl)
    (try have h11 := g 11 (by omega) (.int wk sk) rfl)
    (try have h12 := g 12 (by omega) (.int .b64 false) rfl)
    (try have h13 := g 13 (by omega) (.int .b64 false) rfl)
    clear g
    simp (config := { decide := true }) [Expr.eval, Overflow.lowOf, Overflow.highOf, Overflow.lo32, Overflow.hi32,
      BitOps.c64, IR.asInt, *, ovfTy, constVal, IntBin.op, Shift.op, Cmp.op, C.intArith,
      C.cmpNum, convTo64, convTo8, convTo32, emod_K32_M64, ovfVal, ovfPre, wordLo, wordHi, mulPart, mulMid, mulLo,
      mulHi, hiOf, C.wrapU, Bits.n]
  all_goals (try simp only [M64, K32] at *)
  all_goals ((repeat' split) <;> omega)

/-- **Each `set` of the lowering evaluates to its value**, once those
before it have run. -/
theorem ovf_eval {G : Cfg.Ctx} {ρ : Cfg.Temps} {o : OverflowOp} {wa : Bits} {sa : Bool} {wb : Bits} {sb : Bool}
    {ea : Expr (.int wa sa)} {eb : Expr (.int wb sb)} {wk : Bits} {sk : Bool} {n : Nat} {es : List AExpr}
    {x y : Int} (hs : Overflow.sets o ea eb wk sk n = some es) (ha : ea.eval G ρ = some (.int x))
    (hb : eb.eval G ρ = some (.int y)) {i : Nat} (hi : i < ovfLen o) (hd : OvfDone ρ o x y wk sk n i) :
    ∃ e : Expr (ovfTy o wk sk i), es.drop i = ⟨ovfTy o wk sk i, e⟩ :: es.drop (i + 1) ∧
      e.eval G ρ = some (.int (ovfVal o x y wk sk i)) := by
  cases o
  case mul => exact ovf_eval_mul hs ha hb hi hd
  all_goals exact ovf_eval_as hs ha hb (by decide) hi hd

end VerifiedCC.Proof.Lower
