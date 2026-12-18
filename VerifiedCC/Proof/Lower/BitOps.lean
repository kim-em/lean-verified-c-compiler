/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.BitOps
import VerifiedCC.IR.Expr.Sem

/-!
# The values of the byte-swap and bit-count trees

`Compile.BitOps` lowers `__builtin_bswap*`, `__builtin_clz`, `__builtin_ctz`
and `__builtin_popcount` to one expression each. `eval_bitExpr`: on an
integer operand `a`, the expression has a value of its type, which is
`C.bitBuiltin b a` whenever that is defined.

The trees are evaluated at `unsigned long` on natural numbers below
`2 ^ 64` (`ev_*`); each count is a sum whose value is shown by induction
(`popN`, `clzN`, `ctzN`, `byteSwap`), and then related to Lean core's
`BitVec.cpop`, `BitVec.clz` and `BitVec.ctz`.
-/

namespace VerifiedCC.Proof.Lower.BitOps

open VerifiedCC.IR VerifiedCC.Compile.BitOps LeanCFrontend.Ast

variable {X : Cfg.Ctx} {ρ : Cfg.Temps}

/-! ### Evaluation of the operators at `unsigned long` -/

/-- `e` evaluates to the natural number `n`, below `2 ^ 64`. -/
def EvN (X : Cfg.Ctx) (ρ : Cfg.Temps) (e : U64) (n : Nat) : Prop :=
  e.eval X ρ = some (.int (n : Int)) ∧ n < 2 ^ 64

theorem two64 : ((2 : Int) ^ 64) = 18446744073709551616 := rfl

theorem ev_c64 {v : Nat} (h : v < 2 ^ 64) : EvN X ρ (c64 v) v := by
  refine ⟨?_, h⟩
  simp [c64, Expr.eval, constVal, Bits.n, Nat.mod_eq_of_lt h]

theorem ev_and {a b : U64} {n m : Nat} (ha : EvN X ρ a n) (hb : EvN X ρ b m) :
    EvN X ρ (.bin .and a b) (n &&& m) := by
  have hlt : n &&& m < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left ha.2
  refine ⟨?_, hlt⟩
  simp only [Expr.eval, ha.1, hb.1, IR.asInt, IntBin.op, C.intArith, Bits.n, Option.map_some,
    BitVec.ofInt_natCast, Bool.false_eq_true, ↓reduceIte]
  have e : (BitVec.ofNat 64 n &&& BitVec.ofNat 64 m).toNat = n &&& m := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2]
  change some (C.Val.int ((BitVec.ofNat 64 n &&& BitVec.ofNat 64 m).toNat : Int)) = _
  rw [e]

theorem ev_add {a b : U64} {n m : Nat} (ha : EvN X ρ a n) (hb : EvN X ρ b m) (h : n + m < 2 ^ 64) :
    EvN X ρ (.bin .add a b) (n + m) := by
  refine ⟨?_, h⟩
  simp only [Expr.eval, ha.1, hb.1, IR.asInt, IntBin.op, C.intArith, Bits.n, Option.map_some, C.wrapU,
    Bool.false_eq_true, ↓reduceIte, two64]
  have : n + m < 18446744073709551616 := h
  congr 2; omega

theorem ev_shr {a : U64} {n k : Nat} (ha : EvN X ρ a n) (hk : k < 64) :
    EvN X ρ (.shift .shr a (c64 k)) (n / 2 ^ k) := by
  have hc := (ev_c64 (X := X) (ρ := ρ) (v := k) (by omega)).1
  refine ⟨?_, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha.2⟩
  have hk' : ¬ ((k : Int) < 0 ∨ ((64 : Nat) : Int) ≤ k) := by omega
  simp only [Expr.eval, ha.1, hc, IR.asInt, Shift.op, C.intArith, Bits.n, hk', ite_false, Option.map_some,
    Int.toNat_natCast, Option.some.injEq, C.Val.int.injEq]
  push_cast; rfl

theorem ev_shl {a : U64} {n k : Nat} (ha : EvN X ρ a n) (hk : k < 64) (h : n * 2 ^ k < 2 ^ 64) :
    EvN X ρ (.shift .shl a (c64 k)) (n * 2 ^ k) := by
  have hc := (ev_c64 (X := X) (ρ := ρ) (v := k) (by omega)).1
  refine ⟨?_, h⟩
  have hk' : ¬ ((k : Int) < 0 ∨ ((64 : Nat) : Int) ≤ k) := by omega
  simp only [Expr.eval, ha.1, hc, IR.asInt, Shift.op, C.intArith, Bits.n, hk', Bool.false_eq_true,
    ↓reduceIte, Option.map_some, Option.some.injEq, C.Val.int.injEq, Int.toNat_natCast, C.wrapU]
  have h' : ((n * 2 ^ k : Nat) : Int) < (2 : Int) ^ 64 := by exact_mod_cast h
  have h0 : (0 : Int) ≤ ((n * 2 ^ k : Nat) : Int) := Int.natCast_nonneg _
  push_cast at h' h0 ⊢
  exact Int.emod_eq_of_lt h0 h'

theorem ev_lt {a b : U64} {n m : Nat} (ha : EvN X ρ a n) (hb : EvN X ρ b m) :
    EvN X ρ (.conv (.cmp .lt a b)) (if n < m then 1 else 0) := by
  refine ⟨?_, by split <;> omega⟩
  simp only [Expr.eval, ha.1, hb.1, IR.asInt, Cmp.op, C.cmpNum, convTo, Bits.n, C.wrapU, two64]
  by_cases h : n < m <;> simp [h]

theorem ev_eq {a b : U64} {n m : Nat} (ha : EvN X ρ a n) (hb : EvN X ρ b m) :
    EvN X ρ (.conv (.cmp .eq a b)) (if n = m then 1 else 0) := by
  refine ⟨?_, by split <;> omega⟩
  simp only [Expr.eval, ha.1, hb.1, IR.asInt, Cmp.op, C.cmpNum, convTo, Bits.n, C.wrapU, two64]
  by_cases h : n = m
  · simp [h]
  · have : ¬ ((n : Int) = m) := by omega
    simp [h, this]


/-! ### The trees -/

/-- The number of ones among the `n` low bits of `N`. -/
def popN (N : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => popN N n + N / 2 ^ n % 2

theorem popN_le (N n : Nat) : popN N n ≤ n := by
  induction n with
  | zero => simp [popN]
  | succ n ih => simp only [popN]; have := Nat.mod_lt (N / 2 ^ n) (by decide : 2 > 0); omega

theorem ev_popE {x : U64} {N : Nat} (hx : EvN X ρ x N) {n : Nat} (hn : n ≤ 64) :
    EvN X ρ (popE x n) (popN N n) := by
  induction n with
  | zero => exact ev_c64 (by decide)
  | succ n ih =>
    have hb : EvN X ρ (bitAt x n) (N / 2 ^ n % 2) := by
      have := ev_and (ev_shr hx (k := n) (by omega)) (ev_c64 (X := X) (ρ := ρ) (v := 1) (by decide))
      rwa [Nat.and_one_is_mod] at this
    exact ev_add (ih (by omega)) hb (by have := popN_le N n; have := Nat.mod_lt (N / 2 ^ n) (by decide : 2 > 0); omega)

/-- The number of `k < n` with `N < 2 ^ k`. -/
def clzN (N : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => clzN N n + if N < 2 ^ n then 1 else 0

theorem clzN_eq {N : Nat} (hN : N ≠ 0) (n : Nat) : clzN N n = n - (N.log2 + 1) := by
  induction n with
  | zero => simp [clzN]
  | succ n ih =>
    simp only [clzN, ih]
    have h := Nat.log2_lt hN (k := n)
    split <;> omega

theorem clzN_le (N n : Nat) : clzN N n ≤ n := by
  induction n with
  | zero => simp [clzN]
  | succ n ih => simp only [clzN]; split <;> omega

theorem ev_clzE {x : U64} {N : Nat} (hx : EvN X ρ x N) {n : Nat} (hn : n ≤ 64) :
    EvN X ρ (clzE x n) (clzN N n) := by
  induction n with
  | zero => exact ev_c64 (by decide)
  | succ n ih =>
    have hp : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have hl := ev_lt hx (ev_c64 (X := X) (ρ := ρ) hp)
    have hle := clzN_le N n
    exact ev_add (ih (by omega)) hl (by split <;> omega)

/-- The number of `j < n` with `N % 2 ^ (j + 1) = 0`. -/
def ctzN (N : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ctzN N n + if N % 2 ^ (n + 1) = 0 then 1 else 0

theorem mod_two_pow_eq_zero_iff {N : Nat} (hN : N ≠ 0) (k : Nat) : N % 2 ^ k = 0 ↔ k ≤ N.trailingZeros := by
  induction k generalizing N with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul]
    rw [Nat.trailingZeros_def N, if_neg hN]
    split
    next h =>
      have h2 : N / 2 ≠ 0 := by omega
      rw [h, Nat.zero_add, Nat.mul_eq_zero, ih h2]
      omega
    next h =>
      constructor
      · intro h'; omega
      · intro h'; omega

theorem ctzN_eq {N : Nat} (hN : N ≠ 0) (n : Nat) : ctzN N n = min n N.trailingZeros := by
  induction n with
  | zero => simp [ctzN]
  | succ n ih =>
    simp only [ctzN, ih, mod_two_pow_eq_zero_iff hN]
    split <;> omega

theorem ctzN_le (N n : Nat) : ctzN N n ≤ n := by
  induction n with
  | zero => simp [ctzN]
  | succ n ih => simp only [ctzN]; split <;> omega

theorem ev_ctzE {x : U64} {N : Nat} (hx : EvN X ρ x N) {n : Nat} (hn : n ≤ 64) :
    EvN X ρ (ctzE x n) (ctzN N n) := by
  induction n with
  | zero => exact ev_c64 (by decide)
  | succ n ih =>
    have hp : 2 ^ (n + 1) - 1 < 2 ^ 64 := by
      have : 2 ^ (n + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hn
      have : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
      omega
    have ha := ev_and hx (ev_c64 (X := X) (ρ := ρ) hp)
    rw [Nat.and_two_pow_sub_one_eq_mod] at ha
    have he := ev_eq ha (ev_c64 (X := X) (ρ := ρ) (v := 0) (by decide))
    have := ctzN_le N n
    exact ev_add (ih (by omega)) he (by split <;> omega)

theorem byteSwap_lt (n x : Nat) : C.byteSwap n x < 256 ^ n := by
  induction n generalizing x with
  | zero => simp [C.byteSwap]
  | succ n ih =>
    simp only [C.byteSwap, Nat.pow_succ]
    have h1 := ih (x / 256)
    have h2 : x % 256 < 256 := Nat.mod_lt _ (by decide)
    have : x % 256 * 256 ^ n ≤ 255 * 256 ^ n := Nat.mul_le_mul_right _ (by omega)
    omega

theorem ev_bswapE {n : Nat} (hn : n ≤ 8) {x : U64} {N : Nat} (hx : EvN X ρ x N) :
    EvN X ρ (bswapE x n) (C.byteSwap n N) := by
  induction n generalizing x N with
  | zero => exact ev_c64 (by decide)
  | succ n ih =>
    have hb := ev_and hx (ev_c64 (X := X) (ρ := ρ) (v := 255) (by decide))
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (2 : Nat) ^ 8 = 256 from rfl] at hb
    have hpow : (2 : Nat) ^ (8 * n) = 256 ^ n := by rw [Nat.pow_mul]
    have h256 : 256 ^ (n + 1) ≤ 2 ^ 64 := by
      rw [show (2 : Nat) ^ 64 = 256 ^ 8 from rfl]; exact Nat.pow_le_pow_right (by decide) hn
    have hm : N % 256 < 256 := Nat.mod_lt _ (by decide)
    have hlo : N % 256 * 256 ^ n ≤ 255 * 256 ^ n := Nat.mul_le_mul_right _ (by omega)
    have hpn : 256 ^ (n + 1) = 256 ^ n * 256 := Nat.pow_succ ..
    have hs := ev_shl hb (k := 8 * n) (by omega) (by rw [hpow]; omega)
    have hr := ih (by omega) (ev_shr hx (k := 8) (by decide))
    rw [show (2 : Nat) ^ 8 = 256 from rfl] at hr
    have hlt := byteSwap_lt n (N / 256)
    rw [hpow] at hs
    have := ev_add hs hr (by omega)
    simpa only [bswapE, C.byteSwap] using this

/-! ### The lowered builtins -/

theorem ev_lowBits {w : Bits} {s : Bool} {x : Expr (.int w s)} {a : Int} (hx : x.eval X ρ = some (.int a))
    (hw : w.n ≤ 64) : EvN X ρ (lowBits x) (BitVec.ofInt w.n a).toNat := by
  have hp : 2 ^ w.n - 1 < 2 ^ 64 := by
    have : 2 ^ w.n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hw
    omega
  have hc : EvN X ρ (.conv x : U64) (a % 2 ^ 64).toNat := by
    refine ⟨?_, by omega⟩
    simp only [Expr.eval, hx, IR.asInt, convTo, Bits.n, C.wrapU, Bool.false_eq_true, ↓reduceIte]
    congr 2
    omega
  have := ev_and hc (ev_c64 (X := X) (ρ := ρ) hp)
  rw [Nat.and_two_pow_sub_one_eq_mod] at this
  have e : (a % 2 ^ 64).toNat % 2 ^ w.n = (BitVec.ofInt w.n a).toNat := by
    cases w <;> simp only [Bits.n, BitVec.toNat_ofInt] <;> omega
  rw [e] at this
  exact this

theorem cpopNatRec_eq {w : Nat} (x : BitVec w) (n acc : Nat) :
    x.cpopNatRec n acc = acc + popN x.toNat n := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [BitVec.cpopNatRec_succ, ih, popN, ← BitVec.testBit_toNat, Nat.toNat_testBit]
    omega

theorem wrapS32 {v : Int} (h0 : 0 ≤ v) (h : v ≤ 64) : C.wrapS 32 v = v := by
  unfold C.wrapS
  rw [BitVec.toInt_ofInt]
  simp [Int.bmod]
  omega

theorem fits_cint {z : Nat} (h : z ≤ 64) : Sty.IntFits .b32 true (z : Int) := by
  simp only [Sty.IntFits, ite_true, C.FitsSigned]
  have e : (2 : Int) ^ (Bits.b32.n - 1) = 2147483648 := rfl
  rw [e]; omega

/-- A count, converted to `int`. -/
theorem ev_count {t : U64} {z : Nat} (ht : EvN X ρ t z) (hz : z ≤ 64) :
    (Expr.conv (w' := .b32) (s' := true) t).eval X ρ = some (.int z) := by
  simp only [Expr.eval, ht.1, IR.asInt, convTo, Bits.n, ite_true]
  rw [wrapS32 (by omega) (by omega)]

/-- The lowered expression's type is `resTy`, and the operand is unsigned
of the builtin's width. -/
theorem bitExpr?_ty {b : Builtin} {w : Bits} {s : Bool} {x : Expr (.int w s)} {r : AExpr}
    (h : bitExpr? b x = some r) :
    r.1 = .int (resTy b w).1 (resTy b w).2 ∧ s = false ∧ widthOf b = some w.n := by
  unfold bitExpr? at h
  split at h
  next hc => cases h; exact ⟨rfl, hc⟩
  next => cases h

theorem none_bin {w s} {op : IntBin} {a b : Expr (.int w s)} (h : IR.asInt (a.eval X ρ) = none) :
    IR.asInt ((Expr.bin op a b).eval X ρ) = none := by
  simp only [Expr.eval, h]; rfl

theorem none_binR {w s} {op : IntBin} {a b : Expr (.int w s)} (h : IR.asInt (b.eval X ρ) = none) :
    IR.asInt ((Expr.bin op a b).eval X ρ) = none := by
  simp only [Expr.eval, h]; cases IR.asInt (a.eval X ρ) <;> rfl

theorem none_shift {w s} {w' s'} {op : Shift} {a : Expr (.int w s)} {b : Expr (.int w' s')} (h : IR.asInt (a.eval X ρ) = none) :
    IR.asInt ((Expr.shift op a b).eval X ρ) = none := by
  simp only [Expr.eval, h]; rfl

theorem none_cmp {w s} {op : Cmp} {a b : Expr (.int w s)} (h : IR.asInt (a.eval X ρ) = none) :
    IR.asInt ((Expr.cmp op a b : Expr .cint).eval X ρ) = none := by
  simp only [Expr.eval, h]; rfl

theorem none_conv' {w s w' s'} {a : Expr (.int w s)} (h : IR.asInt (a.eval X ρ) = none) :
    (Expr.conv a : Expr (.int w' s')).eval X ρ = none := by
  simp only [Expr.eval, h]

theorem none_conv {w s w' s'} {a : Expr (.int w s)} (h : IR.asInt (a.eval X ρ) = none) :
    IR.asInt ((Expr.conv a : Expr (.int w' s')).eval X ρ) = none := by
  rw [none_conv' h]; rfl

/-- The lowered expression is defined only on an integer operand. -/
theorem bitExpr_int {b : Builtin} {w : Bits} {s : Bool} {x : Expr (.int w s)} {r : AExpr}
    (h : bitExpr? b x = some r) {val : C.Val} (he : r.2.eval X ρ = some val) :
    ∃ a, x.eval X ρ = some (.int a) := by
  unfold bitExpr? at h
  split at h
  next hc =>
    cases h
    obtain ⟨-, hw⟩ := hc
    refine Classical.byContradiction fun hn => ?_
    have hx : IR.asInt (x.eval X ρ) = none := by
      cases hxe : x.eval X ρ with
      | none => rfl
      | some v => cases v with
        | int a => exact absurd ⟨a, hxe⟩ hn
        | _ => rfl
    have hl : IR.asInt ((lowBits x).eval X ρ) = none := none_bin (none_conv hx)
    have ht : IR.asInt ((tree b (lowBits x)).eval X ρ) = none := by
      cases b with
      | bswap n =>
        simp only [widthOf] at hw
        split at hw
        next hn' =>
          obtain ⟨k, hk⟩ : ∃ k, n / 8 = k + 1 := ⟨n / 8 - 1, by omega⟩
          simp only [tree, hk, bswapE]
          exact none_bin (none_shift (none_bin hl))
        next => cases hw
      | clz n | ctz n | popcount n =>
        simp only [widthOf] at hw
        split at hw
        next hn' =>
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          simp only [tree, clzE, ctzE, popE, bitAt]
          first
          | exact none_binR (none_conv (none_cmp hl))
          | exact none_binR (none_conv (none_cmp (none_bin hl)))
          | exact none_binR (none_bin (none_shift hl))
        next => cases hw
      | _ => simp [widthOf] at hw
    have := none_conv' (w' := (resTy b w).1) (s' := (resTy b w).2) ht
    simp only at he
    rw [he] at this
    cases this
  next => cases h

/-- **The lowered byte swap or bit count**: on an integer operand `a`,
the lowered expression has a value of its type, which is
`C.bitBuiltin b a` whenever that is defined. -/
theorem eval_bitExpr {b : Builtin} {w : Bits} {s : Bool} {x : Expr (.int w s)} {r : AExpr}
    (h : bitExpr? b x = some r) {a : Int} (hx : x.eval X ρ = some (.int a)) :
    ∃ z w' s', r.1 = .int w' s' ∧ r.2.eval X ρ = some (.int z) ∧ Sty.IntFits w' s' z ∧
      ∀ z', C.bitBuiltin b a = some z' → z' = z := by
  unfold bitExpr? at h
  split at h
  next hc =>
    obtain ⟨rfl, hw⟩ := hc
    cases h
    have hwn : w.n ≤ 64 := by cases w <;> decide
    have hN := ev_lowBits (X := X) (ρ := ρ) hx hwn
    have hNlt : (BitVec.ofInt w.n a).toNat < 2 ^ w.n := BitVec.isLt _
    cases b with
    | bswap n =>
      simp only [widthOf] at hw
      split at hw
      next hn =>
        cases hw
        have hb := ev_bswapE (n := w.n / 8) (by omega) hN
        have hlt := byteSwap_lt (w.n / 8) (BitVec.ofInt w.n a).toNat
        have h256 : 256 ^ (w.n / 8) = 2 ^ w.n := by
          rcases hn with h | h | h <;> rw [h] <;> rfl
        have hlt' : ((C.byteSwap (w.n / 8) (BitVec.ofInt w.n a).toNat : Nat) : Int) < 2 ^ w.n := by
          have := hlt; rw [h256] at this; exact_mod_cast this
        refine ⟨(C.byteSwap (w.n / 8) (BitVec.ofInt w.n a).toNat : Nat), w, false, rfl, ?_, ?_, ?_⟩
        · simp only [resTy, tree, Expr.eval, hb.1, IR.asInt, convTo, Bool.false_eq_true, ↓reduceIte, C.wrapU]
          rw [Int.emod_eq_of_lt (by omega) hlt']
        · simp only [Sty.IntFits, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by omega, hlt'⟩
        · intro z' hz'
          simp only [C.bitBuiltin, hn, ite_true, Option.some.injEq] at hz'
          exact hz'.symm
      next => cases hw
    | clz n =>
      simp only [widthOf] at hw
      split at hw
      next hn =>
        cases hw
        have hc := ev_clzE hN (n := w.n) hwn
        have hle := clzN_le (BitVec.ofInt w.n a).toNat w.n
        refine ⟨_, .b32, true, rfl, ev_count hc (by omega), ?_, ?_⟩
        · exact fits_cint (by omega)
        · intro z' hz'
          simp only [C.bitBuiltin] at hz'
          split at hz'
          next hne =>
            simp only [Option.some.injEq] at hz'
            subst hz'
            have hN0 : (BitVec.ofInt w.n a).toNat ≠ 0 := by
              intro h0; exact hne.2 (BitVec.eq_of_toNat_eq (by simp [h0]))
            rw [BitVec.toNat_clz, if_neg hne.2, clzN_eq hN0]
          next => cases hz'
      next => cases hw
    | ctz n =>
      simp only [widthOf] at hw
      split at hw
      next hn =>
        cases hw
        have hc := ev_ctzE hN (n := w.n) hwn
        have hle := ctzN_le (BitVec.ofInt w.n a).toNat w.n
        refine ⟨_, .b32, true, rfl, ev_count hc (by omega), ?_, ?_⟩
        · exact fits_cint (by omega)
        · intro z' hz'
          simp only [C.bitBuiltin] at hz'
          split at hz'
          next hne =>
            simp only [Option.some.injEq] at hz'
            subst hz'
            have hN0 : (BitVec.ofInt w.n a).toNat ≠ 0 := by
              intro h0; exact hne.2 (BitVec.eq_of_toNat_eq (by simp [h0]))
            have htz := Nat.trailingZeros_lt_of_lt_two_pow hN0 hNlt
            rw [BitVec.toNat_ctz, if_neg hne.2, ctzN_eq hN0]
            omega
          next => cases hz'
      next => cases hw
    | popcount n =>
      simp only [widthOf] at hw
      split at hw
      next hn =>
        cases hw
        have hc := ev_popE hN (n := w.n) hwn
        have hle := popN_le (BitVec.ofInt w.n a).toNat w.n
        refine ⟨_, .b32, true, rfl, ev_count hc (by omega), ?_, ?_⟩
        · exact fits_cint (by omega)
        · intro z' hz'
          simp only [C.bitBuiltin, hn, ite_true, Option.some.injEq] at hz'
          subst hz'
          rw [BitVec.toNat_cpop, cpopNatRec_eq]
          simp
      next => cases hw
    | _ => simp [widthOf] at hw
  next => cases h

end VerifiedCC.Proof.Lower.BitOps
