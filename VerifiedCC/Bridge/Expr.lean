/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Init
import VerifiedCC.IR.Instr.Sem

/-!
# The memory bridge: temporaries and expressions

A source temporary of type `t` (a `C.Val`) and a flat one (`t.width`
bits) are related by `TRel`: their values are related (`ValRel`), and an
integer is the flat bits read at the type's signedness, so it is
representable in the type. Every source integer is: constants, the
results of the C operators (`intArith_fits`, `intUnary_fits`), of
conversions, comparisons and loads are. A pointer is held only by a
temporary of pointer type, and a floating value only by a temporary of
its format, whose flat bits are its bit pattern (so the truth of an
integer condition is the flat word's).

`MemInv.eval`: whenever the source evaluates an expression, the flat
machine evaluates it too, to a related value (`Expr.eval` and
`Expr.feval` use the same C operators on the same integers).
-/

namespace VerifiedCC.Bridge

open C IR Flat

/-! ### Integers of a type -/

theorem Bits.n_pos (w : Bits) : 0 < w.n := by cases w <;> decide

/-- `x`, read at the signedness of `t`, is the integer `i` (a pointer
temporary never holds an integer). -/
def IntOf : (t : Sty) → BitVec t.width → Int → Prop
  | .int _ s, x, i => ival s x = i
  | .ptr, _, _ => False
  | .flt _, _, _ => False

/-- A floating value is held only by a temporary of its format; a complex
value by none (the IR has no complex temporaries). -/
def FltOk (t : Sty) : Val → Prop
  | .f32 _ => t = .flt .f32
  | .f64 _ => t = .flt .f64
  | .c32 _ _ | .c64 _ _ => False
  | _ => True

/-- Source and flat values of a temporary of type `t` (only a pointer
temporary holds a pointer). -/
def TRel (ta : TA) (m : Mem) (t : Sty) (v : Val) (x : BitVec t.width) : Prop :=
  ValRel ta m t.width v x ∧ (∀ i, v = .int i → IntOf t x i) ∧ (∀ p, v = .ptr p → t = .ptr) ∧ FltOk t v

theorem TRel.ext {ta ta' : TA} {m m' : Mem} (h : MemExt ta ta' m m') {t : Sty} {v : Val} {x : BitVec t.width}
    (hr : TRel ta m t v x) : TRel ta' m' t v x := ⟨h.valRel hr.1, hr.2.1, hr.2.2⟩

theorem ival_ofInt {w : Bits} {s : Bool} {v : Int} (h : Sty.IntFits w s v) : ival s (BitVec.ofInt w.n v) = v := by
  unfold Sty.IntFits at h
  unfold ival
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [BitVec.toNat_ofInt]
    have := Int.emod_emod_of_dvd v (Int.dvd_refl ((2 ^ w.n : Nat) : Int))
    rw [Int.emod_eq_of_lt (by omega) (by simpa using h.2)]
    omega
  · simp only [↓reduceIte] at h ⊢
    exact BitVec.toInt_ofInt_eq_self (Bits.n_pos w) h.1 h.2

theorem ofInt_ival {n : Nat} (s : Bool) (x : BitVec n) : BitVec.ofInt n (ival s x) = x := by
  unfold ival; cases s <;> simp

theorem ival_fits {w : Bits} (s : Bool) (x : BitVec w.n) : Sty.IntFits w s (ival s x) := by
  unfold Sty.IntFits ival
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h := x.isLt
    have e : ((2 ^ w.n : Nat) : Int) = 2 ^ w.n := by simp
    exact ⟨by omega, by omega⟩
  · simp only [↓reduceIte, FitsSigned]
    exact ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩

/-- An integer of type `.int w s` determines its bits. -/
theorem intOf_int {w : Bits} {s : Bool} {x : BitVec w.n} {i : Int} (h : IntOf (.int w s) x i) :
    x = BitVec.ofInt w.n i := by
  have h : ival s x = i := h
  rw [← h, ofInt_ival]

theorem trel_int {ta : TA} {m : Mem} {w : Bits} {s : Bool} {i : Int} (h : Sty.IntFits w s i) :
    TRel ta m (.int w s) (.int i) (BitVec.ofInt w.n i) :=
  ⟨rfl, (fun i' e => by cases e; exact ival_ofInt h), fun _ e => (by cases e), trivial⟩


/-! ### Floating values -/

theorem trel_fltVal {ta : TA} {m : Mem} (f : FFmt) (x : BitVec f.bits) : TRel ta m (.flt f) (fltVal f x) x := by
  cases f <;> refine ⟨?_, fun i e => ?_, fun p e => ?_, ?_⟩ <;> simp_all [fltVal, ValRel, FltOk]

/-- A value of the format in a floating temporary is the flat bits'
pattern. -/
theorem trel_flt_eq {ta : TA} {m : Mem} {f : FFmt} {v : Val} {x : BitVec f.bits} (h : TRel ta m (.flt f) v x)
    (hv : isFltOf f v = true) : v = fltVal f x := by
  obtain ⟨h1, -, -, -⟩ := h
  cases f <;> cases v <;> simp [isFltOf] at hv <;> simp [ValRel] at h1 <;> subst h1 <;> rfl

theorem fltNeg_fmt {f : FFmt} {v r : Val} (h : fltNeg f v = some r) : isFltOf f v = true := by
  cases f <;> cases v <;> first | rfl | cases h

theorem fltNeg_bits {f : FFmt} {v r : Val} (h : fltNeg f v = some r) : ∃ x, fltBits f r = some x ∧ r = fltVal f x := by
  cases f <;> cases v <;> (try cases h) <;> exact ⟨_, rfl, rfl⟩

theorem fltCmp_fmt {f : FFmt} {o : LeanCFrontend.Ast.CmpOp} {x y : Val} {t : Bool} (h : fltCmp f o x y = some t) :
    isFltOf f x = true ∧ isFltOf f y = true := by
  cases f <;> cases x <;> cases y <;> first | exact ⟨rfl, rfl⟩ | cases h

theorem fltToIntS_fmt {w : Bits} {s : Bool} {f : FFmt} {v : Val} {r : Int} (h : fltToIntS w s f v = some r) :
    isFltOf f v = true := by
  cases f <;> cases v <;> first | rfl | cases h

theorem toInt?_range' {fm : IEEEFloat.Format} {lo hi t : Int} {a : IEEEFloat.Bits fm}
    (h : IEEEFloat.Spec.toInt? fm lo hi a = some t) : lo ≤ t ∧ t ≤ hi := by
  unfold IEEEFloat.Spec.toInt? at h
  split at h
  · dsimp only at h; split at h
    · rename_i hc; cases h; exact hc
    · cases h
  · cases h

theorem fltToIntS_fits {w : Bits} {s : Bool} {f : FFmt} {v : Val} {r : Int} (h : fltToIntS w s f v = some r) :
    Sty.IntFits w s r := by
  have hr : w.min s ≤ r ∧ r ≤ w.max s := by
    cases f <;> cases v <;> (try cases h) <;> exact toInt?_range' h
  have hn := Bits.n_pos w
  unfold Bits.min Bits.max at hr
  unfold Sty.IntFits
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢
    have h1 : (1 : Nat) ≤ 2 ^ w.n := Nat.one_le_two_pow
    have e : ((2 ^ w.n - 1 : Nat) : Int) = ((2 ^ w.n : Nat) : Int) - 1 := by omega
    rw [e] at hr
    have e2 : ((2 ^ w.n : Nat) : Int) = (2 : Int) ^ w.n := by simp
    omega
  · simp only [↓reduceIte, FitsSigned] at hr ⊢
    have h1 : (1 : Nat) ≤ 2 ^ (w.n - 1) := Nat.one_le_two_pow
    have e : ((2 ^ (w.n - 1) - 1 : Nat) : Int) = ((2 ^ (w.n - 1) : Nat) : Int) - 1 := by omega
    rw [e] at hr
    have e2 : ((2 ^ (w.n - 1) : Nat) : Int) = (2 : Int) ^ (w.n - 1) := by simp
    omega

theorem fltBits_intToFltS (s : Bool) (f : FFmt) (v : Int) :
    ∃ x, fltBits f (intToFltS s f v) = some x ∧ intToFltS s f v = fltVal f x := by
  cases f <;> exact ⟨_, rfl, rfl⟩

/-! ### The C operators give integers of their type -/

theorem fits_wrapU {w : Bits} (v : Int) : Sty.IntFits w false (wrapU w.n v) := by
  unfold Sty.IntFits wrapU
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h : (0 : Int) < 2 ^ w.n := Int.pow_pos (by decide)
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ h⟩

theorem fits_wrapS {w : Bits} (v : Int) : Sty.IntFits w true (wrapS w.n v) := by
  have := ival_fits (w := w) true (BitVec.ofInt w.n v)
  unfold ival at this; simpa [wrapS] using this

theorem fits_checkS {w : Bits} {v r : Int} (h : checkS w.n v = some r) : Sty.IntFits w true r := by
  unfold checkS at h
  split at h
  · cases h; unfold Sty.IntFits; simpa
  · cases h

theorem fitsSigned_tmod {w : Nat} {a b : Int} (ha : FitsSigned w a) (hb : FitsSigned w b) (h0 : b ≠ 0) :
    FitsSigned w (a.tmod b) := by
  have h1 := Int.natAbs_tmod a b
  have h2 : a.natAbs % b.natAbs < b.natAbs := Nat.mod_lt _ (by omega)
  unfold FitsSigned at *
  omega

theorem fitsSigned_ediv_pow {w : Nat} {a : Int} (k : Nat) (ha : FitsSigned w a) : FitsSigned w (a / 2 ^ k) := by
  have hd : (0:Int) < 2 ^ k := Int.pow_pos (by decide)
  unfold FitsSigned at *
  rcases Int.lt_or_le a 0 with h | h
  · have h1 : a / 2 ^ k < 0 := Int.ediv_neg_of_neg_of_pos h hd
    have h2 : a ≤ a / 2 ^ k := Int.le_ediv_of_mul_le hd (by
      have : (1:Int) ≤ 2 ^ k := hd
      have := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt h) this; simpa using this)
    omega
  · have h1 : 0 ≤ a / 2 ^ k := Int.ediv_nonneg h (Int.le_of_lt hd)
    have h2 : a / 2 ^ k ≤ a := Int.ediv_le_self _ h
    omega

theorem fits_bit {w : Bits} (s : Bool) (r : BitVec w.n) : Sty.IntFits w s (if s then r.toInt else r.toNat) := by
  have := ival_fits (w := w) s r
  unfold ival at this; exact this

/-- The binary operators give integers of their type. -/
theorem intArith_fits {w w' : Bits} {s s' : Bool} {op : LeanCFrontend.Ast.ArithOp} {a b r : Int}
    (ha : Sty.IntFits w s a) (hb : Sty.IntFits w' s' b) (hw : op = .shl ∨ op = .shr ∨ (w' = w ∧ s' = s))
    (h : intArith op s w.n a b = some r) : Sty.IntFits w s r := by
  cases op with
  | add | sub | mul =>
    simp only [intArith] at h
    cases s
    · simp at h; subst h; exact fits_wrapU _
    · exact fits_checkS (by simpa using h)
  | div =>
    simp only [intArith] at h
    split at h
    · cases h
    · have hb : Sty.IntFits w s b := by rcases hw with hw | hw | ⟨rfl, rfl⟩ <;> first | cases hw | exact hb
      cases s
      · simp at h; subst h
        unfold Sty.IntFits at ha hb ⊢; simp at ha hb ⊢
        have : 0 ≤ a / b := Int.ediv_nonneg ha.1 hb.1
        have : a / b ≤ a := Int.ediv_le_self _ ha.1
        omega
      · exact fits_checkS (by simpa using h)
  | rem =>
    simp only [intArith] at h
    split at h
    · cases h
    · rename_i h0
      have hb : Sty.IntFits w s b := by rcases hw with hw | hw | ⟨rfl, rfl⟩ <;> first | cases hw | exact hb
      cases s
      · simp at h; subst h
        unfold Sty.IntFits at ha hb ⊢; simp at ha hb ⊢
        exact ⟨Int.emod_nonneg _ h0, by have := Int.emod_lt_of_pos a (b := b) (by omega); omega⟩
      · simp only [↓reduceIte] at h
        split at h
        · cases h
          unfold Sty.IntFits at ha hb ⊢; simp at ha hb ⊢
          exact fitsSigned_tmod ha hb h0
        · cases h
  | shl =>
    simp only [intArith] at h
    split at h
    · cases h
    · cases s
      · simp at h; subst h; exact fits_wrapU _
      · simp only [↓reduceIte, Option.some.injEq] at h
        subst h; exact fits_wrapS _
  | shr =>
    simp only [intArith] at h
    split at h
    · cases h
    · cases h
      unfold Sty.IntFits at ha ⊢
      cases s
      · simp at ha ⊢
        have hd : (0:Int) < 2 ^ b.toNat := Int.pow_pos (by decide)
        have : 0 ≤ a / 2 ^ b.toNat := Int.ediv_nonneg ha.1 (Int.le_of_lt hd)
        have : a / 2 ^ b.toNat ≤ a := Int.ediv_le_self _ ha.1
        omega
      · simp at ha ⊢; exact fitsSigned_ediv_pow _ ha
  | bitAnd | bitXor | bitOr =>
    simp only [intArith] at h
    cases h
    exact fits_bit s _

theorem intUnary_fits {w : Bits} {s : Bool} {op : LeanCFrontend.Ast.UnaryArith} {a r : Int}
    (h : intUnary op s w.n a = some r) : Sty.IntFits w s r := by
  cases op with
  | neg =>
    simp only [intUnary] at h
    cases s
    · simp at h; subst h; exact fits_wrapU _
    · exact fits_checkS (by simpa using h)
  | bitNot =>
    simp only [intUnary, Option.some.injEq] at h
    subst h
    exact fits_bit s _

theorem fits_convTo (w : Bits) (s : Bool) (v : Int) : Sty.IntFits w s (convTo w s v) := by
  unfold convTo
  cases s
  · exact fits_wrapU v
  · simp only [↓reduceIte, wrapS]
    exact ival_fits (w := w) true _

theorem ival_ofInt_conv (w : Bits) (s : Bool) (v : Int) : ival s (BitVec.ofInt w.n v) = convTo w s v := by
  unfold ival convTo
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, wrapU, BitVec.toNat_ofInt]
    have h : (0 : Int) < 2 ^ w.n := Int.pow_pos (by decide)
    have := Int.emod_nonneg v (b := 2 ^ w.n) (by omega)
    simp only [Int.natCast_pow, Int.cast_ofNat_Int]
    omega
  · rfl

theorem fits_bool (b : Bool) : Sty.IntFits .b32 true (if b then 1 else 0) := by
  cases b <;> decide

theorem boolBits_eq (b : Bool) : boolBits b = BitVec.ofInt 32 (if b then 1 else 0) := by
  cases b <;> rfl

/-! ### Contexts and temporaries -/

/-- The addresses the flat machine gives symbols and slots are the target
addresses of the blocks the source gives them. -/
def AddrRel {α : Type} (ta : TA) (m : Mem) (blkOf : α → Option BlockId) (addrOf : α → Option Nat) : Prop :=
  ∀ g b, blkOf g = some b → ∃ blk a, m.blocks b = some blk ∧ ta b = some a ∧ addrOf g = some a

theorem AddrRel.ext {α : Type} {ta ta' : TA} {m m' : Mem} (h : MemExt ta ta' m m') {blkOf : α → Option BlockId}
    {addrOf : α → Option Nat} (hr : AddrRel ta m blkOf addrOf) : AddrRel ta' m' blkOf addrOf := by
  intro g b hg
  obtain ⟨blk, a, hb, hta, ha⟩ := hr g b hg
  obtain ⟨blk', hb', -, -⟩ := h.blk b blk hb
  exact ⟨blk', a, hb', by rw [h.ta_eq b (by simp [hb]), hta], ha⟩

/-- Source and flat temporaries. -/
def TempsRel (ta : TA) (m : Mem) (ρ : Cfg.Temps) (env : FTemps) : Prop :=
  ∀ t (x : Temp t), TRel ta m t (ρ ⟨t, x⟩) (env.get x)

theorem TempsRel.ext {ta ta' : TA} {m m' : Mem} (h : MemExt ta ta' m m') {ρ : Cfg.Temps} {env : FTemps}
    (hr : TempsRel ta m ρ env) : TempsRel ta' m' ρ env := fun t x => (hr t x).ext h

theorem FTemps.get_set_self (env : FTemps) {t : Sty} (x : Temp t) (v : BitVec t.width) :
    (env.set x v).get x = v := by
  simp [FTemps.get, FTemps.set]

/-- An indeterminate value is related to any bits. -/
theorem trel_undef (ta : TA) (m : Mem) (t : Sty) (x : BitVec t.width) : TRel ta m t .undef x :=
  ⟨trivial, (fun _ h => by cases h), (fun _ h => by cases h), trivial⟩

/-- **The temporaries at a function's entry** (`Cfg.Temps.start`,
`FTemps.start`) are related when the first argument is, at the temp entry
parameter's type (`Func.resParam`). -/
theorem tempsRel_start {ta : TA} {m : Mem} {r : Option ATemp} {vs : List Val} {fvs : List FVal}
    (h : ∀ x v vs', r = some x → vs = v :: vs' → ∃ w fvs', fvs = ⟨x.1, w⟩ :: fvs' ∧ TRel ta m x.1 v w) :
    TempsRel ta m (Cfg.Temps.start r vs) (FTemps.start r fvs) := by
  intro t y
  cases r with
  | none => exact trel_undef ta m t _
  | some x =>
    cases vs with
    | nil => exact trel_undef ta m t _
    | cons v vs' =>
      obtain ⟨w, fvs', rfl, hv⟩ := h x v vs' rfl rfl
      obtain ⟨tx, x⟩ := x
      simp only [Cfg.Temps.start, Option.toList_some, List.zip_cons_cons, List.zip_nil_left, Cfg.Temps.setAll,
        Cfg.Temps.set, FTemps.start, ↓reduceDIte]
      by_cases he : (⟨t, y⟩ : ATemp) = ⟨tx, x⟩
      · cases he
        simp only [↓reduceIte, FTemps.get_set_self]
        exact hv
      · simp only [he, ↓reduceIte]
        exact trel_undef ta m t _

theorem FTemps.get_set_ne (env : FTemps) {t t' : Sty} (x : Temp t) (y : Temp t') (v : BitVec t.width)
    (h : (⟨t', y⟩ : ATemp) ≠ ⟨t, x⟩) : (env.set x v).get y = env.get y := by
  simp only [FTemps.get, FTemps.set]
  split
  · rename_i hh
    obtain ⟨rfl, hi⟩ := hh
    exfalso; apply h
    cases x; cases y; simp at hi; subst hi; rfl
  · rfl

theorem TempsRel.set {ta : TA} {m : Mem} {ρ : Cfg.Temps} {env : FTemps} (hr : TempsRel ta m ρ env)
    {t : Sty} (x : Temp t) {v : Val} {w : BitVec t.width} (hv : TRel ta m t v w) :
    TempsRel ta m (ρ.set ⟨t, x⟩ v) (env.set x w) := by
  intro t' y
  by_cases h : (⟨t', y⟩ : ATemp) = ⟨t, x⟩
  · cases h
    simp only [Cfg.Temps.set, ↓reduceIte, FTemps.get_set_self]
    exact hv
  · simp only [Cfg.Temps.set, h, ↓reduceIte]
    rw [FTemps.get_set_ne env x y w h]
    exact hr t' y

/-! ### Evaluation -/

theorem asInt_eq {v : Option Val} {i : Int} (h : asInt v = some i) : v = some (.int i) := by
  unfold asInt at h
  split at h
  · cases h; rfl
  · cases h

theorem intOf_of_trel {ta : TA} {m : Mem} {w : Bits} {s : Bool} {v : Val} {x : BitVec w.n} {i : Int}
    (h : TRel ta m (.int w s) v x) (hv : v = .int i) : ival s x = i := h.2.1 i hv

variable {ta : TA} {m : Mem} {f : FMem}

/-- Whenever the source evaluates an expression, the flat machine
evaluates it to a related value. -/
theorem eval_rel {X : Cfg.Ctx} {ρ : Cfg.Temps} {sym : SymRef → Option Nat} {slot : SlotId → Option Nat}
    {env : FTemps} (hsym : AddrRel ta m X.sym sym) (hslot : AddrRel ta m X.slot slot)
    (hρ : TempsRel ta m ρ env) :
    ∀ {t : Sty} (e : Expr t) {v : Val}, e.eval X ρ = some v →
      ∃ x, e.feval sym slot env = some x ∧ TRel ta m t v x
  | _, .temp x, v, h => by
    simp only [Expr.eval, Option.some.injEq] at h; subst h
    exact ⟨_, rfl, hρ _ x⟩
  | _, .const (w := w) (s := s) c, v, h => by
    simp only [Expr.eval, Option.some.injEq] at h; subst h
    refine ⟨c, rfl, ?_⟩
    have : constVal s c = ival s c := rfl
    rw [this, ← ofInt_ival s c]
    rw [show ival s (BitVec.ofInt w.n (ival s c)) = ival s c from ival_ofInt (ival_fits s c)]
    rw [ofInt_ival]
    exact ⟨by show c = BitVec.ofInt w.n (ival s c); rw [ofInt_ival], (fun i e => by cases e; rfl), fun _ e => (by cases e), trivial⟩
  | _, .bin (w := w) (s := s) op a b, v, h => by
    simp only [Expr.eval] at h
    split at h
    · rename_i x y hx hy
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨xa, hxa, hra⟩ := eval_rel hsym hslot hρ a (asInt_eq hx)
      obtain ⟨xb, hxb, hrb⟩ := eval_rel hsym hslot hρ b (asInt_eq hy)
      have ea := intOf_of_trel hra rfl
      have eb := intOf_of_trel hrb rfl
      refine ⟨BitVec.ofInt w.n r, by simp [Expr.feval, hxa, hxb, ea, eb, hr], trel_int ?_⟩
      exact intArith_fits (ea ▸ ival_fits s xa) (eb ▸ ival_fits s xb) (Or.inr (Or.inr ⟨rfl, rfl⟩)) hr
    · cases h
  | _, .shift (w := w) (w' := w') (s := s) (s' := s') op a n, v, h => by
    simp only [Expr.eval] at h
    split at h
    · rename_i x y hx hy
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨xa, hxa, hra⟩ := eval_rel hsym hslot hρ a (asInt_eq hx)
      obtain ⟨xb, hxb, hrb⟩ := eval_rel hsym hslot hρ n (asInt_eq hy)
      have ea := intOf_of_trel hra rfl
      have eb := intOf_of_trel hrb rfl
      refine ⟨BitVec.ofInt w.n r, by simp [Expr.feval, hxa, hxb, ea, eb, hr], trel_int ?_⟩
      exact intArith_fits (ea ▸ ival_fits s xa) (eb ▸ ival_fits s' xb)
        (by cases op <;> simp [Shift.op]) hr
    · cases h
  | _, .un (w := w) (s := s) op a, v, h => by
    simp only [Expr.eval] at h
    split at h
    · rename_i x hx
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨xa, hxa, hra⟩ := eval_rel hsym hslot hρ a (asInt_eq hx)
      have ea := intOf_of_trel hra rfl
      exact ⟨BitVec.ofInt w.n r, by simp [Expr.feval, hxa, ea, hr], trel_int (intUnary_fits hr)⟩
    · cases h
  | _, .cmp (w := w) (s := s) op a b, v, h => by
    simp only [Expr.eval] at h
    split at h
    · rename_i x y hx hy
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨xa, hxa, hra⟩ := eval_rel hsym hslot hρ a (asInt_eq hx)
      obtain ⟨xb, hxb, hrb⟩ := eval_rel hsym hslot hρ b (asInt_eq hy)
      have ea := intOf_of_trel hra rfl
      have eb := intOf_of_trel hrb rfl
      refine ⟨boolBits (cmpNum op.op x y), by simp [Expr.feval, hxa, hxb, ea, eb], ?_⟩
      rw [boolBits_eq]; exact trel_int (fits_bool _)
    · cases h
  | _, .lnot (w := w) (s := s) a, v, h => by
    simp only [Expr.eval] at h
    split at h
    · rename_i x hx
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨xa, hxa, hra⟩ := eval_rel hsym hslot hρ a (asInt_eq hx)
      have ea := intOf_of_trel hra rfl
      refine ⟨boolBits (x == 0), by simp [Expr.feval, hxa, ea], ?_⟩
      rw [boolBits_eq]
      have e : (if (x == 0) = true then (1 : Int) else 0) = (if x = 0 then 1 else 0) := by
        by_cases hx0 : x = 0 <;> simp [hx0]
      rw [e]
      have h := trel_int (ta := ta) (m := m) (w := .b32) (s := true) (fits_bool (decide (x = 0)))
      simp only [decide_eq_true_eq] at h
      exact h
    · cases h
  | _, .conv (w := w) (w' := w') (s := s) (s' := s') a, v, h => by
    simp only [Expr.eval] at h
    split at h
    · rename_i x hx
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨xa, hxa, hra⟩ := eval_rel hsym hslot hρ a (asInt_eq hx)
      have ea := intOf_of_trel hra rfl
      refine ⟨BitVec.ofInt w'.n x, by simp [Expr.feval, hxa, ea], ?_⟩
      refine ⟨?_, fun i e => ?_, fun _ e => (by cases e), trivial⟩
      · show BitVec.ofInt w'.n x = BitVec.ofInt w'.n (convTo w' s' x)
        rw [← ival_ofInt_conv, ofInt_ival]
      · cases e; exact ival_ofInt_conv w' s' x
    · cases h
  | _, .sym g, v, h => by
    simp only [Expr.eval] at h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨blk, a, hblk, hta, ha⟩ := hsym g b hb
    exact ⟨BitVec.ofNat 64 a, by simp [Expr.feval, ha], ⟨a, ⟨blk, a, hblk, hta, Nat.zero_le _, rfl⟩, rfl⟩,
      (fun i e => by cases e), fun _ _ => rfl, trivial⟩
  | _, .slot s, v, h => by
    simp only [Expr.eval] at h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨blk, a, hblk, hta, ha⟩ := hslot s b hb
    exact ⟨BitVec.ofNat 64 a, by simp [Expr.feval, ha], ⟨a, ⟨blk, a, hblk, hta, Nat.zero_le _, rfl⟩, rfl⟩,
      (fun i e => by cases e), fun _ _ => rfl, trivial⟩
  | _, .null, v, h => by
    simp only [Expr.eval, Option.some.injEq] at h; subst h
    exact ⟨0, rfl, ⟨0, rfl, rfl⟩, (fun i e => by cases e), fun _ _ => rfl, trivial⟩

  | _, .fconst (f := f) c, v, h => by
    simp only [Expr.eval, Option.some.injEq] at h; subst h
    exact ⟨c, rfl, trel_fltVal f c⟩
  | _, .fneg (f := f) a, v, h => by
    simp only [Expr.eval] at h
    obtain ⟨va, hva, hn⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨xa, hxa, hra⟩ := eval_rel hsym hslot hρ a hva
    rw [trel_flt_eq hra (fltNeg_fmt hn)] at hn
    obtain ⟨xr, hb, rfl⟩ := fltNeg_bits hn
    exact ⟨xr, by simp [Expr.feval, hxa, hn, hb], trel_fltVal f xr⟩
  | _, .fcmp (f := f) op a b, v, h => by
    simp only [Expr.eval] at h
    split at h
    · rename_i x y hx hy
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨xa, hxa, hra⟩ := eval_rel hsym hslot hρ a hx
      obtain ⟨xb, hxb, hrb⟩ := eval_rel hsym hslot hρ b hy
      have hf := fltCmp_fmt ht
      rw [trel_flt_eq hra hf.1, trel_flt_eq hrb hf.2] at ht
      refine ⟨boolBits t, by simp [Expr.feval, hxa, hxb, ht], ?_⟩
      rw [boolBits_eq]; exact trel_int (fits_bool _)
    · cases h
  | _, .ftruth (f := f) a, v, h => by
    simp only [Expr.eval] at h
    split at h
    · rename_i x hx
      split at h
      · rename_i hf
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨xa, hxa, hra⟩ := eval_rel hsym hslot hρ a hx
        rw [trel_flt_eq hra hf] at ht
        refine ⟨boolBits t, by simp [Expr.feval, hxa, ht], ?_⟩
        rw [boolBits_eq]; exact trel_int (fits_bool _)
      · cases h
    · cases h
  | _, .itof (s := s) (f := f) a, v, h => by
    simp only [Expr.eval] at h
    split at h
    · rename_i x hx
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨xa, hxa, hra⟩ := eval_rel hsym hslot hρ a (asInt_eq hx)
      have ea := intOf_of_trel hra rfl
      obtain ⟨b, hb, e⟩ := fltBits_intToFltS s f x
      refine ⟨b, by simp [Expr.feval, hxa, ea, hb], ?_⟩
      rw [e]; exact trel_fltVal f b
    · cases h
  | _, .ftoi (f := f) (w := w) (s := s) a, v, h => by
    simp only [Expr.eval] at h
    split at h
    · rename_i x hx
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨xa, hxa, hra⟩ := eval_rel hsym hslot hρ a hx
      rw [trel_flt_eq hra (fltToIntS_fmt hr)] at hr
      exact ⟨BitVec.ofInt w.n r, by simp [Expr.feval, hxa, hr], trel_int (fltToIntS_fits hr)⟩
    · cases h

end VerifiedCC.Bridge
