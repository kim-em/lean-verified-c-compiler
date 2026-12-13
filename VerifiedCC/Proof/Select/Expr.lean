/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Select
import VerifiedCC.Proof.Select.Exec

/-!
# The expression tiles compute their expression's flat value

`flatVal θ A e` is the value of a pure expression over flat values
(64-bit patterns at the type's width): temporaries' values `θ`, slot and
symbol addresses `A`; `none` exactly where `Cfg`'s expression is
undefined for a reason the machine can see (division by zero, a signed
quotient that overflows, a shift count out of range) or an address is
missing. Signed overflow wraps here: wherever the flat `Cfg` evaluation
(lane C, `IR/Expr/Flat.lean`, not yet on this branch) is defined it must
agree with `flatVal` (owed, `Expr.flat_eq_flatVal`; `flatVal` is the
specification of the tiles, stated without `Mx`).

`selExpr_correct`: if the registers of the temporaries hold `θ` in their
low bits (`RegsHold`) and `flatVal` is `some v`, the tile runs (`execs`)
without touching memory, its result operand holds `v` in its low bits,
it writes no register but its own scratch registers (`Frame`), and its
result is an immediate, a temporary's register or one of its scratch
registers (`ResOK`).

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx

/-! ### The flat value of an expression -/

/-- Values of temporaries, at their type's width. -/
abbrev TempVals := (t : Sty) → Temp t → BitVec (width t).n

/-- Addresses of slots and symbols. -/
structure Addrs where
  slot : SlotId → Option Nat
  sym : SymRef → Option Nat

/-- Comparisons at a signedness. -/
def cmpVal {n : Nat} (s : Bool) : Cmp → BitVec n → BitVec n → Bool
  | .eq, x, y => x == y
  | .ne, x, y => x != y
  | .lt, x, y => if s then x.slt y else x.ult y
  | .le, x, y => if s then x.sle y else x.ule y
  | .gt, x, y => if s then y.slt x else y.ult x
  | .ge, x, y => if s then y.sle x else y.ule x

/-- Integer operators at a signedness; `none` where the hardware faults. -/
def binVal {n : Nat} (s : Bool) : IntBin → BitVec n → BitVec n → Option (BitVec n)
  | .add, x, y => some (x + y)
  | .sub, x, y => some (x - y)
  | .mul, x, y => some (x * y)
  | .and, x, y => some (x &&& y)
  | .or, x, y => some (x ||| y)
  | .xor, x, y => some (x ^^^ y)
  | .div, x, y =>
      if y = 0 then none else if s ∧ x = BitVec.intMin n ∧ y = BitVec.allOnes n then none
      else some (if s then x.sdiv y else x.udiv y)
  | .rem, x, y =>
      if y = 0 then none else if s ∧ x = BitVec.intMin n ∧ y = BitVec.allOnes n then none
      else some (if s then x.srem y else x.umod y)

/-- A shift count: undefined if negative. -/
def countVal {n : Nat} (s : Bool) (c : BitVec n) : Option Nat := if s ∧ c.msb then none else some c.toNat

def flatVal (θ : TempVals) (A : Addrs) : {t : Sty} → Expr t → Option (BitVec (width t).n)
  | _, .temp x => some (θ _ x)
  | _, .const v => some v
  | _, .bin (s := s) op a b => do binVal s op (← flatVal θ A a) (← flatVal θ A b)
  | _, .shift (w := w) (s := s) (s' := s') op a n => do
      let va ← flatVal θ A a
      let c ← countVal s' (← flatVal θ A n)
      if c < w.n then
        some (match op with
          | .shl => va <<< c
          | .shr => if s then va.sshiftRight c else va >>> c)
      else none
  | _, .un op a => (flatVal θ A a).map fun v => match op with
      | .neg => - v
      | .not => ~~~ v
  | _, .cmp (s := s) op a b => do
      pure (if cmpVal s op (← flatVal θ A a) (← flatVal θ A b) then 1 else 0)
  | _, .lnot a => (flatVal θ A a).map fun v => if v = 0 then 1 else 0
  | _, .conv (w := w) (w' := w') (s := s) a => (flatVal θ A a).map fun v =>
      if w'.n ≤ w.n then v.setWidth w'.n else if s then v.signExtend w'.n else v.setWidth w'.n
  | _, .sym g => (A.sym g).map (BitVec.ofNat 64)
  | _, .slot s => (A.slot s).map (BitVec.ofNat 64)
  | _, .null => some 0

/-! ### Registers and tiles -/

/-- The temporaries' registers hold `θ` in their low bits. -/
def RegsHold (θ : TempVals) (ρ : Regs) : Prop := ∀ t (x : Temp t), low (width t) (ρ (tempReg x)) = θ t x

/-- `ρ'` differs from `ρ` at most in the scratch registers `k ≤ j < k'`. -/
def Frame (k k' : Nat) (ρ ρ' : Regs) : Prop := ∀ r, (∀ j, k ≤ j → j < k' → r ≠ tmpReg j) → ρ' r = ρ r

/-- A tile's result: an immediate, a temporary's register, or a scratch
register below `k'`. -/
def ResOK (k' : Nat) : Opnd → Prop
  | .imm _ => True
  | .reg r => (∃ t, ∃ x : Temp t, r = tempReg x) ∨ ∃ j < k', r = tmpReg j
  | .mem _ => False

/-- The value of a register or immediate operand. -/
def opVal (ρ : Regs) : Opnd → BitVec 64
  | .reg r => ρ r
  | .imm v => v
  | .mem _ => 0

theorem tempReg_ne_tmpReg {t : Sty} (x : Temp t) (j : Nat) : tempReg x ≠ tmpReg j := by
  intro h; have := congrArg VReg.id h; simp only [tempReg, tmpReg] at this; omega

theorem tmpReg_inj {i j : Nat} (h : tmpReg i = tmpReg j) : i = j := by
  have := congrArg VReg.id h; simp only [tmpReg] at this; omega

theorem Frame.refl (k k' : Nat) (ρ : Regs) : Frame k k' ρ ρ := fun _ _ => rfl

theorem Frame.trans {k k₁ k₂ : Nat} {ρ ρ₁ ρ₂ : Regs} (h₁ : Frame k k₁ ρ ρ₁) (h₂ : Frame k₁ k₂ ρ₁ ρ₂)
    (hk : k ≤ k₁) (hk₂ : k₁ ≤ k₂) : Frame k k₂ ρ ρ₂ := by
  intro r hr
  rw [h₂ r (fun j h1 h2 => hr j (Nat.le_trans hk h1) h2), h₁ r (fun j h1 h2 => hr j h1 (by omega))]

theorem Frame.regsHold {θ : TempVals} {k k' : Nat} {ρ ρ' : Regs} (h : Frame k k' ρ ρ') (hθ : RegsHold θ ρ) :
    RegsHold θ ρ' := by
  intro t x; rw [h _ (fun j _ _ => tempReg_ne_tmpReg x j)]; exact hθ t x

theorem Frame.mono {k k' k'' : Nat} {ρ ρ' : Regs} (h : Frame k k' ρ ρ') (hk : k' ≤ k'') : Frame k k'' ρ ρ' :=
  fun r hr => h r fun j h1 h2 => hr j h1 (by omega)

/-- Writing scratch register `k'` extends a frame to `k' + 1`. -/
theorem Frame.setW {k k' : Nat} {ρ ρ' : Regs} (h : Frame k k' ρ ρ') (hk : k ≤ k') (w : Bits) (v : BitVec w.n) :
    Frame k (k' + 1) ρ (ρ'.setW w (tmpReg k') v) := by
  intro r hr
  rw [Regs.setW_other _ _ _ (hr k' hk (by omega))]
  exact h r fun j h1 h2 => hr j h1 (by omega)

theorem Frame.set {k k' : Nat} {ρ ρ' : Regs} (h : Frame k k' ρ ρ') (hk : k ≤ k') (v : BitVec 64) :
    Frame k (k' + 1) ρ (ρ'.set (tmpReg k') v) := by
  intro r hr
  rw [Regs.set_other _ _ (hr k' hk (by omega))]
  exact h r fun j h1 h2 => hr j h1 (by omega)

theorem ResOK.mono {k k' : Nat} {o : Opnd} (h : ResOK k o) (hk : k ≤ k') : ResOK k' o := by
  cases o with
  | imm => trivial
  | reg r => rcases h with h | ⟨j, hj, rfl⟩; exact .inl h; exact .inr ⟨j, by omega, rfl⟩
  | mem => exact h

/-- A later tile from `k` keeps the result of an earlier one below `k`. -/
theorem ResOK.stable {k k' : Nat} {o : Opnd} {ρ ρ' : Regs} (h : ResOK k o) (hf : Frame k k' ρ ρ') :
    opVal ρ' o = opVal ρ o := by
  cases o with
  | imm => rfl
  | reg r =>
      simp only [opVal]
      refine hf r fun j hj _ he => ?_
      subst he
      rcases h with ⟨t, x, hx⟩ | ⟨i, hi, hx⟩
      · exact tempReg_ne_tmpReg x j hx.symm
      · have := tmpReg_inj hx; omega
  | mem => exact absurd h id

theorem readOp_noMem (nm : Nat → SymRef → String) (FL : FlatLayout) (R : Nat → Bool) (a : Act) (m : FMem)
    (w : Bits) {k : Nat} {o : Opnd} (h : ResOK k o) : readOp nm FL R a m w o = .ok (opVal a.regs o) := by
  cases o with
  | reg => rfl
  | imm => rfl
  | mem => exact absurd h id

section Tiles

variable {nm : Nat → SymRef → String} {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool} {m : FMem}

/-- A tile from `k` runs to registers holding `v` in its result's low `w`
bits. -/
def TileOK (nm : Nat → SymRef → String) (P : List Mx.Unit) (FL : FlatLayout) (R : Nat → Bool) (a : Act) (m : FMem)
    (x : Tile) (k : Nat) (w : Bits) (v : BitVec w.n) : Prop :=
  ∃ ρ', execs nm P FL R a m x.1 = .ok (ρ', m) ∧ low w (opVal ρ' x.2.1) = v ∧ Frame k x.2.2 a.regs ρ' ∧
    ResOK x.2.2 x.2.1 ∧ k ≤ x.2.2

/-- The tile `toReg` makes. -/
def toRegT (x : Tile) : Tile := ((toReg x).1, .reg (toReg x).2.1, (toReg x).2.2)

theorem toReg_ok {a : Act} {x : Tile} {k : Nat} {w : Bits} {v : BitVec w.n} (h : TileOK nm P FL R a m x k w v) :
    TileOK nm P FL R a m (toRegT x) k w v := by
  obtain ⟨is, o, k'⟩ := x
  obtain ⟨ρ', he, hv, hf, hr, hk⟩ := h
  cases o with
  | reg r => exact ⟨ρ', he, hv, hf, hr, hk⟩
  | mem => exact absurd hr id
  | imm c =>
      simp only at hk hv
      refine ⟨ρ'.setW .b64 (tmpReg k') (low .b64 c), ?_, ?_, hf.setW hk _ _, .inr ⟨k', by simp [toRegT, toReg], rfl⟩,
        by simp [toRegT, toReg]; omega⟩
      · simp only [toRegT, toReg]
        rw [execs_append he]
        rfl
      · simp only [toRegT, toReg, opVal, Regs.setW, Regs.set_same]
        rw [← hv]
        show BitVec.setWidth w.n (BitVec.setWidth 64 (BitVec.setWidth 64 c)) = BitVec.setWidth w.n c
        simp

theorem execs_single {a : Act} {i : Mx.Instr} {ρ : Regs} (h : exec nm P FL R a m i = .ok (ρ, m)) :
    execs nm P FL R a m [i] = .ok (ρ, m) := by
  simp only [execs, h]

/-- Two tiles in sequence. -/
theorem tile_seq {a : Act} {is₁ is₂ : List Mx.Instr} {o₁ o₂ : Opnd} {k k₁ k₂ : Nat} {w₁ w₂ : Bits}
    {v₁ : BitVec w₁.n} {v₂ : BitVec w₂.n} (h₁ : TileOK nm P FL R a m (is₁, o₁, k₁) k w₁ v₁)
    (h₂ : ∀ ρ, Frame k k₁ a.regs ρ → TileOK nm P FL R { a with regs := ρ } m (is₂, o₂, k₂) k₁ w₂ v₂) :
    ∃ ρ₂, execs nm P FL R a m (is₁ ++ is₂) = .ok (ρ₂, m) ∧ low w₁ (opVal ρ₂ o₁) = v₁ ∧ low w₂ (opVal ρ₂ o₂) = v₂ ∧
      Frame k k₂ a.regs ρ₂ ∧ ResOK k₂ o₁ ∧ ResOK k₂ o₂ ∧ k ≤ k₂ := by
  obtain ⟨ρ₁, he₁, hv₁, hf₁, hr₁, hk₁⟩ := h₁
  obtain ⟨ρ₂, he₂, hv₂, hf₂, hr₂, hk₂⟩ := h₂ ρ₁ hf₁
  dsimp only at he₁ hv₁ hf₁ hr₁ hk₁ he₂ hv₂ hf₂ hr₂ hk₂
  refine ⟨ρ₂, by rw [execs_append he₁]; exact he₂, ?_, hv₂, hf₁.trans hf₂ hk₁ hk₂, hr₁.mono hk₂, hr₂, by omega⟩
  rw [hr₁.stable hf₂]; exact hv₁

/-- A final instruction writing scratch register `k'` at width `w`. -/
theorem tile_last {a : Act} {is : List Mx.Instr} {k k' : Nat} {ρ₁ : Regs} {w : Bits} {i : Mx.Instr} {v : BitVec w.n}
    (he : execs nm P FL R a m is = .ok (ρ₁, m)) (hf : Frame k k' a.regs ρ₁) (hk : k ≤ k')
    (hi : exec nm P FL R { a with regs := ρ₁ } m i = .ok (ρ₁.setW w (tmpReg k') v, m)) :
    TileOK nm P FL R a m (is ++ [i], .reg (tmpReg k'), k' + 1) k w v :=
  ⟨_, by rw [execs_append he]; exact execs_single hi, Regs.setW_same _ _ _ _, hf.setW hk _ _,
    .inr ⟨k', by show k' < k' + 1; omega, rfl⟩, by show k ≤ k' + 1; omega⟩

/-- A final instruction setting scratch register `k'` to `y`, whose low
`w` bits are `v`. -/
theorem tile_set {a : Act} {is : List Mx.Instr} {k k' : Nat} {ρ₁ : Regs} {w : Bits} {i : Mx.Instr} {v : BitVec w.n}
    {y : BitVec 64} (he : execs nm P FL R a m is = .ok (ρ₁, m)) (hf : Frame k k' a.regs ρ₁) (hk : k ≤ k')
    (hi : exec nm P FL R { a with regs := ρ₁ } m i = .ok (ρ₁.set (tmpReg k') y, m)) (hy : low w y = v) :
    TileOK nm P FL R a m (is ++ [i], .reg (tmpReg k'), k' + 1) k w v :=
  ⟨_, by rw [execs_append he]; exact execs_single hi, by simp [opVal, Regs.set_same, hy], hf.set hk _,
    .inr ⟨k', by show k' < k' + 1; omega, rfl⟩, by show k ≤ k' + 1; omega⟩

/-- A tile of one operand and a final instruction. -/
theorem tile_one {a : Act} {ia : List Mx.Instr} {oa : Opnd} {k k₁ : Nat} {wa w : Bits} {va : BitVec wa.n}
    {i : Mx.Instr} {v : BitVec w.n} (ha : TileOK nm P FL R a m (ia, oa, k₁) k wa va)
    (hi : ∀ ρ, low wa (opVal ρ oa) = va → ResOK k₁ oa →
      ∃ y, exec nm P FL R { a with regs := ρ } m i = .ok (ρ.set (tmpReg k₁) y, m) ∧ low w y = v) :
    TileOK nm P FL R a m (ia ++ [i], .reg (tmpReg k₁), k₁ + 1) k w v := by
  obtain ⟨ρ₁, he, hv, hf, hr, hk⟩ := ha
  obtain ⟨y, hy, hyv⟩ := hi ρ₁ hv hr
  exact tile_set he hf hk hy hyv

/-- Two tiles and a final instruction. -/
theorem tile_two {a : Act} {ia ib : List Mx.Instr} {oa ob : Opnd} {k k₁ k₂ : Nat} {wa wb w : Bits}
    {va : BitVec wa.n} {vb : BitVec wb.n} {i : Mx.Instr} {v : BitVec w.n}
    (ha : TileOK nm P FL R a m (ia, oa, k₁) k wa va)
    (hb : ∀ ρ, Frame k k₁ a.regs ρ → TileOK nm P FL R { a with regs := ρ } m (ib, ob, k₂) k₁ wb vb)
    (hi : ∀ ρ, low wa (opVal ρ oa) = va → low wb (opVal ρ ob) = vb → ResOK k₂ oa → ResOK k₂ ob →
      ∃ y, exec nm P FL R { a with regs := ρ } m i = .ok (ρ.set (tmpReg k₂) y, m) ∧ low w y = v) :
    TileOK nm P FL R a m (ia ++ ib ++ [i], .reg (tmpReg k₂), k₂ + 1) k w v := by
  obtain ⟨ρ₂, he, hva, hvb, hf, hra, hrb, hk⟩ := tile_seq ha hb
  obtain ⟨y, hy, hyv⟩ := hi ρ₂ hva hvb hra hrb
  exact tile_set he hf hk hy hyv

end Tiles

@[simp] theorem Res.ok_bind {α β : Type} (x : α) (f : α → Res β) : (Res.ok x >>= f) = f x := rfl

@[simp] theorem Res.ofOption_some {α : Type} (x : α) : Res.ofOption (some x) = .ok x := rfl

@[simp] theorem ofNat_mod64 (x : Nat) : BitVec.ofNat 64 (x % 18446744073709551616) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]

@[simp] theorem Res.pure_eq {α : Type} (x : α) : (pure x : Res α) = .ok x := rfl

/-! ### The tiles are correct -/

/-- The slot and symbol addresses of activation `a`, as its `lea`s
compute them. -/
def actAddrs (nm : Nat → SymRef → String) (FL : FlatLayout) (a : Act) : Addrs :=
  { slot := fun s => (a.frame.slotOff s).map (a.base - ·), sym := fun g => FL.symAddr (nm a.unit g) }

theorem actAddrs_regs (nm : Nat → SymRef → String) (FL : FlatLayout) (a : Act) (ρ : Regs) :
    actAddrs nm FL { a with regs := ρ } = actAddrs nm FL a := rfl

section Correct

variable {nm : Nat → SymRef → String} {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool} {m : FMem}

theorem Option.bind_some_iff' {α β : Type} {x : Option α} {f : α → Option β} {b : β} :
    (x >>= f) = some b ↔ ∃ a, x = some a ∧ f a = some b := by
  cases x <;> simp [bind, Option.bind]

theorem cmpCond_eval {w : Bits} (s : Bool) (op : Cmp) (x y : BitVec w.n) :
    (cmpCond s op).eval x y = cmpVal s op x y := by
  cases op <;> cases s <;> rfl

theorem option_bind_eq_some {α β : Type} {x : Option α} {f : α → Option β} {b : β} :
    x.bind f = some b ↔ ∃ a, x = some a ∧ f a = some b := by
  cases x <;> simp

theorem shiftMask_eq {w w' : Bits} {s' : Bool} {x : BitVec 64} {vn : BitVec w'.n} {c : Nat}
    (hlow : low w' x = vn) (hc : countVal s' vn = some c) (hlt : c < w.n) : shiftMask w x = c := by
  have hcv : vn.toNat = c := by
    unfold countVal at hc; split at hc
    · cases hc
    · exact Option.some.inj hc
  have h1 : vn.toNat = x.toNat % 2 ^ w'.n := by rw [← hlow]; simp [low, BitVec.toNat_setWidth]
  have hd : 2 ^ 8 ∣ 2 ^ w'.n := Nat.pow_dvd_pow 2 (Bits.eight_le w')
  have h64 : c < 64 := Nat.lt_of_lt_of_le hlt (Bits.n_le w)
  have h8 : x.toNat % 2 ^ 8 = c := by
    rw [← Nat.mod_mod_of_dvd x.toNat hd, ← h1, hcv]; omega
  unfold shiftMask
  rw [BitVec.toNat_setWidth, h8]
  cases w <;> simp only [Bits.n] at hlt <;> simp <;> omega

theorem selExpr_correct {θ : TempVals} {t : Sty} (e : Expr t) :
    ∀ (a : Act) (k : Nat) (v : BitVec (width t).n), RegsHold θ a.regs →
      flatVal θ (actAddrs nm FL a) e = some v → TileOK nm P FL R a m (selExpr e k) k (width t) v := by
  induction e with
  | temp x =>
      intro a k v hθ hv
      simp only [flatVal, Option.some.injEq] at hv; subst hv
      exact ⟨a.regs, rfl, hθ _ x, .refl _ _ _, .inl ⟨_, x, rfl⟩, Nat.le_refl _⟩
  | const c =>
      intro a k v hθ hv
      obtain rfl : c = v := Option.some.inj hv
      exact ⟨a.regs, rfl, low_setWidth _ c, .refl _ _ _, trivial, Nat.le_refl _⟩
  | null =>
      intro a k v hθ hv
      obtain rfl : 0 = v := Option.some.inj hv
      exact ⟨a.regs, rfl, rfl, .refl _ _ _, trivial, Nat.le_refl _⟩
  | sym g =>
      intro a k v hθ hv
      cases hp : FL.symAddr (nm a.unit g) with
      | none => simp only [flatVal, actAddrs, hp] at hv; cases hv
      | some p =>
          simp only [flatVal, actAddrs, hp] at hv
          obtain rfl : BitVec.ofNat 64 p = v := Option.some.inj hv
          refine tile_set (is := []) (y := BitVec.ofNat 64 p) rfl (.refl _ _ _) (Nat.le_refl _) ?_
            (BitVec.setWidth_eq _)
          simp [exec, addrOf, baseVal, hp]
  | slot s =>
      intro a k v hθ hv
      cases hp : a.frame.slotOff s with
      | none => simp only [flatVal, actAddrs, hp] at hv; cases hv
      | some off =>
          simp only [flatVal, actAddrs, hp] at hv
          obtain rfl : BitVec.ofNat 64 (a.base - off) = v := Option.some.inj hv
          refine tile_set (is := []) (y := BitVec.ofNat 64 (a.base - off)) rfl (.refl _ _ _) (Nat.le_refl _) ?_
            (BitVec.setWidth_eq _)
          simp [exec, addrOf, baseVal, hp]
  | @un w s op a ih =>
      intro act k v hθ hv
      cases hva : flatVal θ (actAddrs nm FL act) a with
      | none => simp only [flatVal, hva] at hv; cases hv
      | some va =>
          simp only [flatVal, hva] at hv
          have hv' := Option.some.inj hv
          have ha := toReg_ok (ih act k va hθ hva)
          obtain ⟨⟨ia, ra, k₁⟩, ht⟩ : ∃ x, toReg (selExpr a k) = x := ⟨_, rfl⟩
          simp only [toRegT, ht] at ha
          simp only [selExpr, ht]
          refine tile_one ha fun ρ hra _ => ⟨writeW _ (ρ (tmpReg k₁)) v, ?_, low_writeW _ _ _⟩
          have hra' : low w (ρ ra) = va := hra
          rw [← hv']
          cases op <;> simp only [exec, Res.pure_eq, Regs.setW, hra'] <;> rfl
  | @lnot w s a ih =>
      intro act k v hθ hv
      cases hva : flatVal θ (actAddrs nm FL act) a with
      | none => simp only [flatVal, hva] at hv; cases hv
      | some va =>
          simp only [flatVal, hva] at hv
          have hv' := Option.some.inj hv
          have ha := toReg_ok (ih act k va hθ hva)
          obtain ⟨⟨ia, ra, k₁⟩, ht⟩ : ∃ x, toReg (selExpr a k) = x := ⟨_, rfl⟩
          simp only [toRegT, ht] at ha
          simp only [selExpr, ht]
          refine tile_one ha fun ρ hra _ => ⟨writeW .b32 (ρ (tmpReg k₁)) v, ?_, low_writeW _ _ _⟩
          have hra' : low w (ρ ra) = va := hra
          rw [← hv']
          simp only [exec, readOp, Res.ok_bind, Res.pure_eq, Regs.setW, hra', Cond.eval]
          have h0 : low w (0 : BitVec 64) = 0 := by simp [low]
          rw [h0]
          split <;> split <;> rename_i h h' <;>
            first | rfl | exact absurd ((beq_iff_eq (α := BitVec w.n)).mp h) h' | exact absurd ((beq_iff_eq (α := BitVec w.n)).mpr h') h
  | @cmp w s op a b iha ihb =>
      intro act k v hθ hv
      cases hva : flatVal θ (actAddrs nm FL act) a with
      | none => simp only [flatVal, hva] at hv; cases hv
      | some va =>
      cases hvb : flatVal θ (actAddrs nm FL act) b with
      | none => simp only [flatVal, hva, hvb] at hv; cases hv
      | some vb =>
          simp only [flatVal, hva, hvb] at hv
          have hv' := Option.some.inj hv
          have ha := toReg_ok (iha act k va hθ hva)
          obtain ⟨⟨ia, ra, k₁⟩, ht⟩ : ∃ x, toReg (selExpr a k) = x := ⟨_, rfl⟩
          simp only [toRegT, ht] at ha
          obtain ⟨⟨ib, ob, k₂⟩, hb⟩ : ∃ x, selExpr b k₁ = x := ⟨_, rfl⟩
          simp only [selExpr, ht, hb]
          refine tile_two ha (fun ρ hf => hb ▸ ihb { act with regs := ρ } k₁ vb (hf.regsHold hθ) hvb)
            fun ρ hra hrb _ hob => ⟨writeW .b32 (ρ (tmpReg k₂)) v, ?_, low_writeW _ _ _⟩
          have hra' : low w (ρ ra) = va := hra
          have hrb' : low w (opVal ρ ob) = vb := hrb
          rw [← hv']
          simp only [exec, readOp_noMem _ _ _ _ _ _ hob, Res.ok_bind, Res.pure_eq, Regs.setW, hra', hrb']
          rw [cmpCond_eval (w := w) s op va vb]
          rfl
  | @conv w w' s s' a ih =>
      intro act k v hθ hv
      cases hva : flatVal θ (actAddrs nm FL act) a with
      | none => simp only [flatVal, hva] at hv; cases hv
      | some va =>
          simp only [flatVal, hva] at hv
          have hv' := Option.some.inj hv
          have ha := ih act k va hθ hva
          obtain ⟨⟨ia, oa, k₁⟩, ht⟩ : ∃ x, selExpr a k = x := ⟨_, rfl⟩
          rw [ht] at ha
          simp only [selExpr, ht]
          by_cases hw : w'.n ≤ w.n
          · simp only [hw, ↓reduceIte] at hv' ⊢
            obtain ⟨ρ', he, hval, hf, hr, hk⟩ := ha
            refine ⟨ρ', he, ?_, hf, hr, hk⟩
            rw [← hv', ← hval]
            exact (low_low hw _).symm
          · simp only [hw, ↓reduceIte] at hv' ⊢
            refine tile_one ha fun ρ hra hoa => ?_
            have hra' : low w (opVal ρ oa) = va := hra
            have hle : w'.n ≤ 64 := Bits.n_le w'
            cases s
            · refine ⟨(low w (opVal ρ oa)).zeroExtend 64, ?_, ?_⟩
              · simp only [exec, readOp_noMem _ _ _ _ _ _ hoa, Res.ok_bind, Res.pure_eq]; rfl
              · rw [← hv', hra']
                simp only [Bool.false_eq_true, ↓reduceIte, low]
                exact BitVec.setWidth_setWidth_of_le _ hle
            · refine ⟨(low w (opVal ρ oa)).signExtend 64, ?_, ?_⟩
              · simp only [exec, readOp_noMem _ _ _ _ _ _ hoa, Res.ok_bind, Res.pure_eq]; rfl
              · rw [← hv', hra']
                exact setWidth_signExtend _ hle
  | @shift w w' s s' op a n iha ihn =>
      intro act k v hθ hv
      cases hva : flatVal θ (actAddrs nm FL act) a with
      | none => simp only [flatVal, hva] at hv; cases hv
      | some va =>
      cases hvn : flatVal θ (actAddrs nm FL act) n with
      | none => simp only [flatVal, hva, hvn] at hv; cases hv
      | some vn =>
          simp only [flatVal, hva, hvn, Option.bind_eq_bind, Option.bind_some] at hv
          obtain ⟨c, hc, hv⟩ := option_bind_eq_some.mp hv
          by_cases hlt : c < w.n
          · simp only [hlt, ↓reduceIte] at hv
            have hv' := Option.some.inj hv
            have ha := toReg_ok (iha act k va hθ hva)
            obtain ⟨⟨ia, ra, k₁⟩, ht⟩ : ∃ x, toReg (selExpr a k) = x := ⟨_, rfl⟩
            simp only [toRegT, ht] at ha
            obtain ⟨⟨ib, ob, k₂⟩, hb⟩ : ∃ x, selExpr n k₁ = x := ⟨_, rfl⟩
            simp only [selExpr, ht, hb]
            refine tile_two ha (fun ρ hf => hb ▸ ihn { act with regs := ρ } k₁ vn (hf.regsHold hθ) hvn)
              fun ρ hra hrn _ hob => ⟨writeW w (ρ (tmpReg k₂)) v, ?_, low_writeW _ _ _⟩
            have hra' : low w (ρ ra) = va := hra
            have hm := shiftMask_eq (w := w) hrn hc hlt
            rw [← hv']
            cases op
            · simp only [exec, readOp_noMem _ _ _ _ _ _ hob, Res.ok_bind, Res.pure_eq, Regs.setW, hra', hm]; rfl
            · cases s <;>
                simp only [exec, readOp_noMem _ _ _ _ _ _ hob, Res.ok_bind, Res.pure_eq, Regs.setW, hra', hm] <;> rfl
          · simp only [hlt, ↓reduceIte] at hv; cases hv
  | @bin w s op a b iha ihb =>
      intro act k v hθ hv
      cases hva : flatVal θ (actAddrs nm FL act) a with
      | none => simp only [flatVal, hva] at hv; cases hv
      | some va =>
      cases hvb : flatVal θ (actAddrs nm FL act) b with
      | none => simp only [flatVal, hva, hvb] at hv; cases hv
      | some vb =>
          simp only [flatVal, hva, hvb, Option.bind_eq_bind, Option.bind_some] at hv
          have ha := toReg_ok (iha act k va hθ hva)
          obtain ⟨⟨ia, ra, k₁⟩, ht⟩ : ∃ x, toReg (selExpr a k) = x := ⟨_, rfl⟩
          simp only [toRegT, ht] at ha
          cases op
          case div | rem =>
            obtain ⟨⟨ib, rb, k₂⟩, hb⟩ : ∃ x, toReg (selExpr b k₁) = x := ⟨_, rfl⟩
            simp only [selExpr, ht, hb, aluOf]
            refine tile_two ha (fun ρ hf => by
                have := toReg_ok (ihb { act with regs := ρ } k₁ vb (hf.regsHold hθ) hvb)
                simpa only [toRegT, hb] using this)
              fun ρ hra hrb _ _ => ⟨writeW w (ρ (tmpReg k₂)) v, ?_, low_writeW _ _ _⟩
            have hra' : low w (ρ ra) = va := hra
            have hrb' : low w (ρ rb) = vb := hrb
            simp only [binVal] at hv
            split at hv
            · cases hv
            split at hv
            · cases hv
            rename_i h0 hov
            have hv' := Option.some.inj hv
            rw [← hv']
            have c1 : ¬ low w (ρ rb) = 0 := by rw [hrb']; exact h0
            have c2 : ¬ (s = true ∧ low w (ρ ra) = BitVec.intMin w.n ∧ low w (ρ rb) = BitVec.allOnes w.n) := by
              rw [hra', hrb']; exact hov
            simp only [exec, c1, c2, ↓reduceIte, Res.pure_eq, Regs.setW]
            simp only [hra', hrb']
            rfl
          all_goals
            obtain ⟨⟨ib, ob, k₂⟩, hb⟩ : ∃ x, selExpr b k₁ = x := ⟨_, rfl⟩
            simp only [selExpr, ht, hb, aluOf]
            refine tile_two ha (fun ρ hf => hb ▸ ihb { act with regs := ρ } k₁ vb (hf.regsHold hθ) hvb)
              fun ρ hra hrb _ hob => ⟨writeW w (ρ (tmpReg k₂)) v, ?_, low_writeW _ _ _⟩
            have hra' : low w (ρ ra) = va := hra
            have hrb' : low w (opVal ρ ob) = vb := hrb
            have hv' := Option.some.inj hv
            rw [← hv']
            simp only [exec, readOp_noMem _ _ _ _ _ _ hob, Res.ok_bind, Res.pure_eq, Regs.setW, hra', hrb']
            rfl

end Correct

end VerifiedCC.Backend.X64.Select
