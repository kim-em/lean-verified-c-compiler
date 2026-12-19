/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Rules

/-!
# The expression tiles compute their expression's flat value

`flatVal θ A e` is the value of a pure expression over flat values
(64-bit patterns at the type's width): temporaries' values `θ`, slot and
symbol addresses `A`; `none` exactly where `Cfg`'s expression is
undefined for a reason the machine can see (division by zero, a signed
quotient that overflows, a shift count out of range) or an address is
missing. Signed overflow wraps here: wherever the flat `Cfg` evaluation
(lane C's `Expr.feval`, `IR/Expr/Flat.lean`) is defined it agrees with
`flatVal` (`Expr.flat_eq_flatVal`, `Proof/Select/Flat.lean`; `flatVal`
is the specification of the tiles, stated without `Mx`).

`TileOK`: a tile runs (`execs`) without touching memory, its result
operand holds a value in its low bits, it writes no register but its own
scratch registers (`Frame`), and its result is an immediate, a
temporary's register or one of its scratch registers (`ResOK`). The
expression rules' soundness (`Proof/Select/Sound.lean`) is stated over
`flatVal`, and the tiler's (`Proof/Select/Tiler.lean`) over `TileOK`.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx

/-! ### The flat value of an expression -/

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
  -- The floats slice: the flat semantics' operations on the bit
  -- patterns (`Expr.feval`).
  | _, .fconst b => some (toW b)
  | _, .fneg (f := f) a => do
      let r ← (C.fltNeg f (fltVal f (ofW (← flatVal θ A a)))).bind (fltBits f)
      pure (toW r)
  | _, .fcmp (f := f) op a b => do
      let x ← flatVal θ A a
      let y ← flatVal θ A b
      pure (boolBits (← C.fltCmp f op.op (fltVal f (ofW x)) (fltVal f (ofW y))))
  | _, .ftruth (f := f) a => do
      pure (boolBits (← C.fltTruth (fltVal f (ofW (← flatVal θ A a)))))
  | _, .itof (s := s) (f := f) a => do
      let r ← fltBits f (intToFltS s f (ival s (ofW (← flatVal θ A a))))
      pure (toW r)
  | _, .ftoi (f := f) (w := w) (s := s) a => do
      let r ← fltToIntS w s f (fltVal f (ofW (← flatVal θ A a)))
      pure (BitVec.ofInt w.n r)

/-! ### Registers and tiles -/

/-- `ρ'` differs from `ρ` at most in the scratch registers `k ≤ j < k'`. -/
def Frame (k k' : Nat) (ρ ρ' : Regs) : Prop := ∀ r, (∀ j, k ≤ j → j < k' → r ≠ tmpReg j) → ρ' r = ρ r

/-- Temporaries have distinct registers. -/
theorem tempReg_inj {t t' : Sty} {x : Temp t} {y : Temp t'} (h : tempReg x = tempReg y) :
    (⟨t, x⟩ : ATemp) = ⟨t', y⟩ := by
  have h' : tempId t x.idx = tempId t' y.idx := congrArg Mx.VReg.id h
  obtain ⟨i⟩ := x
  obtain ⟨j⟩ := y
  have hij : i = j ∧ t = t' := by
    rcases t with ⟨w, s⟩ | _ | f <;> rcases t' with ⟨w', s'⟩ | _ | f' <;>
      (try cases w) <;> (try cases s) <;> (try cases w') <;> (try cases s') <;> (try cases f) <;>
      (try cases f') <;> simp only [tempId, styCode, Bool.cond_true, Bool.cond_false] at h' <;>
      first | (exact ⟨by omega, rfl⟩) | (exfalso; omega)
  obtain ⟨rfl, rfl⟩ := hij
  rfl

theorem tempReg_ne_tmpReg {t : Sty} (x : Temp t) (j : Nat) : tempReg x ≠ tmpReg j := by
  intro h; have := congrArg VReg.id h; simp only [tempReg, tmpReg] at this
  have := tempId_mod t x.idx; omega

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

theorem readOp_noMem (FL : FlatLayout) (R : Nat → Bool) (a : Act) (m : FMem)
    (w : Bits) {k : Nat} {o : Opnd} (h : ResOK k o) : readOp FL R a m w o = .ok (opVal a.regs o) := by
  cases o with
  | reg => rfl
  | imm => rfl
  | mem => exact absurd h id

section Tiles

variable {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool} {m : FMem}

/-- A tile from `k` runs to registers holding `v` in its result's low `w`
bits. -/
def TileOK (P : List Mx.Unit) (FL : FlatLayout) (R : Nat → Bool) (a : Act) (m : FMem)
    (x : Tile) (k : Nat) (w : Bits) (v : BitVec w.n) : Prop :=
  ∃ ρ', execs P FL R a m x.1 = .ok (ρ', m) ∧ low w (opVal ρ' x.2.1) = v ∧ Frame k x.2.2 a.regs ρ' ∧
    ResOK x.2.2 x.2.1 ∧ k ≤ x.2.2

/-- The tile `toReg` makes. -/
def toRegT (x : Tile) : Tile := ((toReg x).1, .reg (toReg x).2.1, (toReg x).2.2)

theorem toReg_ok {a : Act} {x : Tile} {k : Nat} {w : Bits} {v : BitVec w.n} (h : TileOK P FL R a m x k w v) :
    TileOK P FL R a m (toRegT x) k w v := by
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

theorem execs_single {a : Act} {i : Mx.Instr} {ρ : Regs} (h : exec P FL R a m i = .ok (ρ, m)) :
    execs P FL R a m [i] = .ok (ρ, m) := by
  simp only [execs, h]

/-- Two tiles in sequence. -/
theorem tile_seq {a : Act} {is₁ is₂ : List Mx.Instr} {o₁ o₂ : Opnd} {k k₁ k₂ : Nat} {w₁ w₂ : Bits}
    {v₁ : BitVec w₁.n} {v₂ : BitVec w₂.n} (h₁ : TileOK P FL R a m (is₁, o₁, k₁) k w₁ v₁)
    (h₂ : ∀ ρ, Frame k k₁ a.regs ρ → TileOK P FL R { a with regs := ρ } m (is₂, o₂, k₂) k₁ w₂ v₂) :
    ∃ ρ₂, execs P FL R a m (is₁ ++ is₂) = .ok (ρ₂, m) ∧ low w₁ (opVal ρ₂ o₁) = v₁ ∧ low w₂ (opVal ρ₂ o₂) = v₂ ∧
      Frame k k₂ a.regs ρ₂ ∧ ResOK k₂ o₁ ∧ ResOK k₂ o₂ ∧ k ≤ k₂ := by
  obtain ⟨ρ₁, he₁, hv₁, hf₁, hr₁, hk₁⟩ := h₁
  obtain ⟨ρ₂, he₂, hv₂, hf₂, hr₂, hk₂⟩ := h₂ ρ₁ hf₁
  dsimp only at he₁ hv₁ hf₁ hr₁ hk₁ he₂ hv₂ hf₂ hr₂ hk₂
  refine ⟨ρ₂, by rw [execs_append he₁]; exact he₂, ?_, hv₂, hf₁.trans hf₂ hk₁ hk₂, hr₁.mono hk₂, hr₂, by omega⟩
  rw [hr₁.stable hf₂]; exact hv₁

/-- A final instruction writing scratch register `k'` at width `w`. -/
theorem tile_last {a : Act} {is : List Mx.Instr} {k k' : Nat} {ρ₁ : Regs} {w : Bits} {i : Mx.Instr} {v : BitVec w.n}
    (he : execs P FL R a m is = .ok (ρ₁, m)) (hf : Frame k k' a.regs ρ₁) (hk : k ≤ k')
    (hi : exec P FL R { a with regs := ρ₁ } m i = .ok (ρ₁.setW w (tmpReg k') v, m)) :
    TileOK P FL R a m (is ++ [i], .reg (tmpReg k'), k' + 1) k w v :=
  ⟨_, by rw [execs_append he]; exact execs_single hi, Regs.setW_same _ _ _ _, hf.setW hk _ _,
    .inr ⟨k', by show k' < k' + 1; omega, rfl⟩, by show k ≤ k' + 1; omega⟩

/-- A final instruction setting scratch register `k'` to `y`, whose low
`w` bits are `v`. -/
theorem tile_set {a : Act} {is : List Mx.Instr} {k k' : Nat} {ρ₁ : Regs} {w : Bits} {i : Mx.Instr} {v : BitVec w.n}
    {y : BitVec 64} (he : execs P FL R a m is = .ok (ρ₁, m)) (hf : Frame k k' a.regs ρ₁) (hk : k ≤ k')
    (hi : exec P FL R { a with regs := ρ₁ } m i = .ok (ρ₁.set (tmpReg k') y, m)) (hy : low w y = v) :
    TileOK P FL R a m (is ++ [i], .reg (tmpReg k'), k' + 1) k w v :=
  ⟨_, by rw [execs_append he]; exact execs_single hi, by simp [opVal, Regs.set_same, hy], hf.set hk _,
    .inr ⟨k', by show k' < k' + 1; omega, rfl⟩, by show k ≤ k' + 1; omega⟩

/-- A tile of one operand and a final instruction. -/
theorem tile_one {a : Act} {ia : List Mx.Instr} {oa : Opnd} {k k₁ : Nat} {wa w : Bits} {va : BitVec wa.n}
    {i : Mx.Instr} {v : BitVec w.n} (ha : TileOK P FL R a m (ia, oa, k₁) k wa va)
    (hi : ∀ ρ, low wa (opVal ρ oa) = va → ResOK k₁ oa →
      ∃ y, exec P FL R { a with regs := ρ } m i = .ok (ρ.set (tmpReg k₁) y, m) ∧ low w y = v) :
    TileOK P FL R a m (ia ++ [i], .reg (tmpReg k₁), k₁ + 1) k w v := by
  obtain ⟨ρ₁, he, hv, hf, hr, hk⟩ := ha
  obtain ⟨y, hy, hyv⟩ := hi ρ₁ hv hr
  exact tile_set he hf hk hy hyv

/-- Two tiles and a final instruction. -/
theorem tile_two {a : Act} {ia ib : List Mx.Instr} {oa ob : Opnd} {k k₁ k₂ : Nat} {wa wb w : Bits}
    {va : BitVec wa.n} {vb : BitVec wb.n} {i : Mx.Instr} {v : BitVec w.n}
    (ha : TileOK P FL R a m (ia, oa, k₁) k wa va)
    (hb : ∀ ρ, Frame k k₁ a.regs ρ → TileOK P FL R { a with regs := ρ } m (ib, ob, k₂) k₁ wb vb)
    (hi : ∀ ρ, low wa (opVal ρ oa) = va → low wb (opVal ρ ob) = vb → ResOK k₂ oa → ResOK k₂ ob →
      ∃ y, exec P FL R { a with regs := ρ } m i = .ok (ρ.set (tmpReg k₂) y, m) ∧ low w y = v) :
    TileOK P FL R a m (ia ++ ib ++ [i], .reg (tmpReg k₂), k₂ + 1) k w v := by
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
def actAddrs (FL : FlatLayout) (a : Act) : Addrs :=
  { slot := fun s => (a.frame.slotOff s).map (a.base - ·), sym := fun g => FL.symAddr (Cfg.symOfRef a.unit g) }

theorem actAddrs_regs (FL : FlatLayout) (a : Act) (ρ : Regs) :
    actAddrs FL { a with regs := ρ } = actAddrs FL a := rfl

section Correct

variable {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool} {m : FMem}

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

end Correct

end VerifiedCC.Backend.X64.Select
