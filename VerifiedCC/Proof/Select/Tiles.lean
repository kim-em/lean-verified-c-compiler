/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Flat
import VerifiedCC.Proof.Select.Instr
import VerifiedCC.IR.Cfg.Flat
import VerifiedCC.Bridge.Basic

/-!
# Instruction tiles against the flat `Cfg` semantics

`selInstr_flat`: for an instruction other than a call, if the flat
`Cfg` semantics (`Cfg.FAct.instr`, lane C) runs it to temporaries `temps`
and memory `m'`, then its tile runs (`execs`) in a related `Mx`
activation to the same memory, with registers holding `temps`
(`RegsHold (ofFTemps temps)`). The activations are related by `ActRel`:
the same unit, frame base and frame layout, and the registers holding
the flat temporaries. The reserved bytes `R` are a parameter, the same on
both sides; the bytes a store may not write are those not
`Mx.writable` for the `Mx` activation's live allocations, equal to the
flat semantics' `writableB` for selected units (`writable_select`).

`ptrDiff` is the exact distance of the addresses over the integers,
divided by the scale rounding down (lane C's flat semantics). The tile
computes it with unsigned 64-bit operations that never fault
(`ptrDiff_math`): with `M` all ones when `p < q` and zero otherwise, it is
`((p - q) ^ M) / scale ^ M`. It is correct for every scale
`0 < scale < 2 ^ 63` (`Instr.ScaleOk`; element sizes), whatever the
addresses.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx

/-! ### Related activations -/

/-- A flat activation and an `Mx` activation agree on what tiles read. -/
structure ActRel (fa : Cfg.FAct) (a : Act) : Prop where
  unit : a.unit = fa.unit
  base : a.base = fa.base
  frame : a.frame = fa.fl
  regs : RegsHold (ofFTemps fa.temps) a.regs

theorem ActRel.addrs {FL : FlatLayout} {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) :
    actAddrs FL a = ⟨fa.slotAddr, fa.symAddr FL⟩ := by
  simp only [actAddrs, h.unit, h.base, h.frame]; rfl

theorem ActRel.regs_set {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) (ρ : Regs) (temps : FTemps)
    (hρ : RegsHold (ofFTemps temps) ρ) : ActRel { fa with temps } { a with regs := ρ } :=
  ⟨h.unit, h.base, h.frame, hρ⟩

theorem eval_flatVal {FL : FlatLayout} {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) {t : Sty} {e : Expr t}
    {v : BitVec t.width} (he : fa.eval FL e = some v) (hef : exprFltFree e = true) :
    flatVal (ofFTemps fa.temps) (actAddrs FL a) e = some (toW v) := by
  rw [h.addrs]; exact Expr.flat_eq_flatVal _ _ _ e v hef he

theorem RegsHold.congr {θ θ' : TempVals} {ρ : Regs} (h : RegsHold θ ρ) (he : ∀ t x, θ t x = θ' t x) :
    RegsHold θ' ρ := fun t x => (h t x).trans (he t x)

theorem ofFTemps_set (env : FTemps) {t : Sty} (x : Temp t) (v : BitVec t.width) (t' : Sty) (y : Temp t') :
    ofFTemps (env.set x v) t' y = (ofFTemps env).set x (toW v) t' y := by
  by_cases h : t' = t ∧ y.idx = x.idx
  · obtain ⟨rfl, hi⟩ := h
    simp [ofFTemps, FTemps.set, FTemps.get, TempVals.set, hi]
  · simp only [ofFTemps, FTemps.set, FTemps.get, TempVals.set, h, ↓reduceDIte]

/-- Writing a flat value into a temporary's register. -/
theorem RegsHold.setFlat {env : FTemps} {ρ : Regs} (h : RegsHold (ofFTemps env) ρ) {t : Sty} (x : Temp t)
    (v : BitVec t.width) : RegsHold (ofFTemps (env.set x v)) (ρ.setW (width t) (tempReg x) (toW v)) :=
  (RegsHold.set h).congr fun t' y => (ofFTemps_set env x v t' y).symm

theorem ActRel.withRegs {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) {ρ : Regs}
    (hρ : RegsHold (ofFTemps fa.temps) ρ) : ActRel fa { a with regs := ρ } :=
  ⟨h.unit, h.base, h.frame, hρ⟩

theorem low_b64 (v : BitVec 64) : low .b64 v = v := by simp [low, Bits.n]

section Instrs

variable {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool} {m : FMem}

/-- An expression's tile computes its flat value. -/
theorem exprTile {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) {t : Sty} {e : Expr t} {v : BitVec t.width}
    (he : fa.eval FL e = some v) (hef : exprFltFree e = true) (k : Nat) : TileOK P FL R a m (selExpr e k) k (width t) (toW v) :=
  selExpr_correct e a k _ h.regs (eval_flatVal h he hef)

/-- A pointer expression's tile leaves its value in a register, or an
immediate operand. -/
theorem ptrTile {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) {e : Expr .ptr} {v : BitVec 64}
    (he : fa.eval FL e = some v) (hef : exprFltFree e = true) (k : Nat) :
    ∃ ρ', execs P FL R a m (selExpr e k).1 = .ok (ρ', m) ∧ opVal ρ' (selExpr e k).2.1 = v ∧
      Frame k (selExpr e k).2.2 a.regs ρ' ∧ ResOK (selExpr e k).2.2 (selExpr e k).2.1 ∧ k ≤ (selExpr e k).2.2 := by
  obtain ⟨ρ', h1, h2, h3, h4, h5⟩ := exprTile (P := P) (R := R) (m := m) h he hef k
  exact ⟨ρ', h1, (low_b64 _).symm.trans h2, h3, h4, h5⟩

theorem selPtrToInt {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) {w : Bits} {s : Bool} (x : Temp (.int w s))
    (p : Expr .ptr) {v : BitVec 64} (hv : fa.eval FL p = some v) (hvf : exprFltFree p = true) :
    ∃ ρ', execs P FL R a m (selInstr (.ptrToInt x p)) = .ok (ρ', m) ∧
      RegsHold (ofFTemps (fa.temps.set x (v.setWidth w.n))) ρ' := by
  obtain ⟨ρ₁, he, hval, hf, hr, -⟩ := ptrTile (P := P) (R := R) (m := m) h hv hvf 0
  obtain ⟨⟨is, o, k⟩, ht⟩ : ∃ y, selExpr p 0 = y := ⟨_, rfl⟩
  rw [ht] at he hval hf hr
  simp only [selInstr, ht]
  refine ⟨ρ₁.setW w (tempReg x) (low w (opVal ρ₁ o)), ?_, ?_⟩
  · rw [execs_append he]
    simp only [execs, exec, readOp_noMem _ _ _ _ _ hr, Res.ok_bind, Res.pure_eq]
  · have : low w (opVal ρ₁ o) = toW (t := .int w s) (v.setWidth w.n) := by
      simp only at hval; rw [hval]; rfl
    rw [this]
    exact (hf.regsHold h.regs).setFlat x _

/-- A tile ending in a write of the destination temporary's register. -/
theorem tile_finish {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) {is : List Mx.Instr} {i : Mx.Instr} {ρ₂ : Regs}
    {k₂ : Nat} (he : execs P FL R a m is = .ok (ρ₂, m)) (hf : Frame 0 k₂ a.regs ρ₂) {t : Sty} (x : Temp t)
    (v : BitVec t.width)
    (hi : exec P FL R { a with regs := ρ₂ } m i = .ok (ρ₂.setW (width t) (tempReg x) (toW v), m)) :
    ∃ ρ', execs P FL R a m (is ++ [i]) = .ok (ρ', m) ∧ RegsHold (ofFTemps (fa.temps.set x v)) ρ' :=
  ⟨_, by rw [execs_append he]; exact execs_single hi, (hf.regsHold h.regs).setFlat x v⟩

theorem setW_b64 (ρ : Regs) (r : VReg) (v : BitVec 64) : ρ.setW .b64 r v = ρ.set r v := by
  simp only [Regs.setW]; congr 1

theorem cmpVal_ptr (op : Cmp) (v w : BitVec 64) : cmpVal false op v w = Cfg.ptrCmpB op v w := by
  cases op <;> rfl

theorem selPtrTruth {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) (x : Temp .cint) (p : Expr .ptr) {v : BitVec 64}
    (hv : fa.eval FL p = some v) (hvf : exprFltFree p = true) :
    ∃ ρ', execs P FL R a m (selInstr (.ptrTruth x p)) = .ok (ρ', m) ∧
      RegsHold (ofFTemps (fa.temps.set x (boolBits (v != 0)))) ρ' := by
  have ha := toReg_ok (exprTile (P := P) (R := R) (m := m) h hv hvf 0)
  obtain ⟨⟨ia, ra, k₁⟩, ht⟩ : ∃ x, toReg (selExpr p 0) = x := ⟨_, rfl⟩
  simp only [toRegT, ht] at ha
  obtain ⟨ρ₁, he, hval, hf, -, -⟩ := ha
  simp only [selInstr, ht]
  refine tile_finish h he hf x _ ?_
  have hra : ρ₁ ra = v := (low_b64 _).symm.trans hval
  simp only [exec, readOp, Res.ok_bind, Res.pure_eq, hra, low_b64, Cond.eval]
  rfl

theorem selPtrCmp {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) (x : Temp .cint) (op : Cmp) (p q : Expr .ptr)
    {v w : BitVec 64} (hv : fa.eval FL p = some v) (hvf : exprFltFree p = true) (hw : fa.eval FL q = some w) (hwf : exprFltFree q = true) :
    ∃ ρ', execs P FL R a m (selInstr (.ptrCmp x op p q)) = .ok (ρ', m) ∧
      RegsHold (ofFTemps (fa.temps.set x (boolBits (Cfg.ptrCmpB op v w)))) ρ' := by
  have ha := toReg_ok (exprTile (P := P) (R := R) (m := m) h hv hvf 0)
  obtain ⟨⟨ia, ra, k₁⟩, ht⟩ : ∃ x, toReg (selExpr p 0) = x := ⟨_, rfl⟩
  simp only [toRegT, ht] at ha
  obtain ⟨⟨ib, ob, k₂⟩, hb⟩ : ∃ x, selExpr q k₁ = x := ⟨_, rfl⟩
  obtain ⟨ρ₂, he, hva, hvb, hf, -, hrb, -⟩ :=
    tile_seq ha (fun ρ hf => hb ▸ exprTile (P := P) (R := R) (m := m) (h.withRegs (hf.regsHold h.regs)) hw hwf k₁)
  simp only [selInstr, ht, hb]
  refine tile_finish h he hf x _ ?_
  have hra : low .b64 (ρ₂ ra) = v := hva
  have hrb' : low .b64 (opVal ρ₂ ob) = w := hvb
  simp only [exec, readOp_noMem _ _ _ _ _ hrb, Res.ok_bind, Res.pure_eq, hra, hrb',
    cmpCond_eval (w := .b64) false op v w]
  have hc : cmpVal (n := Bits.b64.n) false op v w = Cfg.ptrCmpB op v w := cmpVal_ptr op v w
  simp only [hc]; rfl

theorem selIntToPtr {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) {w : Bits} {s : Bool} (x : Temp .ptr)
    (e : Expr (.int w s)) {v : BitVec w.n} (hv : fa.eval FL e = some v) (hvf : exprFltFree e = true) :
    ∃ ρ', execs P FL R a m (selInstr (.intToPtr x e)) = .ok (ρ', m) ∧
      RegsHold (ofFTemps (fa.temps.set x (BitVec.ofInt 64 (ival s v)))) ρ' := by
  obtain ⟨ρ₁, he, hval, hf, hr, -⟩ := exprTile (P := P) (R := R) (m := m) h hv hvf 0
  obtain ⟨⟨is, o, k⟩, ht⟩ : ∃ y, selExpr e 0 = y := ⟨_, rfl⟩
  rw [ht] at he hval hf hr
  simp only [selInstr, ht]
  refine tile_finish h he hf x _ ?_
  have hval' : low w (opVal ρ₁ o) = v := hval
  by_cases hw : w = .b64
  · subst hw
    simp only [↓reduceIte, exec, readOp_noMem _ _ _ _ _ hr, Res.ok_bind, Res.pure_eq, hval']
    have := ofInt_ival (n := Bits.b64.n) s v
    exact congrArg (fun z => Res.ok (ρ₁.setW Bits.b64 (tempReg x) z, m)) this.symm
  · simp only [hw, ↓reduceIte, exec, readOp_noMem _ _ _ _ _ hr, Res.ok_bind, Res.pure_eq, hval']
    congr 3
    cases s
    · show BitVec.zeroExtend 64 v = (BitVec.ofInt 64 (v.toNat : Int)).setWidth 64
      rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; simp [BitVec.zeroExtend]
    · show BitVec.signExtend 64 v = (BitVec.ofInt 64 v.toInt).setWidth 64
      simp [BitVec.signExtend]

theorem selPtrAdd {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) (x : Temp .ptr) (p : Expr .ptr) (n : Expr .offset)
    (scale : Nat) (w : Option Nat) {v : BitVec 64} {c : BitVec 64} (hv : fa.eval FL p = some v) (hvf : exprFltFree p = true) (hc : fa.eval FL n = some c) (hcf : exprFltFree n = true) :
    ∃ ρ', execs P FL R a m (selInstr (.ptrAdd x p n scale w)) = .ok (ρ', m) ∧
      RegsHold (ofFTemps (fa.temps.set x (v + c * BitVec.ofNat 64 scale))) ρ' := by
  have ha := toReg_ok (exprTile (P := P) (R := R) (m := m) h hv hvf 0)
  obtain ⟨⟨ia, ra, k₁⟩, ht⟩ : ∃ x, toReg (selExpr p 0) = x := ⟨_, rfl⟩
  simp only [toRegT, ht] at ha
  obtain ⟨⟨ib, rb, k₂⟩, hb⟩ : ∃ x, toReg (selExpr n k₁) = x := ⟨_, rfl⟩
  obtain ⟨ρ₂, he, hva, hvb, hf, hra, -, hk⟩ :=
    tile_seq ha (fun ρ hf => by
      have := toReg_ok (exprTile (P := P) (R := R) (m := m) (h.withRegs (hf.regsHold h.regs)) hc hcf k₁)
      simp only [toRegT, hb] at this
      exact this)
  simp only [selInstr, ht, hb]
  have hra' : ρ₂ ra = v := (low_b64 _).symm.trans hva
  have hrb' : ρ₂ rb = c := (low_b64 _).symm.trans hvb
  let y := c * BitVec.ofNat 64 scale
  have h1 : exec P FL R { a with regs := ρ₂ } m (.alu .imul .b64 (tmpReg k₂) rb (.imm (BitVec.ofNat 64 scale))) =
      .ok (ρ₂.set (tmpReg k₂) y, m) := by
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, hrb', Alu.eval]
    exact congrArg (fun r => Res.ok (r, m)) (setW_b64 ρ₂ _ _)
  have he' := (execs_append (is' := [_]) he).trans (execs_single h1)
  have hf' := hf.set (by omega) y
  have hstable : (ρ₂.set (tmpReg k₂) y) ra = v := by
    exact (hra.stable (Frame.set (Frame.refl k₂ k₂ ρ₂) (Nat.le_refl _) y)).trans hra'
  rw [show ia ++ ib ++ [Mx.Instr.alu .imul .b64 (tmpReg k₂) rb (.imm (BitVec.ofNat 64 scale)),
      .alu .add .b64 (tempReg x) ra (.reg (tmpReg k₂))] =
    (ia ++ ib ++ [.alu .imul .b64 (tmpReg k₂) rb (.imm (BitVec.ofNat 64 scale))]) ++
      [.alu .add .b64 (tempReg x) ra (.reg (tmpReg k₂))] by simp]
  refine tile_finish h he' hf' x _ ?_
  simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, hstable, Regs.set_same, Alu.eval]
  rfl

theorem addrOf_plain (FL : FlatLayout) (a : Act) (b : Base) {x : BitVec 64} (hb : baseVal FL a b = some x) :
    addrOf FL a { base := b } = some x.toNat := by
  simp [addrOf, hb]

/-- The tile of an address: its code runs, and its memory operand denotes
the pointer's value in every later register file that keeps the tile's
registers. -/
theorem addrTile {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) {p : Expr .ptr} {v : BitVec 64}
    (hv : fa.eval FL p = some v) (hvf : exprFltFree p = true) (k : Nat) :
    ∃ ρ', execs P FL R a m (selAddr p k).1 = .ok (ρ', m) ∧ Frame k (selAddr p k).2.2 a.regs ρ' ∧
      k ≤ (selAddr p k).2.2 ∧ ∀ k'' ρ'', Frame (selAddr p k).2.2 k'' ρ' ρ'' →
        addrOf FL { a with regs := ρ'' } (selAddr p k).2.1 = some v.toNat := by
  have hreg : ∀ (e : Expr .ptr), fa.eval FL e = some v → exprFltFree e = true →
      (selAddr e k = let x := toReg (selExpr e k); (x.1, { base := .reg x.2.1 }, x.2.2)) →
      ∃ ρ', execs P FL R a m (selAddr e k).1 = .ok (ρ', m) ∧ Frame k (selAddr e k).2.2 a.regs ρ' ∧
        k ≤ (selAddr e k).2.2 ∧ ∀ k'' ρ'', Frame (selAddr e k).2.2 k'' ρ' ρ'' →
          addrOf FL { a with regs := ρ'' } (selAddr e k).2.1 = some v.toNat := by
    intro e he hef hs
    have ha := toReg_ok (exprTile (P := P) (R := R) (m := m) h he hef k)
    obtain ⟨⟨ia, ra, k₁⟩, ht⟩ : ∃ x, toReg (selExpr e k) = x := ⟨_, rfl⟩
    simp only [toRegT, ht] at ha
    obtain ⟨ρ₁, he₁, hval, hf, hr, hk⟩ := ha
    rw [hs, ht]
    refine ⟨ρ₁, he₁, hf, hk, fun k'' ρ'' hf' => addrOf_plain _ _ _ ?_⟩
    have : ρ'' ra = v := (hr.stable hf').trans ((low_b64 _).symm.trans hval)
    simp [baseVal, this]
  cases p with
  | temp x => exact hreg _ hv hvf rfl
  | null => exact hreg _ hv hvf rfl
  | sym g =>
    refine ⟨a.regs, rfl, .refl _ _ _, Nat.le_refl _, fun _ _ _ => addrOf_plain _ _ _ ?_⟩
    simp only [Cfg.FAct.eval, Expr.feval, Cfg.FAct.symAddr] at hv
    simp only [baseVal, h.unit, hv]
  | slot sl =>
    refine ⟨a.regs, rfl, .refl _ _ _, Nat.le_refl _, fun _ _ _ => addrOf_plain _ _ _ ?_⟩
    simp only [Cfg.FAct.eval, Expr.feval, Cfg.FAct.slotAddr, Cfg.slotAddrAt] at hv
    simp only [baseVal, h.base, h.frame]
    rw [← hv]; simp [Option.map_map, Function.comp_def]

theorem width_bytes (t : Sty) : (width t).bytes = t.width / 8 := by
  cases t with
  | int w s => rfl
  | ptr => rfl
  | flt f => cases f <;> rfl

theorem loadBytes_ok {R : Nat → Bool} {m : FMem} {x n : Nat} {bs : List (BitVec 8)}
    (h : Cfg.loadBytes R m x n = some bs) : Mx.loadBytes R m x n = .ok bs := by
  unfold Cfg.loadBytes at h; unfold Mx.loadBytes
  split at h
  · cases h
  · rename_i ht; simp only [ht, Bool.false_eq_true, ↓reduceIte, h]

theorem low_ofBytes (t : Sty) (bs : List (BitVec 8)) :
    low (width t) (Mx.ofBytes bs) = toW (Flat.ofBytes t.width bs) := by
  have key : ∀ w : Bits, low w (BitVec.ofNat 64 (C.natOfBytes bs)) = BitVec.ofNat w.n (C.natOfBytes bs) := by
    intro w
    apply BitVec.eq_of_toNat_eq
    simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by cases w <;> decide))
  cases t with
  | int w s => exact key w
  | ptr => exact key .b64
  | flt f => cases f
             · exact key .b32
             · exact key .b64

theorem selLoad {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) {t : Sty} (x : Temp t) (p : Expr .ptr) (al : Nat)
    {v : BitVec 64} {bs : List (BitVec 8)} (hv : fa.eval FL p = some v) (hvf : exprFltFree p = true)
    (hb : Cfg.loadBytes R m v.toNat (t.width / 8) = some bs) :
    ∃ ρ', execs P FL R a m (selInstr (.load x p al)) = .ok (ρ', m) ∧
      RegsHold (ofFTemps (fa.temps.set x (Flat.ofBytes t.width bs))) ρ' := by
  obtain ⟨ρ₁, he, hf, -, hA⟩ := addrTile (P := P) (R := R) (m := m) h hv hvf 0
  obtain ⟨⟨is, A, k⟩, ht⟩ : ∃ y, selAddr p 0 = y := ⟨_, rfl⟩
  rw [ht] at he hf hA
  simp only [selInstr, ht]
  refine tile_finish h he hf x _ ?_
  have hA' := hA k ρ₁ (.refl _ _ _)
  rw [← width_bytes] at hb
  simp only at hA'
  simp only [exec, readOp, hA', Res.ofOption_some, Res.ok_bind, loadBytes_ok hb, Res.pure_eq, low_ofBytes]

theorem storeBytes_ok {R W : Nat → Bool} {m m' : FMem} {x : Nat} {bs : List (BitVec 8)}
    (h : Cfg.storeBytes R W m x bs = some m') : Mx.storeBytes R W m x bs = .ok m' := by
  unfold Cfg.storeBytes at h; unfold Mx.storeBytes
  split at h
  · cases h
  · rename_i ht; simp only [ht, Bool.false_eq_true, ↓reduceIte, h]

theorem extract_low (w : Bits) (val : BitVec 64) {i : Nat} (hi : i < w.bytes) :
    val.extractLsb' (8 * i) 8 = (low w val).extractLsb' (8 * i) 8 := by
  have hw : 8 * i + 8 ≤ w.n := by
    have : w.bytes * 8 = w.n := by cases w <;> rfl
    omega
  have h64 : w.n ≤ 64 := by cases w <;> decide
  ext j hj
  simp only [BitVec.getElem_extractLsb', low, BitVec.getLsbD_setWidth]
  have : 8 * i + j < w.n := by omega
  simp [this]

theorem bytesOf_low (t : Sty) (val : BitVec 64) (xv : BitVec t.width) (h : low (width t) val = toW xv) :
    Mx.bytesOf (width t) val = Flat.bytesOf xv (t.width / 8) := by
  simp only [Mx.bytesOf, Flat.bytesOf, width_bytes]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range, ← width_bytes] at hi
  rw [extract_low (width t) val hi, h]
  cases t with
  | flt f => cases f <;> rfl
  | _ => rfl

theorem selStore {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) {t : Sty} (p : Expr .ptr) (e : Expr t) (al : Nat)
    {v : BitVec 64} {xv : BitVec t.width} {m' : FMem} (hv : fa.eval FL p = some v) (hvf : exprFltFree p = true) (hx : fa.eval FL e = some xv) (hxf : exprFltFree e = true)
    (hs : Cfg.storeBytes R (fun x => !writable P FL a.heap x) m v.toNat (Flat.bytesOf xv (t.width / 8)) = some m') :
    ∃ ρ', execs P FL R a m (selInstr (.store p e al)) = .ok (ρ', m') ∧ RegsHold (ofFTemps fa.temps) ρ' := by
  obtain ⟨ρ₁, he₁, hf₁, hk₁, hA⟩ := addrTile (P := P) (R := R) (m := m) h hv hvf 0
  obtain ⟨⟨ip, A, k⟩, ht⟩ : ∃ y, selAddr p 0 = y := ⟨_, rfl⟩
  rw [ht] at he₁ hf₁ hA hk₁
  obtain ⟨⟨iv, o, k₂⟩, hb⟩ : ∃ y, selExpr e k = y := ⟨_, rfl⟩
  obtain ⟨ρ₂, he₂, hval, hf₂, hr, hk₂⟩ :=
    exprTile (P := P) (R := R) (m := m) (h.withRegs (hf₁.regsHold h.regs)) hx hxf k
  rw [hb] at he₂ hval hf₂ hr hk₂
  simp only at he₁ hf₁ hA hk₁ he₂ hval hf₂ hr hk₂
  simp only [selInstr, ht, hb]
  refine ⟨ρ₂, ?_, (hf₁.trans hf₂ hk₁ hk₂).regsHold h.regs⟩
  rw [List.append_assoc, execs_append he₁, execs_append he₂]
  have hA' := hA k₂ ρ₂ hf₂
  simp only [execs, exec, readOp_noMem _ _ _ _ _ hr, Res.ok_bind, hA', Res.ofOption_some,
    bytesOf_low t _ xv hval, storeBytes_ok hs, Res.pure_eq]

/-- The arithmetic of the `ptrDiff` tile: the exact distance `p - q` over
the integers, divided by `s` rounding down, is `((p - q) ^ M) / s ^ M` in
unsigned 64-bit arithmetic, with `M` all ones when `p < q` and zero
otherwise. -/
theorem ptrDiff_math (p q : BitVec 64) (s : Nat) (h0 : 0 < s) (h1 : s < 2 ^ 64) :
    BitVec.ofInt 64 (((p.toNat : Int) - q.toNat) / s) =
      ((p - q) ^^^ -(if p.ult q then (1 : BitVec 64) else 0)).udiv (BitVec.ofNat 64 s) ^^^
        -(if p.ult q then (1 : BitVec 64) else 0) := by
  have hs : (BitVec.ofNat 64 s).toNat = s := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  have hp := p.isLt; have hq := q.isLt
  by_cases hlt : p.ult q
  · simp only [hlt, ↓reduceIte]
    have hlt' : p.toNat < q.toNat := by simpa [BitVec.ult] using hlt
    have hm : -(1 : BitVec 64) = BitVec.allOnes 64 := by decide
    rw [hm, BitVec.xor_allOnes, BitVec.xor_allOnes]
    obtain ⟨m, hmq⟩ : ∃ m, q.toNat - p.toNat = m + 1 := ⟨q.toNat - p.toNat - 1, by omega⟩
    have hD : ((p.toNat : Int) - q.toNat) = Int.negSucc m := by
      rw [Int.negSucc_eq]; omega
    have hnot : (~~~(p - q)).toNat = m := by
      rw [BitVec.toNat_not, BitVec.toNat_sub]
      have h2 : (2 ^ 64 - q.toNat + p.toNat) % 2 ^ 64 = 2 ^ 64 - q.toNat + p.toNat := Nat.mod_eq_of_lt (by omega)
      rw [h2]; omega
    have hu : (~~~(p - q)).udiv (BitVec.ofNat 64 s) = BitVec.ofNat 64 (m / s) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.udiv_eq, BitVec.toNat_udiv, hnot, hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hnot ▸ (~~~(p - q)).isLt)
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [hD, hu, show ((s' + 1 : Nat) : Int) = Int.ofNat (s' + 1) from rfl,
      show Int.negSucc m / Int.ofNat (s' + 1) = Int.negSucc (m / (s' + 1)) from rfl,
      BitVec.ofInt_negSucc_eq_not_ofNat]
  · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
    have hle : q.toNat ≤ p.toNat := by simp [BitVec.ult] at hlt; omega
    have hz : -(0 : BitVec 64) = 0 := by decide
    have hx0 : ∀ x : BitVec 64, x ^^^ 0 = x := fun x => by ext i; simp
    rw [hz, hx0, hx0]
    have hd : (p - q).toNat = p.toNat - q.toNat := by
      rw [BitVec.toNat_sub]
      rw [show 2 ^ 64 - q.toNat + p.toNat = (p.toNat - q.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [show ((p.toNat : Int) - q.toNat) = ((p.toNat - q.toNat : Nat) : Int) by omega, ← Int.natCast_ediv,
      BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.udiv_eq, BitVec.toNat_udiv, hd, hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)

theorem ResOK.ne_tmp {k j : Nat} {r : VReg} (h : ResOK k (.reg r)) (hj : k ≤ j) : r ≠ tmpReg j := by
  rintro rfl
  rcases h with ⟨t, x, hx⟩ | ⟨i, hi, hx⟩
  · exact tempReg_ne_tmpReg x j hx.symm
  · have := tmpReg_inj hx; omega

theorem setcc_mask (b : Bool) :
    -(low .b64 ((if b then (1 : BitVec 32) else 0).setWidth 64)) = -(if b then (1 : BitVec 64) else 0) := by
  cases b <;> rfl

theorem selPtrDiff {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) (x : Temp .offset) (p q : Expr .ptr) (scale : Nat)
    (hs : 0 < scale ∧ scale < 2 ^ 63) {v w : BitVec 64} (hv : fa.eval FL p = some v) (hvf : exprFltFree p = true) (hw : fa.eval FL q = some w) (hwf : exprFltFree q = true) :
    ∃ ρ', execs P FL R a m (selInstr (.ptrDiff x p q scale)) = .ok (ρ', m) ∧
      RegsHold (ofFTemps (fa.temps.set x (BitVec.ofInt 64 (((v.toNat : Int) - w.toNat) / scale)))) ρ' := by
  have ha := toReg_ok (exprTile (P := P) (R := R) (m := m) h hv hvf 0)
  obtain ⟨⟨ia, ra, k₁⟩, ht⟩ : ∃ x, toReg (selExpr p 0) = x := ⟨_, rfl⟩
  simp only [toRegT, ht] at ha
  obtain ⟨⟨ib, rb, k₂⟩, hb⟩ : ∃ x, toReg (selExpr q k₁) = x := ⟨_, rfl⟩
  obtain ⟨ρ₂, he, hva, hvb, hf, hra, hrb, hk⟩ :=
    tile_seq ha (fun ρ hf => by
      have := toReg_ok (exprTile (P := P) (R := R) (m := m) (h.withRegs (hf.regsHold h.regs)) hw hwf k₁)
      simp only [toRegT, hb] at this
      exact this)
  simp only [selInstr, ht, hb]
  have hra' : ρ₂ ra = v := (low_b64 _).symm.trans hva
  have hrb' : ρ₂ rb = w := (low_b64 _).symm.trans hvb
  have hne : ∀ i j, i ≠ j → tmpReg i ≠ tmpReg j := fun i j hij e => hij (tmpReg_inj e)
  let M : BitVec 64 := -(if v.ult w then (1 : BitVec 64) else 0)
  let cv : BitVec 64 := (if v.ult w then (1 : BitVec 32) else 0).setWidth 64
  let sc : BitVec 64 := BitVec.ofNat 64 scale
  let ρ₃ := ρ₂.set (tmpReg k₂) (v - w)
  let ρ₄ := ρ₃.set (tmpReg (k₂ + 1)) cv
  let ρ₅ := ρ₄.set (tmpReg (k₂ + 2)) M
  let ρ₆ := ρ₅.set (tmpReg (k₂ + 3)) ((v - w) ^^^ M)
  let ρ₇ := ρ₆.set (tmpReg (k₂ + 4)) sc
  let ρ₈ := ρ₇.set (tmpReg (k₂ + 5)) (((v - w) ^^^ M).udiv sc)
  have ra3 : ρ₃ ra = v := by simp only [ρ₃]; rw [Regs.set_other _ _ (hra.ne_tmp (Nat.le_refl _)), hra']
  have rb3 : ρ₃ rb = w := by simp only [ρ₃]; rw [Regs.set_other _ _ (hrb.ne_tmp (Nat.le_refl _)), hrb']
  have e1 : exec P FL R { a with regs := ρ₂ } m (.alu .sub .b64 (tmpReg k₂) ra (.reg rb)) = .ok (ρ₃, m) := by
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, hra', hrb', Alu.eval]
    exact congrArg (fun r => Res.ok (r, m)) (setW_b64 ρ₂ _ _)
  have e2 : exec P FL R { a with regs := ρ₃ } m (.setcc .b64 .b (tmpReg (k₂ + 1)) ra (.reg rb)) = .ok (ρ₄, m) := by
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, ra3, rb3, Cond.eval]
    rfl
  have c4 : ρ₄ (tmpReg (k₂ + 1)) = cv := Regs.set_same _ _ _
  have e3 : exec P FL R { a with regs := ρ₄ } m (.neg .b64 (tmpReg (k₂ + 2)) (tmpReg (k₂ + 1))) = .ok (ρ₅, m) := by
    simp only [exec, Res.pure_eq, c4, cv, setcc_mask, ρ₅, M, Regs.setW]
    rfl
  have d5 : ρ₅ (tmpReg k₂) = v - w := by
    simp only [ρ₅, ρ₄, ρ₃, Regs.set_other _ _ (hne _ _ (by omega : k₂ ≠ k₂ + 2)),
      Regs.set_other _ _ (hne _ _ (by omega : k₂ ≠ k₂ + 1)), Regs.set_same]
  have m5 : ρ₅ (tmpReg (k₂ + 2)) = M := Regs.set_same _ _ _
  have e4 : exec P FL R { a with regs := ρ₅ } m (.alu .xor .b64 (tmpReg (k₂ + 3)) (tmpReg k₂) (.reg (tmpReg (k₂ + 2)))) =
      .ok (ρ₆, m) := by
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, d5, m5, Alu.eval]
    exact congrArg (fun r => Res.ok (r, m)) (setW_b64 _ _ _)
  have e5 : exec P FL R { a with regs := ρ₆ } m (.mov .b64 (tmpReg (k₂ + 4)) (.imm sc)) = .ok (ρ₇, m) := by
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64]
    exact congrArg (fun r => Res.ok (r, m)) (setW_b64 _ _ _)
  have y7 : ρ₇ (tmpReg (k₂ + 3)) = (v - w) ^^^ M := by
    simp only [ρ₇, Regs.set_other _ _ (hne _ _ (by omega : k₂ + 3 ≠ k₂ + 4)), ρ₆, Regs.set_same]
  have s7 : ρ₇ (tmpReg (k₂ + 4)) = sc := Regs.set_same _ _ _
  have hsc0 : sc ≠ 0 := by
    intro e; have := congrArg BitVec.toNat e
    simp only [sc, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; simp at this; omega
  have e6 : exec P FL R { a with regs := ρ₇ } m
      (.div false .b64 (some (tmpReg (k₂ + 5))) none (tmpReg (k₂ + 3)) (tmpReg (k₂ + 4))) = .ok (ρ₈, m) := by
    simp only [exec, low_b64, y7, Bool.false_eq_true, false_and, ↓reduceIte, Res.pure_eq]
    rw [low_b64, s7]
    split
    · rename_i hh; exact absurd hh hsc0
    exact congrArg (fun r => Res.ok (r, m)) (setW_b64 _ _ _)
  have u8 : ρ₈ (tmpReg (k₂ + 5)) = ((v - w) ^^^ M).udiv sc := Regs.set_same _ _ _
  have m8 : ρ₈ (tmpReg (k₂ + 2)) = M := by
    simp only [ρ₈, ρ₇, ρ₆, Regs.set_other _ _ (hne _ _ (by omega : k₂ + 2 ≠ k₂ + 5)),
      Regs.set_other _ _ (hne _ _ (by omega : k₂ + 2 ≠ k₂ + 4)),
      Regs.set_other _ _ (hne _ _ (by omega : k₂ + 2 ≠ k₂ + 3)), m5]
  have he' : execs P FL R a m (ia ++ ib ++ [.alu .sub .b64 (tmpReg k₂) ra (.reg rb),
      .setcc .b64 .b (tmpReg (k₂ + 1)) ra (.reg rb), .neg .b64 (tmpReg (k₂ + 2)) (tmpReg (k₂ + 1)),
      .alu .xor .b64 (tmpReg (k₂ + 3)) (tmpReg k₂) (.reg (tmpReg (k₂ + 2))), .mov .b64 (tmpReg (k₂ + 4)) (.imm sc),
      .div false .b64 (some (tmpReg (k₂ + 5))) none (tmpReg (k₂ + 3)) (tmpReg (k₂ + 4))]) = .ok (ρ₈, m) := by
    rw [execs_append he]; simp only [execs, e1, e2, e3, e4, e5, e6]
  have hf' : Frame 0 (k₂ + 6) a.regs ρ₈ :=
    ((((((hf.set (by omega) _).set (by omega) _).set (by omega) _).set (by omega) _).set (by omega) _).set
      (by omega) _)
  rw [show ia ++ ib ++ [Mx.Instr.alu .sub .b64 (tmpReg k₂) ra (.reg rb),
      .setcc .b64 .b (tmpReg (k₂ + 1)) ra (.reg rb), .neg .b64 (tmpReg (k₂ + 2)) (tmpReg (k₂ + 1)),
      .alu .xor .b64 (tmpReg (k₂ + 3)) (tmpReg k₂) (.reg (tmpReg (k₂ + 2))), .mov .b64 (tmpReg (k₂ + 4)) (.imm sc),
      .div false .b64 (some (tmpReg (k₂ + 5))) none (tmpReg (k₂ + 3)) (tmpReg (k₂ + 4)),
      .alu .xor .b64 (tempReg x) (tmpReg (k₂ + 5)) (.reg (tmpReg (k₂ + 2)))] =
    (ia ++ ib ++ [.alu .sub .b64 (tmpReg k₂) ra (.reg rb),
      .setcc .b64 .b (tmpReg (k₂ + 1)) ra (.reg rb), .neg .b64 (tmpReg (k₂ + 2)) (tmpReg (k₂ + 1)),
      .alu .xor .b64 (tmpReg (k₂ + 3)) (tmpReg k₂) (.reg (tmpReg (k₂ + 2))), .mov .b64 (tmpReg (k₂ + 4)) (.imm sc),
      .div false .b64 (some (tmpReg (k₂ + 5))) none (tmpReg (k₂ + 3)) (tmpReg (k₂ + 4))]) ++
      [.alu .xor .b64 (tempReg x) (tmpReg (k₂ + 5)) (.reg (tmpReg (k₂ + 2)))] by simp]
  refine tile_finish h he' hf' x _ ?_
  simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, u8, m8, Alu.eval]
  rw [ptrDiff_math v w scale hs.1 (by omega)]
  rfl

/-! ### Copies -/

/-- A `mov` of `w.bytes` bytes into a register and a `store` of the
register at width `w` write the bytes read. -/
theorem bytesOf_mov (w : Bits) {bs : List (BitVec 8)} (hl : bs.length = w.bytes) :
    Mx.bytesOf w ((low w (Mx.ofBytes bs)).setWidth 64) = bs := by
  have hw : w.n = 8 * w.bytes := by cases w <;> rfl
  have h64 : w.n ≤ 64 := by cases w <;> decide
  have hN := VerifiedCC.Bridge.natOfBytes_lt bs
  rw [hl, ← hw] at hN
  have hN' : C.natOfBytes bs < 2 ^ 64 :=
    Nat.lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) h64)
  apply List.ext_getElem (by simp [Mx.bytesOf, hl])
  intro i h1 h2
  apply BitVec.eq_of_toNat_eq
  simp only [Mx.bytesOf, List.getElem_map, List.getElem_range]
  rw [extractLsb'_toNat]
  simp only [low, Mx.ofBytes, Flat.ofBytes, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hN', Nat.mod_eq_of_lt hN]
  exact natOfBytes_byte bs i h2

theorem loadBytes_length {R : Nat → Bool} {m : FMem} {x n : Nat} {bs : List (BitVec 8)}
    (h : Cfg.loadBytes R m x n = some bs) : bs.length = n := by
  unfold Cfg.loadBytes at h
  split at h
  · cases h
  · obtain ⟨hl, -⟩ := (mapM_eq_some_iff _ _ _).1 h
    simpa using hl

theorem addrOf_disp (FL : FlatLayout) (a : Act) (r : VReg) (o : Nat) :
    addrOf FL a { base := .reg r, disp := o } = some (a.regs r + BitVec.ofNat 64 o).toNat := by
  simp [addrOf, baseVal, BitVec.ofInt_natCast]

/-- One piece of a copy: a `mov` of `w.bytes` bytes from `[rs + o]` into
`t` and a `store` of `t` to `[rd + o]`. -/
theorem copyPiece {a : Act} {rd rs t : VReg} {dv sv : BitVec 64} (htd : t ≠ rd) (w : Bits) (o : Nat)
    {ρ : Regs} {m₁ : FMem} {bs : List (BitVec 8)} (hd : ρ rd = dv) (hs : ρ rs = sv)
    (hb : Cfg.loadBytes R m (sv + BitVec.ofNat 64 o).toNat w.bytes = some bs)
    (hm : Cfg.storeBytes R (fun x => !writable P FL a.heap x) m (dv + BitVec.ofNat 64 o).toNat bs = some m₁)
    (rest : List Mx.Instr) :
    execs P FL R { a with regs := ρ } m (.mov w t (.mem { base := .reg rs, disp := o }) ::
      .store w { base := .reg rd, disp := o } (.reg t) :: rest) =
    execs P FL R { a with regs := ρ.setW w t (low w (Mx.ofBytes bs)) } m₁ rest := by
  have e1 : exec P FL R { a with regs := ρ } m (.mov w t (.mem { base := .reg rs, disp := o })) =
      .ok (ρ.setW w t (low w (Mx.ofBytes bs)), m) := by
    simp only [exec, readOp, addrOf_disp, hs, Res.ofOption_some, Res.ok_bind, loadBytes_ok hb, Res.pure_eq]
  have hd' : ρ.set t ((low w (Mx.ofBytes bs)).setWidth 64) rd = dv := by rw [Regs.set_other _ _ (Ne.symm htd), hd]
  have e2 : exec P FL R { a with regs := ρ.setW w t (low w (Mx.ofBytes bs)) } m
      (.store w { base := .reg rd, disp := o } (.reg t)) = .ok (ρ.setW w t (low w (Mx.ofBytes bs)), m₁) := by
    simp only [exec, readOp, addrOf_disp, Regs.setW, Regs.set_same, Res.ofOption_some, Res.ok_bind]
    rw [hd', bytesOf_mov w (loadBytes_length hb), storeBytes_ok hm]
    rfl
  simp only [execs, e1, e2]

/-- The copy tile's pieces run as the flat copy's (`Cfg.copyPieces`), with
every register but the scratch register `t` kept. -/
theorem selPieces_ok {a : Act} {rd rs t : VReg} {dv sv : BitVec 64} (htd : t ≠ rd) (hts : t ≠ rs) (w : Bits) :
    ∀ (q o : Nat) {ρ : Regs} {m m' : FMem}, ρ rd = dv → ρ rs = sv →
      Cfg.copyPieces R (fun x => !writable P FL a.heap x) dv sv w.bytes o q m = some m' →
      ∃ ρ', execs P FL R { a with regs := ρ } m (selPieces w rd rs t o q) = .ok (ρ', m') ∧
        ∀ r, r ≠ t → ρ' r = ρ r
  | 0, o, ρ, m, m', hd, hs, h => by
    simp only [Cfg.copyPieces, Option.some.injEq] at h
    subst h
    exact ⟨ρ, rfl, fun _ _ => rfl⟩
  | q + 1, o, ρ, m, m', hd, hs, h => by
    simp only [Cfg.copyPieces, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨bs, hb, m₁, hm, h⟩ := h
    have hd' : ρ.setW w t (low w (Mx.ofBytes bs)) rd = dv := by
      rw [Regs.setW_other _ _ _ (Ne.symm htd), hd]
    have hs' : ρ.setW w t (low w (Mx.ofBytes bs)) rs = sv := by
      rw [Regs.setW_other _ _ _ (Ne.symm hts), hs]
    obtain ⟨ρ', he, hk⟩ := selPieces_ok htd hts w q (o + w.bytes) hd' hs' h
    refine ⟨ρ', ?_, fun r hr => (hk r hr).trans (Regs.setW_other _ _ _ hr)⟩
    simp only [selPieces]
    rw [copyPiece (P := P) htd w o hd hs hb hm]
    exact he

/-- The copy tile runs as the flat copy (`Cfg.copyBytes`), with every
register but the scratch register `t` kept. -/
theorem selCopy_ok {a : Act} {rd rs t : VReg} {dv sv : BitVec 64} (htd : t ≠ rd) (hts : t ≠ rs) (n : Nat)
    {ρ : Regs} {m' : FMem} (hd : ρ rd = dv) (hs : ρ rs = sv)
    (hc : Cfg.copyBytes R (fun x => !writable P FL a.heap x) dv sv n m = some m') :
    ∃ ρ', execs P FL R { a with regs := ρ } m (selCopy rd rs t n) = .ok (ρ', m') ∧
      ∀ r, r ≠ t → ρ' r = ρ r := by
  unfold selCopy
  split
  · rename_i hn
    subst hn
    simp only [Cfg.copyBytes, Cfg.copyPieces, Nat.zero_div, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq] at hc
    subst hc
    exact ⟨ρ.setW .b64 t (low .b64 (ρ rd)), by simp only [execs, exec, readOp, Res.ok_bind, Res.pure_eq],
      fun r hr => Regs.setW_other _ _ _ hr⟩
  · simp only [Cfg.copyBytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨m₁, hc₁, hc₂⟩ := hc
    obtain ⟨ρ₁, he₁, hk₁⟩ := selPieces_ok (P := P) (R := R) (a := a) htd hts .b64 (n / 8) 0 hd hs hc₁
    obtain ⟨ρ', he₂, hk₂⟩ := selPieces_ok (P := P) (R := R) (a := a) htd hts .b8 (n % 8) (8 * (n / 8))
      ((hk₁ _ (Ne.symm htd)).trans hd) ((hk₁ _ (Ne.symm hts)).trans hs) hc₂
    exact ⟨ρ', by rw [execs_append he₁]; exact he₂, fun r hr => (hk₂ r hr).trans (hk₁ r hr)⟩

theorem selCopyInstr {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) (d s : Expr .ptr) (n : Nat)
    {v w : BitVec 64} {m' : FMem} (hv : fa.eval FL d = some v) (hvf : exprFltFree d = true) (hw : fa.eval FL s = some w) (hwf : exprFltFree s = true)
    (hc : Cfg.copyBytes R (fun x => !writable P FL a.heap x) v w n m = some m') :
    ∃ ρ', execs P FL R a m (selInstr (.copy d s n)) = .ok (ρ', m') ∧ RegsHold (ofFTemps fa.temps) ρ' := by
  have ha := toReg_ok (exprTile (P := P) (R := R) (m := m) h hv hvf 0)
  obtain ⟨⟨ia, ra, k₁⟩, ht⟩ : ∃ x, toReg (selExpr d 0) = x := ⟨_, rfl⟩
  simp only [toRegT, ht] at ha
  obtain ⟨⟨ib, rb, k₂⟩, hb⟩ : ∃ x, toReg (selExpr s k₁) = x := ⟨_, rfl⟩
  obtain ⟨ρ₂, he, hva, hvb, hf, hra, hrb, -⟩ :=
    tile_seq ha (fun ρ hf => by
      have := toReg_ok (exprTile (P := P) (R := R) (m := m) (h.withRegs (hf.regsHold h.regs)) hw hwf k₁)
      simp only [toRegT, hb] at this
      exact this)
  simp only [selInstr, ht, hb]
  have hra' : ρ₂ ra = v := (low_b64 _).symm.trans hva
  have hrb' : ρ₂ rb = w := (low_b64 _).symm.trans hvb
  have htd := (hra.ne_tmp (Nat.le_refl k₂)).symm
  have hts := (hrb.ne_tmp (Nat.le_refl k₂)).symm
  obtain ⟨ρ', he', hk⟩ := selCopy_ok (P := P) (R := R) (a := a) htd hts n hra' hrb' hc
  refine ⟨ρ', by rw [execs_append he]; exact he', ?_⟩
  have hf' : Frame 0 (k₂ + 1) a.regs ρ' := fun r hr => (hk r (hr k₂ (by omega) (by omega))).trans (hf r
    fun j h1 h2 => hr j h1 (by omega))
  exact hf'.regsHold h.regs

/-- The scales selection's `ptrDiff` tile handles. -/
def ScaleOk : IR.Instr → Prop
  | .ptrDiff _ _ _ scale => 0 < scale ∧ scale < 2 ^ 63
  | _ => True

/-- Every instruction other than a call: the flat result is the tile's. -/
theorem selInstr_flat {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) (i : IR.Instr) (hs : ScaleOk i)
    (hff : instrFltFree i = true)
    {temps : FTemps} {m' : FMem} (hi : fa.instr FL R (fun x => !writable P FL a.heap x) m i = some (temps, m')) :
    ∃ ρ', execs P FL R a m (selInstr i) = .ok (ρ', m') ∧ RegsHold (ofFTemps temps) ρ' := by
  cases i with
  | set x e =>
    simp only [instrFltFree] at hff
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨v, hv, rfl, rfl⟩ := hi
    obtain ⟨ρ', he, hh⟩ := selSet_correct (P := P) (R := R) (m := m) x e h.regs (eval_flatVal h hv hff)
    exact ⟨ρ', he, hh.congr fun t' y => (ofFTemps_set _ x v t' y).symm⟩
  | load x p al =>
    simp only [instrFltFree] at hff
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨v, hv, bs, hb, rfl, rfl⟩ := hi
    exact selLoad h x p al hv hff hb
  | store p e al =>
    simp only [instrFltFree, Bool.and_eq_true] at hff
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨v, hv, xv, hx, m₁, hm, rfl, rfl⟩ := hi
    exact selStore h p e al hv hff.1 hx hff.2 hm
  | init p e al =>
    simp only [instrFltFree, Bool.and_eq_true] at hff
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨v, hv, xv, hx, m₁, hm, rfl, rfl⟩ := hi
    exact selStore h p e al hv hff.1 hx hff.2 hm
  | ptrAdd x p n scale w =>
    simp only [instrFltFree, Bool.and_eq_true] at hff
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨v, hv, c, hc, rfl, rfl⟩ := hi
    exact selPtrAdd h x p n scale w hv hff.1 hc hff.2
  | ptrCmp x op p q =>
    simp only [instrFltFree, Bool.and_eq_true] at hff
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨v, hv, w, hw, rfl, rfl⟩ := hi
    exact selPtrCmp h x op p q hv hff.1 hw hff.2
  | ptrDiff x p q scale =>
    simp only [instrFltFree, Bool.and_eq_true] at hff
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hi
    obtain ⟨v, hv, w, hw, hi⟩ := hi
    have h0 : scale ≠ 0 := by have := hs.1; omega
    simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact selPtrDiff h x p q scale hs hv hff.1 hw hff.2
  | ptrToInt x p =>
    simp only [instrFltFree] at hff
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨v, hv, rfl, rfl⟩ := hi
    exact selPtrToInt h x p hv hff
  | intToPtr x e =>
    simp only [instrFltFree] at hff
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨v, hv, rfl, rfl⟩ := hi
    exact selIntToPtr h x e hv hff
  | ptrTruth x p =>
    simp only [instrFltFree] at hff
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨v, hv, rfl, rfl⟩ := hi
    exact selPtrTruth h x p hv hff
  | copy d s n =>
    simp only [instrFltFree, Bool.and_eq_true] at hff
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨v, hv, w, hw, m₁, hm, rfl, rfl⟩ := hi
    exact selCopyInstr h d s n hv hff.1 hw hff.2 hm
  | call => simp [Cfg.FAct.instr] at hi
  | farith | fconv => simp [instrFltFree] at hff

end Instrs

end VerifiedCC.Backend.X64.Select
