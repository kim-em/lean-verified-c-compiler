/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Flat
import VerifiedCC.Proof.Select.Instr
import VerifiedCC.Proof.Select.Match
import VerifiedCC.Bridge.Basic

/-!
# The baseline rules' code is sound

`RuleSound` for the code of each baseline rule (`Backend/X64/Rules/Code.lean`),
over the holes' operands: in an `Mx` activation related to the flat one
(`ActRel`: the same unit, frame base and frame layout, and the registers
holding the flat temporaries), with each hole's operand holding its flat
value, the code computes the matched expression's flat value
(`Expr.feval`, through `flatVal`: `Expr.flat_eq_flatVal`), or runs the
matched instruction as lane C's flat semantics does (`Cfg.FAct.instr`),
to the same memory and with the destination's register holding its new
value. The reserved bytes `R` are a parameter, the same on both sides; the
bytes a store may not write are those not `Mx.writable` for the `Mx`
activation's live allocations, equal to the flat semantics' `writableB`
for selected units (`writable_select`).

`ptrDiff` is the exact distance of the addresses over the integers,
divided by the scale rounding down (lane C's flat semantics). The code
computes it with unsigned 64-bit operations that never fault
(`ptrDiff_math`): with `M` all ones when `p < q` and zero otherwise, it is
`((p - q) ^ M) / scale ^ M`. It is correct for every scale
`0 < scale < 2 ^ 63` (`Rules.Legal`; element sizes), whatever the
addresses.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Rules

/-! ### Related activations -/

theorem ActRel.addrs {FL : FlatLayout} {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) :
    actAddrs FL a = ⟨fa.slotAddr, fa.symAddr FL⟩ := by
  simp only [actAddrs, h.unit, h.base, h.frame, h.slots]; rfl

theorem ActRel.regs_set {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) (ρ : Regs) (temps : FTemps)
    (hρ : RegsHold (ofFTemps temps) ρ) : ActRel { fa with temps } { a with regs := ρ } :=
  ⟨h.unit, h.base, h.frame, hρ, h.slots⟩

theorem eval_flatVal {FL : FlatLayout} {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) {t : Sty} {e : Expr t}
    {v : BitVec t.width} (he : fa.eval FL e = some v) :
    flatVal (ofFTemps fa.temps) (actAddrs FL a) e = some (toW v) := by
  rw [h.addrs]; exact Expr.flat_eq_flatVal _ _ _ e v he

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
  ⟨h.unit, h.base, h.frame, hρ, h.slots⟩

theorem low_b64 (v : BitVec 64) : low .b64 v = v := by simp [low, Bits.n]

theorem FTemps.get_set_same (env : FTemps) {t : Sty} (x : Temp t) (v : BitVec t.width) :
    (env.set x v).get x = v := by
  simp [FTemps.set, FTemps.get]

/-- The destination's register holds the value written to it. -/
theorem destHolds_setW (env : FTemps) {t : Sty} (x : Temp t) (v : BitVec t.width) (ρ : Regs) :
    DestHolds (env.set x v) (ρ.setW (width t) (tempReg x) (toW v)) (some ⟨t, x⟩) := by
  simp only [DestHolds, Regs.setW_same, FTemps.get_set_same]

theorem setW_b64 (ρ : Regs) (r : VReg) (v : BitVec 64) : ρ.setW .b64 r v = ρ.set r v := by
  simp only [Regs.setW]; congr 1

theorem ResOK.ne_tmp {k j : Nat} {r : VReg} (h : ResOK k (.reg r)) (hj : k ≤ j) : r ≠ tmpReg j := by
  rintro rfl
  rcases h with ⟨t, x, hx⟩ | ⟨i, hi, hx⟩
  · exact tempReg_ne_tmpReg x j hx.symm
  · have := tmpReg_inj hx; omega

end VerifiedCC.Backend.X64.Select

namespace VerifiedCC.Backend.X64.Rules

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx Select

/-! ### Shapes and holes -/

@[simp] theorem forall2_nil_left {α β : Type} {R : α → β → Prop} {l : List β} : Forall2 R [] l ↔ l = [] := by
  cases l <;> simp [Forall2]

@[simp] theorem forall2_cons_left {α β : Type} {R : α → β → Prop} {a : α} {as : List α} {l : List β} :
    Forall2 R (a :: as) l ↔ ∃ b bs, l = b :: bs ∧ R a b ∧ Forall2 R as bs := by
  cases l with
  | nil => simp [Forall2]
  | cons b bs => exact ⟨fun h => ⟨b, bs, rfl, h⟩, fun ⟨_, _, h, hr⟩ => by cases h; exact hr⟩

@[simp] theorem holeShaped_expr {k : Nat} {t : Sty} {e : Expr t} {o : Oper} :
    HoleShaped k (.expr t e false) o ↔ ∃ x, o = .opnd x ∧ ResOK k x := by
  cases o <;> simp [HoleShaped]

@[simp] theorem holeShaped_reg {k : Nat} {t : Sty} {e : Expr t} {o : Oper} :
    HoleShaped k (.expr t e true) o ↔ ∃ r, o = .opnd (.reg r) ∧ ResOK k (.reg r) := by
  cases o <;> simp [HoleShaped]

@[simp] theorem holeShaped_addr {k : Nat} {p : Expr .ptr} {o : Oper} :
    HoleShaped k (.addr p) o ↔ ∃ ad, o = .addr ad ∧ AddrShaped k p ad := by
  cases o <;> simp [HoleShaped]

@[simp] theorem holeShaped_temp {k : Nat} {t : Sty} {x : Temp t} {o : Oper} :
    HoleShaped k (.temp t x) o ↔ o = .opnd (.reg (tempReg x)) := by
  cases o <;> simp [HoleShaped]

@[simp] theorem holeShaped_const {k : Nat} {w : Bits} {s : Bool} {v : BitVec w.n} {o : Oper} :
    HoleShaped k (.const w s v) o ↔ o = .opnd (.imm (v.setWidth 64)) := by
  cases o <;> simp [HoleShaped]

@[simp] theorem holeHolds_opnd {FL : FlatLayout} {fa : Cfg.FAct} {a : Act} {t : Sty} {e : Expr t} {r : Bool}
    {o : Opnd} : HoleHolds FL fa a (.expr t e r) (.opnd o) ↔
      ∀ v, fa.eval FL e = some v → low (width t) (opVal a.regs o) = toW v := Iff.rfl

@[simp] theorem holeHolds_addr {FL : FlatLayout} {fa : Cfg.FAct} {a : Act} {p : Expr .ptr} {ad : Addr} :
    HoleHolds FL fa a (.addr p) (.addr ad) ↔ ∀ v, fa.eval FL p = some v → addrOf FL a ad = some v.toNat := Iff.rfl

/-- An address operand of the tiler's shape is not a memory read: reading
it as an operand is its base register's value. -/
theorem AddrShaped.resOK {k : Nat} {p : Expr .ptr} {ad : Addr} (h : AddrShaped k p ad) :
    ad.index = none ∧ ad.disp = 0 := by
  unfold AddrShaped at h
  split at h
  · subst h; exact ⟨rfl, rfl⟩
  · subst h; exact ⟨rfl, rfl⟩
  · obtain ⟨r, rfl, -⟩ := h; exact ⟨rfl, rfl⟩

/-- A pattern that is not an instruction's has no instruction soundness to prove. -/
theorem instrSound_of_expr {pat : Pat} (h : pat.isInstr = false) (side : Option (Match → Bool)) (code : Code) :
    InstrSound pat side code := by
  intro i m hm; have := matchI_instr hm; simp_all

/-- An instruction's pattern has no expression soundness to prove. -/
theorem exprSound_of_instr {pat : Pat} (h : pat.isInstr = true) (side : Option (Match → Bool)) (code : Code) :
    ExprSound pat side code := by
  intro t e m hm; have := matchAt_not_instr hm; simp_all

section Exprs

variable {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool}

/-- A single instruction writing scratch register `k` with `y`, whose low
`w` bits are the value. -/
theorem single_out {a : Act} {mem : FMem} {i : Mx.Instr} {k : Nat} {w : Bits} {y : BitVec 64} {v : BitVec w.n}
    (hi : exec P FL R a mem i = .ok (a.regs.set (tmpReg k) y, mem)) (hy : low w y = v) :
    ∃ ρ o, execs P FL R a mem [i] = .ok (ρ, mem) ∧ Out.opnd (.reg (tmpReg k)) = .opnd o ∧
      low w (opVal ρ o) = v :=
  ⟨_, _, execs_single hi, rfl, by simp [opVal, Regs.set_same, hy]⟩

theorem temp_sound (t : Sty) : RuleSound (.temp t) none holeCode := by
  refine ⟨?_, instrSound_of_expr rfl _ _⟩
  intro t' e m hm _ k os hs P FL R fa a mem h _ v hv
  cases e <;> simp only [Pat.matchE, Pat.matchAt, reduceCtorEq] at hm
  rename_i x
  split at hm
  · simp only [Option.some.injEq] at hm; subst hm
    simp only [Shaped, forall2_cons_left, forall2_nil_left, holeShaped_temp] at hs
    obtain ⟨_, _, rfl, rfl, rfl⟩ := hs
    simp only [Cfg.FAct.eval, Expr.feval, Option.some.injEq] at hv; subst hv
    exact ⟨a.regs, _, rfl, rfl, h.regs _ x⟩
  · cases hm

theorem const_sound (w : Bits) (s : Bool) : RuleSound (.const w s) none holeCode := by
  refine ⟨?_, instrSound_of_expr rfl _ _⟩
  intro t' e m hm _ k os hs P FL R fa a mem h _ v hv
  cases e <;> simp only [Pat.matchE, Pat.matchAt, reduceCtorEq] at hm
  rename_i c
  split at hm
  · simp only [Option.some.injEq] at hm; subst hm
    simp only [Shaped, forall2_cons_left, forall2_nil_left, holeShaped_const] at hs
    obtain ⟨_, _, rfl, rfl, rfl⟩ := hs
    simp only [Cfg.FAct.eval, Expr.feval, Option.some.injEq] at hv; subst hv
    exact ⟨a.regs, _, rfl, rfl, low_setWidth _ _⟩
  · cases hm

theorem null_sound : RuleSound .null none nullCode := by
  refine ⟨?_, instrSound_of_expr rfl _ _⟩
  intro t' e m hm _ k os hs P FL R fa a mem h _ v hv
  cases e <;> simp only [Pat.matchE, Pat.matchAt, reduceCtorEq, Option.some.injEq] at hm
  simp only [Cfg.FAct.eval, Expr.feval, Option.some.injEq] at hv; subst hv
  exact ⟨a.regs, _, rfl, rfl, rfl⟩

theorem sym_sound : RuleSound .sym none symCode := by
  refine ⟨?_, instrSound_of_expr rfl _ _⟩
  intro t' e m hm _ k os hs P FL R fa a mem h _ v hv
  cases e <;> simp only [Pat.matchE, Pat.matchAt, reduceCtorEq, Option.some.injEq] at hm
  rename_i g
  subst hm
  have hf := eval_flatVal h hv
  cases hp : FL.symAddr (Cfg.symOfRef a.unit g) with
  | none => simp only [flatVal, actAddrs, hp] at hf; cases hf
  | some p =>
    simp only [flatVal, actAddrs, hp] at hf
    have hf' : BitVec.ofNat 64 p = toW v := Option.some.inj (hf : some (BitVec.ofNat 64 p) = some (toW v))
    refine single_out (y := BitVec.ofNat 64 p) ?_ ?_
    · simp [exec, addrOf, baseVal, hp, Match.sym]
    · rw [← hf']; exact low_b64 _

theorem slot_sound : RuleSound .slot none slotCode := by
  refine ⟨?_, instrSound_of_expr rfl _ _⟩
  intro t' e m hm _ k os hs P FL R fa a mem h _ v hv
  cases e <;> simp only [Pat.matchE, Pat.matchAt, reduceCtorEq, Option.some.injEq] at hm
  rename_i sl
  subst hm
  have hf := eval_flatVal h hv
  cases hp : a.frame.slotOff sl with
  | none => simp only [flatVal, actAddrs, hp] at hf; cases hf
  | some off =>
    simp only [flatVal, actAddrs, hp] at hf
    have hf' : BitVec.ofNat 64 (a.base - off) = toW v :=
      Option.some.inj (hf : some (BitVec.ofNat 64 (a.base - off)) = some (toW v))
    refine single_out (y := BitVec.ofNat 64 (a.base - off)) ?_ ?_
    · simp [exec, addrOf, baseVal, hp, Match.slot]
    · rw [← hf']; exact low_b64 _

/-- Inverting a binary pattern `?r op ?e`/`?r op ?r`: the operands and
their values. -/
theorem bin_holes {w : Bits} {s : Bool} {a b : Expr (.int w s)} {k : Nat} {os : Operands} {rb : Bool}
    {fa : Cfg.FAct} {act : Act}
    (hs : Shaped ⟨[.expr _ a true, .expr _ b rb], []⟩ k os)
    (hh : HolesHold FL fa act ⟨[.expr _ a true, .expr _ b rb], []⟩ os) :
    ∃ ra ob, os = [.opnd (.reg ra), .opnd ob] ∧ ResOK k ob ∧ (rb = true → ∃ r, ob = .reg r) ∧
      (∀ v, fa.eval FL a = some v → low w (act.regs ra) = v) ∧
      (∀ v, fa.eval FL b = some v → low w (opVal act.regs ob) = v) := by
  simp only [Shaped, forall2_cons_left, forall2_nil_left] at hs
  obtain ⟨o₁, _, rfl, h₁, o₂, _, rfl, h₂, rfl⟩ := hs
  simp only [holeShaped_reg] at h₁
  obtain ⟨ra, rfl, -⟩ := h₁
  simp only [HolesHold, forall2_cons_left, forall2_nil_left] at hh
  obtain ⟨_, _, h, ha, _, _, h', hb, -⟩ := hh
  simp only [List.cons.injEq] at h h'
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  cases rb
  · simp only [holeShaped_expr] at h₂
    obtain ⟨ob, rfl, hob⟩ := h₂
    exact ⟨ra, ob, rfl, hob, by simp, ha, hb⟩
  · simp only [holeShaped_reg] at h₂
    obtain ⟨r, rfl, hob⟩ := h₂
    exact ⟨ra, .reg r, rfl, hob, fun _ => ⟨r, rfl⟩, ha, hb⟩

/-- Inverting a unary pattern `op ?r`. -/
theorem un_holes {t : Sty} {a : Expr t} {k : Nat} {os : Operands} {fa : Cfg.FAct} {act : Act}
    (hs : Shaped ⟨[.expr _ a true], []⟩ k os) (hh : HolesHold FL fa act ⟨[.expr _ a true], []⟩ os) :
    ∃ ra, os = [.opnd (.reg ra)] ∧ ResOK k (.reg ra) ∧
      (∀ v, fa.eval FL a = some v → low (width t) (act.regs ra) = toW v) := by
  simp only [Shaped, forall2_cons_left, forall2_nil_left, holeShaped_reg] at hs
  obtain ⟨_, _, rfl, ⟨ra, rfl, hr⟩, rfl⟩ := hs
  simp only [HolesHold, forall2_cons_left, forall2_nil_left] at hh
  obtain ⟨_, _, h, ha, -⟩ := hh
  simp only [List.cons.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨ra, rfl, hr, ha⟩

/-- Inverting a unary pattern `op ?e`. -/
theorem une_holes {t : Sty} {a : Expr t} {k : Nat} {os : Operands} {fa : Cfg.FAct} {act : Act}
    (hs : Shaped ⟨[.expr _ a false], []⟩ k os) (hh : HolesHold FL fa act ⟨[.expr _ a false], []⟩ os) :
    ∃ o, os = [.opnd o] ∧ ResOK k o ∧
      (∀ v, fa.eval FL a = some v → low (width t) (opVal act.regs o) = toW v) := by
  simp only [Shaped, forall2_cons_left, forall2_nil_left, holeShaped_expr] at hs
  obtain ⟨_, _, rfl, ⟨o, rfl, hr⟩, rfl⟩ := hs
  simp only [HolesHold, forall2_cons_left, forall2_nil_left] at hh
  obtain ⟨_, _, h, ha, -⟩ := hh
  simp only [List.cons.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨o, rfl, hr, ha⟩

theorem un_sound (w : Bits) (s : Bool) (op : IntUn) : RuleSound (.un w s op .reg) none (unCode op w) := by
  refine ⟨?_, instrSound_of_expr rfl _ _⟩
  intro t' e m hm _ k os hs P FL R fa act mem h hh v hv
  cases e <;> simp only [Pat.matchE, Pat.matchAt, reduceCtorEq] at hm
  rename_i w₁ s₁ op₁ a
  split at hm
  · rename_i hc; obtain ⟨rfl, rfl, rfl⟩ := hc
    simp only [Option.some.injEq] at hm; subst hm
    obtain ⟨ra, rfl, -, hra⟩ := un_holes hs hh
    have hf := eval_flatVal h hv
    simp only [Cfg.FAct.eval, Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, hva, -⟩ := hv
    have hfa := eval_flatVal h hva
    have hra' : low w₁ (act.regs ra) = va := hra va hva
    simp only [flatVal, hfa, Option.map_some, Option.some.injEq] at hf
    refine single_out (y := (toW (t := .int w₁ s₁) v).setWidth 64) ?_ (low_setWidth _ _)
    rw [← hf]
    cases op₁ <;> simp only [unInstr, exec, Res.pure_eq, Regs.setW, Operands.reg, Operands.opnd,
      List.getElem?_cons_zero, hra'] <;> rfl
  · cases hm

theorem lnot_sound (w : Bits) (s : Bool) : RuleSound (.lnot w s .reg) none (lnotCode w) := by
  refine ⟨?_, instrSound_of_expr rfl _ _⟩
  intro t' e m hm _ k os hs P FL R fa act mem h hh v hv
  cases e <;> simp only [Pat.matchE, Pat.matchAt, reduceCtorEq] at hm
  rename_i w₁ s₁ a
  split at hm
  · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
    simp only [Option.some.injEq] at hm; subst hm
    obtain ⟨ra, rfl, -, hra⟩ := un_holes hs hh
    have hf := eval_flatVal h hv
    simp only [Cfg.FAct.eval, Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, hva, -⟩ := hv
    have hfa := eval_flatVal h hva
    have hra' : low w₁ (act.regs ra) = va := hra va hva
    simp only [flatVal, hfa, Option.map_some, Option.some.injEq] at hf
    refine single_out (y := (toW (t := .cint) v).setWidth 64) ?_ (low_setWidth _ _)
    rw [← hf]
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, Regs.setW, Operands.reg, Operands.opnd,
      List.getElem?_cons_zero, hra', Cond.eval]
    have h0 : low w₁ (0 : BitVec 64) = 0 := by simp [low]
    rw [h0]
    split <;> split <;> rename_i h h' <;>
      first | rfl | exact absurd ((beq_iff_eq (α := BitVec w₁.n)).mp h) h' | exact absurd ((beq_iff_eq (α := BitVec w₁.n)).mpr h') h
  · cases hm

theorem cmp_sound (w : Bits) (s : Bool) (op : Cmp) :
    RuleSound (.cmp w s op .reg .expr) none (cmpCode w (cmpCond s op)) := by
  refine ⟨?_, instrSound_of_expr rfl _ _⟩
  intro t' e m hm _ k os hs P FL R fa act mem h hh v hv
  cases e <;> simp only [Pat.matchE, Pat.matchAt, reduceCtorEq] at hm
  rename_i w₁ s₁ op₁ a b
  split at hm
  · rename_i hc; obtain ⟨rfl, rfl, rfl⟩ := hc
    simp only [both, Option.bind_some, Option.map_some, Option.some.injEq] at hm; subst hm
    obtain ⟨ra, ob, rfl, hob, -, hra, hrb⟩ := bin_holes hs hh
    have hf := eval_flatVal h hv
    simp only [Cfg.FAct.eval, Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, hva, vb, hvb, -⟩ := hv
    have hra' : low w₁ (act.regs ra) = va := hra va hva
    have hrb' : low w₁ (opVal act.regs ob) = vb := hrb vb hvb
    simp only [flatVal, eval_flatVal h hva, eval_flatVal h hvb, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.some.injEq] at hf
    refine single_out (y := (toW (t := .cint) v).setWidth 64) ?_ (low_setWidth _ _)
    rw [← hf]
    simp only [exec, readOp_noMem _ _ _ _ _ hob, Res.ok_bind, Res.pure_eq, Regs.setW, Operands.reg,
      Operands.opnd, List.getElem?_cons_zero, List.getElem?_cons_succ, hra', hrb']
    rw [cmpCond_eval (w := w₁) s₁ op₁ va vb]
    rfl
  · cases hm

theorem conv_sound (w : Bits) (s : Bool) (w' : Bits) (s' : Bool) :
    RuleSound (.conv w s w' s' .expr) none (convCode w s w') := by
  refine ⟨?_, instrSound_of_expr rfl _ _⟩
  intro t' e m hm _ k os hs P FL R fa act mem h hh v hv
  cases e <;> simp only [Pat.matchE, Pat.matchAt, reduceCtorEq] at hm
  rename_i w₁ w₂ s₁ s₂ a
  split at hm
  · rename_i hc; obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
    simp only [Option.some.injEq] at hm; subst hm
    obtain ⟨oa, rfl, hoa, hra⟩ := une_holes hs hh
    have hf := eval_flatVal h hv
    simp only [Cfg.FAct.eval, Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, hva, -⟩ := hv
    have hra' : low w₁ (opVal act.regs oa) = va := hra va hva
    simp only [flatVal, eval_flatVal h hva, Option.map_some, Option.some.injEq] at hf
    by_cases hw : w₂.n ≤ w₁.n
    · simp only [hw, ↓reduceIte] at hf
      refine ⟨act.regs, oa, by simp [convCode, hw, execs], by simp [convCode, hw, Operands.opnd], ?_⟩
      rw [← hf, ← hra']
      exact (low_low hw _).symm
    · simp only [hw, ↓reduceIte] at hf
      have hle : w₂.n ≤ 64 := Bits.n_le w₂
      simp only [convCode, hw, ↓reduceIte]
      cases s₁
      · refine single_out (y := (low w₁ (opVal act.regs oa)).zeroExtend 64) ?_ ?_
        · simp only [exec, Operands.opnd, List.getElem?_cons_zero, readOp_noMem _ _ _ _ _ hoa, Res.ok_bind,
            Res.pure_eq]; rfl
        · rw [← hf, hra']
          simp only [Bool.false_eq_true, ↓reduceIte, low]
          exact BitVec.setWidth_setWidth_of_le _ hle
      · refine single_out (y := (low w₁ (opVal act.regs oa)).signExtend 64) ?_ ?_
        · simp only [exec, Operands.opnd, List.getElem?_cons_zero, readOp_noMem _ _ _ _ _ hoa, Res.ok_bind,
            Res.pure_eq]; rfl
        · rw [← hf, hra']
          exact setWidth_signExtend _ hle
  · cases hm

/-- The shift operation of a shift at a signedness. -/
def shiftOp (s : Bool) : Shift → Mx.ShiftOp
  | .shl => .shl
  | .shr => if s then .sar else .shr

theorem shift_sound (w : Bits) (s : Bool) (w' : Bits) (s' : Bool) (op : Shift) :
    RuleSound (.shift w s w' s' op .reg .expr) none (shiftCode (shiftOp s op) w) := by
  refine ⟨?_, instrSound_of_expr rfl _ _⟩
  intro t' e m hm _ k os hs P FL R fa act mem h hh v hv
  cases e <;> simp only [Pat.matchE, Pat.matchAt, reduceCtorEq] at hm
  rename_i w₁ w₂ s₁ s₂ op₁ a n
  split at hm
  · rename_i hc; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hc
    simp only [both, Option.bind_some, Option.map_some, Option.some.injEq] at hm; subst hm
    simp only [Shaped, Match.append_holes, List.cons_append, List.nil_append, forall2_cons_left,
      forall2_nil_left] at hs
    obtain ⟨o₁, _, rfl, h₁, o₂, _, rfl, h₂, rfl⟩ := hs
    simp only [holeShaped_reg] at h₁
    obtain ⟨ra, rfl, -⟩ := h₁
    simp only [holeShaped_expr] at h₂
    obtain ⟨ob, rfl, hob⟩ := h₂
    simp only [HolesHold, Match.append_holes, List.cons_append, List.nil_append, forall2_cons_left,
      forall2_nil_left] at hh
    obtain ⟨_, _, hq, hra, _, _, hq', hrb, -⟩ := hh
    simp only [List.cons.injEq] at hq hq'
    obtain ⟨rfl, rfl⟩ := hq
    obtain ⟨rfl, rfl⟩ := hq'
    have hf := eval_flatVal h hv
    simp only [Cfg.FAct.eval, Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, hva, vn, hvn, -⟩ := hv
    have hra' : low w₁ (opVal act.regs (.reg ra)) = va := hra va hva
    have hrn : low w₂ (opVal act.regs ob) = vn := hrb vn hvn
    simp only [flatVal, eval_flatVal h hva, eval_flatVal h hvn, Option.bind_eq_bind, Option.bind_some] at hf
    obtain ⟨c, hc, hf⟩ := option_bind_eq_some.mp hf
    by_cases hlt : c < w₁.n
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hf
      have hm := shiftMask_eq (w := w₁) hrn hc hlt
      refine single_out (y := (toW (t := .int w₁ s₁) v).setWidth 64) ?_ (low_setWidth _ _)
      rw [← hf]
      cases op₁
      · simp only [shiftOp, exec, Operands.reg, Operands.opnd, List.getElem?_cons_zero,
          List.getElem?_cons_succ, readOp_noMem _ _ _ _ _ hob, Res.ok_bind, Res.pure_eq, Regs.setW, hm]
        simp only [opVal] at hra'
        rw [hra']; rfl
      · cases s₁ <;>
        simp only [shiftOp, exec, Operands.reg, Operands.opnd, List.getElem?_cons_zero,
          List.getElem?_cons_succ, readOp_noMem _ _ _ _ _ hob, Res.ok_bind, Res.pure_eq, Regs.setW, hm] <;>
        simp only [opVal] at hra' <;> rw [hra'] <;> rfl
    · simp only [hlt, ↓reduceIte] at hf; cases hf
  · cases hm

theorem alu_sound (w : Bits) (s : Bool) (op : IntBin) (alu : Mx.Alu) (hop : aluOf op = some alu) :
    RuleSound (.bin w s op .reg .expr) none (aluCode alu w) := by
  refine ⟨?_, instrSound_of_expr rfl _ _⟩
  intro t' e m hm _ k os hs P FL R fa act mem h hh v hv
  cases e <;> simp only [Pat.matchE, Pat.matchAt, reduceCtorEq] at hm
  rename_i w₁ s₁ op₁ a b
  split at hm
  · rename_i hc; obtain ⟨rfl, rfl, rfl⟩ := hc
    simp only [both, Option.bind_some, Option.map_some, Option.some.injEq] at hm; subst hm
    obtain ⟨ra, ob, rfl, hob, -, hra, hrb⟩ := bin_holes hs hh
    have hf := eval_flatVal h hv
    simp only [Cfg.FAct.eval, Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, hva, vb, hvb, -⟩ := hv
    have hra' : low w₁ (act.regs ra) = va := hra va hva
    have hrb' : low w₁ (opVal act.regs ob) = vb := hrb vb hvb
    simp only [flatVal, eval_flatVal h hva, eval_flatVal h hvb, Option.bind_eq_bind, Option.bind_some] at hf
    refine single_out (y := (toW (t := .int w₁ s₁) v).setWidth 64) ?_ (low_setWidth _ _)
    cases op₁ <;> simp only [aluOf, reduceCtorEq, Option.some.injEq] at hop <;> subst hop <;>
      simp only [binVal, Option.some.injEq] at hf <;> rw [← hf] <;>
      simp only [exec, readOp_noMem _ _ _ _ _ hob, Res.ok_bind, Res.pure_eq, Regs.setW, Operands.reg,
        Operands.opnd, List.getElem?_cons_zero, List.getElem?_cons_succ, hra', hrb'] <;> rfl
  · cases hm

theorem div_sound (w : Bits) (s : Bool) (op : IntBin) (hop : aluOf op = none) :
    RuleSound (.bin w s op .reg .reg) none (divCode s w op) := by
  refine ⟨?_, instrSound_of_expr rfl _ _⟩
  intro t' e m hm _ k os hs P FL R fa act mem h hh v hv
  cases e <;> simp only [Pat.matchE, Pat.matchAt, reduceCtorEq] at hm
  rename_i w₁ s₁ op₁ a b
  split at hm
  · rename_i hc; obtain ⟨rfl, rfl, rfl⟩ := hc
    simp only [both, Option.bind_some, Option.map_some, Option.some.injEq] at hm; subst hm
    obtain ⟨ra, ob, rfl, -, hreg, hra, hrb⟩ := bin_holes hs hh
    obtain ⟨rb, rfl⟩ := hreg rfl
    have hf := eval_flatVal h hv
    simp only [Cfg.FAct.eval, Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, hva, vb, hvb, -⟩ := hv
    have hra' : low w₁ (act.regs ra) = va := hra va hva
    have hrb' : low w₁ (act.regs rb) = vb := hrb vb hvb
    simp only [flatVal, eval_flatVal h hva, eval_flatVal h hvb, Option.bind_eq_bind, Option.bind_some] at hf
    refine single_out (y := (toW (t := .int w₁ s₁) v).setWidth 64) ?_ (low_setWidth _ _)
    cases op₁
    all_goals (try (simp [aluOf] at hop; done))
    all_goals
      simp only [binVal] at hf
      split at hf
      · cases hf
      split at hf
      · cases hf
      rename_i h0 hov
      have hv' := Option.some.inj hf
      rw [← hv']
      have c1 : ¬ low w₁ (act.regs rb) = 0 := by rw [hrb']; exact h0
      have c2 : ¬ (s₁ = true ∧ low w₁ (act.regs ra) = BitVec.intMin w₁.n ∧
          low w₁ (act.regs rb) = BitVec.allOnes w₁.n) := by
        rw [hra', hrb']; exact hov
      simp only [exec, Operands.reg, Operands.opnd, List.getElem?_cons_zero, List.getElem?_cons_succ,
        c1, c2, ↓reduceIte, Res.pure_eq, Regs.setW, reduceCtorEq]
      simp only [hra', hrb']
      rfl
  · cases hm

end Exprs

/-! ### Memory -/

theorem addrOf_plain (FL : FlatLayout) (a : Act) (b : Base) {x : BitVec 64} (hb : baseVal FL a b = some x) :
    addrOf FL a { base := b } = some x.toNat := by
  simp [addrOf, hb]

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

/-- The arithmetic of the `ptrDiff` code: the exact distance `p - q` over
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

theorem setcc_mask (b : Bool) :
    -(low .b64 ((if b then (1 : BitVec 32) else 0).setWidth 64)) = -(if b then (1 : BitVec 64) else 0) := by
  cases b <;> rfl

theorem cmpVal_ptr (op : Cmp) (v w : BitVec 64) : cmpVal false op v w = Cfg.ptrCmpB op v w := by
  cases op <;> rfl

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

variable {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool}

/-- One piece of a copy: a `mov` of `w.bytes` bytes from `[rs + o]` into
`t` and a `store` of `t` to `[rd + o]`. -/
theorem copyPiece {a : Act} {m : FMem} {rd rs t : VReg} {dv sv : BitVec 64} (htd : t ≠ rd) (w : Bits) (o : Nat)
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

/-- A copy's pieces run as the flat copy's (`Cfg.copyPieces`), each
through its own scratch register, none of them the source or destination
register. -/
theorem copyPieces_ok {a : Act} {rd rs : VReg} {dv sv : BitVec 64} (w : Bits) :
    ∀ (q o j : Nat) {ρ : Regs} {m m' : FMem}, (∀ i, j ≤ i → tmpReg i ≠ rd ∧ tmpReg i ≠ rs) →
      ρ rd = dv → ρ rs = sv →
      Cfg.copyPieces R (fun x => !writable P FL a.heap x) dv sv w.bytes o q m = some m' →
      ∃ ρ', execs P FL R { a with regs := ρ } m ((Rules.copyPieces w rd rs o j q).map (·.val)) = .ok (ρ', m') ∧
        ρ' rd = dv ∧ ρ' rs = sv
  | 0, o, j, ρ, m, m', _, hd, hs, h => by
    simp only [Cfg.copyPieces, Option.some.injEq] at h
    subst h
    exact ⟨ρ, rfl, hd, hs⟩
  | q + 1, o, j, ρ, m, m', hj, hd, hs, h => by
    simp only [Cfg.copyPieces, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨bs, hb, m₁, hm, h⟩ := h
    have ⟨htd, hts⟩ := hj j (Nat.le_refl _)
    have hd' : ρ.setW w (tmpReg j) (low w (Mx.ofBytes bs)) rd = dv := by
      rw [Regs.setW_other _ _ _ (Ne.symm htd), hd]
    have hs' : ρ.setW w (tmpReg j) (low w (Mx.ofBytes bs)) rs = sv := by
      rw [Regs.setW_other _ _ _ (Ne.symm hts), hs]
    obtain ⟨ρ', he, hd'', hs''⟩ :=
      copyPieces_ok w q (o + w.bytes) (j + 1) (fun i hi => hj i (by omega)) hd' hs' h
    refine ⟨ρ', ?_, hd'', hs''⟩
    simp only [Rules.copyPieces, List.map_cons, sx]
    rw [copyPiece (P := P) htd w o hd hs hb hm]
    exact he

/-- A copy's code runs as the flat copy (`Cfg.copyBytes`). -/
theorem copyTile_ok {a : Act} {rd rs : VReg} {dv sv : BitVec 64} (n k : Nat)
    (hk : ∀ i, k ≤ i → tmpReg i ≠ rd ∧ tmpReg i ≠ rs) {m m' : FMem} (hd : a.regs rd = dv) (hs : a.regs rs = sv)
    (hc : Cfg.copyBytes R (fun x => !writable P FL a.heap x) dv sv n m = some m') :
    ∃ ρ', execs P FL R a m ((Rules.copyTile rd rs n k).1.map (·.val)) = .ok (ρ', m') ∧ ρ' rd = dv := by
  unfold Rules.copyTile
  split
  · rename_i hn
    subst hn
    simp only [Cfg.copyBytes, Cfg.copyPieces, Nat.zero_div, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq] at hc
    subst hc
    exact ⟨_, by simp only [List.map, execs, exec, readOp, Res.ok_bind, Res.pure_eq]; rfl,
      by rw [Regs.setW_other _ _ _ (Ne.symm (hk k (Nat.le_refl _)).1), hd]⟩
  · simp only [Cfg.copyBytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨m₁, hc₁, hc₂⟩ := hc
    obtain ⟨ρ₁, he₁, hd₁, hs₁⟩ := copyPieces_ok (P := P) (R := R) (a := a) (ρ := a.regs) .b64 (n / 8) 0 k hk hd hs hc₁
    obtain ⟨ρ', he₂, hd₂, -⟩ := copyPieces_ok (P := P) (R := R) (a := a) .b8 (n % 8) (8 * (n / 8)) (k + n / 8)
      (fun i hi => hk i (by omega)) hd₁ hs₁ hc₂
    exact ⟨ρ', by rw [List.map_append, execs_append he₁]; exact he₂, hd₂⟩

/-- **The padding's zero stores** run as the flat zeroing
(`Cfg.zeroBytes`), each a byte store of 0 to `[rd + o]`, changing no
register. -/
theorem zeroTile_ok {a : Act} {rd : VReg} {dv : BitVec 64} :
    ∀ (pad : List Nat) {m m' : FMem}, a.regs rd = dv →
      Cfg.zeroBytes R (fun x => !writable P FL a.heap x) dv pad m = some m' →
      execs P FL R a m ((Rules.zeroTile rd pad).map (·.val)) = .ok (a.regs, m')
  | [], m, m', _, h => by
    simp only [Cfg.zeroBytes, Option.some.injEq] at h
    subst h; rfl
  | o :: os, m, m', hd, h => by
    simp only [Cfg.zeroBytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m₁, hm, h⟩ := h
    have e : exec P FL R a m (.store .b8 { base := .reg rd, disp := o } (.imm 0)) = .ok (a.regs, m₁) := by
      simp only [exec, readOp, addrOf_disp, hd, Res.ofOption_some, Res.ok_bind]
      rw [show Mx.bytesOf .b8 (0 : BitVec 64) = [0] from by decide, storeBytes_ok hm]
      rfl
    simp only [Rules.zeroTile, List.map_cons, sx, execs, e]
    exact zeroTile_ok os hd h

/-- **A copy's code with its padding** runs as the flat copy and zeroing
(`Cfg.copyBytes`, then `Cfg.zeroBytes`). -/
theorem copyPadTile_ok {a : Act} {rd rs : VReg} {dv sv : BitVec 64} (n k : Nat) (pad : List Nat)
    (hk : ∀ i, k ≤ i → tmpReg i ≠ rd ∧ tmpReg i ≠ rs) {m m₁ m' : FMem} (hd : a.regs rd = dv) (hs : a.regs rs = sv)
    (hc : Cfg.copyBytes R (fun x => !writable P FL a.heap x) dv sv n m = some m₁)
    (hz : Cfg.zeroBytes R (fun x => !writable P FL a.heap x) dv pad m₁ = some m') :
    ∃ ρ', execs P FL R a m (((Rules.copyTile rd rs n k).1 ++ Rules.zeroTile rd pad).map (·.val)) = .ok (ρ', m') := by
  obtain ⟨ρ₁, he, hd₁⟩ := copyTile_ok (P := P) (R := R) (a := a) n k hk hd hs hc
  refine ⟨ρ₁, ?_⟩
  rw [List.map_append, execs_append he]
  exact zeroTile_ok (a := { a with regs := ρ₁ }) pad hd₁ hz

/-! ### Instructions -/

section Instrs

variable {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool}

/-- Inverting one `?e` hole of an instruction. -/
theorem one_holes {t : Sty} {e : Expr t} {k : Nat} {os : Operands} {ms : List MetaV} {fa : Cfg.FAct} {act : Act}
    (hs : Shaped ⟨[.expr _ e false], ms⟩ k os) (hh : HolesHold FL fa act ⟨[.expr _ e false], ms⟩ os) :
    ∃ o, os = [.opnd o] ∧ ResOK k o ∧
      (∀ v, fa.eval FL e = some v → low (width t) (opVal act.regs o) = toW v) := by
  simp only [Shaped, forall2_cons_left, forall2_nil_left, holeShaped_expr] at hs
  obtain ⟨_, _, rfl, ⟨o, rfl, hr⟩, rfl⟩ := hs
  simp only [HolesHold, forall2_cons_left, forall2_nil_left] at hh
  obtain ⟨_, _, h, ha, -⟩ := hh
  simp only [List.cons.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨o, rfl, hr, ha⟩

/-- Inverting one `?r` hole of an instruction. -/
theorem oner_holes {t : Sty} {e : Expr t} {k : Nat} {os : Operands} {ms : List MetaV} {fa : Cfg.FAct} {act : Act}
    (hs : Shaped ⟨[.expr _ e true], ms⟩ k os) (hh : HolesHold FL fa act ⟨[.expr _ e true], ms⟩ os) :
    ∃ r, os = [.opnd (.reg r)] ∧ ResOK k (.reg r) ∧
      (∀ v, fa.eval FL e = some v → low (width t) (act.regs r) = toW v) := by
  simp only [Shaped, forall2_cons_left, forall2_nil_left, holeShaped_reg] at hs
  obtain ⟨_, _, rfl, ⟨r, rfl, hr⟩, rfl⟩ := hs
  simp only [HolesHold, forall2_cons_left, forall2_nil_left] at hh
  obtain ⟨_, _, h, ha, -⟩ := hh
  simp only [List.cons.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨r, rfl, hr, ha⟩

/-- Inverting two holes `?r ?r` or `?r ?e` of an instruction. -/
theorem two_holes {t₁ t₂ : Sty} {a : Expr t₁} {b : Expr t₂} {k : Nat} {os : Operands} {rb : Bool}
    {ms : List MetaV} {fa : Cfg.FAct} {act : Act}
    (hs : Shaped ⟨[.expr _ a true, .expr _ b rb], ms⟩ k os)
    (hh : HolesHold FL fa act ⟨[.expr _ a true, .expr _ b rb], ms⟩ os) :
    ∃ ra ob, os = [.opnd (.reg ra), .opnd ob] ∧ ResOK k (.reg ra) ∧ ResOK k ob ∧
      (rb = true → ∃ r, ob = .reg r) ∧
      (∀ v, fa.eval FL a = some v → low (width t₁) (act.regs ra) = toW v) ∧
      (∀ v, fa.eval FL b = some v → low (width t₂) (opVal act.regs ob) = toW v) := by
  simp only [Shaped, forall2_cons_left, forall2_nil_left] at hs
  obtain ⟨o₁, _, rfl, h₁, o₂, _, rfl, h₂, rfl⟩ := hs
  simp only [holeShaped_reg] at h₁
  obtain ⟨ra, rfl, hra⟩ := h₁
  simp only [HolesHold, forall2_cons_left, forall2_nil_left] at hh
  obtain ⟨_, _, h, ha, _, _, h', hb, -⟩ := hh
  simp only [List.cons.injEq] at h h'
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  cases rb
  · simp only [holeShaped_expr] at h₂
    obtain ⟨ob, rfl, hob⟩ := h₂
    exact ⟨ra, ob, rfl, hra, hob, by simp, ha, hb⟩
  · simp only [holeShaped_reg] at h₂
    obtain ⟨r, rfl, hob⟩ := h₂
    exact ⟨ra, .reg r, rfl, hra, hob, fun _ => ⟨r, rfl⟩, ha, hb⟩

/-- Inverting an address hole and a `?e` hole. -/
theorem addr_holes {t : Sty} {p : Expr .ptr} {e : Expr t} {k : Nat} {os : Operands} {ms : List MetaV}
    {fa : Cfg.FAct} {act : Act}
    (hs : Shaped ⟨[.addr p, .expr _ e false], ms⟩ k os) (hh : HolesHold FL fa act ⟨[.addr p, .expr _ e false], ms⟩ os) :
    ∃ ad o, os = [.addr ad, .opnd o] ∧ ResOK k o ∧
      (∀ v, fa.eval FL p = some v → addrOf FL act ad = some v.toNat) ∧
      (∀ v, fa.eval FL e = some v → low (width t) (opVal act.regs o) = toW v) := by
  simp only [Shaped, forall2_cons_left, forall2_nil_left] at hs
  obtain ⟨o₁, _, rfl, h₁, o₂, _, rfl, h₂, rfl⟩ := hs
  simp only [holeShaped_addr] at h₁
  obtain ⟨ad, rfl, -⟩ := h₁
  simp only [holeShaped_expr] at h₂
  obtain ⟨o, rfl, ho⟩ := h₂
  simp only [HolesHold, forall2_cons_left, forall2_nil_left] at hh
  obtain ⟨_, _, h, ha, _, _, h', hb, -⟩ := hh
  simp only [List.cons.injEq] at h h'
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  exact ⟨ad, o, rfl, ho, ha, hb⟩

/-- The instruction step's simp set. -/
macro "instr_step" h:ident : tactic => `(tactic|
  simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at $h:ident)

theorem set_sound (t : Sty) : RuleSound (.set t .expr) none (setCode t) := by
  refine ⟨exprSound_of_instr rfl _ _, ?_⟩
  intro i m hm hacc hleg k os hs P FL R fa act mem h hh temps mem' hi
  cases i <;> simp only [Pat.matchI, reduceCtorEq] at hm
  rename_i t₁ x e
  split at hm
  · rename_i ht; subst ht
    simp only [Pat.matchE, Pat.matchAt, Option.some.injEq] at hm; subst hm
    obtain ⟨o, rfl, ho, hv⟩ := one_holes (ms := []) hs hh
    instr_step hi
    obtain ⟨v, hev, rfl, rfl⟩ := hi
    refine ⟨_, ?_, destHolds_setW fa.temps x v act.regs⟩
    simp only [setCode, destOf, instrDst, Dest.r, Operands.opnd, List.getElem?_cons_zero, List.map, sx]
    simp only [execs, exec, readOp_noMem _ _ _ _ _ ho, Res.ok_bind, Res.pure_eq, hv v hev]
  · cases hm

theorem load_sound (t : Sty) : RuleSound (.load t .addr) none (loadCode t) := by
  refine ⟨exprSound_of_instr rfl _ _, ?_⟩
  intro i m hm hacc hleg k os hs P FL R fa act mem h hh temps mem' hi
  cases i <;> simp only [Pat.matchI, reduceCtorEq] at hm
  rename_i t₁ x p al _
  split at hm
  · rename_i ht; subst ht
    simp only [Pat.matchE, Pat.matchAt, withMeta, Option.map_some, Option.some.injEq] at hm; subst hm
    simp only [Shaped, Match.append_holes, List.nil_append, forall2_cons_left, forall2_nil_left,
      holeShaped_addr] at hs
    obtain ⟨_, _, rfl, ⟨ad, rfl, -⟩, rfl⟩ := hs
    simp only [HolesHold, Match.append_holes, List.nil_append, forall2_cons_left, forall2_nil_left] at hh
    obtain ⟨_, _, hq, hA, -⟩ := hh
    simp only [List.cons.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    instr_step hi
    obtain ⟨v, hv, bs, hb, rfl, rfl⟩ := hi
    have hA' := hA v hv
    refine ⟨act.regs.setW (width t₁) (tempReg x) (low (width t₁) (Mx.ofBytes bs)), ?_, by
      rw [low_ofBytes]; exact destHolds_setW _ _ _ _⟩
    rw [← width_bytes] at hb
    simp only [loadCode, destOf, instrDst, Dest.r, Operands.addr, List.getElem?_cons_zero, List.map, sx]
    simp only [execs, exec, readOp, hA', Res.ofOption_some, Res.ok_bind, loadBytes_ok hb, Res.pure_eq]
  · cases hm

theorem store_sound' {t : Sty} {fa : Cfg.FAct} {act : Act} {mem : FMem} {p : Expr .ptr} {e : Expr t}
    {k : Nat} {os : Operands} {ms : List MetaV} {temps : FTemps} {mem' : FMem}
    (hs : Shaped ⟨[.addr p, .expr _ e false], ms⟩ k os) (hh : HolesHold FL fa act ⟨[.addr p, .expr _ e false], ms⟩ os)
    (hi : (do
      let addr ← fa.eval FL p
      let x ← fa.eval FL e
      let m' ← Cfg.storeBytes R (fun x => !writable P FL act.heap x) mem addr.toNat (Flat.bytesOf x (t.width / 8))
      pure (fa.temps, m')) = some (temps, mem')) :
    ∃ ρ, execs P FL R act mem ((storeCode t ⟨[.addr p, .expr _ e false], ms⟩ os .none k).1.map (·.val)) =
      .ok (ρ, mem') := by
  obtain ⟨ad, o, rfl, ho, hA, hv⟩ := addr_holes hs hh
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at hi
  obtain ⟨v, hev, xv, hx, m₁, hm, -, rfl⟩ := hi
  refine ⟨act.regs, ?_⟩
  simp only [storeCode, Operands.addr, Operands.opnd, List.getElem?_cons_zero, List.getElem?_cons_succ, List.map, sx]
  simp only [execs, exec, readOp_noMem _ _ _ _ _ ho, Res.ok_bind, hA v hev, Res.ofOption_some,
    bytesOf_low t _ xv (hv xv hx), storeBytes_ok hm, Res.pure_eq]

theorem store_sound (t : Sty) : RuleSound (.store t .addr .expr) none (storeCode t) := by
  refine ⟨exprSound_of_instr rfl _ _, ?_⟩
  intro i m hm hacc hleg k os hs P FL R fa act mem h hh temps mem' hi
  cases i <;> simp only [Pat.matchI, reduceCtorEq] at hm
  rename_i t₁ p e al
  split at hm
  · rename_i ht; subst ht
    simp only [Pat.matchE, Pat.matchAt, withMeta, both, Option.bind_some, Option.map_some,
      Option.some.injEq] at hm; subst hm
    have hi' := hi
    simp only [Cfg.FAct.instr] at hi'
    obtain ⟨ρ, he⟩ := store_sound' (P := P) hs hh hi'
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨_, _, _, _, _, _, rfl, rfl⟩ := hi
    exact ⟨ρ, he, trivial⟩
  · cases hm

theorem init_sound (t : Sty) : RuleSound (.init t .addr .expr) none (storeCode t) := by
  refine ⟨exprSound_of_instr rfl _ _, ?_⟩
  intro i m hm hacc hleg k os hs P FL R fa act mem h hh temps mem' hi
  cases i <;> simp only [Pat.matchI, reduceCtorEq] at hm
  rename_i t₁ p e al
  split at hm
  · rename_i ht; subst ht
    simp only [Pat.matchE, Pat.matchAt, withMeta, both, Option.bind_some, Option.map_some,
      Option.some.injEq] at hm; subst hm
    have hi' := hi
    simp only [Cfg.FAct.instr] at hi'
    obtain ⟨ρ, he⟩ := store_sound' (P := P) hs hh hi'
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨_, _, _, _, _, _, rfl, rfl⟩ := hi
    exact ⟨ρ, he, trivial⟩
  · cases hm

theorem ptrToInt_sound (w : Bits) (s : Bool) : RuleSound (.ptrToInt w s .expr) none (ptrToIntCode w) := by
  refine ⟨exprSound_of_instr rfl _ _, ?_⟩
  intro i m hm hacc hleg k os hs P FL R fa act mem h hh temps mem' hi
  cases i <;> simp only [Pat.matchI, reduceCtorEq] at hm
  rename_i w₁ s₁ x p
  split at hm
  · rename_i ht; obtain ⟨rfl, rfl⟩ := ht
    simp only [Pat.matchE, Pat.matchAt, Option.some.injEq] at hm; subst hm
    obtain ⟨o, rfl, ho, hv⟩ := one_holes (ms := []) hs hh
    instr_step hi
    obtain ⟨v, hev, rfl, rfl⟩ := hi
    have hv' : low .b64 (opVal act.regs o) = v := hv v hev
    refine ⟨act.regs.setW w₁ (tempReg x) (low w₁ (opVal act.regs o)), ?_, ?_⟩
    · simp only [ptrToIntCode, destOf, instrDst, Dest.r, Operands.opnd, List.getElem?_cons_zero, List.map, sx]
      simp only [execs, exec, readOp_noMem _ _ _ _ _ ho, Res.ok_bind, Res.pure_eq]
    · have : low w₁ (opVal act.regs o) = toW (t := .int w₁ s₁) (v.setWidth w₁.n) := by
        rw [← hv', low_b64]; rfl
      rw [this]; exact destHolds_setW _ _ _ _
  · cases hm

theorem intToPtr_sound (w : Bits) (s : Bool) : RuleSound (.intToPtr w s .expr) none (intToPtrCode w s) := by
  refine ⟨exprSound_of_instr rfl _ _, ?_⟩
  intro i m hm hacc hleg k os hs P FL R fa act mem h hh temps mem' hi
  cases i <;> simp only [Pat.matchI, reduceCtorEq] at hm
  rename_i w₁ s₁ x e
  split at hm
  · rename_i ht; obtain ⟨rfl, rfl⟩ := ht
    simp only [Pat.matchE, Pat.matchAt, Option.some.injEq] at hm; subst hm
    obtain ⟨o, rfl, ho, hv⟩ := one_holes (ms := []) hs hh
    instr_step hi
    obtain ⟨v, hev, rfl, rfl⟩ := hi
    have hval' : low w₁ (opVal act.regs o) = v := hv v hev
    refine ⟨_, ?_, destHolds_setW _ x _ act.regs⟩
    simp only [intToPtrCode, intToPtrInstr, destOf, instrDst, Dest.r, Operands.opnd, List.getElem?_cons_zero,
      List.map]
    by_cases hw : w₁ = .b64
    · subst hw
      simp only [↓reduceIte, execs, exec, readOp_noMem _ _ _ _ _ ho, Res.ok_bind, Res.pure_eq, hval']
      have := ofInt_ival (n := Bits.b64.n) s₁ v
      exact congrArg (fun z => Res.ok (act.regs.setW Bits.b64 (tempReg x) z, mem)) this.symm
    · simp only [hw, ↓reduceIte, execs, exec, readOp_noMem _ _ _ _ _ ho, Res.ok_bind, Res.pure_eq, hval']
      congr 3
      cases s₁
      · show BitVec.zeroExtend 64 v = (BitVec.ofInt 64 (v.toNat : Int)).setWidth 64
        rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; simp [BitVec.zeroExtend]
      · show BitVec.signExtend 64 v = (BitVec.ofInt 64 v.toInt).setWidth 64
        simp [BitVec.signExtend]
  · cases hm

theorem ptrTruth_sound : RuleSound (.ptrTruth .reg) none ptrTruthCode := by
  refine ⟨exprSound_of_instr rfl _ _, ?_⟩
  intro i m hm hacc hleg k os hs P FL R fa act mem h hh temps mem' hi
  cases i <;> simp only [Pat.matchI, reduceCtorEq] at hm
  rename_i x p
  simp only [Pat.matchE, Pat.matchAt, Option.some.injEq] at hm; subst hm
  obtain ⟨r, rfl, -, hv⟩ := oner_holes (ms := []) hs hh
  instr_step hi
  obtain ⟨v, hev, rfl, rfl⟩ := hi
  have hra : act.regs r = v := (low_b64 _).symm.trans (hv v hev)
  refine ⟨_, ?_, destHolds_setW _ x _ act.regs⟩
  simp only [ptrTruthCode, destOf, instrDst, Dest.r, Operands.reg, Operands.opnd, List.getElem?_cons_zero,
    List.map, sx]
  simp only [execs, exec, readOp, Res.ok_bind, Res.pure_eq, hra, low_b64, Cond.eval]
  rfl

theorem ptrCmp_sound (op : Cmp) : RuleSound (.ptrCmp op .reg .expr) none (ptrCmpCode op) := by
  refine ⟨exprSound_of_instr rfl _ _, ?_⟩
  intro i m hm hacc hleg k os hs P FL R fa act mem h hh temps mem' hi
  cases i <;> simp only [Pat.matchI, reduceCtorEq] at hm
  rename_i x op₁ p q
  split at hm
  · rename_i ho; subst ho
    simp only [Pat.matchE, Pat.matchAt, both, Option.bind_some, Option.map_some, Option.some.injEq] at hm
    subst hm
    obtain ⟨ra, ob, rfl, -, hob, -, hva, hvb⟩ := two_holes (ms := []) hs hh
    instr_step hi
    obtain ⟨v, hev, w, hew, rfl, rfl⟩ := hi
    have hra : low .b64 (act.regs ra) = v := hva v hev
    have hrb : low .b64 (opVal act.regs ob) = w := hvb w hew
    refine ⟨_, ?_, destHolds_setW _ x _ act.regs⟩
    simp only [ptrCmpCode, destOf, instrDst, Dest.r, Operands.reg, Operands.opnd, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.map, sx]
    simp only [execs, exec, readOp_noMem _ _ _ _ _ hob, Res.ok_bind, Res.pure_eq, hra, hrb,
      cmpCond_eval (w := .b64) false op₁ v w]
    have hc : cmpVal (n := Bits.b64.n) false op₁ v w = Cfg.ptrCmpB op₁ v w := cmpVal_ptr op₁ v w
    simp only [hc]; rfl
  · cases hm

theorem ptrAdd_exec {act : Act} {mem : FMem} (m : Match) (rp rn d : VReg) (k scale : Nat) (hm : m.nat 0 = scale)
    (v c : BitVec 64) (hrp : act.regs rp = v) (hrn : act.regs rn = c) (hne : rp ≠ tmpReg k) :
    execs P FL R act mem ((ptrAddCode m [.opnd (.reg rp), .opnd (.reg rn)] (.reg d) k).1.map (·.val)) =
      .ok ((act.regs.setW .b64 (tmpReg k) (c * BitVec.ofNat 64 scale)).setW .b64 d (v + c * BitVec.ofNat 64 scale),
        mem) := by
  have hne' : (rp = tmpReg k) = False := propext ⟨hne, False.elim⟩
  simp [ptrAddCode, Operands.reg, Operands.opnd, hm, execs, exec, readOp, Regs.setW, Regs.set, hne', hrp, hrn,
    Alu.eval, low, sx, Dest.r, Bits.n]
  rfl

theorem ptrAdd_sound : RuleSound (.ptrAdd .reg .reg) none ptrAddCode := by
  refine ⟨exprSound_of_instr rfl _ _, ?_⟩
  intro i m hm hacc hleg k os hs P FL R fa act mem h hh temps mem' hi
  cases i <;> simp only [Pat.matchI, reduceCtorEq] at hm
  rename_i x p n scale whole
  simp only [Pat.matchE, Pat.matchAt, withMeta, both, Option.bind_some, Option.map_some, Option.some.injEq] at hm
  subst hm
  obtain ⟨ra, ob, rfl, hra, -, hreg, hva, hvb⟩ := two_holes hs hh
  obtain ⟨rb, rfl⟩ := hreg rfl
  instr_step hi
  obtain ⟨v, hev, c, hc, rfl, rfl⟩ := hi
  have hra' : act.regs ra = v := (low_b64 _).symm.trans (hva v hev)
  have hrb' : act.regs rb = c := (low_b64 _).symm.trans (hvb c hc)
  exact ⟨_, ptrAdd_exec _ ra rb (tempReg x) k scale rfl v c hra' hrb' (hra.ne_tmp (Nat.le_refl _)),
    destHolds_setW _ x (v + (show BitVec 64 from c) * BitVec.ofNat 64 scale) _⟩

theorem ptrDiff_sound : RuleSound (.ptrDiff .reg .reg) none ptrDiffCode := by
  refine ⟨exprSound_of_instr rfl _ _, ?_⟩
  intro i m hm hacc hs₀ k os hs P FL R fa act mem h hh temps mem' hi
  cases i <;> simp only [Pat.matchI, reduceCtorEq] at hm
  rename_i x p q scale
  simp only [Pat.matchE, Pat.matchAt, withMeta, both, Option.bind_some, Option.map_some, Option.some.injEq] at hm
  subst hm
  obtain ⟨ra, ob, rfl, hra, hrbOK, hreg, hva, hvb⟩ := two_holes hs hh
  obtain ⟨rb, rfl⟩ := hreg rfl
  simp only [Legal, ScaleLegal] at hs₀
  simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hi
  obtain ⟨v, hev, w, hew, hi⟩ := hi
  have h0 : scale ≠ 0 := by have := hs₀.1; omega
  simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hi
  obtain ⟨rfl, rfl⟩ := hi
  have hra' : act.regs ra = v := (low_b64 _).symm.trans (hva v hev)
  have hrb' : act.regs rb = w := (low_b64 _).symm.trans (hvb w hew)
  have hne : ∀ i j, i ≠ j → tmpReg i ≠ tmpReg j := fun i j hij e => hij (tmpReg_inj e)
  let M : BitVec 64 := -(if v.ult w then (1 : BitVec 64) else 0)
  let cv : BitVec 64 := (if v.ult w then (1 : BitVec 32) else 0).setWidth 64
  let sc : BitVec 64 := BitVec.ofNat 64 scale
  let ρ₃ := act.regs.set (tmpReg k) (v - w)
  let ρ₄ := ρ₃.set (tmpReg (k + 1)) cv
  let ρ₅ := ρ₄.set (tmpReg (k + 2)) M
  let ρ₆ := ρ₅.set (tmpReg (k + 3)) ((v - w) ^^^ M)
  let ρ₇ := ρ₆.set (tmpReg (k + 4)) sc
  let ρ₈ := ρ₇.set (tmpReg (k + 5)) (((v - w) ^^^ M).udiv sc)
  have ra3 : ρ₃ ra = v := by simp only [ρ₃]; rw [Regs.set_other _ _ (hra.ne_tmp (Nat.le_refl _)), hra']
  have rb3 : ρ₃ rb = w := by simp only [ρ₃]; rw [Regs.set_other _ _ (hrbOK.ne_tmp (Nat.le_refl _)), hrb']
  have e1 : exec P FL R act mem (.alu .sub .b64 (tmpReg k) ra (.reg rb)) = .ok (ρ₃, mem) := by
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, hra', hrb', Alu.eval]
    exact congrArg (fun r => Res.ok (r, mem)) (setW_b64 act.regs _ _)
  have e2 : exec P FL R { act with regs := ρ₃ } mem (.setcc .b64 .b (tmpReg (k + 1)) ra (.reg rb)) =
      .ok (ρ₄, mem) := by
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, ra3, rb3, Cond.eval]
    rfl
  have c4 : ρ₄ (tmpReg (k + 1)) = cv := Regs.set_same _ _ _
  have e3 : exec P FL R { act with regs := ρ₄ } mem (.neg .b64 (tmpReg (k + 2)) (tmpReg (k + 1))) =
      .ok (ρ₅, mem) := by
    simp only [exec, Res.pure_eq, c4, cv, setcc_mask, ρ₅, M, Regs.setW]
    rfl
  have d5 : ρ₅ (tmpReg k) = v - w := by
    simp only [ρ₅, ρ₄, ρ₃, Regs.set_other _ _ (hne _ _ (by omega : k ≠ k + 2)),
      Regs.set_other _ _ (hne _ _ (by omega : k ≠ k + 1)), Regs.set_same]
  have m5 : ρ₅ (tmpReg (k + 2)) = M := Regs.set_same _ _ _
  have e4 : exec P FL R { act with regs := ρ₅ } mem
      (.alu .xor .b64 (tmpReg (k + 3)) (tmpReg k) (.reg (tmpReg (k + 2)))) = .ok (ρ₆, mem) := by
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, d5, m5, Alu.eval]
    exact congrArg (fun r => Res.ok (r, mem)) (setW_b64 _ _ _)
  have e5 : exec P FL R { act with regs := ρ₆ } mem (.mov .b64 (tmpReg (k + 4)) (.imm (BitVec.ofNat 64 scale))) =
      .ok (ρ₇, mem) := by
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64]
    exact congrArg (fun r => Res.ok (r, mem)) (setW_b64 _ _ _)
  have y7 : ρ₇ (tmpReg (k + 3)) = (v - w) ^^^ M := by
    simp only [ρ₇, Regs.set_other _ _ (hne _ _ (by omega : k + 3 ≠ k + 4)), ρ₆, Regs.set_same]
  have s7 : ρ₇ (tmpReg (k + 4)) = sc := Regs.set_same _ _ _
  have hsc0 : sc ≠ 0 := by
    intro e; have := congrArg BitVec.toNat e
    simp only [sc, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; simp at this; omega
  have e6 : exec P FL R { act with regs := ρ₇ } mem
      (.div false .b64 (some (tmpReg (k + 5))) none (tmpReg (k + 3)) (tmpReg (k + 4))) = .ok (ρ₈, mem) := by
    simp only [exec, low_b64, y7, Bool.false_eq_true, false_and, ↓reduceIte, Res.pure_eq]
    rw [low_b64, s7]
    split
    · rename_i hh; exact absurd hh hsc0
    exact congrArg (fun r => Res.ok (r, mem)) (setW_b64 _ _ _)
  have u8 : ρ₈ (tmpReg (k + 5)) = ((v - w) ^^^ M).udiv sc := Regs.set_same _ _ _
  have m8 : ρ₈ (tmpReg (k + 2)) = M := by
    simp only [ρ₈, ρ₇, ρ₆, Regs.set_other _ _ (hne _ _ (by omega : k + 2 ≠ k + 5)),
      Regs.set_other _ _ (hne _ _ (by omega : k + 2 ≠ k + 4)),
      Regs.set_other _ _ (hne _ _ (by omega : k + 2 ≠ k + 3)), m5]
  have e7 : exec P FL R { act with regs := ρ₈ } mem
      (.alu .xor .b64 (tempReg x) (tmpReg (k + 5)) (.reg (tmpReg (k + 2)))) =
      .ok (ρ₈.setW (width .offset) (tempReg x)
        (toW (t := .offset) (BitVec.ofInt 64 (((v.toNat : Int) - w.toNat) / scale))), mem) := by
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, u8, m8, Alu.eval]
    rw [ptrDiff_math v w scale hs₀.1 (by omega)]
    rfl
  refine ⟨_, ?_, destHolds_setW _ x _ ρ₈⟩
  simp only [ptrDiffCode, destOf, instrDst, Dest.r, Operands.reg, Operands.opnd, List.getElem?_cons_zero,
    List.getElem?_cons_succ, List.map, sx, Match.nat, Match.append_metas, List.cons_append, List.nil_append]
  simp only [execs, e1, e2, e3, e4, e5, e6, e7]

theorem copy_sound : RuleSound (.copy .reg .reg) none copyCode := by
  refine ⟨exprSound_of_instr rfl _ _, ?_⟩
  intro i m hm hacc hleg k os hs P FL R fa act mem h hh temps mem' hi
  cases i <;> simp only [Pat.matchI, reduceCtorEq] at hm
  rename_i d sp n _
  simp only [Pat.matchE, Pat.matchAt, withMeta, both, Option.bind_some, Option.map_some, Option.some.injEq] at hm
  subst hm
  obtain ⟨ra, ob, rfl, hra, hrbOK, hreg, hva, hvb⟩ := two_holes hs hh
  obtain ⟨rb, rfl⟩ := hreg rfl
  instr_step hi
  obtain ⟨v, hv, w, hw, m₁, hm, m₂, hz, rfl, rfl⟩ := hi
  have hra' : act.regs ra = v := (low_b64 _).symm.trans (hva v hv)
  have hrb' : act.regs rb = w := (low_b64 _).symm.trans (hvb w hw)
  obtain ⟨ρ', he⟩ := copyPadTile_ok (P := P) (R := R) (a := act) n k _
    (fun i hi => ⟨(hra.ne_tmp hi).symm, (hrbOK.ne_tmp hi).symm⟩) hra' hrb' hm hz
  exact ⟨ρ', he, trivial⟩

end Instrs

/-! ### Floating point -/

section Floats

variable {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool}

/-- A floating register's format bits, from the low bits at its `Mx` width. -/
theorem fget_of {f : C.FFmt} {r : BitVec 64} {v : BitVec f.bits} (h : low (width (.flt f)) r = toW (t := .flt f) v) :
    fget f r = v := by
  have : fget f r = ofW (t := .flt f) (low (width (.flt f)) r) := by cases f <;> rfl
  rw [this, h, ofW_toW]

/-- A floating result, zero-extended, is the `Mx` write at its width. -/
theorem set_fput (ρ : Regs) (r : VReg) {f : C.FFmt} (x : BitVec f.bits) :
    ρ.set r (fput x) = ρ.setW (width (.flt f)) r (toW (t := .flt f) x) := by
  cases f <;> rfl

theorem fconst_sound (f : C.FFmt) : RuleSound (.fconst f) none fconstCode := by
  refine ⟨?_, instrSound_of_expr rfl _ _⟩
  intro t' e m hm _ k os hs P FL R fa a mem h _ v hv
  cases e <;> simp only [Pat.matchE, Pat.matchAt, reduceCtorEq] at hm
  rename_i f₁ b
  split at hm
  · rename_i hc; subst hc
    simp only [Option.some.injEq] at hm; subst hm
    simp only [Cfg.FAct.eval, Expr.feval, Option.some.injEq] at hv; subst hv
    refine ⟨a.regs, _, rfl, rfl, ?_⟩
    simp only [opVal, Match.nat, List.getElem?_cons_zero]
    cases f₁ <;> rw [BitVec.ofNat_toNat] <;> exact low_setWidth _ _
  · cases hm

theorem fneg_sound (f : C.FFmt) : RuleSound (.fneg f .reg) none (fnegCode f) := by
  refine ⟨?_, instrSound_of_expr rfl _ _⟩
  intro t' e m hm _ k os hs P FL R fa act mem h hh v hv
  cases e <;> simp only [Pat.matchE, Pat.matchAt, reduceCtorEq] at hm
  rename_i f₁ a
  split at hm
  · rename_i hc; subst hc
    simp only [Option.some.injEq] at hm; subst hm
    obtain ⟨ra, rfl, -, hra⟩ := un_holes hs hh
    simp only [Cfg.FAct.eval, Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, hva, c, hc, hv⟩ := hv
    refine single_out (y := (toW (t := .flt f₁) v).setWidth 64) ?_ (low_setWidth _ _)
    simp only [exec, Operands.reg, Operands.opnd, List.getElem?_cons_zero, fget_of (hra va hva), hc,
      Option.bind_some, hv, Res.ofOption_some, Res.ok_bind, Res.pure_eq, set_fput, Regs.setW]
  · cases hm

theorem fcmp_sound (f : C.FFmt) (op : Cmp) : RuleSound (.fcmp f op .reg .reg) none (fcmpCode f op) := by
  refine ⟨?_, instrSound_of_expr rfl _ _⟩
  intro t' e m hm _ k os hs P FL R fa act mem h hh v hv
  cases e <;> simp only [Pat.matchE, Pat.matchAt, reduceCtorEq] at hm
  rename_i f₁ op₁ a b
  split at hm
  · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
    simp only [both, Option.bind_some, Option.map_some, Option.some.injEq] at hm; subst hm
    obtain ⟨ra, ob, rfl, -, -, hreg, hva, hvb⟩ := two_holes (ms := []) hs hh
    obtain ⟨rb, rfl⟩ := hreg rfl
    simp only [Cfg.FAct.eval, Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hv
    obtain ⟨x, hx, y, hy, c, hc, hv⟩ := hv
    cases hv
    refine single_out (y := (toW (t := .cint) (boolBits c)).setWidth 64) ?_ (low_setWidth _ _)
    simp only [exec, Operands.reg, Operands.opnd, List.getElem?_cons_zero, List.getElem?_cons_succ,
      fget_of (hva x hx), fget_of (show low _ (act.regs rb) = _ from hvb y hy), hc, Res.ofOption_some, Res.ok_bind, Res.pure_eq, Regs.setW]
    rfl
  · cases hm

theorem ftruth_sound (f : C.FFmt) : RuleSound (.ftruth f .reg) none (ftruthCode f) := by
  refine ⟨?_, instrSound_of_expr rfl _ _⟩
  intro t' e m hm _ k os hs P FL R fa act mem h hh v hv
  cases e <;> simp only [Pat.matchE, Pat.matchAt, reduceCtorEq] at hm
  rename_i f₁ a
  split at hm
  · rename_i hc; subst hc
    simp only [Option.some.injEq] at hm; subst hm
    obtain ⟨ra, rfl, -, hra⟩ := un_holes hs hh
    simp only [Cfg.FAct.eval, Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hv
    obtain ⟨x, hx, c, hc, hv⟩ := hv
    cases hv
    refine single_out (y := (toW (t := .cint) (boolBits c)).setWidth 64) ?_ (low_setWidth _ _)
    simp only [exec, Operands.reg, Operands.opnd, List.getElem?_cons_zero, fget_of (hra x hx), hc,
      Res.ofOption_some, Res.ok_bind, Res.pure_eq, Regs.setW]
    rfl
  · cases hm

theorem itof_sound (w : Bits) (s : Bool) (f : C.FFmt) : RuleSound (.itof w s f .reg) none (itofCode w s f) := by
  refine ⟨?_, instrSound_of_expr rfl _ _⟩
  intro t' e m hm _ k os hs P FL R fa act mem h hh v hv
  cases e <;> simp only [Pat.matchE, Pat.matchAt, reduceCtorEq] at hm
  rename_i w₁ s₁ f₁ a
  split at hm
  · rename_i hc; obtain ⟨rfl, rfl, rfl⟩ := hc
    simp only [Option.some.injEq] at hm; subst hm
    obtain ⟨ra, rfl, -, hra⟩ := un_holes hs hh
    simp only [Cfg.FAct.eval, Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨x, hx, hv⟩ := hv
    have hra' : low w₁ (act.regs ra) = x := hra x hx
    refine single_out (y := (toW (t := .flt f₁) v).setWidth 64) ?_ (low_setWidth _ _)
    simp only [exec, Operands.reg, Operands.opnd, List.getElem?_cons_zero, hra', hv,
      Res.ofOption_some, Res.ok_bind, Res.pure_eq, set_fput, Regs.setW]
  · cases hm

/-- `ftoi` (to an integer type other than `_Bool`, whose conversion is
`ftruth`, C17 6.3.1.2p1) is undefined (`.wrong`) exactly where the flat
conversion is:
when the value truncated toward zero is out of the integer type's range,
and for a NaN or an infinity (C17 6.3.1.4p1: no integral part that can
be represented; ordinary C, not Annex F.4).
The rule is required to run only where the source evaluates, so the
conversion is in range here. -/
theorem ftoi_sound (f : C.FFmt) (w : Bits) (s : Bool) : RuleSound (.ftoi f w s .reg) none (ftoiCode f w s) := by
  refine ⟨?_, instrSound_of_expr rfl _ _⟩
  intro t' e m hm _ k os hs P FL R fa act mem h hh v hv
  cases e <;> simp only [Pat.matchE, Pat.matchAt, reduceCtorEq] at hm
  rename_i f₁ w₁ s₁ a
  split at hm
  · rename_i hc; obtain ⟨rfl, rfl, rfl⟩ := hc
    simp only [Option.some.injEq] at hm; subst hm
    obtain ⟨ra, rfl, -, hra⟩ := un_holes hs hh
    simp only [Cfg.FAct.eval, Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hv
    obtain ⟨x, hx, r, hr, rfl⟩ := hv
    refine single_out (y := (toW (t := .int w₁ s₁) (BitVec.ofInt w₁.n r)).setWidth 64) ?_ (low_setWidth _ _)
    simp only [exec, Operands.reg, Operands.opnd, List.getElem?_cons_zero, fget_of (hra x hx), hr,
      Res.ofOption_some, Res.ok_bind, Res.pure_eq, Regs.setW]
    rfl
  · cases hm

end Floats

section FloatInstrs

variable {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool}

theorem farith_sound (f : C.FFmt) (op : FBin) : RuleSound (.farith f op .reg .reg) none (farithCode f op) := by
  refine ⟨exprSound_of_instr rfl _ _, ?_⟩
  intro i m hm hacc hleg k os hs P FL R fa act mem h hh temps mem' hi
  cases i <;> simp only [Pat.matchI, reduceCtorEq] at hm
  rename_i f₁ x op₁ a b
  split at hm
  · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
    simp only [Pat.matchE, Pat.matchAt, both, Option.bind_some, Option.map_some, Option.some.injEq] at hm
    subst hm
    obtain ⟨ra, ob, rfl, -, -, hreg, hva, hvb⟩ := two_holes (ms := []) hs hh
    obtain ⟨rb, rfl⟩ := hreg rfl
    instr_step hi
    obtain ⟨v, hev, w, hew, rfl, rfl⟩ := hi
    refine ⟨_, ?_, destHolds_setW fa.temps x (FL.prof.flt.arith op₁ f₁ v w) act.regs⟩
    simp only [farithCode, destOf, instrDst, Dest.r, Operands.reg, Operands.opnd, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.map, sx]
    simp only [execs, exec, fget_of (hva v hev), fget_of (show low _ (act.regs rb) = _ from hvb w hew),
      Res.pure_eq, set_fput]
  · cases hm

theorem fconv_sound (f f' : C.FFmt) : RuleSound (.fconv f f' .reg) none (fconvCode f f') := by
  refine ⟨exprSound_of_instr rfl _ _, ?_⟩
  intro i m hm hacc hleg k os hs P FL R fa act mem h hh temps mem' hi
  cases i <;> simp only [Pat.matchI, reduceCtorEq] at hm
  rename_i f₁ f₂ x a
  split at hm
  · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
    simp only [Pat.matchE, Pat.matchAt, Option.some.injEq] at hm; subst hm
    obtain ⟨r, rfl, -, hv⟩ := oner_holes (ms := []) hs hh
    instr_step hi
    obtain ⟨v, hev, rfl, rfl⟩ := hi
    refine ⟨_, ?_, destHolds_setW fa.temps x (FL.prof.flt.conv f₁ f₂ v) act.regs⟩
    simp only [fconvCode, destOf, instrDst, Dest.r, Operands.reg, Operands.opnd, List.getElem?_cons_zero,
      List.map, sx]
    simp only [execs, exec, fget_of (hv v hev), Res.pure_eq, set_fput]
  · cases hm

end FloatInstrs

end VerifiedCC.Backend.X64.Rules
