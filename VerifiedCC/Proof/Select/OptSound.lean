/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Scratch

/-!
# The optional rules' code is sound

docs/design/SSA.md 6.3, PR 6c. `RuleSound` and `ScratchSsa` for the code
of each optional rule (`Backend/X64/Rules/Code.lean`), as
`Proof/Select/Sound.lean` and `Proof/Select/Scratch.lean` prove them for
the baseline's. Each rule's `RefsOk` is discharged where the rule is
defined (`Backend/X64/Rules/Opt.lean`, its `refs_ok` field, by
`refs_none` or `refs_shaped`).

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Rules

variable {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool}

/-! ### `ptrAdd` by a constant -/

/-- Inverting the holes `?r ?c` of an instruction. -/
theorem reg_const_holes {t₁ : Sty} {a : Expr t₁} {w : Bits} {s : Bool} {c : BitVec w.n} {k : Nat}
    {os : Operands} {ms : List MetaV} {fa : Cfg.FAct} {act : Act}
    (hs : Shaped ⟨[.expr _ a true, .const w s c], ms⟩ k os)
    (hh : HolesHold FL fa act ⟨[.expr _ a true, .const w s c], ms⟩ os) :
    ∃ ra, os = [.opnd (.reg ra), .opnd (.imm (c.setWidth 64))] ∧ ResOK k (.reg ra) ∧
      (∀ v, fa.eval FL a = some v → low (width t₁) (act.regs ra) = toW v) := by
  simp only [Shaped, forall2_cons_left, forall2_nil_left] at hs
  obtain ⟨o₁, _, rfl, h₁, o₂, _, rfl, h₂, rfl⟩ := hs
  simp only [holeShaped_reg] at h₁
  obtain ⟨ra, rfl, hra⟩ := h₁
  simp only [holeShaped_const] at h₂
  subst h₂
  simp only [HolesHold, forall2_cons_left, forall2_nil_left] at hh
  obtain ⟨_, _, h, ha, -⟩ := hh
  simp only [List.cons.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨ra, rfl, hra, ha⟩

theorem ptrAddImm_sound : RuleSound (.ptrAdd .reg (.const .b64 true)) none ptrAddImmCode := by
  refine ⟨exprSound_of_instr rfl _ _, ?_⟩
  intro i m hm hacc hleg k os hs P FL R fa act mem h hh temps mem' hi
  cases i <;> simp only [Pat.matchI, reduceCtorEq] at hm
  rename_i x p n scale whole
  cases n <;> simp only [Pat.matchE, Pat.matchAt, withMeta, both, Option.bind_some, Option.map_some,
    reduceCtorEq, Option.map_none, and_self, ↓reduceIte, Option.some.injEq] at hm
  rename_i c
  · subst hm
    obtain ⟨ra, rfl, hra, hva⟩ := reg_const_holes hs hh
    instr_step hi
    obtain ⟨v, hev, n, hn, rfl, rfl⟩ := hi
    simp only [Cfg.FAct.eval, Expr.feval, Option.some.injEq] at hn
    subst hn
    have hra' : act.regs ra = v := (low_b64 _).symm.trans (hva v hev)
    refine ⟨_, ?_, destHolds_setW _ x (v + (show BitVec 64 from c) * BitVec.ofNat 64 scale) act.regs⟩
    simp only [ptrAddImmCode, destOf, instrDst, Dest.r, Operands.reg, Operands.imm, Operands.opnd,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.map, sx, Match.nat, List.getElem?_cons_zero]
    simp only [execs, exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, hra', Alu.eval]
    have hw : BitVec.setWidth 64 c = c := BitVec.setWidth_eq c
    simp only [hw]; rfl

theorem ptrAddImmCode_ssa : ScratchSsa (.ptrAdd .reg (.const .b64 true)) ptrAddImmCode := by
  intro m hb k os hs d hd
  obtain ⟨_, x, rfl⟩ := destFor_defines rfl hd
  have hk := binds_shaped hb hs
  simp only [Pat.holeKinds, List.cons_append, List.nil_append, forall2_cons_left, forall2_nil_left,
    KindShaped] at hk
  obtain ⟨_, _, rfl, ⟨ra, rfl, -⟩, _, _, rfl, ⟨c, rfl⟩, rfl⟩ := hk
  exact scratch_one_dest rfl fun r hr => by
    simp [Instr.uses, Opnd.vregs, Operands.reg, Operands.opnd] at hr
    subst hr; exact mem_vregs_reg (by simp)

/-! ### `ptrAdd` by `lea` -/

/-- The side condition of the `lea` rule: a scale of 1, 2, 4 or 8. -/
def leaScale (m : Match) : Bool := (scaleOf (m.nat 0)).isSome

theorem scaleOf_n {n : Nat} {sc : Mx.Scale} (h : scaleOf n = some sc) : sc.n = n := by
  unfold scaleOf at h
  split at h <;> first | (cases h; rfl) | cases h

theorem ptrAddLea_sound : RuleSound (.ptrAdd .reg .reg) (some leaScale) ptrAddLeaCode := by
  refine ⟨exprSound_of_instr rfl _ _, ?_⟩
  intro i m hm hacc hleg k os hs P FL R fa act mem h hh temps mem' hi
  cases i <;> simp only [Pat.matchI, reduceCtorEq] at hm
  rename_i x p n scale whole
  simp only [Pat.matchE, Pat.matchAt, withMeta, both, Option.bind_some, Option.map_some, Option.some.injEq] at hm
  subst hm
  simp only [accepts, leaScale, Match.nat, Match.append_metas, List.nil_append, List.cons_append,
    List.getElem?_cons_zero] at hacc
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp hacc
  obtain ⟨ra, ob, rfl, -, -, hreg, hva, hvb⟩ := two_holes hs hh
  obtain ⟨rb, rfl⟩ := hreg rfl
  instr_step hi
  obtain ⟨v, hev, c, hc, rfl, rfl⟩ := hi
  have hra' : act.regs ra = v := (low_b64 _).symm.trans (hva v hev)
  have hrb' : act.regs rb = c := (low_b64 _).symm.trans (hvb c hc)
  refine ⟨_, ?_, destHolds_setW _ x (v + (show BitVec 64 from c) * BitVec.ofNat 64 scale) act.regs⟩
  simp only [ptrAddLeaCode, destOf, instrDst, Dest.r, Operands.reg, Operands.opnd,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.map, sx, Match.nat, Match.append_metas,
    List.nil_append, List.cons_append, hsc, Option.getD_some]
  simp only [execs, exec, addrOf, baseVal, Option.map_some, Res.ofOption, Res.ok_bind, Res.pure_eq,
    hra', hrb']
  have h0 : BitVec.ofInt 64 (0 : Int) = 0 := rfl
  simp only [h0, Regs.setW, toW, BitVec.ofNat_toNat, scaleOf_n hsc]
  exact congrArg (fun y => Res.ok (act.regs.set (tempReg x) (BitVec.setWidth 64 y), mem))
    (BitVec.add_zero (v + (show BitVec 64 from c) * BitVec.ofNat 64 scale))

theorem ptrAddLeaCode_ssa : ScratchSsa (.ptrAdd .reg .reg) ptrAddLeaCode := by
  intro m hb k os hs d hd
  obtain ⟨_, x, rfl⟩ := destFor_defines rfl hd
  have hk := binds_shaped hb hs
  obtain ⟨ra, ob, rfl, -, -, hreg⟩ := two_shape hk (.inr rfl)
  obtain ⟨rb, rfl⟩ := hreg rfl
  exact scratch_one_dest rfl fun r hr => by
    simp [Instr.uses, Addr.vregs, Operands.reg, Operands.opnd] at hr
    rcases hr with rfl | rfl
    · exact mem_vregs_reg (by simp)
    · exact mem_vregs_reg (by simp)

/-! ### A constant left operand -/

/-- Inverting the holes `?c ?r` of an expression. -/
theorem const_reg_holes {w : Bits} {s : Bool} {c : BitVec w.n} {t₂ : Sty} {b : Expr t₂} {k : Nat}
    {os : Operands} {ms : List MetaV} {fa : Cfg.FAct} {act : Act}
    (hs : Shaped ⟨[.const w s c, .expr _ b true], ms⟩ k os)
    (hh : HolesHold FL fa act ⟨[.const w s c, .expr _ b true], ms⟩ os) :
    ∃ rb, os = [.opnd (.imm (c.setWidth 64)), .opnd (.reg rb)] ∧ ResOK k (.reg rb) ∧
      (∀ v, fa.eval FL b = some v → low (width t₂) (act.regs rb) = toW v) := by
  simp only [Shaped, forall2_cons_left, forall2_nil_left] at hs
  obtain ⟨o₁, _, rfl, h₁, o₂, _, rfl, h₂, rfl⟩ := hs
  simp only [holeShaped_const] at h₁
  subst h₁
  simp only [holeShaped_reg] at h₂
  obtain ⟨rb, rfl, hrb⟩ := h₂
  simp only [HolesHold, forall2_cons_left, forall2_nil_left] at hh
  obtain ⟨_, _, h, -, _, _, h', hb, -⟩ := hh
  simp only [List.cons.injEq] at h h'
  obtain ⟨rfl, rfl⟩ := h'
  simp only [List.cons.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  exact ⟨rb, rfl, hrb, hb⟩

theorem aluSwap_sound (w : Bits) (s : Bool) (op : IntBin) (alu : Mx.Alu) (hop : commAlu op = some alu) :
    RuleSound (.bin w s op (.const w s) .reg) none (aluSwapCode alu w) := by
  refine ⟨?_, instrSound_of_expr rfl _ _⟩
  intro t' e m hm _ k os hs P FL R fa act mem h hh v hv
  cases e <;> simp only [Pat.matchE, Pat.matchAt, reduceCtorEq] at hm
  rename_i w₁ s₁ op₁ a b
  split at hm
  · rename_i hc; obtain ⟨rfl, rfl, rfl⟩ := hc
    cases a <;> simp only [Pat.matchAt, both, Option.bind_some, Option.map_some, reduceCtorEq,
      Option.bind_none, and_self, ↓reduceIte, Option.some.injEq] at hm
    rename_i c
    subst hm
    obtain ⟨rb, rfl, -, hrb⟩ := const_reg_holes hs hh
    have hf := eval_flatVal h hv
    simp only [Cfg.FAct.eval, Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, hva, vb, hvb, -⟩ := hv
    simp only [Option.some.injEq] at hva
    subst hva
    have hrb' : low w₁ (act.regs rb) = toW vb := hrb vb hvb
    simp only [flatVal, eval_flatVal h hvb, Option.bind_eq_bind, Option.bind_some] at hf
    replace hf : binVal s₁ op₁ c (toW vb) = some (toW v) := hf
    refine single_out (y := (toW (t := .int w₁ s₁) v).setWidth 64) ?_ (low_setWidth _ _)
    cases op₁ <;> simp only [commAlu, reduceCtorEq, Option.some.injEq] at hop <;> subst hop <;>
      simp only [binVal, Option.some.injEq] at hf <;>
      simp only [exec, readOp, Res.ok_bind, Res.pure_eq, Regs.setW, Operands.reg,
        Operands.opnd, List.getElem?_cons_zero, List.getElem?_cons_succ, hrb'] 
    all_goals
      rw [← Option.some.inj hf, low_setWidth]
      simp only [Alu.eval]
      congr 4
      first
        | exact BitVec.add_comm _ _ | exact BitVec.mul_comm _ _ | exact BitVec.and_comm _ _
        | exact BitVec.or_comm _ _ | exact BitVec.xor_comm _ _
  · cases hm

/-- The `?c ?r` expression codes writing scratch register `k`. -/
theorem constReg_ssa {pat : Pat} {code : Code} {w : Bits} {s : Bool}
    (hkinds : pat.holeKinds = [.const w s, .reg]) (hdef : pat.defines = false)
    (hc : ∀ m c rb k, ∃ i, code m [.opnd (.imm c), .opnd (.reg rb)] .none k = ([i], .opnd (.reg (tmpReg k)), k + 1) ∧
      i.val.defs = [tmpReg k] ∧ ∀ r ∈ i.val.uses, r = rb) :
    ScratchSsa pat code := by
  intro m hb k os hs d hd
  simp only [DestFor, hdef, Bool.false_eq_true, ↓reduceIte] at hd; subst hd
  have hk := binds_shaped hb hs
  rw [hkinds] at hk
  simp only [forall2_cons_left, forall2_nil_left, KindShaped] at hk
  obtain ⟨_, _, rfl, ⟨c, rfl⟩, _, _, rfl, ⟨rb, rfl, -⟩, rfl⟩ := hk
  obtain ⟨i, he, hd, hu⟩ := hc m (c.setWidth 64) rb k
  rw [he]
  refine scratch_one_tmp hd fun r hr => ?_
  rw [hu r hr]
  exact mem_vregs_reg (by simp)

theorem aluSwapCode_ssa (w : Bits) (s : Bool) (op : IntBin) (alu : Alu) :
    ScratchSsa (.bin w s op (.const w s) .reg) (aluSwapCode alu w) :=
  constReg_ssa rfl rfl fun _ _ _ _ => ⟨_, rfl, rfl, by simp [Instr.uses, Operands.reg, Operands.opnd, Opnd.vregs]⟩

/-- Exchanging a comparison's operands mirrors it. -/
theorem cmpVal_mirror {n : Nat} (s : Bool) (op : Cmp) (x y : BitVec n) :
    cmpVal s (cmpMirror op) y x = cmpVal s op x y := by
  cases op <;> simp [cmpVal, cmpMirror, BEq.comm, bne, BEq.comm (a := y)]

theorem cmpSwap_sound (w : Bits) (s : Bool) (op : Cmp) :
    RuleSound (.cmp w s op (.const w s) .reg) none (cmpSwapCode w (cmpCond s (cmpMirror op))) := by
  refine ⟨?_, instrSound_of_expr rfl _ _⟩
  intro t' e m hm _ k os hs P FL R fa act mem h hh v hv
  cases e <;> simp only [Pat.matchE, Pat.matchAt, reduceCtorEq] at hm
  rename_i w₁ s₁ op₁ a b
  split at hm
  · rename_i hc; obtain ⟨rfl, rfl, rfl⟩ := hc
    cases a <;> simp only [Pat.matchAt, both, Option.bind_some, Option.map_some, reduceCtorEq,
      Option.bind_none, and_self, ↓reduceIte, Option.some.injEq] at hm
    rename_i c
    subst hm
    obtain ⟨rb, rfl, -, hrb⟩ := const_reg_holes hs hh
    have hf := eval_flatVal h hv
    simp only [Cfg.FAct.eval, Expr.feval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, hva, vb, hvb, -⟩ := hv
    simp only [Option.some.injEq] at hva
    subst hva
    have hrb' : low w₁ (act.regs rb) = toW vb := hrb vb hvb
    simp only [flatVal, eval_flatVal h hvb, Option.bind_eq_bind, Option.bind_some] at hf
    replace hf : (if cmpVal s₁ op₁ c (toW vb) = true then (1 : BitVec 32) else 0) = toW v :=
      Option.some.inj hf
    refine single_out (y := (toW (t := .cint) v).setWidth 64) ?_ (low_setWidth _ _)
    rw [← hf]
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, Regs.setW, Operands.reg,
      Operands.opnd, List.getElem?_cons_zero, List.getElem?_cons_succ, hrb', low_setWidth]
    have e : (cmpCond s₁ (cmpMirror op₁)).eval (toW vb : BitVec w₁.n) c = cmpVal s₁ op₁ c (toW vb) :=
      (cmpCond_eval s₁ _ _ _).trans (cmpVal_mirror s₁ op₁ _ _)
    congr 4
    exact congrArg (fun q : Bool => if q = true then (1 : BitVec 32) else 0) e
  · cases hm

theorem cmpSwapCode_ssa (w : Bits) (s : Bool) (op : Cmp) (cc : Mx.Cond) :
    ScratchSsa (.cmp w s op (.const w s) .reg) (cmpSwapCode w cc) :=
  constReg_ssa rfl rfl fun _ _ _ _ => ⟨_, rfl, rfl, by simp [Instr.uses, Operands.reg, Operands.opnd, Opnd.vregs]⟩

/-! ### 32-bit values set by a 64-bit copy -/

/-- A prediction, for `set64`'s 32-bit integer operand, that its tile
gives a register rather than an immediate: it is not a constant, nor a
narrowing or same-width conversion of one (`convCode` passes its
operand through). Not exact over every type (`.null`, a pointer, tiles
to `.imm 0`). The `?r` hole is what puts the operand in a register in
every case; this only decides when that costs no extra instruction, and
soundness never depends on it. -/
def regTiled : {t : Sty} → Expr t → Bool
  | _, .const _ => false
  | _, .conv (w := w) (w' := w') a => if w'.n ≤ w.n then regTiled a else true
  | _, _ => true

/-- The side condition of `set64`: `regTiled` of the matched value (the
one hole `set64`'s matcher gives; any other match shape is accepted,
and cannot arise). -/
def setRegSide (m : Match) : Bool :=
  match m.holes with
  | [.expr _ e _] => regTiled e
  | _ => true

theorem set64_sound (s : Bool) : RuleSound (.set (.int .b32 s) .reg) (some setRegSide) copy64Code := by
  refine ⟨exprSound_of_instr rfl _ _, ?_⟩
  intro i m hm hacc hleg k os hs P FL R fa act mem h hh temps mem' hi
  cases i <;> simp only [Pat.matchI, reduceCtorEq] at hm
  rename_i t₁ x e
  split at hm
  · rename_i ht; subst ht
    simp only [Pat.matchE, Pat.matchAt, Option.some.injEq] at hm; subst hm
    obtain ⟨r, rfl, -, hv⟩ := oner_holes (ms := []) hs hh
    instr_step hi
    obtain ⟨v, hev, rfl, rfl⟩ := hi
    refine ⟨act.regs.set (tempReg x) (act.regs r), ?_, ?_⟩
    · simp only [copy64Code, destOf, instrDst, Dest.r, Operands.reg, Operands.opnd, List.getElem?_cons_zero,
        List.map, sx, execs, exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, setW_b64]
    · simp only [DestHolds, instrDst, Regs.set_same, FTemps.get_set_same, hv v hev]
  · cases hm

theorem copy64Code_ssa (s : Bool) : ScratchSsa (.set (.int .b32 s) .reg) copy64Code := by
  intro m hb k os hs d hd
  obtain ⟨_, x, rfl⟩ := destFor_defines rfl hd
  have hk := binds_shaped hb hs
  simp only [Pat.holeKinds, forall2_cons_left, forall2_nil_left, KindShaped] at hk
  obtain ⟨_, _, rfl, ⟨r, rfl, -⟩, rfl⟩ := hk
  exact scratch_one_dest rfl fun r' hr => by
    simp [Instr.uses, Opnd.vregs, Operands.reg, Operands.opnd] at hr
    subst hr; exact mem_vregs_reg (by simp)

end VerifiedCC.Backend.X64.Select
