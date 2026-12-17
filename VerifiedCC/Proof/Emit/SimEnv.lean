/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimRet
import VerifiedCC.Proof.Emit.EnvMirror

/-!
# The environment's turn: returns from external calls

* **The environment's memory** (`envMirror`, `Proof/Emit/EnvMirror.lean`,
  under `EnvAgree`): whatever the open process's environment does to
  memory (`Open.EnvMem`) while it has control, the source's environment
  does too (`Mx.EnvResp`), keeping the reserved bytes and agreeing
  elsewhere, or the source's environment breaks its contract
  (`Mx.EnvRespBad`). It needs the reserved bytes above the free stack and
  mapped (`WaitFrames`: `waitFrames`, from `Pend` and `StackMapped`).
* **`extRet`** (`emitSim_extRet`): the pending call's continuation
  (`ContAt`), the result's upper bits as the code after the call will
  zero-extend them (`retRegs`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

/-- The reserved bytes of a waiting source lie above the environment's
free stack and in the stack, and are mapped in its memory (`waitFrames`). -/
def WaitFrames (E : ECtx) : Prop :=
  ∀ s ctl h stk m sp hp, Match E (.wait s ctl h) (.wait stk m sp hp) →
    ∀ y, Mx.stkReserved stk y = true →
      (sp ≤ y ∧ E.I.base.guardLo ≤ y ∧ y < E.I.base.top) ∧ (m y).isSome

theorem savedView_holds {sv : Saved} {r : Reg64s} (hh : sv.Holds { r with rsp := sv.rsp }) :
    ∀ x ∈ allocatable, r.get64 x = savedView sv x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hh
  intro x hx
  simp only [allocatable, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact congrArg UInt64.toBitVec h1
  · exact congrArg UInt64.toBitVec h2
  · exact congrArg UInt64.toBitVec h3
  · exact congrArg UInt64.toBitVec h4
  · exact congrArg UInt64.toBitVec h5
  · exact congrArg UInt64.toBitVec h6

/-- The pad of a pending call of a 16-byte aligned activation is empty. -/
theorem sp_aligned {E : ECtx} {c : Mx.Act} (hok : FrameOK E c) : Bridge.Flat.frameBase c.sp = c.sp := by
  have hin := hok.frameIn
  have hc16 : c.base % 16 = 0 := hok.2.2.1
  have hcsz : c.frame.size % 16 = 0 := by rw [hok.2.1, frameOf_size]; exact size_mod16 _ _
  unfold Bridge.Flat.frameBase Mx.Act.sp; have := hin.2.1; omega

theorem reserved_frame {E : ECtx} {c : Mx.Act} (hok : FrameOK E c) {y : Nat} (hy : c.reserved y = true) :
    E.I.base.stackLo ≤ y ∧ c.sp ≤ y ∧ y < c.base ∧ c.base ≤ E.I.base.top := by
  have hin := hok.frameIn
  unfold Mx.Act.reserved at hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
  exact ⟨by have := hin.1; omega, hy.1.1, hy.1.2, hin.2.2.1⟩

mutual
/-- The reserved bytes of the frames below `a` lie at or above `a`'s
frame base, in the stack. -/
theorem Rest.reserved_above {E : ECtx} {M : DataMem} {a : Mx.Act} {ρ : Reg64 → BitVec 64}
    {stk : List Mx.Frame} {ctl : List Open.Ctl} (h : Rest E M a ρ stk ctl) (y : Nat)
    (hy : Mx.stkReserved stk y = true) : E.I.base.stackLo ≤ y ∧ a.base ≤ y ∧ y < E.I.base.top := by
  cases h with
  | @internal _ _ c _ _ _ _ _ _ _ _ hok hra hcs hra' hb hh hr =>
    have hca : a.base ≤ c.sp := hb ▸ frameBase_le c.sp
    have hc8 : c.sp ≤ c.base - 8 := sp_le_ra hr.frameOK
    simp only [Mx.stkReserved, Bool.or_eq_true] at hy
    rcases hy with hy | hy
    · have := reserved_frame hr.frameOK hy; omega
    · have := Rest.reserved_above hr y hy; omega
  | env hok hra hni hsv hsp hout hw hfr hbo hp =>
    have := Pend.reserved_above hp y hy; omega

/-- The reserved bytes of the pending calls and the frames below them lie
at or above the bound of the boundary's calls, in the stack. -/
theorem Pend.reserved_above {E : ECtx} {M : DataMem} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Pend E M stk ctl) (y : Nat) (hy : Mx.stkReserved stk y = true) :
    E.I.base.stackLo ≤ y ∧ Open.bound E.I ctl ≤ y ∧ y < E.I.base.top := by
  cases h with
  | nil => simp [Mx.stkReserved] at hy
  | @pending c _ _ _ _ _ _ _ g sv ra' w' hok hcs hra hsp hw hh hr =>
    have hc8 : c.sp ≤ c.base - 8 := sp_le_ra hok
    have halign := sp_aligned hok
    rw [bound_ext, hsp]
    simp only [Mx.stkReserved, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hy
    rcases hy with (hy | hy) | hy
    · have := reserved_frame hok hy; omega
    · rw [halign] at hy; omega
    · have := Rest.reserved_above hr y hy; omega
end

/-- **`WaitFrames`**, for a guard below the stack. -/
theorem waitFrames {E : ECtx} (hg : E.I.base.guardLo ≤ E.I.base.stackLo) : WaitFrames E := by
  intro s ctl h stk m sp hp hm y hy
  obtain ⟨hpend, hMA, hsp, -⟩ := hm
  have := Pend.reserved_above hpend y hy
  subst hsp
  exact ⟨⟨this.2.1, by omega, this.2.2⟩, hMA.mapped y this.1 this.2.2⟩

/-- **The `extRet` field**, from `envMirror`. -/
theorem emitSim_extRet {E : ECtx} (hV : AlValid E) (hN : SlotsNodup E) (hEA : EnvAgree E) (hWF : WaitFrames E) :
    ∀ s g sv ra w ctl h stk m sp hp v ops t',
      Match E (.wait s (.ext g sv ra w :: ctl) h) (.wait stk m sp hp) →
      E.tgt.step (.wait s (.ext g sv ra w :: ctl) h) (some (.extRet v ops)) t' →
      ∃ s', Plus E.src (.wait stk m sp hp) [.extRet v ops] s' ∧ Match E t' s' := by
  intro s g sv ra w ctl h stk m sp hp v ops t' hm hst
  have hwf := hWF _ _ _ _ _ _ _ hm
  obtain ⟨hpend, hMA, hsp, rfl⟩ := hm
  cases hst with
  | @extRet _ _ _ _ _ _ _ _ M' h' d' henv hd1 hholds hrsp hdf =>
  cases hpend with
  | @pending c ret is t stk' _ l k _ _ _ w hok hcs hra hsp' hw hh hr =>
  have hsp2 : sp = sv.rsp.toNat + 8 := by rw [hsp]; rfl
  subst hsp2
  subst hw
  have hfits : Mx.resultFits ret (Open.retVal ((ret.map (·.1.n)).map .int) d') = true := by
    cases ret with
    | none => simp [Open.retVal, Open.abiOf, Mx.resultFits]
    | some p =>
      obtain ⟨w0, r⟩ := p
      rw [Open.retVal_int]; simp [Open.abiOf, Mx.resultFits]
  obtain ⟨hheap, hgood | hbad⟩ := envMirror hEA (fun y hy => (hwf y hy).1) (fun y hy => (hwf y hy).2) hMA henv
  case inr =>
    exact ⟨.envWrong, plus_one (L := E.src) (l := some _) (Mx.Step.envBad ⟨c, ret, is, t, stk', rfl, hfits, hbad⟩),
      trivial⟩
  obtain ⟨m', hresp, hkeep, hMA', -⟩ := hgood
  have hin := hok.frameIn
  have halign := sp_aligned hok
  have hclt : c.sp < 2 ^ 64 := by
    have := sp_le_ra hok; have := hok.size8; have := hin.2.2.1; have := hin.2.2.2; omega
  -- the result
  have hres : Mx.ResultIn c.regs (retRegs c.regs (d'.regs.get64 .rax) (Mx.Instr.retReg ret)) ret
      (Open.retVal ((ret.map (·.1.n)).map .int) d') := by
    match ret with
    | none => rfl
    | some (_, none) => rfl
    | some (w0, some r) =>
      rw [Open.retVal_int]
      refine ⟨Val.zext w0 (d'.regs.get64 .rax), rfl, fun x hx => ?_⟩
      simp only [Option.map_some, Open.abiOf, Option.some.injEq, C.AbiVal.mk.injEq, heq_eq_eq,
        true_and] at hx
      rw [low_zext, ← hx]; rfl
  refine ⟨_, plus_one (L := E.src) (l := some _) (Mx.Step.extRet hfits hresp hres), ?_⟩
  obtain ⟨bb, hbb, his, htt, hcall⟩ := hcs
  have hk' : k < bb.body.length := by
    rcases hcall with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;>
    · rcases Nat.lt_or_ge k bb.body.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at h'; cases h'
  have hregs : ∀ x ∈ allocatable, d'.regs.get64 x = savedView sv x := savedView_holds hholds
  refine ⟨hheap.symm, hdf, ?_, l, bb, k + 1, hbb, his, htt, hk', .inr (.inr ?_)⟩
  · refine hMA'.mono fun x hx => ?_
    rw [hd1]
    refine hMA' x ?_
    simp only [Mx.stkReserved, Bool.or_eq_false_iff, decide_eq_true_eq, Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at hx ⊢
    refine ⟨⟨hx.1, ?_⟩, hx.2⟩
    rw [halign]; omega
  refine ⟨k, ret, is, t, rfl, ⟨bb, hbb, his, htt, hcall⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show (Int64.ofBitVec ra).toBitVec = _
    rw [Int64.toBitVec_ofBitVec, hra]; rfl
  · show (d'.regs.rsp.toBitVec).toNat = c.sp
    rw [hrsp, UInt64.toBitVec_add, BitVec.toNat_add]
    show (sv.rsp.toNat + 8) % 2 ^ 64 = c.sp
    rw [hsp', Nat.mod_eq_of_lt hclt]
  · intro w0 r hret; rw [hret]; simp [retRegs, Mx.Regs.set]
  · intro v' hv' hne
    have hrv : retRegs c.regs (d'.regs.get64 .rax) (Mx.Instr.retReg ret) v' = c.regs v' := by
      cases hq : Mx.Instr.retReg ret with
      | none => rfl
      | some p => obtain ⟨w0, r⟩ := p; simp [retRegs, Mx.Regs.set, (hne (w0, r) (by rw [hq]; rfl)).symm]
    show HomeIn (fctx E c) _ _ c.sp v' (retRegs c.regs (d'.regs.get64 .rax) (Mx.Instr.retReg ret) v')
    rw [hrv, hd1]
    exact actHomes_congrR hV hok (fun y hy => hkeep y (by simp [Mx.stkReserved, hy])) hregs hh v' hv'
  · apply Rest.withRegsHeap
    rw [hd1]
    exact hr.congrR hV hN (fun y hy => hkeep y (by
      simp only [Mx.stkReserved, Bool.or_eq_true] at hy ⊢
      rcases hy with hy | hy <;> simp [hy]))
      (callerView_congr (fun y hy => hkeep y (by simp [Mx.stkReserved, hy.reserved hok])) fun r hr' _ => hregs r hr')

/-- **The `envStep` field**: the environment's operations during a
pending external call, from `envMirror`; the call stays pending on both
sides, so the pending frames read only reserved bytes, which the
environment keeps (`Pend.congrR`). -/
theorem emitSim_envStep {E : ECtx} (hV : AlValid E) (hN : SlotsNodup E) (hEA : EnvAgree E) (hWF : WaitFrames E) :
    ∀ s g sv ra w ctl h stk m sp hp ops t',
      Match E (.wait s (.ext g sv ra w :: ctl) h) (.wait stk m sp hp) →
      E.tgt.step (.wait s (.ext g sv ra w :: ctl) h) (some (.envStep ops)) t' →
      ∃ s', Plus E.src (.wait stk m sp hp) [.envStep ops] s' ∧ Match E t' s' := by
  intro s g sv ra w ctl h stk m sp hp ops t' hm hst
  have hwf := hWF _ _ _ _ _ _ _ hm
  obtain ⟨hpend, hMA, hsp, rfl⟩ := hm
  obtain ⟨c, ret, is, t, stk', rfl⟩ := pend_ext hpend
  cases hst with
  | @envStep _ _ _ _ _ _ _ _ M' h' henv =>
  rw [bound_ext] at hsp
  subst hsp
  obtain ⟨hheap, hgood | hbad⟩ := envMirror hEA (fun y hy => (hwf y hy).1) (fun y hy => (hwf y hy).2) hMA henv
  case inr =>
    exact ⟨.envWrong, plus_one (L := E.src) (l := some _) (Mx.Step.envBad ⟨c, ret, is, t, stk', rfl, hbad⟩),
      trivial⟩
  obtain ⟨m', hresp, hkeep, hMA', -⟩ := hgood
  refine ⟨_, plus_one (L := E.src) (l := some _) (Mx.Step.envStep hresp), ?_⟩
  exact ⟨Pend.congrR hV hN hpend hkeep, hMA'.wait _, (bound_ext _ _ _ _ _ _).symm, hheap.symm⟩

/-- **The `envEnd` field**: `exit` and `abort`, after the environment's
operations, from `envMirror`. -/
theorem emitSim_envEnd {E : ECtx} (hEA : EnvAgree E) (hWF : WaitFrames E) :
    ∀ s ctl h stk m sp hp l,
      Match E (.wait s ctl h) (.wait stk m sp hp) → E.tgt.step (.wait s ctl h) l .halted →
      ∃ s', Plus E.src (.wait stk m sp hp) l.toList s' ∧ Match E .halted s' := by
  intro s ctl h stk m sp hp l hm hst
  have hwf := hWF _ _ _ _ _ _ _ hm
  obtain ⟨-, hMA, hsp, rfl⟩ := hm
  subst hsp
  cases hst with
  | exit henv =>
    obtain ⟨-, hgood | hbad⟩ := envMirror hEA (fun y hy => (hwf y hy).1) (fun y hy => (hwf y hy).2) hMA henv
    · obtain ⟨m', hresp, -⟩ := hgood
      exact ⟨.halted, plus_one (L := E.src) (l := some _) (Mx.Step.exit hresp), trivial⟩
    · exact ⟨.envWrong, plus_one (L := E.src) (l := some _) (Mx.Step.envBad hbad), trivial⟩
  | abort henv =>
    obtain ⟨-, hgood | hbad⟩ := envMirror hEA (fun y hy => (hwf y hy).1) (fun y hy => (hwf y hy).2) hMA henv
    · obtain ⟨m', hresp, -⟩ := hgood
      exact ⟨.halted, plus_one (L := E.src) (l := some _) (Mx.Step.abort hresp), trivial⟩
    · exact ⟨.envWrong, plus_one (L := E.src) (l := some _) (Mx.Step.envBad hbad), trivial⟩

end VerifiedCC.Proof.Emit
