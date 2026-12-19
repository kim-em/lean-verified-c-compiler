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
  zero-extend them (`retRegs`). The source's result is the low bits of
  `rax` at the call's result width (`extRetVal`), which the machine
  event's data holds (`RetAt`).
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
  | env hok hra hni hsv hsp hout hfr hbo hp =>
    have := Pend.reserved_above hp y hy; omega

/-- The reserved bytes of the pending calls and the frames below them lie
at or above the bound of the boundary's calls, in the stack. -/
theorem Pend.reserved_above {E : ECtx} {M : DataMem} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Pend E M stk ctl) (y : Nat) (hy : Mx.stkReserved stk y = true) :
    E.I.base.stackLo ≤ y ∧ Open.bound E.I ctl ≤ y ∧ y < E.I.base.top := by
  cases h with
  | nil => simp [Mx.stkReserved] at hy
  | @pending c _ _ _ _ _ _ _ sv ra' dest hok hcs hra hsp hh hr =>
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

/-- The source's result of a pending call with an INTEGER result `ret`,
from the machine data `d` it returns with: the low bits of `rax` at the
result's width, as `.mk`. For an SSE result it is not the call's result
(that is in `%xmm0`, and `Mx.resultFits` refuses a `.mk` for it); its
caller has the INTEGER fact from `Placed.intCalls`, and S2b2b changes
it. -/
def extRetVal (ret : Option (Bits × Bool × Option Mx.VReg)) (d : MachineData) : Option C.AbiVal :=
  ret.map fun p => .mk p.1.n (d.regs.rax.toBitVec.setWidth p.1.n)

theorem retAt_extRetVal (ret : Option (Bits × Bool × Option Mx.VReg)) (d : MachineData) :
    Abi.RetAt (extRetVal ret d) d := by
  cases ret with
  | none => trivial
  | some p => exact AbiClassify.retAt_of_rax (bits_n_abi p.1) (by simp [BitVec.toNat_setWidth])

/-- **The `extRet` field**, from `envMirror`. -/
theorem emitSim_extRet {E : ECtx} (hP : Placed E) (hN : SlotsNodup E) (hEA : EnvAgree E) (hWF : WaitFrames E) :
    ∀ s sv ra dest ctl h stk m sp hp d ops t',
      Match E (.wait s (.ext sv ra dest :: ctl) h) (.wait stk m sp hp) →
      E.tgt.step (.wait s (.ext sv ra dest :: ctl) h) (some (.extRet d ops)) t' →
      ∃ b s', LblBy E.EM (some (.extRet d ops)) b ∧ Plus E.src (.wait stk m sp hp) b s' ∧ Match E t' s' := by
  intro s sv ra dest ctl h stk m sp hp d' ops t' hm hst
  have hwf := hWF _ _ _ _ _ _ _ hm
  obtain ⟨hpend, hMA, hsp, rfl⟩ := hm
  cases hst with
  | @extRet _ _ _ _ _ _ _ M' h' _ henv hd1 hholds hrsp hdf =>
  cases hpend with
  | @pending c ret is t stk' _ l k _ _ _ hok hcs hra hsp' hh hr =>
  have hsp2 : sp = sv.rsp.toNat + 8 := by rw [hsp]; rfl
  subst hsp2
  have hV := hP.valid
  -- the call's result is not of class SSE (`callArgsOk`)
  have hret : ret.all (!·.2.1) = true := by
    obtain ⟨⟨un, hu, hfm⟩, -⟩ := hok
    obtain ⟨bb, hbb, -, -, hcall⟩ := hcs
    have hc := fun i hi => hP.intCalls _ _ _ hu hfm _ (block_mem hbb) i hi
    rcases hcall with ⟨f, args, h'⟩ | ⟨g, args, h'⟩ <;>
    · have h'' := hc _ (List.mem_of_getElem? h')
      simp only [callArgsOk, Bool.and_eq_true] at h''
      exact h''.2
  have hlbl : LblBy E.EM (some (.extRet d' ops)) [.extRet (extRetVal ret d') ops] :=
    Abi.EvMatch.one ⟨rfl, retAt_extRetVal ret d'⟩
  have hfits : Mx.resultFits ret (extRetVal ret d') = true := by
    match ret, hret with
    | none, _ => rfl
    | some (_, false, _), _ => simp [extRetVal, Mx.resultFits]
  obtain ⟨hheap, hgood | hbad⟩ := envMirror_below hEA (fun y hy => (hwf y hy).1) (fun y hy => (hwf y hy).2) hMA henv
  case inr =>
    exact ⟨_, .envWrong, hlbl,
      plus_one (L := E.src) (l := some _) (Mx.Step.envBad (ev := .extRet (extRetVal ret d') ops) ⟨c, ret, is, t, stk', rfl, hfits, hbad⟩), trivial⟩
  obtain ⟨m', hresp, hkeep, hMA', -⟩ := hgood
  have hin := hok.frameIn
  have halign := sp_aligned hok
  have hclt : c.sp < 2 ^ 64 := by
    have := sp_le_ra hok; have := hok.size8; have := hin.2.2.1; have := hin.2.2.2; omega
  -- the result
  have hres : Mx.ResultIn c.regs (retRegs c.regs (d'.regs.get64 .rax) (Mx.Instr.retReg ret)) ret
      (extRetVal ret d') := by
    match ret, hret with
    | none, _ => rfl
    | some (_, _, none), _ => rfl
    | some (w0, false, some r), _ =>
      refine ⟨Val.zext w0 (d'.regs.get64 .rax), rfl, fun x hx => ?_⟩
      simp only [extRetVal, Mx.abiOf, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq,
        C.AbiVal.mk.injEq, heq_eq_eq, true_and] at hx
      rw [low_zext, ← hx]; rfl
  refine ⟨_, _, hlbl, plus_one (L := E.src) (l := some _) (Mx.Step.extRet hfits hresp hres), ?_⟩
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
    ∀ s sv ra dest ctl h stk m sp hp ops t',
      Match E (.wait s (.ext sv ra dest :: ctl) h) (.wait stk m sp hp) →
      E.tgt.step (.wait s (.ext sv ra dest :: ctl) h) (some (.envStep ops)) t' →
      ∃ b s', LblBy E.EM (some (.envStep ops)) b ∧ Plus E.src (.wait stk m sp hp) b s' ∧ Match E t' s' := by
  intro s sv ra dest ctl h stk m sp hp ops t' hm hst
  have hlbl : LblBy E.EM (some (.envStep ops)) [.envStep ops] := Abi.EvMatch.one rfl
  have hwf := hWF _ _ _ _ _ _ _ hm
  obtain ⟨hpend, hMA, hsp, rfl⟩ := hm
  obtain ⟨c, ret, is, t, stk', rfl⟩ := pend_ext hpend
  cases hst with
  | @envStep _ _ _ _ _ _ _ M' h' henv =>
  rw [bound_ext] at hsp
  subst hsp
  obtain ⟨hheap, hgood | hbad⟩ := envMirror_below hEA (fun y hy => (hwf y hy).1) (fun y hy => (hwf y hy).2) hMA henv
  case inr =>
    exact ⟨_, .envWrong, hlbl,
      plus_one (L := E.src) (l := some _) (Mx.Step.envBad (ev := .envStep ops) ⟨c, ret, is, t, stk', rfl, hbad⟩), trivial⟩
  obtain ⟨m', hresp, hkeep, hMA', -⟩ := hgood
  refine ⟨_, _, hlbl, plus_one (L := E.src) (l := some _) (Mx.Step.envStep hresp), ?_⟩
  exact ⟨Pend.congrR hV hN hpend hkeep, hMA'.wait _, (bound_ext _ _ _ _ _).symm, hheap.symm⟩

/-- **The `envEnd` field**: `exit` and `abort`, after the environment's
operations, from `envMirror`. -/
theorem emitSim_envEnd {E : ECtx} (hEA : EnvAgree E) (hWF : WaitFrames E) :
    ∀ s ctl h stk m sp hp l,
      Match E (.wait s ctl h) (.wait stk m sp hp) → E.tgt.step (.wait s ctl h) l .halted →
      ∃ b s', LblBy E.EM l b ∧ Plus E.src (.wait stk m sp hp) b s' ∧ Match E .halted s' := by
  intro s ctl h stk m sp hp l hm hst
  have hwf := hWF _ _ _ _ _ _ _ hm
  obtain ⟨-, hMA, hsp, rfl⟩ := hm
  subst hsp
  cases hst with
  | @exit _ _ _ st ops _ _ henv =>
    have hlbl : LblBy E.EM (some (.exit st ops)) [.exit st ops] := Abi.EvMatch.one ⟨rfl, rfl⟩
    obtain ⟨-, hgood | hbad⟩ := envMirror_below hEA (fun y hy => (hwf y hy).1) (fun y hy => (hwf y hy).2) hMA henv
    · obtain ⟨m', hresp, -⟩ := hgood
      exact ⟨_, .halted, hlbl, plus_one (L := E.src) (l := some _) (Mx.Step.exit hresp), trivial⟩
    · exact ⟨_, .envWrong, hlbl, plus_one (L := E.src) (l := some _) (Mx.Step.envBad hbad), trivial⟩
  | @abort _ _ _ ops _ _ henv =>
    have hlbl : LblBy E.EM (some (.abort ops)) [.abort ops] := Abi.EvMatch.one rfl
    obtain ⟨-, hgood | hbad⟩ := envMirror_below hEA (fun y hy => (hwf y hy).1) (fun y hy => (hwf y hy).2) hMA henv
    · obtain ⟨m', hresp, -⟩ := hgood
      exact ⟨_, .halted, hlbl, plus_one (L := E.src) (l := some _) (Mx.Step.abort hresp), trivial⟩
    · exact ⟨_, .envWrong, hlbl, plus_one (L := E.src) (l := some _) (Mx.Step.envBad hbad), trivial⟩

end VerifiedCC.Proof.Emit
