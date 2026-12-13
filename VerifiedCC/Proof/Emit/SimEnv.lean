/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimRet

/-!
# The environment's turn: returns from external calls

* **The environment's memory** (`EnvMirror`, a hypothesis): whatever the
  open process's environment does to memory (`Open.EnvMem`) while it has
  control, the source's environment does too (`Mx.EnvResp`), keeping the
  reserved bytes and agreeing elsewhere, or the source's environment
  breaks its contract (`Mx.EnvRespBad`). Owed by lane D2's change (1)
  (the environment's private bytes and live allocations in `Mx`) and the
  correspondence of `Open.Scribble`/`Open.Ops` with `Bridge.Flat.EnvMem`/
  `EnvOps`.
* **`extRet`** (`emitSim_extRet`): the pending call's continuation
  (`ContAt`), the result's upper bits as the code after the call will
  zero-extend them (`retRegs`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

/-- **The source's environment mirrors the target's memory changes**
(see the module documentation; a hypothesis). -/
def EnvMirror (E : ECtx) : Prop :=
  ∀ (stk : List Mx.Frame) (m : Mx.FMem) (sp : Nat) (M : DataMem) (h : Open.Heap) (ops : List C.EnvOp)
    (M' : DataMem) (h' : Open.Heap),
    MemAgree E h (Mx.stkReserved stk) M m → Open.EnvMem E.I sp M h ops M' h' →
    (∃ m', Mx.EnvResp E.P E.FL stk sp m ops m' ∧ (∀ y, Mx.stkReserved stk y = true → byte M' y = byte M y) ∧
      MemAgree E h' (Mx.stkReserved stk) M' m') ∨ Mx.EnvRespBad E.P E.FL stk sp m ops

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

/-- **The `extRet` field**, from `EnvMirror`. -/
theorem emitSim_extRet {E : ECtx} (hN : SlotsNodup E) (hEM : EnvMirror E) :
    ∀ s g sv ra w ctl h stk m sp v ops t',
      Match E (.wait s (.ext g sv ra w :: ctl) h) (.wait stk m sp) →
      E.tgt.step (.wait s (.ext g sv ra w :: ctl) h) (some (.extRet v ops)) t' →
      ∃ s', Plus E.src (.wait stk m sp) [.extRet v ops] s' ∧ Match E t' s' := by
  intro s g sv ra w ctl h stk m sp v ops t' hm hst
  obtain ⟨hpend, hMA, hsp⟩ := hm
  cases hst with
  | @extRet _ _ _ _ _ _ _ _ M' h' d' henv hd1 hholds hrsp hdf =>
  cases hpend with
  | @pending c ret is t stk' _ l k _ _ _ _ hok hcs hra hsp' hw hh hr =>
  rw [hsp, bound_ext] at *
  rcases hEM _ _ _ _ _ _ _ _ hMA henv with hgood | hbad
  case inr =>
    exact ⟨.envWrong, plus_one (L := E.src) (l := some _) (Mx.Step.envBad ⟨c, ret, is, t, stk', rfl, .inl hbad⟩),
      trivial⟩
  obtain ⟨m', hresp, hkeep, hMA'⟩ := hgood
  have hin := hok.frameIn
  have halign := sp_aligned hok
  have hclt : c.sp < 2 ^ 64 := by
    have := sp_le_ra hok; have := hok.size8; have := hin.2.2.1; have := hin.2.2.2; omega
  -- the result
  have hfits : Mx.resultFits ret (Open.retVal w d'.regs.rax) = true := by
    subst hw; cases ret with
    | none => rfl
    | some p => obtain ⟨w0, r⟩ := p; simp [Open.retVal, Open.abiOf, Mx.resultFits]
  have hres : Mx.ResultIn c.regs (retRegs c.regs (d'.regs.get64 .rax) ret) ret (Open.retVal w d'.regs.rax) := by
    subst hw; cases ret with
    | none => rfl
    | some p =>
      obtain ⟨w0, r⟩ := p
      refine ⟨Val.zext w0 (d'.regs.get64 .rax), rfl, fun x hx => ?_⟩
      simp only [Option.map_some, Open.retVal, Open.abiOf, Option.some.injEq, C.AbiVal.mk.injEq, heq_eq_eq,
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
  refine ⟨hdf, ?_, l, bb, k + 1, hbb, his, htt, hk', .inr (.inr ?_)⟩
  · intro x hx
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
  · intro w0 r hret; subst hret; simp [retRegs, Mx.Regs.set]
  · intro v' hv' hne
    have hrv : retRegs c.regs (d'.regs.get64 .rax) ret v' = c.regs v' := by
      cases ret with
      | none => rfl
      | some p => obtain ⟨w0, r⟩ := p; simp [retRegs, Mx.Regs.set, (hne (w0, r) rfl).symm]
    show HomeIn (fctx c) _ _ c.sp v' (retRegs c.regs (d'.regs.get64 .rax) ret v')
    rw [hrv, hd1]
    exact homeIn_regs (ρ := savedView sv) (actHomes_congrR (ρ' := savedView sv) hok (fun y hy => hkeep y (by simp [Mx.stkReserved, hy])) hh v' hv')
  · rw [callerView_eq]
    apply Rest.withRegs
    rw [callerView_eq] at hr
    show Rest E d'.dmem c d'.regs.get64 stk' ctl
    rw [hd1]
    exact hr.congrR hN (fun y hy => hkeep y (by
      simp only [Mx.stkReserved, Bool.or_eq_true] at hy ⊢
      rcases hy with hy | hy <;> simp [hy])) hregs

end VerifiedCC.Proof.Emit
