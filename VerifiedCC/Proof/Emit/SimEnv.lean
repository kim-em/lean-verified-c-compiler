/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimRet
import VerifiedCC.Proof.Emit.EnvMirror
import VerifiedCC.Proof.Emit.ArgWindow

/-!
# The environment's turn: returns from external calls

* **The environment's memory** (`envMirror`, `Proof/Emit/EnvMirror.lean`,
  under `EnvAgree`): whatever the open process's environment does to
  memory (`Open.EnvMem`) while it has control, the source's environment
  does too (`Mx.EnvResp`), keeping the reserved bytes and agreeing
  elsewhere, or the source's environment breaks its contract
  (`Mx.EnvRespBad`). It needs the bytes the environment may not touch
  (`Mx.envReserved`, some of the reserved bytes) located and mapped as
  `WaitFrames` gives every reserved byte (`waitFrames`, for a guard
  below the stack, from `Pend.reserved_above` and `StackMapped`).
* **`extRet`** (`emitSim_extRet`): the pending call's continuation
  (`ContAt`), the result's upper bits as the code after the call will
  zero-extend them (`retRegs`). The source's result is the low bits of
  `rax`, or of `%xmm0` for an SSE result, at the call's result width
  (`extRetVal`), which the machine event's data holds (`RetAt`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

/-- The reserved bytes of a waiting source lie at or above its bound `sp`
and the guard's low end `guardLo`, below the stack's top `top`, and are
mapped in its memory (`waitFrames`). -/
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

/-- **The argument window is reserved**: at a wait state, the bytes of the
stack between the free stack's end (`Open.bound`) and the end of what
the environment may change (`Open.envBound`) are the pending call's
outgoing argument area (`stkReserved_window`). -/
theorem envBound_window {E : ECtx} {M : DataMem} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Pend E M stk ctl) : Open.bound E.I ctl ≤ Open.envBound E.I ctl ∧
      ∀ y, E.I.base.stackLo ≤ y → Open.bound E.I ctl ≤ y → y < Open.envBound E.I ctl →
        Mx.stkReserved stk y = true := by
  cases h with
  | nil => exact ⟨Nat.le_refl _, fun y _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
  | @pending c _ _ _ _ _ _ _ sv ra' dest hok hcs hra hsp hco hv0 hh hr =>
    rw [bound_ext, envBound_pend hok hco hsp, hsp]
    exact ⟨Nat.le_add_right _ _, fun y _ h1 h2 => stkReserved_window hok hco hv0 h1 h2⟩

/-- A compiled pending call's window is whole (`envBound_pend`). -/
theorem Pend.envBound_eq {E : ECtx} {M : DataMem} {stk : List Mx.Frame} {sv : Saved} {ra : BitVec 64}
    {dest : Open.Dest} {ctl : List Open.Ctl} (h : Pend E M stk (.ext sv ra dest :: ctl)) :
    Open.envBound E.I (.ext sv ra dest :: ctl) = sv.rsp.toNat + 8 + Open.argWindow := by
  cases h with
  | @pending c _ _ _ _ _ _ _ sv ra' dest hok hcs hra hsp hco hv0 hh hr => exact envBound_pend hok hco hsp

/-- **`WaitFrames`**, for a guard below the stack. -/
theorem waitFrames {E : ECtx} (hg : E.I.base.guardLo ≤ E.I.base.stackLo) : WaitFrames E := by
  intro s ctl h stk m sp hp hm y hy
  obtain ⟨hpend, hMA, hsp, -⟩ := hm
  have := Pend.reserved_above hpend y hy
  subst hsp
  exact ⟨⟨this.2.1, by omega, this.2.2⟩, hMA.mapped y this.1 this.2.2⟩

/-- The bytes the environment's reads and writes may not touch are
reserved bytes of the stack. -/
theorem envRes_stk {FL : Bridge.FlatLayout} {stk : List Mx.Frame} {y : Nat}
    (h : Mx.envReserved FL stk y = true) : Mx.stkReserved stk y = true := by
  simp only [Mx.envReserved, Bool.and_eq_true] at h; exact h.1

/-- A reserved byte of a pending frame above its argument window, outside
every argument window below, is one the environment's reads and writes
may not touch. -/
theorem envRes_pend {FL : Bridge.FlatLayout} {c : Mx.Act} {ret : Option (Bits × Bool × Option Mx.VReg)}
    {is : List Mx.Instr} {t : Mx.Term} {stk' : List Mx.Frame} {y : Nat}
    (hs : Mx.stkReserved (.pending c ret is t :: stk') y = true) (h1 : c.sp + Bridge.Flat.argWindow ≤ y)
    (hw : Bridge.Flat.inWindows FL.top (Mx.pendSps stk') y = false) :
    Mx.envReserved FL (.pending c ret is t :: stk') y = true := by
  have hw' : Bridge.Flat.inWindows FL.top (Mx.pendSps (.pending c ret is t :: stk')) y = false := by
    simp only [Mx.pendSps, Bridge.Flat.inWindows, List.any_cons, Bool.or_eq_false_iff] at hw ⊢
    exact ⟨inWindow_false_above h1, hw⟩
  simp [Mx.envReserved, hs, hw']

/-- The pending calls' argument windows lie in the stack. -/
theorem Pend.win_lo {E : ECtx} {M : DataMem} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Pend E M stk ctl) (y : Nat) (hy : Bridge.Flat.inWindows E.FL.top (Mx.pendSps stk) y = true) :
    E.I.base.stackLo ≤ y := by
  cases h with
  | nil => simp [Mx.pendSps, Bridge.Flat.inWindows] at hy
  | @pending c _ _ _ _ _ _ _ sv ra' dest hok hcs hra hsp hco hv0 hh hr =>
    simp only [Mx.pendSps, Bridge.Flat.inWindows, List.any_cons, List.any_eq_true, Bool.or_eq_true,
      Bridge.Flat.inWindow, Bool.and_eq_true, decide_eq_true_eq] at hy
    have hlo := hok.frameIn.1
    have hc8 : c.sp ≤ c.base - 8 := sp_le_ra hok
    rcases hy with ⟨h1, -⟩ | ⟨s, hs, h1, -⟩
    · rw [sp_aligned hok] at h1; omega
    · have := Rest.win_ge hr s hs; omega

/-- **The bytes between the bound and the environment's bound are in the
pending call's argument window.** -/
theorem Pend.bound_win {E : ECtx} (hEA : EnvAgree E) {M : DataMem} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Pend E M stk ctl) (y : Nat) (h1 : Open.bound E.I ctl ≤ y) (h2 : y < Open.envBound E.I ctl) :
    Bridge.Flat.inWindows E.FL.top (Mx.pendSps stk) y = true := by
  have hres := (envBound_window h).2
  have hab := Pend.reserved_above h
  cases h with
  | nil => simp only [Open.bound, Open.envBound] at h1 h2; omega
  | @pending c _ _ _ _ _ _ _ sv ra' dest hok hcs hra hsp hco hv0 hh hr =>
    have hlo := hok.frameIn.1
    have htop := (hab y (hres y (by rw [bound_ext, hsp] at h1; omega) h1 h2)).2.2
    rw [envBound_pend hok hco hsp] at h2
    rw [bound_ext, hsp] at h1
    have haw : Bridge.Flat.argWindow = Open.argWindow := rfl
    simp only [Mx.pendSps, Bridge.Flat.inWindows, List.any_cons, Bool.or_eq_true]
    left
    simp only [Bridge.Flat.inWindow, Bool.and_eq_true, decide_eq_true_eq, sp_aligned hok, hEA.top]
    omega

/-- The bound of the boundary's calls is at or below the stack's top. -/
theorem Pend.bound_le_top {E : ECtx} {M : DataMem} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Pend E M stk ctl) : Open.bound E.I ctl ≤ E.I.base.top := by
  cases h with
  | nil => exact Nat.le_refl _
  | @pending c _ _ _ _ _ _ _ sv ra' dest hok hcs hra hsp hco hv0 hh hr =>
    rw [bound_ext, hsp]
    have := sp_le_ra hok; have := hok.frameIn.2.2.1
    omega

/-- The facts `envMirror_windows` takes of a waiting source. -/
theorem wait_windows {E : ECtx} (hEA : EnvAgree E) (hg : E.I.base.guardLo ≤ E.I.base.stackLo)
    {M : DataMem} {stk : List Mx.Frame} {ctl : List Open.Ctl} (h : Pend E M stk ctl) :
    (∀ y, Open.bound E.I ctl ≤ y → y < Open.envBound E.I ctl →
      Bridge.Flat.inWindows E.FL.top (Mx.pendSps stk) y = true) ∧
    (∀ y, Bridge.Flat.inWindows E.FL.top (Mx.pendSps stk) y = true → E.I.base.guardLo ≤ y) ∧
    Open.bound E.I ctl ≤ E.I.base.top :=
  ⟨Pend.bound_win hEA h, fun y hy => Nat.le_trans hg (Pend.win_lo h y hy), Pend.bound_le_top h⟩

/-- The source's result of a pending call with result `ret`, from the
machine data `d` it returns with: the low bits, at the result's width,
of `%rax` for an INTEGER result and of `%xmm0` for an SSE one
(`retVal`), as a value of the result's class (`Mx.abiOf`). -/
def extRetVal (ret : Option (Bits × Bool × Option Mx.VReg)) (d : MachineData) : Option C.AbiVal :=
  ret.map fun p => Mx.abiOf p.2.1 p.1 ((retVal p.2.1 d).setWidth p.1.n)

/-- `RetAt` of the result, for one whose SSE width is 32 or 64 bits
(`sseWidthOk`, from `callArgsOk`). -/
theorem retAt_extRetVal (ret : Option (Bits × Bool × Option Mx.VReg)) (d : MachineData)
    (hw : ret.all (fun p => sseWidthOk p.2.1 p.1) = true) :
    Abi.RetAt (extRetVal ret d) d := by
  cases ret with
  | none => trivial
  | some p =>
    obtain ⟨w, fl, r⟩ := p
    cases fl
    · refine AbiClassify.retAt_of_rax (bits_n_abi w) ?_
      simp [BitVec.toNat_setWidth, retVal]; rfl
    · have hw' : w.n = 32 ∨ w.n = 64 := by
        cases w <;> simp_all [sseWidthOk, Bits.n]
      exact AbiClassify.retAt_of_xmm0 hw' (xmmVal_xlo d w.n hw')

/-- **The `extRet` field**, from `envMirror`. -/
theorem emitSim_extRet {E : ECtx} (hP : Placed E) (hN : SlotsNodup E) (hEA : EnvAgree E) (hWF : WaitFrames E)
    (hg : E.I.base.guardLo ≤ E.I.base.stackLo) :
    ∀ s sv ra dest ctl h stk m sp hp d ops t',
      Match E (.wait s (.ext sv ra dest :: ctl) h) (.wait stk m sp hp) →
      E.tgt.step (.wait s (.ext sv ra dest :: ctl) h) (some (.extRet d ops)) t' →
      ∃ b s', LblBy E.EM (some (.extRet d ops)) b ∧ Plus E.src (.wait stk m sp hp) b s' ∧ Match E t' s' := by
  intro s sv ra dest ctl h stk m sp hp d' ops t' hm hst
  have hwf := hWF _ _ _ _ _ _ _ hm
  obtain ⟨hpend, hMA, hsp, hsub⟩ := hm
  have hWW := wait_windows hEA hg hpend
  have hW1 : ∀ y, sp ≤ y → y < sv.rsp.toNat + 8 + Open.argWindow →
      Bridge.Flat.inWindows E.FL.top (Mx.pendSps _) y = true :=
    fun y h1 h2 => hWW.1 y (by rw [← hsp]; exact h1) (by rw [Pend.envBound_eq hpend]; exact h2)
  have hW3 : sp ≤ E.I.base.top := by rw [hsp]; exact hWW.2.2
  cases hst with
  | @extRet _ _ _ _ _ _ _ M' h' _ henv hd1 hholds hrsp hdf =>
  rw [Pend.envBound_eq hpend] at henv
  cases hpend with
  | @pending c ret is t stk' _ l k _ _ _ hok hcs hra hsp' hco hv0 hh hr =>
  have hsp2 : sp = sv.rsp.toNat + 8 := by rw [hsp]; rfl
  subst hsp2
  have hV := hP.valid
  -- the call's result is of an ABI width (`callArgsOk`)
  have hret : ret.all (fun p => sseWidthOk p.2.1 p.1) = true := by
    obtain ⟨⟨un, hu, hfm⟩, -⟩ := hok
    obtain ⟨bb, hbb, -, -, hcall⟩ := hcs
    have hc := fun i hi => hP.callsOk _ _ _ hu hfm _ (block_mem hbb) i hi
    rcases hcall with ⟨f, args, h'⟩ | ⟨g, args, h'⟩ <;>
    · have h'' := hc _ (List.mem_of_getElem? h')
      simp only [callArgsOk, Bool.and_eq_true] at h''
      exact h''.2
  have hlbl : LblBy E.EM (some (.extRet d' ops)) [.extRet (extRetVal ret d') ops] :=
    Abi.EvMatch.one ⟨rfl, retAt_extRetVal ret d' hret⟩
  have hfits : Mx.resultFits ret (extRetVal ret d') = true := by
    match ret with
    | none => rfl
    | some (_, false, _) => simp [extRetVal, Mx.resultFits, Mx.abiOf]
    | some (_, true, _) => simp [extRetVal, Mx.resultFits, Mx.abiOf]
  obtain ⟨hheap, hgood | hbad⟩ := envMirror_windows hEA hsub (fun y hy => (hwf y (envRes_stk hy)).1.2)
    (fun y hy => (hwf y (envRes_stk hy)).2) hW1
    hWW.2.1 hg hW3 hMA henv
  case inr =>
    exact ⟨_, .envWrong, hlbl,
      plus_one (L := E.src) (l := some _) (Mx.Step.envBad (ev := .extRet (extRetVal ret d') ops) ⟨c, ret, is, t, stk', rfl, hfits, hbad⟩), trivial⟩
  obtain ⟨m', hresp, hkeep, hMA', -⟩ := hgood
  have hin := hok.frameIn
  have halign := sp_aligned hok
  have hco' := outAreaOf_of_callsOut hco
  have hle := hok.out_le
  have L := ofFunc_layout c.fn (E.al c.fn)
  have := L.slotEnd; have := L.spillBase; have := L.edgeBase
  have hclt : c.sp < 2 ^ 64 := by
    have := sp_le_ra hok; have := hok.size8; have := hin.2.2.1; have := hin.2.2.2; omega
  -- the result
  have hres : Mx.ResultIn c.regs (retRegs c.regs (retVal (Mx.Instr.retFlt ret) d') (Mx.Instr.retReg ret)) ret
      (extRetVal ret d') := by
    match ret with
    | none => rfl
    | some (_, _, none) => rfl
    | some (w0, false, some r) =>
      refine ⟨Val.zext w0 (retVal false d'), rfl, fun x hx => ?_⟩
      simp only [extRetVal, Mx.abiOf, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq,
        C.AbiVal.mk.injEq, heq_eq_eq, true_and] at hx
      rw [low_zext, ← hx]; rfl
    | some (w0, true, some r) =>
      refine ⟨Val.zext w0 (retVal true d'), rfl, fun x hx => ?_⟩
      simp only [extRetVal, Mx.abiOf, ↓reduceIte, Option.map_some, Option.some.injEq,
        C.AbiVal.sse.injEq, heq_eq_eq, true_and] at hx
      rw [low_zext, ← hx]; rfl
  refine ⟨_, _, hlbl, plus_one (L := E.src) (l := some _) (Mx.Step.extRet hfits hresp hres), ?_⟩
  obtain ⟨bb, hbb, his, htt, hcall⟩ := hcs
  have hk' : k < bb.body.length := by
    rcases hcall with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;>
    · rcases Nat.lt_or_ge k bb.body.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at h'; cases h'
  have hregs : ∀ x ∈ allocatable, d'.regs.get64 x = savedView sv x := savedView_holds hholds
  have haw : Bridge.Flat.argWindow = Open.argWindow := rfl
  have hst' : ∀ x, (c.reserved x || Mx.stkReserved stk' x) = false →
      Mx.stkReserved (.pending c ret is t :: stk') x = false := by
    intro x hx
    simp only [Mx.stkReserved, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hx ⊢
    exact ⟨⟨hx.1, by rw [halign]; omega⟩, hx.2⟩
  have hcw : c.sp + Open.argWindow ≤ c.base - 8 := by have := sp_le_ra hok; omega
  refine ⟨⟨?_, ?_, (Rest.base_le hr : c.base ≤ chainTop c.base stk'), by rw [hEA.stackLo]; exact hin.1, hv0⟩, hdf, ?_, l, bb, k + 1, hbb, his, htt, hk',
    .inr (.inr ?_)⟩
  · rw [hheap]; exact (Bridge.Flat.heapDrop_sublist _ _ _).trans (heapAfter_sublist ops hsub)
  · intro x hx h1 h2
    have h2' : x < chainTop c.base stk' := h2
    have := (Bridge.Flat.inHeap_heapDrop hx).2
    rw [chainBase_eq] at this
    omega
  · refine hMA'.mono fun x hx => ?_
    rw [hd1]
    refine hMA' x ?_
    rcases accReserved_false hx with hx | ⟨-, hw⟩
    · simp only [Mx.envReserved, hst' x hx, Bool.false_and]
    · simp only [Mx.envReserved, Mx.pendSps, Bridge.Flat.inWindows, List.any_cons] at hw ⊢
      simp [hw]
  refine ⟨k, ret, is, t, rfl, .inl ⟨bb, hbb, his, htt, hcall⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show (Int64.ofBitVec ra).toBitVec = _
    rw [Int64.toBitVec_ofBitVec, hra]; rfl
  · show (d'.regs.rsp.toBitVec).toNat = c.sp
    rw [hrsp, UInt64.toBitVec_add, BitVec.toNat_add]
    show (sv.rsp.toNat + 8) % 2 ^ 64 = c.sp
    rw [hsp', Nat.mod_eq_of_lt hclt]
  · intro w0 r hret; rw [hret]; simp [retRegs, Mx.Regs.set]
  · intro v' hv' hne
    have hrv : retRegs c.regs (retVal (Mx.Instr.retFlt ret) d') (Mx.Instr.retReg ret) v' = c.regs v' := by
      cases hq : Mx.Instr.retReg ret with
      | none => rfl
      | some p => obtain ⟨w0, r⟩ := p; simp [retRegs, Mx.Regs.set, (hne (w0, r) (by rw [hq]; rfl)).symm]
    show HomeIn (fctx E c) _ _ c.sp v' (retRegs c.regs (retVal (Mx.Instr.retFlt ret) d') (Mx.Instr.retReg ret) v')
    rw [hrv, hd1]
    exact actHomes_congrRW hV hok (fun y hy hy2 => hkeep y (envRes_pend (by simp [Mx.stkReserved, hy])
        (by omega) (inWindows_false fun s hs => inWindow_false (Rest.win_ge hr s hs) (reserved_frame hok hy).2.2.1))
        (by omega))
      hregs hh v' hv'
  · apply Rest.withRegsHeap
    rw [hd1]
    exact hr.congrW hV hN (fun y hy hy2 hw => hkeep y (envRes_pend (by
      simp only [Mx.stkReserved, Bool.or_eq_true] at hy ⊢
      rcases hy with hy | hy <;> simp [hy]) (by omega) hw) (by omega))
      (callerView_congr (fun y hy => hkeep y (envRes_pend (by simp [Mx.stkReserved, hy.reserved hok])
          (by have := hy.above_window hok; omega)
          (inWindows_false fun s hs => inWindow_false (Rest.win_ge hr s hs) (reserved_frame hok (hy.reserved hok)).2.2.1))
        (by have := hy.above_window hok; omega)) fun r hr' _ => hregs r hr')

/-- **The `envStep` field**: the environment's operations during a
pending external call, from `envMirror`; the call stays pending on both
sides, so the pending frames read only reserved bytes, which the
environment keeps outside the argument windows (`Pend.congrW`). -/
theorem emitSim_envStep {E : ECtx} (hV : AlValid E) (hN : SlotsNodup E) (hEA : EnvAgree E) (hWF : WaitFrames E)
    (hg : E.I.base.guardLo ≤ E.I.base.stackLo) :
    ∀ s sv ra dest ctl h stk m sp hp ops t',
      Match E (.wait s (.ext sv ra dest :: ctl) h) (.wait stk m sp hp) →
      E.tgt.step (.wait s (.ext sv ra dest :: ctl) h) (some (.envStep ops)) t' →
      ∃ b s', LblBy E.EM (some (.envStep ops)) b ∧ Plus E.src (.wait stk m sp hp) b s' ∧ Match E t' s' := by
  intro s sv ra dest ctl h stk m sp hp ops t' hm hst
  have hlbl : LblBy E.EM (some (.envStep ops)) [.envStep ops] := Abi.EvMatch.one rfl
  have hwf := hWF _ _ _ _ _ _ _ hm
  obtain ⟨hpend, hMA, hsp, hsub⟩ := hm
  obtain ⟨c, ret, is, t, stk', rfl⟩ := pend_ext hpend
  have hWW := wait_windows hEA hg hpend
  have hW1 : ∀ y, sp ≤ y → y < sv.rsp.toNat + 8 + Open.argWindow →
      Bridge.Flat.inWindows E.FL.top (Mx.pendSps _) y = true :=
    fun y h1 h2 => hWW.1 y (by rw [← hsp]; exact h1) (by rw [Pend.envBound_eq hpend]; exact h2)
  have hW3 : sp ≤ E.I.base.top := by rw [hsp]; exact hWW.2.2
  cases hst with
  | @envStep _ _ _ _ _ _ _ M' h' henv =>
  rw [Pend.envBound_eq hpend] at henv
  rw [bound_ext] at hsp
  subst hsp
  obtain ⟨hheap, hgood | hbad⟩ := envMirror_windows hEA hsub (fun y hy => (hwf y (envRes_stk hy)).1.2)
    (fun y hy => (hwf y (envRes_stk hy)).2) hW1
    hWW.2.1 hg hW3 hMA henv
  case inr =>
    exact ⟨_, .envWrong, hlbl,
      plus_one (L := E.src) (l := some _) (Mx.Step.envBad (ev := .envStep ops) ⟨c, ret, is, t, stk', rfl, hbad⟩), trivial⟩
  obtain ⟨m', hresp, hkeep, hMA', -⟩ := hgood
  refine ⟨_, _, hlbl, plus_one (L := E.src) (l := some _) (Mx.Step.envStep hresp), ?_⟩
  refine ⟨Pend.congrW hV hN hpend (fun y hy hy2 hw => hkeep y (by simp [Mx.envReserved, hy, hw]) ?_),
    hMA'.wait _, (bound_ext _ _ _ _ _).symm, by rw [hheap]; exact heapAfter_sublist ops hsub⟩
  rcases Nat.lt_or_ge y (sv.rsp.toNat + 8 + Open.argWindow) with h2 | h2
  · rw [hW1 y (by rw [bound_ext] at hy2; exact hy2) h2] at hw; cases hw
  · exact h2

/-- **The `envEnd` field**: `exit` and `abort`, after the environment's
operations, from `envMirror`. -/
theorem emitSim_envEnd {E : ECtx} (hEA : EnvAgree E) (hWF : WaitFrames E)
    (hg : E.I.base.guardLo ≤ E.I.base.stackLo) :
    ∀ s ctl h stk m sp hp l,
      Match E (.wait s ctl h) (.wait stk m sp hp) → E.tgt.step (.wait s ctl h) l .halted →
      ∃ b s', LblBy E.EM l b ∧ Plus E.src (.wait stk m sp hp) b s' ∧ Match E .halted s' := by
  intro s ctl h stk m sp hp l hm hst
  have hwf := hWF _ _ _ _ _ _ _ hm
  obtain ⟨hpend, hMA, hsp, hsub⟩ := hm
  have hWW := wait_windows hEA hg hpend
  subst hsp
  cases hst with
  | @exit _ _ _ st ops _ _ henv =>
    have hlbl : LblBy E.EM (some (.exit st ops)) [.exit st ops] := Abi.EvMatch.one ⟨rfl, rfl⟩
    obtain ⟨-, hgood | hbad⟩ := envMirror_windows hEA hsub (fun y hy => (hwf y (envRes_stk hy)).1.2)
      (fun y hy => (hwf y (envRes_stk hy)).2) hWW.1 hWW.2.1 hg hWW.2.2 hMA henv
    · obtain ⟨m', hresp, -⟩ := hgood
      exact ⟨_, .halted, hlbl, plus_one (L := E.src) (l := some _) (Mx.Step.exit hresp), trivial⟩
    · exact ⟨_, .envWrong, hlbl, plus_one (L := E.src) (l := some _) (Mx.Step.envBad hbad), trivial⟩
  | @abort _ _ _ ops _ _ henv =>
    have hlbl : LblBy E.EM (some (.abort ops)) [.abort ops] := Abi.EvMatch.one rfl
    obtain ⟨-, hgood | hbad⟩ := envMirror_windows hEA hsub (fun y hy => (hwf y (envRes_stk hy)).1.2)
      (fun y hy => (hwf y (envRes_stk hy)).2) hWW.1 hWW.2.1 hg hWW.2.2 hMA henv
    · obtain ⟨m', hresp, -⟩ := hgood
      exact ⟨_, .halted, hlbl, plus_one (L := E.src) (l := some _) (Mx.Step.abort hresp), trivial⟩
    · exact ⟨_, .envWrong, hlbl, plus_one (L := E.src) (l := some _) (Mx.Step.envBad hbad), trivial⟩

/-! ## Growing the stack: `sub rsp` and the probe -/

section StackGrowth
variable [Kraken.Labels] [SymbolResolver] {I : Image} {F : Fault → Prop} {Q : MachineState → Prop} {s : MachineData}
  {Av : DataAccess → Prop}
  {p : Std.Rco Int64} {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}

/-- `sub rsp, n` (any resolver): the registers but `rsp` and the vector
registers are kept. -/
theorem wp_subRsp' {n : Nat} (hp : I.canExec p)
    (hn : ∀ d, RegRes s (s.regs.set64 .rsp (s.regs.get64 .rsp - BitVec.ofNat 64 n)) d → d.zmms = s.zmms →
      WpA I s.dmem Av F Q (next d)) :
    WpA I s.dmem Av F Q (Directive.interp (i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat n))))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, Reg.interp, ConstExpr.interp!]
  refine wpA_exec hp (hn _ ?_ rfl)
  simp [RegRes, MachineData.setReg, Reg64s.set, Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]

/-- The stack probe `cmp byte [rsp], 0` (any resolver), its byte
readable: flags only. -/
theorem wp_probe' (hp : I.canExec p) {bs : List (BitVec 8)}
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rsp).toNat 1 = some bs)
    (hS : NatAv Av (s.regs.get64 .rsp).toNat 1)
    (hn : ∀ st, WpA I s.dmem Av F Q (next { s with status := st })) :
    WpA I s.dmem Av F Q (Directive.interp (i64 (w := .W8) (.cmp (.mem (Ad .rsp 0)) (.imm (.int64 0)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, MachineData.set, MachineData.linear, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine wpA_exec hp ?_
  rw [addr_eq _ _, addr_ofNat]
  refine wpA_read _ _ ?_ ?_ ?_
  · exact (readBytes_ofNat hr (by decide)).symm ▸ rfl
  · exact hS.read (by simp) (add_le_of_readBytes (by rw [hr]; rfl))
  simp only [Width.bytes, Nat.add_zero, loadInt_some hr]
  exact hn _

end StackGrowth

end VerifiedCC.Proof.Emit
