/-
Copyright (c) 2026 Lean FRO, LLC.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VerifiedCC.Proof.Emit.SimInstr

/-!
# The outgoing argument area and the environment's argument window

While a call out is pending, the target lets the environment change the
`Open.argWindow` bytes above the call's return slot (`Open.envBound`:
the callee owns its stack arguments, psABI §3.2.3). A function that may
call out (`callsOut`) has its outgoing argument area there: the frame's
bottom, `[sp, sp + outAreaOf f)`, below the edge buffer
(`Layout.outEnd`). This file shows that emission's simulation relation
reads none of those bytes:

* they are the activation's reserved bytes (`reserved_of_window`), on
  which `MemAgree` and `WaitAgree` ask nothing (`WaitAgree.congr_reserved`);
* the homes, the save slots and the return address of the frame lie
  above them (`actHomes_congr_window`, `SaveByte.above_window`), so the
  pending calls and the frames below them read only bytes at
  `Open.envBound` and above (`Pend.congr_window`).
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.IR VerifiedCC.Backend.X64 VerifiedCC.Target X64

/-- The compiler's outgoing area is the target's argument window. -/
theorem outArea_eq : outArea = Open.argWindow := rfl

theorem outAreaOf_of_callsOut {f : Mx.Func} (h : callsOut f = true) : outAreaOf f = Open.argWindow := by
  simp [outAreaOf, h, outArea_eq]

theorem envBound_ext (I : Open.Image) (sv : Saved) (ra : BitVec 64) (dest : Open.Dest)
    (ctl : List Open.Ctl) : Open.envBound I (.ext sv ra dest :: ctl) = sv.rsp.toNat + 8 + Open.argWindow := rfl

/-- The outgoing area lies below the edge buffer, and so below the spill
slots, the saves and the slots: `sp + outAreaOf` is at most the edge
buffer's end, `base - (edgeBase + 8 edgeCount)`. -/
theorem FrameOK.out_le {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) :
    a.sp + outAreaOf a.fn + ((Frame.ofFunc a.fn (E.al a.fn)).edgeBase + 8 * edgeCount a.fn) ≤ a.base := by
  have L := ofFunc_layout a.fn (E.al a.fn)
  have := L.outEnd
  have hsz : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hok.2.1]; rfl
  have hin := hok.2.2.2.2.1
  unfold Mx.Act.sp; omega

/-- **The outgoing area is reserved**: no slot lies in
`[sp, sp + outAreaOf)`, so its bytes are the activation's own
(`Mx.Act.reserved`). -/
theorem reserved_of_window {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) {x : Nat}
    (h1 : a.sp ≤ x) (h2 : x < a.sp + outAreaOf a.fn) : a.reserved x = true := by
  have hle := hok.out_le
  have L := ofFunc_layout a.fn (E.al a.fn)
  have hsb := L.spillBase; have heb := L.edgeBase
  unfold Mx.Act.reserved
  have hxb : x < a.base := by omega
  have hns : a.inSlot x = false := by
    unfold Mx.Act.inSlot
    rw [List.any_eq_false]
    intro d _
    cases ho : a.frame.slotOff d.id with
    | none => simp
    | some off =>
      have hfr : a.frame.slotOff d.id = (frameOf a.fn (E.al a.fn)).slotOff d.id := by rw [hok.2.1]
      rw [hfr] at ho
      obtain ⟨s, -, -, hos, -⟩ := slotOff_at ho
      show ¬ (decide (a.base - off ≤ x) && decide (x < a.base - off + d.size)) = true
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro h; omega
  simp [h1, hxb, hns]

/-- The spill homes lie above the outgoing area. -/
theorem actHomes_congr_window {E : ECtx} (hV : AlValid E) {a : Mx.Act} (hok : FrameOK E a)
    {ρ ρ' : Reg64 → BitVec 64} {M M' : DataMem}
    (hM : ∀ y, a.sp + outAreaOf a.fn ≤ y → byte M' y = byte M y)
    (hρ : ∀ r ∈ allocatable, ρ' r = ρ r) (h : ActHomes E a ρ M) : ActHomes E a ρ' M' := by
  intro v hv
  refine homeIn_congr (fun S hS => hρ S ((hV.of hok).regs v hv S hS)) (fun k hk i _ => hM _ ?_) (h v hv)
  have hlt := spill_lt_of_valid (hV.of hok) hv hk
  have hin := spill_in (a := E.al a.fn) hlt
  have L := ofFunc_layout a.fn (E.al a.fn)
  have := L.outEnd; have := L.edgeBase
  show a.sp + outAreaOf a.fn ≤ a.sp + (Frame.ofFunc a.fn (E.al a.fn)).spillOff k + i
  rw [spillOff_eq]; omega

/-- The save slots lie above the outgoing area. -/
theorem SaveByte.above_window {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) {y : Nat} (h : SaveByte E a y) :
    a.sp + outAreaOf a.fn ≤ y := by
  obtain ⟨r, o, ho, h1, -⟩ := h
  have hs := save_at ho
  have hle := hok.out_le
  have L := ofFunc_layout a.fn (E.al a.fn)
  have := L.edgeBase
  omega

/-- **The pending calls read nothing of the argument window**: if the
innermost pending call is of a function that may call out, the pending
calls and the frames below them read memory only at `Open.envBound` and
above. -/
theorem Pend.congr_window {E : ECtx} (hV : AlValid E) {M M' : DataMem} {stk : List Mx.Frame}
    {ctl : List Open.Ctl} (h : Pend E M stk ctl)
    (hc : ∀ c ret is t stk', stk = .pending c ret is t :: stk' → callsOut c.fn = true)
    (hM : ∀ y, Open.envBound E.I ctl ≤ y → byte M' y = byte M y) : Pend E M' stk ctl := by
  cases h with
  | nil => exact .nil
  | @pending c _ _ _ _ _ _ _ sv ra' dest hok hcs hra hsp hh hr =>
    have hco := outAreaOf_of_callsOut (hc _ _ _ _ _ rfl)
    have hc8 : c.sp ≤ c.base - 8 := sp_le_ra hok
    have hle := hok.out_le
    have L := ofFunc_layout c.fn (E.al c.fn)
    have := L.slotEnd; have := L.spillBase; have := L.edgeBase
    rw [envBound_ext] at hM
    refine .pending hok hcs hra hsp
      (actHomes_congr_window hV hok (fun y hy => hM y (by omega)) (fun _ _ => rfl) hh) ?_
    exact Rest.congr hV hr (fun y hy => hM y (by omega)) (callerView_congr
      (fun y hy => hM y (by have := hy.above_window hok; omega)) (fun _ _ _ => rfl))

/-- `WaitAgree` asks nothing of reserved bytes. -/
theorem WaitAgree.congr_reserved {E : ECtx} {R : Nat → Bool} {sp : Nat} {M M' : DataMem} {m : Mx.FMem}
    (hA : WaitAgree E R sp M m) (hM : ∀ x, R x = false → byte M' x = byte M x) : WaitAgree E R sp M' m :=
  ⟨fun x hx => by rw [hM x hx]; exact hA x hx, hA.mapped⟩

/-- **The environment's changes to the argument window leave the wait
relation**: at a pending call out of a function that may call out, the
window `[sp, sp + Open.argWindow)` is the pending activation's reserved
bytes (`Mx.stkReserved`), so a change there keeps `WaitAgree`. -/
theorem stkReserved_window {E : ECtx} {c : Mx.Act} {ret : Option (Bits × Option Mx.VReg)} {is : List Mx.Instr}
    {t : Mx.Term} {stk : List Mx.Frame} (hok : FrameOK E c) (hc : callsOut c.fn = true) {x : Nat}
    (h1 : c.sp ≤ x) (h2 : x < c.sp + Open.argWindow) :
    Mx.stkReserved (.pending c ret is t :: stk) x = true := by
  have := reserved_of_window hok h1 (by rw [outAreaOf_of_callsOut hc]; exact h2)
  simp [Mx.stkReserved, this]

end VerifiedCC.Proof.Emit
