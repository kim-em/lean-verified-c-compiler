/-
Copyright (c) 2026 Lean FRO, LLC.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VerifiedCC.Proof.Emit.SimTerm

/-!
# The outgoing argument area and the environment's argument window

While a call out is pending, the target lets the environment change the
`Open.argWindow` bytes above the call's return slot (`Open.envBound`:
the callee owns its stack arguments, psABI §3.2.3). A function that may
call out (`callsOut`) has its outgoing argument area there: the frame's
bottom, `[sp, sp + outAreaOf f)`, below the edge buffer
(`Layout.outEnd`). This file shows that the frames emission's simulation
relation rebuilds read none of those bytes. A stack buffer the
environment announces there that the source still records is a live
allocation: `MemAgree` keeps its bytes equal while the program runs
(`Mx.accReserved`), and `WaitAgree` while the environment has control
(outside `E.O.free`, which leaves out the live allocations). The
relations read only the current state, not a buffer's history: once the
source forgets a record (`Bridge.Flat.heapDrop`), its bytes are what the
current reservations make them (while the program runs, `MemAgree`
requires byte equality wherever `Mx.accReserved` is false, including a
later frame's ordinary slots; while the environment has control,
outside `Mx.envReserved`, `WaitAgree` requires mapping agreement on
`E.O.free` and byte agreement elsewhere):

* they are the activation's reserved bytes (`reserved_of_window`);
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
  simp only [outAreaOf, Bridge.outAreaFor, h, ↓reduceIte]; rfl

theorem envBound_ext (I : Open.Image) (sv : Saved) (ra : BitVec 64) (dest : Open.Dest)
    (ctl : List Open.Ctl) :
    Open.envBound I (.ext sv ra dest :: ctl) = min (sv.rsp.toNat + 8 + Open.argWindow) I.base.top := rfl

/-- The outgoing area lies below the edge buffer, and so below the spill
slots, the saves and the slots: `sp + outAreaOf` is at most the edge
buffer's end, `base - (edgeBase + 8 edgeCount)`. -/
theorem FrameOK.out_le {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) :
    a.sp + outAreaOf a.fn + ((Frame.ofFunc a.fn (E.al a.fn)).edgeBase + 8 * edgeCount a.fn) ≤ a.base := by
  have L := ofFunc_layout a.fn (E.al a.fn)
  have := L.outEnd
  have hsz : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hok.2.1]; rfl
  have hin := hok.2.2.2.2.1
  rw [hok.sp]; omega

/-- **A compiled call out's window lies in the stack**: the caller's
frame holds its outgoing area, below the top, so the window is not cut
short (`Open.envBound`'s `min`). -/
theorem envBound_pend {E : ECtx} {c : Mx.Act} {sv : Saved} {ra : BitVec 64} {dest : Open.Dest}
    {ctl : List Open.Ctl} (hok : FrameOK E c) (hco : callsOut c.fn = true) (hsp : sv.rsp.toNat + 8 = c.sp) :
    Open.envBound E.I (.ext sv ra dest :: ctl) = sv.rsp.toNat + 8 + Open.argWindow := by
  have hle := hok.out_le
  have hco' := outAreaOf_of_callsOut hco
  have hin := hok.2.2.2.2.1
  have htop := hok.2.2.2.2.2.1
  rw [envBound_ext, hsp, ← hco']
  exact Nat.min_eq_left (by omega)

/-- **The outgoing area is reserved** while the activation is suspended
at no variadic call (`a.vaOut = 0`; at one, the area's first `vaOut`
bytes are the callee's overflow area, `Mx.Act.inOut`, and not
reserved): no slot lies in `[sp, sp + outAreaOf)`, so its bytes are the
activation's own (`Mx.Act.reserved`). -/
theorem reserved_of_window {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) (h0 : a.vaOut = 0) {x : Nat}
    (h1 : a.sp ≤ x) (h2 : x < a.sp + outAreaOf a.fn) : a.reserved x = true := by
  have hle := hok.out_le
  have L := ofFunc_layout a.fn (E.al a.fn)
  have hsb := L.spillBase; have heb := L.edgeBase
  have hva : a.inVa x = false := hok.inVa_false (by omega)
  have hvo : a.inOut x = false := by unfold Mx.Act.inOut; rw [h0]; simp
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
  simp [h1, hxb, hns, hva, hvo, Mx.Act.inDyn, hok.dyn]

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

/-- **The pending calls read nothing of the argument window**: the
innermost pending call is of a function that may call out
(`Pend.pending`), so the pending calls and the frames below them read
memory only at `Open.envBound` and above. -/
theorem Pend.congr_window {E : ECtx} (hV : AlValid E) {M M' : DataMem} {stk : List Mx.Frame}
    {ctl : List Open.Ctl} (h : Pend E M stk ctl)
    (hM : ∀ y, Open.envBound E.I ctl ≤ y → byte M' y = byte M y) : Pend E M' stk ctl := by
  cases h with
  | nil => exact .nil
  | @pending c _ _ _ _ _ _ _ sv ra' dest hok hcs hra hsp hco hv0 hh hr =>
    have hco' := outAreaOf_of_callsOut hco
    have hc8 : c.sp ≤ c.base - 8 := sp_le_ra hok
    have hle := hok.out_le
    have L := ofFunc_layout c.fn (E.al c.fn)
    have := L.slotEnd; have := L.spillBase; have := L.edgeBase
    rw [envBound_pend hok hco hsp] at hM
    refine .pending hok hcs hra hsp hco hv0
      (actHomes_congr_window hV hok (fun y hy => hM y (by omega)) (fun _ _ => rfl) hh) ?_
    exact Rest.congr hV hr (fun y hy => hM y (by omega)) (callerView_congr
      (fun y hy => hM y (by have := hy.above_window hok; omega)) (fun _ _ _ => rfl))

/-- A direct call of an external-linkage symbol other than the function
itself makes the function one that may call out. -/
theorem callsOut_call {f : Mx.Func} {l : IR.Label} {b : Mx.Block} {k : Nat} {g : SymRef} {args : List Mx.Arg}
    {ret : Option (Bits × Bool × Option Mx.VReg)} (hb : f.block l = some b) (hk : b.body[k]? = some (.call g args ret))
    (hint : g.internal = false) (hne : g ≠ f.name) : callsOut f = true := by
  unfold callsOut
  rw [Bool.or_eq_true]
  refine .inl <| List.any_eq_true.2 ⟨(l, b), block_mem (bl := f.blocks) hb, List.any_eq_true.2 ⟨_, List.mem_of_getElem? hk, ?_⟩⟩
  simp [hint, hne]

/-- A direct call with more than six arguments (counting all classes),
of any function, gives the function its outgoing area (`callsOut`),
where it passes its INTEGER arguments past the sixth, if any; the
function need not call out. -/
theorem callsOut_many {f : Mx.Func} {l : IR.Label} {b : Mx.Block} {k : Nat} {g : SymRef} {args : List Mx.Arg}
    {ret : Option (Bits × Bool × Option Mx.VReg)} (hb : f.block l = some b) (hk : b.body[k]? = some (.call g args ret))
    (h6 : 6 < args.length) : callsOut f = true := by
  unfold callsOut
  rw [Bool.or_eq_true]
  refine .inl <| List.any_eq_true.2 ⟨(l, b), block_mem (bl := f.blocks) hb, List.any_eq_true.2 ⟨_, List.mem_of_getElem? hk, ?_⟩⟩
  simp [h6]

/-- An indirect call makes the function one that may call out. -/
theorem callsOut_callInd {f : Mx.Func} {l : IR.Label} {b : Mx.Block} {k : Nat} {g : Mx.VReg} {args : List Mx.Arg}
    {ret : Option (Bits × Bool × Option Mx.VReg)} (hb : f.block l = some b) (hk : b.body[k]? = some (.callInd g args ret)) :
    callsOut f = true := by
  unfold callsOut
  rw [Bool.or_eq_true]
  exact .inl <| List.any_eq_true.2 ⟨(l, b), block_mem (bl := f.blocks) hb, List.any_eq_true.2 ⟨_, List.mem_of_getElem? hk, rfl⟩⟩

/-- `WaitAgree` asks nothing of reserved bytes. -/
theorem WaitAgree.congr_reserved {E : ECtx} {R : Nat → Bool} {F : Nat → Prop} {M M' : DataMem} {m : Mx.FMem}
    (hA : WaitAgree E R F M m) (hM : ∀ x, R x = false → byte M' x = byte M x) : WaitAgree E R F M' m :=
  ⟨fun x hx => by rw [hM x hx]; exact hA x hx, hA.mapped⟩

/-- **The argument window is reserved**: at a pending call out of a
function that may call out, the window `[sp, sp + Open.argWindow)` lies
in the pending activation's raw reserved bytes (`Mx.stkReserved`).
With `WaitAgree.congr_reserved` the target's memory may change there,
the source's fixed, under a `WaitAgree` masked by `Mx.stkReserved`; the
wait state's `Match` uses `Mx.envReserved` instead. -/
theorem stkReserved_window {E : ECtx} {c : Mx.Act} {ret : Option (Bits × Bool × Option Mx.VReg)} {is : List Mx.Instr}
    {t : Mx.Term} {stk : List Mx.Frame} (hok : FrameOK E c) (hc : callsOut c.fn = true) (h0 : c.vaOut = 0) {x : Nat}
    (h1 : c.sp ≤ x) (h2 : x < c.sp + Open.argWindow) :
    Mx.stkReserved (.pending c ret is t :: stk) x = true := by
  have := reserved_of_window hok h0 h1 (by rw [outAreaOf_of_callsOut hc]; exact h2)
  simp [Mx.stkReserved, this]

end VerifiedCC.Proof.Emit
