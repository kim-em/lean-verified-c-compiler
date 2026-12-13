/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Placement
import VerifiedCC.Proof.Emit.SeqTerm

/-!
# The `instr` obligation of `EmitSim`

* **What the frames below read** (`Rest.congr`, `Pend.congr`): the frames
  and calls below an activation `a` read memory at `a.base - 8` and above
  only (the return address, then the callers' frames and the stack above
  the environment's calls in), and registers only through the
  callee-saved ones. Under `spillAll` no register is a home, so the save
  area is empty and `callerView` is the identity (`callerView_eq`), and
  homes do not depend on the registers (`homeIn_regs`).
* **An instruction at a body position** (`simAt_body_run`): from a
  matched state before the code of instruction `k`, the code of the
  instruction, placed (`Placed`), runs to the next body position; if
  every end state of its `SeqWp` matches the source's next state, the
  pair is `SimAt`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

/-! ## Homes and saved registers under `spillAll` -/

theorem usedSaved_spillAll (f : Mx.Func) : usedSaved f (spillAll f) = [] := by
  simp [usedSaved, spillAll]

theorem saves_spillAll (f : Mx.Func) : (Frame.ofFunc f (spillAll f)).saves = [] := by
  simp [Frame.ofFunc, usedSaved_spillAll]

theorem callerView_eq (a : Mx.Act) (ρ : Reg64 → BitVec 64) (M : DataMem) : callerView a ρ M = ρ := by
  funext r
  simp [callerView, fctx, saves_spillAll]

theorem homeIn_spill (a : Mx.Act) (ρ : Reg64 → BitVec 64) (M : DataMem) (sp : Nat) (v : Mx.VReg) (x : BitVec 64) :
    HomeIn (fctx a) ρ M sp v x ↔ load64 M (sp + (fctx a).fr.spillOff v.id) = some x := by
  simp [HomeIn, fctx, spillAll]

theorem homeIn_regs {a : Mx.Act} {ρ ρ' : Reg64 → BitVec 64} {M : DataMem} {sp : Nat} {v : Mx.VReg}
    {x : BitVec 64} (h : HomeIn (fctx a) ρ M sp v x) : HomeIn (fctx a) ρ' M sp v x := by
  rw [homeIn_spill] at h ⊢; exact h

/-- The bytes of a home are at or above the stack pointer. -/
theorem homeIn_mem {a : Mx.Act} {ρ : Reg64 → BitVec 64} {M M' : DataMem} {sp : Nat} {v : Mx.VReg}
    {x : BitVec 64} (hM : ∀ y, sp ≤ y → byte M' y = byte M y) (h : HomeIn (fctx a) ρ M sp v x) :
    HomeIn (fctx a) ρ M' sp v x := by
  rw [homeIn_spill] at h ⊢
  rw [load64_congr (m' := M) (fun i _ => hM _ (by omega))]; exact h

theorem actHomes_congr {a : Mx.Act} {ρ ρ' : Reg64 → BitVec 64} {M M' : DataMem}
    (hM : ∀ y, a.sp ≤ y → byte M' y = byte M y) (h : ActHomes a ρ M) : ActHomes a ρ' M' :=
  fun v hv => homeIn_regs (homeIn_mem hM (h v hv))

/-! ## What the frames below read -/

theorem frameBase_le (sp : Nat) : Bridge.Flat.frameBase sp ≤ sp := by
  unfold Bridge.Flat.frameBase; exact Nat.div_mul_le_self sp 16

theorem FrameOK.size8 {E : ECtx} {a : Mx.Act} (h : FrameOK E a) : 8 ≤ a.frame.size := by
  rw [h.2.1, frameOf_size]; exact size_ge8 _ _

theorem sp_le_ra {E : ECtx} {a : Mx.Act} (h : FrameOK E a) : a.sp ≤ a.base - 8 := by
  have := h.size8; unfold Mx.Act.sp; omega

theorem Rest.frameOK {E : ECtx} {M : DataMem} {a : Mx.Act} {ρ : Reg64 → BitVec 64} {stk : List Mx.Frame}
    {ctl : List Open.Ctl} (h : Rest E M a ρ stk ctl) : FrameOK E a := by
  cases h <;> assumption

theorem bound_ext (I : Open.Image) (g : _root_.Label) (sv : Saved) (ra : BitVec 64) (w : Option Nat)
    (ctl : List Open.Ctl) : Open.bound I (.ext g sv ra w :: ctl) = sv.rsp.toNat + 8 := rfl

mutual
/-- The frames below `a` read memory at `a.base - 8` and above, and the
callee-saved registers. -/
theorem Rest.congr {E : ECtx} {M M' : DataMem} {a : Mx.Act} {ρ ρ' : Reg64 → BitVec 64}
    {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Rest E M a ρ stk ctl) (hM : ∀ y, a.base - 8 ≤ y → byte M' y = byte M y)
    (hρ : ∀ r ∈ allocatable, ρ' r = ρ r) : Rest E M' a ρ' stk ctl := by
  cases h with
  | @internal _ _ c _ _ _ _ _ _ _ _ hok hra hcs hra' hb hh hr =>
    have hca : a.base ≤ c.sp := hb ▸ frameBase_le c.sp
    have hc8 : c.sp ≤ c.base - 8 := sp_le_ra hr.frameOK
    refine .internal hok ?_ hcs hra' hb (actHomes_congr (fun y hy => hM y (by omega)) hh) ?_
    · rw [load64_congr (m' := M) (fun i _ => hM _ (by omega))]; exact hra
    · rw [callerView_eq] at hr ⊢
      exact Rest.congr hr (fun y hy => hM y (by omega)) hρ
  | env hok hra hni hsv hsp hout hw hfr hbo hp =>
    refine .env hok ?_ hni (fun r hr => by rw [hρ r hr]; exact hsv r hr) hsp hout hw hfr hbo
      (Pend.congr hp (fun y hy => hM y (by rw [← hout] at hy; omega)))
    rw [load64_congr (m' := M) (fun i _ => hM _ (by omega))]; exact hra

/-- The pending calls and the frames below them read memory at the
bound of the boundary's calls and above. -/
theorem Pend.congr {E : ECtx} {M M' : DataMem} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Pend E M stk ctl) (hM : ∀ y, Open.bound E.I ctl ≤ y → byte M' y = byte M y) : Pend E M' stk ctl := by
  cases h with
  | nil => exact .nil
  | @pending c _ _ _ _ _ _ _ g sv ra' w' hok hcs hra hsp hw hh hr =>
    have hc8 : c.sp ≤ c.base - 8 := sp_le_ra hok
    rw [bound_ext] at hM
    refine .pending hok hcs hra hsp hw (actHomes_congr (fun y hy => hM y (by omega)) hh) ?_
    rw [callerView_eq] at hr ⊢
    exact Rest.congr hr (fun y hy => hM y (by omega)) (fun _ _ => rfl)
end

end VerifiedCC.Proof.Emit
