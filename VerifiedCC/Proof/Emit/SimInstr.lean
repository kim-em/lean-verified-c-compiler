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

/-! ## An instruction at a body position -/

theorem getElem?_of_drop {α : Type _} {xs : List α} {k : Nat} {x : α} {rest : List α}
    (h : xs.drop k = x :: rest) : xs[k]? = some x := by
  have : (xs.drop k)[0]? = some x := by rw [h]; rfl
  rwa [List.getElem?_drop, Nat.add_zero] at this

/-- **The code of an instruction at a body position runs to the next
one**: if every end state of its `SeqWp` (with no faults) matches the
source's next state, the matched pair is `SimAt`. -/
theorem simAt_body_run {E : ECtx} (hP : Placed E) {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem}
    {l : IR.Label} {b : Mx.Block} {k : Nat} {un : Mx.Unit} {fi : Nat}
    (hu : E.P[a.unit]? = some un) (hf : un.funcs[fi]? = some a.fn) (hfi : fidx E a = fi)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = i :: is)
    (hpc : s.pc = E.addr (E.pl.body a.unit (fidx E a) l k)) (henv : EnvForeign E.I ctl)
    (hne : ∃ c i', (sized ((ectxOf E a.unit fi a.fn).instr i))[0]? = some c ∧ c.directive = .instr i')
    {Q : MachineData → Prop}
    (hw : SeqWp E.I.base (fun _ => False) Q (E.addr (E.pl.body a.unit fi l k))
      (sized ((ectxOf E a.unit fi a.fn).instr i)) s.data)
    (hQ : ∀ d, Q d → ∃ s', Plus E.src (.run a (i :: is) term stk m) [] s' ∧
      Match E (.run ⟨d, E.addr (E.pl.body a.unit fi l (k + 1))⟩ ctl h) s') :
    SimAt E (.run s ctl h) (.run a (i :: is) term stk m) := by
  subst hfi
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv k
  rw [hdrop, List.flatMap_cons, List.append_assoc, List.append_assoc, sized_append] at hpl hrun
  have hpl1 := hpl.append.1
  have hrun1 := hrun.append.1
  have hk : b.body[k]? = some i := getElem?_of_drop hdrop
  have hend : E.pl.body a.unit (fidx E a) l k + (sized ((ectxOf E a.unit (fidx E a) a.fn).instr i)).length =
      E.pl.body a.unit (fidx E a) l (k + 1) := by
    rw [hP.body _ _ _ _ _ _ _ hu hf hb, hP.body _ _ _ _ _ _ _ hu hf hb, instrOff_succ _ _ _ _ _ _ hk, sized_length]
    simp [ectxOf]; omega
  refine Or.inr (ev_of_seqWp hP.good hpl1 hrun1 hne hpc hw fun t ht hq => ?_)
  obtain ⟨s', hs', hm⟩ := hQ t.data hq
  refine ⟨s', hs', ?_⟩
  have ht' : t = ⟨t.data, E.addr (E.pl.body a.unit (fidx E a) l (k + 1))⟩ := by
    cases t; simp only at ht ⊢; rw [ht, hend]; rfl
  rw [ht']; exact hm

/-! ## The state after an instruction that writes one register -/

/-- The activation's frame lies in the stack, below `2 ^ 64` (the
invariant `FrameOK` is to gain; until then a hypothesis). -/
def FrameIn (E : ECtx) (a : Mx.Act) : Prop :=
  E.I.base.stackLo ≤ a.sp ∧ a.frame.size ≤ a.base ∧ a.base ≤ E.I.base.top ∧ E.I.base.top ≤ 2 ^ 64

theorem vregs_of_block {f : Mx.Func} {l : IR.Label} {b : Mx.Block} (hb : f.block l = some b)
    {i : Mx.Instr} (hi : i ∈ b.body) {v : Mx.VReg} (hv : v ∈ i.vregs) : v ∈ f.vregs := by
  unfold Mx.Func.block at hb
  obtain ⟨lb, hlb, rfl⟩ := Option.map_eq_some_iff.mp hb
  have hm := List.mem_of_find?_eq_some hlb
  simp only [Mx.Func.vregs, List.mem_append, List.mem_flatMap, List.mem_map]
  exact .inr ⟨lb, hm, by simp only [Mx.Block.vregs, List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨i, hi, hv⟩)⟩

/-- The bytes of a spill slot of the activation are reserved. -/
theorem spill_reserved {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) (hin : FrameIn E a) {v : Mx.VReg}
    (hv : v ∈ a.fn.vregs) {x : Nat} (h1 : a.sp + (fctx a).fr.spillOff v.id ≤ x)
    (h2 : x < a.sp + (fctx a).fr.spillOff v.id + 8) : a.reserved x = true := by
  have hlt : v.id < (Frame.ofFunc a.fn (spillAll a.fn)).spills := spill_lt (a := spillAll a.fn) hv rfl
  have hin8 := spill_in (a := spillAll a.fn) hlt
  have hfr := hok.2.1
  have hsz : a.frame.size = (Frame.ofFunc a.fn (spillAll a.fn)).size := by rw [hfr]; rfl
  simp only [fctx, Frame.spillOff, Frame.rspOff] at h1 h2
  have hb := hin.2.1
  simp only [Mx.Act.reserved, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  unfold Mx.Act.sp at h1 h2 ⊢
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  simp only [Mx.Act.inSlot, List.any_eq_false]
  intro d _
  split
  · rename_i off hoff
    rw [hfr] at hoff
    have := spill_disjoint_slot (k := v.id) (a := spillAll a.fn) hoff
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_lt]
    intro hx; omega
  · simp

theorem Rest.withRegs {E : ECtx} {M : DataMem} {a : Mx.Act} {ρ : Reg64 → BitVec 64} {stk : List Mx.Frame}
    {ctl : List Open.Ctl} (r : Mx.Regs) (h : Rest E M a ρ stk ctl) : Rest E M { a with regs := r } ρ stk ctl := by
  cases h with
  | internal hok hra hcs hra' hb hh hr => exact .internal hok hra hcs hra' hb hh hr
  | env hok hra hni hsv hsp hout hw hfr hbo hp => exact .env hok hra hni hsv hsp hout hw hfr hbo hp

theorem not_mem_scratchRegs_of_allocatable {r : Reg64} (h : r ∈ allocatable) : r ∉ scratchRegs := by
  simp only [allocatable, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [scratchRegs]

/-- **The match after an instruction that writes `X` to `dst`** (and
memory only in `dst`'s spill slot): the next body position, with the
source's registers `a.regs.set dst X` and the same memory. -/
theorem match_after_dst {E : ECtx} {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap} {a : Mx.Act}
    {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem}
    {l : IR.Label} {b : Mx.Block} {k : Nat} {e : MachineData} {dst : Mx.VReg} {X : BitVec 64}
    (hdf : s.data.df = false)
    (hmem : MemAgree E h (fun x => a.reserved x || Mx.stkReserved stk x) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = i :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (hin : FrameIn E a) (hdst : dst ∈ a.fn.vregs)
    (hpost : InstrPost (fctx a) s.data e dst X) :
    Match E (.run ⟨e, E.addr (E.pl.body a.unit (fidx E a) l (k + 1))⟩ ctl h)
      (.run { a with regs := a.regs.set dst X } is term stk m) := by
  obtain ⟨hpc, hsp, hhomes, hrest⟩ := hbody
  have hok := hrest.frameOK
  have hsz : a.frame.size = (Frame.ofFunc a.fn (spillAll a.fn)).size := by rw [hok.2.1]; rfl
  have hfit : HomesFit (fctx a) (s.data.regs.get64 .rsp) a.fn.vregs := by
    refine homesFit_of_valid (spillAll_valid a.fn) ?_
    rw [hsp, ← hsz]; unfold Mx.Act.sp; have := hin.2.1; have := hin.2.2; omega
  have hrsp : e.regs.get64 .rsp = s.data.regs.get64 .rsp := hpost.rsp hfit.safe hdst
  -- the bytes `e` changed are in `dst`'s spill slot
  have hout : ∀ x, ¬ (a.sp + (fctx a).fr.spillOff dst.id ≤ x ∧ x < a.sp + (fctx a).fr.spillOff dst.id + 8) →
      byte e.dmem x = byte s.data.dmem x := by
    intro x hx
    refine hpost.byte_out hfit hdst x fun k hk => ?_
    have : k = dst.id := by simp [fctx, spillAll] at hk; exact hk.symm
    subst this; rw [hsp]; exact hx
  have hlt : dst.id < (Frame.ofFunc a.fn (spillAll a.fn)).spills := spill_lt (a := spillAll a.fn) hdst rfl
  have h8 := spill_below_ret (f := a.fn) (a := spillAll a.fn) dst.id
  have hin8 := spill_in (a := spillAll a.fn) hlt
  refine ⟨by rw [hpost.df]; exact hdf, fun x hx hpr => ?_, l, b, k + 1, hb, ?_, hterm, ?_, .inl ⟨rfl, ?_, ?_, ?_⟩⟩
  · rw [hout x ?_]
    · exact hmem x hx hpr
    · intro hxs
      have := spill_reserved hok hin hdst hxs.1 hxs.2
      simp only [Bool.or_eq_false_iff] at hx
      have h1 : a.reserved x = false := hx.1
      rw [h1] at this; exact Bool.false_ne_true this
  · rw [← List.drop_drop, hdrop]; rfl
  · have : (b.body.drop k).length = b.body.length - k := List.length_drop ..
    rw [hdrop] at this; simp at this; omega
  · show (e.regs.get64 .rsp).toNat = a.sp
    rw [hrsp, hsp]
  · intro v hv
    show HomeIn (fctx a) e.regs.get64 e.dmem a.sp v ((a.regs.set dst X) v)
    have hsp' : (e.regs.get64 .rsp).toNat = a.sp := by rw [hrsp, hsp]
    by_cases hvd : v = dst
    · subst hvd
      have := hpost.homeVal hfit hv
      rw [homeVal_iff, hsp'] at this
      simpa [Mx.Regs.set] using this
    · have hy : HomeVal (fctx a) s.data v (a.regs v) := by rw [homeVal_iff, hsp]; exact hhomes v hv
      have := hpost.homeVal_other hfit hdst hv hvd hy
      rw [homeVal_iff, hsp'] at this
      simpa [Mx.Regs.set, hvd] using this
  · rw [callerView_eq] at hrest ⊢
    refine (Rest.withRegs _ hrest).congr (fun y hy => hout y ?_) (fun r hr => ?_)
    · have hy' : a.base - 8 ≤ y := hy
      simp only [fctx, Frame.spillOff, Frame.rspOff]
      unfold Mx.Act.sp; have := hin.2.1; rw [hsz] at this ⊢; omega
    · exact hpost.regs_keep r (not_mem_scratchRegs_of_allocatable hr) (fun S hS => by simp [fctx, spillAll] at hS)

end VerifiedCC.Proof.Emit
