/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Placement
import VerifiedCC.Proof.Emit.SeqTerm
import VerifiedCC.Proof.Emit.SeqDiv

/-!
# The `instr` obligation of `EmitSim`

* **What the frames below read** (`Rest.congr`, `Pend.congr`): the frames
  and calls below an activation `a` read memory at `a.base - 8` and above
  only (the return address, then the callers' frames and the stack above
  the environment's calls in), and the callee-saved registers as the
  activation's epilogue would give them back (`callerView`: a register the
  frame saves is read from its save slot, `SaveByte`, the others from the
  machine). A step that keeps the bytes from `a.base - 8` up, the save
  slots, and the callee-saved registers the frame does not save keeps
  them (`Rest.step`); a home's value survives any step that keeps its
  register or its spill slot (`homeIn_congr`, `actHomes_congr`).
* **An instruction at a body position** (`simAt_body_run`): from a
  matched state before the code of instruction `k`, the code of the
  instruction, placed (`Placed`), runs to the next body position; if
  every end state of its `SeqWp` matches the source's next state, the
  pair is `SimAt`.
* **Instruction code is instructions only** (`allI_instr`, `allI_divCore`),
  so it spans executable code (`spans_of_instrs`).
* **One-register instructions** (`simAt_write`, `match_after_dst`), and
  the invariant between stores (`Inv`, `Inv.stored`, `Inv.regEffect`).
* **The instructions**: `simAt_straight` (`mov`, `movx`, `alu`, `shift`,
  `setcc` with register or immediate operands; `neg`, `not`),
  `simAt_lea` (defined address), `simAt_div`; together `simAt_instr_body`
  at body positions. Not covered: memory operands and `store` (the
  environment's private bytes, and stores into callers' slots, which
  `Rest.congr` does not allow), and the `EntryAt` and `ContAt` positions.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile
open scoped VerifiedCC.Backend.X64.Mx.FuncEq

/-! ## Homes and saved registers -/

theorem reg64_beq_iff (x y : Reg64) : (x == y) = true ↔ x = y := by
  cases x <;> cases y <;> decide

theorem saves_lookup_mem : ∀ {l : List (Reg64 × Nat)} {x : Reg64} {y : Nat}, l.lookup x = some y → (x, y) ∈ l
  | [], _, _, h => by cases h
  | (p, q) :: l, x, y, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hb
      cases h; rw [reg64_beq_iff] at hb; subst hb; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (saves_lookup_mem h)

theorem saves_lookup_isSome : ∀ {l : List (Reg64 × Nat)} {x : Reg64} {y : Nat}, (x, y) ∈ l → (l.lookup x).isSome
  | [], _, _, h => by cases h
  | (p, q) :: l, x, y, h => by
    simp only [List.lookup]
    split
    · rfl
    · rename_i hb
      rcases List.mem_cons.mp h with h | h
      · cases h; exact absurd ((reg64_beq_iff _ _).mpr rfl) (by simpa using hb)
      · exact saves_lookup_isSome h

theorem map_fst_zipIdx_pair {α : Type} (g : Nat → Nat) : ∀ (l : List α) (n : Nat),
    ((l.zipIdx n).map (fun x => (x.1, g x.2))).map Prod.fst = l
  | [], _ => rfl
  | x :: l, n => by simp only [List.zipIdx_cons, List.map_cons]; rw [map_fst_zipIdx_pair g l (n + 1)]

theorem saves_fst (f : Mx.Func) (al : Assignment) : (Frame.ofFunc f al).saves.map Prod.fst = usedSaved f al := by
  simp only [Frame.ofFunc]
  exact map_fst_zipIdx_pair (fun i => roundUp (vaEnd f (layoutSlots 8 f.slots).snd) 8 + 8 * (i + 1)) (usedSaved f al) 0

theorem usedSaved_nodup (f : Mx.Func) (al : Assignment) : (usedSaved f al).Nodup :=
  (show allocatable.Nodup by decide).sublist (List.filter_sublist)

theorem saves_allocatable {f : Mx.Func} {al : Assignment} {r : Reg64} {o : Nat}
    (h : (r, o) ∈ (Frame.ofFunc f al).saves) : r ∈ allocatable := by
  have : r ∈ (Frame.ofFunc f al).saves.map Prod.fst := List.mem_map.mpr ⟨_, h, rfl⟩
  rw [saves_fst] at this
  exact (List.mem_filter.mp this).1

theorem lookup_of_mem_nodup : ∀ {l : List (Reg64 × Nat)} {r : Reg64} {o : Nat}, (l.map Prod.fst).Nodup →
    (r, o) ∈ l → l.lookup r = some o
  | [], _, _, _, h => by cases h
  | (p, q) :: l, r, o, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.lookup]
    rcases List.mem_cons.mp h with h1 | h1
    · cases h1; simp [(reg64_beq_iff p p).mpr rfl]
    · have hne : (r == p) = false := by
        cases hb : (r == p)
        · rfl
        · rw [reg64_beq_iff] at hb
          exact absurd (hb ▸ List.mem_map.mpr ⟨(r, o), h1, rfl⟩ : p ∈ l.map Prod.fst) hnd.1
      simp only [hne]; exact lookup_of_mem_nodup hnd.2 h1

theorem saves_lookup {f : Mx.Func} {al : Assignment} {r : Reg64} {o : Nat}
    (h : (r, o) ∈ (Frame.ofFunc f al).saves) : (Frame.ofFunc f al).saves.lookup r = some o :=
  lookup_of_mem_nodup (by rw [saves_fst]; exact usedSaved_nodup f al) h

/-- What the caller sees in a saved register: its save slot. -/
theorem callerView_saved {E : ECtx} {a : Mx.Act} {ρ : Reg64 → BitVec 64} {M : DataMem} {r : Reg64} {o : Nat}
    (h : (r, o) ∈ (fctx E a).fr.saves) : callerView E a ρ M r = (load64 M (a.base - o)).getD 0 := by
  unfold callerView; rw [show (fctx E a).fr.saves.lookup r = some o from saves_lookup h]

/-- A register that is the home of a virtual register is saved by the
frame (`usedSaved`). -/
theorem saves_of_home {f : Mx.Func} {al : Assignment} (hV : al.Valid f) {v : Mx.VReg} (hv : v ∈ f.vregs)
    {S : Reg64} (hS : al.loc v = .reg S) : ((Frame.ofFunc f al).saves.lookup S).isSome := by
  have hu : S ∈ usedSaved f al := by
    unfold usedSaved
    refine List.mem_filter.mpr ⟨hV.regs v hv S hS, List.any_eq_true.mpr ⟨v, hv, by simp [hS]⟩⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hu
  refine saves_lookup_isSome (y := Frame.saveBase f + 8 * (i + 1)) ?_
  simp only [Frame.ofFunc, List.mem_map]
  exact ⟨(S, i), List.mem_zipIdx_iff_getElem?.mpr hi, rfl⟩

/-- The byte `y` is in a save slot of the activation's frame. -/
def SaveByte (E : ECtx) (a : Mx.Act) (y : Nat) : Prop :=
  ∃ r o, (r, o) ∈ (fctx E a).fr.saves ∧ a.base - o ≤ y ∧ y < a.base - o + 8

/-- The save slots lie in the frame, below the return address. -/
theorem SaveByte.range {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) {y : Nat} (h : SaveByte E a y) :
    a.sp ≤ y ∧ y < a.base - 8 := by
  obtain ⟨r, o, ho, h1, h2⟩ := h
  have hs := save_at ho
  have hb := save_below_ret ho
  have L := ofFunc_layout a.fn (E.al a.fn)
  have := L.edgeEnd; rw [L.edgeBase] at this
  have hsz : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hok.2.1]; rfl
  have hin := hok.2.2.2.2.1
  simp only [hok.sp]; omega

/-- A save slot is apart from every spill slot. -/
theorem SaveByte.not_spill {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) {y : Nat} (h : SaveByte E a y) {k : Nat}
    (hk : k < (fctx E a).fr.spills) :
    ¬ (a.sp + (fctx E a).fr.spillOff k ≤ y ∧ y < a.sp + (fctx E a).fr.spillOff k + 8) := by
  obtain ⟨r, o, ho, h1, h2⟩ := h
  have hd := spill_disjoint_save (k := k) ho
  have hs := save_at ho
  have hsz : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hok.2.1]; rfl
  have hin := hok.2.2.2.2.1
  have L := ofFunc_layout a.fn (E.al a.fn)
  have := L.edgeEnd; rw [L.edgeBase] at this
  have := spill_in (a := E.al a.fn) hk
  simp only [hok.sp]; simp only [fctx, Frame.spillOff, Frame.rspOff] at hd hs ⊢
  omega

/-- Below the save area's start, no byte is in the register save area
(varargs-defs 1a-ii: it lies past the slots, before the saves). -/
theorem FrameOK.inVa_false {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) {x : Nat}
    (hx : x < a.base - Frame.saveBase a.fn) : a.inVa x = false := by
  unfold Mx.Act.inVa
  rw [hok.2.1]
  show (a.fn.va.isSome && match (Frame.ofFunc a.fn (E.al a.fn)).va with
    | some r => decide (a.base - r ≤ x ∧ x < a.base - r + C.vaRegSaveSize)
    | none => false) = false
  cases hv : (Frame.ofFunc a.fn (E.al a.fn)).va with
  | none => simp
  | some r =>
    have := (va_at hv).2.2.1
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_and, Nat.not_lt]
    exact .inr fun h => absurd h (by omega)

/-- The activation's stack pointer is 16-byte aligned. -/
theorem FrameOK.sp_mod16 {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) : a.sp % 16 = 0 := by
  have hsz : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hok.2.1]; rfl
  have h16 := size_mod16 a.fn (E.al a.fn)
  have hb := hok.2.2.1.1
  have hin := hok.2.2.2.2.1
  simp only [hok.sp]; omega

/-- The return address's bytes are in no register save area. -/
theorem FrameOK.inVa_false_top {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) {x : Nat}
    (hx : a.base - 8 ≤ x) : a.inVa x = false := by
  unfold Mx.Act.inVa
  rw [hok.2.1]
  show (a.fn.va.isSome && match (Frame.ofFunc a.fn (E.al a.fn)).va with
    | some r => decide (a.base - r ≤ x ∧ x < a.base - r + C.vaRegSaveSize)
    | none => false) = false
  cases hv : (Frame.ofFunc a.fn (E.al a.fn)).va with
  | none => simp
  | some r =>
    have := va_ge hv
    have := (va_at hv).2.2.1
    have L := ofFunc_layout a.fn (E.al a.fn)
    have := L.spillBase; have := L.edgeBase; have := L.edgeEnd
    have hsz : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hok.2.1]; rfl
    have hin := hok.2.2.2.2.1
    have h176 : C.vaRegSaveSize = 176 := rfl
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_and, Nat.not_lt]
    exact .inr fun _ => by omega

/-- Past the outgoing area, no byte is in the overflow area of the
variadic call the activation may be suspended at (it lies in the area,
`FrameOK`). -/
theorem FrameOK.inOut_false {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) {x : Nat}
    (hx : a.sp + outAreaOf a.fn ≤ x) : a.inOut x = false := by
  have hf : Bridge.Flat.frameBase a.sp = a.sp := by
    have := hok.sp_mod16; unfold Bridge.Flat.frameBase; omega
  have := hok.2.2.1.2
  unfold Mx.Act.inOut
  rw [hf]; simp only [decide_eq_false_iff_not, not_and, Nat.not_lt]; omega

/-- A save slot is reserved (not in a slot of the frame). -/
theorem SaveByte.reserved {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) {y : Nat} (h : SaveByte E a y) :
    a.reserved y = true := by
  have hr := h.range hok
  obtain ⟨r, o, ho, h1, h2⟩ := h
  have hs := save_at ho
  have hva : a.inVa y = false := hok.inVa_false (by
    have := save_at ho; have := hok.2.2.2.2.1
    have hsz : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hok.2.1]; rfl
    have L := ofFunc_layout a.fn (E.al a.fn)
    have := L.edgeEnd; rw [L.edgeBase] at this
    omega)
  have hvo : a.inOut y = false := hok.inOut_false (by
    have := save_at ho; have := hok.2.2.2.2.1
    have hsz : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hok.2.1]; rfl
    have L := ofFunc_layout a.fn (E.al a.fn)
    have := L.outEnd; rw [L.edgeBase] at this
    simp only [hok.sp]; omega)
  simp only [Mx.Act.reserved, Mx.Act.inDyn, hok.dyn, List.any_nil, Bool.not_false, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', hva, hvo, and_true]
  refine ⟨⟨hr.1, by omega⟩, ?_⟩
  simp only [Mx.Act.inSlot, List.any_eq_false]
  intro d _
  split
  · rename_i off hoff
    rw [hok.2.1] at hoff
    obtain ⟨sd, -, h8, hle, -⟩ := slotOff_at hoff
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_lt]
    intro hx
    have hb := hok.2.2.2.2.1
    have hsz : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hok.2.1]; rfl
    have L := ofFunc_layout a.fn (E.al a.fn)
    have := L.edgeEnd; rw [L.edgeBase] at this
    omega
  · simp

/-- **What the caller sees is kept** when the save slots' bytes are, and
every callee-saved register the frame does not save. -/
theorem callerView_congr {E : ECtx} {a : Mx.Act} {ρ ρ' : Reg64 → BitVec 64} {M M' : DataMem}
    (hM : ∀ y, SaveByte E a y → byte M' y = byte M y)
    (hρ : ∀ r ∈ allocatable, (fctx E a).fr.saves.lookup r = none → ρ' r = ρ r) :
    ∀ r ∈ allocatable, callerView E a ρ' M' r = callerView E a ρ M r := by
  intro r hr
  unfold callerView
  cases h : (fctx E a).fr.saves.lookup r with
  | none => exact hρ r hr h
  | some o =>
    simp only []
    rw [load64_congr (m' := M) (fun i hi => hM _ ⟨r, o, saves_lookup_mem h, by omega, by omega⟩)]

theorem homeIn_congr {c : FCtx} {ρ ρ' : Reg64 → BitVec 64} {M M' : DataMem} {sp : Nat} {v : Mx.VReg}
    {x : BitVec 64} (hρ : ∀ S, c.a.loc v = .reg S → ρ' S = ρ S)
    (hM : ∀ k, c.a.loc v = .spill k → ∀ i < 8, byte M' (sp + c.fr.spillOff k + i) = byte M (sp + c.fr.spillOff k + i))
    (h : HomeIn c ρ M sp v x) : HomeIn c ρ' M' sp v x := by
  unfold HomeIn at h ⊢
  cases hl : c.a.loc v with
  | reg S => rw [hl] at h; simp only []; rw [hρ S hl]; exact h
  | spill k =>
    rw [hl] at h; simp only []
    rw [load64_congr (m' := M) (hM k hl)]; exact h

/-- The homes of a valid assignment are read through the callee-saved
registers and the bytes at or above the stack pointer. -/
theorem actHomes_congr {E : ECtx} {a : Mx.Act} {ρ ρ' : Reg64 → BitVec 64} {M M' : DataMem}
    (hV : (E.al a.fn).Valid a.fn) (hM : ∀ y, a.sp ≤ y → byte M' y = byte M y)
    (hρ : ∀ r ∈ allocatable, ρ' r = ρ r) (h : ActHomes E a ρ M) : ActHomes E a ρ' M' :=
  fun v hv => homeIn_congr (fun S hS => hρ S (hV.regs v hv S hS)) (fun k _ i _ => hM _ (by omega)) (h v hv)

/-! ## What the frames below read -/

theorem frameBase_le (sp : Nat) : Bridge.Flat.frameBase sp ≤ sp := by
  unfold Bridge.Flat.frameBase; exact Nat.div_mul_le_self sp 16

theorem FrameOK.size8 {E : ECtx} {a : Mx.Act} (h : FrameOK E a) : 8 ≤ a.frame.size := by
  rw [h.2.1, frameOf_size]; exact size_ge8 _ _

theorem sp_le_ra {E : ECtx} {a : Mx.Act} (h : FrameOK E a) : a.sp ≤ a.base - 8 := by
  have := h.size8; rw [h.sp]; omega

theorem Rest.frameOK {E : ECtx} {M : DataMem} {a : Mx.Act} {ρ : Reg64 → BitVec 64} {stk : List Mx.Frame}
    {ctl : List Open.Ctl} (h : Rest E M a ρ stk ctl) : FrameOK E a := by
  cases h <;> assumption

theorem bound_ext (I : Open.Image) (sv : Saved) (ra : BitVec 64) (dest : Open.Dest)
    (ctl : List Open.Ctl) : Open.bound I (.ext sv ra dest :: ctl) = sv.rsp.toNat + 8 := rfl

/-- The saves of a caller `c` of `a` (`a.base = frameBase c.sp`) are at
`a.base` or above. -/
theorem SaveByte.above {E : ECtx} {a c : Mx.Act} (hok : FrameOK E c) (hb : a.base = Bridge.Flat.frameBase c.sp)
    {y : Nat} (h : SaveByte E c y) : a.base - 8 ≤ y := by
  have := h.range hok; have := frameBase_le c.sp; omega

mutual
/-- The frames below `a` read memory at `a.base - 8` and above, and the
callee-saved registers. -/
theorem Rest.congr {E : ECtx} (hV : AlValid E) {M M' : DataMem} {a : Mx.Act} {ρ ρ' : Reg64 → BitVec 64}
    {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Rest E M a ρ stk ctl) (hM : ∀ y, a.base - 8 ≤ y → byte M' y = byte M y)
    (hρ : ∀ r ∈ allocatable, ρ' r = ρ r) : Rest E M' a ρ' stk ctl := by
  cases h with
  | @internal _ _ c _ _ _ _ _ _ _ _ hok hra hcs hra' hb hh hr =>
    have hca : a.base ≤ c.sp := hb ▸ frameBase_le c.sp
    have hc8 : c.sp ≤ c.base - 8 := sp_le_ra hr.frameOK
    refine .internal hok ?_ hcs hra' hb (actHomes_congr (hV.of hr.frameOK) (fun y hy => hM y (by omega)) hρ hh) ?_
    · rw [load64_congr (m' := M) (fun i _ => hM _ (by omega))]; exact hra
    · refine Rest.congr hV hr (fun y hy => hM y (by omega)) (callerView_congr
        (fun y hy => hM y (hy.above hr.frameOK hb)) (fun r hr' _ => hρ r hr'))
  | env hok hra hni hsv hsp hout hfr hbo hp =>
    refine .env hok ?_ hni (fun r hr => by rw [hρ r hr]; exact hsv r hr) hsp hout hfr hbo
      (Pend.congr hV hp (fun y hy => hM y (by rw [← hout] at hy; omega)))
    rw [load64_congr (m' := M) (fun i _ => hM _ (by omega))]; exact hra

/-- The pending calls and the frames below them read memory at the
bound of the boundary's calls and above. -/
theorem Pend.congr {E : ECtx} (hV : AlValid E) {M M' : DataMem} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Pend E M stk ctl) (hM : ∀ y, Open.bound E.I ctl ≤ y → byte M' y = byte M y) : Pend E M' stk ctl := by
  cases h with
  | nil => exact .nil
  | @pending c _ _ _ _ _ _ _ sv ra' dest hok hcs hra hsp hco hv0 hh hr =>
    have hc8 : c.sp ≤ c.base - 8 := sp_le_ra hok
    rw [bound_ext] at hM
    refine .pending hok hcs hra hsp hco hv0 (actHomes_congr (hV.of hok) (fun y hy => hM y (by omega)) (fun _ _ => rfl) hh) ?_
    exact Rest.congr hV hr (fun y hy => hM y (by omega)) (callerView_congr
      (fun y hy => hM y (by have := hy.range hok; omega)) (fun _ _ _ => rfl))
end

/-- **The frames below an activation, after a step of its code** that
changes no memory at its return address or above, nor its save slots, and
no callee-saved register it does not save. -/
theorem Rest.step {E : ECtx} (hV : AlValid E) {M M' : DataMem} {a : Mx.Act} {ρ ρ' : Reg64 → BitVec 64}
    {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Rest E M a (callerView E a ρ M) stk ctl) (hM : ∀ y, a.base - 8 ≤ y → byte M' y = byte M y)
    (hS : ∀ y, SaveByte E a y → byte M' y = byte M y)
    (hρ : ∀ r ∈ allocatable, (fctx E a).fr.saves.lookup r = none → ρ' r = ρ r) :
    Rest E M' a (callerView E a ρ' M') stk ctl :=
  h.congr hV hM (callerView_congr hS hρ)

/-! ## An instruction at a body position -/

theorem getElem?_of_drop {α : Type _} {xs : List α} {k : Nat} {x : α} {rest : List α}
    (h : xs.drop k = x :: rest) : xs[k]? = some x := by
  have : (xs.drop k)[0]? = some x := by rw [h]; rfl
  rwa [List.getElem?_drop, Nat.add_zero] at this

/-- **The code of an instruction at a body position runs to the next
one**: if every end state of its `SeqWpA` (with no faults, every
access avoiding the volatile ranges) matches the source's next state,
the matched pair is `SimAt`. -/
theorem simAt_body_run {E : ECtx} (hP : Placed E) {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem}
    {l : IR.Label} {b : Mx.Block} {k : Nat} {un : Mx.Unit} {fi : Nat}
    (hu : E.P[a.unit]? = some un) (hf : un.funcs[fi]? = some a.fn) (hfi : fidx E a = fi)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = i :: is)
    (hpc : s.pc = E.addr (E.pl.body a.unit (fidx E a) l k)) (henv : EnvForeign E.I ctl) (hv : i.isVol = false)
    (hne : ∃ c i', (sized ((ectxOf E a.unit fi a.fn).instr i))[0]? = some c ∧ c.directive = .instr i')
    {Q : MachineData → Prop}
    (hw : SeqWpA E.I.base (fun _ => False) (SpanAvoid E.X.volRanges) Q (E.addr (E.pl.body a.unit fi l k))
      (sized ((ectxOf E a.unit fi a.fn).instr i)) s.data)
    (hQ : ∀ d, Q d → ∃ s', Plus E.src (.run a (i :: is) term stk m) [] s' ∧
      Match E (.run ⟨d, E.addr (E.pl.body a.unit fi l (k + 1))⟩ ctl h) s') :
    SimAt E (.run s ctl h) (.run a (i :: is) term stk m) := by
  subst hfi
  have hnl : (ectxOf E a.unit (fidx E a) a.fn).instr i ≠ [] := by
    intro he; obtain ⟨_, _, hc, -⟩ := hne; rw [he] at hc; cases hc
  have hv : i.atPos = false := atPos_false hv (isLoop_of_instr_ne hnl)
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv k
  rw [hdrop, bodyFrom_cons_of _ hv, List.append_assoc, List.append_assoc, sized_append] at hpl hrun
  have hpl1 := hpl.append.1
  have hrun1 := hrun.append.1
  have hk : b.body[k]? = some i := getElem?_of_drop hdrop
  have hend : E.pl.body a.unit (fidx E a) l k + (sized ((ectxOf E a.unit (fidx E a) a.fn).instr i)).length =
      E.pl.body a.unit (fidx E a) l (k + 1) := by
    rw [hP.body _ _ _ _ _ _ _ hu hf hb, hP.body _ _ _ _ _ _ _ hu hf hb, instrOff_succ _ _ _ _ _ _ _ hk, sized_length,
      instrAt_of hv]
    simp [ectxOf]; omega
  refine Or.inr (ev_of_seqWpA (fun h => ECtx.quiet h) hP.good hpl1 hrun1 hne hpc hw fun t ht hq => ?_)
  obtain ⟨s', hs', hm⟩ := hQ t.data hq
  refine ⟨s', hs', ?_⟩
  have ht' : t = ⟨t.data, E.addr (E.pl.body a.unit (fidx E a) l (k + 1))⟩ := by
    cases t; simp only at ht ⊢; rw [ht, hend]; rfl
  rw [ht']; exact hm

/-! ## The state after an instruction that writes one register -/

theorem FrameOK.frameIn {E : ECtx} {a : Mx.Act} (h : FrameOK E a) : FrameIn E a := h.2.2.2

theorem vregs_of_block {f : Mx.Func} {l : IR.Label} {b : Mx.Block} (hb : f.block l = some b)
    {i : Mx.Instr} (hi : i ∈ b.body) {v : Mx.VReg} (hv : v ∈ i.vregs) : v ∈ f.vregs := by
  unfold Mx.Func.block at hb
  obtain ⟨lb, hlb, rfl⟩ := Option.map_eq_some_iff.mp hb
  have hm := List.mem_of_find?_eq_some hlb
  simp only [Mx.Func.vregs, List.mem_append, List.mem_flatMap, List.mem_map]
  exact .inr ⟨lb, hm, by simp only [Mx.Block.vregs, List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨i, hi, hv⟩)⟩

/-- The bytes of a spill slot of the activation are reserved. -/
theorem spill_reserved {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) (hin : FrameIn E a) {v : Mx.VReg}
    (hv : v ∈ a.fn.vregs) {k : Nat} (hk : (E.al a.fn).loc v = .spill k) {x : Nat}
    (h1 : a.sp + (fctx E a).fr.spillOff k ≤ x) (h2 : x < a.sp + (fctx E a).fr.spillOff k + 8) :
    a.reserved x = true := by
  have hlt : k < (Frame.ofFunc a.fn (E.al a.fn)).spills := spill_lt hv hk
  have hin8 := spill_in (a := E.al a.fn) hlt
  have hfr := hok.2.1
  have hsz : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hfr]; rfl
  simp only [fctx, Frame.spillOff, Frame.rspOff] at h1 h2
  have hb := hin.2.1
  have L := ofFunc_layout a.fn (E.al a.fn)
  have hva : a.inVa x = false := hok.inVa_false (by
    have := L.edgeEnd; have := L.edgeBase; have := L.spillBase
    simp only [hok.sp] at h1 h2; omega)
  have hvo : a.inOut x = false := hok.inOut_false (by
    have := L.outEnd; rw [L.edgeBase] at this
    simp only [hok.sp] at h1 h2 ⊢; omega)
  simp only [Mx.Act.reserved, Mx.Act.inDyn, hok.dyn, List.any_nil, Bool.not_false, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', hva, hvo, and_true]
  simp only [hok.sp] at h1 h2 ⊢
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  simp only [Mx.Act.inSlot, List.any_eq_false]
  intro d _
  split
  · rename_i off hoff
    rw [hfr] at hoff
    have := spill_disjoint_slot (k := k) (a := E.al a.fn) hoff
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_lt]
    intro hx; omega
  · simp

/-- The bytes of a spill slot of the activation are below its return
address, and apart from its saves. -/
theorem spill_below {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) {v : Mx.VReg}
    (hv : v ∈ a.fn.vregs) {k : Nat} (hk : (E.al a.fn).loc v = .spill k) {x : Nat}
    (h1 : a.sp + (fctx E a).fr.spillOff k ≤ x) (h2 : x < a.sp + (fctx E a).fr.spillOff k + 8) :
    x < a.base - 8 ∧ ¬ SaveByte E a x := by
  have hlt : k < (Frame.ofFunc a.fn (E.al a.fn)).spills := spill_lt hv hk
  have hin8 := spill_in (a := E.al a.fn) hlt
  have h8 := spill_below_ret (f := a.fn) (a := E.al a.fn) k
  have hsz : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hok.2.1]; rfl
  have hb := hok.2.2.2.2.1
  refine ⟨?_, fun hs => hs.not_spill hok hlt ⟨h1, h2⟩⟩
  simp only [fctx, Frame.spillOff, Frame.rspOff] at h1 h2
  simp only [hok.sp] at h1 h2; omega

/-- A home register of the activation's function is saved by its frame. -/
theorem saved_of_home {E : ECtx} (hV : AlValid E) {a : Mx.Act} (hok : FrameOK E a) {v : Mx.VReg}
    (hv : v ∈ a.fn.vregs) {S : Reg64} (hS : (E.al a.fn).loc v = .reg S) :
    (fctx E a).fr.saves.lookup S ≠ none := by
  have := saves_of_home (hV.of hok) hv hS
  intro h; simp only [fctx] at h; rw [h] at this; cases this

theorem Rest.withRegs {E : ECtx} {M : DataMem} {a : Mx.Act} {ρ : Reg64 → BitVec 64} {stk : List Mx.Frame}
    {ctl : List Open.Ctl} (r : Mx.Regs) (h : Rest E M a ρ stk ctl) : Rest E M { a with regs := r } ρ stk ctl := by
  cases h with
  | internal hok hra hcs hra' hb hh hr => exact .internal hok hra hcs hra' hb hh hr
  | env hok hra hni hsv hsp hout hfr hbo hp => exact .env hok hra hni hsv hsp hout hfr hbo hp

theorem Rest.withRegsHeap {E : ECtx} {M : DataMem} {a : Mx.Act} {ρ : Reg64 → BitVec 64} {stk : List Mx.Frame}
    {ctl : List Open.Ctl} (r : Mx.Regs) (hp : Bridge.Flat.Heap) (h : Rest E M a ρ stk ctl) :
    Rest E M { a with regs := r, heap := hp } ρ stk ctl := by
  cases h with
  | internal hok hra hcs hra' hb hh hr => exact .internal hok hra hcs hra' hb hh hr
  | env hok hra hni hsv hsp hout hfr hbo hp => exact .env hok hra hni hsv hsp hout hfr hbo hp

/-- A returned-to activation's frame: no call of it is suspended any more
(`Mx.Step.retInt` clears `vaOut`). -/
theorem FrameOK.withVa0 {E : ECtx} {a : Mx.Act} (r : Mx.Regs) (hp : Bridge.Flat.Heap) (hok : FrameOK E a) :
    FrameOK E { a with regs := r, heap := hp, vaOut := 0 } :=
  ⟨hok.1, hok.2.1, ⟨hok.2.2.1.1, Nat.zero_le _, hok.2.2.1.2.2⟩, hok.2.2.2⟩

theorem Rest.withRegsHeapVa0 {E : ECtx} {M : DataMem} {a : Mx.Act} {ρ : Reg64 → BitVec 64} {stk : List Mx.Frame}
    {ctl : List Open.Ctl} (r : Mx.Regs) (hp : Bridge.Flat.Heap) (h : Rest E M a ρ stk ctl) :
    Rest E M { a with regs := r, heap := hp, vaOut := 0 } ρ stk ctl := by
  cases h with
  | internal hok hra hcs hra' hb hh hr => exact .internal (hok.withVa0 r hp) hra hcs hra' hb hh hr
  | env hok hra hni hsv hsp hout hfr hbo hp' => exact .env (hok.withVa0 r hp) hra hni hsv hsp hout hfr hbo hp'

theorem FrameOK.withVa {E : ECtx} {a : Mx.Act} {n : Nat} (hok : FrameOK E a) (hn : n ≤ outAreaOf a.fn) :
    FrameOK E { a with vaOut := n } :=
  ⟨hok.1, hok.2.1, ⟨hok.2.2.1.1, hn, hok.2.2.1.2.2⟩, hok.2.2.2⟩

theorem Rest.withVa {E : ECtx} {M : DataMem} {a : Mx.Act} {ρ : Reg64 → BitVec 64} {stk : List Mx.Frame}
    {ctl : List Open.Ctl} {n : Nat} (hn : n ≤ outAreaOf a.fn) (h : Rest E M a ρ stk ctl) :
    Rest E M { a with vaOut := n } ρ stk ctl := by
  cases h with
  | internal hok hra hcs hra' hb hh hr => exact .internal (hok.withVa hn) hra hcs hra' hb hh hr
  | env hok hra hni hsv hsp hout hfr hbo hp' => exact .env (hok.withVa hn) hra hni hsv hsp hout hfr hbo hp'

/-- Clearing `vaOut` only adds reserved bytes. -/
theorem Mx.Act.reserved_va0 {a : Mx.Act} (r : Mx.Regs) (hp : Bridge.Flat.Heap) {x : Nat}
    (h : a.reserved x = true) : ({ a with regs := r, heap := hp, vaOut := 0 } : Mx.Act).reserved x = true := by
  unfold Mx.Act.reserved at h ⊢
  have hvo : ({ a with regs := r, heap := hp, vaOut := 0 } : Mx.Act).inOut x = false := by
    unfold Mx.Act.inOut; simp
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, h.1.2⟩, hvo⟩

theorem not_mem_scratchRegs_of_allocatable {r : Reg64} (h : r ∈ allocatable) : r ∉ scratchRegs := by
  simp only [allocatable, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [scratchRegs]

/-- **The match after an instruction that writes `X` to `dst`** (and
memory only in `dst`'s spill slot): the next body position, with the
source's registers `a.regs.set dst X` and the same memory. -/
theorem match_after_dst {E : ECtx} (hV : AlValid E) {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem}
    {l : IR.Label} {b : Mx.Block} {k : Nat} {e : MachineData} {dst : Mx.VReg} {X : BitVec 64}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = i :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (hin : FrameIn E a) (hdst : dst ∈ a.fn.vregs)
    (hpost : InstrPost (fctx E a) s.data e dst X) :
    Match E (.run ⟨e, E.addr (E.pl.body a.unit (fidx E a) l (k + 1))⟩ ctl h)
      (.run { a with regs := a.regs.set dst X } is term stk m) := by
  obtain ⟨hpc, hsp, hhomes, hrest⟩ := hbody
  have hok := hrest.frameOK
  have hsz : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hok.2.1]; rfl
  have hfit : HomesFit (fctx E a) (s.data.regs.get64 .rsp) a.fn.vregs := by
    refine homesFit_of_valid (hV.of hok) ?_
    rw [hsp, ← hsz]; simp only [hok.sp]; have := hin.2.1; have := hin.2.2; omega
  have hrsp : e.regs.get64 .rsp = s.data.regs.get64 .rsp := hpost.rsp hfit.safe hdst
  -- the bytes `e` changed are in `dst`'s spill slot
  have hout : ∀ x, (∀ j, (E.al a.fn).loc dst = .spill j →
      ¬ (a.sp + (fctx E a).fr.spillOff j ≤ x ∧ x < a.sp + (fctx E a).fr.spillOff j + 8)) →
      byte e.dmem x = byte s.data.dmem x := by
    intro x hx
    refine hpost.byte_out hfit hdst x fun j hj => ?_
    rw [hsp]; exact hx j hj
  refine ⟨hhp.regs _, by rw [hpost.df]; exact hdf, hmem.mono fun x hx => ?_, l, b, k + 1, hb, ?_, hterm, ?_, .inl ⟨rfl, ?_, ?_, ?_⟩⟩
  · rw [hout x ?_]
    · exact hmem x hx
    · intro j hj hxs
      have := spill_reserved hok hin hdst hj hxs.1 hxs.2
      have h1 : a.reserved x = false := hhp.res_false hx
      rw [h1] at this; exact Bool.false_ne_true this
  · rw [← List.drop_drop, hdrop]; rfl
  · have : (b.body.drop k).length = b.body.length - k := List.length_drop ..
    rw [hdrop] at this; simp at this; omega
  · show (e.regs.get64 .rsp).toNat = a.sp
    rw [hrsp, hsp]
  · intro v hv
    show HomeIn (fctx E a) e.regs.get64 e.dmem a.sp v ((a.regs.set dst X) v)
    have hsp' : (e.regs.get64 .rsp).toNat = a.sp := by rw [hrsp, hsp]
    by_cases hvd : v = dst
    · subst hvd
      have := hpost.homeVal hfit hv
      rw [homeVal_iff, hsp'] at this
      simpa [Mx.Regs.set] using this
    · have hy : HomeVal (fctx E a) s.data v (a.regs v) := by rw [homeVal_iff, hsp]; exact hhomes v hv
      have := hpost.homeVal_other hfit hdst hv hvd hy
      rw [homeVal_iff, hsp'] at this
      simpa [Mx.Regs.set, hvd] using this
  · refine (Rest.withRegs (a.regs.set dst X) hrest).step hV (fun y hy => hout y fun j hj hys => ?_)
      (fun y hy => hout y fun j hj hys => (spill_below hok hdst hj hys.1 hys.2).2 hy) (fun r hr hn => ?_)
    · have := (spill_below hok hdst hj hys.1 hys.2).1; have hy' : a.base - 8 ≤ y := hy; omega
    · exact hpost.regs_keep r (not_mem_scratchRegs_of_allocatable hr)
        (fun S hS e' => saved_of_home hV hok hdst hS (e' ▸ hn))

/-! ## Instruction code is instructions only -/

/-- Every directive of `code` is an instruction. -/
def AllI (code : Code) : Prop := ∀ d ∈ code, ∃ i, d = .instr i

theorem AllI.nil : AllI [] := fun _ h => absurd h List.not_mem_nil
theorem AllI.append {a b : Code} (ha : AllI a) (hb : AllI b) : AllI (a ++ b) := fun d hd =>
  (List.mem_append.mp hd).elim (ha d) (hb d)
theorem AllI.one {w : Width} (op : Operation w) : AllI [i64 op] := fun d hd => by
  simp only [List.mem_singleton] at hd; exact ⟨_, hd⟩
theorem AllI.sse (op : AvxOperation .W128) : AllI [Backend.X64.isse op] := fun d hd => by
  simp only [List.mem_singleton] at hd; exact ⟨_, hd⟩
/-- A move into or out of a vector register, when `fl`. -/
theorem AllI.ite (fl : Bool) (op : AvxOperation .W128) : AllI (if fl then [Backend.X64.isse op] else []) := by
  cases fl
  · exact AllI.nil
  · exact AllI.sse op
theorem AllI.two {w w' : Width} (op : Operation w) (op' : Operation w') : AllI [i64 op, i64 op'] := fun d hd => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> exact ⟨_, rfl⟩

def isInstrB : Directive → Bool
  | .instr _ => true
  | _ => false
theorem AllI.of_all {code : Code} (h : code.all isInstrB = true) : AllI code := by
  intro d hd
  have := List.all_eq_true.mp h d hd
  cases d <;> simp_all [isInstrB]
theorem allI_ldImm (R : Reg64) (v : BitVec 64) : AllI (ldImm R v) := by
  unfold ldImm; split
  · exact AllI.two _ _
  · exact AllI.one _
theorem allI_ldRsp (R : Reg64) (n : Nat) : AllI (ldRsp R n) := by
  unfold ldRsp; split
  · exact AllI.one _
  · exact (allI_ldImm _ _).append (AllI.one _)
theorem allI_stRsp (n : Nat) (R : Reg64) : AllI (stRsp n R) := by
  unfold stRsp; split
  · exact AllI.one _
  · exact (allI_ldImm _ _).append (AllI.one _)
theorem allI_stRspX (n : Nat) (x : RegMm) : AllI (stRspX n x) := by
  unfold stRspX; split
  · exact AllI.sse _
  · exact (allI_ldImm _ _).append (AllI.sse _)
theorem allI_leaRsp (R : Reg64) (n : Nat) : AllI (leaRsp R n) := by
  unfold leaRsp; split
  · exact AllI.one _
  · exact (allI_ldImm _ _).append (AllI.one _)
theorem allI_ldV (c : FCtx) (R : Reg64) (v : Mx.VReg) : AllI (c.ldV R v) := by
  unfold FCtx.ldV; split
  · exact AllI.one _
  · exact allI_ldRsp _ _
theorem allI_stV (c : FCtx) (v : Mx.VReg) (R : Reg64) : AllI (c.stV v R) := by
  unfold FCtx.stV; split
  · exact AllI.one _
  · exact allI_stRsp _ _
theorem allI_zext (w : Bits) (R : Reg64) : AllI (zext w R) := by
  cases w
  all_goals first | exact AllI.one _ | exact AllI.nil
theorem allI_loadAt (w : Bits) (R : Reg64) : AllI (loadAt w R) := by
  cases w <;> exact AllI.one _
theorem allI_storeAt (w : Bits) : AllI (storeAt w) := by
  cases w <;> exact AllI.one _
theorem allI_sextRax (w : Bits) : AllI (sextRax w) := by
  cases w
  all_goals first | exact AllI.one _ | exact AllI.nil
theorem allI_zextSmall (w : Bits) : AllI (aluCore.zextSmall w) := by
  unfold aluCore.zextSmall; split
  all_goals first | exact AllI.one _ | exact AllI.nil | exact allI_zext _ _
theorem allI_aluCore (op : Mx.Alu) (w : Bits) : AllI (aluCore op w) := by
  unfold aluCore
  split
  all_goals first
    | exact (AllI.one _).append (allI_zext _ _)
    | exact (AllI.one _).append (allI_zextSmall _)
    | skip
theorem allI_shiftCore (op : Mx.ShiftOp) (w : Bits) : AllI (shiftCore op w) := by
  unfold shiftCore
  cases op <;> exact (AllI.one _).append (allI_zextSmall _)
theorem allI_addr (c : SCtx) (a : Mx.Addr) : AllI (c.addr a) := by
  unfold SCtx.addr
  refine (AllI.append ?_ ?_).append ?_
  · split
    · exact allI_ldV _ _ _
    · exact allI_leaRsp _ _
    · exact AllI.one _
    · exact allI_leaRsp _ _
    · exact allI_leaRsp _ _
  · split
    · exact (allI_ldV _ _ _).append (AllI.one _)
    · exact AllI.nil
  · split
    · exact AllI.nil
    · split
      · exact AllI.one _
      · exact (allI_ldImm _ _).append (AllI.one _)
theorem allI_ldOp (c : SCtx) (w : Bits) (R : Reg64) (o : Mx.Opnd) : AllI (c.ldOp w R o) := by
  cases o
  · exact allI_ldV _ _ _
  · exact allI_ldImm _ _
  · exact (allI_addr _ _).append (allI_loadAt _ _)

/-- The code of every instruction other than calls and division is
instructions only. -/
theorem allI_instr (c : SCtx) (i : Mx.Instr) (hc : ∀ f args ret, i ≠ .call f args ret)
    (hci : ∀ g args ret, i ≠ .callInd g args ret) (hd : ∀ sg w q r x y, i ≠ .div sg w q r x y) :
    AllI (c.instr i) := by
  cases i with
  | mov => exact ((allI_ldOp _ _ _ _).append (allI_zext _ _)).append (allI_stV _ _ _)
  | store => exact ((allI_ldOp _ _ _ _).append (allI_addr _ _)).append (allI_storeAt _)
  | movx e =>
    refine ((allI_ldOp _ _ _ _).append ?_).append (allI_stV _ _ _)
    cases e
    · exact allI_zext _ _
    · exact allI_sextRax _
  | lea => exact (allI_addr _ _).append (allI_stV _ _ _)
  | alu => exact (((allI_ldOp _ _ _ _).append (allI_ldV _ _ _)).append (allI_aluCore _ _)).append (allI_stV _ _ _)
  | neg => exact (((allI_ldV _ _ _).append (AllI.one _)).append (allI_zextSmall _)).append (allI_stV _ _ _)
  | not => exact (((allI_ldV _ _ _).append (AllI.one _)).append (allI_zextSmall _)).append (allI_stV _ _ _)
  | div => exact absurd rfl (hd _ _ _ _ _ _)
  | shift => exact (((allI_ldOp _ _ _ _).append (allI_ldV _ _ _)).append (allI_shiftCore _ _)).append (allI_stV _ _ _)
  | setcc => exact (((((allI_ldOp _ _ _ _).append (allI_ldV _ _ _)).append (AllI.one _)).append (AllI.one _)).append
      (allI_zext _ _)).append (allI_stV _ _ _)
  | call => exact absurd rfl (hc _ _ _)
  | callInd => exact absurd rfl (hci _ _ _)
  | vload => exact ((allI_ldOp _ _ _ _).append (allI_zext _ _)).append (allI_stV _ _ _)
  | vstore => exact ((allI_ldOp _ _ _ _).append (allI_addr _ _)).append (allI_storeAt _)
  | dynAlloc | alloca | release => exact AllI.nil
  | aload => exact ((allI_ldOp _ _ _ _).append (allI_zext _ _)).append (allI_stV _ _ _)
  | astore w o => exact ((allI_ldV _ _ _).append (allI_addr _ _)).append (AllI.of_all (by cases w <;> cases o <;> rfl))
  | axchg w =>
    exact ((((allI_ldV _ _ _).append (allI_addr _ _)).append (AllI.of_all (by cases w <;> rfl))).append
      (allI_zext _ _)).append (allI_stV _ _ _)
  | axadd sub w =>
    exact ((((allI_ldV _ _ _).append (allI_addr _ _)).append (AllI.of_all (by cases sub <;> cases w <;> rfl))).append
      (allI_zext _ _)).append (allI_stV _ _ _)
  | alock op w => exact ((allI_ldV _ _ _).append (allI_addr _ _)).append (AllI.of_all (by cases op <;> cases w <;> rfl))
  | aloop => exact AllI.of_all rfl
  | afence => exact AllI.of_all rfl
  | fbin f op =>
    exact (((allI_ldV _ _ _).append (allI_ldV _ _ _)).append (AllI.of_all (by cases f <;> cases op <;> rfl))).append
      (allI_stV _ _ _)
  | fneg => exact ((allI_ldV _ _ _).append ((allI_ldImm _ _).append (allI_aluCore _ _))).append (allI_stV _ _ _)
  | fcvt f f' =>
    exact ((allI_ldV _ _ _).append (AllI.of_all (by cases f <;> cases f' <;> rfl))).append (allI_stV _ _ _)
  | itof w sg f =>
    exact ((allI_ldV _ _ _).append (AllI.of_all (by cases w <;> cases sg <;> cases f <;> rfl))).append
      (allI_stV _ _ _)
  | ftoi f w sg =>
    exact ((allI_ldV _ _ _).append (AllI.of_all (by cases f <;> cases w <;> cases sg <;> decide))).append
      (allI_stV _ _ _)
  | fsetcc f op =>
    exact (((allI_ldV _ _ _).append (allI_ldV _ _ _)).append (AllI.of_all (by cases f <;> cases op <;> rfl))).append
      (allI_stV _ _ _)
  | ftest f =>
    exact (((allI_ldImm _ _).append (allI_ldV _ _ _)).append (AllI.of_all (by cases f <;> rfl))).append
      (allI_stV _ _ _)

/-! ## A straight-line instruction at a body position -/

theorem spans_of_instrs {I : Open.Image} {ctl : List Open.Ctl} (hG : ExeGood I.base) {code : List (Kraken.Sized Directive)}
    {j : Nat} (hP : PlacedAt I.base j code) (hR : ORunnable I ctl j code)
    (hi : ∀ c ∈ code, ∃ i, c.directive = .instr i) : Spans I.base (I.base.exe.addrOf j) code := by
  refine spans_of_placed code j hP hR fun c hc => ?_
  obtain ⟨m, hm, hcm⟩ := List.getElem_of_mem hc
  have hprog := hP m hm
  rw [List.getElem?_eq_getElem hm, hcm] at hprog
  obtain ⟨i, hi⟩ := hi c hc
  exact hG.instrSized c (List.mem_of_getElem? hprog) i hi

theorem sized_allI {code : Code} (h : AllI code) : ∀ c ∈ sized code, ∃ i, c.directive = .instr i := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  exact h d hd

theorem fidx_spec {E : ECtx} {a : Mx.Act} {un : Mx.Unit} (hu : E.P[a.unit]? = some un) (hm : a.fn ∈ un.funcs) :
    un.funcs[fidx E a]? = some a.fn := by
  have hlt := List.idxOf_lt_length_of_mem hm
  have : fidx E a = un.funcs.idxOf a.fn := by simp [fidx, hu]
  rw [this, List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]

/-- At a body position, every virtual register's home holds its value. -/
theorem homeVal_of_body {E : ECtx} {s : MachineState} {a : Mx.Act} {l : IR.Label} {k : Nat}
    {stk : List Mx.Frame} {ctl : List Open.Ctl} (hbody : BodyAt E s a l k stk ctl) {v : Mx.VReg}
    (hv : v ∈ a.fn.vregs) : HomeVal (fctx E a) s.data v (a.regs v) := by
  rw [homeVal_iff, hbody.2.1]; exact hbody.2.2.1 v hv

/-- At a body position, every virtual register's home is writable. -/
theorem homeWritable_of_body {E : ECtx} (hP : Placed E) {s : MachineState} {a : Mx.Act} {l : IR.Label}
    {k : Nat} {stk : List Mx.Frame} {ctl : List Open.Ctl} (hbody : BodyAt E s a l k stk ctl)
    (hin : FrameIn E a) {v : Mx.VReg} (hv : v ∈ a.fn.vregs) : HomeWritable (fctx E a) E.I.base s.data v := by
  intro j hj
  have hok := hbody.2.2.2.frameOK
  rw [hbody.2.1]
  refine ⟨?_, fun x h1 h2 => ?_⟩
  · have hh := hbody.2.2.1 v hv
    unfold HomeIn at hh; rw [hj] at hh; simp only [] at hh
    rw [load64_cat8] at hh
    cases hr : readBytes (byte s.data.dmem) (a.sp + (fctx E a).fr.spillOff j) 8 with
    | none => rw [hr] at hh; exact absurd hh (by simp)
    | some _ => rfl
  · have hres := spill_reserved hok hin hv hj h1 h2
    simp only [Mx.Act.reserved, Bool.and_eq_true, decide_eq_true_eq] at hres
    exact hP.stackRW x (by have := hin.1; omega) (by have := hin.2.2.1; omega)

/-- A spill slot of the activation, with `rsp` at its frame, lies in the
stack, so every access of it avoids the volatile ranges. -/
theorem homeAv_at {E : ECtx} (hP : Placed E) {a : Mx.Act} (hok : FrameOK E a) (hin : FrameIn E a)
    {d : MachineData} (hsp : (d.regs.get64 .rsp).toNat = a.sp) {v : Mx.VReg} (hv : v ∈ a.fn.vregs) :
    HomeAv (fctx E a) (SpanAvoid E.X.volRanges) d v := by
  intro j hj acc h1 h2
  rw [hsp] at h1 h2
  have hres := spill_reserved hok hin hv hj (x := a.sp + (fctx E a).fr.spillOff j + 7) (by omega) (by omega)
  simp only [Mx.Act.reserved, Bool.and_eq_true, decide_eq_true_eq] at hres
  exact hP.spanAvoid_stack (by have := hin.1; omega) (by have := hin.2.2.1; omega)

/-- At a body position, every access of a home avoids the volatile ranges. -/
theorem homeAv_of_body {E : ECtx} (hP : Placed E) {s : MachineState} {a : Mx.Act} {l : IR.Label}
    {k : Nat} {stk : List Mx.Frame} {ctl : List Open.Ctl} (hbody : BodyAt E s a l k stk ctl)
    (hin : FrameIn E a) {v : Mx.VReg} (hv : v ∈ a.fn.vregs) : HomeAv (fctx E a) (SpanAvoid E.X.volRanges) s.data v :=
  homeAv_at hP hbody.2.2.2.frameOK hin hbody.2.1 hv

/-- Every access of `n` bytes from `lo`, all in the stack, avoids the
volatile ranges. -/
theorem natAv_stack {E : ECtx} (hP : Placed E) {lo n : Nat} (hlo : E.I.base.stackLo ≤ lo)
    (hhi : lo + n ≤ E.I.base.top) : NatAv (SpanAvoid E.X.volRanges) lo n :=
  fun _ h1 h2 => hP.spanAvoid_stack (by omega) (by omega)

/-- **A straight-line instruction writing one register, at a body
position**: if the source's step sets `dst` to `X` (memory unchanged) and
the instruction's code, wherever it is placed, ends in `InstrPost` of `X`,
the pair is `SimAt`. -/
theorem simAt_write {E : ECtx} (hP : Placed E) {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem}
    {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = i :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (hin : FrameIn E a) (henv : EnvForeign E.I ctl)
    (hall : AllI ((ectxOf E a.unit (fidx E a) a.fn).instr i))
    (hne : (ectxOf E a.unit (fidx E a) a.fn).instr i ≠ [])
    {dst : Mx.VReg} {X : BitVec 64} (hdst : dst ∈ i.vregs)
    (hexec : Mx.exec E.P E.FL (Mx.accReserved E.FL a stk) a m i = .ok (a.regs.set dst X, m))
    (hw : ∀ Q : MachineData → Prop,
      Spans E.I.base (E.addr (E.pl.body a.unit (fidx E a) l k)) (sized ((ectxOf E a.unit (fidx E a) a.fn).instr i)) →
      (∀ e, InstrPost (fctx E a) s.data e dst X → Q e) →
      SeqWpA E.I.base (fun _ => False) (SpanAvoid E.X.volRanges) Q (E.addr (E.pl.body a.unit (fidx E a) l k))
        (sized ((ectxOf E a.unit (fidx E a) a.fn).instr i)) s.data)
    (hna : Mx.atomHit E.FL a stk i = false := by rfl) :
    SimAt E (.run s ctl h) (.run a (i :: is) term stk m) := by
  have hok := hbody.2.2.2.frameOK
  obtain ⟨un, hu, hmf⟩ := hok.1
  have hf := fidx_spec hu hmf
  have hib : i ∈ b.body := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
  have hdst' : dst ∈ a.fn.vregs := vregs_of_block hb hib hdst
  -- the spans of the code
  have hv : i.isVol = false := isVol_of_exec hexec
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv k
  rw [hdrop, bodyFrom_cons_of _ (atPos_false hv (isLoop_of_instr_ne hne)), List.append_assoc, List.append_assoc, sized_append] at hpl hrun
  have hS := spans_of_instrs hP.good hpl.append.1 hrun.append.1 (sized_allI hall)
  have hne' : ∃ c i', (sized ((ectxOf E a.unit (fidx E a) a.fn).instr i))[0]? = some c ∧ c.directive = .instr i' := by
    obtain ⟨d, ds, hds⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨i', hi'⟩ := hall d (by rw [hds]; exact List.mem_cons_self ..)
    exact ⟨⟨d, dirSize d⟩, i', by rw [hds]; rfl, hi'⟩
  rcases exec_ord E.P E.FL a stk m i with hwr | heq
  · exact .inl ⟨.wrong, Star.step (l := none) (Mx.Step.execWrong hna hwr) (Star.refl _), Or.inl trivial⟩
  refine simAt_body_run hP hu hf rfl hb hdrop hbody.1 henv hv hne'
    (hw (fun e => InstrPost (fctx E a) s.data e dst X) hS fun _ h => h) fun e he => ?_
  refine ⟨_, Plus.step (l := none) (Mx.Step.exec (by rw [heq]; exact hexec) hna) (Star.refl _), ?_⟩
  exact match_after_dst hP.valid hhp hdf hmem hb hdrop hterm hbody hin hdst' he

/-! ## The straight-line instructions -/

/-- The value of a register or immediate operand. -/
def opv (a : Mx.Act) : Mx.Opnd → BitVec 64
  | .reg r => a.regs r
  | .imm v => v
  | .mem _ => 0

/-- Not a memory operand. -/
def NoMem : Mx.Opnd → Prop
  | .mem _ => False
  | _ => True

/-- A register or immediate operand makes no memory access. -/
theorem opMemAv_noMem {c : SCtx} {I : Image} {Av : DataAccess → Prop} {s : MachineData} {w : Bits}
    {o : Mx.Opnd} (h : NoMem o) : OpMemAv c I Av s w o := by
  cases o with
  | mem _ => exact h.elim
  | _ => trivial

/-- The instructions this file simulates: the straight-line ones other
than `div`, `lea` and `store`, with register or immediate operands. -/
def Straight : Mx.Instr → Prop
  | .mov _ _ o | .movx _ _ _ o => NoMem o
  | .alu _ _ _ _ o | .shift _ _ _ _ o | .setcc _ _ _ _ o => NoMem o
  | .neg .. | .not .. => True
  | _ => False

theorem readOp_noMem (P : List Mx.Unit) (FL : Bridge.FlatLayout) (R : Nat → Bool) (a : Mx.Act) (m : Mx.FMem)
    (w : Bits) {o : Mx.Opnd} (ho : NoMem o) : Mx.readOp FL R a m w o = .ok (opv a o) := by
  cases o with
  | reg => rfl
  | imm => rfl
  | mem => exact absurd ho id

theorem opVal_of_body {E : ECtx} {s : MachineState} {a : Mx.Act} {l : IR.Label} {k : Nat}
    {stk : List Mx.Frame} {ctl : List Open.Ctl} (hbody : BodyAt E s a l k stk ctl) (c : SCtx)
    (hc : c.toFCtx = fctx E a) (w : Bits) {o : Mx.Opnd} (ho : NoMem o) (hv : ∀ v ∈ o.vregs, v ∈ a.fn.vregs) :
    OpVal c E.I.base s.data w o (opv a o) := by
  cases o with
  | reg r => show HomeVal c.toFCtx s.data r (a.regs r); rw [hc]; exact homeVal_of_body hbody (hv r (by simp [Mx.Opnd.vregs]))
  | imm => rfl
  | mem => exact absurd ho id

theorem stV_ne_nil (c : FCtx) (v : Mx.VReg) (R : Reg64) : c.stV v R ≠ [] := by
  unfold FCtx.stV; split
  · simp
  · unfold stRsp; split <;> simp

/-- The instructions of `simAt_straight`: `mov`, `movx`, `alu`, `shift`,
`setcc`, `neg`, `not`, and `aload` (`mov` from memory). -/
def StraightK : Mx.Instr → Prop
  | .mov .. | .movx .. | .alu .. | .shift .. | .setcc .. | .neg .. | .not .. | .aload .. => True
  | _ => False

/-- The operand a `StraightK` instruction reads, with its width. -/
def opndOf : Mx.Instr → Bits × Mx.Opnd
  | .mov w _ o | .movx _ w _ o | .alu _ w _ _ o | .setcc w _ _ _ o => (w, o)
  | .shift _ _ _ _ o => (.b8, o)
  | .aload w _ a => (w, .mem a)
  | _ => (.b64, .imm 0)

/-- **The straight-line instructions at a body position** (`StraightK`),
whose operand the source reads as `v` (`hrd`) and the code loads as `v`
(`hov`): the matched pair is `SimAt`. -/
theorem simAt_straight {E : ECtx} (hP : Placed E) {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem}
    {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = i :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (hin : FrameIn E a) (henv : EnvForeign E.I ctl)
    (hi : StraightK i) {v : BitVec 64}
    (hrd : Mx.readOp E.FL (Mx.accReserved E.FL a stk) a m (opndOf i).1 (opndOf i).2 = .ok v)
    (hov : OpVal (ectxOf E a.unit (fidx E a) a.fn) E.I.base s.data (opndOf i).1 (opndOf i).2 v)
    (hma : OpMemAv (ectxOf E a.unit (fidx E a) a.fn) E.I.base (SpanAvoid E.X.volRanges) s.data
      (opndOf i).1 (opndOf i).2) (hna : Mx.atomHit E.FL a stk i = false) :
    SimAt E (.run s ctl h) (.run a (i :: is) term stk m) := by
  have hib : i ∈ b.body := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
  have hvs : ∀ v ∈ i.vregs, v ∈ a.fn.vregs := fun v hv => vregs_of_block hb hib hv
  have hsafe : HomesSafe (E.al a.fn) a.fn.vregs := Assignment.Valid.homesSafe (hP.valid.of hbody.2.2.2.frameOK)
  have hall : AllI ((ectxOf E a.unit (fidx E a) a.fn).instr i) :=
    allI_instr _ i (fun f args ret he => by subst he; exact hi) (fun g args ret he => by subst he; exact hi)
      (fun sg w q r x y he => by subst he; exact hi)
  have hne : (ectxOf E a.unit (fidx E a) a.fn).instr i ≠ [] := by
    cases i <;> first | exact absurd hi id | exact List.append_ne_nil_of_right_ne_nil _ (stV_ne_nil _ _ _)
  have hW := fun {v} (hv : v ∈ a.fn.vregs) => homeWritable_of_body hP hbody hin hv
  have hV := fun {v} (hv : v ∈ a.fn.vregs) => homeVal_of_body hbody hv
  have hA := fun v (hv : v ∈ i.vregs) => homeAv_of_body hP hbody hin (hvs v hv)
  cases i with
  | mov w dst o =>
    refine simAt_write hP hhp hdf hmem hb hdrop hterm hbody hin henv hall hne (dst := dst)
      (X := Val.zext w v) (by simp [Mx.Instr.vregs]) ?_ fun Q hS hQ => ?_
    · simp only [opndOf] at hrd; simp only [Mx.exec, hrd]; rw [mov_mx_of writeWZext w (a.regs dst)]; rfl
    · exact instr_mov hS hsafe hvs hov
        (hW (hvs dst (by simp [Mx.Instr.vregs]))) hA hma hQ
  | movx e w dst o =>
    refine simAt_write hP hhp hdf hmem hb hdrop hterm hbody hin henv hall hne (dst := dst)
      (X := extVal e w v) (by simp [Mx.Instr.vregs]) ?_ fun Q hS hQ => ?_
    · simp only [opndOf] at hrd; simp only [Mx.exec, hrd]; rw [extVal_mx]; rfl
    · exact instr_movx hS hsafe hvs hov
        (hW (hvs dst (by simp [Mx.Instr.vregs]))) hA hma hQ
  | alu op w dst x o =>
    refine simAt_write hP hhp hdf hmem hb hdrop hterm hbody hin henv hall hne (dst := dst)
      (X := Val.aluW op w (a.regs x) v) (by simp [Mx.Instr.vregs]) ?_ fun Q hS hQ => ?_
    · simp only [opndOf] at hrd; simp only [Mx.exec, hrd]; rw [alu_mx_of writeWZext op w (a.regs dst)]; rfl
    · exact instr_alu hS hsafe hvs (hV (hvs x (by simp [Mx.Instr.vregs])))
        hov
        (hW (hvs dst (by simp [Mx.Instr.vregs]))) hA hma hQ
  | shift op w dst x o =>
    refine simAt_write hP hhp hdf hmem hb hdrop hterm hbody hin henv hall hne (dst := dst)
      (X := Val.shiftW op w (a.regs x) v) (by simp [Mx.Instr.vregs]) ?_ fun Q hS hQ => ?_
    · simp only [opndOf] at hrd; simp only [Mx.exec, hrd]; rw [shift_mx_of writeWZext op w (a.regs dst)]; rfl
    · exact instr_shift hS hsafe hvs (hV (hvs x (by simp [Mx.Instr.vregs])))
        hov
        (hW (hvs dst (by simp [Mx.Instr.vregs]))) hA hma hQ
  | setcc w cc dst x o =>
    refine simAt_write hP hhp hdf hmem hb hdrop hterm hbody hin henv hall hne (dst := dst)
      (X := if Val.cond cc w (a.regs x) v then 1 else 0) (by simp [Mx.Instr.vregs]) ?_
      fun Q hS hQ => ?_
    · simp only [opndOf] at hrd; simp only [Mx.exec, hrd]; rw [setcc_mx cc w (a.regs dst)]; rfl
    · exact instr_setcc hS hsafe hvs (hV (hvs x (by simp [Mx.Instr.vregs])))
        hov
        (hW (hvs dst (by simp [Mx.Instr.vregs]))) hA hma hQ
  | neg w dst x =>
    refine simAt_write hP hhp hdf hmem hb hdrop hterm hbody hin henv hall hne (dst := dst)
      (X := Val.negW w (a.regs x)) (by simp [Mx.Instr.vregs]) ?_ fun Q hS hQ => ?_
    · simp only [Mx.exec]; rw [neg_mx_of writeWZext w (a.regs dst)]; rfl
    · exact instr_neg hS (hV (hvs x (by simp [Mx.Instr.vregs]))) (hW (hvs dst (by simp [Mx.Instr.vregs]))) hA hQ
  | not w dst x =>
    refine simAt_write hP hhp hdf hmem hb hdrop hterm hbody hin henv hall hne (dst := dst)
      (X := Val.notW w (a.regs x)) (by simp [Mx.Instr.vregs]) ?_ fun Q hS hQ => ?_
    · simp only [Mx.exec]; rw [not_mx_of writeWZext w (a.regs dst)]; rfl
    · exact instr_not hS (hV (hvs x (by simp [Mx.Instr.vregs]))) (hW (hvs dst (by simp [Mx.Instr.vregs]))) hA hQ
  -- An atomic load is `mov`'s code and meaning, from memory.
  | aload w dst x =>
    refine simAt_write hP hhp hdf hmem hb hdrop hterm hbody hin henv hall hne (dst := dst)
      (X := Val.zext w v) (by simp [Mx.Instr.vregs]) ?_ (fun Q hS hQ => ?_) hna
    · simp only [opndOf] at hrd; simp only [Mx.exec, hrd]; rw [mov_mx_of writeWZext w (a.regs dst)]; rfl
    · exact instr_mov (o := .mem x) hS hsafe hvs hov
        (hW (hvs dst (by simp [Mx.Instr.vregs]))) hA hma hQ
  | _ => exact absurd hi id

/-! ## `lea` -/

theorem scale_bytes (sc : Mx.Scale) : BitVec.ofNat 64 (scaleW sc).bytes = BitVec.ofNat 64 sc.n := by
  cases sc <;> rfl

/-- At a body position, an address the source computes is the address
the code computes. -/
theorem addrVal_of_body {E : ECtx} (hP : Placed E) {s : MachineState} {a : Mx.Act} {l : IR.Label} {k : Nat}
    {stk : List Mx.Frame} {ctl : List Open.Ctl} (hbody : BodyAt E s a l k stk ctl) (hin : FrameIn E a)
    {x : Mx.Addr} (hv : ∀ v ∈ x.vregs, v ∈ a.fn.vregs) {p : Nat} (hp : Mx.addrOf E.FL a x = some p) :
    AddrVal (ectxOf E a.unit (fidx E a) a.fn) E.I.base s.data x (BitVec.ofNat 64 p) := by
  unfold Mx.addrOf at hp
  obtain ⟨bv, hbv, rfl⟩ := Option.map_eq_some_iff.mp hp
  refine ⟨bv, match x.index with | none => 0 | some (r, sc) => a.regs r * BitVec.ofNat 64 sc.n, ?_, ?_, ?_⟩
  · cases hx : x.base with
    | reg r =>
      rw [hx] at hbv; simp only [Mx.baseVal, Option.some.injEq] at hbv; subst hbv
      exact homeVal_of_body hbody (hv r (by simp [Mx.Addr.vregs, hx]))
    | slot sl =>
      rw [hx] at hbv
      simp only [Mx.baseVal] at hbv
      obtain ⟨off, hoff, rfl⟩ := Option.map_eq_some_iff.mp hbv
      have hok := hbody.2.2.2.frameOK
      rw [hok.2.1] at hoff
      obtain ⟨sd, -, -, hle, -⟩ := slotOff_at hoff
      have hlk : (Frame.ofFunc a.fn (E.al a.fn)).slots.lookup sl = some off := hoff
      have hsz : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hok.2.1]; rfl
      have hsb : Frame.saveBase a.fn ≤ (Frame.ofFunc a.fn (E.al a.fn)).size := by
        have L := ofFunc_layout a.fn (E.al a.fn)
        have := L.spillBase; have := L.edgeBase; have := L.edgeEnd; omega
      show BitVec.ofNat 64 (a.base - off) = s.data.regs.get64 .rsp +
        BitVec.ofNat 64 ((Frame.ofFunc a.fn (E.al a.fn)).rspOff
          (((Frame.ofFunc a.fn (E.al a.fn)).slots.lookup sl).getD 0))
      rw [hlk, Option.getD_some, Frame.rspOff]
      have hrsp : s.data.regs.get64 .rsp = BitVec.ofNat 64 a.sp := by
        rw [← hbody.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [hrsp, ← BitVec.ofNat_add]
      congr 1
      simp only [hok.sp]; have := hin.2.1; omega
    | regSave =>
      rw [hx] at hbv
      simp only [Mx.baseVal] at hbv
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hbv
      have hok := hbody.2.2.2.frameOK
      rw [hok.2.1] at hr
      have hr' : (Frame.ofFunc a.fn (E.al a.fn)).va = some r := hr
      have hle : r ≤ Frame.saveBase a.fn := (va_at hr').2.2.1
      have hsb : Frame.saveBase a.fn ≤ (Frame.ofFunc a.fn (E.al a.fn)).size := by
        have L := ofFunc_layout a.fn (E.al a.fn)
        have := L.spillBase; have := L.edgeBase; have := L.edgeEnd; omega
      have hsz : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hok.2.1]; rfl
      show BitVec.ofNat 64 (a.base - r) = s.data.regs.get64 .rsp +
        BitVec.ofNat 64 ((Frame.ofFunc a.fn (E.al a.fn)).rspOff ((Frame.ofFunc a.fn (E.al a.fn)).va.getD 0))
      rw [hr', Option.getD_some, Frame.rspOff]
      have hrsp : s.data.regs.get64 .rsp = BitVec.ofNat 64 a.sp := by
        rw [← hbody.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [hrsp, ← BitVec.ofNat_add]
      congr 1
      simp only [hok.sp]; have := hin.2.1; omega
    | inArgs =>
      rw [hx] at hbv
      simp only [Mx.baseVal, Option.some.injEq] at hbv
      subst hbv
      have hok := hbody.2.2.2.frameOK
      have hsz : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hok.2.1]; rfl
      show BitVec.ofNat 64 a.base = s.data.regs.get64 .rsp +
        BitVec.ofNat 64 ((Frame.ofFunc a.fn (E.al a.fn)).rspOff 0)
      rw [Frame.rspOff]
      have hrsp : s.data.regs.get64 .rsp = BitVec.ofNat 64 a.sp := by
        rw [← hbody.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [hrsp, ← BitVec.ofNat_add]
      congr 1
      simp only [hok.sp]; have := hin.2.1; omega
    | sym g =>
      rw [hx] at hbv
      simp only [Mx.baseVal] at hbv
      obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp hbv
      obtain ⟨ad, had, hadv⟩ := hP.sym _ _ _ hA
      exact ⟨ad, had, hadv.symm⟩
  · cases hx : x.index with
    | none => rfl
    | some p' =>
      obtain ⟨r, sc⟩ := p'
      refine ⟨a.regs r, homeVal_of_body hbody (hv r (by simp [Mx.Addr.vregs, hx])), ?_⟩
      rw [scale_bytes]
  · exact (BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _)

/-- **`lea` at a body position**, when the source's address is defined
(an undeclared slot or a symbol without an address leaves the source
stuck). -/
theorem simAt_lea {E : ECtx} (hP : Placed E) {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {dst : Mx.VReg} {x : Mx.Addr} {is : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame}
    {m : Mx.FMem} {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = .lea dst x :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (hin : FrameIn E a) (henv : EnvForeign E.I ctl)
    (hA : (Mx.addrOf E.FL a x).isSome) : SimAt E (.run s ctl h) (.run a (.lea dst x :: is) term stk m) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hA
  have hib : Mx.Instr.lea dst x ∈ b.body := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
  have hvs : ∀ v ∈ (Mx.Instr.lea dst x).vregs, v ∈ a.fn.vregs := fun v hv => vregs_of_block hb hib hv
  have hsafe : HomesSafe (E.al a.fn) a.fn.vregs := Assignment.Valid.homesSafe (hP.valid.of hbody.2.2.2.frameOK)
  refine simAt_write hP hhp hdf hmem hb hdrop hterm hbody hin henv
    (allI_instr _ _ (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ _ _ _ _ h => nomatch h))
    (List.append_ne_nil_of_right_ne_nil _ (stV_ne_nil _ _ _)) (dst := dst) (X := BitVec.ofNat 64 p)
    (by simp [Mx.Instr.vregs]) ?_ fun Q hS hQ => ?_
  · simp only [Mx.exec, hp]; rfl
  · exact instr_lea hS hsafe hvs
      (addrVal_of_body hP hbody hin (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) hp)
      (homeWritable_of_body hP hbody hin (hvs dst (by simp [Mx.Instr.vregs])))
      (fun v hv => homeAv_of_body hP hbody hin (hvs v hv)) hQ

/-! ## The invariant between the stores of an instruction -/

/-- What `Match` requires of a body position apart from the `pc`: the
direction flag clear, memory agreeing, `rsp` the activation's stack
pointer, the homes holding the registers' values, the frames below. -/
structure Inv (E : ECtx) (d : MachineData) (a : Mx.Act) (stk : List Mx.Frame) (ctl : List Open.Ctl)
    (h : Open.Heap) (m : Mx.FMem) : Prop where
  df : d.df = false
  mem : MemAgree E h (Mx.accReserved E.FL a stk) d.dmem m
  rsp : (d.regs.get64 .rsp).toNat = a.sp
  homes : ActHomes E a d.regs.get64 d.dmem
  rest : Rest E d.dmem a (callerView E a d.regs.get64 d.dmem) stk ctl
  heap : HeapOK E a stk h

theorem Inv.of_body {E : ECtx} {s : MachineState} {a : Mx.Act} {l : IR.Label} {k : Nat} {stk : List Mx.Frame}
    {ctl : List Open.Ctl} {h : Open.Heap} {m : Mx.FMem} (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hbody : BodyAt E s a l k stk ctl) : Inv E s.data a stk ctl h m :=
  ⟨hdf, hmem, hbody.2.1, hbody.2.2.1, hbody.2.2.2, hhp⟩

/-- The invariant at the next instruction's position is `Match`. -/
theorem Inv.toMatch {E : ECtx} {d : MachineData} {a : Mx.Act} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    {h : Open.Heap} {m : Mx.FMem} (hv : Inv E d a stk ctl h m) (hhp : HeapOK E a stk h) {l : IR.Label} {b : Mx.Block}
    {k : Nat} {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term}
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = i :: is) (hterm : term = b.term) :
    Match E (.run ⟨d, E.addr (E.pl.body a.unit (fidx E a) l (k + 1))⟩ ctl h) (.run a is term stk m) := by
  refine ⟨hhp, hv.df, hv.mem, l, b, k + 1, hb, ?_, hterm, ?_, .inl ⟨rfl, hv.rsp, hv.homes, hv.rest⟩⟩
  · rw [← List.drop_drop, hdrop]; rfl
  · have : (b.body.drop k).length = b.body.length - k := List.length_drop ..
    rw [hdrop] at this; simp at this; omega

/-- Changing only scratch registers keeps the invariant. -/
theorem Inv.regEffect {E : ECtx} (hV : AlValid E) {d d' : MachineData} {a : Mx.Act} {stk : List Mx.Frame}
    {ctl : List Open.Ctl} {h : Open.Heap} {m : Mx.FMem} (hv : Inv E d a stk ctl h m)
    (he : RegEffect d d' scratchRegs) : Inv E d' a stk ctl h m := by
  have hrsp : d'.regs.get64 .rsp = d.regs.get64 .rsp := he.regs .rsp (by simp [scratchRegs])
  have hok := hv.rest.frameOK
  refine ⟨by rw [he.df]; exact hv.df, by rw [he.dmem]; exact hv.mem, by rw [hrsp]; exact hv.rsp,
    actHomes_congr (hV.of hok) (fun y _ => by rw [he.dmem])
      (fun r hr => he.regs r (not_mem_scratchRegs_of_allocatable hr)) hv.homes, ?_, ?_⟩
  · exact hv.rest.step hV (fun y _ => by rw [he.dmem]) (fun y _ => by rw [he.dmem])
      (fun r hr _ => he.regs r (not_mem_scratchRegs_of_allocatable hr))
  · exact hv.heap

/-- Storing `X` to `dst`'s home keeps the invariant, for the source's
registers with `dst` set to `X`. -/
theorem Inv.stored {E : ECtx} (hV : AlValid E) {d e : MachineData} {a : Mx.Act} {stk : List Mx.Frame}
    {ctl : List Open.Ctl} {h : Open.Heap} {m : Mx.FMem} (hv : Inv E d a stk ctl h m) (hin : FrameIn E a)
    {dst : Mx.VReg} {X : BitVec 64} (hdst : dst ∈ a.fn.vregs) (hst : StoredHome (fctx E a) d e dst X) :
    Inv E e { a with regs := a.regs.set dst X } stk ctl h m := by
  have hpost : InstrPost (fctx E a) d e dst X := ⟨d, RegEffect.rfl', hst⟩
  have hok := hv.rest.frameOK
  have hsz : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hok.2.1]; rfl
  have hfit : HomesFit (fctx E a) (d.regs.get64 .rsp) a.fn.vregs := by
    refine homesFit_of_valid (hV.of hok) ?_
    rw [hv.rsp, ← hsz]; simp only [hok.sp]; have := hin.2.1; have := hin.2.2; omega
  have hrsp : e.regs.get64 .rsp = d.regs.get64 .rsp := hpost.rsp hfit.safe hdst
  have hout : ∀ x, (∀ j, (E.al a.fn).loc dst = .spill j →
      ¬ (a.sp + (fctx E a).fr.spillOff j ≤ x ∧ x < a.sp + (fctx E a).fr.spillOff j + 8)) →
      byte e.dmem x = byte d.dmem x := by
    intro x hx
    refine hpost.byte_out hfit hdst x fun j hj => ?_
    rw [hv.rsp]; exact hx j hj
  have hsp' : (e.regs.get64 .rsp).toNat = a.sp := by rw [hrsp, hv.rsp]
  refine ⟨by rw [hpost.df]; exact hv.df, hv.mem.mono fun x hx => ?_, hsp', fun v hvv => ?_, ?_, hv.heap.regs _⟩
  · rw [hout x ?_]
    · exact hv.mem x hx
    · intro j hj hxs
      have := spill_reserved hok hin hdst hj hxs.1 hxs.2
      have h1 : a.reserved x = false := hv.heap.res_false hx
      rw [h1] at this; exact Bool.false_ne_true this
  · show HomeIn (fctx E a) e.regs.get64 e.dmem a.sp v ((a.regs.set dst X) v)
    by_cases hvd : v = dst
    · subst hvd
      have := hpost.homeVal hfit hvv
      rw [homeVal_iff, hsp'] at this
      simpa [Mx.Regs.set] using this
    · have hy : HomeVal (fctx E a) d v (a.regs v) := by rw [homeVal_iff, hv.rsp]; exact hv.homes v hvv
      have := hpost.homeVal_other hfit hdst hvv hvd hy
      rw [homeVal_iff, hsp'] at this
      simpa [Mx.Regs.set, hvd] using this
  · refine (Rest.withRegs (a.regs.set dst X) hv.rest).step hV (fun y hy => hout y fun j hj hys => ?_)
      (fun y hy => hout y fun j hj hys => (spill_below hok hdst hj hys.1 hys.2).2 hy) (fun r hr hn => ?_)
    · have := (spill_below hok hdst hj hys.1 hys.2).1; have hy' : a.base - 8 ≤ y := hy; omega
    · exact hpost.regs_keep r (not_mem_scratchRegs_of_allocatable hr)
        (fun S hS e' => saved_of_home hV hok hdst hS (e' ▸ hn))

/-- Every home is writable under the invariant. -/
theorem Inv.homeWritable {E : ECtx} (hP : Placed E) {d : MachineData} {a : Mx.Act} {stk : List Mx.Frame}
    {ctl : List Open.Ctl} {h : Open.Heap} {m : Mx.FMem} (hv : Inv E d a stk ctl h m) (hin : FrameIn E a)
    {v : Mx.VReg} (hvv : v ∈ a.fn.vregs) : HomeWritable (fctx E a) E.I.base d v := by
  intro j hj
  have hok := hv.rest.frameOK
  rw [hv.rsp]
  refine ⟨?_, fun x h1 h2 => ?_⟩
  · have hh := hv.homes v hvv
    unfold HomeIn at hh; rw [hj] at hh; simp only [] at hh
    rw [load64_cat8] at hh
    cases hr : readBytes (byte d.dmem) (a.sp + (fctx E a).fr.spillOff j) 8 with
    | none => rw [hr] at hh; exact absurd hh (by simp)
    | some _ => rfl
  · have hres := spill_reserved hok hin hvv hj h1 h2
    simp only [Mx.Act.reserved, Bool.and_eq_true, decide_eq_true_eq] at hres
    exact hP.stackRW x (by have := hin.1; omega) (by have := hin.2.2.1; omega)

/-- Under the invariant, every access of a home avoids the volatile ranges. -/
theorem Inv.homeAv {E : ECtx} (hP : Placed E) {d : MachineData} {a : Mx.Act} {stk : List Mx.Frame}
    {ctl : List Open.Ctl} {h : Open.Heap} {m : Mx.FMem} (hv : Inv E d a stk ctl h m) (hin : FrameIn E a)
    {v : Mx.VReg} (hvv : v ∈ a.fn.vregs) : HomeAv (fctx E a) (SpanAvoid E.X.volRanges) d v :=
  homeAv_at hP hv.rest.frameOK hin hv.rsp hvv

theorem Inv.homeVal {E : ECtx} {d : MachineData} {a : Mx.Act} {stk : List Mx.Frame}
    {ctl : List Open.Ctl} {h : Open.Heap} {m : Mx.FMem} (hv : Inv E d a stk ctl h m)
    {v : Mx.VReg} (hvv : v ∈ a.fn.vregs) : HomeVal (fctx E a) d v (a.regs v) := by
  rw [homeVal_iff, hv.rsp]; exact hv.homes v hvv

/-! ## Division -/

theorem zext_eq_setWidth (w : Bits) (x : BitVec 64) : Val.zext w x = (Mx.low w x).setWidth 64 := by
  simp [Val.zext, Mx.low, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth]

theorem quot_mx (sg : Bool) (w : Bits) (old a b : BitVec 64)
    (hov : sg = true → ¬(Mx.low w a = BitVec.intMin w.n ∧ Mx.low w b = BitVec.allOnes w.n)) :
    Val.quotW sg w a b =
      writeW w old (if sg then (Mx.low w a).sdiv (Mx.low w b) else (Mx.low w a).udiv (Mx.low w b)) := by
  cases sg
  · simp only [Val.quotW, Bool.false_eq_true, ite_false, writeW, zext_eq_setWidth]
    congr 1
    have hA := (Mx.low w a).isLt
    have h64 : 2 ^ w.n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (Bits.n_le w)
    have hq : (Mx.low w a).toNat / (Mx.low w b).toNat < 2 ^ w.n := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hA
    apply BitVec.eq_of_toNat_eq
    have hB' := (Mx.low w b).isLt
    generalize Mx.low w a = A at *
    generalize Mx.low w b = B at *
    have e1 : (A.setWidth 64).toNat = A.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
    have e2 : (B.setWidth 64).toNat = B.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
    rw [e1, e2, show A.udiv B = A / B from rfl, BitVec.toNat_udiv]
    simp only [Mx.low, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show A.toNat / B.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt hq]
  · simp only [Val.quotW, ite_true, writeW, zext_eq_setWidth]
    congr 1
    rw [sext_toInt, sext_toInt]
    have hne : Mx.low w a ≠ BitVec.intMin w.n ∨ Mx.low w b ≠ -1#w.n := by
      rw [BitVec.neg_one_eq_allOnes]
      by_cases h1 : Mx.low w a = BitVec.intMin w.n
      · exact .inr fun h2 => hov rfl ⟨h1, h2⟩
      · exact .inl h1
    have := BitVec.toInt_sdiv_of_ne_or_ne _ _ hne
    simp only [Mx.low, BitVec.truncate_eq_setWidth] at this ⊢
    rw [← this, setWidth_ofInt (Bits.n_le w), BitVec.ofInt_toInt]

theorem rem_mx (sg : Bool) (w : Bits) (old a b : BitVec 64) :
    Val.remW sg w a b =
      writeW w old (if sg then (Mx.low w a).srem (Mx.low w b) else (Mx.low w a).umod (Mx.low w b)) := by
  cases sg
  · simp only [Val.remW, Bool.false_eq_true, ite_false, writeW, zext_eq_setWidth]
    congr 1
    have hB := (Mx.low w a).isLt
    have h64 : 2 ^ w.n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (Bits.n_le w)
    have hq : (Mx.low w a).toNat % (Mx.low w b).toNat < 2 ^ w.n := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hB
    apply BitVec.eq_of_toNat_eq
    have hB' := (Mx.low w b).isLt
    generalize Mx.low w a = A at *
    generalize Mx.low w b = B at *
    have e1 : (A.setWidth 64).toNat = A.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
    have e2 : (B.setWidth 64).toNat = B.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
    rw [e1, e2, show A.umod B = A % B from rfl, BitVec.toNat_umod]
    simp only [Mx.low, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show A.toNat % B.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt hq]
  · simp only [Val.remW, ite_true, writeW, zext_eq_setWidth]
    congr 1
    rw [sext_toInt, sext_toInt]
    have := BitVec.toInt_srem (Mx.low w a) (Mx.low w b)
    simp only [Mx.low, BitVec.truncate_eq_setWidth] at this ⊢
    rw [← this, setWidth_ofInt (Bits.n_le w), BitVec.ofInt_toInt]
theorem allI_divCore (sg : Bool) (w : Bits) : AllI (divCore sg w) :=
  AllI.of_all (by cases w <;> cases sg <;> rfl)

/-- Set an optional register. -/
def optSet (ρ : Mx.Regs) : Option Mx.VReg → BitVec 64 → Mx.Regs
  | some q, X => ρ.set q X
  | none, _ => ρ

/-- An optional store. -/
def optStV (c : FCtx) : Option Mx.VReg → Reg64 → Code
  | some q, R => c.stV q R
  | none, _ => []

/-- An optional store of `R` to `q`'s home keeps the invariant, with `q`
set to `R`'s value; only `r11` changes on the way. -/
theorem seq_optSt {E : ECtx} (hP : Placed E) {d : MachineData} {a : Mx.Act} {stk : List Mx.Frame}
    {ctl : List Open.Ctl} {h : Open.Heap} {m : Mx.FMem} (hv : Inv E d a stk ctl h m) (hin : FrameIn E a)
    (q : Option Mx.VReg) (hq : ∀ q', q = some q' → q' ∈ a.fn.vregs) {R : Reg64} (hR : R ≠ .r11)
    {X : BitVec 64} (hX : d.regs.get64 R = X) {pc : Int64} {Q : MachineData → Prop}
    (hS : Spans E.I.base pc (sized (optStV (fctx E a) q R)))
    (hQ : ∀ e, Inv E e { a with regs := optSet a.regs q X } stk ctl h m →
      (∀ r ∈ scratchRegs, r ≠ .r11 → e.regs.get64 r = d.regs.get64 r) → Q e) :
    SeqWpA E.I.base (fun _ => False) (SpanAvoid E.X.volRanges) Q pc (sized (optStV (fctx E a) q R)) d := by
  cases q with
  | none => exact SeqWpA.nil (hQ d hv fun _ _ _ => rfl)
  | some q =>
    have hqv := hq q rfl
    refine seq_stVA hS hR (hv.homeWritable hP hin hqv) (hv.homeAv hP hin hqv) fun e hst => ?_
    rw [hX] at hst
    refine hQ e (hv.stored hP.valid hin hqv hst) fun r hr h11 => ?_
    have := hst.2
    split at this
    · rename_i S hS'
      rw [this.1, get64_set64_other _ ?_]
      intro e'; subst e'
      exact (Assignment.Valid.homesSafe (hP.valid.of hv.rest.frameOK)) q hqv _ hS' (mem_scratch_of_regs hr)
    · exact this.1 r (by simpa using h11)

/-- The registers after `div`: the quotient to `q`, then the remainder to
`r`. -/
def divRegs (ρ : Mx.Regs) (sg : Bool) (w : Bits) (q r : Option Mx.VReg) (x y : Mx.VReg) : Mx.Regs :=
  optSet (optSet ρ q (Val.quotW sg w (ρ x) (ρ y))) r (Val.remW sg w (ρ x) (ρ y))

theorem seq_div {E : ECtx} (hP : Placed E) {d : MachineData} {a : Mx.Act} {stk : List Mx.Frame}
    {ctl : List Open.Ctl} {h : Open.Heap} {m : Mx.FMem} (hv : Inv E d a stk ctl h m) (hin : FrameIn E a)
    {sg : Bool} {w : Bits} {q r : Option Mx.VReg} {x y : Mx.VReg}
    (hvs : ∀ v ∈ (Mx.Instr.div sg w q r x y).vregs, v ∈ a.fn.vregs)
    (h0 : (a.regs y).truncate w.n ≠ 0)
    (hov : sg = true → ¬((a.regs x).truncate w.n = BitVec.intMin w.n ∧ (a.regs y).truncate w.n = BitVec.allOnes w.n))
    {pc : Int64} (hS : Spans E.I.base pc (sized ((ectxOf E a.unit (fidx E a) a.fn).instr (.div sg w q r x y)))) :
    SeqWpA E.I.base (fun _ => False) (SpanAvoid E.X.volRanges)
      (fun e => Inv E e { a with regs := divRegs a.regs sg w q r x y } stk ctl h m)
      pc (sized ((ectxOf E a.unit (fidx E a) a.fn).instr (.div sg w q r x y))) d := by
  have hx : x ∈ a.fn.vregs := hvs x (by simp [Mx.Instr.vregs])
  have hy : y ∈ a.fn.vregs := hvs y (by simp [Mx.Instr.vregs])
  have hq : ∀ q', q = some q' → q' ∈ a.fn.vregs := fun q' e => hvs q' (by subst e; simp [Mx.Instr.vregs])
  have hr : ∀ r', r = some r' → r' ∈ a.fn.vregs := fun r' e => hvs r' (by subst e; simp [Mx.Instr.vregs])
  let c := ectxOf E a.unit (fidx E a) a.fn
  let X := Val.quotW sg w (a.regs x) (a.regs y)
  let Y := Val.remW sg w (a.regs x) (a.regs y)
  have heq : c.instr (.div sg w q r x y) = c.ldV .rax x ++ c.ldV .rcx y ++ divCore sg w ++
      optStV (fctx E a) q .rax ++ optStV (fctx E a) r .rdx := by
    cases q <;> cases r <;> rfl
  rw [heq] at hS ⊢
  refine seq_thenA (P := fun e => Inv E e { a with regs := optSet a.regs q X } stk ctl h m ∧ e.regs.get64 .rdx = Y)
    hS (fun hS1 hk => ?_) fun e1 ⟨hv1, hrdx⟩ hSR => seq_optSt hP hv1 hin r hr (by decide) hrdx hSR fun e he _ => he
  refine seq_thenA (P := fun e => Inv E e a stk ctl h m ∧ e.regs.get64 .rax = X ∧ e.regs.get64 .rdx = Y)
    hS1 (fun hS2 hk3 => ?_) fun e ⟨hve, hrax, hrdx⟩ hSQ =>
      seq_optSt hP hve hin q hq (by decide) hrax hSQ fun e1 he1 hk1 =>
        hk e1 ⟨he1, by rw [hk1 .rdx (by simp [scratchRegs]) (by decide)]; exact hrdx⟩
  refine seq_thenA (P := fun e => RegEffect d e [.rax, .rcx] ∧ e.regs.get64 .rax = a.regs x ∧
      e.regs.get64 .rcx = a.regs y) hS2 (fun hS3 hk2 => ?_) fun e ⟨he, hex, hey⟩ hSd =>
    SeqWpA.mono (fun f ⟨h1, h2, h3⟩ => hk3 f ⟨hv.regEffect hP.valid
      (RegEffect.comp he h3 (mem_scratchRegs_of (by simp)) (mem_scratchRegs_of (by simp))), h1, h2⟩)
      (SeqWp.toA_noAcc (noAcc_divCore sg w) (divCore_ok sg w _ _ e _ hex hey h0 hov hSd))
  refine seq_thenA (P := fun e => RegEffect d e [.rax] ∧ e.regs.get64 .rax = a.regs x) hS3
    (fun hS4 hk4 => seq_ldV'A hS4 (by decide) (hv.homeVal hx) (hv.homeAv hP hin hx) fun e h1 h2 => hk4 e ⟨h1, h2⟩)
    fun e ⟨h1, h2⟩ hS5 => seq_ldV'A hS5 (by decide)
      ((hv.regEffect hP.valid (h1.widen (mem_scratchRegs_of (by simp)))).homeVal hy)
      ((hv.regEffect hP.valid (h1.widen (mem_scratchRegs_of (by simp)))).homeAv hP hin hy) fun f g1 g2 =>
        hk2 f ⟨RegEffect.comp h1 g1 (by simp) (by simp), by rw [g1.regs .rax (by simp)]; exact h2, g2⟩

theorem ldV_ne_nil (c : FCtx) (R : Reg64) (v : Mx.VReg) : c.ldV R v ≠ [] := by
  unfold FCtx.ldV; split
  · simp
  · unfold ldRsp; split <;> simp

theorem div_code (c : SCtx) (sg : Bool) (w : Bits) (q r : Option Mx.VReg) (x y : Mx.VReg) :
    c.instr (.div sg w q r x y) = c.ldV .rax x ++ c.ldV .rcx y ++ divCore sg w ++
      optStV c.toFCtx q .rax ++ optStV c.toFCtx r .rdx := by
  cases q <;> cases r <;> rfl

theorem allI_optStV (c : FCtx) (q : Option Mx.VReg) (R : Reg64) : AllI (optStV c q R) := by
  cases q
  · exact AllI.nil
  · exact allI_stV _ _ _

/-- **`div` at a body position**: a zero divisor or the signed overflow
`INT_MIN / -1` makes the source go wrong; otherwise the code stores the
quotient and the remainder. -/
theorem simAt_div {E : ECtx} (hP : Placed E) {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {sg : Bool} {w : Bits} {q r : Option Mx.VReg} {x y : Mx.VReg} {is : List Mx.Instr}
    {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = .div sg w q r x y :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (hin : FrameIn E a) (henv : EnvForeign E.I ctl) :
    SimAt E (.run s ctl h) (.run a (.div sg w q r x y :: is) term stk m) := by
  by_cases h0 : Mx.low w (a.regs y) = 0
  · refine Or.inl ⟨.wrong, Star.step (l := none) (Mx.Step.execWrong rfl ?_) (Star.refl _), Or.inl trivial⟩
    simp [Mx.exec, h0]
  by_cases hov : sg = true ∧ Mx.low w (a.regs x) = BitVec.intMin w.n ∧ Mx.low w (a.regs y) = BitVec.allOnes w.n
  · refine Or.inl ⟨.wrong, Star.step (l := none) (Mx.Step.execWrong rfl ?_) (Star.refl _), Or.inl trivial⟩
    simp [Mx.exec, h0, hov]
  have hov' : sg = true → ¬(Mx.low w (a.regs x) = BitVec.intMin w.n ∧ Mx.low w (a.regs y) = BitVec.allOnes w.n) :=
    fun hs hc => hov ⟨hs, hc⟩
  have hexec : Mx.exec E.P E.FL (Mx.accReserved E.FL a stk) a m (.div sg w q r x y) =
      .ok (divRegs a.regs sg w q r x y, m) := by
    simp only [Mx.exec, h0, hov, ite_false, divRegs, quot_mx sg w 0 _ _ hov', rem_mx sg w 0]
    cases q <;> cases r <;> rfl
  have hib : Mx.Instr.div sg w q r x y ∈ b.body := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
  have hvs : ∀ v ∈ (Mx.Instr.div sg w q r x y).vregs, v ∈ a.fn.vregs := fun v hv => vregs_of_block hb hib hv
  have hok := hbody.2.2.2.frameOK
  obtain ⟨un, hu, hmf⟩ := hok.1
  have hf := fidx_spec hu hmf
  have hall : AllI ((ectxOf E a.unit (fidx E a) a.fn).instr (.div sg w q r x y)) := by
    rw [div_code]
    exact ((((allI_ldV _ _ _).append (allI_ldV _ _ _)).append (allI_divCore _ _)).append
      (allI_optStV _ _ _)).append (allI_optStV _ _ _)
  have hne : (ectxOf E a.unit (fidx E a) a.fn).instr (.div sg w q r x y) ≠ [] := by
    rw [div_code, List.append_assoc, List.append_assoc, List.append_assoc]
    exact List.append_ne_nil_of_left_ne_nil (ldV_ne_nil _ _ _) _
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv k
  rw [hdrop, bodyFrom_cons_of _ rfl, List.append_assoc, List.append_assoc, sized_append] at hpl hrun
  have hS := spans_of_instrs hP.good hpl.append.1 hrun.append.1 (sized_allI hall)
  have hne' : ∃ c i', (sized ((ectxOf E a.unit (fidx E a) a.fn).instr (.div sg w q r x y)))[0]? = some c ∧
      c.directive = .instr i' := by
    obtain ⟨d, ds, hds⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨i', hi'⟩ := hall d (by rw [hds]; exact List.mem_cons_self ..)
    exact ⟨⟨d, dirSize d⟩, i', by rw [hds]; rfl, hi'⟩
  rcases exec_ord E.P E.FL a stk m (.div sg w q r x y) with hwr | heq
  · exact .inl ⟨.wrong, Star.step (l := none) (Mx.Step.execWrong rfl hwr) (Star.refl _), Or.inl trivial⟩
  refine simAt_body_run hP hu hf rfl hb hdrop hbody.1 henv rfl hne'
    (seq_div hP (Inv.of_body hhp hdf hmem hbody) hin hvs h0 hov' hS) fun e he => ?_
  exact ⟨_, Plus.step (l := none) (Mx.Step.exec (by rw [heq]; exact hexec)) (Star.refl _), he.toMatch (hhp.regs _) hb hdrop hterm⟩

/-! ## The `instr` field at body positions -/

/-- The instructions simulated at body positions: `Straight` ones, `lea`
with a defined address, and `div`. -/
def BodyInstr (E : ECtx) (a : Mx.Act) (i : Mx.Instr) : Prop :=
  Straight i ∨ (∃ dst x, i = .lea dst x ∧ (Mx.addrOf E.FL a x).isSome) ∨
    ∃ sg w q r x y, i = .div sg w q r x y

/-- **The `instr` obligation at a body position**: a matched pair whose
match is at a body position (not `EntryAt`, before the prologue, nor
`ContAt`, after a call) and whose instruction is `BodyInstr` is `SimAt`,
given that the activation's frame lies in the stack (`FrameIn`) and the
innermost call in returns to foreign code (`EnvForeign`). -/
theorem simAt_instr_body {E : ECtx} (hP : Placed E) {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem}
    (hM : Match E (.run s ctl h) (.run a (i :: is) term stk m))
    (hnb : ∀ l k, ¬ EntryAt E s a l k stk ctl) (hnc : ∀ l k, ¬ ContAt E s a l k stk ctl)
    (hin : FrameIn E a) (henv : EnvForeign E.I ctl) (hi : BodyInstr E a i) :
    SimAt E (.run s ctl h) (.run a (i :: is) term stk m) := by
  obtain ⟨hhp, hdf, hmem, l, b, k, hb, hcode, hterm, -, hpos⟩ := hM
  have hbody : BodyAt E s a l k stk ctl := by
    rcases hpos with h1 | h2 | h3
    · exact h1
    · exact absurd h2 (hnb l k)
    · exact absurd h3 (hnc l k)
  have hdrop : b.body.drop k = i :: is := hcode.symm
  rcases hi with hs | ⟨dst, x, rfl, hA⟩ | ⟨sg, w, q, r, x, y, rfl⟩
  · have hk : StraightK i := by cases i <;> first | exact absurd hs id | trivial
    have hib : i ∈ b.body := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
    have hnm : NoMem (opndOf i).2 := by cases i <;> first | exact absurd hs id | exact hs | trivial
    exact simAt_straight hP hhp hdf hmem hb hdrop hterm hbody hin henv hk
      (readOp_noMem E.P E.FL _ a m _ hnm)
      (opVal_of_body hbody _ rfl _ hnm fun v hv => vregs_of_block hb hib (by
        cases i <;> first | exact absurd hs id | simp_all [opndOf, Mx.Instr.vregs, Mx.Opnd.vregs]))
      (opMemAv_noMem hnm) (by cases i <;> first | exact absurd hs id | rfl | simp_all [opndOf, NoMem])
  · exact simAt_lea hP hhp hdf hmem hb hdrop hterm hbody hin henv hA
  · exact simAt_div hP hhp hdf hmem hb hdrop hterm hbody hin henv

end VerifiedCC.Proof.Emit
