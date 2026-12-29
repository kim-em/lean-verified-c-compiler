/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.EnvLemmas
import VerifiedCC.Bridge.SlotLemmas
import VerifiedCC.Proof.CStep.Mem

/-!
# The memory bridge: the environment's steps

`WaitSim` (`Bridge/StepCases.lean`): every flat step from a wait state
satisfying the invariant is matched by the block semantics. The source
breaks its contract whenever its `EnvViolation` holds (`Step.envBad`);
otherwise it makes the flat machine's response: the environment's
operations (`wResp`: the source makes the same ones, or breaks its
contract), then a return into the pending external call, a call into the
units, or termination.

Besides `Bridge.Correct`'s premise on the image's area
(`ImageAreaOK`, `Bridge/Inv.lean`), the proof takes three facts as
premises
(`WaitStep.LiveNotEnv`, a fact of the block semantics that `Inv` does
not record, proved in `Bridge/LiveOwner.lean`; `WaitStep.HaltedMapped`
and `WaitStep.CallInUnknownChecked`, which hold, proved here).

Owner: lane C.
-/

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg Sem

namespace WaitStep

variable {gs : List Cfg.Unit} {E : EnvSpec} {FL : FlatLayout} {m₀ : Mem}

/-! ### Geometry of the flat stack -/

theorem slotDecl_mem {fn : Func} {s : SlotId} {d : SlotDecl} (h : fn.slotDecl s = some d) :
    d ∈ fn.slots ∧ d.id = s := by
  unfold Func.slotDecl at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- A slot's address is at its offset `o` below the frame base, with the
slot below the return slot and inside the frame (`d.size + retSlot ≤ o ≤
fl.size`); it lies in the frame `[base - fl.size, base)` when
`fl.size ≤ base`. -/
theorem slotAddr_in {fl : FrameLayout} {P : FlatProfile} {fn : Func} (hwf : fl.WF P fn) {s : SlotId} {d : SlotDecl}
    (hd : fn.slotDecl s = some d) {base x : Nat} (hx : slotAddrAt fl base s = some x) :
    ∃ o, fl.slotOff s = some o ∧ x = base - o ∧ d.size + P.retSlot ≤ o ∧ o ≤ fl.size := by
  obtain ⟨hm, rfl⟩ := slotDecl_mem hd
  obtain ⟨o, ho, h1, h2, -⟩ := hwf.slotRet d hm
  unfold slotAddrAt at hx; rw [ho] at hx; cases hx
  exact ⟨o, ho, rfl, h1, h2⟩

/-- A live instance of an activation lies in its frame, or is its
overflow area, at its base (`CallStep.live_loc`). -/
theorem act_live {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct} {hi : Nat} (ha : ActRel FL ta m a fa)
    (hf : Fits FL fa hi) {b : BlockId} (hb : b ∈ a.live) {blk : C.Block} (hblk : m.blocks b = some blk) {x : Nat}
    (hta : ta b = some x) :
    (fa.sp ≤ x ∧ x + blk.size ≤ fa.base) ∨ (∃ vf, a.va = some vf ∧ b = vf.ovf ∧ x = fa.base) := by
  have := hf.lo
  rcases CallStep.live_loc ha (by omega) hf.sp_eq hb hblk hta with ⟨h1, h2, -⟩ | ⟨vf, hvf, hb', hx, -⟩
  · exact .inl ⟨h1, by omega⟩
  · exact .inr ⟨vf, hvf, hb', hx⟩

/-- The overflow area of a suspended variadic activation lies in its
caller's frame, the next one of the stack (`VaOutAt`). -/
theorem ovf_next {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct} :
    ∀ {stk : List Cfg.Frame} {fstk : List FFrame}, StackRel FL ta m stk fstk → Nested FL fstk →
      VaOutAt m a fa fstk → ∀ {vf : VaFrame}, a.va = some vf → ∀ {blk : C.Block}, m.blocks vf.ovf = some blk →
      ∃ c dst body term rest, fstk = .internal c dst body term :: rest ∧ c.sp = fa.base ∧
        fa.base + blk.size ≤ c.base ∧ Fits FL c (stkSp FL rest) ∧ Nested FL rest
  | _, _, .nil, _, hv, _, hvf, _, _ => by simp only [VaOutAt] at hv; rw [hv] at hvf; cases hvf
  | _, _, .pending _ _, _, hv, _, hvf, _, _ => by simp only [VaOutAt] at hv; rw [hv] at hvf; cases hvf
  | _, _, .internal (fa := c) hc _, ⟨hf, hn⟩, hv, vf, hvf, blk, hblk => by
    obtain ⟨blk', hb', hfb, -, hle, -⟩ := hv vf hvf
    rw [hblk] at hb'; cases hb'
    simp only [fframeAct] at hf
    have h16 := (show c.fl.WF FL.prof c.fn by rw [hc.fn]; exact hc.frame.2).size16
    have := hf.base16; have := hf.lo; have := hf.sp_eq
    refine ⟨c, _, _, _, _, rfl, ?_, hle, hf, hn⟩
    unfold frameBase at hfb; omega

/-- The live slot instances of the suspended activations lie above the
innermost one's stack pointer, and below the top. -/
theorem stk_live {ta : TA} {m : Mem} :
    ∀ {stk : List Cfg.Frame} {fstk : List FFrame}, StackRel FL ta m stk fstk → Nested FL fstk →
      VaOutStk m stk fstk →
      ∀ {b : BlockId}, b ∈ stkLive stk → ∀ {blk : C.Block}, m.blocks b = some blk → ∀ {x : Nat}, ta b = some x →
        stkSp FL fstk ≤ x ∧ x + blk.size ≤ FL.top
  | _, _, .nil, _, _, _, hb, _, _, _, _ => by simp [stkLive] at hb
  | _, _, .internal (a := a) (fa := fa) ha hs, ⟨hf, hn⟩, hv, b, hb, blk, hblk, x, hta => by
    simp only [stkLive, List.flatMap_cons, List.mem_append] at hb
    simp only [fframeAct] at hf
    have htop := stkSp_le_top hn
    have := hf.caller; have := hf.hi; have := hf.sp_eq
    rcases hb with hb | hb
    · rcases act_live ha hf hb hblk hta with h | ⟨vf, hvf, rfl, rfl⟩
      · exact ⟨h.1, by omega⟩
      · obtain ⟨c, _, _, _, rest, rfl, hcs, hle, hfc, hnr⟩ := ovf_next hs hn (hv.1 : VaOutAt m a fa _) hvf hblk
        try simp only [fframeAct, stkSp] at hcs hle ⊢
        have := hfc.caller; have := hfc.hi; have := stkSp_le_top hnr
        exact ⟨show fa.sp ≤ fa.base by omega, by omega⟩
    · have := stk_live hs hn hv.2 hb hblk hta
      refine ⟨?_, this.2⟩
      show fa.sp ≤ x; omega
  | _, _, .pending (a := a) (fa := fa) ha hs, ⟨hf, hn⟩, hv, b, hb, blk, hblk, x, hta => by
    simp only [stkLive, List.flatMap_cons, List.mem_append] at hb
    simp only [fframeAct] at hf
    have htop := stkSp_le_top hn
    have := hf.caller; have := hf.hi; have := hf.sp_eq
    rcases hb with hb | hb
    · rcases act_live ha hf hb hblk hta with h | ⟨vf, hvf, rfl, rfl⟩
      · exact ⟨h.1, by omega⟩
      · obtain ⟨c, _, _, _, rest, rfl, hcs, hle, hfc, hnr⟩ := ovf_next hs hn (hv.1 : VaOutAt m a fa _) hvf hblk
        try simp only [fframeAct, stkSp] at hcs hle ⊢
        have := hfc.caller; have := hfc.hi; have := stkSp_le_top hnr
        exact ⟨show fa.sp ≤ fa.base by omega, by omega⟩
    · have := stk_live hs hn hv.2 hb hblk hta
      refine ⟨?_, this.2⟩
      show fa.sp ≤ x; omega

/-- A live slot instance of an activation with room for its argument
window lies above the window. -/
theorem act_live_room {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct} {hi : Nat} (ha : ActRel FL ta m a fa)
    (hf : Fits FL fa hi) (hr : fa.Room) {b : BlockId} (hb : b ∈ a.live) {blk : C.Block}
    (hblk : m.blocks b = some blk) {x : Nat} (hta : ta b = some x) : fa.sp + argWindow ≤ x := by
  have := hf.lo; have := hf.sp_eq
  rcases ha.live b hb with ⟨s, d, blk₁, hs, hd, hb₁, -, -, -⟩ | ⟨vf, hvf, hR | hO⟩
  · rw [hblk] at hb₁; cases hb₁
    obtain ⟨blk₂, x', hb₂, hta', hx'⟩ := ha.slots s b hs
    rw [hta] at hta'; cases hta'
    obtain ⟨o, ho, rfl, -, -⟩ := slotAddr_in ha.frame.2 hd (FAct.slotAddr_decl (ha.fn ▸ hd) ▸ hx')
    obtain ⟨hm, rfl⟩ := slotDecl_mem hd
    have h1 := hr.2.1 d (by rw [ha.fn]; exact hm) o ho
    omega
  · subst hR
    obtain ⟨r, blkR, -, hfv, hr', -, -, -, -, hRt, -⟩ := ha.va vf hvf
    rw [hta] at hRt; cases hRt
    have := hr.2.2 (by rw [hfv]; rfl) r hr'
    omega
  · subst hO
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hOt, -⟩ := ha.va vf hvf
    rw [hta] at hOt; cases hOt
    have := hr.1
    omega

/-- The pending calls' stack pointers are at or above the call stack's,
and in the stack. -/
theorem pendSps_ge : ∀ {fstk : List FFrame}, Nested FL fstk → ∀ s ∈ pendSps fstk,
    stkSp FL fstk ≤ s ∧ FL.stackLo ≤ s
  | [], _, _, h => by simp [pendSps] at h
  | .internal a .. :: rest, ⟨hf, hn⟩, s, h => by
    have ih := pendSps_ge hn s h
    simp only [fframeAct] at hf
    have := hf.caller; have := hf.hi; have := hf.sp_eq; have := ih.1
    exact ⟨show a.sp ≤ s by omega, ih.2⟩
  | .pending a .. :: rest, ⟨hf, hn⟩, s, h => by
    simp only [pendSps, List.mem_cons] at h
    simp only [fframeAct] at hf
    have := hf.caller; have := hf.hi; have := hf.sp_eq; have := hf.lo
    rcases h with rfl | h
    · exact ⟨Nat.le_refl _, show FL.stackLo ≤ a.sp by omega⟩
    · have ih := pendSps_ge hn s h
      have := ih.1
      exact ⟨show a.sp ≤ s by omega, ih.2⟩

/-- Below the aligned stack pointer of a call stack, no byte lies in a
pending call's argument window. -/
theorem nowin_below {fstk : List FFrame} (hn : Nested FL fstk) {y : Nat} (hy : y < frameBase (stkSp FL fstk)) :
    inWindows FL.top (pendSps fstk) y = false := by
  unfold inWindows
  rw [List.any_eq_false]
  intro s hs
  have := frameBase_mono (pendSps_ge hn s hs).1
  simp only [inWindow, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- The live slot instances of the suspended activations lie in no
pending call's argument window. -/
theorem stk_live_nowin {ta : TA} {m : Mem} :
    ∀ {stk : List Cfg.Frame} {fstk : List FFrame}, StackRel FL ta m stk fstk → Nested FL fstk → PendRoom fstk →
      VaOutStk m stk fstk →
      ∀ {b : BlockId}, b ∈ stkLive stk → ∀ {blk : C.Block}, m.blocks b = some blk → ∀ {x : Nat}, ta b = some x →
        ∀ i, i < blk.size → inWindows FL.top (pendSps fstk) (x + i) = false
  | _, _, .nil, _, _, _, _, hb, _, _, _, _, _, _ => by simp [stkLive] at hb
  | _, _, .internal (a := a) (fa := fa) ha hs, ⟨hf, hn⟩, hr, hv, b, hb, blk, hblk, x, hta, i, hi => by
    simp only [stkLive, List.flatMap_cons, List.mem_append] at hb
    simp only [fframeAct] at hf
    rcases hb with hb | hb
    · rcases act_live ha hf hb hblk hta with h | ⟨vf, hvf, rfl, rfl⟩
      · have := hf.base16; have := hf.caller; have := hf.hi
        exact nowin_below hn (by unfold frameBase; omega)
      · obtain ⟨c, _, _, _, rest, rfl, hcs, hle, hfc, hnr⟩ := ovf_next hs hn (hv.1 : VaOutAt m a fa _) hvf hblk
        try simp only [fframeAct, stkSp] at hcs hle ⊢
        have := hfc.caller; have := hfc.hi; have := hfc.base16
        exact nowin_below hnr (by unfold frameBase; omega)
    · exact stk_live_nowin hs hn hr hv.2 hb hblk hta i hi
  | _, _, .pending (a := a) (fa := fa) ha hs, ⟨hf, hn⟩, ⟨hra, hr⟩, hv, b, hb, blk, hblk, x, hta, i, hi => by
    simp only [stkLive, List.flatMap_cons, List.mem_append] at hb
    simp only [fframeAct] at hf
    simp only [pendSps, inWindows, List.any_cons, Bool.or_eq_false_iff]
    have := hf.base16; have := hf.caller; have := hf.hi; have := hf.sp_eq; have := hf.lo; have := hra.1
    rcases hb with hb | hb
    · have h2 := act_live_room ha hf hra hb hblk hta
      rcases act_live ha hf hb hblk hta with h1 | ⟨vf, hvf, rfl, rfl⟩
      · refine ⟨?_, nowin_below hn (by unfold frameBase; omega)⟩
        simp only [inWindow, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        unfold argWindow at h2 ⊢; omega
      · obtain ⟨c, _, _, _, rest, rfl, hcs, hle, hfc, hnr⟩ := ovf_next hs hn (hv.1 : VaOutAt m a fa _) hvf hblk
        try simp only [fframeAct, stkSp] at hcs hle ⊢
        have := hfc.caller; have := hfc.hi; have := hfc.base16
        refine ⟨?_, nowin_below hnr (by unfold frameBase; omega)⟩
        simp only [inWindow, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        unfold argWindow at h2 ⊢; omega
    · have h1 := stk_live hs hn hv.2 hb hblk hta
      refine ⟨?_, stk_live_nowin hs hn hr hv.2 hb hblk hta i hi⟩
      simp only [inWindow, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      unfold argWindow at *; omega

/-- The frame of a suspended activation that holds a byte of a live slot
instance, outside the activation's argument window if it is pending. -/
theorem stk_live_frame {ta : TA} {m : Mem} :
    ∀ {stk : List Cfg.Frame} {fstk : List FFrame}, StackRel FL ta m stk fstk → Nested FL fstk → PendRoom fstk →
      VaOutStk m stk fstk →
      ∀ {b : BlockId}, b ∈ stkLive stk → ∀ {blk : C.Block}, m.blocks b = some blk → ∀ {x : Nat}, ta b = some x →
        ∀ i, i < blk.size → ∃ fr ∈ fstk, (fframeAct fr).sp ≤ x + i ∧ x + i < (fframeAct fr).base ∧
          ∀ a dst ret f rest term, fr = .pending a dst ret f rest term → inWindow FL.top a.sp (x + i) = false
  | _, _, .nil, _, _, _, _, hb, _, _, _, _, _, _ => by simp [stkLive] at hb
  | _, _, .internal (a := a) (fa := fa) ha hs, ⟨hf, hn⟩, hr, hv, b, hb, blk, hblk, x, hta, i, hi => by
    simp only [stkLive, List.flatMap_cons, List.mem_append] at hb
    simp only [fframeAct] at hf
    rcases hb with hb | hb
    · rcases act_live ha hf hb hblk hta with h | ⟨vf, hvf, rfl, rfl⟩
      · exact ⟨_, List.mem_cons_self, by simp only [fframeAct]; omega, by simp only [fframeAct]; omega,
          fun _ _ _ _ _ _ h => by cases h⟩
      · obtain ⟨c, _, _, _, rest, rfl, hcs, hle, hfc, hnr⟩ := ovf_next hs hn (hv.1 : VaOutAt m a fa _) hvf hblk
        try simp only [fframeAct, stkSp] at hcs hle ⊢
        exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp only [fframeAct]; omega,
          by simp only [fframeAct]; omega, fun _ _ _ _ _ _ h => by cases h⟩
    · obtain ⟨fr, hfr, h⟩ := stk_live_frame hs hn hr hv.2 hb hblk hta i hi
      exact ⟨fr, List.mem_cons_of_mem _ hfr, h⟩
  | _, _, .pending (a := a) (fa := fa) ha hs, ⟨hf, hn⟩, ⟨hra, hr⟩, hv, b, hb, blk, hblk, x, hta, i, hi => by
    simp only [stkLive, List.flatMap_cons, List.mem_append] at hb
    simp only [fframeAct] at hf
    rcases hb with hb | hb
    · have h2 := act_live_room ha hf hra hb hblk hta
      rcases act_live ha hf hb hblk hta with h1 | ⟨vf, hvf, rfl, rfl⟩
      · refine ⟨_, List.mem_cons_self, by simp only [fframeAct]; omega, by simp only [fframeAct]; omega,
          fun a' _ _ _ _ _ h => ?_⟩
        cases h
        simp only [inWindow, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        unfold argWindow at h2 ⊢; omega
      · obtain ⟨c, _, _, _, rest, rfl, hcs, hle, hfc, hnr⟩ := ovf_next hs hn (hv.1 : VaOutAt m a fa _) hvf hblk
        try simp only [fframeAct, stkSp] at hcs hle ⊢
        exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp only [fframeAct]; omega,
          by simp only [fframeAct]; omega, fun _ _ _ _ _ _ h => by cases h⟩
    · obtain ⟨fr, hfr, h⟩ := stk_live_frame hs hn hr hv.2 hb hblk hta i hi
      exact ⟨fr, List.mem_cons_of_mem _ hfr, h⟩

/-- **The live slot instances of the suspended activations are held** by
the calls of the call stack. -/
theorem stk_live_held {ta : TA} {m : Mem} {stk : List Cfg.Frame} {fstk : List FFrame}
    (hs : StackRel FL ta m stk fstk) (hn : Nested FL fstk) (hr : PendRoom fstk) (hv : VaOutStk m stk fstk)
    {out : Option Nat} {B : Nat}
    (hB : B ≤ stkSp FL fstk) (hw : ∀ w, out = some w → w ≤ B) {b : BlockId} (hb : b ∈ stkLive stk)
    {blk : C.Block} (hblk : m.blocks b = some blk) {x : Nat} (hta : ta b = some x) (i : Nat) (hi : i < blk.size) :
    ∃ c ∈ callsOf FL out B fstk, c.Holds (x + i) := by
  obtain ⟨fr, hfr, h1, h2, h3⟩ := stk_live_frame hs hn hr hv hb hblk hta i hi
  exact stk_frame_held hn hr hB hw fr hfr _ h1 h2 h3

/-- **At a wait state, the live slot instances are held** by the calls in
progress (`waitCalls`). -/
theorem wait_live_held {ta : TA} {m : Mem} {stk : List Cfg.Frame} {fstk : List FFrame}
    (hs : StackRel FL ta m stk fstk) (hn : Nested FL fstk) (hr : PendRoom fstk) (hni : NotInternal fstk)
    (hv : VaOutStk m stk fstk)
    {b : BlockId} (hb : b ∈ stkLive stk) {blk : C.Block} (hblk : m.blocks b = some blk) {x : Nat}
    (hta : ta b = some x) (i : Nat) (hi : i < blk.size) : ∃ c ∈ waitCalls FL fstk, c.Holds (x + i) := by
  cases hs with
  | nil => simp [stkLive] at hb
  | internal => exact absurd rfl (hni _ _ _ _ _)
  | @pending _ _ _ _ _ _ _ a fa _ _ ha hs' =>
    obtain ⟨hf, hn'⟩ := hn
    obtain ⟨hra, hr'⟩ := hr
    simp only [fframeAct] at hf
    simp only [stkLive, List.flatMap_cons, List.mem_append] at hb
    have := hf.caller; have := hf.hi; have := hf.lo; have := hf.sp_eq
    rcases hb with hb | hb
    · have h2 := act_live_room ha hf hra hb hblk hta
      rcases act_live ha hf hb hblk hta with h1 | ⟨vf, hvf, rfl, rfl⟩
      · exact pend_frame_held hf hn' (by omega) (by omega)
          (by simp only [inWindow, Bool.and_eq_false_iff, decide_eq_false_iff_not]; unfold argWindow at h2 ⊢; omega)
      · obtain ⟨c, _, _, _, rest, rfl, hcs, hle, hfc, hnr⟩ := ovf_next hs' hn' (hv.1 : VaOutAt m a fa _) hvf hblk
        try simp only [fframeAct, stkSp] at hcs hle ⊢
        exact stk_frame_held (out := some (outWit FL fa.sp)) hn' hr' (by show fa.base ≤ c.sp; omega)
          (fun w h => by cases h; exact outWit_le hra hf.sp_eq (by omega)) _ List.mem_cons_self _
          (by simp only [fframeAct]; omega) (by simp only [fframeAct]; omega) (fun _ _ _ _ _ _ h => by cases h)
    · exact stk_live_held hs' hn' hr' hv.2 (out := some (outWit FL fa.sp)) (by omega)
        (fun w h => by cases h; exact outWit_le hra hf.sp_eq (by omega)) hb hblk hta i hi

/-- **A reserved byte the environment's reads and writes may not touch
is held** by a call
in progress. -/
theorem envReserved_held {fstk : List FFrame} (hn : Nested FL fstk) (hr : PendRoom fstk) (hni : NotInternal fstk)
    {y : Nat} (h : envReserved FL fstk y = true) : ∃ c ∈ waitCalls FL fstk, c.Holds y := by
  refine Classical.byContradiction fun hno => ?_
  have hy : ∀ c ∈ waitCalls FL fstk, ¬ c.Holds y := fun c hc hh => hno ⟨c, hc, hh⟩
  have : envReserved FL fstk y = false := by
    match fstk, hn, hr, hni, hy with
    | [], _, _, _, _ => rfl
    | .internal a dst rest term :: stk', _, _, hni, _ => exact absurd rfl (hni a dst rest term stk')
    | .pending .. :: _, hn, hr, _, hy => exact envReserved_free hn hr hy
  rw [this] at h; cases h

/-- **At a wait state, every live block whose address is unrevealed lies
in the environment's forbidden area** (`C.EnvSpec.area`): the units'
memory, or slot instances the calls in progress hold. -/
theorem wait_covered (hA : ImageAreaOK gs E FL) {ta : TA} {m : Mem} {stk : List Cfg.Frame} {fstk : List FFrame}
    {H : Heap} {log : List Event} (hc : Covered ta m (OwnedStk gs FL))
    (hown : StackOwn FL ta m (stkLive stk) (waitCalls FL fstk)) (hs : StackRel FL ta m stk fstk)
    (hn : Nested FL fstk) (hr : PendRoom fstk) (hni : NotInternal fstk) (hv : VaOutStk m stk fstk)
    (hH : HeapInv gs FL ta m H)
    (hcalls : activeCalls log = waitCalls FL fstk) :
    Covered ta m (fun x => E.area log x ∧ OwnedStk gs FL x) := by
  intro b blk a hb hal hadd hta i hi
  have ho := hc b blk a hb hal hadd hta i hi
  refine ⟨?_, ho⟩
  rcases ho with ho | ⟨h1, h2⟩
  · exact Or.inl (hA _ (.inl ho))
  · rcases hown b blk a hb hal hta with hout | hl | ⟨how, -⟩
    · unfold OutStack at hout; omega
    · obtain ⟨c, hc, hh⟩ := wait_live_held hs hn hr hni hv hl hb hta i hi
      exact Or.inr ⟨c, by rw [hcalls]; exact hc, hh⟩
    · have := hH.revealed b blk hb hal how
      rw [hadd] at this; cases this

/-- A live allocation of the environment that meets no part of
`[FL.stackLo, w)` and starts in the stack lies at or above `w`. -/
theorem env_above {ta : TA} {m : Mem} {f : FMem} {H : Heap} (hI : MemInv ta m f) (hH : HeapInv gs FL ta m H)
    {w : Nat} (hbr : ¬ m.EnvMeets FL.stackLo w) {b : BlockId} {blk : C.Block} (hb : m.blocks b = some blk)
    (hal : blk.alive = true) (how : blk.owner = .envHeap) {x : Nat} (hta : ta b = some x)
    (hlo : FL.stackLo ≤ x) (hpos : 0 < blk.size) : w ≤ x := by
  have hrev := hH.revealed b blk hb hal how
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hrev
  have := hI.revealed b blk a hb ha
  rw [hta] at this; cases this
  exact Classical.byContradiction fun h => hbr ⟨b, blk, x, hb, hal, how, ha, by omega, hpos, by omega, by omega⟩

/-- The reserved bytes of a nested stack lie in the stack, at or above the
aligned stack pointer of its innermost activation. -/
theorem stackReserved_range :
    ∀ {fstk : List FFrame}, Nested FL fstk → ∀ {x : Nat}, stackReserved fstk x = true →
      frameBase (stkSp FL fstk) ≤ x ∧ x < FL.top
  | [], _, _, h => by simp [stackReserved] at h
  | .internal a .. :: rest, ⟨hf, hn⟩, x, h => by
    have htop := stkSp_le_top hn
    simp only [fframeAct] at hf
    have := hf.caller; have := hf.hi; have := hf.sp_eq
    have hb := frameBase_le a.sp
    show frameBase a.sp ≤ x ∧ x < FL.top
    simp only [stackReserved, Bool.or_eq_true] at h
    rcases h with h | h
    · have h := FAct.reserved_bounds h
      exact ⟨by omega, by omega⟩
    · have h3 := stackReserved_range hn h
      have := frameBase_mono (show a.sp ≤ stkSp FL rest by omega)
      exact ⟨by omega, h3.2⟩
  | .pending a .. :: rest, ⟨hf, hn⟩, x, h => by
    have htop := stkSp_le_top hn
    simp only [fframeAct] at hf
    have := hf.caller; have := hf.hi; have := hf.sp_eq
    have hb := frameBase_le a.sp
    show frameBase a.sp ≤ x ∧ x < FL.top
    simp only [stackReserved, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · exact ⟨by omega, by omega⟩
    · have h := FAct.reserved_bounds h
      exact ⟨by omega, by omega⟩
    · have h3 := stackReserved_range hn h
      have := frameBase_mono (show a.sp ≤ stkSp FL rest by omega)
      exact ⟨by omega, h3.2⟩

/-- Read-only bytes are the units'. -/
theorem readOnly_owned {x : Nat} (h : readOnlyB gs FL x = true) : Owned gs FL x := by
  unfold readOnlyB at h
  simp only [List.any_eq_true] at h
  obtain ⟨⟨g, u⟩, hm, y, hy, h⟩ := h
  have hg := List.mk_mem_zipIdx_iff_getElem?.mp hm
  revert h
  split
  · rename_i b hb
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact Or.inr (Or.inl ⟨u, g, y, b, hg, hy, h.1.2, hb, h.2.1, h.2.2⟩)
  · simp

/-- A nonempty block below the stack with no byte in the units' memory
(the profile's exclusion below the stack among them) is outside the
stack and the exclusion. -/
theorem outStack_of (hwf : FL.WF gs) {x n : Nat} (hx : x < FL.stackLo) (hn : 0 < n)
    (h : ∀ i, i < n → ¬ Owned gs FL (x + i)) : OutStack FL x n := by
  have := hwf.stackLo.1; have := hwf.prof.excl
  unfold OutStack
  refine Or.inl (Classical.byContradiction fun h2 => ?_)
  by_cases h3 : FL.stackLo - FL.prof.excl ≤ x
  · exact h 0 hn (Or.inl ⟨by omega, by omega⟩)
  · exact h (FL.stackLo - FL.prof.excl - x) (by omega) (Or.inl ⟨by omega, by omega⟩)


/-! ### After the environment's operations -/

theorem isObject_of_kind {blk blk' : C.Block} (h : blk'.kind = blk.kind) : blk'.isObject = blk.isObject := by
  unfold Block.isObject; rw [h]

theorem writeBytes_isSome {f f' : FMem} {a : Nat} {ws : List (BitVec 8)} (h : writeBytes f a ws = some f') :
    ∀ j, (f' j).isSome = (f j).isSome := by
  intro j
  have hall : ∀ i, i < ws.length → (f (a + i)).isSome := by
    unfold writeBytes at h
    split at h
    · rename_i hc
      intro i hi
      simpa using List.all_eq_true.1 hc i (List.mem_range.2 hi)
    · cases h
  rw [writeBytes_eq h j]
  split
  · rename_i hj
    have := hall (j - a) (by omega)
    rw [show a + (j - a) = j by omega] at this
    rw [this, List.getElem?_eq_getElem (by omega)]; rfl
  · rfl

theorem envOps_isSome {R O W : Nat → Prop} {f f' : FMem} {ops : List EnvOp} (h : Flat.EnvOps R O W f ops f') :
    ∀ j, (f' j).isSome = (f j).isSome := by
  induction h with
  | nil => intro _; rfl
  | read _ _ _ ih => exact ih
  | write _ _ hw _ ih => intro j; rw [ih j, writeBytes_isSome hw j]
  | alloc _ _ ih => exact ih
  | free _ ih => exact ih
  | output _ ih => exact ih
  | input _ ih => exact ih

/-- `VaAt` survives a change of memory that keeps the activation's live
blocks, their sizes and kinds, alive. -/
theorem VaAt.sized {ta ta' : TA} {m m' : Mem} {a : Cfg.Act} {fa : FAct} {vf : VaFrame}
    (h : VaAt ta m a fa vf) (he : MemExt ta ta' m m')
    (hk : ∀ b ∈ a.live, ∀ blk, m.blocks b = some blk → blk.alive = true →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size ∧ blk'.kind = blk.kind ∧ blk'.alive = true) :
    VaAt ta' m' a fa vf := by
  obtain ⟨r, blkR, blkO, hf, hr, hR, hRa, hRo, hRs, hRt, hO, hOa, hOo, hOs, hOt, hne, hRl, hOl, hRn, hOn⟩ := h
  obtain ⟨bR, hR', s1, k1, a1⟩ := hk _ hRl _ hR hRa
  obtain ⟨bO, hO', s2, k2, a2⟩ := hk _ hOl _ hO hOa
  exact ⟨r, bR, bO, hf, hr, hR', a1, by rw [isObject_of_kind k1]; exact hRo, by rw [s1]; exact hRs,
    by rw [he.ta_eq _ (by simp [hR])]; exact hRt, hO', a2, by rw [isObject_of_kind k2]; exact hOo,
    by rw [s2]; exact hOs, by rw [he.ta_eq _ (by simp [hO])]; exact hOt, hne, hRl, hOl, hRn, hOn⟩

theorem Persist.sizes {m m' : Mem} (hp : Persist m m') :
    ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size := fun b blk h => by
  obtain ⟨blk', h', e, -⟩ := hp.kept b blk h
  exact ⟨blk', h', e⟩

theorem actRel_env {ta ta' : TA} {m m' : Mem} {a : Cfg.Act} {fa : FAct} (h : ActRel FL ta m a fa)
    (he : MemExt ta ta' m m') (hp : Persist m m')
    (hlu : ∀ b ∈ a.live, ∀ blk, m.blocks b = some blk → blk.owner ≠ .envHeap) : ActRel FL ta' m' a fa where
  unit := h.unit
  fn := h.fn
  frame := h.frame
  temps := h.temps.ext he
  slots := h.slots.ext he
  live b hb := by
    rcases h.live b hb with ⟨s, d, blk, hs, hd, hblk, hal, ho, hsz⟩ | hv
    · obtain ⟨blk', hb', e1, -, e3, e4, -, e6⟩ := hp.kept b blk hblk
      refine .inl ⟨s, d, blk', hs, hd, hb', by rw [e6 (hlu b hb blk hblk)]; exact hal, ?_, e1.trans hsz⟩
      rw [isObject_of_kind e3]; exact ho
    · exact .inr hv
  liveNodup := h.liveNodup
  slotLive s b hsb := by
    obtain ⟨blk, hb, hl⟩ := h.slotLive s b hsb
    obtain ⟨blk', hb', -, -, -, -, r, -⟩ := hp.kept b blk hb
    exact ⟨blk', hb', fun hal => hl (r hal)⟩
  va vf hvf := VaAt.sized (h.va vf hvf) he fun b hb blk hblk hal => by
    obtain ⟨blk', hb', e1, -, e3, -, -, e6⟩ := hp.kept b blk hblk
    exact ⟨blk', hb', e1, e3, by rw [e6 (hlu b hb blk hblk)]; exact hal⟩
  slotTy b hb s d blk' hs hd hb' := by
    obtain ⟨blk, hblk, -⟩ := h.live_obj hb
    rw [hp.ty b blk blk' hblk hb']; exact h.slotTy b hb s d blk hs hd hblk
  vaTy vf hvf b hb hv blk' hb' := by
    obtain ⟨blk, hblk, -⟩ := h.live_obj hb
    rw [hp.ty b blk blk' hblk hb']; exact h.vaTy vf hvf b hb hv blk hblk
  tmps := h.tmps

theorem stackRel_env {ta ta' : TA} {m m' : Mem} (he : MemExt ta ta' m m') (hp : Persist m m') :
    ∀ {stk fstk}, StackRel FL ta m stk fstk →
      (∀ b ∈ stkLive stk, ∀ blk, m.blocks b = some blk → blk.owner ≠ .envHeap) → StackRel FL ta' m' stk fstk
  | _, _, .nil, _ => .nil
  | _, _, .internal ha hs, hlu => .internal
      (actRel_env ha he hp fun b hb => hlu b (by simp [stkLive, frameAct, hb]))
      (stackRel_env he hp hs fun b hb => hlu b (by simp only [stkLive, List.flatMap_cons, List.mem_append] at hb ⊢; exact .inr hb))
  | _, _, .pending ha hs, hlu => .pending
      (actRel_env ha he hp fun b hb => hlu b (by simp [stkLive, frameAct, hb]))
      (stackRel_env he hp hs fun b hb => hlu b (by simp only [stkLive, List.flatMap_cons, List.mem_append] at hb ⊢; exact .inr hb))

theorem avoids_env {ta ta' : TA} {m m' : Mem} {R : Nat → Bool} {sel : C.Block → Bool} {O : Nat → Prop}
    (h : Avoids ta m R sel) (hRO : ∀ x, R x = true → O x) (he : MemExt ta ta' m m') (hp : Persist m m')
    (hn : NewIn ta' m m' O) (hsel : SelOK sel := by first | exact selOK_wSel | exact selOK_const _) :
    Avoids ta' m' R sel := by
  intro b blk' a i hb' hal ho hs hta hi
  cases hb : m.blocks b with
  | none =>
    have hno := (hn b blk' hb hb').2.2.2 a hta i hi
    cases hR : R (a + i)
    · rfl
    · exact absurd (hRO _ hR) hno
  | some blk =>
    obtain ⟨blk₁, h₁, e1, -, e3, -, e5, -⟩ := hp.kept b blk hb
    rw [hb'] at h₁; cases h₁
    rw [he.ta_eq b (by simp [hb])] at hta
    exact h b blk a i hb (e5 hal) (by rw [← isObject_of_kind e3]; exact ho)
      (by rw [← hsel blk blk' e3 (hp.ty b blk blk' hb hb') e1]; exact hs) hta (e1 ▸ hi)

theorem volAt_env {ta ta' : TA} {m m' : Mem} {V : Nat → Bool} {O : Nat → Prop}
    (h : VolAt ta m V) (hVO : ∀ x, V x = true → O x) (he : MemExt ta ta' m m') (hp : Persist m m')
    (hn : NewIn ta' m m' O) : VolAt ta' m' V := by
  intro b blk' a i hb' hal ho hta hi hv
  cases hb : m.blocks b with
  | none => exact absurd (hVO _ hv) ((hn b blk' hb hb').2.2.2 a hta i hi)
  | some blk =>
    obtain ⟨blk₁, h₁, e1, -, e3, -, e5, -⟩ := hp.kept b blk hb
    rw [hb'] at h₁; cases h₁
    rw [he.ta_eq b (by simp [hb])] at hta
    rw [volBits_congr (hp.ty b blk blk' hb hb') e1]
    exact h b blk a i hb (e5 hal) (by rw [← isObject_of_kind e3]; exact ho) hta (e1 ▸ hi) hv

theorem volCover_env {ta ta' : TA} {m m' : Mem} {V : Nat → Bool} {O : Nat → Prop}
    (h : VolCover ta m V) (he : MemExt ta ta' m m') (hp : Persist m m')
    (hn : NewIn ta' m m' O) : VolCover ta' m' V := by
  intro b blk' a j k hb' hal ho hta hv
  cases hb : m.blocks b with
  | none => exact absurd hv (not_volatileAt_of_ty (.inl (hn b blk' hb hb').2.2.1))
  | some blk =>
    obtain ⟨blk₁, h₁, e1, -, e3, -, e5, -⟩ := hp.kept b blk hb
    rw [hb'] at h₁; cases h₁
    rw [he.ta_eq b (by simp [hb])] at hta
    rw [volatileAt_congr (hp.ty b blk blk' hb hb') e1] at hv
    exact h b blk a j k hb (e5 hal) (by rw [← isObject_of_kind e3]; exact ho) hta hv

theorem volCoverStk_env {ta ta' : TA} {m m' : Mem} {O : Nat → Prop}
    (h : VolCoverStk FL ta m) (he : MemExt ta ta' m m') (hp : Persist m m')
    (hn : NewIn ta' m m' O) : VolCoverStk FL ta' m' := by
  intro b blk' a j k hb' hal ho hta hv
  cases hb : m.blocks b with
  | none => exact absurd hv (not_volatileAt_of_ty (.inl (hn b blk' hb hb').2.2.1))
  | some blk =>
    obtain ⟨blk₁, h₁, e1, -, e3, e4, e5, -⟩ := hp.kept b blk hb
    rw [hb'] at h₁; cases h₁
    rw [he.ta_eq b (by simp [hb])] at hta
    rw [volatileAt_congr (hp.ty b blk blk' hb hb') e1] at hv
    rw [e4]
    exact h b blk a j k hb (e5 hal) (by rw [← isObject_of_kind e3]; exact ho) hta hv

theorem stackOwn_env (hwf : FL.WF gs) {ta ta' : TA} {m m' : Mem} {f' : FMem} {L : List BlockId}
    {C : List ActiveCall} (h : StackOwn FL ta m L C) (hI' : MemInv ta' m' f') (he : MemExt ta ta' m m')
    (hp : Persist m m') (hn : NewIn ta' m m' (fun x => Owned gs FL x ∨ ∃ c ∈ C, c.Holds x)) :
    StackOwn FL ta' m' L C := by
  intro b blk' x hb' hal hta
  cases hb : m.blocks b with
  | none =>
    obtain ⟨how, -, -, hno⟩ := hn b blk' hb hb'
    have hno := hno x hta
    have hpos := hI'.pos b blk' hb'
    by_cases hx : FL.stackLo ≤ x
    · exact .inr (.inr ⟨how, hx, hpos, fun i hi c hc hh => hno i hi (.inr ⟨c, hc, hh⟩)⟩)
    · exact .inl (outStack_of hwf (by omega) hpos fun i hi ho => hno i hi (.inl ho))
  | some blk =>
    obtain ⟨blk₁, h₁, e1, -, -, e4, e5, -⟩ := hp.kept b blk hb
    rw [hb'] at h₁; cases h₁
    rw [he.ta_eq b (by simp [hb])] at hta
    rcases h b blk x hb (e5 hal) hta with h | h | ⟨h1, h2, h3, h4⟩
    · exact .inl (by rw [e1]; exact h)
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨by rw [e4]; exact h1, h2, by rw [e1]; exact h3, fun i hi => h4 i (by rw [← e1]; exact hi)⟩)

theorem funInv_env {genv : C.Sym → Option BlockId} {ta ta' : TA} {m m' : Mem} (h : FunInv genv gs FL ta m)
    (he : MemExt ta ta' m m') (hp : Persist m m') (hn : NewIn ta' m m' (Owned gs FL)) :
    FunInv genv gs FL ta' m' := by
  intro b blk' uo x hb' hk
  cases hb : m.blocks b with
  | none =>
    have := (hn b blk' hb hb').2.1
    unfold Block.isObject at this; rw [hk] at this; cases this
  | some blk =>
    obtain ⟨blk₁, h₁, -, -, e3, e4, -, e6⟩ := hp.kept b blk hb
    rw [hb'] at h₁; cases h₁
    obtain ⟨hal, how, s, hs, hta, hfs, hk'⟩ := h b blk uo x hb (e3 ▸ hk)
    refine ⟨by rw [e6 how]; exact hal, by rw [e4]; exact how, s, hs, ?_, hfs, hk'⟩
    rw [he.ta_eq b (by simp [hb])]; exact hta

/-- The flat memory after the environment's unlisted changes, which touch
only its share of the stack (the free stack and the pending calls'
argument windows, outside its live allocations) and its private bytes,
is related to the source memory: no live object is in either. -/
theorem memInv_scribble {ta : TA} {m : Mem} {f f' : FMem} {stk : List Cfg.Frame} {fstk : List FFrame} {sp : Nat}
    {H : Heap} {C : List ActiveCall} (h16 : FL.stackLo % 16 = 0) (hI : MemInv ta m f) (hst : StackRel FL ta m stk fstk)
    (hg : sp ≤ stkSp FL fstk ∧ Nested FL fstk) (hr : PendRoom fstk) (hown : StackOwn FL ta m (stkLive stk) C)
    (hH : HeapInv gs FL ta m H) (hv : VaOutStk m stk fstk)
    (hm : Scribble (FL.Private (symsOf gs) H) (EnvFree FL.stackLo FL.top sp (pendSps fstk) H) f f') :
    MemInv ta m f' := by
  apply hI.fmem
  intro b blk a i hb hal ho hta hi
  refine (hm (a + i)).2 ?_ (hH.notPrivate hb hal ho hta hi)
  have htop := stkSp_le_top hg.2
  rintro ⟨hfree, hheap⟩
  rcases hown b blk a hb hal hta with h | h | ⟨how, -⟩
  · unfold OutStack at h
    rcases hfree with h1 | h1
    · simp only [below] at h1; omega
    · unfold inWindows at h1
      obtain ⟨s, hs, hw⟩ := List.any_eq_true.1 h1
      have := CallStep.stackLo_le_frameBase h16 (pendSps_ge hg.2 s hs).2
      simp only [inWindow, Bool.and_eq_true, decide_eq_true_eq] at hw
      omega
  · have := stk_live hst hg.2 hv h hb hta
    rcases hfree with h1 | h1
    · simp only [below] at h1; omega
    · rw [stk_live_nowin hst hg.2 hr hv h hb hta i hi] at h1; cases h1
  · have hrec := hH.recorded b blk a hb hal how hta
    have : inHeap H (a + i) = true := by
      simp only [inHeap, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨_, hrec, by omega, by omega⟩
    rw [this] at hheap; cases hheap

/-- The environment's unlisted changes keep the mapping of the stack and
the profile's exclusion below it. -/
theorem scribble_stack {H : Heap} {F : Nat → Prop} {f f' : FMem}
    (hm : Scribble (FL.Private (symsOf gs) H) F f f') {j : Nat} (h1 : FL.stackLo - FL.prof.excl ≤ j)
    (h2 : j < FL.top) : (f' j).isSome = (f j).isSome := by
  by_cases hj : F j
  · exact (hm j).1 hj
  · rw [(hm j).2 hj fun hp => hp.2.1 ⟨h1, h2⟩]

/-- **The environment's operations at a wait state**: the source breaks
its contract, or makes the same operations, keeping the wait state's
relations. -/
theorem wResp (hwf : FL.WF gs) (hA : ImageAreaOK gs E FL) {ta : TA} {fstk : List FFrame} {f : FMem} {sp : Nat}
    {stk : List Cfg.Frame} {m : Mem} {H : Heap} {ops : List EnvOp} {f' : FMem} {log : List Event}
    (hI : MemInv ta m f) (hs : SymRel gs FL ta m) (hst : StackRel FL ta m stk fstk)
    (hfi : FrameInv gs FL ta m (envReserved FL fstk)) (hg : sp ≤ stkSp FL fstk ∧ Nested FL fstk)
    (hr : PendRoom fstk) (hni : NotInternal fstk)
    (hown : StackOwn FL ta m (stkLive stk) (waitCalls FL fstk)) (hcalls : activeCalls log = waitCalls FL fstk)
    (hfn : FunInv (genvOf gs) gs FL ta m) (hH : HeapInv gs FL ta m H)
    (hlu : ∀ b ∈ stkLive stk, ∀ blk, m.blocks b = some blk → blk.owner ≠ .envHeap)
    (hv : VaOutStk m stk fstk) (hR : EnvResp gs FL fstk sp f H ops f') :
    m.EnvBadOps (E.area log) ops ∨ ∃ ta' m', m.EnvOps (E.area log) ops m' ∧ MemInv ta' m' f' ∧
      SymRel gs FL ta' m' ∧ StackRel FL ta' m' stk fstk ∧ FrameInv gs FL ta' m' (envReserved FL fstk) ∧
      StackOwn FL ta' m' (stkLive stk) (waitCalls FL fstk) ∧ FunInv (genvOf gs) gs FL ta' m' ∧
      MemExt ta ta' m m' ∧ Persist m m' ∧ HeapInv gs FL ta' m' (heapAfter H ops) ∧
      ∀ j, FL.stackLo - FL.prof.excl ≤ j → j < FL.top → (f' j).isSome = (f j).isSome := by
  obtain ⟨f₁, f₂, hm₁, hops, hm₂⟩ := hR
  have hIh := memInv_scribble hwf.stackLo.2 hI hst hg hr hown hH hv hm₁
  have hcov := wait_covered hA hfi.covered hown hst hg.2 hr hni hv hH hcalls
  rcases wEnvOps hIh hcov (fun _ h => h.1) hops with hb | ⟨ta', m', hops', hI', he, hc', hp, hn, hH'⟩
  · exact .inl hb
  · have hst' := stackRel_env he hp hst hlu
    have hheld : ∀ x, (∃ c ∈ waitCalls FL fstk, c.Holds x) → E.area log x :=
      fun x h => Or.inr (by rw [hcalls]; exact h)
    have hown' := stackOwn_env hwf hown hI' he hp (hn.mono fun x h => h.elim .inl fun h => .inr (hheld x h))
    have hH₂ := hH' gs FL H (fun y h => Or.inl (hA y (.inr h))) hH
    refine .inr ⟨ta', m', hops', memInv_scribble hwf.stackLo.2 hI' hst' hg hr hown' hH₂ (VaOutStk.sized (Persist.sizes hp) hv) hm₂, hs.ext he, hst',
      ⟨avoids_env hfi.reserved (fun x h => .inr (hheld x (envReserved_held hg.2 hr hni h))) he hp hn,
        avoids_env hfi.readOnly (fun x h => .inl (readOnly_owned h)) he hp hn, hc'.mono fun _ h => h.2,
        volAt_env hfi.vol (fun x h => .inr (.inl (hA x (.inr (hwf.vols x h))))) he hp hn,
        volCoverStk_env hfi.cover he hp hn⟩,
      hown', funInv_env hfn he hp (hn.mono fun x h => .inl h), he, hp, hH₂, ?_⟩
    intro j h1 h2
    rw [scribble_stack hm₂ h1 h2, envOps_isSome hops j, scribble_stack hm₁ h1 h2]

/-! ### ABI values from the environment -/

/-- Source values and flat values, one by one. -/
inductive VRel (ta : TA) (m : Mem) : List Val → List FVal → Prop
  | nil : VRel ta m [] []
  | cons {sv fv svs vs} : TRel ta m fv.1 sv fv.2 → VRel ta m svs vs → VRel ta m (sv :: svs) (fv :: vs)

theorem VRel.drop {ta : TA} {m : Mem} : ∀ (n : Nat) {svs : List Val} {vs : List FVal}, VRel ta m svs vs →
    VRel ta m (svs.drop n) (vs.drop n)
  | 0, _, _, h => h
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons _ h => VRel.drop n h

/-- Related arguments, at the parameters' types (`Func.paramTys`), give
related temporaries at the entry (`Cfg.Temps.start`, `FTemps.start`). -/
theorem VRel.start {ta : TA} {m : Mem} {svs : List Val} {vs : List FVal} (h : VRel ta m svs vs)
    (r : Option ATemp) {rest : List Sty} (hty : vs.map (·.1) = resTys r ++ rest) :
    TempsRel ta m (Cfg.Temps.start r svs) (FTemps.start r vs) := by
  refine tempsRel_start fun x v vs' hr hv => ?_
  subst hr hv
  cases vs with
  | nil => cases h
  | cons fv ws =>
    obtain ⟨t, w⟩ := fv
    cases h with
    | cons hv' _ =>
      simp only [List.map_cons, resTys_some, List.cons_append, List.cons.injEq] at hty
      obtain ⟨rfl, -⟩ := hty
      exact ⟨w, ws, rfl, hv'⟩

theorem VRel.ext {ta ta' : TA} {m m' : Mem} (h : MemExt ta ta' m m') :
    ∀ {svs vs}, VRel ta m svs vs → VRel ta' m' svs vs
  | _, _, .nil => .nil
  | _, _, .cons hv hs => .cons (hv.ext h) (VRel.ext h hs)

theorem ofAbi_sim {ta : TA} {m : Mem} {f : FMem} (hI : MemInv ta m f) {t : Sty} {fn : Bool} {a : AbiVal}
    {x : BitVec t.width} (h : ofAbi t a = some x) :
    ∃ m₂ v, Cfg.OfAbi m ⟨t, fn⟩ a m₂ v ∧ TRel ta m₂ t v x ∧ m₂.blocks = m.blocks ∧ MemInv ta m₂ f := by
  cases t with
  | int bw s =>
    cases a with
    | agg => simp [ofAbi] at h
    | unread => cases h
    | sse => cases h
    | mk w v =>
      simp only [ofAbi] at h
      split at h
      · rename_i hw
        subst hw
        cases h
        refine ⟨m, _, .int, ⟨?_, (fun i e => by cases e; rfl), (fun _ e => by cases e), trivial⟩, rfl, hI⟩
        cases s <;> simp [ValRel]
      · cases h
  | ptr =>
    cases a with
    | agg => simp [ofAbi] at h
    | unread => cases h
    | sse => cases h
    | mk w v =>
      simp only [ofAbi] at h
      split at h
      · rename_i hw
        subst hw
        cases h
        cases fn
        · obtain ⟨p, hp⟩ := hI.intToPtr_exists v
          have ht := (MemExt.ofBlocks (ta := ta) (m' := m.bumpAmb) rfl).ptrTgt (hI.intToPtr_tgt hp)
          refine ⟨m.bumpAmb, _, .ptr hp, ?_, rfl, hI.bumpAmb⟩
          have := trel_ptr ht
          simpa using this
        · obtain ⟨p, hp⟩ := hI.intToFunPtr_exists v
          refine ⟨m, _, .fnPtr hp, ?_, rfl, hI⟩
          have := trel_ptr (hI.intToFunPtr_tgt hp)
          simpa using this
      · cases h
  | flt fm =>
    cases a with
    | agg => simp [ofAbi] at h
    | unread => cases h
    | mk => cases h
    | sse w v =>
      simp only [ofAbi] at h
      split at h
      · rename_i hw
        subst hw
        cases h
        cases fm
        · exact ⟨m, _, .f32, trel_fltVal .f32 v, rfl, hI⟩
        · exact ⟨m, _, .f64, trel_fltVal .f64 v, rfl, hI⟩
      · cases h

theorem ofAbiList_sim {ta : TA} {f : FMem} :
    ∀ {m : Mem}, MemInv ta m f → ∀ {ts : List AbiTy} {as : List AbiVal} {vs : List FVal},
      ofAbiList (ts.map (·.ty)) as = some vs →
      ∃ m₂ svs, Cfg.OfAbiList m ts as m₂ svs ∧ m₂.blocks = m.blocks ∧ MemInv ta m₂ f ∧ vs.map (·.1) = ts.map (·.ty) ∧
        VRel ta m₂ svs vs
  | m, hI, [], [], vs, h => by
    simp [ofAbiList] at h; subst h
    exact ⟨m, [], .nil, rfl, hI, rfl, .nil⟩
  | m, hI, ⟨t, fn⟩ :: ts, a :: as, vs, h => by
    simp only [List.map_cons, ofAbiList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, xs, hxs, rfl⟩ := h
    obtain ⟨m₁, v, h₁, hv, hb₁, hI₁⟩ := ofAbi_sim hI hx
    obtain ⟨m₂, svs, h₂, hb₂, hI₂, hmap, hall⟩ := ofAbiList_sim hI₁ hxs
    exact ⟨m₂, v :: svs, .cons h₁ h₂, hb₂.trans hb₁, hI₂, by simp [hmap],
      .cons (hv.ext (MemExt.ofBlocks hb₂)) hall⟩
  | _, _, [], _ :: _, _, h => by simp [ofAbiList] at h
  | _, _, _ :: _, [], _, h => by simp [ofAbiList] at h

theorem ofAbi_some {m m₂ : Mem} {t : AbiTy} {a : AbiVal} {v : Val} (h : Cfg.OfAbi m t a m₂ v) :
    (ofAbi t.ty a).isSome := by
  cases h <;> simp [ofAbi]

theorem ofAbiList_some : ∀ {m m₂ : Mem} {ts : List AbiTy} {as : List AbiVal} {vs : List Val},
    Cfg.OfAbiList m ts as m₂ vs → (ofAbiList (ts.map (·.ty)) as).isSome
  | _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, .cons h hs => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (ofAbi_some h)
    obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.1 (ofAbiList_some hs)
    simp [ofAbiList, hx, hxs]

theorem ofAbiRet_some {m m₂ : Mem} {t : Option AbiTy} {a : Option AbiVal} {v : Val} (h : Cfg.OfAbiRet m t a m₂ v) :
    (ofAbiRet (t.map (·.ty)) a).isSome := by
  cases h with
  | void => rfl
  | val h =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (ofAbi_some h)
    simp [ofAbiRet, hx]

/-! ### Binding the parameters of a call from the environment -/

/-- The blocks of `m` are in `m'` with the same shape, kind, owner and
lifetime. -/
structure Kept (m m' : Mem) : Prop where
  kept : ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size ∧
    blk'.align = blk.align ∧ blk'.alive = blk.alive ∧ blk'.kind = blk.kind ∧ blk'.owner = blk.owner ∧
    (blk'.addr = none → blk.addr = none)
  /-- Every block keeps its declared type. -/
  ty : ∀ b blk blk', m.blocks b = some blk → m'.blocks b = some blk' → blk'.ty = blk.ty

namespace Kept

theorem refl (m : Mem) : Kept m m :=
  ⟨fun _ blk h => ⟨blk, h, rfl, rfl, rfl, rfl, rfl, id⟩, fun _ _ _ h h' => by rw [h] at h'; cases h'; rfl⟩

theorem trans {m m₁ m₂ : Mem} (h₁ : Kept m m₁) (h₂ : Kept m₁ m₂) : Kept m m₂ :=
  ⟨fun b blk h => by
    obtain ⟨b₁, h₁', e1, e2, e3, e4, e5, e6⟩ := h₁.kept b blk h
    obtain ⟨b₂, h₂', f1, f2, f3, f4, f5, f6⟩ := h₂.kept b b₁ h₁'
    exact ⟨b₂, h₂', f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5, fun h => e6 (f6 h)⟩,
  fun b blk blk₂ hb hb₂ => by
    obtain ⟨blk₁, hb₁, -⟩ := h₁.kept b blk hb
    exact (h₂.ty b blk₁ blk₂ hb₁ hb₂).trans (h₁.ty b blk blk₁ hb hb₁)⟩

theorem ofKeeps {m m' : Mem} (h : Keeps m m') : Kept m m' :=
  ⟨fun b blk hb => by
    obtain ⟨blk', h', e1, e2, e3, e4, e5, e6⟩ := h.kept b blk hb
    exact ⟨blk', h', e1, e2, e3, e4, e5, e6⟩, h.ty⟩

theorem ofBlocks {m m' : Mem} (h : m'.blocks = m.blocks) : Kept m m' := ofKeeps (Keeps.ofBlocks h)

theorem alloc {ta : TA} {m : Mem} {f : FMem} (hI : MemInv ta m f) (n al : Nat) (ty : DeclTy) (kind : BlockKind)
    (owner : Owner) {rl : Bool} : Kept m (m.alloc n al ty kind owner rl).1 :=
  ⟨fun b blk hb => ⟨blk, by simp [alloc_blocks, hI.ne_next hb, hb], rfl, rfl, rfl, rfl, rfl, id⟩,
    fun b blk blk' hb hb' => by simp [alloc_blocks, hI.ne_next hb, hb] at hb'; cases hb'; rfl⟩

theorem persist {m m' : Mem} (h : Kept m m') : Persist m m' :=
  ⟨fun b blk hb => by
    obtain ⟨blk', h', e1, e2, e3, e4, e5, -⟩ := h.kept b blk hb
    exact ⟨blk', h', e1, e2, e4, e5, fun h => e3 ▸ h, fun _ => e3⟩, h.ty⟩

theorem actRel {ta ta' : TA} {m m' : Mem} {a : Cfg.Act} {fa : FAct} (hk : Kept m m') (h : ActRel FL ta m a fa)
    (he : MemExt ta ta' m m') : ActRel FL ta' m' a fa where
  unit := h.unit
  fn := h.fn
  frame := h.frame
  temps := h.temps.ext he
  slots := h.slots.ext he
  live b hb := by
    rcases h.live b hb with ⟨s, d, blk, hs, hd, hblk, hal, ho, hsz⟩ | hv
    · obtain ⟨blk', hb', e1, -, e3, e4, -, -⟩ := hk.kept b blk hblk
      exact .inl ⟨s, d, blk', hs, hd, hb', e3 ▸ hal, by rw [isObject_of_kind e4]; exact ho, e1.trans hsz⟩
    · exact .inr hv
  liveNodup := h.liveNodup
  slotLive s b hsb := by
    obtain ⟨blk, hb, hl⟩ := h.slotLive s b hsb
    obtain ⟨blk', hb', -, -, e3, -⟩ := hk.kept b blk hb
    exact ⟨blk', hb', fun hal => hl (e3 ▸ hal)⟩
  va vf hvf := VaAt.sized (h.va vf hvf) he fun b _ blk hblk hal => by
    obtain ⟨blk', hb', e1, -, e3, e4, -, -⟩ := hk.kept b blk hblk
    exact ⟨blk', hb', e1, e4, by rw [e3]; exact hal⟩
  slotTy b hb s d blk' hs hd hb' := by
    obtain ⟨blk, hblk, -⟩ := h.live_obj hb
    rw [hk.ty b blk blk' hblk hb']; exact h.slotTy b hb s d blk hs hd hblk
  vaTy vf hvf b hb hv blk' hb' := by
    obtain ⟨blk, hblk, -⟩ := h.live_obj hb
    rw [hk.ty b blk blk' hblk hb']; exact h.vaTy vf hvf b hb hv blk hblk
  tmps := h.tmps

theorem stackRel {ta ta' : TA} {m m' : Mem} (hk : Kept m m') (he : MemExt ta ta' m m') :
    ∀ {stk fstk}, StackRel FL ta m stk fstk → StackRel FL ta' m' stk fstk
  | _, _, .nil => .nil
  | _, _, .internal ha hs => .internal (hk.actRel ha he) (Kept.stackRel hk he hs)
  | _, _, .pending ha hs => .pending (hk.actRel ha he) (Kept.stackRel hk he hs)

end Kept

section Bind

variable (fn : Func) (fl : FrameLayout) (base : Nat)

/-- Block `b` is a new instance of parameter slot `s`, at the slot's
address in the frame with base `base`. -/
def NewSlot (u : Nat) (ta : TA) (m : Mem) (b : BlockId) (s : SlotId) : Prop :=
  ∃ d blk o, fn.slotDecl s = some d ∧ m.blocks b = some blk ∧ blk.alive = true ∧ blk.kind = .object true ∧
    blk.owner = .unit ∧ blk.size = d.size ∧ fl.slotOff s = some o ∧ ta b = some (base - o) ∧
    blk.ty = fn.tables.declTy u d.type

variable {fn fl base}

theorem NewSlot.mono {u : Nat} {ta ta' : TA} {m m' : Mem} {b : BlockId} {s : SlotId} (h : NewSlot fn fl base u ta m b s)
    (he : MemExt ta ta' m m') (hk : Kept m m') : NewSlot fn fl base u ta' m' b s := by
  obtain ⟨d, blk, o, hd, hb, hal, hk', how, hsz, ho, hta, hty⟩ := h
  obtain ⟨blk', hb', e1, -, e3, e4, e5, -⟩ := hk.kept b blk hb
  exact ⟨d, blk', o, hd, hb', e3 ▸ hal, e4 ▸ hk', e5 ▸ how, e1 ▸ hsz, ho, by rw [he.ta_eq b (by simp [hb])]; exact hta,
    (hk.ty b blk blk' hb hb').trans hty⟩

theorem setSlot_ne {σ : SlotId → Option BlockId} {s s' : SlotId} {b : BlockId} (h : s' ≠ s) :
    setSlot σ s b s' = σ s' := by simp [setSlot, h]

theorem setSlot_self (σ : SlotId → Option BlockId) (s : SlotId) (b : BlockId) : setSlot σ s b s = some b := by
  simp [setSlot]

theorem mod_sub {a b k : Nat} (ha : a % k = 0) (hb : b % k = 0) (_hle : b ≤ a) : (a - b) % k = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb))

/-- **Binding parameters**: the source's allocations and stores of the
parameters are the flat machine's writes to the frame's slots. -/
theorem bindParams_sim {u : Nat} {P : FlatProfile} (hfl : fl.WF P fn) (hposd : ∀ d ∈ fn.slots, 0 < d.size)
    (hbase : FL.stackLo + fl.size ≤ base) (hb16 : base % 16 = 0) (htop : base ≤ FL.top) (h64 : FL.top ≤ Mem.addrBound)
    (hlo : 16 ≤ FL.stackLo) :
    ∀ {σ m ps svs σ' m' bs}, BindParams fn u σ m ps svs σ' m' bs →
      ∀ {ta : TA} {f : FMem} {fvs : List FVal} {f' : FMem}, MemInv ta m f → StackMapped FL f →
        (ps.map (·.1)).Nodup →
        (∀ p ∈ ps, ∀ d o, fn.slotDecl p.1 = some d → fl.slotOff p.1 = some o →
          Clear ta m (base - o) (base - o + d.size)) →
        AddrRel ta m σ (slotAddrAt fl base) → VRel ta m svs fvs →
        bindParams (slotAddrAt fl base) f ps fvs = some f' →
        ∃ ta', MemInv ta' m' f' ∧ MemExt ta ta' m m' ∧ Kept m m' ∧ StackMapped FL f' ∧
          AddrRel ta' m' σ' (slotAddrAt fl base) ∧ (∀ s, s ∉ ps.map (·.1) → σ' s = σ s) ∧
          (∀ b blk', m'.blocks b = some blk' → m.blocks b = none → b ∈ bs) ∧ (∀ b ∈ bs, m.blocks b = none) ∧
          bs.Nodup ∧ (∀ b ∈ bs, ∃ s ∈ ps.map (·.1), σ' s = some b ∧ NewSlot fn fl base u ta' m' b s) ∧
          ∀ s b, σ' s = some b → σ s = some b ∨ b ∈ bs := by
  intro σ m ps svs σ' m' bs hB
  induction hB with
  | nil =>
    intro ta f fvs f' hI hmap _ _ hσ hvr hf
    cases hvr
    simp [bindParams] at hf; subst hf
    refine ⟨ta, hI, MemExt.refl ta _, Kept.refl _, hmap, hσ, (fun _ _ => rfl), (fun b blk' h h' => ?_),
      (fun _ h => by cases h), List.nodup_nil, (fun _ h => by cases h), fun _ _ h => .inl h⟩
    rw [h] at h'; cases h'
  | @cons σ m s t ps v vs d m₂ σ₁ m' bs hd _ hS hB ih =>
    intro ta f fvs f' hI hmap hnd hcl hσ hvr hf
    cases hvr with
    | cons hv hvr' =>
    rename_i fv fvs'
    obtain ⟨t', w⟩ := fv
    simp only [bindParams] at hf
    split at hf
    · rename_i ht
      subst ht
      cases hx : slotAddrAt fl base s with
      | none => simp [hx] at hf
      | some x =>
      cases hw : writeBytes f x (bytesOf w (t'.width / 8)) with
      | none => simp [hx, hw] at hf
      | some f₁ =>
      simp only [hx, hw, Option.bind_eq_bind, Option.bind_some] at hf
      obtain ⟨hdm, rfl⟩ := slotDecl_mem hd
      obtain ⟨o, hso, rfl, ho1, ho2⟩ := slotAddr_in hfl hd hx
      obtain ⟨o', ho', -, -, -, h16, hoal⟩ := hfl.slotRet d hdm
      rw [hso] at ho'; cases ho'
      have hpos := hposd d hdm
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hclear := hcl (d.id, t') (by simp) d o hd hso
      have hal : (base - o) % d.align = 0 :=
        mod_sub (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h16) (Nat.dvd_of_mod_eq_zero hb16)))
          hoal (by omega)
      have hmapx : ∀ i, i < d.size → (f (base - o + i)).isSome := fun i hi => hmap _ (by omega) (by omega)
      have hI₀ := hI.allocAt (al := d.align) (ty := fn.tables.declTy u d.type) (kind := .object true) (owner := .unit) (rl := false) hpos hal (by omega)
        (by omega) hclear hmapx
      have hext₀ := hI.memExt_alloc (base - o) d.size d.align (fn.tables.declTy u d.type) (.object true) .unit (rl := false)
      have hk₀ := Kept.alloc hI d.size d.align (fn.tables.declTy u d.type) (.object true) .unit (rl := false)
      have hblk₀ : (m.alloc d.size d.align (fn.tables.declTy u d.type) (.object true) .unit false).1.blocks m.next = some (newBlock m d.size d.align (fn.tables.declTy u d.type) (.object true) .unit false) := by
        simp [alloc_blocks]
      have hp : PtrTgt (extTa ta m.next (base - o)) (m.alloc d.size d.align (fn.tables.declTy u d.type) (.object true) .unit false).1 (.blk m.next 0 .whole) (base - o) :=
        ⟨_, base - o, hblk₀, by simp [extTa], Nat.zero_le _, rfl⟩
      have hS' : Mem.Initialise (m.alloc d.size d.align (fn.tables.declTy u d.type) (.object true) .unit false).1 (Cfg.chunkOf t') d.align (.blk m.next 0 .whole) v m.next 0 m₂ := by
        simpa using hS
      obtain ⟨f₁', hw', hI₂, hext₂⟩ := hI₀.init_n (chunk_ne_bool t') (width_eq t') hp (hv.ext hext₀).1 hS'
      rw [chunk_size] at hw'
      rw [hw] at hw'; cases hw'
      obtain ⟨-, -, -, -, -, -, -, -, hkS⟩ := hI₀.init_loc hp hS'
      have hk₂ : Kept m m₂ := hk₀.trans (Kept.ofKeeps hkS)
      have hext₀₂ : MemExt ta (extTa ta m.next (base - o)) m m₂ := hext₀.trans hext₂
      obtain ⟨blk₂, hb₂, e1, -, e3, e4, e5, -⟩ := hkS.kept _ _ hblk₀
      simp only [newBlock] at e1 e3 e4 e5
      have hcls : ∀ b blk, m₂.blocks b = some blk → b = m.next ∨
          (b ≠ m.next ∧ ∃ blk₀, m.blocks b = some blk₀ ∧ blk.size = blk₀.size ∧ blk.alive = blk₀.alive) := by
        intro b blk h
        by_cases hbb : b = m.next
        · exact .inl hbb
        · refine .inr ⟨hbb, ?_⟩
          cases ha : (m.alloc d.size d.align (fn.tables.declTy u d.type) (.object true) .unit false).1.blocks b with
          | none => rw [hkS.gone b ha] at h; cases h
          | some blka =>
            obtain ⟨blk', h', f1, -, f3, -, -, -⟩ := hkS.kept b blka ha
            rw [h] at h'; cases h'
            simp only [alloc_blocks, hbb, ite_false] at ha
            exact ⟨blka, ha, f1, f3⟩
      have hmap₁ : StackMapped FL f₁ := fun y h1 h2 => by rw [writeBytes_isSome hw y]; exact hmap y h1 h2
      have hcl₁ : ∀ p ∈ ps, ∀ d' o', fn.slotDecl p.1 = some d' → fl.slotOff p.1 = some o' →
          Clear (extTa ta m.next (base - o)) m₂ (base - o') (base - o' + d'.size) := by
        intro p hp d' o' hd' ho' b blk a hb hal' hta
        rcases hcls b blk hb with rfl | ⟨hbb, blk₀, hb₀, f1, f3⟩
        · rw [hb₂] at hb; cases hb
          simp [extTa] at hta; subst hta
          obtain ⟨hdm', hid'⟩ := slotDecl_mem hd'
          have hne : d.id ≠ d'.id := by
            rw [hid']; intro h; exact hnd.1 (h ▸ List.mem_map_of_mem hp)
          obtain ⟨o'', ho'', -, ho''2, -⟩ := hfl.slotRet d' hdm'
          rw [hid', ho'] at ho''; cases ho''
          have := hfl.disjoint d hdm d' hdm' hne o o' hso (by rw [hid']; exact ho')
          unfold Meets at this
          omega
        · simp only [extTa, hbb, ite_false] at hta
          rw [f1]
          exact hcl p (List.mem_cons_of_mem _ hp) d' o' hd' ho' b blk₀ a hb₀ (f3 ▸ hal') hta
      have hσ₁ : AddrRel (extTa ta m.next (base - o)) m₂ (setSlot σ d.id m.next) (slotAddrAt fl base) := by
        intro g b hg
        by_cases hgd : g = d.id
        · subst hgd; rw [setSlot_self] at hg; cases hg
          exact ⟨blk₂, base - o, hb₂, by simp [extTa], hx⟩
        · rw [setSlot_ne hgd] at hg
          exact hσ.ext hext₀₂ g b hg
      obtain ⟨ta', hI', hext', hk', hmap', hσ', hσeq, hnew, hbsnone, hnd', hns, hσo⟩ :=
        ih hI₂ hmap₁ hnd.2 hcl₁ hσ₁ (hvr'.ext hext₀₂) hf
      have hns₀ : NewSlot fn fl base u (extTa ta m.next (base - o)) m₂ m.next d.id :=
        ⟨d, blk₂, o, hd, hb₂, e3, e4, e5, e1, hso, by simp [extTa],
          by rw [hkS.ty _ _ _ hblk₀ hb₂]; rfl⟩
      have hbn : ∀ b, m₂.blocks b = none → m.blocks b = none := fun b h => by
        cases h' : m.blocks b with
        | none => rfl
        | some blk =>
          obtain ⟨_, h'', -⟩ := hk₂.kept b blk h'
          rw [h] at h''; cases h''
      refine ⟨ta', hI', hext₀₂.trans hext', hk₂.trans hk', hmap', hσ', fun s' hs' => ?_, fun b blk' hb' hbm => ?_,
        fun b hb => ?_, ?_, fun b hb => ?_, fun s' b h => ?_⟩
      · simp only [List.map_cons, List.mem_cons, not_or] at hs'
        rw [hσeq s' hs'.2, setSlot_ne hs'.1]
      · cases h2 : m₂.blocks b with
        | none => exact List.mem_cons_of_mem _ (hnew b blk' hb' h2)
        | some blk₂' =>
          rcases hcls b blk₂' h2 with rfl | ⟨-, blk₀, hb₀, -⟩
          · exact List.mem_cons_self
          · rw [hb₀] at hbm; cases hbm
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact hI.next_fresh
        · exact hbn b (hbsnone b hb)
      · refine List.nodup_cons.2 ⟨fun h => ?_, hnd'⟩
        have := hbsnone _ h
        simp only [alloc_id, hb₂] at this; cases this
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact ⟨d.id, by simp, by rw [hσeq d.id hnd.1, setSlot_self], hns₀.mono hext' hk'⟩
        · obtain ⟨s', hs', h1, h2⟩ := hns b hb
          exact ⟨s', by simp only [List.map_cons, List.mem_cons]; exact .inr hs', h1, h2⟩
      · rcases hσo s' b h with h | h
        · by_cases hgd : s' = d.id
          · subst hgd; rw [setSlot_self] at h; cases h; exact .inr List.mem_cons_self
          · rw [setSlot_ne hgd] at h; exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
    · cases hf

end Bind

/-! ### Operations the flat machine rejects -/

theorem badOps_head {A : Nat → Prop} {m : Mem} {op : EnvOp} {ops : List EnvOp} (h : m.EnvBadOps A [op]) :
    m.EnvBadOps A (op :: ops) := by
  cases h with
  | readBad h => exact .readBad h
  | read _ h => cases h
  | writeBad h => exact .writeBad h
  | write _ _ h => cases h
  | allocBad h => exact .allocBad h
  | alloc _ _ _ _ _ h => cases h
  | freeBad h => exact .freeBad h
  | free _ _ _ _ h => cases h
  | output h => cases h
  | input h => cases h
  | threadStart => exact .threadStart
  | threadExit => exact .threadExit
  | loaderWriteBad h => exact .loaderWriteBad h
  | loaderWrite _ _ _ _ _ _ h => cases h
  | handoffBad h => exact .handoffBad h
  | handoff _ _ h => cases h

theorem badOps_step {A : Nat → Prop} {m m₁ : Mem} {op : EnvOp} {ops : List EnvOp} (h : m.EnvOps A [op] m₁)
    (hb : m₁.EnvBadOps A ops) : m.EnvBadOps A (op :: ops) := by
  cases h with
  | read hok h => cases h; exact .read hok hb
  | write he hw h => cases h; exact .write he hw hb
  | alloc hn hnA hblk hva hk h => cases h; exact .alloc hn hnA hblk hva hk hb
  | free hb' hal hown hadd h => cases h; exact .free hb' hal hown hadd hb
  | output h => cases h; exact .output hb
  | input h => cases h; exact .input hb
  | loaderWrite h0 hbk hd hal ho hw h => cases h; exact .loaderWrite h0 hbk hd hal ho hw hb
  | handoff hl h0 h => cases h; exact .handoff hl h0 hb

/-- **Rejected operations**: an operation sequence the flat environment
may not make is a contract violation of the source, given that no live
object meets a reserved byte and no writable one a read-only byte, and
that the source's forbidden area `A` covers `O` and the bytes `Q` of the
blocks whose address is unrevealed. -/
theorem wEnvBadOps {R W : Nat → Bool} {A O Q : Nat → Prop}
    (hA : ∀ x, O x → A x) (hQ : ∀ x, Q x → A x)
    (hRO : ∀ x, R x = true → O x ∨ A x) (hWO : ∀ x, W x = true → O x ∨ A x) {f : FMem} {ops : List EnvOp}
    (hops : Flat.EnvBadOps (fun x => R x = true) O (fun x => W x = true) f ops) :
    ∀ {ta : TA} {m : Mem}, MemInv ta m f → Covered ta m Q → Avoids ta m R (fun _ => true) →
      Avoids ta m W wSel → m.EnvBadOps A ops := by
  induction hops with
  | @readBad f₀ a v ops h =>
    intro ta m hI _ hR _
    refine .readBad fun b blk base he => ?_
    obtain ⟨hb, hal, ho, -, hadd, h1, h2⟩ := he
    have hta := hI.revealed b blk base hb hadd
    rcases h with h | h
    · have := hR b blk base (a - base) hb hal ho rfl hta (by omega)
      rw [show base + (a - base) = a by omega, h] at this; cases this
    · obtain ⟨w, hw, -⟩ := hI.contents b blk base (a - base) hb hal ho hta (by omega)
      rw [show base + (a - base) = a by omega, h] at hw; cases hw
  | @read f₀ a v ops h1 h2 _ ih =>
    intro ta m hI hc hR hW
    rcases wEnvOps hI hc hQ (Flat.EnvOps.read (R := fun x => R x = true) (O := O) (W := fun x => W x = true) h1 h2 .nil)
      with hb | ⟨ta', m₁, hops', hI', he, hc', hp, hn, -⟩
    · exact badOps_head hb
    · exact badOps_step hops' (ih hI' hc' (avoids_env hR hRO he hp hn) (avoids_env hW hWO he hp hn))
  | @writeBad f₀ a v ops h =>
    intro ta m hI _ hR hW
    refine .writeBad fun b blk base he hwr => ?_
    obtain ⟨hb, hal, ho, -, hadd, h1, h2⟩ := he
    have hta := hI.revealed b blk base hb hadd
    rcases h with h | h | h
    · have := hR b blk base (a - base) hb hal ho rfl hta (by omega)
      rw [show base + (a - base) = a by omega, h] at this; cases this
    · have := hW b blk base (a - base) hb hal ho (wSel_of_writableBytes hwr (by omega) (by omega)) hta (by omega)
      rw [show base + (a - base) = a by omega, h] at this; cases this
    · obtain ⟨w, hw, -⟩ := hI.contents b blk base (a - base) hb hal ho hta (by omega)
      rw [show base + (a - base) = a by omega, h] at hw; cases hw
  | @write f₀ f₁ a v ops h1 h2 h3 _ ih =>
    intro ta m hI hc hR hW
    rcases wEnvOps hI hc hQ (Flat.EnvOps.write (R := fun x => R x = true) (O := O) (W := fun x => W x = true) h1 h2 h3 .nil)
      with hb | ⟨ta', m₁, hops', hI', he, hc', hp, hn, -⟩
    · exact badOps_head hb
    · exact badOps_step hops' (ih hI' hc' (avoids_env hR hRO he hp hn) (avoids_env hW hWO he hp hn))
  | @allocBad f₀ a n ops h =>
    intro ta m _ _ _ _
    obtain ⟨i, hi, h⟩ := h
    exact .allocBad (.inr (.inl ⟨i, hi, hA _ h⟩))
  | @alloc f₀ a n ops h1 _ ih =>
    intro ta m hI hc hR hW
    rcases wEnvOps hI hc hQ (Flat.EnvOps.alloc (R := fun x => R x = true) (O := O) (W := fun x => W x = true) h1 .nil)
      with hb | ⟨ta', m₁, hops', hI', he, hc', hp, hn, -⟩
    · exact badOps_head hb
    · exact badOps_step hops' (ih hI' hc' (avoids_env hR hRO he hp hn) (avoids_env hW hWO he hp hn))
  | output _ ih =>
    intro ta m hI hc hR hW
    exact .output (ih hI hc hR hW)
  | input _ ih =>
    intro ta m hI hc hR hW
    exact .input (ih hI hc hR hW)
  | @free f₀ a ops _ ih =>
    intro ta m hI hc hR hW
    rcases wEnvOps hI hc hQ (Flat.EnvOps.free (R := fun x => R x = true) (O := O) (W := fun x => W x = true) (a := a) .nil)
      with hb | ⟨ta', m₁, hops', hI', he, hc', hp, hn, -⟩
    · exact badOps_head hb
    · exact badOps_step hops' (ih hI' hc' (avoids_env hR hRO he hp hn) (avoids_env hW hWO he hp hn))

/-- A flat response the environment may not make is a source contract
violation. -/
theorem respBad (h16 : FL.stackLo % 16 = 0) (hA : ImageAreaOK gs E FL) {ta : TA} {fstk : List FFrame} {f : FMem} {sp : Nat}
    {stk : List Cfg.Frame} {m : Mem} {H : Heap} {ops : List EnvOp} {log : List Event} (hI : MemInv ta m f)
    (hst : StackRel FL ta m stk fstk) (hfi : FrameInv gs FL ta m (envReserved FL fstk))
    (hg : sp ≤ stkSp FL fstk ∧ Nested FL fstk) (hr : PendRoom fstk) (hni : NotInternal fstk)
    (hown : StackOwn FL ta m (stkLive stk) (waitCalls FL fstk)) (hcalls : activeCalls log = waitCalls FL fstk)
    (hH : HeapInv gs FL ta m H) (hv : VaOutStk m stk fstk) (hR : EnvRespBad gs FL fstk sp f H ops) :
    m.EnvBadOps (E.area log) ops := by
  obtain ⟨mh, hm, hops⟩ := hR
  exact wEnvBadOps (fun x h => Or.inl (hA x (.inl h))) (fun _ h => h.1)
    (fun x h => .inr (Or.inr (by rw [hcalls]; exact envReserved_held hg.2 hr hni h)))
    (fun x h => .inl (readOnly_owned h)) hops (memInv_scribble h16 hI hst hg hr hown hH hv hm)
    (wait_covered hA hfi.covered hown hst hg.2 hr hni hv hH hcalls) hfi.reserved hfi.readOnly

/-! ### Functions, frames and steps -/

theorem inj_of_nodup_map {α β : Type} {g : α → β} :
    ∀ {l : List α}, (l.map g).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → g x = g y → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | z :: l, h, x, y, hx, hy, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · exact absurd he.symm (h.1 y hy')
    · exact absurd he (h.1 x hx')
    · exact inj_of_nodup_map h.2 hx' hy' he

theorem funcIn_spec {u : Nat} {f : String} {fn : Func} (h : Cfg.funcIn gs u f = some fn) :
    ∃ g, gs[u]? = some g ∧ fn ∈ g.funcs ∧ fn.name.name = f := by
  unfold Cfg.funcIn at h
  split at h
  · rename_i g hg
    exact ⟨g, hg, List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
  · cases h

theorem mem_funcsOf {u : Nat} {g : Cfg.Unit} {fn : Func} (hg : gs[u]? = some g) (hf : fn ∈ g.funcs) :
    (u, fn) ∈ funcsOf gs := by
  unfold funcsOf
  simp only [List.mem_flatMap]
  exact ⟨(g, u), List.mk_mem_zipIdx_iff_getElem?.mpr hg, by simp [hf]⟩

theorem funcsOf_spec {u : Nat} {fn : Func} (h : (u, fn) ∈ funcsOf gs) : ∃ g, gs[u]? = some g ∧ fn ∈ g.funcs := by
  unfold funcsOf at h
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨⟨g, u'⟩, hm, fn', hf, rfl, rfl⟩ := h
  exact ⟨g, List.mk_mem_zipIdx_iff_getElem?.mp hm, hf⟩

theorem func_mem_symsOf {u : Nat} {fn : Func} (h : (u, fn) ∈ funcsOf gs) : (symOfRef u fn.name, 1) ∈ symsOf gs := by
  unfold funcsOf at h
  obtain ⟨⟨g, u'⟩, hgu, hf'⟩ := List.mem_flatMap.1 h
  simp only [List.mem_map] at hf'
  obtain ⟨fn', hfn, e⟩ := hf'
  cases e
  unfold symsOf
  refine List.mem_flatMap.2 ⟨(g, u), hgu, ?_⟩
  simp only [unitSymSizes, List.mem_append, List.mem_map]
  exact .inr ⟨fn, hfn, rfl⟩

theorem findByAddr_spec {fa u : Nat} {fn : Func} (h : findByAddr gs FL fa = some (u, fn)) :
    (u, fn) ∈ funcsOf gs ∧ FL.symAddr (symOfRef u fn.name) = some fa := by
  unfold findByAddr at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The function the environment calls at an address is a function of the
units at that address. -/
theorem callInTarget_spec {ta : TA} {m : Mem} {f : FMem} (hI : MemInv ta m f) (hfun : FunInv (genvOf gs) gs FL ta m)
    {fa u : Nat} {fn : Func} (h : CallInTarget gs m fa u fn) :
    (u, fn) ∈ funcsOf gs ∧ FL.symAddr (symOfRef u fn.name) = some fa := by
  obtain ⟨b, blk, x, hb, -, -, hadd, hk, hf, -⟩ := h
  obtain ⟨-, -, s, -, hta, -, fn₁, hfd, hf₁⟩ := hfun b blk _ x hb hk
  rw [hf] at hf₁; cases hf₁
  unfold findDef at hfd
  have hs : symOfRef u fn.name = s := by simpa using List.find?_some hfd
  refine ⟨List.mem_of_find?_eq_some hfd, ?_⟩
  rw [hs, ← hta, hI.revealed b blk fa hb hadd]

/-- The flat machine finds the function the source enters: the layout
puts distinct symbols at distinct addresses. -/
theorem callInTarget_find (hwf : FL.WF gs) (hn : FuncSymsUnique gs) {ta : TA} {m : Mem} {f : FMem}
    (hI : MemInv ta m f) (hfun : FunInv (genvOf gs) gs FL ta m) {fa u u' : Nat} {fn fn' : Func}
    (h : CallInTarget gs m fa u fn) (hf : findByAddr gs FL fa = some (u', fn')) : u = u' ∧ fn = fn' := by
  obtain ⟨h1, h2⟩ := callInTarget_spec hI hfun h
  obtain ⟨h3, h4⟩ := findByAddr_spec hf
  have hs : symOfRef u fn.name = symOfRef u' fn'.name := by
    apply Classical.byContradiction; intro hne
    exact hwf.disjoint _ 1 _ 1 fa fa (func_mem_symsOf h1) (func_mem_symsOf h3) hne h2 h4 ⟨by omega, by omega⟩
  have := inj_of_nodup_map hn h1 h3 hs
  cases this; exact ⟨rfl, rfl⟩

theorem callInTarget_none {ta : TA} {m : Mem} {f : FMem} (hI : MemInv ta m f) (hfun : FunInv (genvOf gs) gs FL ta m)
    {fa u : Nat} {fn : Func} (h : CallInTarget gs m fa u fn) (hf : findByAddr gs FL fa = none) : False := by
  obtain ⟨h1, h2⟩ := callInTarget_spec hI hfun h
  unfold findByAddr at hf
  have := List.find?_eq_none.1 hf _ h1
  simp [h2] at this

/-- At a function of the units, the source's shape rule for a call in
holds of arguments of the parameters' shapes: the block semantics' callee
there, if any, is the same function. -/
theorem callInShape_found (hwf : FL.WF gs) (hn : FuncSymsUnique gs) {ta : TA} {m : Mem} {f : FMem}
    (hI : MemInv ta m f) (hfun : FunInv (genvOf gs) gs FL ta m) {fa u : Nat} {fn : Func}
    {args : List AbiVal} (hf : findByAddr gs FL fa = some (u, fn)) (hfit : ArgsFit fn.paramTys args) :
    CallInShape gs m fa args := by
  by_cases hex : ∃ u' fn', CallInTarget gs m fa u' fn'
  · obtain ⟨u', fn', hct⟩ := hex
    obtain ⟨rfl, rfl⟩ := callInTarget_find hwf hn hI hfun hct hf
    exact .inr ⟨u', fn', hct, hfit⟩
  · exact .inl hex

/-- The flat machine's shape rule for a call in gives the source's. -/
theorem callInShape_of (hwf : FL.WF gs) (hn : FuncSymsUnique gs) {ta : TA} {m : Mem} {f : FMem}
    (hI : MemInv ta m f) (hfun : FunInv (genvOf gs) gs FL ta m) {fa : Nat} {args : List AbiVal}
    (h : FCallInShape gs FL fa args) : CallInShape gs m fa args := by
  rcases h with hnf | ⟨u, fn, hf, hva⟩ | ⟨u, fn, hf, -, hfit⟩
  · exact .inl fun ⟨_, _, hct⟩ => callInTarget_none hI hfun hct hnf
  · -- A variadic definition is no target of a call in (`CallInTarget`).
    refine .inl fun ⟨u', fn', hct⟩ => ?_
    obtain ⟨rfl, rfl⟩ := callInTarget_find hwf hn hI hfun hct hf
    rw [hct.va] at hva; cases hva
  · exact callInShape_found hwf hn hI hfun hf hfit

/-- The source's shape rule for a return, at a pending call. -/
theorem retShape_pending {f : String} {args : List AbiVal} {hist : List Event} {rt : Option AbiTy}
    {dst : Option ATemp} {body : List Inst} {term : Term} {a : Cfg.Act} {stk : List Cfg.Frame}
    {r : Option AbiVal} (h : RetFits (rt.map (·.ty)) r) : RetShape (.pending f args hist rt dst body term a :: stk) r := by
  match r, h with
  | none, h => exact h
  | some (.mk ..), h | some (.sse ..), h | some (.agg ..), h => exact h
  | some (.unread ..), h => cases rt <;> exact h.elim

theorem funcOk_of (hok : ProgOk gs) {u : Nat} {fn : Func} (h : (u, fn) ∈ funcsOf gs) : FuncOk fn := by
  obtain ⟨g, hg, hm⟩ := funcsOf_spec h
  exact hok.ok g (List.mem_of_getElem? hg) fn hm

theorem lookup_mem {l : List (Label × Cfg.Block)} {k : Label} {b : Cfg.Block} (h : l.lookup k = some b) :
    (k, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  simp

theorem stackRel_recordEv {ta : TA} {m : Mem} {ev : Event} :
    ∀ {stk fstk}, StackRel FL ta m stk fstk → StackRel FL ta m (recordEv stk ev) fstk
  | _, _, .nil => .nil
  | _, _, .internal ha hs => .internal ha (stackRel_recordEv hs)
  | _, _, .pending ha hs => .pending ha hs

theorem stkLive_recordEv (ev : Event) : ∀ stk : List Cfg.Frame, stkLive (recordEv stk ev) = stkLive stk
  | [] => rfl
  | .internal .. :: stk => by
    simp only [Cfg.recordEv, stkLive, List.flatMap_cons] at *
    rw [← stkLive, ← stkLive, stkLive_recordEv ev stk]
  | .pending .. :: _ => rfl

theorem stkCode_recordEv (ev : Event) : ∀ {stk : List Cfg.Frame}, StkCode gs stk → StkCode gs (recordEv stk ev)
  | [], h => h
  | .internal .. :: _, h => ⟨h.1, stkCode_recordEv ev h.2⟩
  | .pending .. :: _, h => h

theorem readOnly_out (hwf : FL.WF gs) {x : Nat} (h : readOnlyB gs FL x = true) :
    x + FL.prof.excl < FL.stackLo ∨ FL.top ≤ x := by
  unfold readOnlyB at h
  simp only [List.any_eq_true] at h
  obtain ⟨⟨g, u⟩, hm, y, hy, h⟩ := h
  revert h
  split
  · rename_i b hb
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hs : (Cfg.symOfRef u y.name, y.size) ∈ symsOf gs := by
      unfold symsOf; simp only [List.mem_flatMap]
      exact ⟨(g, u), hm, by simp [unitSymSizes]; exact .inl ⟨y, hy, rfl, rfl⟩⟩
    have hout := (hwf.sym _ _ _ hs hb).2.2
    omega
  · simp

theorem avoids_mono {ta : TA} {m : Mem} {R R' : Nat → Bool} {sel : C.Block → Bool} (h : Avoids ta m R sel)
    (hR : ∀ x, R' x = true → R x = true) : Avoids ta m R' sel := by
  intro b blk a i hb hal ho hs hta hi
  cases h' : R' (a + i)
  · rfl
  · have := h b blk a i hb hal ho hs hta hi
    rw [hR _ h'] at this; cases this

theorem stackOwn_blocks {ta : TA} {m m' : Mem} {L : List BlockId} {C : List ActiveCall} (h : m'.blocks = m.blocks)
    (ho : StackOwn FL ta m L C) : StackOwn FL ta m' L C := by
  intro b blk x hb; rw [h] at hb; exact ho b blk x hb

theorem funInv_blocks {genv : C.Sym → Option BlockId} {ta : TA} {m m' : Mem} (h : m'.blocks = m.blocks)
    (ho : FunInv genv gs FL ta m) : FunInv genv gs FL ta m' := by
  intro b blk uo x hb; rw [h] at hb; exact ho b blk uo x hb

theorem frameInv_blocks {ta : TA} {m m' : Mem} {R : Nat → Bool} (h : m'.blocks = m.blocks)
    (ho : FrameInv gs FL ta m R) : FrameInv gs FL ta m' R := ho.keeps (Keeps.ofBlocks h)

/-! ### The gaps -/

/-- **Gap: the owners of slot instances.** A live slot instance of a
reachable source state is not an allocation of the environment, so the
environment cannot free it (`Mem.EnvOps.free` frees only `.envHeap`
blocks). This holds of the block semantics (slot instances are allocated
with owner `.unit`, which no step changes), but `Inv` does not record
it: `ActRel.live` would need `blk.owner = .unit` (a one-line addition
the slot and call cases establish at allocation). -/
def LiveNotEnv (gs : List Cfg.Unit) (E : EnvSpec) (m₀ : Mem) : Prop :=
  ∀ tr s log, Star (Cfg.lts gs E) (.wait [] m₀, []) tr (s, log) → ∀ b ∈ liveOf s, ∀ blk, (memOf s).blocks b = some blk →
    blk.owner ≠ .envHeap

/-- **The halted state is mapped.** `Inv` asks the flat memory of every
state to map the stack (`Inv.mapped`); `fmemOf` maps every byte of the
states without memory, so this holds (`haltedMapped`). -/
def HaltedMapped (FL : FlatLayout) : Prop := StackMapped FL (fmemOf .halted)

/-- **Calls into an unknown function are checked.** The flat machine's
`EnvWrong` for a call into a name no unit defines needs the environment's
operations to be permitted or rejected first, as the source's
`EnvViolation` does (with operations that are neither, a read that
disagrees with memory, neither has a step). Holds by `EnvWrong`'s
definition (`callInUnknownChecked`). -/
def CallInUnknownChecked (gs : List Cfg.Unit) (FL : FlatLayout) : Prop :=
  ∀ stk m sp H f args ops lo top, findByAddr gs FL f = none → EnvWrong gs FL stk m sp H (.callIn f args ops lo top) →
    (∃ m', EnvResp gs FL stk sp m H ops m') ∨ EnvRespBad gs FL stk sp m H ops

theorem haltedMapped : HaltedMapped FL := fun _ _ _ => rfl

theorem callInUnknownChecked : CallInUnknownChecked gs FL := by
  intro stk m sp H f args ops lo top hf hw
  obtain ⟨-, -, hb | ⟨m', hr, -⟩ | ⟨u, fn, m', hs, -⟩ | ⟨u, fn, m', hs, -⟩⟩ := hw
  · exact .inr hb
  · exact .inl ⟨m', hr⟩
  · rw [hf] at hs; cases hs
  · rw [hf] at hs; cases hs

theorem halted_inv (hhalt : HaltedMapped FL) (ta : TA) {log : List Event}
    (hr : ∃ tr, Star (Cfg.lts gs E) (.wait [] m₀, []) tr (.halted, log)) : Inv gs E FL m₀ ta .halted .halted log where
  reach := hr
  rel := trivial
  geo := trivial
  own b blk x h := by cases h
  fn b blk uo x h := by cases h
  code := trivial
  mapped := hhalt
  heap := ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
    fun _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  calls := trivial
  room := trivial
  va := trivial

/-! ### The cases -/

section Cases

/-- **The environment's operations at a wait state satisfying the
invariant**, over the area after the trace (`EnvSpec.area`). -/
theorem resp_of_inv (hwf : FL.WF gs) (hA : ImageAreaOK gs E FL) (hlu : LiveNotEnv gs E m₀) {ta : TA}
    {fstk : List FFrame} {f : FMem} {sp : Nat} {stk : List Cfg.Frame} {m : Mem}
    {H : Heap} {ops : List EnvOp} {f' : FMem} {log : List Event}
    (hI : Inv gs E FL m₀ ta (.wait fstk f sp H) (.wait stk m) log) (hR : EnvResp gs FL fstk sp f H ops f') :
    m.EnvBadOps (E.area log) ops ∨ ∃ ta' m', m.EnvOps (E.area log) ops m' ∧ MemInv ta' m' f' ∧
      SymRel gs FL ta' m' ∧ StackRel FL ta' m' stk fstk ∧ FrameInv gs FL ta' m' (envReserved FL fstk) ∧
      StackOwn FL ta' m' (stkLive stk) (waitCalls FL fstk) ∧ FunInv (genvOf gs) gs FL ta' m' ∧
      MemExt ta ta' m m' ∧ Persist m m' ∧ StackMapped FL f' ∧ HeapInv gs FL ta' m' (heapAfter H ops) := by
  obtain ⟨hmi, hsym, hsr, hfi⟩ := hI.rel
  obtain ⟨tr, hr⟩ := hI.reach
  rcases wResp hwf hA hmi hsym hsr hfi hI.geo hI.room.1 hI.room.2 hI.own hI.calls hI.fn hI.heap (hlu tr _ _ hr) hI.va hR
    with hb | ⟨ta', m', h1, h2, h3, h4, h5, h6, h7, h8, h9, hH, h10⟩
  · exact .inl hb
  · refine .inr ⟨ta', m', h1, h2, h3, h4, h5, h6, h7, h8, h9, fun x hx1 hx2 => ?_, hH⟩
    rw [h10 x (by omega) hx2]; exact hI.mapped x hx1 hx2

/-- Termination. -/
theorem exit_case (hwf : FL.WF gs) (hA : ImageAreaOK gs E FL) (hlu : LiveNotEnv gs E m₀) (hhalt : HaltedMapped FL) {ta : TA} {fstk : List FFrame} {f : FMem}
    {sp : Nat} {stk : List Cfg.Frame} {m : Mem} {ev : Event} {ops : List EnvOp} {f' : FMem}
    {H : Heap} {log : List Event} (hI : Inv gs E FL m₀ ta (.wait fstk f sp H) (.wait stk m) log)
    (hev : (∃ s, ev = .exit s ops) ∨ ev = .abort ops)
    (hR : EnvResp gs FL fstk sp f H ops f') (hv : ¬ EnvViolation gs E log stk m ev) :
    StepGoal gs E FL m₀ (.wait stk m) log (some ev) .halted := by
  rcases resp_of_inv hwf hA hlu hI hR with hb | ⟨ta', m', hops, -⟩
  · exfalso; apply hv
    rcases hev with ⟨s, rfl⟩ | rfl
    · exact .inl hb
    · exact .inl hb
  · by_cases hc : ContractOK E log m stk ev
    · rcases hev with ⟨s, rfl⟩ | rfl
      · have hs : Step instrSem gs E log (.wait stk m) (some (.exit s ops)) .halted := .exit hc hops
        exact .inr ⟨_, .inr (.inr ⟨ta, halted_inv hhalt ta (reach_step hI.reach hs)⟩), plus1 hs⟩
      · have hs : Step instrSem gs E log (.wait stk m) (some (.abort ops)) .halted := .abort hc hops
        exact .inr ⟨_, .inr (.inr ⟨ta, halted_inv hhalt ta (reach_step hI.reach hs)⟩), plus1 hs⟩
    · exfalso; apply hv
      rcases hev with ⟨s, rfl⟩ | rfl
      · exact .inr ⟨m', hops, hc⟩
      · exact .inr ⟨m', hops, hc⟩

/-- Silent computation of the environment during an external call, as
the source's (`Step.envIdle`, whatever the call's contract says). -/
theorem idle_case {ta : TA} {fa : FAct} {dst : Option ATemp} {ret : Option Sty}
    {fname : String} {rest : List Inst} {term : Term} {fstk : List FFrame} {f : FMem} {sp : Nat} {H : Heap}
    {s : Cfg.State} {log : List Event}
    (hI : Inv gs E FL m₀ ta (.wait (.pending fa dst ret fname rest term :: fstk) f sp H) s log) :
    StepGoal gs E FL m₀ s log none (.wait (.pending fa dst ret fname rest term :: fstk) f sp H) := by
  obtain ⟨stk, m, rfl⟩ : ∃ stk m, s = .wait stk m := by
    have := hI.rel; cases s <;> first | exact this.elim | exact ⟨_, _, rfl⟩
  obtain ⟨-, -, hsr, -⟩ := hI.rel
  cases hsr with
  | pending ha hs =>
    rename_i args hist ret' a stk'
    have hs' : Step instrSem gs E log (.wait (.pending fname args hist ret' dst rest term a :: stk') m) none
        (.wait (.pending fname args hist ret' dst rest term a :: stk') m) := .envIdle
    exact .inr ⟨_, .inr (.inr ⟨ta, { hI with
      reach := reach_step hI.reach hs'
      calls := by show activeCalls _ = _; simp only [Option.toList, List.append_nil]; exact hI.calls }⟩), plus1 hs'⟩

/-- A flat contract violation is a source one. -/
theorem wrong_case (hwf : FL.WF gs) (hlu : LiveNotEnv gs E m₀) (hn : FuncSymsUnique gs)
    (hA : ImageAreaOK gs E FL) {ta : TA} {fstk : List FFrame} {f : FMem}
    {sp : Nat} {H : Heap} {stk : List Cfg.Frame} {m : Mem} {ev : Event}
    {log : List Event}
    (hI : Inv gs E FL m₀ ta (.wait fstk f sp H) (.wait stk m) log) (hw : EnvWrong gs FL fstk f sp H ev) :
    EnvViolation gs E log stk m ev := by
  obtain ⟨hmi, -, hsr, hfi⟩ := hI.rel
  have bad : ∀ ops, EnvRespBad gs FL fstk sp f H ops → m.EnvBadOps (E.area log) ops :=
    fun ops h => respBad hwf.stackLo.2 hA hmi hsr hfi hI.geo hI.room.1 hI.room.2 hI.own hI.calls hI.heap hI.va h
  cases ev with
  | extRet r ops =>
    obtain ⟨fa, dst, ret, fname, rest, term, fstk', rfl, hfit, h⟩ := hw
    cases hsr with
    | pending ha hs =>
    refine ⟨retShape_pending hfit, ?_⟩
    rcases h with h | ⟨f', hR, hret⟩
    · exact .inl (bad _ h)
    · rcases resp_of_inv hwf hA hlu hI hR with hb | ⟨ta', m', hops, -⟩
      · exact .inl hb
      · refine .inr ⟨m', hops, .inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, rfl, fun ⟨m₂, v, h⟩ => ?_⟩))⟩
        have := ofAbiRet_some h; rw [hret] at this; cases this
  | callIn fname args ops _ =>
    obtain ⟨-, hsh, h⟩ := id hw
    rcases h with h | h | ⟨u, fn, f', hf, hR, hva⟩ | ⟨u, fn, f', hf, hR, hargs⟩
    · exact .inl ⟨callInShape_of hwf hn hmi hI.fn hsh, bad _ h⟩
    · obtain ⟨f', hR, h⟩ := h
      rcases resp_of_inv hwf hA hlu hI hR with hb | ⟨ta', m', hops, hmi', -, -, -, -, hfn', -⟩
      · exact .inl ⟨callInShape_of hwf hn hmi hI.fn hsh, hb⟩
      · exact .inr ⟨m', hops, callInShape_of hwf hn hmi' hfn' hsh,
          .inr (.inl fun ⟨u, fn, hct⟩ => callInTarget_none hmi' hfn' hct h)⟩
    · -- A call in to a variadic definition: no source target (`CallInTarget`).
      rcases resp_of_inv hwf hA hlu hI hR with hb | ⟨ta', m', hops, hmi', -, -, -, -, hfn', -⟩
      · exact .inl ⟨callInShape_of hwf hn hmi hI.fn hsh, hb⟩
      · refine .inr ⟨m', hops, callInShape_of hwf hn hmi' hfn' hsh, .inr (.inl fun ⟨u', fn', hct⟩ => ?_)⟩
        obtain ⟨-, rfl⟩ := callInTarget_find hwf hn hmi' hfn' hct hf
        rw [hct.va] at hva; cases hva
    · rcases resp_of_inv hwf hA hlu hI hR with hb | ⟨ta', m', hops, hmi', -, -, -, -, hfn', -⟩
      · exact .inl ⟨callInShape_of hwf hn hmi hI.fn hsh, hb⟩
      · refine .inr ⟨m', hops, callInShape_of hwf hn hmi' hfn' hsh, ?_⟩
        by_cases hex : ∃ u' fn', CallInTarget gs m' fname u' fn'
        · obtain ⟨u', fn', hct⟩ := hex
          obtain ⟨rfl, rfl⟩ := callInTarget_find hwf hn hmi' hfn' hct hf
          refine .inr (.inr (.inl ⟨u', fn', hct, fun ⟨m₂, vs, h⟩ => ?_⟩))
          have := ofAbiList_some h; rw [Cfg.Func.abiParams_ty, hargs] at this; cases this
        · exact .inr (.inl hex)
  | exit s ops => exact .inl (bad _ hw)
  | abort ops => exact .inl (bad _ hw)
  | envStep ops =>
    obtain ⟨fa, dst, ret, fname, rest, term, fstk', rfl, h⟩ := hw
    exact .inl (bad _ h)
  | extCall => exact hw.elim
  | retOut => exact hw.elim
  | vol => exact hw.elim
  | volRMW => exact hw.elim
  | asm => exact hw.elim
  | asmRet => exact hw.elim
  | asmStep => exact hw.elim
  | callInUncovered => exact hw.elim
  | forbidden => exact hw.elim

theorem actRel_temps {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct} (h : ActRel FL ta m a fa) {ρ : Cfg.Temps}
    {env : FTemps} (ht : TempsRel ta m ρ env) (H : Heap) :
    ActRel FL ta m { a with temps := ρ } { fa with temps := env, heap := H } :=
  ⟨h.unit, h.fn, h.frame, ht, h.slots, h.live, h.liveNodup, h.slotLive, h.va, h.slotTy, h.vaTy, h.tmps⟩

theorem setDst_eq (a : Cfg.Act) (dst : Option ATemp) (v : Val) :
    a.setDst dst v = { a with temps := (a.setDst dst v).temps } := by
  cases dst <;> rfl

/-- The innermost external call returns. -/
theorem extRet_case (hwf : FL.WF gs) (hA : ImageAreaOK gs E FL) (hlu : LiveNotEnv gs E m₀) {ta : TA} {fa : FAct} {dst : Option ATemp}
    {ret : Option Sty} {fname : String} {rest : List Inst} {term : Term} {fstk : List FFrame} {f : FMem}
    {sp : Nat} {stk : List Cfg.Frame} {m : Mem} {r : Option AbiVal} {ops : List EnvOp} {f' : FMem}
    {res : Option FVal} {temps : FTemps} {H : Heap} {log : List Event}
    (hI : Inv gs E FL m₀ ta (.wait (.pending fa dst ret fname rest term :: fstk) f sp H) (.wait stk m) log)
    (hR : EnvResp gs FL (.pending fa dst ret fname rest term :: fstk) sp f H ops f')
    (hres : ofAbiRet ret r = some res) (hset : setDst fa.temps dst res = some temps)
    (hv : ¬ EnvViolation gs E log stk m (.extRet r ops)) :
    StepGoal gs E FL m₀ (.wait stk m) log (some (.extRet r ops))
      (.run { fa with temps, heap := heapDrop FL.stackLo (chainBase fa fstk) (heapAfter H ops) } rest term fstk f') := by
  have hsh : RetShape stk r := by
    obtain ⟨-, -, hsr, -⟩ := hI.rel
    cases hsr with
    | pending => exact retShape_pending (retFits_of_ofAbiRet hres)
  rcases resp_of_inv hwf hA hlu hI hR with hb | ⟨ta₁, m₁, hops, hI₁, hsym₁, hsr₁, hfi₁, hown₁, hfn₁, -, hp₁, hmap₁, hH₁⟩
  · exact absurd ⟨hsh, .inl hb⟩ hv
  have hva₁ : VaOutStk m₁ stk (.pending fa dst ret fname rest term :: fstk) := VaOutStk.sized (Persist.sizes hp₁) hI.va
  cases hsr₁ with
  | pending ha₁ hs₁ =>
  rename_i args hist ret' a stk'
  have key : ∃ m₂ v, Cfg.OfAbiRet m₁ ret' r m₂ v ∧ m₂.blocks = m₁.blocks ∧ MemInv ta₁ m₂ f' ∧
      TempsRel ta₁ m₂ (a.setDst dst v).temps temps := by
    cases ret' <;> cases r <;>
      simp only [ofAbiRet, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, Option.map_eq_some_iff] at hres
    · subst hres
      cases dst with
      | none => cases hset; exact ⟨m₁, .void, .void, rfl, hI₁, ha₁.temps⟩
      | some x => simp [setDst] at hset
    · rename_i t av
      obtain ⟨t, fn⟩ := t
      obtain ⟨x, hx, rfl⟩ := hres
      obtain ⟨m₂, v, hOf, hTR, hb₂, hI₂⟩ := ofAbi_sim hI₁ hx
      refine ⟨m₂, v, .val hOf, hb₂, hI₂, ?_⟩
      cases dst with
      | none => cases hset; exact ha₁.temps.ext (MemExt.ofBlocks hb₂)
      | some y =>
        obtain ⟨t₀, y⟩ := y
        simp only [setDst] at hset
        split at hset
        · rename_i h; subst h; cases hset
          exact (ha₁.temps.ext (MemExt.ofBlocks hb₂)).set y hTR
        · cases hset
  obtain ⟨m₂₀, v, hOf, hb₂₀, hI₂₀, hTR₀⟩ := key
  have hb₂ : m₂₀.popView.blocks = m₁.blocks := hb₂₀
  have hI₂ : MemInv ta₁ m₂₀.popView f' := hI₂₀.popView
  have hTR := hTR₀.ext (MemExt.ofBlocks (ta := ta₁) (m := m₂₀) (m' := m₂₀.popView) rfl)
  have hbr : ¬ RetBreach log m₁ := fun h => hv ⟨hsh, .inr ⟨m₁, hops, .inr (.inr (.inr h))⟩⟩
  have hs : Step instrSem gs E log (.wait (.pending fname args hist ret' dst rest term a :: stk') m)
      (some (.extRet r ops)) (.run rest term (a.setDst dst v) stk' m₂₀.popView) :=
    .extRet hops hOf hbr
  have he₂ : MemExt ta₁ ta₁ m₁ m₂₀.popView := MemExt.ofBlocks hb₂
  have hk₂ : Kept m₁ m₂₀.popView := Kept.ofBlocks hb₂
  have hg := hI.geo.2
  -- the calls in progress: the innermost one runs again
  obtain ⟨T, crest, hhead, -, hTtop⟩ := callsOf_head (FL := FL) (out := some (outWit FL fa.sp)) hg.2
    (show fa.base ≤ stkSp FL fstk from Nat.le_trans hg.1.caller hg.1.hi)
  have hcalls : activeCalls log = ⟨FL.stackLo, T, some (outWit FL fa.sp)⟩ :: crest :=
    (show activeCalls log = callsOf FL (some (outWit FL fa.sp)) fa.base fstk from hI.calls).trans hhead
  have he' : callsOf FL none fa.base fstk = ⟨FL.stackLo, T, none⟩ :: crest := by
    rw [callsOf_setOut (some (outWit FL fa.sp)) none, hhead]
  have hbr' : ¬ m₁.EnvMeets FL.stackLo (outWit FL fa.sp) := fun h => hbr (by unfold RetBreach; rw [hcalls]; exact h)
  have hown₂ : StackOwn FL ta₁ m₁ (stkLive (.pending fname args hist ret' dst rest term a :: stk'))
      (callsOf FL none fa.base fstk) := by
    intro b blk x hb hal hta
    rcases hown₁ b blk x hb hal hta with h | h | ⟨how, hlo, hpos, hnh⟩
    · exact .inl h
    · exact .inr (.inl h)
    · have hw := env_above hI₁ hH₁ hbr' hb hal how hta hlo hpos
      refine .inr (.inr ⟨how, hlo, hpos, fun i hi c hc hh => ?_⟩)
      rw [he'] at hc
      rcases List.mem_cons.1 hc with rfl | hc
      · have hh' : FL.stackLo ≤ x + i ∧ x + i < T := hh
        exact hnh i hi ⟨FL.stackLo, T, some (outWit FL fa.sp)⟩ (show _ ∈ callsOf FL (some (outWit FL fa.sp)) fa.base fstk by
          rw [hhead]; exact List.mem_cons_self) (show outWit FL fa.sp ≤ x + i ∧ x + i < T from ⟨by omega, hh'.2⟩)
      · exact hnh i hi c (show _ ∈ callsOf FL (some (outWit FL fa.sp)) fa.base fstk by
          rw [hhead]; exact List.mem_cons_of_mem _ hc) hh
  have ha' : ActRel FL ta₁ m₂₀.popView (a.setDst dst v) { fa with temps, heap := heapDrop FL.stackLo (chainBase fa fstk) (heapAfter H ops) } := by
    rw [setDst_eq a dst v]; exact actRel_temps (hk₂.actRel ha₁ he₂) hTR _
  have hs' := hk₂.stackRel he₂ hs₁
  have hf' : Fits FL { fa with temps, heap := heapDrop FL.stackLo (chainBase fa fstk) (heapAfter H ops) } (stkSp FL fstk) :=
    ⟨hg.1.sp, hg.1.base16, hg.1.lo, hg.1.caller, hg.1.hi⟩
  have hT : T = chainBase fa fstk := by
    obtain ⟨crest', hcb⟩ := callsOf_chainBase (FL := FL) (out := some (outWit FL fa.sp)) fa fstk
    have h2 := hhead.symm.trans hcb
    simp only [List.cons.injEq, ActiveCall.mk.injEq, true_and] at h2
    exact h2.1.1
  obtain ⟨tr', hr'⟩ := reach_step hI.reach hs
  have hnotenv : ∀ b ∈ stkLive (.pending fname args hist ret' dst rest term a :: stk'), ∀ blk,
      m₁.blocks b = some blk → blk.owner ≠ .envHeap := by
    intro b hb blk hblk
    have hlv : (a.setDst dst v).live ++ stkLive stk' = stkLive (.pending fname args hist ret' dst rest term a :: stk') := by
      cases dst <;> simp [stkLive, frameAct, Cfg.Act.setDst]
    exact hlu tr' _ _ hr' b (show b ∈ (a.setDst dst v).live ++ stkLive stk' by rw [hlv]; exact hb) blk
      (show m₂₀.popView.blocks b = some blk by rw [hb₂]; exact hblk)
  have hno : ∀ b blk x, m₂₀.popView.blocks b = some blk → blk.alive = true → blk.owner = .envHeap → ta₁ b = some x →
      0 < blk.size → x + blk.size ≤ FL.stackLo ∨ chainBase fa fstk ≤ x := by
    intro b blk x hb hal how hta hpos
    rw [hb₂] at hb
    rw [← hT]
    rcases hown₁ b blk x hb hal hta with hout | hl | ⟨-, hlo, -, hnh⟩
    · unfold OutStack at hout; omega
    · exact absurd how (hnotenv b hl blk hb)
    · have hw := env_above hI₁ hH₁ hbr' hb hal how hta hlo hpos
      have := hnh 0 hpos ⟨FL.stackLo, T, some (outWit FL fa.sp)⟩
        (show _ ∈ callsOf FL (some (outWit FL fa.sp)) fa.base fstk by rw [hhead]; exact List.mem_cons_self)
      simp only [ActiveCall.Holds, Nat.add_zero] at this
      omega
  have hH₂ := (hH₁.blocks hb₂).drop hno
  have hown₃ : StackOwn FL ta₁ m₂₀.popView ((a.setDst dst v).live ++ stkLive stk') (callsOf FL none fa.base fstk) := by
    have hlv : (a.setDst dst v).live ++ stkLive stk' = stkLive (.pending fname args hist ret' dst rest term a :: stk') := by
      cases dst <;> simp [stkLive, frameAct, Cfg.Act.setDst]
    rw [hlv]; exact stackOwn_blocks hb₂ hown₂
  have hfi₂ := frameInv_blocks hb₂ hfi₁
  have hvaR : VaOutAt m₂₀.popView (a.setDst dst v) { fa with temps, heap := heapDrop FL.stackLo (chainBase fa fstk) (heapAfter H ops) } fstk ∧
      VaOutStk m₂₀.popView stk' fstk := by
    have hsz : ∀ b blk, m₁.blocks b = some blk → ∃ blk', m₂₀.popView.blocks b = some blk' ∧ blk'.size = blk.size :=
      fun b blk h => ⟨blk, by rw [hb₂]; exact h, rfl⟩
    have h1 : VaOutAt m₁ a fa fstk := hva₁.1
    refine ⟨VaOutAt.congr ?_ rfl (VaOutAt.sized hsz h1), VaOutStk.sized hsz hva₁.2⟩
    cases dst <;> rfl
  refine .inr ⟨_, .inr (.inr ⟨ta₁, ?_⟩), plus1 hs⟩
  refine ⟨reach_step hI.reach hs, ⟨rfl, rfl, hI₂, hsym₁.ext he₂, ha', hs',
      ⟨reserved_run hwf.stackLo.2 hf' hg.2 hown₃ ha' hs' hvaR
        (accReserved_heap (a := { fa with temps, heap := heapDrop FL.stackLo (chainBase fa fstk) (heapAfter H ops) }) hH₂ hf' hg.2 hI.room.1.2),
        hfi₂.readOnly, hfi₂.covered, hfi₂.vol, hfi₂.cover⟩⟩,
    ⟨hf', hg.2⟩, hown₃, funInv_blocks hb₂ hfn₁, ?_, hmap₁, hH₂, ?_, hI.room.1.2, hvaR⟩
  · have := hI.code
    cases dst <;> exact this
  · show activeCalls (log ++ [Event.extRet r ops]) = callsOf FL none fa.base fstk
    rw [activeCalls_snoc, hcalls, he']; rfl

/-- The environment calls in with too little stack. -/
theorem callInFault_case (hwf : FL.WF gs) (hA : ImageAreaOK gs E FL) (hlu : LiveNotEnv gs E m₀) (hok : ProgOk gs) {ta : TA}
    {fstk : List FFrame} {f : FMem} {sp : Nat} {stk : List Cfg.Frame} {m : Mem} {fname : Nat}
    {args : List AbiVal} {ops : List EnvOp} {lo top : Nat} {f₁ : FMem} {H : Heap} {log : List Event} {u : Nat}
    {fn : Func}
    {fvs : List FVal}
    (hn : FuncSymsUnique gs) (hI : Inv gs E FL m₀ ta (.wait fstk f sp H) (.wait stk m) log)
    (hfind : findByAddr gs FL fname = some (u, fn))
    (hR : EnvResp gs FL fstk sp f H ops f₁) (hargs : ofAbiList fn.paramTys args = some fvs)
    (hv : ¬ EnvViolation gs E log stk m (.callIn fname args ops lo top)) :
    StepGoal gs E FL m₀ (.wait stk m) log (some (.callIn fname args ops lo top)) .fault := by
  have hfit := argsFit_of_ofAbiList hargs
  rcases resp_of_inv hwf hA hlu hI hR with hb | ⟨ta₁, m₁, hops, hmi₁, -, -, -, -, hfn₁, -⟩
  · exact absurd (.inl ⟨callInShape_found hwf hn hI.rel.1 hI.fn hfind hfit, hb⟩) hv
  have hsh := callInShape_found hwf hn hmi₁ hfn₁ hfind hfit
  have hc : ContractOK E log m₁ stk (.callIn fname args ops lo top) :=
    Classical.byContradiction fun hc => hv (.inr ⟨m₁, hops, hsh, .inl hc⟩)
  obtain ⟨u, fn, hct⟩ : ∃ u fn, CallInTarget gs m₁ fname u fn :=
    Classical.byContradiction fun h => hv (.inr ⟨m₁, hops, hsh, .inr (.inl h)⟩)
  obtain ⟨m₂, vs, hoal⟩ : ∃ m₂ vs, Cfg.OfAbiList m₁ fn.abiParams args m₂ vs :=
    Classical.byContradiction fun h => hv (.inr ⟨m₁, hops, hsh, .inr (.inr (.inl ⟨u, fn, hct, h⟩))⟩)
  have hbr : ¬ m₁.EnvMeets lo top := fun h => hv (.inr ⟨m₁, hops, hsh, .inr (.inr (.inr h))⟩)
  obtain ⟨eb, heb, -⟩ := (funcOk_of hok (callInTarget_spec hmi₁ hfn₁ hct).1).entry
  by_cases hB : ∃ σ m₃ bs, Cfg.BindParams fn u (fun _ => none) m₂ fn.params (fn.slotArgs vs) σ m₃ bs
  · obtain ⟨σ, m₃, bs, hB⟩ := hB
    exact .inr ⟨_, .inr (.inl rfl), plus1 (.callIn hc hct hops hoal hB heb hbr)⟩
  · exact .inr ⟨_, .inr (.inl rfl), plus1 (.callInUB hc hct hops hoal hB hbr)⟩

theorem envTop_le (fstk : List FFrame) (sp : Nat) : envTop fstk sp ≤ sp := by
  unfold envTop; split
  · exact frameBase_le sp
  · exact Nat.le_refl _

theorem envTop_reserved {fstk : List FFrame} {sp : Nat} (hni : NotInternal fstk)
    (hg : sp ≤ stkSp FL fstk ∧ Nested FL fstk) {x : Nat} (h : stackReserved fstk x = true) :
    envTop fstk sp ≤ x := by
  have hr := stackReserved_range hg.2 h
  match fstk, hni, hg, h, hr with
  | [], _, _, h, _ => simp [stackReserved] at h
  | .internal a dst rest term :: stk', hni, _, _, _ => exact absurd rfl (hni a dst rest term stk')
  | .pending .. :: _, _, hg, _, hr => exact Nat.le_trans (frameBase_mono hg.1) hr.1

/-- **The environment calls a function of the units.** -/
theorem callIn_case (hwf : FL.WF gs) (hab : FL.prof.addrBound ≤ Mem.addrBound) (hA : ImageAreaOK gs E FL)
    (hlu : LiveNotEnv gs E m₀) (hok : ProgOk gs) (hn : FuncSymsUnique gs)
    {ta : TA} {fstk : List FFrame} {f : FMem} {sp : Nat} {stk : List Cfg.Frame} {m : Mem} {fname : Nat}
    {args : List AbiVal} {ops : List EnvOp} {u : Nat} {fn : Func} {f₁ : FMem} {vs : List FVal}
    {sp' : Nat}
    {fl : FrameLayout} {f' : FMem} {blk : Cfg.Block} {H : Heap} {log : List Event}
    (hI : Inv gs E FL m₀ ta (.wait fstk f sp H) (.wait stk m) log) (hni : NotInternal fstk)
    (hfind : findByAddr gs FL fname = some (u, fn)) (hR : EnvResp gs FL fstk sp f H ops f₁)
    (hargs : ofAbiList fn.paramTys args = some vs) (hsp : EnvSP FL fstk sp sp')
    (hfr : FL.frame (symOfRef u fn.name) = some fl) (hlo : FL.stackLo + fl.size ≤ sp')
    (hbp : bindParams (slotAddrAt fl sp') f₁ fn.params (fn.slotArgs vs) = some f') (hblk : fn.blocks.lookup fn.entry = some blk)
    (hv : ¬ EnvViolation gs E log stk m (.callIn fname args ops FL.stackLo sp')) :
    StepGoal gs E FL m₀ (.wait stk m) log (some (.callIn fname args ops FL.stackLo sp'))
      (.run ⟨u, fn, fl, sp', sp, FTemps.start fn.resParam vs, heapDrop FL.stackLo sp' (heapAfter H ops), sp' - fl.size, [], 0⟩ blk.body blk.term fstk f') := by
  have hfit := argsFit_of_ofAbiList hargs
  rcases resp_of_inv hwf hA hlu hI hR with hb | ⟨ta₁, m₁, hops, hI₁, hsym₁, hsr₁, hfi₁, hown₁, hfn₁, -, hp₁, hmap₁, hH₁⟩
  · exact absurd (.inl ⟨callInShape_found hwf hn hI.rel.1 hI.fn hfind hfit, hb⟩) hv
  have hva₁ : VaOutStk m₁ stk fstk := VaOutStk.sized (Persist.sizes hp₁) hI.va
  have hsh := callInShape_found hwf hn hI₁ hfn₁ hfind hfit
  have hc : ContractOK E log m₁ stk (.callIn fname args ops FL.stackLo sp') :=
    Classical.byContradiction fun hc => hv (.inr ⟨m₁, hops, hsh, .inl hc⟩)
  obtain ⟨u', fn', hct⟩ : ∃ u fn, CallInTarget gs m₁ fname u fn :=
    Classical.byContradiction fun h => hv (.inr ⟨m₁, hops, hsh, .inr (.inl h)⟩)
  have hbr : ¬ m₁.EnvMeets FL.stackLo sp' := fun h => hv (.inr ⟨m₁, hops, hsh, .inr (.inr (.inr h))⟩)
  obtain ⟨h1, h2⟩ := callInTarget_find hwf hn hI₁ hfn₁ hct hfind
  rw [h1, h2] at hct
  obtain ⟨hmem, -⟩ := findByAddr_spec hfind
  obtain ⟨m₂, svs, hoal, hb₂, hI₂, hty, hvr⟩ := ofAbiList_sim (ts := fn.abiParams) hI₁ (by rw [Cfg.Func.abiParams_ty]; exact hargs)
  rw [Cfg.Func.abiParams_ty] at hty
  by_cases hB : ∃ σ m₃ bs, Cfg.BindParams fn u (fun _ => none) m₂ fn.params (fn.slotArgs svs) σ m₃ bs
  case neg =>
    refine .inr ⟨_, .inl ?_, plus1 (.callInUB hc hct hops hoal hB hbr)⟩
    exact ⟨_, .refl _, .inl trivial⟩
  obtain ⟨σ, m₃, bs, hB⟩ := hB
  obtain ⟨fl', hfr', hflwf⟩ := hwf.frame u fn hmem
  rw [hfr] at hfr'; cases hfr'
  have hfok := funcOk_of hok hmem
  have hposd := hok.slotPos u fn hmem
  have hg := hI.geo
  have hg1 := hg.1
  have htop := stkSp_le_top hg.2
  have hsp'sp : sp' ≤ sp := Nat.le_trans hsp.2.2 (envTop_le fstk sp)
  have hlo16 := hwf.stackLo16
  have hcl : ∀ p ∈ fn.params, ∀ d o, fn.slotDecl p.1 = some d → fl.slotOff p.1 = some o →
      Clear ta₁ m₂ (sp' - o) (sp' - o + d.size) := by
    intro p _ d o hd ho b blk a hb hal hta
    rw [hb₂] at hb
    obtain ⟨hdm, hid⟩ := slotDecl_mem hd
    obtain ⟨o', ho', h1, h2, -⟩ := hflwf.slotRet d hdm
    rw [hid, ho] at ho'; cases ho'
    rcases hown₁ b blk a hb hal hta with h | h | ⟨how, hlo', hpos, -⟩
    · unfold OutStack at h; omega
    · have := stk_live hsr₁ hg.2 hva₁ h hb hta; omega
    · have := env_above hI₁ hH₁ hbr hb hal how hta hlo' hpos; omega
  obtain ⟨ta₃, hI₃, he₃, hk₃, hmap₃, hσ₃, -, hnew, -, hnd, hns, hσo⟩ :=
    bindParams_sim hflwf hposd hlo hsp.1 (by omega) (Nat.le_trans hwf.top.2.2 hab) hlo16 hB hI₂ hmap₁ hfok.paramsNodup hcl
      (fun _ _ h => by cases h) (hvr.drop _) hbp
  have hs : Step instrSem gs E log (.wait stk m) (some (.callIn fname args ops FL.stackLo sp'))
      (.run blk.body blk.term (Act.start u fn σ bs svs) (recordEv stk (.callIn fname args ops FL.stackLo sp')) m₃) :=
    .callIn hc hct hops hoal hB hblk hbr
  have he₁₃ : MemExt ta₁ ta₃ m₁ m₃ := (MemExt.ofBlocks hb₂).trans he₃
  have hk₁₃ : Kept m₁ m₃ := (Kept.ofBlocks hb₂).trans hk₃
  -- the blocks after the call: the environment's memory, and the parameters
  have hcls : ∀ b blk, m₃.blocks b = some blk →
      (∃ blk₁, m₁.blocks b = some blk₁ ∧ blk.size = blk₁.size ∧ blk.alive = blk₁.alive ∧ blk.kind = blk₁.kind ∧
        blk.ty = blk₁.ty ∧ blk.owner = blk₁.owner ∧ (blk.addr = none → blk₁.addr = none) ∧ ta₃ b = ta₁ b) ∨
      (b ∈ bs ∧ ∃ s d o, s ∈ fn.params.map (·.1) ∧ fn.slotDecl s = some d ∧ blk.alive = true ∧
        blk.kind = .object true ∧ blk.size = d.size ∧ fl.slotOff s = some o ∧ ta₃ b = some (sp' - o)) := by
    intro b blk h
    cases h₂ : m₂.blocks b with
    | none =>
      have hbs := hnew b blk h h₂
      obtain ⟨s, hs, -, d, blk', o, hd, hb', hal, hk, -, hsz, ho, hta, -⟩ := hns b hbs
      rw [h] at hb'; cases hb'
      exact .inr ⟨hbs, s, d, o, hs, hd, hal, hk, hsz, ho, hta⟩
    | some blk₂ =>
      obtain ⟨blk', h', e1, -, e3, e4, e5, e6⟩ := hk₃.kept b blk₂ h₂
      rw [h] at h'; cases h'
      exact .inl ⟨blk₂, by rw [← hb₂]; exact h₂, e1, e3, e4, hk₃.ty b blk₂ blk h₂ h, e5, e6, he₃.ta_eq b (by simp [h₂])⟩
  -- old live blocks are outside the new frame
  have hout : ∀ b blk₁ a, m₁.blocks b = some blk₁ → blk₁.alive = true → ta₁ b = some a →
      a + blk₁.size ≤ sp' - fl.size ∨ sp' ≤ a := by
    intro b blk₁ a hb hal hta
    rcases hown₁ b blk₁ a hb hal hta with h | h | ⟨how, hlo', hpos, -⟩
    · unfold OutStack at h; omega
    · have := stk_live hsr₁ hg.2 hva₁ h hb hta; omega
    · have := env_above hI₁ hH₁ hbr hb hal how hta hlo' hpos; omega
  have hslot : ∀ s d o, fn.slotDecl s = some d → fl.slotOff s = some o →
      d ∈ fn.slots ∧ d.id = s ∧ d.size + FL.prof.retSlot ≤ o ∧ o ≤ fl.size := by
    intro s d o hd ho
    obtain ⟨hdm, hid⟩ := slotDecl_mem hd
    obtain ⟨o', ho', h1, h2, -⟩ := hflwf.slotRet d hdm
    rw [hid, ho] at ho'; cases ho'
    exact ⟨hdm, hid, h1, h2⟩
  -- the new activation
  have ha' : ActRel FL ta₃ m₃ (Act.start u fn σ bs svs) ⟨u, fn, fl, sp', sp, FTemps.start fn.resParam vs, heapDrop FL.stackLo sp' (heapAfter H ops), sp' - fl.size, [], 0⟩ := by
    have hdyn : fn.dyns = [] := (hok.static u fn (findByAddr_spec hfind).1).1
    refine ⟨rfl, rfl, ⟨hfr, hflwf⟩, ((hvr.ext he₃).start fn.resParam hty),
      fun g b h => by simpa [FAct.slotAddr, FAct.isDynSlot, hdyn] using hσ₃ g b h, fun b hb => ?_, hnd, fun s b hsb => ?_, ?_,
      ?_, ?_, rfl⟩
    · obtain ⟨s, -, hσs, d, blk', o, hd, hb', hal, hk, -, hsz, -, -⟩ := hns b hb
      exact .inl ⟨s, d, blk', hσs, hd, hb', hal, by unfold Block.isObject; rw [hk], hsz⟩
    · rcases hσo s b hsb with h | hb
      · cases h
      · obtain ⟨-, -, -, d, blk', -, -, hb', -⟩ := hns b hb
        exact ⟨blk', hb', fun _ => hb⟩
    · intro vf h; cases h
    · intro b hb s d blk hsb hd hblk
      obtain ⟨s', -, hs', d', blk', -, hd', hb', -, -, -, -, -, -, hty⟩ := hns b hb
      have e := CallStep.slot_unique hflwf hposd (by omega) hσ₃ hsb hs' hd hd'
      subst e; cases (hd'.symm.trans hd : some d' = some d); rw [hblk] at hb'; cases hb'; exact hty
    · intro vf h; cases h
  have hs' : StackRel FL ta₃ m₃ (recordEv stk (.callIn fname args ops FL.stackLo sp')) fstk :=
    stackRel_recordEv (hk₁₃.stackRel he₁₃ hsr₁)
  have hf' : Fits FL ⟨u, fn, fl, sp', sp, FTemps.start fn.resParam vs, heapDrop FL.stackLo sp' (heapAfter H ops), sp' - fl.size, [], 0⟩ (stkSp FL fstk) := ⟨⟨rfl, rfl⟩, hsp.1, hlo, hsp'sp, hg.1⟩
  -- the calls in progress: the call in starts one
  have hcin : callsOf FL none sp' fstk = ⟨FL.stackLo, sp', none⟩ :: waitCalls FL fstk :=
    callsOf_none_of_notInternal hni
  -- live blocks
  have hown' : StackOwn FL ta₃ m₃ (bs ++ stkLive (recordEv stk (.callIn fname args ops FL.stackLo sp')))
      (callsOf FL none sp' fstk) := by
    rw [hcin]
    intro b blk x hb hal hta
    rcases hcls b blk hb with ⟨blk₁, hb₁, e1, e3, -, -, e5, -, eta⟩ | ⟨hbs, -⟩
    · rw [eta] at hta
      rcases hown₁ b blk₁ x hb₁ (e3 ▸ hal) hta with h | h | ⟨how, hlo', hpos, hnh⟩
      · exact .inl (e1 ▸ h)
      · refine .inr (.inl (List.mem_append_right _ ?_))
        show b ∈ stkLive (recordEv stk _); rw [stkLive_recordEv]; exact h
      · have hw := env_above hI₁ hH₁ hbr hb₁ (e3 ▸ hal) how hta hlo' hpos
        refine .inr (.inr ⟨by rw [e5]; exact how, hlo', by rw [e1]; exact hpos, fun i hi c hc hh => ?_⟩)
        rcases List.mem_cons.1 hc with rfl | hc
        · have hh' : FL.stackLo ≤ x + i ∧ x + i < sp' := hh
          omega
        · exact hnh i (by rw [← e1]; exact hi) c hc hh
    · exact .inr (.inl (List.mem_append_left _ hbs))
  -- the environment's heap
  obtain ⟨tr', hr'⟩ := reach_step hI.reach hs
  have hH₃₀ : HeapInv gs FL ta₃ m₃ (heapAfter H ops) := by
    refine hH₁.step fun b blk hb hal => ?_
    rcases hcls b blk hb with ⟨blk₁, hb₁, e1, e3, e4, et, e5, e6, eta⟩ | ⟨hbs, s, d, o, -, hd, -, -, hsz, ho, hta'⟩
    · exact .inl ⟨blk₁, hb₁, e3 ▸ hal, e1, e5, e4, et, eta, e6⟩
    · refine .inr ⟨hlu tr' _ _ hr' b (List.mem_append_left _ hbs) blk hb, fun x hx => ?_⟩
      rw [hta'] at hx; cases hx
      obtain ⟨-, -, h1, h2⟩ := hslot s d o hd ho
      omega
  have hno : ∀ b blk x, m₃.blocks b = some blk → blk.alive = true → blk.owner = .envHeap → ta₃ b = some x →
      0 < blk.size → x + blk.size ≤ FL.stackLo ∨ sp' ≤ x := by
    intro b blk x hb hal how hta hpos
    rcases hown' b blk x hb hal hta with hout | hl | ⟨-, hlo', -, hnh⟩
    · unfold OutStack at hout; omega
    · exact absurd how (hlu tr' _ _ hr' b hl blk hb)
    · have := hnh 0 hpos ⟨FL.stackLo, sp', none⟩ (by rw [hcin]; exact List.mem_cons_self)
      simp only [ActiveCall.Holds, Nat.add_zero] at this
      omega
  have hH₃ := hH₃₀.drop hno
  have hcalls : activeCalls log = waitCalls FL fstk := hI.calls
  have hvaR : VaOutAt m₃ (Act.start u fn σ bs svs)
      ⟨u, fn, fl, sp', sp, FTemps.start fn.resParam vs, heapDrop FL.stackLo sp' (heapAfter H ops), sp' - fl.size, [], 0⟩ fstk ∧
      VaOutStk m₃ (recordEv stk (.callIn fname args ops FL.stackLo sp')) fstk :=
    ⟨VaOutAt.of_none rfl, VaOutStk.recordEv _ (VaOutStk.sized (fun b blk h => by
      obtain ⟨blk', h', e, -⟩ := hk₁₃.kept b blk h; exact ⟨blk', h', e⟩) hva₁)⟩
  refine .inr ⟨_, .inr (.inr ⟨ta₃, ?_⟩), plus1 hs⟩
  refine ⟨reach_step hI.reach hs, ⟨rfl, rfl, hI₃, hsym₁.ext he₁₃, ha', hs', ?_⟩,
    ⟨hf', hg.2⟩, hown', ?_, ⟨⟨hmem, fn.entry, blk, lookup_mem hblk, List.suffix_refl _, rfl⟩,
      stkCode_recordEv _ hI.code⟩, hmap₃, hH₃, ?_, hI.room.1,
      hvaR⟩
  · -- the frame invariant
    refine ⟨reserved_run hwf.stackLo.2 hf' hg.2 hown' ha' hs' hvaR
      (accReserved_heap (a := ⟨u, fn, fl, sp', sp, FTemps.start fn.resParam vs, heapDrop FL.stackLo sp' (heapAfter H ops), sp' - fl.size, [], 0⟩) hH₃ hf' hg.2 hI.room.1),
      fun b blk a i hb hal ho hw hta hi => ?_, fun b blk a hb hal hadd hta i hi => ?_,
      fun b blk a i hb hal ho hta hi hv => ?_, fun b blk a j k hb hal ho hta hv => ?_⟩
    · rcases hcls b blk hb with ⟨blk₁, hb₁, e1, e3, e4, et, -, -, eta⟩ | ⟨-, s, d, o, -, hd, -, -, hsz, ho, hta'⟩
      · rw [eta] at hta
        exact hfi₁.readOnly b blk₁ a i hb₁ (e3 ▸ hal) (by rw [← isObject_of_kind e4]; exact ho)
          (by rw [← selOK_wSel blk₁ blk e4 et e1]; exact hw)
          hta (e1 ▸ hi)
      · rw [hta'] at hta; cases hta
        obtain ⟨-, -, h1, h2⟩ := hslot s d o hd ho
        cases hr : readOnlyB gs FL (sp' - o + i)
        · rfl
        · have := readOnly_out hwf hr
          omega
    · rcases hcls b blk hb with ⟨blk₁, hb₁, e1, e3, -, -, -, e6, eta⟩ | ⟨-, s, d, o, -, hd, -, -, hsz, ho, hta'⟩
      · rw [eta] at hta
        exact hfi₁.covered b blk₁ a hb₁ (e3 ▸ hal) (e6 hadd) hta i (e1 ▸ hi)
      · rw [hta'] at hta; cases hta
        obtain ⟨-, -, h1, h2⟩ := hslot s d o hd ho
        exact .inr ⟨by omega, by omega⟩
    · rcases hcls b blk hb with ⟨blk₁, hb₁, e1, e3, e4, -, -, -, eta⟩ | ⟨-, s, d, o, -, hd, -, -, hsz, ho, hta'⟩
      · rw [eta] at hta
        rw [volBits_congr (hk₃.ty b blk₁ blk (by rw [hb₂]; exact hb₁) hb) e1]
        exact hfi₁.vol b blk₁ a i hb₁ (e3 ▸ hal) (by rw [← isObject_of_kind e4]; exact ho) hta (e1 ▸ hi) hv
      · rw [hta'] at hta; cases hta
        obtain ⟨-, -, h1, h2⟩ := hslot s d o hd ho
        rw [hwf.volB_stack (by omega) (by omega)] at hv; cases hv
    · cases h₂ : m₂.blocks b with
      | none =>
        obtain ⟨_, _, _, d, blk', o, hd, hb', -, -, how, hsz, ho', hta', -⟩ := hns b (hnew b blk hb h₂)
        rw [hb] at hb'; cases hb'
        rw [hta'] at hta; cases hta
        obtain ⟨-, -, h1, h2⟩ := hslot _ d o hd ho'
        have := volatileAt_lt_size hv
        exact .inr ⟨by rw [how]; nofun, by omega, by omega⟩
      | some blk₂ =>
        obtain ⟨blk', h', e1, -, e3, e4, e5, -⟩ := hk₃.kept b blk₂ h₂
        rw [hb] at h'; cases h'
        rw [volatileAt_congr (hk₃.ty b blk₂ blk h₂ hb) e1] at hv
        rw [hb₂] at h₂
        rcases hfi₁.cover b blk₂ a j k h₂ (e3 ▸ hal) (by rw [← isObject_of_kind e4]; exact ho)
          (by rw [← he₃.ta_eq b (by simp [hb₂, h₂])]; exact hta) hv with h | ⟨h1, h2, h3⟩
        · exact .inl h
        · exact .inr ⟨by rw [e5]; exact h1, h2, h3⟩
  · -- function blocks
    intro b blk uo x hb hk
    rcases hcls b blk hb with ⟨blk₁, hb₁, -, e3, e4, -, e5, -, eta⟩ | ⟨-, -, d₀, -, -, -, -, hk', -⟩
    · obtain ⟨hal, how, s, hs, hta, hfs, hk''⟩ := hfn₁ b blk₁ uo x hb₁ (e4 ▸ hk)
      exact ⟨e3 ▸ hal, e5 ▸ how, s, hs, eta ▸ hta, hfs, hk''⟩
    · rw [hk] at hk'; cases hk'
  · show activeCalls (log ++ [Event.callIn fname args ops FL.stackLo sp']) = callsOf FL none sp' fstk
    rw [activeCalls_snoc, hcalls, hcin]; rfl

/-- The environment's operations during a pending external call
(`Step.envStep`). -/
theorem envStep_case (hwf : FL.WF gs) (hA : ImageAreaOK gs E FL) (hlu : LiveNotEnv gs E m₀) {ta : TA}
    {fa : FAct} {dst : Option ATemp} {ret : Option Sty} {fname : String} {rest : List Inst} {term : Term}
    {fstk : List FFrame} {f : FMem} {sp : Nat} {stk : List Cfg.Frame} {m : Mem} {ops : List EnvOp} {f' : FMem}
    {H : Heap} {log : List Event}
    (hI : Inv gs E FL m₀ ta (.wait (.pending fa dst ret fname rest term :: fstk) f sp H) (.wait stk m) log)
    (hR : EnvResp gs FL (.pending fa dst ret fname rest term :: fstk) sp f H ops f')
    (hv : ¬ EnvViolation gs E log stk m (.envStep ops)) :
    StepGoal gs E FL m₀ (.wait stk m) log (some (.envStep ops))
      (.wait (.pending fa dst ret fname rest term :: fstk) f' sp (heapAfter H ops)) := by
  rcases resp_of_inv hwf hA hlu hI hR with hb | ⟨ta₁, m₁, hops, hI₁, hsym₁, hsr₁, hfi₁, hown₁, hfn₁, -, hp₁, hmap₁, hH₁⟩
  · exact absurd (.inl hb) hv
  have hva₁ : VaOutStk m₁ stk (.pending fa dst ret fname rest term :: fstk) := VaOutStk.sized (Persist.sizes hp₁) hI.va
  cases hsr₁ with
  | pending ha₁ hs₁ =>
  rename_i args hist ret' a stk'
  have hs : Step instrSem gs E log (.wait (.pending fname args hist ret' dst rest term a :: stk') m)
      (some (.envStep ops)) (.wait (.pending fname args (hist ++ [.envStep ops]) ret' dst rest term a :: stk') m₁) :=
    .envStep hops
  refine .inr ⟨_, .inr (.inr ⟨ta₁, ?_⟩), plus1 hs⟩
  exact
    { reach := reach_step hI.reach hs
      rel := ⟨hI₁, hsym₁, .pending ha₁ hs₁, hfi₁⟩
      geo := hI.geo
      own := hown₁
      fn := hfn₁
      code := hI.code
      mapped := hmap₁
      heap := hH₁
      calls := by
        show activeCalls (log ++ [Event.envStep ops]) = _
        rw [activeCalls_snoc]; exact hI.calls
      room := hI.room
      va := ⟨hva₁.1, hva₁.2⟩ }

end Cases

end WaitStep

open WaitStep in
/-- **The environment's steps** (`WaitSim`), given `WaitStep.LiveNotEnv`
(proved in `Bridge/LiveOwner.lean`) and the two gaps of
`Bridge/Inv.lean`. -/
theorem waitSim {gs : List Cfg.Unit} {E : EnvSpec} {FL : FlatLayout} {m₀ : Mem} (hwf : FL.WF gs)
    (hab : FL.prof.addrBound ≤ Mem.addrBound) (hok : ProgOk gs) (hn : FuncSymsUnique gs) (hA : ImageAreaOK gs E FL) (hlu : LiveNotEnv gs E m₀) :
    WaitSim gs E FL m₀ := by
  intro ta fstk f sp H s log l t' hI hst
  obtain ⟨stk, m, rfl⟩ : ∃ stk m, s = .wait stk m := by
    have := hI.rel; cases s <;> first | exact this.elim | exact ⟨_, _, rfl⟩
  by_cases hv : ∃ ev, l = some ev ∧ EnvViolation gs E log stk m ev
  · obtain ⟨ev, rfl, hv⟩ := hv
    refine .inr ⟨_, .inl ?_, plus1 (.envBad hv)⟩
    exact ⟨_, .refl _, .inr trivial⟩
  have hv' : ∀ ev, ¬ (l = some ev ∧ EnvViolation gs E log stk m ev) := fun ev h => hv ⟨ev, h⟩
  cases hst with
  | extRet hR hres hset => exact extRet_case hwf hA hlu hI hR hres hset fun h => hv' _ ⟨rfl, h⟩
  | callIn hni hfind _ hR hargs hsp hfr hlo hbp hblk =>
    exact callIn_case hwf hab hA hlu hok hn hI hni hfind hR hargs hsp hfr hlo hbp hblk fun h => hv' _ ⟨rfl, h⟩
  | callInFault _ hfind _ hR hargs _ _ _ =>
    exact callInFault_case hwf hA hlu hok hn hI hfind hR hargs fun h => hv' _ ⟨rfl, h⟩
  | exit hR => exact exit_case hwf hA hlu haltedMapped hI (.inl ⟨_, rfl⟩) hR fun h => hv' _ ⟨rfl, h⟩
  | abort hR => exact exit_case hwf hA hlu haltedMapped hI (.inr rfl) hR fun h => hv' _ ⟨rfl, h⟩
  | envIdle => exact idle_case hI
  | envStep hR => exact envStep_case hwf hA hlu hI hR fun h => hv' _ ⟨rfl, h⟩
  | envWrong hw => exact absurd ⟨rfl, wrong_case hwf hlu hn hA hI hw⟩ (hv' _)

end VerifiedCC.Bridge
