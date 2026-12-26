/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.SlotLemmas
import VerifiedCC.Bridge.TermLemmas
import VerifiedCC.Bridge.Held

/-!
# The memory bridge: the live frames' volatile bytes

The third volatile flip (docs/design/VOLATILE.md) makes the flat machine
judge an ordinary access and an atomic one by the volatile bytes of the
live frames' slots too (`Cfg.volAllB`, `Cfg.FAct.volSlotB`). The frame
invariant keeps only where the volatile bits of the live objects are
(`FrameInv.cover`, `VolCoverStk`: at a static volatile byte, or at a
stack byte of a block that is no allocation of the environment) and the
static half of `VolAt` (`FrameInv.vol`). This file derives both
directions at `Cfg.volAllB` from the stack's shape, for a running
activation (`run_volAt`, `run_volCover`):

* a volatile slot byte of a live frame inside a live object is a
  volatile bit of that object: the object is that slot's current
  instance, of the slot's declared type (`ActRel.slotTy`), since the
  other live instances of the frame are other slots, disjoint from it
  (`FrameLayout.WF.disjoint`, with the function's slot ids distinct,
  `Cfg.FuncOk.slotIds`), or a variadic area, disjoint from every slot
  (`FrameLayout.WF.va`) or above them; the live instances of the other
  frames lie in those frames (`CallStep.live_loc`, `VaOutAt`); no
  allocation of the environment meets a frame's slot bytes, which a
  call holds (`run_frame_held`, `stk_frame_held`; a pending frame's
  argument window may hold such an allocation, but its slots lie above
  that window, `FAct.Room`); and every other block is outside the
  stack (`StackOwn`);
* a volatile bit of a slot instance is a volatile slot byte of its
  frame (`ActRel.slotTy`), and a variadic area has none
  (`ActRel.vaTy`).

Owner: lane C.
-/

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg Sem
open CallStep (live_loc slotDecl_mem stk_avoid funcOk_of_mem)

variable {gs : List Cfg.Unit} {FL : FlatLayout} {ta : TA} {m : Mem} {P : FlatProfile}

/-! ### Volatile slot bytes -/

private theorem volatileAt_k_lt {O : C.ObjType} {n j k : Nat} (h : C.VolatileAt .empty O n j k) : k < 8 := by
  obtain ⟨⟨_, _, _, _, hl⟩, -⟩ := h
  cases hl <;> assumption

private theorem allOnes_getLsbD {k : Nat} (h : k < 8) : (255 : BitVec 8).getLsbD k = true := by
  have : ∀ k, k < 8 → (255 : BitVec 8).getLsbD k = true := by decide
  exact this k h

/-- A block of a slot's declared type and size has the slot type's
volatile bits (`Block.VolBits` of one byte). -/
theorem volBits_of_slot {blk : C.Block} {tb : ObjTables} {u : Nat} {d : SlotDecl} {i : Nat}
    (hty : blk.ty = tb.declTy u d.type) (hsz : blk.size = d.size) (hi : i < blk.size)
    {k : Nat} (hk : C.VolatileAt .empty (slotObjTy tb u d.type) d.size i k) :
    blk.VolBits i 1 (fun _ => 255) :=
  ⟨i, k, Nat.le_refl _, Nat.lt_succ_self _, allOnes_getLsbD (volatileAt_k_lt hk), by
    unfold C.Block.VolatileAt; rw [hty, declTy_eq_slotObjTy, hsz]; exact ⟨hsz ▸ hi, hk⟩⟩

/-- Where a volatile slot byte of a frame is: in a slot of the frame, at
an offset below the return slot and above the outgoing area (the bounds
on `o`). The absolute bounds against the stack pointer and the frame
base need a fitting frame (`volSlotB_bounds`, from `Fits`). -/
theorem volSlotB_slot {fa : FAct} (hwf : fa.fl.WF P fa.fn) {y : Nat} (h : fa.volSlotB y = true) :
    ∃ d ∈ fa.fn.slots, ∃ o, fa.fl.slotOff d.id = some o ∧ fa.base - o ≤ y ∧ y < fa.base - o + d.size ∧
      d.size + P.retSlot ≤ o ∧ o ≤ fa.fl.size ∧ o + fa.fl.outArea ≤ fa.fl.size ∧
      ∃ k, C.VolatileAt .empty (slotObjTy fa.fn.tables fa.unit d.type) d.size (y - (fa.base - o)) k := by
  obtain ⟨d, hd, o, ho, h1, h2, hk⟩ := slotVolB_iff.1 h
  obtain ⟨o', ho', g1, g2, -⟩ := hwf.slotRet d hd
  rw [ho] at ho'; cases ho'
  exact ⟨d, hd, o, ho, h1, h2, g1, g2, hwf.outSlots d hd o ho, hk⟩

/-- A volatile slot byte of a fitting frame lies between its stack
pointer past the outgoing area and its frame base. -/
theorem volSlotB_bounds {fa : FAct} {hi : Nat} (hwf : fa.fl.WF P fa.fn) (hf : Fits FL fa hi) {y : Nat}
    (h : fa.volSlotB y = true) : fa.sp + fa.fl.outArea ≤ y ∧ y + P.retSlot < fa.base := by
  obtain ⟨d, -, o, -, h1, h2, g1, g2, g3, -⟩ := volSlotB_slot hwf h
  have := hf.sp_eq; have := hf.lo
  omega

/-- A volatile slot byte of a pending frame is above its argument window. -/
theorem volSlotB_room {fa : FAct} {hi : Nat} (hwf : fa.fl.WF P fa.fn) (hf : Fits FL fa hi) (hr : fa.Room) {y : Nat}
    (h : fa.volSlotB y = true) : inWindow FL.top fa.sp y = false := by
  obtain ⟨d, hd, o, ho, h1, h2, g1, g2, g3, -⟩ := volSlotB_slot hwf h
  have := hr.2.1 d hd o ho
  have := hf.sp_eq; have := hf.lo
  simp only [inWindow, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact .inr (by omega)

theorem stackVolB_mem : ∀ {fstk : List FFrame} {y : Nat}, stackVolB fstk y = true →
    ∃ fr ∈ fstk, (fframeAct fr).volSlotB y = true
  | [], _, h => by simp [stackVolB] at h
  | .internal a .. :: _, _, h | .pending a .. :: _, _, h => by
    simp only [stackVolB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨fr, hfr, h⟩ := stackVolB_mem h
      exact ⟨fr, List.mem_cons_of_mem _ hfr, h⟩

/-! ### The frames of a call stack -/

theorem StackRel.mem_act : ∀ {stk : List Cfg.Frame} {fstk : List FFrame}, StackRel FL ta m stk fstk →
    ∀ fr ∈ fstk, ∃ ca, ActRel FL ta m ca (fframeAct fr)
  | _, _, .nil, _, h => by simp at h
  | _, _, .internal ha hs, fr, h | _, _, .pending ha hs, fr, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, ha⟩
    · exact StackRel.mem_act hs fr h

theorem Nested.mem_fits : ∀ {fstk : List FFrame}, Nested FL fstk →
    ∀ fr ∈ fstk, ∃ hi, Fits FL (fframeAct fr) hi ∧ hi ≤ FL.top
  | [], _, _, h => by simp at h
  | _ :: _, ⟨hf, hn⟩, fr, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, hf, stkSp_le_top hn⟩
    · exact Nested.mem_fits hn fr h

theorem PendRoom.mem : ∀ {fstk : List FFrame}, PendRoom fstk →
    ∀ a dst ret f rest term, FFrame.pending a dst ret f rest term ∈ fstk → a.Room
  | [], _, _, _, _, _, _, _, h => by simp at h
  | .internal .. :: tl, hr, a, dst, ret, f, rest, term, h => by
    have hr : PendRoom tl := hr
    rcases List.mem_cons.1 h with h | h
    · cases h
    · exact PendRoom.mem hr a dst ret f rest term h
  | .pending .. :: _, hr, a, dst, ret, f, rest, term, h => by
    rcases List.mem_cons.1 h with h | h
    · cases h; exact hr.1
    · exact PendRoom.mem hr.2 a dst ret f rest term h

/-- A volatile slot byte of a suspended activation is in the stack and
held by a call. -/
theorem stackVolB_held {stk : List Cfg.Frame} {fstk : List FFrame} (hs : StackRel FL ta m stk fstk)
    (hn : Nested FL fstk) (hr : PendRoom fstk) {b : Nat} (hb : b ≤ stkSp FL fstk) {y : Nat}
    (h : stackVolB fstk y = true) :
    FL.stackLo ≤ y ∧ y < FL.top ∧ ∃ c ∈ callsOf FL none b fstk, c.Holds y := by
  obtain ⟨fr, hfr, hv⟩ := stackVolB_mem h
  obtain ⟨ca, ha⟩ := StackRel.mem_act hs fr hfr
  obtain ⟨hi, hf, hhi⟩ := Nested.mem_fits hn fr hfr
  have hwf : (fframeAct fr).fl.WF FL.prof (fframeAct fr).fn := by rw [ha.fn]; exact ha.frame.2
  have hbd := volSlotB_bounds hwf hf hv
  have := hf.sp_eq; have := hf.lo; have := hf.caller; have := hf.hi
  refine ⟨by omega, by omega, stk_frame_held hn hr hb (fun _ h => by cases h) fr hfr y (by omega) (by omega) ?_⟩
  intro a dst ret f rest term he
  subst he
  exact volSlotB_room hwf hf (PendRoom.mem hr a dst ret f rest term hfr) hv

/-- A volatile slot byte of a suspended stack is at or above the
innermost frame's outgoing area. -/
theorem stackVolB_lo : ∀ {stk : List Cfg.Frame} {fstk : List FFrame}, StackRel FL ta m stk fstk →
    Nested FL fstk → ∀ {y : Nat}, stackVolB fstk y = true →
      ∃ fr rest, fstk = fr :: rest ∧ (fframeAct fr).sp + (fframeAct fr).fl.outArea ≤ y
  | _, _, .nil, _, _, h => by simp [stackVolB] at h
  | _, _, .internal (fa := fa) (fstk := fstk) ha hs, ⟨hf, hn⟩, y, h
  | _, _, .pending (fa := fa) (fstk := fstk) ha hs, ⟨hf, hn⟩, y, h => by
    have hf : Fits FL fa (stkSp FL fstk) := hf
    have hwf : fa.fl.WF FL.prof fa.fn := by rw [ha.fn]; exact ha.frame.2
    simp only [stackVolB, Bool.or_eq_true] at h
    refine ⟨_, _, rfl, ?_⟩
    simp only [fframeAct]
    rcases h with h | h
    · exact (volSlotB_bounds hwf hf h).1
    · obtain ⟨fr, rest, rfl, h'⟩ := stackVolB_lo hs hn h
      have := hf.sp_eq; have := hf.lo; have := hf.caller; have := hf.hi; have := hwf.outHeader
      simp only [stkSp] at hf
      have := hf.hi
      omega

/-! ### `VolAt` of the live frames' volatile bytes -/

/-- Each live block of `L` has a volatile bit at every byte of `V` it
holds (`VolAt`, over the blocks of `L`). -/
def LiveVolAt (ta : TA) (m : Mem) (L : List BlockId) (V : Nat → Bool) : Prop :=
  ∀ b ∈ L, ∀ blk x i, m.blocks b = some blk → ta b = some x → i < blk.size → V (x + i) = true →
    blk.VolBits i 1 (fun _ => 255)

theorem slotIds_inj : ∀ {ds : List SlotDecl}, (ds.map (·.id)).Nodup → ∀ {d d' : SlotDecl}, d ∈ ds → d' ∈ ds →
    d.id = d'.id → d = d'
  | [], _, _, _, h, _, _ => by simp at h
  | e :: ds, hnd, d, d', hd, hd', he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.1 hd with h1 | t1 <;> rcases List.mem_cons.1 hd' with h2 | t2
    · rw [h1, h2]
    · subst h1; exact absurd ⟨d', t2, he.symm⟩ hnd.1
    · subst h2; exact absurd ⟨d, t1, he⟩ hnd.1
    · exact slotIds_inj hnd.2 t1 t2 he

/-- **A volatile slot byte of an activation's frame inside one of its live
instances** is a volatile bit of that instance: it is the slot's current
instance. -/
theorem ActRel.volSlot {ca : Cfg.Act} {fa : FAct} (ha : ActRel FL ta m ca fa) (hnd : ca.fn.slotIds.Nodup)
    (hfs : fa.fl.size ≤ fa.base) : LiveVolAt ta m ca.live fa.volSlotB := by
  intro b hb blk x i hblk hx hi hv
  have hwf : fa.fl.WF FL.prof fa.fn := by rw [ha.fn]; exact ha.frame.2
  obtain ⟨d, hdm, o, ho, h1, h2, g1, g2, g3, k, hk⟩ := volSlotB_slot hwf hv
  by_cases hnv : IsVaBlock ca b
  · exfalso
    obtain ⟨vf, hvf, hR | hO⟩ := hnv
    · subst hR
      obtain ⟨r, blkR, -, hfv, hr, hR, -, -, hRs, hRt, -⟩ := ha.va vf hvf
      rw [hblk] at hR; cases hR
      rw [hx] at hRt; cases hRt
      obtain ⟨r', hr', -, -, hr2, hdj⟩ := hwf.va (by rw [hfv]; rfl)
      rw [hr] at hr'; cases hr'
      have := hdj d hdm o ho
      unfold Meets at this
      rw [hRs] at hi
      omega
    · subst hO
      obtain ⟨-, -, blkO, -, -, -, -, -, -, -, hO, -, -, -, hOt, -⟩ := ha.va vf hvf
      rw [hx] at hOt; cases hOt
      omega
  obtain ⟨s, d', o', blk', hs, hd', hdm', hid', ho', hta, g1', g2', hb', -, -, hsz⟩ := ha.slotAt hb hnv
  rw [hblk] at hb'; cases hb'
  rw [hx] at hta; cases hta
  have hdm₁ : d ∈ ca.fn.slots := by rw [← ha.fn]; exact hdm
  by_cases hid : d.id = s
  · rw [hid, ho'] at ho; cases ho
    have he : d = d' := slotIds_inj hnd hdm₁ hdm' (by rw [hid, hid'])
    subst he
    have hty := ha.slotTy b hb s d blk hs hd' hblk
    rw [show fa.base - o + i - (fa.base - o) = i by omega, ha.fn, ha.unit] at hk
    exact volBits_of_slot hty hsz hi hk
  · exfalso
    have hdj := hwf.disjoint d hdm d' (by rw [ha.fn]; exact hdm') (by rw [hid']; exact hid) o o' ho (hid' ▸ ho')
    unfold Meets at hdj
    rw [hsz] at hi
    omega

/-- **The live frames' volatile bytes, one frame on a stack**: given the
stack's, the frame's and the stack's live instances have a volatile bit
at every volatile byte of the frame and the stack they hold. -/
theorem frame_volAt {ca : Cfg.Act} {fa : FAct} {stk : List Cfg.Frame} {fstk : List FFrame}
    (ha : ActRel FL ta m ca fa) (hnd : ca.fn.slotIds.Nodup) (hs : StackRel FL ta m stk fstk)
    (hf : Fits FL fa (stkSp FL fstk)) (hn : Nested FL fstk) (hv : VaOutAt m ca fa fstk) (hvs : VaOutStk m stk fstk)
    (ih : LiveVolAt ta m (stkLive stk) (stackVolB fstk)) :
    LiveVolAt ta m (ca.live ++ stkLive stk) (frameVolB fa fstk) := by
  intro b hb blk x i hblk hx hi hV
  have hwf : fa.fl.WF FL.prof fa.fn := by rw [ha.fn]; exact ha.frame.2
  have := hf.sp_eq; have := hf.lo; have := hf.caller; have := hf.hi
  simp only [frameVolB, Bool.or_eq_true] at hV
  rcases List.mem_append.1 hb with hb | hb <;> rcases hV with hV | hV
  · exact ha.volSlot hnd (by omega) b hb blk x i hblk hx hi hV
  · exfalso
    obtain ⟨fr, rest, rfl, hlo⟩ := stackVolB_lo hs hn hV
    rcases live_loc ha (by omega) hf.sp_eq hb hblk hx with ⟨h1, h2, -, -⟩ | ⟨vf, hvf, rfl, rfl, hsz⟩
    · simp only [stkSp] at hf
      have := hf.hi
      omega
    · cases fr with
      | pending => simp only [VaOutAt] at hv; rw [hv] at hvf; cases hvf
      | internal c dst body term =>
        obtain ⟨blk', hb', -, -, -, hle⟩ := hv vf hvf
        rw [hblk] at hb'; cases hb'
        simp only [fframeAct] at hlo
        omega
  · exfalso
    obtain ⟨-, h2⟩ := volSlotB_bounds hwf hf hV
    obtain ⟨h1, -⟩ := stk_avoid hs hn hvs b hb blk x hblk hx
    omega
  · exact ih b hb blk x i hblk hx hi hV

theorem stk_volAt (hok : ProgOk gs) : ∀ {stk : List Cfg.Frame} {fstk : List FFrame}, StackRel FL ta m stk fstk →
    Nested FL fstk → VaOutStk m stk fstk → StkCode gs stk → LiveVolAt ta m (stkLive stk) (stackVolB fstk)
  | _, _, .nil, _, _, _ => by intro b hb; simp [stkLive] at hb
  | _, _, .internal (a := ca) (fa := fa) (stk := stk) (fstk := fstk) ha hs, ⟨hf, hn⟩, hv, hc
  | _, _, .pending (a := ca) (fa := fa) (stk := stk) (fstk := fstk) ha hs, ⟨hf, hn⟩, hv, hc => by
    have hnd := (funcOk_of_mem hok hc.1.1).slotIds
    have h := frame_volAt ha hnd hs hf hn hv.1 hv.2 (stk_volAt hok hs hn hv.2 hc.2)
    intro b hb
    simp only [stkLive, List.flatMap_cons, frameAct] at hb
    exact h b hb

/-- **`VolAt` of the volatile bytes while an activation runs**
(`Cfg.volAllB`): the static ones' (`FrameInv.vol`) and the live
frames'. -/
theorem run_volAt (hok : ProgOk gs) {ca : Cfg.Act} {fa : FAct} {stk : List Cfg.Frame} {fstk : List FFrame}
    {body : List Inst} {term : Term}
    (hown : StackOwn FL ta m (ca.live ++ stkLive stk) (callsOf FL none fa.base fstk))
    (hvol : VolAt ta m FL.volB) (ha : ActRel FL ta m ca fa) (hs : StackRel FL ta m stk fstk)
    (hf : Fits FL fa (stkSp FL fstk)) (hn : Nested FL fstk) (hr : PendRoom fstk)
    (hva : VaOutAt m ca fa fstk ∧ VaOutStk m stk fstk) (hc : CodeAt gs ca.unit ca.fn body term ∧ StkCode gs stk) :
    VolAt ta m (volAllB FL fa fstk) := by
  intro b blk x i hblk hal ho hx hi hV
  simp only [volAllB, Bool.or_eq_true] at hV
  rcases hV with hV | hV
  · exact hvol b blk x i hblk hal ho hx hi hV
  have hwf : fa.fl.WF FL.prof fa.fn := by rw [ha.fn]; exact ha.frame.2
  have := hf.sp_eq; have := hf.lo; have := hf.caller; have := hf.hi
  have htop := stkSp_le_top hn
  -- The byte is in the stack, held by a call.
  have hheld : FL.stackLo ≤ x + i ∧ x + i < FL.top ∧ ∃ c ∈ callsOf FL none fa.base fstk, c.Holds (x + i) := by
    simp only [frameVolB, Bool.or_eq_true] at hV
    rcases hV with hV | hV
    · have := volSlotB_bounds hwf hf hV
      obtain ⟨c, hc, hh⟩ := run_frame_held hf hn (x := x + i) (by omega) (by omega)
      exact ⟨by omega, by omega, c, hc, hh⟩
    · exact stackVolB_held hs hn hr (by omega) hV
  obtain ⟨hlo, htp, c, hcm, hh⟩ := hheld
  rcases hown b blk x hblk hal hx with hout | hb | ⟨-, -, -, hnh⟩
  · unfold OutStack at hout; omega
  · have hnd := (funcOk_of_mem hok hc.1.1).slotIds
    exact frame_volAt ha hnd hs hf hn hva.1 hva.2 (stk_volAt hok hs hn hva.2 hc.2) b hb blk x i hblk hx hi hV
  · exact absurd hh (hnh i hi c hcm)

/-! ### `VolCover` of the live frames' volatile bytes -/

/-- A volatile bit of a live instance of an activation is at a volatile
slot byte of its frame. -/
theorem ActRel.volCover {ca : Cfg.Act} {fa : FAct} (ha : ActRel FL ta m ca fa) {b : BlockId} (hb : b ∈ ca.live)
    {blk : C.Block} (hblk : m.blocks b = some blk) {x : Nat} (hx : ta b = some x) {j k : Nat}
    (hv : blk.VolatileAt j k) : fa.volSlotB (x + j) = true := by
  by_cases hnv : IsVaBlock ca b
  · exfalso
    obtain ⟨vf, hvf, hb'⟩ := hnv
    have hty := ha.vaTy vf hvf b hb hb' blk hblk
    unfold C.Block.VolatileAt at hv; rw [hty] at hv; exact hv
  obtain ⟨s, d, o, blk', hs, hd, hdm, hid, ho, hta, -, -, hb', -, -, hsz⟩ := ha.slotAt hb hnv
  rw [hblk] at hb'; cases hb'
  rw [hx] at hta; cases hta
  have hty := ha.slotTy b hb s d blk hs hd hblk
  unfold C.Block.VolatileAt at hv
  rw [hty, declTy_eq_slotObjTy] at hv
  obtain ⟨hj, hk⟩ := hv
  refine slotVolB_iff.2 ⟨d, by rw [ha.fn]; exact hdm, o, by rw [hid]; exact ho, by omega, by omega, k, ?_⟩
  rw [show fa.base - o + j - (fa.base - o) = j by omega, ha.fn, ha.unit, ← hsz]
  exact hk

theorem stk_volCover : ∀ {stk : List Cfg.Frame} {fstk : List FFrame}, StackRel FL ta m stk fstk →
    ∀ b ∈ stkLive stk, ∀ blk x j k, m.blocks b = some blk → ta b = some x → blk.VolatileAt j k →
      stackVolB fstk (x + j) = true
  | _, _, .nil, b, hb, _, _, _, _, _, _, _ => by simp [stkLive] at hb
  | _, _, .internal ha hs, b, hb, blk, x, j, k, hblk, hx, hv
  | _, _, .pending ha hs, b, hb, blk, x, j, k, hblk, hx, hv => by
    simp only [stkLive, List.flatMap_cons, frameAct, List.mem_append] at hb
    simp only [stackVolB, Bool.or_eq_true]
    rcases hb with hb | hb
    · exact .inl (ha.volCover hb hblk hx hv)
    · exact .inr (stk_volCover hs b hb blk x j k hblk hx hv)

/-- **`VolCover` of the volatile bytes while an activation runs**
(`Cfg.volAllB`), from where the frame invariant keeps the volatile bits
(`FrameInv.cover`). -/
theorem run_volCover {ca : Cfg.Act} {fa : FAct} {stk : List Cfg.Frame} {fstk : List FFrame} {Cs : List ActiveCall}
    (hown : StackOwn FL ta m (ca.live ++ stkLive stk) Cs) (hcov : VolCoverStk FL ta m)
    (ha : ActRel FL ta m ca fa) (hs : StackRel FL ta m stk fstk) :
    VolCover ta m (volAllB FL fa fstk) := by
  intro b blk x j k hblk hal ho hx hv
  simp only [volAllB, frameVolB, Bool.or_eq_true]
  rcases hcov b blk x j k hblk hal ho hx hv with h | ⟨hne, hlo, htp⟩
  · exact .inl h
  have hj := volatileAt_lt_size hv
  rcases hown b blk x hblk hal hx with hout | hb | ⟨heq, -, -, -⟩
  · unfold OutStack at hout; omega
  · rcases List.mem_append.1 hb with hb | hb
    · exact .inr (.inl (ha.volCover hb hblk hx hv))
    · exact .inr (.inr (stk_volCover hs b hb blk x j k hblk hx hv))
  · exact absurd heq hne

end VerifiedCC.Bridge
