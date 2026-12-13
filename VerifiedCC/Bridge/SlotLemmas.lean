/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.StepCases

/-!
# The memory bridge: lemmas for instructions, `alloc` and `free`

* Geometry of the flat stack: where slot instances are (`ActRel.slotAt`),
  suspended activations' instances lie above the stack pointer
  (`stkLive_above`), and no live object meets a reserved byte
  (`reserved_run`, `reserved_wait`: the `reserved` field of `FrameInv`
  derived from `Geo`, `StackOwn` and the activations' relations).
* Relations that only look at some blocks survive changes to the others
  (`ActRel.preserve`, `StackRel.preserve`).
* `Mem.freeAll` of a list of live blocks, duplicates allowed
  (`MemInv.freeAll_dup`), and `Cfg.eraseEach` on a list without
  duplicates.

Owner: lane C.
-/

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg Sem

/-! ### Geometry -/

theorem frameBase_le (x : Nat) : frameBase x ≤ x := by unfold frameBase; omega

theorem frameBase_mono {x y : Nat} (h : x ≤ y) : frameBase x ≤ frameBase y := by
  unfold frameBase; exact Nat.mul_le_mul_right _ (Nat.div_le_div_right h)

theorem le_frameBase {x y : Nat} (hx : x % 16 = 0) (h : x ≤ y) : x ≤ frameBase y := by
  unfold frameBase; omega

theorem stkSp_le_top {FL : FlatLayout} : ∀ {stk : List FFrame}, Nested FL stk → stkSp FL stk ≤ FL.top
  | [], _ => Nat.le_refl _
  | fr :: _, ⟨hf, hn⟩ => by
    have := stkSp_le_top hn
    have := hf.caller; have := hf.hi
    show (fframeAct fr).base - (fframeAct fr).fl.size ≤ FL.top
    omega

theorem Fits.sp_lo {FL : FlatLayout} {a : FAct} {hi : Nat} (h : Fits FL a hi) : FL.stackLo ≤ a.sp := by
  have := h.lo; unfold FAct.sp; omega

/-- Where a live slot instance of an activation is: at its slot's offset
in the frame, of the slot's size. -/
theorem ActRel.slotAt {FL : FlatLayout} {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct}
    (h : ActRel FL ta m a fa) {b : BlockId} (hb : b ∈ a.live) :
    ∃ s d o blk, a.slots s = some b ∧ a.fn.slotDecl s = some d ∧ d ∈ a.fn.slots ∧ d.id = s ∧
      fa.fl.slotOff s = some o ∧ ta b = some (fa.base - o) ∧ d.size + 8 ≤ o ∧ o ≤ fa.fl.size ∧
      m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ blk.size = d.size := by
  obtain ⟨s, d, blk, hs, hd, hblk, hal, ho, hsz⟩ := h.live b hb
  have hdm : d ∈ a.fn.slots ∧ d.id = s := by
    unfold Func.slotDecl at hd
    exact ⟨List.mem_of_find?_eq_some hd, by simpa using List.find?_some hd⟩
  obtain ⟨blk', x, hb', hta, hx⟩ := h.slots s b hs
  rw [hblk] at hb'; cases hb'
  have hwf := h.frame.2
  obtain ⟨o, ho', h1, h2, -⟩ := hwf.slot d hdm.1
  rw [hdm.2] at ho'
  have : x = fa.base - o := by
    simp [FAct.slotAddr, slotAddrAt, ho'] at hx; omega
  subst this
  exact ⟨s, d, o, blk, hs, hd, hdm.1, hdm.2, ho', hta, h1, h2, hblk, hal, ho, hsz⟩

/-- Address bounds of a live slot instance. -/
theorem ActRel.live_bounds {FL : FlatLayout} {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct} {hi : Nat}
    (h : ActRel FL ta m a fa) (hf : Fits FL fa hi) {b : BlockId} (hb : b ∈ a.live) :
    ∃ y blk, ta b = some y ∧ m.blocks b = some blk ∧ fa.sp ≤ y ∧ y + blk.size + 8 ≤ fa.base := by
  obtain ⟨s, d, o, blk, -, -, -, -, -, hta, h1, h2, hblk, -, -, hsz⟩ := h.slotAt hb
  have := hf.lo
  refine ⟨_, blk, hta, hblk, ?_, ?_⟩
  · show fa.base - fa.fl.size ≤ fa.base - o; omega
  · omega

/-- The live instances of suspended activations lie at or above the
innermost one's stack pointer. -/
theorem stkLive_above {FL : FlatLayout} {ta : TA} {m : Mem} :
    ∀ {stk : List Cfg.Frame} {fstk : List FFrame}, StackRel FL ta m stk fstk → Nested FL fstk →
      ∀ b ∈ stkLive stk, ∃ y blk, ta b = some y ∧ m.blocks b = some blk ∧ stkSp FL fstk ≤ y ∧
        y + blk.size ≤ FL.top
  | _, _, .nil, _, b, hb => by simp [stkLive] at hb
  | _, _, .internal (a := a) (fa := fa) ha hs, ⟨hf, hn⟩, b, hb => by
    have hf : Fits FL fa _ := hf
    simp only [stkLive, List.flatMap_cons, List.mem_append, frameAct] at hb
    rcases hb with hb | hb
    · obtain ⟨y, blk, hta, hblk, h1, h2⟩ := ha.live_bounds hf hb
      have := stkSp_le_top hn; have := hf.caller; have := hf.hi
      exact ⟨y, blk, hta, hblk, h1, by omega⟩
    · obtain ⟨y, blk, hta, hblk, h1, h2⟩ := stkLive_above hs hn b hb
      have := hf.caller; have := hf.hi
      refine ⟨y, blk, hta, hblk, ?_, h2⟩
      show fa.base - fa.fl.size ≤ y; omega
  | _, _, .pending (a := a) (fa := fa) ha hs, ⟨hf, hn⟩, b, hb => by
    have hf : Fits FL fa _ := hf
    simp only [stkLive, List.flatMap_cons, List.mem_append, frameAct] at hb
    rcases hb with hb | hb
    · obtain ⟨y, blk, hta, hblk, h1, h2⟩ := ha.live_bounds hf hb
      have := stkSp_le_top hn; have := hf.caller; have := hf.hi
      exact ⟨y, blk, hta, hblk, h1, by omega⟩
    · obtain ⟨y, blk, hta, hblk, h1, h2⟩ := stkLive_above hs hn b hb
      have := hf.caller; have := hf.hi
      refine ⟨y, blk, hta, hblk, ?_, h2⟩
      show fa.base - fa.fl.size ≤ y; omega

/-! ### Reserved bytes -/

theorem FAct.reserved_bounds {a : FAct} {z : Nat} (h : a.reserved z = true) : a.sp ≤ z ∧ z < a.base := by
  simp only [FAct.reserved, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

/-- Every reserved byte of a nested call stack is in the stack, at or
above the innermost suspended activation's frame base. -/
theorem stackReserved_bounds {FL : FlatLayout} (hlo : FL.stackLo % 16 = 0) {z : Nat} :
    ∀ {fstk : List FFrame}, Nested FL fstk → stackReserved fstk z = true →
      frameBase (stkSp FL fstk) ≤ z ∧ FL.stackLo ≤ z ∧ z < FL.top
  | [], _, h => by simp [stackReserved] at h
  | fr :: rest, ⟨hf, hn⟩, h => by
    have htop := stkSp_le_top hn
    have h1 := hf.caller; have h2 := hf.hi; have h3 := hf.sp_lo
    have hsb : (fframeAct fr).sp ≤ (fframeAct fr).base := by unfold FAct.sp; omega
    have hfb := frameBase_le (fframeAct fr).sp
    have hrest : stackReserved rest z = true → frameBase (fframeAct fr).sp ≤ z ∧ FL.stackLo ≤ z ∧ z < FL.top := by
      intro hr
      obtain ⟨g1, g2, g3⟩ := stackReserved_bounds hlo hn hr
      exact ⟨Nat.le_trans (frameBase_mono (by omega)) g1, g2, g3⟩
    have hown : (fframeAct fr).reserved z = true → frameBase (fframeAct fr).sp ≤ z ∧ FL.stackLo ≤ z ∧ z < FL.top := by
      intro hr
      have := FAct.reserved_bounds hr
      exact ⟨by omega, by omega, by omega⟩
    cases fr with
    | internal a dst rest' term =>
      simp only [stackReserved, Bool.or_eq_true] at h
      rcases h with h | h
      · exact hown h
      · exact hrest h
    | pending a dst ret f rest' term =>
      simp only [stackReserved, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with (h | h) | h
      · have := le_frameBase hlo h3
        exact ⟨h.1, by simp only [fframeAct] at this; omega, by simp only [fframeAct] at hsb h1 h2; omega⟩
      · exact hown h
      · exact hrest h

/-- The bytes of a live slot instance are in its slot. -/
theorem ActRel.inSlot {FL : FlatLayout} {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct}
    (h : ActRel FL ta m a fa) {b : BlockId} (hb : b ∈ a.live) {y : Nat} (hy : ta b = some y) {blk : C.Block}
    (hblk : m.blocks b = some blk) {i : Nat} (hi : i < blk.size) : fa.inSlot (y + i) = true := by
  obtain ⟨s, d, o, blk', -, -, hd, hds, ho, hta, h1, h2, hblk', -, -, hsz⟩ := h.slotAt hb
  rw [hy] at hta; cases hta
  rw [hblk] at hblk'; cases hblk'
  unfold FAct.inSlot
  rw [List.any_eq_true]
  refine ⟨d, h.fn ▸ hd, ?_⟩
  rw [hds, ho]
  simp only [decide_eq_true_eq]
  omega

theorem ActRel.not_reserved {FL : FlatLayout} {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct}
    (h : ActRel FL ta m a fa) {b : BlockId} (hb : b ∈ a.live) {y : Nat} (hy : ta b = some y) {blk : C.Block}
    (hblk : m.blocks b = some blk) {i : Nat} (hi : i < blk.size) : fa.reserved (y + i) = false := by
  simp [FAct.reserved, h.inSlot hb hy hblk hi]

/-- No live slot instance of a suspended activation meets a reserved byte
of the call stack. -/
theorem stack_avoid {FL : FlatLayout} (hlo : FL.stackLo % 16 = 0) {ta : TA} {m : Mem} :
    ∀ {stk : List Cfg.Frame} {fstk : List FFrame}, StackRel FL ta m stk fstk → Nested FL fstk →
      ∀ b ∈ stkLive stk, ∀ y blk i, ta b = some y → m.blocks b = some blk → i < blk.size →
        stackReserved fstk (y + i) = false
  | _, _, .nil, _, b, hb, _, _, _, _, _, _ => by simp [stkLive] at hb
  | _, _, .internal (a := a) (fa := fa) (fstk := fstk) ha hs, ⟨hf, hn⟩, b, hb, y, blk, i, hy, hblk, hi => by
    have hf : Fits FL fa _ := hf
    simp only [stkLive, List.flatMap_cons, List.mem_append, frameAct] at hb
    have h1 := hf.caller; have h2 := hf.hi; have h3 := hf.base16
    simp only [stackReserved, Bool.or_eq_false_iff]
    rcases hb with hb | hb
    · obtain ⟨y', blk', hy', hblk', g1, g2⟩ := ha.live_bounds hf hb
      rw [hy] at hy'; cases hy'; rw [hblk] at hblk'; cases hblk'
      refine ⟨ha.not_reserved hb hy hblk hi, ?_⟩
      cases hr : stackReserved fstk (y + i)
      · rfl
      · have := (stackReserved_bounds hlo hn hr).1
        have := le_frameBase h3 (Nat.le_trans h1 h2)
        omega
    · obtain ⟨y', blk', hy', hblk', g1, -⟩ := stkLive_above hs hn b hb
      rw [hy] at hy'; cases hy'
      refine ⟨?_, stack_avoid hlo hs hn b hb y blk i hy hblk hi⟩
      cases hr : fa.reserved (y + i)
      · rfl
      · have := (FAct.reserved_bounds hr).2; omega
  | _, _, .pending (a := a) (fa := fa) (fstk := fstk) ha hs, ⟨hf, hn⟩, b, hb, y, blk, i, hy, hblk, hi => by
    have hf : Fits FL fa _ := hf
    simp only [stkLive, List.flatMap_cons, List.mem_append, frameAct] at hb
    have h1 := hf.caller; have h2 := hf.hi; have h3 := hf.base16
    simp only [stackReserved, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    rcases hb with hb | hb
    · obtain ⟨y', blk', hy', hblk', g1, g2⟩ := ha.live_bounds hf hb
      rw [hy] at hy'; cases hy'; rw [hblk] at hblk'; cases hblk'
      refine ⟨⟨by omega, ha.not_reserved hb hy hblk hi⟩, ?_⟩
      cases hr : stackReserved fstk (y + i)
      · rfl
      · have := (stackReserved_bounds hlo hn hr).1
        have := le_frameBase h3 (Nat.le_trans h1 h2)
        omega
    · obtain ⟨y', blk', hy', hblk', g1, -⟩ := stkLive_above hs hn b hb
      rw [hy] at hy'; cases hy'
      have hsb : fa.sp ≤ fa.base := by unfold FAct.sp; omega
      refine ⟨⟨by omega, ?_⟩, stack_avoid hlo hs hn b hb y blk i hy hblk hi⟩
      cases hr : fa.reserved (y + i)
      · rfl
      · have := (FAct.reserved_bounds hr).2; omega

/-- **No live object meets a reserved byte** while an activation runs:
`FrameInv.reserved` from the geometry. -/
theorem reserved_run {FL : FlatLayout} (hlo : FL.stackLo % 16 = 0) {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct}
    {stk : List Cfg.Frame} {fstk : List FFrame} (hf : Fits FL fa (stkSp FL fstk)) (hn : Nested FL fstk)
    (hown : StackOwn FL ta m (a.live ++ stkLive stk)) (ha : ActRel FL ta m a fa) (hs : StackRel FL ta m stk fstk) :
    Avoids ta m (runReserved fa fstk) fun _ => true := by
  intro b blk y i hb hal _ _ hy hi
  have htop := stkSp_le_top hn
  have h1 := hf.caller; have h2 := hf.hi; have h3 := hf.base16; have h4 := hf.sp_lo
  simp only [runReserved, Bool.or_eq_false_iff]
  rcases hown b blk y hb hal hy with hout | hl
  · unfold OutStack at hout
    constructor
    · cases hr : fa.reserved (y + i)
      · rfl
      · have := FAct.reserved_bounds hr; omega
    · cases hr : stackReserved fstk (y + i)
      · rfl
      · have := stackReserved_bounds hlo hn hr; omega
  · rcases List.mem_append.1 hl with hl | hl
    · refine ⟨ha.not_reserved hl hy hb hi, ?_⟩
      obtain ⟨y', blk', hy', hblk', g1, g2⟩ := ha.live_bounds hf hl
      rw [hy] at hy'; cases hy'; rw [hb] at hblk'; cases hblk'
      cases hr : stackReserved fstk (y + i)
      · rfl
      · have := (stackReserved_bounds hlo hn hr).1
        have := le_frameBase h3 (Nat.le_trans h1 h2)
        omega
    · obtain ⟨y', blk', hy', hblk', g1, -⟩ := stkLive_above hs hn b hl
      rw [hy] at hy'; cases hy'
      refine ⟨?_, stack_avoid hlo hs hn b hl y blk i hy hb hi⟩
      cases hr : fa.reserved (y + i)
      · rfl
      · have := (FAct.reserved_bounds hr).2; omega

/-- No live object meets a reserved byte while the environment has control. -/
theorem reserved_wait {FL : FlatLayout} (hlo : FL.stackLo % 16 = 0) {ta : TA} {m : Mem}
    {stk : List Cfg.Frame} {fstk : List FFrame} (hn : Nested FL fstk)
    (hown : StackOwn FL ta m (stkLive stk)) (hs : StackRel FL ta m stk fstk) :
    Avoids ta m (stackReserved fstk) fun _ => true := by
  intro b blk y i hb hal _ _ hy hi
  rcases hown b blk y hb hal hy with hout | hl
  · unfold OutStack at hout
    cases hr : stackReserved fstk (y + i)
    · rfl
    · have := stackReserved_bounds hlo hn hr; omega
  · exact stack_avoid hlo hs hn b hl y blk i hy hb hi

end VerifiedCC.Bridge

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg Sem

/-! ### Memory changes that keep every block -/

theorem Keeps.back {m m' : Mem} (hk : Keeps m m') {b : BlockId} {blk' : C.Block} (h : m'.blocks b = some blk') :
    ∃ blk, m.blocks b = some blk ∧ blk'.size = blk.size ∧ blk'.alive = blk.alive ∧ blk'.kind = blk.kind ∧
      blk'.owner = blk.owner := by
  cases hm : m.blocks b with
  | none => rw [hk.gone b hm] at h; cases h
  | some blk =>
    obtain ⟨blk'', h'', hs, -, hal, hkd, how, -⟩ := hk.kept b blk hm
    rw [h] at h''; cases h''
    exact ⟨blk, rfl, hs, hal, hkd, how⟩

theorem StackOwn.keeps {FL : FlatLayout} {ta : TA} {m m' : Mem} {L : List BlockId} (h : StackOwn FL ta m L)
    (hk : Keeps m m') : StackOwn FL ta m' L := by
  intro b blk' x hb hal hx
  obtain ⟨blk, hb0, hs, hal', -, -⟩ := hk.back hb
  rw [hs]; exact h b blk x hb0 (hal' ▸ hal) hx

theorem FunInv.keeps {genv : C.Sym → Option BlockId} {gs : List Cfg.Unit} {FL : FlatLayout} {ta : TA}
    {m m' : Mem} (h : FunInv genv gs FL ta m) (hk : Keeps m m') : FunInv genv gs FL ta m' := by
  intro b blk' uo x hb hkd
  obtain ⟨blk, hb0, -, hal, hkd', how⟩ := hk.back hb
  obtain ⟨h1, h2, h3⟩ := h b blk uo x hb0 (hkd' ▸ hkd)
  exact ⟨hal ▸ h1, how ▸ h2, h3⟩

theorem writeBytes_isSome {f f' : FMem} {a : Nat} {ws : List (BitVec 8)} (h : writeBytes f a ws = some f')
    {x : Nat} (hx : (f x).isSome) : (f' x).isSome := by
  rw [writeBytes_eq h x]
  split
  · rename_i hj; rw [List.getElem?_eq_getElem (by omega)]; rfl
  · exact hx

theorem StackMapped.instr {FL : FlatLayout} {a : FAct} {R W : Nat → Bool} {f f' : FMem} {i : Instr}
    {temps : FTemps} (hm : StackMapped FL f) (h : a.instr FL R W f i = some (temps, f')) : StackMapped FL f' := by
  intro x h1 h2
  have hx := hm x h1 h2
  cases i
  case store =>
    simp only [FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, f₁, hst, -, rfl⟩ := h
    unfold storeBytes at hst
    split at hst
    · cases hst
    · exact writeBytes_isSome hst hx
  case call => simp [FAct.instr] at h
  all_goals
    simp only [FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    grind

end VerifiedCC.Bridge
