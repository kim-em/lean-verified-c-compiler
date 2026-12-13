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

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg Sem

/-! ### `free`: ending lifetimes, possibly twice -/

/-- Ending the lifetime of a block whose lifetime every block's meets (a
live block, or one that died after every block was born). -/
theorem MemInv.free' {ta : TA} {m : Mem} {f : FMem} (hI : MemInv ta m f) {b : BlockId} {blk : C.Block}
    (hb : m.blocks b = some blk) (hov : ∀ b' c, m.blocks b' = some c → Mem.lifetimesOverlap c blk) :
    MemInv ta (m.free b blk) f := by
  have hle := memExt_free (ta := ta) hb
  have hblk : ∀ b' blk', (m.free b blk).blocks b' = some blk' →
      (b' = b ∧ blk' = { blk with alive := false, died := some m.clock }) ∨
        (b' ≠ b ∧ m.blocks b' = some blk') := by
    intro b' blk' h
    rw [free_blocks] at h
    by_cases hbb : b' = b
    · subst hbb; simp at h; exact Or.inl ⟨rfl, h.symm⟩
    · simp [hbb] at h; exact Or.inr ⟨hbb, h⟩
  have hov' : ∀ b' c, m.blocks b' = some c → Overlap { blk with alive := false, died := some m.clock } c →
      Overlap blk c := by
    intro b' c hc h
    refine ⟨?_, hov b' c hc⟩
    have := h.1; unfold Mem.lifetimesOverlap at this ⊢; exact this
  have hov'' : ∀ b' c, m.blocks b' = some c → Overlap c { blk with alive := false, died := some m.clock } →
      Overlap c blk := by
    intro b' c hc h
    refine ⟨hov b' c hc, ?_⟩
    have := h.2; unfold Mem.lifetimesOverlap at this ⊢; exact this
  constructor
  · intro b'; rw [free_blocks]; by_cases hbb : b' = b
    · subst hbb; simp [← hI.alloc b', hb]
    · simp [hbb, hI.alloc b']
  · intro b' blk' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.placed b' blk hb
    · exact hI.placed b' blk' h
  · intro b' blk' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.pos b' blk hb
    · exact hI.pos b' blk' h
  · intro b' blk' a' h hadd
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.revealed b' blk a' hb hadd
    · exact hI.revealed b' blk' a' h hadd
  · intro b' blk' h he
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.exposed b' blk hb he
    · exact hI.exposed b' blk' h he
  · intro b₁ b₂ blk₁ blk₂ a₁ a₂ hne h₁ h₂ hta₁ hta₂ hov
    rcases hblk b₁ blk₁ h₁ with ⟨rfl, rfl⟩ | ⟨-, h₁'⟩ <;> rcases hblk b₂ blk₂ h₂ with ⟨rfl, rfl⟩ | ⟨-, h₂'⟩
    · exact absurd rfl hne
    · exact hI.disjoint _ _ blk blk₂ a₁ a₂ hne hb h₂' hta₁ hta₂ (hov' _ _ h₂' hov)
    · exact hI.disjoint _ _ blk₁ blk a₁ a₂ hne h₁' hb hta₁ hta₂ (hov'' _ _ h₁' hov)
    · exact hI.disjoint _ _ blk₁ blk₂ a₁ a₂ hne h₁' h₂' hta₁ hta₂ hov
  · intro b' blk' a' i h hal' ho' hta' hi
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · simp at hal'
    · obtain ⟨w, hw, hr⟩ := hI.contents b' blk' a' i h hal' ho' hta' hi
      exact ⟨w, hw, hle.byteRel hr⟩
  · intro b' blk' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · have := hI.born b' blk hb; simp; omega
    · have := hI.born b' blk' h; simp; omega
  · intro b' blk' d h hd'
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · simp at hd'; simp; omega
    · have := hI.died b' blk' d h hd'; simp; omega
  · intro b' blk' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · simp
    · exact hI.aliveIff b' blk' h
  · exact hle.cons rfl hI.cons

theorem freeAll_none {m : Mem} {b : BlockId} (bs : List BlockId) (h : m.blocks b = none) :
    m.freeAll (b :: bs) = m.freeAll bs := by
  simp [Mem.freeAll, h]

/-- The blocks outside `bs` are untouched. -/
theorem freeAll_blocks_of_not_mem : ∀ (bs : List BlockId) (m : Mem) {b : BlockId}, b ∉ bs →
    (m.freeAll bs).blocks b = m.blocks b
  | [], _, _, _ => rfl
  | b' :: bs, m, b, hb => by
    have hne : b ≠ b' := fun e => hb (e ▸ List.mem_cons_self ..)
    have hb' : b ∉ bs := fun h => hb (List.mem_cons_of_mem _ h)
    cases h : m.blocks b' with
    | none => rw [freeAll_none bs h]; exact freeAll_blocks_of_not_mem bs m hb'
    | some blk =>
      rw [freeAll_cons_some bs h, freeAll_blocks_of_not_mem bs _ hb', free_blocks]
      simp [hne]

/-- What `freeAll` keeps of every block. -/
theorem freeAll_back : ∀ (bs : List BlockId) (m : Mem) {b : BlockId} {blk' : C.Block},
    (m.freeAll bs).blocks b = some blk' → ∃ blk, m.blocks b = some blk ∧ blk'.size = blk.size ∧
      blk'.kind = blk.kind ∧ blk'.owner = blk.owner ∧ blk'.addr = blk.addr ∧ blk'.born = blk.born ∧
      (blk'.alive = true → blk.alive = true ∧ b ∉ bs)
  | [], m, b, blk', h => ⟨blk', h, rfl, rfl, rfl, rfl, rfl, fun h => ⟨h, by simp⟩⟩
  | b' :: bs, m, b, blk', h => by
    cases hm : m.blocks b' with
    | none =>
      rw [freeAll_none bs hm] at h
      obtain ⟨blk, h1, e1, e2, e3, e4, e5, e6⟩ := freeAll_back bs m h
      refine ⟨blk, h1, e1, e2, e3, e4, e5, fun ha => ⟨(e6 ha).1, ?_⟩⟩
      intro hmem
      rcases List.mem_cons.1 hmem with rfl | hmem
      · rw [hm] at h1; cases h1
      · exact (e6 ha).2 hmem
    | some c =>
      rw [freeAll_cons_some bs hm] at h
      obtain ⟨blk, h1, e1, e2, e3, e4, e5, e6⟩ := freeAll_back bs _ h
      rw [free_blocks] at h1
      by_cases hbb : b = b'
      · subst hbb
        simp only [↓reduceIte, Option.some.injEq] at h1
        subst h1
        refine ⟨c, hm, e1, e2, e3, e4, e5, fun ha => ?_⟩
        have := (e6 ha).1; simp at this
      · simp only [hbb, ↓reduceIte] at h1
        refine ⟨blk, h1, e1, e2, e3, e4, e5, fun ha => ⟨(e6 ha).1, ?_⟩⟩
        intro hmem
        rcases List.mem_cons.1 hmem with rfl | hmem
        · exact hbb rfl
        · exact (e6 ha).2 hmem

/-- Freeing blocks whose lifetimes every block's meets (`Mem.freeAll`;
`bs` may repeat a block). -/
theorem MemInv.freeAll' {ta : TA} {f : FMem} : ∀ (bs : List BlockId) {m : Mem}, MemInv ta m f →
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → ∀ b' c, m.blocks b' = some c → Mem.lifetimesOverlap c blk) →
    MemInv ta (m.freeAll bs) f ∧ MemExt ta ta m (m.freeAll bs)
  | [], m, hI, _ => ⟨hI, MemExt.refl ta m⟩
  | b :: bs, m, hI, hov => by
    cases hb : m.blocks b with
    | none =>
      rw [freeAll_none bs hb]
      exact MemInv.freeAll' bs hI fun b' hb' => hov b' (List.mem_cons_of_mem _ hb')
    | some blk =>
      rw [freeAll_cons_some bs hb]
      have hI' := hI.free' hb (hov b (List.mem_cons_self ..) blk hb)
      have h := MemInv.freeAll' bs hI' (by
        intro b₁ hb₁ blk₁ h₁ b₂ c h₂
        rw [free_blocks] at h₁ h₂
        have hc : ∃ c₀, m.blocks b₂ = some c₀ ∧ c.born = c₀.born := by
          by_cases e : b₂ = b
          · subst e; simp only [↓reduceIte, Option.some.injEq] at h₂; subst h₂; exact ⟨blk, hb, rfl⟩
          · simp only [e, ↓reduceIte] at h₂; exact ⟨c, h₂, rfl⟩
        obtain ⟨c₀, hc₀, hbc⟩ := hc
        by_cases e : b₁ = b
        · subst e; simp only [↓reduceIte, Option.some.injEq] at h₁; subst h₁
          have := hI.born b₂ c₀ hc₀
          unfold Mem.lifetimesOverlap; simp only; omega
        · simp only [e, ↓reduceIte] at h₁
          have := hov b₁ (List.mem_cons_of_mem _ hb₁) blk₁ h₁ b₂ c₀ hc₀
          unfold Mem.lifetimesOverlap at this ⊢; rw [hbc]; exact this)
      exact ⟨h.1, (memExt_free hb).trans h.2⟩

/-! ### Erasing instances from the live list -/

theorem eraseEach_mem : ∀ (bs : List BlockId) {l : List BlockId}, l.Nodup → ∀ b,
    b ∈ eraseEach l bs ↔ b ∈ l ∧ b ∉ bs
  | [], l, _, b => by simp [eraseEach]
  | b' :: bs, l, hl, b => by
    simp only [eraseEach]
    rw [eraseEach_mem bs (hl.erase b') b, hl.mem_erase_iff]
    simp only [List.mem_cons, not_or]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, h1, h3⟩
    · rintro ⟨h2, h1, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem eraseEach_nodup : ∀ (bs : List BlockId) {l : List BlockId}, l.Nodup → (eraseEach l bs).Nodup
  | [], _, hl => hl
  | b' :: bs, _, hl => eraseEach_nodup bs (hl.erase b')

end VerifiedCC.Bridge

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg Sem

/-! ### Relations kept when the live slot instances' blocks are -/

theorem ActRel.preserve {FL : FlatLayout} {ta ta' : TA} {m m' : Mem} {a : Cfg.Act} {fa : FAct}
    (h : ActRel FL ta m a fa) (he : MemExt ta ta' m m') (hs : ∀ b ∈ a.live, m'.blocks b = m.blocks b) :
    ActRel FL ta' m' a fa where
  unit := h.unit
  fn := h.fn
  frame := h.frame
  temps := h.temps.ext he
  slots := h.slots.ext he
  live b hb := by rw [hs b hb]; exact h.live b hb
  liveNodup := h.liveNodup

theorem StackRel.preserve {FL : FlatLayout} {ta ta' : TA} {m m' : Mem} (he : MemExt ta ta' m m') :
    ∀ {stk fstk}, StackRel FL ta m stk fstk → (∀ b ∈ stkLive stk, m'.blocks b = m.blocks b) →
      StackRel FL ta' m' stk fstk
  | _, _, .nil, _ => .nil
  | _, _, .internal ha hs, h => .internal
      (ha.preserve he fun b hb => h b (by simp [stkLive, frameAct, hb]))
      (StackRel.preserve he hs fun b hb => h b (by simp only [stkLive, List.flatMap_cons, List.mem_append]; exact .inr hb))
  | _, _, .pending ha hs, h => .pending
      (ha.preserve he fun b hb => h b (by simp [stkLive, frameAct, hb]))
      (StackRel.preserve he hs fun b hb => h b (by simp only [stkLive, List.flatMap_cons, List.mem_append]; exact .inr hb))

/-- The running activation's live instances are not a suspended one's. -/
theorem live_disjoint {FL : FlatLayout} {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct} {stk : List Cfg.Frame}
    {fstk : List FFrame} (ha : ActRel FL ta m a fa) (hs : StackRel FL ta m stk fstk) (hf : Fits FL fa (stkSp FL fstk))
    (hn : Nested FL fstk) {b : BlockId} (h1 : b ∈ a.live) (h2 : b ∈ stkLive stk) : False := by
  obtain ⟨y, blk, hy, hb, -, g2⟩ := ha.live_bounds hf h1
  obtain ⟨y', blk', hy', hb', g3, -⟩ := stkLive_above hs hn b h2
  rw [hy] at hy'; cases hy'
  have := hf.caller; have := hf.hi
  omega

/-- The units' read-only bytes are outside the stack. -/
theorem readOnlyB_stack {FL : FlatLayout} {gs : List Cfg.Unit} (hwf : FL.WF gs) {x : Nat}
    (h1 : FL.stackLo ≤ x) (h2 : x < FL.top) : readOnlyB gs FL x = false := by
  cases h : readOnlyB gs FL x with
  | false => rfl
  | true =>
    exfalso
    unfold readOnlyB at h
    simp only [List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨g, u⟩, hgu, y, hy, -, hsa⟩ := h
    split at hsa
    · rename_i b hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsa
      have hmem : (Cfg.symOfRef u y.name, y.size) ∈ symsOf gs := by
        unfold symsOf; rw [List.mem_flatMap]
        exact ⟨(g, u), hgu, by unfold unitSymSizes; simp only [List.mem_append, List.mem_map]; exact .inl (.inl ⟨y, hy, rfl⟩)⟩
      obtain ⟨a', ha', -, -, hout⟩ := hwf.sym _ _ hmem
      rw [hb] at ha'; cases ha'
      omega
    · cases hsa

end VerifiedCC.Bridge

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg Sem

/-- Every live block of `m'` is a block of `m`, unchanged. -/
def AliveSame (m m' : Mem) : Prop := ∀ b blk', m'.blocks b = some blk' → blk'.alive = true → m.blocks b = some blk'

theorem Avoids.alive {ta : TA} {m m' : Mem} {R : Nat → Bool} {sel : BlockKind → Bool} (h : Avoids ta m R sel)
    (hs : AliveSame m m') : Avoids ta m' R sel :=
  fun b blk y i hb hal ho hsel hy hi => h b blk y i (hs b blk hb hal) hal ho hsel hy hi

theorem Covered.alive {ta : TA} {m m' : Mem} {O : Nat → Prop} (h : Covered ta m O) (hs : AliveSame m m') :
    Covered ta m' O :=
  fun b blk y hb hal hadd hy i hi => h b blk y (hs b blk hb hal) hal hadd hy i hi

end VerifiedCC.Bridge
