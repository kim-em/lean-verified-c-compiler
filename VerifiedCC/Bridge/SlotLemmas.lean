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
  (`MemInv.freeAll'`), and `Cfg.eraseEach` on a list without
  duplicates.
* Placing the new instances of an `alloc` (`allocSlots_sim`), and the
  slots it names being declared (`CodeAt.slotDecl`).

Owner: lane C.
-/

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg Sem

/-! ### Geometry -/

theorem le_frameBase {x y : Nat} (hx : x % 16 = 0) (h : x ≤ y) : x ≤ frameBase y := by
  unfold frameBase; omega

theorem Fits.sp_lo {FL : FlatLayout} {a : FAct} {hi : Nat} (h : Fits FL a hi) : FL.stackLo ≤ a.sp := by
  have := h.lo; have := h.sp_eq; omega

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
  obtain ⟨o, ho', h1, h2, -⟩ := hwf.slot8 d hdm.1
  rw [hdm.2] at ho'
  have : x = fa.base - o := by
    rw [FAct.slotAddr_decl (h.fn ▸ hd)] at hx; simp [slotAddrAt, ho'] at hx; omega
  subst this
  exact ⟨s, d, o, blk, hs, hd, hdm.1, hdm.2, ho', hta, h1, h2, hblk, hal, ho, hsz⟩

/-- Address bounds of a live slot instance. -/
theorem ActRel.live_bounds {FL : FlatLayout} {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct} {hi : Nat}
    (h : ActRel FL ta m a fa) (hf : Fits FL fa hi) {b : BlockId} (hb : b ∈ a.live) :
    ∃ y blk, ta b = some y ∧ m.blocks b = some blk ∧ fa.sp ≤ y ∧ y + blk.size + 8 ≤ fa.base := by
  obtain ⟨s, d, o, blk, -, -, -, -, -, hta, h1, h2, hblk, -, -, hsz⟩ := h.slotAt hb
  have := hf.lo; have := hf.sp_eq
  refine ⟨_, blk, hta, hblk, ?_, ?_⟩
  · show fa.sp ≤ fa.base - o; omega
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
      have := hf.caller; have := hf.hi; have := hf.sp_eq
      refine ⟨y, blk, hta, hblk, ?_, h2⟩
      show fa.sp ≤ y; omega
  | _, _, .pending (a := a) (fa := fa) ha hs, ⟨hf, hn⟩, b, hb => by
    have hf : Fits FL fa _ := hf
    simp only [stkLive, List.flatMap_cons, List.mem_append, frameAct] at hb
    rcases hb with hb | hb
    · obtain ⟨y, blk, hta, hblk, h1, h2⟩ := ha.live_bounds hf hb
      have := stkSp_le_top hn; have := hf.caller; have := hf.hi
      exact ⟨y, blk, hta, hblk, h1, by omega⟩
    · obtain ⟨y, blk, hta, hblk, h1, h2⟩ := stkLive_above hs hn b hb
      have := hf.caller; have := hf.hi; have := hf.sp_eq
      refine ⟨y, blk, hta, hblk, ?_, h2⟩
      show fa.sp ≤ y; omega

/-! ### Reserved bytes -/

theorem FAct.reserved_bounds {a : FAct} {z : Nat} (h : a.reserved z = true) : a.sp ≤ z ∧ z < a.base := by
  simp only [FAct.reserved, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1

/-- Every reserved byte of a nested call stack is in the stack, at or
above the innermost suspended activation's frame base. -/
theorem stackReserved_bounds {FL : FlatLayout} (hlo : FL.stackLo % 16 = 0) {z : Nat} :
    ∀ {fstk : List FFrame}, Nested FL fstk → stackReserved fstk z = true →
      frameBase (stkSp FL fstk) ≤ z ∧ FL.stackLo ≤ z ∧ z < FL.top
  | [], _, h => by simp [stackReserved] at h
  | fr :: rest, ⟨hf, hn⟩, h => by
    have htop := stkSp_le_top hn
    have h1 := hf.caller; have h2 := hf.hi; have h3 := hf.sp_lo; have := hf.sp_eq
    have hsb : (fframeAct fr).sp ≤ (fframeAct fr).base := by omega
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
    have h1 := hf.caller; have h2 := hf.hi; have h3 := hf.base16; have := hf.sp_eq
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
      have hsb : fa.sp ≤ fa.base := by omega
      refine ⟨⟨by omega, ?_⟩, stack_avoid hlo hs hn b hb y blk i hy hblk hi⟩
      cases hr : fa.reserved (y + i)
      · rfl
      · have := (FAct.reserved_bounds hr).2; omega

/-- **No live object meets a reserved byte** while an activation runs:
`FrameInv.reserved` from the geometry. -/
theorem reserved_run {FL : FlatLayout} (hlo : FL.stackLo % 16 = 0) {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct}
    {stk : List Cfg.Frame} {fstk : List FFrame} (hf : Fits FL fa (stkSp FL fstk)) (hn : Nested FL fstk)
    {C : List ActiveCall} (hown : StackOwn FL ta m (a.live ++ stkLive stk) C) (ha : ActRel FL ta m a fa)
    (hs : StackRel FL ta m stk fstk)
    (hC : ∀ b blk y, m.blocks b = some blk → blk.alive = true → blk.owner = .envHeap → ta b = some y →
      ∀ i, i < blk.size → (∀ c ∈ C, ¬ c.Holds (y + i)) → accReserved FL fa fstk (y + i) = false) :
    Avoids ta m (accReserved FL fa fstk) fun _ => true := by
  intro b blk y i hb hal _ _ hy hi
  have htop := stkSp_le_top hn
  have h1 := hf.caller; have h2 := hf.hi; have h3 := hf.base16; have h4 := hf.sp_lo
  rcases hown b blk y hb hal hy with hout | hl | ⟨how, -, -, hnh⟩
  rotate_right
  · exact hC b blk y hb hal how hy i hi (hnh i hi)
  all_goals simp only [accReserved, runReserved, Bool.and_eq_false_iff, Bool.or_eq_false_iff]
  all_goals refine .inl ?_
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
    {C : List ActiveCall} (hown : StackOwn FL ta m (stkLive stk) C) (hs : StackRel FL ta m stk fstk)
    (hC : ∀ y, (∀ c ∈ C, ¬ c.Holds y) → envReserved FL fstk y = false) :
    Avoids ta m (envReserved FL fstk) fun _ => true := by
  intro b blk y i hb hal _ _ hy hi
  rcases hown b blk y hb hal hy with hout | hl | ⟨-, -, -, hnh⟩
  · unfold OutStack at hout
    simp only [envReserved, Bool.and_eq_false_iff]
    refine .inl ?_
    cases hr : stackReserved fstk (y + i)
    · rfl
    · have := stackReserved_bounds hlo hn hr; omega
  · simp only [envReserved, Bool.and_eq_false_iff]
    exact .inl (stack_avoid hlo hs hn b hl y blk i hy hb hi)
  · exact hC _ (hnh i hi)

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

theorem StackOwn.keeps {FL : FlatLayout} {ta : TA} {m m' : Mem} {L : List BlockId} {C : List ActiveCall}
    (h : StackOwn FL ta m L C) (hk : Keeps m m') : StackOwn FL ta m' L C := by
  intro b blk' x hb hal hx
  obtain ⟨blk, hb0, hs, hal', -, how⟩ := hk.back hb
  rw [hs, how]; exact h b blk x hb0 (hal' ▸ hal) hx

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

/-- A flat copy keeps every mapped byte mapped. -/
theorem copyPieces_isSome {R W : Nat → Bool} {d s : BitVec 64} {k : Nat} :
    ∀ (o q : Nat) {f f' : FMem}, copyPieces R W d s k o q f = some f' → ∀ {x}, (f x).isSome → (f' x).isSome
  | _, 0, _, _, h, _, hx => by simp only [copyPieces, Option.some.injEq] at h; subst h; exact hx
  | o, q + 1, _, _, h, _, hx => by
    simp only [copyPieces, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, f₁, hst, h⟩ := h
    unfold storeBytes at hst
    split at hst
    · cases hst
    · exact copyPieces_isSome (o + k) q h (writeBytes_isSome hst hx)

theorem copyBytes_isSome {R W : Nat → Bool} {d s : BitVec 64} {n : Nat} {f f' : FMem}
    (h : copyBytes R W d s n f = some f') {x : Nat} (hx : (f x).isSome) : (f' x).isSome := by
  simp only [copyBytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨f₁, h₁, h₂⟩ := h
  exact copyPieces_isSome _ _ h₂ (copyPieces_isSome _ _ h₁ hx)

theorem zeroBytes_isSome {R W : Nat → Bool} {d : BitVec 64} :
    ∀ {pad : List Nat} {f f' : FMem}, zeroBytes R W d pad f = some f' →
      ∀ {x : Nat}, (f x).isSome → (f' x).isSome
  | [], _, _, h, _, hx => by cases h; exact hx
  | _ :: _, _, _, h, _, hx => by
    simp only [zeroBytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨f₁, hst, h⟩ := h
    unfold storeBytes at hst
    split at hst
    · cases hst
    · exact zeroBytes_isSome h (writeBytes_isSome hst hx)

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
  case init =>
    simp only [FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, f₁, hst, -, rfl⟩ := h
    unfold storeBytes at hst
    split at hst
    · cases hst
    · exact writeBytes_isSome hst hx
  case call => simp [FAct.instr] at h
  case copy =>
    simp only [FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, f₁, hc, f₂, hz, -, rfl⟩ := h
    exact zeroBytes_isSome hz (copyBytes_isSome hc hx)
  all_goals
    simp only [FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    grind

/-- A flat volatile access keeps the stack mapped. -/
theorem StackMapped.vinstr {FL : FlatLayout} {a : FAct} {R W : Nat → Bool} {f f' : FMem} {i : Instr}
    {ev : Event} {temps : FTemps} (hm : StackMapped FL f) (h : a.vinstr FL R W f i = some (ev, temps, f')) :
    StackMapped FL f' := by
  intro x h1 h2
  have hx := hm x h1 h2
  cases i
  case vstore =>
    simp only [FAct.vinstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, f₁, hst, -, -, rfl⟩ := h
    unfold storeBytes at hst
    split at hst
    · cases hst
    · exact writeBytes_isSome hst hx
  all_goals
    simp only [FAct.vinstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    try grind

/-- `FAct.instr` makes no volatile access. -/
theorem FAct.instr_isVol {FL : FlatLayout} {a : FAct} {R W : Nat → Bool} {f : FMem} {i : Instr}
    {r : FTemps × FMem} (h : a.instr FL R W f i = some r) : isVol i = false := by
  cases i <;> simp_all [FAct.instr, isVol]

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
    (h : ActRel FL ta m a fa) (he : MemExt ta ta' m m') (hs : ∀ b ∈ a.live, m'.blocks b = m.blocks b)
    (hd : NoRevive m m') :
    ActRel FL ta' m' a fa where
  unit := h.unit
  fn := h.fn
  frame := h.frame
  temps := h.temps.ext he
  slots := h.slots.ext he
  live b hb := by rw [hs b hb]; exact h.live b hb
  liveNodup := h.liveNodup
  slotLive s b hsb := by
    obtain ⟨blk, hb, hl⟩ := h.slotLive s b hsb
    obtain ⟨blk', hb', hr⟩ := hd b blk hb
    exact ⟨blk', hb', fun hal => hl (hr hal)⟩

theorem StackRel.preserve {FL : FlatLayout} {ta ta' : TA} {m m' : Mem} (he : MemExt ta ta' m m')
    (hd : NoRevive m m') :
    ∀ {stk fstk}, StackRel FL ta m stk fstk → (∀ b ∈ stkLive stk, m'.blocks b = m.blocks b) →
      StackRel FL ta' m' stk fstk
  | _, _, .nil, _ => .nil
  | _, _, .internal ha hs, h => .internal
      (ha.preserve he (fun b hb => h b (by simp [stkLive, frameAct, hb])) hd)
      (StackRel.preserve he hd hs fun b hb => h b (by simp only [stkLive, List.flatMap_cons, List.mem_append]; exact .inr hb))
  | _, _, .pending ha hs, h => .pending
      (ha.preserve he (fun b hb => h b (by simp [stkLive, frameAct, hb])) hd)
      (StackRel.preserve he hd hs fun b hb => h b (by simp only [stkLive, List.flatMap_cons, List.mem_append]; exact .inr hb))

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
      have hout := (hwf.sym _ _ _ hmem hb).2.2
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

theorem VolAt.alive {ta : TA} {m m' : Mem} {V : Nat → Bool} (h : VolAt ta m V) (hs : AliveSame m m') :
    VolAt ta m' V :=
  fun b blk y i hb hal => h b blk y i (hs b blk hb hal) hal

end VerifiedCC.Bridge

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg Sem

/-! ### `alloc`: placing new slot instances -/

theorem Clear.alloc {ta : TA} {m : Mem} {lo hi x n al : Nat} {ty : DeclTy} {vol : List (Nat × Nat)} {kind : BlockKind} {owner : Owner}
    {rl : Bool} (h : Clear ta m lo hi) (hx : x + n ≤ lo ∨ hi ≤ x) :
    Clear (extTa ta m.next x) (m.alloc n al ty vol kind owner rl).1 lo hi := by
  intro b blk y hb hal hy
  rw [alloc_blocks] at hb
  by_cases e : b = m.next
  · subst e; simp only [↓reduceIte, Option.some.injEq] at hb; subst hb
    simp only [extTa, ↓reduceIte, Option.some.injEq] at hy; subst hy
    exact hx
  · simp only [e, ↓reduceIte] at hb
    simp only [extTa, e, ↓reduceIte] at hy
    exact h b blk y hb hal hy

/-- A slot's place in a frame, for `alloc`: declared, at a positive
multiple of its alignment, not wrapping, mapped. -/
def SlotPlace (fn : Func) (fl : FrameLayout) (base : Nat) (f : FMem) (s : SlotId) (d : SlotDecl) (o : Nat) : Prop :=
  fn.slotDecl s = some d ∧ fl.slotOff s = some o ∧ 0 < d.size ∧ (base - o) % d.align = 0 ∧ 0 < base - o ∧
    base - o + d.size ≤ Mem.addrBound ∧ ∀ i, i < d.size → (f (base - o + i)).isSome

/-- The block `alloc` creates for a slot. -/
def SlotBlock (d : SlotDecl) (blk : C.Block) : Prop :=
  blk.size = d.size ∧ blk.alive = true ∧ blk.kind = .object d.writable ∧ blk.owner = .unit ∧ blk.addr = none

/-- **Placing the new instances** of distinct slots, each at its place in
the frame, which no live block meets and no other's meets. -/
theorem allocSlots_sim {fn : Func} {u : Nat} {fl : FrameLayout} {base : Nat} {f : FMem} :
    ∀ {σ : SlotId → Option BlockId} {m : Mem} {ss : List SlotId} {σ' : SlotId → Option BlockId} {m' : Mem}
      {bs : List BlockId}, Cfg.AllocSlots fn u σ m ss σ' m' bs → ∀ {ta : TA}, MemInv ta m f → ss.Nodup →
    (∀ s ∈ ss, ∃ d o, SlotPlace fn fl base f s d o ∧ Clear ta m (base - o) (base - o + d.size)) →
    (∀ s ∈ ss, ∀ s' ∈ ss, s ≠ s' → ∀ d o d' o', fn.slotDecl s = some d → fl.slotOff s = some o →
      fn.slotDecl s' = some d' → fl.slotOff s' = some o' → ¬ Meets (base - o) d.size (base - o') d'.size) →
    ∃ ta', MemInv ta' m' f ∧ MemExt ta ta' m m' ∧ (∀ b, b < m.next → m'.blocks b = m.blocks b) ∧
      (∀ b, m.next ≤ b → (m'.blocks b).isSome → b ∈ bs) ∧ (∀ b ∈ bs, m.next ≤ b) ∧ bs.Nodup ∧
      (∀ s, s ∉ ss → σ' s = σ s) ∧ (∀ b ∈ bs, ∃ s ∈ ss, σ' s = some b) ∧
      ∀ s ∈ ss, ∃ b d o blk, σ' s = some b ∧ b ∈ bs ∧ fn.slotDecl s = some d ∧ fl.slotOff s = some o ∧
        ta' b = some (base - o) ∧ m'.blocks b = some blk ∧ SlotBlock d blk
  | _, _, _, _, _, _, .nil, ta, hI, _, _, _ =>
    ⟨ta, hI, MemExt.refl ta _, fun _ _ => rfl, fun b hb hs => absurd ((hI.alloc b).1 hs) (Nat.not_lt.2 hb),
      fun _ h => (by cases h), List.nodup_nil, fun _ _ => rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | σ, m, _, σ', m', _, @Cfg.AllocSlots.cons _ _ _ _ s ss d _ _ bs hd _ hrest, ta, hI, hnd, hpl, hdisj => by
    obtain ⟨d₀, o, ⟨hd₀, ho, hn, hal, hpos, hlt, hmap⟩, hclear⟩ := hpl s (List.mem_cons_self ..)
    rw [hd] at hd₀; cases hd₀
    have hs_ss : s ∉ ss := (List.nodup_cons.1 hnd).1
    have hI₁ := hI.allocAt (ty := fn.tables.declTy u d.type) (vol := d.volatile) (kind := .object d.writable) (owner := .unit) (rl := d.regLike) hn hal hpos hlt hclear hmap
    have hext₁ := hI.memExt_alloc (base - o) d.size d.align (fn.tables.declTy u d.type) d.volatile (.object d.writable) .unit (rl := d.regLike)
    obtain ⟨ta', hI', hext', hold, hnew, hge, hnd', hσ, hbs, hss⟩ := allocSlots_sim hrest hI₁
      (List.nodup_cons.1 hnd).2
      (by
        intro s' hs'
        obtain ⟨d', o', hp', hc'⟩ := hpl s' (List.mem_cons_of_mem _ hs')
        refine ⟨d', o', hp', hc'.alloc ?_⟩
        have hne : s ≠ s' := fun e => hs_ss (e ▸ hs')
        have := hdisj s (List.mem_cons_self ..) s' (List.mem_cons_of_mem _ hs') hne d o d' o' hd ho hp'.1 hp'.2.1
        unfold Meets at this; omega)
      (fun s₁ h₁ s₂ h₂ => hdisj s₁ (List.mem_cons_of_mem _ h₁) s₂ (List.mem_cons_of_mem _ h₂))
    have hnext : (m.alloc d.size d.align (fn.tables.declTy u d.type) d.volatile (.object d.writable) .unit d.regLike).1.next = m.next + 1 := rfl
    have hnb : (m.alloc d.size d.align (fn.tables.declTy u d.type) d.volatile (.object d.writable) .unit d.regLike).1.blocks m.next = some (newBlock m d.size d.align (fn.tables.declTy u d.type) d.volatile (.object d.writable) .unit d.regLike) := by
      rw [alloc_blocks]; simp
    refine ⟨ta', hI', hext₁.trans hext', fun b hb => ?_, fun b hb hs => ?_, fun b hb => ?_, ?_, fun s' hs' => ?_,
      fun b hb => ?_, fun s' hs' => ?_⟩
    · have h1 : b < (m.alloc d.size d.align (fn.tables.declTy u d.type) d.volatile (.object d.writable) .unit d.regLike).1.next := by rw [hnext]; exact Nat.lt_succ_of_lt hb
      have h2 : b ≠ m.next := Nat.ne_of_lt hb
      rw [hold b h1, alloc_blocks]; simp [h2]
    · by_cases e : b = m.next
      · subst e; exact List.mem_cons_self ..
      · have h1 : (m.alloc d.size d.align (fn.tables.declTy u d.type) d.volatile (.object d.writable) .unit d.regLike).1.next ≤ b := by rw [hnext]; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hb (Ne.symm e))
        exact List.mem_cons_of_mem _ (hnew b h1 hs)
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact Nat.le_refl _
      · exact Nat.le_of_succ_le (hge b hb)
    · refine List.nodup_cons.2 ⟨fun h => ?_, hnd'⟩
      exact Nat.not_succ_le_self _ (hge _ h)
    · rw [hσ s' (fun h => hs' (List.mem_cons_of_mem _ h))]
      simp only [setSlot, alloc_id]
      have hne : s' ≠ s := fun e => hs' (by rw [e]; exact List.mem_cons_self ..)
      simp [hne]
    · rcases List.mem_cons.1 hb with rfl | hb
      · refine ⟨s, List.mem_cons_self .., ?_⟩
        rw [hσ s hs_ss]; simp [setSlot]
      · obtain ⟨s', hs', h⟩ := hbs b hb
        exact ⟨s', List.mem_cons_of_mem _ hs', h⟩
    · rcases List.mem_cons.1 hs' with rfl | hs'
      · refine ⟨m.next, d, o, _, by rw [hσ _ hs_ss]; simp [setSlot], List.mem_cons_self .., hd, ho, ?_,
          (hold m.next (by rw [hnext]; exact Nat.lt_succ_self _)).trans hnb, rfl, rfl, rfl, rfl, rfl⟩
        rw [hext'.ta_eq m.next (by rw [hnb]; rfl)]
        simp [extTa]
      · obtain ⟨b, d', o', blk, h1, h2, h3⟩ := hss s' hs'
        exact ⟨b, d', o', blk, h1, List.mem_cons_of_mem _ h2, h3⟩

end VerifiedCC.Bridge

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg Sem

/-! ### Declared slots -/

theorem slotDecl_mem {fn : Func} {s : SlotId} {d : SlotDecl} (h : fn.slotDecl s = some d) :
    d ∈ fn.slots ∧ d.id = s :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem funcsOf_ok {gs : List Cfg.Unit} (hok : ProgOk gs) {u : Nat} {fn : Func} (h : (u, fn) ∈ funcsOf gs) :
    FuncOk fn := by
  unfold funcsOf at h
  obtain ⟨⟨g, u'⟩, hg, hm⟩ := List.mem_flatMap.1 h
  obtain ⟨fn', hfn', e⟩ := List.mem_map.1 hm
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  exact hok.ok g (List.fst_mem_of_mem_zipIdx hg) _ hfn'

/-- Every slot an instruction of the units' code names is declared. -/
theorem CodeAt.slotDecl {gs : List Cfg.Unit} (hok : ProgOk gs) {u : Nat} {fn : Func} {i : Inst}
    {body : List Inst} {term : Term} (h : CodeAt gs u fn (i :: body) term) :
    ∀ s ∈ i.slots, ∃ d, fn.slotDecl s = some d := by
  intro s hs
  obtain ⟨hu, l, blk, hl, hsuf, -⟩ := h
  have hi : i ∈ blk.body := hsuf.subset (List.mem_cons_self ..)
  have := (funcsOf_ok hok hu).slots_static (hok.static u fn hu).1 hl hi hs
  unfold Func.slotIds at this
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 this
  have : (fn.slots.find? (·.id == d.id)).isSome := List.find?_isSome.2 ⟨d, hd, by simp⟩
  exact Option.isSome_iff_exists.1 this

theorem CodeAt.tail {gs : List Cfg.Unit} {u : Nat} {fn : Func} {i : Inst} {body : List Inst} {term : Term}
    (h : CodeAt gs u fn (i :: body) term) : CodeAt gs u fn body term := by
  obtain ⟨hu, l, blk, hl, hsuf, hterm⟩ := h
  exact ⟨hu, l, blk, hl, (List.suffix_cons _ _).trans hsuf, hterm⟩

end VerifiedCC.Bridge
