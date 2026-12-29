/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.StepCases
import VerifiedCC.C.RevealSharedFacts

/-!
# The memory bridge: lemmas for calls

* The geometry of the flat stack: where an activation's live slot
  instances lie, that no live object meets a reserved byte (the
  `reserved` part of `FrameInv`, derived from `Geo`, `StackOwn` and the
  activations' relations), and that no live object meets the stack below
  the running activation (so a callee's frame is `Clear`).
* Callees: the function block a source call reaches is the symbol the
  flat machine resolves (`FunInv`).
* Arguments: source and flat evaluation of argument lists, and the ABI
  values of the arguments of an external call.
* Parameters: allocating and assigning the parameter slots in the block
  semantics (`BindParams`) and storing the arguments in the frame
  (`bindParams`).

Owner: lane C.
-/

namespace VerifiedCC.Bridge.CallStep

open C IR Flat IR.Cfg Sem
open VerifiedCC.Bridge

variable {gs : List Cfg.Unit} {FL : FlatLayout} {ta : TA} {m : Mem} {P : FlatProfile}

/-! ### Frame bases -/

theorem frameBase_le (x : Nat) : frameBase x ≤ x := by unfold frameBase; omega

theorem frameBase_mod (x : Nat) : frameBase x % 16 = 0 := by unfold frameBase; omega

theorem le_frameBase {b x : Nat} (hb : b % 16 = 0) (h : b ≤ x) : b ≤ frameBase x := by unfold frameBase; omega

theorem frameBase_mono {x y : Nat} (h : x ≤ y) : frameBase x ≤ frameBase y := by
  unfold frameBase; exact Nat.mul_le_mul_right _ (Nat.div_le_div_right h)

theorem stackLo_le_frameBase {x : Nat} (h16 : FL.stackLo % 16 = 0) (h : FL.stackLo ≤ x) :
    FL.stackLo ≤ frameBase x := le_frameBase h16 h

/-! ### Slots -/

theorem slotDecl_mem {fn : Func} {s : SlotId} {d : SlotDecl} (h : fn.slotDecl s = some d) :
    d ∈ fn.slots ∧ d.id = s := by
  unfold Func.slotDecl at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- Where a slot instance of a running or suspended activation lies. -/
theorem slot_loc {fa : FAct} {s : SlotId} {d : SlotDecl} {x : Nat} (hwf : fa.fl.WF P fa.fn)
    (hd : fa.fn.slotDecl s = some d) (hx : fa.slotAddr s = some x) :
    ∃ o, fa.fl.slotOff s = some o ∧ x = fa.base - o ∧ d.size + P.retSlot ≤ o ∧ o ≤ fa.fl.size ∧
      ∀ i, i < d.size → fa.inSlot (x + i) = true := by
  obtain ⟨hdm, hid⟩ := slotDecl_mem hd
  obtain ⟨o, ho, h1, h2, -⟩ := hwf.slotRet d hdm
  rw [hid] at ho
  rw [FAct.slotAddr_decl hd] at hx
  simp only [slotAddrAt, ho, Option.map_some, Option.some.injEq] at hx
  refine ⟨o, ho, hx.symm, h1, h2, fun i hi => ?_⟩
  simp only [FAct.inSlot, List.any_eq_true]
  refine ⟨d, hdm, ?_⟩
  rw [hid, ho]; simp; omega

/-- Two slots of a function whose current instances are one block are one
slot: they are at one address, and distinct slots of positive size are
disjoint (`FrameLayout.WF.disjoint`). -/
theorem slot_unique {fn : Func} {fl : FrameLayout} {B : Nat} {ta : TA} {σ : SlotId → Option BlockId}
    (hwf : fl.WF P fn) (hpos : ∀ d ∈ fn.slots, 0 < d.size) (hB : fl.size ≤ B) (haddr : AddrRel ta m σ (slotAddrAt fl B))
    {s s' : SlotId} {b : BlockId} {d d' : SlotDecl} (hs : σ s = some b) (hs' : σ s' = some b)
    (hd : fn.slotDecl s = some d) (hd' : fn.slotDecl s' = some d') : s = s' := by
  obtain ⟨-, x, -, hx, ha⟩ := haddr s b hs
  obtain ⟨-, x', -, hx', ha'⟩ := haddr s' b hs'
  rw [hx] at hx'; cases hx'
  obtain ⟨hdm, hid⟩ := slotDecl_mem hd
  obtain ⟨hdm', hid'⟩ := slotDecl_mem hd'
  obtain ⟨o, ho, h1, h2, -⟩ := hwf.slotRet d hdm
  obtain ⟨o', ho', h1', h2', -⟩ := hwf.slotRet d' hdm'
  rw [hid] at ho; rw [hid'] at ho'
  simp only [slotAddrAt, ho, Option.map_some, Option.some.injEq] at ha
  simp only [slotAddrAt, ho', Option.map_some, Option.some.injEq] at ha'
  refine Classical.byContradiction fun hne => ?_
  have hdj := hwf.disjoint d hdm d' hdm' (by rw [hid, hid']; exact hne) o o' (hid ▸ ho) (hid' ▸ ho')
  have := hpos d hdm; have := hpos d' hdm'
  unfold Meets at hdj; omega

/-- A live instance of an activation: the current instance of a declared
slot or the register save area, inside the activation's frame and in
no reserved byte of it; or the overflow area, at the frame base
(varargs-defs 1a-ii). -/
theorem live_loc {ca : Cfg.Act} {fa : FAct} (h : ActRel FL ta m ca fa) (hfs : fa.fl.size ≤ fa.base)
    (hsp : fa.sp = fa.base - fa.fl.size)
    {b : BlockId} (hb : b ∈ ca.live)
    {blk : C.Block} (hblk : m.blocks b = some blk) {x : Nat} (hx : ta b = some x) :
    (fa.sp ≤ x ∧ x + blk.size + FL.prof.retSlot ≤ fa.base ∧ fa.sp + fa.fl.outArea ≤ x ∧
        ∀ i, i < blk.size → fa.reserved (x + i) = false) ∨
      (∃ vf, ca.va = some vf ∧ b = vf.ovf ∧ x = fa.base ∧ blk.size ≤ argWindow) := by
  have hwf : fa.fl.WF FL.prof fa.fn := by rw [h.fn]; exact h.frame.2
  rcases h.live b hb with ⟨s, d, blk', hs, hd, hb', -, -, hsz⟩ | ⟨vf, hvf, hR | hO⟩
  · rw [hblk] at hb'; cases hb'
    obtain ⟨blk₂, a, hb₂, hta, ha⟩ := h.slots s b hs
    rw [hblk] at hb₂; cases hb₂
    rw [hx] at hta; cases hta
    have hd' : fa.fn.slotDecl s = some d := by rw [h.fn]; exact hd
    obtain ⟨o, hoff, rfl, h1, h2, hin⟩ := slot_loc hwf hd' ha
    obtain ⟨hdm, hid⟩ := slotDecl_mem hd'
    have h3 := hwf.outSlots d hdm o (hid ▸ hoff)
    refine .inl ⟨?_, ?_, by omega, fun i hi => by simp [FAct.reserved, hin i (hsz ▸ hi)]⟩
    · omega
    · rw [hsz]; omega
  · subst hR
    obtain ⟨r, blkR, -, hfv', hr, hR, -, -, hRs, hRt, -⟩ := h.va vf hvf
    have hfv : fa.fn.va.isSome = true := by rw [hfv']; rfl
    rw [hblk] at hR; cases hR
    rw [hx] at hRt; cases hRt
    obtain ⟨r', hr', -, h1, h2, -⟩ := hwf.va hfv
    rw [hr] at hr'; cases hr'
    have := fa.fn.retSlot_le_headerSize FL.prof
    refine .inl ⟨by omega, by rw [hRs]; omega, by omega, fun i hi => ?_⟩
    have hin : fa.inVa (fa.base - r + i) = true := by
      simp only [FAct.inVa, hfv, hr, Bool.true_and, decide_eq_true_eq]; rw [hRs] at hi; omega
    simp [FAct.reserved, hin]
  · subst hO
    obtain ⟨r, -, blkO, -, -, -, -, -, -, -, hO, -, -, hOs, hOt, -⟩ := h.va vf hvf
    rw [hblk] at hO; cases hO
    rw [hx] at hOt; cases hOt
    exact .inr ⟨vf, hvf, rfl, rfl, hOs.2⟩

/-! ### The stack -/

theorem fits_sp_le {fa : FAct} {hi : Nat} (h : Fits FL fa hi) : fa.sp ≤ hi := by
  have := h.caller; have := h.hi; have := h.sp_eq; omega

theorem fits_stackLo {fa : FAct} {hi : Nat} (h : Fits FL fa hi) : FL.stackLo ≤ fa.sp := by
  have := h.lo; have := h.sp_eq; omega

theorem stkSp_le_top : ∀ {fstk : List FFrame}, Nested FL fstk → stkSp FL fstk ≤ FL.top
  | [], _ => Nat.le_refl _
  | _ :: _, ⟨hf, hn⟩ => Nat.le_trans (fits_sp_le hf) (stkSp_le_top hn)

theorem stkSp_cons (fr : FFrame) (fstk : List FFrame) : stkSp FL (fr :: fstk) = (fframeAct fr).sp := rfl

/-- The reserved bytes of a call stack lie above its innermost frame
base, and below the top of the stack. -/
theorem stackRes_bounds : ∀ {fstk : List FFrame}, Nested FL fstk → ∀ y, stackReserved fstk y = true →
    frameBase (stkSp FL fstk) ≤ y ∧ y < FL.top
  | [], _, y, h => by simp [stackReserved] at h
  | fr :: rest, ⟨hf, hn⟩, y, h => by
    have ih := stackRes_bounds hn y
    have hsp := fits_sp_le hf
    have htop := stkSp_le_top hn
    have hfb := frameBase_le (fframeAct fr).sp
    have hfm := frameBase_mono hsp
    have hc := hf.caller; have hh := hf.hi
    rw [stkSp_cons]
    cases fr with
    | internal a dst rest' term =>
      simp only [stackReserved, Bool.or_eq_true, FAct.reserved, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [fframeAct] at *
      rcases h with ⟨⟨h1, h2⟩, -⟩ | h
      · omega
      · have := ih h; omega
    | pending a dst ret f rest' term =>
      simp only [stackReserved, Bool.or_eq_true, FAct.reserved, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [fframeAct] at *
      rcases h with (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, -⟩) | h
      · omega
      · omega
      · have := ih h; omega

/-- The overflow area of a variadic activation, at its frame base, is no
reserved byte of the suspended stack it returns to (`VaOutAt`). -/
theorem ovf_unreserved {ca : Cfg.Act} {fa : FAct} {fstk : List FFrame} (hn : Nested FL fstk)
    (hv : VaOutAt m ca fa fstk) {vf : VaFrame} (hvf : ca.va = some vf) {blk : C.Block}
    (hblk : m.blocks vf.ovf = some blk) :
    ∀ i, i < blk.size → stackReserved fstk (fa.base + i) = false := by
  cases fstk with
  | nil => simp only [VaOutAt] at hv; rw [hv] at hvf; cases hvf
  | cons fr rest =>
    cases fr with
    | pending => simp only [VaOutAt] at hv; rw [hv] at hvf; cases hvf
    | internal c dst body term =>
      obtain ⟨blk', hb', hfb, hvo, hle, -⟩ := hv vf hvf
      rw [hblk] at hb'; cases hb'
      have hf := hn.1
      simp only [fframeAct] at hf
      have := hf.caller; have := hf.hi; have := hf.sp_eq
      have hfb2 := le_frameBase hf.base16 (Nat.le_trans hf.caller hf.hi)
      have hres := stackRes_bounds hn.2
      have hc := frameBase_le c.sp
      intro i hi
      have hio : c.inOut (fa.base + i) = true := by
        simp only [FAct.inOut, decide_eq_true_eq]; omega
      simp only [stackReserved, FAct.reserved, hio, Bool.not_true, Bool.and_false, Bool.false_or]
      cases hr : stackReserved rest (fa.base + i)
      · rfl
      · have := hres _ hr; omega

/-- The live slot instances of the suspended activations lie at or above
the innermost one's stack pointer, and meet no reserved byte. -/
theorem FAct.reserved_out {a : FAct} {y : Nat} (h : y < a.sp ∨ a.base ≤ y) : a.reserved y = false := by
  cases hr : a.reserved y
  · rfl
  · have := FAct.reserved_bounds hr; omega

theorem stk_avoid : ∀ {stk : List Cfg.Frame} {fstk : List FFrame}, StackRel FL ta m stk fstk → Nested FL fstk →
    VaOutStk m stk fstk →
    ∀ b ∈ stkLive stk, ∀ blk x, m.blocks b = some blk → ta b = some x →
      stkSp FL fstk ≤ x ∧ ∀ i, i < blk.size → stackReserved fstk (x + i) = false
  | _, _, .nil, _, _, b, hb, _, _, _, _ => by simp [stkLive] at hb
  | _, _, @StackRel.internal _ _ _ dst body term ca fa stk fstk ha hs, ⟨hf, hn⟩, hv, b, hb, blk, x, hblk, hx => by
    replace hf : Fits FL fa (stkSp FL fstk) := hf
    have ih := stk_avoid hs hn hv.2
    have hsp := fits_sp_le hf
    have hc := hf.caller; have := hf.sp_eq; have hh := hf.hi; have hlo := hf.lo
    have hres := stackRes_bounds hn
    simp only [stkLive, frameAct, List.flatMap_cons, List.mem_append] at hb
    rw [stkSp_cons]; simp only [fframeAct]
    rcases hb with hb | hb
    · rcases live_loc ha (by omega) hf.sp_eq hb hblk hx with ⟨h1, h2, -, h3⟩ | ⟨vf, hvf, rfl, rfl, hsz⟩
      · refine ⟨h1, fun i hi => ?_⟩
        simp only [stackReserved, h3 i hi, Bool.false_or]
        cases hr : stackReserved fstk (x + i)
        · rfl
        · have := hres _ hr
          have := le_frameBase hf.base16 (Nat.le_trans hc hh)
          omega
      · refine ⟨by omega, fun i hi => ?_⟩
        simp only [stackReserved, FAct.reserved_out (a := fa) (y := fa.base + i) (.inr (by omega)), Bool.false_or]
        exact ovf_unreserved hn hv.1 hvf hblk i hi
    · obtain ⟨h1, h2⟩ := ih b hb blk x hblk hx
      refine ⟨by omega, fun i hi => ?_⟩
      simp only [stackReserved, h2 i hi, Bool.or_false]
      exact FAct.reserved_out (.inr (by omega))
  | _, _, @StackRel.pending _ _ _ f args hist ret dst body term ca fa stk fstk ha hs, ⟨hf, hn⟩, hv, b, hb, blk, x, hblk, hx => by
    replace hf : Fits FL fa (stkSp FL fstk) := hf
    have ih := stk_avoid hs hn hv.2
    have hsp := fits_sp_le hf
    have hc := hf.caller; have := hf.sp_eq; have hh := hf.hi; have hlo := hf.lo
    have hres := stackRes_bounds hn
    have hfb := frameBase_le fa.sp
    simp only [stkLive, frameAct, List.flatMap_cons, List.mem_append] at hb
    rw [stkSp_cons]; simp only [fframeAct]
    rcases hb with hb | hb
    · rcases live_loc ha (by omega) hf.sp_eq hb hblk hx with ⟨h1, h2, -, h3⟩ | ⟨vf, hvf, rfl, rfl, hsz⟩
      · refine ⟨h1, fun i hi => ?_⟩
        simp only [stackReserved, h3 i hi, Bool.or_false]
        cases hr : stackReserved fstk (x + i)
        · simp only [Bool.or_false, decide_eq_false_iff_not]; omega
        · have := hres _ hr
          have := le_frameBase hf.base16 (Nat.le_trans hc hh)
          omega
      · refine ⟨by omega, fun i hi => ?_⟩
        have e1 : stackReserved fstk (fa.base + i) = false := ovf_unreserved hn hv.1 hvf hblk i hi
        have e2 := FAct.reserved_out (a := fa) (y := fa.base + i) (.inr (by omega))
        simp only [stackReserved, e1, e2, Bool.or_false, decide_eq_false_iff_not]
        omega
    · obtain ⟨h1, h2⟩ := ih b hb blk x hblk hx
      refine ⟨by omega, fun i hi => ?_⟩
      simp only [stackReserved, h2 i hi, Bool.or_false, FAct.reserved_out (a := fa) (y := x + i) (.inr (by omega)),
        decide_eq_false_iff_not]
      omega

/-- No live object meets a reserved byte of a running activation's stack. -/
theorem run_avoids (h16 : FL.stackLo % 16 = 0) {ca : Cfg.Act} {fa : FAct} {stk : List Cfg.Frame}
    {fstk : List FFrame} {C : List ActiveCall} (hown : StackOwn FL ta m (ca.live ++ stkLive stk) C)
    (ha : ActRel FL ta m ca fa)
    (hs : StackRel FL ta m stk fstk) (hf : Fits FL fa (stkSp FL fstk)) (hn : Nested FL fstk)
    (hva : VaOutAt m ca fa fstk ∧ VaOutStk m stk fstk)
    (hC : ∀ b blk y, m.blocks b = some blk → blk.alive = true → blk.owner = .envHeap → ta b = some y →
      ∀ i, i < blk.size → (∀ c ∈ C, ¬ c.Holds (y + i)) → accReserved FL fa fstk (y + i) = false) :
    Avoids ta m (accReserved FL fa fstk) fun _ => true := by
  intro b blk x i hblk hal _ _ hx hi
  have hres := stackRes_bounds hn
  have hc := hf.caller; have := hf.sp_eq; have hh := hf.hi; have hlo := hf.lo
  have htop := stkSp_le_top hn
  have hfb := le_frameBase hf.base16 (Nat.le_trans hc hh)
  have hsl := stackLo_le_frameBase h16 (fits_stackLo hf)
  rcases hown b blk x hblk hal hx with hout | hb | ⟨how, -, -, hnh⟩
  rotate_right
  · exact hC b blk x hblk hal how hx i hi (hnh i hi)
  all_goals simp only [accReserved, runReserved, Bool.and_eq_false_iff, Bool.or_eq_false_iff]
  all_goals refine .inl ?_
  · unfold OutStack at hout
    refine ⟨?_, ?_⟩
    · simp only [FAct.reserved, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact .inl (by omega)
    · cases hr : stackReserved fstk (x + i)
      · rfl
      · have := hres _ hr
        have := stackLo_le_frameBase h16 (Nat.le_trans (fits_stackLo hf) (fits_sp_le hf))
        have := frameBase_mono (fits_sp_le hf)
        omega
  · rcases List.mem_append.1 hb with hb | hb
    · rcases live_loc ha (by omega) hf.sp_eq hb hblk hx with ⟨h1, h2, -, h3⟩ | ⟨vf, hvf, rfl, rfl, hsz⟩
      · refine ⟨h3 i hi, ?_⟩
        cases hr : stackReserved fstk (x + i)
        · rfl
        · have := hres _ hr; omega
      · exact ⟨FAct.reserved_out (.inr (by omega)), ovf_unreserved hn hva.1 hvf hblk i hi⟩
    · obtain ⟨h1, h2⟩ := stk_avoid hs hn hva.2 b hb blk x hblk hx
      exact ⟨FAct.reserved_out (.inr (by omega)), h2 i hi⟩

/-- No live object meets a reserved byte of a waiting stack. -/
theorem wait_avoids (h16 : FL.stackLo % 16 = 0) {stk : List Cfg.Frame} {fstk : List FFrame}
    {C : List ActiveCall} (hown : StackOwn FL ta m (stkLive stk) C) (hs : StackRel FL ta m stk fstk)
    (hn : Nested FL fstk) (hva : VaOutStk m stk fstk)
    (hC : ∀ y, (∀ c ∈ C, ¬ c.Holds y) → envReserved FL fstk y = false) :
    Avoids ta m (envReserved FL fstk) fun _ => true := by
  intro b blk x i hblk hal _ _ hx hi
  rcases hown b blk x hblk hal hx with hout | hb | ⟨-, -, -, hnh⟩
  rotate_right
  · exact hC _ (hnh i hi)
  all_goals simp only [envReserved, Bool.and_eq_false_iff]
  all_goals refine .inl ?_
  · unfold OutStack at hout
    cases hr : stackReserved fstk (x + i)
    · rfl
    · have := stackRes_bounds hn _ hr
      cases fstk with
      | nil => simp [stackReserved] at hr
      | cons fr rest =>
        have hf := hn.1
        have : FL.stackLo ≤ frameBase (stkSp FL (fr :: rest)) := stackLo_le_frameBase h16 (fits_stackLo hf)
        omega
  · exact (stk_avoid hs hn hva b hb blk x hblk hx).2 i hi

/-- Every live block is outside the stack or at or above the running
activation's stack pointer. -/
theorem run_above {ca : Cfg.Act} {fa : FAct} {stk : List Cfg.Frame} {fstk : List FFrame}
    {C : List ActiveCall} (hown : StackOwn FL ta m (ca.live ++ stkLive stk) C) (ha : ActRel FL ta m ca fa)
    (hs : StackRel FL ta m stk fstk) (hf : Fits FL fa (stkSp FL fstk)) (hn : Nested FL fstk)
    (hva : VaOutStk m stk fstk) (hC : ∀ y, FL.stackLo ≤ y → y < fa.base → ∃ c ∈ C, c.Holds y) :
    ∀ b blk x, m.blocks b = some blk → blk.alive = true → ta b = some x → OutStack FL x blk.size ∨ fa.sp ≤ x := by
  intro b blk x hb hal hx
  have hc := hf.caller; have := hf.sp_eq; have hh := hf.hi; have hlo := hf.lo
  rcases hown b blk x hb hal hx with hout | hb' | ⟨-, hlo', hpos, hnh⟩
  · exact .inl hout
  rotate_right
  · refine .inr (Classical.byContradiction fun hlt => ?_)
    obtain ⟨c, hc', hh'⟩ := hC x hlo' (by omega)
    exact hnh 0 hpos c hc' (by simpa using hh')
  · rcases List.mem_append.1 hb' with hb' | hb'
    · rcases live_loc ha (by omega) hf.sp_eq hb' hb hx with h | ⟨_, _, _, rfl, _⟩
      · exact .inr h.1
      · exact .inr (by omega)
    · have := (stk_avoid hs hn hva b hb' blk x hb hx).1
      exact .inr (by omega)

/-! ### Lists -/

theorem lookup_mem' {β : Type} : ∀ {xs : List (Label × β)} {l : Label} {b : β}, xs.lookup l = some b → (l, b) ∈ xs
  | [], _, _, h => by simp at h
  | (l', b') :: xs, l, b, h => by
    simp only [List.lookup] at h
    by_cases e : l = l'
    · subst e; simp at h; subst h; exact List.mem_cons_self
    · have : (l == l') = false := by simpa using e
      rw [this] at h
      exact List.mem_cons_of_mem _ (lookup_mem' h)

/-! ### Callees -/

theorem genvOf_inj {s s' : C.Sym} {b : BlockId} (h : genvOf gs s = some b) (h' : genvOf gs s' = some b) :
    s = s' := by
  unfold genvOf at h h'
  split at h <;> split at h' <;> simp only [Option.some.injEq, reduceCtorEq] at h h'
  rename_i hs hs'
  rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.2 hs), ← List.getElem_idxOf (List.idxOf_lt_length_iff.2 hs')]
  simp only [h, h']

theorem isFuncSym_mem {s : C.Sym} (h : isFuncSym gs s = true) : (s, 1) ∈ symsOf gs := by
  simp only [isFuncSym, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨g, u⟩, hm, hd | hf⟩ := h
  · obtain ⟨d, hd, rfl⟩ := hd
    simp only [symsOf, List.mem_flatMap]
    exact ⟨(g, u), hm, by simp [unitSymSizes]; exact .inr (.inl ⟨d, hd, rfl⟩)⟩
  · obtain ⟨fn, hf, rfl⟩ := hf
    simp only [symsOf, List.mem_flatMap]
    exact ⟨(g, u), hm, by simp [unitSymSizes]; exact .inr (.inr ⟨fn, hf, rfl⟩)⟩

/-- Distinct function symbols have distinct addresses. -/
theorem funcSym_addr_inj (hwf : FL.WF gs) {s s' : C.Sym} {t : Nat} (hs : isFuncSym gs s = true)
    (hs' : isFuncSym gs s' = true) (ha : FL.symAddr s = some t) (ha' : FL.symAddr s' = some t) : s = s' := by
  apply Classical.byContradiction; intro hne
  exact hwf.disjoint s 1 s' 1 t t (isFuncSym_mem hs) (isFuncSym_mem hs') hne ha ha' ⟨by omega, by omega⟩

theorem find_funcSym (hwf : FL.WF gs) {s : C.Sym} {t : Nat} (hs : isFuncSym gs s = true)
    (ha : FL.symAddr s = some t) :
    ((symsOf gs).find? fun (s', _) => isFuncSym gs s' && FL.symAddr s' == some t).map (·.1) = some s := by
  cases h : (symsOf gs).find? fun (s', _) => isFuncSym gs s' && FL.symAddr s' == some t with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd (by simp [hs, ha]) (h _ (isFuncSym_mem hs))
  | some y =>
    have hy := List.find?_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at hy
    simp only [Option.map_some, Option.some.injEq]
    exact funcSym_addr_inj hwf hy.1 hs hy.2 ha

theorem findDef_mem {s : C.Sym} {u : Nat} {fn : Func} (h : findDef gs s = some (u, fn)) : (u, fn) ∈ funcsOf gs :=
  List.mem_of_find?_eq_some h

/-- The function block a source call reaches is that of the symbol the
flat machine resolves. -/
theorem callee_sym (hwf : FL.WF gs) {f : FMem} (hI : MemInv ta m f) (hsr : SymRel gs FL ta m) {ca : Cfg.Act}
    {fa : FAct} (ha : ActRel FL ta m ca fa) (hfun : FunInv (genvOf gs) gs FL ta m) {g : Callee} {p : Ptr}
    {b : BlockId} {blk : C.Block} {uo : Option Nat} {x : String}
    (hc : calleeVal instrSem (ca.ctx gs) ca.temps g = some (.ptr p)) (hn : ∃ s, m.norm p = .blk b 0 s)
    (hb : m.blocks b = some blk) (hk : blk.kind = .function uo x) :
    ∃ s, resolveCallee gs FL fa g = some s ∧ FunKindOK gs s uo x := by
  obtain ⟨_, hn⟩ := hn
  obtain ⟨-, -, s, hg, hta, hfs, hok⟩ := hfun b blk uo x hb hk
  refine ⟨s, ?_, hok⟩
  cases g with
  | direct r =>
    simp only [calleeVal, Option.map_eq_some_iff, Val.ptr.injEq] at hc
    obtain ⟨b', hb', rfl⟩ := hc
    simp only [Mem.norm] at hn
    cases hn
    have : genvOf gs (symOfRef ca.unit r) = some b := hb'
    simp only [resolveCallee, ha.unit, Option.some.injEq]
    exact genvOf_inj this hg
  | indirect e =>
    have hc' : e.eval (ca.ctx gs) ca.temps = some (.ptr p) := hc
    obtain ⟨y, hy, ⟨t, ht, rfl⟩, -⟩ := eval_rel (ha.addrSym hsr) ha.slots ha.temps e hc'
    have hlt := hI.lt_of_ptrTgt ht
    have ht' := ht.norm
    rw [hn] at ht'
    obtain ⟨blk', a, hb', hta', -, ht0⟩ := ht'
    rw [hta', ← Nat.add_zero a, ← ht0] at hta
    have hfe : fa.eval FL e = some (BitVec.ofNat 64 t) := hy
    simp only [resolveCallee, hfe, Option.bind_some, ofNat_toNat hlt]
    exact find_funcSym hwf hfs hta.symm

/-! ### Arguments -/

/-- A source argument value (with its type) and the flat one. -/
def ArgRel (ta : TA) (m : Mem) (tv : Sty × Val) (fv : FVal) : Prop := ∃ x, fv = ⟨tv.1, x⟩ ∧ TRel ta m tv.1 tv.2 x

theorem ArgRel.ext {ta ta' : TA} {m m' : Mem} (h : MemExt ta ta' m m') {tv : Sty × Val} {fv : FVal}
    (hr : ArgRel ta m tv fv) : ArgRel ta' m' tv fv := by
  obtain ⟨x, rfl, hx⟩ := hr; exact ⟨x, rfl, hx.ext h⟩

/-- **Arguments at the parameters' types** (`Func.paramTys`), split at the
temp entry parameter `r` (`Func.resParam`): the slot parameters'
arguments (`slotArgs`) are related, and so are the temporaries at the
entry (`Cfg.Temps.start`, `FTemps.start`). -/
theorem argRel_split {r : Option ATemp} {ps : List Sty} {vs : List Val} {fvs : List FVal}
    (h : LRel (ArgRel ta m) ((resTys r ++ ps).zip vs) fvs) :
    LRel (ArgRel ta m) (ps.zip (slotArgs r vs)) (slotArgs r fvs) ∧
      TempsRel ta m (Cfg.Temps.start r vs) (FTemps.start r fvs) := by
  cases r with
  | none => exact ⟨h, tempsRel_start fun _ _ _ h => by cases h⟩
  | some x =>
    cases vs with
    | nil =>
      simp only [resTys_some, List.cons_append, List.zip_nil_right] at h
      cases h
      exact ⟨by simp [slotArgs]; exact .nil, tempsRel_start fun _ _ _ _ h => by cases h⟩
    | cons v vs =>
      simp only [resTys_some, List.cons_append, List.nil_append, List.zip_cons_cons] at h
      cases h with
      | cons hv h =>
        obtain ⟨w, rfl, hw⟩ := hv
        refine ⟨h, tempsRel_start fun y v' vs' hy hv' => ?_⟩
        cases hy; cases hv'
        exact ⟨w, _, rfl, hw⟩

theorem evalList_rel {X : Cfg.Ctx} {ρ : Cfg.Temps} {sym : SymRef → Option Nat} {slot : SlotId → Option Nat}
    {env : FTemps} (hsym : AddrRel ta m X.sym sym) (hslot : AddrRel ta m X.slot slot)
    (hρ : TempsRel ta m ρ env) :
    ∀ (es : List AExpr) {vs : List Val}, evalList instrSem X ρ es = some vs →
      ∃ fvs, Expr.fevalList sym slot env es = some fvs ∧ LRel (ArgRel ta m) ((es.map (·.1)).zip vs) fvs ∧
        vs.length = es.length
  | [], vs, h => by
    simp only [evalList, List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, .nil, rfl⟩
  | ⟨t, e⟩ :: es, vs, h => by
    simp only [evalList, List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at h
    cases h1 : instrSem.eval X ρ e with
    | none => simp [h1] at h
    | some v =>
      cases h2 : List.mapM (fun e : AExpr => instrSem.eval X ρ e.2) es with
      | none => simp [h1, h2] at h
      | some vs' =>
        simp only [h1, h2, Option.bind_some, Option.some.injEq] at h; subst h
        obtain ⟨x, hx, hr⟩ := eval_rel hsym hslot hρ e h1
        obtain ⟨fvs, hf, hl, hlen⟩ := evalList_rel hsym hslot hρ es h2
        refine ⟨⟨t, x⟩ :: fvs, ?_, .cons ⟨x, rfl, hr⟩ hl, by simp [hlen]⟩
        simp only [Expr.fevalList, hx, hf, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-! ### The arguments of an external call -/

/-- An argument the environment can receive: an integer at an integer
type, a live pointer at the pointer type, or a floating value at its
format. -/
def AbiShape (m : Mem) (tv : Sty × Val) : Prop :=
  (∃ w s i, tv.1 = .int w s ∧ tv.2 = .int i) ∨ (tv.1 = .ptr ∧ ∃ p, tv.2 = .ptr p ∧ Mem.LivePtr m (m.norm p)) ∨
    (∃ fm b, tv.1 = .flt fm ∧ tv.2 = fltVal fm b)

theorem AbiShape.grow {m' : Mem} (hg : Grow m m') {tv : Sty × Val} (h : AbiShape m tv) : AbiShape m' tv := by
  rcases h with h | ⟨h1, p, h2, h3⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨h1, p, h2, by rw [hg.norm, hg.livePtr_iff]; exact h3⟩)
  · exact .inr (.inr h)

theorem toAbi_grow {m' : Mem} {t : Sty} {v : Val} {a : AbiVal} (h : ToAbi m t v m' a) : Grow m m' := by
  cases h with
  | int => exact Grow.refl _
  | ptr _ hp => exact ptrToInt_grow hp
  | f32 | f64 => exact Grow.refl _

/-- The arguments of an external call, as the source passes them. -/
theorem toAbiList_shape : ∀ {m : Mem} {tvs : List (Sty × Val)} {m' : Mem} {abis : List AbiVal},
    ToAbiList m tvs m' abis → ∀ tv ∈ tvs, AbiShape m tv
  | _, _, _, _, .nil => by simp
  | _, _, _, _, .cons ha hs => by
    intro tv htv
    rcases List.mem_cons.1 htv with rfl | htv
    · cases ha with
      | int => exact .inl ⟨_, _, _, rfl, rfl⟩
      | ptr hl _ => exact .inr (.inl ⟨rfl, _, rfl, hl⟩)
      | f32 => exact .inr (.inr ⟨.f32, _, rfl, rfl⟩)
      | f64 => exact .inr (.inr ⟨.f64, _, rfl, rfl⟩)
    · have := toAbiList_shape hs tv htv
      rcases this with h | ⟨h1, p, h2, h3⟩ | h
      · exact .inl h
      · have hg := toAbi_grow ha
        exact .inr (.inl ⟨h1, p, h2, by rw [← hg.norm, ← hg.livePtr_iff]; exact h3⟩)
      · exact .inr (.inr h)

/-- A conversion with some addresses chosen (`Mem.withAddrs`) has the
shape of one at the memory itself: choosing addresses resolves and
keeps alive the same pointers. -/
theorem toAbiList_shape_withAddrs {m : Mem} {g} {tvs : List (Sty × Val)} {m' : Mem} {abis : List AbiVal}
    (h : ToAbiList (m.withAddrs g) tvs m' abis) : ∀ tv ∈ tvs, AbiShape m tv := by
  intro tv htv
  rcases toAbiList_shape h tv htv with h | ⟨h1, p, h2, h3⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨h1, p, h2, by simpa using h3⟩)
  · exact .inr (.inr h)

/-- The source can pass the arguments as the flat machine's ABI values. -/
theorem toAbiList_exists {f : FMem} : ∀ {m : Mem} {tvs : List (Sty × Val)} {fvs : List FVal},
    MemInv ta m f → LRel (ArgRel ta m) tvs fvs → (∀ tv ∈ tvs, AbiShape m tv) →
    ∃ m', ToAbiList m tvs m' (fvs.map FVal.abi) ∧ MemInv ta m' f ∧ Grow m m'
  | m, _, _, _, .nil, _ => ⟨m, .nil, by assumption, Grow.refl m⟩
  | m, _, _, hI, .cons (a := tv) (as := tvs) (b := fv) (bs := fvs) hr hrs, hsh => by
    obtain ⟨x, rfl, hx⟩ := hr
    have hsh' : ∀ tv' ∈ tvs, AbiShape m tv' := fun tv' h => hsh tv' (List.mem_cons_of_mem _ h)
    rcases hsh tv List.mem_cons_self with ⟨w, s, i, h1, h2⟩ | ⟨h1, p, h2, h3⟩ | ⟨fm, b, h1, h2⟩
    · obtain ⟨t, v⟩ := tv
      simp only at h1 h2; subst h1; subst h2
      have hx1 : x = BitVec.ofInt w.n i := hx.1
      obtain ⟨m', h', hI', hg⟩ := toAbiList_exists hI hrs hsh'
      refine ⟨m', ?_, hI', hg⟩
      subst hx1
      exact .cons .int h'
    · obtain ⟨t, v⟩ := tv
      simp only at h1 h2; subst h1; subst h2
      obtain ⟨t', ht, hx1⟩ := hx.1
      obtain ⟨m₁, hP, hI₁, hg₁, -⟩ := hI.ptrToInt_exists ht.norm h3
      have he := hg₁.memExt ta
      obtain ⟨m', h', hI', hg⟩ := toAbiList_exists hI₁ (hrs.imp fun _ _ h => h.ext he)
        fun tv' h => (hsh' tv' h).grow hg₁
      refine ⟨m', ?_, hI', hg₁.trans hg⟩
      have e : FVal.abi ⟨Sty.ptr, x⟩ = .mk 64 (BitVec.ofNat 64 t') := by rw [hx1]; rfl
      simp only [List.map_cons, e]
      exact .cons (.ptr h3 hP) h'
    · obtain ⟨t, v⟩ := tv
      simp only at h1 h2; subst h1; subst h2
      obtain ⟨m', h', hI', hg⟩ := toAbiList_exists hI hrs hsh'
      refine ⟨m', ?_, hI', hg⟩
      have h1 := hx.1
      cases fm
      · simp only [fltVal, ValRel] at h1
        have e : FVal.abi ⟨Sty.flt .f32, x⟩ = .sse 32 b := by rw [h1]; simp [FVal.abi]
        simp only [List.map_cons, e]; exact .cons .f32 h'
      · simp only [fltVal, ValRel] at h1
        have e : FVal.abi ⟨Sty.flt .f64, x⟩ = .sse 64 b := by rw [h1]; simp [FVal.abi]
        simp only [List.map_cons, e]; exact .cons .f64 h'

/-! ### Parameters -/

theorem writeBytes_isSome {f f' : FMem} {a : Nat} {ws : List (BitVec 8)} (h : writeBytes f a ws = some f')
    (j : Nat) : (f' j).isSome = (f j).isSome := by
  unfold writeBytes at h
  split at h
  · rename_i hall
    cases h
    simp only
    split
    · rename_i hj
      have h1 : j - a < ws.length := by omega
      simp only [List.all_eq_true, List.mem_range] at hall
      have := hall (j - a) h1
      rw [show a + (j - a) = j by omega] at this
      rw [this]; simp [h1]
    · rfl
  · cases h

theorem store_blk {c : Chunk} {al : Nat} {b : BlockId} {v : Val} {b' : BlockId} {off : Nat} {m' : Mem}
    (h : Mem.Store m c al (.blk b 0 .whole) v b' off m') :
    b' = b ∧ ∃ blk bs, m.blocks b = some blk ∧
      ∀ b'', m'.blocks b'' = if b'' = b then some (Mem.setBytes blk 0 bs) else m.blocks b'' := by
  cases h with
  | mk hR hb hwr henc =>
    rename_i blk bs
    simp only [Mem.norm] at hR
    cases hR
    exact ⟨rfl, blk, bs, hb, fun b'' => rfl⟩

theorem init_blk {c : Chunk} {al : Nat} {b : BlockId} {v : Val} {b' : BlockId} {off : Nat} {m' : Mem}
    (h : Mem.Initialise m c al (.blk b 0 .whole) v b' off m') :
    b' = b ∧ ∃ blk bs, m.blocks b = some blk ∧
      ∀ b'', m'.blocks b'' = if b'' = b then some (Mem.setBytes blk 0 bs) else m.blocks b'' := by
  cases h with
  | mk hR hb henc =>
    rename_i blk bs
    simp only [Mem.norm] at hR
    cases hR
    exact ⟨rfl, blk, bs, hb, fun b'' => rfl⟩

theorem slot_off {fn : Func} {fl : FrameLayout} (hfl : fl.WF P fn) {s : SlotId} {d : SlotDecl}
    (hd : fn.slotDecl s = some d) :
    ∃ o, fl.slotOff s = some o ∧ d.size + P.retSlot ≤ o ∧ o ≤ fl.size ∧ 0 < d.align ∧ 16 % d.align = 0 ∧
      o % d.align = 0 := by
  obtain ⟨hm, hid⟩ := slotDecl_mem hd
  obtain ⟨o, ho, h⟩ := hfl.slotRet d hm
  rw [hid] at ho
  exact ⟨o, ho, h⟩

/-- The frame `[B - fl.size, B)` while the parameters are bound: every
live block lies outside it, or is the instance of a slot of `done`, at
the slot's address. -/
def Occ (fn : Func) (fl : FrameLayout) (B : Nat) (ta : TA) (m : Mem) (done : List SlotId) : Prop :=
  ∀ b blk x, m.blocks b = some blk → blk.alive = true → ta b = some x →
    x + blk.size ≤ B - fl.size ∨ B ≤ x ∨
      ∃ s ∈ done, ∃ d o, fn.slotDecl s = some d ∧ fl.slotOff s = some o ∧ x = B - o ∧ blk.size = d.size

theorem occ_clear {fn : Func} {fl : FrameLayout} {B : Nat} {done : List SlotId} (hfl : fl.WF P fn)
    (hle : fl.size ≤ B) (hocc : Occ fn fl B ta m done) {s : SlotId} {d : SlotDecl} {o : Nat}
    (hd : fn.slotDecl s = some d) (ho : fl.slotOff s = some o) (hs : s ∉ done) :
    Clear ta m (B - o) (B - o + d.size) := by
  obtain ⟨o₁, ho₁, h1, h2, -⟩ := slot_off hfl hd
  rw [ho] at ho₁; cases ho₁
  intro b blk x hb hal hx
  rcases hocc b blk x hb hal hx with h | h | ⟨s', hs', d', o', hd', ho', rfl, hsz⟩
  · exact .inl (by omega)
  · exact .inr (by omega)
  · have hne : s ≠ s' := fun e => hs (e ▸ hs')
    obtain ⟨o₂, ho₂, h1', h2', -⟩ := slot_off hfl hd'
    rw [ho'] at ho₂; cases ho₂
    obtain ⟨hm, hid⟩ := slotDecl_mem hd
    obtain ⟨hm', hid'⟩ := slotDecl_mem hd'
    have := hfl.disjoint d hm d' hm' (by rw [hid, hid']; exact hne) o o' (by rw [hid]; exact ho)
      (by rw [hid']; exact ho')
    unfold Meets at this
    rw [hsz]
    omega

theorem mod_sub {B o a : Nat} (hB : B % 16 = 0) (h16 : 16 % a = 0) (ho : o % a = 0) :
    (B - o) % a = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  exact Nat.dvd_sub (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h16) (Nat.dvd_of_mod_eq_zero hB))
    (Nat.dvd_of_mod_eq_zero ho)

/-- **Binding the parameters**: the source's allocation and assignment of
the parameter slots, and the flat stores of the arguments into the
frame with base `B`, keep the memory invariant, at target addresses
extended by the slots' addresses. -/
theorem bind_sim {fn : Func} {u : Nat} {fl : FrameLayout} {B : Nat} (hfl : fl.WF P fn) (hB : B % 16 = 0)
    (hlo : 16 + fl.size ≤ B) (h64 : B ≤ Mem.addrBound) (hpos : ∀ d ∈ fn.slots, 0 < d.size)
    {σ : SlotId → Option BlockId} {m : Mem} {ps : List (SlotId × Sty)} {vs : List Val}
    {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId}
    (hbp : BindParams fn u σ m ps vs σ' m' bs) :
    ∀ {ta : TA} {f : FMem} {fvs : List FVal} {done : List SlotId},
    MemInv ta m f → Occ fn fl B ta m done → (∀ s ∈ ps.map (·.1), s ∉ done) → (ps.map (·.1)).Nodup →
    LRel (ArgRel ta m) ((ps.map (·.2)).zip vs) fvs → AddrRel ta m σ (slotAddrAt fl B) →
    (∀ x, B - fl.size ≤ x → x < B → (f x).isSome) →
    ∃ f' ta', bindParams (slotAddrAt fl B) f ps fvs = some f' ∧ MemInv ta' m' f' ∧ MemExt ta ta' m m' ∧
      (∀ b blk, m.blocks b = some blk → m'.blocks b = some blk) ∧
      AddrRel ta' m' σ' (slotAddrAt fl B) ∧
      (∀ x, (f' x).isSome = (f x).isSome) ∧
      (∀ s, s ∉ ps.map (·.1) → σ' s = σ s) ∧
      bs.Nodup ∧
      (∀ b ∈ bs, m.blocks b = none ∧ ∃ s d blk, σ' s = some b ∧ fn.slotDecl s = some d ∧
        m'.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ blk.size = d.size ∧
        blk.ty = fn.tables.declTy u d.type) ∧
      (∀ b blk, m'.blocks b = some blk → m.blocks b = none → b ∈ bs ∧ (∃ w, blk.kind = .object w) ∧
        blk.owner = .unit ∧ blk.addr = none ∧ blk.alive = true ∧ (∃ d ∈ fn.slots, blk.ty = fn.tables.declTy u d.type) ∧
        ∃ x, ta' b = some x ∧ B - fl.size ≤ x ∧ x + blk.size ≤ B) ∧
      (∀ s b, σ' s = some b → σ s = some b ∨ b ∈ bs) ∧
      (∀ x, f' x ≠ f x → ∃ s ∈ ps.map (·.1), ∃ d o, fn.slotDecl s = some d ∧ fl.slotOff s = some o ∧
        B - o ≤ x ∧ x < B - o + d.size) := by
  induction hbp with
  | nil =>
    intro ta f fvs done hI _ _ _ hl haddr _
    cases hl
    refine ⟨f, ta, rfl, hI, MemExt.refl ta _, fun _ _ h => h, haddr, fun _ => rfl, fun _ _ => rfl, .nil,
      by simp, fun b blk h h' => (by rw [h'] at h; cases h), fun _ _ h => .inl h, fun _ h => absurd rfl h⟩
  | @cons σ m s t ps v vs d m₂ σ' m' bs hd _ hst _ ih =>
    intro ta f fvs done hI hocc hfresh hnd hl haddr hmap
    simp only [List.map_cons, List.zip_cons_cons] at hl
    cases hl with
    | cons hr hl =>
    rename_i fv fvs'
    obtain ⟨w, rfl, hw⟩ := hr
    simp only [List.map_cons, List.mem_cons, List.nodup_cons] at hfresh hnd
    obtain ⟨o, ho, h1, h2, hal0, h16, hoal⟩ := slot_off hfl hd
    have hdm := (slotDecl_mem hd).1
    have hclear := occ_clear hfl (by omega) hocc hd ho (hfresh s (.inl rfl))
    have hIa := hI.allocAt (ty := fn.tables.declTy u d.type) (kind := .object true) (owner := .unit) (rl := false) (hpos d hdm)
      (mod_sub hB h16 hoal) (by omega) (by omega) hclear
      (fun i hi => hmap _ (by omega) (by omega))
    have hea := hI.memExt_alloc (B - o) d.size d.align (fn.tables.declTy u d.type) (.object true) .unit (rl := false)
    have hnb : (m.alloc d.size d.align (fn.tables.declTy u d.type) (.object true) .unit false).1.blocks m.next = some (newBlock m d.size d.align (fn.tables.declTy u d.type) (.object true) .unit false) := by
      simp [alloc_blocks]
    have hp : PtrTgt (extTa ta m.next (B - o)) (m.alloc d.size d.align (fn.tables.declTy u d.type) (.object true) .unit false).1 (.blk m.next 0 .whole) (B - o) :=
      ⟨_, B - o, hnb, by simp [extTa], Nat.zero_le _, rfl⟩
    have hst' : (m.alloc d.size d.align (fn.tables.declTy u d.type) (.object true) .unit false).1.Initialise (chunkOf t) d.align (.blk m.next 0 .whole) v m.next 0 m₂ := hst
    obtain ⟨f₁, hw₁, hI₁, he₁⟩ := hIa.init_n (chunk_ne_bool t) (width_eq t) hp (hw.ext hea).1 hst'
    obtain ⟨-, blk₀, bs₀, hb₀, hm₂⟩ := init_blk hst'
    rw [hnb] at hb₀; cases hb₀
    have hm₂' : ∀ b, m₂.blocks b = if b = m.next then some (Mem.setBytes (newBlock m d.size d.align (fn.tables.declTy u d.type) (.object true) .unit false) 0 bs₀) else m.blocks b := by
      intro b; rw [hm₂ b]
      by_cases hbn : b = m.next
      · simp [hbn]
      · simp [hbn, alloc_blocks]
    have hold₂ : ∀ b blk, m.blocks b = some blk → m₂.blocks b = some blk := by
      intro b blk hb; rw [hm₂']; simp only [hI.ne_next hb, ↓reduceIte]; exact hb
    have hext := hea.trans he₁
    have hta_ne : ∀ b, b ≠ m.next → extTa ta m.next (B - o) b = ta b := fun b h => by simp [extTa, h]
    have hcs : (chunkOf t).size ≤ d.size := by
      cases hst' with
      | mk hR _ _ =>
        cases hR with
        | blk hb' _ _ hle _ =>
          rw [hnb] at hb'; cases hb'
          simpa [newBlock] using hle
    obtain ⟨f', ta', hbind, hI', he', hold', haddr', hmapeq', hσ', hnd', hL, hN, hσo, hdiff⟩ :=
      ih (ta := extTa ta m.next (B - o)) (f := f₁) (fvs := fvs') (done := done ++ [s]) hI₁
        (by
          intro b blk y hb hal hy
          rw [hm₂'] at hb
          by_cases hbn : b = m.next
          · subst hbn
            simp only [↓reduceIte, Option.some.injEq] at hb; subst hb
            simp only [extTa, ↓reduceIte, Option.some.injEq] at hy; subst hy
            exact .inr (.inr ⟨s, by simp, d, o, hd, ho, rfl, rfl⟩)
          · simp only [hbn, ↓reduceIte] at hb
            rw [hta_ne b hbn] at hy
            rcases hocc b blk y hb hal hy with h | h | ⟨s', hs', h⟩
            · exact .inl h
            · exact .inr (.inl h)
            · exact .inr (.inr ⟨s', by simp [hs'], h⟩))
        (by
          intro s' hs' hmem
          simp only [List.mem_append, List.mem_singleton] at hmem
          rcases hmem with hmem | rfl
          · exact hfresh s' (.inr hs') hmem
          · exact hnd.1 hs')
        hnd.2 (hl.imp fun _ _ h => h.ext hext)
        (by
          intro g b hg
          unfold setSlot at hg
          by_cases hgs : g = s
          · subst hgs
            simp only [↓reduceIte, alloc_id, Option.some.injEq] at hg; subst hg
            exact ⟨Mem.setBytes (newBlock m d.size d.align (fn.tables.declTy u d.type) (.object true) .unit false) 0 bs₀, B - o, by rw [hm₂']; simp,
              by simp [extTa], by simp [slotAddrAt, ho]⟩
          · simp only [hgs, ↓reduceIte] at hg
            exact (haddr.ext hext) g b hg)
        (fun x h1 h2 => by rw [writeBytes_isSome hw₁ x]; exact hmap x h1 h2)
    have hsσ : σ' s = some m.next := by
      rw [hσ' s hnd.1]; simp [setSlot]
    refine ⟨f', ta', ?_, hI', hext.trans he', fun b blk hb => hold' b blk (hold₂ b blk hb), haddr',
      fun x => by rw [hmapeq' x, writeBytes_isSome hw₁ x], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [chunk_size] at hw₁
      simp only [bindParams, ↓reduceIte, slotAddrAt, ho, Option.map_some, Option.bind_eq_bind,
        Option.bind_some, hw₁, hbind]
    · intro s' hs'
      simp only [List.map_cons, List.mem_cons, not_or] at hs'
      rw [hσ' s' hs'.2]; simp [setSlot, hs'.1]
    · refine List.nodup_cons.2 ⟨fun hm => ?_, hnd'⟩
      have := (hL _ hm).1
      rw [hm₂'] at this; simp at this
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · refine ⟨hI.next_fresh, s, d, Mem.setBytes (newBlock m d.size d.align (fn.tables.declTy u d.type) (.object true) .unit false) 0 bs₀, hsσ, hd,
          hold' _ _ (by rw [hm₂']; simp), rfl, rfl, rfl, rfl⟩
      · obtain ⟨h0, h⟩ := hL b hb
        refine ⟨?_, h⟩
        cases hmb : m.blocks b with
        | none => rfl
        | some blk => rw [hold₂ b blk hmb] at h0; cases h0
    · intro b blk hb hmb
      cases hb₂ : m₂.blocks b with
      | none =>
        obtain ⟨h1, h⟩ := hN b blk hb hb₂
        exact ⟨List.mem_cons_of_mem _ h1, h⟩
      | some blk₂ =>
        have hbn : b = m.next := by
          rw [hm₂'] at hb₂
          by_cases hbn : b = m.next
          · exact hbn
          · simp only [hbn, ↓reduceIte, hmb] at hb₂; cases hb₂
        subst hbn
        rw [hold' _ _ hb₂] at hb; cases hb
        rw [hm₂'] at hb₂; simp only [↓reduceIte, Option.some.injEq] at hb₂; subst hb₂
        refine ⟨List.mem_cons_self, ⟨_, rfl⟩, rfl, rfl, rfl, ⟨d, hdm, rfl⟩, B - o, ?_, by omega, ?_⟩
        · rw [he'.ta_eq _ (by rw [hm₂']; simp)]; simp [extTa]
        · show B - o + d.size ≤ B; omega
    · intro s' b h
      rcases hσo s' b h with h | h
      · unfold setSlot at h
        by_cases hgs : s' = s
        · subst hgs; simp only [↓reduceIte, alloc_id, Option.some.injEq] at h; subst h
          exact .inr List.mem_cons_self
        · simp only [hgs, ↓reduceIte] at h; exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
    · intro x hx
      by_cases e : f' x = f₁ x
      · rw [e, writeBytes_eq hw₁ x] at hx
        split at hx
        · rename_i hin
          simp only [length_bytesOf] at hin
          exact ⟨s, List.mem_cons_self, d, o, hd, ho, hin.1, by omega⟩
        · exact absurd rfl hx
      · obtain ⟨s', hs', d', o', h1, h2, h3, h4⟩ := hdiff x e
        exact ⟨s', List.mem_cons_of_mem _ hs', d', o', h1, h2, h3, h4⟩

/-! ### Memories with more blocks -/

/-- `m'` has every block of `m`, unchanged. -/
def Adds (m m' : Mem) : Prop := ∀ b blk, m.blocks b = some blk → m'.blocks b = some blk

theorem VaAt.adds {ta' : TA} {m' : Mem} {ca : Cfg.Act} {fa : FAct} {vf : VaFrame} (h : VaAt ta m ca fa vf)
    (he : MemExt ta ta' m m') (hk : Adds m m') : VaAt ta' m' ca fa vf := by
  obtain ⟨r, blkR, blkO, hf, hr, hR, hRa, hRo, hRs, hRt, hO, hOa, hOo, hOs, hOt, hne, hRl, hOl, hRn, hOn⟩ := h
  exact ⟨r, blkR, blkO, hf, hr, hk _ _ hR, hRa, hRo, hRs, by rw [he.ta_eq _ (by simp [hR])]; exact hRt, hk _ _ hO,
    hOa, hOo, hOs, by rw [he.ta_eq _ (by simp [hO])]; exact hOt, hne, hRl, hOl, hRn, hOn⟩

theorem actRel_adds {ta' : TA} {m' : Mem} {ca : Cfg.Act} {fa : FAct} (h : ActRel FL ta m ca fa)
    (he : MemExt ta ta' m m') (hk : Adds m m') : ActRel FL ta' m' ca fa where
  unit := h.unit
  fn := h.fn
  frame := h.frame
  temps := h.temps.ext he
  slots := h.slots.ext he
  live b hb := by
    rcases h.live b hb with ⟨s, d, blk, hs, hd, hblk, hal, ho, hsz⟩ | hv
    · exact .inl ⟨s, d, blk, hs, hd, hk b blk hblk, hal, ho, hsz⟩
    · exact .inr hv
  liveNodup := h.liveNodup
  slotLive s b hsb := by
    obtain ⟨blk, hb, hl⟩ := h.slotLive s b hsb
    exact ⟨blk, hk b blk hb, hl⟩
  va vf hvf := VaAt.adds (h.va vf hvf) he hk
  slotTy b hl s d blk' hs hd hb' := by
    obtain ⟨blk, -, hb, -⟩ := h.slots s b hs
    rw [hk b blk hb] at hb'; rw [← Option.some.inj hb']
    exact h.slotTy b hl s d blk hs hd hb
  vaTy vf hvf b hl hr blk' hb' := by
    obtain ⟨blk, hb, -⟩ := h.live_obj hl
    rw [hk b blk hb] at hb'; rw [← Option.some.inj hb']
    exact h.vaTy vf hvf b hl hr blk hb
  tmps := h.tmps

theorem VaOutAt.adds {m' : Mem} (hk : Adds m m') {ca : Cfg.Act} {fa : FAct} :
    ∀ {fstk : List FFrame}, VaOutAt m ca fa fstk → VaOutAt m' ca fa fstk
  | .internal .. :: _, h => fun vf hvf => by
    obtain ⟨blk, hb, h1⟩ := h vf hvf
    exact ⟨blk, hk _ _ hb, h1⟩
  | .pending .. :: _, h => h
  | [], h => h

theorem VaOutStk.adds {m' : Mem} (hk : Adds m m') :
    ∀ {stk : List Cfg.Frame} {fstk : List FFrame}, VaOutStk m stk fstk → VaOutStk m' stk fstk
  | _ :: _, _ :: _, h => ⟨VaOutAt.adds hk h.1, VaOutStk.adds hk h.2⟩
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial

theorem stackRel_adds {ta' : TA} {m' : Mem} (he : MemExt ta ta' m m') (hk : Adds m m') :
    ∀ {stk fstk}, StackRel FL ta m stk fstk → StackRel FL ta' m' stk fstk
  | _, _, .nil => .nil
  | _, _, .internal ha hs => .internal (actRel_adds ha he hk) (stackRel_adds he hk hs)
  | _, _, .pending ha hs => .pending (actRel_adds ha he hk) (stackRel_adds he hk hs)

theorem funInv_adds {ta' : TA} {m' : Mem} (h : FunInv (genvOf gs) gs FL ta m) (he : MemExt ta ta' m m')
    (hk : Adds m m') (hnew : ∀ b blk, m'.blocks b = some blk → m.blocks b = none → ∃ w, blk.kind = .object w) :
    FunInv (genvOf gs) gs FL ta' m' := by
  intro b blk uo x hb hkd
  cases hm : m.blocks b with
  | none => obtain ⟨w, hw⟩ := hnew b blk hb hm; rw [hw] at hkd; cases hkd
  | some blk₀ =>
    have := hk b blk₀ hm
    rw [hb] at this; cases this
    rw [he.ta_eq b (by simp [hm])]
    exact h b _ uo x hm hkd

theorem funInv_grow {m' : Mem} (h : FunInv (genvOf gs) gs FL ta m) (hg : Grow m m') :
    FunInv (genvOf gs) gs FL ta m' := by
  intro b blk' uo x hb hkd
  obtain ⟨blk, hb₀, addr, e, s, rfl, -, -⟩ := hg.back hb
  exact h b blk uo x hb₀ hkd

theorem stackOwn_grow {m' : Mem} {L : List BlockId} {C : List ActiveCall} (h : StackOwn FL ta m L C)
    (hg : Grow m m') : StackOwn FL ta m' L C := by
  intro b blk' x hb hal hx
  obtain ⟨blk, hb₀, addr, e, s, rfl, -, -⟩ := hg.back hb
  exact h b blk x hb₀ hal hx

/-- No read-only byte is in the stack. -/
theorem readOnlyB_stack (hwf : FL.WF gs) {x : Nat} (h1 : FL.stackLo ≤ x) (h2 : x < FL.top) :
    readOnlyB gs FL x = false := by
  simp only [readOnlyB, List.any_eq_false]
  intro ⟨g, u⟩ hm hy
  simp only [List.any_eq_true, Bool.and_eq_true] at hy
  obtain ⟨y, hy, -, hsa⟩ := hy
  have hmem : (symOfRef u y.name, y.size) ∈ symsOf gs := by
    simp only [symsOf, List.mem_flatMap]
    exact ⟨(g, u), hm, by simp [unitSymSizes]; exact .inl ⟨y, hy, rfl, rfl⟩⟩
  revert hsa
  cases ha : FL.symAddr (symOfRef u y.name) with
  | none => simp
  | some a =>
  intro hsa
  have hout := (hwf.sym _ _ _ hmem ha).2.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsa
  omega

/-! ### Functions -/

theorem funcOk_of_mem (hok : ProgOk gs) {u : Nat} {fn : Func} (h : (u, fn) ∈ funcsOf gs) : FuncOk fn := by
  simp only [funcsOf, List.mem_flatMap, List.mem_map] at h
  obtain ⟨⟨g, u'⟩, hm, fn', hf, he⟩ := h
  cases he
  rw [List.mem_zipIdx_iff_getElem?] at hm
  exact hok.ok g (List.mem_of_getElem? hm) fn hf

end VerifiedCC.Bridge.CallStep

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg Sem

theorem VaAt.preserve {ta ta' : TA} {m m' : Mem} {a : Cfg.Act} {fa : FAct} {vf : VaFrame}
    (h : VaAt ta m a fa vf) (he : MemExt ta ta' m m') (hs : ∀ b ∈ a.live, m'.blocks b = m.blocks b) :
    VaAt ta' m' a fa vf := by
  obtain ⟨r, blkR, blkO, hf, hr, hR, hRa, hRo, hRs, hRt, hO, hOa, hOo, hOs, hOt, hne, hRl, hOl, hRn, hOn⟩ := h
  exact ⟨r, blkR, blkO, hf, hr, by rw [hs _ hRl]; exact hR, hRa, hRo, hRs,
    by rw [he.ta_eq _ (by simp [hR])]; exact hRt, by rw [hs _ hOl]; exact hO,
    hOa, hOo, hOs, by rw [he.ta_eq _ (by simp [hO])]; exact hOt, hne, hRl, hOl, hRn, hOn⟩

/-- A slot's instance is no variadic area (`VaAt`). -/
theorem ActRel.slot_notVa {FL : FlatLayout} {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct}
    (h : ActRel FL ta m a fa) {s : SlotId} {b : BlockId} (hs : a.slots s = some b) : ¬ IsVaBlock a b := by
  rintro ⟨vf, hvf, hb | hb⟩ <;> subst hb
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hR, -⟩ := h.va vf hvf
    exact hR s hs
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hO⟩ := h.va vf hvf
    exact hO s hs

/-- Address bounds of a live instance: in the frame, or, for the overflow
area of a variadic activation, at its base. -/
theorem ActRel.live_bounds {FL : FlatLayout} {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct} {hi : Nat}
    (h : ActRel FL ta m a fa) (hf : Fits FL fa hi) {b : BlockId} (hb : b ∈ a.live) :
    ∃ y blk, ta b = some y ∧ m.blocks b = some blk ∧ fa.sp ≤ y ∧ (y + blk.size + FL.prof.retSlot ≤ fa.base ∨ y = fa.base) := by
  have := hf.lo; have := hf.sp_eq
  have hex : ∃ y blk, ta b = some y ∧ m.blocks b = some blk := by
    rcases h.live b hb with ⟨s, d, blk, hs, -, hblk, -⟩ | ⟨vf, hvf, hR | hO⟩
    · obtain ⟨blk', y, hb', hta, -⟩ := h.slots s b hs
      exact ⟨y, blk', hta, hb'⟩
    · subst hR
      obtain ⟨r, blkR, -, -, -, hR, -, -, -, hRt, -⟩ := h.va vf hvf
      exact ⟨_, _, hRt, hR⟩
    · subst hO
      obtain ⟨-, -, blkO, -, -, -, -, -, -, -, hO, -, -, -, hOt, -⟩ := h.va vf hvf
      exact ⟨_, _, hOt, hO⟩
  obtain ⟨y, blk, hta, hblk⟩ := hex
  refine ⟨y, blk, hta, hblk, ?_⟩
  rcases CallStep.live_loc h (by omega) hf.sp_eq hb hblk hta with ⟨h1, h2, -, -⟩ | ⟨-, -, -, rfl, -⟩
  · exact ⟨h1, .inl h2⟩
  · exact ⟨by omega, .inr rfl⟩

/-! ### Variadic areas kept by memory changes -/

theorem VaOutAt.ext {ta ta' : TA} {m m' : Mem} (he : MemExt ta ta' m m') {ca : Cfg.Act} {fa : FAct} :
    ∀ {fstk : List FFrame}, VaOutAt m ca fa fstk → VaOutAt m' ca fa fstk
  | .internal .. :: _, h => fun vf hvf => by
    obtain ⟨blk, hb, h1, h2, h3, h4⟩ := h vf hvf
    obtain ⟨blk', hb', e, -⟩ := he.blk _ _ hb
    exact ⟨blk', hb', h1, by rw [e]; exact h2, by rw [e]; exact h3, by rw [e]; exact h4⟩
  | .pending .. :: _, h => h
  | [], h => h

theorem VaOutStk.ext {ta ta' : TA} {m m' : Mem} (he : MemExt ta ta' m m') :
    ∀ {stk : List Cfg.Frame} {fstk : List FFrame}, VaOutStk m stk fstk → VaOutStk m' stk fstk
  | _ :: _, _ :: _, h => ⟨VaOutAt.ext he h.1, VaOutStk.ext he h.2⟩
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial

/-- `VaOutAt` survives a change of memory that keeps every block's size. -/
theorem VaOutAt.sized {m m' : Mem} {a : Cfg.Act} {fa : FAct}
    (hk : ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size) :
    ∀ {fstk : List FFrame}, VaOutAt m a fa fstk → VaOutAt m' a fa fstk
  | [], h => h
  | .pending .. :: _, h => h
  | .internal .. :: _, h => fun vf hvf => by
    obtain ⟨blk, hb, h1, h2, h3, h4⟩ := h vf hvf
    obtain ⟨blk', hb', e⟩ := hk _ _ hb
    exact ⟨blk', hb', h1, by rw [e]; exact h2, by rw [e]; exact h3, by rw [e]; exact h4⟩

theorem VaOutStk.sized {m m' : Mem}
    (hk : ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size) :
    ∀ {stk : List Cfg.Frame} {fstk : List FFrame}, VaOutStk m stk fstk → VaOutStk m' stk fstk
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | _ :: _, _ :: _, h => ⟨VaOutAt.sized hk h.1, VaOutStk.sized hk h.2⟩

/-- `VaOutAt` reads only the activation's variadic frame and the flat
activation's base. -/
theorem VaOutAt.congr {m : Mem} {a a' : Cfg.Act} {fa fa' : FAct} (hva : a'.va = a.va) (hb : fa'.base = fa.base) :
    ∀ {fstk : List FFrame}, VaOutAt m a fa fstk → VaOutAt m a' fa' fstk
  | [], h => by simp only [VaOutAt] at h ⊢; rw [hva]; exact h
  | .pending .. :: _, h => by simp only [VaOutAt] at h ⊢; rw [hva]; exact h
  | .internal .. :: _, h => fun vf hvf => by rw [hb]; exact h vf (hva ▸ hvf)

/-- A non-variadic activation has no overflow area to place. -/
theorem VaOutAt.of_none {m : Mem} {a : Cfg.Act} {fa : FAct} (h : a.va = none) :
    ∀ {fstk : List FFrame}, VaOutAt m a fa fstk
  | [] => h
  | .pending .. :: _ => h
  | .internal .. :: _ => fun vf hvf => by rw [h] at hvf; cases hvf

theorem VaOutStk.recordEv {m : Mem} (ev : Event) :
    ∀ {stk : List Cfg.Frame} {fstk : List FFrame}, VaOutStk m stk fstk → VaOutStk m (Cfg.recordEv stk ev) fstk
  | .pending .. :: _, _ :: _, h => h
  | .internal .. :: _, _ :: _, h => ⟨h.1, VaOutStk.recordEv ev h.2⟩
  | [], _, h => h
  | _ :: _, [], h => by cases ‹Cfg.Frame› <;> trivial

/-- `VaAt` moved to another memory, target addresses and activation that
agree on the areas. -/
theorem VaAt.transfer {ta ta' : TA} {m m' : Mem} {a a' : Cfg.Act} {fa : FAct} {vf : VaFrame}
    (h : VaAt ta m a fa vf) (hR : m'.blocks vf.reg = m.blocks vf.reg) (hO : m'.blocks vf.ovf = m.blocks vf.ovf)
    (htR : ta' vf.reg = ta vf.reg) (htO : ta' vf.ovf = ta vf.ovf) (hlR : vf.reg ∈ a'.live) (hlO : vf.ovf ∈ a'.live)
    (hsR : ∀ s, a'.slots s ≠ some vf.reg) (hsO : ∀ s, a'.slots s ≠ some vf.ovf) : VaAt ta' m' a' fa vf := by
  obtain ⟨r, blkR, blkO, hf, hr, hR', hRa, hRo, hRs, hRt, hO', hOa, hOo, hOs, hOt, hne, -, -, -, -⟩ := h
  exact ⟨r, blkR, blkO, hf, hr, by rw [hR]; exact hR', hRa, hRo, hRs, by rw [htR]; exact hRt, by rw [hO]; exact hO',
    hOa, hOo, hOs, by rw [htO]; exact hOt, hne, hlR, hlO, hsR, hsO⟩

/-- The live instances of slots are no variadic areas. -/
theorem instances_notVa {FL : FlatLayout} {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct} (h : ActRel FL ta m a fa)
    {ss : List SlotId} {b : BlockId} (hb : b ∈ a.instances ss) : ¬ IsVaBlock a b := by
  unfold Act.instances at hb
  obtain ⟨hb, -⟩ := List.mem_filter.1 hb
  obtain ⟨s, -, hs⟩ := List.mem_filterMap.1 hb
  exact h.slot_notVa hs

end VerifiedCC.Bridge
