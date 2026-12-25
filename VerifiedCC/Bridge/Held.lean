/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Heap

/-!
# The memory bridge: the stack the units' calls in progress hold

The block semantics reads the units' calls in progress off the trace
(`C.activeCalls`) and forbids the environment to announce storage in the stack they hold
(`C.EnvSpec.area`, `C.ActiveCall.Holds`): from the stack's bottom to a
running call's top, from a waiting call's call-out witness to its top.
Listed reads and writes may still reach a live local shared there.
`Inv.calls` says these are the flat state's (`flatCalls`). This file
proves the geometry that relates them to the flat stack:

* every byte of a frame of a flat state, outside each pending call's
  argument window (`Flat.inWindow`), is held by one of its calls
  (`run_frame_held`, `stk_frame_held`), and so is every reserved byte
  outside the windows (`stackReserved_held`);
* an allocation of the environment that no call holds (`StackOwn`'s third
  case) therefore meets no reserved byte the flat machine checks
  (`accReserved`, `envReserved`).

Owner: lane C.
-/

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg

variable {FL : FlatLayout}

/-! ### Geometry of the flat stack -/

theorem frameBase_le (x : Nat) : frameBase x ≤ x := by unfold frameBase; omega

theorem frameBase_mono {x y : Nat} (h : x ≤ y) : frameBase x ≤ frameBase y := by
  unfold frameBase; omega

theorem stkSp_le_top : ∀ {fstk : List FFrame}, Nested FL fstk → stkSp FL fstk ≤ FL.top
  | [], _ => Nat.le_refl _
  | fr :: rest, ⟨hf, hn⟩ => by
    have := stkSp_le_top hn
    have := hf.caller; have := hf.hi; have := hf.sp_eq
    show (fframeAct fr).sp ≤ FL.top
    omega

/-! ### The calls of a call stack -/

/-- The first call of a call stack is the innermost chain's: its top is
at or above the frame base `b` given, and at most the top of the stack. -/
theorem callsOf_head {out : Option Nat} :
    ∀ {b : Nat} {stk : List FFrame}, Nested FL stk → b ≤ stkSp FL stk →
      ∃ T rest, callsOf FL out b stk = ⟨FL.stackLo, T, out⟩ :: rest ∧ b ≤ T ∧ T ≤ FL.top
  | b, [], _, hb => ⟨b, [], rfl, Nat.le_refl _, hb⟩
  | b, .internal a .. :: stk, ⟨hf, hn⟩, hb => by
    simp only [fframeAct] at hf
    have := hf.caller; have := hf.hi; have := hf.sp_eq
    obtain ⟨T, rest, h, h1, h2⟩ := callsOf_head (out := out) (b := a.base) hn (by omega)
    refine ⟨T, rest, h, ?_, h2⟩
    simp only [stkSp, fframeAct] at hb; omega
  | b, .pending a .. :: stk, ⟨hf, hn⟩, hb => by
    simp only [fframeAct] at hf
    have := hf.caller; have := hf.hi; have := hf.sp_eq; have := stkSp_le_top hn
    refine ⟨b, _, rfl, Nat.le_refl _, ?_⟩
    simp only [stkSp, fframeAct] at hb; omega

/-- The innermost call in progress of a chain of activations reaches
the chain's outermost frame base (`chainBase`). -/
theorem callsOf_chainBase {out : Option Nat} :
    ∀ (a : FAct) (stk : List FFrame), ∃ rest, callsOf FL out a.base stk = ⟨FL.stackLo, chainBase a stk, out⟩ :: rest
  | _, [] => ⟨[], rfl⟩
  | _, .internal c .. :: stk => callsOf_chainBase c stk
  | _, .pending .. :: _ => ⟨_, rfl⟩

/-- A pending call's witness is at or below its frame base, when the
activation has room for its window. -/
theorem outWit_le {a : FAct} (hr : a.Room) (hsp : a.sp = a.base - a.fl.size) (hle : a.fl.size ≤ a.base) :
    outWit FL a.sp ≤ a.base := by
  have := hr.1; unfold outWit argWindow at *; omega

/-- **Every frame byte of a suspended activation, outside its argument
window if it is pending, is held by a call** of the call stack. -/
theorem stk_frame_held :
    ∀ {out : Option Nat} {b : Nat} {stk : List FFrame}, Nested FL stk → PendRoom stk → b ≤ stkSp FL stk →
      (∀ w, out = some w → w ≤ b) → ∀ fr ∈ stk, ∀ x, (fframeAct fr).sp ≤ x → x < (fframeAct fr).base →
        (∀ a dst ret f rest term, fr = .pending a dst ret f rest term → inWindow FL.top a.sp x = false) →
        ∃ c ∈ callsOf FL out b stk, c.Holds x
  | _, _, [], _, _, _, _, fr, hfr, _, _, _, _ => by simp at hfr
  | out, b, .internal a dst rest term :: stk, ⟨hf, hn⟩, hr, hb, hw, fr, hfr, x, h1, h2, hwin => by
    simp only [fframeAct] at hf
    have := hf.caller; have := hf.hi; have := hf.sp_eq
    rcases List.mem_cons.1 hfr with rfl | hfr
    · obtain ⟨T, rest', he, hT, -⟩ := callsOf_head (out := out) hn (show a.base ≤ stkSp FL stk by omega)
      refine ⟨_, by show _ ∈ callsOf FL out a.base stk; rw [he]; exact List.mem_cons_self, ?_⟩
      simp only [fframeAct] at h1 h2
      have := hf.lo
      cases out with
      | none => show FL.stackLo ≤ x ∧ x < T; exact ⟨by omega, by omega⟩
      | some w =>
        have := hw w rfl
        simp only [stkSp, fframeAct] at hb
        show w ≤ x ∧ x < T; exact ⟨by omega, by omega⟩
    · exact stk_frame_held (out := out) (b := a.base) hn hr (by omega)
        (fun w hw' => by have := hw w hw'; simp only [stkSp, fframeAct] at hb; omega) fr hfr x h1 h2 hwin
  | out, b, .pending a dst ret f rest term :: stk, ⟨hf, hn⟩, ⟨hra, hr⟩, hb, hw, fr, hfr, x, h1, h2, hwin => by
    simp only [fframeAct] at hf
    have := hf.caller; have := hf.hi; have := hf.sp_eq
    have hwa := outWit_le (FL := FL) hra hf.sp_eq (by have := hf.lo; omega)
    rcases List.mem_cons.1 hfr with rfl | hfr
    · obtain ⟨T, rest', he, hT, -⟩ := callsOf_head (out := some (outWit FL a.sp)) hn
        (show a.base ≤ stkSp FL stk by omega)
      refine ⟨_, List.mem_cons_of_mem _ (by rw [he]; exact List.mem_cons_self), ?_⟩
      have hx := hwin a dst ret f rest term rfl
      simp only [fframeAct] at h1 h2
      simp only [inWindow, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hx
      have := frameBase_le a.sp
      show outWit FL a.sp ≤ x ∧ x < T
      unfold outWit
      exact ⟨by omega, by omega⟩
    · obtain ⟨c, hc, hh⟩ := stk_frame_held (out := some (outWit FL a.sp)) (b := a.base) hn hr (by omega)
        (fun w hw' => by cases hw'; exact hwa) fr hfr x h1 h2 hwin
      exact ⟨c, List.mem_cons_of_mem _ hc, hh⟩

/-- **The reserved bytes of a suspended stack outside every argument
window are held by a call.** -/
theorem stackReserved_held :
    ∀ {out : Option Nat} {b : Nat} {stk : List FFrame}, Nested FL stk → PendRoom stk → b ≤ stkSp FL stk →
      (∀ w, out = some w → w ≤ b) → ∀ {x : Nat}, stackReserved stk x = true →
        inWindows FL.top (pendSps stk) x = false → ∃ c ∈ callsOf FL out b stk, c.Holds x
  | _, _, [], _, _, _, _, _, h, _ => by simp [stackReserved] at h
  | out, b, .internal a dst rest term :: stk, hn, hr, hb, hw, x, h, hwin => by
    simp only [stackReserved, Bool.or_eq_true] at h
    rcases h with h | h
    · have h := FAct.reserved_bounds h
      exact stk_frame_held hn hr hb hw _ List.mem_cons_self x h.1 h.2 (fun _ _ _ _ _ _ h => by cases h)
    · have hf := hn.1
      simp only [fframeAct] at hf
      have := hf.caller; have := hf.hi; have := hf.sp_eq
      obtain ⟨c, hc, hh⟩ := stackReserved_held (out := out) (b := a.base) hn.2 hr (by omega)
        (fun w hw' => by have := hw w hw'; simp only [stkSp, fframeAct] at hb; omega) h hwin
      exact ⟨c, hc, hh⟩
  | out, b, .pending a dst ret f rest term :: stk, hn, hr, hb, hw, x, h, hwin => by
    simp only [pendSps, inWindows, List.any_cons, Bool.or_eq_false_iff] at hwin
    obtain ⟨hw1, hw2⟩ := hwin
    simp only [stackReserved, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · simp only [inWindow, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hw1
      have hf := hn.1
      simp only [fframeAct] at hf
      have := hf.lo; have := hf.sp_eq; have := hf.caller; have := hf.hi; have := stkSp_le_top hn.2
      have := hr.1.1
      unfold argWindow at this hw1
      omega
    · have h := FAct.reserved_bounds h
      exact stk_frame_held hn hr hb hw _ List.mem_cons_self x h.1 h.2
        (fun a' _ _ _ _ _ he => by cases he; exact hw1)
    · have hf := hn.1
      simp only [fframeAct] at hf
      have := hf.caller; have := hf.hi; have := hf.sp_eq
      obtain ⟨c, hc, hh⟩ := stackReserved_held (out := some (outWit FL a.sp)) (b := a.base) hn.2 hr.2 (by omega)
        (fun w hw' => by cases hw'; exact outWit_le hr.1 hf.sp_eq (by have := hf.lo; omega)) h hw2
      exact ⟨c, List.mem_cons_of_mem _ hc, hh⟩

/-! ### The environment's allocations no call holds -/

/-- A running activation's frame bytes are held by the first call. -/
theorem run_frame_held {a : FAct} {stk : List FFrame} (hf : Fits FL a (stkSp FL stk)) (hn : Nested FL stk)
    {x : Nat} (h1 : a.sp ≤ x) (h2 : x < a.base) : ∃ c ∈ callsOf FL none a.base stk, c.Holds x := by
  have := hf.caller; have := hf.hi; have := hf.sp_eq; have := hf.lo
  obtain ⟨T, rest, he, hT, -⟩ := callsOf_head (out := none) hn (show a.base ≤ stkSp FL stk by omega)
  refine ⟨_, by rw [he]; exact List.mem_cons_self, ?_⟩
  show FL.stackLo ≤ x ∧ x < T
  omega

/-- The stack from its bottom to a running activation's frame base is
held by the first call. -/
theorem run_below_held {a : FAct} {stk : List FFrame} (hf : Fits FL a (stkSp FL stk)) (hn : Nested FL stk)
    {x : Nat} (h1 : FL.stackLo ≤ x) (h2 : x < a.base) : ∃ c ∈ callsOf FL none a.base stk, c.Holds x := by
  have := hf.caller; have := hf.hi
  obtain ⟨T, rest, he, hT, -⟩ := callsOf_head (out := none) hn (show a.base ≤ stkSp FL stk by omega)
  refine ⟨_, by rw [he]; exact List.mem_cons_self, ?_⟩
  show FL.stackLo ≤ x ∧ x < T
  omega

/-- **A byte no call holds is no reserved byte a running activation's
accesses check**, if a live allocation of the environment covers it: it
lies in no frame outside an argument window, and `accReserved` leaves
the covered bytes of the windows out. -/
theorem accReserved_free {a : FAct} {stk : List FFrame} (hf : Fits FL a (stkSp FL stk)) (hn : Nested FL stk)
    (hr : PendRoom stk) {y : Nat} (hh : inHeap a.heap y = true)
    (hy : ∀ c ∈ callsOf FL none a.base stk, ¬ c.Holds y) : accReserved FL a stk y = false := by
  have := hf.caller; have := hf.hi
  unfold accReserved runReserved
  cases hra : a.reserved y
  · cases hs : stackReserved stk y
    · rfl
    · cases hw : inWindows FL.top (pendSps stk) y
      · obtain ⟨c, hc, hh'⟩ := stackReserved_held (out := none) (b := a.base) hn hr (by omega)
          (fun _ h => by cases h) hs hw
        exact absurd hh' (hy c hc)
      · simp [hh]
  · have hra := FAct.reserved_bounds hra
    obtain ⟨c, hc, hh'⟩ := run_frame_held hf hn hra.1 hra.2
    exact absurd hh' (hy c hc)

/-- A pending activation's frame bytes above its argument window are held
by the call waiting for it. -/
theorem pend_frame_held {a : FAct} {stk : List FFrame} (hf : Fits FL a (stkSp FL stk)) (hn : Nested FL stk)
    {x : Nat} (h1 : a.sp ≤ x) (h2 : x < a.base) (hw : inWindow FL.top a.sp x = false) :
    ∃ c ∈ callsOf FL (some (outWit FL a.sp)) a.base stk, c.Holds x := by
  have := hf.caller; have := hf.hi
  obtain ⟨T, rest, he, hT, -⟩ := callsOf_head (out := some (outWit FL a.sp)) hn (show a.base ≤ stkSp FL stk by omega)
  refine ⟨_, by rw [he]; exact List.mem_cons_self, ?_⟩
  simp only [inWindow, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hw
  have := frameBase_le a.sp
  show outWit FL a.sp ≤ x ∧ x < T
  unfold outWit
  omega

/-- **A byte no call holds is no reserved byte the environment's
operations check** at a wait state for a pending call. -/
theorem envReserved_free {a : FAct} {dst : Option ATemp} {ret : Option Sty} {f : String} {rest : List Inst}
    {term : Term} {stk : List FFrame} (hn : Nested FL (.pending a dst ret f rest term :: stk))
    (hr : PendRoom (.pending a dst ret f rest term :: stk)) {y : Nat}
    (hy : ∀ c ∈ callsOf FL (some (outWit FL a.sp)) a.base stk, ¬ c.Holds y) :
    envReserved FL (.pending a dst ret f rest term :: stk) y = false := by
  have hf := hn.1
  simp only [fframeAct] at hf
  have := hf.caller; have := hf.hi
  unfold envReserved
  cases hs : stackReserved (.pending a dst ret f rest term :: stk) y
  · rfl
  · cases hw : inWindows FL.top (pendSps (.pending a dst ret f rest term :: stk)) y
    · simp only [pendSps, inWindows, List.any_cons, Bool.or_eq_false_iff] at hw
      simp only [stackReserved, Bool.or_eq_true, decide_eq_true_eq] at hs
      rcases hs with (h | h) | h
      · simp only [inWindow, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hw
        have := hr.1.1; have := hf.lo; have := hf.sp_eq; have := stkSp_le_top hn.2
        unfold argWindow at *; omega
      · have h := FAct.reserved_bounds h
        obtain ⟨c, hc, hh'⟩ := pend_frame_held hf hn.2 h.1 h.2 hw.1
        exact absurd hh' (hy c hc)
      · obtain ⟨c, hc, hh'⟩ := stackReserved_held (out := some (outWit FL a.sp)) (b := a.base) hn.2 hr.2 (by omega)
          (fun w hw' => by cases hw'; exact outWit_le hr.1 hf.sp_eq (by have := hf.lo; omega)) h hw.2
        exact absurd hh' (hy c hc)
    · rfl

/-! ### How the calls change -/

theorem activeCalls_snoc (log : List Event) (e : Event) :
    activeCalls (log ++ [e]) = ActiveCall.next (activeCalls log) e := by
  simp [activeCalls, List.foldl_append]

/-- A volatile access's event changes no call in progress. -/
theorem _root_.VerifiedCC.IR.VolInstrStep.next_eq {X : Cfg.Ctx} {ρ : Cfg.Temps} {i : IR.Instr} {m : Mem}
    {ev : Event} {ρ' : Cfg.Temps} {m' : Mem} (h : VolInstrStep X ρ i m ev ρ' m') (cs : List ActiveCall) :
    ActiveCall.next cs ev = cs := by
  cases h <;> rfl

/-- Nor does an atomic access's event when it hits a volatile bit. -/
theorem _root_.VerifiedCC.IR.AtomVolInstrStep.next_eq {X : Cfg.Ctx} {ρ : Cfg.Temps} {i : IR.Instr} {m : Mem}
    {ev : Event} {ρ' : Cfg.Temps} {m' : Mem} (h : AtomVolInstrStep X ρ i m ev ρ' m') (cs : List ActiveCall) :
    ActiveCall.next cs ev = cs := by
  cases h <;> rfl

/-- Between calls of the units (`Flat.NotInternal`), a call in's chain
adds one call to the wait state's. -/
theorem callsOf_none_of_notInternal {b : Nat} {stk : List FFrame} (hni : NotInternal stk) :
    callsOf FL none b stk = ⟨FL.stackLo, b, none⟩ :: waitCalls FL stk := by
  match stk, hni with
  | [], _ => rfl
  | .internal a dst rest term :: stk', hni => exact absurd rfl (hni a dst rest term stk')
  | .pending .. :: _, _ => rfl

/-- Changing the call out the innermost chain waits for changes only the
first call. -/
theorem callsOf_setOut (out out' : Option Nat) :
    ∀ (b : Nat) (stk : List FFrame), callsOf FL out' b stk =
      match callsOf FL out b stk with
      | c :: cs => { c with out := out' } :: cs
      | [] => []
  | _, [] => rfl
  | _, .internal a .. :: stk => callsOf_setOut out out' a.base stk
  | _, .pending .. :: _ => rfl

/-- A call out made at stack pointer `sp`, at or above the stack's
bottom, narrows what the innermost call holds. -/
theorem callsOf_out_sub {sp b : Nat} {stk : List FFrame} (hsp : FL.stackLo ≤ sp) (htop : FL.stackLo ≤ FL.top) :
    ∀ c' ∈ callsOf FL (some (outWit FL sp)) b stk, ∀ x, c'.Holds x → ∃ c ∈ callsOf FL none b stk, c.Holds x := by
  intro c' hc' x hx
  rw [callsOf_setOut none (some (outWit FL sp)) b stk] at hc'
  cases hcs : callsOf FL none b stk with
  | nil => rw [hcs] at hc'; cases hc'
  | cons c cs =>
    rw [hcs] at hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · refine ⟨c, List.mem_cons_self, ?_⟩
      have hc : c.lo = FL.stackLo := by
        have : c ∈ callsOf FL none b stk := by rw [hcs]; exact List.mem_cons_self
        exact callsOf_lo this
      have hno : c.out = none := by
        have h2 := callsOf_setOut (FL := FL) none none b stk
        rw [hcs] at h2
        simp only [List.cons.injEq] at h2
        rw [h2.1]
      unfold ActiveCall.Holds at hx ⊢
      simp only at hx
      rw [hno, hc]; unfold outWit at hx; omega
    · exact ⟨c', List.mem_cons_of_mem _ hc', hx⟩
where
  callsOf_lo : ∀ {out : Option Nat} {b : Nat} {stk : List FFrame} {c : ActiveCall}, c ∈ callsOf FL out b stk →
      c.lo = FL.stackLo
    | _, _, [], _, h => by simp [callsOf] at h; rw [h]
    | _, _, .internal a .. :: stk, _, h => callsOf_lo (stk := stk) h
    | _, _, .pending a .. :: stk, _, h => by
      simp only [callsOf, List.mem_cons] at h
      rcases h with rfl | h
      · rfl
      · exact callsOf_lo h

/-- **`StackOwn` for fewer held bytes.** -/
theorem StackOwn.weaken {ta : TA} {m : Mem} {L : List BlockId} {C C' : List ActiveCall}
    (h : StackOwn FL ta m L C) (hC : ∀ c' ∈ C', ∀ x, c'.Holds x → ∃ c ∈ C, c.Holds x) : StackOwn FL ta m L C' := by
  intro b blk x hb hal hx
  rcases h b blk x hb hal hx with h | h | ⟨h1, h2, h3, h4⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨h1, h2, h3, fun i hi c' hc' hh => ?_⟩)
    obtain ⟨c, hc, hh'⟩ := hC c' hc' _ hh
    exact h4 i hi c hc hh'

/-- `StackOwn` for other live slot instances that include the old ones. -/
theorem StackOwn.sub {ta : TA} {m : Mem} {L L' : List BlockId} {C : List ActiveCall}
    (h : StackOwn FL ta m L C) (hL : ∀ b ∈ L, b ∈ L') : StackOwn FL ta m L' C := by
  intro b blk x hb hal hx
  rcases h b blk x hb hal hx with h | h | h
  · exact .inl h
  · exact .inr (.inl (hL b h))
  · exact .inr (.inr h)

/-- **The environment's allocations no call holds avoid a running
activation's checked reserved bytes** (`accReserved_free`), from the
heap invariant. -/
theorem accReserved_heap {gs : List Cfg.Unit} {ta : TA} {m : Mem} {a : FAct} {stk : List FFrame}
    (hH : HeapInv gs FL ta m a.heap) (hf : Fits FL a (stkSp FL stk)) (hn : Nested FL stk) (hr : PendRoom stk) :
    ∀ b blk y, m.blocks b = some blk → blk.alive = true → blk.owner = .envHeap → ta b = some y →
      ∀ i, i < blk.size → (∀ c ∈ callsOf FL none a.base stk, ¬ c.Holds (y + i)) →
        accReserved FL a stk (y + i) = false := by
  intro b blk y hb hal how hy i hi hnh
  have hrec := hH.recorded b blk y hb hal how hy
  refine accReserved_free hf hn hr ?_ hnh
  simp only [inHeap, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨_, hrec, by omega, by omega⟩

end VerifiedCC.Bridge
