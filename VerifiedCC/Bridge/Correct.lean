/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Held

/-!
# The memory bridge: the backward simulation

The relation of the backward simulation (`Sem.BSim`) from the flat
semantics (`Cfg.flatLTS`) to the block semantics (`Cfg.lts`): a flat
state is related to a source state if the source silently reaches
undefined behaviour or a contract violation (after which the target is
unconstrained), if it is the fault state (a fault is permitted after any
trace the source produces), or if the invariant `Inv` holds. The index
is unused: every flat step is matched by at least one source step, or
the source silently reaches undefined behaviour or a contract violation
(`StepGoal`'s `SilentBad` branch).

This file proves the simulation's obligations about final, undefined,
contract-violating and stuck states, and reduces `Bridge.correct` to the
obligation for steps from states satisfying `Inv` (`StepSim`).

Owner: lane C.
-/

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg Sem

variable {gs : List Cfg.Unit} {E : EnvSpec} {FL : FlatLayout} {m₀ : Mem}

/-- The simulation relation. -/
def Rel (gs : List Cfg.Unit) (E : EnvSpec) (FL : FlatLayout) (m₀ : Mem) (_ : Nat) (t : FState)
    (c : Cfg.State × List Event) : Prop :=
  SilentBad (Cfg.lts gs E) c ∨ t = .fault ∨ ∃ ta, Inv gs E FL m₀ ta t c.1 c.2

/-- What a flat step from related states must be matched by. -/
def StepGoal (gs : List Cfg.Unit) (E : EnvSpec) (FL : FlatLayout) (m₀ : Mem) (s : Cfg.State)
    (log : List Event) (l : Option Event) (t' : FState) : Prop :=
  SilentBad (Cfg.lts gs E) (s, log) ∨ ∃ c', Rel gs E FL m₀ 0 t' c' ∧ Plus (Cfg.lts gs E) (s, log) l.toList c'

/-- A source step, with the trace. -/
theorem cstep {log : List Event} {s s' : Cfg.State} {l : Option Event} (h : Step instrSem gs E log s l s') :
    (Cfg.lts gs E).step (s, log) l (s', log ++ l.toList) := ⟨h, rfl⟩

theorem plus1 {log : List Event} {s s' : Cfg.State} {l : Option Event} (h : Step instrSem gs E log s l s') :
    Plus (Cfg.lts gs E) (s, log) l.toList (s', log ++ l.toList) := by
  simpa using Plus.step (L := Cfg.lts gs E) (cstep h) (Star.refl _)

theorem reach_step {log : List Event} {s s' : Cfg.State} {l : Option Event}
    (h : ∃ tr, Star (Cfg.lts gs E) (.wait [] m₀, []) tr (s, log)) (hs : Step instrSem gs E log s l s') :
    ∃ tr, Star (Cfg.lts gs E) (.wait [] m₀, []) tr (s', log ++ l.toList) := by
  obtain ⟨tr, h⟩ := h
  exact ⟨_, h.trans (Star.single (cstep hs))⟩

/-- **The step obligation**: every flat step from a state satisfying the
invariant is matched. -/
def StepSim (gs : List Cfg.Unit) (E : EnvSpec) (FL : FlatLayout) (m₀ : Mem) : Prop :=
  ∀ ta t s log l t', Inv gs E FL m₀ ta t s log → FStep gs FL t l t' → StepGoal gs E FL m₀ s log l t'

/-! ### Final, bad and stuck states -/

theorem stackRel_nil {ta : TA} {m : Mem} {stk : List Cfg.Frame} (h : StackRel FL ta m stk []) : stk = [] := by
  cases h; rfl

theorem rel_final {ta : TA} {t : FState} {s : Cfg.State} {log : List Event} (h : StateRel gs FL ta t s)
    (hf : (flatLTS gs FL).final t) : ∃ c', Star (Cfg.lts gs E) (s, log) [] c' ∧ (Cfg.lts gs E).final c' := by
  cases t with
  | wait stk f sp h =>
    cases s with
    | wait stk' m =>
      cases stk with
      | nil =>
        obtain ⟨-, -, hs, -⟩ := h
        cases stackRel_nil hs
        exact ⟨_, .refl _, trivial⟩
      | cons => exact hf.elim
    | _ => exact h.elim
  | halted =>
    cases s with
    | halted => exact ⟨_, .refl _, trivial⟩
    | _ => exact h.elim
  | _ => exact hf.elim

/-- Related states are not the flat machine's bad or fault states. -/
theorem rel_good {ta : TA} {t : FState} {s : Cfg.State} (h : StateRel gs FL ta t s) :
    t ≠ .wrong ∧ t ≠ .envWrong ∧ t ≠ .fault := by
  cases t <;> cases s <;> first | exact h.elim | exact ⟨nofun, nofun, nofun⟩

theorem scribble_refl (Pv F : Nat → Prop) (m : FMem) : Scribble Pv F m m :=
  fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem envResp_nil (stk : List FFrame) (sp : Nat) (m : FMem) (h : Heap) : EnvResp gs FL stk sp m h [] m :=
  ⟨m, m, scribble_refl _ _ _, .nil, scribble_refl _ _ _⟩

theorem frameMem_refl (lo hi : Nat) (m : FMem) : FrameMem lo hi m m := fun _ => ⟨fun _ => rfl, fun _ => rfl⟩

/-- A running flat state of a function with no dynamic slot has a step,
unless it is at a dynamic allocation of milestone 9 (a `dynAlloc` or
`alloca`; interim, until milestone 9's PR 4b). -/
theorem run_progress (a : FAct) (body : List Inst) (term : Term) (stk : List FFrame) (f : FMem)
    (hd : a.fn.dyns = []) (hins : ∀ i rest, body = i :: rest → i.isDyn = false ∧ i.isMem = false) :
    ∃ l t', FStep gs FL (.run a body term stk f) l t' := by
  match body with
  | .alloc _ :: _ => exact ⟨_, _, .alloc⟩
  | .free _ :: _ => exact ⟨_, _, .free (by simp [FAct.dynOf, FAct.isDynSlot, hd])⟩
  | .dynAlloc .. :: _ => exact absurd (hins _ _ rfl).1 (by simp [Inst.isDyn])
  | .alloca .. :: _ => exact absurd (hins _ _ rfl).1 (by simp [Inst.isDyn])
  | .callMem .. :: _ => exact absurd (hins _ _ rfl).2 (by simp [Inst.isMem])
  | .endFull :: _ => exact absurd (hins _ _ rfl).2 (by simp [Inst.isMem])
  | .op (.call dst g sig args) :: rest =>
    by_cases h : ∃ l s, FCallStep gs FL a dst g sig args rest term stk f l s
    · obtain ⟨l, s, h⟩ := h; exact ⟨_, _, .call h⟩
    · exact ⟨_, _, .callWrong h⟩
  | .op i :: rest =>
    by_cases hc : ∃ dst g sig args, i = .call dst g sig args
    · obtain ⟨dst, g, sig, args, rfl⟩ := hc
      by_cases h : ∃ l s, FCallStep gs FL a dst g sig args rest term stk f l s
      · obtain ⟨l, s, h⟩ := h; exact ⟨_, _, .call h⟩
      · exact ⟨_, _, .callWrong h⟩
    · have hc' : ∀ dst g sig args, i ≠ .call dst g sig args := fun dst g sig args h => hc ⟨dst, g, sig, args, h⟩
      cases hv : isVol i with
      | true =>
        cases h : a.vinstr FL (accReserved FL a stk) (fun x => !writableB gs FL a.heap x) f i with
        | none => exact ⟨_, _, .volWrong hv h⟩
        | some r => obtain ⟨ev, temps, f'⟩ := r; exact ⟨_, _, .vol hv h⟩
      | false =>
        cases hh : a.atomHit FL stk i with
        | true =>
          cases h : a.avinstr FL (accReserved FL a stk) (fun x => !writableB gs FL a.heap x) f i with
          | none => exact ⟨_, _, .atomVolWrong hh h⟩
          | some r => obtain ⟨ev, temps, f'⟩ := r; exact ⟨_, _, .atomVol hh h⟩
        | false =>
          cases h : a.instr FL (instrReserved FL a stk i) (fun x => !writableB gs FL a.heap x) f i with
          | none => exact ⟨_, _, .instrWrong hc' hv hh h⟩
          | some r => obtain ⟨temps, f'⟩ := r; exact ⟨_, _, .instr h⟩
  | [] =>
    match term with
    | .jump e =>
      cases h : a.edge FL e with
      | none => exact ⟨_, _, .jumpWrong h⟩
      | some r => obtain ⟨a', blk⟩ := r; exact ⟨_, _, .jump h⟩
    | .branch c t e =>
      cases hc : a.eval FL c with
      | none => exact ⟨_, _, .branchWrong (.inl hc)⟩
      | some v =>
        cases h : a.edge FL (if v ≠ 0 then t else e) with
        | none => exact ⟨_, _, .branchWrong (.inr ⟨v, hc, h⟩)⟩
        | some r => obtain ⟨a', blk⟩ := r; exact ⟨_, _, .branch hc h⟩
    | .ret v first =>
      by_cases hr : ∃ r, (v.map fun e => (a.eval FL e.2).map fun x => (⟨e.1, x⟩ : FVal)) = some <$> r ∧
          (r.map (·.1)) = a.fn.sig.ret ∧ ∀ c dst rest term stk', stk = .internal c dst rest term :: stk' →
            (setDst c.temps dst r).isSome
      · obtain ⟨r, h1, h2, h3⟩ := hr
        match stk with
        | .internal c dst rest term' :: stk' =>
          obtain ⟨temps, ht⟩ := Option.isSome_iff_exists.1 (h3 c dst rest term' stk' rfl)
          exact ⟨_, _, .retInternal h1 h2 (frameMem_refl _ _ _) ht⟩
        | [] => exact ⟨_, _, .retOut (fun _ _ _ _ _ h => by cases h) h1 h2 (frameMem_refl _ _ _) (fun _ _ _ => rfl)⟩
        | .pending .. :: _ => exact ⟨_, _, .retOut (fun _ _ _ _ _ h => by cases h) h1 h2 (frameMem_refl _ _ _) (fun _ _ _ => rfl)⟩
      · by_cases hm : ∃ t x, v = none ∧ a.fn.sig.ret = some t ∧ ∀ c dst rest term stk',
            stk = .internal c dst rest term :: stk' → (setDst c.temps dst (some ⟨t, x⟩)).isSome
        · obtain ⟨t, x, rfl, h1, h3⟩ := hm
          match stk with
          | .internal c dst rest term' :: stk' =>
            obtain ⟨temps, ht⟩ := Option.isSome_iff_exists.1 (h3 c dst rest term' stk' rfl)
            exact ⟨_, _, .retInternalMissing h1 (frameMem_refl _ _ _) ht⟩
          | [] => exact ⟨_, _, .retOutMissing (x := x) (fun _ _ _ _ _ h => by cases h) h1 (frameMem_refl _ _ _) (fun _ _ _ => rfl)⟩
          | .pending .. :: _ =>
            exact ⟨_, _, .retOutMissing (x := x) (fun _ _ _ _ _ h => by cases h) h1 (frameMem_refl _ _ _) (fun _ _ _ => rfl)⟩
        · exact ⟨_, _, .retWrong hr hm⟩
    | .trap => exact ⟨_, _, .trap⟩

/-! ### The simulation -/

/-- The backward simulation, given the step obligation. -/
def sim (hns : NoStuckCode gs) (hstep : StepSim gs E FL m₀) : BSim (flatLTS gs FL) (Cfg.lts gs E) where
  R := Rel gs E FL m₀
  final := by
    rintro i t s (hb | rfl | ⟨ta, hI⟩) hf
    · exact .inl hb
    · exact absurd hf id
    · exact .inr (rel_final hI.rel hf)
  ub := by
    rintro i t s (hb | rfl | ⟨ta, hI⟩) hu
    · exact hb
    · exact absurd hu id
    · have := (rel_good hI.rel).1
      cases t <;> first | exact absurd rfl this | exact hu.elim
  envBad := by
    rintro i t s (hb | rfl | ⟨ta, hI⟩) hu
    · exact hb
    · exact absurd hu id
    · have := (rel_good hI.rel).2.1
      cases t <;> first | exact absurd rfl this | exact hu.elim
  trap := by
    rintro i t ⟨s, log⟩ (hb | rfl | ⟨ta, hI⟩) ht
    · exact .inl hb
    · exact ht.elim
    · have hr := hI.rel
      cases t <;> try exact ht.elim
      cases s <;> first | exact hr.elim | exact .inr ⟨_, .refl _, trivial⟩
  progress := by
    rintro i t s (hb | rfl | ⟨ta, hI⟩) hnf
    · exact .inl hb
    · exact .inr (.inr (.inl trivial))
    · have hg := rel_good hI.rel
      cases t with
      | run a body term stk f =>
        -- No dynamic allocation and no return with a nonempty `first`
        -- (`NoStuckCode`), at which the flat machine is stuck.
        obtain ⟨c, log⟩ := s
        have hr := hI.rel
        have hc := hI.code
        cases c <;> try exact hr.elim
        obtain ⟨rfl, rfl, -, -, ha, -⟩ := hr
        obtain ⟨hins, hterm⟩ := hns _ _ _ _ hc.1
        refine .inr (.inr (.inr (.inr (run_progress a body term stk f (ha.fn ▸ hterm) (fun i rest hb => ?_)))))
        subst hb; exact hins i List.mem_cons_self
      | wait stk f sp h => exact .inr (.inr (.inr (.inr ⟨_, _, .exit (s := 0) (envResp_nil stk sp f h)⟩)))
      | trapped => exact .inr (.inr (.inr (.inl trivial)))
      | halted => exact absurd trivial hnf
      | fault => exact absurd rfl hg.2.2
      | wrong => exact absurd rfl hg.1
      | envWrong => exact absurd rfl hg.2.1
  step := by
    rintro i t ⟨s, log⟩ l t' (hb | rfl | ⟨ta, hI⟩) hst
    · exact .inl hb
    · cases hst
    · rcases hstep ta t s log l t' hI hst with hb | ⟨s', hr, hp⟩
      · exact .inl hb
      · exact .inr ⟨0, s', hr, .inl hp⟩

/-- The flat semantics refines the block semantics from states satisfying
the invariant, given the step obligation. -/
theorem refines_of_inv (hns : NoStuckCode gs) (hstep : StepSim gs E FL m₀) {ta : TA} {t : FState} {s : Cfg.State} {log : List Event}
    (h : Inv gs E FL m₀ ta t s log) : Refines (flatLTS gs FL) t (Cfg.lts gs E) (s, log) :=
  (sim hns hstep).refines (i := 0) (.inr (.inr ⟨ta, h⟩))

/-! ### The startup states -/

theorem init_inv {ta : TA} {f₀ : FMem} (hwf : FL.WF gs) (h : InitInv (genvOf gs) gs FL ta m₀ f₀) :
    Inv gs E FL m₀ ta (flatInit FL f₀) (.wait [] m₀) [] where
  reach := ⟨[], .refl _⟩
  rel := init_rel h
  geo := ⟨Nat.le_refl _, trivial⟩
  own b blk x hb hal hta := by
    have h1 := h.stack b blk x hb hal hta
    have := hwf.stackLo.1
    unfold OutStack
    exact .inl (by omega)
  fn := h.funcs
  code := trivial
  mapped := h.stackMapped
  heap :=
    ⟨fun b blk _ hb _ hown _ => absurd hown (h.notHeap b blk hb), fun b blk x hb _ _ _ hta i hi => by
      obtain ⟨s, hs, hsz⟩ := h.symSize b blk hb
      have hx := (h.sym s b hs).2
      rw [hta] at hx
      exact .inr ⟨s, blk.size, x, hsz, hx.symm, by omega, by omega⟩,
      fun b blk x hb hal ho hw _ hta i hi =>
        h.writableW b blk x hb hal ho hw hta i hi,
      fun b blk _ hb _ hown _ => absurd hown (h.notHeap b blk hb),
      fun b blk hb _ hown => absurd hown (h.notHeap b blk hb)⟩
  calls := rfl
  room := ⟨trivial, fun _ _ _ _ _ h => by cases h⟩
  va := trivial

/-- **`Bridge.correct`** (the statement; COMPILER-ARCH.md 3.3): the flat
semantics refines the block semantics from related startup states, for
a layout whose profile's address bound is within the C memory's
placement bound (`FL.prof.addrBound ≤ C.Mem.addrBound`: the layout's
addresses can be source blocks' addresses, `MemInv.placed`; x86-64's
profile has the C bound itself, and S1 makes the C bound per target,
docs/design/AARCH64.md, R6), in an environment whose image area covers the layout's memory of the units
and symbols (`ImageAreaOK`: the environment allocates outside the loaded
program), for units the bridge applies to (`ProgOk`), whose function
symbols are distinct (`FuncSymsUnique`) and whose allocations are fresh
(`FreshAllocs'`). -/
def Correct (gs : List Cfg.Unit) (E : EnvSpec) : Prop :=
  ∀ (FL : FlatLayout) (m₀ : Mem) (f₀ : FMem), FL.WF gs → FL.prof.addrBound ≤ Mem.addrBound →
    InitRel (genvOf gs) gs FL m₀ f₀ →
    ImageAreaOK gs E FL → ProgOk gs → FuncSymsUnique gs → FreshAllocs' gs E m₀ →
    Refines (flatLTS gs FL) (flatInit FL f₀) (Cfg.lts gs E) (.wait [] m₀, [])

/-- `Bridge.correct` from the step obligation. -/
theorem correct_of_stepSim
    (hstep : ∀ FL m₀, FL.WF gs → FL.prof.addrBound ≤ Mem.addrBound → ImageAreaOK gs E FL → ProgOk gs →
      FuncSymsUnique gs → FreshAllocs' gs E m₀ →
      StepSim gs E FL m₀) :
    Correct gs E := by
  intro FL m₀ f₀ hwf hab ⟨ta, hinit⟩ hA hok hnames hfresh
  exact refines_of_inv hok.static.noStuck (hstep FL m₀ hwf hab hA hok hnames hfresh) (init_inv hwf hinit)

end VerifiedCC.Bridge
