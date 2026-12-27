/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Correct

/-!
# The memory bridge: the step obligation, case by case

`StepSim` (`Bridge/Correct.lean`) split by the flat state and the code
it runs: the environment's steps (`WaitSim`), `alloc` and `free`
(`SlotSim`), instructions other than calls (`OpSim`), calls (`CallSim`)
and terminators (`TermSim`). Each is proved in its own file.

Owner: lane C.
-/

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg Sem

/-- The environment's steps. -/
def WaitSim (gs : List Cfg.Unit) (E : EnvSpec) (FL : FlatLayout) (m₀ : Mem) : Prop :=
  ∀ ta fstk f sp h s log l t', Inv gs E FL m₀ ta (.wait fstk f sp h) s log → FStep gs FL (.wait fstk f sp h) l t' →
    StepGoal gs E FL m₀ s log l t'

/-- `alloc` and `free`. -/
def SlotSim (gs : List Cfg.Unit) (E : EnvSpec) (FL : FlatLayout) (m₀ : Mem) : Prop :=
  ∀ ta a i body term fstk f s log l t', (∃ ss, i = Inst.alloc ss ∨ i = Inst.free ss) →
    Inv gs E FL m₀ ta (.run a (i :: body) term fstk f) s log → FStep gs FL (.run a (i :: body) term fstk f) l t' →
    StepGoal gs E FL m₀ s log l t'

/-- Dynamic allocations (`dynAlloc`, `alloca`): none in the code the
bridge covers until milestone 9's PR 4b (`ProgOk.static`). -/
def DynSim (gs : List Cfg.Unit) (E : EnvSpec) (FL : FlatLayout) (m₀ : Mem) : Prop :=
  ∀ ta a i body term fstk f s log l t', i.isDyn = true →
    Inv gs E FL m₀ ta (.run a (i :: body) term fstk f) s log → FStep gs FL (.run a (i :: body) term fstk f) l t' →
    StepGoal gs E FL m₀ s log l t'

/-- Instructions other than calls. -/
def OpSim (gs : List Cfg.Unit) (E : EnvSpec) (FL : FlatLayout) (m₀ : Mem) : Prop :=
  ∀ ta a i body term fstk f s log l t', isCall i = false →
    Inv gs E FL m₀ ta (.run a (.op i :: body) term fstk f) s log → FStep gs FL (.run a (.op i :: body) term fstk f) l t' →
    StepGoal gs E FL m₀ s log l t'

/-- Calls. -/
def CallSim (gs : List Cfg.Unit) (E : EnvSpec) (FL : FlatLayout) (m₀ : Mem) : Prop :=
  ∀ ta a dst g sig args body term fstk f s log l t',
    Inv gs E FL m₀ ta (.run a (.op (.call dst g sig args) :: body) term fstk f) s log →
    FStep gs FL (.run a (.op (.call dst g sig args) :: body) term fstk f) l t' → StepGoal gs E FL m₀ s log l t'

/-- Terminators: jumps, branches and returns. -/
def TermSim (gs : List Cfg.Unit) (E : EnvSpec) (FL : FlatLayout) (m₀ : Mem) : Prop :=
  ∀ ta a term fstk f s log l t', Inv gs E FL m₀ ta (.run a [] term fstk f) s log →
    FStep gs FL (.run a [] term fstk f) l t' → StepGoal gs E FL m₀ s log l t'

variable {gs : List Cfg.Unit} {E : EnvSpec} {FL : FlatLayout} {m₀ : Mem}

theorem stepSim_of_cases (hw : WaitSim gs E FL m₀) (hs : SlotSim gs E FL m₀) (hd : DynSim gs E FL m₀)
    (ho : OpSim gs E FL m₀) (hc : CallSim gs E FL m₀) (ht : TermSim gs E FL m₀) : StepSim gs E FL m₀ := by
  intro ta t s log l t' hI hst
  cases t with
  | wait fstk f sp h => exact hw ta fstk f sp h s log l t' hI hst
  | run a body term fstk f =>
    match body, hI, hst with
    | [], hI, hst => exact ht ta a term fstk f s log l t' hI hst
    | .alloc ss :: body, hI, hst => exact hs ta a _ body term fstk f s log l t' ⟨ss, .inl rfl⟩ hI hst
    | .free ss :: body, hI, hst => exact hs ta a _ body term fstk f s log l t' ⟨ss, .inr rfl⟩ hI hst
    | .dynAlloc .. :: body, hI, hst => exact hd ta a _ body term fstk f s log l t' rfl hI hst
    | .alloca .. :: body, hI, hst => exact hd ta a _ body term fstk f s log l t' rfl hI hst
    | .callMem .. :: body, hI, hst | .endFull :: body, hI, hst =>
      cases hst <;> simp_all [FAct.dynSize]
    | .op (.call dst g sig args) :: body, hI, hst => exact hc ta a dst g sig args body term fstk f s log l t' hI hst
    | .op i :: body, hI, hst =>
      by_cases hi : isCall i = false
      · exact ho ta a i body term fstk f s log l t' hi hI hst
      · cases i <;> simp [isCall] at hi
        exact hc ta a _ _ _ _ body term fstk f s log l t' hI hst
  | _ => cases hst

end VerifiedCC.Bridge
