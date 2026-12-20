/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean.Elab.Tactic.Basic
import VerifiedCCSpec.C.CallSpec

/-!
# The top-level caller's contract and `CImplementsFrom` (#913)

`CImplementsFrom.topLevel_mono`: a binding proved in an environment `E`
holds in every environment `E'` with the same contracts of the external
functions and `asm` blocks and the same image area, whose top-level
caller's contract (`EnvSpec.topLevel`) permits no more than `E`'s.

The semantics reads `topLevel` in one place: `ContractOK` at the empty
stack, the environment's responses while nothing is pending. So:

* `step_of_tl`: a step in `E'` is a step in `E`, or a step to
  `.envWrong` (`Step.envBad`), which has no step. At the empty stack,
  `E'`'s `ContractOK` gives `E`'s, so every rule that asks for it
  transfers. `Step.envBad` is the one rule that can read it negated
  (`EnvViolation`): narrowing `topLevel` can add `envBad` steps where
  `EnvViolation`'s other conditions hold, the response's operations
  being admissible among them (a response whose operations disagree with
  memory has no step in either environment), and the lemma does not ask
  which `envBad` steps `E` has;
* `step_tl_of_ne`: a step in `E` from a state that is no waiting state
  with the empty stack is a step in `E'`: there the two `ContractOK`s
  agree. A waiting state with the empty stack is final (`openLTS`), so
  it is never stuck in either.

An execution in `E'` that does not end in `.envWrong` is therefore one
in `E` (`star_of_tl`, `InfExec.ofTl`), and a state of an execution of `E`
that is stuck in `E'` is stuck in `E`. Every field of `CallInTotal` and
`KeepsInv` transfers, and so do the entry premises (`ContractOK` of the
entry by `contractOK_of_tl`; of the fields of `EnvSpec`, `SymAddr` and
`CallAdmits` read only `imageArea`, and `EnvSpec.area` reads `imageArea`
and the trace).
-/

namespace VerifiedCC.Proof.CallSpec

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Sem

open Lean Elab Tactic in
/-- Apply the constructor of the inductive `ns` that has the name of the
current case (the tag `cases` gives it). -/
elab "apply_case_ctor " ns:ident : tactic => do
  let tag ← getMainTag
  let some last := tag.components.getLast? | throwError "apply_case_ctor: no case tag"
  evalTactic (← `(tactic| apply $(mkIdent (ns.getId ++ last))))

section

variable {L : Linked} {c : String → Contract} {a : AsmInfo → AsmContract} {i : Nat → Prop}
  {tl tl' : List Event → SharedView → Event → Prop}

/-- The environment with the external functions' contracts `c`, the
`asm` blocks' contracts `a`, the image area `i` and the top-level
caller's contract `tl`. -/
abbrev envWith (c : String → Contract) (a : AsmInfo → AsmContract) (i : Nat → Prop)
    (tl : List Event → SharedView → Event → Prop) : EnvSpec :=
  { contract := c, asm := a, imageArea := i, topLevel := tl }

/-- `CallStep` does not read the top-level caller's contract. -/
theorem callStep_tl {log : List Event} {e : RExpr} {ec : ExprCont} {k : Cont} {act : Act} {stk : List Frame}
    {m : Mem} {l : Option Event} {s : State} (h : CallStep L (envWith c a i tl) log e ec k act stk m l s) :
    CallStep L (envWith c a i tl') log e ec k act stk m l s := by
  cases h <;> apply_case_ctor CallStep <;> assumption

/-- At a nonempty stack, `ContractOK` does not read the top-level
caller's contract. -/
theorem contractOK_tl_of_ne {log : List Event} {m : Mem} {stk : List Frame} {ev : Event} (hne : stk ≠ []) :
    ContractOK L (envWith c a i tl) log m stk ev ↔ ContractOK L (envWith c a i tl') log m stk ev := by
  match stk, hne with
  | f :: _, _ => cases f <;> exact Iff.rfl

/-- `ContractOK` carries from the stricter top-level caller's contract
`tl'` to the more permissive `tl` (`ht`); at a nonempty stack the two
are the same check. -/
theorem contractOK_of_tl (ht : ∀ log V ev, tl' log V ev → tl log V ev) {log : List Event} {m : Mem}
    {stk : List Frame} {ev : Event} (h : ContractOK L (envWith c a i tl') log m stk ev) :
    ContractOK L (envWith c a i tl) log m stk ev := by
  match stk with
  | [] => exact ht _ _ _ h
  | f :: _ => cases f <;> exact h

/-- At a nonempty stack, `EnvViolation` does not read the top-level
caller's contract. -/
theorem envViolation_tl_of_ne {log : List Event} {stk : List Frame} {m : Mem} {ev : Event} (hne : stk ≠ [])
    (h : EnvViolation L (envWith c a i tl) log stk m ev) : EnvViolation L (envWith c a i tl') log stk m ev := by
  match stk, hne with
  | f :: _, _ => cases f <;> exact h

/-- **A step in `E'` is a step in `E`, or a violation in `E'`.** -/
theorem step_of_tl (ht : ∀ log V ev, tl' log V ev → tl log V ev) {log : List Event} {s : State}
    {l : Option Event} {s' : State} (h : Step L (envWith c a i tl') log s l s') :
    Step L (envWith c a i tl) log s l s' ∨ s' = .envWrong := by
  cases h
  case envBad => exact .inr rfl
  all_goals
    refine .inl ?_
    apply_case_ctor Step
  all_goals first
    | assumption
    | exact contractOK_of_tl ht ‹_›
    | exact callStep_tl ‹_›
    | exact fun ⟨l, s, h⟩ => ‹¬ ∃ _ _, _› ⟨l, s, callStep_tl h⟩

/-- **A step in `E` from a state that is no waiting state with the empty
stack is a step in `E'`.** -/
theorem step_tl_of_ne {log : List Event} {s : State} {l : Option Event} {s' : State}
    (hne : ∀ m, s ≠ .wait [] m) (h : Step L (envWith c a i tl) log s l s') :
    Step L (envWith c a i tl') log s l s' := by
  cases h
  all_goals apply_case_ctor Step
  all_goals first
    | assumption
    | exact (contractOK_tl_of_ne (fun h => hne _ (by subst h; rfl))).mp ‹_›
    | exact envViolation_tl_of_ne (fun h => hne _ (by subst h; rfl)) ‹_›
    | exact callStep_tl ‹_›
    | exact fun ⟨l, s, h⟩ => ‹¬ ∃ _ _, _› ⟨l, s, callStep_tl h⟩

theorem no_step_envWrong {E : EnvSpec} {log : List Event} {l : Option Event} {s' : State}
    (h : Step L E log .envWrong l s') : False := by
  cases h

/-- **An execution in `E'` that does not end in `.envWrong` is one in
`E`.** -/
theorem star_of_tl (ht : ∀ log V ev, tl' log V ev → tl log V ev) {x y : State × List Event} {t : List Event}
    (h : Star (openLTS L (envWith c a i tl')) x t y) (hy : y.1 ≠ .envWrong) :
    Star (openLTS L (envWith c a i tl)) x t y := by
  induction h with
  | refl => exact .refl _
  | @step x x' y l t hs _ ih =>
    refine .step ⟨?_, hs.2⟩ (ih hy)
    rcases step_of_tl ht hs.1 with h' | h'
    · exact h'
    · rename_i hrest
      cases hrest with
      | refl => exact absurd h' hy
      | step hs' _ =>
        have h₂ := hs'.1
        rw [h'] at h₂
        exact (no_step_envWrong h₂).elim

/-- **An infinite execution in `E'` is one in `E`**, with the same states
and labels: none reaches `.envWrong`, which has no step. -/
def InfExec.ofTl (ht : ∀ log V ev, tl' log V ev → tl log V ev) {x₀ : State × List Event}
    (x : InfExec (openLTS L (envWith c a i tl')) x₀) : InfExec (openLTS L (envWith c a i tl)) x₀ where
  st := x.st
  lbl := x.lbl
  start := x.start
  steps n := by
    refine ⟨?_, (x.steps n).2⟩
    rcases step_of_tl ht (x.steps n).1 with h | h
    · exact h
    · have h' := (x.steps (n + 1)).1
      rw [h] at h'
      exact (no_step_envWrong h').elim

/-- **A state stuck in `E'` is stuck in `E`**: a waiting state with the
empty stack is final in both, and from every other state a step in `E`
is one in `E'`. -/
theorem stuck_of_tl {x : State × List Event} (h : (openLTS L (envWith c a i tl')).Stuck x) :
    (openLTS L (envWith c a i tl)).Stuck x := by
  obtain ⟨hf, hu, hfa, he, htr, hs⟩ := h
  refine ⟨hf, hu, hfa, he, htr, fun l y hy => ?_⟩
  have hne : ∀ m, x.1 ≠ .wait [] m := by
    intro m hm
    apply hf
    show match x.1 with | .wait [] _ => True | .halted => True | _ => False
    rw [hm]
    trivial
  exact hs l y ⟨step_tl_of_ne hne hy.1, hy.2⟩

/-- A state with a step is not `.envWrong`. -/
theorem ne_envWrong_of_step {E : EnvSpec} {x y : State × List Event} {l : Option Event}
    (h : (openLTS L E).step x l y) : x.1 ≠ .envWrong := by
  intro hx
  have h' := h.1
  rw [hx] at h'
  exact no_step_envWrong h'

end

/-- **A binding proved for one top-level caller holds for one that
permits no more** (#913): with the same contracts of the external
functions and `asm` blocks and the same image area, if every response
`E'`'s top-level caller permits is one `E`'s permits, then
`CImplementsFrom L E Inv sym spec` gives `CImplementsFrom L E' Inv sym
spec`. -/
theorem _root_.VerifiedCC.C.CImplementsFrom.topLevel_mono {L : Linked} {E E' : EnvSpec} {Inv : Mem → Prop}
    {sym : Sym} {spec : CallSpec} (h : CImplementsFrom L E Inv sym spec) (hc : E'.contract = E.contract)
    (ha : E'.asm = E.asm) (hi : E'.imageArea = E.imageArea)
    (ht : ∀ log V ev, E'.topLevel log V ev → E.topLevel log V ev) : CImplementsFrom L E' Inv sym spec := by
  obtain ⟨c, a, i, tl⟩ := E
  obtain ⟨c', a', i', tl'⟩ := E'
  simp only at hc ha hi ht
  subst c' a' i'
  intro stk m log fa args ops lo top hs hm hinv hsym hok hpre hadm
  obtain ⟨tot, keep⟩ := h stk m log fa args ops lo top hs hm hinv hsym
    (hok.imp fun _ h => ⟨h.1, contractOK_of_tl ht h.2⟩) hpre hadm
  have hwait : ∀ {y : State × List Event} {stk' m'}, y.1 = .wait stk' m' → y.1 ≠ .envWrong := by
    intro y _ _ hy he
    rw [hy] at he
    cases he
  have hstep : ∀ {x y : State × List Event} {l : Option Event}, (openLTS L (envWith c a i tl')).step x l y →
      y.1 ≠ .envWrong → (openLTS L (envWith c a i tl)).step x l y := by
    intro x y l hxy hy
    rcases step_of_tl ht hxy.1 with h' | h'
    · exact ⟨h', hxy.2⟩
    · exact absurd h' hy
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro t c₀ l y hst hxy hin hub
    have hy : y.1 ≠ .envWrong := by
      intro he
      have hub' : match y.1 with | .wrong => True | _ => False := hub
      rw [he] at hub'
      exact hub'
    exact tot.safe t c₀ l y (star_of_tl ht hst (ne_envWrong_of_step hxy)) (hstep hxy hy) hin hub
  · intro t y hst hin hstk
    have hy : y.1 ≠ .envWrong := by
      intro he
      apply hstk.2.2.2.1
      show match y.1 with | .envWrong => True | _ => False
      rw [he]
      trivial
    exact tot.noStuck t y (star_of_tl ht hst hy) hin (stuck_of_tl hstk)
  · intro t r sn y stk' m' hst hd hy
    exact tot.ret t r sn y stk' m' (star_of_tl ht hst (hwait hy)) hd hy
  · intro t c₀ l y hst hxy hin hy
    have hy' : y.1 ≠ .envWrong := by rw [hy]; intro he; cases he
    exact tot.halt t c₀ l y (star_of_tl ht hst (ne_envWrong_of_step hxy)) (hstep hxy hy') hin hy
  · intro t c₀ l y hst hxy hin hy
    have hy' : y.1 ≠ .envWrong := by rw [hy]; intro he; cases he
    exact tot.trap t c₀ l y (star_of_tl ht hst (ne_envWrong_of_step hxy)) (hstep hxy hy') hin hy
  · intro c₁ hst x hin hprog
    have h₀ : c₁.1 ≠ .envWrong := by
      have := (x.steps 0)
      rw [x.start] at this
      exact ne_envWrong_of_step this
    exact tot.total c₁ (star_of_tl ht hst h₀) (InfExec.ofTl ht x) hin hprog
  · intro t ev y stk' m' hst hin hev hy
    exact keep.yield t ev y stk' m' (star_of_tl ht hst (hwait hy)) hin hev hy
  · intro t r sn y stk' m' hst hd hy
    exact keep.ret t r sn y stk' m' (star_of_tl ht hst (hwait hy)) hd hy

end VerifiedCC.Proof.CallSpec
