/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.Lts

/-!
# Equal states up to temporaries

docs/design/OPT.md, section 2.3, *The relations*: the first relation
the passes' simulations use (`Opt.TEq`), for a target program (the
pass's output) and a source program (its input) on `Cfg.lts`.

A pass gives its **correspondence** (`Corr`): the function its output
has for each function of a unit (`fn`), which code points of the two
correspond (`pt`: the target's remaining instructions and terminator
against the source's), and which temporaries must agree at a source
point (`live`, for example the temporaries live there). Related states
then have:

* equal memories and equal traces;
* activations equal except for temporaries and code: the same unit,
  slot instances and live instances, the target's function the pass's
  output for the source's, the code at corresponding points, and the
  temporaries agreeing on every temporary `live` at the source's point
  (`RunRel`);
* suspended frames, internal or pending, related through corresponding
  continuations: once the same returned value is installed in each
  frame's destination, the two activations are related again
  (`SuspRel`). A pending external call keeps its callee's name, its
  arguments, its result type and its history. As the destinations
  receive the value, every other temporary the continuation needs must
  already agree, so a temporary live after the call other than either
  destination is related as at a running point (as the SSA proof's frame
  relation, `Proof/Ssa/Rel.lean`, and `Select.RS`);
* the final states equal.

Memory never differs, so every observation of it agrees. A pending
call's ordinary return (`Cfg.Step.extRet`) is a step only if its
operations are permitted (`Mem.EnvOps`), its result converts in the
resulting memory (`OfAbiRet`) and, when the innermost call recorded by
`activeCalls` waits on that call out, no live announcement meets
`[lo, sp)` after the operations (`RetBreach`); `StkRel.extRet` matches
it. In `Cfg`, a
contract sees memory only through the top-level caller's contract on an
empty stack, at two shared views, the one at the last handoff
(`Mem.lastView`) and the current one (`Cfg.ContractOK`, `Mem.sharedView`),
the current one of the memory after the event's operations for a call in (`.callIn`, on
its step and on its violation), and of the waiting memory for a return,
`exit` and `abort`; with a call pending, `Cfg` checks no contract of the library. The library's clauses
(`C.ExtPreOK`, `C.ContractOK`, at the shared view) are observations of
the C semantics, which the chain's other links relate to `Cfg`. Inline
assembly's precondition (`Mem.envView`) is the C semantics' alone: a
unit with assembly is refused at intake (`slice.asm`), so no link covers
it until an intake extension does. Callees and the environment's
steps read and change the memory itself. A relation that lets unshared
memory differ must keep both of the top-level contract's shared views equal (the one
at the last handoff and the current one) and
match the callees' and the environment's steps on the differing
memories; a pass that needs one introduces it in its PR. The lemmas here are those every simulation built on `TEq` uses: the
`final`, `ub`, `envBad` and `trap` predicates (progress, stuckness
included, is the simulation proof's) and the stack checks of the
environment's steps (`ContractOK`, `RetShape`, the pending and internal
frames on top) agree, and the identity correspondence relates each
state to itself.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg

/-- **A pass's correspondence** of functions, code points and
temporaries. -/
structure Corr where
  /-- The output's function for function `f` of unit `u`. -/
  fn : Nat → Func → Func
  /-- Target code `body'`, `term'` corresponds to source code `body`,
  `term` of the source function. -/
  pt : Func → List Inst → Term → List Inst → Term → Prop
  /-- The temporaries that must agree at a source point. -/
  live : Func → List Inst → Term → ATemp → Prop

/-- Running activations related at corresponding points. -/
structure RunRel (K : Corr) (a' : Act) (body' : List Inst) (term' : Term) (a : Act) (body : List Inst)
    (term : Term) : Prop where
  unit : a'.unit = a.unit
  slots : a'.slots = a.slots
  live : a'.live = a.live
  fn : a'.fn = K.fn a.unit a.fn
  pt : K.pt a.fn body' term' body term
  temps : ∀ x, K.live a.fn body term x → a'.temps x = a.temps x

/-- Suspended activations, with their destinations: related again once
the same value is installed in each. -/
def SuspRel (K : Corr) (a' : Act) (dst' : Option ATemp) (body' : List Inst) (term' : Term) (a : Act)
    (dst : Option ATemp) (body : List Inst) (term : Term) : Prop :=
  ∀ v, RunRel K (a'.setDst dst' v) body' term' (a.setDst dst v) body term

inductive FrRel (K : Corr) : Frame → Frame → Prop
  | internal {a' dst' body' term' a dst body term} : SuspRel K a' dst' body' term' a dst body term →
      FrRel K (.internal dst' body' term' a') (.internal dst body term a)
  | pending {f args hist rt a' dst' body' term' a dst body term} : SuspRel K a' dst' body' term' a dst body term →
      FrRel K (.pending f args hist rt dst' body' term' a') (.pending f args hist rt dst body term a)

inductive StkRel (K : Corr) : List Frame → List Frame → Prop
  | nil : StkRel K [] []
  | cons {f' f s' s} : FrRel K f' f → StkRel K s' s → StkRel K (f' :: s') (f :: s)

/-- States related up to temporaries, without their traces. -/
inductive SRel (K : Corr) : State → State → Prop
  | run {a' body' term' stk' a body term stk m} : RunRel K a' body' term' a body term → StkRel K stk' stk →
      SRel K (.run body' term' a' stk' m) (.run body term a stk m)
  | wait {stk' stk m} : StkRel K stk' stk → SRel K (.wait stk' m) (.wait stk m)
  | wrong : SRel K .wrong .wrong
  | envWrong : SRel K .envWrong .envWrong
  | halted : SRel K .halted .halted
  | trapped : SRel K .trapped .trapped
  | refused : SRel K .refused .refused

/-- **Equal states up to temporaries** (`Opt.TEq`): related states with
equal traces. -/
def TEq (K : Corr) (c' c : State × List C.Event) : Prop := SRel K c'.1 c.1 ∧ c'.2 = c.2

/-! ## The stacks -/

theorem StkRel.recordEv {K : Corr} {stk' stk : List Frame} (h : StkRel K stk' stk) (ev : C.Event) :
    StkRel K (Cfg.recordEv stk' ev) (Cfg.recordEv stk ev) := by
  induction h with
  | nil => exact .nil
  | cons hf hs ih =>
    cases hf with
    | internal h => exact .cons (.internal h) ih
    | pending h => exact .cons (.pending h) hs

theorem StkRel.contractOK {K : Corr} {E : C.EnvSpec} {log : List C.Event} {V : C.Mem}
    {stk' stk : List Frame} (h : StkRel K stk' stk) (ev : C.Event) :
    ContractOK E log V stk' ev ↔ ContractOK E log V stk ev := by
  cases h with
  | nil => exact Iff.rfl
  | cons hf _ => cases hf <;> exact Iff.rfl

theorem StkRel.notInternal {K : Corr} {stk' stk : List Frame} (h : StkRel K stk' stk) :
    (∀ dst body term a stk'', stk' ≠ .internal dst body term a :: stk'') ↔
      (∀ dst body term a stk'', stk ≠ .internal dst body term a :: stk'') := by
  cases h with
  | nil => simp
  | cons hf _ =>
    cases hf with
    | internal _ => exact ⟨fun h => (h _ _ _ _ _ rfl).elim, fun h => (h _ _ _ _ _ rfl).elim⟩
    | pending _ => simp

theorem StkRel.notPending {K : Corr} {stk' stk : List Frame} (h : StkRel K stk' stk) :
    (∀ f args hist rt dst body term a stk'', stk' ≠ .pending f args hist rt dst body term a :: stk'') ↔
      (∀ f args hist rt dst body term a stk'', stk ≠ .pending f args hist rt dst body term a :: stk'') := by
  cases h with
  | nil => simp
  | cons hf _ =>
    cases hf with
    | internal _ => simp
    | pending _ => exact ⟨fun h => (h _ _ _ _ _ _ _ _ _ rfl).elim, fun h => (h _ _ _ _ _ _ _ _ _ rfl).elim⟩

/-- A return's shape rule agrees on related stacks: a pending frame's
result type is the same on both. -/
theorem StkRel.retShape {K : Corr} {stk' stk : List Frame} (h : StkRel K stk' stk) (r : Option C.AbiVal) :
    RetShape stk' r ↔ RetShape stk r := by
  cases h with
  | nil => exact Iff.rfl
  | cons hf _ =>
    cases hf <;> rcases r with _ | ⟨_, _⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ <;> exact Iff.rfl

/-- **A pending call's return on related stacks**: the source's return,
its operations permitted and its result converted in the resulting
memory, is matched by the output's, with the same event, into related
running states (the suspended relation, at the converted value). -/
theorem StkRel.extRet {K : Corr} {R : InstrSem} {gs : List Cfg.Unit} {E : C.EnvSpec} {log : List C.Event}
    {f args hist rt dst body term a stk m r ops m₁ m₂ v} {stk' : List Frame}
    (h : StkRel K stk' (.pending f args hist rt dst body term a :: stk))
    (hops : m.EnvOps (E.area log) ops m₁) (habi : OfAbiRet m₁ rt r m₂ v) (hbr : ¬ C.RetBreach log m₁) :
    ∃ s', Step R gs E log (.wait stk' m) (some (.extRet r ops)) s' ∧
      SRel K s' (.run body term (a.setDst dst v) stk m₂.popView) := by
  cases h with
  | cons hf hs =>
    cases hf with
    | pending hp => exact ⟨_, .extRet hops habi hbr, .run (hp v) hs⟩

/-- A related stack is empty exactly when the other is. -/
theorem StkRel.nil_iff {K : Corr} {stk' stk : List Frame} (h : StkRel K stk' stk) : stk' = [] ↔ stk = [] := by
  cases h <;> simp

/-! ## The observations of related states agree -/

section
variable {K : Corr} {gs gs' : List Cfg.Unit} {E : C.EnvSpec} {c' c : State × List C.Event}

theorem TEq.final (h : TEq K c' c) : (Cfg.lts gs' E).final c' ↔ (Cfg.lts gs E).final c := by
  obtain ⟨s', l'⟩ := c'
  obtain ⟨s, l⟩ := c
  obtain ⟨hs, -⟩ := h
  simp only [Cfg.lts, ltsWith]
  cases hs with
  | wait hk => cases hk <;> simp
  | _ => simp

theorem TEq.ub (h : TEq K c' c) : (Cfg.lts gs' E).ub c' ↔ (Cfg.lts gs E).ub c := by
  obtain ⟨s', l'⟩ := c'
  obtain ⟨s, l⟩ := c
  obtain ⟨hs, -⟩ := h
  simp only [Cfg.lts, ltsWith]
  cases hs <;> simp

theorem TEq.envBad (h : TEq K c' c) : (Cfg.lts gs' E).envBad c' ↔ (Cfg.lts gs E).envBad c := by
  obtain ⟨s', l'⟩ := c'
  obtain ⟨s, l⟩ := c
  obtain ⟨hs, -⟩ := h
  simp only [Cfg.lts, ltsWith]
  cases hs <;> simp

theorem TEq.trap (h : TEq K c' c) : (Cfg.lts gs' E).trap c' ↔ (Cfg.lts gs E).trap c := by
  obtain ⟨s', l'⟩ := c'
  obtain ⟨s, l⟩ := c
  obtain ⟨hs, -⟩ := h
  simp only [Cfg.lts, ltsWith]
  cases hs <;> simp

/-- Related states have equal memories, where they have one. -/
theorem SRel.mem_run {a' body' term' stk' m' s} (h : SRel K (.run body' term' a' stk' m') s) :
    ∃ body term a stk, s = .run body term a stk m' := by
  cases h; exact ⟨_, _, _, _, rfl⟩

theorem SRel.mem_wait {stk' m' s} (h : SRel K (.wait stk' m') s) : ∃ stk, s = .wait stk m' := by
  cases h; exact ⟨_, rfl⟩

end

/-! ## The identity correspondence -/

/-- The correspondence of a pass that changes nothing: the same
function, the same code, every temporary. -/
def Corr.id : Corr where
  fn _ f := f
  pt _ body' term' body term := body' = body ∧ term' = term
  live _ _ _ _ := True

theorem RunRel.refl (a : Act) (body : List Inst) (term : Term) : RunRel Corr.id a body term a body term :=
  ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun _ _ => rfl⟩

theorem StkRel.refl : ∀ stk : List Frame, StkRel Corr.id stk stk
  | [] => .nil
  | .internal .. :: stk => .cons (.internal fun _ => RunRel.refl _ _ _) (StkRel.refl stk)
  | .pending .. :: stk => .cons (.pending fun _ => RunRel.refl _ _ _) (StkRel.refl stk)

/-- **Every state is equal to itself up to temporaries**, under the
identity correspondence. -/
theorem TEq.refl (c : State × List C.Event) : TEq Corr.id c c := by
  refine ⟨?_, rfl⟩
  obtain ⟨s, _⟩ := c
  cases s with
  | run body term a stk m => exact .run (RunRel.refl a body term) (StkRel.refl stk)
  | wait stk m => exact .wait (StkRel.refl stk)
  | wrong => exact .wrong
  | envWrong => exact .envWrong
  | halted => exact .halted
  | trapped => exact .trapped
  | refused => exact .refused

end VerifiedCC.Proof.Opt
