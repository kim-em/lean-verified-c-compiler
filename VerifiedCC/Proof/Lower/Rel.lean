/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Frame
import VerifiedCC.Proof.Lower.SimCtl
import VerifiedCC.Proof.CStep.SimCombined
import VerifiedCC.Proof.Progress.Pres
import VerifiedCC.Proof.Lower.Acts
import VerifiedCC.Proof.Lower.TInvStep

/-!
# The overall relation of `Lower.correct`

The backward simulation from the lowered units' `Lc.lts` to the C units'
`C.openLTS` relates an `Lc` state to a C state (`Rel`) when their trace
logs are equal and either C has already gone wrong (silently reaches
undefined behaviour or a contract violation of the environment,
`Sem.SilentBad`), or C silently reaches a state that matches (`MS`) and
satisfies the invariants (`Inv`). C may lag behind: it evaluates the
operands that have no lowered code by silent steps (`CatchUp.lean`).

`MS i t s` relates states of the same shape, the index `i` bounding the
`Lc` code still to run in the current activation (`meas`, which the
target's stuttering steps decrease):

* statements (`StR`): the C statement is lowered (`LowS`) to code that
  the `Lc` state runs (`cfg`), then the lowered C continuation (`LowK`);
  or the `Lc` code has already left the `block` around a loop's body
  that C has just ended (`StR.ahead`, after `loopWhile_skipBlock` and
  `continue_step`);
* full expressions: the expression match (`EMatch.cur`, a parameter: see
  `Frame.lean`) of the code still to run for the expression, its use and
  the C continuation;
* returns: the same value, of the function's lowered result type
  (`RetVal`), the same blocks to free;
* the environment in control; termination.

In each, the activations are related (`ActR`), the stacks (`StkR`), the
destinations of the `Lc` stack's calls fit their results (`DstChain`:
an internal caller's that of the activation above it; in the
environment's states, whatever that is, as no internal caller is on
top), and the memories are equal but for `extDefs` (`MemEq`). The trace logs are
equal (`Rel`), which the environment's contracts see. The invariants
(`Inv`): the C semantics' progress invariant (`Progress.SInv`, which
includes `MInv`), live objects of positive size (`ObjPos`), activations running definitions
of the units (`ActsOK`, `Acts.lean`), the typing facts of `Typed1` of
their code (`TInv`, `TInv.lean`), and the slot
declarations describing the functions' objects (`SlotsOK`, part of
`ActR`).

`Rel.step` turns a step lemma's result (`Matched`: C takes a step with
the target's label, to undefined behaviour, a contract violation, or a
matching state with the invariants) into the step clause of `Sem.BSim`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem

/-! ### Statements -/

/-- C at statement `s` with continuation `k`, `Lc` at `S` with
continuation `K`, both of a function lowered in context `X`. -/
inductive StR (X : SCtx) : Ast.Stmt → C.Cont → St → Lc.Cont → Prop
  /-- `S` in `K` runs the lowering of `s`, then the lowered `k`. -/
  | run {s k n S₀ n' L B S K} : LowS X s n S₀ n' → LowK X k L B → cfg S K = (flatS S₀ ++ L, B) → StR X s k S K
  /-- C has ended a loop's body; `Lc` has left the `block` around it. -/
  | ahead {k K₀ S K} : LowK X k [] (.block K₀) → cfg S K = ([], K₀) → StR X .null k S K

/-! ### States -/

/-- The memory of a C state. -/
def memOf : C.State → Option C.Mem
  | .stmt _ _ _ _ m | .expr _ _ _ _ _ m | .ret _ _ _ _ m | .wait _ m => some m
  | _ => none

/-- The invariants of the C states the relation relates. -/
structure Inv (ps : List Program) (s : C.State) : Prop where
  sinv : Progress.SInv (srcL ps) s
  pos : ∀ m, memOf s = some m → CStep.ObjPos m
  acts : ActsOK (srcL ps) s
  typed : TInv ps s

section
variable (EM : EMatch) (ps : List Program) (us : List Lc.Unit)

/-- **The match of states.** -/
inductive MS : Nat → Lc.State → C.State → Prop
  | stmt {i s k a stk m S K a' stk' m' P X} : ActR ps us P a a' →
      X.E = (funcCtx Target.x86_64_linux P a.body).E → StR X s k S K → meas S K ≤ i →
      StkR EM ps us stk stk' → DstChain a'.fn.sig.ret stk' → MemEq m m' → MS i (.stmt S K a' stk' m') (.stmt s k a stk m)
  | expr {i e c k a stk m S K a' stk' m' P X} : ActR ps us P a a' →
      X.E = (funcCtx Target.x86_64_linux P a.body).E → EM.cur X e c k a m (cfg S K).1 (cfg S K).2 a' →
      meas S K ≤ i →
      StkR EM ps us stk stk' → DstChain a'.fn.sig.ret stk' → MemEq m m' → MS i (.stmt S K a' stk' m') (.expr e c k a stk m)
  | ret {i v k a stk m K a' stk' m' P} : ActR ps us P a a' → k.scopes = K.scopes → RetVal a'.fn.sig.ret v →
      StkR EM ps us stk stk' → DstChain a'.fn.sig.ret stk' → MemEq m m' → MS i (.ret v K a' stk' m') (.ret v k a stk m)
  | wait {i stk m stk' m'} : StkR EM ps us stk stk' → (∀ rt, DstChain rt stk') → MemEq m m' →
      MS i (.wait stk' m') (.wait stk m)
  | halted {i} : MS i .halted .halted

/-- **The overall relation.** The trace logs are equal, and C has gone
wrong, or silently reaches a matching state with the invariants. -/
def Rel (E : C.EnvSpec) (i : Nat) (t : Lc.State × List C.Event) (s : C.State × List C.Event) : Prop :=
  t.2 = s.2 ∧ (SilentBad (C.openLTS (srcL ps) E) s ∨
    ∃ s₁, Star (C.openLTS (srcL ps) E) s [] (s₁, s.2) ∧ MS EM ps us i t.1 s₁ ∧ Inv ps s₁)

/-- What a step lemma gives for the target's step to `t'` with label
`l`, from a C state `s`: a C step with the same label, to undefined
behaviour, to a contract violation of the environment, or to a state
that matches `t'` and has the invariants. -/
def Matched (E : C.EnvSpec) (log : List C.Event) (s : C.State) (l : Option C.Event) (t' : Lc.State) : Prop :=
  ∃ s', C.Step (srcL ps) E log s l s' ∧ (s' = .wrong ∨ s' = .envWrong ∨ ∃ i', MS EM ps us i' t' s' ∧ Inv ps s')

end

variable {EM : EMatch} {ps : List Program} {us : List Lc.Unit} {E : C.EnvSpec}

/-- A state that has gone wrong is related to every target state. -/
theorem Rel.bad {i t} {s : C.State × List C.Event} (ht : t.2 = s.2) (h : SilentBad (C.openLTS (srcL ps) E) s) :
    Rel EM ps us E i t s := ⟨ht, .inl h⟩

theorem silentBad_wrong (log : List C.Event) : SilentBad (C.openLTS (srcL ps) E) (.wrong, log) :=
  ⟨_, .refl _, .inl trivial⟩

theorem silentBad_envWrong (log : List C.Event) : SilentBad (C.openLTS (srcL ps) E) (.envWrong, log) :=
  ⟨_, .refl _, .inr trivial⟩

/-- **From a step lemma to the simulation's step.** If every matching C
state with the invariants has a matched step for the target's step
`t ⟶ t'`, then the related states' step is matched as `Sem.BSim.step`
asks: C has gone wrong, or C takes at least one step, with the target's
label, to a related state. -/
theorem Rel.step {i : Nat} {t : Lc.State} {log : List C.Event} {s : C.State × List C.Event}
    {l : Option C.Event} {t' : Lc.State}
    (h : Rel EM ps us E i (t, log) s)
    (hm : ∀ s₁, MS EM ps us i t s₁ → Inv ps s₁ → Matched EM ps us E log s₁ l t') :
    SilentBad (C.openLTS (srcL ps) E) s ∨ ∃ i' s', Rel EM ps us E i' (t', log ++ l.toList) s' ∧
      (Plus (C.openLTS (srcL ps) E) s l.toList s' ∨ (Star (C.openLTS (srcL ps) E) s l.toList s' ∧ i' < i)) := by
  obtain ⟨hlog, hb | ⟨s₁, hs, hms, hinv⟩⟩ := h
  · exact .inl hb
  · obtain ⟨s₂, hst, hr⟩ := hm s₁ hms hinv
    dsimp only at hlog; subst hlog
    have hp : Plus (C.openLTS (srcL ps) E) s l.toList (s₂, s.2 ++ l.toList) := by
      have := hs.trans_plus (Plus.step (l := l) (s' := (s₂, s.2 ++ l.toList)) ⟨hst, rfl⟩ (.refl _))
      simpa using this
    rcases hr with rfl | rfl | ⟨i', hms', hinv'⟩
    · exact .inr ⟨i, _, ⟨rfl, .inl (silentBad_wrong _)⟩, .inl hp⟩
    · exact .inr ⟨i, _, ⟨rfl, .inl (silentBad_envWrong _)⟩, .inl hp⟩
    · exact .inr ⟨i', _, ⟨rfl, .inr ⟨s₂, .refl _, hms', hinv'⟩⟩, .inl hp⟩

/-- **Undefined behaviour of the target** is matched: no state of `Lc`
that matches is undefined, so C has gone wrong. -/
theorem Rel.ub {i : Nat} {t : Lc.State × List C.Event} {s : C.State × List C.Event}
    (h : Rel EM ps us E i t s) (hu : (Lc.lts us E).ub t) : SilentBad (C.openLTS (srcL ps) E) s := by
  obtain ⟨_, hb | ⟨s₁, _, hms, _⟩⟩ := h
  · exact hb
  · obtain ⟨t, log⟩ := t
    cases t <;> first | (dsimp only at hms; cases hms; done) | cases hu

/-- The same for the environment's contract violations. -/
theorem Rel.envBad {i : Nat} {t : Lc.State × List C.Event} {s : C.State × List C.Event}
    (h : Rel EM ps us E i t s) (hu : (Lc.lts us E).envBad t) : SilentBad (C.openLTS (srcL ps) E) s := by
  obtain ⟨_, hb | ⟨s₁, _, hms, _⟩⟩ := h
  · exact hb
  · obtain ⟨t, log⟩ := t
    cases t <;> first | (dsimp only at hms; cases hms; done) | cases hu

/-- **Termination of the target** is matched: by the environment with no
pending call (the stacks are related, so C's is empty too), or by a
terminated process. -/
theorem Rel.final {i : Nat} {t : Lc.State × List C.Event} {s : C.State × List C.Event}
    (h : Rel EM ps us E i t s) (hf : (Lc.lts us E).final t) :
    SilentBad (C.openLTS (srcL ps) E) s ∨ ∃ s', Star (C.openLTS (srcL ps) E) s [] s' ∧ (C.openLTS (srcL ps) E).final s' := by
  obtain ⟨_, hb | ⟨s₁, hs, hms, _⟩⟩ := h
  · exact .inl hb
  · obtain ⟨t, log⟩ := t
    refine .inr ⟨(s₁, s.2), hs, ?_⟩
    cases t with
    | wait stk' m' =>
      cases hms with
      | wait hstk _ =>
        cases stk' with
        | nil => cases hstk; trivial
        | cons => cases hf
    | halted => cases hms; trivial
    | _ => first | cases hf | cases hms

end VerifiedCC.Proof.Lower
