/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the MIT licence; see LICENSE.
-/

/-!
# Labelled transition systems, behaviours and refinement

The common vocabulary of every semantics in this repository (PLAN.md,
*The source semantics*, *Behaviours*): a program either terminates with a
finite trace, diverges with a finite or infinite trace, or reaches
undefined behaviour after some trace prefix. A target may also get stuck
(an unexpected stuck state, or a fault); the refinement theorems say when
that is allowed.

Infinite executions are functions from `Nat`, so no coinduction is needed.
-/

namespace VerifiedCC.Sem

/-- A labelled transition system. `none` labels are silent steps. -/
structure LTS (σ : Type) (ε : Type) where
  step : σ → Option ε → σ → Prop
  /-- Normal termination. -/
  final : σ → Prop
  /-- Undefined behaviour has been reached. -/
  ub : σ → Prop

variable {σ τ ε : Type}

/-- Finite executions, with the trace of their labels. -/
inductive Star (L : LTS σ ε) : σ → List ε → σ → Prop
  | refl (s : σ) : Star L s [] s
  | step {s s' s'' : σ} {l : Option ε} {tr : List ε} :
      L.step s l s' → Star L s' tr s'' → Star L s (l.toList ++ tr) s''

/-- Finite executions of at least one step. -/
inductive Plus (L : LTS σ ε) : σ → List ε → σ → Prop
  | step {s s' s'' : σ} {l : Option ε} {tr : List ε} :
      L.step s l s' → Star L s' tr s'' → Plus L s (l.toList ++ tr) s''

/-- An infinite execution starting at `s`. -/
structure InfExec (L : LTS σ ε) (s : σ) where
  st : Nat → σ
  lbl : Nat → Option ε
  start : st 0 = s
  steps : ∀ n, L.step (st n) (lbl n) (st (n + 1))

/-- The events of the first `k` steps of an infinite execution. -/
def InfExec.traceUpTo {L : LTS σ ε} {s : σ} (x : InfExec L s) (k : Nat) : List ε :=
  (List.range k).filterMap x.lbl

/-- The first `n` elements of an infinite trace. -/
def streamTake (tr : Nat → ε) (n : Nat) : List ε := (List.range n).map tr

/-- Observable behaviours. -/
inductive Beh (ε : Type) where
  /-- Normal termination after a finite trace. -/
  | term (tr : List ε)
  /-- Undefined behaviour after a finite trace. -/
  | ub (tr : List ε)
  /-- Stuck in a state that is neither final nor undefined behaviour. -/
  | stuck (tr : List ε)
  /-- Silent divergence after a finite trace. -/
  | diverge (tr : List ε)
  /-- Infinitely many events. -/
  | react (tr : Nat → ε)

/-- A state is stuck if it has no step and is neither final nor UB. -/
def LTS.Stuck (L : LTS σ ε) (s : σ) : Prop :=
  ¬ L.final s ∧ ¬ L.ub s ∧ ∀ l s', ¬ L.step s l s'

/-- `Behaves L s b`: some execution of `L` from `s` has behaviour `b`. -/
inductive Behaves (L : LTS σ ε) (s : σ) : Beh ε → Prop
  | term {tr s'} : Star L s tr s' → L.final s' → Behaves L s (.term tr)
  | ub {tr s'} : Star L s tr s' → L.ub s' → Behaves L s (.ub tr)
  | stuck {tr s'} : Star L s tr s' → L.Stuck s' → Behaves L s (.stuck tr)
  | diverge {tr s'} : Star L s tr s' → (x : InfExec L s') → (∀ n, x.lbl n = none) →
      Behaves L s (.diverge tr)
  | react {tr} : (x : InfExec L s) → (∀ n, ∃ k, x.traceUpTo k = streamTake tr n) →
      Behaves L s (.react tr)

/-- `tr` is a prefix of the trace of behaviour `b`. -/
def Beh.HasPrefix : Beh ε → List ε → Prop
  | .term t, p | .ub t, p | .stuck t, p | .diverge t, p => p <+: t
  | .react t, p => p = streamTake t p.length

/-- A target behaviour `bt` is permitted by a source behaviour `bs` if
they are equal, or `bs` reaches undefined behaviour after a prefix of
`bt`'s trace (PLAN.md, *The correctness theorems*, the version with
undefined behaviour). -/
def Beh.Improves (bt bs : Beh ε) : Prop :=
  bt = bs ∨ ∃ tr, bs = .ub tr ∧ bt.HasPrefix tr

/-- Behaviour refinement: every behaviour of `T` from `t` is permitted by
some behaviour of `S` from `s`. -/
def Refines (T : LTS τ ε) (t : τ) (S : LTS σ ε) (s : σ) : Prop :=
  ∀ bt, Behaves T t bt → ∃ bs, Behaves S s bs ∧ bt.Improves bs

/-- The source silently reaches undefined behaviour from `s`. -/
def SilentUB (S : LTS σ ε) (s : σ) : Prop :=
  ∃ s', Star S s [] s' ∧ S.ub s'

/-- A backward simulation from a target `T` to a source `S`, with a
`Nat` index that decreases when the target steps and the source stutters
(ruling out infinite target stuttering against a finite source
execution). At every related pair, the source may instead silently reach
undefined behaviour, after which the target is unconstrained. -/
structure BSim (T : LTS τ ε) (S : LTS σ ε) where
  R : Nat → τ → σ → Prop
  /-- Target termination is matched by source termination. -/
  final : ∀ {i t s}, R i t s → T.final t → SilentUB S s ∨ ∃ s', Star S s [] s' ∧ S.final s'
  /-- The target reaches UB only if the source silently does. -/
  ub : ∀ {i t s}, R i t s → T.ub t → SilentUB S s
  /-- The target gets stuck only if the source silently reaches UB, or
  silently gets stuck too. -/
  progress : ∀ {i t s}, R i t s → ¬ T.final t →
    SilentUB S s ∨ (∃ s', Star S s [] s' ∧ S.Stuck s') ∨ ∃ l t', T.step t l t'
  /-- Each target step is matched. -/
  step : ∀ {i t s l t'}, R i t s → T.step t l t' →
    SilentUB S s ∨ ∃ i' s', R i' t' s' ∧
      (Plus S s l.toList s' ∨ (Star S s l.toList s' ∧ i' < i))

end VerifiedCC.Sem

namespace VerifiedCC.Sem

variable {σ τ ε : Type} {T : LTS τ ε} {S : LTS σ ε}

/-- **The simulation theorem.** A backward simulation implies behaviour
refinement from every related pair of states. -/
theorem BSim.refines (sim : BSim T S) {i : Nat} {t : τ} {s : σ} (h : sim.R i t s) :
    Refines T t S s := by
  sorry

end VerifiedCC.Sem
