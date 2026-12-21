/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
# Labelled transition systems, behaviours and refinement

The common vocabulary of every semantics in this repository (PLAN.md,
*The source semantics*, *Behaviours*): a program either terminates with a
finite trace, diverges with a finite or infinite trace, or reaches
undefined behaviour after some trace prefix. An open unit's execution may
also end because its environment broke its contract (`Beh.envBad`, see
*Environment contracts*), and any execution by a trap (`Beh.trap`:
`__builtin_trap()`, which a target must match with a trap after the same
trace). A target may also get stuck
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
  /-- A permitted target fault, such as stack exhaustion witnessed at the
  guard page (PLAN.md, *Finite stack*). The C semantics has one, a
  resource limit: the units' refusal at a handover whose shared dead
  fragments cannot all be placed (`C.State.refused`). A source fault
  permits only a target fault (`Beh.Improves`). -/
  fault : σ → Prop := fun _ => False
  /-- Abnormal termination by a trap: `__builtin_trap()` in the source,
  the `ud2` it compiles to (`SIGILL`) in the target. Unlike a fault, a
  trap is an observable outcome that the source must have too. -/
  trap : σ → Prop := fun _ => False
  /-- The environment has broken its contract (see *Environment contracts*
  below). Only semantics of open units have such states. -/
  envBad : σ → Prop := fun _ => False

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
  /-- A permitted fault after a finite trace. -/
  | fault (tr : List ε)
  /-- Undefined behaviour after a finite trace. -/
  | ub (tr : List ε)
  /-- Abnormal termination by a trap after a finite trace. -/
  | trap (tr : List ε)
  /-- The environment broke its contract after a finite trace. -/
  | envBad (tr : List ε)
  /-- Stuck in a state that is neither final nor undefined behaviour. -/
  | stuck (tr : List ε)
  /-- Silent divergence after a finite trace. -/
  | diverge (tr : List ε)
  /-- Infinitely many events. -/
  | react (tr : Nat → ε)

/-- A state is stuck if it has no step and is neither final, UB, a fault,
an environment contract violation nor a trap. -/
def LTS.Stuck (L : LTS σ ε) (s : σ) : Prop :=
  ¬ L.final s ∧ ¬ L.ub s ∧ ¬ L.fault s ∧ ¬ L.envBad s ∧ ¬ L.trap s ∧ ∀ l s', ¬ L.step s l s'

/-- `Behaves L s b`: some execution of `L` from `s` has behaviour `b`. -/
inductive Behaves (L : LTS σ ε) (s : σ) : Beh ε → Prop
  | term {tr s'} : Star L s tr s' → L.final s' → Behaves L s (.term tr)
  | ub {tr s'} : Star L s tr s' → L.ub s' → Behaves L s (.ub tr)
  | envBad {tr s'} : Star L s tr s' → L.envBad s' → Behaves L s (.envBad tr)
  | fault {tr s'} : Star L s tr s' → L.fault s' → Behaves L s (.fault tr)
  | trap {tr s'} : Star L s tr s' → L.trap s' → Behaves L s (.trap tr)
  | stuck {tr s'} : Star L s tr s' → L.Stuck s' → Behaves L s (.stuck tr)
  | diverge {tr s'} : Star L s tr s' → (x : InfExec L s') → (∀ n, x.lbl n = none) →
      Behaves L s (.diverge tr)
  | react {tr} : (x : InfExec L s) → (∀ n, ∃ k, x.traceUpTo k = streamTake tr n) →
      Behaves L s (.react tr)

/-- `tr` is a prefix of the trace of behaviour `b`. -/
def Beh.HasPrefix : Beh ε → List ε → Prop
  | .term t, p | .fault t, p | .ub t, p | .trap t, p | .envBad t, p | .stuck t, p | .diverge t, p =>
    p <+: t
  | .react t, p => p = streamTake t p.length

/-! ### Environment contracts

An open unit's semantics quantifies over environments that keep their
contracts (PLAN.md, *The correctness theorems*: the statements are about
environments that satisfy the contracts). An environment step that breaks
its contract (reading or writing memory it may not, calling a function that
is not exported, with the wrong arity, ...) leads to an `envBad` state, and
the execution then has behaviour `Beh.envBad tr`. This is not undefined
behaviour of the program: for refinement it is treated like UB (the theorem
says nothing about what happens once the environment has broken its
contract, so any target behaviour extending `tr` is permitted), but it does
not count against safety (`Safe`), which says that no execution, with an
environment that keeps its contract, reaches UB. -/

/-- A target behaviour `bt` is permitted by a source behaviour `bs` if
they are equal, or `bs` reaches undefined behaviour, or an environment
contract violation, after a prefix of `bt`'s trace (PLAN.md, *The
correctness theorems*, the version with undefined behaviour). -/
def Beh.Improves (bt bs : Beh ε) : Prop :=
  bt = bs ∨ (∃ tr, (bs = .ub tr ∨ bs = .envBad tr) ∧ bt.HasPrefix tr) ∨
  -- A target fault is permitted after a trace the source can also produce.
  (∃ tr, bt = .fault tr ∧ bs.HasPrefix tr)

/-- Behaviour refinement: every behaviour of `T` from `t` is permitted by
some behaviour of `S` from `s`. -/
def Refines (T : LTS τ ε) (t : τ) (S : LTS σ ε) (s : σ) : Prop :=
  ∀ bt, Behaves T t bt → ∃ bs, Behaves S s bs ∧ bt.Improves bs

/-- Safety: no execution from `s` reaches undefined behaviour. Executions
in which the environment breaks its contract (`Beh.envBad`) do not count. -/
def Safe (S : LTS σ ε) (s : σ) : Prop := ∀ tr, ¬ Behaves S s (.ub tr)

/-- The source silently reaches undefined behaviour, or an environment
contract violation, from `s`. -/
def SilentBad (S : LTS σ ε) (s : σ) : Prop :=
  ∃ s', Star S s [] s' ∧ (S.ub s' ∨ S.envBad s')

/-- The source reaches undefined behaviour, or an environment contract
violation, after trace `tr`. -/
def BadAfter (S : LTS σ ε) (s : σ) (tr : List ε) : Prop :=
  Behaves S s (.ub tr) ∨ Behaves S s (.envBad tr)

/-- A backward simulation from a target `T` to a source `S`, with a
`Nat` index that decreases when the target steps and the source stutters
(ruling out infinite target stuttering against a finite source
execution). At every related pair, the source may instead silently reach
undefined behaviour or an environment contract violation, after which the
target is unconstrained. -/
structure BSim (T : LTS τ ε) (S : LTS σ ε) where
  R : Nat → τ → σ → Prop
  /-- Target termination is matched by source termination. -/
  final : ∀ {i t s}, R i t s → T.final t → SilentBad S s ∨ ∃ s', Star S s [] s' ∧ S.final s'
  /-- The target reaches UB only if the source silently does. -/
  ub : ∀ {i t s}, R i t s → T.ub t → SilentBad S s
  /-- Likewise for environment contract violations. -/
  envBad : ∀ {i t s}, R i t s → T.envBad t → SilentBad S s
  /-- A target trap is matched by a source trap. -/
  trap : ∀ {i t s}, R i t s → T.trap t → SilentBad S s ∨ ∃ s', Star S s [] s' ∧ S.trap s'
  /-- The target gets stuck only if the source silently reaches UB, or
  silently gets stuck too. -/
  progress : ∀ {i t s}, R i t s → ¬ T.final t →
    SilentBad S s ∨ (∃ s', Star S s [] s' ∧ S.Stuck s') ∨ T.fault t ∨ T.trap t ∨ ∃ l t', T.step t l t'
  /-- Each target step is matched. -/
  step : ∀ {i t s l t'}, R i t s → T.step t l t' →
    SilentBad S s ∨ ∃ i' s', R i' t' s' ∧
      (Plus S s l.toList s' ∨ (Star S s l.toList s' ∧ i' < i))

end VerifiedCC.Sem

/-! ## Execution lemmas and the simulation theorem -/

namespace VerifiedCC.Sem

variable {σ τ ε : Type}

theorem Star.trans {L : LTS σ ε} {a b c : σ} {t₁ t₂ : List ε}
    (h₁ : Star L a t₁ b) (h₂ : Star L b t₂ c) : Star L a (t₁ ++ t₂) c := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs _ ih => rw [List.append_assoc]; exact Star.step hs (ih h₂)

theorem Star.single {L : LTS σ ε} {a b : σ} {l : Option ε} (h : L.step a l b) :
    Star L a l.toList b := by
  simpa using Star.step h (Star.refl b)

theorem Plus.star {L : LTS σ ε} {a b : σ} {t : List ε} (h : Plus L a t b) : Star L a t b := by
  cases h with | step hs hr => exact Star.step hs hr

theorem Star.trans_plus {L : LTS σ ε} {a b c : σ} {t₁ t₂ : List ε}
    (h₁ : Star L a t₁ b) (h₂ : Plus L b t₂ c) : Plus L a (t₁ ++ t₂) c := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs _ ih => rw [List.append_assoc]; exact Plus.step hs (ih h₂).star

theorem InfExec.traceUpTo_zero {L : LTS σ ε} {s : σ} (x : InfExec L s) : x.traceUpTo 0 = [] := by
  simp [InfExec.traceUpTo]

theorem InfExec.traceUpTo_succ {L : LTS σ ε} {s : σ} (x : InfExec L s) (k : Nat) :
    x.traceUpTo (k + 1) = x.traceUpTo k ++ (x.lbl k).toList := by
  simp only [InfExec.traceUpTo, List.range_succ, List.filterMap_append]
  congr 1


theorem InfExec.traceUpTo_mono {L : LTS σ ε} {s : σ} (x : InfExec L s) {k n : Nat} (h : k ≤ n) :
    x.traceUpTo k <+: x.traceUpTo n := by
  induction n with
  | zero => cases Nat.le_zero.mp h; exact List.prefix_refl _
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [x.traceUpTo_succ]; exact (ih (by omega)).trans (List.prefix_append _ _)
    · exact List.prefix_refl _

theorem InfExec.length_traceUpTo_succ_le {L : LTS σ ε} {s : σ} (x : InfExec L s) (k : Nat) :
    (x.traceUpTo (k + 1)).length ≤ (x.traceUpTo k).length + 1 := by
  rw [x.traceUpTo_succ]; cases x.lbl k <;> simp

theorem streamTake_length (tr : Nat → ε) (n : Nat) : (streamTake tr n).length = n := by
  simp [streamTake]

theorem streamTake_prefix (tr : Nat → ε) {m n : Nat} (h : m ≤ n) :
    streamTake tr m <+: streamTake tr n := by
  induction n with
  | zero => cases Nat.le_zero.mp h; exact List.prefix_refl _
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · have : streamTake tr (n + 1) = streamTake tr n ++ [tr n] := by
        simp [streamTake, List.range_succ]
      rw [this]; exact (ih (by omega)).trans (List.prefix_append _ _)
    · exact List.prefix_refl _

theorem eq_streamTake_of_prefix {tr : Nat → ε} {p : List ε} {n : Nat} (h : p <+: streamTake tr n) :
    p = streamTake tr p.length := by
  have hl : p.length ≤ n := by simpa [streamTake_length] using h.length_le
  have h' := streamTake_prefix tr hl
  exact (List.prefix_of_prefix_length_le h h' (by simp [streamTake_length])).eq_of_length
    (by simp [streamTake_length])

/-- Finite executions with an explicit step count. -/
inductive StarN (L : LTS σ ε) : Nat → σ → List ε → σ → Prop
  | refl (s : σ) : StarN L 0 s [] s
  | step {n : Nat} {s s' s'' : σ} {l : Option ε} {tr : List ε} :
      L.step s l s' → StarN L n s' tr s'' → StarN L (n + 1) s (l.toList ++ tr) s''

theorem Plus.starN {L : LTS σ ε} {a b : σ} {t : List ε} (h : Plus L a t b) :
    ∃ n, StarN L (n + 1) a t b := by
  have key : ∀ {a b t}, Star L a t b → ∃ n, StarN L n a t b := by
    intro a b t h
    induction h with
    | refl s => exact ⟨0, .refl s⟩
    | step hs _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .step hs hn⟩
  cases h with
  | step hs hr => obtain ⟨n, hn⟩ := key hr; exact ⟨n, .step hs hn⟩

theorem StarN.zero_inv {L : LTS σ ε} {a b : σ} {t : List ε} (h : StarN L 0 a t b) :
    a = b ∧ t = [] := by
  cases h; exact ⟨rfl, rfl⟩

theorem StarN.succ_inv {L : LTS σ ε} {n : Nat} {a b : σ} {t : List ε} (h : StarN L (n + 1) a t b) :
    ∃ p : Option ε × σ × List ε,
      L.step a p.1 p.2.1 ∧ StarN L n p.2.1 p.2.2 b ∧ t = p.1.toList ++ p.2.2 := by
  cases h with | step hs hr => exact ⟨(_, _, _), hs, hr, rfl⟩

/-- `concatUpTo w n = w 0 ++ ⋯ ++ w (n - 1)`. -/
def concatUpTo (w : Nat → List ε) : Nat → List ε
  | 0 => []
  | n + 1 => concatUpTo w n ++ w n

namespace Flat

/-- A position inside a concatenation of finite executions: in segment `m`,
at state `u`, with `r + 1` steps and the events `rest` still to go. -/
structure Cfg (σ ε : Type) where
  m : Nat
  r : Nat
  u : σ
  rest : List ε

variable (L : LTS σ ε) (a : Nat → σ) (w : Nat → List ε) (rr : Nat → Nat)

/-- One step of the concatenated execution. -/
noncomputable def next (c : Cfg σ ε) : Option ε × Cfg σ ε :=
  open Classical in
  if h : ∃ p : Option ε × σ × List ε, L.step c.u p.1 p.2.1 ∧
      StarN L c.r p.2.1 p.2.2 (a (c.m + 1)) ∧ c.rest = p.1.toList ++ p.2.2 then
    if c.r = 0 then ((Classical.choose h).1, ⟨c.m + 1, rr (c.m + 1), a (c.m + 1), w (c.m + 1)⟩)
    else ((Classical.choose h).1, ⟨c.m, c.r - 1, (Classical.choose h).2.1, (Classical.choose h).2.2⟩)
  else (none, c)

noncomputable def cfg : Nat → Cfg σ ε
  | 0 => ⟨0, rr 0, a 0, w 0⟩
  | k + 1 => (next L a w rr (cfg k)).2

def Inv (c : Cfg σ ε) : Prop := StarN L (c.r + 1) c.u c.rest (a (c.m + 1))

variable {L a w rr}

theorem next_spec (hrr : ∀ m, StarN L (rr m + 1) (a m) (w m) (a (m + 1)))
    (c : Cfg σ ε) (hc : Inv L a c) :
    L.step c.u (next L a w rr c).1 (next L a w rr c).2.u ∧ Inv L a (next L a w rr c).2 ∧
    (c.r = 0 → (next L a w rr c).2.m = c.m + 1 ∧ (next L a w rr c).2.rest = w (c.m + 1) ∧
      c.rest = (next L a w rr c).1.toList) ∧
    (c.r ≠ 0 → (next L a w rr c).2.m = c.m ∧ (next L a w rr c).2.r = c.r - 1 ∧
      c.rest = (next L a w rr c).1.toList ++ (next L a w rr c).2.rest) := by
  unfold next
  split
  next h =>
    have hs := Classical.choose_spec h
    generalize Classical.choose h = p at hs
    obtain ⟨h1, h2, h3⟩ := hs
    split
    next hr =>
      rw [hr] at h2
      obtain ⟨hu, hrest⟩ := h2.zero_inv
      exact ⟨hu ▸ h1, hrr _, fun _ => ⟨rfl, rfl, by simp [h3, hrest]⟩, fun h => absurd hr h⟩
    next hr =>
      refine ⟨h1, ?_, fun h => absurd h hr, fun _ => ⟨rfl, rfl, h3⟩⟩
      show StarN L (c.r - 1 + 1) _ _ _
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hr)]; exact h2
  next h => exact absurd (StarN.succ_inv hc) h

theorem cfg_inv (hrr : ∀ m, StarN L (rr m + 1) (a m) (w m) (a (m + 1))) :
    ∀ k, Inv L a (cfg L a w rr k)
  | 0 => hrr 0
  | k + 1 => (next_spec hrr _ (cfg_inv hrr k)).2.1

/-- The concatenated infinite execution. -/
noncomputable def exec (hrr : ∀ m, StarN L (rr m + 1) (a m) (w m) (a (m + 1))) :
    InfExec L (a 0) where
  st k := (cfg L a w rr k).u
  lbl k := (next L a w rr (cfg L a w rr k)).1
  start := rfl
  steps k := (next_spec hrr _ (cfg_inv hrr k)).1

end Flat
namespace Flat
variable {L : LTS σ ε} {a : Nat → σ} {w : Nat → List ε} {rr : Nat → Nat}

theorem exec_trace (hrr : ∀ m, StarN L (rr m + 1) (a m) (w m) (a (m + 1))) (k : Nat) :
    (exec hrr).traceUpTo k ++ (cfg L a w rr k).rest = concatUpTo w ((cfg L a w rr k).m + 1) := by
  induction k with
  | zero => simp [InfExec.traceUpTo_zero, cfg, concatUpTo]
  | succ k ih =>
    obtain ⟨-, -, h0, h1⟩ := next_spec hrr _ (cfg_inv hrr k)
    rw [InfExec.traceUpTo_succ]
    show _ ++ (next L a w rr (cfg L a w rr k)).1.toList ++ (next L a w rr (cfg L a w rr k)).2.rest =
      concatUpTo w ((next L a w rr (cfg L a w rr k)).2.m + 1)
    by_cases hr : (cfg L a w rr k).r = 0
    · obtain ⟨hm, hrest, hl⟩ := h0 hr
      rw [hm, hrest, ← hl, ih]; rfl
    · obtain ⟨hm, -, hl⟩ := h1 hr
      rw [hm, List.append_assoc, ← hl, ih]

theorem cfg_advance (hrr : ∀ m, StarN L (rr m + 1) (a m) (w m) (a (m + 1))) :
    ∀ r k, (cfg L a w rr k).r = r →
      ∃ k', (cfg L a w rr k').m = (cfg L a w rr k).m + 1 ∧
        (cfg L a w rr k').rest = w ((cfg L a w rr k).m + 1) := by
  intro r
  induction r with
  | zero =>
    intro k hr
    obtain ⟨hm, hrest, -⟩ := (next_spec hrr _ (cfg_inv hrr k)).2.2.1 hr
    exact ⟨k + 1, hm, hrest⟩
  | succ r ih =>
    intro k hr
    obtain ⟨hm, hr', -⟩ := (next_spec hrr _ (cfg_inv hrr k)).2.2.2 (by omega)
    obtain ⟨k', h1, h2⟩ := ih (k + 1) (by show (next L a w rr _).2.r = r; omega)
    have : (cfg L a w rr (k + 1)).m = (cfg L a w rr k).m := hm
    exact ⟨k', by rw [h1, this], by rw [h2, this]⟩

theorem cfg_reach (hrr : ∀ m, StarN L (rr m + 1) (a m) (w m) (a (m + 1))) :
    ∀ M, ∃ k, (cfg L a w rr k).m = M ∧ (cfg L a w rr k).rest = w M
  | 0 => ⟨0, rfl, rfl⟩
  | M + 1 => by
    obtain ⟨k, hm, -⟩ := cfg_reach hrr M
    obtain ⟨k', h1, h2⟩ := cfg_advance hrr _ k rfl
    exact ⟨k', by rw [h1, hm], by rw [h2, hm]⟩

end Flat

/-- Infinitely many `Plus` segments concatenate to an infinite execution. -/
theorem InfExec.flatten {L : LTS σ ε} {s₀ : σ} (a : Nat → σ) (w : Nat → List ε) (h₀ : a 0 = s₀)
    (h : ∀ n, Plus L (a n) (w n) (a (n + 1))) :
    ∃ y : InfExec L s₀, (∀ M, ∃ k, y.traceUpTo k = concatUpTo w M) ∧
      (∀ k, ∃ M, y.traceUpTo k <+: concatUpTo w M) := by
  have hrr : ∀ m, StarN L (Classical.choose (h m).starN + 1) (a m) (w m) (a (m + 1)) :=
    fun m => Classical.choose_spec (h m).starN
  subst h₀
  refine ⟨Flat.exec hrr, fun M => ?_, fun k => ⟨_, _, Flat.exec_trace hrr k⟩⟩
  obtain ⟨k, hm, hrest⟩ := Flat.cfg_reach hrr M
  refine ⟨k, List.append_cancel_right (bs := w M) ?_⟩
  have := Flat.exec_trace hrr k
  rw [hm, hrest] at this
  rw [this, concatUpTo]

theorem InfExec.length_traceUpTo_le {L : LTS σ ε} {s : σ} (x : InfExec L s) (k : Nat) :
    (x.traceUpTo k).length ≤ k := by
  induction k with
  | zero => simp [x.traceUpTo_zero]
  | succ k ih => have := x.length_traceUpTo_succ_le k; omega

/-- Traces grow by at most one event per step, so every length up to the
current one is attained. -/
theorem InfExec.exists_traceUpTo_length {L : LTS σ ε} {s : σ} (x : InfExec L s) {N : Nat} :
    ∀ {k}, N ≤ (x.traceUpTo k).length →
      ∃ k', (x.traceUpTo k').length = N ∧ x.traceUpTo k' <+: x.traceUpTo k := by
  intro k
  induction k with
  | zero => intro h; simp [x.traceUpTo_zero] at h; subst h; exact ⟨0, by simp [x.traceUpTo_zero], List.prefix_refl _⟩
  | succ k ih =>
    intro h
    by_cases hN : N ≤ (x.traceUpTo k).length
    · obtain ⟨k', h1, h2⟩ := ih hN
      exact ⟨k', h1, h2.trans (x.traceUpTo_mono (Nat.le_succ k))⟩
    · have := x.length_traceUpTo_succ_le k
      have hmono := (x.traceUpTo_mono (Nat.le_succ k)).length_le
      exact ⟨k + 1, by omega, List.prefix_refl _⟩

theorem InfExec.traceUpTo_silent {L : LTS σ ε} {s : σ} (x : InfExec L s) (hx : ∀ n, x.lbl n = none) :
    ∀ k, x.traceUpTo k = []
  | 0 => x.traceUpTo_zero
  | k + 1 => by rw [x.traceUpTo_succ, traceUpTo_silent x hx k, hx k]; rfl

theorem concatUpTo_nil (M : Nat) : concatUpTo (fun _ => ([] : List ε)) M = [] := by
  induction M with
  | zero => rfl
  | succ M ih => simp [concatUpTo, ih]

/-- **Infinite silent runs from a silent cycle.** If every state satisfying
`P` reaches another state satisfying `P` by at least one silent step, an
execution from a state satisfying `P` runs forever without an event. -/
theorem InfExec.of_silent_cycle {L : LTS σ ε} (P : σ → Prop)
    (h : ∀ s, P s → ∃ s', Plus L s [] s' ∧ P s') {s : σ} (hs : P s) :
    ∃ x : InfExec L s, ∀ n, x.lbl n = none := by
  have h' : ∀ c : {s // P s}, ∃ c' : {s // P s}, Plus L c.1 [] c'.1 :=
    fun c => let ⟨s', h1, h2⟩ := h c.1 c.2; ⟨⟨s', h2⟩, h1⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice h'
  let a : Nat → {s // P s} := fun n => Nat.rec ⟨s, hs⟩ (fun _ c => g c) n
  obtain ⟨y, -, hy⟩ := InfExec.flatten (L := L) (fun n => (a n).1) (fun _ => []) rfl (fun n => hg (a n))
  refine ⟨y, fun n => ?_⟩
  obtain ⟨M, hM⟩ := hy (n + 1)
  rw [concatUpTo_nil, List.prefix_nil, y.traceUpTo_succ, List.append_eq_nil_iff] at hM
  cases hl : y.lbl n with
  | none => rfl
  | some e => rw [hl] at hM; simp at hM

/-- **Divergence from a silent cycle.** A run with trace `tr` to a state
satisfying `P`, from which every state satisfying `P` reaches another by at
least one silent step, gives the behaviour `.diverge tr`. -/
theorem Behaves.diverge_of_cycle {L : LTS σ ε} {s s' : σ} {tr : List ε} (hst : Star L s tr s')
    (P : σ → Prop) (hs' : P s') (h : ∀ s, P s → ∃ s'', Plus L s [] s'' ∧ P s'') :
    Behaves L s (.diverge tr) :=
  let ⟨x, hx⟩ := InfExec.of_silent_cycle P h hs'
  .diverge hst x hx

/-- The infinite trace that is `tr` followed by `e :: w` repeated forever.
The cycle is given as `e :: w` so that it is not empty. -/
def cycleStream (tr : List ε) (e : ε) (w : List ε) (n : Nat) : ε :=
  if h : n < tr.length then tr[n] else (e :: w)[(n - tr.length) % (w.length + 1)]'(Nat.mod_lt _ (Nat.succ_pos _))

/-- The first `tr.length + M * (w.length + 1)` events of `cycleStream tr e
w` are `tr` and `M` copies of `e :: w`. -/
theorem streamTake_cycleStream (tr : List ε) (e : ε) (w : List ε) :
    ∀ M, streamTake (cycleStream tr e w) (tr.length + M * (w.length + 1)) =
      tr ++ concatUpTo (fun _ => e :: w) M
  | 0 => by
    refine List.ext_getElem (by simp [streamTake_length, concatUpTo]) fun i h₁ h₂ => ?_
    have hi : i < tr.length := by simpa [streamTake_length] using h₁
    simp [streamTake, cycleStream, hi, concatUpTo]
  | M + 1 => by
    have hsplit : tr.length + (M + 1) * (w.length + 1) = (tr.length + M * (w.length + 1)) + (w.length + 1) := by
      rw [Nat.succ_mul]; omega
    have hrest : (List.range (w.length + 1)).map
        (fun j => cycleStream tr e w (tr.length + M * (w.length + 1) + j)) = e :: w := by
      refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
      have hj : j < w.length + 1 := by simpa using h₁
      have hmod : (tr.length + M * (w.length + 1) + j - tr.length) % (w.length + 1) = j := by
        rw [show tr.length + M * (w.length + 1) + j - tr.length = j + M * (w.length + 1) by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      have hlt : ¬ (tr.length + M * (w.length + 1) + j < tr.length) := by omega
      simp only [List.getElem_map, List.getElem_range, cycleStream, hlt, ↓reduceDIte, hmod]
    rw [hsplit, streamTake, List.range_add, List.map_append, List.map_map]
    rw [show (List.range (tr.length + M * (w.length + 1))).map (cycleStream tr e w) =
      streamTake (cycleStream tr e w) (tr.length + M * (w.length + 1)) from rfl,
      streamTake_cycleStream tr e w M]
    rw [show (cycleStream tr e w ∘ fun x => tr.length + M * (w.length + 1) + x) =
      fun j => cycleStream tr e w (tr.length + M * (w.length + 1) + j) from rfl, hrest]
    simp [concatUpTo]

/-- **Infinitely many events from a cycle.** A run with trace `tr` to a
state satisfying `P`, from which every state satisfying `P` reaches another
by a run with trace `e :: w`, gives the behaviour `.react` of the stream
`tr`, then `e :: w` forever (`cycleStream tr e w`). -/
theorem Behaves.react_of_cycle {L : LTS σ ε} {s s' : σ} {tr : List ε} (hst : Star L s tr s')
    (P : σ → Prop) (hs' : P s') (e : ε) (w : List ε)
    (h : ∀ s, P s → ∃ s'', Plus L s (e :: w) s'' ∧ P s'') :
    Behaves L s (.react (cycleStream tr e w)) := by
  have h' : ∀ c : {s // P s}, ∃ c' : {s // P s}, Plus L c.1 (e :: w) c'.1 :=
    fun c => let ⟨s'', h1, h2⟩ := h c.1 c.2; ⟨⟨s'', h2⟩, h1⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice h'
  -- The states after each cycle.
  let b : Nat → {s // P s} := fun n => Nat.rec (g ⟨s', hs'⟩) (fun _ c => g c) n
  let a : Nat → σ := fun n => Nat.casesOn n s fun n => (b n).1
  let W : Nat → List ε := fun n => Nat.casesOn n (tr ++ e :: w) fun _ => e :: w
  obtain ⟨y, hy, -⟩ := InfExec.flatten (L := L) a W rfl (by
    intro n
    cases n with
    | zero => exact Star.trans_plus hst (hg ⟨s', hs'⟩)
    | succ n => exact hg (b n))
  have hW : ∀ M, concatUpTo W (M + 1) = tr ++ concatUpTo (fun _ => e :: w) (M + 1) := by
    intro M
    induction M with
    | zero => rfl
    | succ M ih =>
      show concatUpTo W (M + 1) ++ W (M + 1) = tr ++ (concatUpTo (fun _ => e :: w) (M + 1) ++ e :: w)
      rw [ih, List.append_assoc]
  refine Behaves.react y fun n => ?_
  obtain ⟨k, hk⟩ := hy (n + 1)
  rw [hW, ← streamTake_cycleStream] at hk
  have hn : n ≤ (y.traceUpTo k).length := by
    have : n ≤ n * (w.length + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos w.length)
    rw [hk, streamTake_length, Nat.succ_mul]; omega
  obtain ⟨k', hlen, hpre⟩ := y.exists_traceUpTo_length hn
  rw [hk] at hpre
  exact ⟨k', by rw [eq_streamTake_of_prefix hpre, hlen]⟩

theorem BadAfter.of_silentBad {S : LTS σ ε} {s v : σ} {tr : List ε} (h : Star S s tr v)
    (hu : SilentBad S v) : BadAfter S s tr := by
  obtain ⟨v', h', hv | hv⟩ := hu
  · exact Or.inl (by simpa using Behaves.ub (h.trans h') hv)
  · exact Or.inr (by simpa using Behaves.envBad (h.trans h') hv)

theorem BadAfter.prepend {S : LTS σ ε} {s s₁ : σ} {t p : List ε} (h : Star S s t s₁)
    (hb : BadAfter S s₁ p) : BadAfter S s (t ++ p) := by
  rcases hb with hb | hb
  · cases hb with | ub hstar hub => exact Or.inl (Behaves.ub (h.trans hstar) hub)
  · cases hb with | envBad hstar hub => exact Or.inr (Behaves.envBad (h.trans hstar) hub)

/-- A source that goes wrong after a prefix of `bt`'s trace permits `bt`. -/
theorem BadAfter.improves {S : LTS σ ε} {s : σ} {p : List ε} {bt : Beh ε} (h : BadAfter S s p)
    (hp : bt.HasPrefix p) : ∃ bs, Behaves S s bs ∧ bt.Improves bs := by
  rcases h with h | h
  · exact ⟨_, h, Or.inr (Or.inl ⟨p, Or.inl rfl, hp⟩)⟩
  · exact ⟨_, h, Or.inr (Or.inl ⟨p, Or.inr rfl, hp⟩)⟩

variable {T : LTS τ ε} {S : LTS σ ε}

/-- Finite target executions are matched, unless the source reaches UB
(or an environment contract violation) after a prefix of the target trace. -/
theorem BSim.star (sim : BSim T S) {i : Nat} {t t' : τ} {s : σ} {tr : List ε}
    (h : sim.R i t s) (ht : Star T t tr t') :
    (∃ p, p <+: tr ∧ BadAfter S s p) ∨ ∃ i' s', sim.R i' t' s' ∧ Star S s tr s' := by
  induction ht generalizing i s with
  | refl => exact Or.inr ⟨i, s, h, .refl s⟩
  | @step t₁ t₂ t₃ l tr hs _ ih =>
    rcases sim.step h hs with hu | ⟨i₁, s₁, h₁, hst⟩
    · exact Or.inl ⟨[], List.nil_prefix, BadAfter.of_silentBad (.refl s) hu⟩
    have hst : Star S s l.toList s₁ := hst.elim Plus.star And.left
    rcases ih h₁ with ⟨p, hp, hb⟩ | ⟨i', s', h', hs'⟩
    · exact Or.inl ⟨l.toList ++ p, List.prefix_append_right_inj _ |>.mpr hp, hb.prepend hst⟩
    · exact Or.inr ⟨i', s', h', hst.trans hs'⟩

/-- From any related pair along an infinite target execution, the source
eventually makes a `Plus` step (or silently reaches UB). -/
theorem BSim.eventually_plus (sim : BSim T S) {t : τ} (x : InfExec T t) :
    ∀ j n v, sim.R j (x.st n) v →
      (∃ m seg v'', x.traceUpTo m = x.traceUpTo n ++ seg ∧ Star S v seg v'' ∧ SilentBad S v'') ∨
      ∃ m seg j' v', n < m ∧ x.traceUpTo m = x.traceUpTo n ++ seg ∧ sim.R j' (x.st m) v' ∧
        Plus S v seg v' := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
  intro n v h
  rcases sim.step h (x.steps n) with hu | ⟨i', s', h', hp | ⟨hst, hlt⟩⟩
  · exact Or.inl ⟨n, [], v, by simp, .refl v, hu⟩
  · exact Or.inr ⟨n + 1, _, i', s', by omega, x.traceUpTo_succ n, h', hp⟩
  · rcases ih i' hlt (n + 1) s' h' with ⟨m, seg, v'', ht, hs, hu⟩ | ⟨m, seg, j', v', hnm, ht, hR, hp⟩
    · exact Or.inl ⟨m, _, v'', by rw [ht, x.traceUpTo_succ, List.append_assoc], hst.trans hs, hu⟩
    · exact Or.inr ⟨m, _, j', v', by omega, by rw [ht, x.traceUpTo_succ, List.append_assoc], hR,
        hst.trans_plus hp⟩

/-- Infinite target executions are matched by infinite source executions
with the same trace, unless the source reaches UB after a prefix of it. -/
theorem BSim.inf (sim : BSim T S) {i : Nat} {t : τ} {s : σ} (h : sim.R i t s) (x : InfExec T t) :
    (∃ m, BadAfter S s (x.traceUpTo m)) ∨
    ∃ y : InfExec S s, (∀ k, ∃ n, y.traceUpTo k <+: x.traceUpTo n) ∧
      (∀ N, ∃ k n, N ≤ n ∧ y.traceUpTo k = x.traceUpTo n) := by
  by_cases hA : ∃ m v'', Star S s (x.traceUpTo m) v'' ∧ SilentBad S v''
  · obtain ⟨m, v'', hs, hu⟩ := hA
    exact Or.inl ⟨m, BadAfter.of_silentBad hs hu⟩
  refine Or.inr ?_
  -- Checkpoints `(n, j, v)`: target position, index, source state.
  let Good : Nat × Nat × σ → Prop := fun c =>
    sim.R c.2.1 (x.st c.1) c.2.2 ∧ Star S s (x.traceUpTo c.1) c.2.2
  let Next : Nat × Nat × σ → (Nat × Nat × σ) × List ε → Prop := fun c q =>
    c.1 < q.1.1 ∧ x.traceUpTo q.1.1 = x.traceUpTo c.1 ++ q.2 ∧
      sim.R q.1.2.1 (x.st q.1.1) q.1.2.2 ∧ Plus S c.2.2 q.2 q.1.2.2
  have hnext : ∀ c, ∃ q, Good c → Next c q := by
    rintro ⟨n, j, v⟩
    by_cases hg : Good (n, j, v)
    · obtain ⟨hR, hst⟩ := hg
      rcases sim.eventually_plus x j n v hR with ⟨m, seg, v'', ht, hs, hu⟩ |
          ⟨m, seg, j', v', hnm, ht, hR', hp⟩
      · exact absurd ⟨m, v'', by rw [ht]; exact hst.trans hs, hu⟩ hA
      · exact ⟨((m, j', v'), seg), fun _ => ⟨hnm, ht, hR', hp⟩⟩
    · exact ⟨((n, j, v), []), fun h => absurd h hg⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hnext
  obtain ⟨seq, h0, hsucc⟩ : ∃ seq : Nat → Nat × Nat × σ,
      seq 0 = (0, i, s) ∧ ∀ k, seq (k + 1) = (f (seq k)).1 :=
    ⟨fun k => Nat.rec (0, i, s) (fun _ c => (f c).1) k, rfl, fun _ => rfl⟩
  have hgood : ∀ k, Good (seq k) := by
    intro k
    induction k with
    | zero =>
      rw [h0]
      show sim.R i (x.st 0) s ∧ Star S s (x.traceUpTo 0) s
      rw [x.start, x.traceUpTo_zero]; exact ⟨h, .refl s⟩
    | succ k ih =>
      obtain ⟨-, ht, hR, hp⟩ := hf _ ih
      rw [hsucc]
      exact ⟨hR, by rw [ht]; exact ih.2.trans hp.star⟩
  have hplus : ∀ k, Plus S (seq k).2.2 (f (seq k)).2 (seq (k + 1)).2.2 := by
    intro k; rw [hsucc]; exact (hf _ (hgood k)).2.2.2
  have hcat : ∀ k, x.traceUpTo (seq k).1 = concatUpTo (fun k => (f (seq k)).2) k ∧ k ≤ (seq k).1 := by
    intro k
    induction k with
    | zero => rw [h0]; exact ⟨x.traceUpTo_zero, Nat.le_refl 0⟩
    | succ k ih =>
      obtain ⟨hlt, ht, -⟩ := hf _ (hgood k)
      rw [hsucc]
      exact ⟨by rw [ht, ih.1]; rfl, by omega⟩
  obtain ⟨y, hy1, hy2⟩ := InfExec.flatten (fun k => (seq k).2.2) (fun k => (f (seq k)).2)
    (by rw [h0]) hplus
  refine ⟨y, fun k => ?_, fun N => ?_⟩
  · obtain ⟨M, hM⟩ := hy2 k
    exact ⟨(seq M).1, (hcat M).1 ▸ hM⟩
  · obtain ⟨k, hk⟩ := hy1 N
    exact ⟨k, (seq N).1, (hcat N).2, (hcat N).1 ▸ hk⟩

/-! ### Every state has a behaviour -/

/-- The first `n` steps of an infinite execution form a finite one. -/
theorem InfExec.star_traceUpTo {L : LTS σ ε} {s : σ} (x : InfExec L s) :
    ∀ n, Star L s (x.traceUpTo n) (x.st n)
  | 0 => by rw [x.traceUpTo_zero, x.start]; exact .refl s
  | n + 1 => by
    rw [x.traceUpTo_succ]; exact (star_traceUpTo x n).trans (Star.single (x.steps n))

/-- The suffix of an infinite execution from step `n`. -/
def InfExec.shift {L : LTS σ ε} {s : σ} (x : InfExec L s) (n : Nat) : InfExec L (x.st n) where
  st j := x.st (n + j)
  lbl j := x.lbl (n + j)
  start := rfl
  steps j := x.steps (n + j)

/-- Any two finite trace prefixes of an infinite execution agree where both are defined. -/
theorem InfExec.traceUpTo_getElem {L : LTS σ ε} {s : σ} (x : InfExec L s) {a b i : Nat}
    (ha : i < (x.traceUpTo a).length) (hb : i < (x.traceUpTo b).length) :
    (x.traceUpTo a)[i] = (x.traceUpTo b)[i] := by
  rcases Nat.le_total a b with h | h
  · exact (x.traceUpTo_mono h).getElem ha
  · exact ((x.traceUpTo_mono h).getElem hb).symm

/-- A finite execution followed by an infinite one is an infinite execution. -/
theorem InfExec.prepend {L : LTS σ ε} {s s' : σ} {tr : List ε} (h : Star L s tr s')
    (x : InfExec L s') : ∃ y : InfExec L s, ∃ k, y.traceUpTo k = tr := by
  have hcases : (s = s' ∧ tr = []) ∨ Plus L s tr s' := by
    cases h with
    | refl => exact Or.inl ⟨rfl, rfl⟩
    | step hs hst => exact Or.inr (Plus.step hs hst)
  rcases hcases with ⟨rfl, rfl⟩ | hp
  · exact ⟨x, 0, x.traceUpTo_zero⟩
  obtain ⟨y, hy, -⟩ := InfExec.flatten (L := L)
    (fun n => Nat.casesOn n s fun n => x.st n)
    (fun n => Nat.casesOn n tr fun n => (x.lbl n).toList) rfl (by
      intro n
      cases n with
      | zero => show Plus L s tr (x.st 0); rw [x.start]; exact hp
      | succ n =>
        show Plus L (x.st n) (x.lbl n).toList (x.st (n + 1))
        simpa using Plus.step (x.steps n) (.refl _))
  obtain ⟨k, hk⟩ := hy 1
  exact ⟨y, k, by rw [hk]; simp [concatUpTo]⟩

/-- An infinite execution has a behaviour, extending any of its finite prefixes. -/
theorem InfExec.behaves {L : LTS σ ε} {s : σ} (y : InfExec L s) {tr : List ε} {k : Nat}
    (hk : y.traceUpTo k = tr) : ∃ b, Behaves L s b ∧ b.HasPrefix tr := by
  by_cases hev : ∃ n, ∀ m, n ≤ m → y.lbl m = none
  · obtain ⟨n, hn⟩ := hev
    refine ⟨.diverge (y.traceUpTo (max n k)),
      Behaves.diverge (y.star_traceUpTo _) (y.shift (max n k))
        (fun j => hn _ (by omega)), ?_⟩
    show tr <+: _
    exact hk ▸ y.traceUpTo_mono (Nat.le_max_right n k)
  -- Infinitely many events: the traces grow without bound.
  have hinf : ∀ n, ∃ m, n ≤ m ∧ y.lbl m ≠ none :=
    fun n => Classical.byContradiction fun hc =>
      hev ⟨n, fun m hm => Classical.byContradiction fun hl => hc ⟨m, hm, hl⟩⟩
  have hlen : ∀ N, ∃ k, N ≤ (y.traceUpTo k).length := by
    intro N
    induction N with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ N ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨m, hm, hl⟩ := hinf k
      refine ⟨m + 1, ?_⟩
      have h1 := (y.traceUpTo_mono hm).length_le
      rw [y.traceUpTo_succ]
      cases h : y.lbl m with
      | none => exact absurd h hl
      | some e => simp; omega
  let T : Nat → ε := fun n =>
    (y.traceUpTo (Classical.choose (hlen (n + 1))))[n]'(Classical.choose_spec (hlen (n + 1)))
  have key : ∀ k, y.traceUpTo k = streamTake T (y.traceUpTo k).length := by
    intro k
    refine List.ext_getElem (by rw [streamTake_length]) fun i h₁ h₂ => ?_
    simp only [streamTake, List.getElem_map, List.getElem_range, T]
    exact y.traceUpTo_getElem _ _
  refine ⟨.react T, Behaves.react y fun N => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hlen N
    obtain ⟨k', hk'len, -⟩ := y.exists_traceUpTo_length hk
    exact ⟨k', by rw [key k', hk'len]⟩
  · show tr = streamTake T tr.length
    rw [← hk]; exact key k

/-- From the end of a finite execution, every state has some behaviour;
so the start state has a behaviour extending that execution's trace. -/
theorem Behaves.exists_of_star {L : LTS σ ε} {s s' : σ} {tr : List ε} (h : Star L s tr s') :
    ∃ b, Behaves L s b ∧ b.HasPrefix tr := by
  by_cases hmax : ∃ tr' s'', Star L s' tr' s'' ∧ ∀ l u, ¬ L.step s'' l u
  · obtain ⟨tr', s'', hs, hns⟩ := hmax
    have hst := h.trans hs
    have hp : tr <+: tr ++ tr' := List.prefix_append _ _
    by_cases hf : L.final s''
    · exact ⟨.term _, .term hst hf, hp⟩
    by_cases hu : L.ub s''
    · exact ⟨.ub _, .ub hst hu, hp⟩
    by_cases hfa : L.fault s''
    · exact ⟨.fault _, .fault hst hfa, hp⟩
    by_cases he : L.envBad s''
    · exact ⟨.envBad _, .envBad hst he, hp⟩
    by_cases htp : L.trap s''
    · exact ⟨.trap _, .trap hst htp, hp⟩
    · exact ⟨.stuck _, .stuck hst ⟨hf, hu, hfa, he, htp, hns⟩, hp⟩
  -- Every state reachable from `s'` can step: build an infinite execution.
  have hstep : ∀ c : σ, ∃ q : Option ε × σ, (∃ tr', Star L s' tr' c) → L.step c q.1 q.2 := by
    intro c
    by_cases hc : ∃ tr', Star L s' tr' c
    · obtain ⟨tr', hc⟩ := hc
      have : ∃ l u, L.step c l u :=
        Classical.byContradiction fun hn =>
          hmax ⟨tr', c, hc, fun l u hlu => hn ⟨l, u, hlu⟩⟩
      obtain ⟨l, u, hlu⟩ := this
      exact ⟨(l, u), fun _ => hlu⟩
    · exact ⟨(none, c), fun h => absurd h hc⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hstep
  obtain ⟨st, h0, hsucc⟩ : ∃ st : Nat → σ, st 0 = s' ∧ ∀ n, st (n + 1) = (f (st n)).2 :=
    ⟨fun n => Nat.rec s' (fun _ c => (f c).2) n, rfl, fun _ => rfl⟩
  have hreach : ∀ n, ∃ tr', Star L s' tr' (st n) := by
    intro n
    induction n with
    | zero => exact ⟨[], by rw [h0]; exact .refl s'⟩
    | succ n ih =>
      obtain ⟨tr', h'⟩ := ih
      exact ⟨_, by rw [hsucc n]; exact h'.trans (Star.single (hf _ ⟨tr', h'⟩))⟩
  let x : InfExec L s' :=
    { st, lbl := fun n => (f (st n)).1, start := h0
      steps := fun n => by rw [hsucc n]; exact hf _ (hreach n) }
  obtain ⟨y, k, hk⟩ := InfExec.prepend h x
  exact y.behaves hk

/-- **The simulation theorem.** A backward simulation implies behaviour
refinement from every related pair of states. -/
theorem BSim.refines (sim : BSim T S) {i : Nat} {t : τ} {s : σ} (h : sim.R i t s) :
    Refines T t S s := by
  intro bt hb
  cases hb with
  | @term tr t' hst hf =>
    rcases sim.star h hst with ⟨p, hp, hub⟩ | ⟨i', s', h', hs'⟩
    · exact hub.improves hp
    rcases sim.final h' hf with hu | ⟨s'', hs'', hfin⟩
    · exact (BadAfter.of_silentBad hs' hu).improves (List.prefix_refl _)
    · exact ⟨.term tr, by simpa using Behaves.term (hs'.trans hs'') hfin, Or.inl rfl⟩
  | @ub tr t' hst hu =>
    rcases sim.star h hst with ⟨p, hp, hub⟩ | ⟨i', s', h', hs'⟩
    · exact hub.improves hp
    · exact (BadAfter.of_silentBad hs' (sim.ub h' hu)).improves (List.prefix_refl _)
  | @envBad tr t' hst hu =>
    rcases sim.star h hst with ⟨p, hp, hub⟩ | ⟨i', s', h', hs'⟩
    · exact hub.improves hp
    · exact (BadAfter.of_silentBad hs' (sim.envBad h' hu)).improves (List.prefix_refl _)
  | @stuck tr t' hst hstk =>
    rcases sim.star h hst with ⟨p, hp, hub⟩ | ⟨i', s', h', hs'⟩
    · exact hub.improves hp
    obtain ⟨hnf, -, hnfa, -, hntp, hns⟩ := hstk
    rcases sim.progress h' hnf with hu | ⟨s'', hs'', hstk'⟩ | hfa | htp | ⟨l, t'', hstep⟩
    · exact (BadAfter.of_silentBad hs' hu).improves (List.prefix_refl _)
    · exact ⟨.stuck tr, by simpa using Behaves.stuck (hs'.trans hs'') hstk', Or.inl rfl⟩
    · exact absurd hfa hnfa
    · exact absurd htp hntp
    · exact absurd hstep (hns l t'')
  | @trap tr t' hst htp =>
    rcases sim.star h hst with ⟨p, hp, hub⟩ | ⟨i', s', h', hs'⟩
    · exact hub.improves hp
    rcases sim.trap h' htp with hu | ⟨s'', hs'', htp'⟩
    · exact (BadAfter.of_silentBad hs' hu).improves (List.prefix_refl _)
    · exact ⟨.trap tr, by simpa using Behaves.trap (hs'.trans hs'') htp', Or.inl rfl⟩
  | @fault tr t' hst hfa =>
    rcases sim.star h hst with ⟨p, hp, hub⟩ | ⟨i', s', h', hs'⟩
    · exact hub.improves hp
    · obtain ⟨b, hb, hbp⟩ := Behaves.exists_of_star hs'
      exact ⟨b, hb, Or.inr (Or.inr ⟨tr, rfl, hbp⟩)⟩
  | @diverge tr t' hst x hx =>
    rcases sim.star h hst with ⟨p, hp, hub⟩ | ⟨i', s', h', hs'⟩
    · exact hub.improves hp
    rcases sim.inf h' x with ⟨m, hub⟩ | ⟨y, hy1, -⟩
    · rw [x.traceUpTo_silent hx] at hub
      have := hub.prepend hs'
      rw [List.append_nil] at this
      exact this.improves (List.prefix_refl _)
    · have hy : ∀ n, y.lbl n = none := by
        intro n
        obtain ⟨n', hn'⟩ := hy1 (n + 1)
        rw [x.traceUpTo_silent hx, List.prefix_nil, y.traceUpTo_succ, List.append_eq_nil_iff] at hn'
        cases hl : y.lbl n with
        | none => rfl
        | some e => rw [hl] at hn'; simp at hn'
      exact ⟨.diverge tr, Behaves.diverge hs' y hy, Or.inl rfl⟩
  | @react tr x hx =>
    rcases sim.inf h x with ⟨m, hub⟩ | ⟨y, -, hy2⟩
    · refine hub.improves ?_
      show x.traceUpTo m = streamTake tr (x.traceUpTo m).length
      obtain ⟨K, hK⟩ := hx m
      have hc := List.prefix_of_prefix_length_le (x.traceUpTo_mono (Nat.le_max_left m K))
        (x.traceUpTo_mono (Nat.le_max_right m K))
        (by rw [hK, streamTake_length]; exact x.length_traceUpTo_le m)
      rw [hK] at hc
      exact eq_streamTake_of_prefix hc
    · refine ⟨.react tr, Behaves.react y fun N => ?_, Or.inl rfl⟩
      obtain ⟨K, hK⟩ := hx N
      obtain ⟨k, n, hKn, hk⟩ := hy2 K
      have hpre : x.traceUpTo K <+: y.traceUpTo k := hk ▸ x.traceUpTo_mono hKn
      have hlen : (x.traceUpTo K).length = N := by rw [hK, streamTake_length]
      obtain ⟨k', hk'len, hk'⟩ := y.exists_traceUpTo_length (hlen ▸ hpre.length_le)
      refine ⟨k', ?_⟩
      rw [← hK]
      exact (List.prefix_of_prefix_length_le hk' hpre (by omega)).eq_of_length (by omega)

/-! ## Transitivity of refinement -/

/-- Prefixes of a behaviour's trace are closed under taking prefixes. -/
theorem Beh.HasPrefix.of_prefix {b : Beh ε} {p q : List ε} (h : b.HasPrefix p) (hq : q <+: p) :
    b.HasPrefix q := by
  cases b with
  | react t =>
    simp only [Beh.HasPrefix] at h ⊢
    rw [h] at hq
    exact eq_streamTake_of_prefix hq
  | _ t => exact hq.trans h

/-- Two prefixes of one behaviour's trace are comparable. -/
theorem Beh.HasPrefix.comparable {b : Beh ε} {p q : List ε} (hp : b.HasPrefix p) (hq : b.HasPrefix q) :
    p <+: q ∨ q <+: p := by
  cases b with
  | react t =>
    simp only [Beh.HasPrefix] at hp hq
    rcases Nat.le_total p.length q.length with h | h
    · exact Or.inl (by rw [hp, hq]; exact streamTake_prefix t h)
    · exact Or.inr (by rw [hp, hq]; exact streamTake_prefix t h)
  | _ t =>
    rcases Nat.le_total p.length q.length with h | h
    · exact Or.inl (List.prefix_of_prefix_length_le hp hq h)
    · exact Or.inr (List.prefix_of_prefix_length_le hq hp h)

theorem Beh.Improves.refl (b : Beh ε) : b.Improves b := Or.inl rfl

theorem Beh.Improves.trans {bt bm bs : Beh ε} (h₁ : bt.Improves bm) (h₂ : bm.Improves bs) :
    bt.Improves bs := by
  rcases h₁ with rfl | ⟨tr₁, hbm, hp₁⟩ | ⟨tr₁, rfl, hp₁⟩
  · exact h₂
  · rcases h₂ with rfl | ⟨tr₂, hbs, hp₂⟩ | ⟨tr₂, h, -⟩
    · exact Or.inr (Or.inl ⟨tr₁, hbm, hp₁⟩)
    · have hp : tr₂ <+: tr₁ := by rcases hbm with rfl | rfl <;> exact hp₂
      exact Or.inr (Or.inl ⟨tr₂, hbs, hp₁.of_prefix hp⟩)
    · rcases hbm with rfl | rfl <;> cases h
  · rcases h₂ with rfl | ⟨tr₂, hbs, hp₂⟩ | ⟨tr₂, h, hp₂⟩
    · exact Or.inr (Or.inr ⟨tr₁, rfl, hp₁⟩)
    · rcases hp₁.comparable hp₂ with h | h
      · exact Or.inr (Or.inr ⟨tr₁, rfl, by rcases hbs with rfl | rfl <;> exact h⟩)
      · exact Or.inr (Or.inl ⟨tr₂, hbs, h⟩)
    · cases h
      exact Or.inr (Or.inr ⟨tr₁, rfl, hp₂.of_prefix hp₁⟩)

theorem Refines.refl (L : LTS σ ε) (s : σ) : Refines L s L s := fun b hb => ⟨b, hb, .refl b⟩

theorem Refines.trans {υ : Type} {A : LTS τ ε} {B : LTS σ ε} {C : LTS υ ε} {a : τ} {b : σ} {c : υ}
    (h₁ : Refines A a B b) (h₂ : Refines B b C c) : Refines A a C c := by
  intro bt ht
  obtain ⟨bm, hm, i₁⟩ := h₁ bt ht
  obtain ⟨bs, hs, i₂⟩ := h₂ bm hm
  exact ⟨bs, hs, i₁.trans i₂⟩

end VerifiedCC.Sem
