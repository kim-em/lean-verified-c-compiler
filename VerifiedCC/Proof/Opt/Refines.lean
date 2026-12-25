/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Sem.Behaviour

/-!
# The passes' refinement

docs/design/OPT.md, section 2.1. `Opt.Refines MO T t S s` is
`Sem.Refines T t S s` with every escape through undefined behaviour of
the source a **genuine** one: the source reaches undefined behaviour by
a step from a state that `MO` does not mark. `MO` is a predicate on
states, consulted at the state a failing step leaves. The passes'
marking, `ModelOnly gs` (`Proof/Opt/ModelOnly.lean`), marks a
`Cfg.lts` state `(c, log)` when `c` is not genuine (`Genuine gs c`):
when no operand among those a successful step of its next instruction
or terminator needs is in one of an exact list of undefined cases. A step into undefined behaviour from a marked state is a
model-only failure: one the model has where the admitted source
profile defines the behaviour, or an undefined case the list leaves out
deliberately (`ftoi` out of range, say).
An environment contract violation stays an escape, and a target fault
stays permitted after a trace the source can produce, as in
`Sem.Beh.Improves`.

* `Opt.Refines.refines`: it implies `Sem.Refines`, the form the chain's
  links take. (`Main/Compose.lean` links the chain over the schedule
  through `run_refines`' `Sem.Refines` conjunct.)
* `Opt.Refines.refl`: every program refines itself (an escape is not
  needed).
* `Opt.Refines.trans`: two of them compose **under the premise**
  `Opt.NoModelOnly S MO s` on the last source only, that `s` is not an
  undefined-behaviour state (`¬ S.ub s`) and no model-only failure is
  reachable from it. The first link's genuine escape lands at
  a failure of the middle program, which the second link may match with
  the same failure of the source; the premise makes that one genuine.
  Through the schedule (`Opt.run_refines`) every composition's last
  source is the schedule's input, so the schedule's guarantee needs the
  premise only there. Without it, the passes still give `Sem.Refines`
  (`Sem.Refines.trans` of `Opt.Refines.refines`).
* `Opt.Refines.trans_mo`: with no `NoModelOnly` premise, when the first
  link holds for the marking of every state (`fun _ => True`), so that
  it takes no escape through its source's undefined behaviour (an
  escape through an environment violation stays possible). An
  `Opt.MxBSim` is one way to give such a link.

The premise is no hypothesis of the main theorems: they consume
`Sem.Refines`.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.Sem

variable {σ τ υ ε : Type}

/-- The source reaches **genuine** undefined behaviour after trace `tr`:
an execution with that trace whose last step, from a state `MO` does not
mark, enters an undefined-behaviour state. Where undefined-behaviour
states are terminal, as `Cfg.lts`'s are, its witness's last step is the
execution's first entry into one, so it classifies the first failure;
in a system that steps on from one into another, that later step could
serve as the witness instead. -/
def GenuineUbAfter (S : LTS σ ε) (MO : σ → Prop) (s : σ) (tr : List ε) : Prop :=
  ∃ tr₀ l s₀ s', Star S s tr₀ s₀ ∧ S.step s₀ l s' ∧ tr = tr₀ ++ l.toList ∧ S.ub s' ∧ ¬ MO s₀

/-- **The premise**: no model-only failure is reachable from `s`. The
start is not an undefined-behaviour state, and no reachable step into
one is taken from a state `MO` marks. -/
structure NoModelOnly (S : LTS σ ε) (MO : σ → Prop) (s : σ) : Prop where
  start : ¬ S.ub s
  step : ∀ tr s₀ l s', Star S s tr s₀ → S.step s₀ l s' → S.ub s' → ¬ MO s₀

/-- A target behaviour `bt` is permitted by source behaviour `bs` of
`S` from `s`, with genuine escapes: as `Sem.Beh.Improves`, but an escape
through the source's undefined behaviour needs it genuine. -/
def Improves (S : LTS σ ε) (MO : σ → Prop) (s : σ) (bt bs : Beh ε) : Prop :=
  bt = bs ∨
    (∃ tr, ((bs = .ub tr ∧ GenuineUbAfter S MO s tr) ∨ bs = .envBad tr) ∧ bt.HasPrefix tr) ∨
    (∃ tr, bt = .fault tr ∧ bs.HasPrefix tr)

/-- **The passes' refinement**: every behaviour of `T` from `t` is
permitted, with genuine escapes, by a behaviour of `S` from `s`. -/
def Refines (MO : σ → Prop) (T : LTS τ ε) (t : τ) (S : LTS σ ε) (s : σ) : Prop :=
  ∀ bt, Behaves T t bt → ∃ bs, Behaves S s bs ∧ Improves S MO s bt bs

theorem Improves.improves {S : LTS σ ε} {MO : σ → Prop} {s : σ} {bt bs : Beh ε}
    (h : Improves S MO s bt bs) : bt.Improves bs := by
  rcases h with h | ⟨tr, h, hp⟩ | h
  · exact .inl h
  · rcases h with ⟨h, -⟩ | h
    · exact .inr (.inl ⟨tr, .inl h, hp⟩)
    · exact .inr (.inl ⟨tr, .inr h, hp⟩)
  · exact .inr (.inr h)

/-- `Opt.Refines` implies `Sem.Refines`. -/
theorem Refines.refines {MO : σ → Prop} {T : LTS τ ε} {t : τ} {S : LTS σ ε} {s : σ}
    (h : Refines MO T t S s) : Sem.Refines T t S s := by
  intro bt hb
  obtain ⟨bs, hs, hi⟩ := h bt hb
  exact ⟨bs, hs, hi.improves⟩

theorem Refines.refl (MO : σ → Prop) (S : LTS σ ε) (s : σ) : Refines MO S s S s :=
  fun b hb => ⟨b, hb, .inl rfl⟩

/-- An execution is empty or ends with a step. -/
theorem Star.last {S : LTS σ ε} {s s' : σ} {tr : List ε} (h : Star S s tr s') :
    (tr = [] ∧ s' = s) ∨ ∃ tr₀ l s₀, Star S s tr₀ s₀ ∧ S.step s₀ l s' ∧ tr = tr₀ ++ l.toList := by
  induction h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | @step a b c l tr hs hr ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨tr₀, l', s₀, h₀, h₁, rfl⟩
    · exact .inr ⟨[], l, a, .refl a, hs, by simp⟩
    · exact .inr ⟨l.toList ++ tr₀, l', s₀, .step hs h₀, h₁, by simp⟩

/-- Under the premise, every undefined behaviour of the source is
genuine. -/
theorem NoModelOnly.genuine {S : LTS σ ε} {MO : σ → Prop} {s : σ} (hn : NoModelOnly S MO s)
    {tr : List ε} (h : Behaves S s (.ub tr)) : GenuineUbAfter S MO s tr := by
  cases h with
  | ub hr hu =>
    rcases Star.last hr with ⟨-, rfl⟩ | ⟨tr₀, l, s₀, h₀, h₁, rfl⟩
    · exact absurd hu hn.start
    · exact ⟨tr₀, l, s₀, _, h₀, h₁, rfl, hu, hn.step _ _ _ _ h₀ h₁ hu⟩

/-- **Composition**, under the premise on the last source. -/
theorem Refines.trans {MOm : σ → Prop} {MO : υ → Prop} {A : LTS τ ε} {B : LTS σ ε} {C : LTS υ ε}
    {a : τ} {b : σ} {c : υ} (h₁ : Refines MOm A a B b) (h₂ : Refines MO B b C c)
    (hn : NoModelOnly C MO c) : Refines MO A a C c := by
  intro bt ht
  obtain ⟨bm, hm, i₁⟩ := h₁ bt ht
  obtain ⟨bs, hs, i₂⟩ := h₂ bm hm
  refine ⟨bs, hs, ?_⟩
  rcases i₁ with rfl | ⟨tr₁, hbm, hp₁⟩ | ⟨tr₁, rfl, hp₁⟩
  · exact i₂
  · -- `bm` is a failure after `tr₁`, of which `bt` extends the trace.
    rcases i₂ with rfl | ⟨tr₂, hbs, hp₂⟩ | ⟨tr₂, h, -⟩
    · rcases hbm with ⟨rfl, -⟩ | rfl
      · exact .inr (.inl ⟨tr₁, .inl ⟨rfl, hn.genuine hs⟩, hp₁⟩)
      · exact .inr (.inl ⟨tr₁, .inr rfl, hp₁⟩)
    · have hp : tr₂ <+: tr₁ := by rcases hbm with ⟨rfl, -⟩ | rfl <;> exact hp₂
      exact .inr (.inl ⟨tr₂, hbs, hp₁.of_prefix hp⟩)
    · rcases hbm with ⟨rfl, -⟩ | rfl <;> cases h
  · -- `bt` is a fault after `tr₁`, a prefix of `bm`'s trace.
    rcases i₂ with rfl | ⟨tr₂, hbs, hp₂⟩ | ⟨tr₂, h, hp₂⟩
    · exact .inr (.inr ⟨tr₁, rfl, hp₁⟩)
    · rcases hp₁.comparable hp₂ with h | h
      · refine .inr (.inr ⟨tr₁, rfl, ?_⟩)
        rcases hbs with ⟨rfl, -⟩ | rfl <;> exact h
      · exact .inr (.inl ⟨tr₂, hbs, h⟩)
    · cases h
      exact .inr (.inr ⟨tr₁, rfl, hp₂.of_prefix hp₁⟩)


/-- **Composition after a link with no escape through undefined
behaviour**: a first link for the marking of every state
(`fun _ => True`, so its source's undefined behaviour is never an
escape) composes with any second, with no premise. -/
theorem Refines.trans_mo {MO : υ → Prop} {A : LTS τ ε} {B : LTS σ ε} {C : LTS υ ε}
    {a : τ} {b : σ} {c : υ} (h₁ : Refines (fun _ => True) A a B b) (h₂ : Refines MO B b C c) :
    Refines MO A a C c := by
  intro bt ht
  obtain ⟨bm, hm, i₁⟩ := h₁ bt ht
  obtain ⟨bs, hs, i₂⟩ := h₂ bm hm
  refine ⟨bs, hs, ?_⟩
  rcases i₁ with rfl | ⟨tr₁, hbm, hp₁⟩ | ⟨tr₁, rfl, hp₁⟩
  · exact i₂
  · rcases hbm with ⟨-, ⟨_, _, _, _, _, _, _, _, hn⟩⟩ | rfl
    · exact (hn trivial).elim
    rcases i₂ with rfl | ⟨tr₂, hbs, hp₂⟩ | ⟨tr₂, h, -⟩
    · exact .inr (.inl ⟨tr₁, .inr rfl, hp₁⟩)
    · exact .inr (.inl ⟨tr₂, hbs, hp₁.of_prefix hp₂⟩)
    · cases h
  · rcases i₂ with rfl | ⟨tr₂, hbs, hp₂⟩ | ⟨tr₂, h, hp₂⟩
    · exact .inr (.inr ⟨tr₁, rfl, hp₁⟩)
    · rcases hp₁.comparable hp₂ with h | h
      · refine .inr (.inr ⟨tr₁, rfl, ?_⟩)
        rcases hbs with ⟨rfl, -⟩ | rfl <;> exact h
      · exact .inr (.inl ⟨tr₂, hbs, h⟩)
    · cases h
      exact .inr (.inr ⟨tr₁, rfl, hp₂.of_prefix hp₁⟩)

end VerifiedCC.Proof.Opt
