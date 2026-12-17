/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Sem.Behaviour

/-!
# Refinement through an event relation

`Sem.Refines` compares a target and a source whose traces have one event
type, event by event. The open target semantics instead has machine
events (registers at a call, the bytes of a data access), and the source
the C semantics' (docs/design/ABI-MATCH.md, decision 50). This file
compares them through a relation `EM : α → List ε → Prop`: each target
event matches a *block* of source events, possibly empty. An empty block
lets a target event stand for nothing the source observes (a data access
to ordinary memory); a block of several lets one target event stand for
several source events (one instruction making two volatile accesses).

* `Chop EM tt ts`: the source trace `ts` is the concatenation of blocks,
  one for each event of the target trace `tt`, in order, each matching
  its event.
* `Beh.SameBy EM bt bs`: the target behaviour is the source behaviour,
  through `EM`: of the same kind, with chopped traces. An infinite target
  trace is matched by one assignment of blocks to all its events (not a
  chopping of each prefix on its own, which could disagree from prefix to
  prefix: Codex's first review of PR #230), whose concatenation is an
  infinite source trace, or, when the blocks are empty from some event
  on, a silent source divergence after the finite concatenation (a
  target loop whose events all match empty blocks).
* `Beh.ImprovesBy`, `RefinesBy`: `Beh.Improves` and `Refines` through
  `EM`. With `EM a b := b = [a]` they are the originals
  (`VerifiedCC/Sem/MatchTests.lean`, `improvesBy_single_iff`).

The simulation `BSimBy` (a step with label `some e` is matched by source
steps over a block of `e`) is defined here; its theorem `BSimBy.refines`
and the composition of `RefinesBy` with `Refines`
(`RefinesBy.trans_refines`) are proved in `Sem/MatchSim.lean`.
-/

namespace VerifiedCC.Sem

variable {σ τ α ε : Type}

/-- `Chop EM tt ts`: `ts` is the concatenation of blocks of source
events, one for each event of `tt`, in order, each matching its event
(`EM t b`). -/
inductive Chop (EM : α → List ε → Prop) : List α → List ε → Prop
  | nil : Chop EM [] []
  | cons {t b tt ts} : EM t b → Chop EM tt ts → Chop EM (t :: tt) (b ++ ts)

/-- A prefix of the trace of `bt` is chopped to an extension of `ts`: the
target has made, through `EM`, at least the events `ts`. -/
def Beh.HasPrefixBy (EM : α → List ε → Prop) (bt : Beh α) (ts : List ε) : Prop :=
  ∃ tt ts', bt.HasPrefix tt ∧ Chop EM tt ts' ∧ ts <+: ts'

/-- **The target behaviour `bt` is the source behaviour `bs` through
`EM`**: of the same kind, with the finite traces chopped (`Chop`). An
infinite target trace `tt` is matched by one assignment of blocks `b` to
its events (`EM (tt i) (b i)`), whose concatenation is the source's
trace: an infinite source trace when the concatenations grow without
bound, each a prefix of it; a silent divergence after `ts` when the
blocks from some event on are all empty, and those before it make
`ts`. -/
def Beh.SameBy (EM : α → List ε → Prop) : Beh α → Beh ε → Prop
  | .term tt, .term ts | .fault tt, .fault ts | .ub tt, .ub ts | .trap tt, .trap ts
  | .envBad tt, .envBad ts | .stuck tt, .stuck ts | .diverge tt, .diverge ts => Chop EM tt ts
  | .react tt, .react ts => ∃ b : Nat → List ε, (∀ i, EM (tt i) (b i)) ∧
      (∀ k, concatUpTo b k = streamTake ts (concatUpTo b k).length) ∧ ∀ n, ∃ k, n ≤ (concatUpTo b k).length
  | .react tt, .diverge ts => ∃ b : Nat → List ε, (∀ i, EM (tt i) (b i)) ∧
      ∃ k, concatUpTo b k = ts ∧ ∀ i, k ≤ i → b i = []
  | _, _ => False

/-- **A target behaviour `bt` is permitted by a source behaviour `bs`
through `EM`** (`Beh.Improves` through the relation): it is `bs`
(`SameBy`), or `bs` reaches undefined behaviour, or an environment
contract violation, after events `ts` that a prefix of `bt` has made
through `EM`, or `bt` is a permitted fault after a trace chopped to a
trace the source can also produce. -/
def Beh.ImprovesBy (EM : α → List ε → Prop) (bt : Beh α) (bs : Beh ε) : Prop :=
  bt.SameBy EM bs ∨ (∃ ts, (bs = .ub ts ∨ bs = .envBad ts) ∧ bt.HasPrefixBy EM ts) ∨
  (∃ tt ts, bt = .fault tt ∧ Chop EM tt ts ∧ bs.HasPrefix ts)

/-- **Behaviour refinement through `EM`**: every behaviour of `T` from
`t` is permitted, through `EM`, by some behaviour of `S` from `s`. -/
def RefinesBy (EM : α → List ε → Prop) (T : LTS τ α) (t : τ) (S : LTS σ ε) (s : σ) : Prop :=
  ∀ bt, Behaves T t bt → ∃ bs, Behaves S s bs ∧ bt.ImprovesBy EM bs

/-- The block of a step's label: none for a silent step, a block of `e`
for an event `e`. -/
def LblBy (EM : α → List ε → Prop) : Option α → List ε → Prop
  | none, b => b = []
  | some e, b => EM e b

/-- A backward simulation from a target `T` to a source `S` through `EM`:
as `BSim`, but a target step with label `l` is matched by source steps
over a block `b` of `l` (`LblBy`), or by a source that goes wrong after
a prefix of such a block (one instruction making two volatile accesses,
the first the source's last event before undefined behaviour). -/
structure BSimBy (EM : α → List ε → Prop) (T : LTS τ α) (S : LTS σ ε) where
  R : Nat → τ → σ → Prop
  final : ∀ {i t s}, R i t s → T.final t → SilentBad S s ∨ ∃ s', Star S s [] s' ∧ S.final s'
  ub : ∀ {i t s}, R i t s → T.ub t → SilentBad S s
  envBad : ∀ {i t s}, R i t s → T.envBad t → SilentBad S s
  trap : ∀ {i t s}, R i t s → T.trap t → SilentBad S s ∨ ∃ s', Star S s [] s' ∧ S.trap s'
  progress : ∀ {i t s}, R i t s → ¬ T.final t →
    SilentBad S s ∨ (∃ s', Star S s [] s' ∧ S.Stuck s') ∨ T.fault t ∨ T.trap t ∨ ∃ l t', T.step t l t'
  step : ∀ {i t s l t'}, R i t s → T.step t l t' →
    SilentBad S s ∨ (∃ b p, LblBy EM l b ∧ p <+: b ∧ BadAfter S s p) ∨ ∃ i' s' b, LblBy EM l b ∧ R i' t' s' ∧
      (Plus S s b s' ∨ (Star S s b s' ∧ i' < i))

end VerifiedCC.Sem
