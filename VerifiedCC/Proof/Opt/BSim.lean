/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.Refines

/-!
# The passes' simulations

docs/design/OPT.md, sections 2.1, 2.3 and 2.5.

* `Opt.BSim MO T S`: a backward simulation from a target `T` to a source
  `S` (as `Sem.BSim`), where each escape through the source's failure
  is **genuine** (`Opt.BadAfter`): an environment contract violation, or
  a step into undefined behaviour from a state `MO` does not mark. The
  escape may come before the target's step, silently, or along a source
  execution with the target step's trace, whose last event may come from
  the failing step itself (an environment violation is
  entered by its event, `Cfg.Step.envBad`; generically a failing step can
  emit one too, though `Cfg.Step.callInUB`'s, from a waiting state, is
  always marked by `ModelOnly gs`, so never an escape there). A target's undefined behaviour may also be
  matched by `Sem.SilentBad`: exactly, by the source silently reaching
  undefined behaviour of any kind, which is no escape, or by a source
  execution silently reaching an environment-violation state, an escape
  at that trace. `Opt.BSim.refines`
  gives `Opt.Refines MO` from every related pair, and so `Sem.Refines`
  (`Opt.Refines.refines`).
* `Opt.MxBSim T S`: the simulation of an `Mx` pass (F4): no escape at
  all, every failure of the target matched by the same failure of the
  source, except a target resource fault, which the refinement permits
  after any source trace and so needs no source fault. `MxBSim.toBSim` makes it an `Opt.BSim` for every marking, so it
  gives `Opt.Refines MO` for every `MO` (`MxBSim.refines_all`), the
  marking of every state included, and `Sem.Refines`. The contract of an
  `Mx` pass, which states it on `Mx.lts` for any choice of units at the
  same `FlatLayout` and initial flat memory on both sides, lands with
  the first `Mx` pass (docs/OPTIMISATIONS.md; none is in the first
  repertoire).

The proofs follow `Sem.BSim.refines` (`VerifiedCCSpec/Sem/Behaviour.lean`),
with its escape replaced by the genuine one.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.Sem

variable {σ τ ε : Type}

/-- **A genuine failure of the source after trace `tr`**: undefined
behaviour entered by a step from a state `MO` does not mark
(`GenuineUbAfter`), or an environment contract violation. -/
def BadAfter (S : LTS σ ε) (MO : σ → Prop) (s : σ) (tr : List ε) : Prop :=
  GenuineUbAfter S MO s tr ∨ ∃ s', Star S s tr s' ∧ S.envBad s'

/-- **A backward simulation with genuine escapes** (`Sem.BSim`'s shape). -/
structure BSim (MO : σ → Prop) (T : LTS τ ε) (S : LTS σ ε) where
  R : Nat → τ → σ → Prop
  /-- Target termination is matched by source termination, or the source
  silently fails genuinely. -/
  final : ∀ {i t s}, R i t s → T.final t → BadAfter S MO s [] ∨ ∃ s', Star S s [] s' ∧ S.final s'
  /-- The target reaches undefined behaviour only if the source silently
  does (an exact match), or a source execution silently reaches an
  environment-violation state. -/
  ub : ∀ {i t s}, R i t s → T.ub t → SilentBad S s
  /-- A target environment violation needs a genuine source failure. -/
  envBad : ∀ {i t s}, R i t s → T.envBad t → BadAfter S MO s []
  /-- A target trap is matched by a source trap, or the source silently
  fails genuinely. -/
  trap : ∀ {i t s}, R i t s → T.trap t → BadAfter S MO s [] ∨ ∃ s', Star S s [] s' ∧ S.trap s'
  /-- The target gets stuck only if the source genuinely fails, or
  silently gets stuck too (asked only where the target is neither final,
  undefined nor an environment violation, which the `ub` and `envBad`
  clauses match). -/
  progress : ∀ {i t s}, R i t s → ¬ T.final t → ¬ T.ub t → ¬ T.envBad t →
    BadAfter S MO s [] ∨ (∃ s', Star S s [] s' ∧ S.Stuck s') ∨ T.fault t ∨ T.trap t ∨ ∃ l t', T.step t l t'
  /-- Each target step is matched, or the source genuinely fails before
  it or after the same event. -/
  step : ∀ {i t s l t'}, R i t s → T.step t l t' →
    BadAfter S MO s [] ∨ BadAfter S MO s l.toList ∨ ∃ i' s', R i' t' s' ∧
      (Plus S s l.toList s' ∨ (Star S s l.toList s' ∧ i' < i))

/-- **A simulation of an `Mx` pass** (F4): every failure matched, none
exploited, except a resource fault of the target (`T.fault`, a stack
probe's), which needs no source fault: the refinement permits a target
fault after any trace the source can produce (docs/design/RESOURCE-FAULT.md;
`Sem.Refines`'s `fault` case), as `Sem.BSim`'s progress does. -/
structure MxBSim (T : LTS τ ε) (S : LTS σ ε) where
  R : Nat → τ → σ → Prop
  final : ∀ {i t s}, R i t s → T.final t → ∃ s', Star S s [] s' ∧ S.final s'
  ub : ∀ {i t s}, R i t s → T.ub t → ∃ s', Star S s [] s' ∧ S.ub s'
  envBad : ∀ {i t s}, R i t s → T.envBad t → ∃ s', Star S s [] s' ∧ S.envBad s'
  trap : ∀ {i t s}, R i t s → T.trap t → ∃ s', Star S s [] s' ∧ S.trap s'
  progress : ∀ {i t s}, R i t s → ¬ T.final t → ¬ T.ub t → ¬ T.envBad t →
    (∃ s', Star S s [] s' ∧ S.Stuck s') ∨ T.fault t ∨ T.trap t ∨ ∃ l t', T.step t l t'
  step : ∀ {i t s l t'}, R i t s → T.step t l t' →
    ∃ i' s', R i' t' s' ∧ (Plus S s l.toList s' ∨ (Star S s l.toList s' ∧ i' < i))

/-! ## Genuine failures along executions -/

section
variable {S : LTS σ ε} {MO : σ → Prop}

theorem BadAfter.prepend {s s₁ : σ} {t p : List ε} (h : Star S s t s₁) (hb : BadAfter S MO s₁ p) :
    BadAfter S MO s (t ++ p) := by
  rcases hb with ⟨tr₀, l, s₀, s', h₀, h₁, rfl, hu, hm⟩ | ⟨s', h', he⟩
  · exact .inl ⟨t ++ tr₀, l, s₀, s', h.trans h₀, h₁, by simp, hu, hm⟩
  · exact .inr ⟨s', h.trans h', he⟩

/-- A source that fails genuinely after a prefix of `bt`'s trace
permits `bt`. -/
theorem BadAfter.improves {s : σ} {p : List ε} {bt : Beh ε} (h : BadAfter S MO s p)
    (hp : bt.HasPrefix p) : ∃ bs, Behaves S s bs ∧ Improves S MO s bt bs := by
  rcases h with h | ⟨s', h', he⟩
  · obtain ⟨tr₀, l, s₀, s', h₀, h₁, e, hu, -⟩ := id h
    have hb : Behaves S s (.ub p) := by
      rw [e]; exact .ub (h₀.trans (Star.single h₁)) hu
    exact ⟨_, hb, .inr (.inl ⟨p, .inl ⟨rfl, h⟩, hp⟩)⟩
  · exact ⟨_, .envBad h' he, .inr (.inl ⟨p, .inr rfl, hp⟩)⟩

end

/-! ## The simulation theorem -/

namespace BSim

variable {MO : σ → Prop} {T : LTS τ ε} {S : LTS σ ε}

/-- Finite target executions are matched, unless the source fails
genuinely after a prefix of the target's trace. -/
theorem star (sim : BSim MO T S) {i : Nat} {t t' : τ} {s : σ} {tr : List ε}
    (h : sim.R i t s) (ht : Star T t tr t') :
    (∃ p, p <+: tr ∧ BadAfter S MO s p) ∨ ∃ i' s', sim.R i' t' s' ∧ Star S s tr s' := by
  induction ht generalizing i s with
  | refl => exact Or.inr ⟨i, s, h, .refl s⟩
  | @step t₁ t₂ t₃ l tr hs _ ih =>
    rcases sim.step h hs with hu | hu | ⟨i₁, s₁, h₁, hst⟩
    · exact Or.inl ⟨[], List.nil_prefix, hu⟩
    · exact Or.inl ⟨l.toList, List.prefix_append _ _, hu⟩
    have hst : Star S s l.toList s₁ := hst.elim Plus.star And.left
    rcases ih h₁ with ⟨p, hp, hb⟩ | ⟨i', s', h', hs'⟩
    · exact Or.inl ⟨l.toList ++ p, List.prefix_append_right_inj _ |>.mpr hp, hb.prepend hst⟩
    · exact Or.inr ⟨i', s', h', hst.trans hs'⟩

/-- From any related pair along an infinite target execution, the source
eventually makes a `Plus` step, or fails genuinely. -/
theorem eventually_plus (sim : BSim MO T S) {t : τ} (x : InfExec T t) :
    ∀ j n v, sim.R j (x.st n) v →
      (∃ m seg, x.traceUpTo m = x.traceUpTo n ++ seg ∧ BadAfter S MO v seg) ∨
      ∃ m seg j' v', n < m ∧ x.traceUpTo m = x.traceUpTo n ++ seg ∧ sim.R j' (x.st m) v' ∧
        Plus S v seg v' := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
  intro n v h
  rcases sim.step h (x.steps n) with hu | hu | ⟨i', s', h', hp | ⟨hst, hlt⟩⟩
  · exact Or.inl ⟨n, [], by simp, hu⟩
  · exact Or.inl ⟨n + 1, _, x.traceUpTo_succ n, hu⟩
  · exact Or.inr ⟨n + 1, _, i', s', by omega, x.traceUpTo_succ n, h', hp⟩
  · rcases ih i' hlt (n + 1) s' h' with ⟨m, seg, ht, hu⟩ | ⟨m, seg, j', v', hnm, ht, hR, hp⟩
    · exact Or.inl ⟨m, _, by rw [ht, x.traceUpTo_succ, List.append_assoc], hu.prepend hst⟩
    · exact Or.inr ⟨m, _, j', v', by omega, by rw [ht, x.traceUpTo_succ, List.append_assoc], hR,
        hst.trans_plus hp⟩

/-- Infinite target executions are matched by infinite source executions
with the same trace, unless the source fails genuinely after a prefix
of it. -/
theorem inf (sim : BSim MO T S) {i : Nat} {t : τ} {s : σ} (h : sim.R i t s) (x : InfExec T t) :
    (∃ m, BadAfter S MO s (x.traceUpTo m)) ∨
    ∃ y : InfExec S s, (∀ k, ∃ n, y.traceUpTo k <+: x.traceUpTo n) ∧
      (∀ N, ∃ k n, N ≤ n ∧ y.traceUpTo k = x.traceUpTo n) := by
  by_cases hA : ∃ m, BadAfter S MO s (x.traceUpTo m)
  · exact Or.inl hA
  refine Or.inr ?_
  let Good : Nat × Nat × σ → Prop := fun c =>
    sim.R c.2.1 (x.st c.1) c.2.2 ∧ Star S s (x.traceUpTo c.1) c.2.2
  let Next : Nat × Nat × σ → (Nat × Nat × σ) × List ε → Prop := fun c q =>
    c.1 < q.1.1 ∧ x.traceUpTo q.1.1 = x.traceUpTo c.1 ++ q.2 ∧
      sim.R q.1.2.1 (x.st q.1.1) q.1.2.2 ∧ Plus S c.2.2 q.2 q.1.2.2
  have hnext : ∀ c, ∃ q, Good c → Next c q := by
    rintro ⟨n, j, v⟩
    by_cases hg : Good (n, j, v)
    · obtain ⟨hR, hst⟩ := hg
      rcases sim.eventually_plus x j n v hR with ⟨m, seg, ht, hu⟩ |
          ⟨m, seg, j', v', hnm, ht, hR', hp⟩
      · exact absurd ⟨m, by rw [ht]; exact hu.prepend hst⟩ hA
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

/-- **`Opt.BSim` gives `Opt.Refines`**, from every related pair. -/
theorem refines (sim : BSim MO T S) {i : Nat} {t : τ} {s : σ} (h : sim.R i t s) :
    Opt.Refines MO T t S s := by
  -- A genuine failure at the end of a matched execution.
  have endBad : ∀ {tr s'} {bt : Beh ε}, Star S s tr s' → BadAfter S MO s' [] → bt.HasPrefix tr →
      ∃ bs, Behaves S s bs ∧ Improves S MO s bt bs := fun hs hb hp => by
    have := hb.prepend hs
    rw [List.append_nil] at this
    exact this.improves hp
  intro bt hb
  cases hb with
  | @term tr t' hst hf =>
    rcases sim.star h hst with ⟨p, hp, hub⟩ | ⟨i', s', h', hs'⟩
    · exact hub.improves hp
    rcases sim.final h' hf with hu | ⟨s'', hs'', hfin⟩
    · exact endBad hs' hu (List.prefix_refl _)
    · exact ⟨.term tr, by simpa using Behaves.term (hs'.trans hs'') hfin, .inl rfl⟩
  | @ub tr t' hst hu =>
    rcases sim.star h hst with ⟨p, hp, hub⟩ | ⟨i', s', h', hs'⟩
    · exact hub.improves hp
    obtain ⟨s'', hs'', hu' | he⟩ := sim.ub h' hu
    · exact ⟨.ub tr, by simpa using Behaves.ub (hs'.trans hs'') hu', .inl rfl⟩
    · exact ⟨.envBad tr, by simpa using Behaves.envBad (hs'.trans hs'') he,
        .inr (.inl ⟨tr, .inr rfl, List.prefix_refl _⟩)⟩
  | @envBad tr t' hst hu =>
    rcases sim.star h hst with ⟨p, hp, hub⟩ | ⟨i', s', h', hs'⟩
    · exact hub.improves hp
    · exact endBad hs' (sim.envBad h' hu) (List.prefix_refl _)
  | @stuck tr t' hst hstk =>
    rcases sim.star h hst with ⟨p, hp, hub⟩ | ⟨i', s', h', hs'⟩
    · exact hub.improves hp
    obtain ⟨hnf, hnu, hnfa, hne, hntp, hns⟩ := hstk
    rcases sim.progress h' hnf hnu hne with hu | ⟨s'', hs'', hstk'⟩ | hfa | htp | ⟨l, t'', hstep⟩
    · exact endBad hs' hu (List.prefix_refl _)
    · exact ⟨.stuck tr, by simpa using Behaves.stuck (hs'.trans hs'') hstk', .inl rfl⟩
    · exact absurd hfa hnfa
    · exact absurd htp hntp
    · exact absurd hstep (hns l t'')
  | @trap tr t' hst htp =>
    rcases sim.star h hst with ⟨p, hp, hub⟩ | ⟨i', s', h', hs'⟩
    · exact hub.improves hp
    rcases sim.trap h' htp with hu | ⟨s'', hs'', htp'⟩
    · exact endBad hs' hu (List.prefix_refl _)
    · exact ⟨.trap tr, by simpa using Behaves.trap (hs'.trans hs'') htp', .inl rfl⟩
  | @fault tr t' hst hfa =>
    rcases sim.star h hst with ⟨p, hp, hub⟩ | ⟨i', s', h', hs'⟩
    · exact hub.improves hp
    · obtain ⟨b, hb, hbp⟩ := Behaves.exists_of_star hs'
      exact ⟨b, hb, .inr (.inr ⟨tr, rfl, hbp⟩)⟩
  | @diverge tr t' hst x hx =>
    rcases sim.star h hst with ⟨p, hp, hub⟩ | ⟨i', s', h', hs'⟩
    · exact hub.improves hp
    rcases sim.inf h' x with ⟨m, hub⟩ | ⟨y, hy1, -⟩
    · rw [x.traceUpTo_silent hx] at hub
      exact endBad hs' hub (List.prefix_refl _)
    · have hy : ∀ n, y.lbl n = none := by
        intro n
        obtain ⟨n', hn'⟩ := hy1 (n + 1)
        rw [x.traceUpTo_silent hx, List.prefix_nil, y.traceUpTo_succ, List.append_eq_nil_iff] at hn'
        cases hl : y.lbl n with
        | none => rfl
        | some e => rw [hl] at hn'; simp at hn'
      exact ⟨.diverge tr, Behaves.diverge hs' y hy, .inl rfl⟩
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
    · refine ⟨.react tr, Behaves.react y fun N => ?_, .inl rfl⟩
      obtain ⟨K, hK⟩ := hx N
      obtain ⟨k, n, hKn, hk⟩ := hy2 K
      have hpre : x.traceUpTo K <+: y.traceUpTo k := hk ▸ x.traceUpTo_mono hKn
      have hlen : (x.traceUpTo K).length = N := by rw [hK, streamTake_length]
      obtain ⟨k', hk'len, hk'⟩ := y.exists_traceUpTo_length (hlen ▸ hpre.length_le)
      refine ⟨k', ?_⟩
      rw [← hK]
      exact (List.prefix_of_prefix_length_le hk' hpre (by omega)).eq_of_length (by omega)

end BSim

namespace MxBSim

variable {T : LTS τ ε} {S : LTS σ ε}

/-- An `Mx` simulation is a simulation with genuine escapes for every
marking: it takes none. -/
def toBSim (sim : MxBSim T S) (MO : σ → Prop) : BSim MO T S where
  R := sim.R
  final h hf := .inr (sim.final h hf)
  ub h hu := by obtain ⟨s', hs, hu'⟩ := sim.ub h hu; exact ⟨s', hs, .inl hu'⟩
  envBad h he := .inr (sim.envBad h he)
  trap h ht := .inr (sim.trap h ht)
  progress h hf hu he := .inr (sim.progress h hf hu he)
  step h hs := .inr (.inr (sim.step h hs))

/-- **No escape through the source's undefined behaviour**: an `Mx`
simulation gives `Opt.Refines MO` for every marking, `fun _ => True`
(every step into undefined behaviour model-only) included. -/
theorem refines_all (sim : MxBSim T S) {i : Nat} {t : τ} {s : σ} (h : sim.R i t s) (MO : σ → Prop) :
    Opt.Refines MO T t S s :=
  (sim.toBSim MO).refines (i := i) h

/-- It gives `Sem.Refines`, the form the chain's links take. -/
theorem refines (sim : MxBSim T S) {i : Nat} {t : τ} {s : σ} (h : sim.R i t s) : Sem.Refines T t S s :=
  (sim.refines_all h fun _ => True).refines

end MxBSim

end VerifiedCC.Proof.Opt
