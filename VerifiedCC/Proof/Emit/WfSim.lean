/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Sem.MatchSim

/-!
# Backward simulations through an event relation, with a well-founded index

`Sem.BSimBy` (`Sem/Match.lean`) indexes its relation by `Nat`: a target
step on which the source stutters lowers the index. A `Nat` index must
bound, at the start of a source step, every run of the target that
completes it. For emission's entry code (the prologue of a function called
in, then the first instruction of its entry block) the bound of the second
part is only known state by state: the prologue's flags are unconstrained,
so there is no single bound over its end states. `BSimWBy` replaces `Nat`
by any type with a well-founded order; `BSimWBy.refines` is
`BSimBy.refines`'s proof (`Sem/MatchSim.lean`) with well-founded induction
in place of `Nat.strongRecOn`.
-/

namespace VerifiedCC.Sem

variable {σ τ α ε ι : Type}

/-- A backward simulation from `T` to `S` through `EM` whose index lies
in `ι`, ordered by the well-founded `lt` (otherwise as `BSimBy`). -/
structure BSimWBy (EM : α → List ε → Prop) (T : LTS τ α) (S : LTS σ ε) (ι : Type) where
  lt : ι → ι → Prop
  wf : WellFounded lt
  R : ι → τ → σ → Prop
  final : ∀ {i t s}, R i t s → T.final t → SilentBad S s ∨ ∃ s', Star S s [] s' ∧ S.final s'
  ub : ∀ {i t s}, R i t s → T.ub t → SilentBad S s
  envBad : ∀ {i t s}, R i t s → T.envBad t → SilentBad S s
  trap : ∀ {i t s}, R i t s → T.trap t → SilentBad S s ∨ ∃ s', Star S s [] s' ∧ S.trap s'
  progress : ∀ {i t s}, R i t s → ¬ T.final t →
    SilentBad S s ∨ (∃ s', Star S s [] s' ∧ S.Stuck s') ∨ T.fault t ∨ T.trap t ∨ ∃ l t', T.step t l t'
  step : ∀ {i t s l t'}, R i t s → T.step t l t' →
    SilentBad S s ∨ (∃ b p, LblBy EM l b ∧ p <+: b ∧ BadAfter S s p) ∨ ∃ i' s' b, LblBy EM l b ∧ R i' t' s' ∧
      (Plus S s b s' ∨ (Star S s b s' ∧ lt i' i))

section Sim

variable {EM : α → List ε → Prop} {T : LTS τ α} {S : LTS σ ε}

/-- Finite target executions are matched through `EM`, unless the
source goes wrong after the events of a prefix of the target trace. -/
theorem BSimWBy.star (sim : BSimWBy EM T S ι) {i : ι} {t t' : τ} {s : σ} {tr : List α}
    (h : sim.R i t s) (ht : Star T t tr t') :
    (∃ p q q', p <+: tr ∧ Chop EM p q' ∧ q <+: q' ∧ BadAfter S s q) ∨
      ∃ i' s' ts, sim.R i' t' s' ∧ Star S s ts s' ∧ Chop EM tr ts := by
  induction ht generalizing i s with
  | refl => exact Or.inr ⟨i, s, [], h, .refl s, .nil⟩
  | @step t₁ t₂ t₃ l tr hs _ ih =>
    rcases sim.step h hs with hu | ⟨b, p, hb, hpb, hbad⟩ | ⟨i₁, s₁, b, hb, h₁, hst⟩
    · exact Or.inl ⟨[], [], [], List.nil_prefix, .nil, List.nil_prefix, BadAfter.of_silentBad (.refl s) hu⟩
    · exact Or.inl ⟨l.toList, p, b, List.prefix_append _ _, by simpa using Chop.ofLbl hb, hpb, hbad⟩
    have hst : Star S s b s₁ := hst.elim Plus.star And.left
    rcases ih h₁ with ⟨p, q, q', hp, hc, hq, hbad⟩ | ⟨i', s', ts, h', hs', hc⟩
    · exact Or.inl ⟨l.toList ++ p, b ++ q, b ++ q', List.prefix_append_right_inj _ |>.mpr hp,
        (Chop.ofLbl hb).append hc, List.prefix_append_right_inj _ |>.mpr hq, hbad.prepend hst⟩
    · exact Or.inr ⟨i', s', b ++ ts, h', hst.trans hs', (Chop.ofLbl hb).append hc⟩

/-- Infinite target executions are matched by infinite source executions
through `EM`, unless the source goes wrong after the events of a prefix:
each step `n` of the target has a block `w n` of its label, and the
concatenations of the blocks are, at infinitely many steps, the traces of
the source execution `y`, every trace of which they extend. -/
theorem BSimWBy.inf (sim : BSimWBy EM T S ι) {i : ι} {t : τ} {s : σ} (h : sim.R i t s) (x : InfExec T t) :
    (∃ m q q', Chop EM (x.traceUpTo m) q' ∧ q <+: q' ∧ BadAfter S s q) ∨
    ∃ (y : InfExec S s) (w : Nat → List ε), (∀ n, LblBy EM (x.lbl n) (w n)) ∧
      (∀ M, ∃ M' k, M ≤ M' ∧ y.traceUpTo k = concatUpTo w M') ∧ (∀ k, ∃ M, y.traceUpTo k <+: concatUpTo w M) := by
  by_cases hA : ∃ m q v'', Chop EM (x.traceUpTo m) q ∧ Star S s q v'' ∧
      (SilentBad S v'' ∨ ∃ b p, LblBy EM (x.lbl m) b ∧ p <+: b ∧ BadAfter S v'' p)
  · obtain ⟨m, q, v'', hc, hs, hu | ⟨b, p, hb, hpb, hbad⟩⟩ := hA
    · exact Or.inl ⟨m, q, q, hc, List.prefix_refl _, BadAfter.of_silentBad hs hu⟩
    · refine Or.inl ⟨m + 1, q ++ p, q ++ b, ?_, List.prefix_append_right_inj _ |>.mpr hpb, hbad.prepend hs⟩
      rw [x.traceUpTo_succ]; exact hc.append (Chop.ofLbl hb)
  refine Or.inr ?_
  -- One target step at a time: `(n, j, v)`, the target at step `n`, the index, the source state.
  let Good : Nat × ι × σ → Prop := fun c =>
    sim.R c.2.1 (x.st c.1) c.2.2 ∧ ∃ q, Chop EM (x.traceUpTo c.1) q ∧ Star S s q c.2.2
  have hnext : ∀ c : Nat × ι × σ, ∃ r : (ι × σ) × List ε, Good c →
      LblBy EM (x.lbl c.1) r.2 ∧ sim.R r.1.1 (x.st (c.1 + 1)) r.1.2 ∧
        (Plus S c.2.2 r.2 r.1.2 ∨ (Star S c.2.2 r.2 r.1.2 ∧ sim.lt r.1.1 c.2.1)) := by
    rintro ⟨n, j, v⟩
    by_cases hg : Good (n, j, v)
    · obtain ⟨hR, q, hc, hst⟩ := hg
      rcases sim.step hR (x.steps n) with hu | hbad | ⟨j', v', b, hb, hR', hp⟩
      · exact absurd ⟨n, q, v, hc, hst, Or.inl hu⟩ hA
      · exact absurd ⟨n, q, v, hc, hst, Or.inr hbad⟩ hA
      · exact ⟨((j', v'), b), fun _ => ⟨hb, hR', hp⟩⟩
    · exact ⟨((j, v), []), fun h => absurd h hg⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hnext
  obtain ⟨seq, h0, hsucc⟩ : ∃ seq : Nat → Nat × ι × σ,
      seq 0 = (0, i, s) ∧ ∀ k, seq (k + 1) = (k + 1, (f (seq k)).1.1, (f (seq k)).1.2) :=
    ⟨fun k => Nat.rec (0, i, s) (fun k c => (k + 1, (f c).1.1, (f c).1.2)) k, rfl, fun _ => rfl⟩
  have hfst : ∀ k, (seq k).1 = k := by
    intro k; cases k with
    | zero => rw [h0]
    | succ k => rw [hsucc]
  let w : Nat → List ε := fun k => (f (seq k)).2
  have hgood : ∀ k, sim.R (seq k).2.1 (x.st k) (seq k).2.2 ∧ Chop EM (x.traceUpTo k) (concatUpTo w k) ∧
      Star S s (concatUpTo w k) (seq k).2.2 := by
    intro k
    induction k with
    | zero =>
      rw [h0]; refine ⟨?_, ?_, ?_⟩
      · rw [x.start]; exact h
      · rw [x.traceUpTo_zero]; exact .nil
      · exact .refl s
    | succ k ih =>
      have hg : Good (seq k) := ⟨by rw [hfst]; exact ih.1, _, by rw [hfst]; exact ih.2.1, ih.2.2⟩
      obtain ⟨hb, hR, hp⟩ := hf _ hg
      rw [hfst] at hb hR
      refine ⟨by rw [hsucc]; exact hR, ?_, ?_⟩
      · rw [x.traceUpTo_succ]; exact ih.2.1.append (Chop.ofLbl hb)
      · rw [hsucc]; exact ih.2.2.trans (hp.elim Plus.star And.left)
  have hstep : ∀ k, LblBy EM (x.lbl k) (w k) ∧ (Plus S (seq k).2.2 (w k) (seq (k + 1)).2.2 ∨
      (Star S (seq k).2.2 (w k) (seq (k + 1)).2.2 ∧ sim.lt (seq (k + 1)).2.1 (seq k).2.1)) := by
    intro k
    have hg : Good (seq k) := ⟨by rw [hfst]; exact (hgood k).1, _, by rw [hfst]; exact (hgood k).2.1,
      (hgood k).2.2⟩
    obtain ⟨hb, -, hp⟩ := hf _ hg
    rw [hfst] at hb
    exact ⟨hb, by rw [hsucc]; exact hp⟩
  -- The index cannot fall for ever: a `Plus` step comes after every step.
  have hkey : ∀ j a, (seq a).2.1 = j →
      ∃ b X, a < b ∧ Plus S (seq a).2.2 X (seq b).2.2 ∧ concatUpTo w b = concatUpTo w a ++ X := by
    intro j
    induction j using sim.wf.induction with
    | h j ih =>
    intro a hj
    rcases (hstep a).2 with hp | ⟨hst, hlt⟩
    · exact ⟨a + 1, w a, by omega, hp, rfl⟩
    · obtain ⟨b, X, hab, hp, hc⟩ := ih _ (hj ▸ hlt) (a + 1) rfl
      exact ⟨b, w a ++ X, by omega, by simpa using hst.trans_plus hp,
        by rw [hc]; show concatUpTo w a ++ w a ++ X = _; rw [List.append_assoc]⟩
  have hplus : ∀ a, ∃ b X, a < b ∧ Plus S (seq a).2.2 X (seq b).2.2 ∧ concatUpTo w b = concatUpTo w a ++ X :=
    fun a => hkey _ a rfl
  obtain ⟨nx, hnx⟩ := Classical.axiomOfChoice hplus
  obtain ⟨g, hg0, hgs⟩ : ∃ g : Nat → Nat, g 0 = 0 ∧ ∀ j, g (j + 1) = nx (g j) :=
    ⟨fun j => Nat.rec 0 (fun _ c => nx c) j, rfl, fun _ => rfl⟩
  let W : Nat → List ε := fun j => Classical.choose (hnx (g j))
  have hW : ∀ j, g j < g (j + 1) ∧ Plus S (seq (g j)).2.2 (W j) (seq (g (j + 1))).2.2 ∧
      concatUpTo w (g (j + 1)) = concatUpTo w (g j) ++ W j := by
    intro j; rw [hgs]; exact Classical.choose_spec (hnx (g j))
  have hgW : ∀ j, concatUpTo W j = concatUpTo w (g j) ∧ j ≤ g j := by
    intro j
    induction j with
    | zero => rw [hg0]; exact ⟨rfl, Nat.le_refl 0⟩
    | succ j ih =>
      refine ⟨?_, by have := (hW j).1; omega⟩
      show concatUpTo W j ++ W j = _
      rw [ih.1, (hW j).2.2]
  obtain ⟨y, hy1, hy2⟩ := InfExec.flatten (fun j => (seq (g j)).2.2) W (by rw [hg0, h0]) fun j => (hW j).2.1
  refine ⟨y, w, fun n => (hstep n).1, fun M => ?_, fun k => ?_⟩
  · obtain ⟨k, hk⟩ := hy1 M
    exact ⟨g M, k, (hgW M).2, by rw [hk, (hgW M).1]⟩
  · obtain ⟨M, hM⟩ := hy2 k
    exact ⟨g M, by rw [← (hgW M).1]; exact hM⟩

/-- **The simulation theorem through `EM`.** A backward simulation through
`EM` implies behaviour refinement through `EM` from every related pair. -/
theorem BSimWBy.refines (sim : BSimWBy EM T S ι) {i : ι} {t : τ} {s : σ} (h : sim.R i t s) :
    RefinesBy EM T t S s := by
  intro bt hb
  cases hb with
  | @term tr t' hst hf =>
    rcases sim.star h hst with ⟨p, q, q', hp, hc, hq, hub⟩ | ⟨i', s', ts, h', hs', hc⟩
    · exact hub.improvesBy hp hc hq
    rcases sim.final h' hf with hu | ⟨s'', hs'', hfin⟩
    · exact (BadAfter.of_silentBad hs' hu).improvesBy (List.prefix_refl _) hc (List.prefix_refl _)
    · exact ⟨.term ts, by simpa using Behaves.term (hs'.trans hs'') hfin, Or.inl hc⟩
  | @ub tr t' hst hu =>
    rcases sim.star h hst with ⟨p, q, q', hp, hc, hq, hub⟩ | ⟨i', s', ts, h', hs', hc⟩
    · exact hub.improvesBy hp hc hq
    · exact (BadAfter.of_silentBad hs' (sim.ub h' hu)).improvesBy (List.prefix_refl _) hc (List.prefix_refl _)
  | @envBad tr t' hst hu =>
    rcases sim.star h hst with ⟨p, q, q', hp, hc, hq, hub⟩ | ⟨i', s', ts, h', hs', hc⟩
    · exact hub.improvesBy hp hc hq
    · exact (BadAfter.of_silentBad hs' (sim.envBad h' hu)).improvesBy (List.prefix_refl _) hc (List.prefix_refl _)
  | @stuck tr t' hst hstk =>
    rcases sim.star h hst with ⟨p, q, q', hp, hc, hq, hub⟩ | ⟨i', s', ts, h', hs', hc⟩
    · exact hub.improvesBy hp hc hq
    obtain ⟨hnf, -, hnfa, -, hntp, hns⟩ := hstk
    rcases sim.progress h' hnf with hu | ⟨s'', hs'', hstk'⟩ | hfa | htp | ⟨l, t'', hstep⟩
    · exact (BadAfter.of_silentBad hs' hu).improvesBy (List.prefix_refl _) hc (List.prefix_refl _)
    · exact ⟨.stuck ts, by simpa using Behaves.stuck (hs'.trans hs'') hstk', Or.inl hc⟩
    · exact absurd hfa hnfa
    · exact absurd htp hntp
    · exact absurd hstep (hns l t'')
  | @trap tr t' hst htp =>
    rcases sim.star h hst with ⟨p, q, q', hp, hc, hq, hub⟩ | ⟨i', s', ts, h', hs', hc⟩
    · exact hub.improvesBy hp hc hq
    rcases sim.trap h' htp with hu | ⟨s'', hs'', htp'⟩
    · exact (BadAfter.of_silentBad hs' hu).improvesBy (List.prefix_refl _) hc (List.prefix_refl _)
    · exact ⟨.trap ts, by simpa using Behaves.trap (hs'.trans hs'') htp', Or.inl hc⟩
  | @fault tr t' hst hfa =>
    rcases sim.star h hst with ⟨p, q, q', hp, hc, hq, hub⟩ | ⟨i', s', ts, h', hs', hc⟩
    · exact hub.improvesBy hp hc hq
    · obtain ⟨b, hb, hbp⟩ := Behaves.exists_of_star hs'
      exact ⟨b, hb, Or.inr (Or.inr ⟨tr, ts, rfl, hc, hbp⟩)⟩
  | @diverge tr t' hst x hx =>
    rcases sim.star h hst with ⟨p, q, q', hp, hc, hq, hub⟩ | ⟨i', s', ts, h', hs', hc⟩
    · exact hub.improvesBy hp hc hq
    rcases sim.inf h' x with ⟨m, q, q'', hcq, hqq, hub⟩ | ⟨y, w, hw, -, hy2⟩
    · rw [x.traceUpTo_silent hx] at hcq
      rw [Chop.nil_left hcq, List.prefix_nil] at hqq
      rw [hqq] at hub
      have := hub.prepend hs'
      rw [List.append_nil] at this
      exact this.improvesBy (List.prefix_refl _) hc (List.prefix_refl _)
    · have hw0 : ∀ M, concatUpTo w M = [] := by
        intro M
        induction M with
        | zero => rfl
        | succ M ih =>
          have := hw M; rw [hx M] at this
          show concatUpTo w M ++ w M = []
          simp only [LblBy] at this; rw [ih, this]; rfl
      have hy : ∀ n, y.lbl n = none := by
        intro n
        obtain ⟨M, hM⟩ := hy2 (n + 1)
        rw [hw0, List.prefix_nil, y.traceUpTo_succ, List.append_eq_nil_iff] at hM
        cases hl : y.lbl n with
        | none => rfl
        | some e => rw [hl] at hM; simp at hM
      exact ⟨.diverge ts, Behaves.diverge hs' y hy, Or.inl hc⟩
  | @react tr x hx =>
    have hxs := InfExec.traceUpTo_eq_streamTake hx
    rcases sim.inf h x with ⟨m, q, q', hcq, hqq, hub⟩ | ⟨y, w, hw, hy1, hy2⟩
    · exact hub.improvesBy (show x.traceUpTo m = streamTake tr (x.traceUpTo m).length from hxs m) hcq hqq
    obtain ⟨b, hb, hbw⟩ := blocks_of_steps hx hw
    -- The target's traces are as long as wanted.
    have hlong : ∀ n M₁, ∃ M, M₁ ≤ M ∧ n ≤ (x.traceUpTo M).length := by
      intro n M₁
      obtain ⟨K, hK⟩ := hx n
      refine ⟨max M₁ K, Nat.le_max_left _ _, ?_⟩
      have := (x.traceUpTo_mono (Nat.le_max_right M₁ K)).length_le
      rw [hK, streamTake_length] at this; exact this
    -- Every concatenation of the blocks is a prefix of a trace of `y`.
    have hpre : ∀ k, ∃ k', concatUpTo b k <+: y.traceUpTo k' := by
      intro k
      obtain ⟨M, -, hM⟩ := hlong k 0
      obtain ⟨M', k', hMM', hk'⟩ := hy1 M
      refine ⟨k', ?_⟩
      rw [hk', hbw M']
      exact concatUpTo_prefix b (Nat.le_trans hM ((x.traceUpTo_mono hMM').length_le))
    by_cases hev : ∃ n₀, ∀ m, n₀ ≤ m → y.lbl m = none
    · -- The source falls silent: a divergence after `y`'s whole trace.
      obtain ⟨n₀, hn₀⟩ := hev
      have hY := y.traceUpTo_of_silent_from hn₀
      have hyY : ∀ k', y.traceUpTo k' <+: y.traceUpTo n₀ := by
        intro k'
        rcases Nat.le_total k' n₀ with hk' | hk'
        · exact y.traceUpTo_mono hk'
        · rw [hY k' hk']; exact List.prefix_refl _
      obtain ⟨M₀, hM₀⟩ := hy2 n₀
      let k₀ := (x.traceUpTo M₀).length
      have hbY : ∀ k, k₀ ≤ k → concatUpTo b k = y.traceUpTo n₀ := by
        intro k hk
        obtain ⟨k', hk'⟩ := hpre k
        have h₁ : concatUpTo b k <+: y.traceUpTo n₀ := hk'.trans (hyY k')
        have h₂ : y.traceUpTo n₀ <+: concatUpTo b k := by
          rw [hbw M₀] at hM₀; exact hM₀.trans (concatUpTo_prefix b hk)
        exact h₁.eq_of_length (Nat.le_antisymm h₁.length_le h₂.length_le)
      refine ⟨.diverge (y.traceUpTo n₀),
        Behaves.diverge (y.star_traceUpTo n₀) (y.shift n₀) (fun j => hn₀ _ (by omega)),
        Or.inl ⟨b, hb, k₀, hbY k₀ (Nat.le_refl _), fun j hj => ?_⟩⟩
      have := (hbY (j + 1) (by omega)).trans (hbY j hj).symm
      have h' : concatUpTo b j ++ b j = concatUpTo b j ++ [] := by rw [List.append_nil]; exact this
      exact List.append_cancel_left h'
    · -- The source makes events for ever: a reaction.
      have hinf : ∀ n, ∃ m, n ≤ m ∧ y.lbl m ≠ none :=
        fun n => Classical.byContradiction fun hc => by
          exact hev ⟨n, fun m hm => Classical.byContradiction fun hl => hc ⟨m, hm, hl⟩⟩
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
      obtain ⟨ts, hbs, hys⟩ := y.react_of_unbounded hlen
      refine ⟨.react ts, hbs, Or.inl ⟨b, hb, fun k => ?_, fun n => ?_⟩⟩
      · obtain ⟨k', hk'⟩ := hpre k
        rw [hys k'] at hk'
        exact eq_streamTake_of_prefix hk'
      · obtain ⟨k₁, hk₁⟩ := hlen n
        obtain ⟨M₁, hM₁⟩ := hy2 k₁
        refine ⟨(x.traceUpTo M₁).length, ?_⟩
        rw [← hbw M₁]; exact Nat.le_trans hk₁ hM₁.length_le


end Sim

end VerifiedCC.Sem
