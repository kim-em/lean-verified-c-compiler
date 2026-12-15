/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Sem.Behaviour

/-!
# Backward simulations with a well-founded index

`Sem.BSim` (`Sem/Behaviour.lean`) indexes its relation by `Nat`: a target
step on which the source stutters lowers the index. A `Nat` index must
bound, at the start of a source step, every run of the target that
completes it. For emission's entry code (the prologue of a function called
in, then the first instruction of its entry block) the bound of the second
part is only known state by state: the prologue's flags are unconstrained,
so there is no single bound over its end states. `BSimW` replaces `Nat`
by any type with a well-founded order; `BSimW.refines` is `BSim.refines`'s
proof with well-founded induction in place of `Nat.strongRecOn`.
-/

namespace VerifiedCC.Sem

variable {σ τ ε ι : Type}

/-- A backward simulation from `T` to `S` whose index lies in `ι`,
ordered by the well-founded `lt` (otherwise as `BSim`). -/
structure BSimW (T : LTS τ ε) (S : LTS σ ε) (ι : Type) where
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
    SilentBad S s ∨ ∃ i' s', R i' t' s' ∧
      (Plus S s l.toList s' ∨ (Star S s l.toList s' ∧ lt i' i))

variable {T : LTS τ ε} {S : LTS σ ε}

theorem BSimW.star (sim : BSimW T S ι) {i : ι} {t t' : τ} {s : σ} {tr : List ε}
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

theorem BSimW.eventually_plus (sim : BSimW T S ι) {t : τ} (x : InfExec T t) :
    ∀ j n v, sim.R j (x.st n) v →
      (∃ m seg v'', x.traceUpTo m = x.traceUpTo n ++ seg ∧ Star S v seg v'' ∧ SilentBad S v'') ∨
      ∃ m seg j' v', n < m ∧ x.traceUpTo m = x.traceUpTo n ++ seg ∧ sim.R j' (x.st m) v' ∧
        Plus S v seg v' := by
  intro j
  induction j using sim.wf.induction with
  | h j ih =>
  intro n v h
  rcases sim.step h (x.steps n) with hu | ⟨i', s', h', hp | ⟨hst, hlt⟩⟩
  · exact Or.inl ⟨n, [], v, by simp, .refl v, hu⟩
  · exact Or.inr ⟨n + 1, _, i', s', by omega, x.traceUpTo_succ n, h', hp⟩
  · rcases ih i' hlt (n + 1) s' h' with ⟨m, seg, v'', ht, hs, hu⟩ | ⟨m, seg, j', v', hnm, ht, hR, hp⟩
    · exact Or.inl ⟨m, _, v'', by rw [ht, x.traceUpTo_succ, List.append_assoc], hst.trans hs, hu⟩
    · exact Or.inr ⟨m, _, j', v', by omega, by rw [ht, x.traceUpTo_succ, List.append_assoc], hR,
        hst.trans_plus hp⟩

theorem BSimW.inf (sim : BSimW T S ι) {i : ι} {t : τ} {s : σ} (h : sim.R i t s) (x : InfExec T t) :
    (∃ m, BadAfter S s (x.traceUpTo m)) ∨
    ∃ y : InfExec S s, (∀ k, ∃ n, y.traceUpTo k <+: x.traceUpTo n) ∧
      (∀ N, ∃ k n, N ≤ n ∧ y.traceUpTo k = x.traceUpTo n) := by
  by_cases hA : ∃ m v'', Star S s (x.traceUpTo m) v'' ∧ SilentBad S v''
  · obtain ⟨m, v'', hs, hu⟩ := hA
    exact Or.inl ⟨m, BadAfter.of_silentBad hs hu⟩
  refine Or.inr ?_
  let Good : Nat × ι × σ → Prop := fun c =>
    sim.R c.2.1 (x.st c.1) c.2.2 ∧ Star S s (x.traceUpTo c.1) c.2.2
  let Next : Nat × ι × σ → (Nat × ι × σ) × List ε → Prop := fun c q =>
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
  obtain ⟨seq, h0, hsucc⟩ : ∃ seq : Nat → Nat × ι × σ,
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

/-- **The simulation theorem** for a well-founded index (as `BSim.refines`). -/
theorem BSimW.refines (sim : BSimW T S ι) {i : ι} {t : τ} {s : σ} (h : sim.R i t s) :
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

end VerifiedCC.Sem
