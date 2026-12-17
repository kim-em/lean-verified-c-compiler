/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Sem.Match

/-!
# Refinement through an event relation: the proofs

The simulation theorem through an event relation (`BSimBy.refines`) and
the composition of `RefinesBy` with `Refines` (`RefinesBy.trans_refines`),
for the definitions of `Sem/Match.lean`, which are kept apart so that
their mutations (docs/design/MUTATIONS.md) reach the tests without these
proofs.
-/

namespace VerifiedCC.Sem

variable {σ τ α ε : Type}

/-! ## Chopped traces -/

section Chop

variable {EM : α → List ε → Prop}

theorem Chop.append {tt ts tt' ts'} (h : Chop EM tt ts) (h' : Chop EM tt' ts') :
    Chop EM (tt ++ tt') (ts ++ ts') := by
  induction h with
  | nil => simpa using h'
  | cons he _ ih => rw [List.cons_append, List.append_assoc]; exact .cons he ih

theorem Chop.ofLbl {l : Option α} {b : List ε} (h : LblBy EM l b) : Chop EM l.toList b := by
  cases l with
  | none => cases h; exact .nil
  | some e => simpa using Chop.cons (EM := EM) h .nil

theorem Chop.nil_left {ts : List ε} (h : Chop EM [] ts) : ts = [] := by cases h; rfl

end Chop

theorem concatUpTo_prefix (w : Nat → List ε) {M M' : Nat} (h : M ≤ M') :
    concatUpTo w M <+: concatUpTo w M' := by
  induction M' with
  | zero => cases Nat.le_zero.mp h; exact List.prefix_refl _
  | succ M' ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact (ih (by omega)).trans (List.prefix_append _ _)
    · exact List.prefix_refl _

/-- The finite prefixes of an infinite execution with infinite trace `tr`
are prefixes of `tr`. -/
theorem InfExec.traceUpTo_eq_streamTake {L : LTS σ ε} {s : σ} {x : InfExec L s} {tr : Nat → ε}
    (hx : ∀ n, ∃ k, x.traceUpTo k = streamTake tr n) (m : Nat) :
    x.traceUpTo m = streamTake tr (x.traceUpTo m).length := by
  obtain ⟨K, hK⟩ := hx m
  have hc := List.prefix_of_prefix_length_le (x.traceUpTo_mono (Nat.le_max_left m K))
    (x.traceUpTo_mono (Nat.le_max_right m K))
    (by rw [hK, streamTake_length]; exact x.length_traceUpTo_le m)
  rw [hK] at hc
  exact eq_streamTake_of_prefix hc

/-- An infinite execution whose traces grow without bound has an infinite
trace, of which its finite traces are prefixes. -/
theorem InfExec.react_of_unbounded {L : LTS σ ε} {s : σ} (y : InfExec L s)
    (hlen : ∀ N, ∃ k, N ≤ (y.traceUpTo k).length) :
    ∃ T : Nat → ε, Behaves L s (.react T) ∧ ∀ k, y.traceUpTo k = streamTake T (y.traceUpTo k).length := by
  let T : Nat → ε := fun n =>
    (y.traceUpTo (Classical.choose (hlen (n + 1))))[n]'(Classical.choose_spec (hlen (n + 1)))
  have key : ∀ k, y.traceUpTo k = streamTake T (y.traceUpTo k).length := by
    intro k
    refine List.ext_getElem (by rw [streamTake_length]) fun i h₁ h₂ => ?_
    simp only [streamTake, List.getElem_map, List.getElem_range, T]
    exact y.traceUpTo_getElem _ _
  refine ⟨T, Behaves.react y fun N => ?_, key⟩
  obtain ⟨k, hk⟩ := hlen N
  obtain ⟨k', hk'len, -⟩ := y.exists_traceUpTo_length hk
  exact ⟨k', by rw [key k', hk'len]⟩

/-- An infinite execution silent from step `n₀` on has the trace of its
first `n₀` steps at every later step. -/
theorem InfExec.traceUpTo_of_silent_from {L : LTS σ ε} {s : σ} (y : InfExec L s) {n₀ : Nat}
    (hn : ∀ m, n₀ ≤ m → y.lbl m = none) : ∀ k, n₀ ≤ k → y.traceUpTo k = y.traceUpTo n₀ := by
  intro k hk
  induction k with
  | zero => cases Nat.le_zero.mp hk; rfl
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hk with h | h
    · rw [y.traceUpTo_succ, hn k (by omega), ih (by omega)]; simp
    · rw [h]

/-! ## The simulation theorem through `EM` -/

section Sim

variable {EM : α → List ε → Prop} {T : LTS τ α} {S : LTS σ ε}

/-- A source that goes wrong after the events a prefix of `bt` has made
through `EM` permits `bt`. -/
theorem BadAfter.improvesBy {s : σ} {p : List α} {q : List ε} {bt : Beh α} (h : BadAfter S s q)
    (hp : bt.HasPrefix p) (hc : Chop EM p q) : ∃ bs, Behaves S s bs ∧ bt.ImprovesBy EM bs := by
  rcases h with h | h
  · exact ⟨_, h, Or.inr (Or.inl ⟨q, Or.inl rfl, p, q, hp, hc, List.prefix_refl _⟩)⟩
  · exact ⟨_, h, Or.inr (Or.inl ⟨q, Or.inr rfl, p, q, hp, hc, List.prefix_refl _⟩)⟩

/-- Finite target executions are matched through `EM`, unless the
source goes wrong after the events of a prefix of the target trace. -/
theorem BSimBy.star (sim : BSimBy EM T S) {i : Nat} {t t' : τ} {s : σ} {tr : List α}
    (h : sim.R i t s) (ht : Star T t tr t') :
    (∃ p q, p <+: tr ∧ Chop EM p q ∧ BadAfter S s q) ∨
      ∃ i' s' ts, sim.R i' t' s' ∧ Star S s ts s' ∧ Chop EM tr ts := by
  induction ht generalizing i s with
  | refl => exact Or.inr ⟨i, s, [], h, .refl s, .nil⟩
  | @step t₁ t₂ t₃ l tr hs _ ih =>
    rcases sim.step h hs with hu | ⟨i₁, s₁, b, hb, h₁, hst⟩
    · exact Or.inl ⟨[], [], List.nil_prefix, .nil, BadAfter.of_silentBad (.refl s) hu⟩
    have hst : Star S s b s₁ := hst.elim Plus.star And.left
    rcases ih h₁ with ⟨p, q, hp, hc, hbad⟩ | ⟨i', s', ts, h', hs', hc⟩
    · exact Or.inl ⟨l.toList ++ p, b ++ q, List.prefix_append_right_inj _ |>.mpr hp,
        (Chop.ofLbl hb).append hc, hbad.prepend hst⟩
    · exact Or.inr ⟨i', s', b ++ ts, h', hst.trans hs', (Chop.ofLbl hb).append hc⟩

/-- From any related pair along an infinite target execution, the source
eventually makes a `Plus` step over the blocks of the target's events
(or silently goes wrong). -/
theorem BSimBy.eventually_plus (sim : BSimBy EM T S) {t : τ} (x : InfExec T t) :
    ∀ j n v, sim.R j (x.st n) v →
      (∃ m tseg seg v'', x.traceUpTo m = x.traceUpTo n ++ tseg ∧ Chop EM tseg seg ∧ Star S v seg v'' ∧
        SilentBad S v'') ∨
      ∃ m tseg seg j' v', n < m ∧ x.traceUpTo m = x.traceUpTo n ++ tseg ∧ Chop EM tseg seg ∧
        sim.R j' (x.st m) v' ∧ Plus S v seg v' := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
  intro n v h
  rcases sim.step h (x.steps n) with hu | ⟨i', s', b, hb, h', hp | ⟨hst, hlt⟩⟩
  · exact Or.inl ⟨n, [], [], v, by simp, .nil, .refl v, hu⟩
  · exact Or.inr ⟨n + 1, _, b, i', s', by omega, x.traceUpTo_succ n, Chop.ofLbl hb, h', hp⟩
  · rcases ih i' hlt (n + 1) s' h' with ⟨m, tseg, seg, v'', ht, hc, hs, hu⟩ |
        ⟨m, tseg, seg, j', v', hnm, ht, hc, hR, hp⟩
    · exact Or.inl ⟨m, _, _, v'', by rw [ht, x.traceUpTo_succ, List.append_assoc],
        (Chop.ofLbl hb).append hc, hst.trans hs, hu⟩
    · exact Or.inr ⟨m, _, _, j', v', by omega, by rw [ht, x.traceUpTo_succ, List.append_assoc],
        (Chop.ofLbl hb).append hc, hR, hst.trans_plus hp⟩

/-- Infinite target executions are matched by infinite source executions
through `EM`, unless the source goes wrong after the events of a prefix:
at checkpoints `c M` (at least `M`) of the target, its trace is chopped
to the concatenation of the first `M` source segments `w`, which are the
traces of the source execution `y`. -/
theorem BSimBy.inf (sim : BSimBy EM T S) {i : Nat} {t : τ} {s : σ} (h : sim.R i t s) (x : InfExec T t) :
    (∃ m q, Chop EM (x.traceUpTo m) q ∧ BadAfter S s q) ∨
    ∃ (y : InfExec S s) (c : Nat → Nat) (w : Nat → List ε), (∀ M, M ≤ c M) ∧
      (∀ M, Chop EM (x.traceUpTo (c M)) (concatUpTo w M)) ∧
      (∀ M, ∃ k, y.traceUpTo k = concatUpTo w M) ∧ (∀ k, ∃ M, y.traceUpTo k <+: concatUpTo w M) := by
  by_cases hA : ∃ m q v'', Chop EM (x.traceUpTo m) q ∧ Star S s q v'' ∧ SilentBad S v''
  · obtain ⟨m, q, v'', hc, hs, hu⟩ := hA
    exact Or.inl ⟨m, q, hc, BadAfter.of_silentBad hs hu⟩
  refine Or.inr ?_
  -- Checkpoints `(n, j, v, q)`: target position, index, source state, source trace.
  let Good : Nat × Nat × σ × List ε → Prop := fun c =>
    sim.R c.2.1 (x.st c.1) c.2.2.1 ∧ Star S s c.2.2.2 c.2.2.1 ∧ Chop EM (x.traceUpTo c.1) c.2.2.2
  let Next : Nat × Nat × σ × List ε → (Nat × Nat × σ × List ε) × List ε → Prop := fun c q =>
    c.1 < q.1.1 ∧ q.1.2.2.2 = c.2.2.2 ++ q.2 ∧ Chop EM (x.traceUpTo q.1.1) q.1.2.2.2 ∧
      sim.R q.1.2.1 (x.st q.1.1) q.1.2.2.1 ∧ Plus S c.2.2.1 q.2 q.1.2.2.1
  have hnext : ∀ c, ∃ q, Good c → Next c q := by
    rintro ⟨n, j, v, tr⟩
    by_cases hg : Good (n, j, v, tr)
    · obtain ⟨hR, hst, hc⟩ := hg
      rcases sim.eventually_plus x j n v hR with ⟨m, tseg, seg, v'', ht, hc', hs, hu⟩ |
          ⟨m, tseg, seg, j', v', hnm, ht, hc', hR', hp⟩
      · exact absurd ⟨m, tr ++ seg, v'', by rw [ht]; exact hc.append hc', hst.trans hs, hu⟩ hA
      · exact ⟨((m, j', v', tr ++ seg), seg), fun _ => ⟨hnm, rfl, by rw [ht]; exact hc.append hc', hR', hp⟩⟩
    · exact ⟨((n, j, v, tr), []), fun h => absurd h hg⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hnext
  obtain ⟨seq, h0, hsucc⟩ : ∃ seq : Nat → Nat × Nat × σ × List ε,
      seq 0 = (0, i, s, []) ∧ ∀ k, seq (k + 1) = (f (seq k)).1 :=
    ⟨fun k => Nat.rec (0, i, s, []) (fun _ c => (f c).1) k, rfl, fun _ => rfl⟩
  have hgood : ∀ k, Good (seq k) := by
    intro k
    induction k with
    | zero =>
      rw [h0]
      show sim.R i (x.st 0) s ∧ Star S s [] s ∧ Chop EM (x.traceUpTo 0) []
      rw [x.start, x.traceUpTo_zero]; exact ⟨h, .refl s, .nil⟩
    | succ k ih =>
      obtain ⟨-, htr, hc, hR, hp⟩ := hf _ ih
      rw [hsucc]
      exact ⟨hR, by rw [htr]; exact ih.2.1.trans hp.star, hc⟩
  have hplus : ∀ k, Plus S (seq k).2.2.1 (f (seq k)).2 (seq (k + 1)).2.2.1 := by
    intro k; rw [hsucc]; exact (hf _ (hgood k)).2.2.2.2
  have hcat : ∀ k, (seq k).2.2.2 = concatUpTo (fun k => (f (seq k)).2) k ∧ k ≤ (seq k).1 := by
    intro k
    induction k with
    | zero => rw [h0]; exact ⟨rfl, Nat.le_refl 0⟩
    | succ k ih =>
      obtain ⟨hlt, htr, -⟩ := hf _ (hgood k)
      rw [hsucc]
      exact ⟨by rw [htr, ih.1]; rfl, by omega⟩
  obtain ⟨y, hy1, hy2⟩ := InfExec.flatten (fun k => (seq k).2.2.1) (fun k => (f (seq k)).2)
    (by rw [h0]) hplus
  refine ⟨y, fun M => (seq M).1, fun k => (f (seq k)).2, fun M => (hcat M).2, fun M => ?_, hy1, hy2⟩
  rw [← (hcat M).1]; exact (hgood M).2.2

/-- **The simulation theorem through `EM`.** A backward simulation through
`EM` implies behaviour refinement through `EM` from every related pair. -/
theorem BSimBy.refines (sim : BSimBy EM T S) {i : Nat} {t : τ} {s : σ} (h : sim.R i t s) :
    RefinesBy EM T t S s := by
  intro bt hb
  cases hb with
  | @term tr t' hst hf =>
    rcases sim.star h hst with ⟨p, q, hp, hc, hub⟩ | ⟨i', s', ts, h', hs', hc⟩
    · exact hub.improvesBy hp hc
    rcases sim.final h' hf with hu | ⟨s'', hs'', hfin⟩
    · exact (BadAfter.of_silentBad hs' hu).improvesBy (List.prefix_refl _) hc
    · exact ⟨.term ts, by simpa using Behaves.term (hs'.trans hs'') hfin, Or.inl hc⟩
  | @ub tr t' hst hu =>
    rcases sim.star h hst with ⟨p, q, hp, hc, hub⟩ | ⟨i', s', ts, h', hs', hc⟩
    · exact hub.improvesBy hp hc
    · exact (BadAfter.of_silentBad hs' (sim.ub h' hu)).improvesBy (List.prefix_refl _) hc
  | @envBad tr t' hst hu =>
    rcases sim.star h hst with ⟨p, q, hp, hc, hub⟩ | ⟨i', s', ts, h', hs', hc⟩
    · exact hub.improvesBy hp hc
    · exact (BadAfter.of_silentBad hs' (sim.envBad h' hu)).improvesBy (List.prefix_refl _) hc
  | @stuck tr t' hst hstk =>
    rcases sim.star h hst with ⟨p, q, hp, hc, hub⟩ | ⟨i', s', ts, h', hs', hc⟩
    · exact hub.improvesBy hp hc
    obtain ⟨hnf, -, hnfa, -, hntp, hns⟩ := hstk
    rcases sim.progress h' hnf with hu | ⟨s'', hs'', hstk'⟩ | hfa | htp | ⟨l, t'', hstep⟩
    · exact (BadAfter.of_silentBad hs' hu).improvesBy (List.prefix_refl _) hc
    · exact ⟨.stuck ts, by simpa using Behaves.stuck (hs'.trans hs'') hstk', Or.inl hc⟩
    · exact absurd hfa hnfa
    · exact absurd htp hntp
    · exact absurd hstep (hns l t'')
  | @trap tr t' hst htp =>
    rcases sim.star h hst with ⟨p, q, hp, hc, hub⟩ | ⟨i', s', ts, h', hs', hc⟩
    · exact hub.improvesBy hp hc
    rcases sim.trap h' htp with hu | ⟨s'', hs'', htp'⟩
    · exact (BadAfter.of_silentBad hs' hu).improvesBy (List.prefix_refl _) hc
    · exact ⟨.trap ts, by simpa using Behaves.trap (hs'.trans hs'') htp', Or.inl hc⟩
  | @fault tr t' hst hfa =>
    rcases sim.star h hst with ⟨p, q, hp, hc, hub⟩ | ⟨i', s', ts, h', hs', hc⟩
    · exact hub.improvesBy hp hc
    · obtain ⟨b, hb, hbp⟩ := Behaves.exists_of_star hs'
      exact ⟨b, hb, Or.inr (Or.inr ⟨tr, ts, rfl, hc, hbp⟩)⟩
  | @diverge tr t' hst x hx =>
    rcases sim.star h hst with ⟨p, q, hp, hc, hub⟩ | ⟨i', s', ts, h', hs', hc⟩
    · exact hub.improvesBy hp hc
    rcases sim.inf h' x with ⟨m, q, hcq, hub⟩ | ⟨y, c, w, -, hcw, -, hy2⟩
    · rw [x.traceUpTo_silent hx] at hcq
      rw [Chop.nil_left hcq] at hub
      have := hub.prepend hs'
      rw [List.append_nil] at this
      exact this.improvesBy (List.prefix_refl _) hc
    · have hy : ∀ n, y.lbl n = none := by
        intro n
        obtain ⟨M, hM⟩ := hy2 (n + 1)
        have hcM := hcw M
        rw [x.traceUpTo_silent hx] at hcM
        rw [Chop.nil_left hcM, List.prefix_nil, y.traceUpTo_succ, List.append_eq_nil_iff] at hM
        cases hl : y.lbl n with
        | none => rfl
        | some e => rw [hl] at hM; simp at hM
      exact ⟨.diverge ts, Behaves.diverge hs' y hy, Or.inl hc⟩
  | @react tr x hx =>
    have hxs := InfExec.traceUpTo_eq_streamTake hx
    rcases sim.inf h x with ⟨m, q, hcq, hub⟩ | ⟨y, c, w, hcM, hcw, hy1, hy2⟩
    · exact hub.improvesBy (show x.traceUpTo m = streamTake tr (x.traceUpTo m).length from hxs m) hcq
    -- The target's checkpoint traces are prefixes of `tr`, as long as wanted.
    have hlong : ∀ n M₁, ∃ M, M₁ ≤ M ∧ n ≤ (x.traceUpTo (c M)).length := by
      intro n M₁
      obtain ⟨K, hK⟩ := hx n
      refine ⟨max M₁ K, Nat.le_max_left _ _, ?_⟩
      have := (x.traceUpTo_mono (Nat.le_trans (Nat.le_max_right M₁ K) (hcM (max M₁ K)))).length_le
      rw [hK, streamTake_length] at this; exact this
    by_cases hev : ∃ n₀, ∀ m, n₀ ≤ m → y.lbl m = none
    · -- The source falls silent: a divergence after `y`'s whole trace.
      obtain ⟨n₀, hn₀⟩ := hev
      have hY := y.traceUpTo_of_silent_from hn₀
      obtain ⟨M₀, hM₀⟩ := hy2 n₀
      have hcw_eq : ∀ M, M₀ ≤ M → concatUpTo w M = y.traceUpTo n₀ := by
        intro M hM
        obtain ⟨k, hk⟩ := hy1 M
        have h₁ : concatUpTo w M <+: y.traceUpTo n₀ := by
          rw [← hk]
          rcases Nat.le_total k n₀ with hk' | hk'
          · exact y.traceUpTo_mono hk'
          · rw [hY k hk']; exact List.prefix_refl _
        have h₂ : y.traceUpTo n₀ <+: concatUpTo w M := hM₀.trans (concatUpTo_prefix w hM)
        exact h₁.eq_of_length (Nat.le_antisymm h₁.length_le h₂.length_le)
      refine ⟨.diverge (y.traceUpTo n₀),
        Behaves.diverge (y.star_traceUpTo n₀) (y.shift n₀) (fun j => hn₀ _ (by omega)), Or.inl ?_⟩
      intro n
      obtain ⟨M, hM, hn⟩ := hlong n M₀
      refine ⟨_, hn, ?_⟩
      rw [← hxs (c M), ← hcw_eq M hM]; exact hcw M
    · -- The source makes events for ever: a reaction.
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
      obtain ⟨ts, hbs, hys⟩ := y.react_of_unbounded hlen
      refine ⟨.react ts, hbs, Or.inl ?_⟩
      intro n
      obtain ⟨k₁, hk₁⟩ := hlen n
      obtain ⟨M₁, hM₁⟩ := hy2 k₁
      obtain ⟨M, hM, hn⟩ := hlong n M₁
      obtain ⟨k, hk⟩ := hy1 M
      refine ⟨_, (y.traceUpTo k).length, hn, ?_, ?_⟩
      · rw [hk]
        exact Nat.le_trans hk₁ ((hM₁.trans (concatUpTo_prefix w hM)).trans (hk ▸ List.prefix_refl _)).length_le
      · rw [← hxs (c M), ← hys k, hk]; exact hcw M

end Sim

/-! ## Composition with `Refines` -/

section Compose

variable {EM : α → List ε → Prop}

/-- A behaviour the same as `bm` through `EM` has, through `EM`, every
prefix of `bm`'s trace. -/
theorem Beh.SameBy.hasPrefixBy {bt : Beh α} {bm : Beh ε} {q : List ε} (h : bt.SameBy EM bm)
    (hq : bm.HasPrefix q) : bt.HasPrefixBy EM q := by
  cases bt <;> cases bm <;> simp only [Beh.SameBy] at h <;>
    first
    | exact False.elim h
    | exact ⟨_, _, List.prefix_refl _, h, hq⟩
    | skip
  · -- react, diverge
    rename_i tt ts
    obtain ⟨k, -, hc⟩ := h 0
    refine ⟨streamTake tt k, ts, ?_, hc, hq⟩
    show streamTake tt k = streamTake tt (streamTake tt k).length
    rw [streamTake_length]
  · -- react, react
    rename_i tt ts
    obtain ⟨k, m, -, hm, hc⟩ := h q.length
    simp only [Beh.HasPrefix] at hq
    refine ⟨_, _, (by rw [streamTake_length] : streamTake tt k = streamTake tt (streamTake tt k).length), hc, ?_⟩
    rw [hq]; exact streamTake_prefix ts hm

theorem Beh.HasPrefixBy.of_prefix {bt : Beh α} {p q : List ε} (h : bt.HasPrefixBy EM p) (hq : q <+: p) :
    bt.HasPrefixBy EM q :=
  let ⟨tt, ts', h₁, h₂, h₃⟩ := h
  ⟨tt, ts', h₁, h₂, hq.trans h₃⟩

/-- `ImprovesBy` followed by `Improves` is `ImprovesBy`. -/
theorem Beh.ImprovesBy.trans_improves {bt : Beh α} {bm bs : Beh ε} (h₁ : bt.ImprovesBy EM bm)
    (h₂ : bm.Improves bs) : bt.ImprovesBy EM bs := by
  rcases h₁ with hs | ⟨tr₁, hbm, hp₁⟩ | ⟨tt, ts, rfl, hc, hp₁⟩
  · rcases h₂ with rfl | ⟨tr₂, hbs, hp₂⟩ | ⟨tr₂, rfl, hp₂⟩
    · exact Or.inl hs
    · exact Or.inr (Or.inl ⟨tr₂, hbs, hs.hasPrefixBy hp₂⟩)
    · cases bt <;> simp only [Beh.SameBy] at hs
      exact Or.inr (Or.inr ⟨_, tr₂, rfl, hs, hp₂⟩)
  · rcases h₂ with rfl | ⟨tr₂, hbs, hp₂⟩ | ⟨tr₂, h, -⟩
    · exact Or.inr (Or.inl ⟨tr₁, hbm, hp₁⟩)
    · have hp : tr₂ <+: tr₁ := by rcases hbm with rfl | rfl <;> exact hp₂
      exact Or.inr (Or.inl ⟨tr₂, hbs, hp₁.of_prefix hp⟩)
    · rcases hbm with rfl | rfl <;> cases h
  · rcases h₂ with rfl | ⟨tr₂, hbs, hp₂⟩ | ⟨tr₂, h, hp₂⟩
    · exact Or.inr (Or.inr ⟨tt, ts, rfl, hc, hp₁⟩)
    · rcases hp₁.comparable hp₂ with h | h
      · exact Or.inr (Or.inr ⟨tt, ts, rfl, hc, by rcases hbs with rfl | rfl <;> exact h⟩)
      · exact Or.inr (Or.inl ⟨tr₂, hbs, tt, ts, List.prefix_refl _, hc, h⟩)
    · subst h
      exact Or.inr (Or.inr ⟨tt, ts, rfl, hc, hp₂.of_prefix hp₁⟩)

/-- Refinement through `EM` followed by refinement is refinement through
`EM`: the target's machine events against an intermediate semantics with
the source's events, then that semantics against the source. -/
theorem RefinesBy.trans_refines {υ : Type} {A : LTS τ α} {B : LTS σ ε} {C : LTS υ ε} {a : τ} {b : σ} {c : υ}
    (h₁ : RefinesBy EM A a B b) (h₂ : Refines B b C c) : RefinesBy EM A a C c := by
  intro bt ht
  obtain ⟨bm, hm, i₁⟩ := h₁ bt ht
  obtain ⟨bs, hs, i₂⟩ := h₂ bm hm
  exact ⟨bs, hs, i₁.trans_improves i₂⟩

end Compose


end VerifiedCC.Sem
