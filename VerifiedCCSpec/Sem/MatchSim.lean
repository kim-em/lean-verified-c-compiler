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
theorem BadAfter.improvesBy {s : σ} {p : List α} {q q' : List ε} {bt : Beh α} (h : BadAfter S s q)
    (hp : bt.HasPrefix p) (hc : Chop EM p q') (hq : q <+: q') :
    ∃ bs, Behaves S s bs ∧ bt.ImprovesBy EM bs := by
  rcases h with h | h
  · exact ⟨_, h, Or.inr (Or.inl ⟨q, Or.inl rfl, p, q', hp, hc, hq⟩)⟩
  · exact ⟨_, h, Or.inr (Or.inl ⟨q, Or.inr rfl, p, q', hp, hc, hq⟩)⟩

/-- Finite target executions are matched through `EM`, unless the
source goes wrong after the events of a prefix of the target trace. -/
theorem BSimBy.star (sim : BSimBy EM T S) {i : Nat} {t t' : τ} {s : σ} {tr : List α}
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

/-- The blocks `w` of the steps of an execution whose infinite trace is
`tt` (a silent step's block is empty) give one block to each event of
`tt`, whose concatenations are those of `w` at every step. -/
theorem blocks_of_steps {L : LTS σ α} {s : σ} {x : InfExec L s} {tt : Nat → α}
    (hx : ∀ n, ∃ k, x.traceUpTo k = streamTake tt n) {w : Nat → List ε} (hw : ∀ n, LblBy EM (x.lbl n) (w n)) :
    ∃ b : Nat → List ε, (∀ i, EM (tt i) (b i)) ∧ ∀ K, concatUpTo w K = concatUpTo b (x.traceUpTo K).length := by
  have hxs := InfExec.traceUpTo_eq_streamTake hx
  have hmono : ∀ {K K'}, K ≤ K' → (x.traceUpTo K).length ≤ (x.traceUpTo K').length :=
    fun h => (x.traceUpTo_mono h).length_le
  -- The step making the `i`-th event: the trace has `i` events before it, `i + 1` after.
  have hex : ∀ i, ∃ K, (x.traceUpTo K).length = i ∧ (x.traceUpTo (K + 1)).length = i + 1 := by
    intro i
    obtain ⟨K₁, hK₁⟩ := hx (i + 1)
    have hl : i + 1 ≤ (x.traceUpTo K₁).length := by rw [hK₁, streamTake_length]; exact Nat.le_refl _
    clear hK₁
    induction K₁ with
    | zero => simp [x.traceUpTo_zero] at hl
    | succ K ih =>
      by_cases h : i + 1 ≤ (x.traceUpTo K).length
      · exact ih h
      · have := x.length_traceUpTo_succ_le K
        exact ⟨K, by omega, by omega⟩
  have huniq : ∀ i K K', (x.traceUpTo K).length = i → (x.traceUpTo (K + 1)).length = i + 1 →
      (x.traceUpTo K').length = i → (x.traceUpTo (K' + 1)).length = i + 1 → K = K' := by
    intro i K K' h₁ h₂ h₃ h₄
    rcases Nat.lt_trichotomy K K' with h | h | h
    · have := hmono (show K + 1 ≤ K' by omega); omega
    · exact h
    · have := hmono (show K' + 1 ≤ K by omega); omega
  let st : Nat → Nat := fun i => Classical.choose (hex i)
  have hst : ∀ i, (x.traceUpTo (st i)).length = i ∧ (x.traceUpTo (st i + 1)).length = i + 1 :=
    fun i => Classical.choose_spec (hex i)
  -- The label of the step making the `i`-th event is `tt i`.
  have hlbl : ∀ i, x.lbl (st i) = some (tt i) := by
    intro i
    obtain ⟨h₁, h₂⟩ := hst i
    have h3 := hxs (st i + 1)
    rw [h₂, x.traceUpTo_succ, hxs (st i), h₁] at h3
    cases hl : x.lbl (st i) with
    | none => rw [x.traceUpTo_succ, hl] at h₂; simp at h₂; omega
    | some e =>
      rw [hl] at h3
      have : streamTake tt (i + 1) = streamTake tt i ++ [tt i] := by simp [streamTake, List.range_succ]
      rw [this] at h3
      simpa using h3
  refine ⟨fun i => w (st i), fun i => by have := hw (st i); rw [hlbl i] at this; exact this, fun K => ?_⟩
  induction K with
  | zero => simp [concatUpTo, x.traceUpTo_zero]
  | succ K ih =>
    show concatUpTo w K ++ w K = _
    rw [ih]
    cases hl : x.lbl K with
    | none =>
      have hwK := hw K; rw [hl] at hwK
      simp only [LblBy] at hwK
      rw [hwK, x.traceUpTo_succ, hl]; simp
    | some e =>
      have hlen : (x.traceUpTo (K + 1)).length = (x.traceUpTo K).length + 1 := by
        rw [x.traceUpTo_succ, hl]; simp
      rw [hlen]
      have := huniq _ K (st (x.traceUpTo K).length) rfl hlen (hst _).1 (hst _).2
      show _ = concatUpTo (fun i => w (st i)) (x.traceUpTo K).length ++ w (st (x.traceUpTo K).length)
      rw [← this]

/-- Infinite target executions are matched by infinite source executions
through `EM`, unless the source goes wrong after the events of a prefix:
each step `n` of the target has a block `w n` of its label, and the
concatenations of the blocks are, at infinitely many steps, the traces of
the source execution `y`, every trace of which they extend. -/
theorem BSimBy.inf (sim : BSimBy EM T S) {i : Nat} {t : τ} {s : σ} (h : sim.R i t s) (x : InfExec T t) :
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
  let Good : Nat × Nat × σ → Prop := fun c =>
    sim.R c.2.1 (x.st c.1) c.2.2 ∧ ∃ q, Chop EM (x.traceUpTo c.1) q ∧ Star S s q c.2.2
  have hnext : ∀ c : Nat × Nat × σ, ∃ r : (Nat × σ) × List ε, Good c →
      LblBy EM (x.lbl c.1) r.2 ∧ sim.R r.1.1 (x.st (c.1 + 1)) r.1.2 ∧
        (Plus S c.2.2 r.2 r.1.2 ∨ (Star S c.2.2 r.2 r.1.2 ∧ r.1.1 < c.2.1)) := by
    rintro ⟨n, j, v⟩
    by_cases hg : Good (n, j, v)
    · obtain ⟨hR, q, hc, hst⟩ := hg
      rcases sim.step hR (x.steps n) with hu | hbad | ⟨j', v', b, hb, hR', hp⟩
      · exact absurd ⟨n, q, v, hc, hst, Or.inl hu⟩ hA
      · exact absurd ⟨n, q, v, hc, hst, Or.inr hbad⟩ hA
      · exact ⟨((j', v'), b), fun _ => ⟨hb, hR', hp⟩⟩
    · exact ⟨((0, v), []), fun h => absurd h hg⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hnext
  obtain ⟨seq, h0, hsucc⟩ : ∃ seq : Nat → Nat × Nat × σ,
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
      (Star S (seq k).2.2 (w k) (seq (k + 1)).2.2 ∧ (seq (k + 1)).2.1 < (seq k).2.1)) := by
    intro k
    have hg : Good (seq k) := ⟨by rw [hfst]; exact (hgood k).1, _, by rw [hfst]; exact (hgood k).2.1,
      (hgood k).2.2⟩
    obtain ⟨hb, -, hp⟩ := hf _ hg
    rw [hfst] at hb
    exact ⟨hb, by rw [hsucc]; exact hp⟩
  -- The index cannot fall for ever: a `Plus` step comes after every step.
  have hplus : ∀ a, ∃ b X, a < b ∧ Plus S (seq a).2.2 X (seq b).2.2 ∧ concatUpTo w b = concatUpTo w a ++ X := by
    intro a
    induction hj : (seq a).2.1 using Nat.strongRecOn generalizing a with
    | ind j ih =>
    rcases (hstep a).2 with hp | ⟨hst, hlt⟩
    · exact ⟨a + 1, w a, by omega, hp, rfl⟩
    · obtain ⟨b, X, hab, hp, hc⟩ := ih _ (hj ▸ hlt) (a + 1) rfl
      exact ⟨b, w a ++ X, by omega, by simpa using hst.trans_plus hp,
        by rw [hc]; show concatUpTo w a ++ w a ++ X = _; rw [List.append_assoc]⟩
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
theorem BSimBy.refines (sim : BSimBy EM T S) {i : Nat} {t : τ} {s : σ} (h : sim.R i t s) :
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

/-! ## Composition with `Refines` -/

section Compose

variable {EM : α → List ε → Prop}

/-- A behaviour the same as `bm` through `EM` has, through `EM`, every
prefix of `bm`'s trace. -/
theorem chop_concatUpTo {tt : Nat → α} {b : Nat → List ε} (hb : ∀ i, EM (tt i) (b i)) (k : Nat) :
    Chop EM (streamTake tt k) (concatUpTo b k) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    have : streamTake tt (k + 1) = streamTake tt k ++ [tt k] := by simp [streamTake, List.range_succ]
    rw [this]
    exact ih.append (by simpa using Chop.cons (EM := EM) (hb k) .nil)

theorem Beh.SameBy.hasPrefixBy {bt : Beh α} {bm : Beh ε} {q : List ε} (h : bt.SameBy EM bm)
    (hq : bm.HasPrefix q) : bt.HasPrefixBy EM q := by
  cases bt <;> cases bm <;> simp only [Beh.SameBy] at h <;>
    first
    | exact False.elim h
    | exact ⟨_, _, List.prefix_refl _, h, hq⟩
    | skip
  · -- react, diverge
    rename_i tt ts
    obtain ⟨b, hb, k, hk, -⟩ := h
    refine ⟨streamTake tt k, ts, ?_, hk ▸ chop_concatUpTo hb k, hq⟩
    show streamTake tt k = streamTake tt (streamTake tt k).length
    rw [streamTake_length]
  · -- react, react
    rename_i tt ts
    obtain ⟨b, hb, hpre, hlen⟩ := h
    obtain ⟨k, hk⟩ := hlen q.length
    simp only [Beh.HasPrefix] at hq
    refine ⟨streamTake tt k, concatUpTo b k,
      (by rw [streamTake_length] : streamTake tt k = streamTake tt (streamTake tt k).length),
      chop_concatUpTo hb k, ?_⟩
    rw [hq, hpre k]; exact streamTake_prefix ts hk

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
