/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.ImageGuarantee
import VerifiedCCSpec.Sem.MatchSim

/-!
# Splitting traces, executions and behaviours at a finite prefix

Generic lemmas for the proof of `ToImageStatement` (#240 S3).

* A chop of `a ++ b` is a chop of `a` followed by one of `b`
  (`chop_append_inv`).
* A finite execution over `p ++ e :: q` passes through a step labelled
  `e` after `p` (`star_split`).
* `prependBeh` composes (`prependBeh_append`) and is undone
  (`hasPrefix_prepend_inv`).
* A behaviour `prependBeh (p ++ [e]) b` is a finite execution over `p`,
  then a step labelled `e`, then `b` (`behaves_split`, in all eight
  cases of `Behaves`). The seven finite-trace cases, silent divergence
  included, split their finite execution with `star_split`; the
  reactive case splits its infinite execution with `InfExec.shift`. The
  converse is `behaves_prepend`.
* `Beh.SameBy` splits at a finite target prefix `tp` into a chop of `tp`
  and a match of the rest (`sameBy_split`). `Beh.HasPrefixBy` either
  covers the source prefix within a chop of some prefix of `tp`, or
  factors it into a chop of all of `tp` followed by a prefix matched by
  the rest (`hasPrefixBy_split`).
-/

namespace VerifiedCC.Sem

open VerifiedCC.Main (prependBeh)

variable {σ α ε : Type} {L : LTS σ ε} {R : α → List ε → Prop}

/-! ## Lists, streams and concatenations -/

theorem streamTake_succ (t : Nat → ε) (n : Nat) : streamTake t (n + 1) = streamTake t n ++ [t n] := by
  simp [streamTake, List.range_succ]

theorem streamTake_add (t : Nat → ε) (m n : Nat) :
    streamTake t (m + n) = streamTake t m ++ streamTake (fun i => t (i + m)) n := by
  induction n with
  | zero => simp [streamTake]
  | succ n ih => rw [← Nat.add_assoc, streamTake_succ, ih, streamTake_succ, List.append_assoc, Nat.add_comm n m]

theorem concatUpTo_add (b : Nat → List ε) (m k : Nat) :
    concatUpTo b (m + k) = concatUpTo b m ++ concatUpTo (fun i => b (i + m)) k := by
  induction k with
  | zero => simp [concatUpTo]
  | succ k ih => rw [← Nat.add_assoc, concatUpTo, ih, concatUpTo, List.append_assoc, Nat.add_comm k m]

theorem concatUpTo_stable {b : Nat → List ε} {k : Nat} (hb : ∀ i, k ≤ i → b i = []) :
    ∀ m, k ≤ m → concatUpTo b m = concatUpTo b k := by
  intro m hm
  induction m with
  | zero => cases Nat.le_zero.mp hm; rfl
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hm with h | h
    · rw [concatUpTo, hb m (by omega), ih (by omega), List.append_nil]
    · rw [h]

theorem prefix_append_cases {tr ts ts₂ : List ε} (h : tr <+: ts ++ ts₂) :
    tr <+: ts ∨ ∃ r, tr = ts ++ r ∧ r <+: ts₂ := by
  rcases Nat.le_total tr.length ts.length with hl | hl
  · exact Or.inl (List.prefix_of_prefix_length_le h (List.prefix_append ts ts₂) hl)
  · obtain ⟨r, rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append ts ts₂) h hl
    exact Or.inr ⟨r, rfl, (List.prefix_append_right_inj ts).mp h⟩

/-! ## Chops -/

theorem chop_append {a b : List α} {t₁ t₂ : List ε} (h₁ : Chop R a t₁) (h₂ : Chop R b t₂) :
    Chop R (a ++ b) (t₁ ++ t₂) :=
  h₁.append h₂

theorem chop_append_inv : ∀ {a b : List α} {t : List ε}, Chop R (a ++ b) t →
    ∃ t₁ t₂, t = t₁ ++ t₂ ∧ Chop R a t₁ ∧ Chop R b t₂
  | [], _, t, h => ⟨[], t, rfl, .nil, by simpa using h⟩
  | x :: a, b, t, h => by
    cases h with
    | cons he hc =>
      obtain ⟨t₁, t₂, rfl, h₁, h₂⟩ := chop_append_inv hc
      exact ⟨_ ++ t₁, t₂, (List.append_assoc _ _ _).symm, .cons he h₁, h₂⟩

/-! ## Finite executions -/

theorem star_split {s s'' : σ} {p q : List ε} {e : ε} (h : Star L s (p ++ e :: q) s'') :
    ∃ c c', Star L s p c ∧ L.step c (some e) c' ∧ Star L c' q s'' := by
  generalize hpq : p ++ e :: q = t at h
  induction h generalizing p with
  | refl => simp at hpq
  | @step s₁ s₂ s₃ l tr hs hst ih =>
    cases l with
    | none =>
      obtain ⟨c, c', h₁, h₂, h₃⟩ := ih (by simpa using hpq)
      exact ⟨c, c', by simpa using Star.step hs h₁, h₂, h₃⟩
    | some e' =>
      cases p with
      | nil =>
        simp only [List.nil_append, Option.toList_some, List.cons_append, List.cons.injEq] at hpq
        obtain ⟨rfl, rfl⟩ := hpq
        exact ⟨s₁, s₂, .refl _, hs, hst⟩
      | cons x p =>
        simp only [List.cons_append, Option.toList_some, List.nil_append, List.cons.injEq] at hpq
        obtain ⟨rfl, hpq⟩ := hpq
        obtain ⟨c, c', h₁, h₂, h₃⟩ := ih hpq
        exact ⟨c, c', by simpa using Star.step hs h₁, h₂, h₃⟩

/-! ## `prependBeh` -/

/-- The trace of `prependBeh p (.react t)`. -/
def preStream (p : List ε) (t : Nat → ε) : Nat → ε :=
  fun i => if h : i < p.length then p[i] else t (i - p.length)

theorem prependBeh_react (p : List ε) (t : Nat → ε) : prependBeh p (.react t) = .react (preStream p t) := rfl

theorem preStream_add (p : List ε) (t : Nat → ε) (i : Nat) : preStream p t (i + p.length) = t i := by
  simp [preStream, show ¬ (i + p.length < p.length) by omega]

theorem streamTake_preStream (p : List ε) (t : Nat → ε) (n : Nat) :
    streamTake (preStream p t) (p.length + n) = p ++ streamTake t n := by
  rw [streamTake_add]
  congr 1
  · refine List.ext_getElem (by simp [streamTake_length]) fun i h₁ h₂ => ?_
    simp [streamTake, preStream, h₂]
  · simp only [preStream_add]

theorem preStream_append (p q : List ε) (t : Nat → ε) :
    preStream (p ++ q) t = preStream p (preStream q t) := by
  funext i
  simp only [preStream, List.length_append]
  by_cases h₁ : i < p.length
  · simp [h₁, List.getElem_append_left, show i < p.length + q.length by omega]
  · by_cases h₂ : i < p.length + q.length
    · simp [h₁, h₂, List.getElem_append_right (Nat.le_of_not_lt h₁), show i - p.length < q.length by omega]
    · simp [h₁, h₂, show ¬ i - p.length < q.length by omega, Nat.sub_sub]

/-- A stream that starts with `p` is `p` followed by its suffix. -/
theorem preStream_shift {p : List ε} {t : Nat → ε} (hp : p = streamTake t p.length) :
    preStream p (fun i => t (i + p.length)) = t := by
  funext i
  simp only [preStream]
  split
  · rename_i h
    rw [List.getElem_of_eq hp]
    simp [streamTake]
  · congr 1; omega

theorem prependBeh_nil (b : Beh ε) : prependBeh [] b = b := by
  cases b <;> simp [prependBeh]

theorem prependBeh_append {b : Beh ε} {p q : List ε} :
    prependBeh (p ++ q) b = prependBeh p (prependBeh q b) := by
  cases b <;> simp only [prependBeh, List.append_assoc]
  exact congrArg Beh.react (preStream_append p q _)

theorem hasPrefix_nil (b : Beh ε) : b.HasPrefix [] := by
  cases b <;> simp [Beh.HasPrefix, streamTake]

theorem hasPrefix_prepend {b : Beh ε} {p q : List ε} :
    (prependBeh p b).HasPrefix (p ++ q) ↔ b.HasPrefix q := by
  cases b with
  | react t =>
    simp only [prependBeh_react, Beh.HasPrefix, List.length_append, streamTake_preStream]
    simp
  | _ t => simp [prependBeh, Beh.HasPrefix]

theorem hasPrefix_prepend_inv {b : Beh ε} {p q : List ε} (h : b.HasPrefix (p ++ q)) :
    ∃ b', b = prependBeh p b' ∧ b'.HasPrefix q := by
  cases b with
  | react t =>
    simp only [Beh.HasPrefix, List.length_append] at h
    have hp : p = streamTake t p.length :=
      eq_streamTake_of_prefix (h ▸ List.prefix_append p q : p <+: streamTake t (p.length + q.length))
    refine ⟨.react fun i => t (i + p.length), by rw [prependBeh_react, preStream_shift hp], ?_⟩
    simp only [Beh.HasPrefix]
    rw [streamTake_add, ← hp] at h
    exact List.append_cancel_left h
  | term t => obtain ⟨r, rfl⟩ := h; exact ⟨.term (q ++ r), by simp [prependBeh], List.prefix_append _ _⟩
  | fault t => obtain ⟨r, rfl⟩ := h; exact ⟨.fault (q ++ r), by simp [prependBeh], List.prefix_append _ _⟩
  | ub t => obtain ⟨r, rfl⟩ := h; exact ⟨.ub (q ++ r), by simp [prependBeh], List.prefix_append _ _⟩
  | trap t => obtain ⟨r, rfl⟩ := h; exact ⟨.trap (q ++ r), by simp [prependBeh], List.prefix_append _ _⟩
  | envBad t => obtain ⟨r, rfl⟩ := h; exact ⟨.envBad (q ++ r), by simp [prependBeh], List.prefix_append _ _⟩
  | stuck t => obtain ⟨r, rfl⟩ := h; exact ⟨.stuck (q ++ r), by simp [prependBeh], List.prefix_append _ _⟩
  | diverge t => obtain ⟨r, rfl⟩ := h; exact ⟨.diverge (q ++ r), by simp [prependBeh], List.prefix_append _ _⟩

/-! ## Infinite executions -/

/-- One step followed by an infinite execution. -/
def InfExec.cons {s s' : σ} {l : Option ε} (hs : L.step s l s') (y : InfExec L s') : InfExec L s where
  st | 0 => s | n + 1 => y.st n
  lbl | 0 => l | n + 1 => y.lbl n
  start := rfl
  steps
    | 0 => by simpa [y.start] using hs
    | n + 1 => y.steps n

theorem InfExec.traceUpTo_cons {s s' : σ} {l : Option ε} (hs : L.step s l s') (y : InfExec L s') (k : Nat) :
    (InfExec.cons hs y).traceUpTo (k + 1) = l.toList ++ y.traceUpTo k := by
  induction k with
  | zero => rw [InfExec.traceUpTo_succ, InfExec.traceUpTo_zero, y.traceUpTo_zero]; simp; rfl
  | succ k ih => rw [InfExec.traceUpTo_succ, ih, y.traceUpTo_succ, List.append_assoc]; rfl

theorem InfExec.traceUpTo_shift {s : σ} (x : InfExec L s) (m k : Nat) :
    x.traceUpTo (m + k) = x.traceUpTo m ++ (x.shift m).traceUpTo k := by
  induction k with
  | zero => simp [InfExec.traceUpTo_zero]
  | succ k ih => rw [← Nat.add_assoc, x.traceUpTo_succ, ih, InfExec.traceUpTo_succ, List.append_assoc]; rfl

/-- An infinite execution with a further event has a first step at which that event is made. -/
theorem InfExec.exists_event {s : σ} (x : InfExec L s) {N : Nat} :
    ∀ {k}, N + 1 ≤ (x.traceUpTo k).length → ∃ j, (x.traceUpTo j).length = N ∧ x.lbl j ≠ none := by
  intro k
  induction k with
  | zero => simp [x.traceUpTo_zero]
  | succ k ih =>
    intro h
    by_cases hk : N + 1 ≤ (x.traceUpTo k).length
    · exact ih hk
    · have h₁ := x.length_traceUpTo_succ_le k
      refine ⟨k, by omega, fun hl => ?_⟩
      rw [x.traceUpTo_succ, hl] at h
      simp at h; omega

/-! ## Behaviours -/

theorem behaves_step {s s' : σ} {l : Option ε} {b : Beh ε} (hs : L.step s l s') (h : Behaves L s' b) :
    Behaves L s (prependBeh l.toList b) := by
  cases h with
  | term hst hf => exact .term (Star.step hs hst) hf
  | ub hst hf => exact .ub (Star.step hs hst) hf
  | envBad hst hf => exact .envBad (Star.step hs hst) hf
  | fault hst hf => exact .fault (Star.step hs hst) hf
  | trap hst hf => exact .trap (Star.step hs hst) hf
  | stuck hst hf => exact .stuck (Star.step hs hst) hf
  | diverge hst x hx => exact .diverge (Star.step hs hst) x hx
  | @react t x hx =>
    rw [prependBeh_react]
    refine .react (InfExec.cons hs x) fun n => ?_
    cases l with
    | none =>
      obtain ⟨k, hk⟩ := hx n
      refine ⟨k + 1, ?_⟩
      rw [InfExec.traceUpTo_cons, hk]
      simp only [Option.toList_none, List.nil_append]
      congr 1
    | some e =>
      cases n with
      | zero => exact ⟨0, by simp [InfExec.traceUpTo_zero, streamTake]⟩
      | succ n =>
        obtain ⟨k, hk⟩ := hx n
        refine ⟨k + 1, ?_⟩
        rw [InfExec.traceUpTo_cons, hk, Nat.add_comm n 1]
        exact (streamTake_preStream [e] t n).symm

theorem behaves_prepend {s c : σ} {p : List ε} {b : Beh ε} (hst : Star L s p c) (h : Behaves L c b) :
    Behaves L s (prependBeh p b) := by
  induction hst with
  | refl => rwa [prependBeh_nil]
  | step hs _ ih => rw [prependBeh_append]; exact behaves_step hs (ih h)

theorem behaves_split {s : σ} {p : List ε} {e : ε} {b : Beh ε} (h : Behaves L s (prependBeh (p ++ [e]) b)) :
    ∃ c c', Star L s p c ∧ L.step c (some e) c' ∧ Behaves L c' b := by
  cases b with
  | react t =>
    rw [prependBeh_react] at h
    cases h with
    | react x hx =>
      have key := InfExec.traceUpTo_eq_streamTake hx
      have hF : ∀ n, streamTake (preStream (p ++ [e]) t) (p.length + 1 + n) = p ++ [e] ++ streamTake t n := by
        intro n; rw [← streamTake_preStream]; simp
      -- The first `p.length + 1` events are `p ++ [e]`.
      have hpe : streamTake (preStream (p ++ [e]) t) (p.length + 1) = p ++ [e] := by
        simpa [streamTake] using hF 0
      have hp : streamTake (preStream (p ++ [e]) t) p.length = p := by
        rw [streamTake_succ] at hpe
        exact (List.append_inj hpe (by simp [streamTake_length])).1
      obtain ⟨K, hK⟩ := hx (p.length + 1)
      obtain ⟨j, hj, hl⟩ := x.exists_event (N := p.length) (k := K) (by simp [hK, streamTake_length])
      have htj : x.traceUpTo j = p := by rw [key j, hj, hp]
      obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.mp hl
      have htj1 : x.traceUpTo (j + 1) = p ++ [e'] := by rw [x.traceUpTo_succ, htj, he']; rfl
      have hee : e' = e := by
        have := key (j + 1)
        rw [htj1] at this
        simp only [List.length_append, List.length_singleton] at this
        rw [hpe] at this
        simpa using this
      subst hee
      refine ⟨x.st j, x.st (j + 1), htj ▸ x.star_traceUpTo j, he' ▸ x.steps j, ?_⟩
      -- The rest of the execution has the trace `t`.
      have ykey : ∀ k, (x.shift (j + 1)).traceUpTo k = streamTake t ((x.shift (j + 1)).traceUpTo k).length := by
        intro k
        have h₁ := key (j + 1 + k)
        rw [x.traceUpTo_shift, htj1, List.length_append, List.length_append, List.length_singleton, hF] at h₁
        exact List.append_cancel_left h₁
      refine .react (x.shift (j + 1)) fun n => ?_
      obtain ⟨K', hK'⟩ := hx (p.length + 1 + n)
      have hlen : p.length + 1 + n ≤ (x.traceUpTo (j + 1 + K')).length := by
        have := (x.traceUpTo_mono (show K' ≤ j + 1 + K' by omega)).length_le
        rw [hK', streamTake_length] at this; exact this
      rw [x.traceUpTo_shift, htj1] at hlen
      simp only [List.length_append, List.length_singleton] at hlen
      obtain ⟨k', hk', -⟩ := (x.shift (j + 1)).exists_traceUpTo_length (N := n) (k := K') (by omega)
      exact ⟨k', by rw [ykey k', hk']⟩
  | term t =>
    simp only [prependBeh, List.append_assoc, List.singleton_append] at h
    cases h with
    | term hst hf => obtain ⟨c, c', h₁, h₂, h₃⟩ := star_split hst; exact ⟨c, c', h₁, h₂, .term h₃ hf⟩
  | ub t =>
    simp only [prependBeh, List.append_assoc, List.singleton_append] at h
    cases h with
    | ub hst hf => obtain ⟨c, c', h₁, h₂, h₃⟩ := star_split hst; exact ⟨c, c', h₁, h₂, .ub h₃ hf⟩
  | envBad t =>
    simp only [prependBeh, List.append_assoc, List.singleton_append] at h
    cases h with
    | envBad hst hf => obtain ⟨c, c', h₁, h₂, h₃⟩ := star_split hst; exact ⟨c, c', h₁, h₂, .envBad h₃ hf⟩
  | fault t =>
    simp only [prependBeh, List.append_assoc, List.singleton_append] at h
    cases h with
    | fault hst hf => obtain ⟨c, c', h₁, h₂, h₃⟩ := star_split hst; exact ⟨c, c', h₁, h₂, .fault h₃ hf⟩
  | trap t =>
    simp only [prependBeh, List.append_assoc, List.singleton_append] at h
    cases h with
    | trap hst hf => obtain ⟨c, c', h₁, h₂, h₃⟩ := star_split hst; exact ⟨c, c', h₁, h₂, .trap h₃ hf⟩
  | stuck t =>
    simp only [prependBeh, List.append_assoc, List.singleton_append] at h
    cases h with
    | stuck hst hf => obtain ⟨c, c', h₁, h₂, h₃⟩ := star_split hst; exact ⟨c, c', h₁, h₂, .stuck h₃ hf⟩
  | diverge t =>
    simp only [prependBeh, List.append_assoc, List.singleton_append] at h
    cases h with
    | diverge hst y hy => obtain ⟨c, c', h₁, h₂, h₃⟩ := star_split hst; exact ⟨c, c', h₁, h₂, .diverge h₃ y hy⟩

/-! ## Matching through `R` -/

theorem sameBy_split {tp : List α} {bt : Beh α} {bs : Beh ε} (h : Beh.SameBy R (prependBeh tp bt) bs) :
    ∃ ts bs', Chop R tp ts ∧ bs = prependBeh ts bs' ∧ Beh.SameBy R bt bs' := by
  cases bt with
  | react tt =>
    rw [prependBeh_react] at h
    have hstp : streamTake (preStream tp tt) tp.length = tp := by
      simpa [streamTake] using streamTake_preStream tp tt 0
    have hbtp : ∀ {b : Nat → List ε}, (∀ i, R (preStream tp tt i) (b i)) → ∀ i, R (tt i) (b (i + tp.length)) :=
      fun hb i => by simpa [preStream_add] using hb (i + tp.length)
    have hchop : ∀ {b : Nat → List ε}, (∀ i, R (preStream tp tt i) (b i)) → Chop R tp (concatUpTo b tp.length) :=
      fun hb => by have h := chop_concatUpTo hb tp.length; rwa [hstp] at h
    cases bs with
    | react ts =>
      obtain ⟨b, hb, hpre, hlen⟩ := h
      have hts₁ := hpre tp.length
      refine ⟨concatUpTo b tp.length, .react fun i => ts (i + (concatUpTo b tp.length).length), hchop hb,
        by rw [prependBeh_react, preStream_shift hts₁], fun i => b (i + tp.length), hbtp hb, fun k => ?_, fun n => ?_⟩
      · have h₁ := hpre (tp.length + k)
        rw [concatUpTo_add, List.length_append, streamTake_add, ← hts₁] at h₁
        exact List.append_cancel_left h₁
      · obtain ⟨K, hK⟩ := hlen (n + (concatUpTo b tp.length).length)
        have h₁ := (concatUpTo_prefix b (show K ≤ tp.length + K by omega)).length_le
        rw [concatUpTo_add, List.length_append] at h₁
        exact ⟨K, by omega⟩
    | diverge ts =>
      obtain ⟨b, hb, k, rfl, hk⟩ := h
      refine ⟨concatUpTo b tp.length, .diverge (concatUpTo (fun i => b (i + tp.length)) (k - tp.length)),
        hchop hb, ?_, fun i => b (i + tp.length), hbtp hb, k - tp.length, rfl, fun i hi => hk _ (by omega)⟩
      simp only [prependBeh]
      rw [← concatUpTo_add, concatUpTo_stable hk (tp.length + (k - tp.length)) (by omega)]
    | _ ts => exact h.elim
  | _ tt =>
    cases bs <;> simp only [prependBeh, Beh.SameBy] at h <;> first
      | exact h.elim
      | obtain ⟨t₁, t₂, rfl, h₁, h₂⟩ := chop_append_inv h
        first
        | exact ⟨t₁, .term t₂, h₁, rfl, h₂⟩
        | exact ⟨t₁, .fault t₂, h₁, rfl, h₂⟩
        | exact ⟨t₁, .ub t₂, h₁, rfl, h₂⟩
        | exact ⟨t₁, .trap t₂, h₁, rfl, h₂⟩
        | exact ⟨t₁, .envBad t₂, h₁, rfl, h₂⟩
        | exact ⟨t₁, .stuck t₂, h₁, rfl, h₂⟩
        | exact ⟨t₁, .diverge t₂, h₁, rfl, h₂⟩

theorem hasPrefixBy_split {tp : List α} {bt : Beh α} {tr : List ε}
    (h : Beh.HasPrefixBy R (prependBeh tp bt) tr) :
    (∃ tt ts, tt <+: tp ∧ Chop R tt ts ∧ tr <+: ts) ∨
      ∃ ts tr', Chop R tp ts ∧ tr = ts ++ tr' ∧ Beh.HasPrefixBy R bt tr' := by
  obtain ⟨tt, ts', hpt, hc, htr⟩ := h
  have htp : (prependBeh tp bt).HasPrefix tp := by
    simpa using (hasPrefix_prepend (q := []) (b := bt) (p := tp)).mpr (hasPrefix_nil bt)
  rcases hpt.comparable htp with hle | hle
  · exact Or.inl ⟨tt, ts', hle, hc, htr⟩
  · obtain ⟨u, rfl⟩ := hle
    obtain ⟨ts, ts₂, rfl, h₁, h₂⟩ := chop_append_inv hc
    rcases prefix_append_cases htr with htr | ⟨r, rfl, hr⟩
    · exact Or.inl ⟨tp, ts, List.prefix_refl _, h₁, htr⟩
    · exact Or.inr ⟨ts, r, h₁, rfl, u, ts₂, hasPrefix_prepend.mp hpt, h₂, hr⟩

theorem hasPrefixBy_prepend {tp : List α} {ts tr : List ε} {bt : Beh α} (hc : Chop R tp ts)
    (h : Beh.HasPrefixBy R bt tr) : Beh.HasPrefixBy R (prependBeh tp bt) (ts ++ tr) := by
  obtain ⟨tt, ts', h₁, h₂, h₃⟩ := h
  exact ⟨tp ++ tt, ts ++ ts', hasPrefix_prepend.mpr h₁, chop_append hc h₂, (List.prefix_append_right_inj ts).mpr h₃⟩

end VerifiedCC.Sem
