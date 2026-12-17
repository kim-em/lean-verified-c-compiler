/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Sem.Match

/-!
# Tests of refinement through an event relation

The definitions of `VerifiedCCSpec/Sem/Match.lean` (`Chop`, `Beh.SameBy`,
`Beh.HasPrefixBy`, `Beh.ImprovesBy`), checked directly: this file imports
only them, so the mutations of docs/design/MUTATIONS.md (*Refinement
through an event relation*) reach these tests without the simulation
proofs of `Sem/MatchSim.lean`.

* With the single-event relation `b = [a]` they are `Improves`
  (`chop_single_iff`, `sameBy_single_iff`, `improvesBy_single_iff`).
* With `EMz` (target event `0` matches no source event, `100` the two
  events `5, 6`, `n + 1` the event `n`): erased events, blocks, the
  infinite cases (events at different rates included), and the
  undefined-behaviour and fault cases of `ImprovesBy`.
* With `EMc`: an infinite trace needs one assignment of blocks, not a
  chopping of each prefix on its own (`not_sameBy_incoherent`).
-/

namespace VerifiedCC.Sem.MatchTests

open VerifiedCC.Sem

/-! ## The single-event relation gives back `Improves` -/

section Single

variable {ε : Type}

theorem chop_single_iff {tt ts : List ε} : Chop (fun a b => b = [a]) tt ts ↔ tt = ts := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons he _ ih => subst he; rw [ih]; rfl
  · rintro rfl
    induction tt with
    | nil => exact .nil
    | cons e tt ih => exact .cons (b := [e]) rfl ih

theorem concatUpTo_single {tt : Nat → ε} {b : Nat → List ε} (hb : ∀ i, b i = [tt i]) (k : Nat) :
    concatUpTo b k = streamTake tt k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show concatUpTo b k ++ b k = _
    rw [ih, hb k]; simp [streamTake, List.range_succ]

theorem sameBy_single_iff {bt bs : Beh ε} : bt.SameBy (fun a b => b = [a]) bs ↔ bt = bs := by
  constructor
  · intro h
    cases bt <;> cases bs <;> simp only [Beh.SameBy, chop_single_iff] at h <;>
      first
      | exact False.elim h
      | rw [h]
      | skip
    · -- react, diverge: every event's block is the event itself, never empty.
      obtain ⟨b, hb, k, -, hk⟩ := h
      exact absurd ((hb k).symm.trans (hk k (Nat.le_refl _))) (by simp)
    · -- react, react: the blocks' concatenations are the target's prefixes.
      rename_i tt ts
      obtain ⟨b, hb, hpre, -⟩ := h
      congr 1
      funext n
      have h1 := hpre (n + 1)
      rw [concatUpTo_single hb, streamTake_length] at h1
      have := congrArg (fun l => l[n]?) h1
      simpa [streamTake, List.getElem?_map, List.getElem?_range] using this
  · rintro rfl
    cases bt <;> simp only [Beh.SameBy, chop_single_iff]
    rename_i tt
    refine ⟨fun i => [tt i], fun _ => rfl, fun k => ?_, fun n => ⟨n, ?_⟩⟩
    · rw [concatUpTo_single (fun _ => rfl), streamTake_length]
    · rw [concatUpTo_single (fun _ => rfl), streamTake_length]; exact Nat.le_refl _

/-- With the single-event relation, `ImprovesBy` is `Improves`. -/
theorem Beh.improvesBy_single_iff {bt bs : Beh ε} : bt.ImprovesBy (fun a b => b = [a]) bs ↔ bt.Improves bs := by
  constructor
  · rintro (h | ⟨ts, hbs, tt, ts', hp, hc, hq⟩ | ⟨tt, ts, rfl, hc, hp⟩)
    · exact Or.inl (sameBy_single_iff.mp h)
    · rw [chop_single_iff.mp hc] at hp
      exact Or.inr (Or.inl ⟨ts, hbs, hp.of_prefix hq⟩)
    · rw [chop_single_iff.mp hc]
      exact Or.inr (Or.inr ⟨ts, rfl, hp⟩)
  · rintro (rfl | ⟨tr, hbs, hp⟩ | ⟨tr, rfl, hp⟩)
    · exact Or.inl (sameBy_single_iff.mpr rfl)
    · exact Or.inr (Or.inl ⟨tr, hbs, tr, tr, hp, chop_single_iff.mpr rfl, List.prefix_refl _⟩)
    · exact Or.inr (Or.inr ⟨tr, tr, rfl, chop_single_iff.mpr rfl, hp⟩)

end Single

section Helpers

variable {ε : Type}

theorem concatUpTo_prefix' (w : Nat → List ε) {M M' : Nat} (h : M ≤ M') :
    concatUpTo w M <+: concatUpTo w M' := by
  induction M' with
  | zero => cases Nat.le_zero.mp h; exact List.prefix_refl _
  | succ M' ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact (ih (by omega)).trans (List.prefix_append _ _)
    · exact List.prefix_refl _

end Helpers

/-! ## A relation with erased events and blocks -/

/-- `0` matches the empty block, `100` the block `5, 6`, `n + 1` the
block `n`. -/
def EMz (n : Nat) (b : List Nat) : Prop :=
  if n = 0 then b = [] else if n = 100 then b = [5, 6] else b = [n - 1]

theorem emz_ne_nil {n : Nat} {b : List Nat} (h : EMz n b) (hn : n ≠ 0) : b ≠ [] := by
  unfold EMz at h
  simp only [hn, ↓reduceIte] at h
  split at h <;> simp_all

/-- A one-event trace is chopped to a block of its event. -/
theorem chop_singleton {EM : Nat → List Nat → Prop} {t : Nat} {ts : List Nat} (h : Chop EM [t] ts) : EM t ts := by
  generalize hT : [t] = tt at h
  cases h with
  | nil => cases hT
  | cons he hc =>
    injection hT with h1 h2
    subst h1; subst h2
    cases hc
    simpa using he

theorem chop_append_zero {l ts : List Nat} (h : Chop EMz l ts) : Chop EMz (l ++ [0]) ts := by
  induction h with
  | nil => exact .cons (b := []) (by simp [EMz]) .nil
  | cons he _ ih => exact .cons he ih

/-- Every target event chopped to nothing is `0`. -/
theorem chop_nil_zero {tt : List Nat} {ts : List Nat} (h : Chop EMz tt ts) (hts : ts = []) : ∀ x ∈ tt, x = 0 := by
  induction h with
  | nil => simp
  | @cons t b tt ts he _ ih =>
    rw [List.append_eq_nil_iff] at hts
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Classical.byContradiction fun hn => emz_ne_nil he hn hts.1
    · exact ih hts.2 x hx

/-- Target events that are all `0` are chopped to nothing. -/
theorem chop_zero_nil {tt : List Nat} {ts : List Nat} (h : Chop EMz tt ts) (hz : ∀ x ∈ tt, x = 0) : ts = [] := by
  induction h with
  | nil => rfl
  | @cons t b tt ts he _ ih =>
    have ht : t = 0 := hz t (List.mem_cons_self ..)
    subst ht
    simp only [EMz, ite_true] at he; subst he
    simpa using ih fun x hx => hz x (List.mem_cons_of_mem _ hx)

theorem chop_zeros (n : Nat) : Chop EMz (streamTake (fun _ => 0) n) [] := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    have : streamTake (fun _ => 0) (n + 1) = streamTake (fun _ => 0) n ++ [0] := by
      simp [streamTake, List.range_succ]
    rw [this]; exact chop_append_zero ih

theorem mem_streamTake {f : Nat → Nat} {k : Nat} (hk : 1 ≤ k) : f 0 ∈ streamTake f k := by
  simp only [streamTake, List.mem_map, List.mem_range]; exact ⟨0, by omega, rfl⟩

/-- A trace with an erased event, a block of two and two single events. -/
theorem chop_blocks : Chop EMz [0, 2, 100, 0, 3] [1, 5, 6, 2] :=
  .cons (b := []) (by simp [EMz]) (.cons (b := [1]) (by simp [EMz]) (.cons (b := [5, 6]) (by simp [EMz])
    (.cons (b := []) (by simp [EMz]) (.cons (b := [2]) (by simp [EMz]) .nil))))

/-- An event that matches a source event is not erased. -/
theorem chop_unmatched : ¬ Chop EMz [1] [] := fun h =>
  absurd (chop_nil_zero h rfl 1 (List.mem_singleton_self _)) (by decide)

/-- Finite behaviours of one kind are the same when their traces are
chopped, and not otherwise. -/
theorem sameBy_term : Beh.SameBy EMz (.term [0, 2, 100, 0, 3]) (.term [1, 5, 6, 2]) := chop_blocks

theorem not_sameBy_term : ¬ Beh.SameBy EMz (.term [2]) (.term [5]) := by
  intro h
  have := chop_singleton (show Chop EMz [2] [5] from h)
  simp [EMz] at this

/-- A target that only makes erased events for ever is a silent
divergence of the source. -/
theorem sameBy_zeros_diverge : Beh.SameBy EMz (.react fun _ => 0) (.diverge []) :=
  ⟨fun _ => [], fun _ => by simp [EMz], 0, rfl, fun _ _ => rfl⟩

/-- A target that makes a matched event for ever is no silent divergence. -/
theorem not_sameBy_ones_diverge : ¬ Beh.SameBy EMz (.react fun _ => 1) (.diverge []) := by
  rintro ⟨b, hb, k, -, hk⟩
  have := hb k
  rw [hk k (Nat.le_refl _)] at this
  simp [EMz] at this

/-- An infinite source trace needs as many source events as wanted. -/
theorem not_sameBy_zeros_react : ¬ Beh.SameBy EMz (.react fun _ => 0) (.react fun _ => 7) := by
  rintro ⟨b, hb, -, hlen⟩
  have h0 : ∀ k, concatUpTo b k = [] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have := hb k; simp [EMz] at this
      show concatUpTo b k ++ b k = []
      rw [ih, this]; rfl
  obtain ⟨k, hk⟩ := hlen 1
  rw [h0] at hk; simp at hk

/-- Events at different rates: every three target events `0, 0, 100`
make the two source events `5, 6`. -/
theorem sameBy_rates :
    Beh.SameBy EMz (.react fun i => if i % 3 = 2 then 100 else 0) (.react fun j => if j % 2 = 0 then 5 else 6) := by
  let b : Nat → List Nat := fun i => if i % 3 = 2 then [5, 6] else []
  have hcat : ∀ k, concatUpTo b k = streamTake (fun j => if j % 2 = 0 then 5 else 6) (2 * (k / 3)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show concatUpTo b k ++ b k = _
      rw [ih]
      by_cases h : k % 3 = 2
      · have hk : 2 * ((k + 1) / 3) = 2 * (k / 3) + 1 + 1 := by omega
        rw [hk]
        simp only [b, h, ↓reduceIte, streamTake, List.range_succ, List.map_append, List.append_assoc]
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        congr 2 <;> simp <;> omega
      · have hk : 2 * ((k + 1) / 3) = 2 * (k / 3) := by omega
        rw [hk]; simp [b, h]
  refine ⟨b, fun i => ?_, fun k => ?_, fun n => ⟨3 * n, ?_⟩⟩
  · by_cases h : i % 3 = 2 <;> simp [b, h, EMz]
  · rw [hcat k, streamTake_length]
  · rw [hcat, streamTake_length]; omega

/-- **One block assignment for an infinite trace** (Codex's first review
of PR #230): event `i` may match nothing or `0, 1, …, i`, and the source's
trace is `0, 1, 2, …`. Each finite prefix of the target can be chopped
to a prefix of the source on its own (all but its last event matching
nothing), but no one assignment of blocks makes the whole source trace:
two nonempty blocks would both start with `0`. -/
def EMc (i : Nat) (b : List Nat) : Prop := b = [] ∨ b = List.range (i + 1)

theorem not_sameBy_incoherent : ¬ Beh.SameBy EMc (.react fun i => i) (.react fun j => j) := by
  rintro ⟨b, hb, hpre, hlen⟩
  -- A nonempty block starts at the source's position 0.
  have hstart : ∀ i, b i ≠ [] → (concatUpTo b i).length = 0 := by
    intro i hi
    have hbi : b i = List.range (i + 1) := (hb i).resolve_left hi
    have h1 := hpre (i + 1)
    have h2 : (concatUpTo b (i + 1))[(concatUpTo b i).length]? =
        (streamTake (fun j => j) (concatUpTo b (i + 1)).length)[(concatUpTo b i).length]? := by rw [← h1]
    have hl : (concatUpTo b (i + 1)).length = (concatUpTo b i).length + (i + 1) := by
      show (concatUpTo b i ++ b i).length = _; rw [hbi]; simp
    rw [hl] at h2
    have hL : (concatUpTo b (i + 1))[(concatUpTo b i).length]? = some 0 := by
      show (concatUpTo b i ++ b i)[(concatUpTo b i).length]? = some 0
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hbi]; simp
    rw [hL] at h2
    simp [streamTake] at h2
    omega
  -- So at most one block is nonempty.
  have hone : ∀ i j, b i ≠ [] → b j ≠ [] → i = j := by
    intro i j hi hj
    rcases Nat.lt_trichotomy i j with h | h | h
    · have := (concatUpTo_prefix' b (show i + 1 ≤ j by omega)).length_le
      have h3 : (concatUpTo b (i + 1)).length = (concatUpTo b i).length + (b i).length := by
        show (concatUpTo b i ++ b i).length = _; simp
      have := hstart j hj
      have : 0 < (b i).length := List.length_pos_iff.mpr hi
      omega
    · exact h
    · have := (concatUpTo_prefix' b (show j + 1 ≤ i by omega)).length_le
      have h3 : (concatUpTo b (j + 1)).length = (concatUpTo b j).length + (b j).length := by
        show (concatUpTo b j ++ b j).length = _; simp
      have := hstart i hi
      have : 0 < (b j).length := List.length_pos_iff.mpr hj
      omega
  obtain ⟨k₁, hk₁⟩ := hlen 1
  obtain ⟨j, -, hj⟩ : ∃ j, j < k₁ ∧ b j ≠ [] := by
    clear hlen
    induction k₁ with
    | zero => simp [concatUpTo] at hk₁
    | succ k ih =>
      by_cases h : b k = []
      · have : (concatUpTo b (k + 1)).length = (concatUpTo b k).length := by
          show (concatUpTo b k ++ b k).length = _; simp [h]
        obtain ⟨j, hj, hj'⟩ := ih (by omega)
        exact ⟨j, by omega, hj'⟩
      · exact ⟨k, by omega, h⟩
  have hbound : ∀ k, (concatUpTo b k).length ≤ j + 1 := by
    intro k
    induction k with
    | zero => simp [concatUpTo]
    | succ k ih =>
      show (concatUpTo b k ++ b k).length ≤ _
      by_cases h : b k = []
      · simpa [h] using ih
      · have hkj := hone k j h hj
        subst hkj
        have := hstart k h
        rw [List.length_append, this, (hb k).resolve_left h]; simp
  obtain ⟨k₂, hk₂⟩ := hlen (j + 2)
  have := hbound k₂
  omega

/-- The source's undefined behaviour after `5`, which the target's event
`100` makes together with `6`: the target made at least `5`. -/
theorem improvesBy_ub_block : Beh.ImprovesBy EMz (.term [100]) (.ub [5]) :=
  Or.inr (Or.inl ⟨[5], Or.inl rfl, [100], [5, 6], List.prefix_refl _, .cons (b := [5, 6]) (by simp [EMz]) .nil,
    ⟨[6], rfl⟩⟩)

/-- An environment violation with an empty trace permits anything. -/
theorem improvesBy_envBad_nil : Beh.ImprovesBy EMz (.term [7]) (.envBad []) :=
  Or.inr (Or.inl ⟨[], Or.inr rfl, [], [], List.nil_prefix, .nil, List.nil_prefix⟩)

/-- A fault after events the source can make. -/
theorem improvesBy_fault : Beh.ImprovesBy EMz (.fault [0, 2]) (.term [1, 7]) :=
  Or.inr (Or.inr ⟨[0, 2], [1], rfl, .cons (b := []) (by simp [EMz]) (.cons (b := [1]) (by simp [EMz]) .nil), ⟨[7], rfl⟩⟩)

/-- A fault after events the source cannot make is not permitted. -/
theorem not_improvesBy_fault : ¬ Beh.ImprovesBy EMz (.fault [4]) (.term [1]) := by
  rintro (h | ⟨ts, hbs | hbs, -⟩ | ⟨tt, ts, htt, hc, hp⟩)
  · exact h
  · cases hbs
  · cases hbs
  · cases htt
    have := chop_singleton hc
    simp only [EMz] at this
    simp at this; subst this
    simp [Beh.HasPrefix] at hp

/-! ## Finite divergence traces, unmatched tails, source witnesses, silent steps -/

/-- The event `100` once, then erased events for ever. -/
def once100 (i : Nat) : Nat := if i = 0 then 100 else 0

/-- A target that makes `100`, then only erased events, is a silent
divergence of the source after `[5, 6]`. -/
theorem sameBy_once_diverge : Beh.SameBy EMz (.react once100) (.diverge [5, 6]) :=
  ⟨fun i => if i = 0 then [5, 6] else [], fun i => by by_cases h : i = 0 <;> simp [once100, EMz, h],
    1, by simp [concatUpTo], fun i hi => by have : i ≠ 0 := by omega
                                            simp [this]⟩

/-- ... but not one after `[5]`: the trace before the divergence is the
blocks' concatenation exactly. -/
theorem not_sameBy_once_diverge : ¬ Beh.SameBy EMz (.react once100) (.diverge [5]) := by
  rintro ⟨b, hb, k, hk, hz⟩
  have h0 : b 0 = [5, 6] := by simpa [once100, EMz] using hb 0
  cases k with
  | zero =>
    have := hz 0 (Nat.le_refl _)
    rw [h0] at this; simp at this
  | succ k =>
    have hp : [5, 6] <+: concatUpTo b (k + 1) := by
      clear hk hz
      induction k with
      | zero => simp [concatUpTo, h0]
      | succ k ih => exact ih.trans (List.prefix_append _ _)
    rw [hk] at hp
    have := hp.length_le; simp at this

/-- Only `100` is matched, by `[5, 6]`. -/
def EMo (n : Nat) (b : List Nat) : Prop := n = 100 ∧ b = [5, 6]

/-- A source violation after `5` permits a target that made `100` and
then an event `7` that nothing matches: only a prefix of the target's
trace is chopped. -/
theorem improvesBy_envBad_unmatched_tail : Beh.ImprovesBy EMo (.term [100, 7]) (.envBad [5]) :=
  Or.inr (Or.inl ⟨[5], Or.inr rfl, [100], [5, 6], ⟨[7], rfl⟩, .cons (b := [5, 6]) ⟨rfl, rfl⟩ .nil, ⟨[6], rfl⟩⟩)

/-- A system that terminates at once. -/
def termL : LTS Nat Nat := { step := fun _ _ _ => False, final := fun _ => True, ub := fun _ => False }

/-- A system that is stuck at once. -/
def stuckL : LTS Nat Nat := { step := fun _ _ _ => False, final := fun _ => False, ub := fun _ => False }

/-- A terminating target is not permitted by a source that can only get
stuck: the permitting source behaviour must be one the source has. -/
theorem not_refinesBy_stuck : ¬ RefinesBy EMz termL 0 stuckL 0 := by
  intro h
  obtain ⟨bs, hb, hi⟩ := h (.term []) (.term (.refl 0) trivial)
  cases hb with
  | term _ hf => exact hf
  | ub _ hu => exact hu
  | envBad _ hu => exact hu
  | fault _ hf => exact hf
  | trap _ ht => exact ht
  | stuck _ _ =>
    rcases hi with h | ⟨ts, h | h, -⟩ | ⟨tt, ts, h, -⟩
    · exact h
    all_goals cases h
  | diverge _ x _ => exact x.steps 0
  | react x _ => exact x.steps 0

/-- A silent target step matches only the empty block. -/
theorem not_lblBy_none : ¬ LblBy EMz none [5] := by simp [LblBy]

end VerifiedCC.Sem.MatchTests
