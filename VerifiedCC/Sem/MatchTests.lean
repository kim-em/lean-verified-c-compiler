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

/-- A visible target step matches exactly the blocks `EM` gives its event. -/
theorem lblBy_some : LblBy EMz (some 100) [5, 6] := by simp [LblBy, EMz]

theorem not_lblBy_some : ¬ LblBy EMz (some 100) [5] := by simp [LblBy, EMz]

/-- A target that can terminate or get stuck (from `0`, silently to `1`,
final, or to `2`, stuck). -/
def termOrStuckL : LTS Nat Nat :=
  { step := fun s l s' => s = 0 ∧ l = none ∧ (s' = 1 ∨ s' = 2), final := fun s => s = 1, ub := fun _ => False }

/-- A system that terminates at once. -/
def finalL : LTS Nat Nat := { step := fun _ _ _ => False, final := fun _ => True, ub := fun _ => False }

theorem finalL_star {tr : List Nat} {s' : Nat} (h : Star finalL 0 tr s') : tr = [] := by
  cases h with
  | refl => rfl
  | step hs _ => exact hs.elim

/-- Every target behaviour is checked, not only terminations: the target's
getting stuck is not permitted by a source that can only terminate. -/
theorem not_refinesBy_stuck_target : ¬ RefinesBy EMz termOrStuckL 0 finalL 0 := by
  intro h
  have hst : Star termOrStuckL 0 [] 2 := by
    simpa using Star.step (l := none) (show termOrStuckL.step 0 none 2 from ⟨rfl, rfl, Or.inr rfl⟩) (.refl 2)
  have hstk : termOrStuckL.Stuck 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [termOrStuckL]
  obtain ⟨bs, hb, hi⟩ := h (.stuck []) (.stuck hst hstk)
  cases hb with
  | term hs _ =>
    rcases hi with h | ⟨ts, h | h, -⟩ | ⟨tt, ts, h, -⟩
    · exact h
    all_goals cases h
  | ub _ hu => exact hu
  | envBad _ hu => exact hu
  | fault _ hf => exact hf
  | trap _ ht => exact ht
  | stuck _ hs => exact hs.1 trivial
  | diverge _ x _ => exact x.steps 0
  | react x _ => exact x.steps 0

/-- One visible step, `100`, from `0` to the final state `1`. -/
def step100L : LTS Nat Nat :=
  { step := fun s l s' => s = 0 ∧ l = some 100 ∧ s' = 1, final := fun s => s = 1, ub := fun _ => False }

/-- A source that makes `n` and then reaches undefined behaviour. -/
def ubAfterL (n : Nat) : LTS Nat Nat :=
  { step := fun s l s' => s = 0 ∧ l = some n ∧ s' = 1, final := fun _ => False, ub := fun s => s = 1 }

theorem ubAfterL_star {n : Nat} {s s' : Nat} {tr : List Nat} (h : Star (ubAfterL n) s tr s') :
    (tr = [] ∧ s' = s) ∨ (s = 0 ∧ tr = [n] ∧ s' = 1) := by
  induction h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | step hs _ ih =>
    obtain ⟨rfl, rfl, rfl⟩ := hs
    rcases ih with ⟨rfl, rfl⟩ | ⟨h, -⟩
    · exact Or.inr ⟨rfl, rfl, rfl⟩
    · cases h

/-- A simulation may match the target's `100` (block `[5, 6]`) by a source
that goes wrong after `5`, a prefix of the block. -/
def simUbAfter5 : BSimBy EMz step100L (ubAfterL 5) where
  R _ t s := t = 0 ∧ s = 0
  final := by rintro _ _ _ ⟨rfl, rfl⟩ h; cases h
  ub := by rintro _ _ _ _ h; exact h.elim
  envBad := by rintro _ _ _ _ h; exact h.elim
  trap := by rintro _ _ _ _ h; exact h.elim
  progress := by
    rintro _ _ _ ⟨rfl, rfl⟩ -
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨some 100, 1, rfl, rfl, rfl⟩)))
  step := by
    rintro _ _ _ _ _ ⟨rfl, rfl⟩ ⟨-, rfl, rfl⟩
    refine Or.inr (Or.inl ⟨[5, 6], [5], by simp [LblBy, EMz], ⟨[6], rfl⟩, Or.inl ?_⟩)
    simpa using Behaves.ub (Star.step (l := some 5) (show (ubAfterL 5).step 0 (some 5) 1 from ⟨rfl, rfl, rfl⟩)
      (.refl 1)) (show (ubAfterL 5).ub 1 from rfl)

/-- ... but not by one that goes wrong after `6`, which is no prefix of
the block. -/
theorem not_bsimBy_ub_after_6 (sim : BSimBy EMz step100L (ubAfterL 6)) (i : Nat) : ¬ sim.R i 0 0 := by
  intro hR
  have hb : ∀ b, LblBy EMz (some 100) b → b = [5, 6] := by intro b h; simpa [LblBy, EMz] using h
  rcases sim.step hR (show step100L.step 0 (some 100) 1 from ⟨rfl, rfl, rfl⟩) with
    ⟨s', hs, hu | hu⟩ | ⟨b, p, hl, hp, hbad⟩ | ⟨i', s', b, hl, -, hst⟩
  · rcases ubAfterL_star hs with ⟨-, rfl⟩ | ⟨-, h, -⟩
    · simp [ubAfterL] at hu
    · cases h
  · exact hu
  · rw [hb b hl] at hp
    rcases hbad with hbad | hbad
    · cases hbad with
      | ub hs hu =>
        rcases ubAfterL_star hs with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩
        · simp [ubAfterL] at hu
        · obtain ⟨t, ht⟩ := hp; simp at ht
    · cases hbad with
      | envBad _ hu => exact hu
  · rw [hb b hl] at hst
    have hst' : Star (ubAfterL 6) 0 [5, 6] s' := hst.elim Plus.star And.left
    rcases ubAfterL_star hst' with ⟨h, -⟩ | ⟨-, h, -⟩ <;> simp at h

/-- A target that steps silently from `0` to itself for ever. -/
def loopL : LTS Nat Nat := { step := fun s l s' => s = 0 ∧ l = none ∧ s' = 0, final := fun _ => False, ub := fun _ => False }

theorem finalL_star_nil {s s' : Nat} {tr : List Nat} (h : Star finalL s tr s') : s' = s := by
  cases h with
  | refl => rfl
  | step hs _ => exact hs.elim

theorem finalL_not_plus {tr : List Nat} {s' : Nat} (h : Plus finalL 0 tr s') : False := by
  cases h with
  | step hs _ => exact hs

/-- A simulation cannot stutter for ever: a target that loops silently
is not simulated by a source that has terminated. -/
theorem not_bsimBy_stutter (sim : BSimBy EMz loopL finalL) (i : Nat) : ¬ sim.R i 0 0 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hR
    rcases sim.step hR (show loopL.step 0 none 0 from ⟨rfl, rfl, rfl⟩) with
      ⟨s', -, hu | hu⟩ | ⟨b, p, hl, hp, hbad⟩ | ⟨i', s', b, hl, hR', hst⟩
    · exact hu
    · exact hu
    · simp only [LblBy] at hl; subst hl
      rw [List.prefix_nil] at hp; subst hp
      rcases hbad with hbad | hbad
      · cases hbad with
        | ub _ hu => exact hu
      · cases hbad with
        | envBad _ hu => exact hu
    · simp only [LblBy] at hl; subst hl
      rcases hst with hp | ⟨hs, hlt⟩
      · exact finalL_not_plus hp
      · rw [finalL_star_nil hs] at hR'
        exact ih i' hlt hR'

/-- A source that makes `5`, then `6`, then terminates. -/
def src56L : LTS Nat Nat :=
  { step := fun s l s' => (s = 0 ∧ l = some 5 ∧ s' = 1) ∨ (s = 1 ∧ l = some 6 ∧ s' = 2),
    final := fun s => s = 2, ub := fun _ => False }

theorem step100L_star {s s' : Nat} {tr : List Nat} (h : Star step100L s tr s') :
    (tr = [] ∧ s' = s) ∨ (s = 0 ∧ tr = [100] ∧ s' = 1) := by
  induction h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | step hs _ ih =>
    obtain ⟨rfl, rfl, rfl⟩ := hs
    rcases ih with ⟨rfl, rfl⟩ | ⟨h, -⟩
    · exact Or.inr ⟨rfl, rfl, rfl⟩
    · cases h

/-- Refinement compares through the given relation: the target's one
event `100` is the source's `5, 6`. -/
theorem refinesBy_block : RefinesBy EMz step100L 0 src56L 0 := by
  have h56 : Star src56L 0 [5, 6] 2 := by
    simpa using Star.step (l := some 5) (show src56L.step 0 (some 5) 1 from Or.inl ⟨rfl, rfl, rfl⟩)
      (Star.step (l := some 6) (show src56L.step 1 (some 6) 2 from Or.inr ⟨rfl, rfl, rfl⟩) (.refl 2))
  intro bt hb
  cases hb with
  | term hs hf =>
    rcases step100L_star hs with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact False.elim (by simp [step100L] at hf)
    · exact ⟨.term [5, 6], .term h56 rfl, Or.inl (.cons (b := [5, 6]) (by simp [EMz]) .nil)⟩
  | ub _ hu => exact False.elim hu
  | envBad _ hu => exact False.elim hu
  | fault _ hf => exact False.elim hf
  | trap _ ht => exact False.elim ht
  | stuck hs hstk =>
    rcases step100L_star hs with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact False.elim (hstk.2.2.2.2.2 (some 100) 1 ⟨rfl, rfl, rfl⟩)
    · exact False.elim (hstk.1 rfl)
  | diverge _ x hx =>
    have := (x.steps 0).2.1
    rw [hx 0] at this; cases this
  | react x _ =>
    have h0 : x.st (0 + 1) = 1 := (x.steps 0).2.2
    have h1 : x.st 1 = 0 := (x.steps 1).1
    exact False.elim (by rw [h0] at h1; cases h1)

end VerifiedCC.Sem.MatchTests
