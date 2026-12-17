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
  infinite cases, and the undefined-behaviour and fault cases of
  `ImprovesBy`.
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

theorem sameBy_single_iff {bt bs : Beh ε} : bt.SameBy (fun a b => b = [a]) bs ↔ bt = bs := by
  constructor
  · intro h
    cases bt <;> cases bs <;> simp only [Beh.SameBy, chop_single_iff] at h <;>
      first
      | exact False.elim h
      | rw [h]
      | skip
    · -- react, diverge: the source's finite trace cannot match arbitrarily long prefixes.
      rename_i tt ts
      obtain ⟨k, hk, hc⟩ := h (ts.length + 1)
      have := congrArg List.length hc
      rw [streamTake_length] at this; omega
    · -- react, react
      rename_i tt ts
      congr 1
      funext n
      obtain ⟨k, m, hk, hm, hc⟩ := h (n + 1)
      have hl := congrArg List.length hc
      rw [streamTake_length, streamTake_length] at hl
      subst hl
      have := congrArg (fun l => l[n]?) hc
      simpa [streamTake, List.getElem?_map, List.getElem?_range, show n < k by omega] using this
  · rintro rfl
    cases bt <;> simp only [Beh.SameBy, chop_single_iff]
    intro n
    exact ⟨n, n, Nat.le_refl _, Nat.le_refl _, rfl⟩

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
  fun n => ⟨n, Nat.le_refl _, chop_zeros n⟩

/-- A target that makes a matched event for ever is no silent divergence. -/
theorem not_sameBy_ones_diverge : ¬ Beh.SameBy EMz (.react fun _ => 1) (.diverge []) := by
  intro h
  obtain ⟨k, hk, hc⟩ := h 1
  exact absurd (chop_nil_zero hc rfl 1 (mem_streamTake hk)) (by decide)

/-- An infinite source trace needs as many source events as wanted. -/
theorem not_sameBy_zeros_react : ¬ Beh.SameBy EMz (.react fun _ => 0) (.react fun _ => 7) := by
  intro h
  obtain ⟨k, m, -, hm, hc⟩ := h 1
  have := chop_zero_nil hc (by simp [streamTake])
  have hl := congrArg List.length this
  rw [streamTake_length] at hl; simp at hl; omega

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

end VerifiedCC.Sem.MatchTests
