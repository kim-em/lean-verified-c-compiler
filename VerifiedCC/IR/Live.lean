/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Types

/-!
# A backward data-flow solver for liveness

docs/design/SSA.md, section 7. Liveness of the registers of `Mx` (the
allocator) and of the temporaries of `Cfg` (SSA construction) is the
post-fixpoint of one equation per block: a block's live-in set contains
what its transfer function computes from the live-in sets of all blocks
(its uses, and what its successors need that it does not define). Both
proofs need only that the result is a **post-fixpoint**, never that it
is the least one: a larger set is sound, and only makes more registers
interfere.

`solve ls U tr hc L hL` iterates rounds over the blocks `ls`: each
round adds to every block's set what its transfer `tr` gives and is not
there yet. It stops after a round that adds nothing. Termination is by
lattice height (PLAN.md, *No fuel*): the transfer stays inside a finite
universe `U` whenever the sets do (`Closed`, proved once by the caller
and not evaluated), so the number of pairs (block, element of `U`) not
yet in a set decreases on every round that adds something. The result is
a post-fixpoint (`solve_fix`) and stays inside `U` (`solve_sub`).

Sets are lists (membership is what the proofs use). A worklist and bit
sets are compile-time improvements behind the same theorems.
-/

namespace VerifiedCC.IR.Live

variable {α : Type} [DecidableEq α]

/-- A solution: each block's set, by label. -/
abbrev Sol (α : Type) := List (Label × List α)

/-- The set of block `l` (empty if `l` has none). -/
def Sol.get (L : Sol α) (l : Label) : List α := (L.lookup l).getD []

/-- What block `l`'s transfer adds to its set: what it computes that is
not in the set yet. -/
def extra (tr : (Label → List α) → Label → List α) (L : Sol α) (l : Label) : List α :=
  (tr L.get l).filter (· ∉ L.get l)

/-- One round: every block's set with its additions. -/
def round (ls : List Label) (tr : (Label → List α) → Label → List α) (L : Sol α) : Sol α :=
  ls.map fun l => (l, L.get l ++ extra tr L l)

/-- Some block's transfer adds something. -/
def changed (ls : List Label) (tr : (Label → List α) → Label → List α) (L : Sol α) : Bool :=
  ls.any fun l => !(extra tr L l).isEmpty

/-- The sets of `L` lie inside `U`. -/
def Within (U : List α) (L : Label → List α) : Prop := ∀ l, ∀ x ∈ L l, x ∈ U

/-- The transfer stays inside `U` when the sets do. -/
def Closed (U : List α) (tr : (Label → List α) → Label → List α) : Prop :=
  ∀ L, Within U L → ∀ l, ∀ x ∈ tr L l, x ∈ U

/-- The termination measure: for each block, the elements of `U` not in
its set. -/
def measure (ls : List Label) (U : List α) (L : Sol α) : Nat :=
  (ls.map fun l => (U.filter (· ∉ L.get l)).length).sum

omit [DecidableEq α] in
theorem length_filter_le_of {U : List α} {p q : α → Bool} (h : ∀ x ∈ U, q x = true → p x = true) :
    (U.filter q).length ≤ (U.filter p).length := by
  induction U with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    simp only [List.filter_cons]
    cases hq : q x <;> cases hp : p x <;> simp_all <;> omega

omit [DecidableEq α] in
theorem length_filter_lt_of {U : List α} {p q : α → Bool} (h : ∀ x ∈ U, q x = true → p x = true)
    {y : α} (hy : y ∈ U) (hp : p y = true) (hq : q y = false) :
    (U.filter q).length < (U.filter p).length := by
  induction U with
  | nil => simp at hy
  | cons x xs ih =>
    have h' : ∀ z ∈ xs, q z = true → p z = true := fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hle := length_filter_le_of h'
    have hx := h x List.mem_cons_self
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hy with rfl | hy'
    · simp [hp, hq]; omega
    · have ih' := ih h' hy'
      cases hqx : q x <;> cases hpx : p x <;> simp_all <;> omega

theorem lookup_round {ls : List Label} {tr} {L : Sol α} {l : Label} (hl : l ∈ ls) :
    (round ls tr L).get l = L.get l ++ extra tr L l := by
  unfold round Sol.get
  induction ls with
  | nil => simp at hl
  | cons k ks ih =>
    simp only [List.map_cons, List.lookup_cons]
    by_cases hk : l = k
    · subst hk; simp
    · have : (l == k) = false := by simpa using hk
      rw [this]
      exact ih (by simpa [hk] using hl)

theorem lookup_round_none {ls : List Label} {tr} {L : Sol α} {l : Label} (hl : l ∉ ls) :
    (round ls tr L).lookup l = none := by
  unfold round
  induction ls with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, List.lookup_cons]
    have hk : (l == k) = false := by
      simp only [beq_eq_false_iff_ne]; intro e; exact hl (e ▸ List.mem_cons_self)
    rw [hk]
    exact ih fun h' => hl (List.mem_cons_of_mem _ h')

theorem get_mono_round {ls : List Label} {tr} {L : Sol α} {l : Label} (hl : l ∈ ls) {x : α}
    (hx : x ∈ L.get l) : x ∈ (round ls tr L).get l := by
  rw [lookup_round hl]; exact List.mem_append_left _ hx

theorem mem_extra {tr} {L : Sol α} {l : Label} {x : α} :
    x ∈ extra tr L l ↔ x ∈ tr L.get l ∧ x ∉ L.get l := by
  unfold extra; simp

theorem within_round {ls : List Label} {U : List α} {tr} (hc : Closed U tr) {L : Sol α}
    (h : Within U L.get) : Within U (round ls tr L).get := by
  intro l x hx
  by_cases hl : l ∈ ls
  · rw [lookup_round hl] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h l x hx
    · exact hc _ h l x (mem_extra.mp hx).1
  · simp [Sol.get, lookup_round_none hl] at hx

theorem sum_map_le {ls : List Label} {f g : Label → Nat} (h : ∀ l ∈ ls, f l ≤ g l) :
    (ls.map f).sum ≤ (ls.map g).sum := by
  induction ls with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h k List.mem_cons_self
    have := ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    omega

theorem sum_map_lt {ls : List Label} {f g : Label → Nat} (h : ∀ l ∈ ls, f l ≤ g l) {k : Label}
    (hk : k ∈ ls) (hlt : f k < g k) : (ls.map f).sum < (ls.map g).sum := by
  induction ls with
  | nil => simp at hk
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons]
    have hj := h j List.mem_cons_self
    have hle := sum_map_le (fun l hl => h l (List.mem_cons_of_mem _ hl))
    rcases List.mem_cons.mp hk with rfl | hk'
    · omega
    · have := ih (fun l hl => h l (List.mem_cons_of_mem _ hl)) hk'
      omega

theorem measure_lt {ls : List Label} {U : List α} {tr} (hc : Closed U tr) {L : Sol α}
    (hL : Within U L.get) (h : changed ls tr L = true) :
    measure ls U (round ls tr L) < measure ls U L := by
  unfold changed at h
  obtain ⟨k, hk, hne⟩ := List.any_eq_true.mp h
  have hle : ∀ l ∈ ls, (U.filter (· ∉ (round ls tr L).get l)).length ≤ (U.filter (· ∉ L.get l)).length :=
    fun l hl => length_filter_le_of fun x _ hx => by
      simp only [decide_eq_true_eq] at hx ⊢
      exact fun h' => hx (get_mono_round hl h')
  obtain ⟨y, hy⟩ : ∃ y, y ∈ extra tr L k := by
    cases he : extra tr L k with
    | nil => rw [he] at hne; simp at hne
    | cons y _ => exact ⟨y, List.mem_cons_self⟩
  have hy' := mem_extra.mp hy
  refine sum_map_lt hle hk (length_filter_lt_of (fun x _ hx => ?_) (hc _ hL k y hy'.1) ?_ ?_)
  · simp only [decide_eq_true_eq] at hx ⊢
    exact fun h' => hx (get_mono_round hk h')
  · simpa using hy'.2
  · rw [lookup_round hk]; simp [hy]

/-- **The solver**: rounds from `L` until a round adds nothing. `U`,
`hc` and `hL` are only for termination. -/
def solve (ls : List Label) (U : List α) (tr : (Label → List α) → Label → List α) (hc : Closed U tr)
    (L : Sol α) (hL : Within U L.get) : Sol α :=
  if _h : changed ls tr L = true then solve ls U tr hc (round ls tr L) (within_round hc hL) else L
termination_by measure ls U L
decreasing_by exact measure_lt hc hL _h

/-- The solver's result adds nothing in a further round. -/
theorem solve_unchanged (ls : List Label) (U : List α) (tr : (Label → List α) → Label → List α)
    (hc : Closed U tr) (L : Sol α) (hL : Within U L.get) :
    changed ls tr (solve ls U tr hc L hL) = false := by
  fun_induction solve ls U tr hc L hL with
  | case1 L hL h ih => exact ih
  | case2 L hL h => simpa using h

/-- **Post-fixpoint**: for every block of `ls`, everything its transfer
computes from the solution is in its set. -/
theorem solve_fix (ls : List Label) (U : List α) (tr : (Label → List α) → Label → List α)
    (hc : Closed U tr) (L : Sol α) (hL : Within U L.get)
    {l : Label} (hl : l ∈ ls) {x : α} (hx : x ∈ tr (solve ls U tr hc L hL).get l) :
    x ∈ (solve ls U tr hc L hL).get l := by
  have h := solve_unchanged ls U tr hc L hL
  unfold changed at h
  have he := List.any_eq_false.mp h l hl
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff, ne_eq, Decidable.not_not] at he
  refine Classical.byContradiction fun hn => ?_
  have : x ∈ extra tr (solve ls U tr hc L hL) l := mem_extra.mpr ⟨hx, hn⟩
  rw [he] at this; simp at this

/-- The solution stays inside `U`. -/
theorem solve_sub (ls : List Label) (U : List α) (tr : (Label → List α) → Label → List α)
    (hc : Closed U tr) (L : Sol α) (hL : Within U L.get) : Within U (solve ls U tr hc L hL).get := by
  fun_induction solve ls U tr hc L hL with
  | case1 L hL hc' ih => exact ih
  | case2 L hL hc' => exact hL

end VerifiedCC.IR.Live
