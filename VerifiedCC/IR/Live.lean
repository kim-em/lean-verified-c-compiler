/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Types
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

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

`solve ls U tr hc L hL` iterates rounds over the blocks `ls`. A round
is Gauss–Seidel: the blocks in the order of `ls`, each adding to its set
what its transfer `tr` gives from the sets as updated so far, and not
there yet. For a backward problem the caller lists the blocks in reverse
order, so that a chain of blocks converges in one round, not one round
per block. Solving stops after a round that adds nothing. Termination is
by lattice height (PLAN.md, *No fuel*): the transfer stays inside a
finite universe `U` whenever the sets do (`Closed`, proved once by the
caller and not evaluated), so the number of pairs (block, element of
`U`) not yet in a set decreases on every round that adds something. The
result is a post-fixpoint (`solve_fix`) and stays inside `U`
(`solve_sub`). A block that adds nothing leaves the solution exactly as
it was, so a round that adds nothing ran every transfer on the final
solution, which is the post-fixpoint.

Sets are lists (membership is what the proofs use), the solution a hash
map by label. A worklist and bit sets are compile-time improvements
behind the same theorems.
-/

namespace VerifiedCC.IR.Live

variable {α : Type} [DecidableEq α] [Hashable α]

/-- A solution: each block's set, by label. -/
abbrev Sol (α : Type) := Std.HashMap Label (List α)

/-- The set of block `l` (empty if `l` has none). -/
def Sol.get (L : Sol α) (l : Label) : List α := L.getD l []

/-- What block `l`'s transfer adds to its set: what it computes that is
not in the set yet (the set as a hash set, built once, so the test is
linear in the two lists, not quadratic). -/
def extra (tr : (Label → List α) → Label → List α) (L : Sol α) (l : Label) : List α :=
  let s := Std.HashSet.ofList (L.get l)
  (tr L.get l).filter fun x => !s.contains x

/-- One block of a round: its additions, if any, and whether anything
was added so far. A block that adds nothing leaves the pair as it is. -/
def step (tr : (Label → List α) → Label → List α) (p : Sol α × Bool) (l : Label) : Sol α × Bool :=
  if (extra tr p.1 l).isEmpty then p else (p.1.insert l (p.1.get l ++ extra tr p.1 l), true)

/-- One round, in the order of `ls`, and whether it added anything. -/
def round (ls : List Label) (tr : (Label → List α) → Label → List α) (L : Sol α) : Sol α × Bool :=
  ls.foldl (step tr) (L, false)

/-- The sets of `L` lie inside `U`. -/
def Within (U : List α) (L : Label → List α) : Prop := ∀ l, ∀ x ∈ L l, x ∈ U

/-- The transfer stays inside `U` when the sets do. -/
def Closed (U : List α) (tr : (Label → List α) → Label → List α) : Prop :=
  ∀ L, Within U L → ∀ l, ∀ x ∈ tr L l, x ∈ U

/-- The termination measure: for each block, the elements of `U` not in
its set. -/
def measure (ls : List Label) (U : List α) (L : Sol α) : Nat :=
  (ls.map fun l => (U.filter (· ∉ L.get l)).length).sum

omit [DecidableEq α] [Hashable α] in
theorem length_filter_le_of {U : List α} {p q : α → Bool} (h : ∀ x ∈ U, q x = true → p x = true) :
    (U.filter q).length ≤ (U.filter p).length := by
  induction U with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    simp only [List.filter_cons]
    cases hq : q x <;> cases hp : p x <;> simp_all <;> omega

omit [DecidableEq α] [Hashable α] in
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

omit [DecidableEq α] [Hashable α] in
theorem get_insert {L : Sol α} {l k : Label} {v : List α} :
    Sol.get (L.insert l v) k = if l = k then v else L.get k := by
  unfold Sol.get; rw [Std.HashMap.getD_insert]; simp [beq_iff_eq]

omit [DecidableEq α] [Hashable α] in
theorem get_empty (l : Label) : Sol.get ({} : Sol α) l = [] := by
  unfold Sol.get; simp

theorem mem_extra {tr} {L : Sol α} {l : Label} {x : α} :
    x ∈ extra tr L l ↔ x ∈ tr L.get l ∧ x ∉ L.get l := by
  unfold extra; simp [Std.HashSet.contains_ofList]

theorem step_mono {tr} {p : Sol α × Bool} {l k : Label} {x : α} (h : x ∈ p.1.get k) :
    x ∈ (step tr p l).1.get k := by
  unfold step
  split
  · exact h
  · simp only [get_insert]
    split
    · rename_i e; subst e; exact List.mem_append_left _ h
    · exact h

theorem step_within {U : List α} {tr} (hc : Closed U tr) {p : Sol α × Bool} {l : Label}
    (h : Within U p.1.get) : Within U (step tr p l).1.get := by
  unfold step
  split
  · exact h
  · intro k x hx
    simp only [get_insert] at hx
    split at hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact h _ x hx
      · exact hc _ h l x (mem_extra.mp hx).1
    · exact h k x hx

theorem fold_true {tr} : ∀ (ms : List Label) (p : Sol α × Bool), p.2 = true → (ms.foldl (step tr) p).2 = true
  | [], _, h => h
  | m :: ms, p, h => by
    rw [List.foldl_cons]
    refine fold_true ms _ ?_
    unfold step; split
    · exact h
    · rfl

theorem fold_mono {tr} : ∀ (ms : List Label) (p : Sol α × Bool) {k : Label} {x : α}, x ∈ p.1.get k →
    x ∈ (ms.foldl (step tr) p).1.get k
  | [], _, _, _, h => h
  | m :: ms, p, _, _, h => by rw [List.foldl_cons]; exact fold_mono ms _ (step_mono h)

theorem fold_within {U : List α} {tr} (hc : Closed U tr) : ∀ (ms : List Label) (p : Sol α × Bool),
    Within U p.1.get → Within U (ms.foldl (step tr) p).1.get
  | [], _, h => h
  | m :: ms, p, h => by rw [List.foldl_cons]; exact fold_within hc ms _ (step_within hc h)

/-- A round that adds nothing leaves the solution as it is, after
finding every block's additions empty. -/
theorem fold_false {tr} : ∀ (ms : List Label) (L : Sol α), (ms.foldl (step tr) (L, false)).2 = false →
    (ms.foldl (step tr) (L, false)).1 = L ∧ ∀ m ∈ ms, extra tr L m = []
  | [], _, _ => ⟨rfl, fun _ h => nomatch h⟩
  | m :: ms, L, h => by
    rw [List.foldl_cons] at h ⊢
    cases he : (extra tr L m).isEmpty with
    | true =>
      have hs : step tr (L, false) m = (L, false) := by unfold step; simp [he]
      rw [hs] at h ⊢
      obtain ⟨h1, h2⟩ := fold_false ms L h
      refine ⟨h1, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact List.isEmpty_iff.mp he
      · exact h2 k hk
    | false =>
      have hs : (step tr (L, false) m).2 = true := by unfold step; simp [he]
      rw [fold_true ms _ hs] at h; cases h

/-- A round that adds something adds, to some block, an element of `U`
it did not have. -/
theorem fold_added {U : List α} {tr} (hc : Closed U tr) : ∀ (ms : List Label) (p : Sol α × Bool),
    Within U p.1.get → p.2 = false → (ms.foldl (step tr) p).2 = true →
    ∃ k ∈ ms, ∃ y, y ∈ U ∧ y ∉ p.1.get k ∧ y ∈ (ms.foldl (step tr) p).1.get k
  | [], p, _, h0, h => by simp [h0] at h
  | m :: ms, p, hw, h0, h => by
    rw [List.foldl_cons] at h ⊢
    cases he : (extra tr p.1 m).isEmpty with
    | true =>
      have hs : step tr p m = p := by unfold step; simp [he]
      rw [hs] at h ⊢
      obtain ⟨k, hk, y, hy⟩ := fold_added hc ms p hw h0 h
      exact ⟨k, List.mem_cons_of_mem _ hk, y, hy⟩
    | false =>
      obtain ⟨y, hy⟩ : ∃ y, y ∈ extra tr p.1 m := by
        cases hx : extra tr p.1 m with
        | nil => rw [hx] at he; cases he
        | cons y _ => exact ⟨y, List.mem_cons_self⟩
      have hy' := mem_extra.mp hy
      refine ⟨m, List.mem_cons_self, y, hc _ hw m y hy'.1, hy'.2, fold_mono ms _ ?_⟩
      unfold step; simp only [he, Bool.false_eq_true, ↓reduceIte, get_insert]
      exact List.mem_append_right _ hy

theorem measure_round_lt {ls : List Label} {U : List α} {tr} (hc : Closed U tr) {L : Sol α}
    (hL : Within U L.get) (h : (round ls tr L).2 = true) :
    measure ls U (round ls tr L).1 < measure ls U L := by
  obtain ⟨k, hk, y, hyU, hyn, hy⟩ := fold_added hc ls (L, false) hL rfl h
  have hmono : ∀ l x, x ∈ L.get l → x ∈ (round ls tr L).1.get l := fun l x hx => fold_mono ls (L, false) hx
  have hle : ∀ l ∈ ls, (U.filter (· ∉ (round ls tr L).1.get l)).length ≤ (U.filter (· ∉ L.get l)).length :=
    fun l _ => length_filter_le_of fun x _ hx => by
      simp only [decide_eq_true_eq] at hx ⊢
      exact fun h' => hx (hmono l x h')
  refine sum_map_lt hle hk (length_filter_lt_of (fun x _ hx => ?_) hyU ?_ ?_)
  · simp only [decide_eq_true_eq] at hx ⊢
    exact fun h' => hx (hmono k x h')
  · simpa using hyn
  · simp only [decide_eq_false_iff_not, Decidable.not_not]; exact hy

/-- **The solver**: rounds from `L` until a round adds nothing. `U`,
`hc` and `hL` are only for termination. -/
def solve (ls : List Label) (U : List α) (tr : (Label → List α) → Label → List α) (hc : Closed U tr)
    (L : Sol α) (hL : Within U L.get) : Sol α :=
  if _h : (round ls tr L).2 = true then
    solve ls U tr hc (round ls tr L).1 (fold_within hc ls (L, false) hL)
  else L
termination_by measure ls U L
decreasing_by exact measure_round_lt hc hL _h

/-- **Post-fixpoint**: for every block of `ls`, everything its transfer
computes from the solution is in its set. -/
theorem solve_fix (ls : List Label) (U : List α) (tr : (Label → List α) → Label → List α)
    (hc : Closed U tr) (L : Sol α) (hL : Within U L.get) {l : Label} (hl : l ∈ ls) :
    ∀ x ∈ tr (solve ls U tr hc L hL).get l, x ∈ (solve ls U tr hc L hL).get l := by
  fun_induction solve ls U tr hc L hL with
  | case1 L hL h ih => exact ih
  | case2 L hL h =>
    intro x hx
    have he := (fold_false ls L (by simpa [round] using h)).2 l hl
    refine Classical.byContradiction fun hn => ?_
    have : x ∈ extra tr L l := mem_extra.mpr ⟨hx, hn⟩
    rw [he] at this; cases this

/-- The solution stays inside `U`. -/
theorem solve_sub (ls : List Label) (U : List α) (tr : (Label → List α) → Label → List α)
    (hc : Closed U tr) (L : Sol α) (hL : Within U L.get) : Within U (solve ls U tr hc L hL).get := by
  fun_induction solve ls U tr hc L hL with
  | case1 L hL h ih => exact ih
  | case2 L hL h => exact hL

end VerifiedCC.IR.Live
