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
(its uses, and what its successors need that it does not define). The
proofs need only that the result is a **post-fixpoint**: a larger set is
sound, and only makes more registers interfere, or (selection's entry
zeroing, `Select.entryTemps`) zeroes more temporaries. That it is also
the **least** one (`solve_least`, for a monotone transfer) is what
keeps the entry zeroing to the temporaries that some path from the
entry reads before defining: in strict SSA none of those has a
definition, so the zeroing adds no second one (SSA.md 5.4). A
temporary that every path defines before reading is not zeroed.

`solve ls U tr hc pred L hL` runs a worklist over the blocks `ls`,
initially all of them in the order of `ls` (for a backward problem the
caller lists them in reverse order, so that a chain converges in one
pass). The first block of the worklist adds to its set what its
transfer `tr` gives and is not there yet; if it added something, its
predecessors (`pred`) go to the front of the worklist, as the blocks
whose transfer reads its set (`Local`, proved by the caller). A block
that adds nothing is dropped. So a set that grows sends only its
readers back, not every block: a cyclic graph does not cost a full
sweep per block a register travels. Solving stops when the worklist is
empty. Termination is by lattice height, then worklist length (PLAN.md,
*No fuel*): the transfer stays inside a finite universe `U` whenever
the sets do (`Closed`, proved once by the caller and not evaluated), so
each visit either lowers the number of pairs (block, element of `U`)
not yet in a set, or shortens the worklist. The result is a
post-fixpoint (`solve_fix`: every block off the worklist is fixed, an
invariant that `Local` keeps), stays inside `U` (`solve_sub`), and lies
inside every post-fixpoint above the initial sets (`solve_least`: each
addition is computed from sets inside it).

Sets are lists (membership is what the proofs use), the solution a hash
map by label. Bit sets are a compile-time improvement behind the same
theorems.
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

/-- Adding the extra of a block that has one lowers the measure: the
block gains an element of `U` it did not have. -/
theorem measure_step_lt {ls : List Label} {U : List α} {tr} (hc : Closed U tr) {L : Sol α}
    (hL : Within U L.get) {l : Label} (hl : l ∈ ls) (he : (extra tr L l).isEmpty = false) :
    measure ls U (step tr (L, false) l).1 < measure ls U L := by
  obtain ⟨y, hy⟩ : ∃ y, y ∈ extra tr L l := by
    cases hx : extra tr L l with
    | nil => rw [hx] at he; cases he
    | cons y _ => exact ⟨y, List.mem_cons_self⟩
  have hy' := mem_extra.mp hy
  have hmono : ∀ k x, x ∈ L.get k → x ∈ (step tr (L, false) l).1.get k := fun k x hx =>
    step_mono (p := (L, false)) hx
  have hin : y ∈ (step tr (L, false) l).1.get l := by
    unfold step; simp only [he, Bool.false_eq_true, ↓reduceIte, get_insert]
    exact List.mem_append_right _ hy
  have hle : ∀ k ∈ ls, (U.filter (· ∉ (step tr (L, false) l).1.get k)).length ≤ (U.filter (· ∉ L.get k)).length :=
    fun k _ => length_filter_le_of fun x _ hx => by
      simp only [decide_eq_true_eq] at hx ⊢
      exact fun h' => hx (hmono k x h')
  refine sum_map_lt hle hl (length_filter_lt_of (fun x _ hx => ?_) (hc _ hL l y hy'.1) ?_ ?_)
  · simp only [decide_eq_true_eq] at hx ⊢
    exact fun h' => hx (hmono l x h')
  · simpa using hy'.2
  · simp only [decide_eq_false_iff_not, Decidable.not_not]; exact hin

/-- Block `l`'s transfer reads only the sets of the blocks `s` that list
`l` among their predecessors (`pred s`): when one of those grows, `l` is
the block to revisit. -/
def Local (pred : Label → List Label) (tr : (Label → List α) → Label → List α) : Prop :=
  ∀ l (L L' : Label → List α), (∀ s, l ∈ pred s → L s = L' s) → tr L l = tr L' l

/-- Block `l`'s set with `ex` added. -/
def grow (L : Sol α) (l : Label) (ex : List α) : Sol α := L.insert l (L.get l ++ ex)

theorem step_eq_grow {tr} {L : Sol α} {l : Label} (he : (extra tr L l).isEmpty = false) :
    (step tr (L, false) l).1 = grow L l (extra tr L l) := by
  unfold step grow; simp [he]

/-- Queue the blocks `ks` that are among `ls` (`inLs`) and not pending
(`p`), each at most once (two edges to the same block list it twice
among the predecessors): the queued blocks, and the pending set with
them. -/
def enqueue (inLs : Std.HashSet Label) : List Label → List Label × Std.HashSet Label → List Label × Std.HashSet Label
  | [], acc => acc
  | k :: ks, (q, p) =>
    enqueue inLs ks (if inLs.contains k && !p.contains k then (k :: q, p.insert k) else (q, p))

theorem enqueue_spec (inLs : Std.HashSet Label) : ∀ (ks q : List Label) (p : Std.HashSet Label),
    (∀ k, (enqueue inLs ks (q, p)).2.contains k = true → k ∈ (enqueue inLs ks (q, p)).1 ∨ p.contains k = true) ∧
    (∀ k ∈ ks, inLs.contains k = true → (enqueue inLs ks (q, p)).2.contains k = true) ∧
    (∀ k ∈ (enqueue inLs ks (q, p)).1, k ∈ q ∨ inLs.contains k = true) ∧
    (∀ k, p.contains k = true → (enqueue inLs ks (q, p)).2.contains k = true) ∧
    (∀ k ∈ q, k ∈ (enqueue inLs ks (q, p)).1)
  | [], q, p => by
    simp only [enqueue]
    exact ⟨fun _ h => Or.inr h, fun _ h => (by cases h), fun _ h => Or.inl h, fun _ h => h, fun _ h => h⟩
  | k :: ks, q, p => by
    simp only [enqueue]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨A, B, C, D, E⟩ := enqueue_spec inLs ks (k :: q) (p.insert k)
      refine ⟨fun k' h => ?_, fun k' hk' hin => ?_, fun k' h => ?_, fun k' h => D k' (by simp [h]),
        fun k' h => E k' (List.mem_cons_of_mem _ h)⟩
      · rcases A k' h with h | h
        · exact .inl h
        · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at h
          rcases h with rfl | h
          · exact .inl (E _ List.mem_cons_self)
          · exact .inr h
      · rcases List.mem_cons.mp hk' with rfl | hk'
        · exact D _ (by simp)
        · exact B k' hk' hin
      · rcases C k' h with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inr hc.1
          · exact .inl h
        · exact .inr h
    · rename_i hc
      obtain ⟨A, B, C, D, E⟩ := enqueue_spec inLs ks q p
      refine ⟨A, fun k' hk' hin => ?_, C, D, E⟩
      rcases List.mem_cons.mp hk' with rfl | hk'
      · have : p.contains k' = true := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false] at hc
          exact hc hin
        exact D _ this
      · exact B k' hk' hin

/-- The worklist loop. The first block of the worklist adds its extra
(computed once), if any, and then those of its predecessors that are
among `ls` (tested in the hash set `inLs`) and not already pending go
to the front of the worklist, each once (`enqueue`); a pending block
keeps its place, so the
initial order is kept as far as it can be. A block with nothing to add
is dropped. `pend` holds the pending blocks (all of them, as a matter of
efficiency; only that it holds no others matters for the proofs). Each
visit either grows a set, lowering `measure`, or shortens the
worklist. -/
def solveGo (ls : List Label) (inLs : Std.HashSet Label) (hin : ∀ k, inLs.contains k = true → k ∈ ls)
    (U : List α) (tr : (Label → List α) → Label → List α) (hc : Closed U tr) (pred : Label → List Label)
    (wl : List Label) (pend : Std.HashSet Label) (hw : ∀ k ∈ wl, k ∈ ls)
    (hp : ∀ k, pend.contains k = true → k ∈ wl) (L : Sol α) (hL : Within U L.get) : Sol α :=
  match wl, hw, hp with
  | [], _, _ => L
  | l :: rest, hw, hp =>
    let ex := extra tr L l
    let pend' := pend.erase l
    have hp' : ∀ k, pend'.contains k = true → k ∈ rest := fun k hk => by
      simp only [pend', Std.HashSet.contains_erase, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hk
      exact (List.mem_cons.mp (hp k hk.2)).resolve_left (Ne.symm hk.1)
    if he : ex.isEmpty then
      solveGo ls inLs hin U tr hc pred rest pend' (fun k hk => hw k (List.mem_cons_of_mem _ hk)) hp' L hL
    else
      let q := enqueue inLs (pred l) ([], pend')
      have hq := enqueue_spec inLs (pred l) [] pend'
      solveGo ls inLs hin U tr hc pred (q.1 ++ rest) q.2
        (fun k hk => by
          rcases List.mem_append.mp hk with hk | hk
          · exact hin k ((hq.2.2.1 k hk).resolve_left (List.not_mem_nil))
          · exact hw k (List.mem_cons_of_mem _ hk))
        (fun k hk => by
          rcases hq.1 k hk with hk | hk
          · exact List.mem_append_left _ hk
          · exact List.mem_append_right _ (hp' k hk))
        (grow L l ex) (step_eq_grow (tr := tr) (by simpa using he) ▸ step_within hc hL)
termination_by (measure ls U L, wl.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · refine Prod.Lex.left _ _ ?_
    have := measure_step_lt hc hL (hw l List.mem_cons_self) (by simpa using he)
    rwa [step_eq_grow (by simpa using he)] at this

/-- **The solver**: a worklist over the blocks `ls`, initially all of
them in the order of `ls` (for a backward problem, reverse order, so
that a chain converges in one pass), with `pred` giving the blocks to
revisit when a set grows (`Local`). `U`, `hc` and `hL` are only for
termination; `Local` is only for the post-fixpoint. -/
def solve (ls : List Label) (U : List α) (tr : (Label → List α) → Label → List α) (hc : Closed U tr)
    (pred : Label → List Label) (L : Sol α) (hL : Within U L.get) : Sol α :=
  let inLs := Std.HashSet.ofList ls
  solveGo ls inLs (fun k h => by simpa [inLs, Std.HashSet.contains_ofList] using h) U tr hc pred
    ls inLs (fun _ h => h) (fun k h => by simpa [inLs, Std.HashSet.contains_ofList] using h) L hL

/-- The loop's invariant: every block of `ls` off the worklist is
fixed. -/
theorem solveGo_fix (ls : List Label) (inLs : Std.HashSet Label) (hin : ∀ k, inLs.contains k = true → k ∈ ls)
    (hin' : ∀ k ∈ ls, inLs.contains k = true)
    (U : List α) (tr : (Label → List α) → Label → List α) (hc : Closed U tr) (pred : Label → List Label)
    (hloc : Local pred tr) (wl : List Label) (pend : Std.HashSet Label) (hw : ∀ k ∈ wl, k ∈ ls)
    (hp : ∀ k, pend.contains k = true → k ∈ wl) (L : Sol α) (hL : Within U L.get)
    (hinv : ∀ k ∈ ls, k ∉ wl → ∀ x ∈ tr L.get k, x ∈ L.get k) :
    ∀ k ∈ ls, ∀ x ∈ tr (solveGo ls inLs hin U tr hc pred wl pend hw hp L hL).get k,
      x ∈ (solveGo ls inLs hin U tr hc pred wl pend hw hp L hL).get k := by
  revert hinv
  fun_induction solveGo ls inLs hin U tr hc pred wl pend hw hp L hL with
  | case1 => exact fun hinv k hk => hinv k hk (List.not_mem_nil)
  | case2 pend L hL l rest _ _ ex pend' hp' he _ _ ih =>
    intro hinv
    refine ih fun k hk hkr x hx => ?_
    by_cases e : k = l
    · subst e
      refine Classical.byContradiction fun hn => ?_
      have : x ∈ extra tr L k := mem_extra.mpr ⟨hx, hn⟩
      rw [show extra tr L k = [] from List.isEmpty_iff.mp he] at this; cases this
    · exact hinv k hk (fun h => (List.mem_cons.mp h).elim e hkr) x hx
  | case3 pend L hL l rest _ _ ex pend' hp' he q hq _ _ ih =>
    intro hinv
    refine ih fun k hk hkr x hx => ?_
    have hkp : k ∉ pred l := fun h => by
      rcases hq.1 k (hq.2.1 k h (hin' k hk)) with h' | h'
      · exact hkr (List.mem_append_left _ h')
      · exact hkr (List.mem_append_right _ (hp' k h'))
    have hget : ∀ s, s ≠ l → (grow L l ex).get s = L.get s := by
      intro s hs
      unfold grow; rw [get_insert]; simp [Ne.symm hs]
    rw [hloc k _ L.get (fun s hs => hget s (fun e => hkp (e ▸ hs)))] at hx
    by_cases e : k = l
    · subst e
      unfold grow; rw [get_insert]; simp only [↓reduceIte]
      by_cases hm : x ∈ L.get k
      · exact List.mem_append_left _ hm
      · exact List.mem_append_right _ (show x ∈ extra tr L k from mem_extra.mpr ⟨hx, hm⟩)
    · rw [hget k e]
      exact hinv k hk (fun h => (List.mem_cons.mp h).elim e (fun h' => hkr (List.mem_append_right _ h'))) x hx

/-- **Post-fixpoint**: for every block of `ls`, everything its transfer
computes from the solution is in its set. -/
theorem solve_fix (ls : List Label) (U : List α) (tr : (Label → List α) → Label → List α)
    (hc : Closed U tr) (pred : Label → List Label) (hloc : Local pred tr) (L : Sol α) (hL : Within U L.get)
    {l : Label} (hl : l ∈ ls) :
    ∀ x ∈ tr (solve ls U tr hc pred L hL).get l, x ∈ (solve ls U tr hc pred L hL).get l :=
  solveGo_fix ls _ _ (fun k hk => by simpa [Std.HashSet.contains_ofList] using hk) U tr hc pred hloc ls _ _ _ L hL
    (fun _ hk hn => absurd hk hn) l hl

theorem solveGo_sub (ls : List Label) (inLs : Std.HashSet Label) (hin : ∀ k, inLs.contains k = true → k ∈ ls)
    (U : List α) (tr : (Label → List α) → Label → List α) (hc : Closed U tr) (pred : Label → List Label)
    (wl : List Label) (pend : Std.HashSet Label) (hw : ∀ k ∈ wl, k ∈ ls)
    (hp : ∀ k, pend.contains k = true → k ∈ wl) (L : Sol α) (hL : Within U L.get) :
    Within U (solveGo ls inLs hin U tr hc pred wl pend hw hp L hL).get := by
  fun_induction solveGo ls inLs hin U tr hc pred wl pend hw hp L hL with
  | case1 => assumption
  | case2 => assumption
  | case3 => assumption

/-- The solution stays inside `U`. -/
theorem solve_sub (ls : List Label) (U : List α) (tr : (Label → List α) → Label → List α)
    (hc : Closed U tr) (pred : Label → List Label) (L : Sol α) (hL : Within U L.get) :
    Within U (solve ls U tr hc pred L hL).get :=
  solveGo_sub _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The transfer is monotone: larger sets give a larger result. -/
def Mono (tr : (Label → List α) → Label → List α) : Prop :=
  ∀ L L' : Label → List α, (∀ l, ∀ x ∈ L l, x ∈ L' l) → ∀ l, ∀ x ∈ tr L l, x ∈ tr L' l

theorem solveGo_least (ls : List Label) (inLs : Std.HashSet Label) (hin : ∀ k, inLs.contains k = true → k ∈ ls)
    (U : List α) (tr : (Label → List α) → Label → List α) (hc : Closed U tr) (pred : Label → List Label)
    (hmono : Mono tr) (M : Label → List α) (hM : ∀ l ∈ ls, ∀ x ∈ tr M l, x ∈ M l)
    (wl : List Label) (pend : Std.HashSet Label) (hw : ∀ k ∈ wl, k ∈ ls)
    (hp : ∀ k, pend.contains k = true → k ∈ wl) (L : Sol α) (hL : Within U L.get)
    (hLM : ∀ l, ∀ x ∈ L.get l, x ∈ M l) :
    ∀ l, ∀ x ∈ (solveGo ls inLs hin U tr hc pred wl pend hw hp L hL).get l, x ∈ M l := by
  revert hLM
  fun_induction solveGo ls inLs hin U tr hc pred wl pend hw hp L hL with
  | case1 => exact id
  | case2 => assumption
  | case3 pend L hL l rest hw _ ex pend' hp' he q hq _ _ ih =>
    intro hLM
    refine ih fun k x hx => ?_
    unfold grow at hx; rw [get_insert] at hx
    split at hx
    · rename_i e; subst e
      rcases List.mem_append.mp hx with hx | hx
      · exact hLM _ x hx
      · exact hM _ (hw _ List.mem_cons_self) x (hmono _ _ hLM _ x (mem_extra.mp hx).1)
    · exact hLM k x hx

/-- **Least**: for a monotone transfer, the solution lies inside every
post-fixpoint `M` over `ls` that contains the initial sets. So the
solver computes no more than the least solution above `L`. -/
theorem solve_least (ls : List Label) (U : List α) (tr : (Label → List α) → Label → List α)
    (hc : Closed U tr) (pred : Label → List Label) (L : Sol α) (hL : Within U L.get) (hmono : Mono tr)
    (M : Label → List α) (hM : ∀ l ∈ ls, ∀ x ∈ tr M l, x ∈ M l) (hLM : ∀ l, ∀ x ∈ L.get l, x ∈ M l) :
    ∀ l, ∀ x ∈ (solve ls U tr hc pred L hL).get l, x ∈ M l :=
  solveGo_least _ _ _ _ _ _ _ hmono M hM _ _ _ _ _ _ hLM

end VerifiedCC.IR.Live
