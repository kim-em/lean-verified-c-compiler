/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.ImageRuns

/-!
# The pieces of a well-formed link: order and section hulls

The order of a well-formed link's pieces (`wf_sorted`) and the
per-object section ranges (`Link.Linked.hulls`) inside the global hull
of their kind (`hulls_sub_hull`), for `DataLink` and `LinkOut`.
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Target

/-- The pieces' order: each ends before the next starts (the section
order within one loaded object is `ImageRuns.RankLe`). -/
def PieceLe (p q : Link.Piece) : Prop := p.hi ≤ q.base

theorem pairwise_of_adj : ∀ l : List Link.Piece,
    (∀ x ∈ l.zip l.tail, PieceLe x.1 x.2) → l.Pairwise PieceLe
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | p :: q :: rest, h => by
    have hq := pairwise_of_adj (q :: rest) (fun x hx => h x (by simp at hx ⊢; exact Or.inr hx))
    have hpq : PieceLe p q := h (p, q) (by simp)
    refine List.Pairwise.cons ?_ hq
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hpq
    · have hqr := List.rel_of_pairwise_cons hq hr
      have : q.base ≤ q.hi := Nat.le_add_right _ _
      unfold PieceLe at hpq hqr ⊢
      omega

theorem wf_sorted {L : Link.Linked} (h : L.wfErrors = []) : L.pieces.Pairwise PieceLe := by
  unfold Link.Linked.wfErrors at h
  simp only [List.append_eq_nil_iff] at h
  apply pairwise_of_adj
  intro x hx
  have := List.filterMap_eq_nil_iff.mp h.1.1.1.1.1.1 x hx
  split at this
  · rename_i hc; exact hc.1
  · cases this

/-- **Section order within each loaded object**, of every two pieces of a
well-formed link whose objects do not interleave. -/
theorem wf_ranked {L : Link.Linked} (h : L.wfErrors = []) (hi : L.imageErrors = []) :
    L.pieces.Pairwise Target.ImageRuns.RankLe := by
  refine Target.ImageRuns.pairwise_ranked _ (Target.ImageRuns.runs_of_images hi) ?_
  unfold Link.Linked.wfErrors at h
  simp only [List.append_eq_nil_iff] at h
  intro x hx
  have := List.filterMap_eq_nil_iff.mp h.1.1.1.1.1.1 x hx
  split at this
  · rename_i hc; exact hc
  · cases this


theorem hi_le_last : ∀ (l : List Link.Piece) (d : Link.Piece), l.Pairwise PieceLe → ∀ x ∈ l,
    x.hi ≤ (l.getLast?.getD d).hi
  | [], _, _, x, hx => by cases hx
  | [y], _, _, x, hx => by simp at hx; subst hx; simp
  | y :: z :: zs, d, hp, x, hx => by
    have hl : (y :: z :: zs).getLast?.getD d = (z :: zs).getLast?.getD d := by
      simp [List.getLast?_cons_cons]
    rw [hl]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · have hlast : (z :: zs).getLast?.getD d ∈ z :: zs := by
        rw [List.getLast?_eq_some_getLast (by simp)]; exact List.getLast_mem _
      have h1 : (_ : Nat) ≤ _ := List.rel_of_pairwise_cons hp hlast
      have h2 : ((z :: zs).getLast?.getD d).base ≤ ((z :: zs).getLast?.getD d).hi := Nat.le_add_right _ _
      omega
    · exact hi_le_last (z :: zs) d (List.Pairwise.of_cons hp) x (by simpa using hx)

theorem pairwise_total {R : Link.Piece → Link.Piece → Prop} : ∀ {l : List Link.Piece}, l.Pairwise R →
    ∀ {x y}, x ∈ l → y ∈ l → x = y ∨ R x y ∨ R y x
  | [], _, _, _, hx, _ => by cases hx
  | z :: zs, hp, x, y, hx, hy => by
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (List.rel_of_pairwise_cons hp hy))
    · exact Or.inr (Or.inr (List.rel_of_pairwise_cons hp hx))
    · exact pairwise_total (List.Pairwise.of_cons hp) hx hy

theorem eraseDups_nodup : ∀ l : List Nat, l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: as => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨fun h => ?_, eraseDups_nodup _⟩
    rw [List.mem_eraseDups, List.mem_filter] at h
    simp at h
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- A sorted list of pieces lies between its first piece's base and its
last piece's end. -/
theorem in_hull {q : Link.Piece} {qs : List Link.Piece} (hs : (q :: qs).Pairwise PieceLe) {x : Link.Piece}
    (hx : x ∈ q :: qs) : q.base ≤ x.base ∧ x.hi ≤ (qs.getLast?.getD q).hi := by
  refine ⟨?_, ?_⟩
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.le_refl _
    · have h3 : (_ : Nat) ≤ _ := List.rel_of_pairwise_cons hs hx
      have h4 : q.base ≤ q.hi := Nat.le_add_right _ _
      omega
  · have := hi_le_last (q :: qs) q hs x hx
    have hl : (q :: qs).getLast?.getD q = qs.getLast?.getD q := by
      cases qs <;> simp [List.getLast?_cons_cons]
    rw [hl] at this
    exact this

theorem last_mem (q : Link.Piece) (qs : List Link.Piece) : qs.getLast?.getD q ∈ q :: qs := by
  cases qs with
  | nil => simp
  | cons _ _ =>
    simp only [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.getD_some]
    exact List.mem_cons_of_mem _ (List.getLast_mem _)

theorem mem_ofKindIn {L : Link.Linked} {i : Nat} {k : Link.SecKind} {p : Link.Piece} :
    p ∈ L.ofKindIn i k ↔ p ∈ L.pieces ∧ p.image = i ∧ p.kind = k := by
  simp [Link.Linked.ofKindIn]

/-- A range of `Linked.hulls k` is the hull of the pieces of kind `k` of
one loaded object. -/
theorem mem_hulls {L : Link.Linked} {k : Link.SecKind} {r : Nat × Nat} :
    r ∈ L.hulls k ↔ ∃ i q qs, L.ofKindIn i k = q :: qs ∧ r = (q.base, (qs.getLast?.getD q).hi) := by
  unfold Link.Linked.hulls Link.Linked.hullIn
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨i, -, hi⟩
    split at hi
    · cases hi
    · rename_i q qs hq; cases hi; exact ⟨i, q, qs, hq, rfl⟩
  · rintro ⟨i, q, qs, hq, rfl⟩
    have hqm : q ∈ L.ofKindIn i k := by rw [hq]; exact List.mem_cons_self
    have := mem_ofKindIn.mp hqm
    refine ⟨i, ?_, by rw [hq]⟩
    unfold Link.Linked.images
    rw [List.mem_eraseDups]
    exact List.mem_map.mpr ⟨q, this.1, this.2.1⟩

/-- In a well-formed linked program, every piece lies inside the range of
its kind of its loaded object. -/
theorem piece_in_hulls {L : Link.Linked} (h : L.wfErrors = []) {p : Link.Piece} (hp : p ∈ L.pieces)
    {k : Link.SecKind} (hk : p.kind = k) : ∃ r ∈ L.hulls k, r.1 ≤ p.base ∧ p.hi ≤ r.2 := by
  have hm : p ∈ L.ofKindIn p.image k := mem_ofKindIn.mpr ⟨hp, rfl, hk⟩
  have hs : (L.ofKindIn p.image k).Pairwise PieceLe := (wf_sorted h).filter _
  obtain ⟨q, qs, hof⟩ : ∃ q qs, L.ofKindIn p.image k = q :: qs := by
    cases hc : L.ofKindIn p.image k with
    | nil => rw [hc] at hm; cases hm
    | cons q qs => exact ⟨q, qs, rfl⟩
  rw [hof] at hm hs
  exact ⟨_, mem_hulls.mpr ⟨_, q, qs, hof, rfl⟩, in_hull hs hm⟩

/-- **Two loaded objects are apart** in a well-formed linked program whose
objects do not interleave: every piece of one ends before every piece of
the other starts. -/
theorem images_apart {L : Link.Linked} (h : L.wfErrors = []) (hi : L.imageErrors = []) {i j : Nat}
    (hij : i ≠ j) :
    (∀ x ∈ L.pieces, x.image = i → ∀ y ∈ L.pieces, y.image = j → x.hi ≤ y.base) ∨
      (∀ x ∈ L.pieces, x.image = j → ∀ y ∈ L.pieces, y.image = i → x.hi ≤ y.base) := by
  have hs := wf_sorted h
  have go : ∀ {i j : Nat}, Target.ImageRuns.Before L.pieces i j →
      ∀ x ∈ L.pieces, x.image = i → ∀ y ∈ L.pieces, y.image = j → x.hi ≤ y.base := by
    rintro i j ⟨A, B, hAB, hA, hB⟩ x hx hxi y hy hyj
    rw [hAB] at hs
    exact (List.pairwise_append.mp hs).2.2 x (hA x hx hxi) y (hB y hy hyj)
  rcases Target.ImageRuns.runs_apart _ (Target.ImageRuns.runs_of_images hi) hij with hb | hb
  · exact Or.inl (go hb)
  · exact Or.inr (go hb)

/-- **The ranges of a kind are disjoint** in a well-formed linked program
whose loaded objects do not interleave: those of different objects do
not meet. -/
theorem hulls_disjoint {L : Link.Linked} (h : L.wfErrors = []) (hi : L.imageErrors = []) (k : Link.SecKind) :
    (L.hulls k).Pairwise fun r r' => r.2 ≤ r'.1 ∨ r'.2 ≤ r.1 := by
  have hnd : L.images.Pairwise (· ≠ ·) := eraseDups_nodup _
  unfold Link.Linked.hulls
  refine hnd.filterMap _ ?_
  intro i j hij b hb b' hb'
  unfold Link.Linked.hullIn at hb hb'
  split at hb
  · cases hb
  rename_i q qs hq
  split at hb'
  · cases hb'
  rename_i q' qs' hq'
  cases hb; cases hb'
  have hl := mem_ofKindIn.mp (hq ▸ last_mem q qs)
  have hf := mem_ofKindIn.mp (hq ▸ (List.mem_cons_self : q ∈ q :: qs))
  have hl' := mem_ofKindIn.mp (hq' ▸ last_mem q' qs')
  have hf' := mem_ofKindIn.mp (hq' ▸ (List.mem_cons_self : q' ∈ q' :: qs'))
  rcases images_apart h hi hij with H | H
  · exact Or.inl (H _ hl.1 hl.2.1 _ hf'.1 hf'.2.1)
  · exact Or.inr (H _ hl'.1 hl'.2.1 _ hf.1 hf.2.1)

/-- In a well-formed linked program, every range of a kind lies inside
the hull of all its pieces (`Linked.hull`). -/
theorem hulls_sub_hull {L : Link.Linked} (h : L.wfErrors = []) {k : Link.SecKind} {r : Nat × Nat}
    (hr : r ∈ L.hulls k) : L.ofKind k ≠ [] ∧ (L.hull k).1 ≤ r.1 ∧ r.2 ≤ (L.hull k).2 := by
  obtain ⟨i, q, qs, hof, rfl⟩ := mem_hulls.mp hr
  have hl := mem_ofKindIn.mp (hof ▸ last_mem q qs)
  have hf := mem_ofKindIn.mp (hof ▸ (List.mem_cons_self : q ∈ q :: qs))
  have hk : ∀ x, x ∈ L.pieces → x.kind = k → x ∈ L.ofKind k := fun x hx hxk =>
    List.mem_filter.mpr ⟨hx, by simp [hxk]⟩
  have hs : (L.ofKind k).Pairwise PieceLe := (wf_sorted h).filter _
  have hqm := hk q hf.1 hf.2.2
  have hlm := hk _ hl.1 hl.2.2
  unfold Link.Linked.hull
  revert hs hqm hlm
  cases L.ofKind k with
  | nil => intro _ hqm; cases hqm
  | cons q0 qs0 =>
    intro hs hqm hlm
    exact ⟨List.cons_ne_nil _ _, (in_hull hs hqm).1, (in_hull hs hlm).2⟩

/-- **Read-only data**: in a well-formed linked program, every byte of a
`.rodata` piece is read-only in its image. -/
theorem rodata_readOnly {L : Link.Linked} (h : L.wfErrors = []) (st : Link.Linked.Stack) {p : Link.Piece}
    (hp : p ∈ L.pieces) (hk : p.kind = .rodata) {a : Nat} (h1 : p.base ≤ a) (h2 : a < p.hi) :
    (L.toImage st).ReadOnlyAt a := by
  obtain ⟨r, hr, h3, h4⟩ := piece_in_hulls h hp hk
  exact ⟨r, List.mem_append_left _ hr, by omega, by omega⟩

/-- **Writable data**: in a well-formed linked program whose loaded
objects do not interleave, no byte of a
`.data` or `.bss` piece outside the kept ranges (`Linked.relro`) is
read-only in its image. -/
theorem data_not_readOnly {L : Link.Linked} (h : L.wfErrors = []) (hi : L.imageErrors = []) (st : Link.Linked.Stack) {p : Link.Piece}
    (hp : p ∈ L.pieces) (hk : p.kind = .data ∨ p.kind = .bss) {a : Nat} (h1 : p.base ≤ a) (h2 : a < p.hi)
    (hrel : ∀ r ∈ L.relro, a < r.1 ∨ r.2 ≤ a) :
    ¬ (L.toImage st).ReadOnlyAt a := by
  rintro ⟨r, hr, hr1, hr2⟩
  simp only [Link.Linked.toImage, List.mem_append] at hr
  rcases hr with hr | hr
  case inr => rcases hrel r hr with h' | h' <;> omega
  obtain ⟨i, q, qs, hof, rfl⟩ := mem_hulls.mp hr
  have hl := mem_ofKindIn.mp (hof ▸ last_mem q qs)
  have hf := mem_ofKindIn.mp (hof ▸ (List.mem_cons_self : q ∈ q :: qs))
  simp only at hr1 hr2
  have hrank : ∀ x y : Link.Piece, x.kind = .rodata → (y.kind = .data ∨ y.kind = .bss) → ¬ y.kind.rank ≤ x.kind.rank := by
    intro x y hx hy; rcases hy with hy | hy <;> simp [hx, hy, Link.SecKind.rank]
  by_cases him : p.image = i
  · rcases pairwise_total (wf_ranked h hi) hl.1 hp with heq | hle | hle
    · rw [heq] at hl; rcases hk with hk | hk <;> rw [hk] at hl <;> cases hl.2.2
    · have := hle.1; omega
    · exact hrank _ _ hl.2.2 hk (hle.2 (by rw [him, hl.2.1]))
  · rcases images_apart h hi (Ne.symm him) with H | H
    · have := H _ hl.1 hl.2.1 p hp rfl; omega
    · have := H p hp rfl q hf.1 hf.2.1; omega


end VerifiedCC.Proof.Emit
