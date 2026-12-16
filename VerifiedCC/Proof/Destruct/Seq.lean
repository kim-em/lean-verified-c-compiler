/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Destruct
import VerifiedCC.Backend.X64.Mx.Sem

/-!
# The sequentialisation lemma

docs/design/SSA.md, section 4. A parallel copy (pairs `(destination,
source)`, the destinations distinct) assigns every destination the value
its source held before the copy (`par`). Run one after the other
(`runMoves`), the moves `seq t ps` give the same registers except at the
scratch register `t`, when `t` is no destination (`seq_spec`). The proof
is by induction on the algorithm's steps, with the invariant that the
parallel copy of the pending pairs, from the current registers, is the
parallel copy of the original pairs from the original registers (except
at `t`): an emitted copy `d ← s` writes a register no pending pair reads
(`par_free`), and a cycle broken at `a ← b` saves `a` in `t` first and
makes its readers read `t` (`par_cycle`). A cycle is only broken when
every pending destination is read, and then every pending source is a
destination (`srcs_dsts`, by counting), so no pending pair reads `t`,
which the save overwrites.

`par_copies`: the parallel copy of an edge's non-coalesced pairs is the
edge transfer of `Mx` (`assignParams`) when the parameters are distinct.
-/

namespace VerifiedCC.Proof.Destruct

open VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Destruct

/-- The source of the first pair with destination `r`. -/
def look (r : VReg) : List (VReg × VReg) → Option VReg
  | [] => none
  | p :: ps => if p.1 = r then some p.2 else look r ps

/-- The parallel copy `ps` from registers `ρ`. -/
def par (ρ : Regs) (ps : List (VReg × VReg)) : Regs := fun r =>
  match look r ps with
  | some s => ρ s
  | none => ρ r

/-- The moves `ps`, one after the other. -/
def runMoves (ρ : Regs) : List (VReg × VReg) → Regs
  | [] => ρ
  | p :: ps => runMoves (ρ.set p.1 (ρ p.2)) ps

theorem runMoves_append (ρ : Regs) (ms ms' : List (VReg × VReg)) :
    runMoves ρ (ms ++ ms') = runMoves (runMoves ρ ms) ms' := by
  induction ms generalizing ρ with
  | nil => rfl
  | cons p ms ih => exact ih _

/-! ### Lookups -/

theorem look_none {r : VReg} : ∀ {ps : List (VReg × VReg)}, r ∉ ps.map (·.1) → look r ps = none
  | [], _ => rfl
  | p :: ps, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [look, Ne.symm h.1, ↓reduceIte]
    exact look_none h.2

theorem look_some {r s : VReg} : ∀ {ps : List (VReg × VReg)}, (ps.map (·.1)).Nodup → (r, s) ∈ ps → look r ps = some s
  | [], _, h => nomatch h
  | p :: ps, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with rfl | h
    · simp [look]
    · have hne : p.1 ≠ r := fun he => hn.1 (he ▸ List.mem_map.mpr ⟨_, h, rfl⟩)
      simp only [look, hne, ↓reduceIte]
      exact look_some hn.2 h

theorem look_mem {r s : VReg} : ∀ {ps : List (VReg × VReg)}, look r ps = some s → (r, s) ∈ ps
  | [], h => nomatch h
  | p :: ps, h => by
    simp only [look] at h
    split at h
    · cases h; rename_i he; subst he; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (look_mem h)

theorem look_erase_ne {r : VReg} {p : VReg × VReg} (hp : p.1 ≠ r) :
    ∀ ps : List (VReg × VReg), look r (ps.erase p) = look r ps
  | [] => rfl
  | q :: qs => by
    rw [List.erase_cons]
    by_cases hq : q = p
    · subst hq; simp [look, hp]
    · have : (q == p) = false := by simpa using hq
      simp only [this, Bool.false_eq_true, ↓reduceIte, look]
      rw [look_erase_ne hp qs]

theorem not_mem_erase {p : VReg × VReg} : ∀ {ps : List (VReg × VReg)}, (ps.map (·.1)).Nodup → p ∈ ps →
    p.1 ∉ (ps.erase p).map (·.1)
  | [], _, h => nomatch h
  | q :: qs, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [List.erase_cons]
    by_cases hq : q = p
    · subst hq; simpa using hn.1
    · have : (q == p) = false := by simpa using hq
      simp only [this, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons, not_or]
      have hm : p ∈ qs := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hq
        · exact h
      exact ⟨fun he => hn.1 (he ▸ List.mem_map.mpr ⟨_, hm, rfl⟩), not_mem_erase hn.2 hm⟩

theorem map_fst_erase_sub {p : VReg × VReg} {ps : List (VReg × VReg)} :
    ((ps.erase p).map (·.1)).Sublist (ps.map (·.1)) :=
  List.erase_sublist.map _

/-- Pairs whose source is `a` read `t` instead. -/
def redirect (a t : VReg) (q : VReg × VReg) : VReg × VReg := if q.2 == a then (q.1, t) else q

theorem map_fst_redirect (a t : VReg) (ps : List (VReg × VReg)) : (ps.map (redirect a t)).map (·.1) = ps.map (·.1) := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, ih, List.cons.injEq, and_true]
    unfold redirect; split <;> rfl

theorem look_redirect (a t r : VReg) : ∀ ps : List (VReg × VReg),
    look r (ps.map (redirect a t)) = (look r ps).map fun s => if s == a then t else s
  | [] => rfl
  | q :: qs => by
    simp only [List.map_cons, look]
    unfold redirect
    by_cases hq : q.2 = a
    · have : (q.2 == a) = true := by simpa using hq
      simp only [this, ↓reduceIte]
      split
      · simp [hq]
      · exact look_redirect a t r qs
    · have : (q.2 == a) = false := by simpa using hq
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      split
      · simp [hq]
      · exact look_redirect a t r qs

/-! ### The steps -/

theorem set_apply {ρ : Regs} {r d : VReg} {x : BitVec 64} : ρ.set d x r = if r = d then x else ρ r := rfl

/-- An emitted copy whose destination no pending pair reads. -/
theorem par_free {ρ : Regs} {ps : List (VReg × VReg)} {d s : VReg} (hn : (ps.map (·.1)).Nodup) (hm : (d, s) ∈ ps)
    (hr : ∀ q ∈ ps, q.2 ≠ d) : par (ρ.set d (ρ s)) (ps.erase (d, s)) = par ρ ps := by
  funext r
  unfold par
  by_cases hrd : r = d
  · subst hrd
    rw [look_none (not_mem_erase hn hm), look_some hn hm]
    simp [set_apply]
  · rw [look_erase_ne (Ne.symm hrd) ps]
    cases hl : look r ps with
    | none => simp [set_apply, hrd]
    | some s' =>
      have : s' ≠ d := hr _ (look_mem hl)
      simp [set_apply, this]

/-- A cycle broken at its first pair `a ← b`, when no pending pair reads
`t`. -/
theorem par_cycle {ρ : Regs} {a b t : VReg} {rest : List (VReg × VReg)}
    (hn : (((a, b) :: rest).map (·.1)).Nodup) (hat : a ≠ t) (hs : ∀ q ∈ (a, b) :: rest, q.2 ≠ t) (r : VReg)
    (hr : r ≠ t) :
    par (((ρ.set t (ρ a)).set a ((ρ.set t (ρ a)) b))) (rest.map (redirect a t)) r = par ρ ((a, b) :: rest) r := by
  have hbt : b ≠ t := hs _ List.mem_cons_self
  simp only [List.map_cons, List.nodup_cons] at hn
  unfold par
  rw [look_redirect]
  by_cases hra : r = a
  · subst hra
    rw [look_none hn.1]
    simp [look, set_apply, hbt]
  · have hlook : look r ((a, b) :: rest) = look r rest := by simp [look, Ne.symm hra]
    rw [hlook]
    cases hl : look r rest with
    | none => simp [set_apply, hra, hr]
    | some s =>
      have hst : s ≠ t := hs _ (List.mem_cons_of_mem _ (look_mem hl))
      by_cases hsa : s = a
      · subst hsa; simp [set_apply, Ne.symm hat]
      · simp [set_apply, hsa, hst]

/-! ### Counting -/

theorem length_le_of_sub {l m : List VReg} (hn : l.Nodup) (hs : l ⊆ m) : l.length ≤ m.length := by
  induction l generalizing m with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at hn
    have hx : x ∈ m := hs List.mem_cons_self
    have hs' : l ⊆ m.erase x := fun y hy =>
      (List.mem_erase_of_ne (fun he => hn.1 (by subst he; exact hy))).mpr (hs (List.mem_cons_of_mem _ hy))
    have := ih hn.2 hs'
    rw [List.length_erase_of_mem hx] at this
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

/-- When every destination is read, every source is a destination. -/
theorem srcs_dsts {ps : List (VReg × VReg)} (hn : (ps.map (·.1)).Nodup)
    (hall : ∀ p ∈ ps, p.1 ∈ ps.map (·.2)) : ∀ q ∈ ps, q.2 ∈ ps.map (·.1) := by
  intro q hq
  refine Classical.byContradiction fun hnot => ?_
  have hsub : ps.map (·.1) ⊆ (ps.map (·.2)).erase q.2 := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    exact (List.mem_erase_of_ne (fun he => hnot (by rw [← he]; exact hd))).mpr (hall p hp)
  have h1 := length_le_of_sub hn hsub
  have hm : q.2 ∈ ps.map (·.2) := List.mem_map.mpr ⟨q, hq, rfl⟩
  rw [List.length_erase_of_mem hm, List.length_map, List.length_map] at h1
  have := List.length_pos_of_mem hq
  omega

/-! ### The algorithm -/

theorem elem_ids (x : VReg) : ∀ ps : List (VReg × VReg), (ps.map (·.2.id)).contains x.id = ps.any (·.2 == x)
  | [] => rfl
  | q :: ps => by
    rw [List.map_cons, List.contains_cons, List.any_cons, elem_ids x ps]
    congr 1
    obtain ⟨y⟩ := q.2
    obtain ⟨x⟩ := x
    by_cases h : y = x
    · subst h; simp
    · have h1 : (x == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      have h2 : ((⟨y⟩ : VReg) == ⟨x⟩) = false := beq_eq_false_iff_ne.mpr fun e => h (VReg.mk.inj e)
      rw [h1, h2]

theorem free_eq (ps : List (VReg × VReg)) : free (srcs ps) = fun p => !ps.any (·.2 == p.1) := by
  funext p
  simp only [free, srcs, Std.HashSet.contains_ofList, elem_ids]

theorem find_none {ps : List (VReg × VReg)} (h : ps.find? (free (srcs ps)) = none) :
    ∀ p ∈ ps, p.1 ∈ ps.map (·.2) := by
  rw [free_eq] at h
  intro p hp
  have := List.find?_eq_none.mp h p hp
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true, beq_iff_eq] at this
  obtain ⟨q, hq, he⟩ := this
  exact List.mem_map.mpr ⟨q, hq, he⟩

theorem find_some {ps : List (VReg × VReg)} {p : VReg × VReg} (h : ps.find? (free (srcs ps)) = some p) :
    p ∈ ps ∧ ∀ q ∈ ps, q.2 ≠ p.1 := by
  rw [free_eq] at h
  refine ⟨List.mem_of_find?_eq_some h, fun q hq he => ?_⟩
  have := List.find?_some h
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, beq_iff_eq] at this
  exact this q hq he

/-- **The sequentialisation lemma**: the moves `seq t ps`, run on `ρ`, give
the parallel copy `ps` from `ρ`, except at `t`, when the destinations are
distinct and `t` is none of them. -/
theorem seq_spec (t : VReg) (ps : List (VReg × VReg)) (ρ : Regs) (hn : (ps.map (·.1)).Nodup)
    (ht : t ∉ ps.map (·.1)) : ∀ r, r ≠ t → runMoves ρ (seq t ps) r = par ρ ps r := by
  intro r hr
  rw [seq]
  dsimp only
  split
  · rename_i p hf
    obtain ⟨hm, hread⟩ := find_some hf
    have hn' : ((ps.erase p).map (·.1)).Nodup := hn.sublist map_fst_erase_sub
    have ht' : t ∉ (ps.erase p).map (·.1) := fun h => ht (map_fst_erase_sub.subset h)
    simp only [runMoves]
    rw [seq_spec t (ps.erase p) _ hn' ht' r hr]
    rcases p with ⟨d, s⟩
    rw [par_free hn hm hread]
  · rename_i hf
    split
    · rfl
    · rename_i a b rest _ _
      have hall := srcs_dsts hn (find_none hf)
      have hs : ∀ q ∈ (a, b) :: rest, q.2 ≠ t := fun q hq he => ht (he ▸ hall q hq)
      have hat : a ≠ t := fun he => ht (he ▸ List.mem_cons_self)
      have hn' : ((rest.map (redirect a t)).map (·.1)).Nodup := by
        rw [map_fst_redirect]; exact (List.nodup_cons.mp hn).2
      have ht' : t ∉ (rest.map (redirect a t)).map (·.1) := by
        rw [map_fst_redirect]; exact fun h => ht (List.mem_cons_of_mem _ h)
      simp only [runMoves]
      have := seq_spec t (rest.map (redirect a t)) ((ρ.set t (ρ a)).set a ((ρ.set t (ρ a)) b)) hn' ht' r hr
      unfold redirect at this
      rw [this]
      exact par_cycle hn hat hs r hr
termination_by ps.length
decreasing_by
  all_goals first
    | (have := List.length_erase_of_mem hm; have := List.length_pos_of_mem hm; omega)
    | simp_all

theorem seq_eq_nil (t : VReg) (ps : List (VReg × VReg)) : seq t ps = [] ↔ ps = [] := by
  rw [seq]
  dsimp only
  split
  · rename_i p hf
    simp only [reduceCtorEq, false_iff]
    rintro rfl
    simp at hf
  · split <;> simp

/-! ### Edges -/

theorem nodup_reverse {l : List VReg} (h : l.Nodup) : l.reverse.Nodup := List.pairwise_reverse.mpr (h.imp Ne.symm)

theorem assignParams_not {ρ : Regs} {r : VReg} :
    ∀ (ps : List VReg) (vs : List (BitVec 64)), r ∉ ps → assignParams ρ ps vs r = ρ r
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, v :: vs, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [assignParams, Regs.set, h.1, ↓reduceIte]
    exact assignParams_not ps vs h.2

theorem assignParams_mem {ρ : Regs} {r : VReg} {x : BitVec 64} :
    ∀ (ps : List VReg) (vs : List (BitVec 64)), ps.Nodup → (r, x) ∈ ps.zip vs → assignParams ρ ps vs r = x
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | p :: ps, v :: vs, hn, h => by
    rw [List.nodup_cons] at hn
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    simp only [assignParams, Regs.set]
    rcases h with ⟨rfl, rfl⟩ | h
    · simp
    · have hr : r ∈ ps := (List.of_mem_zip h).1
      have : r ≠ p := fun he => hn.1 (he ▸ hr)
      simp only [this, ↓reduceIte]
      exact assignParams_mem ps vs hn.2 h

theorem mem_zip_reverse {α β : Type} {a : α} {b : β} :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length → (a, b) ∈ l₁.zip l₂ → (a, b) ∈ l₁.reverse.zip l₂.reverse
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: l₁, y :: l₂, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.reverse_cons]
    rw [List.zip_append (by simpa using hl)]
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact List.mem_append_right _ (by simp)
    · exact List.mem_append_left _ (mem_zip_reverse l₁ l₂ hl h)

theorem copies_nodup {ps : List VReg} {e : Edge} (hn : ps.Nodup) (hl : ps.length = e.args.length) :
    ((copies ps e).map (·.1)).Nodup := by
  have hfst : (ps.zip e.args).map (·.1) = ps := List.map_fst_zip (by omega)
  have hsub : ((copies ps e).map (·.1)).Sublist ((ps.zip e.args).map (·.1)) := (List.filter_sublist).map _
  rw [hfst] at hsub
  exact hn.sublist hsub

theorem copies_dst {ps : List VReg} {e : Edge} {d : VReg} (h : d ∈ (copies ps e).map (·.1)) : d ∈ ps := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact (List.of_mem_zip (List.mem_filter.mp hp).1).1

/-- **The parallel copy of an edge is its transfer**: for distinct
parameters `ps`, as many as the arguments, registers `ρ'` that agree
with `ρ` except at `t`, and `t` none of the parameters and arguments,
the parallel copy of the pairs the colouring did not coalesce, from
`ρ'`, is `Mx`'s edge transfer from `ρ`, except at `t`. -/
theorem par_copies {ρ' ρ : Regs} {t : VReg} {ps : List VReg} {e : Edge} (hn : ps.Nodup)
    (hl : ps.length = e.args.length) (hag : ∀ r, r ≠ t → ρ' r = ρ r) (hta : t ∉ e.args) (r : VReg) (hr : r ≠ t) :
    par ρ' (copies ps e) r = assignParams ρ ps.reverse (e.args.map ρ).reverse r := by
  have hfst : (ps.zip e.args).map (·.1) = ps := List.map_fst_zip (by omega)
  have hcn : ((copies ps e).map (·.1)).Nodup := by
    have hsub : ((copies ps e).map (·.1)).Sublist ((ps.zip e.args).map (·.1)) := (List.filter_sublist).map _
    rw [hfst] at hsub
    exact hn.sublist hsub
  unfold par
  by_cases hrp : r ∈ ps
  · -- `r` is a parameter: its argument `x`.
    have : ∃ x, (r, x) ∈ ps.zip e.args := by
      have hm : r ∈ (ps.zip e.args).map (·.1) := by rw [hfst]; exact hrp
      obtain ⟨⟨r', x⟩, hx, he⟩ := List.mem_map.mp hm
      cases he; exact ⟨x, hx⟩
    obtain ⟨x, hx⟩ := this
    have hxt : x ≠ t := fun he => hta (he ▸ (List.of_mem_zip hx).2)
    have hv : ((r, ρ x) : VReg × BitVec 64) ∈ ps.zip (e.args.map ρ) := by
      rw [List.zip_map_right]; exact List.mem_map.mpr ⟨(r, x), hx, rfl⟩
    rw [assignParams_mem _ _ (nodup_reverse hn) (mem_zip_reverse _ _ (by simp [hl]) hv)]
    by_cases hrx : r = x
    · -- Coalesced: no pair writes `r`.
      subst hrx
      have : look r (copies ps e) = none := by
        cases hl' : look r (copies ps e) with
        | none => rfl
        | some y =>
          have hy := look_mem hl'
          simp only [copies, List.mem_filter] at hy
          have hfn : ((ps.zip e.args).map (·.1)).Nodup := by rw [hfst]; exact hn
          have := look_some hfn hy.1
          rw [look_some hfn hx] at this
          cases this
          simp at hy
      rw [this, hag r hr]
    · have hc : (r, x) ∈ copies ps e := List.mem_filter.mpr ⟨hx, by simpa using hrx⟩
      rw [look_some hcn hc]
      exact hag x hxt
  · have : look r (copies ps e) = none := by
      refine look_none fun hm => hrp ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact (List.of_mem_zip (List.mem_filter.mp hp).1).1
    rw [this, hag r hr, assignParams_not _ _ (by simpa using hrp)]

end VerifiedCC.Proof.Destruct
