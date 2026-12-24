/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc

/-!
# `Lc.seek` and the labelled statements of a statement

`seek_eq_find`: a jump's target is the first labelled statement it hits,
in the order of `Lc.Stmt.cands`; so it has the properties of every such
statement (`mem_cands_*`): its label is one of the statement's, and the
scopes on the way to it bind slots the statement binds, none twice.
-/

namespace VerifiedCC.IR.Lc

/-- `seek` looks inside nested `switch`es only for a `goto`'s label. -/
def JumpTo.sw : JumpTo → Bool
  | .label _ => true
  | _ => false

theorem find?_map_cons {α β : Type} (f : β → Bool) (x : α) :
    ∀ (l : List (List α × β)), (l.map fun p => (x :: p.1, p.2)).find? (fun p => f p.2) =
      (l.find? fun p => f p.2).map fun p => (x :: p.1, p.2)
  | [] => rfl
  | p :: l => by
    simp only [List.map_cons, List.find?_cons]
    cases f p.2 <;> simp [find?_map_cons f x l]

theorem hits_nonlabel (J : JumpTo) : ∀ {s : Stmt}, s.labelId = none → J.hits s = false := by
  intro s h; cases J <;> cases s <;> simp_all [JumpTo.hits, Stmt.labelId]

/-- **`seek` finds the first target in `cands`.** -/
theorem seek_eq_find (J : JumpTo) : ∀ s : Stmt, seek J s = (s.cands J.sw).find? fun p => J.hits p.2
  | .label l t => by
    simp only [seek, Stmt.cands, List.find?_cons]
    cases J.hits (.label l t) <;> simp [seek_eq_find J t]
  | .case l lo hi t => by
    simp only [seek, Stmt.cands, List.find?_cons]
    cases J.hits (.case l lo hi t) <;> simp [seek_eq_find J t]
  | .dflt l t => by
    simp only [seek, Stmt.cands, List.find?_cons]
    cases J.hits (.dflt l t) <;> simp [seek_eq_find J t]
  | .seq a b => by
    simp only [seek, Stmt.cands, List.find?_append, find?_map_cons, ← seek_eq_find J a, ← seek_eq_find J b]
    cases seek J a <;> rfl
  | .ite _ a b => by
    simp only [seek, Stmt.cands, List.find?_append, ← seek_eq_find J a, ← seek_eq_find J b]
    cases seek J a <;> rfl
  | .block b => by simp only [seek, Stmt.cands, find?_map_cons, ← seek_eq_find J b]
  | .loop b => by simp only [seek, Stmt.cands, find?_map_cons, ← seek_eq_find J b]
  | .scope ss b => by simp only [seek, Stmt.cands, find?_map_cons, ← seek_eq_find J b]
  | .switch _ b => by
    cases J with
    | label l =>
      have := seek_eq_find (.label l) b
      simp only [JumpTo.sw] at this
      simp only [seek, Stmt.cands, JumpTo.sw, ite_true, find?_map_cons, this]
    | case v => simp [seek, Stmt.cands, JumpTo.sw]
    | dflt => simp [seek, Stmt.cands, JumpTo.sw]
  | .skip | .instr _ | .exit _ | .ret _ | .trap | .goto _ _ | .dynAlloc .. | .dynFree _ | .dynExit .. | .alloca .. | .callMem .. | .endFull => rfl

theorem mem_of_seek {J : JumpTo} {s : Stmt} {fs : List PathFrame} {t : Stmt} (h : seek J s = some (fs, t)) :
    (fs, t) ∈ s.cands J.sw ∧ J.hits t = true := by
  rw [seek_eq_find] at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- A labelled statement of `s` has a label of `s`. -/
theorem mem_cands_label {sw : Bool} : ∀ {s : Stmt} {p : List PathFrame × Stmt}, p ∈ s.cands sw →
    ∃ l, p.2.labelId = some l ∧ l ∈ s.labels
  | .label l t, p, h | .case l _ _ t, p, h | .dflt l t, p, h => by
    simp only [Stmt.cands, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨l, rfl, by simp [Stmt.labels]⟩
    · obtain ⟨l', h1, h2⟩ := mem_cands_label h; exact ⟨l', h1, by simp [Stmt.labels, h2]⟩
  | .seq a b, p, h => by
    simp only [Stmt.cands, List.mem_append, List.mem_map] at h
    rcases h with ⟨q, hq, rfl⟩ | hq
    · obtain ⟨l', h1, h2⟩ := mem_cands_label hq; exact ⟨l', h1, by simp [Stmt.labels, h2]⟩
    · obtain ⟨l', h1, h2⟩ := mem_cands_label hq; exact ⟨l', h1, by simp [Stmt.labels, h2]⟩
  | .ite _ a b, p, h => by
    simp only [Stmt.cands, List.mem_append] at h
    rcases h with hq | hq
    · obtain ⟨l', h1, h2⟩ := mem_cands_label hq; exact ⟨l', h1, by simp [Stmt.labels, h2]⟩
    · obtain ⟨l', h1, h2⟩ := mem_cands_label hq; exact ⟨l', h1, by simp [Stmt.labels, h2]⟩
  | .block b, p, h | .loop b, p, h | .scope _ b, p, h => by
    simp only [Stmt.cands, List.mem_map] at h
    obtain ⟨q, hq, rfl⟩ := h
    obtain ⟨l', h1, h2⟩ := mem_cands_label hq; exact ⟨l', h1, by simp [Stmt.labels, h2]⟩
  | .switch _ b, p, h => by
    simp only [Stmt.cands] at h
    split at h
    · simp only [List.mem_map] at h
      obtain ⟨q, hq, rfl⟩ := h
      obtain ⟨l', h1, h2⟩ := mem_cands_label hq; exact ⟨l', h1, by simp [Stmt.labels, h2]⟩
    · simp at h
  | .skip, _, h | .instr _, _, h | .exit _, _, h | .ret _, _, h | .trap, _, h | .goto _ _, _, h => by simp [Stmt.cands] at h

/-- The scopes on the way to a labelled statement of `s`, and that
statement's, bind slots that `s` binds, each once. -/
theorem mem_cands_binders {sw : Bool} : ∀ {s : Stmt} {p : List PathFrame × Stmt}, p ∈ s.cands sw →
    ((PathFrame.scopes p.1).flatten ++ p.2.binders).Sublist s.binders
  | .label l t, p, h | .case l _ _ t, p, h | .dflt l t, p, h => by
    simp only [Stmt.cands, List.mem_cons] at h
    rcases h with rfl | h
    · simp [PathFrame.scopes]
    · exact (mem_cands_binders h).trans (by simp [Stmt.binders])
  | .seq a b, p, h => by
    simp only [Stmt.cands, List.mem_append, List.mem_map] at h
    rcases h with ⟨q, hq, rfl⟩ | hq
    · simp only [PathFrame.scopes, Stmt.binders]; exact (mem_cands_binders hq).trans (List.sublist_append_left _ _)
    · simp only [Stmt.binders]; exact (mem_cands_binders hq).trans (List.sublist_append_right _ _)
  | .ite _ a b, p, h => by
    simp only [Stmt.cands, List.mem_append] at h
    rcases h with hq | hq
    · simp only [Stmt.binders]; exact (mem_cands_binders hq).trans (List.sublist_append_left _ _)
    · simp only [Stmt.binders]; exact (mem_cands_binders hq).trans (List.sublist_append_right _ _)
  | .block b, p, h | .loop b, p, h => by
    simp only [Stmt.cands, List.mem_map] at h
    obtain ⟨q, hq, rfl⟩ := h
    simpa [PathFrame.scopes, Stmt.binders] using mem_cands_binders hq
  | .scope ss b, p, h => by
    simp only [Stmt.cands, List.mem_map] at h
    obtain ⟨q, hq, rfl⟩ := h
    simpa [PathFrame.scopes, Stmt.binders] using (mem_cands_binders hq).append_left ss
  | .switch _ b, p, h => by
    simp only [Stmt.cands] at h
    split at h
    · simp only [List.mem_map] at h
      obtain ⟨q, hq, rfl⟩ := h
      simpa [PathFrame.scopes, Stmt.binders] using mem_cands_binders hq
    · simp at h
  | .skip, _, h | .instr _, _, h | .exit _, _, h | .ret _, _, h | .trap, _, h | .goto _ _, _, h => by simp [Stmt.cands] at h

/-- A `goto`'s target has its label, through scopes of slots the body
binds. -/
theorem seek_label {l : Nat} {B : Stmt} {fs : List PathFrame} {t : Stmt} (h : seek (.label l) B = some (fs, t)) :
    l ∈ B.labels ∧ ∀ ss ∈ PathFrame.scopes fs, ∀ x ∈ ss, x ∈ B.binders := by
  obtain ⟨hm, hh⟩ := mem_of_seek h
  obtain ⟨l', h1, h2⟩ := mem_cands_label hm
  refine ⟨?_, fun ss hss x hx => (mem_cands_binders hm).subset (List.mem_append_left _ (List.mem_flatten.2 ⟨ss, hss, hx⟩))⟩
  cases t <;> simp [JumpTo.hits] at hh
  subst hh; simp only [Stmt.labelId, Option.some.injEq] at h1; subst h1; exact h2

theorem mem_caseCands {body : Stmt} {p : List PathFrame × Stmt} (h : p ∈ body.caseCands) :
    p ∈ body.cands false ∧ p.2.isCase = true := List.mem_filter.1 h

/-- The number of scopes of a statement. -/
def Stmt.scopeCount : Stmt → Nat
  | .seq a b | .ite _ a b => Stmt.scopeCount a + Stmt.scopeCount b
  | .scope _ b => Stmt.scopeCount b + 1
  | .block b | .loop b | .label _ b | .case _ _ _ b | .dflt _ b | .switch _ b => Stmt.scopeCount b
  | .skip | .instr _ | .exit _ | .ret _ | .trap | .goto _ _ | .dynAlloc .. | .dynFree _ | .dynExit .. | .alloca .. | .callMem .. | .endFull => 0

/-- The scopes on the way to a labelled statement are at most the
statement's. -/
theorem mem_cands_scopeCount {sw : Bool} : ∀ {s : Stmt} {p : List PathFrame × Stmt}, p ∈ s.cands sw →
    (PathFrame.scopes p.1).length ≤ s.scopeCount
  | .label _ t, p, h | .case _ _ _ t, p, h | .dflt _ t, p, h => by
    simp only [Stmt.cands, List.mem_cons] at h
    rcases h with rfl | h
    · simp [PathFrame.scopes]
    · exact mem_cands_scopeCount (s := t) h
  | .seq a b, p, h => by
    simp only [Stmt.cands, List.mem_append, List.mem_map] at h
    rcases h with ⟨q, hq, rfl⟩ | hq
    · have := mem_cands_scopeCount hq; simp only [PathFrame.scopes, Stmt.scopeCount]; omega
    · have := mem_cands_scopeCount hq; simp only [Stmt.scopeCount]; omega
  | .ite _ a b, p, h => by
    simp only [Stmt.cands, List.mem_append] at h
    rcases h with hq | hq
    · have := mem_cands_scopeCount hq; simp only [Stmt.scopeCount]; omega
    · have := mem_cands_scopeCount hq; simp only [Stmt.scopeCount]; omega
  | .block b, p, h | .loop b, p, h => by
    simp only [Stmt.cands, List.mem_map] at h
    obtain ⟨q, hq, rfl⟩ := h
    simpa [PathFrame.scopes, Stmt.scopeCount] using mem_cands_scopeCount hq
  | .scope ss b, p, h => by
    simp only [Stmt.cands, List.mem_map] at h
    obtain ⟨q, hq, rfl⟩ := h
    have := mem_cands_scopeCount hq
    simp only [PathFrame.scopes, Stmt.scopeCount, List.length_cons]; omega
  | .switch _ b, p, h => by
    simp only [Stmt.cands] at h
    split at h
    · simp only [List.mem_map] at h
      obtain ⟨q, hq, rfl⟩ := h
      simpa [PathFrame.scopes, Stmt.scopeCount] using mem_cands_scopeCount hq
    · simp at h
  | .skip, _, h | .instr _, _, h | .exit _, _, h | .ret _, _, h | .trap, _, h | .goto _ _, _, h => by simp [Stmt.cands] at h

theorem find?_filter_of {α : Type} {p q : α → Bool} (hpq : ∀ x, p x = true → q x = true) :
    ∀ (l : List α), (l.filter q).find? p = l.find? p
  | [] => rfl
  | x :: l => by
    by_cases hq : q x = true
    · simp only [List.filter_cons, hq, ite_true, List.find?_cons]
      cases p x <;> simp [find?_filter_of hpq l]
    · have hp : p x = false := by
        cases h : p x
        · rfl
        · exact absurd (hpq x h) hq
      simp only [List.filter_cons, hq, Bool.false_eq_true, ite_false, List.find?_cons, hp]
      exact find?_filter_of hpq l

/-- A `switch` on `n` goes to the first `case` label whose range holds
`n`. -/
theorem seek_case (n : Int) (body : Stmt) :
    seek (.case n) body = body.caseCands.find? fun p => (JumpTo.case n).hits p.2 := by
  rw [seek_eq_find, Stmt.caseCands]
  refine (find?_filter_of (fun p hp => ?_) _).symm
  obtain ⟨fs, t⟩ := p
  cases t <;> simp_all [JumpTo.hits, Stmt.isCase]

theorem hits_case_iff {n : Int} {t : Stmt} (h : t.isCase = true) :
    (JumpTo.case n).hits t = (decide (t.caseRange.1 ≤ n) && decide (n ≤ t.caseRange.2)) := by
  cases t <;> simp_all [JumpTo.hits, Stmt.isCase, Stmt.caseRange] <;> rfl

theorem find?_eq_some_of {α : Type} {p : α → Bool} {x : α} :
    ∀ (pre post : List α), (∀ y ∈ pre, p y = false) → p x = true → (pre ++ x :: post).find? p = some x
  | [], _, _, hx => by simp [hx]
  | y :: pre, post, hpre, hx => by
    simp only [List.cons_append, List.find?_cons, hpre y (List.mem_cons_self ..)]
    exact find?_eq_some_of pre post (fun z hz => hpre z (List.mem_cons_of_mem _ hz)) hx

theorem find?_eq_none_of {α : Type} {p : α → Bool} : ∀ (l : List α), (∀ y ∈ l, p y = false) → l.find? p = none
  | [], _ => rfl
  | y :: l, h => by
    simp only [List.find?_cons, h y (List.mem_cons_self ..)]
    exact find?_eq_none_of l (fun z hz => h z (List.mem_cons_of_mem _ hz))

end VerifiedCC.IR.Lc
