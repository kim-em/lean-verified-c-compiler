/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.WellTyped.Program

/-!
# `deepAll`: every structure or union held by value is checked

`Slice.deepAll cs p c` checks `p` of entry `c` and of every entry it
holds by value, at any depth, by a search with a set of entries seen. This
file proves that the search covers them all (`deepAll_reach`), for the
structures and unions an initialiser reaches inside an object of the
slice (`Proof.WellTyped.Init`).

Owner: lane T (totality).
-/

namespace VerifiedCC.Proof.WellTyped

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.Frontend.Slice

/-- Entry `c` holds entry `c'` by value: as a member, or as the element
type of an array member, at any depth of arrays (`QualType.heldComp?`). -/
def Edge (cs : Array Composite) (c c' : Nat) : Prop :=
  ∃ d, cs[c]? = some d ∧ ∃ m ∈ d.members.toList, QualType.heldComp? m.type = some c'

/-- Entries reachable from `c` by `Edge`. -/
inductive Reach (cs : Array Composite) : Nat → Nat → Prop
  | refl (c : Nat) : Reach cs c c
  | step {c c' c'' : Nat} : Edge cs c c' → Reach cs c' c'' → Reach cs c c''

/-- Seen by the search. -/
def Seen (seen : Array Bool) (c : Nat) : Prop := seen[c]?.getD false = true

/-- The entries seen are checked, and what they hold is seen or to do. -/
def Closed (cs : Array Composite) (p : Composite → Bool) (seen : Array Bool) (todo : List Nat) : Prop :=
  ∀ c, Seen seen c → ∃ d, cs[c]? = some d ∧ p d = true ∧ ∀ c', Edge cs c c' → Seen seen c' ∨ c' ∈ todo

theorem seen_set {seen : Array Bool} {c x : Nat} (hc : c < seen.size) :
    Seen (seen.set! c true) x ↔ x = c ∨ Seen seen x := by
  unfold Seen
  simp only [Array.set!_eq_setIfInBounds]
  rw [Array.getElem?_setIfInBounds]
  by_cases h : c = x
  · subst h; simp [hc]
  · simp only [h, ite_false]
    constructor
    · exact .inr
    · rintro (rfl | h'); exact absurd rfl h; exact h'

theorem go_sound {cs : Array Composite} {p : Composite → Bool} :
    ∀ (fuel : Nat) (todo : List Nat) (seen : Array Bool), seen.size = cs.size →
      deepAllGo cs p fuel todo seen = true → Closed cs p seen todo →
      ∃ seen', (∀ c, c ∈ todo ∨ Seen seen c → Seen seen' c) ∧ Closed cs p seen' []
  | 0, _, _, _, h, _ => by simp [deepAllGo] at h
  | _ + 1, [], seen, _, _, hcl => ⟨seen, fun c h => h.elim (fun h => nomatch h) id, hcl⟩
  | fuel + 1, c :: todo, seen, hsz, h, hcl => by
    rw [deepAllGo] at h
    cases hd : cs[c]? with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      simp only at h
      split at h
      · rename_i hs
        have hcl' : Closed cs p seen todo := fun x hx => by
          obtain ⟨d', hd', hp, he⟩ := hcl x hx
          refine ⟨d', hd', hp, fun c' hc' => ?_⟩
          rcases he c' hc' with h1 | h1
          · exact .inl h1
          · rcases List.mem_cons.1 h1 with rfl | h1
            · exact .inl hs
            · exact .inr h1
        obtain ⟨seen', h1, h2⟩ := go_sound fuel todo seen hsz h hcl'
        refine ⟨seen', fun x hx => ?_, h2⟩
        rcases hx with hx | hx
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact h1 _ (.inr hs)
          · exact h1 _ (.inl hx)
        · exact h1 _ (.inr hx)
      · simp only [Bool.and_eq_true] at h
        have hlt : c < seen.size := by
          rw [hsz]; exact (Array.getElem?_eq_some_iff.1 hd).1
        let kids := d.members.toList.filterMap (fun m => QualType.heldComp? m.type)
        have hcl' : Closed cs p (seen.set! c true) (kids ++ todo) := fun x hx => by
          rcases (seen_set hlt).1 hx with rfl | hx
          · refine ⟨d, hd, h.1, fun c' ⟨d', hd', m, hm, hh⟩ => .inr ?_⟩
            rw [hd] at hd'; cases hd'
            exact List.mem_append_left _ (List.mem_filterMap.2 ⟨m, hm, hh⟩)
          · obtain ⟨d', hd', hp, he⟩ := hcl x hx
            refine ⟨d', hd', hp, fun c' hc' => ?_⟩
            rcases he c' hc' with h1 | h1
            · exact .inl ((seen_set hlt).2 (.inr h1))
            · rcases List.mem_cons.1 h1 with rfl | h1
              · exact .inl ((seen_set hlt).2 (.inl rfl))
              · exact .inr (List.mem_append_right _ h1)
        have hsz' : (seen.set! c true).size = cs.size := by simp [hsz]
        obtain ⟨seen', h1, h2⟩ := go_sound fuel (kids ++ todo) (seen.set! c true) hsz' h.2 hcl'
        refine ⟨seen', fun x hx => ?_, h2⟩
        rcases hx with hx | hx
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact h1 _ (.inr ((seen_set hlt).2 (.inl rfl)))
          · exact h1 _ (.inl (List.mem_append_right _ hx))
        · exact h1 _ (.inr ((seen_set hlt).2 (.inr hx)))

/-- **`deepAll` holds of every entry reachable from its root.** -/
theorem deepAll_reach {cs : Array Composite} {p : Composite → Bool} {c c' : Nat} (h : deepAll cs p c = true)
    (hr : Reach cs c c') : ∃ d, cs[c']? = some d ∧ p d = true := by
  unfold deepAll at h
  have hcl : Closed cs p (Array.replicate cs.size false) [c] := fun x hx => by
    unfold Seen at hx
    rw [Array.getElem?_replicate] at hx
    split at hx <;> simp at hx
  obtain ⟨seen', h1, h2⟩ := go_sound _ [c] _ (by simp) h hcl
  have hseen : ∀ x y, Reach cs x y → Seen seen' x → Seen seen' y := by
    intro x y hxy
    induction hxy with
    | refl => exact id
    | step he _ ih =>
      intro hx
      obtain ⟨_, _, _, hk⟩ := h2 _ hx
      exact ih ((hk _ he).resolve_right (fun h => nomatch h))
  obtain ⟨d, hd, hp, -⟩ := h2 c' (hseen c c' hr (h1 c (.inl (List.mem_singleton.2 rfl))))
  exact ⟨d, hd, hp⟩

end VerifiedCC.Proof.WellTyped
