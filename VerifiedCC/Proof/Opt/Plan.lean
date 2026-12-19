/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.Plan

/-!
# The witness plan keeps the imports

docs/design/OPT.md, section 2.1, *Imports are kept*. The plan
(`Opt.planOf`, `Compile/Opt/Plan.lean`) is complete: it has a witness of
each foreign pair of its unit, holding in one of the unit's functions
(`plan_complete`). A witness that holds is a reference of its key
(`Witness.holds_refs`). So a pass that keeps every function's header and
commits, for each function, only a body that keeps the plan
(`keepsPlan`) keeps every foreign pair: `imports_of_keeps` discharges
the contract's `imports` field.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile VerifiedCC.Compile.Opt

/-- The kind of reference a witness names. -/
def kindOf (call : Bool) : ForeignKind := if call then .call else .addr

/-! ## Sites -/

theorem mem_siteRefs {fn : SymRef} {b : Block} {i : Nat} {k : RefKey} (h : k ∈ siteRefs fn b i) :
    k ∈ b.body.flatMap (instRefs fn) ++ termRefs fn b.term := by
  unfold siteRefs at h
  split at h
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem _, h⟩)
  · split at h
    · exact List.mem_append_right _ h
    · simp at h

theorem exists_siteRefs {fn : SymRef} {b : Block} {k : RefKey}
    (h : k ∈ b.body.flatMap (instRefs fn) ++ termRefs fn b.term) :
    ∃ i, i < b.body.length + 1 ∧ k ∈ siteRefs fn b i := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨x, hx, hk⟩ := List.mem_flatMap.mp h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨i, by omega, by simp [siteRefs, hi, hk]⟩
  · exact ⟨b.body.length, by omega, by simp [siteRefs, h]⟩

/-- A reference of a witness's key is a reference of its symbol, of its
kind. -/
theorem Witness.isKey_foreign {g : Cfg.Unit} {w : Witness} {k : RefKey} (hk : w.isKey k = true)
    (hr : Refs g k) (hd : ¬ Defines g w.sym) : Foreign g (w.sym, kindOf w.call) := by
  unfold Witness.isKey at hk
  split at hk
  · rename_i r sig
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨hc, rfl⟩ := hk
    simp only [kindOf, hc, ite_true, Foreign]
    exact ⟨⟨sig, hr⟩, hd⟩
  · rename_i r
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hk
    obtain ⟨hc, rfl⟩ := hk
    simp only [kindOf, hc, Foreign]
    exact ⟨hr, hd⟩
  · cases hk

/-- **A witness that holds is a reference of its key.** -/
theorem Witness.holds_refs {w : Witness} {f : Func} (h : w.holds f = true) :
    ∃ k, w.isKey k = true ∧ k ∈ funcRefs f := by
  simp only [Witness.holds, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨-, lb, hlb, -, k, hk, hkey⟩ := h
  exact ⟨k, hkey, List.mem_flatMap.mpr ⟨lb, hlb, mem_siteRefs hk⟩⟩

/-! ## The plan is complete -/

theorem firstOfEach_go (acc ws : List Witness) :
    (∀ v ∈ ws.foldl (fun acc w => if acc.any (fun v => v.sym == w.sym && v.call == w.call) then acc else acc ++ [w]) acc,
        v ∈ acc ∨ v ∈ ws) ∧
      ∀ w ∈ acc ++ ws, ∃ v ∈ ws.foldl (fun acc w => if acc.any (fun v => v.sym == w.sym && v.call == w.call) then acc else acc ++ [w]) acc,
        v.sym = w.sym ∧ v.call = w.call := by
  induction ws generalizing acc with
  | nil => exact ⟨fun v hv => .inl hv, fun w hw => ⟨w, by simpa using hw, rfl, rfl⟩⟩
  | cons x ws ih =>
    simp only [List.foldl_cons]
    split
    · rename_i hx
      obtain ⟨ih₁, ih₂⟩ := ih acc
      refine ⟨fun v hv => (ih₁ v hv).elim .inl (fun h => .inr (List.mem_cons_of_mem _ h)), fun w hw => ?_⟩
      rcases List.mem_append.mp hw with hw | hw
      · exact ih₂ w (List.mem_append_left _ hw)
      rcases List.mem_cons.mp hw with rfl | hw
      · obtain ⟨u, hu, hk⟩ := List.any_eq_true.mp hx
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        obtain ⟨v, hv, h1, h2⟩ := ih₂ u (List.mem_append_left _ hu)
        exact ⟨v, hv, h1.trans hk.1, h2.trans hk.2⟩
      · exact ih₂ w (List.mem_append_right _ hw)
    · obtain ⟨ih₁, ih₂⟩ := ih (acc ++ [x])
      refine ⟨fun v hv => ?_, fun w hw => ?_⟩
      · rcases ih₁ v hv with h | h
        · rcases List.mem_append.mp h with h | h
          · exact .inl h
          · exact .inr (by simp at h; simp [h])
        · exact .inr (List.mem_cons_of_mem _ h)
      · apply ih₂
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
        rcases hw with hw | hw | hw
        · exact .inl (.inl hw)
        · exact .inl (.inr hw)
        · exact .inr hw

theorem mem_firstOfEach {ws : List Witness} {v : Witness} (h : v ∈ firstOfEach ws) : v ∈ ws := by
  rcases (firstOfEach_go [] ws).1 v h with h | h
  · simp at h
  · exact h

theorem firstOfEach_key {ws : List Witness} {w : Witness} (h : w ∈ ws) :
    ∃ v ∈ firstOfEach ws, v.sym = w.sym ∧ v.call = w.call :=
  (firstOfEach_go [] ws).2 w (by simpa using h)

/-- Every candidate holds in one of the unit's functions. -/
theorem candidates_holds {g : Cfg.Unit} {w : Witness} (h : w ∈ candidates g) :
    ∃ f ∈ g.funcs, w.holds f = true := by
  simp only [candidates, List.mem_flatMap, List.mem_filterMap, List.mem_range] at h
  obtain ⟨f, hf, lb, hlb, i, -, k, hk, hw⟩ := h
  refine ⟨f, hf, ?_⟩
  unfold witnessOf at hw
  simp only [Witness.holds, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
  split at hw
  · split at hw <;> simp only [Option.some.injEq, reduceCtorEq] at hw
    subst hw
    exact ⟨rfl, lb, hlb, rfl, _, hk, by simp [Witness.isKey]⟩
  · split at hw <;> simp only [Option.some.injEq, reduceCtorEq] at hw
    subst hw
    exact ⟨rfl, lb, hlb, rfl, _, hk, by simp [Witness.isKey]⟩
  · cases hw

/-- **The plan is complete**: each foreign pair of `g` has a witness in
`planOf g`, which holds in a function of `g`. -/
theorem plan_complete {g : Cfg.Unit} {r : SymRef} {call : Bool} (h : Foreign g (r, kindOf call)) :
    ∃ w ∈ planOf g, w.sym = r ∧ w.call = call ∧ ∃ f ∈ g.funcs, w.holds f = true := by
  -- The first witness of the pair among the candidates.
  have hc : ∃ w ∈ candidates g, w.sym = r ∧ w.call = call := by
    have key : ∀ k, Refs g k → (∀ f l i, witnessOf g f l i k = some ⟨r, call, f, l, i⟩) →
        ∃ w ∈ candidates g, w.sym = r ∧ w.call = call := by
      rintro k ⟨f, hf, hk⟩ hw
      obtain ⟨lb, hlb, hk⟩ := List.mem_flatMap.mp hk
      obtain ⟨i, hi, hk⟩ := exists_siteRefs hk
      refine ⟨⟨r, call, f.name, lb.1, i⟩, ?_, rfl, rfl⟩
      simp only [candidates, List.mem_flatMap, List.mem_filterMap, List.mem_range]
      exact ⟨f, hf, lb, hlb, i, hi, k, hk, hw _ _ _⟩
    cases call with
    | true =>
      obtain ⟨⟨sig, hr⟩, hd⟩ := h
      refine key _ hr fun _ _ _ => ?_
      have : foreignCallB g r = true := (foreignCallB_iff g r).mpr ⟨⟨sig, hr⟩, hd⟩
      simp [witnessOf, this]
    | false =>
      have hf : Foreign g (r, .addr) := h
      exact key _ hf.1 fun _ _ _ => by simp [witnessOf, hf]
  obtain ⟨w, hw, rfl, rfl⟩ := hc
  obtain ⟨v, hv, h1, h2⟩ := firstOfEach_key hw
  exact ⟨v, hv, h1, h2, candidates_holds (mem_firstOfEach hv)⟩

/-! ## A pass that keeps the plan keeps the imports -/

/-- A pass that keeps the headers defines what its input defines. -/
theorem defines_unit {P : Pass} (hhead : ∀ g f, Header (P.func g f) = Header f) {g : Cfg.Unit} {r : SymRef}
    (h : Defines (P.unit g) r) : Defines g r := by
  rcases h with ⟨f', hf', rfl⟩ | h
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    have := congrArg (·.1) (hhead g f)
    exact .inl ⟨f, hf, this.symm⟩
  · exact .inr h

/-- **The kept imports from the plan**: a pass that keeps every
function's header, and commits for each function of `g` a body that
keeps `g`'s plan, keeps every foreign pair of `g`: the contract's
`imports` field. -/
theorem imports_of_keeps {P : Pass} (hhead : ∀ g f, Header (P.func g f) = Header f)
    (hkeep : ∀ g, ∀ f ∈ g.funcs, keepsPlan (planOf g) f (P.func g f) = true) :
    ∀ g k, Foreign g k → Foreign (P.unit g) k := by
  rintro g ⟨r, kind⟩ h
  have hk : kind = kindOf (kind = .call) := by cases kind <;> rfl
  rw [hk] at h ⊢
  obtain ⟨w, hw, rfl, hc, f, hf, hh⟩ := plan_complete h
  have hd : ¬ Defines g w.sym := by
    have := h; unfold kindOf at this; split at this <;> exact this.2
  have hh' : w.holds (P.func g f) = true := by
    have := List.all_eq_true.mp (hkeep g f hf) w hw
    simpa [hh] using this
  obtain ⟨k, hkey, hmem⟩ := Witness.holds_refs hh'
  rw [← hc]
  exact Witness.isKey_foreign hkey ⟨_, List.mem_map_of_mem hf, hmem⟩ fun hd' => hd (defines_unit hhead hd')

/-- A pass whose every function's body is its input's keeps the plan. -/
theorem keepsPlan_self (plan : List Witness) (f : Func) : keepsPlan plan f f = true := by
  simp [keepsPlan]

end VerifiedCC.Proof.Opt
