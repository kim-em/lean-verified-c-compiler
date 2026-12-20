/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.Plan
import VerifiedCC.Proof.Opt.Pass

/-!
# The witness plan keeps the imports

docs/design/OPT.md, section 2.1, *Imports are kept*. The plan
(`Opt.planOf`, `Compile/Opt/Plan.lean`) is complete: it has a witness of
each foreign pair of its unit's references (`ForeignRef`), holding in
one of the unit's functions (`plan_complete`); the unit's import
witnesses (`Cfg.Unit.imports`) have no site, and every pass carries them
(`Pass.unit_imports`). A witness that holds is a reference of its key
(`Witness.holds_refs`), and a candidate that passes the check holds
every designated reference its input holds (`keepsPlan_holds`). So a pass that keeps every function's header and
commits, for each function, only a body that keeps the plan
(`keepsPlan`) keeps every foreign pair of the references
(`importsRef_of_keeps`), and with the import witnesses every pair of
`Foreign`: `imports_of_keeps` discharges the contract's `imports` field.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile VerifiedCC.Compile.Opt

/-! ## Sites -/

theorem mem_siteWitnesses {fn : SymRef} {l : Label} {i : Nat} {ks : List RefKey} {w : Witness}
    (h : w ∈ siteWitnesses fn l i ks) : ∃ k ∈ ks, keyOf k = some (w.sym, w.call) := by
  obtain ⟨k, hk, hw⟩ := List.mem_filterMap.mp h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hw
  exact ⟨k, hk, hp⟩

theorem siteWitnesses_of {fn : SymRef} {l : Label} {i : Nat} {ks : List RefKey} {k : RefKey} {p : SymRef × Bool}
    (hk : k ∈ ks) (hp : keyOf k = some p) : ∃ w ∈ siteWitnesses fn l i ks, (w.sym, w.call) = p :=
  ⟨⟨p.1, p.2, fn, l, i⟩, List.mem_filterMap.mpr ⟨k, hk, by simp [hp]⟩, rfl⟩

theorem mem_bodyWitnesses {fn : SymRef} {l : Label} :
    ∀ {i : Nat} {xs : List Inst} {w : Witness}, w ∈ bodyWitnesses fn l i xs →
      ∃ k ∈ xs.flatMap (instRefs fn), keyOf k = some (w.sym, w.call)
  | _, [], _, h => by simp [bodyWitnesses] at h
  | _, x :: xs, _, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨k, hk, hp⟩ := mem_siteWitnesses h
      exact ⟨k, List.mem_flatMap.mpr ⟨x, List.mem_cons_self, hk⟩, hp⟩
    · obtain ⟨k, hk, hp⟩ := mem_bodyWitnesses h
      obtain ⟨y, hy, hk⟩ := List.mem_flatMap.mp hk
      exact ⟨k, List.mem_flatMap.mpr ⟨y, List.mem_cons_of_mem _ hy, hk⟩, hp⟩

theorem bodyWitnesses_of {fn : SymRef} {l : Label} {k : RefKey} {p : SymRef × Bool} (hp : keyOf k = some p) :
    ∀ {i : Nat} {xs : List Inst}, k ∈ xs.flatMap (instRefs fn) →
      ∃ w ∈ bodyWitnesses fn l i xs, (w.sym, w.call) = p
  | _, [], h => by simp at h
  | _, x :: xs, h => by
    rcases List.mem_append.mp (List.flatMap_cons ▸ h) with h | h
    · obtain ⟨w, hw, e⟩ := siteWitnesses_of (fn := fn) (l := l) h hp
      exact ⟨w, List.mem_append_left _ hw, e⟩
    · obtain ⟨w, hw, e⟩ := bodyWitnesses_of hp h
      exact ⟨w, List.mem_append_right _ hw, e⟩

/-- A function's witness is a reference of its key. -/
theorem mem_funcWitnesses {f : Func} {w : Witness} (h : w ∈ funcWitnesses f) :
    ∃ k ∈ funcRefs f, keyOf k = some (w.sym, w.call) := by
  obtain ⟨lb, hlb, h⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨k, hk, hp⟩ := mem_bodyWitnesses h
    exact ⟨k, List.mem_flatMap.mpr ⟨lb, hlb, List.mem_append_left _ hk⟩, hp⟩
  · obtain ⟨k, hk, hp⟩ := mem_siteWitnesses h
    exact ⟨k, List.mem_flatMap.mpr ⟨lb, hlb, List.mem_append_right _ hk⟩, hp⟩

/-- A reference of a symbol is a function's witness. -/
theorem funcWitnesses_of {f : Func} {k : RefKey} {p : SymRef × Bool} (hk : k ∈ funcRefs f)
    (hp : keyOf k = some p) : ∃ w ∈ funcWitnesses f, (w.sym, w.call) = p := by
  obtain ⟨lb, hlb, hk⟩ := List.mem_flatMap.mp hk
  rcases List.mem_append.mp hk with hk | hk
  · obtain ⟨w, hw, e⟩ := bodyWitnesses_of (fn := f.name) (l := lb.1) (i := 0) hp hk
    exact ⟨w, List.mem_flatMap.mpr ⟨lb, hlb, List.mem_append_left _ hw⟩, e⟩
  · obtain ⟨w, hw, e⟩ := siteWitnesses_of (fn := f.name) (l := lb.1) (i := lb.2.body.length) hk hp
    exact ⟨w, List.mem_flatMap.mpr ⟨lb, hlb, List.mem_append_right _ hw⟩, e⟩

/-- **The foreign pairs of a unit's references**: `Foreign` without the
import witnesses. The plan witnesses these (`plan_complete`); the import
witnesses are kept by every pass with the unit (`Pass.unit_imports`). -/
def ForeignRef (g : Cfg.Unit) : SymRef × ForeignKind → Prop
  | (r, .call) => (∃ sig, Refs g (.call (some r) sig)) ∧ ¬ Defines g r
  | (r, .addr) => Refs g (.sym r) ∧ ¬ Defines g r

/-- A foreign pair is one of the references' or an import witness to a
symbol the unit does not define. -/
theorem foreign_iff {g : Cfg.Unit} {p : SymRef × ForeignKind} :
    Foreign g p ↔ ForeignRef g p ∨ (p ∈ g.imports ∧ ¬ Defines g p.1) := by
  obtain ⟨r, _ | _⟩ := p <;> simp only [Foreign, ForeignRef, or_and_right]

/-- A reference of a key, to a symbol the unit does not define, is a
foreign pair. -/
theorem keyOf_foreign {g : Cfg.Unit} {k : RefKey} {r : SymRef} {call : Bool} (hk : keyOf k = some (r, call))
    (hr : Refs g k) (hd : ¬ Defines g r) : ForeignRef g (r, kindOf call) := by
  unfold keyOf at hk
  split at hk <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hk <;>
    obtain ⟨rfl, rfl⟩ := hk
  · exact ⟨⟨_, hr⟩, hd⟩
  · exact ⟨hr, hd⟩

/-- **A witness that holds is a reference of its key.** -/
theorem Witness.holds_refs {w : Witness} {f : Func} (h : w.holds f) :
    ∃ k ∈ funcRefs f, keyOf k = some (w.sym, w.call) :=
  mem_funcWitnesses h

/-! ## The plan is complete -/

theorem definedSet_defines {g : Cfg.Unit} {r : SymRef} (h : (definedSet g).contains r = true) : Defines g r := by
  simp only [definedSet, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_append, List.mem_map,
    List.mem_filter] at h
  rcases h with ⟨f, hf, rfl⟩ | ⟨y, ⟨hy, hi⟩, rfl⟩
  · exact .inl ⟨f, hf, rfl⟩
  · exact .inr ⟨y, hy, rfl, hi⟩

theorem firstOfEach_go_mem :
    ∀ {ws : List Witness} {seen : Std.HashSet (SymRef × Bool)} {acc : List Witness} {v : Witness},
      v ∈ firstOfEach.go ws seen acc → v ∈ acc ∨ v ∈ ws
  | [], _, _, _, h => .inl (by simpa [firstOfEach.go] using h)
  | x :: ws, seen, acc, v, h => by
    unfold firstOfEach.go at h
    split at h
    · exact (firstOfEach_go_mem h).elim .inl fun h => .inr (List.mem_cons_of_mem _ h)
    · rcases firstOfEach_go_mem h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr List.mem_cons_self
        · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)

theorem firstOfEach_go_key :
    ∀ {ws : List Witness} {seen : Std.HashSet (SymRef × Bool)} {acc : List Witness},
      (∀ p, seen.contains p = true → ∃ v ∈ acc, (v.sym, v.call) = p) →
      ∀ w, w ∈ acc ∨ w ∈ ws → ∃ v ∈ firstOfEach.go ws seen acc, v.sym = w.sym ∧ v.call = w.call
  | [], _, _, _, w, h => by
    rcases h with h | h
    · exact ⟨w, by simpa [firstOfEach.go] using h, rfl, rfl⟩
    · cases h
  | x :: ws, seen, acc, hs, w, h => by
    unfold firstOfEach.go
    split
    · rename_i hx
      have ih := firstOfEach_go_key (ws := ws) hs
      rcases h with h | h
      · exact ih w (.inl h)
      rcases List.mem_cons.mp h with rfl | h
      · obtain ⟨u, hu, e⟩ := hs _ hx
        obtain ⟨v, hv, h1, h2⟩ := ih u (.inl hu)
        simp only [Prod.mk.injEq] at e
        exact ⟨v, hv, h1.trans e.1, h2.trans e.2⟩
      · exact ih w (.inr h)
    · have hs' : ∀ p, (seen.insert (x.sym, x.call)).contains p = true → ∃ v ∈ x :: acc, (v.sym, v.call) = p := by
        intro p hp
        rw [Std.HashSet.contains_insert] at hp
        rcases Bool.or_eq_true_iff.mp hp with hp | hp
        · exact ⟨x, List.mem_cons_self, (beq_iff_eq.mp hp)⟩
        · obtain ⟨v, hv, e⟩ := hs p hp
          exact ⟨v, List.mem_cons_of_mem _ hv, e⟩
      have ih := firstOfEach_go_key (ws := ws) hs'
      rcases h with h | h
      · exact ih w (.inl (List.mem_cons_of_mem _ h))
      rcases List.mem_cons.mp h with rfl | h
      · exact ih w (.inl List.mem_cons_self)
      · exact ih w (.inr h)

theorem mem_firstOfEach {ws : List Witness} {v : Witness} (h : v ∈ firstOfEach ws) : v ∈ ws :=
  (firstOfEach_go_mem h).elim (fun h => by cases h) id

theorem firstOfEach_key {ws : List Witness} {w : Witness} (h : w ∈ ws) :
    ∃ v ∈ firstOfEach ws, v.sym = w.sym ∧ v.call = w.call :=
  firstOfEach_go_key (fun p hp => by simp at hp) w (.inr h)

/-- Every candidate holds in one of the unit's functions. -/
theorem candidates_holds {g : Cfg.Unit} {w : Witness} (h : w ∈ candidates g) :
    ∃ f ∈ g.funcs, w.holds f := by
  simp only [candidates, List.mem_flatMap, List.mem_filter] at h
  obtain ⟨f, hf, hw, -⟩ := h
  exact ⟨f, hf, hw⟩

/-- **The plan is complete**: each foreign pair of `g`'s references
(`ForeignRef g`; an import witness has no site) has a witness in
`planOf g`, which holds in a function of `g`. -/
theorem plan_complete {g : Cfg.Unit} {r : SymRef} {call : Bool} (h : ForeignRef g (r, kindOf call)) :
    ∃ w ∈ planOf g, w.sym = r ∧ w.call = call ∧ ∃ f ∈ g.funcs, w.holds f := by
  -- A reference of the pair, and its key.
  have hk : ∃ k, Refs g k ∧ keyOf k = some (r, call) ∧ ¬ Defines g r := by
    cases call with
    | true => obtain ⟨⟨sig, hr⟩, hd⟩ := h; exact ⟨_, hr, rfl, hd⟩
    | false => obtain ⟨hr, hd⟩ := h; exact ⟨_, hr, rfl, hd⟩
  obtain ⟨k, ⟨f, hf, hkf⟩, hp, hd⟩ := hk
  obtain ⟨w, hw, e⟩ := funcWitnesses_of hkf hp
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hc : w ∈ candidates g := by
    simp only [candidates, List.mem_flatMap, List.mem_filter, Bool.not_eq_true']
    refine ⟨f, hf, hw, ?_⟩
    cases hdc : (definedSet g).contains w.sym
    · rfl
    · exact absurd (definedSet_defines hdc) hd
  obtain ⟨v, hv, h1, h2⟩ := firstOfEach_key hc
  exact ⟨v, hv, h1, h2, candidates_holds (mem_firstOfEach hv)⟩

/-! ## The check -/

/-- **The check is sound**: a candidate that passes it holds every
designated reference of the plan that its input holds. -/
theorem keepsPlan_holds {plan : Std.HashSet Witness} {f f' : Func} (hk : keepsPlan plan f f' = true)
    {w : Witness} (hw : plan.contains w = true) (hf : w.holds f) : w.holds f' := by
  have hm : w ∈ (funcWitnesses f).filter plan.contains := List.mem_filter.mpr ⟨hf, hw⟩
  simp only [keepsPlan, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true] at hk
  rcases hk with hk | hk
  · rw [hk] at hm; cases hm
  · have := hk w hm
    simp only [Std.HashSet.contains_ofList, List.contains_iff_mem] at this
    exact this

/-! ## A pass that keeps the plan keeps the imports -/

/-- A pass that keeps the headers defines what its input defines. -/
theorem defines_unit {P : Pass} (hhead : ∀ g f, Header (P.func g f) = Header f) {g : Cfg.Unit} {r : SymRef}
    (h : Defines (P.unit g) r) : Defines g r := by
  rcases h with ⟨f', hf', rfl⟩ | h
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    have := congrArg (·.1) (hhead g f)
    exact .inl ⟨f, hf, this.symm⟩
  · exact .inr h

/-- The references' half of `imports_of_keeps`. -/
theorem importsRef_of_keeps {P : Pass} (hhead : ∀ g f, Header (P.func g f) = Header f)
    (hkeep : ∀ g, ∀ f ∈ g.funcs, keepsPlan (UnitCtx.ofUnit g).plan f (P.func g f) = true) :
    ∀ g k, ForeignRef g k → ForeignRef (P.unit g) k := by
  rintro g ⟨r, kind⟩ h
  have hk : kind = kindOf (kind = .call) := by cases kind <;> rfl
  rw [hk] at h ⊢
  obtain ⟨w, hw, rfl, hc, f, hf, hh⟩ := plan_complete h
  have hd : ¬ Defines g w.sym := by
    have := h; unfold kindOf at this; split at this <;> exact this.2
  have hp : (UnitCtx.ofUnit g).plan.contains w = true := by
    simp only [UnitCtx.ofUnit, Std.HashSet.contains_ofList, List.contains_iff_mem]
    exact hw
  obtain ⟨k, hmem, hkey⟩ := Witness.holds_refs (keepsPlan_holds (hkeep g f hf) hp hh)
  rw [← hc]
  exact keyOf_foreign hkey ⟨_, List.mem_map_of_mem hf, hmem⟩ fun hd' => hd (defines_unit hhead hd')

/-- **The kept imports from the plan**: a pass that keeps every
function's header, and commits for each function of `g` a body that
keeps `g`'s plan, keeps every foreign pair of `g`: the contract's
`imports` field. -/
theorem imports_of_keeps {P : Pass} (hhead : ∀ g f, Header (P.func g f) = Header f)
    (hkeep : ∀ g, ∀ f ∈ g.funcs, keepsPlan (UnitCtx.ofUnit g).plan f (P.func g f) = true) :
    ∀ g k, Foreign g k → Foreign (P.unit g) k := by
  rintro g ⟨r, kind⟩ h
  rcases foreign_iff.mp h with h | ⟨hi, hd⟩
  · exact foreign_iff.mpr (.inl (importsRef_of_keeps hhead hkeep g _ h))
  · exact foreign_iff.mpr (.inr ⟨by rw [Pass.unit_imports]; exact hi, fun hd' => hd (defines_unit hhead hd')⟩)

/-- A pass whose every function's body is its input's keeps the plan. -/
theorem keepsPlan_self (plan : Std.HashSet Witness) (f : Func) : keepsPlan plan f f = true := by
  simp only [keepsPlan, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true]
  refine .inr fun w hw => ?_
  simp only [Std.HashSet.contains_ofList, List.contains_iff_mem]
  exact (List.mem_filter.mp hw).1

end VerifiedCC.Proof.Opt
