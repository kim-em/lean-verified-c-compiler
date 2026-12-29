/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Static
import VerifiedCC.Frontend.TypedFacts

/-!
# Facts about the linked units

* a global that a unit declares and uses resolves (`resolve_of_used`);
* the definition a function block names is one of its unit's functions
  (`funDefIn_mem`), so it has the typing facts of `Typed` and the scoping
  of `Scoped` (`defFacts`);
* the statements of a statement that `GoodS` describes are `GoodS` too,
  and its expressions are `GE` (`GoodSAt.*`).

Owner: lane A.
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep

/-! ### Symbols -/

theorem mem_foldl_dedup {α : Type} [DecidableEq α] (x : α) :
    ∀ (l acc : List α), x ∈ l.foldl (fun acc a => if a ∈ acc then acc else acc ++ [a]) acc ↔ x ∈ acc ∨ x ∈ l
  | [], acc => by simp
  | a :: l, acc => by
    rw [List.foldl_cons, mem_foldl_dedup x l]
    by_cases ha : a ∈ acc
    · simp only [ha, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl h
        · exact .inl ha
        · exact .inr h
    · simp only [ha, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h | rfl) | h)
        · exact .inl h
        · exact .inr (.inl rfl)
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl (.inl h)
        · exact .inl (.inr rfl)
        · exact .inr h

theorem mem_dedup {α : Type} [DecidableEq α] {x : α} {l : List α} : x ∈ dedup l ↔ x ∈ l := by
  unfold dedup; rw [mem_foldl_dedup]; simp

/-- A symbol of a unit is one whatever it retains (`Linked.retained`). -/
theorem mem_unitSyms_keep {u : Nat} {P : Program} {s : Sym} (keep : List String) (h : s ∈ unitSyms u P) :
    s ∈ unitSyms u P keep := by
  unfold unitSyms at h ⊢
  simp only [List.mem_append, List.mem_map, List.mem_filter, Bool.or_eq_true] at h ⊢
  rcases h with ⟨g, ⟨hg, hc⟩, e⟩ | h
  · exact .inl ⟨g, ⟨hg, by rcases hc with hc | hc <;> simp_all⟩, e⟩
  · exact .inr h

/-- A global that unit `u` declares and uses resolves. -/
theorem resolve_of_used {L : Linked} {u : Nat} {P : Program} (hP : L.units[u]? = some P) {s : String}
    (hd : (declLinkage P s).isSome) (hu : s ∈ usedSyms P) : (L.resolve u s).isSome := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hd
  have hmem : symOf u s l ∈ unitSyms u P := by
    have hc : (usedSyms P).contains s = true := List.contains_iff_mem.2 hu
    unfold declLinkage at hl
    split at hl
    · rename_i g hg
      cases hl
      have hg' := List.mem_of_find?_eq_some hg
      have hs := List.find?_some hg
      simp only [beq_iff_eq] at hs
      subst hs
      exact List.mem_append_left _ (List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg', by simp [hu]⟩, rfl⟩)
    · obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 hl
      have hf' := List.mem_of_find?_eq_some hf
      have hs := List.find?_some hf
      simp only [beq_iff_eq] at hs
      subst hs
      exact List.mem_append_right _ (List.mem_map.2 ⟨f, List.mem_filter.2 ⟨hf', by simp [hu]⟩, rfl⟩)
  have hsyms : symOf u s l ∈ L.syms := by
    unfold Linked.syms
    rw [mem_dedup]
    exact List.mem_flatMap.2 ⟨(P, u), List.mk_mem_zipIdx_iff_getElem?.2 hP, mem_unitSyms_keep _ hmem⟩
  simp [Linked.resolve, hP, hl, Linked.blockOf, hsyms]

/-! ### Definitions -/

theorem funDefIn_mem {L : Linked} {u : Nat} {P : Program} (hP : L.units[u]? = some P) {sym : String}
    {d : FunctionDecl} {body : FunctionBody} (h : L.funDefIn u sym = some (d, body)) :
    d ∈ P.functions.toList ∧ d.body = some body := by
  simp only [Linked.funDefIn, hP] at h
  split at h
  · rename_i f hf
    obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    exact ⟨List.mem_of_find?_eq_some hf, hb⟩
  · cases h

/-- The parameters' names. -/
def pnames (body : FunctionBody) : List String := body.params.toList.map (·.var.name)

/-- The facts of a definition of a unit that `Typed` and `Scoped`
give. -/
structure DefFactsAt (fl : Bool) (vo : Bool) (P : Program) (d : FunctionDecl) (body : FunctionBody) (am : Bool := false)
    (mem : Bool := false) (bf : Bool := false) : Prop where
  func : Typed.func Target.x86_64_linux P d body fl false vo am bf mem = true
  scope : scS P.enums (pnames body) body.body = true
  refs : ∀ r ∈ stmtRefs body.body, r ∈ usedSyms P

/-- `DefFactsAt` without the floats slice, at `vol := false`. -/
abbrev DefFacts := DefFactsAt false false

theorem defFacts {fl vo am mem bf : Bool} {P : Program} (h₁ : Typed.checkAt fl P false vo am bf mem = true) (h₂ : Scoped P)
    {d : FunctionDecl} {body : FunctionBody} (hd : d ∈ P.functions.toList) (hb : d.body = some body) :
    DefFactsAt fl vo P d body am mem bf := by
  simp only [Scoped, Scoped.check, List.all_eq_true] at h₂
  refine ⟨?_, ?_, fun r hr => ?_⟩
  · simp only [Typed.checkAt, Bool.and_eq_true, List.all_eq_true] at h₁
    have := h₁.1.2 d hd; rw [hb] at this; exact this
  · have := h₂ d hd; rw [hb] at this; exact this
  · unfold usedSyms
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨d, hd, ?_⟩)
    rw [hb]; exact hr

/-- `Typed.func`, decomposed. -/
theorem func_facts {fl vo am mem bf : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody}
    (h : Typed.func Target.x86_64_linux P d body fl false vo am bf mem = true) :
    let vars := body.params.toList.map (·.var) ++ body.locals.toList
    (vars.map (·.name)).Nodup ∧ (∀ v ∈ vars, (C.objSize Target.x86_64_linux P.composites P.enums v.type.ty).isSome) ∧
      (pnames body ++ Typed.blockVars body.body).Nodup ∧
      Typed.stmt { P, vars } d.type.ret body.body fl false vo am bf mem = true := by
  cases fl with
  | false =>
    simp only [Typed.func, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hnames⟩, hsz⟩, -⟩, -⟩, -⟩, hbnd⟩, hst⟩, -⟩, -⟩, -⟩ := h
    exact ⟨hnames, fun v hv => (hsz v hv).1.1, by simpa [pnames] using hbnd, hst⟩
  | true =>
    simp only [Typed.func, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hnames⟩, hsz⟩, -⟩, -⟩, -⟩, -⟩, hbnd⟩, hst⟩, -⟩, -⟩, -⟩ := h
    exact ⟨hnames, fun v hv => (hsz v hv).1.1, by simpa [pnames] using hbnd, hst⟩

/-- `Typed.func`: every `continue` of the body is inside a loop of it,
and every `break` inside a loop or a `switch` of it (so a `break` of a
`switch` outside any loop is admitted). -/
theorem func_jumps {fl vo va am mem bf : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody}
    (h : Typed.func Target.x86_64_linux P d body fl va vo am bf mem = true) : Typed.jumps false false body.body = true := by
  cases fl <;> cases va <;> simp only [Typed.func, Bool.and_eq_true] at h <;> exact h.1.2

/-- `Typed.func`: the body's labels are distinct and every `goto` names
one of them. -/
theorem func_labels {fl vo va am mem bf : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody}
    (h : Typed.func Target.x86_64_linux P d body fl va vo am bf mem = true) : Typed.labelsOk body.body = true := by
  cases fl <;> cases va <;> simp only [Typed.func, Bool.and_eq_true] at h <;> exact h.2.1

/-- `Typed.func`: every `goto` of the body names one of its labels. -/
theorem func_gotos {fl vo va am mem bf : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody}
    (h : Typed.func Target.x86_64_linux P d body fl va vo am bf mem = true) :
    ∀ l ∈ Typed.gotoNames body.body, l ∈ Typed.labelNames body.body := by
  have h := func_labels h
  simp only [Typed.labelsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- A definition of a unit `Typed.checkAt` accepts is `Typed.func`-typed,
at any flags. -/
theorem checkAt_func {fl vo va am mem bf : Bool} {P : Program} (h : Typed.checkAt fl P va vo am bf mem = true)
    {d : FunctionDecl} {body : FunctionBody} (hd : d ∈ P.functions.toList) (hb : d.body = some body) :
    Typed.func Target.x86_64_linux P d body fl va vo am bf mem = true := by
  simp only [Typed.checkAt, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1.2 d hd; rw [hb] at this; exact this

/-- `Typed.func` at `vla := true` (where the body is checked at
`vol := false` and `atom := false`, whatever `vol` and `atom`), decomposed: the names of the parameters
and locals, and of the parameters and the blocks' objects, are distinct,
and the body is typed. -/
theorem func_factsV {fl vo am mem bf : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody}
    (h : Typed.func Target.x86_64_linux P d body fl true vo am bf mem = true) :
    let vars := body.params.toList.map (·.var) ++ body.locals.toList
    (vars.map (·.name)).Nodup ∧ (pnames body ++ Typed.blockVars body.body).Nodup ∧
      Typed.stmt { P, vars } d.type.ret body.body fl true false false bf = true := by
  cases fl <;>
  · simp only [Typed.func, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hnames⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hbnd⟩, hst⟩, -⟩, -⟩, -⟩ := h
    exact ⟨hnames, by simpa [pnames] using hbnd, hst⟩

/-- At `vla := true` the typing of a statement does not read `mem`: a
call returned in memory at statement position (`Typed.memStmt`) is typed
only at `vla := false`. -/
theorem stmt_vla_mem {X : Typed.Ctx} {ret : QualType} (s : Stmt) (fl vl vo ao bf mo : Bool) (hv : vl = true) :
    Typed.stmt X ret s fl vl vo ao bf mo = Typed.stmt X ret s fl vl vo ao bf false := by
  induction s, fl, vl, vo, ao, bf, mo using Typed.stmt.induct (X := X)
    (motive2 := fun ss fl vl vo ao bf mo => vl = true → Typed.stmts X ret ss fl vl vo ao bf mo = Typed.stmts X ret ss fl vl vo ao bf false)
    (motive3 := fun ss fl vl vo ao bf mo => vl = true → Typed.stmtList X ret ss fl vl vo ao bf mo = Typed.stmtList X ret ss fl vl vo ao bf false)
  case case1 _ _ _ _ _ _ h ih =>
    rw [Typed.stmt.eq_1, Typed.stmt.eq_1]; split <;> simp_all
  case case2 _ _ _ _ _ h =>
    rw [Typed.stmt.eq_1, Typed.stmt.eq_1]; split <;> simp_all
  all_goals (intros; first
    | (simp only [Typed.stmt, Typed.stmts, Typed.stmtList, *]; done)
    | (simp only [Typed.stmts, Typed.stmtList]; simp_all; done)
    | (unfold Typed.stmt; simp_all))

/-- The scope facts of a definition of a unit (`Scoped`), at any flags. -/
theorem defScoped {P : Program} (h₂ : Scoped P) {d : FunctionDecl} {body : FunctionBody}
    (hd : d ∈ P.functions.toList) (hb : d.body = some body) :
    scS P.enums (pnames body) body.body = true ∧ ∀ r ∈ stmtRefs body.body, r ∈ usedSyms P := by
  simp only [Scoped, Scoped.check, List.all_eq_true] at h₂
  refine ⟨?_, fun r hr => ?_⟩
  · have := h₂ d hd; rw [hb] at this; exact this
  · unfold usedSyms
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨d, hd, ?_⟩)
    rw [hb]; exact hr

end VerifiedCC.Proof.Progress
