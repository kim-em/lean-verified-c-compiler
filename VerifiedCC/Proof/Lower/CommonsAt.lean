/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness
import VerifiedCC.Proof.Lower.CommonsIntake
import VerifiedCC.Proof.Lower.CommonsLts
import VerifiedCC.Proof.Lower.Statement
import VerifiedCC.Proof.Lower.SymsUnique

/-!
# The lowering's correctness at the linked source the statements read (`srcAt`)

docs/design/COMMONS.md, section 3. The refinement statements read the
units as the link resolves them, `Main.srcAt`: the units as elaborated
(`srcOf`) with two rewrites, each making some common definitions
retained declarations (`C.Linked.rewriteCommons`): first the commons a
strong definition of the units shadows (`dropShadowedCommons`), then
those a foreign regular definition provides (`overrideCommons`). This
file instantiates `Lower.correct` there:

* the composition's profiles at `srcAt` (`profilesAt`) are its own:
  each unit's profile, and the declarations each unit retains
  (`C.Linked.retained`), so that the lowering's linked source is
  `srcAt` (`srcL_profilesAt`);
* the rewritten units lower, retaining those declarations, to the
  rewrites of the units the compiler lowers (`lowersAt_srcAt`): each
  rewrite keeps the intake (`sourceCheckAt_rewriteProg`, for any names),
  and lowering commutes with it (`unit_rewriteCommons`), one entry per
  symbol (`Names.check`) giving its premise `OneEntry`;
* the retained declarations have `Good` types (`retainedGood_srcAt`):
  each is a rewritten common definition, a definition the intake checked
  (`VolFree.global_good`), of the same type;
* the rewrites of the lowered units change only globals, which `Lc.lts`
  does not read (`lts_rewriteCommons`).

So `chain_form_at`: the lowered units the compiler emits refine
`srcAt`, for any foreign components, when `srcAt` links (`WF`) and from
a memory that is its startup memory (`InitMemUpTo`). None of it reads that the intake
refuses common definitions: each step holds for any names.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Sem

variable {bf : Bool}

/-! ### One rewrite of a list of units -/

theorem nodup_map_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: l, h, a, b, ha, hb, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd (e ▸ List.mem_map_of_mem h2) h.1
    · subst h2; exact absurd (e.symm ▸ List.mem_map_of_mem h1) h.1
    · exact nodup_map_inj h.2 h1 h2 e

/-- Distinct symbols among a unit's globals give `OneEntry`. -/
theorem oneEntry_of_nodup {N : List String} {P : Ast.Program} (h : (P.globals.toList.map (·.symbol)).Nodup) :
    OneEntry N P := by
  intro g hg hs
  unfold C.commonsOf at hs
  obtain ⟨g', hg', e⟩ := List.mem_map.1 hs
  obtain ⟨hg'm, hr⟩ := List.mem_filter.1 hg'
  have : g' = g := nodup_map_inj h hg'm hg e
  subst this
  exact hr

/-- A unit that lowers has distinct symbols among its globals
(`Names.check`'s `allSyms`). -/
theorem globals_nodup_of_lowerKAt {am : Bool} {fl vo : Bool} {k : List String} {P : Ast.Program} {U : Lc.Unit}
    (h : lowerKAt ⟨fl, vo, false, am, false⟩ k P bf = .ok U) : (P.globals.toList.map (·.symbol)).Nodup := by
  have hs := (lowerAt_ok h).1
  unfold sourceRejectionsAt at hs
  rw [Array.isEmpty_iff, Array.append_eq_empty_iff] at hs
  have hn := hs.2
  unfold Frontend.Names.check at hn
  rw [Array.append_eq_empty_iff] at hn
  have h2 := hn.2
  by_cases hd : (Frontend.Names.allSyms P).Nodup
  · exact (List.nodup_append.1 hd).1
  · simp only [hd, ↓reduceIte] at h2; cases h2

/-- **Lowering a rewritten unit**, retaining its rewritten entries besides,
is rewriting the lowered unit: the rewritten unit passes the intake
(`sourceCheckAt_rewriteProg`) and lowers so (`unit_rewriteCommons`). -/
theorem lowerKAt_rewriteProg {am mem : Bool} (N : List String) {fl vo : Bool} {k : List String} {P : Ast.Program} {U : Lc.Unit}
    (h : lowerKAt ⟨fl, vo, false, am, mem⟩ k P bf = .ok U) :
    lowerKAt ⟨fl, vo, false, am, mem⟩ (k ++ C.commonsOf N P) (rewriteProg N P) bf = .ok (U.rewriteCommons N) := by
  have hone := oneEntry_of_nodup (N := N) (globals_nodup_of_lowerKAt h)
  have hU := (lowerAt_ok h).2.2
  unfold lowerKAt at h ⊢
  split at h
  · rename_i hc
    rw [sourceCheckAt_rewriteProg N hc]
    exact unit_rewriteCommons hU hone
  · cases h

theorem LowersFrom.rewrite {am mem : Bool} (N : List String) {fl vo : Bool} {R R' : Nat → List String} :
    ∀ {n : Nat} {ps : List Ast.Program} {us : List Lc.Unit}, LowersFrom ⟨fl, vo, false, am, mem⟩ R bf n ps us →
      (∀ i (P : Ast.Program), ps[i]? = some P → R' (n + i) = R (n + i) ++ C.commonsOf N P) →
      LowersFrom ⟨fl, vo, false, am, mem⟩ R' bf n (ps.map (rewriteProg N)) (us.map (Lc.Unit.rewriteCommons N))
  | _, [], [], .nil, _ => .nil
  | n, p :: ps, U :: us, .cons h hs, hR => by
    refine .cons ?_ (LowersFrom.rewrite N hs fun i P hP => ?_)
    · have := hR 0 p rfl
      rw [Nat.add_zero] at this
      rw [this]; exact lowerKAt_rewriteProg N h
    · have := hR (i + 1) P (by simpa using hP)
      rwa [show n + (i + 1) = n + 1 + i by omega] at this

/-! ### `srcAt` -/

section SrcAt
open VerifiedCC.Main

variable (units : List (Opts × Ast.Program)) (foreign : List VerifiedCC.Target.Link.Component)

/-- The names of the first rewrite (`dropShadowedCommons`). -/
abbrev shadowedAt : List String := (srcOf .x86_64_linux units).shadowedCommons

/-- The names of the second rewrite (`overrideCommons`). -/
abbrev overriddenAt : List String := overriddenCommons units foreign

theorem srcAt_units :
    (srcAt .x86_64_linux units foreign).units =
      ((units.map (·.2)).map (rewriteProg (shadowedAt units))).map (rewriteProg (overriddenAt units foreign)) := rfl

theorem srcAt_retained (u : Nat) :
    (srcAt .x86_64_linux units foreign).retained u =
      ([] ++ (((units.map (·.2))[u]?).map (C.commonsOf (shadowedAt units))).getD []) ++
        ((((units.map (·.2)).map (rewriteProg (shadowedAt units)))[u]?).map
          (C.commonsOf (overriddenAt units foreign))).getD [] := rfl

/-- **The composition's profiles at `srcAt`**: each unit's profile and
the declarations `srcAt` retains. -/
@[reducible] def profilesAt : Profiles (srcAt .x86_64_linux units foreign).units :=
  { profile := (srcAt .x86_64_linux units foreign).profile, retained := (srcAt .x86_64_linux units foreign).retained }

/-- The lowering's linked source at `profilesAt` is `srcAt`. -/
theorem srcL_profilesAt :
    @srcL (srcAt .x86_64_linux units foreign).units (profilesAt units foreign) = srcAt .x86_64_linux units foreign := rfl

/-- The lowered units the statements' source lowers to: the compiler's,
with the two rewrites. -/
abbrev lowersAtSrc (lcs : List Lc.Unit) : List Lc.Unit :=
  (lcs.map (Lc.Unit.rewriteCommons (shadowedAt units))).map (Lc.Unit.rewriteCommons (overriddenAt units foreign))

variable {units foreign}

/-- **The units of `srcAt` lower**, each retaining what `srcAt` retains,
to the rewrites of the units the compiler lowers. -/
theorem lowersAt_srcAt {lcs : List Lc.Unit} (hl : units.mapM (fun u => lower u.2) = .ok lcs) :
    LowersAt ⟨true, true, false, false, false⟩ (srcAt .x86_64_linux units foreign).retained (srcAt .x86_64_linux units foreign).units
      (lowersAtSrc units foreign lcs) false := by
  have h0 : LowersAt ⟨true, true, false, false, false⟩ (fun _ => []) (units.map (·.2)) lcs false :=
    lowersFrom_of_mapM (fun _ => rfl) (by rw [mapM_map']; exact hl)
  have h1 := LowersFrom.rewrite (shadowedAt units)
    (R' := fun u => [] ++ (((units.map (·.2))[u]?).map (C.commonsOf (shadowedAt units))).getD []) h0
    (fun i P hP => by simp only [Nat.zero_add, hP, Option.map_some, Option.getD_some])
  exact LowersFrom.rewrite (overriddenAt units foreign) h1 (fun i P hP => by
    have hP' : ((units.map (·.2)).map (rewriteProg (shadowedAt units)))[i]? = some P := hP
    simp only [Nat.zero_add]; rw [srcAt_retained, hP']; rfl)

/-- The units of `srcAt` are `Typed` and `Scoped`: they pass the intake
(`lowersAt_srcAt`). -/
theorem typed_srcAt {lcs : List Lc.Unit} (hl : units.mapM (fun u => lower u.2) = .ok lcs) :
    ∀ p ∈ (srcAt .x86_64_linux units foreign).units, Frontend.Typed p ∧ Proof.Progress.Scoped p := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨U, hU⟩ := VolFree.unit_lowers (lowersAt_srcAt (foreign := foreign) hl) (List.getElem?_eq_getElem hi)
  exact ⟨(lowerAt_ok hU).2.1, lowerAt_scoped hU⟩

/-- The rewrites keep the units' function definitions (`defSyms`). -/
theorem defSyms_rewriteProg (N : List String) : ∀ (ps : List Ast.Program) (n : Nat),
    defSyms (ps.map (rewriteProg N)) n = defSyms ps n
  | [], _ => rfl
  | p :: ps, n => by
    have ih := defSyms_rewriteProg N ps (n + 1)
    unfold defSyms at ih ⊢
    rw [List.map_cons, List.zipIdx_cons, List.flatMap_cons, ih, List.zipIdx_cons, List.flatMap_cons]
    simp only [rewriteProg_functions]

/-- `srcAt`'s units define the functions the units as elaborated do. -/
theorem defSyms_srcAt (units : List (Opts × Ast.Program)) (foreign : List VerifiedCC.Target.Link.Component) :
    defSyms (srcAt .x86_64_linux units foreign).units 0 = defSyms (units.map (·.2)) 0 := by
  rw [srcAt_units, defSyms_rewriteProg, defSyms_rewriteProg]

/-- An entry of a unit `P`, as given to the rewrite, whose symbol the
rewrite retains is a common definition, when `P` has one entry per
symbol (otherwise another entry of the symbol, not common, would
match too). -/
theorem retained_common {N : List String} {P : Ast.Program} (hn : (P.globals.toList.map (·.symbol)).Nodup)
    {g : GlobalVar} (hg : g ∈ P.globals.toList) (hs : (C.commonsOf N P).contains g.symbol = true) :
    g.isCommonDef = true := by
  have := oneEntry_of_nodup (N := N) hn g hg (List.contains_iff_mem.1 hs)
  exact (Bool.and_eq_true_iff.mp this).1

/-- **The retained declarations of `srcAt` have `RetainedOK`'s facts**
(A2): each is a rewritten common definition of a unit that lowers, a
tentative definition, so a kept global of a unit in the slice, of a
`Good` type or with a volatile part (`VolFree.global_good`), and of a
size (`Typed.checkAt`'s sizes of the definitions); the rewrites keep its
type and the unit's composite table. -/
theorem retainedOK_srcAt {lcs : List Lc.Unit} (hl : units.mapM (fun u => lower u.2) = .ok lcs) :
    RetainedOK (srcAt .x86_64_linux units foreign) := by
  have h0 : LowersAt ⟨true, true, false, false, false⟩ (fun _ => []) (units.map (·.2)) lcs false :=
    lowersFrom_of_mapM (fun _ => rfl) (by rw [mapM_map']; exact hl)
  intro u P hP g hg hc
  rw [srcAt_units, List.getElem?_map, List.getElem?_map] at hP
  obtain ⟨P₀, hP₀, rfl⟩ : ∃ P₀, (units.map (·.2))[u]? = some P₀ ∧
      rewriteProg (overriddenAt units foreign) (rewriteProg (shadowedAt units) P₀) = P := by
    cases h : (units.map (·.2))[u]? with
    | none => rw [h] at hP; cases hP
    | some P₀ => rw [h] at hP; exact ⟨P₀, rfl, Option.some.inj hP⟩
  obtain ⟨U₀, hU₀⟩ := VolFree.unit_lowers h0 hP₀
  have hn₀ := globals_nodup_of_lowerKAt hU₀
  have hn₁ : ((rewriteProg (shadowedAt units) P₀).globals.toList.map (·.symbol)).Nodup := by
    rw [rewriteProg_globals_toList, List.map_map]
    have : ((·.symbol) ∘ C.rewriteCommon (shadowedAt units)) = (·.symbol : GlobalVar → String) := by
      funext g; simp
    rwa [this]
  rw [srcAt_retained, hP₀] at hc
  simp only [List.nil_append, Option.map_some, Option.getD_some, List.getElem?_map, hP₀, List.contains_append,
    Bool.or_eq_true] at hc
  -- The entry, before the rewrites.
  rw [rewriteProg_globals_toList, rewriteProg_globals_toList, List.map_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
  simp only [Function.comp_apply, rewriteCommon_symbol] at hc
  have hcd : g₀.isCommonDef = true := by
    rcases hc with hc | hc
    · exact retained_common hn₀ hg₀ hc
    · have hg₁ : C.rewriteCommon (shadowedAt units) g₀ ∈ (rewriteProg (shadowedAt units) P₀).globals.toList := by
        rw [rewriteProg_globals_toList]; exact List.mem_map_of_mem hg₀
      have := retained_common hn₁ hg₁ (by simpa using hc)
      rcases rewriteCommon_cases (shadowedAt units) g₀ with e | ⟨-, e⟩
      · rw [e] at this; exact this
      · rw [e] at this; simp [GlobalVar.isCommonDef] at this
  have hgood := VolFree.global_good (VolFree.inSlice_of_lowers h0 hP₀) hg₀
    (by rw [isCommonDef_status hcd]; rfl)
  have hP : (srcAt .x86_64_linux units foreign).units[u]? =
      some (rewriteProg (overriddenAt units foreign) (rewriteProg (shadowedAt units) P₀)) := by
    rw [srcAt_units, List.getElem?_map, List.getElem?_map, hP₀]; rfl
  rw [CStep.comps_of_unit hP, CStep.enums_of_unit hP]
  simp only [Function.comp_apply, rewriteCommon_type, rewriteProg_composites, rewriteProg_enums]
  refine ⟨hgood, fun _ => ?_⟩
  -- The unit's definitions have sizes (`Typed.checkAt`), a common one among them.
  have ht := (lowerAt_ok hU₀).2.1
  unfold Frontend.Typed.checkAt at ht
  simp only [Bool.and_eq_true, List.all_eq_true] at ht
  have hsz := ht.1.1.2 g₀ (List.mem_filter.2 ⟨hg₀, by rw [isCommonDef_status hcd]; rfl⟩)
  cases h : C.objSize Target.x86_64_linux P₀.composites P₀.enums g₀.type.ty with
  | none => rw [h] at hsz; cases hsz
  | some n => exact ⟨n, h⟩

end SrcAt

/-- **`Lower.correct` at the statements' source** (`Main.srcAt`): the
units the compiler lowers, run from a startup memory of `srcAt` (up to
recorded placement facts), refine `srcAt`, for any foreign components,
when `srcAt` links. -/
theorem chain_form_at (h : CorrectStatement) :
    ∀ (units : List (Opts × Ast.Program)) (foreign : List VerifiedCC.Target.Link.Component) (lcs : List Lc.Unit)
      (E : C.EnvSpec) (m₀ : C.Mem),
      units.mapM (fun u => lower u.2) = .ok lcs → (Main.srcAt .x86_64_linux units foreign).WF →
      Proof.Progress.InitMemUpTo (Main.srcAt .x86_64_linux units foreign) m₀ →
      Refines (Lc.lts lcs E) (.wait [] m₀, []) (C.openLTS (Main.srcAt .x86_64_linux units foreign) E) (.wait [] m₀, []) := by
  intro units foreign lcs E m₀ hl hwf hm
  have := @h (Main.srcAt .x86_64_linux units foreign).units (profilesAt units foreign) (lowersAtSrc units foreign lcs)
    E m₀ (lowersAt_srcAt hl) (retainedOK_srcAt hl) (typed_srcAt hl) hwf hm
  rwa [lts_rewriteCommons, lts_rewriteCommons] at this

end VerifiedCC.Proof.Lower
