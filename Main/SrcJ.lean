/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Iface.MxAt

/-!
# The units as elaborated against the units as resolution among the compiled units leaves them

Theorem 1's premise is the well-formedness of `srcJ` (the units with
each shadowed common a declaration, `Linked.dropShadowedCommons`), while
its names (`definedNames`, `need`, `writableNames`, ...) read `srcOf`,
the units as elaborated. This file moves the facts of `srcJ.WF` that the
link proofs (`Main/Links.lean`) use to `srcOf`'s declarations.

The rewrite keeps every entry's symbol, linkage, type, alignment and
initialiser, and the units' tables (`comps_J`, `enums_J`, so
`compatTy_J`), and turns only common definitions into declarations
(`Proof.Iface.EntryRw`). So:
* each declaration of `srcOf` is one of `srcJ`, rewritten
  (`objDecls_S_J`), and each of `srcJ` one of `srcOf`'s (`objDecls_J_S`);
  the functions are the same (`funDecls_J`; `funDecls_S_J` for
  membership), and so are the symbols in
  the direction the proofs need (`syms_S_J`);
* a definition of `srcOf` that is not common is one of `srcJ`
  (`objDefs_S_J`).
-/

namespace VerifiedCC.Main.SrcJ

open LeanCFrontend LeanCFrontend.Ast VerifiedCC VerifiedCC.Compile VerifiedCC.Proof.Iface

variable {units : List (Opts × Ast.Program)}

/-- The entry rewrite from `srcOf` to `srcJ`: each shadowed common definition of `srcOf` a declaration. -/
abbrev rwJ (units : List (Opts × Ast.Program)) : GlobalVar → GlobalVar :=
  C.rewriteCommon (srcOf Target.x86_64_linux units).shadowedCommons

theorem comps_J : (srcJ Target.x86_64_linux units).comps = (srcOf Target.x86_64_linux units).comps := by
  funext u
  simp only [srcJ, C.Linked.dropShadowedCommons, C.Linked.rewriteCommons, C.Linked.comps, List.getElem?_map]
  cases (srcOf Target.x86_64_linux units).units[u]? <;> rfl

theorem enums_J : (srcJ Target.x86_64_linux units).enums = (srcOf Target.x86_64_linux units).enums := by
  funext u
  simp only [srcJ, C.Linked.dropShadowedCommons, C.Linked.rewriteCommons, C.Linked.enums, List.getElem?_map]
  cases (srcOf Target.x86_64_linux units).units[u]? <;> rfl

theorem enumRel_J : (srcJ Target.x86_64_linux units).enumRel = (srcOf Target.x86_64_linux units).enumRel := by
  funext a b
  have e : (srcJ Target.x86_64_linux units).enumInt = (srcOf Target.x86_64_linux units).enumInt := by
    funext u x; simp only [C.Linked.enumInt, enums_J]
  simp only [C.Linked.enumRel, e, enums_J]

theorem compatTy_J : (srcJ Target.x86_64_linux units).CompatTy = (srcOf Target.x86_64_linux units).CompatTy := by
  funext a b t t'
  simp only [C.Linked.CompatTy, C.Linked.CompatBy, C.Linked.CompRel, comps_J, enumRel_J]

theorem target_J : (srcJ Target.x86_64_linux units).target = (srcOf Target.x86_64_linux units).target := rfl

theorem entryRw_id : EntryRw id where
  symbol _ := rfl
  linkage _ := rfl
  type _ := rfl
  align _ := rfl
  init _ := rfl
  keep _ := .inl rfl

/-- `srcOf` is the units, rewritten by nothing. -/
theorem linkRw_S (units : List (Opts × Ast.Program)) :
    LinkRw (units.map (·.2)) (srcOf Target.x86_64_linux units) id where
  rw := entryRw_id
  target := rfl
  units := by
    show units.map (·.2) = _
    refine (List.map_id _).symm.trans (List.map_congr_left fun P _ => ?_)
    simp [progRw]
  retained _ _ _ _ _ h := absurd rfl h

theorem objDecls_S_J {u : Nat} {g : GlobalVar} {s : C.Sym}
    (h : (u, g) ∈ (srcOf Target.x86_64_linux units).objDecls s) :
    (u, rwJ units g) ∈ (srcJ Target.x86_64_linux units).objDecls s := by
  obtain ⟨P, g0, hP, hg, rfl, rfl⟩ := (linkRw_S units).objDecls_inv h
  exact (linkRw_srcJ units).mem_objDecls hP hg

theorem objDecls_J_S {u : Nat} {g' : GlobalVar} {s : C.Sym}
    (h : (u, g') ∈ (srcJ Target.x86_64_linux units).objDecls s) :
    ∃ g, (u, g) ∈ (srcOf Target.x86_64_linux units).objDecls s ∧ g' = rwJ units g := by
  obtain ⟨P, g, hP, hg, rfl, rfl⟩ := (linkRw_srcJ units).objDecls_inv h
  exact ⟨g, (linkRw_S units).mem_objDecls hP hg, rfl⟩

theorem funDecls_S_J {u : Nat} {fd : FunctionDecl} {s : C.Sym}
    (h : (u, fd) ∈ (srcOf Target.x86_64_linux units).funDecls s) :
    (u, fd) ∈ (srcJ Target.x86_64_linux units).funDecls s := by
  obtain ⟨P, hP, hf, rfl⟩ := (linkRw_S units).funDecls_inv h
  exact (linkRw_srcJ units).mem_funDecls hP hf

theorem syms_S_J {s : C.Sym} (h : s ∈ (srcOf Target.x86_64_linux units).syms) :
    s ∈ (srcJ Target.x86_64_linux units).syms := by
  unfold C.Linked.syms at h
  rw [Proof.Progress.mem_dedup] at h
  obtain ⟨⟨P, u⟩, hz, hs⟩ := List.mem_flatMap.1 h
  have hP : (units.map (·.2))[u]? = some P := List.mk_mem_zipIdx_iff_getElem?.1 hz
  unfold C.unitSyms at hs
  rcases List.mem_append.1 hs with hs | hs
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hs
    obtain ⟨hg, hk⟩ := List.mem_filter.1 hg
    have hr : (srcOf Target.x86_64_linux units).retained u = [] := rfl
    rw [hr] at hk
    exact (linkRw_srcJ units).mem_syms_glob hP hg (by simpa [kept] using hk)
  · obtain ⟨fd, hf, rfl⟩ := List.mem_map.1 hs
    obtain ⟨hf, hk⟩ := List.mem_filter.1 hf
    exact (linkRw_srcJ units).mem_syms_fun hP hf hk

/-- An entry that is not common is not rewritten. -/
theorem rwJ_of_common {g : GlobalVar} (h : g.common = false) : rwJ units g = g :=
  (entryRw_rewriteCommon _).not_common (by simp [GlobalVar.isCommonDef, h])

theorem objDefs_S_J {x : Nat × GlobalVar} {s : C.Sym} (h : x ∈ (srcOf Target.x86_64_linux units).objDefs s)
    (hc : x.2.common = false) : x ∈ (srcJ Target.x86_64_linux units).objDefs s := by
  obtain ⟨hd, hst⟩ := C.Linked.mem_objDefs h
  have := objDecls_S_J (units := units) (u := x.1) (g := x.2) hd
  rw [rwJ_of_common hc] at this
  exact C.Linked.mem_objDefs_of this hst hc

/-! ### The facts of `srcJ.WF` at `srcOf` -/

section wf
variable (hwf : (srcJ Target.x86_64_linux units).WF)
include hwf

theorem oneKind_S {s : C.Sym} (hs : s ∈ (srcOf Target.x86_64_linux units).syms) :
    (srcOf Target.x86_64_linux units).objDecls s = [] ∨ (srcOf Target.x86_64_linux units).funDecls s = [] := by
  rcases hwf.oneKind s (syms_S_J hs) with h | h
  · refine .inl (List.eq_nil_iff_forall_not_mem.2 fun ⟨u, g⟩ hg => ?_)
    have := objDecls_S_J hg; rw [h] at this; cases this
  · refine .inr (List.eq_nil_iff_forall_not_mem.2 fun ⟨u, fd⟩ hf => ?_)
    have := funDecls_S_J hf; rw [h] at this; cases this

theorem sameObjType_S {s : C.Sym} (hs : s ∈ (srcOf Target.x86_64_linux units).syms)
    {d d' : Nat × GlobalVar} (hd : d ∈ (srcOf Target.x86_64_linux units).objDecls s)
    (hd' : d' ∈ (srcOf Target.x86_64_linux units).objDecls s) :
    d.2.type.quals.cvr = d'.2.type.quals.cvr ∧
      (srcOf Target.x86_64_linux units).CompatTy d.1 d'.1 d.2.type.ty d'.2.type.ty := by
  have h := hwf.sameObjType s (syms_S_J hs) _ (objDecls_S_J hd) _ (objDecls_S_J hd')
  simp only [(entryRw_rewriteCommon _).type, compatTy_J] at h
  exact h

theorem sameSize_S {s : C.Sym} (hs : s ∈ (srcOf Target.x86_64_linux units).syms)
    {d d' : Nat × GlobalVar} (hd : d ∈ (srcOf Target.x86_64_linux units).objDecls s)
    (hd' : d' ∈ (srcOf Target.x86_64_linux units).objDecls s) {n n' : Nat}
    (hn : C.objSize (srcOf Target.x86_64_linux units).target ((srcOf Target.x86_64_linux units).comps d.1) ((srcOf Target.x86_64_linux units).enums d.1) d.2.type.ty = some n)
    (hn' : C.objSize (srcOf Target.x86_64_linux units).target ((srcOf Target.x86_64_linux units).comps d'.1) ((srcOf Target.x86_64_linux units).enums d'.1) d'.2.type.ty = some n') :
    n = n' := by
  refine hwf.sameSize s (syms_S_J hs) _ (objDecls_S_J hd) _ (objDecls_S_J hd') n n' ?_ ?_
  · simpa only [(entryRw_rewriteCommon _).type, comps_J, enums_J, target_J] using hn
  · simpa only [(entryRw_rewriteCommon _).type, comps_J, enums_J, target_J] using hn'

theorem alignDef_S {s : C.Sym} (hs : s ∈ (srcOf Target.x86_64_linux units).syms)
    {d : Nat × GlobalVar} (hd : d ∈ (srcOf Target.x86_64_linux units).objDefs s) (hc : d.2.common = false)
    {d' : Nat × GlobalVar} (hd' : d' ∈ (srcOf Target.x86_64_linux units).objDecls s) : d'.2.align ∣ d.2.align := by
  have h := hwf.alignDef s (syms_S_J hs) d (objDefs_S_J hd hc) _ (objDecls_S_J hd')
  simpa only [(entryRw_rewriteCommon _).align] using h

/-- A declaration of an external entry that is no common definition
(`isCommonDef`) is not common: being no common definition, the entry is
in `srcJ` unchanged, and were it common, `WF.commons` would make it a
tentative definition with no initialiser, which with external linkage
is a common definition. -/
theorem common_false {s : C.Sym} (hs : s ∈ (srcOf Target.x86_64_linux units).syms) {u : Nat} {g : GlobalVar}
    (hd : (u, g) ∈ (srcOf Target.x86_64_linux units).objDecls s) (hc : g.isCommonDef = false)
    (hl : g.linkage = .external) : g.common = false := by
  cases hcm : g.common
  · rfl
  · have hJ := objDecls_S_J hd
    rw [show rwJ units g = g from (entryRw_rewriteCommon _).not_common hc] at hJ
    obtain ⟨ht, hi, -⟩ := hwf.commons s (syms_S_J hs) _ hJ hcm
    simp only at ht hi
    unfold GlobalVar.isCommonDef at hc
    rw [hl, ht, hi, hcm] at hc
    exact absurd hc (by decide)

/-- A declaration with an initialiser is not common: a common entry of
`srcJ` has none (`WF.commons`), and an entry with one is no common
definition, so `srcJ` keeps it. -/
theorem common_false_init {s : C.Sym} (hs : s ∈ (srcOf Target.x86_64_linux units).syms) {u : Nat} {g : GlobalVar}
    (hd : (u, g) ∈ (srcOf Target.x86_64_linux units).objDecls s) (hi : g.init.isSome) : g.common = false := by
  have hc : g.isCommonDef = false := by
    unfold GlobalVar.isCommonDef
    rw [show g.init.isNone = false by cases e : g.init <;> simp_all]
    simp
  cases hcm : g.common
  · rfl
  · have hJ := objDecls_S_J hd
    rw [show rwJ units g = g from (entryRw_rewriteCommon _).not_common hc] at hJ
    obtain ⟨-, hn, -⟩ := hwf.commons s (syms_S_J hs) _ hJ hcm
    simp only at hn
    rw [hn] at hi; cases hi

end wf

end VerifiedCC.Main.SrcJ

namespace VerifiedCC.Main.SrcJ
open LeanCFrontend LeanCFrontend.Ast VerifiedCC VerifiedCC.Compile VerifiedCC.Proof.Iface
variable {units : List (Opts × Ast.Program)}

theorem unitsOf_J (s : C.Sym) : (srcJ Target.x86_64_linux units).unitsOf s =
    ((srcOf Target.x86_64_linux units).unitsOf s).map fun x => (x.1, progRw (rwJ units) x.2) := by
  unfold C.Linked.unitsOf
  simp only [srcJ, C.Linked.dropShadowedCommons, C.Linked.rewriteCommons]
  rcases s with ⟨_ | u, n⟩
  · simp only [List.zipIdx_map, List.map_map]; rfl
  · simp only [List.getElem?_map]
    cases (srcOf Target.x86_64_linux units).units[u]? <;> rfl

theorem objDecls_J (s : C.Sym) : (srcJ Target.x86_64_linux units).objDecls s =
    ((srcOf Target.x86_64_linux units).objDecls s).map fun x => (x.1, rwJ units x.2) := by
  unfold C.Linked.objDecls
  rw [unitsOf_J, List.flatMap_map, List.map_flatMap]
  congr 1
  funext x
  simp only [progRw, Array.toList_map, List.filter_map, List.map_map]
  congr 1
  congr 1
  funext g
  simp [Function.comp, symOf_rw (entryRw_rewriteCommon _)]

theorem funDecls_J (s : C.Sym) : (srcJ Target.x86_64_linux units).funDecls s =
    (srcOf Target.x86_64_linux units).funDecls s := by
  unfold C.Linked.funDecls
  rw [unitsOf_J, List.flatMap_map]
  rfl

/-- At a symbol of internal or no linkage, `srcJ`'s declarations are `srcOf`'s:
a common definition has external linkage. -/
theorem objDecls_J_int {s : C.Sym} {u : Nat} (hu : s.unit = some u) :
    (srcJ Target.x86_64_linux units).objDecls s = (srcOf Target.x86_64_linux units).objDecls s := by
  rw [objDecls_J]
  refine (List.map_congr_left fun ⟨v, g⟩ hg => ?_).trans (List.map_id _)
  obtain ⟨P, hP, hgm, hsym⟩ := objDecls_inv (ps := units.map (·.2)) hg
  have hl : g.linkage ≠ .external := by
    intro e; rw [e] at hsym; subst hsym; simp [C.symOf] at hu
  have : g.isCommonDef = false := by
    unfold GlobalVar.isCommonDef
    cases h : g.linkage <;> simp_all <;> intro e <;> exact absurd e (by decide)
  simp only [id, (entryRw_rewriteCommon _).not_common this]

theorem objDefs_J_int {s : C.Sym} {u : Nat} (hu : s.unit = some u) :
    (srcJ Target.x86_64_linux units).objDefs s = (srcOf Target.x86_64_linux units).objDefs s := by
  unfold C.Linked.objDefs; rw [objDecls_J_int hu]

theorem funDefs_J (s : C.Sym) :
    (srcJ Target.x86_64_linux units).funDefs s = (srcOf Target.x86_64_linux units).funDefs s := by
  unfold C.Linked.funDefs; rw [funDecls_J]

/-- `WF.localDef` at `srcOf`. -/
theorem localDef_S (hwf : (srcJ Target.x86_64_linux units).WF) {s : C.Sym}
    (hs : s ∈ (srcOf Target.x86_64_linux units).syms) (hu : s.unit.isSome) :
    ((srcOf Target.x86_64_linux units).objDefs s).length + ((srcOf Target.x86_64_linux units).funDefs s).length = 1 := by
  obtain ⟨u, hu'⟩ := Option.isSome_iff_exists.1 hu
  have h := hwf.localDef s (syms_S_J hs) hu
  rwa [objDefs_J_int hu', funDefs_J] at h


/-! ### Resolution of an initialiser's name -/

theorem declLinkage_progRw {f : GlobalVar → GlobalVar} (hf : EntryRw f) (P : Ast.Program) (n : String) :
    C.declLinkage (progRw f P) n = C.declLinkage P n := by
  unfold C.declLinkage
  simp only [progRw, Array.toList_map, List.find?_map]
  have : ((fun g : GlobalVar => g.symbol == n) ∘ f) = (fun g : GlobalVar => g.symbol == n) :=
    funext fun g => by simp only [Function.comp, hf.symbol]
  rw [this]
  cases P.globals.toList.find? (·.symbol == n) <;> simp [hf.linkage]

theorem strs_J : (srcJ Target.x86_64_linux units).strs = (srcOf Target.x86_64_linux units).strs := by
  unfold C.Linked.strs
  rw [(linkRw_srcJ units).units, show (srcOf Target.x86_64_linux units).units = units.map (·.2) from rfl,
    List.zipIdx_map, List.flatMap_map]
  rfl

/-- **A name a unit uses that `srcJ` resolves `srcOf` resolves**, to
some block: name lookup gives the same linkage (`declLinkage_progRw`),
the literals are the same (`strs_J`), and a used name's declaration is
a symbol of `srcOf`. -/
theorem resolve_S_of_J {u : Nat} {P : Ast.Program} (hP : (units.map (·.2))[u]? = some P) {n : String}
    (hused : (C.usedSyms P).contains n = true) {b : C.BlockId}
    (h : (srcJ Target.x86_64_linux units).resolve u n = some b) :
    ∃ b', (srcOf Target.x86_64_linux units).resolve u n = some b' := by
  unfold C.Linked.resolve at h ⊢
  rw [(linkRw_srcJ units).get_some hP] at h
  simp only [declLinkage_progRw (entryRw_rewriteCommon _)] at h
  rw [show (srcOf Target.x86_64_linux units).units[u]? = some P from hP]
  cases hd : C.declLinkage P n with
  | none =>
    rw [hd] at h; simp only [hd]
    unfold C.Linked.strBlock at h ⊢
    obtain ⟨j, hj, -⟩ := Option.map_eq_some_iff.1 h
    rw [strs_J] at hj
    exact ⟨_, by rw [hj]; rfl⟩
  | some l =>
    simp only [hd]
    have hmem : C.symOf u n l ∈ (srcOf Target.x86_64_linux units).syms := by
      unfold C.declLinkage at hd
      cases hg : P.globals.toList.find? (·.symbol == n) with
      | some g =>
        rw [hg] at hd; cases hd
        have hgm := List.mem_of_find?_eq_some hg
        have hgs : g.symbol = n := by simpa using List.find?_some hg
        have := (linkRw_S units).mem_syms_glob hP hgm (by simp only [List.contains_iff_mem] at hused; simp [Proof.Iface.kept, hgs, hused])
        rwa [hgs] at this
      | none =>
        rw [hg] at hd
        obtain ⟨fd, hfd, rfl⟩ := Option.map_eq_some_iff.1 hd
        have hfm := List.mem_of_find?_eq_some hfd
        have hfs : fd.symbol = n := by simpa using List.find?_some hfd
        have := (linkRw_S units).mem_syms_fun hP hfm (by simp only [List.contains_iff_mem] at hused; simp [hfs, hused])
        rwa [hfs] at this
    exact ⟨_, by simp only [C.Linked.blockOf, hmem, if_true]; rfl⟩

end VerifiedCC.Main.SrcJ
