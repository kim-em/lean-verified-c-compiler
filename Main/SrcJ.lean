/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Iface.MxAt

/-!
# The units as elaborated against the units as the link resolves them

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
  the functions are the same (`funDecls_S_J`), and so are the symbols in
  the direction the proofs need (`syms_S_J`);
* a definition of `srcOf` that is not common is one of `srcJ`
  (`objDefs_S_J`).
-/

namespace VerifiedCC.Main.SrcJ

open LeanCFrontend LeanCFrontend.Ast VerifiedCC VerifiedCC.Compile VerifiedCC.Proof.Iface

variable {units : List (Opts × Ast.Program)}

/-- The rewrite of `srcJ`'s entries. -/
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
    (hn : C.objSize (srcOf Target.x86_64_linux units).target ((srcOf Target.x86_64_linux units).comps d.1) d.2.type.ty = some n)
    (hn' : C.objSize (srcOf Target.x86_64_linux units).target ((srcOf Target.x86_64_linux units).comps d'.1) d'.2.type.ty = some n') :
    n = n' := by
  refine hwf.sameSize s (syms_S_J hs) _ (objDecls_S_J hd) _ (objDecls_S_J hd') n n' ?_ ?_
  · simpa only [(entryRw_rewriteCommon _).type, comps_J, target_J] using hn
  · simpa only [(entryRw_rewriteCommon _).type, comps_J, target_J] using hn'

theorem alignDef_S {s : C.Sym} (hs : s ∈ (srcOf Target.x86_64_linux units).syms)
    {d : Nat × GlobalVar} (hd : d ∈ (srcOf Target.x86_64_linux units).objDefs s) (hc : d.2.common = false)
    {d' : Nat × GlobalVar} (hd' : d' ∈ (srcOf Target.x86_64_linux units).objDecls s) : d'.2.align ∣ d.2.align := by
  have h := hwf.alignDef s (syms_S_J hs) d (objDefs_S_J hd hc) _ (objDecls_S_J hd')
  simpa only [(entryRw_rewriteCommon _).align] using h

end wf

end VerifiedCC.Main.SrcJ
