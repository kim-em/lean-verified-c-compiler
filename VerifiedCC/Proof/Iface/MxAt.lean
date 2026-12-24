/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Iface.Mx
import VerifiedCC.Proof.Lower.CommonsLower
import VerifiedCCSpec.Correctness

/-!
# The interface against the selected units, at the source the link resolves

`ifaceMx` (`Mx.lean`) is `Proof.Emit.IfaceMx` of the interface of the
units as elaborated (`srcL ps`). The statements read the interface of
the units as the link resolves them, `Main.srcAt`: the units with some
common definitions made retained declarations, the commons a strong
definition of ours shadows (`srcJ`) and those a foreign regular
definition provides (`overriddenCommons`). This file proves
`IfaceMx` (`ifaceMx_at`) and `Proof.Emit.CommEnv` (`commEnv_at`) there,
from the lowering of the units as elaborated, with no fact that the
intake refuses commons.

**The rewritten link** (`LinkRw`): a link `S` whose units are the
units `ps` with each global entry rewritten by `f` (`progRw`), where `f`
keeps every field the interface reads but the status and the `common`
mark, and changes an entry only by making a common definition a
declaration (`EntryRw`), whose symbol `S` retains. `srcAt` is one, with
`f` the two rewrites (`linkRw_srcAt`). Its declarations are the
rewritten entries (`LinkRw.mem_objDecls`, `LinkRw.objDecls_inv`), its
symbols include every kept entry's (`LinkRw.mem_syms_glob`), and its
functions are the units' (`LinkRw.funDecls_inv`). `IfaceMx` holds at
every well-formed rewritten link of the lowered units, given their
successful emission (`ifaceMx_rw`).

**`CommEnv`** reads how `srcAt` resolves a common, from the link's
contributions (`Main.inputContributions`), given, for `env`, that each
name has at most one strong contribution (`OneStrong`,
`ForeignFor.oneStrong`'s shape):

* `env`: a foreign strong regular definition of a name with a common of
  ours is the name's one strong contribution, so the name is overridden
  (`objDefs_nil_at`): every common of it is a declaration, and a strong
  definition of ours would be a second strong contribution. `objsOf`
  then lists each sized external entry of the name as an object of the
  environment; `CommEnv.env` reads it for the lowered globals, which have
  a size.
* `storageAlign`: with no foreign strong regular definition and no
  stored object of the symbol, the name is not shadowed (a strong
  definition of ours is stored). Nor is it overridden: with a common
  request present, a regular winner is a strong contribution
  (`strong_of_resolution`), and a foreign strong one would be a foreign
  regular non-weak row, which the premise excludes. So the common is kept
  (`srcAtRw_keep`), and the resolved source's `WF` (`alignDef`, through
  `objDef_align`) divides its alignment by every declaration's.

Without foreign components `srcAt` is `srcJ` (`srcAt_nil`), itself a
rewritten link (`linkRw_srcJ`).
-/

-- The chain is generic in the schedule: no proof here may unfold it.
attribute [local irreducible] VerifiedCC.Compile.Opt.schedule

namespace VerifiedCC.Proof.Iface

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower VerifiedCC.Backend.X64
open VerifiedCC.Proof.Lower (Pw lower_ok unit_funcs func_inv func_name)
open VerifiedCC.Proof.Emit (IfaceMx optsOf mx_funcsOf_mem unitChecks_of unitChecks_callDeclared
  unitChecks_globals block_mem)

/-! ### The rewritten link -/

/-- **A rewrite of the global entries** that keeps the symbol, the
linkage, the type, the alignment and the initialiser of every entry (the
fields the interface reads), and changes an entry, if at all, only from a
common definition (`isCommonDef`) to a declaration that is not common.
The other fields of a changed entry are unconstrained. -/
structure EntryRw (f : GlobalVar → GlobalVar) : Prop where
  symbol : ∀ g, (f g).symbol = g.symbol
  linkage : ∀ g, (f g).linkage = g.linkage
  type : ∀ g, (f g).type = g.type
  align : ∀ g, (f g).align = g.align
  init : ∀ g, (f g).init = g.init
  keep : ∀ g, f g = g ∨ (g.isCommonDef = true ∧ (f g).status = .declaration ∧ (f g).common = false)

/-- A unit with its global entries rewritten by `f`. -/
def progRw (f : GlobalVar → GlobalVar) (P : Ast.Program) : Ast.Program := { P with globals := P.globals.map f }

/-- **A link of the units `ps` with their entries rewritten by `f`**,
each rewritten entry's symbol retained by its unit. -/
structure LinkRw (ps : List Ast.Program) (S : C.Linked) (f : GlobalVar → GlobalVar) : Prop where
  rw : EntryRw f
  target : S.target = Target.x86_64_linux
  units : S.units = ps.map (progRw f)
  retained : ∀ (u : Nat) (P : Ast.Program) (g : GlobalVar), ps[u]? = some P → g ∈ P.globals.toList → f g ≠ g →
    (S.retained u).contains g.symbol = true

theorem EntryRw.status_decl {f : GlobalVar → GlobalVar} (hf : EntryRw f) {g : GlobalVar}
    (h : g.status = .declaration) : f g = g := by
  rcases hf.keep g with e | ⟨hc, -⟩
  · exact e
  · unfold GlobalVar.isCommonDef at hc; rw [h] at hc
    simp [show (DefStatus.declaration == DefStatus.tentative) = false from rfl] at hc

theorem EntryRw.not_common {f : GlobalVar → GlobalVar} (hf : EntryRw f) {g : GlobalVar}
    (h : g.isCommonDef = false) : f g = g := by
  rcases hf.keep g with e | ⟨hc, -⟩
  · exact e
  · rw [h] at hc; cases hc

theorem EntryRw.status_ne {f : GlobalVar → GlobalVar} (hf : EntryRw f) {g : GlobalVar}
    (h : (f g).status ≠ .declaration) : f g = g := by
  rcases hf.keep g with e | ⟨-, hs, -⟩
  · exact e
  · exact absurd hs h

theorem symOf_rw {f : GlobalVar → GlobalVar} (hf : EntryRw f) (u : Nat) (g : GlobalVar) :
    C.symOf u (f g).symbol (f g).linkage = C.symOf u g.symbol g.linkage := by
  rw [hf.symbol, hf.linkage]

theorem usedSyms_progRw {f : GlobalVar → GlobalVar} (hf : EntryRw f) (P : Ast.Program) :
    C.usedSyms (progRw f P) = C.usedSyms P := by
  unfold C.usedSyms
  simp only [progRw, Array.toList_map, List.flatMap_map]
  congr 1
  refine congrArg (List.flatMap · P.globals.toList) (funext fun g => ?_)
  rcases hf.keep g with e | ⟨hc, hs, -⟩
  · rw [e]
  · rw [hs]; simp only [↓reduceIte]
    unfold GlobalVar.isCommonDef at hc
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
    rw [hc.2]; split <;> rfl

section
variable {ps : List Ast.Program} {S : C.Linked} {f : GlobalVar → GlobalVar}

theorem LinkRw.get (h : LinkRw ps S f) (u : Nat) : S.units[u]? = (ps[u]?).map (progRw f) := by
  rw [h.units, List.getElem?_map]

theorem LinkRw.get_some (h : LinkRw ps S f) {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P) :
    S.units[u]? = some (progRw f P) := by
  rw [h.get, hP]; rfl

theorem LinkRw.comps (h : LinkRw ps S f) {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P) :
    S.comps u = P.composites := by
  unfold C.Linked.comps; rw [h.get_some hP]; rfl

theorem LinkRw.enums (h : LinkRw ps S f) {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P) :
    S.enums u = P.enums := by
  unfold C.Linked.enums; rw [h.get_some hP]; rfl

theorem LinkRw.mem_syms (h : LinkRw ps S f) {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P) {s : C.Sym}
    (hs : s ∈ C.unitSyms u (progRw f P) (S.retained u)) : s ∈ S.syms := by
  unfold C.Linked.syms
  rw [Proof.Progress.mem_dedup]
  exact List.mem_flatMap.2 ⟨(progRw f P, u), List.mk_mem_zipIdx_iff_getElem?.2 (h.get_some hP), hs⟩

/-- A kept entry's symbol is a symbol of the rewritten link: the rewritten
entry is kept, or retained. -/
theorem LinkRw.mem_syms_glob (h : LinkRw ps S f) {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P)
    {g : GlobalVar} (hg : g ∈ P.globals.toList) (hk : kept P g = true) :
    C.symOf u g.symbol g.linkage ∈ S.syms := by
  refine h.mem_syms hP ?_
  unfold C.unitSyms
  refine List.mem_append_left _ (List.mem_map.2 ⟨f g, List.mem_filter.2 ⟨?_, ?_⟩, symOf_rw h.rw u g⟩)
  · simp only [progRw, Array.toList_map]; exact List.mem_map_of_mem hg
  · rw [usedSyms_progRw h.rw, h.rw.symbol]
    by_cases e : f g = g
    · rw [e]; unfold kept at hk; simpa only [Bool.or_eq_true] using Or.inl hk
    · have := h.retained u P g hP hg e
      simp only [List.contains_iff_mem] at this
      simp [this]

theorem LinkRw.mem_syms_fun (h : LinkRw ps S f) {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P)
    {fd : FunctionDecl} (hf : fd ∈ P.functions.toList)
    (hk : (fd.body.isSome || (C.usedSyms P).contains fd.symbol) = true) :
    C.symOf u fd.symbol fd.linkage ∈ S.syms := by
  refine h.mem_syms hP ?_
  unfold C.unitSyms
  refine List.mem_append_right _ (List.mem_map.2 ⟨fd, List.mem_filter.2 ⟨hf, ?_⟩, rfl⟩)
  rw [usedSyms_progRw h.rw]; exact hk

theorem LinkRw.mem_unitsOf (h : LinkRw ps S f) {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P) {s : C.Sym}
    (hs : s.unit = none ∨ s.unit = some u) : (u, progRw f P) ∈ S.unitsOf s := by
  unfold C.Linked.unitsOf
  rcases hs with e | e <;> rw [e]
  · exact List.mem_map.2 ⟨(progRw f P, u), List.mk_mem_zipIdx_iff_getElem?.2 (h.get_some hP), rfl⟩
  · show (u, progRw f P) ∈ (match S.units[u]? with | some P => [(u, P)] | none => [])
    rw [h.get_some hP]; exact List.mem_singleton_self _

theorem LinkRw.unitsOf_inv (h : LinkRw ps S f) {u : Nat} {Q : Ast.Program} {s : C.Sym}
    (hm : (u, Q) ∈ S.unitsOf s) : ∃ P, ps[u]? = some P ∧ Q = progRw f P ∧ (s.unit = none ∨ s.unit = some u) := by
  unfold C.Linked.unitsOf at hm
  cases hs : s.unit with
  | none =>
    rw [hs] at hm
    obtain ⟨⟨Q', u'⟩, hz, he⟩ := List.mem_map.1 hm
    cases he
    have := List.mk_mem_zipIdx_iff_getElem?.1 hz
    rw [h.get] at this
    obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.1 this
    exact ⟨P, hP, rfl, .inl rfl⟩
  | some v =>
    rw [hs] at hm
    change (u, Q) ∈ (match S.units[v]? with | some P => [(v, P)] | none => []) at hm
    cases hv : S.units[v]? with
    | none => rw [hv] at hm; cases hm
    | some Q' =>
      rw [hv, List.mem_singleton] at hm
      cases hm
      rw [h.get] at hv
      obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.1 hv
      exact ⟨P, hP, rfl, .inr rfl⟩

/-- The rewritten entry of a unit's global is a declaration of the
rewritten link at the entry's symbol. -/
theorem LinkRw.mem_objDecls (h : LinkRw ps S f) {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P)
    {g : GlobalVar} (hg : g ∈ P.globals.toList) : (u, f g) ∈ S.objDecls (C.symOf u g.symbol g.linkage) := by
  unfold C.Linked.objDecls
  refine List.mem_flatMap.2 ⟨(u, progRw f P), h.mem_unitsOf hP (symOf_unit _ _ _),
    List.mem_map.2 ⟨f g, List.mem_filter.2 ⟨?_, by simp [symOf_rw h.rw]⟩, rfl⟩⟩
  simp only [progRw, Array.toList_map]; exact List.mem_map_of_mem hg

/-- Each declaration of the rewritten link is a unit's global, rewritten. -/
theorem LinkRw.objDecls_inv (h : LinkRw ps S f) {u : Nat} {g' : GlobalVar} {s : C.Sym}
    (hm : (u, g') ∈ S.objDecls s) :
    ∃ P g, ps[u]? = some P ∧ g ∈ P.globals.toList ∧ g' = f g ∧ C.symOf u g.symbol g.linkage = s := by
  unfold C.Linked.objDecls at hm
  obtain ⟨⟨u', Q⟩, hU, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨g'', hg'', he⟩ := List.mem_map.1 hm
  cases he
  obtain ⟨hg'', hs⟩ := List.mem_filter.1 hg''
  obtain ⟨P, hP, rfl, -⟩ := h.unitsOf_inv hU
  simp only [progRw, Array.toList_map] at hg''
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg''
  exact ⟨P, g, hP, hg, rfl, by rw [← symOf_rw h.rw]; exact of_decide_eq_true hs⟩

theorem LinkRw.mem_funDecls (h : LinkRw ps S f) {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P)
    {fd : FunctionDecl} (hf : fd ∈ P.functions.toList) :
    (u, fd) ∈ S.funDecls (C.symOf u fd.symbol fd.linkage) := by
  unfold C.Linked.funDecls
  exact List.mem_flatMap.2 ⟨(u, progRw f P), h.mem_unitsOf hP (symOf_unit _ _ _),
    List.mem_map.2 ⟨fd, List.mem_filter.2 ⟨hf, by simp⟩, rfl⟩⟩

theorem LinkRw.funDecls_inv (h : LinkRw ps S f) {u : Nat} {fd : FunctionDecl} {s : C.Sym}
    (hm : (u, fd) ∈ S.funDecls s) :
    ∃ P, ps[u]? = some P ∧ fd ∈ P.functions.toList ∧ C.symOf u fd.symbol fd.linkage = s := by
  unfold C.Linked.funDecls at hm
  obtain ⟨⟨u', Q⟩, hU, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨f', hf', he⟩ := List.mem_map.1 hm
  cases he
  obtain ⟨hf', hs⟩ := List.mem_filter.1 hf'
  obtain ⟨P, hP, rfl, -⟩ := h.unitsOf_inv hU
  exact ⟨P, hP, hf', of_decide_eq_true hs⟩

theorem funDefs_inv' {L : C.Linked} {x : Nat × FunctionDecl × FunctionBody} {s : C.Sym} (h : x ∈ L.funDefs s) :
    (x.1, x.2.1) ∈ L.funDecls s ∧ x.2.1.body = some x.2.2 := by
  unfold C.Linked.funDefs at h
  obtain ⟨⟨u, f⟩, hm, he⟩ := List.mem_filterMap.1 h
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 he
  exact ⟨hm, hb⟩

end

/-! ### `srcAt` is a rewritten link -/

theorem entryRw_rewriteCommon (N : List String) : EntryRw (C.rewriteCommon N) where
  symbol g := by unfold C.rewriteCommon; split <;> rfl
  linkage g := by unfold C.rewriteCommon; split <;> rfl
  type g := by unfold C.rewriteCommon; split <;> rfl
  align g := by unfold C.rewriteCommon; split <;> rfl
  init g := by unfold C.rewriteCommon; split <;> rfl
  keep g := by
    unfold C.rewriteCommon
    split
    · next h => exact .inr ⟨(Bool.and_eq_true_iff.1 h).1, rfl, rfl⟩
    · exact .inl rfl

theorem EntryRw.comp {f g : GlobalVar → GlobalVar} (hf : EntryRw f) (hg : EntryRw g) : EntryRw (g ∘ f) where
  symbol x := by simp only [Function.comp_apply, hg.symbol, hf.symbol]
  linkage x := by simp only [Function.comp_apply, hg.linkage, hf.linkage]
  type x := by simp only [Function.comp_apply, hg.type, hf.type]
  align x := by simp only [Function.comp_apply, hg.align, hf.align]
  init x := by simp only [Function.comp_apply, hg.init, hf.init]
  keep x := by
    rcases hf.keep x with e | ⟨hc, hs, hcm⟩
    · simp only [Function.comp_apply, e]
      rcases hg.keep x with e' | h'
      · exact .inl e'
      · exact .inr h'
    · refine .inr ⟨hc, ?_⟩
      simp only [Function.comp_apply, hg.status_decl hs, hs, hcm, and_self]

/-- The two rewrites of `srcAt`, as one rewrite of the entries. -/
def srcAtRw (units : List (Opts × Ast.Program)) (foreign : List VerifiedCC.Target.Link.Component) :
    GlobalVar → GlobalVar :=
  C.rewriteCommon (Main.overriddenCommons units foreign) ∘
    C.rewriteCommon (Main.srcOf Target.x86_64_linux units).shadowedCommons

theorem commonsOf_mem {N : List String} {P : Ast.Program} {g : GlobalVar} (hg : g ∈ P.globals.toList)
    (e : C.rewriteCommon N g ≠ g) : g.symbol ∈ C.commonsOf N P := by
  unfold C.rewriteCommon at e
  split at e
  · next h => exact List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, h⟩, rfl⟩
  · exact absurd rfl e

/-- **`srcAt` is the units as elaborated, rewritten** (`srcAtRw`). -/
theorem linkRw_srcAt (units : List (Opts × Ast.Program)) (foreign : List VerifiedCC.Target.Link.Component) :
    LinkRw (units.map (·.2)) (Main.srcAt Target.x86_64_linux units foreign) (srcAtRw units foreign) where
  rw := (entryRw_rewriteCommon _).comp (entryRw_rewriteCommon _)
  target := rfl
  units := by
    simp only [Main.srcAt, Main.srcJ, C.Linked.overrideCommons, C.Linked.dropShadowedCommons,
      C.Linked.rewriteCommons, List.map_map]
    show List.map _ (units.map (·.2)) = _
    rw [List.map_map]
    refine List.map_congr_left fun P _ => ?_
    simp only [Function.comp_apply, progRw, srcAtRw, Array.map_map]
  retained u P g hP hg e := by
    simp only [Main.srcAt, Main.srcJ, C.Linked.overrideCommons, C.Linked.dropShadowedCommons,
      C.Linked.rewriteCommons, List.contains_iff_mem, List.mem_append]
    have hP' : (Main.srcOf Target.x86_64_linux units).units[u]? = some P := hP
    by_cases e1 : C.rewriteCommon (Main.srcOf Target.x86_64_linux units).shadowedCommons g = g
    · right
      have e2 : C.rewriteCommon (Main.overriddenCommons units foreign) g ≠ g := by
        intro h2; apply e; simp only [srcAtRw, Function.comp_apply, e1, h2]
      rw [List.getElem?_map, hP']
      refine commonsOf_mem (P := { P with globals := P.globals.map _ }) ?_ e2
      simp only [Array.toList_map]
      exact List.mem_map.2 ⟨g, hg, e1⟩
    · left; right
      rw [hP']
      exact commonsOf_mem hg e1

/-! ### The link's contributions, as the statements compute them -/

section Contrib

theorem mem_inputDefsFrom (i : Nat) : ∀ (seen : List _root_.Label) (ds : List Target.Link.SymDef) (d : Target.Link.SymDef), d ∈ ds →
    ∃ x, x.comp = i ∧ (x, d) ∈ Target.Link.inputDefsFrom i seen ds
  | _, [], _, h => nomatch h
  | seen, d' :: ds, d, h => by
    unfold Target.Link.inputDefsFrom
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, rfl, List.mem_cons_self⟩
    · obtain ⟨x, hx, hm⟩ := mem_inputDefsFrom i (d'.name :: seen) ds d h
      exact ⟨x, hx, List.mem_cons_of_mem _ hm⟩

theorem inputDefsFrom_comp (i : Nat) : ∀ (seen : List _root_.Label) (ds : List Target.Link.SymDef) (x : Target.Link.InputDefId)
    (d : Target.Link.SymDef), (x, d) ∈ Target.Link.inputDefsFrom i seen ds → x.comp = i ∧ d ∈ ds
  | _, [], _, _, h => nomatch h
  | seen, d' :: ds, x, d, h => by
    unfold Target.Link.inputDefsFrom at h
    rcases List.mem_cons.1 h with h | h
    · cases h; exact ⟨rfl, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := inputDefsFrom_comp i (d'.name :: seen) ds x d h
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩

theorem mem_withInputIds {i : Nat} {cs : List Target.Link.Contribution} {c : Target.Link.Contribution} (h : c ∈ cs) :
    ∃ x, x.comp = i ∧ (x, c) ∈ Main.withInputIds i cs := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 h
  exact ⟨_, rfl, List.mem_map.2 ⟨(c, k), List.mem_zipIdx_iff_getElem?.2 hk, rfl⟩⟩

theorem withInputIds_inv {i : Nat} {cs : List Target.Link.Contribution} {x : Target.Link.InputDefId} {c : Target.Link.Contribution}
    (h : (x, c) ∈ Main.withInputIds i cs) : x.comp = i ∧ c ∈ cs := by
  obtain ⟨⟨c', k⟩, hk, he⟩ := List.mem_map.1 h
  cases he
  exact ⟨rfl, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hk)⟩

variable {units : List (Opts × Ast.Program)} {foreign : List Target.Link.Component}

/-- The contribution of a unit's object definition, as
`Main.sourceContributions` computes it. -/
def globContrib (P : Ast.Program) (g : GlobalVar) : Target.Link.Contribution :=
  { name := g.symbol, func := false,
    form := if g.isCommonDef then .common ((C.objSize Target.x86_64_linux P.composites P.enums g.type.ty).getD 0) g.align
      else .strong }

/-- A unit's external object definition contributes its definition. -/
theorem mem_contrib_glob {i : Nat} {o : Opts} {P : Ast.Program} (hP : units[i]? = some (o, P)) {g : GlobalVar}
    (hg : g ∈ P.globals.toList) (hlk : g.linkage = .external) (hst : g.status ≠ .declaration) :
    ∃ x, x.comp = i ∧ (x, globContrib P g) ∈ Main.inputContributions units foreign := by
  have hc : globContrib P g ∈ Main.sourceContributions units i := by
    unfold Main.sourceContributions
    rw [hP]
    refine List.mem_append_left _ (List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, ?_⟩, rfl⟩)
    rw [hlk]; revert hst; cases g.status <;> intro h <;> first | rfl | exact absurd rfl h
  obtain ⟨x, hx, hm⟩ := mem_withInputIds hc
  refine ⟨x, hx, List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 ?_, hm⟩)⟩
  exact (List.getElem?_eq_some_iff.1 hP).1

/-- A foreign row contributes, at a component index past the units. -/
theorem mem_contrib_foreign {c : Target.Link.Component} (hc : c ∈ foreign) {d : Target.Link.SymDef} (hd : d ∈ c.defs) :
    ∃ x, units.length ≤ x.comp ∧ (x, d.contribution) ∈ Main.inputContributions units foreign := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hc
  obtain ⟨x, hx, hm⟩ := mem_inputDefsFrom (units.length + j) [] c.defs d hd
  refine ⟨x, by omega, List.mem_append_right _ (List.mem_map.2 ⟨(x, d), ?_, rfl⟩)⟩
  exact List.mem_flatMap.2 ⟨(c, j), List.mem_zipIdx_iff_getElem?.2 hj, hm⟩

/-- Each contribution is a unit's, below the units' count, or a foreign
row's, past it. -/
theorem contrib_inv {x : Target.Link.InputDefId} {ct : Target.Link.Contribution}
    (h : (x, ct) ∈ Main.inputContributions units foreign) :
    (x.comp < units.length ∧ ct ∈ Main.sourceContributions units x.comp) ∨
      (units.length ≤ x.comp ∧ ∃ c ∈ foreign, ∃ d ∈ c.defs, ct = d.contribution) := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨i, hi, hm⟩ := List.mem_flatMap.1 h
    obtain ⟨rfl, hc⟩ := withInputIds_inv hm
    exact .inl ⟨List.mem_range.1 hi, hc⟩
  · obtain ⟨⟨x', d⟩, hm, he⟩ := List.mem_map.1 h
    cases he
    obtain ⟨⟨c, j⟩, hz, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨hx, hd⟩ := inputDefsFrom_comp _ [] c.defs x d hm
    exact .inr ⟨by omega, c, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hz), d, hd, rfl⟩

/-- A strong contribution of a unit is an external definition of an
object that is not a common definition, or of a function. -/
theorem source_strong {i : Nat} {ct : Target.Link.Contribution} (h : ct ∈ Main.sourceContributions units i)
    (hs : ct.form = .strong) :
    ∃ o P, units[i]? = some (o, P) ∧
      ((∃ g ∈ P.globals.toList, g.linkage = .external ∧ g.status ≠ .declaration ∧ g.isCommonDef = false ∧
          g.symbol = ct.name) ∨
        ∃ f ∈ P.functions.toList, f.linkage = .external ∧ f.body.isSome ∧ f.symbol = ct.name) := by
  unfold Main.sourceContributions at h
  cases hu : units[i]? with
  | none => rw [hu] at h; cases h
  | some oP =>
    obtain ⟨o, P⟩ := oP
    rw [hu] at h
    refine ⟨o, P, rfl, ?_⟩
    rcases List.mem_append.1 h with h | h
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
      obtain ⟨hg, hf⟩ := List.mem_filter.1 hg
      simp only [Bool.and_eq_true] at hf
      refine .inl ⟨g, hg, ?_, ?_, ?_, rfl⟩
      · have := hf.1; revert this; cases g.linkage <;> intro h <;> first | rfl | cases h
      · have := hf.2; revert this; cases g.status <;> intro h <;> first | exact absurd h (by decide) | exact fun h' => by cases h'
      · cases hc : g.isCommonDef
        · rfl
        · rw [hc] at hs; cases hs
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h
      obtain ⟨hf, hb⟩ := List.mem_filter.1 hf
      simp only [Bool.and_eq_true] at hb
      refine .inr ⟨f, hf, ?_, hb.2, rfl⟩
      have := hb.1; revert this; cases f.linkage <;> intro h <;> first | rfl | cases h

theorem strong_of_regular {d : Target.Link.SymDef} (hr : d.form = .regular) (hw : d.weak = false) :
    d.contribution.form = .strong := by
  simp [Target.Link.SymDef.contribution, hr, hw]

theorem regular_of_strong {d : Target.Link.SymDef} (h : d.contribution.form = .strong) :
    d.form = .regular ∧ d.weak = false := by
  unfold Target.Link.SymDef.contribution at h
  dsimp only at h
  split at h
  · next hr => exact ⟨hr, by revert h; cases d.weak <;> simp⟩
  · cases h

end Contrib

/-! ### A definition of the alignment of each defined entry -/

theorem keepFirstCommon_common {x : Nat × GlobalVar} (hc : x.2.common = true) :
    ∀ {l : List (Nat × GlobalVar)}, x ∈ l → ∃ d ∈ C.keepFirstCommon l, d.2.common = true
  | [], h => nomatch h
  | d :: ds, h => by
    unfold C.keepFirstCommon
    by_cases hd : d.2.common = true
    · exact ⟨d, List.mem_cons_self, hd⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact absurd hc hd
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨d', hd', hc'⟩ := keepFirstCommon_common hc h
        exact ⟨d', List.mem_cons_of_mem _ hd', hc'⟩

/-- **A defined entry's alignment is a definition's** (`objDefs`): its
own, or, for a common one, the kept common's, which `WF.commons` gives
the same alignment. -/
theorem objDef_align {L : C.Linked} (hwf : L.WF) {s : C.Sym} (hs : s ∈ L.syms) {x : Nat × GlobalVar}
    (hx : x ∈ L.objDecls s) (hst : x.2.status ≠ .declaration) : ∃ d ∈ L.objDefs s, d.2.align = x.2.align := by
  cases hc : x.2.common with
  | false => exact ⟨x, C.Linked.mem_objDefs_of hx hst hc, rfl⟩
  | true =>
    have hm : x ∈ (L.objDecls s).filter fun (_, g) => g.status != .declaration :=
      List.mem_filter.2 ⟨hx, by
        obtain ⟨u, g⟩ := x; revert hst; simp only; cases g.status <;> intro h <;> first | rfl | exact absurd rfl h⟩
    obtain ⟨d, hd, hdc⟩ := keepFirstCommon_common hc hm
    have hd' : d ∈ L.objDefs s := hd
    obtain ⟨-, -, -, -, n, -, hall⟩ := hwf.commons s hs d (C.Linked.mem_objDefs hd').1 hdc
    exact ⟨d, hd', ((hall x hx hc).1).symm⟩

/-! ### The fields of `IfaceMx` at a rewritten link -/

section
variable {os : List Opts} {ps : List Ast.Program} {lcs : List Lc.Unit} {O : Nat → List Rules.Rule × Bool} {objs : List Obj}
  {S : C.Linked} {ρ : GlobalVar → GlobalVar}

theorem funDefs_nil_at (hl : ps.mapM lower = .ok lcs) (hS : LinkRw ps S ρ) {n : String}
    (h : Mx.findDef ((Select.selUnits O (middles os lcs)).map prepare) ⟨none, n⟩ = none) : S.funDefs ⟨none, n⟩ = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro x hx
  obtain ⟨hfd, hb⟩ := funDefs_inv' hx
  obtain ⟨u, f, b⟩ := x
  dsimp only at hfd hb
  obtain ⟨P, hP, hf, hs⟩ := hS.funDecls_inv hfd
  obtain ⟨hlk, rfl⟩ := symOf_none hs
  obtain ⟨U, hU, hlow⟩ := lower_get_left hl hP
  obtain ⟨lf, hlf, hfn⟩ := funcsOf_mem_left (Proof.Lower.unit_funcs (lower_ok hlow).2.2) f hf b hb
  have hm := Proof.Emit.mx_funcsOf_mem (ms_get_of hU) (fn := prepareFunc (Select.selFunc (O u).1 (O u).2 (postFunc (optsAt os u) U lf)))
    (by rw [(unit_select_middleAt _ U).2.2]; exact List.mem_map_of_mem hlf)
  have := List.find?_eq_none.1 h _ hm
  simp [selFunc_post, (Proof.Lower.func_name hfn), cfg_symOfRef_refOf, hlk, C.symOf] at this

theorem extDecl_at (hl : ps.mapM lower = .ok lcs) (hS : LinkRw ps S ρ) (tags : List String) :
    ∀ (u : Nat) (un : Mx.Unit) (d : Lc.FuncDecl), ((Select.selUnits O (middles os lcs)).map prepare)[u]? = some un → d ∈ un.decls →
      d.name.internal = false → Mx.findDef ((Select.selUnits O (middles os lcs)).map prepare) (Cfg.symOfRef u d.name) = none →
      d.name.name ∈ (VerifiedCC.Target.Open.ifaceOf S tags).extNames := by
  intro u un d hu hd hint hfd
  obtain ⟨P, U, hP, hU, hlow, rfl⟩ := unit_of hl hu
  obtain ⟨-, -, hunit⟩ := lower_ok hlow
  obtain ⟨f, hf, -, hused, -, hname⟩ := decl_of_mem hunit (mem_decls_ms hd)
  rw [hname] at hint hfd ⊢
  have hlk := refOf_internal.1 hint
  rw [cfg_symOfRef_refOf] at hfd
  simp only [C.symOf, hlk, ite_true] at hfd
  have hnd := funDefs_nil_at hl hS hfd
  simp only [VerifiedCC.Target.Open.ifaceOf, VerifiedCC.Target.Open.extNamesOf, List.mem_flatMap, List.mem_filterMap]
  refine ⟨progRw ρ P, ?_, f, hf, ?_⟩
  · rw [hS.units]; exact List.mem_map_of_mem (List.mem_of_getElem? hP)
  · simp only [hlk, hnd, refOf, List.isEmpty_nil, usedSyms_progRw hS.rw, hused]
    rfl

theorem declExt_at (hl : ps.mapM lower = .ok lcs) (hS : LinkRw ps S ρ) (hwf : S.WF) :
    ∀ (u : Nat) (un : Mx.Unit) (d : Lc.FuncDecl), ((Select.selUnits O (middles os lcs)).map prepare)[u]? = some un →
      d ∈ un.decls → d.name.internal = false := by
  intro u un d hu hd
  obtain ⟨P, U, hP, hU, hlow, rfl⟩ := unit_of hl hu
  obtain ⟨-, ht, hunit⟩ := lower_ok hlow
  obtain ⟨f, hf, hb, hused, -, hname⟩ := decl_of_mem hunit (mem_decls_ms hd)
  rw [hname, refOf_internal]
  apply Classical.byContradiction
  intro hlk
  have hsym : C.symOf u f.symbol f.linkage = ⟨some u, f.symbol⟩ := by simp [C.symOf, hlk]
  have hs := hS.mem_syms_fun hP hf (by rw [hused, Bool.or_true])
  rw [hsym] at hs
  have hone := hwf.localDef _ hs rfl
  have hfdn : S.funDefs ⟨some u, f.symbol⟩ = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro x hx
    obtain ⟨hfd, hxb⟩ := funDefs_inv' hx
    obtain ⟨P', hP', hf', hs'⟩ := hS.funDecls_inv hfd
    obtain ⟨-, hu', hn'⟩ := symOf_some hs'
    rw [hu', hP] at hP'
    cases hP'
    have := eq_of_nodup_map (typed_nodup ht) hf' hf hn'
    rw [this, hb] at hxb
    cases hxb
  rw [hfdn, List.length_nil, Nat.add_zero] at hone
  obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos (by omega : 0 < (S.objDefs ⟨some u, f.symbol⟩).length)
  have hy' := (C.Linked.mem_objDefs hy).1
  rcases hwf.oneKind _ hs with h | h
  · rw [h] at hy'; cases hy'
  · have := hS.mem_funDecls hP hf
    rw [hsym, h] at this
    cases this

theorem objDecl_at (hl : ps.mapM lower = .ok lcs) (hS : LinkRw ps S ρ) (tags : List String) :
    ∀ (u : Nat) (un : Mx.Unit) (y : Lc.Global), ((Select.selUnits O (middles os lcs)).map prepare)[u]? = some un →
      y ∈ un.globals → y.init = none → y.name.internal = false →
      (∀ (u' : Nat) (un' : Mx.Unit) (y' : Lc.Global), ((Select.selUnits O (middles os lcs)).map prepare)[u']? = some un' →
        y' ∈ un'.globals → y'.name = y.name → y'.init = none) →
      (y.name.name, y.size, y.align) ∈ (VerifiedCC.Target.Open.ifaceOf S tags).objs := by
  intro u un y hu hy hi hint hall
  obtain ⟨P, U, hP, hU, hlow, rfl⟩ := unit_of hl hu
  rcases global_of_mem (lower_ok hlow).2.2 (mem_globals_ms hy) with ⟨g, hg, hk, hgy⟩ | ⟨d, -, rfl⟩
  rotate_left
  · simp [Lower.strGlobal] at hi
  obtain ⟨hn, hsz, hal, hini⟩ := global_ok hgy
  have hdecl : g.status = .declaration := by
    refine Classical.byContradiction fun hne => ?_
    rw [hi] at hini; exact absurd (hini.2 hne) (by simp)
  have hρ := hS.rw.status_decl hdecl
  rw [hn] at hint hall
  have hlk := refOf_internal.1 hint
  have hs : S.syms.contains ⟨none, g.symbol⟩ = true := by
    have := hS.mem_syms_glob hP hg hk
    simp only [C.symOf, hlk] at this
    exact List.contains_iff_mem.2 this
  have hnd : S.objDefs ⟨none, g.symbol⟩ = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro x hx
    obtain ⟨hx, hst⟩ := C.Linked.mem_objDefs hx
    obtain ⟨u', g''⟩ := x
    obtain ⟨P', g', hP', hg', rfl, hs'⟩ := hS.objDecls_inv hx
    have e := hS.rw.status_ne hst
    rw [e] at hst
    obtain ⟨hlk', hn'⟩ := symOf_none hs'
    obtain ⟨U', hU', hlow'⟩ := lower_get_left hl hP'
    obtain ⟨y', hy', hgy'⟩ := mem_of_global (lower_ok hlow').2.2 hg' (kept_of_def hst)
    obtain ⟨hn'', -, -, hini'⟩ := global_ok hgy'
    have := hall u' _ y' (ms_get_of hU') (globals_ms_mem hy') (by rw [hn'', hlk', hn', hlk])
    rw [this] at hini'
    exact absurd (hini'.2 hst) (by simp)
  simp only [VerifiedCC.Target.Open.ifaceOf, VerifiedCC.Target.Open.objsOf, List.mem_filterMap, List.mem_flatMap]
  refine ⟨progRw ρ P, by rw [hS.units]; exact List.mem_map_of_mem (List.mem_of_getElem? hP), ρ g,
    by simp only [progRw, Array.toList_map]; exact List.mem_map_of_mem hg, ?_⟩
  rw [hρ, hlk, hnd, hs]
  show (if true = true then _ else none) = _
  simp only [↓reduceIte]
  show (C.objSize S.target P.composites P.enums g.type.ty).map _ = _
  rw [hS.target, hsz, hn, hal]
  rfl

theorem objLocalDef_at (hl : ps.mapM lower = .ok lcs) (hS : LinkRw ps S ρ) (hwf : S.WF) :
    ∀ (u : Nat) (un : Mx.Unit) (y : Lc.Global), ((Select.selUnits O (middles os lcs)).map prepare)[u]? = some un →
      y ∈ un.globals → y.name.internal = true → ∃ y' ∈ un.globals, y'.name = y.name ∧ y'.init.isSome := by
  intro u un y hu hy hint
  obtain ⟨P, U, hP, hU, hlow, rfl⟩ := unit_of hl hu
  have hunit := (lower_ok hlow).2.2
  rcases global_of_mem hunit (mem_globals_ms hy) with ⟨g, hg, hk, hgy⟩ | ⟨d, -, rfl⟩
  rotate_left
  · exact ⟨_, hy, rfl, rfl⟩
  obtain ⟨hn, -, -, hini⟩ := global_ok hgy
  by_cases hst : g.status = .declaration
  case neg => exact ⟨y, hy, rfl, hini.2 hst⟩
  have hlk : g.linkage ≠ .external := fun h => by
    rw [hn, refOf_internal.2 h] at hint; cases hint
  have hsym : C.symOf u g.symbol g.linkage = ⟨some u, g.symbol⟩ := by simp [C.symOf, hlk]
  have hs := hS.mem_syms_glob hP hg hk
  rw [hsym] at hs
  have hone := hwf.localDef _ hs rfl
  have hod : S.objDefs ⟨some u, g.symbol⟩ ≠ [] := by
    intro h0
    rw [h0, List.length_nil, Nat.zero_add] at hone
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (by omega : 0 < (S.funDefs ⟨some u, g.symbol⟩).length)
    have hfd := (funDefs_inv' hx).1
    have hgd := hS.mem_objDecls hP hg
    rw [hsym] at hgd
    rcases hwf.oneKind _ hs with h | h
    · rw [h] at hgd; cases hgd
    · rw [h] at hfd; cases hfd
  obtain ⟨⟨u', g''⟩, hx⟩ := List.exists_mem_of_ne_nil _ hod
  obtain ⟨hx, hst'⟩ := C.Linked.mem_objDefs hx
  obtain ⟨P', g', hP', hg', rfl, hs'⟩ := hS.objDecls_inv hx
  have e := hS.rw.status_ne hst'
  rw [e] at hst'
  obtain ⟨hlk', hu', hn'⟩ := symOf_some hs'
  rw [hu', hP] at hP'
  cases hP'
  obtain ⟨y', hy', hgy'⟩ := mem_of_global hunit hg' (kept_of_def hst')
  obtain ⟨hn'', -, -, hini'⟩ := global_ok hgy'
  refine ⟨y', globals_ms_mem hy', ?_, hini'.2 hst'⟩
  rw [hn'', hn, hn']
  unfold refOf
  rw [bne_external hlk, bne_external hlk']

theorem sameSize_at (hl : ps.mapM lower = .ok lcs) (hS : LinkRw ps S ρ) (hwf : S.WF) :
    ∀ (u u' : Nat) (un un' : Mx.Unit) (y y' : Lc.Global), ((Select.selUnits O (middles os lcs)).map prepare)[u]? = some un →
      ((Select.selUnits O (middles os lcs)).map prepare)[u']? = some un' → y ∈ un.globals → y' ∈ un'.globals →
      Cfg.symOfRef u y.name = Cfg.symOfRef u' y'.name → y.size = y'.size := by
  intro u u' un un' y y' hu hu' hy hy' hsym
  obtain ⟨P, U, hP, hU, hlow, rfl⟩ := unit_of hl hu
  obtain ⟨P', U', hP', hU', hlow', rfl⟩ := unit_of hl hu'
  rcases global_of_mem (lower_ok hlow).2.2 (mem_globals_ms hy) with ⟨g, hg, hk, hgy⟩ | ⟨d, hd, rfl⟩ <;>
    rcases global_of_mem (lower_ok hlow').2.2 (mem_globals_ms hy') with ⟨g', hg', -, hgy'⟩ | ⟨d', hd', rfl⟩
  rotate_left
  · rw [(global_ok hgy).1, cfg_symOfRef_refOf, lit_symOfRef] at hsym
    exact absurd hsym.symm (lit_ne_symOf (ps := ps) hP' hP hlow' hd' (.inl ⟨g, hg, rfl⟩))
  · rw [(global_ok hgy').1, cfg_symOfRef_refOf, lit_symOfRef] at hsym
    exact absurd hsym (lit_ne_symOf (ps := ps) hP hP' hlow hd (.inl ⟨g', hg', rfl⟩))
  · rw [lit_eq (ps := ps) hP hP' hlow hd hd' hsym]
  obtain ⟨hn, hsz, -, -⟩ := global_ok hgy
  obtain ⟨hn', hsz', -, -⟩ := global_ok hgy'
  rw [hn, hn', cfg_symOfRef_refOf, cfg_symOfRef_refOf] at hsym
  have hs := hS.mem_syms_glob hP hg hk
  have h1 := hS.mem_objDecls hP hg
  have h2 := hS.mem_objDecls hP' hg'
  rw [← hsym] at h2
  exact hwf.sameSize _ hs _ h1 _ h2 _ _ (by rw [hS.comps hP, hS.enums hP, hS.target, hS.rw.type]; exact hsz)
    (by rw [hS.comps hP', hS.enums hP', hS.target, hS.rw.type]; exact hsz')

/-- `alignDiv` at a rewritten link: a defined global `y'` of ours that is
not common (`isComm`) lowers a definition that is not a common
definition, which the rewrite keeps; its alignment is a definition's
(`objDef_align`), which `WF.alignDef` divides by every declaration's. -/
theorem alignDiv_at (hl : ps.mapM lower = .ok lcs) (hS : LinkRw ps S ρ) (hwf : S.WF)
    (he : (os.zip ((Select.selUnits O (middles os lcs)).map prepare)).mapM (fun p => emit p.1 p.2 place) = .ok objs)
    (hlen : os.length = ((Select.selUnits O (middles os lcs)).map prepare).length) :
    ∀ (u u' : Nat) (un un' : Mx.Unit) (y y' : Lc.Global), ((Select.selUnits O (middles os lcs)).map prepare)[u]? = some un →
      ((Select.selUnits O (middles os lcs)).map prepare)[u']? = some un' → y ∈ un.globals → y' ∈ un'.globals →
      Cfg.symOfRef u y.name = Cfg.symOfRef u' y'.name → y'.init.isSome → isComm y' = false →
      0 < y.align ∧ y.align ∣ y'.align := by
  intro u u' un un' y y' hu hu' hy hy' hsym hi hnc
  obtain ⟨items, hitems⟩ := Option.isSome_iff_exists.1 hi
  have hpos := (unitChecks_globals (unitChecks_of he hlen hu') y' hy' items hitems).1
  obtain ⟨P, U, hP, hU, hlow, rfl⟩ := unit_of hl hu
  obtain ⟨P', U', hP', hU', hlow', rfl⟩ := unit_of hl hu'
  rcases global_of_mem (lower_ok hlow).2.2 (mem_globals_ms hy) with ⟨g, hg, hk, hgy⟩ | ⟨d, hd, rfl⟩ <;>
    rcases global_of_mem (lower_ok hlow').2.2 (mem_globals_ms hy') with ⟨g', hg', -, hgy'⟩ | ⟨d', hd', rfl⟩
  rotate_left
  · rw [(global_ok hgy).1, cfg_symOfRef_refOf, lit_symOfRef] at hsym
    exact absurd hsym.symm (lit_ne_symOf (ps := ps) hP' hP hlow' hd' (.inl ⟨g, hg, rfl⟩))
  · rw [(global_ok hgy').1, cfg_symOfRef_refOf, lit_symOfRef] at hsym
    exact absurd hsym (lit_ne_symOf (ps := ps) hP hP' hlow hd (.inl ⟨g', hg', rfl⟩))
  · rw [lit_eq (ps := ps) hP hP' hlow hd hd' hsym]
    exact ⟨hpos, Nat.dvd_refl _⟩
  obtain ⟨hn, -, hal, -⟩ := global_ok hgy
  obtain ⟨hn', -, hal', hini'⟩ := global_ok hgy'
  rw [hn, hn', cfg_symOfRef_refOf, cfg_symOfRef_refOf] at hsym
  have hst' := hini'.1 hi
  have hcd : g'.isCommonDef = false := by
    cases hcd : g'.isCommonDef
    · rfl
    · exfalso
      have hc := global_common hgy'
      rw [hcd] at hc
      have hext : g'.linkage = .external := by
        have := hcd
        simp only [GlobalVar.isCommonDef, Bool.and_eq_true] at this
        have h3 := this.1.1.1
        revert h3; cases g'.linkage <;> intro h3 <;> first | rfl | cases h3
      have hint : y'.name.internal = false := by rw [hn']; exact refOf_internal.2 hext
      simp [isComm, hc, hint, hi] at hnc
  have hs := hS.mem_syms_glob hP hg hk
  have h1 := hS.mem_objDecls hP hg
  have h2 := hS.mem_objDecls hP' hg'
  rw [← hsym, hS.rw.not_common hcd] at h2
  obtain ⟨d, hd, hda⟩ := objDef_align hwf hs h2 hst'
  have hdv : (ρ g).align ∣ d.2.align := hwf.alignDef _ hs d hd _ h1
  rw [hS.rw.align, hda] at hdv
  rw [hal, hal']
  rw [hal'] at hpos
  exact ⟨Nat.pos_of_dvd_of_pos hdv hpos, hdv⟩

theorem oneKind_at (hl : ps.mapM lower = .ok lcs) (hS : LinkRw ps S ρ) (hwf : S.WF) :
    ∀ (u u' : Nat) (un un' : Mx.Unit) (y : Lc.Global) (r : SymRef), ((Select.selUnits O (middles os lcs)).map prepare)[u]? = some un →
      ((Select.selUnits O (middles os lcs)).map prepare)[u']? = some un' → y ∈ un.globals →
      (r ∈ un'.decls.map (·.name) ∨ r ∈ un'.funcs.map (·.name)) → Cfg.symOfRef u y.name ≠ Cfg.symOfRef u' r := by
  intro u u' un un' y r hu hu' hy hr heq
  obtain ⟨P, U, hP, hU, hlow, rfl⟩ := unit_of hl hu
  obtain ⟨P', U', hP', hU', hlow', rfl⟩ := unit_of hl hu'
  have hunit' := (lower_ok hlow').2.2
  have : ∃ f ∈ P'.functions.toList, r = refOf f.symbol f.linkage := by
    rcases hr with hr | hr
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hr
      obtain ⟨f, hf, -, -, -, hname⟩ := decl_of_mem hunit' (mem_decls_ms hd)
      exact ⟨f, hf, hname⟩
    · obtain ⟨fn, hfn, rfl⟩ := List.mem_map.1 hr
      rw [(unit_select_middleAt _ U').2.2] at hfn
      obtain ⟨lf, hlf, rfl⟩ := List.mem_map.1 hfn
      obtain ⟨f, hf, b, -, hfb⟩ := funcsOf_mem_right (unit_funcs hunit') lf hlf
      exact ⟨f, hf, by rw [(funcA_post _ _ lf).1]; exact (func_name hfb)⟩
  obtain ⟨f, hf, rfl⟩ := this
  rcases global_of_mem (lower_ok hlow).2.2 (mem_globals_ms hy) with ⟨g, hg, hk, hgy⟩ | ⟨d, hd, rfl⟩
  rotate_left
  · rw [lit_symOfRef, cfg_symOfRef_refOf] at heq
    exact lit_ne_symOf (ps := ps) hP hP' hlow hd (.inr ⟨f, hf, rfl⟩) heq
  obtain ⟨hn, -, -, -⟩ := global_ok hgy
  rw [hn, cfg_symOfRef_refOf, cfg_symOfRef_refOf] at heq
  have hs := hS.mem_syms_glob hP hg hk
  have h1 := hS.mem_objDecls hP hg
  have h2 := hS.mem_funDecls hP' hf
  rw [← heq] at h2
  rcases hwf.oneKind _ hs with h | h
  · rw [h] at h1; cases h1
  · rw [h] at h2; cases h2

/-- **`IfaceMx` at a rewritten link** (`LinkRw`): of the lowered units
after the middle end and the passes, selected and allocated, with the
interface of a link `S` of their sources with some commons made
retained declarations, from the lowering, the successful emission with
one option per unit (`he`, `hlen`: `callDecl` and the alignments'
positivity read the emission checks) and `S`'s well-formedness. No fact
that the intake refuses commons is read. -/
theorem ifaceMx_rw (hl : ps.mapM lower = .ok lcs) (hS : LinkRw ps S ρ)
    (he : (os.zip ((Select.selUnits O (middles os lcs)).map prepare)).mapM (fun p => emit p.1 p.2 place) = .ok objs)
    (hlen : os.length = ((Select.selUnits O (middles os lcs)).map prepare).length) (hwf : S.WF) (tags : List String) :
    IfaceMx os ((Select.selUnits O (middles os lcs)).map prepare) (VerifiedCC.Target.Open.ifaceOf S tags) where
  extDecl := extDecl_at hl hS tags
  callDecl := callDecl_of he hlen
  declExt := declExt_at hl hS hwf
  objDecl := objDecl_at hl hS tags
  objLocalDef := objLocalDef_at hl hS hwf
  sameSize := sameSize_at hl hS hwf
  alignDiv := alignDiv_at hl hS hwf he hlen
  oneKind := oneKind_at hl hS hwf

end

/-! ### How `srcAt` resolves a common -/

section At
variable {units : List (Opts × Ast.Program)} {foreign : List Target.Link.Component}

theorem ext_of_commonDef {g : GlobalVar} (h : g.isCommonDef = true) : g.linkage = .external := by
  simp only [GlobalVar.isCommonDef, Bool.and_eq_true] at h
  have h3 := h.1.1.1
  revert h3; cases g.linkage <;> intro h3 <;> first | rfl | cases h3

theorem tentative_of_commonDef {g : GlobalVar} (h : g.isCommonDef = true) : g.status ≠ .declaration := by
  simp only [GlobalVar.isCommonDef, Bool.and_eq_true] at h
  have h3 := h.1.1.2
  intro e; rw [e] at h3; cases h3

theorem rewriteCommon_of_not_mem {N : List String} {g : GlobalVar} (h : g.symbol ∉ N) : C.rewriteCommon N g = g := by
  unfold C.rewriteCommon
  rw [show N.contains g.symbol = false from by simpa [List.contains_iff_mem] using h, Bool.and_false]
  rfl

theorem rewriteCommon_of_mem {N : List String} {g : GlobalVar} (hc : g.isCommonDef = true) (h : g.symbol ∈ N) :
    C.rewriteCommon N g = { g with status := .declaration, common := false } := by
  unfold C.rewriteCommon
  rw [hc, show N.contains g.symbol = true from List.contains_iff_mem.2 h]
  rfl

/-- A common definition of a name in `Main.overriddenCommons` (whose
resolution is a foreign regular winner) is a declaration at `srcAt`. -/
theorem srcAtRw_decl {g : GlobalVar} (hc : g.isCommonDef = true) (hn : g.symbol ∈ Main.overriddenCommons units foreign) :
    (srcAtRw units foreign g).status = .declaration := by
  unfold srcAtRw
  by_cases h1 : g.symbol ∈ (Main.srcOf Target.x86_64_linux units).shadowedCommons
  · rw [Function.comp_apply, rewriteCommon_of_mem hc h1]
    rw [(entryRw_rewriteCommon _).status_decl (g := { g with status := .declaration, common := false }) rfl]
  · rw [Function.comp_apply, rewriteCommon_of_not_mem h1, rewriteCommon_of_mem hc hn]

theorem srcAtRw_keep {g : GlobalVar} (h1 : g.symbol ∉ (Main.srcOf Target.x86_64_linux units).shadowedCommons)
    (h2 : g.symbol ∉ Main.overriddenCommons units foreign) : srcAtRw units foreign g = g := by
  unfold srcAtRw
  rw [Function.comp_apply, rewriteCommon_of_not_mem h1, rewriteCommon_of_not_mem h2]

theorem get_units {u : Nat} {P : Ast.Program} (hP : (units.map (·.2))[u]? = some P) :
    ∃ o, units[u]? = some (o, P) := by
  rw [List.getElem?_map] at hP
  cases h : units[u]? with
  | none => rw [h] at hP; cases hP
  | some oP => rw [h] at hP; cases hP; exact ⟨oP.1, rfl⟩

theorem lt_of_get {u : Nat} {P : Ast.Program} (hP : (units.map (·.2))[u]? = some P) : u < units.length := by
  have := (List.getElem?_eq_some_iff.1 hP).1
  simpa using this

theorem mem_commonNames {u : Nat} {P : Ast.Program} (hP : (units.map (·.2))[u]? = some P) {g : GlobalVar}
    (hg : g ∈ P.globals.toList) (hc : g.isCommonDef = true) :
    g.symbol ∈ (units.flatMap fun u => (u.2.globals.toList.filter (·.isCommonDef)).map (·.symbol)).eraseDups := by
  obtain ⟨o, hu⟩ := get_units hP
  refine List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨(o, P), List.mem_of_getElem? hu, ?_⟩)
  exact List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, hc⟩, rfl⟩

theorem mem_overridden {n : String} :
    n ∈ Main.overriddenCommons units foreign ↔
      n ∈ (units.flatMap fun u => (u.2.globals.toList.filter (·.isCommonDef)).map (·.symbol)).eraseDups ∧
      (match Target.Link.expectedResolution (Main.inputContributions units foreign) n with
        | some (.regular x) => decide (units.length ≤ x.comp)
        | _ => false) = true := by
  unfold Main.overriddenCommons
  exact List.mem_filter

theorem mem_shadowed {n : String} (h : n ∈ (Main.srcOf Target.x86_64_linux units).shadowedCommons) :
    ∃ (u : Nat) (P : Ast.Program), (units.map (·.2))[u]? = some P ∧ ∃ g ∈ P.globals.toList, g.symbol = n ∧ g.linkage = .external ∧
      g.status ≠ .declaration ∧ g.isCommonDef = false := by
  unfold C.Linked.shadowedCommons at h
  obtain ⟨-, h⟩ := List.mem_filter.1 (List.mem_eraseDups.1 h)
  obtain ⟨P, hP, h⟩ := List.any_eq_true.1 h
  obtain ⟨u, hu⟩ := List.mem_iff_getElem?.1 hP
  rw [Array.any_eq_true'] at h
  obtain ⟨g, hg, h⟩ := h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨u, P, hu, g, Array.mem_toList_iff.2 hg, beq_iff_eq.1 h1, ?_, ?_, h4⟩
  · revert h2; cases g.linkage <;> intro h <;> first | rfl | cases h
  · revert h3; cases g.status <;> intro h <;> first | exact absurd h (by decide) | exact fun h' => by cases h'

/-- The resolver's two successive filters (`expectedResolution`: by name,
then strong) are the one conjunctive filter of `OneStrong`. -/
theorem strong_filter (cs : List (Target.Link.InputDefId × Target.Link.Contribution)) (n : String) :
    (cs.filter (·.2.name == n)).filter (·.2.form == .strong) =
      cs.filter fun x => x.2.name == n && x.2.form == .strong := by
  rw [List.filter_filter]
  exact List.filter_congr fun x _ => Bool.and_comm _ _

theorem eq_of_length_le_one {α : Type} {l : List α} {a b : α} (h : l.length ≤ 1) (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  match l, h, ha, hb with
  | [_], _, ha, hb => rw [List.mem_singleton.1 ha, List.mem_singleton.1 hb]

theorem singleton_of_length_le_one {α : Type} {l : List α} {a : α} (h : l.length ≤ 1) (ha : a ∈ l) : l = [a] := by
  match l, h, ha with
  | [_], _, ha => rw [List.mem_singleton.1 ha]

/-- The one strong contribution of a name is its resolution. -/
theorem resolution_strong {cs : List (Target.Link.InputDefId × Target.Link.Contribution)} {n : String}
    (hos : ((cs.filter fun x => x.2.name == n && x.2.form == .strong)).length ≤ 1)
    {e : Target.Link.InputDefId × Target.Link.Contribution} (he : e ∈ cs) (hn : e.2.name = n)
    (hs : e.2.form = .strong) : Target.Link.expectedResolution cs n = some (.regular e.1) := by
  have hm : e ∈ cs.filter fun x => x.2.name == n && x.2.form == .strong := List.mem_filter.2 ⟨he, by simp [hn, hs]⟩
  have : cs.filter (fun x => x.2.name == n && x.2.form == .strong) = [e] := by
    exact singleton_of_length_le_one hos hm
  unfold Target.Link.expectedResolution
  simp only
  rw [strong_filter, this]

/-- A name with a common request resolves regularly only to a strong
contribution. -/
theorem strong_of_resolution {cs : List (Target.Link.InputDefId × Target.Link.Contribution)} {n : String}
    {e : Target.Link.InputDefId × Target.Link.Contribution} (he : e ∈ cs) (hn : e.2.name = n) {sz a : Nat}
    (hc : e.2.form = .common sz a) {x : Target.Link.InputDefId}
    (hr : Target.Link.expectedResolution cs n = some (.regular x)) :
    ∃ c, (x, c) ∈ cs ∧ c.name = n ∧ c.form = .strong := by
  unfold Target.Link.expectedResolution at hr
  simp only at hr
  rw [strong_filter] at hr
  split at hr
  · next d c' h =>
    cases hr
    have hm : (x, c') ∈ cs.filter fun x => x.2.name == n && x.2.form == .strong := by rw [h]; exact List.mem_singleton_self _
    obtain ⟨hm, hp⟩ := List.mem_filter.1 hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨c', hm, hp.1, hp.2⟩
  · cases hr
  · split at hr
    · next hrq =>
      have : (sz, a) ∈ Target.Link.commonRequests (cs.filter (·.2.name == n)) := by
        unfold Target.Link.commonRequests
        refine List.mem_filterMap.2 ⟨e, List.mem_filter.2 ⟨he, by simp [hn]⟩, ?_⟩
        obtain ⟨_, c⟩ := e
        dsimp only at hc ⊢
        rw [hc]
      rw [hrq] at this; cases this
    · cases hr

end At

/-! ### `CommEnv` at `srcAt` -/

section CommEnvAt
variable {units : List (Opts × Ast.Program)} {foreign : List Target.Link.Component} {os : List Opts}
  {lcs : List Lc.Unit} {O : Nat → List Rules.Rule × Bool} {objs : List Obj}

/-- The link's premise that a name has at most one strong contribution
(`ForeignFor.oneStrong`'s shape). -/
def OneStrong (units : List (Opts × Ast.Program)) (foreign : List Target.Link.Component) : Prop :=
  ∀ n, ((Main.inputContributions units foreign).filter fun x => x.2.name == n && x.2.form == .strong).length ≤ 1

theorem globContrib_common {P : Ast.Program} {g : GlobalVar} (h : g.isCommonDef = true) :
    ∃ sz a, (globContrib P g).form = .common sz a := by
  simp [globContrib, h]

/-- A common lowers to a common symbol only from a common definition. -/
theorem commonDef_of_isComm {T : Target} {cs : Array Composite} {es : Array EnumInfo} {g : GlobalVar} {y : Lc.Global}
    (h : Lower.global T cs es g = .ok y) (hc : isComm y = true) : g.isCommonDef = true := by
  rw [← global_common h]
  simp only [isComm, Bool.and_eq_true] at hc
  exact hc.1.1

/-- A name with a common of ours and a foreign regular non-weak
definition, under `OneStrong`: the foreign row is the name's one strong
contribution, so the name is overridden, and `srcAt` defines no object
of it (a strong definition of ours would be a second strong
contribution). -/
theorem objDefs_nil_at (hos : OneStrong units foreign) {u' : Nat} {P' : Ast.Program}
    (hP' : (units.map (·.2))[u']? = some P') {g0 : GlobalVar} (hg0 : g0 ∈ P'.globals.toList)
    (hc0 : g0.isCommonDef = true) {c : Target.Link.Component} (hcf : c ∈ foreign) {d : Target.Link.SymDef}
    (hd : d ∈ c.defs) (hdn : d.name = g0.symbol) (hdr : d.form = .regular) (hdw : d.weak = false) :
    g0.symbol ∈ Main.overriddenCommons units foreign ∧
      (Main.srcAt Target.x86_64_linux units foreign).objDefs ⟨none, g0.symbol⟩ = [] := by
  have hS := linkRw_srcAt units foreign
  obtain ⟨xid, hxid, hm⟩ := mem_contrib_foreign (units := units) hcf hd
  have hres := resolution_strong (hos g0.symbol) hm hdn (strong_of_regular hdr hdw)
  have hov : g0.symbol ∈ Main.overriddenCommons units foreign :=
    mem_overridden.2 ⟨mem_commonNames hP' hg0 hc0, by rw [hres]; simpa using hxid⟩
  refine ⟨hov, List.eq_nil_iff_forall_not_mem.2 fun z hz => ?_⟩
  obtain ⟨hz, hst⟩ := C.Linked.mem_objDefs hz
  obtain ⟨u1, g1'⟩ := z
  obtain ⟨P1, g1, hP1, hg1, rfl, hs1⟩ := hS.objDecls_inv hz
  obtain ⟨hlk1, hn1⟩ := symOf_none hs1
  cases hc1 : g1.isCommonDef
  · rw [hS.rw.status_ne hst] at hst
    obtain ⟨o1, hP1o⟩ := get_units hP1
    obtain ⟨xid1, hx1, hm1⟩ := mem_contrib_glob (foreign := foreign) hP1o hg1 hlk1 hst
    have e := eq_of_length_le_one (hos g0.symbol)
      (List.mem_filter.2 ⟨hm1, by simp [globContrib, hn1, hc1]⟩)
      (List.mem_filter.2 ⟨hm, by simp [Target.Link.SymDef.contribution, hdn, hdr, hdw]⟩)
    have := congrArg (·.1.comp) e
    simp only at this
    have := lt_of_get hP1
    omega
  · exact hst (srcAtRw_decl hc1 (hn1 ▸ hov))

/-- **`CommEnv.env` at `srcAt`.** -/
theorem commEnv_env_at (hl : (units.map (·.2)).mapM lower = .ok lcs) (hos : OneStrong units foreign)
    (tags : List String) :
    ∀ (u : Nat) (un : Mx.Unit) (x : Lc.Global), ((Select.selUnits O (middles os lcs)).map prepare)[u]? = some un →
      x ∈ un.globals → x.name.internal = false →
      (∃ (u' : Nat) (un' : Mx.Unit) (y : Lc.Global), ((Select.selUnits O (middles os lcs)).map prepare)[u']? = some un' ∧
        y ∈ un'.globals ∧ isComm y = true ∧ y.name.name = x.name.name) →
      (∃ c ∈ foreign, ∃ d ∈ c.defs, d.name = x.name.name ∧ d.form = .regular ∧ d.weak = false) →
      (x.name.name, x.size, x.align) ∈
        (VerifiedCC.Target.Open.ifaceOf (Main.srcAt Target.x86_64_linux units foreign) tags).objs := by
  intro u un x hu hx hint ⟨u', un', y, hu', hy, hc, hyn⟩ ⟨c, hcf, d, hd, hdn, hdr, hdw⟩
  have hS := linkRw_srcAt units foreign
  obtain ⟨P, U, hP, hU, hlow, rfl⟩ := unit_of hl hu
  obtain ⟨P', U', hP', hU', hlow', rfl⟩ := unit_of hl hu'
  rcases global_of_mem (lower_ok hlow).2.2 (mem_globals_ms hx) with ⟨g, hg, hk, hgx⟩ | ⟨l, -, rfl⟩
  rotate_left
  · simp [Lower.strGlobal] at hint
  rcases global_of_mem (lower_ok hlow').2.2 (mem_globals_ms hy) with ⟨g0, hg0, -, hgy⟩ | ⟨l, -, rfl⟩
  rotate_left
  · simp [Lower.strGlobal, isComm] at hc
  obtain ⟨hn, hsz, hal, -⟩ := global_ok hgx
  obtain ⟨hn0, -, -, -⟩ := global_ok hgy
  have hc0 := commonDef_of_isComm hgy hc
  rw [hn] at hint hyn hdn ⊢
  rw [hn0] at hyn
  have hlk := refOf_internal.1 hint
  change g0.symbol = g.symbol at hyn
  change d.name = g.symbol at hdn
  obtain ⟨-, hnd⟩ := objDefs_nil_at hos hP' hg0 hc0 hcf hd (hdn.trans hyn.symm) hdr hdw
  rw [hyn] at hnd
  have hs : (Main.srcAt Target.x86_64_linux units foreign).syms.contains ⟨none, g.symbol⟩ = true := by
    have := hS.mem_syms_glob hP hg hk
    simp only [C.symOf, hlk] at this
    exact List.contains_iff_mem.2 this
  simp only [VerifiedCC.Target.Open.ifaceOf, VerifiedCC.Target.Open.objsOf, List.mem_filterMap, List.mem_flatMap]
  refine ⟨progRw (srcAtRw units foreign) P, by rw [hS.units]; exact List.mem_map_of_mem (List.mem_of_getElem? hP),
    srcAtRw units foreign g, by simp only [progRw, Array.toList_map]; exact List.mem_map_of_mem hg, ?_⟩
  rw [hS.rw.linkage, hS.rw.symbol, hS.rw.type, hS.rw.align, hlk, hnd, hs]
  show (if true = true then _ else none) = _
  simp only [↓reduceIte]
  show (C.objSize (Main.srcAt Target.x86_64_linux units foreign).target P.composites P.enums g.type.ty).map _ = _
  rw [hS.target, hsz, hal]
  rfl

/-- **`CommEnv.storageAlign` at `srcAt`.** -/
theorem commEnv_storageAlign_at (hl : (units.map (·.2)).mapM lower = .ok lcs)
    (hwf : (Main.srcAt Target.x86_64_linux units foreign).WF)
    (he : (os.zip ((Select.selUnits O (middles os lcs)).map prepare)).mapM (fun p => emit p.1 p.2 place) = .ok objs)
    (hlen : os.length = ((Select.selUnits O (middles os lcs)).map prepare).length) :
    ∀ (u u' : Nat) (un un' : Mx.Unit) (x y : Lc.Global), ((Select.selUnits O (middles os lcs)).map prepare)[u]? = some un →
      ((Select.selUnits O (middles os lcs)).map prepare)[u']? = some un' →
      x ∈ un.globals → y ∈ un'.globals → isComm y = true → Cfg.symOfRef u x.name = Cfg.symOfRef u' y.name →
      (¬ ∃ c ∈ foreign, ∃ d ∈ c.defs, d.name = y.name.name ∧ d.form = .regular ∧ d.weak = false) →
      (∀ (u'' : Nat) (un'' : Mx.Unit) (y' : Lc.Global), ((Select.selUnits O (middles os lcs)).map prepare)[u'']? = some un'' →
        y' ∈ un''.globals → Cfg.symOfRef u'' y'.name = Cfg.symOfRef u' y.name → (stored y').isNone) →
      0 < x.align ∧ x.align ∣ y.align := by
  intro u u' un un' x y hu hu' hx hy hc hsym hnf hall
  have hS := linkRw_srcAt units foreign
  obtain ⟨items, hitems⟩ := Option.isSome_iff_exists.1 (by simp only [isComm, Bool.and_eq_true] at hc; exact hc.2)
  have hpos := (unitChecks_globals (unitChecks_of he hlen hu') y hy items hitems).1
  obtain ⟨P, U, hP, hU, hlow, rfl⟩ := unit_of hl hu
  obtain ⟨P', U', hP', hU', hlow', rfl⟩ := unit_of hl hu'
  rcases global_of_mem (lower_ok hlow').2.2 (mem_globals_ms hy) with ⟨g0, hg0, -, hgy⟩ | ⟨l, -, rfl⟩
  rotate_left
  · simp [Lower.strGlobal, isComm] at hc
  obtain ⟨hn0, -, hal0, -⟩ := global_ok hgy
  have hc0 := commonDef_of_isComm hgy hc
  have hext0 := ext_of_commonDef hc0
  have hsy : Cfg.symOfRef u' y.name = ⟨none, g0.symbol⟩ := by
    rw [hn0, cfg_symOfRef_refOf]; simp [C.symOf, hext0]
  rcases global_of_mem (lower_ok hlow).2.2 (mem_globals_ms hx) with ⟨g, hg, hk, hgx⟩ | ⟨l, -, rfl⟩
  rotate_left
  · rw [lit_symOfRef, hsy] at hsym; cases hsym
  obtain ⟨hn, -, hal, -⟩ := global_ok hgx
  rw [hn, cfg_symOfRef_refOf, hsy] at hsym
  obtain ⟨hlk, hsn⟩ := symOf_none hsym
  -- the name is not shadowed: a strong definition of ours would be stored
  have hns : g0.symbol ∉ (Main.srcOf Target.x86_64_linux units).shadowedCommons := by
    intro h
    obtain ⟨u2, P2, hP2, g2, hg2, hn2, hlk2, hst2, hc2⟩ := mem_shadowed h
    obtain ⟨U2, hU2, hlow2⟩ := lower_get_left hl hP2
    obtain ⟨y2, hy2, hgy2⟩ := mem_of_global (lower_ok hlow2).2.2 hg2 (kept_of_def hst2)
    obtain ⟨hn2', -, -, hini2⟩ := global_ok hgy2
    have := hall u2 _ y2 (ms_get_of hU2) (globals_ms_mem hy2)
      (by rw [hn2', cfg_symOfRef_refOf, hsy]; simp [C.symOf, hlk2, hn2])
    have hnc : isComm y2 = false := by simp [isComm, global_common hgy2, hc2]
    rw [stored_of_not_comm hnc] at this
    exact absurd (hini2.2 hst2) (by simpa using this)
  -- the name is not overridden: no foreign strong regular definition
  have hno : g0.symbol ∉ Main.overriddenCommons units foreign := by
    intro h
    obtain ⟨-, h⟩ := mem_overridden.1 h
    split at h
    · next xr hr =>
      have hlt := of_decide_eq_true h
      obtain ⟨o0, hP0⟩ := get_units hP'
      obtain ⟨xid0, -, hm0⟩ := mem_contrib_glob (foreign := foreign) hP0 hg0 hext0 (tentative_of_commonDef hc0)
      obtain ⟨sz, a, hca⟩ := globContrib_common (P := P') hc0
      obtain ⟨ct, hm, hcn, hcs⟩ := strong_of_resolution hm0 rfl hca hr
      rcases contrib_inv hm with ⟨hlt', -⟩ | ⟨-, c, hcf, d, hd, rfl⟩
      · omega
      · obtain ⟨hdr, hdw⟩ := regular_of_strong hcs
        refine hnf ⟨c, hcf, d, hd, ?_, hdr, hdw⟩
        rw [hn0]; exact hcn
    · cases h
  have hρ := srcAtRw_keep hns hno
  have hs := hS.mem_syms_glob hP' hg0 (kept_of_def (tentative_of_commonDef hc0))
  have h0 := hS.mem_objDecls hP' hg0
  have h1 := hS.mem_objDecls hP hg
  rw [hρ] at h0
  have hsym' : C.symOf u' g0.symbol g0.linkage = C.symOf u g.symbol g.linkage := by
    simp [C.symOf, hext0, hlk, hsn]
  rw [hsym'] at h0 hs
  obtain ⟨dd, hdd, hda⟩ := objDef_align hwf hs h0 (tentative_of_commonDef hc0)
  have hdv : (srcAtRw units foreign g).align ∣ dd.2.align := hwf.alignDef _ hs dd hdd _ h1
  rw [hS.rw.align, hda] at hdv
  rw [hal, hal0]
  rw [hal0] at hpos
  exact ⟨Nat.pos_of_dvd_of_pos hdv hpos, hdv⟩

/-- **`IfaceMx` at the source the link resolves** (`srcAt`). -/
theorem ifaceMx_at (hl : (units.map (·.2)).mapM lower = .ok lcs)
    (he : (os.zip ((Select.selUnits O (middles os lcs)).map prepare)).mapM (fun p => emit p.1 p.2 place) = .ok objs)
    (hlen : os.length = ((Select.selUnits O (middles os lcs)).map prepare).length)
    (hwf : (Main.srcAt Target.x86_64_linux units foreign).WF) (tags : List String) :
    IfaceMx os ((Select.selUnits O (middles os lcs)).map prepare)
      (VerifiedCC.Target.Open.ifaceOf (Main.srcAt Target.x86_64_linux units foreign) tags) :=
  ifaceMx_rw hl (linkRw_srcAt units foreign) he hlen hwf tags

/-- **`CommEnv` at the source the link resolves** (`srcAt`): from the
link's at most one strong contribution of each name (`OneStrong`) and
the resolved source's well-formedness. No fact that the intake refuses
commons is read. -/
theorem commEnv_at (hl : (units.map (·.2)).mapM lower = .ok lcs) (hos : OneStrong units foreign)
    (hwf : (Main.srcAt Target.x86_64_linux units foreign).WF)
    (he : (os.zip ((Select.selUnits O (middles os lcs)).map prepare)).mapM (fun p => emit p.1 p.2 place) = .ok objs)
    (hlen : os.length = ((Select.selUnits O (middles os lcs)).map prepare).length) (tags : List String) :
    Proof.Emit.CommEnv ((Select.selUnits O (middles os lcs)).map prepare) foreign
      (VerifiedCC.Target.Open.ifaceOf (Main.srcAt Target.x86_64_linux units foreign) tags) where
  env := commEnv_env_at hl hos tags
  storageAlign := commEnv_storageAlign_at hl hwf he hlen

end CommEnvAt

/-! ### A common `srcAt` keeps resolves to the commons' storage -/

section KeptCommon
variable {units : List (Opts × Ast.Program)} {foreign : List Target.Link.Component}

theorem mem_shadowed_of {u0 u2 : Nat} {P0 P2 : Ast.Program} (hP0 : (units.map (·.2))[u0]? = some P0)
    (hP2 : (units.map (·.2))[u2]? = some P2) {g0 g2 : GlobalVar} (hg0 : g0 ∈ P0.globals.toList)
    (hc0 : g0.isCommonDef = true) (hg2 : g2 ∈ P2.globals.toList) (hn : g2.symbol = g0.symbol)
    (hlk : g2.linkage = .external) (hst : g2.status ≠ .declaration) (hc2 : g2.isCommonDef = false) :
    g0.symbol ∈ (Main.srcOf Target.x86_64_linux units).shadowedCommons := by
  unfold C.Linked.shadowedCommons
  refine List.mem_eraseDups.2 (List.mem_filter.2 ⟨?_, ?_⟩)
  · exact List.mem_flatMap.2 ⟨P0, List.mem_of_getElem? hP0,
      List.mem_map.2 ⟨g0, List.mem_filter.2 ⟨hg0, hc0⟩, rfl⟩⟩
  · refine List.any_eq_true.2 ⟨P2, List.mem_of_getElem? hP2, ?_⟩
    rw [Array.any_eq_true']
    refine ⟨g2, Array.mem_toList_iff.1 hg2, ?_⟩
    have h3 : (g2.status != .declaration) = true := by
      revert hst; cases g2.status <;> intro h <;> first | rfl | exact absurd rfl h
    simp [hn, hlk, hc2, h3] <;> rfl

/-- **A common `srcAt` keeps resolves to the commons' storage**: a common
definition that `srcAt` defines, neither shadowed by a strong definition
of ours nor overridden by a foreign one, under `OneStrong` and the
resolved source's well-formedness (`WF.oneKind`: no function of the
name). -/
theorem commonStorage_at (hos : OneStrong units foreign) (hwf : (Main.srcAt Target.x86_64_linux units foreign).WF)
    {s : C.Sym} {x : Nat × GlobalVar} (hx : x ∈ (Main.srcAt Target.x86_64_linux units foreign).objDefs s)
    (hc : x.2.isCommonDef = true) :
    ∃ sz al, Target.Link.expectedResolution (Main.inputContributions units foreign) x.2.symbol =
      some (.commonStorage sz al) := by
  have hS := linkRw_srcAt units foreign
  obtain ⟨hx, hst⟩ := C.Linked.mem_objDefs hx
  obtain ⟨u, g'⟩ := x
  obtain ⟨P, g, hP, hg, rfl, hs⟩ := hS.objDecls_inv hx
  dsimp only at hc hst ⊢
  have hρ : srcAtRw units foreign g = g := by
    rcases hS.rw.keep g with e | ⟨-, hd, -⟩
    · exact e
    · exact absurd hd (tentative_of_commonDef hc)
  rw [hρ] at hc hst hx ⊢
  have hlk := ext_of_commonDef hc
  have hsym : C.symOf u g.symbol g.linkage = ⟨none, g.symbol⟩ := by simp [C.symOf, hlk]
  have hns : g.symbol ∉ (Main.srcOf Target.x86_64_linux units).shadowedCommons := by
    intro h
    have e : srcAtRw units foreign g = _ := congrArg (C.rewriteCommon (Main.overriddenCommons units foreign))
      (rewriteCommon_of_mem hc h)
    have := (entryRw_rewriteCommon (Main.overriddenCommons units foreign)).status_decl
      (g := { g with status := .declaration, common := false }) rfl
    rw [← e, hρ] at this
    exact hst (congrArg GlobalVar.status this)
  have hno : g.symbol ∉ Main.overriddenCommons units foreign := fun h => by
    have := srcAtRw_decl (units := units) (foreign := foreign) hc h
    rw [hρ] at this; exact hst this
  obtain ⟨o0, hP0⟩ := get_units hP
  obtain ⟨xid0, -, hm0⟩ := mem_contrib_glob (foreign := foreign) hP0 hg hlk hst
  obtain ⟨sz, a, hca⟩ := globContrib_common (P := P) hc
  have hm0f : (xid0, globContrib P g) ∈ (Main.inputContributions units foreign).filter (·.2.name == g.symbol) :=
    List.mem_filter.2 ⟨hm0, by simp [globContrib]⟩
  unfold Target.Link.expectedResolution
  simp only
  rw [strong_filter]
  split
  · next d c' h =>
    exfalso
    have hm : (d, c') ∈ (Main.inputContributions units foreign).filter
        fun x => x.2.name == g.symbol && x.2.form == .strong := by rw [h]; exact List.mem_singleton_self _
    obtain ⟨hm, hp⟩ := List.mem_filter.1 hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rcases contrib_inv hm with ⟨hlt, hsrc⟩ | ⟨hge, -⟩
    · obtain ⟨o2, P2, hu2, h2⟩ := source_strong hsrc hp.2
      have hP2 : (units.map (·.2))[d.comp]? = some P2 := by simp [List.getElem?_map, hu2]
      rcases h2 with ⟨g2, hg2, hlk2, hst2, hc2, hn2⟩ | ⟨f, hf, hlkf, -, hnf⟩
      · exact hns (mem_shadowed_of hP hP2 hg hc hg2 (hn2.trans hp.1) hlk2 hst2 hc2)
      · have hs' := hS.mem_syms_glob hP hg (kept_of_def hst)
        rw [hsym] at hs'
        have h1 := hS.mem_objDecls hP hg
        have h2 := hS.mem_funDecls hP2 hf
        rw [hsym] at h1
        have : C.symOf d.comp f.symbol f.linkage = ⟨none, g.symbol⟩ := by
          simp [C.symOf, hlkf, hnf, hp.1]
        rw [this] at h2
        rcases hwf.oneKind _ hs' with h0 | h0
        · rw [h0] at h1; cases h1
        · rw [h0] at h2; cases h2
    · have hr : Target.Link.expectedResolution (Main.inputContributions units foreign) g.symbol = some (.regular d) := by
        unfold Target.Link.expectedResolution; simp only; rw [strong_filter, h]
      exact hno (mem_overridden.2 ⟨mem_commonNames hP hg hc, by rw [hr]; simpa using hge⟩)
  · next a1 a2 rest h =>
    exfalso
    have := hos g.symbol
    rw [h] at this
    simp at this
  · split
    · next hrq =>
      exfalso
      have : (sz, a) ∈ Target.Link.commonRequests ((Main.inputContributions units foreign).filter (·.2.name == g.symbol)) := by
        unfold Target.Link.commonRequests
        refine List.mem_filterMap.2 ⟨_, hm0f, ?_⟩
        dsimp only
        rw [hca]
      rw [hrq] at this; cases this
    · exact ⟨_, _, rfl⟩

end KeptCommon

/-! ### Without foreign components: `srcJ` -/

section Nil
variable {units : List (Opts × Ast.Program)}

theorem mem_of_resolution {cs : List (Target.Link.InputDefId × Target.Link.Contribution)} {n : String}
    {x : Target.Link.InputDefId} (hr : Target.Link.expectedResolution cs n = some (.regular x)) :
    ∃ c, (x, c) ∈ cs := by
  unfold Target.Link.expectedResolution at hr
  simp only at hr
  split at hr
  · next d c' h =>
    cases hr
    have hm : (x, c') ∈ (cs.filter (·.2.name == n)).filter (·.2.form == .strong) := by
      rw [h]; exact List.mem_singleton_self _
    exact ⟨c', (List.mem_filter.1 (List.mem_filter.1 hm).1).1⟩
  · cases hr
  · split at hr
    · cases hh : (cs.filter (·.2.name == n)).head? with
      | none => rw [hh] at hr; cases hr
      | some e =>
        rw [hh] at hr
        cases hr
        exact ⟨e.2, (List.mem_filter.1 (List.mem_of_mem_head? hh)).1⟩
    · cases hr

/-- No foreign component overrides a common. -/
theorem overridden_nil : Main.overriddenCommons units [] = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro n h
  obtain ⟨-, h⟩ := mem_overridden.1 h
  split at h
  · next x hr =>
    obtain ⟨c, hc⟩ := mem_of_resolution hr
    rcases contrib_inv hc with ⟨hlt, -⟩ | ⟨-, c', hc', -⟩
    · exact absurd (of_decide_eq_true h) (by omega)
    · cases hc'
  · cases h

theorem rewriteCommons_nil (L : C.Linked) : L.rewriteCommons [] = L := by
  unfold C.Linked.rewriteCommons
  have hu : L.units.map (fun P => { P with globals := P.globals.map (C.rewriteCommon []) }) = L.units := by
    refine (List.map_congr_left fun P _ => ?_).trans (List.map_id _)
    have : C.rewriteCommon [] = id := funext fun g => rewriteCommon_of_not_mem (List.not_mem_nil)
    simp [this]
  have hr : (fun u => L.retained u ++ ((L.units[u]?).map (C.commonsOf [])).getD []) = L.retained := by
    funext u
    cases L.units[u]? with
    | none => simp
    | some P => simp [C.commonsOf]
  rw [hu, hr]

/-- **`srcAt` without foreign components is `srcJ`.** -/
theorem srcAt_nil (T : Target) : Main.srcAt T units [] = Main.srcJ T units := by
  unfold Main.srcAt C.Linked.overrideCommons
  rw [overridden_nil, rewriteCommons_nil]

/-- **`srcJ` is the units as elaborated, rewritten**: each shadowed common a
declaration. -/
theorem linkRw_srcJ (units : List (Opts × Ast.Program)) :
    LinkRw (units.map (·.2)) (Main.srcJ Target.x86_64_linux units)
      (C.rewriteCommon (Main.srcOf Target.x86_64_linux units).shadowedCommons) := by
  have h := linkRw_srcAt units []
  rw [srcAt_nil] at h
  have e : srcAtRw units [] = C.rewriteCommon (Main.srcOf Target.x86_64_linux units).shadowedCommons := by
    funext g
    simp only [srcAtRw, Function.comp_apply, overridden_nil]
    exact rewriteCommon_of_not_mem List.not_mem_nil
  rwa [e] at h

end Nil

end VerifiedCC.Proof.Iface
