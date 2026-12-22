/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.Start

/-!
# The startup blocks' sizes are the lowered symbols' (`startSize`)

The startup block of a symbol of the linked source (`C.InitBlock`) has
the size the units after the passes (`middles`, whose globals,
declarations and function headers are the lowered units') give the symbol
(`Bridge.symsOf`): a function's block has size 1, and the symbol is a
function the units define (`Lower.unit`'s `funcs`) or a used declaration
(its `decls`, which keep every used declaration: `Typed.usedDeclsOk`);
an object's block has its type's size, which every lowered declaration
or definition of it has (`Lower.global`; an object the environment
defines has the size of every declaration of it with one, and `Typed`
gives a used one a positive size). A used declaration with no size is
of an array of unknown length (issue #1207), and its block's size is a
layout extent (`Bridge.FlatLayout.ext`, `Bridge.FlatLayout.syms`).
-/

-- The chain is generic in the schedule: no proof here may unfold it.
attribute [local irreducible] VerifiedCC.Compile.Opt.schedule

namespace VerifiedCC.Main

variable {prof : VerifiedCC.Target.Link.Profile}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.Lower (lower_ok unit_funcs unit_decls func_name srcL Profiles)
open VerifiedCC.Proof.Iface (lower_get_left kept mem_of_global global_ok funcsOf_mem_left cfg_symOfRef_refOf
  mem_objDecls objDecls_inv mem_funDecls funDecls_inv funDefs_inv objDefs_mem kept_of_def)

section
variable {ps : List Ast.Program} [Profiles ps] {lcs : List Lc.Unit} {os : List Opts}

/-- A function type with a signature of the slice has a lowered signature. -/
theorem sigOf?_of_sliceSig {f : FunType} (h : Frontend.Typed.sliceSig f true = true) :
    (sigOf? Target.x86_64_linux f true).isSome = true := by
  obtain ⟨r, ps, v, pr⟩ := f
  obtain ⟨sig, hs⟩ := Proof.Lower.sigOf?_okAt (f := .mk r ps false true) (fl := true) (by
    simpa [Frontend.Typed.funTypeOk, Frontend.Typed.sliceSig, FunType.prototyped, FunType.params, FunType.ret,
      FunType.variadic] using h)
  exact Option.isSome_iff_exists.2 ⟨sig, hs⟩

theorem syms_eq (hl : ps.mapM lower = .ok lcs) : IR.Cfg.syms (middles os lcs) = (srcL ps).statics :=
  (syms_middles os lcs).trans <| (syms_middle lcs).trans ((Linearise.syms_linearise lcs).trans (Proof.Lower.lower_syms hl))

theorem gs_get {u : Nat} {U : Lc.Unit} (hU : lcs[u]? = some U) : (middles os lcs)[u]? = some (middleAt (optsAt os u) U) :=
  middles_get hU

omit [Profiles ps] in
/-- A kept object of a unit, a definition or of positive size, is a
lowered global of its symbol, of its type's size. -/
theorem global_symsOf (hl : ps.mapM lower = .ok lcs) {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P)
    {g : GlobalVar} (hg : g ∈ P.globals.toList) (hk : kept P g = true) {n : Nat}
    (hn : C.objSize Target.x86_64_linux P.composites g.type.ty = some n) (hp : g.status ≠ .declaration ∨ 0 < n) :
    (C.symOf u g.symbol g.linkage, n) ∈ Bridge.symsOf (middles os lcs) := by
  obtain ⟨U, hU, hlow⟩ := lower_get_left hl hP
  obtain ⟨y, hy, hgy⟩ := mem_of_global (lower_ok hlow).2.2 hg hk
  obtain ⟨hname, -, -, hini⟩ := global_ok hgy
  have hsz := Proof.Iface.global_size hgy (by rw [hn]; rfl)
  rw [hn] at hsz; cases hsz
  have := Bridge.global_mem_symsOf (gs := middles os lcs) (gs_get hU) (y := y) ((middleAt_globals _ U).symm ▸ hy)
    (hp.imp hini.2 id)
  rwa [hname, cfg_symOfRef_refOf] at this

omit [Profiles ps] in
/-- A literal's global (`Lower.strGlobal`) is one of its unit's lowering. -/
theorem lit_global (hl : ps.mapM lower = .ok lcs) {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P)
    {d : StringData} (hd : d ∈ P.strings.toList) :
    ∃ U, lcs[u]? = some U ∧ lower P = .ok U ∧ Lower.strGlobal Target.x86_64_linux d ∈ U.globals := by
  obtain ⟨U, hU, hlow⟩ := lower_get_left hl hP
  obtain ⟨gs, -, hgs⟩ := Proof.Iface.unit_globals (lower_ok hlow).2.2
  exact ⟨U, hU, hlow, by rw [hgs]; exact List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩)⟩

omit [Profiles ps] in
/-- A string literal of the linked units is a lowered global of its
symbol, of its code units' size. -/
theorem lit_symsOf (hl : ps.mapM lower = .ok lcs) {L : C.Linked} (hu : L.units = ps) {x : Nat × StringData}
    (hx : x ∈ L.strs) :
    ((⟨some x.1, x.2.symbol⟩ : C.Sym), x.2.units.size * C.unitSize Target.x86_64_linux x.2.elem) ∈
      Bridge.symsOf (middles os lcs) := by
  obtain ⟨P, hP, hd⟩ := Proof.Lower.strs_mem hx
  rw [hu] at hP
  obtain ⟨U, hU, -, hy⟩ := lit_global hl hP hd
  exact Bridge.global_mem_symsOf (gs := middles os lcs) (gs_get hU) ((middleAt_globals _ U).symm ▸ hy) (.inl rfl)

omit [Profiles ps] in
/-- A defined function of a unit is a lowered function of its symbol. -/
theorem func_symsOf (hl : ps.mapM lower = .ok lcs) {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P)
    {f : FunctionDecl} (hf : f ∈ P.functions.toList) {b : FunctionBody} (hb : f.body = some b) :
    (C.symOf u f.symbol f.linkage, 1) ∈ Bridge.symsOf (middles os lcs) := by
  obtain ⟨U, hU, hlow⟩ := lower_get_left hl hP
  obtain ⟨fn, hfn, hfb⟩ := funcsOf_mem_left (unit_funcs (lower_ok hlow).2.2) f hf b hb
  unfold Bridge.symsOf
  refine List.mem_flatMap.2 ⟨(middleAt (optsAt os u) U, u), List.mk_mem_zipIdx_iff_getElem?.2 (gs_get hU), ?_⟩
  simp only [Bridge.unitSymSizes, List.mem_append, List.mem_map]
  refine .inr ⟨postFunc (optsAt os u) U fn, by rw [middleAt_unit]; exact List.mem_map_of_mem hfn, ?_⟩
  simp only [postFunc_name, func_name hfb, cfg_symOfRef_refOf]

omit [Profiles ps] in
/-- A used declaration of a `Typed` unit is a lowered declaration of its symbol. -/
theorem decl_symsOf (hl : ps.mapM lower = .ok lcs) {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P)
    {f : FunctionDecl} (hf : f ∈ P.functions.toList) (hb : f.body = none)
    (hu : (C.usedSyms P).contains f.symbol = true) :
    (C.symOf u f.symbol f.linkage, 1) ∈ Bridge.symsOf (middles os lcs) := by
  obtain ⟨U, hU, hlow⟩ := lower_get_left hl hP
  obtain ⟨-, ht, hunit⟩ := lower_ok hlow
  have hok : Frontend.Typed.usedDeclsOk P true = true := by
    exact ht.usedDecls
  have hft : Frontend.Typed.sliceSig f.type true = true := by
    have := List.all_eq_true.1 hok f hf
    simp only [hb, Option.isSome_none, hu, Bool.not_true, Bool.false_or] at this
    exact this
  obtain ⟨sig, hsig⟩ := Option.isSome_iff_exists.1 (sigOf?_of_sliceSig hft)
  have hd : ({ name := refOf f.symbol f.linkage, sig, variadic := f.type.variadic } : Lc.FuncDecl) ∈ U.decls := by
    rw [unit_decls hunit, List.mem_filterMap]
    exact ⟨f, hf, by simp [hb, List.contains_iff_mem.1 hu, hsig]⟩
  unfold Bridge.symsOf
  refine List.mem_flatMap.2 ⟨(middleAt (optsAt os u) U, u), List.mk_mem_zipIdx_iff_getElem?.2 (gs_get hU), ?_⟩
  simp only [Bridge.unitSymSizes, List.mem_append, List.mem_map]
  refine .inl (.inr ⟨_, (middleAt_decls _ U).symm ▸ hd, ?_⟩)
  simp only [cfg_symOfRef_refOf]

/-- Where a symbol of the linked source comes from: a kept object, or a
defined or used function, of some unit. -/
theorem sym_source {s : C.Sym} (hs : s ∈ (srcL ps).syms) :
    ∃ u P, ps[u]? = some P ∧
      ((∃ g ∈ P.globals.toList, kept P g = true ∧ C.symOf u g.symbol g.linkage = s) ∨
        (∃ f ∈ P.functions.toList, (f.body.isSome || (C.usedSyms P).contains f.symbol) = true ∧
          C.symOf u f.symbol f.linkage = s)) := by
  unfold C.Linked.syms at hs
  rw [Proof.Progress.mem_dedup] at hs
  obtain ⟨⟨P, u⟩, hm, hs⟩ := List.mem_flatMap.1 hs
  refine ⟨u, P, List.mk_mem_zipIdx_iff_getElem?.1 hm, ?_⟩
  unfold C.unitSyms at hs
  rcases List.mem_append.1 hs with hs | hs
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hs
    obtain ⟨hg, hk⟩ := List.mem_filter.1 hg
    exact .inl ⟨g, hg, hk, rfl⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs
    obtain ⟨hf, hk⟩ := List.mem_filter.1 hf
    exact .inr ⟨f, hf, hk, rfl⟩

/-- A function declaration of a symbol with a body is one of its definitions. -/
theorem mem_funDefs {s : C.Sym} {u : Nat} {f : FunctionDecl} {b : FunctionBody}
    (h : (u, f) ∈ (srcL ps).funDecls s) (hb : f.body = some b) : (u, f, b) ∈ (srcL ps).funDefs s := by
  unfold C.Linked.funDefs
  exact List.mem_filterMap.2 ⟨(u, f), h, by simp [hb]⟩

/-- **The size of a startup block**, for lowered `Typed` units that link
(`C.Linked.WF`): the symbol's size in the units after the passes, or,
for an object no unit defines whose used declaration has no size (an
array of unknown length, issue #1207), a layout extent of it
(`Bridge.FlatLayout.ext`), which `hext` gives. -/
theorem startSize_of (hl : ps.mapM lower = .ok lcs) (hwf : (srcL ps).WF) {FL : Bridge.FlatLayout} :
    ∀ s ∈ (srcL ps).syms, ∀ blk, C.InitBlock (srcL ps) s blk →
      ((srcL ps).objDefs s = [] → ∀ d ∈ (srcL ps).objDecls s, (srcL ps).DeclUsed d →
        C.objSize (srcL ps).target ((srcL ps).comps d.1) d.2.type.ty = none → (s, blk.size) ∈ FL.ext) →
      (s, blk.size) ∈ FL.syms (middles os lcs) := by
  intro s hs blk hib hext
  cases hib with
  | fnUnit hd _ _ hsize =>
    rw [hsize]
    obtain ⟨hfd, hb⟩ := funDefs_inv (hd ▸ List.mem_singleton_self _)
    obtain ⟨P, hP, hf, rfl⟩ := funDecls_inv hfd
    exact Bridge.FlatLayout.mem_syms_of (func_symsOf hl hP hf hb)
  | fnEnv hdecl hdefs _ _ hsize =>
    rw [hsize]
    refine Bridge.FlatLayout.mem_syms_of ?_
    obtain ⟨u, P, hP, ⟨g, hg, -, rfl⟩ | ⟨f, hf, hk, rfl⟩⟩ := sym_source hs
    · exfalso
      rcases hwf.oneKind _ hs with h | h
      · have := mem_objDecls hP hg; rw [h] at this; cases this
      · exact hdecl h
    · cases hb : f.body with
      | some b =>
        have := mem_funDefs (mem_funDecls hP hf) hb
        rw [hdefs] at this; cases this
      | none =>
        rw [hb] at hk
        simp only [Option.isSome_none, Bool.false_or] at hk
        exact decl_symsOf hl hP hf hb hk
  | objUnit hd hsz _ hsize =>
    rw [hsize]
    obtain ⟨hdecl, hst⟩ := objDefs_mem (hd ▸ List.mem_singleton_self _)
    obtain ⟨P, hP, hg, rfl⟩ := objDecls_inv hdecl
    rw [VerifiedCC.Proof.CStep.comps_of_unit (L := srcL ps) hP] at hsz
    exact Bridge.FlatLayout.mem_syms_of (global_symsOf hl hP hg (kept_of_def hst) hsz (.inl hst))
  | objEnv hmem hdefs hsizes =>
    obtain ⟨u, P, hP, ⟨g, hg, hk, rfl⟩ | ⟨f, hf, -, rfl⟩⟩ := sym_source hs
    · obtain ⟨U, -, hlow⟩ := lower_get_left hl hP
      have ht := (lower_ok hlow).2.1
      have hu : (srcL ps).DeclUsed (u, g) := by
        unfold kept at hk
        rcases Bool.or_eq_true_iff.1 hk with h | h
        · exact .inl (fun he => by rw [he] at h; exact absurd h (by decide))
        · exact .inr ⟨P, hP, List.contains_iff_mem.1 h⟩
      cases hes : C.objSize Target.x86_64_linux P.composites g.type.ty with
      | none =>
        -- An array of unknown length: the layout's extent.
        exact List.mem_append_right _ (hext hdefs _ (mem_objDecls hP hg) hu
          (by rw [VerifiedCC.Proof.CStep.comps_of_unit (L := srcL ps) hP]; exact hes))
      | some n =>
        -- Its used declaration has a size, positive, the block's, and is lowered.
        obtain ⟨n', hn, hpos⟩ := (Option.any_eq_true _ _).1
          (VerifiedCC.Frontend.TypedAt.globalSize_sized (fl := true) ht hg hk (by rw [hes]; rfl))
        rw [hsizes _ (mem_objDecls hP hg) n' (by rw [VerifiedCC.Proof.CStep.comps_of_unit (L := srcL ps) hP]; exact hn)]
        exact Bridge.FlatLayout.mem_syms_of (global_symsOf hl hP hg hk hn (.inr (by simpa using hpos)))
    · exfalso
      rcases hwf.oneKind _ hs with h | h
      · rw [h] at hmem; cases hmem
      · have := mem_funDecls hP hf; rw [h] at this; cases this

end

/-- **`startSize`**: under the premises of `bridge_init`, the startup
block of every symbol of the linked source has the symbol's size in the
layout (`Bridge.FlatLayout.syms`), given the layout extent of an object
whose used declaration has no size. -/
theorem startSize : ∀ (prof : VerifiedCC.Target.Link.Profile) (units : List (Opts × Ast.Program)) lcs objs bases foreign envRet L st s₀,
    StartPremises prof units lcs objs bases foreign envRet L st s₀ → ∀ {FL : Bridge.FlatLayout},
    ∀ s ∈ (srcOf .x86_64_linux units).syms, ∀ blk, C.InitBlock (srcOf .x86_64_linux units) s blk →
      ((srcOf .x86_64_linux units).objDefs s = [] → ∀ d ∈ (srcOf .x86_64_linux units).objDecls s,
        (srcOf .x86_64_linux units).DeclUsed d →
        C.objSize (srcOf .x86_64_linux units).target ((srcOf .x86_64_linux units).comps d.1) d.2.type.ty = none →
        (s, blk.size) ∈ FL.ext) →
      (s, blk.size) ∈ FL.syms (middles (units.map (·.1)) lcs) := by
  intro prof units lcs objs bases foreign envRet L st s₀ hP FL
  have hl : (units.map (·.2)).mapM lower = .ok lcs := by rw [List.mapM_map]; exact hP.1.1
  exact startSize_of hl hP.2.2.2.2.2.2.1

end VerifiedCC.Main
