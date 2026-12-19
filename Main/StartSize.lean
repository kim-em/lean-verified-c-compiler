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
gives every one a size).
-/

-- The chain is generic in the schedule: no proof here may unfold it.
attribute [local irreducible] VerifiedCC.Compile.Opt.schedule

namespace VerifiedCC.Main

variable {prof : VerifiedCC.Target.Link.Profile}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.Lower (lower_ok unit_funcs unit_decls func_name srcL Profiles)
open VerifiedCC.Proof.Iface (lower_get_left kept mem_of_global global_ok funcsOf_mem_left cfg_symOfRef_refOf
  mem_objDecls objDecls_inv mem_funDecls funDecls_inv funDefs_inv objDefs_iff kept_of_def)

section
variable {ps : List Ast.Program} [Profiles ps] {lcs : List Lc.Unit} {os : List Opts}

/-- A function type with a signature of the slice has a lowered signature. -/
theorem sigOf?_of_sliceSig {f : FunType} (h : Frontend.Typed.sliceSig f = true) :
    (sigOf? Target.x86_64_linux f).isSome = true := by
  simp only [Frontend.Typed.sliceSig, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨hps, hr⟩ := h
  have hmap : ∀ (qs : List QualType), (∀ q ∈ qs, (Frontend.Slice.QualType.slice? q).isSome = true) →
      ∃ l, qs.mapM (fun q => styOf? Target.x86_64_linux q.ty) = some l := by
    intro qs hqs
    induction qs with
    | nil => exact ⟨[], rfl⟩
    | cons q qs ih =>
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (hqs q List.mem_cons_self)
      obtain ⟨l, hl⟩ := ih (fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq'))
      exact ⟨_, by simp only [List.mapM_cons, Proof.Iface.styOf?_slice hτ, hl]; rfl⟩
  obtain ⟨l, hl⟩ := hmap f.params (fun q hq => Frontend.Typed.sigTyOk_slice (hps q hq))
  unfold sigOf?
  rw [hl]
  show (match f.ret.ty with
    | .void => some ({ params := l, ret := none, fnParams := fnMarks f.params } : Sig)
    | t => (styOf? Target.x86_64_linux t).bind fun r =>
      some { params := l, ret := some r, fnParams := fnMarks f.params, fnRet := isFnPtr t }).isSome = true
  rcases hr with hr | hr
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (Frontend.Typed.sigTyOk_slice hr)
    have hs := Proof.Iface.styOf?_slice hτ
    have hnv := Proof.Lower.slice_ne_void hτ
    split
    · rename_i he; exact absurd he hnv
    · simp [hs]
  · have hv := Proof.Lower.void_of_isVoidTy hr
    rw [hv]; rfl

theorem syms_eq (hl : ps.mapM lower = .ok lcs) : IR.Cfg.syms (middles os lcs) = (srcL ps).statics :=
  (syms_middles os lcs).trans <| (syms_middle lcs).trans ((Linearise.syms_linearise lcs).trans (Proof.Lower.lower_syms hl))

theorem gs_get {u : Nat} {U : Lc.Unit} (hU : lcs[u]? = some U) : (middles os lcs)[u]? = some (middleAt (optsAt os u) U) :=
  middles_get hU

omit [Profiles ps] in
/-- A kept object of a unit is a lowered global of its symbol, of its type's size. -/
theorem global_symsOf (hl : ps.mapM lower = .ok lcs) {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P)
    {g : GlobalVar} (hg : g ∈ P.globals.toList) (hk : kept P g = true) {n : Nat}
    (hn : C.objSize Target.x86_64_linux P.composites g.type.ty = some n) :
    (C.symOf u g.symbol g.linkage, n) ∈ Bridge.symsOf (middles os lcs) := by
  obtain ⟨U, hU, hlow⟩ := lower_get_left hl hP
  obtain ⟨y, hy, hgy⟩ := mem_of_global (lower_ok hlow).2.2 hg hk
  obtain ⟨hname, hsz, -, -⟩ := global_ok hgy
  rw [hn] at hsz; cases hsz
  have := Bridge.global_mem_symsOf (gs := middles os lcs) (gs_get hU) (y := y) ((middleAt_globals _ U).symm ▸ hy)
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
  exact Bridge.global_mem_symsOf (gs := middles os lcs) (gs_get hU) ((middleAt_globals _ U).symm ▸ hy)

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
  have hok : Frontend.Typed.usedDeclsOk P = true := by
    exact ht.usedDecls
  have hft : Frontend.Typed.sliceSig f.type = true := by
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
(`C.Linked.WF`). -/
theorem startSize_of (hl : ps.mapM lower = .ok lcs) (hwf : (srcL ps).WF) :
    ∀ s ∈ (srcL ps).syms, ∀ blk, C.InitBlock (srcL ps) s blk →
      (s, blk.size) ∈ Bridge.symsOf (middles os lcs) := by
  intro s hs blk hib
  cases hib with
  | fnUnit hd _ _ hsize =>
    rw [hsize]
    obtain ⟨hfd, hb⟩ := funDefs_inv (hd ▸ List.mem_singleton_self _)
    obtain ⟨P, hP, hf, rfl⟩ := funDecls_inv hfd
    exact func_symsOf hl hP hf hb
  | fnEnv hdecl hdefs _ _ hsize =>
    rw [hsize]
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
    obtain ⟨hdecl, hst⟩ := objDefs_iff.1 (hd ▸ List.mem_singleton_self _)
    obtain ⟨P, hP, hg, rfl⟩ := objDecls_inv hdecl
    rw [VerifiedCC.Proof.CStep.comps_of_unit (L := srcL ps) hP] at hsz
    exact global_symsOf hl hP hg (kept_of_def hst) hsz
  | objEnv hmem _ hsizes =>
    obtain ⟨u, P, hP, ⟨g, hg, hk, rfl⟩ | ⟨f, hf, -, rfl⟩⟩ := sym_source hs
    · obtain ⟨U, -, hlow⟩ := lower_get_left hl hP
      have ht := (lower_ok hlow).2.1
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1
        (Option.isSome_of_any (VerifiedCC.Frontend.TypedAt.globalSize (fl := false) ht g hg hk))
      rw [hsizes _ (mem_objDecls hP hg) n (by rw [VerifiedCC.Proof.CStep.comps_of_unit (L := srcL ps) hP]; exact hn)]
      exact global_symsOf hl hP hg hk hn
    · exfalso
      rcases hwf.oneKind _ hs with h | h
      · rw [h] at hmem; cases hmem
      · have := mem_funDecls hP hf; rw [h] at this; cases this

end

/-- **`startSize`**: under the premises of `bridge_init`, the startup
block of every symbol of the linked source has the symbol's size in the
units after the passes (`Bridge.symsOf`). -/
theorem startSize : ∀ (prof : VerifiedCC.Target.Link.Profile) (units : List (Opts × Ast.Program)) lcs objs bases foreign envRet L st s₀,
    StartPremises prof units lcs objs bases foreign envRet L st s₀ →
    ∀ s ∈ (srcOf .x86_64_linux units).syms, ∀ blk, C.InitBlock (srcOf .x86_64_linux units) s blk →
      (s, blk.size) ∈ Bridge.symsOf (middles (units.map (·.1)) lcs) := by
  intro prof units lcs objs bases foreign envRet L st s₀ hP
  have hl : (units.map (·.2)).mapM lower = .ok lcs := by rw [List.mapM_map]; exact hP.1.1
  exact startSize_of hl hP.2.2.2.2.2.2.1

end VerifiedCC.Main
