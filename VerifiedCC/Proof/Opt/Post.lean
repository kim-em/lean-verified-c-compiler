/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.Schedule
import VerifiedCC.Compile.Pipeline
import VerifiedCC.Proof.Emit.Correct
import VerifiedCC.Proof.Prune.Basic

/-!
# The middle end's output after the passes, through its headers

docs/design/OPT.md, section 2.1, F7, and *How a pass joins the chain*.
The pipeline passes `middleAt o lc`, the middle end's output `middle lc`
after the passes of `o`'s level and the prune, to selection. Every pass
of the schedule keeps the headers (`Pass.Correct.header`), and the prune
keeps all of a header but its dynamic slots, so `middleAt o lc` is
`middle lc` with each function `middleFunc f` replaced by
`postFunc o lc f`, of the same name, signature, slots, object tables and
parameters (`middleAt_unit`, `postFunc_name`, …). The composition (`Main/Compose.lean`) and the lemmas it uses are
stated for the units after the passes, `middles os lcs` (unit `u` at
its own options `os[u]`), through these lemmas, so no proof reads the
schedule: they hold for any schedule whose passes meet the contract.
-/

-- The chain is generic in the schedule: no proof here may unfold it.
attribute [local irreducible] VerifiedCC.Compile.Opt.schedule

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile VerifiedCC.Compile.Opt

/-- The function the passes `ps` make of function `f` of unit `g`: each
pass sees the unit its predecessors give. -/
def runFunc : List Pass → Cfg.Unit → Cfg.Func → Cfg.Func
  | [], _, f => f
  | P :: ps, g, f => runFunc ps (P.unit g) (P.func g f)

/-- The passes `ps` replace each function of a unit by `runFunc`'s, and
keep the rest of the unit. -/
theorem foldl_unit : ∀ (ps : List Pass) (g : Cfg.Unit),
    ps.foldl (fun g P => P.unit g) g = { g with funcs := g.funcs.map (runFunc ps g) }
  | [], g => by simp [runFunc]
  | P :: ps, g => by
    rw [List.foldl_cons, foldl_unit ps (P.unit g)]
    simp [Pass.unit, runFunc, List.map_map, Function.comp_def]

/-- Passes that meet the contract keep every function's header. -/
theorem header_runFunc : ∀ (ps : List Pass), (∀ P ∈ ps, P.Correct) → ∀ (g : Cfg.Unit) (f : Cfg.Func),
    Header (runFunc ps g f) = Header f
  | [], _, _, _ => rfl
  | P :: ps, h, g, f => by
    rw [runFunc, header_runFunc ps (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)), (h P List.mem_cons_self).header]

/-- **`Pre` after the middle end at options `o`** (`run_pre`,
`Prune.pre_prune`). -/
theorem pre_middleAt (o : Opts) {lc : Lc.Unit} (h : Pre (middle lc)) : Pre (middleAt o lc) :=
  Prune.pre_prune (run_pre o h)

/-- **The references after the middle end at options `o`** are among the
middle end's (`run_refs`, `Prune.refs_prune`): every reference of the
output is one of the input's (a pass or the prune may drop references,
not add them). -/
theorem refs_middleAt (o : Opts) {lc : Lc.Unit} {k : RefKey} (h : Refs (middleAt o lc) k) : Refs (middle lc) k :=
  run_refs o (Prune.refs_prune h)

/-! ### What the startup facts read: the headers -/

theorem genvOf_heads (gs : List Cfg.Unit) : Bridge.genvOf (gs.map unitHead) = Bridge.genvOf gs := by
  funext s; simp only [Bridge.genvOf, syms_heads]

theorem funcsOf_heads (gs : List Cfg.Unit) :
    Bridge.funcsOf (gs.map unitHead) = (Bridge.funcsOf gs).map fun p => (p.1, funcHead p.2) := by
  simp only [Bridge.funcsOf, List.zipIdx_map, List.flatMap_map, List.map_flatMap, List.map_map]
  congr 1; funext a
  simp [unitHead, Function.comp_def]

theorem findDef_heads (gs : List Cfg.Unit) (s : C.Sym) :
    Cfg.findDef (gs.map unitHead) s = (Cfg.findDef gs s).map fun p => (p.1, funcHead p.2) := by
  simp only [Cfg.findDef, funcsOf_heads, List.find?_map]; rfl

theorem funcIn_heads (gs : List Cfg.Unit) (u : Nat) (x : String) :
    Cfg.funcIn (gs.map unitHead) u x = (Cfg.funcIn gs u x).map funcHead := by
  simp only [Cfg.funcIn, List.getElem?_map]
  cases gs[u]? with
  | none => rfl
  | some g => simp only [Option.map_some, unitHead, List.find?_map]; rfl

theorem funKindOK_heads {gs : List Cfg.Unit} {s : C.Sym} {uo : Option Nat} {x : String}
    (h : Bridge.FunKindOK gs s uo x) : Bridge.FunKindOK (gs.map unitHead) s uo x := by
  cases uo with
  | some u =>
    obtain ⟨fn, h1, h2⟩ := h
    exact ⟨funcHead fn, by rw [findDef_heads, h1]; rfl, by rw [funcIn_heads, h2]; rfl⟩
  | none =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨by rw [findDef_heads, h1]; rfl, h2, h3⟩

end VerifiedCC.Proof.Opt

namespace VerifiedCC.Compile

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Proof.Opt

/-- **Function `f` of `lc` after the middle end at options `o`**: its
middle-end form `middleFunc f` after the passes of `o`'s level, pruned. -/
def postFunc (o : Opts) (lc : Lc.Unit) (f : Lc.Func) : Cfg.Func :=
  pruneFunc (runFunc (Opt.passesAt Opt.schedule o.optLevel) (middle lc) (middleFunc f))

theorem header_runFunc_middle (o : Opts) (lc : Lc.Unit) (f : Lc.Func) :
    Header (runFunc (Opt.passesAt Opt.schedule o.optLevel) (middle lc) (middleFunc f)) = Header (middleFunc f) :=
  header_runFunc _ (fun P hP => schedule_correct P (List.mem_filter.mp hP).1) _ _

@[simp] theorem postFunc_name (o : Opts) (lc : Lc.Unit) (f : Lc.Func) : (postFunc o lc f).name = f.name :=
  (Proof.Prune.pruneFunc_name _).trans ((congrArg (·.1) (header_runFunc_middle o lc f)).trans (middleFunc_name f))
@[simp] theorem postFunc_sig (o : Opts) (lc : Lc.Unit) (f : Lc.Func) : (postFunc o lc f).sig = f.sig :=
  (Proof.Prune.pruneFunc_sig _).trans ((congrArg (·.2.1) (header_runFunc_middle o lc f)).trans (middleFunc_sig f))
@[simp] theorem postFunc_slots (o : Opts) (lc : Lc.Unit) (f : Lc.Func) : (postFunc o lc f).slots = f.slots :=
  (Proof.Prune.pruneFunc_slots _).trans ((congrArg (·.2.2.1) (header_runFunc_middle o lc f)).trans (middleFunc_slots f))
@[simp] theorem postFunc_tables (o : Opts) (lc : Lc.Unit) (f : Lc.Func) : (postFunc o lc f).tables = f.tables :=
  (Proof.Prune.pruneFunc_tables _).trans ((congrArg (·.2.2.2.1) (header_runFunc_middle o lc f)).trans (middleFunc_tables f))
@[simp] theorem postFunc_params (o : Opts) (lc : Lc.Unit) (f : Lc.Func) : (postFunc o lc f).params = f.params :=
  (Proof.Prune.pruneFunc_params _).trans ((congrArg (·.2.2.2.2.2.1) (header_runFunc_middle o lc f)).trans (middleFunc_params f))
@[simp] theorem postFunc_resParam (o : Opts) (lc : Lc.Unit) (f : Lc.Func) : (postFunc o lc f).resParam = f.resParam :=
  (Proof.Prune.pruneFunc_resParam _).trans ((congrArg (·.2.2.2.2.2.2.1) (header_runFunc_middle o lc f)).trans (middleFunc_resParam f))
@[simp] theorem postFunc_paramTys (o : Opts) (lc : Lc.Unit) (f : Lc.Func) : (postFunc o lc f).paramTys = f.paramTys := by
  simp [Cfg.Func.paramTys, Lc.Func.paramTys]
@[simp] theorem postFunc_resBytes (o : Opts) (lc : Lc.Unit) (f : Lc.Func) : (postFunc o lc f).resBytes = f.resBytes :=
  (Proof.Prune.pruneFunc_resBytes _).trans ((congrArg (·.2.2.2.2.2.2.2.1) (header_runFunc_middle o lc f)).trans (middleFunc_resBytes f))
@[simp] theorem postFunc_va (o : Opts) (lc : Lc.Unit) (f : Lc.Func) : (postFunc o lc f).va = f.va :=
  (Proof.Prune.pruneFunc_va _).trans ((congrArg (·.2.2.2.2.2.2.2.2) (header_runFunc_middle o lc f)).trans (middleFunc_va f))

/-- **The middle end's output at options `o`**, as `middle_eq`: the
unit's fields, each function after the passes and the prune, and the
prune's import witnesses. -/
theorem middleAt_unit (o : Opts) (lc : Lc.Unit) :
    middleAt o lc =
      ({ target := lc.target, syms := lc.syms, strs := lc.strs, globals := lc.globals, decls := lc.decls,
          funcs := lc.funcs.map (postFunc o lc), visAttrs := lc.visAttrs,
          imports := (prune (Opt.run o (middle lc)).1).imports } : Cfg.Unit) := by
  unfold middleAt
  rw [prune_unit]
  unfold Opt.run
  rw [Opt.runPasses_fst, foldl_unit]
  have hf : (middle lc).funcs = lc.funcs.map middleFunc := by rw [middle_eq]
  have ht : (middle lc).target = lc.target := by rw [middle_eq]
  have hg : (middle lc).globals = lc.globals := by rw [middle_eq]
  have hd : (middle lc).decls = lc.decls := by rw [middle_eq]
  have hv : (middle lc).visAttrs = lc.visAttrs := by rw [middle_eq]
  rw [hf, List.map_map, List.map_map, ht, hg, hd, hv, middle_syms, middle_strs]
  rfl

theorem mem_middleAt_funcs {o : Opts} {lc : Lc.Unit} {F : Cfg.Func} :
    F ∈ (middleAt o lc).funcs ↔ ∃ fn ∈ lc.funcs, postFunc o lc fn = F := by
  rw [middleAt_unit]; exact List.mem_map

theorem mem_middleAt_of {o : Opts} {lc : Lc.Unit} {fn : Lc.Func} (h : fn ∈ lc.funcs) :
    postFunc o lc fn ∈ (middleAt o lc).funcs :=
  mem_middleAt_funcs.2 ⟨fn, h, rfl⟩

@[simp] theorem middleAt_globals (o : Opts) (lc : Lc.Unit) : (middleAt o lc).globals = lc.globals := by
  rw [middleAt_unit]
@[simp] theorem middleAt_decls (o : Opts) (lc : Lc.Unit) : (middleAt o lc).decls = lc.decls := by
  rw [middleAt_unit]
@[simp] theorem middleAt_syms (o : Opts) (lc : Lc.Unit) : (middleAt o lc).syms = lc.syms := by
  rw [middleAt_unit]
@[simp] theorem middleAt_strs (o : Opts) (lc : Lc.Unit) : (middleAt o lc).strs = lc.strs := by
  rw [middleAt_unit]
@[simp] theorem middleAt_target (o : Opts) (lc : Lc.Unit) : (middleAt o lc).target = lc.target := by
  rw [middleAt_unit]
@[simp] theorem middleAt_visAttrs (o : Opts) (lc : Lc.Unit) : (middleAt o lc).visAttrs = lc.visAttrs := by
  rw [middleAt_unit]

/-- The options of unit `u` of a link with options `os`: emission's
lookup, `Proof.Emit.optsOf` (the default past the end), so the two
cannot disagree. -/
abbrev optsAt (os : List Opts) (u : Nat) : Opts := Proof.Emit.optsOf os u

/-- **The middle end's units of a link after the passes**: unit `u` at
its own options. -/
def middles (os : List Opts) (lcs : List Lc.Unit) : List Cfg.Unit :=
  lcs.mapIdx fun u U => middleAt (optsAt os u) U

@[simp] theorem length_middles (os : List Opts) (lcs : List Lc.Unit) : (middles os lcs).length = lcs.length := by
  simp [middles]

theorem getElem?_middles (os : List Opts) (lcs : List Lc.Unit) (u : Nat) :
    (middles os lcs)[u]? = lcs[u]?.map (middleAt (optsAt os u)) := by
  simp [middles, List.getElem?_mapIdx]

theorem middles_get {os : List Opts} {lcs : List Lc.Unit} {u : Nat} {U : Lc.Unit} (h : lcs[u]? = some U) :
    (middles os lcs)[u]? = some (middleAt (optsAt os u) U) := by
  rw [getElem?_middles, h]; rfl

theorem middles_get_inv {os : List Opts} {lcs : List Lc.Unit} {u : Nat} {G : Cfg.Unit}
    (h : (middles os lcs)[u]? = some G) : ∃ U, lcs[u]? = some U ∧ G = middleAt (optsAt os u) U := by
  rw [getElem?_middles, Option.map_eq_some_iff] at h
  obtain ⟨U, hU, rfl⟩ := h
  exact ⟨U, hU, rfl⟩

theorem mem_middles {os : List Opts} {lcs : List Lc.Unit} {G : Cfg.Unit} (h : G ∈ middles os lcs) :
    ∃ u U, lcs[u]? = some U ∧ G = middleAt (optsAt os u) U := by
  obtain ⟨u, hu⟩ := List.getElem?_of_mem h
  obtain ⟨U, hU, rfl⟩ := middles_get_inv hu
  exact ⟨u, U, hU, rfl⟩

/-- The function `sym` of unit `u` after the passes. -/
theorem funcIn_middles_get {os : List Opts} {lcs : List Lc.Unit} {u : Nat} {U : Lc.Unit} (h : lcs[u]? = some U)
    (sym : String) :
    Cfg.funcIn (middles os lcs) u sym = (U.funcs.find? (·.name.name == sym)).map (postFunc (optsAt os u) U) := by
  simp only [Cfg.funcIn, middles_get h, middleAt_unit, List.find?_map]
  have : ((fun f : Cfg.Func => f.name.name == sym) ∘ postFunc (optsAt os u) U) = fun f => f.name.name == sym := by
    funext f; simp only [Function.comp_apply, postFunc_name]
  rw [this]

theorem zipIdx_middles (os : List Opts) (lcs : List Lc.Unit) :
    (middles os lcs).zipIdx = lcs.zipIdx.map fun p => (middleAt (optsAt os p.2) p.1, p.2) := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_zipIdx, getElem?_middles, List.getElem?_map, Option.map_map]
  cases lcs[i]? with
  | none => rfl
  | some U => simp [Nat.zero_add]

/-- The units' symbols (`Cfg.syms`) are the middle end's: the passes keep
each unit's symbol lists. -/
theorem syms_middles (os : List Opts) (lcs : List Lc.Unit) : Cfg.syms (middles os lcs) = Cfg.syms (lcs.map middle) := by
  simp only [Cfg.syms, zipIdx_middles, List.zipIdx_map, List.flatMap_map, middleAt_syms, middleAt_strs]
  simp [middle_eq]

theorem middles_cons (o : Opts) (os : List Opts) (lc : Lc.Unit) (lcs : List Lc.Unit) :
    middles (o :: os) (lc :: lcs) = middleAt o lc :: middles os lcs := by
  simp only [middles, List.mapIdx_cons]; rfl

theorem middles_nil (os : List Opts) : middles os [] = [] := rfl

/-- The units after the passes have the middle end's headers. -/
theorem heads_middles (os : List Opts) (lcs : List Lc.Unit) :
    (middles os lcs).map unitHead = (lcs.map middle).map unitHead := by
  apply List.ext_getElem?; intro i
  simp only [List.getElem?_map, getElem?_middles, Option.map_map]
  cases lcs[i]? with
  | none => rfl
  | some U =>
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq, unitHead, middleAt_unit, middle_eq,
      List.map_map]
    rw [List.map_congr_left (f := funcHead ∘ postFunc (optsAt os i) U) (g := funcHead ∘ middleFunc)
      fun f _ => (Proof.Prune.funcHead_pruneFunc _).trans (funcHead_eq (header_runFunc_middle _ U f))]

/-- The function definitions of the units after the passes, by unit and
name, are the middle end's. -/
theorem funcsOf_middles_name (os : List Opts) (lcs : List Lc.Unit) :
    (Bridge.funcsOf (middles os lcs)).map (fun p => (p.1, p.2.name)) =
      (Bridge.funcsOf (lcs.map middle)).map (fun p => (p.1, p.2.name)) := by
  have key : ∀ gs : List Cfg.Unit, (Bridge.funcsOf gs).map (fun p => (p.1, p.2.name)) =
      (Bridge.funcsOf (gs.map unitHead)).map (fun p => (p.1, p.2.name)) := by
    intro gs; rw [funcsOf_heads, List.map_map]; rfl
  rw [key, heads_middles, ← key]

/-- **`FuncSymsUnique` after the passes**, from the middle end's: the
passes keep the functions' names. -/
theorem funcSymsUnique_middles {os : List Opts} {lcs : List Lc.Unit} (h : Bridge.FuncSymsUnique (lcs.map middle)) :
    Bridge.FuncSymsUnique (middles os lcs) := by
  unfold Bridge.FuncSymsUnique at h ⊢
  have e := congrArg (List.map fun q : Nat × SymRef => Cfg.symOfRef q.1 q.2) (funcsOf_middles_name os lcs)
  simp only [List.map_map, Function.comp_def] at e
  rw [e]; exact h

/-- The passes' input for the units of a link: unit `u`'s middle-end
output with its options, for `Opt.run_refines`. -/
def passInputs (os : List Opts) (lcs : List Lc.Unit) : List (Opts × Cfg.Unit) :=
  lcs.mapIdx fun u U => (optsAt os u, middle U)

theorem passInputs_snd (os : List Opts) (lcs : List Lc.Unit) : (passInputs os lcs).map (·.2) = lcs.map middle := by
  apply List.ext_getElem?; intro i; simp [passInputs, List.getElem?_mapIdx]; rfl

theorem passInputs_run (os : List Opts) (lcs : List Lc.Unit) :
    ((passInputs os lcs).map (fun p => (Opt.run p.1 p.2).1)).map prune = middles os lcs := by
  apply List.ext_getElem?; intro i; simp [passInputs, middles, List.getElem?_mapIdx, middleAt]; rfl

theorem mem_passInputs {os : List Opts} {lcs : List Lc.Unit} {p : Opts × Cfg.Unit} (h : p ∈ passInputs os lcs) :
    ∃ u U, lcs[u]? = some U ∧ p = (optsAt os u, middle U) := by
  simp only [passInputs, List.mem_mapIdx] at h
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u, lcs[u], List.getElem?_eq_getElem hu, rfl⟩

end VerifiedCC.Compile
