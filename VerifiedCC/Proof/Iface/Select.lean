/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Iface.Lower
import VerifiedCC.Proof.Opt.Post
import VerifiedCC.Proof.Destruct.Prepare
import VerifiedCC.Proof.Select.Syms

/-!
# What the middle end, the passes and x86-64 selection keep of the units' interface

The facts `IfaceMx` (`Proof/Iface/Mx.lean`) needs of the middle end with
the passes (`middleAt`, through the headers it keeps), x86-64 selection
and register allocation: they keep the globals, the declarations and the
functions' names, signatures and parameters' widths (`select_middleAt`,
`unit_select_middleAt`, `selFunc_post`, `funcA_post`). The lowering's
facts are in `Proof/Iface/Lower.lean`, which names no back end; this part
was split out of it (milestone 13, R0; docs/design/AARCH64.md).

Owner: lane A.
-/

-- The chain is generic in the schedule: no proof here may unfold it.
attribute [local irreducible] VerifiedCC.Compile.Opt.schedule

namespace VerifiedCC.Proof.Iface

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower VerifiedCC.Backend.X64

/-! ### The middle end, the passes and selection -/

/-- The selected middle-end output of a unit after the passes at options
`o`, for any optional rules `opt` and compare-and-branch mode `cb`: its globals and declarations, and the
selection of each of its functions after the passes (`postFunc`). -/
theorem select_middleAt {opt : List Rules.Rule} {cb : Bool} (o : Opts) (U : Lc.Unit) :
    (selectWith opt cb (middleAt o U)).globals = U.globals ∧ (selectWith opt cb (middleAt o U)).decls = U.decls ∧
      (selectWith opt cb (middleAt o U)).funcs = U.funcs.map fun f => Select.selFunc opt cb (postFunc o U f) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [selectWith, middleAt_unit, List.map_map, Function.comp_def]

theorem selFunc_post {opt : List Rules.Rule} {cb : Bool} (o : Opts) (U : Lc.Unit) (f : Lc.Func) :
    (Select.selFunc opt cb (postFunc o U f)).name = f.name ∧ (Select.selFunc opt cb (postFunc o U f)).sig = f.sig ∧
      (Select.selFunc opt cb (postFunc o U f)).params = Select.pparams f.paramTys 0 := by
  simp [Select.selFunc]

/-- The allocated selection of a unit's middle-end output after the
passes at options `o`, for any optional rules `opt` and mode `cb`: its
globals and declarations, and the allocation of the selection of each of its
functions after the passes (`prepare`: allocation renames registers and
destruction turns block parameters into moves, neither touches names or
signatures). -/
theorem unit_select_middleAt {opt : List Rules.Rule} {cb : Bool} (o : Opts) (U : Lc.Unit) :
    (prepare (selectWith opt cb (middleAt o U))).globals = U.globals ∧
      (prepare (selectWith opt cb (middleAt o U))).decls = U.decls ∧
      (prepare (selectWith opt cb (middleAt o U))).funcs =
        U.funcs.map fun f => prepareFunc (Select.selFunc opt cb (postFunc o U f)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [prepare, selectWith, middleAt_unit, List.map_map, Function.comp_def]

theorem funcA_post {opt : List Rules.Rule} {cb : Bool} (o : Opts) (U : Lc.Unit) (f : Lc.Func) :
    (prepareFunc (Select.selFunc opt cb (postFunc o U f))).name = f.name ∧
      (prepareFunc (Select.selFunc opt cb (postFunc o U f))).sig = f.sig ∧
      (prepareFunc (Select.selFunc opt cb (postFunc o U f))).params.map (·.1) = f.paramTys.map Mx.width := by
  refine ⟨(selFunc_post (opt := opt) (cb := cb) o U f).1, (selFunc_post (opt := opt) (cb := cb) o U f).2.1, ?_⟩
  rw [Destruct.prepareFunc_params_fst, (selFunc_post (opt := opt) (cb := cb) o U f).2.2, Select.pparams_fst]

theorem mem_decls_ms {opt : List Rules.Rule} {cb : Bool} {o : Opts} {U : Lc.Unit} {d : Lc.FuncDecl}
    (h : d ∈ (prepare (selectWith opt cb (middleAt o U))).decls) : d ∈ U.decls := by
  rwa [(unit_select_middleAt o U).2.1] at h

theorem mem_globals_ms {opt : List Rules.Rule} {cb : Bool} {o : Opts} {U : Lc.Unit} {y : Lc.Global}
    (h : y ∈ (prepare (selectWith opt cb (middleAt o U))).globals) : y ∈ U.globals := by
  rwa [(unit_select_middleAt o U).1] at h

theorem globals_ms_mem {opt : List Rules.Rule} {cb : Bool} {o : Opts} {U : Lc.Unit} {y : Lc.Global}
    (h : y ∈ U.globals) : y ∈ (prepare (selectWith opt cb (middleAt o U))).globals := by
  rwa [(unit_select_middleAt o U).1]

/-- Unit `u` of the allocated selected units after the passes, unit `u`
selected with the optional rules and compare-and-branch mode `O u`. -/
theorem ms_get {O : Nat → List Rules.Rule × Bool} {os : List Opts} {lcs : List Lc.Unit} {u : Nat} {un : Mx.Unit}
    (h : ((Select.selUnits O (middles os lcs)).map prepare)[u]? = some un) :
    ∃ U, lcs[u]? = some U ∧ un = prepare (selectWith (O u).1 (O u).2 (middleAt (optsAt os u) U)) := by
  simp only [Select.selUnits, List.getElem?_map, List.getElem?_mapIdx, Option.map_eq_some_iff] at h
  obtain ⟨m, ⟨g, hg, rfl⟩, rfl⟩ := h
  obtain ⟨U, hU, rfl⟩ := middles_get_inv hg
  exact ⟨U, hU, rfl⟩

theorem ms_get_of {O : Nat → List Rules.Rule × Bool} {os : List Opts} {lcs : List Lc.Unit} {u : Nat} {U : Lc.Unit}
    (h : lcs[u]? = some U) :
    ((Select.selUnits O (middles os lcs)).map prepare)[u]? = some (prepare (selectWith (O u).1 (O u).2 (middleAt (optsAt os u) U))) := by
  simp [Select.selUnits, List.getElem?_map, middles_get h]

end VerifiedCC.Proof.Iface
