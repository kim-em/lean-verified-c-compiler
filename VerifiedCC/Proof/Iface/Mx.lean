/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Iface.Lower
import VerifiedCC.Proof.Emit.EmitChecks
import VerifiedCC.Proof.Lower.SliceRefs
import VerifiedCC.C.ObjDefs

/-!
# The interface against the selected units (`IfaceMx`)

**`ifaceMx`**: for C units `ps` that lower to `lcs`, whose selected
units after the passes (`middles`), allocated and destructed (`prepare`, as the
back end emits them)
emit (with options `os`), and that link (`C.Linked.WF`),
`Proof.Emit.IfaceMx` holds of the allocated units and
the C units' interface `Open.ifaceOf` (with the options' unit tags). The
chain's `iface_lower` (`Main/Compose.lean`) is this theorem.

* `extDecl`: a declaration of a lowered unit is a used declaration of
  external linkage of the C unit, which no unit defines (`funDefs_nil`),
  so `Open.extNamesOf` lists it.
* `callDecl`: emission's `callDeclared` (`unitChecks`).
* `declExt`: a used declaration of internal linkage would be defined in
  its unit (`WF.localDef`), by an object (the unit's functions have
  distinct symbols, `Typed`), and a symbol is not both (`WF.oneKind`).
* `objDecl`, `objLocalDef`, `sameSize`, `alignDiv`, `oneKind`: the
  lowered globals are the objects a unit defines or declares and uses
  (`Lower.unit`), which are symbols of the link, so `WF`'s `localDef`,
  `sameObjType`, `alignDef` and `oneKind` speak of them; a defined
  object's alignment is positive (emission's `globalAlignOk`).

Owner: lane A.
-/

-- The chain is generic in the schedule: no proof here may unfold it.
attribute [local irreducible] VerifiedCC.Compile.Opt.schedule

namespace VerifiedCC.Proof.Iface

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower VerifiedCC.Backend.X64
open VerifiedCC.Proof.Lower (Pw lower_ok unit_funcs srcL Profiles func_inv)
open VerifiedCC.Proof.Emit (IfaceMx optsOf mx_funcsOf_mem unitChecks_of unitChecks_callDeclared
  unitChecks_globals block_mem)

/-! ### Symbols -/

theorem cfg_symOfRef_refOf (u : Nat) (s : String) (l : Linkage) :
    Cfg.symOfRef u (refOf s l) = C.symOf u s l := by
  unfold Cfg.symOfRef refOf C.symOf; cases l <;> rfl

theorem refOf_internal {s : String} {l : Linkage} : (refOf s l).internal = false ↔ l = .external := by
  unfold refOf
  show (l != .external) = false ↔ l = .external
  cases l <;> decide

theorem symOf_none {u : Nat} {n : String} {l : Linkage} {n' : String} :
    C.symOf u n l = ⟨none, n'⟩ → l = .external ∧ n = n' := by
  unfold C.symOf; split <;> simp_all

theorem symOf_some {u : Nat} {n : String} {l : Linkage} {u' : Nat} {n' : String} :
    C.symOf u n l = ⟨some u', n'⟩ → l ≠ .external ∧ u = u' ∧ n = n' := by
  unfold C.symOf; split <;> simp_all

theorem symOf_unit (u : Nat) (n : String) (l : Linkage) :
    (C.symOf u n l).unit = none ∨ (C.symOf u n l).unit = some u := by
  unfold C.symOf; split <;> simp

theorem eq_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => nomatch hx
  | a :: l, hn, x, y, hx, hy, he => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hx with hxa | hx' <;> rcases List.mem_cons.1 hy with hya | hy'
    · rw [hxa, hya]
    · rw [hxa] at he; exact absurd (he ▸ List.mem_map_of_mem hy') hn.1
    · rw [hya] at he; exact absurd (he.symm ▸ List.mem_map_of_mem hx') hn.1
    · exact eq_of_nodup_map hn.2 hx' hy' he

section
variable {ps : List Ast.Program} [Profiles ps]

theorem mem_syms {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P) {s : C.Sym} (hs : s ∈ C.unitSyms u P) :
    s ∈ (srcL ps).syms := by
  unfold C.Linked.syms
  rw [Proof.Progress.mem_dedup]
  exact List.mem_flatMap.2 ⟨(P, u), List.mk_mem_zipIdx_iff_getElem?.2 hP, hs⟩

theorem global_unitSyms {u : Nat} {P : Ast.Program} {g : GlobalVar} (hg : g ∈ P.globals.toList)
    (hk : kept P g = true) : C.symOf u g.symbol g.linkage ∈ C.unitSyms u P := by
  unfold C.unitSyms
  exact List.mem_append_left _ (List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, hk⟩, rfl⟩)

theorem func_unitSyms {u : Nat} {P : Ast.Program} {f : FunctionDecl} (hf : f ∈ P.functions.toList)
    (hk : (f.body.isSome || (C.usedSyms P).contains f.symbol) = true) :
    C.symOf u f.symbol f.linkage ∈ C.unitSyms u P := by
  unfold C.unitSyms
  exact List.mem_append_right _ (List.mem_map.2 ⟨f, List.mem_filter.2 ⟨hf, hk⟩, rfl⟩)

theorem mem_unitsOf {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P) {s : C.Sym}
    (hs : s.unit = none ∨ s.unit = some u) : (u, P) ∈ (srcL ps).unitsOf s := by
  unfold C.Linked.unitsOf
  rcases hs with h | h <;> rw [h]
  · exact List.mem_map.2 ⟨(P, u), List.mk_mem_zipIdx_iff_getElem?.2 hP, rfl⟩
  · show (u, P) ∈ (match ps[u]? with | some P => [(u, P)] | none => [])
    rw [hP]; exact List.mem_singleton_self _

theorem unitsOf_inv {u : Nat} {P : Ast.Program} {s : C.Sym} (h : (u, P) ∈ (srcL ps).unitsOf s) :
    ps[u]? = some P ∧ (s.unit = none ∨ s.unit = some u) := by
  unfold C.Linked.unitsOf at h
  cases hs : s.unit with
  | none =>
    rw [hs] at h
    obtain ⟨⟨P', u'⟩, hm, he⟩ := List.mem_map.1 h
    cases he
    exact ⟨List.mk_mem_zipIdx_iff_getElem?.1 hm, .inl rfl⟩
  | some v =>
    rw [hs] at h
    change (u, P) ∈ (match ps[v]? with | some P => [(v, P)] | none => []) at h
    cases hv : ps[v]? with
    | none => rw [hv] at h; cases h
    | some P' =>
      rw [hv, List.mem_singleton] at h
      cases h
      exact ⟨hv, .inr rfl⟩

theorem mem_objDecls {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P) {g : GlobalVar} (hg : g ∈ P.globals.toList) :
    (u, g) ∈ (srcL ps).objDecls (C.symOf u g.symbol g.linkage) := by
  unfold C.Linked.objDecls
  exact List.mem_flatMap.2 ⟨(u, P), mem_unitsOf hP (symOf_unit _ _ _),
    List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, by simp⟩, rfl⟩⟩

theorem objDecls_inv {u : Nat} {g : GlobalVar} {s : C.Sym} (h : (u, g) ∈ (srcL ps).objDecls s) :
    ∃ P, ps[u]? = some P ∧ g ∈ P.globals.toList ∧ C.symOf u g.symbol g.linkage = s := by
  unfold C.Linked.objDecls at h
  obtain ⟨⟨u', P⟩, hU, hm⟩ := List.mem_flatMap.1 h
  obtain ⟨g', hg', he⟩ := List.mem_map.1 hm
  cases he
  obtain ⟨hg', hs⟩ := List.mem_filter.1 hg'
  exact ⟨P, (unitsOf_inv hU).1, hg', of_decide_eq_true hs⟩

theorem mem_funDecls {u : Nat} {P : Ast.Program} (hP : ps[u]? = some P) {f : FunctionDecl} (hf : f ∈ P.functions.toList) :
    (u, f) ∈ (srcL ps).funDecls (C.symOf u f.symbol f.linkage) := by
  unfold C.Linked.funDecls
  exact List.mem_flatMap.2 ⟨(u, P), mem_unitsOf hP (symOf_unit _ _ _),
    List.mem_map.2 ⟨f, List.mem_filter.2 ⟨hf, by simp⟩, rfl⟩⟩

theorem funDecls_inv {u : Nat} {f : FunctionDecl} {s : C.Sym} (h : (u, f) ∈ (srcL ps).funDecls s) :
    ∃ P, ps[u]? = some P ∧ f ∈ P.functions.toList ∧ C.symOf u f.symbol f.linkage = s := by
  unfold C.Linked.funDecls at h
  obtain ⟨⟨u', P⟩, hU, hm⟩ := List.mem_flatMap.1 h
  obtain ⟨f', hf', he⟩ := List.mem_map.1 hm
  cases he
  obtain ⟨hf', hs⟩ := List.mem_filter.1 hf'
  exact ⟨P, (unitsOf_inv hU).1, hf', of_decide_eq_true hs⟩

theorem funDefs_inv {x : Nat × FunctionDecl × FunctionBody} {s : C.Sym} (h : x ∈ (srcL ps).funDefs s) :
    (x.1, x.2.1) ∈ (srcL ps).funDecls s ∧ x.2.1.body = some x.2.2 := by
  unfold C.Linked.funDefs at h
  obtain ⟨⟨u, f⟩, hm, he⟩ := List.mem_filterMap.1 h
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 he
  exact ⟨hm, hb⟩

theorem objDefs_mem {x : Nat × GlobalVar} {s : C.Sym} (h : x ∈ (srcL ps).objDefs s) :
    x ∈ (srcL ps).objDecls s ∧ x.2.status ≠ .declaration :=
  C.Linked.mem_objDefs h

/-- An object a lowered unit defines is not a common symbol (the intake
refuses one, `slice_noCommon`). -/
theorem noCommon_of_lower {p : Ast.Program} {q : Lc.Unit} (h : lower p = .ok q) {g : GlobalVar}
    (hg : g ∈ p.globals.toList) (hd : g.status ≠ .declaration) : g.common = false := by
  obtain ⟨hs, -, -⟩ := lower_ok h
  unfold sourceRejections at hs
  rw [Proof.Lower.SliceCheck.isEmpty_append, Proof.Lower.SliceCheck.isEmpty_append] at hs
  exact Proof.Lower.SliceRefs.slice_noCommon hs.1.1 hg hd

/-- A definition that is not common (`GlobalVar.common`; a lowered unit has
none, `noCommon_of_lower`) is one `objDefs` keeps. -/
theorem objDefs_of {x : Nat × GlobalVar} {s : C.Sym} (hd : x ∈ (srcL ps).objDecls s)
    (hs : x.2.status ≠ .declaration) (hc : x.2.common = false) : x ∈ (srcL ps).objDefs s :=
  C.Linked.mem_objDefs_of hd hs hc

end

/-! ### The setting -/

variable {os : List Opts} {ps : List Ast.Program} [Profiles ps] {lcs : List Lc.Unit} {O : Nat → List Rules.Rule} {objs : List Obj}

omit [Profiles ps] in
/-- Unit `u` of the allocated selected units, with its source and lowering. -/
theorem unit_of (hl : ps.mapM lower = .ok lcs) {u : Nat} {un : Mx.Unit}
    (hu : ((Select.selUnits O (middles os lcs)).map prepare)[u]? = some un) :
    ∃ P U, ps[u]? = some P ∧ lcs[u]? = some U ∧ lower P = .ok U ∧ un = prepare (selectWith (O u) (middleAt (optsAt os u) U)) := by
  obtain ⟨U, hU, rfl⟩ := ms_get hu
  obtain ⟨P, hP, hlow⟩ := lower_get_right hl hU
  exact ⟨P, U, hP, hU, hlow, rfl⟩

/-- A string literal's global is the unit's own symbol of the literal. -/
theorem lit_symOfRef (u : Nat) (T : Target) (d : StringData) :
    Cfg.symOfRef u (Lower.strGlobal T d).name = ⟨some u, d.symbol⟩ := rfl

omit [Profiles ps] in
/-- A string literal's symbol is no object's or function's: the intake
keeps the literals' symbols off the unit's declarations
(`Slice.stringsOk`), and another unit's symbols are not this unit's. -/
theorem lit_ne_symOf {u u' : Nat} {P P' : Ast.Program} {U : Lc.Unit} (hP : ps[u]? = some P)
    (hP' : ps[u']? = some P') (hlow : lower P = .ok U) {d : StringData} (hd : d ∈ P.strings.toList)
    {n : String} {l : Linkage}
    (hn : (∃ g ∈ P'.globals.toList, g.symbol = n) ∨ ∃ f ∈ P'.functions.toList, f.symbol = n) :
    (⟨some u, d.symbol⟩ : C.Sym) ≠ C.symOf u' n l := by
  intro he
  obtain ⟨-, rfl, rfl⟩ := symOf_some he.symm
  rw [hP] at hP'
  cases hP'
  rcases hn with ⟨g, hg, hgn⟩ | ⟨f, hf, hfn⟩
  · exact VerifiedCC.Proof.Lower.str_ne_global (VerifiedCC.Proof.Lower.lower_strings hlow) hd hg hgn
  · exact VerifiedCC.Proof.Lower.str_ne_fun (VerifiedCC.Proof.Lower.lower_strings hlow) hd hf hfn

omit [Profiles ps] in
/-- Two string literals with one symbol are one literal of one unit. -/
theorem lit_eq {u u' : Nat} {P P' : Ast.Program} {U : Lc.Unit} (hP : ps[u]? = some P)
    (hP' : ps[u']? = some P') (hlow : lower P = .ok U) {d d' : StringData} (hd : d ∈ P.strings.toList)
    (hd' : d' ∈ P'.strings.toList) (he : (⟨some u, d.symbol⟩ : C.Sym) = ⟨some u', d'.symbol⟩) : d = d' := by
  simp only [C.Sym.mk.injEq, Option.some.injEq] at he
  obtain ⟨rfl, he⟩ := he
  rw [hP] at hP'
  cases hP'
  exact VerifiedCC.Proof.Lower.str_unique (VerifiedCC.Proof.Lower.lower_strings hlow) hd hd' he

/-- No definition of an external function no selected unit defines. -/
theorem funDefs_nil (hl : ps.mapM lower = .ok lcs) {n : String}
    (h : Mx.findDef ((Select.selUnits O (middles os lcs)).map prepare) ⟨none, n⟩ = none) : (srcL ps).funDefs ⟨none, n⟩ = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro x hx
  obtain ⟨hfd, hb⟩ := funDefs_inv hx
  obtain ⟨u, f, b⟩ := x
  dsimp only at hfd hb
  obtain ⟨P, hP, hf, hs⟩ := funDecls_inv hfd
  obtain ⟨hlk, rfl⟩ := symOf_none hs
  obtain ⟨U, hU, hlow⟩ := lower_get_left hl hP
  obtain ⟨lf, hlf, hfn⟩ := funcsOf_mem_left (unit_funcs (lower_ok hlow).2.2) f hf b hb
  have hm := mx_funcsOf_mem (ms_get_of hU) (fn := prepareFunc (Select.selFunc (O u) (postFunc (optsAt os u) U lf)))
    (by rw [(unit_select_middleAt _ U).2.2]; exact List.mem_map_of_mem hlf)
  have := List.find?_eq_none.1 h _ hm
  simp [selFunc_post, (func_inv hfn).1, cfg_symOfRef_refOf, hlk, C.symOf] at this

/-! ### Helpers -/

theorem typed_nodup {P : Ast.Program} (ht : Frontend.Typed P) : (P.functions.toList.map (·.symbol)).Nodup := by
  exact ht.funcsNodup

theorem bne_external {l : Linkage} (h : l ≠ .external) : (l != .external) = true := by
  cases l with
  | external => exact absurd rfl h
  | _ => rfl

theorem kept_of_def {P : Ast.Program} {g : GlobalVar} (h : g.status ≠ .declaration) : kept P g = true := by
  unfold kept
  cases hs : g.status with
  | declaration => exact absurd hs h
  | _ => rfl

/-! ### The fields -/

theorem extDecl_of (hl : ps.mapM lower = .ok lcs) :
    ∀ (u : Nat) (un : Mx.Unit) (d : Lc.FuncDecl), ((Select.selUnits O (middles os lcs)).map prepare)[u]? = some un → d ∈ un.decls →
      d.name.internal = false → Mx.findDef ((Select.selUnits O (middles os lcs)).map prepare) (Cfg.symOfRef u d.name) = none →
      d.name.name ∈ (VerifiedCC.Target.Open.ifaceOf (srcL ps) (os.map (·.unitTag))).extNames := by
  intro u un d hu hd hint hfd
  obtain ⟨P, U, hP, hU, hlow, rfl⟩ := unit_of hl hu
  obtain ⟨-, -, hunit⟩ := lower_ok hlow
  obtain ⟨f, hf, -, hused, -, hname⟩ := decl_of_mem hunit (mem_decls_ms hd)
  rw [hname] at hint hfd ⊢
  have hlk := refOf_internal.1 hint
  rw [cfg_symOfRef_refOf] at hfd
  simp only [C.symOf, hlk, ite_true] at hfd
  have hnd := funDefs_nil hl hfd
  simp only [VerifiedCC.Target.Open.ifaceOf, VerifiedCC.Target.Open.extNamesOf, List.mem_flatMap, List.mem_filterMap]
  refine ⟨P, List.mem_of_getElem? hP, f, hf, ?_⟩
  simp only [hlk, hnd, refOf, List.isEmpty_nil, hused]
  rfl

theorem callDecl_of {ms : List Mx.Unit}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 place) = .ok objs) (hlen : os.length = ms.length) :
    ∀ (u : Nat) (un : Mx.Unit) (fn : Mx.Func) (l : IR.Label) (b : Mx.Block) (k : Nat)
      (f : SymRef) (args : List Mx.Arg) (ret : Option (Bits × Bool × Option Mx.VReg)),
      ms[u]? = some un → fn ∈ un.funcs → fn.block l = some b → b.body[k]? = some (.call f args ret) →
      f.internal = false → Mx.findDef ms (Cfg.symOfRef u f) = none →
      ∃ d ∈ un.decls, d.name = f ∧ (d.sig.params.map Mx.styKey <+: args.map Mx.argKey) ∧
      (d.variadic = false → d.sig.params.map Mx.styKey = args.map Mx.argKey) ∧
        d.sig.ret.map Mx.styKey = ret.map Mx.retKey := by
  intro u un fn l b k f args ret hu hfn hb hk hint hfd
  have h := unitChecks_callDeclared (unitChecks_of he hlen hu) fn hfn (l, b) (block_mem hb) _
    (List.mem_of_getElem? hk)
  simp only [callDeclared, hint, Bool.false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq,
    Bool.and_eq_true] at h
  rcases h with ⟨g, hg, hgf⟩ | ⟨d, hd, ⟨hn, ha⟩, hr⟩
  · exfalso
    have := List.find?_eq_none.1 hfd (u, g) (mx_funcsOf_mem hu hg)
    simp [hgf] at this
  · refine ⟨d, hd, hn, ?_, fun hv => ?_, hr⟩
    · split at ha
      · exact List.isPrefixOf_iff_prefix.1 ha
      · rw [beq_iff_eq.1 ha]; exact List.prefix_refl _
    · simpa [hv] using ha

theorem declExt_of (hl : ps.mapM lower = .ok lcs) (hwf : (srcL ps).WF) :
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
  have hs := mem_syms hP (func_unitSyms (u := u) hf (by rw [hused, Bool.or_true]))
  rw [hsym] at hs
  have hone := hwf.localDef _ hs rfl
  have hfdn : (srcL ps).funDefs ⟨some u, f.symbol⟩ = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro x hx
    obtain ⟨hfd, hxb⟩ := funDefs_inv hx
    obtain ⟨P', hP', hf', hs'⟩ := funDecls_inv hfd
    obtain ⟨-, hu', hn'⟩ := symOf_some hs'
    rw [hu', hP] at hP'
    cases hP'
    have := eq_of_nodup_map (typed_nodup ht) hf' hf hn'
    rw [this, hb] at hxb
    cases hxb
  rw [hfdn, List.length_nil, Nat.add_zero] at hone
  obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos (by omega : 0 < ((srcL ps).objDefs ⟨some u, f.symbol⟩).length)
  have hy' := (objDefs_mem hy).1
  rcases hwf.oneKind _ hs with h | h
  · rw [h] at hy'; cases hy'
  · have := mem_funDecls hP hf
    rw [hsym, h] at this
    cases this

/-- A lowered declaration whose type has no size is of an array of
unknown length (`Lower.global`, #1207). -/
theorem global_inc {T : Target} {cs : Array Composite} {g : GlobalVar} {y : Lc.Global}
    (h : Lower.global T cs g = .ok y) (hn : C.objSize T cs g.type.ty = none) :
    (C.incElemSize T cs g.type.ty).isSome = true := by
  unfold Lower.global at h
  obtain ⟨_, -, h⟩ := VerifiedCC.Proof.Lower.bind_ok h
  obtain ⟨sz, hsz, -⟩ := VerifiedCC.Proof.Lower.bind_ok h
  have hs := VerifiedCC.Proof.Lower.liftOpt_ok hsz
  rw [hn] at hs
  simp only [Option.none_or] at hs
  split at hs
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    exact hc.2
  · cases hs

/-- An array of unknown length has no size. -/
theorem objSize_of_inc {T : Target} {cs : Array Composite} {t : CType} {e : Nat}
    (h : C.incElemSize T cs t = some e) : C.objSize T cs t = none := by
  unfold C.incElemSize at h
  split at h
  · simp [C.objSize, C.scalarSize]
  · cases h

theorem objDecl_of (hl : ps.mapM lower = .ok lcs) (hwf : (srcL ps).WF) :
    ∀ (u : Nat) (un : Mx.Unit) (y : Lc.Global), ((Select.selUnits O (middles os lcs)).map prepare)[u]? = some un →
      y ∈ un.globals → y.init = none → y.name.internal = false →
      (∀ (u' : Nat) (un' : Mx.Unit) (y' : Lc.Global), ((Select.selUnits O (middles os lcs)).map prepare)[u']? = some un' →
        y' ∈ un'.globals → y'.name = y.name → y'.init = none) →
      (y.name.name, y.size, y.align) ∈ (VerifiedCC.Target.Open.ifaceOf (srcL ps) (os.map (·.unitTag))).objs ∨
        (y.size = 0 ∧ (∃ e, (y.name.name, e) ∈ (VerifiedCC.Target.Open.ifaceOf (srcL ps) (os.map (·.unitTag))).incs) ∧
          (y.name.name, y.align) ∈ (VerifiedCC.Target.Open.ifaceOf (srcL ps) (os.map (·.unitTag))).objAligns) := by
  intro u un y hu hy hi hint hall
  obtain ⟨P, U, hP, hU, hlow, rfl⟩ := unit_of hl hu
  rcases global_of_mem (lower_ok hlow).2.2 (mem_globals_ms hy) with ⟨g, hg, hk, hgy⟩ | ⟨d, -, rfl⟩
  rotate_left
  · simp [Lower.strGlobal] at hi
  obtain ⟨hn, hsz, hal, -⟩ := global_ok hgy
  rw [hn] at hint hall
  have hlk := refOf_internal.1 hint
  have hs : (srcL ps).syms.contains ⟨none, g.symbol⟩ = true := by
    have := mem_syms hP (global_unitSyms (u := u) hg hk)
    simp only [C.symOf, hlk] at this
    exact List.contains_iff_mem.2 this
  have hnd : (srcL ps).objDefs ⟨none, g.symbol⟩ = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro x hx
    obtain ⟨hx, hst⟩ := objDefs_mem hx
    obtain ⟨u', g'⟩ := x
    obtain ⟨P', hP', hg', hs'⟩ := objDecls_inv hx
    obtain ⟨hlk', hn'⟩ := symOf_none hs'
    obtain ⟨U', hU', hlow'⟩ := lower_get_left hl hP'
    obtain ⟨y', hy', hgy'⟩ := mem_of_global (lower_ok hlow').2.2 hg' (kept_of_def hst)
    obtain ⟨hn'', -, -, hini'⟩ := global_ok hgy'
    have := hall u' _ y' (ms_get_of hU') (globals_ms_mem hy') (by rw [hn'', hlk', hn', hlk])
    rw [this] at hini'
    exact absurd (hini'.2 hst) (by simp)
  rcases hsz with hsz | ⟨hnone, hdecl, h0⟩
  · -- A declaration that gives the object a size.
    left
    simp only [VerifiedCC.Target.Open.ifaceOf, VerifiedCC.Target.Open.objsOf, List.mem_filterMap, List.mem_flatMap]
    refine ⟨P, List.mem_of_getElem? hP, g, hg, ?_⟩
    rw [hlk, hnd, hs]
    show (if true = true then _ else none) = _
    rw [if_pos rfl]
    show (C.objSize Target.x86_64_linux P.composites g.type.ty).map _ = _
    rw [hsz, hn, hal]
    rfl
  · -- `T a[];` (#1207): its used declaration is in `incs`, its alignment in `objAligns`.
    right
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (global_inc hgy hnone)
    refine ⟨h0, ⟨e, ?_⟩, ?_⟩
    · simp only [VerifiedCC.Target.Open.ifaceOf, VerifiedCC.Target.Open.incsOf, List.mem_filterMap, List.mem_flatMap]
      refine ⟨P, List.mem_of_getElem? hP, g, hg, ?_⟩
      have hk' : (g.status != .declaration || (C.usedSyms P).contains g.symbol) = true := hk
      rw [hlk, hnd, hs, hk']
      show (if true = true then _ else none) = _
      rw [if_pos rfl]
      show (C.incElemSize Target.x86_64_linux P.composites g.type.ty).map _ = _
      rw [he, hn]
      rfl
    · simp only [VerifiedCC.Target.Open.ifaceOf, VerifiedCC.Target.Open.objAlignsOf, List.mem_filterMap,
        List.mem_flatMap]
      refine ⟨P, List.mem_of_getElem? hP, g, hg, ?_⟩
      rw [hlk, hnd, hs, hnone]
      show (if true = true then _ else none) = _
      rw [if_pos rfl, hn, hal]
      rfl

/-- **Every used declaration of an array of unknown length of the
interface has its alignment listed** (`Open.incsOf`, `Open.objAlignsOf`:
its type has no size), so the interface declares it (`Iface.declares`). -/
theorem incAligns_of :
    ∀ x ∈ (VerifiedCC.Target.Open.ifaceOf (srcL ps) (os.map (·.unitTag))).incs,
      ∃ al, (x.1, al) ∈ (VerifiedCC.Target.Open.ifaceOf (srcL ps) (os.map (·.unitTag))).objAligns := by
  intro x hx
  simp only [VerifiedCC.Target.Open.ifaceOf, VerifiedCC.Target.Open.incsOf, List.mem_filterMap,
    List.mem_flatMap] at hx
  obtain ⟨P, hP, g, hg, hx⟩ := hx
  split at hx
  · rename_i hc
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hx
    refine ⟨g.align, ?_⟩
    simp only [VerifiedCC.Target.Open.ifaceOf, VerifiedCC.Target.Open.objAlignsOf, List.mem_filterMap,
      List.mem_flatMap]
    refine ⟨P, hP, g, hg, ?_⟩
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := hc
    rw [h1, h2, h3, objSize_of_inc he]
    rfl
  · cases hx

/-- **No unit defines an object of the interface's `incs`** (`Open.incsOf`
keeps objects with no definition, `C.Linked.objDefs`). -/
theorem incNoDef_of (hl : ps.mapM lower = .ok lcs) :
    ∀ x ∈ (VerifiedCC.Target.Open.ifaceOf (srcL ps) (os.map (·.unitTag))).incs,
      ∀ (u : Nat) (un : Mx.Unit) (y : Lc.Global), ((Select.selUnits O (middles os lcs)).map prepare)[u]? = some un →
        y ∈ un.globals → y.name.internal = false → y.name.name = x.1 → y.init = none := by
  intro x hx u un y hu hy hint hname
  simp only [VerifiedCC.Target.Open.ifaceOf, VerifiedCC.Target.Open.incsOf, List.mem_filterMap,
    List.mem_flatMap] at hx
  obtain ⟨P₀, -, g₀, -, hx⟩ := hx
  split at hx
  case isFalse => cases hx
  rename_i hc
  obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp hx
  simp only [Bool.and_eq_true] at hc
  have hnd : (srcL ps).objDefs ⟨none, g₀.symbol⟩ = [] := List.isEmpty_iff.1 hc.1.1.2
  obtain ⟨P, U, hP, hU, hlow, rfl⟩ := unit_of hl hu
  rcases global_of_mem (lower_ok hlow).2.2 (mem_globals_ms hy) with ⟨g, hg, -, hgy⟩ | ⟨d, -, rfl⟩
  rotate_left
  · simp [Lower.strGlobal] at hint
  obtain ⟨hn, -, -, hini⟩ := global_ok hgy
  rw [hn] at hint hname
  have hlk := refOf_internal.1 hint
  cases hi : y.init with
  | none => rfl
  | some _ =>
    exfalso
    have hst := hini.1 (by rw [hi]; rfl)
    have hd := mem_objDecls hP hg
    have hdef := objDefs_of hd hst (noCommon_of_lower hlow hg hst)
    simp only [C.symOf, hlk, ite_true] at hdef
    have : g.symbol = g₀.symbol := by simpa [refOf, hlk] using hname
    rw [this, hnd] at hdef
    cases hdef

/-- **The interface's objects of one label have one size**
(`Open.objsOf`, `C.Linked.WF.sameSize`). -/
theorem objsSize_of (hwf : (srcL ps).WF) :
    ∀ (l : _root_.Label) (n n' al al' : Nat), (l, n, al) ∈ (VerifiedCC.Target.Open.ifaceOf (srcL ps) (os.map (·.unitTag))).objs →
      (l, n', al') ∈ (VerifiedCC.Target.Open.ifaceOf (srcL ps) (os.map (·.unitTag))).objs → n = n' := by
  have key : ∀ (l : _root_.Label) (n al : Nat), (l, n, al) ∈ (VerifiedCC.Target.Open.ifaceOf (srcL ps) (os.map (·.unitTag))).objs →
      ⟨none, l⟩ ∈ (srcL ps).syms ∧ ∃ d ∈ (srcL ps).objDecls ⟨none, l⟩,
        C.objSize (srcL ps).target ((srcL ps).comps d.1) d.2.type.ty = some n := by
    intro l n al h
    simp only [VerifiedCC.Target.Open.ifaceOf, VerifiedCC.Target.Open.objsOf, List.mem_filterMap,
      List.mem_flatMap] at h
    obtain ⟨P, hP, g, hg, h⟩ := h
    split at h
    case isFalse => cases h
    rename_i hc
    obtain ⟨m, hm, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    simp only [Bool.and_eq_true] at hc
    have hlk : g.linkage = .external := by
      have := hc.1.1; revert this; cases g.linkage <;> decide
    obtain ⟨u, hu⟩ := List.mem_iff_getElem?.1 hP
    have hd := mem_objDecls (ps := ps) hu hg
    simp only [C.symOf, hlk, ite_true] at hd
    refine ⟨List.contains_iff_mem.1 hc.2, _, hd, ?_⟩
    rw [VerifiedCC.Proof.CStep.comps_of_unit (L := srcL ps) hu]
    exact hm
  intro l n n' al al' h h'
  obtain ⟨hs, d, hd, hn⟩ := key l n al h
  obtain ⟨-, d', hd', hn'⟩ := key l n' al' h'
  exact hwf.sameSize _ hs _ hd _ hd' _ _ hn hn'

/-- **Every object of the interface's `incs` is a lowered global**
(`Open.incsOf` lists declarations the lowering keeps, `kept`). -/
theorem incLowered_of (hl : ps.mapM lower = .ok lcs) :
    ∀ x ∈ (VerifiedCC.Target.Open.ifaceOf (srcL ps) (os.map (·.unitTag))).incs,
      ∃ (u : Nat) (un : Mx.Unit) (y : Lc.Global), ((Select.selUnits O (middles os lcs)).map prepare)[u]? = some un ∧
        y ∈ un.globals ∧ Cfg.symOfRef u y.name = ⟨none, x.1⟩ := by
  intro x hx
  simp only [VerifiedCC.Target.Open.ifaceOf, VerifiedCC.Target.Open.incsOf, List.mem_filterMap,
    List.mem_flatMap] at hx
  obtain ⟨P, hP, g, hg, hx⟩ := hx
  split at hx
  case isFalse => cases hx
  rename_i hc
  obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp hx
  simp only [Bool.and_eq_true] at hc
  have hlk : g.linkage = .external := by
    have := hc.1.1.1; revert this; cases g.linkage <;> decide
  obtain ⟨u, hu⟩ := List.mem_iff_getElem?.1 hP
  obtain ⟨U, hU, hlow⟩ := lower_get_left hl hu
  obtain ⟨y, hy, hgy⟩ := mem_of_global (lower_ok hlow).2.2 hg hc.2
  obtain ⟨hn, -, -, -⟩ := global_ok hgy
  refine ⟨u, _, y, ms_get_of hU, globals_ms_mem hy, ?_⟩
  rw [hn, cfg_symOfRef_refOf]
  simp [C.symOf, hlk]

theorem objLocalDef_of (hl : ps.mapM lower = .ok lcs) (hwf : (srcL ps).WF) :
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
  have hs := mem_syms hP (global_unitSyms (u := u) hg hk)
  rw [hsym] at hs
  have hone := hwf.localDef _ hs rfl
  have hod : (srcL ps).objDefs ⟨some u, g.symbol⟩ ≠ [] := by
    intro h0
    rw [h0, List.length_nil, Nat.zero_add] at hone
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (by omega : 0 < ((srcL ps).funDefs ⟨some u, g.symbol⟩).length)
    have hfd := (funDefs_inv hx).1
    have hgd := mem_objDecls hP hg
    rw [hsym] at hgd
    rcases hwf.oneKind _ hs with h | h
    · rw [h] at hgd; cases hgd
    · rw [h] at hfd; cases hfd
  obtain ⟨⟨u', g'⟩, hx⟩ := List.exists_mem_of_ne_nil _ hod
  obtain ⟨hx, hst'⟩ := objDefs_mem hx
  obtain ⟨P', hP', hg', hs'⟩ := objDecls_inv hx
  obtain ⟨hlk', hu', hn'⟩ := symOf_some hs'
  rw [hu', hP] at hP'
  cases hP'
  obtain ⟨y', hy', hgy'⟩ := mem_of_global hunit hg' (kept_of_def hst')
  obtain ⟨hn'', -, -, hini'⟩ := global_ok hgy'
  refine ⟨y', globals_ms_mem hy', ?_, hini'.2 hst'⟩
  rw [hn'', hn, hn']
  unfold refOf
  rw [bne_external hlk, bne_external hlk']

theorem sameSize_of (hl : ps.mapM lower = .ok lcs) (hwf : (srcL ps).WF) :
    ∀ (u u' : Nat) (un un' : Mx.Unit) (y y' : Lc.Global), ((Select.selUnits O (middles os lcs)).map prepare)[u]? = some un →
      ((Select.selUnits O (middles os lcs)).map prepare)[u']? = some un' → y ∈ un.globals → y' ∈ un'.globals →
      (y.init.isSome = true ∨ 0 < y.size) → (y'.init.isSome = true ∨ 0 < y'.size) →
      Cfg.symOfRef u y.name = Cfg.symOfRef u' y'.name → y.size = y'.size := by
  intro u u' un un' y y' hu hu' hy hy' hp hp' hsym
  obtain ⟨P, U, hP, hU, hlow, rfl⟩ := unit_of hl hu
  obtain ⟨P', U', hP', hU', hlow', rfl⟩ := unit_of hl hu'
  rcases global_of_mem (lower_ok hlow).2.2 (mem_globals_ms hy) with ⟨g, hg, hk, hgy⟩ | ⟨d, hd, rfl⟩ <;>
    rcases global_of_mem (lower_ok hlow').2.2 (mem_globals_ms hy') with ⟨g', hg', -, hgy'⟩ | ⟨d', hd', rfl⟩
  rotate_left
  · rw [(global_ok hgy).1, cfg_symOfRef_refOf, lit_symOfRef] at hsym
    exact absurd hsym.symm (lit_ne_symOf hP' hP hlow' hd' (.inl ⟨g, hg, rfl⟩))
  · rw [(global_ok hgy').1, cfg_symOfRef_refOf, lit_symOfRef] at hsym
    exact absurd hsym (lit_ne_symOf hP hP' hlow hd (.inl ⟨g', hg', rfl⟩))
  · rw [lit_eq hP hP' hlow hd hd' hsym]
  obtain ⟨hn, -, -, hini⟩ := global_ok hgy
  obtain ⟨hn', -, -, hini'⟩ := global_ok hgy'
  have hsz : C.objSize Target.x86_64_linux P.composites g.type.ty = some y.size := by
    rcases hp with hp | hp
    · exact global_size_def hgy (hini.1 hp)
    · exact global_size_pos hgy hp
  have hsz' : C.objSize Target.x86_64_linux P'.composites g'.type.ty = some y'.size := by
    rcases hp' with hp' | hp'
    · exact global_size_def hgy' (hini'.1 hp')
    · exact global_size_pos hgy' hp'
  rw [hn, hn', cfg_symOfRef_refOf, cfg_symOfRef_refOf] at hsym
  have hs := mem_syms hP (global_unitSyms (u := u) hg hk)
  have h1 := mem_objDecls hP hg
  have h2 := mem_objDecls hP' hg'
  rw [← hsym] at h2
  exact hwf.sameSize _ hs _ h1 _ h2 _ _ (by rw [VerifiedCC.Proof.CStep.comps_of_unit (L := srcL ps) hP]; exact hsz)
    (by rw [VerifiedCC.Proof.CStep.comps_of_unit (L := srcL ps) hP']; exact hsz')

theorem alignDiv_of (hl : ps.mapM lower = .ok lcs) (hwf : (srcL ps).WF)
    (he : (os.zip ((Select.selUnits O (middles os lcs)).map prepare)).mapM (fun p => emit p.1 p.2 place) = .ok objs)
    (hlen : os.length = ((Select.selUnits O (middles os lcs)).map prepare).length) :
    ∀ (u u' : Nat) (un un' : Mx.Unit) (y y' : Lc.Global), ((Select.selUnits O (middles os lcs)).map prepare)[u]? = some un →
      ((Select.selUnits O (middles os lcs)).map prepare)[u']? = some un' → y ∈ un.globals → y' ∈ un'.globals →
      Cfg.symOfRef u y.name = Cfg.symOfRef u' y'.name → y'.init.isSome → 0 < y.align ∧ y.align ∣ y'.align := by
  intro u u' un un' y y' hu hu' hy hy' hsym hi
  obtain ⟨items, hitems⟩ := Option.isSome_iff_exists.1 hi
  have hpos := (unitChecks_globals (unitChecks_of he hlen hu') y' hy' items hitems).1
  obtain ⟨P, U, hP, hU, hlow, rfl⟩ := unit_of hl hu
  obtain ⟨P', U', hP', hU', hlow', rfl⟩ := unit_of hl hu'
  rcases global_of_mem (lower_ok hlow).2.2 (mem_globals_ms hy) with ⟨g, hg, hk, hgy⟩ | ⟨d, hd, rfl⟩ <;>
    rcases global_of_mem (lower_ok hlow').2.2 (mem_globals_ms hy') with ⟨g', hg', -, hgy'⟩ | ⟨d', hd', rfl⟩
  rotate_left
  · rw [(global_ok hgy).1, cfg_symOfRef_refOf, lit_symOfRef] at hsym
    exact absurd hsym.symm (lit_ne_symOf hP' hP hlow' hd' (.inl ⟨g, hg, rfl⟩))
  · rw [(global_ok hgy').1, cfg_symOfRef_refOf, lit_symOfRef] at hsym
    exact absurd hsym (lit_ne_symOf hP hP' hlow hd (.inl ⟨g', hg', rfl⟩))
  · rw [lit_eq hP hP' hlow hd hd' hsym]
    exact ⟨hpos, Nat.dvd_refl _⟩
  obtain ⟨hn, -, hal, -⟩ := global_ok hgy
  obtain ⟨hn', -, hal', hini'⟩ := global_ok hgy'
  rw [hn, hn', cfg_symOfRef_refOf, cfg_symOfRef_refOf] at hsym
  have hs := mem_syms hP (global_unitSyms (u := u) hg hk)
  have h1 := mem_objDecls hP hg
  have h2 := mem_objDecls hP' hg'
  rw [← hsym] at h2
  have hdef : (u', g') ∈ (srcL ps).objDefs (C.symOf u g.symbol g.linkage) :=
    objDefs_of h2 (hini'.1 hi) (noCommon_of_lower hlow' hg' (hini'.1 hi))
  have hd : g.align ∣ g'.align := hwf.alignDef _ hs _ hdef _ h1
  rw [hal, hal']
  rw [hal'] at hpos
  exact ⟨Nat.pos_of_dvd_of_pos hd hpos, hd⟩

theorem oneKind_of (hl : ps.mapM lower = .ok lcs) (hwf : (srcL ps).WF) :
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
      exact ⟨f, hf, by rw [(funcA_post _ _ lf).1]; exact (func_inv hfb).1⟩
  obtain ⟨f, hf, rfl⟩ := this
  rcases global_of_mem (lower_ok hlow).2.2 (mem_globals_ms hy) with ⟨g, hg, hk, hgy⟩ | ⟨d, hd, rfl⟩
  rotate_left
  · rw [lit_symOfRef, cfg_symOfRef_refOf] at heq
    exact lit_ne_symOf hP hP' hlow hd (.inr ⟨f, hf, rfl⟩) heq
  obtain ⟨hn, -, -, -⟩ := global_ok hgy
  rw [hn, cfg_symOfRef_refOf, cfg_symOfRef_refOf] at heq
  have hs := mem_syms hP (global_unitSyms (u := u) hg hk)
  have h1 := mem_objDecls hP hg
  have h2 := mem_funDecls hP' hf
  rw [← heq] at h2
  rcases hwf.oneKind _ hs with h | h
  · rw [h] at h1; cases h1
  · rw [h] at h2; cases h2

/-- The lowered units' interface has no object with a volatile part
(`Open.volsOf`; `Lower.global` refuses one, `global_noVol`). The chain
no longer uses it: `Main.vols_in` and `Main.vols_correspond` are proved
for any volatile entries of the lowered units' interface, each a lowered
global of its own type's size (`volsOf_mem`); volatile part (c), c-2b-ii,
lifts the refusal (issue #998). -/
theorem vols_of (hl : ps.mapM lower = .ok lcs) (tags : List String) :
    (VerifiedCC.Target.Open.ifaceOf (srcL ps) tags).vols = [] := by
  simp only [VerifiedCC.Target.Open.ifaceOf, VerifiedCC.Target.Open.volsOf, List.flatMap_eq_nil_iff,
    List.filterMap_eq_nil_iff]
  intro x hx g hg
  have hP : x.1 ∈ ps := (List.of_mem_zip hx).1
  obtain ⟨u, hu⟩ := List.mem_iff_getElem?.1 hP
  obtain ⟨U, -, hlow⟩ := lower_get_left hl hu
  split
  · next hc =>
    rw [Bool.and_eq_true] at hc
    obtain ⟨y, -, hgy⟩ := mem_of_global (lower_ok hlow).2.2 hg hc.2
    rw [global_noVol hgy] at hc
    exact absurd hc.1 (by simp)
  · rfl

/-- **An object the lowered units' interface lists as volatile**
(`Open.volsOf`) is a kept global `g` of a unit `u` with a volatile part,
lowered to a global `y` of the unit's lowering, at its label (its symbol
for external linkage, `localLabel` of the unit's tag otherwise), with
size `y.size`: `Lower.global` gives a lowered global its type's size
(`global_ok`), the size the interface lists. -/
theorem volsOf_mem (hl : ps.mapM lower = .ok lcs) {tags : List String} {l : String} {x : Nat}
    (h : (l, x) ∈ (VerifiedCC.Target.Open.ifaceOf (srcL ps) tags).vols) :
    ∃ (u : Nat) (P : Ast.Program) (tag : String) (U : Lc.Unit) (g : GlobalVar) (y : Lc.Global), ps[u]? = some P ∧ tags[u]? = some tag ∧ lcs[u]? = some U ∧ g ∈ P.globals.toList ∧
      C.hasVolatile g.type = true ∧ kept P g = true ∧
      Lower.global Target.x86_64_linux P.composites g = .ok y ∧ y ∈ U.globals ∧
      l = (if g.linkage == .external then g.symbol else VerifiedCC.Target.Open.localLabel tag g.symbol) ∧ x = y.size := by
  simp only [VerifiedCC.Target.Open.ifaceOf, VerifiedCC.Target.Open.volsOf, List.mem_flatMap,
    List.mem_filterMap] at h
  obtain ⟨⟨P, tag⟩, hz, g, hg, he⟩ := h
  obtain ⟨u, hu⟩ := List.mem_iff_getElem?.1 hz
  rw [List.getElem?_zip_eq_some] at hu
  obtain ⟨hP, ht⟩ := hu
  obtain ⟨U, hU, hlow⟩ := lower_get_left hl hP
  split at he
  · next hc =>
    rw [Bool.and_eq_true] at hc
    obtain ⟨y, hy, hgy⟩ := mem_of_global (lower_ok hlow).2.2 hg hc.2
    have hs : C.objSize (srcL ps).target P.composites g.type.ty = some y.size := by
      cases hos : C.objSize Target.x86_64_linux P.composites g.type.ty with
      | none => simp [hos] at he
      | some n => rw [← hos]; exact global_size hgy (by simp [hos])
    rw [hs] at he
    cases he
    exact ⟨u, P, tag, U, g, y, hP, ht, hU, hg, hc.1, hc.2, hgy, hy, rfl, rfl⟩
  · cases he

/-- **`IfaceMx` of the lowered units after the middle end and the passes, selected and allocated**, with the
C units' interface (`Open.ifaceOf`, with the options' unit tags). -/
theorem ifaceMx (hl : ps.mapM lower = .ok lcs)
    (he : (os.zip ((Select.selUnits O (middles os lcs)).map prepare)).mapM (fun p => emit p.1 p.2 place) = .ok objs)
    (hlen : os.length = ((Select.selUnits O (middles os lcs)).map prepare).length) (hwf : (srcL ps).WF) :
    IfaceMx os ((Select.selUnits O (middles os lcs)).map prepare)
      (VerifiedCC.Target.Open.ifaceOf (srcL ps) (os.map (·.unitTag))) where
  extDecl := extDecl_of hl
  callDecl := callDecl_of he hlen
  declExt := declExt_of hl hwf
  objDecl := objDecl_of hl hwf
  incAligns := incAligns_of
  incNoDef := incNoDef_of hl
  objsSize := objsSize_of hwf
  incLowered := incLowered_of hl
  objLocalDef := objLocalDef_of hl hwf
  sameSize := sameSize_of hl hwf
  alignDiv := alignDiv_of hl hwf he hlen
  oneKind := oneKind_of hl hwf

end VerifiedCC.Proof.Iface
