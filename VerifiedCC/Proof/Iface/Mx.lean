/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Iface.Lower
import VerifiedCC.Proof.Emit.EmitChecks
import VerifiedCC.Target.OpenIface

/-!
# The interface against the selected units (`IfaceMx`)

**`ifaceMx`**: for C units `ps` that lower to `lcs`, whose allocated
selected linearisations (`Regalloc.unit`, as the back end emits them)
emit (with options `os`), and that link (`C.Linked.WF`),
`Proof.Emit.IfaceMx` holds of the allocated units and
the C units' interface `Open.ifaceOf` (with the options' unit tags). The
chain's `iface_lower` (`Main/Compose.lean`) is this theorem.

* `entries`: an entry is a definition of a unit (`Open.entriesOf`),
  lowered at its label (`Lower.refOf`, `symLabel`), with its parameters'
  widths as passed (`Param.incoming`, whose slice type is the declared
  type's: `Slice.checkFunction`) and its result's (`sigOf?`).
* `extDecl`: a declaration of a lowered unit is a used, prototyped
  (`Typed`) declaration of the C unit, with `sigOf?` of its type, whose
  `abiSig` is its `abiOfSig` (`abiSig_of_sigOf`); no unit defines it
  (`funDefs_nil`), so `Open.extOf_lookup` gives it.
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

namespace VerifiedCC.Proof.Iface

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower VerifiedCC.Backend.X64
open VerifiedCC.Proof.Lower (Pw lower_ok unit_funcs srcL func_inv)
open VerifiedCC.Proof.Emit (IfaceMx abiOfSig abiOfSig_fitsRegs optsOf mx_funcsOf_mem unitChecks_of unitChecks_callDeclared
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
variable {ps : List Ast.Program}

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

theorem objDefs_iff {x : Nat × GlobalVar} {s : C.Sym} :
    x ∈ (srcL ps).objDefs s ↔ x ∈ (srcL ps).objDecls s ∧ x.2.status ≠ .declaration := by
  obtain ⟨u, g⟩ := x
  unfold C.Linked.objDefs
  rw [List.mem_filter]
  apply and_congr_right
  intro _
  dsimp only
  cases g.status <;> decide

end

/-! ### The setting -/

variable {os : List Opts} {ps : List Ast.Program} {lcs : List Lc.Unit} {objs : List Obj}

/-- Unit `u` of the allocated selected units, with its source and lowering. -/
theorem unit_of (hl : ps.mapM lower = .ok lcs) {u : Nat} {un : Mx.Unit}
    (hu : (((lcs.map linearise).map select).map Regalloc.unit)[u]? = some un) :
    ∃ P U, ps[u]? = some P ∧ lcs[u]? = some U ∧ lower P = .ok U ∧ un = Regalloc.unit (select (linearise U)) := by
  obtain ⟨U, hU, rfl⟩ := ms_get hu
  obtain ⟨P, hP, hlow⟩ := lower_get_right hl hU
  exact ⟨P, U, hP, hU, hlow, rfl⟩

/-- No definition of an external function no selected unit defines. -/
theorem funDefs_nil (hl : ps.mapM lower = .ok lcs) {n : String}
    (h : Mx.findDef (((lcs.map linearise).map select).map Regalloc.unit) ⟨none, n⟩ = none) : (srcL ps).funDefs ⟨none, n⟩ = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro x hx
  obtain ⟨hfd, hb⟩ := funDefs_inv hx
  obtain ⟨u, f, b⟩ := x
  dsimp only at hfd hb
  obtain ⟨P, hP, hf, hs⟩ := funDecls_inv hfd
  obtain ⟨hlk, rfl⟩ := symOf_none hs
  obtain ⟨U, hU, hlow⟩ := lower_get_left hl hP
  obtain ⟨lf, hlf, hfn⟩ := funcsOf_mem_left (unit_funcs (lower_ok hlow).2.2) f hf b hb
  have hm := mx_funcsOf_mem (ms_get_of hU) (fn := Regalloc.func (Select.selFunc [] (lineariseFunc lf)))
    (by rw [(unit_select_linearise U).2.2]; exact List.mem_map_of_mem hlf)
  have := List.find?_eq_none.1 h _ hm
  simp [selFunc_lin, (func_inv hfn).1, cfg_symOfRef_refOf, hlk, C.symOf] at this

/-! ### The fields -/

theorem entries_of (hl : ps.mapM lower = .ok lcs) :
    ∀ e ∈ (VerifiedCC.Target.Open.ifaceOf (srcL ps) (os.map (·.unitTag))).entries, ∃ (u : Nat) (un : Mx.Unit) (fn : Mx.Func),
      (((lcs.map linearise).map select).map Regalloc.unit)[u]? = some un ∧ fn ∈ un.funcs ∧
      e.label = symLabel (optsOf os u) fn.name ∧ e.sig.args = fn.params.map (fun p => .int p.1.n) ∧
      e.sig.ret = fn.sig.ret.map (fun t => .int (Mx.width t).n) := by
  intro e he
  simp only [VerifiedCC.Target.Open.ifaceOf, VerifiedCC.Target.Open.entriesOf, List.mem_flatMap, List.mem_filterMap] at he
  obtain ⟨⟨P, tag⟩, hPt, f, hf, hfe⟩ := he
  split at hfe
  · cases hfe
  obtain ⟨b, hb, hfe⟩ := Option.bind_eq_some_iff.1 hfe
  obtain ⟨sig, hsig, hfe⟩ := Option.bind_eq_some_iff.1 hfe
  split at hfe
  rotate_left
  · cases hfe
  cases hfe
  obtain ⟨u, hu⟩ := List.mem_iff_getElem?.1 hPt
  rw [List.getElem?_zip_eq_some] at hu
  obtain ⟨hP, htag⟩ := hu
  rw [List.getElem?_map, Option.map_eq_some_iff] at htag
  obtain ⟨o, ho, rfl⟩ := htag
  obtain ⟨U, hU, hlow⟩ := lower_get_left hl hP
  obtain ⟨hrej, ht, hunit⟩ := lower_ok hlow
  obtain ⟨lf, hlf, hfn⟩ := funcsOf_mem_left (unit_funcs hunit) f hf b hb
  obtain ⟨hname, hsigf, -, hparams, -⟩ := func_inv hfn
  refine ⟨u, _, Regalloc.func (Select.selFunc [] (lineariseFunc lf)), ms_get_of hU,
    by rw [(unit_select_linearise U).2.2]; exact List.mem_map_of_mem hlf, ?_, ?_⟩
  · simp only [funcA_lin, hname, optsOf, ho, Option.getD_some]
    cases f.linkage <;> rfl
  -- The parameters as passed have the declared types' slice types.
  have hS : (Frontend.Slice.check P).isEmpty = true := by
    have := hrej
    simp only [sourceRejections, Proof.Lower.SliceCheck.isEmpty_append] at this
    exact this.1.1
  have hcf := Proof.Lower.SliceCheck.checkFunction_facts hb
    (Proof.Lower.SliceCheck.check_function hS hf (by simp [hb]))
  have htf : Frontend.Typed.func Target.x86_64_linux P f b = true := by
    have := ht.funcs f hf
    simpa [hb] using this
  have hpsl : ∀ p ∈ b.params.toList, (Frontend.Slice.QualType.slice? p.var.type).isSome = true := by
    simp only [Frontend.Typed.func, Bool.and_eq_true, List.all_eq_true] at htf
    exact htf.1.1.1.1.1.1.1.2
  have hA : (b.params.toList.map (·.incoming.ty)).mapM (VerifiedCC.Target.Open.abiSlot Target.x86_64_linux) =
      some (lf.params.map fun p => .int (Mx.width p.2).n) := by
    apply mapM_some_of_get
    · simp [Proof.Lower.SF.params_length hfn]
    · intro i a w ha hw
      simp only [List.getElem?_map, Option.map_eq_some_iff] at ha hw
      obtain ⟨p, hp, rfl⟩ := ha
      obtain ⟨q, hq, rfl⟩ := hw
      obtain ⟨t, hq', ht'⟩ := Proof.Lower.SF.func_param hfn hp
      rw [hq] at hq'; cases hq'
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (hpsl p (List.mem_of_getElem? hp))
      have hin := ((hcf.2.1 p (List.mem_of_getElem? hp)).2).trans hτ
      rw [styOf?_slice hτ] at ht'; cases ht'
      exact abiSlot_of_styOf (styOf?_slice hin)
  have hsig' := abiSig_of hA (sigOf?_inv hsigf).2
  rw [hsig] at hsig'
  cases hsig'
  refine ⟨?_, rfl⟩
  rw [show (Regalloc.func (Select.selFunc [] (lineariseFunc lf))).params.map (fun p => VerifiedCC.Target.Open.AbiSlot.int p.1.n) =
      ((Regalloc.func (Select.selFunc [] (lineariseFunc lf))).params.map (·.1)).map (fun w => VerifiedCC.Target.Open.AbiSlot.int w.n) from
    by rw [List.map_map]; rfl, (funcA_lin lf).2.2, List.map_map]
  conv => lhs; rw [← List.zipIdx_map_fst 0 lf.params]
  rw [List.map_map]; rfl

/-! ### Helpers -/

theorem typed_nodup {P : Ast.Program} (ht : Frontend.Typed P) : (P.functions.toList.map (·.symbol)).Nodup := by
  exact ht.funcsNodup

theorem typed_decl {P : Ast.Program} (ht : Frontend.Typed P) {f : FunctionDecl} (hf : f ∈ P.functions.toList)
    (hb : f.body = none) (hu : (C.usedSyms P).contains f.symbol = true) : f.type.prototyped = true := by
  have := ht.funcs f hf
  rw [hb] at this
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at this
  rcases this with h | h
  · rw [hu] at h; cases h
  · exact h.1

/-- A declaration the unit uses is not variadic (`Typed.check`). -/
theorem typed_decl_variadic {P : Ast.Program} (ht : Frontend.Typed P) {f : FunctionDecl} (hf : f ∈ P.functions.toList)
    (hb : f.body = none) (hu : (C.usedSyms P).contains f.symbol = true) : f.type.variadic = false := by
  have := ht.funcs f hf
  rw [hb] at this
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at this
  rcases this with h | h
  · rw [hu] at h; cases h
  · simpa using h.2

theorem bne_external {l : Linkage} (h : l ≠ .external) : (l != .external) = true := by
  cases l with
  | external => exact absurd rfl h
  | _ => rfl

theorem kept_of_def {P : Ast.Program} {g : GlobalVar} (h : g.status ≠ .declaration) : kept P g = true := by
  unfold kept
  cases hs : g.status with
  | declaration => exact absurd hs h
  | _ => rfl

/-- Compatible types of the same object have one size. -/
theorem sizeOf_compat {T : Target} {a b : CType} {n m : Nat} (h : C.tyCompat a b = true)
    (ha : C.sizeOf T a = some n) (hb : C.sizeOf T b = some m) : n = m := by
  have scal : ∀ {a b : CType}, C.tyCompat a b = true → C.sizeOf T a = C.scalarSize T a →
      C.sizeOf T b = C.scalarSize T b → C.sizeOf T a = some n → C.sizeOf T b = some m → n = m := by
    intro a b h e1 e2 ha hb
    rw [e1, VerifiedCC.Target.Open.scalarSize_of_compat T h, ← e2, hb] at ha
    exact (Option.some.inj ha).symm
  cases a with
  | array qa la =>
    cases b with
    | array qb lb =>
      obtain ⟨ta, qa', wa⟩ := qa
      obtain ⟨tb, qb', wb⟩ := qb
      simp only [C.tyCompat, C.qtCompat, Bool.and_eq_true] at h
      cases la with
      | fixed ka =>
        cases lb with
        | fixed kb =>
          have hk : ka = kb := by
            have := h.2
            simp only [Bool.or_eq_true] at this
            rcases this with (e | e) | e
            · exact beq_iff_eq.1 (e : (ka == kb) = true)
            · cases e
            · cases e
          subst hk
          simp only [C.sizeOf] at ha hb
          rw [VerifiedCC.Target.Open.scalarSize_of_compat T h.1.2, hb] at ha
          exact (Option.some.inj ha).symm
        | _ => simp [C.sizeOf, C.scalarSize] at hb
      | _ => simp [C.sizeOf, C.scalarSize] at ha
    | _ => simp [C.tyCompat] at h
  | _ =>
    cases b with
    | array qb lb => simp [C.tyCompat] at h
    | _ => exact scal h rfl rfl ha hb

/-! ### The fields, continued -/

theorem extDecl_of (hl : ps.mapM lower = .ok lcs) (hwf : (srcL ps).WF) :
    ∀ (u : Nat) (un : Mx.Unit) (d : Lc.FuncDecl), (((lcs.map linearise).map select).map Regalloc.unit)[u]? = some un → d ∈ un.decls →
      d.name.internal = false → Mx.findDef (((lcs.map linearise).map select).map Regalloc.unit) (Cfg.symOfRef u d.name) = none →
      d.sig.params.length ≤ 6 →
      (VerifiedCC.Target.Open.ifaceOf (srcL ps) (os.map (·.unitTag))).ext.lookup d.name.name =
        some (abiOfSig d.sig) := by
  intro u un d hu hd hint hfd hlen
  obtain ⟨P, U, hP, hU, hlow, rfl⟩ := unit_of hl hu
  obtain ⟨-, ht, hunit⟩ := lower_ok hlow
  obtain ⟨f, hf, hb, hused, hsig, hname⟩ := decl_of_mem hunit hd
  rw [hname] at hint hfd ⊢
  have hlk := refOf_internal.1 hint
  rw [cfg_symOfRef_refOf] at hfd
  simp only [C.symOf, hlk, ite_true] at hfd
  have hnd := funDefs_nil hl hfd
  have hs : (⟨none, f.symbol⟩ : C.Sym) ∈ (srcL ps).syms := by
    have := mem_syms hP (func_unitSyms (u := u) hf (by rw [hused, Bool.or_true]))
    simpa [C.symOf, hlk] using this
  have hfd' := VerifiedCC.Target.Open.mem_funDecls (S := srcL ps) hP hf hlk
  exact VerifiedCC.Target.Open.extOf_lookup hwf hs hfd' (typed_decl ht hf hb hused)
    (typed_decl_variadic ht hf hb hused) hnd (abiSig_of_sigOf hsig)
    (fun P' hP' => by
      have : P' = P := Option.some.inj (hP'.symm.trans hP)
      subst this; exact hused)
    (abiOfSig_fitsRegs d.sig hlen)

theorem callDecl_of {ms : List Mx.Unit}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 spillAll) = .ok objs) (hlen : os.length = ms.length) :
    ∀ (u : Nat) (un : Mx.Unit) (fn : Mx.Func) (l : IR.Label) (b : Mx.Block) (k : Nat)
      (f : SymRef) (args : List Mx.Arg) (ret : Option (Bits × Mx.VReg)),
      ms[u]? = some un → fn ∈ un.funcs → fn.block l = some b → b.body[k]? = some (.call f args ret) →
      f.internal = false → Mx.findDef ms (Cfg.symOfRef u f) = none →
      ∃ d ∈ un.decls, d.name = f ∧ (abiOfSig d.sig).args = args.map (fun a => .int a.w.n) ∧
        (abiOfSig d.sig).ret = ret.map (fun p => .int p.1.n) := by
  intro u un fn l b k f args ret hu hfn hb hk hint hfd
  have h := unitChecks_callDeclared (unitChecks_of he hlen hu) fn hfn (l, b) (block_mem hb) _
    (List.mem_of_getElem? hk)
  simp only [callDeclared, hint, Bool.false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq,
    Bool.and_eq_true] at h
  rcases h with ⟨g, hg, hgf⟩ | ⟨d, hd, ⟨hn, ha⟩, hr⟩
  · exfalso
    have := List.find?_eq_none.1 hfd (u, g) (mx_funcsOf_mem hu hg)
    simp [hgf] at this
  · refine ⟨d, hd, hn, ?_, ?_⟩
    · have := congrArg (List.map Target.Open.AbiSlot.int) ha
      simpa only [abiOfSig, List.map_map, Function.comp_def] using this
    · have := congrArg (Option.map Target.Open.AbiSlot.int) hr
      simpa only [abiOfSig, Option.map_map, Function.comp_def] using this

theorem declExt_of (hl : ps.mapM lower = .ok lcs) (hwf : (srcL ps).WF) :
    ∀ (u : Nat) (un : Mx.Unit) (d : Lc.FuncDecl), (((lcs.map linearise).map select).map Regalloc.unit)[u]? = some un →
      d ∈ un.decls → d.name.internal = false := by
  intro u un d hu hd
  obtain ⟨P, U, hP, hU, hlow, rfl⟩ := unit_of hl hu
  obtain ⟨-, ht, hunit⟩ := lower_ok hlow
  obtain ⟨f, hf, hb, hused, -, hname⟩ := decl_of_mem hunit hd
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
  have hy' := (objDefs_iff.1 hy).1
  rcases hwf.oneKind _ hs with h | h
  · rw [h] at hy'; cases hy'
  · have := mem_funDecls hP hf
    rw [hsym, h] at this
    cases this

theorem objDecl_of (hl : ps.mapM lower = .ok lcs) :
    ∀ (u : Nat) (un : Mx.Unit) (y : Lc.Global), (((lcs.map linearise).map select).map Regalloc.unit)[u]? = some un →
      y ∈ un.globals → y.init = none → y.name.internal = false →
      (∀ (u' : Nat) (un' : Mx.Unit) (y' : Lc.Global), (((lcs.map linearise).map select).map Regalloc.unit)[u']? = some un' →
        y' ∈ un'.globals → y'.name = y.name → y'.init = none) →
      (y.name.name, y.size, y.align) ∈ (VerifiedCC.Target.Open.ifaceOf (srcL ps) (os.map (·.unitTag))).objs := by
  intro u un y hu hy hi hint hall
  obtain ⟨P, U, hP, hU, hlow, rfl⟩ := unit_of hl hu
  obtain ⟨g, hg, hk, hgy⟩ := global_of_mem (lower_ok hlow).2.2 hy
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
    obtain ⟨hx, hst⟩ := objDefs_iff.1 hx
    obtain ⟨u', g'⟩ := x
    obtain ⟨P', hP', hg', hs'⟩ := objDecls_inv hx
    obtain ⟨hlk', hn'⟩ := symOf_none hs'
    obtain ⟨U', hU', hlow'⟩ := lower_get_left hl hP'
    obtain ⟨y', hy', hgy'⟩ := mem_of_global (lower_ok hlow').2.2 hg' (kept_of_def hst)
    obtain ⟨hn'', -, -, hini'⟩ := global_ok hgy'
    have := hall u' _ y' (ms_get_of hU') hy' (by rw [hn'', hlk', hn', hlk])
    rw [this] at hini'
    exact absurd (hini'.2 hst) (by simp)
  simp only [VerifiedCC.Target.Open.ifaceOf, VerifiedCC.Target.Open.objsOf, List.mem_filterMap, List.mem_flatMap]
  refine ⟨P, List.mem_of_getElem? hP, g, hg, ?_⟩
  rw [hlk, hnd, hs]
  show (if true = true then _ else none) = _
  rw [if_pos rfl]
  show (C.objSize Target.x86_64_linux P.composites g.type.ty).map _ = _
  rw [hsz, hn, hal]
  rfl

theorem objLocalDef_of (hl : ps.mapM lower = .ok lcs) (hwf : (srcL ps).WF) :
    ∀ (u : Nat) (un : Mx.Unit) (y : Lc.Global), (((lcs.map linearise).map select).map Regalloc.unit)[u]? = some un →
      y ∈ un.globals → y.name.internal = true → ∃ y' ∈ un.globals, y'.name = y.name ∧ y'.init.isSome := by
  intro u un y hu hy hint
  obtain ⟨P, U, hP, hU, hlow, rfl⟩ := unit_of hl hu
  have hunit := (lower_ok hlow).2.2
  obtain ⟨g, hg, hk, hgy⟩ := global_of_mem hunit hy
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
  obtain ⟨hx, hst'⟩ := objDefs_iff.1 hx
  obtain ⟨P', hP', hg', hs'⟩ := objDecls_inv hx
  obtain ⟨hlk', hu', hn'⟩ := symOf_some hs'
  rw [hu', hP] at hP'
  cases hP'
  obtain ⟨y', hy', hgy'⟩ := mem_of_global hunit hg' (kept_of_def hst')
  obtain ⟨hn'', -, -, hini'⟩ := global_ok hgy'
  refine ⟨y', hy', ?_, hini'.2 hst'⟩
  rw [hn'', hn, hn']
  unfold refOf
  rw [bne_external hlk, bne_external hlk']

theorem sameSize_of (hl : ps.mapM lower = .ok lcs) (hwf : (srcL ps).WF) :
    ∀ (u u' : Nat) (un un' : Mx.Unit) (y y' : Lc.Global), (((lcs.map linearise).map select).map Regalloc.unit)[u]? = some un →
      (((lcs.map linearise).map select).map Regalloc.unit)[u']? = some un' → y ∈ un.globals → y' ∈ un'.globals →
      Cfg.symOfRef u y.name = Cfg.symOfRef u' y'.name → y.size = y'.size := by
  intro u u' un un' y y' hu hu' hy hy' hsym
  obtain ⟨P, U, hP, hU, hlow, rfl⟩ := unit_of hl hu
  obtain ⟨P', U', hP', hU', hlow', rfl⟩ := unit_of hl hu'
  obtain ⟨g, hg, hk, hgy⟩ := global_of_mem (lower_ok hlow).2.2 hy
  obtain ⟨g', hg', -, hgy'⟩ := global_of_mem (lower_ok hlow').2.2 hy'
  obtain ⟨hn, hsz, -, -⟩ := global_ok hgy
  obtain ⟨hn', hsz', -, -⟩ := global_ok hgy'
  rw [hn, hn', cfg_symOfRef_refOf, cfg_symOfRef_refOf] at hsym
  have hs := mem_syms hP (global_unitSyms (u := u) hg hk)
  have h1 := mem_objDecls hP hg
  have h2 := mem_objDecls hP' hg'
  rw [← hsym] at h2
  exact hwf.sameSize _ hs _ h1 _ h2 _ _ (by rw [VerifiedCC.Proof.CStep.comps_of_unit (L := srcL ps) hP]; exact hsz)
    (by rw [VerifiedCC.Proof.CStep.comps_of_unit (L := srcL ps) hP']; exact hsz')

theorem alignDiv_of (hl : ps.mapM lower = .ok lcs) (hwf : (srcL ps).WF)
    (he : (os.zip (((lcs.map linearise).map select).map Regalloc.unit)).mapM (fun p => emit p.1 p.2 spillAll) = .ok objs)
    (hlen : os.length = (((lcs.map linearise).map select).map Regalloc.unit).length) :
    ∀ (u u' : Nat) (un un' : Mx.Unit) (y y' : Lc.Global), (((lcs.map linearise).map select).map Regalloc.unit)[u]? = some un →
      (((lcs.map linearise).map select).map Regalloc.unit)[u']? = some un' → y ∈ un.globals → y' ∈ un'.globals →
      Cfg.symOfRef u y.name = Cfg.symOfRef u' y'.name → y'.init.isSome → 0 < y.align ∧ y.align ∣ y'.align := by
  intro u u' un un' y y' hu hu' hy hy' hsym hi
  obtain ⟨items, hitems⟩ := Option.isSome_iff_exists.1 hi
  have hpos := (unitChecks_globals (unitChecks_of he hlen hu') y' hy' items hitems).1
  obtain ⟨P, U, hP, hU, hlow, rfl⟩ := unit_of hl hu
  obtain ⟨P', U', hP', hU', hlow', rfl⟩ := unit_of hl hu'
  obtain ⟨g, hg, hk, hgy⟩ := global_of_mem (lower_ok hlow).2.2 hy
  obtain ⟨g', hg', -, hgy'⟩ := global_of_mem (lower_ok hlow').2.2 hy'
  obtain ⟨hn, -, hal, -⟩ := global_ok hgy
  obtain ⟨hn', -, hal', hini'⟩ := global_ok hgy'
  rw [hn, hn', cfg_symOfRef_refOf, cfg_symOfRef_refOf] at hsym
  have hs := mem_syms hP (global_unitSyms (u := u) hg hk)
  have h1 := mem_objDecls hP hg
  have h2 := mem_objDecls hP' hg'
  rw [← hsym] at h2
  have hdef : (u', g') ∈ (srcL ps).objDefs (C.symOf u g.symbol g.linkage) := objDefs_iff.2 ⟨h2, hini'.1 hi⟩
  have hd : g.align ∣ g'.align := hwf.alignDef _ hs _ hdef _ h1
  rw [hal, hal']
  rw [hal'] at hpos
  exact ⟨Nat.pos_of_dvd_of_pos hd hpos, hd⟩

theorem oneKind_of (hl : ps.mapM lower = .ok lcs) (hwf : (srcL ps).WF) :
    ∀ (u u' : Nat) (un un' : Mx.Unit) (y : Lc.Global) (r : SymRef), (((lcs.map linearise).map select).map Regalloc.unit)[u]? = some un →
      (((lcs.map linearise).map select).map Regalloc.unit)[u']? = some un' → y ∈ un.globals →
      (r ∈ un'.decls.map (·.name) ∨ r ∈ un'.funcs.map (·.name)) → Cfg.symOfRef u y.name ≠ Cfg.symOfRef u' r := by
  intro u u' un un' y r hu hu' hy hr heq
  obtain ⟨P, U, hP, hU, hlow, rfl⟩ := unit_of hl hu
  obtain ⟨P', U', hP', hU', hlow', rfl⟩ := unit_of hl hu'
  have hunit' := (lower_ok hlow').2.2
  obtain ⟨g, hg, hk, hgy⟩ := global_of_mem (lower_ok hlow).2.2 hy
  obtain ⟨hn, -, -, -⟩ := global_ok hgy
  have : ∃ f ∈ P'.functions.toList, r = refOf f.symbol f.linkage := by
    rcases hr with hr | hr
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hr
      obtain ⟨f, hf, -, -, -, hname⟩ := decl_of_mem hunit' hd
      exact ⟨f, hf, hname⟩
    · obtain ⟨fn, hfn, rfl⟩ := List.mem_map.1 hr
      rw [(unit_select_linearise U').2.2] at hfn
      obtain ⟨lf, hlf, rfl⟩ := List.mem_map.1 hfn
      obtain ⟨f, hf, b, -, hfb⟩ := funcsOf_mem_right (unit_funcs hunit') lf hlf
      exact ⟨f, hf, (func_inv hfb).1⟩
  obtain ⟨f, hf, rfl⟩ := this
  rw [hn, cfg_symOfRef_refOf, cfg_symOfRef_refOf] at heq
  have hs := mem_syms hP (global_unitSyms (u := u) hg hk)
  have h1 := mem_objDecls hP hg
  have h2 := mem_funDecls hP' hf
  rw [← heq] at h2
  rcases hwf.oneKind _ hs with h | h
  · rw [h] at h1; cases h1
  · rw [h] at h2; cases h2

/-- The lowered units' interface has no object with a volatile part
(`Open.volsOf`; `Lower.global` refuses one, `global_noVol`). -/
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

/-- **`IfaceMx` of the lowered, linearised, selected and allocated units**, with the
C units' interface (`Open.ifaceOf`, with the options' unit tags). -/
theorem ifaceMx (hl : ps.mapM lower = .ok lcs)
    (he : (os.zip (((lcs.map linearise).map select).map Regalloc.unit)).mapM (fun p => emit p.1 p.2 spillAll) = .ok objs)
    (hlen : os.length = (((lcs.map linearise).map select).map Regalloc.unit).length) (hwf : (srcL ps).WF) :
    IfaceMx os (((lcs.map linearise).map select).map Regalloc.unit)
      (VerifiedCC.Target.Open.ifaceOf (srcL ps) (os.map (·.unitTag))) where
  entries := entries_of hl
  extDecl := extDecl_of hl hwf
  callDecl := callDecl_of he hlen
  declExt := declExt_of hl hwf
  objDecl := objDecl_of hl
  objLocalDef := objLocalDef_of hl hwf
  sameSize := sameSize_of hl hwf
  alignDiv := alignDiv_of hl hwf he hlen
  oneKind := oneKind_of hl hwf
  noVol := vols_of hl _

end VerifiedCC.Proof.Iface
