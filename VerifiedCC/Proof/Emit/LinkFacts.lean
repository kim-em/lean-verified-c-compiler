/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.PlacedLink
import VerifiedCC.Proof.Emit.SimCallIn

/-!
# The calls' link facts (`CallPlaced.direct`, `CallPlaced.indirect`)

From the functions' labels (`FuncLabels`, proved of the link's
placement by `funcLabels`):

* **direct calls** (`callDirect_of`): the callee `Mx.findDirect` finds
  has the call's label (`symLabel`), which resolves to its entry;
* **indirect calls** (`callIndirect_of`): the function symbol at the
  called address (`Mx.symAt`) of a function the units define is at its
  label's address under `Emit.layout`, which is its entry's.
-/

set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

/-! ## The units' functions -/

theorem mx_mem_funcsOf {P : List Mx.Unit} {u : Nat} {fn : Mx.Func} (h : (u, fn) ∈ Mx.funcsOf P) :
    ∃ un, P[u]? = some un ∧ fn ∈ un.funcs := by
  unfold Mx.funcsOf at h
  simp only [List.mem_flatMap, List.mem_map] at h
  obtain ⟨⟨g, u'⟩, hm, x, hx, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [List.mem_zipIdx_iff_getElem?] at hm
  exact ⟨g, by simpa using hm, hx⟩

theorem mx_findDef_spec {P : List Mx.Unit} {s : C.Sym} {u : Nat} {fn : Mx.Func} (h : Mx.findDef P s = some (u, fn)) :
    (∃ un, P[u]? = some un ∧ fn ∈ un.funcs) ∧ Cfg.symOfRef u fn.name = s := by
  unfold Mx.findDef at h
  refine ⟨mx_mem_funcsOf (List.mem_of_find?_eq_some h), ?_⟩
  simpa using List.find?_some h

/-- Two references to one symbol have one label. -/
theorem symLabel_of_symOfRef (opts : Nat → Opts) {u u' : Nat} {g f : SymRef}
    (h : Cfg.symOfRef u' g = Cfg.symOfRef u f) : symLabel (opts u') g = symLabel (opts u) f := by
  unfold Cfg.symOfRef at h
  unfold symLabel
  cases hg : g.internal <;> cases hf : f.internal <;> simp only [hg, hf, Bool.false_eq_true, ite_false, ite_true,
    C.Sym.mk.injEq, reduceCtorEq, false_and, Option.some.injEq] at h ⊢
  · exact h.2
  · rw [h.1, h.2]

/-! ## Direct calls -/

/-- **`CallPlaced.direct`** from the functions' labels. -/
theorem callDirect_of {E : ECtx} (hFL : FuncLabels E) :
    ∀ u f u' fn, Mx.findDirect E.P u f = some (u', fn) →
      ∃ un, E.P[u']? = some un ∧ fn ∈ un.funcs ∧
        E.I.base.exe.labels.label? (symLabel (E.opts u) f) = some (E.addr (E.pl.entry u' (un.funcs.idxOf fn))) := by
  intro u f u' fn h
  obtain ⟨⟨un, hu, hf⟩, hs⟩ := mx_findDef_spec h
  refine ⟨un, hu, hf, ?_⟩
  rw [← symLabel_of_symOfRef E.opts hs]
  exact hFL u' un _ fn hu (getElem?_idxOf hf)

/-! ## Indirect calls -/

theorem mx_symAt_addr {P : List Mx.Unit} {FL : Bridge.FlatLayout} {x : Nat} {s : C.Sym}
    (h : Mx.symAt P FL x = some s) : FL.symAddr s = some x := by
  unfold Mx.symAt at h
  obtain ⟨⟨s', n⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  have := List.find?_some hf
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this.2

/-- The linked name of a symbol of unit `u` is its label. -/
theorem symName_of {os : List Opts} {ms : List Mx.Unit} {objs : List Obj}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 spillAll) = .ok objs) (hl : os.length = ms.length)
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) (g : SymRef) :
    Emit.symName objs (Cfg.symOfRef u g) = some (symLabel (optsOf os u) g) := by
  obtain ⟨o, ho, heo⟩ := objs_get os ms objs he hl u un hu
  unfold Cfg.symOfRef symLabel
  cases hg : g.internal
  · rfl
  · simp only [ite_true, Emit.symName, ho, Option.map_some, emit_tag heo]

/-- **`CallPlaced.indirect`** of a link's context, from the functions'
labels. -/
theorem callIndirect_of {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {L : Link.Linked}
    {st : Link.Linked.Stack} {F : Open.Iface} {pl : Placement}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 spillAll) = .ok objs) (hl : os.length = ms.length)
    (hFL : FuncLabels (ctxOf os ms objs L st F pl)) :
    let E := ctxOf os ms objs L st F pl
    ∀ (x : BitVec 64) sym u' fn, Mx.symAt E.P E.FL x.toNat = some sym →
      Mx.findDef E.P sym = some (u', fn) →
      ∃ un, E.P[u']? = some un ∧ fn ∈ un.funcs ∧ Int64.ofBitVec x = E.addr (E.pl.entry u' (un.funcs.idxOf fn)) := by
  intro E x sym u' fn hsym hdef
  obtain ⟨⟨un, hu, hf⟩, rfl⟩ := mx_findDef_spec hdef
  refine ⟨un, hu, hf, ?_⟩
  have ha := mx_symAt_addr hsym
  have hlab := hFL u' un _ fn hu (getElem?_idxOf hf)
  have hu' : ms[u']? = some un := hu
  change ((Emit.symName objs (Cfg.symOfRef u' fn.name)).bind fun n => (L.addr n).map (·.toBitVec.toNat)) = _ at ha
  rw [symName_of he hl hu', Option.bind_some] at ha
  change L.exe.labels.label? _ = _ at hlab
  rw [L.addr_eq] at hlab
  change L.addr (symLabel (optsOf os u') fn.name) = _ at hlab
  rw [hlab, Option.map_some, Option.some.injEq] at ha
  apply Int64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  exact ha.symm

end VerifiedCC.Proof.Emit
