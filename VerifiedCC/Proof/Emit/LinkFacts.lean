/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.PlacedLink
import VerifiedCC.Proof.Emit.ForeignPlace
import VerifiedCC.Proof.Emit.SimCallIn

/-!
# The calls' link facts (`CallPlaced.direct`, `CallPlaced.indirect`)

From the functions' labels (`FuncLabels`, proved of the link's
placement by `funcLabels`):

* **direct calls** (`callDirect_of`): the call's label (`callLabel`:
  the alias of a function of its own unit that has one, otherwise the
  callee's `symLabel`) resolves to the entry of the callee
  `Mx.findDirect` finds;
* **indirect calls** (`callIndirect_of`): the function symbol at the
  called address (`Mx.symAt`) of a function the units define is at its
  label's address under `Emit.layout`, which is its entry's.
-/

set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

variable {prof : VerifiedCC.Target.Link.Profile}

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

variable {al : Mx.Func → Assignment}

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

/-- **`CallPlaced.direct`** from the functions' labels: the call's label
(`callLabel`) is the callee's label, or the alias of the unit's own
function, at the same entry. -/
theorem callDirect_of {E : ECtx} (hFL : FuncLabels E) :
    ∀ u f u' fn, Mx.findDirect E.P u f = some (u', fn) →
      ∃ un, E.P[u']? = some un ∧ fn ∈ un.funcs ∧
        E.I.base.exe.labels.label? (callLabel (E.opts u) (E.fns u) f) =
          some (E.addr (E.pl.entry u' (un.funcs.idxOf fn))) := by
  intro u f u' fn h
  obtain ⟨⟨un, hu, hf⟩, hs⟩ := mx_findDef_spec h
  refine ⟨un, hu, hf, ?_⟩
  have hsym : E.I.base.exe.labels.label? (symLabel (E.opts u) f) =
      some (E.addr (E.pl.entry u' (un.funcs.idxOf fn))) := by
    rw [← symLabel_of_symOfRef E.opts hs]
    exact (hFL u' un _ fn hu (getElem?_idxOf hf)).1
  unfold callLabel
  split
  · next hc =>
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    obtain ⟨hA, hm⟩ := hc
    cases hU : E.P[u]? with
    | none => simp [ECtx.fns, fnsOf, hU] at hm
    | some uu =>
      rw [ECtx.fns_of hU] at hm ⊢
      obtain ⟨f', hget, hname⟩ := funcNames_idxOf hm
      have hfl := hFL u uu _ f' hU hget
      rw [hname] at hfl
      exact (hfl.2 hA).trans (hfl.1.symm.trans hsym)
  · exact hsym

/-! ## Indirect calls -/

theorem mx_symAt_addr {P : List Mx.Unit} {FL : Bridge.FlatLayout} {x : Nat} {s : C.Sym}
    (h : Mx.symAt P FL x = some s) : FL.symAddr s = some x := by
  unfold Mx.symAt at h
  obtain ⟨⟨s', n⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  have := List.find?_some hf
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this.2

/-- The linked name of a symbol of unit `u` is its label, if the unit
defines the label when the symbol is internal. -/
theorem symName_of {os : List Opts} {ms : List Mx.Unit} {objs : List Obj}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) (g : SymRef)
    (hdef : g.internal = true → ∀ o, objs[u]? = some o → symLabel (optsOf os u) g ∈ o.labels) :
    Emit.symName objs (Cfg.symOfRef u g) = some (symLabel (optsOf os u) g) := by
  obtain ⟨o, ho, heo⟩ := objs_get os ms objs he hl u un hu
  have hd := hdef
  unfold Cfg.symOfRef symLabel at *
  cases hg : g.internal
  · rfl
  · have hm := hd hg o ho
    simp only [hg, ite_true] at hm
    simp only [ite_true, Emit.symName, ho, Option.bind_some, emit_tag heo]
    simp [hm]

/-- A name `Emit.symName` gives a symbol of unit `u` is its label. -/
theorem symName_some {os : List Opts} {ms : List Mx.Unit} {objs : List Obj}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) (g : SymRef) {n : String}
    (h : Emit.symName objs (Cfg.symOfRef u g) = some n) : n = symLabel (optsOf os u) g := by
  obtain ⟨o, ho, heo⟩ := objs_get os ms objs he hl u un hu
  unfold Cfg.symOfRef symLabel at *
  cases hg : g.internal
  · simp only [hg, Emit.symName, Option.some.injEq, Bool.false_eq_true, ite_false] at h ⊢
    exact h.symm
  · simp only [hg, ite_true, Emit.symName, ho, Option.bind_some, emit_tag heo] at h ⊢
    split at h
    · cases h; rfl
    · cases h

/-! ## The functions' labels are distinct (`FuncLabelsDistinct`) -/

theorem perm_insertBy {α : Type} (key : α → Nat) (x : α) : ∀ l : List α, (Link.insertBy key x l).Perm (x :: l)
  | [] => .refl _
  | y :: ys => by
    unfold Link.insertBy
    split
    · exact .refl _
    · exact ((perm_insertBy key x ys).cons y).trans (.swap x y ys)

theorem perm_sortBy {α : Type} (key : α → Nat) : ∀ l : List α, (Link.sortBy key l).Perm l
  | [] => .refl _
  | x :: xs => by
    show (Link.insertBy key x (Link.sortBy key xs)).Perm (x :: xs)
    exact (perm_insertBy key x _).trans ((perm_sortBy key xs).cons x)

/-- A function's code defines its symbol's label. -/
theorem symLabel_mem_emitFunc (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) :
    (.label (symLabel o f.name) : Directive) ∈ emitFunc o fns fi f a := by
  unfold emitFunc entryLabels; simp

theorem sublist_map_flatMap {α β : Type} (h : α → β) (F : α → List β) :
    ∀ l : List α, (∀ x ∈ l, h x ∈ F x) → (l.map h).Sublist (l.flatMap F)
  | [], _ => .slnil
  | x :: xs, hm => by
    simp only [List.map_cons, List.flatMap_cons]
    exact (List.singleton_sublist.mpr (hm x (.head _))).append
      (sublist_map_flatMap h F xs fun y hy => hm y (.tail _ hy))

/-- **The labels of a unit's functions, in order, among its `.text`
section's labels.** -/
theorem text_labels (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment) (hne : u.funcs ≠ []) :
    ∃ s ∈ (emitUnit o u alloc).sections, (u.funcs.map fun f => symLabel o f.name).Sublist (dirLabels s.dirs) := by
  obtain ⟨f0, hf0⟩ : ∃ f0, u.funcs[0]? = some f0 := by
    cases h : u.funcs with
    | nil => exact absurd h hne
    | cons f fs => exact ⟨f, rfl⟩
  obtain ⟨s, hs, hk, -, -⟩ := section_of_func o u alloc hf0
  refine ⟨s, hs, ?_⟩
  -- the `.text` section is the lowering of the functions' code
  have hsec : s.dirs = (EItem.lower 0 (.dir (.label (startLabel o .text)) ::
        (u.funcs.zipIdx.map fun (x : Mx.Func × Nat) => (x.1, emitFunc o (funcNames u) x.2 x.1 (alloc x.1))).flatMap
          fun (x : Mx.Func × Code) => EItem.ofCode x.2)).2 := by
    simp only [emitUnit, List.mem_map, List.mem_filter] at hs
    obtain ⟨⟨k, lw⟩, ⟨⟨k', es⟩, ⟨hk', -⟩, hkl⟩, rfl⟩ := hs
    simp only [Prod.mk.injEq] at hkl
    obtain ⟨rfl, rfl⟩ := hkl
    simp only at hk; subst hk
    simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, List.mem_nil_iff, or_false] at hk'
    rcases hk' with ⟨-, rfl⟩
    rfl
  rw [hsec]
  generalize hC : (u.funcs.zipIdx.map fun (x : Mx.Func × Nat) => (x.1, emitFunc o (funcNames u) x.2 x.1 (alloc x.1))) = C
  rw [show (EItem.dir (.label (startLabel o .text)) :: C.flatMap fun (x : Mx.Func × Code) => EItem.ofCode x.2) =
    EItem.ofCode ([.label (startLabel o .text)] ++ C.flatMap (·.2)) by simp [EItem.ofCode, List.map_flatMap],
    lower_ofCode, sized_append]
  simp only [sized, List.map_cons, List.map_nil, List.singleton_append]
  rw [show ∀ (l : Kraken.Label) (n : Nat) (post : List Link.SDir), dirLabels (⟨.label l, n⟩ :: post) = l :: dirLabels post
    from fun _ _ _ => by simp [dirLabels]]
  refine List.Sublist.cons _ ?_
  have hflat : dirLabels ((C.flatMap (·.2)).map fun d => ⟨d, dirSize d⟩) =
      u.funcs.zipIdx.flatMap fun (x : Mx.Func × Nat) =>
        dirLabels ((emitFunc o (funcNames u) x.2 x.1 (alloc x.1)).map fun d => ⟨d, dirSize d⟩) := by
    rw [← hC]
    simp only [List.flatMap_map, List.map_flatMap]
    unfold dirLabels
    rw [List.filterMap_flatMap]
  rw [hflat]
  have hm : (u.funcs.map fun f => symLabel o f.name) = u.funcs.zipIdx.map fun (x : Mx.Func × Nat) => symLabel o x.1.name := by
    conv => lhs; rw [← List.zipIdx_map_fst 0 u.funcs]
    rw [List.map_map]; rfl
  rw [hm]
  refine sublist_map_flatMap _ _ _ fun x _ => ?_
  unfold dirLabels
  exact List.mem_filterMap.mpr ⟨⟨_, _⟩, List.mem_map_of_mem (symLabel_mem_emitFunc o (funcNames u) x.2 x.1 (alloc x.1)), rfl⟩

/-- A function's label is a label of its unit's object. -/
theorem func_label_mem {o : Opts} {u : Mx.Unit} {obj : Obj} (h : emit o u al = .ok obj) {fn : Mx.Func}
    (hf : fn ∈ u.funcs) : symLabel o fn.name ∈ obj.labels := by
  obtain ⟨s, hs, hsub⟩ := text_labels o u al (List.ne_nil_of_mem hf)
  have hsec := (emit_ok_eq h).2.1
  unfold Obj.labels
  rw [hsec, List.mem_flatMap]
  exact ⟨s, hs, hsub.subset (List.mem_map_of_mem hf)⟩

/-- The linked name of a function of unit `u` is its label. -/
theorem symName_func {os : List Opts} {ms : List Mx.Unit} {objs : List Obj}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {fn : Mx.Func} (hf : fn ∈ un.funcs) :
    Emit.symName objs (Cfg.symOfRef u fn.name) = some (symLabel (optsOf os u) fn.name) :=
  symName_of he hl hu _ fun _ o ho => by
    obtain ⟨o', ho', heo⟩ := objs_get os ms objs he hl u un hu
    rw [ho] at ho'; cases ho'; exact func_label_mem heo hf

/-- **`CallPlaced.indirect`** of a link's context, from the functions'
labels. -/
theorem callIndirect_of {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {L : Link.Linked}
    {st : Link.Linked.Stack} {F : Open.Iface} {pl : Placement}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hFL : FuncLabels (ctxOf os ms al objs L st F pl)) :
    let E := ctxOf os ms al objs L st F pl
    ∀ (x : BitVec 64) sym u' fn, Mx.symAt E.P E.FL x.toNat = some sym →
      Mx.findDef E.P sym = some (u', fn) →
      ∃ un, E.P[u']? = some un ∧ fn ∈ un.funcs ∧ Int64.ofBitVec x = E.addr (E.pl.entry u' (un.funcs.idxOf fn)) := by
  intro E x sym u' fn hsym hdef
  obtain ⟨⟨un, hu, hf⟩, rfl⟩ := mx_findDef_spec hdef
  refine ⟨un, hu, hf, ?_⟩
  have ha := mx_symAt_addr hsym
  have hlab := (hFL u' un _ fn hu (getElem?_idxOf hf)).1
  have hu' : ms[u']? = some un := hu
  change ((Emit.symName objs (Cfg.symOfRef u' fn.name)).bind fun n => (L.addr n).map (·.toBitVec.toNat)) = _ at ha
  rw [symName_of he hl hu' _ (fun _ o ho => by
    obtain ⟨o', ho', heo⟩ := objs_get os ms objs he hl u' un hu'
    rw [ho] at ho'; cases ho'; exact func_label_mem heo hf), Option.bind_some] at ha
  change L.exe.labels.label? _ = _ at hlab
  rw [L.addr_eq] at hlab
  change L.addr (symLabel (optsOf os u') fn.name) = _ at hlab
  rw [hlab, Option.map_some, Option.some.injEq] at ha
  apply Int64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  exact ha.symm


theorem sublist_flatMap_of_mem {α β : Type} {f : α → List β} {x : α} :
    ∀ {l : List α}, x ∈ l → (f x).Sublist (l.flatMap f)
  | [], h => by cases h
  | y :: ys, h => by
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (sublist_flatMap_of_mem h).trans (List.sublist_append_right _ _)

/-- The labels of the `u`-th component, as the link places its pieces. -/
abbrev compLabels (cs : List Link.Component) (ci : Link.Component × Nat) : List Kraken.Label :=
  (ci.1.pieces.map fun p => Link.erase cs ci.2 p ci.1).flatMap Link.Piece.labels

/-- The labels of the linked pieces, by component, are distinct. -/
theorem compLabels_nodup {cs : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (hL : Link.link cs envRet prof = .ok L) (hwf : L.wfErrors = []) : (cs.zipIdx.flatMap (compLabels cs)).Nodup := by
  have h1 := wf_labels_nodup hwf
  rw [link_pieces hL] at h1
  rw [((perm_sortBy (·.base) _).flatMap_right Link.Piece.labels).nodup_iff, List.flatMap_assoc] at h1
  exact h1

/-- The labels of unit `u`'s functions, in order, among its component's. -/
theorem funcs_sub_compLabels {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length) (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L)
    (hcover : ∀ (u : Nat) (o : Obj) (b : List Nat), objs[u]? = some o → bases[u]? = some b → o.sections.length ≤ b.length)
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) (hne : un.funcs ≠ []) :
    ∃ c, (compsOf objs bases foreign)[u]? = some c ∧
      (un.funcs.map fun f => symLabel (optsOf os u) f.name).Sublist (compLabels (compsOf objs bases foreign) (c, u)) := by
  obtain ⟨o, ho, heo⟩ := objs_get os ms objs he hl u un hu
  obtain ⟨b, hbu, hc⟩ := comps_get (foreign := foreign) hb ho
  refine ⟨_, hc, ?_⟩
  obtain ⟨s, hs, hsub⟩ := text_labels (optsOf os u) un al hne
  rw [← (emit_ok_eq heo).2.1] at hs
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
  have hjb : j < b.length := by have := hcover u o b ho hbu; omega
  let p : Link.Piece := { foreign := false, kind := o.sections[j].kind, base := b[j], dirs := o.sections[j].dirs }
  have hpc : p ∈ (o.component b).pieces := by
    simp only [Object.component, List.mem_map]
    exact ⟨(o.sections[j], b[j]), List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩, rfl⟩
  have hstrong : ∀ d ∈ (o.component b).defs, d.weak = false := emit_defs_strong heo
  have herase : ((o.component b).pieces.map fun p => Link.erase (compsOf objs bases foreign) u p (o.component b)) =
      (o.component b).pieces.map fun p => { p with foreign := false } := by
    apply List.map_congr_left
    intro q _
    rw [erase_emitted hL hc hstrong]; rfl
  show List.Sublist _ (((o.component b).pieces.map _).flatMap _)
  rw [herase, List.flatMap_map]
  exact hsub.trans (sublist_flatMap_of_mem (f := fun q : Link.Piece => Link.Piece.labels { q with foreign := false }) hpc)

/-- **The functions of the units have distinct labels**
(`FuncLabelsDistinct`), from the link's `duplicateLabel` check: every
function's label is in its unit's linked `.text` piece. -/
theorem funcLabelsDistinct_of {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length) (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L)
    (hwf : L.wfErrors = [])
    (hcover : ∀ (u : Nat) (o : Obj) (b : List Nat), objs[u]? = some o → bases[u]? = some b → o.sections.length ≤ b.length) :
    FuncLabelsDistinct os ms := by
  intro u u' un un' fi fi' f f' hu hu' hf hf' heq
  have hne : ∀ {un : Mx.Unit} {fi : Nat} {f : Mx.Func}, un.funcs[fi]? = some f → un.funcs ≠ [] := by
    intro un fi f h h'; rw [h'] at h; simp at h
  obtain ⟨c, hc, hs⟩ := funcs_sub_compLabels he hl hb hL hcover hu (hne hf)
  obtain ⟨c', hc', hs'⟩ := funcs_sub_compLabels he hl hb hL hcover hu' (hne hf')
  have hx : symLabel (optsOf os u) f.name ∈ compLabels (compsOf objs bases foreign) (c, u) :=
    hs.subset (List.mem_map.mpr ⟨f, List.mem_of_getElem? hf, rfl⟩)
  have hy : symLabel (optsOf os u) f.name ∈ compLabels (compsOf objs bases foreign) (c', u') :=
    heq ▸ hs'.subset (List.mem_map.mpr ⟨f', List.mem_of_getElem? hf', rfl⟩)
  have hnd := compLabels_nodup hL hwf
  rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap] at hnd
  obtain ⟨hin, hpw⟩ := hnd
  have hlt : ∀ {u : Nat} {c : Link.Component}, (compsOf objs bases foreign)[u]? = some c →
      u < (compsOf objs bases foreign).zipIdx.length ∧ (compsOf objs bases foreign).zipIdx[u]? = some (c, u) := by
    intro u c h
    have hu : u < (compsOf objs bases foreign).length := by
      rcases Nat.lt_or_ge u (compsOf objs bases foreign).length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at h; cases h
    refine ⟨by simpa using hu, ?_⟩
    rw [List.getElem?_zipIdx, h]; simp
  rcases Nat.lt_trichotomy u u' with h | rfl | h
  · exfalso
    obtain ⟨h1, h1'⟩ := hlt hc; obtain ⟨h2, h2'⟩ := hlt hc'
    have := (List.pairwise_iff_getElem.mp hpw) u u' h1 h2 h
    rw [(List.getElem?_eq_some_iff.mp h1').2, (List.getElem?_eq_some_iff.mp h2').2] at this
    exact this _ hx _ hy rfl
  · refine ⟨rfl, ?_⟩
    rw [hu] at hu'; cases hu'
    have hnd1 := (List.nodup_iff_pairwise_ne.mpr (hin (c, u) (List.mem_of_getElem? (hlt hc).2))).sublist hs
    have hfl : fi < un.funcs.length := (List.getElem?_eq_some_iff.mp hf).1
    have hfl' : fi' < un.funcs.length := (List.getElem?_eq_some_iff.mp hf').1
    have hgf : un.funcs[fi] = f := (List.getElem?_eq_some_iff.mp hf).2
    have hgf' : un.funcs[fi'] = f' := (List.getElem?_eq_some_iff.mp hf').2
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem] at hnd1
    rcases Nat.lt_trichotomy fi fi' with h | h | h
    · exact (hnd1 fi fi' (by simpa using hfl) (by simpa using hfl') h (by simp only [List.getElem_map, hgf, hgf', heq])).elim
    · exact h
    · exact (hnd1 fi' fi (by simpa using hfl') (by simpa using hfl) h (by simp only [List.getElem_map, hgf, hgf', heq])).elim
  · exfalso
    obtain ⟨h1, h1'⟩ := hlt hc; obtain ⟨h2, h2'⟩ := hlt hc'
    have := (List.pairwise_iff_getElem.mp hpw) u' u h2 h1 h
    rw [(List.getElem?_eq_some_iff.mp h1').2, (List.getElem?_eq_some_iff.mp h2').2] at this
    exact this _ hy _ hx rfl

/-! ## No read-only byte is writable (`StoreWritable`) -/

/-- The stack of a loaded image holds no read-only byte
(`X64.Loaded.readOnly`). -/
theorem stackRW_of_loaded {I : X64.Image} {s₀ : MachineState} (hld : X64.Loaded I s₀) :
    ∀ x, I.stackLo ≤ x → x < I.top → ¬ I.ReadOnlyAt x := by
  rintro x h1 h2 ⟨r, hr, hr1, hr2⟩
  have := hld.readOnly r hr
  have := hld.order
  omega

/-- The read-only ranges of a link with its RELRO ranges set to `r` (as
`Link.link` sets them on success): the `.rodata` ranges, then `r`. -/
theorem relro_set_readOnly (L : Link.Linked) (r : List (Nat × Nat)) (e : Kraken.Label) (st : Link.Linked.Stack) :
    (({ L with relro := r, envRet := e } : Link.Linked).toImage st).readOnly = L.hulls .rodata ++ r := rfl

/-- Setting the RELRO ranges and the return label moves no label. -/
theorem relro_set_addr (L : Link.Linked) (r : List (Nat × Nat)) (e l : Kraken.Label) :
    ({ L with relro := r, envRet := e } : Link.Linked).addr l = L.addr l := rfl

/-- An object one of our units may modify lies outside the image's
read-only data: the `.rodata` hull (`Link.LinkError.readOnlyObject`) and
the kept `PT_GNU_RELRO` ranges (`Link.Linked.relroKept`, which drops
every range such an object meets). -/
theorem link_writable_not_readOnly {cs : List Link.Component} {envRet : Kraken.Label} {L : Link.Linked}
    (h : Link.link cs envRet prof = .ok L) {c : Link.Component} (hc : c ∈ cs) (hf : c.foreign = false)
    {l : Kraken.Label} {n : Nat} (hw : (l, n) ∈ c.writable) {a : Int64} (ha : L.addr l = some a)
    (st : Link.Linked.Stack) {y : Nat} (hy1 : a.toBitVec.toNat ≤ y) (hy2 : y < a.toBitVec.toNat + L.writableSize l n) :
    ¬ (L.toImage st).ReadOnlyAt y := by
  have key : ∀ (b : Prop) [Decidable b] (x : Link.Linked) (e : List Link.LinkError),
      (if b then Except.ok x else Except.error e) = Except.ok L → b ∧ x = L := by
    intro b _ x e h
    by_cases hb : b
    · simp [hb] at h; exact ⟨hb, h⟩
    · simp [hb] at h
  unfold Link.link at h
  obtain ⟨he, hL⟩ := key _ _ _ h
  simp only [List.isEmpty_iff, List.append_eq_nil_iff] at he
  have hro := he.2
  subst hL
  dsimp only [Link.Linked.writableSize, Link.Linked.objSymSize] at hy2
  have hmem : (l, n) ∈ (cs.filter (!·.foreign)).flatMap Link.Component.writable := List.mem_flatMap.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [hf]⟩, hw⟩
  rw [relro_set_addr] at ha
  rintro ⟨r, hr, h1, h2⟩
  rw [relro_set_readOnly] at hr
  simp only [List.mem_append] at hr
  rcases hr with hr | hr
  · obtain ⟨hne, hs1, hs2⟩ := hulls_sub_hull he.1.1.2 hr
    simp only [hne, ↓reduceIte, List.filterMap_eq_nil_iff] at hro
    have := hro (l, n) hmem
    simp only [ha] at this
    split at this
    · dsimp only [Link.Linked.writableSize, Link.Linked.objSymSize] at *; omega
    · cases this
  · -- A kept range meets no object our units may modify
    -- (`Linked.relroKept`).
    rw [Link.Linked.relroKept_eq] at hr
    obtain ⟨-, hk⟩ := List.mem_filter.mp hr
    simp only [List.all_eq_true] at hk
    rw [Link.Linked.writableExtents_eq] at hk
    have := hk (a.toBitVec.toNat, a.toBitVec.toNat + Link.Linked.writableSize _ l n)
      (List.mem_filterMap.mpr ⟨(l, n), hmem, by rw [Option.map_eq_some_iff]; exact ⟨a, ha, rfl⟩⟩)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    dsimp only [Link.Linked.writableSize, Link.Linked.objSymSize] at *; omega

theorem emit_writable {o : Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj}
    (h : emit o u alloc = .ok obj) : obj.writable = (emitUnit o u alloc).writable := by
  unfold emit at h
  simp only [] at h
  split at h
  · split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h
  · cases h

/-- The access instruction a volatile-access entry `acc` labels: the
read (`loadAt`) or the final write (`storeAt`) of `acc.bytes` bytes,
as `acc.write` says. -/
def VolAccInstr (acc : Link.VolAcc) (i : _root_.Instr) : Prop :=
  ∃ w : Bits, acc.bytes = w.bytes ∧
    (acc.write = false ∧ loadAt w .rax = [.instr i] ∨ acc.write = true ∧ storeAt w = [.instr i])

/-- An entry of a block's table is the label of one of its volatile
accesses, at its position. -/
theorem blockVols_spec {o : Opts} {fi : Nat} {l : IR.Label} {lab : String} {acc : Link.VolAcc} :
    ∀ {j : Nat} {is : List Mx.Instr}, (lab, acc) ∈ blockVols o fi l j is →
      ∃ k i, is[k]? = some i ∧ lab = volLabel o fi l (j + k) ∧ volAccOf i = some acc
  | _, [], h => by simp [blockVols] at h
  | j, i :: is, h => by
    simp only [blockVols_cons, List.mem_append] at h
    rcases h with h | h
    · cases hv : volAccOf i with
      | none => simp [hv] at h
      | some acc' =>
        simp only [hv, Option.map_some, Option.toList_some, List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨0, i, rfl, rfl, hv⟩
    · obtain ⟨k, i', hk, hl, ha⟩ := blockVols_spec h
      exact ⟨k + 1, i', by simpa using hk, by rw [hl]; congr 1; omega, ha⟩

/-- The code of a volatile access at position `j` of block `l`: its
label, then its access instruction. -/
theorem instrAt_vol (c : SCtx) (l : IR.Label) (j : Nat) {i : Mx.Instr} {acc : Link.VolAcc}
    (h : volAccOf i = some acc) :
    ∃ pre i' post, c.instrAt l j i = pre ++ .label (volLabel c.o c.fi l j) :: .instr i' :: post ∧
      VolAccInstr acc i' := by
  cases i <;> simp only [volAccOf, reduceCtorEq, Option.some.injEq] at h <;> subst h
  case vload w d a =>
    obtain ⟨i', hi'⟩ : ∃ i', loadAt w .rax = [.instr i'] := by cases w <;> exact ⟨_, rfl⟩
    refine ⟨c.addr a, i', zext w .rax ++ c.stV d .rax, ?_, w, rfl, .inl ⟨rfl, hi'⟩⟩
    simp [SCtx.instrAt, hi']
  case vstore w a o =>
    obtain ⟨i', hi'⟩ : ∃ i', storeAt w = [.instr i'] := by cases w <;> exact ⟨_, rfl⟩
    refine ⟨c.ldOp w .rax o ++ c.addr a, i', [], ?_, w, rfl, .inr ⟨rfl, hi'⟩⟩
    simp [SCtx.instrAt, hi']

theorem bodyFrom_vol (c : SCtx) (l : IR.Label) {acc : Link.VolAcc} :
    ∀ {j k : Nat} {is : List Mx.Instr} {i : Mx.Instr}, is[k]? = some i → volAccOf i = some acc →
      ∃ pre i' post, c.bodyFrom l j is = pre ++ .label (volLabel c.o c.fi l (j + k)) :: .instr i' :: post ∧
        VolAccInstr acc i'
  | _, _, [], _, h, _ => by simp at h
  | j, 0, i :: is, i₀, h, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    obtain ⟨pre, i', post, he, hacc⟩ := instrAt_vol c l j hv
    exact ⟨pre, i', post ++ c.bodyFrom l (j + 1) is, by simp [SCtx.bodyFrom_cons, he], hacc⟩
  | j, k + 1, i :: is, i₀, h, hv => by
    obtain ⟨pre, i', post, he, hacc⟩ := bodyFrom_vol c l (j := j + 1) (k := k) (by simpa using h) hv
    refine ⟨c.instrAt l j i ++ pre, i', post, ?_, hacc⟩
    rw [show j + (k + 1) = j + 1 + k by omega]
    simp [SCtx.bodyFrom_cons, he]

theorem blocksCode_vol (c : SCtx) {lab : String} {acc : Link.VolAcc} :
    ∀ {n : Nat} {bs : List (IR.Label × Mx.Block)}, (lab, acc) ∈ bs.flatMap (fun lb => blockVols c.o c.fi lb.1 0 lb.2.body) →
      ∃ pre i post, blocksCode c n bs = pre ++ .label lab :: .instr i :: post ∧ VolAccInstr acc i
  | _, [], h => by simp at h
  | n, lb :: bs, h => by
    rw [List.flatMap_cons, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨k, i, hk, rfl, hv⟩ := blockVols_spec h
      obtain ⟨pre, i', post, he, hacc⟩ := bodyFrom_vol c lb.1 (j := 0) hk hv
      refine ⟨[.label (blockLabel c.o c.fi lb.1)] ++ pre, i', post ++ (c.term n lb.2.term).1 ++ blocksCode c (n + 2) bs,
        ?_, hacc⟩
      simp [blocksCode, blockCode, he]
    · obtain ⟨pre, i, post, he, hacc⟩ := blocksCode_vol c (n := n + 2) h
      exact ⟨blockCode c n lb ++ pre, i, post, by simp [blocksCode, he], hacc⟩

/-- **An emitted unit's table of volatile accesses** is `unitVols`. -/
theorem emit_vols_eq {o : Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj}
    (h : emit o u alloc = .ok obj) : obj.vols = unitVols o u := by
  unfold emit at h
  simp only [] at h
  split at h
  · split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h
  · cases h

/-- **Every entry of an emitted unit's table of volatile accesses labels
its access** (`Link.Component.vols`): its label is a label of the
unit's `.text` section, immediately followed there by the access's
instruction, which reads (`loadAt`) or, for a write, writes
(`storeAt`) the entry's number of bytes. -/
theorem emit_vols {o : Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj}
    (h : emit o u alloc = .ok obj) {lab : String} {acc : Link.VolAcc} (hm : (lab, acc) ∈ obj.vols) :
    ∃ s ∈ obj.sections, s.kind = .text ∧ ∃ pre i post,
      s.dirs.map (·.directive) = pre ++ .label lab :: .instr i :: post ∧ VolAccInstr acc i := by
  rw [emit_vols_eq h] at hm
  unfold unitVols at hm
  obtain ⟨⟨f, fi⟩, hfm, hm⟩ := List.mem_flatMap.mp hm
  have hf : u.funcs[fi]? = some f := List.mk_mem_zipIdx_iff_getElem?.mp hfm
  let c := sctxOf o (funcNames u) fi f (alloc f)
  have hm' : (lab, acc) ∈ f.blocks.flatMap (fun lb => blockVols c.o c.fi lb.1 0 lb.2.body) := hm
  obtain ⟨pre, i, post, hb, hacc⟩ := blocksCode_vol c (n := 0) hm'
  obtain ⟨s, hs, hk, -, spre, spost, hd⟩ := section_of_func o u alloc hf
  refine ⟨s, (emit_ok_eq h).2.1 ▸ hs, hk,
    (.label (startLabel o .text) :: spre.map (·.directive)) ++ (entryLabels o fi f ++
      prologue c.toFCtx f.params f.pflt ++ jumpTo (blockLabel o fi f.entry) ++ pre), i,
    post ++ trampsCode c 0 f.blocks ++ [.label (endLabel o fi)] ++ spost.map (·.directive), ?_, hacc⟩
  have hsz : ∀ x : Code, (sized x).map (·.directive) = x := fun x => by simp [sized, Function.comp_def]
  have hb' : blocksCode (sctxOf o (funcNames u) fi f (alloc f)) 0 f.blocks =
      pre ++ .label lab :: .instr i :: post := hb
  rw [hd]
  simp only [List.map_cons, List.map_append, hsz, emitFunc_eq, hb']
  simp
  rfl

/-- **`StoreWritable` of a link's context**: the stack is not read-only
(the loader), our modifiable objects are not (the link), and the
environment's live allocations hold no read-only byte (`HeapRO`). -/
theorem storeWritable_of {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked} {st : Link.Linked.Stack}
    {F : Open.Iface} {pl : Placement} {s₀ : MachineState}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length) (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L)
    (hlo : Open.LinkLoaded L st F s₀ prof) : StoreWritable (ctxOf os ms al objs L st F pl) := by
  have hld := hlo.link.loaded
  intro h y hH hro
  unfold Mx.writable
  simp only [Bool.or_eq_false_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- the stack
    simp only [decide_eq_false_iff_not]
    rintro ⟨h1, h2⟩
    exact stackRW_of_loaded hld y h1 h2 hro
  · -- our modifiable objects
    rw [Bool.eq_false_iff]
    intro hany
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hany
    obtain ⟨⟨un, i⟩, hz, g, hg, hgro, hcov⟩ := hany
    have hu : ms[i]? = some un := by simpa [ctxOf] using List.mem_zipIdx_iff_getElem?.mp hz
    obtain ⟨o, ho, heo⟩ := objs_get os ms objs he hl i un hu
    obtain ⟨b, -, hc⟩ := comps_get (foreign := foreign) hb ho
    simp only [ctxOf, Emit.layout, Bridge.FlatLayout.covExt] at hcov
    cases hsn : Emit.symName objs (Cfg.symOfRef i g.name) with
    | none => rw [hsn] at hcov; simp [Bridge.Flat.covers] at hcov
    | some n =>
    have hn := symName_some he hl hu g.name hsn
    subst hn
    rw [hsn, Option.bind_some] at hcov
    cases ha : L.addr (symLabel (optsOf os i) g.name) with
    | none => rw [ha] at hcov; simp [Bridge.Flat.covers] at hcov
    | some a =>
      rw [ha] at hcov
      have hw : (symLabel (optsOf os i) g.name, g.size) ∈ (o.component b).writable := by
        show _ ∈ o.writable
        rw [emit_writable heo]
        simp only [emitUnit, List.mem_map, List.mem_filter]
        exact ⟨g, ⟨hg, by simp [hgro]⟩, rfl⟩
      -- The byte is in `g`'s extent, or in its layout extent (`FlatLayout.ext`,
      -- #1207), which the link checks by the larger of the two
      -- (`Link.Linked.writableSize`).
      suffices hy : a.toBitVec.toNat ≤ y ∧ y < a.toBitVec.toNat + L.writableSize (symLabel (optsOf os i) g.name) g.size from
        link_writable_not_readOnly hL (List.mem_of_getElem? hc) rfl hw ha st hy.1 hy.2 hro
      simp only [Option.map_some, Bridge.Flat.covers, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hcov
      rcases hcov with hcov | ⟨⟨s', n'⟩, hm, hs', hcov⟩
      · exact ⟨hcov.1, Nat.lt_of_lt_of_le hcov.2 (Nat.add_le_add_left (Nat.le_max_left _ _) _)⟩
      · obtain ⟨l, e, rfl, -, hlk⟩ := Emit.mem_extOf.mp hm
        have hint : g.name.internal = false := by
          cases hgi : g.name.internal
          · rfl
          · simp [Cfg.symOfRef, hgi] at hs'
        have hlab : symLabel (optsOf os i) g.name = l := by
          simp [Cfg.symOfRef, hint] at hs'; simp [symLabel, hint, hs']
        rw [hlab]
        have hle : n' ≤ L.writableSize l g.size := by
          rcases mem_effObjs (mem_of_lookup_eq hlk) with ⟨al', hmo⟩ | ⟨-, -, -, hsz⟩
          · obtain ⟨m, hsz, hnm⟩ := objs_le_symSize hlo.declsFit hlo.objsFit hmo
            unfold Link.Linked.writableSize
            rw [← Emit.symSize_eq_objSymSize, hsz]
            exact Nat.le_trans hnm (Nat.le_max_right _ _)
          · unfold Link.Linked.writableSize
            rw [← Emit.symSize_eq_objSymSize, hsz]
            exact Nat.le_max_right _ _
        omega
  · -- the environment's live allocations
    simp only [Bool.and_eq_false_iff]
    left
    rw [Bool.eq_false_iff]
    intro hin
    simp only [Bridge.Flat.inHeap, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hin
    obtain ⟨r, hr, h1, h2⟩ := hin
    exact hH r hr y h1 h2 hro

/-- **A function the flat layout finds at an address is placed there**
(`EntryIface.entry`): its label is at its entry (`FuncLabels`), and the
layout puts it at its label's address. -/
theorem findByAddr_entry_of {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {L : Link.Linked}
    {st : Link.Linked.Stack} {F : Open.Iface} {pl : Placement}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hFL : FuncLabels (ctxOf os ms al objs L st F pl)) :
    let E := ctxOf os ms al objs L st F pl
    ∀ (pc : Int64) (u : Nat) (fn : Mx.Func), Mx.findByAddr E.P E.FL pc.toBitVec.toNat = some (u, fn) →
      ∃ un, E.P[u]? = some un ∧ fn ∈ un.funcs ∧ pc = E.addr (E.pl.entry u (un.funcs.idxOf fn)) := by
  intro E pc u fn h
  obtain ⟨un, hu, hf⟩ := mx_mem_funcsOf (List.mem_of_find?_eq_some h)
  refine ⟨un, hu, hf, ?_⟩
  have ha : E.FL.symAddr (Cfg.symOfRef u fn.name) = some pc.toBitVec.toNat := by
    simpa using List.find?_some h
  have hlab := (hFL u un _ fn hu (getElem?_idxOf hf)).1
  have hu' : ms[u]? = some un := hu
  change ((Emit.symName objs (Cfg.symOfRef u fn.name)).bind fun n => (L.addr n).map (·.toBitVec.toNat)) = _ at ha
  rw [symName_of he hl hu' _ (fun _ o ho => by
    obtain ⟨o', ho', heo⟩ := objs_get os ms objs he hl u un hu'
    rw [ho] at ho'; cases ho'; exact func_label_mem heo hf), Option.bind_some] at ha
  change L.exe.labels.label? _ = _ at hlab
  rw [L.addr_eq] at hlab
  change L.addr (symLabel (optsOf os u) fn.name) = _ at hlab
  rw [hlab, Option.map_some, Option.some.injEq] at ha
  exact Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq ha.symm)

/-- **The ABI relation's addresses are the image's** (`ExtIntercepted.addr`). -/
theorem abiAddr_ctxOf (os : List Opts) (ms : List Mx.Unit) (objs : List Obj) (L : Link.Linked)
    (st : Link.Linked.Stack) (F : Open.Iface) (pl : Placement) :
    let E := ctxOf os ms al objs L st F pl
    ∀ l pc, E.I.base.addr l = some pc → E.abiAddr l = some pc.toBitVec.toNat := by
  intro E l pc h
  change L.exe.labels.label? l = _ at h
  rw [L.addr_eq] at h
  show Open.addrNat L l = _
  simp [Open.addrNat, h]

end VerifiedCC.Proof.Emit
