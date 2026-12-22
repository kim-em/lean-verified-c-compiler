/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.EmitLayout
import VerifiedCC.Proof.Emit.SymPlace
import VerifiedCC.Proof.Emit.ForeignPlace
import VerifiedCC.Proof.Emit.LayoutWF
import VerifiedCC.Proof.Select.Syms
import VerifiedCC.Bridge.Inv

/-!
# The symbols' fields of `LayoutGaps`, and the units' symbols in the footprint

Every symbol of the units with an address is one of four kinds
(`symClass_of`): an object a unit defines, in our non-text piece of its
kind; a function a unit defines, in our `.text` piece; a foreign object
the units declare (`Open.Iface.objs`), inside a foreign data piece; a
foreign function the units declare (`Open.Iface.extNames`), inside a foreign
`.text` piece. From it, the `symAddr`, `sym`, `oneSize` and `disjoint`
fields of `LayoutGaps` (`symAddr_of`, `symBounds_of`, `oneSize_of`,
`disjoint_of`; `layoutGaps_of` assembles them with `globalAlign` given), and every byte of a symbol, or owned by the units, lies
in the loaded image's footprint (`symsInFootprint_of`).

Two of our definitions with one label are one symbol (`defLabel_inj`):
labels of distinct units are distinct (the link's duplicate-label
check), a unit's functions have distinct labels, and the labels of the
objects of one kind are those of its section, which are distinct.
-/

namespace VerifiedCC.Proof.Emit

variable {prof : VerifiedCC.Target.Link.Profile}

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

variable {al : Mx.Func → Assignment}

/-! ## Labels -/

theorem eq_of_nodup_flatMap {α β : Type} {f : α → List β} {x : β} :
    ∀ {l : List α}, (l.flatMap f).Nodup → ∀ {p q : α}, p ∈ l → q ∈ l → x ∈ f p → x ∈ f q → p = q
  | [], _, _, _, hp, _, _, _ => by cases hp
  | a :: t, h, p, q, hp, hq, hx, hy => by
    rw [List.flatMap_cons] at h
    obtain ⟨-, ht, hd⟩ := List.nodup_append.mp h
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact absurd rfl (hd x hx x (List.mem_flatMap.mpr ⟨q, hq', hy⟩))
    · exact absurd rfl (hd x hy x (List.mem_flatMap.mpr ⟨p, hp', hx⟩))
    · exact eq_of_nodup_flatMap ht hp' hq' hx hy

theorem labelRun_mem {L : Link.Linked} {l : Kraken.Label} {n : Nat} {p : Link.Piece} (h : LabelRunIn L l n p) :
    l ∈ p.labels := by
  obtain ⟨-, A, G, C, hd, -⟩ := h
  simp [Link.Piece.labels, hd, List.filterMap_append]

/-- Two runs of one label are in one piece. -/
theorem labelRun_piece {L : Link.Linked} (hwf : L.wfErrors = []) {l : Kraken.Label} {n n' : Nat}
    {p p' : Link.Piece} (h : LabelRunIn L l n p) (h' : LabelRunIn L l n' p') : p = p' :=
  eq_of_nodup_flatMap (wf_labels_nodup hwf) h.1 h'.1 (labelRun_mem h) (labelRun_mem h')

/-- A defined global's label is among its unit's. -/
theorem global_label_mem {o : Opts} {u : Mx.Unit} {obj : Obj} (h : emit o u al = .ok obj) {g : Lc.Global}
    (hg : g ∈ u.globals) {items : Array LeanCFrontend.Ast.DataItem} (hi : g.init = some items) :
    symLabel o g.name ∈ obj.labels := by
  obtain ⟨s, hs, -, -, pre, post, pad, hd, -⟩ := section_of_global o u al hg hi
  unfold Obj.labels
  rw [(emit_ok_eq h).2.1, List.mem_flatMap]
  exact ⟨s, hs, by simp [hd, List.filterMap_append]⟩

/-- A label of a unit's object is among its component's linked labels. -/
theorem objLabel_comp {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (hb : bases.length = objs.length) (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    {u : Nat} {o : Obj} (ho : objs[u]? = some o) (hstrong : ∀ d ∈ o.defs, d.weak = false) {l : Kraken.Label}
    (hl : l ∈ o.labels) :
    ∃ c, (compsOf objs bases foreign)[u]? = some c ∧ l ∈ compLabels (compsOf objs bases foreign) (c, u) := by
  obtain ⟨b, hbu, hc⟩ := comps_get (foreign := foreign) hb ho
  refine ⟨_, hc, ?_⟩
  unfold Obj.labels at hl
  obtain ⟨s, hs, hls⟩ := List.mem_flatMap.mp hl
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
  have hjb : j < b.length := by have := hbs u o b ho hbu; omega
  let p : Link.Piece := { foreign := false, kind := o.sections[j].kind, base := b[j], dirs := o.sections[j].dirs }
  have hpc : p ∈ (o.component b).pieces := by
    simp only [Object.component, List.mem_map]
    exact ⟨(o.sections[j], b[j]), List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩, rfl⟩
  simp only [compLabels, List.mem_flatMap, List.mem_map]
  refine ⟨_, ⟨p, hpc, rfl⟩, ?_⟩
  rw [erase_emitted hL hc hstrong]
  exact hls

/-- **A label of two units' objects is of one unit** (the link's
duplicate-label check). -/
theorem objLabel_unit {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (hb : bases.length = objs.length) (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L)
    (hwf : L.wfErrors = [])
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    {u u' : Nat} {o o' : Obj} (ho : objs[u]? = some o) (ho' : objs[u']? = some o')
    (hs : ∀ d ∈ o.defs, d.weak = false) (hs' : ∀ d ∈ o'.defs, d.weak = false) {l : Kraken.Label}
    (hl : l ∈ o.labels) (hl' : l ∈ o'.labels) : u = u' := by
  obtain ⟨c, hc, hx⟩ := objLabel_comp hb hL hbs ho hs hl
  obtain ⟨c', hc', hy⟩ := objLabel_comp hb hL hbs ho' hs' hl'
  have hm : ∀ {i : Nat} {c : Link.Component}, (compsOf objs bases foreign)[i]? = some c →
      (c, i) ∈ (compsOf objs bases foreign).zipIdx := by
    intro i c h; rw [List.mem_zipIdx_iff_getElem?]; simpa using h
  have := eq_of_nodup_flatMap (compLabels_nodup hL hwf) (hm hc) (hm hc') hx hy
  exact (Prod.mk.inj this).2

theorem inj_of_nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: t, h, a, b, ha, hb, he => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (he ▸ List.mem_map_of_mem hb') h.1
    · exact absurd (he.symm ▸ List.mem_map_of_mem ha') h.1
    · exact inj_of_nodup_map h.2 ha' hb' he

theorem dirLabels_noLabel : ∀ {A : List Link.SDir}, (∀ d ∈ A, NoLabel d) → dirLabels A = []
  | [], _ => rfl
  | d :: A, h => by
    have hd := h d (List.mem_cons_self ..)
    have ih := dirLabels_noLabel (A := A) fun d' hd' => h d' (List.mem_cons_of_mem _ hd')
    simp only [dirLabels, List.filterMap_cons] at ih ⊢
    cases hdd : d.directive <;> simp only <;> first | exact ih | exact absurd hdd (hd _)

/-- The labels of the lowered items of defined globals are theirs. -/
theorem dirLabels_globals (o : Opts) (u : Mx.Unit) (bss : Bool) :
    ∀ (xs : List (Lc.Global × Array LeanCFrontend.Ast.DataItem × Link.SecKind)) (pos : Nat),
      dirLabels (EItem.lower pos (xs.flatMap fun x => emitGlobal o u x.1 x.2.1 bss)).2 =
        xs.map fun x => symLabel o x.1.name
  | [], pos => by simp [EItem.lower, dirLabels]
  | x :: xs, pos => by
    rw [List.flatMap_cons, lower_append, dirLabels_append, dirLabels_globals o u bss xs]
    obtain ⟨pad, hp, -⟩ := lower_emitGlobal o u x.1 x.2.1 bss pos
    rw [hp]
    have h0 := dirLabels_noLabel (globalSds_noLabel o u x.1 x.2.1 bss)
    simp only [List.map_cons]
    simp only [dirLabels, List.filterMap_cons, Link.blank] at h0 ⊢
    rw [h0]; rfl

/-- **The labels of a data section of a unit** include its defined
objects' of that kind. -/
theorem data_labels (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment) {s : ObjSection}
    (hs : s ∈ (emitUnit o u alloc).sections) (hk : s.kind ≠ .text) :
    (((u.globals.filterMap fun g => g.init.map fun items => (g, items, globalKind g items)).filter
      (·.2.2 == s.kind)).map fun x => symLabel o x.1.name).Sublist (dirLabels s.dirs) := by
  simp only [emitUnit, List.mem_map, List.mem_filter] at hs
  obtain ⟨⟨k, lw⟩, ⟨⟨k', es⟩, ⟨hk', -⟩, hkl⟩, rfl⟩ := hs
  simp only [Prod.mk.injEq] at hkl
  obtain ⟨h1, h2⟩ := hkl
  subst h2; subst h1
  simp only at hk ⊢
  have hcons : ∀ (k : Link.SecKind) (xs : List EItem), (EItem.lower 0 (.dir (.label (startLabel o k)) :: xs)).2 =
      ⟨.label (startLabel o k), dirSize (.label (startLabel o k))⟩ ::
        (EItem.lower (0 + dirSize (.label (startLabel o k))) xs).2 := fun _ _ => rfl
  rw [hcons]
  simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hk'
  have hes : es = ((u.globals.filterMap fun g => g.init.map fun items => (g, items, globalKind g items)).filter
      (·.2.2 == k')).flatMap fun x => emitGlobal o u x.1 x.2.1 (k' == .bss) := by
    rcases hk' with ⟨rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hk
    all_goals rfl
  rw [hes]
  refine List.Sublist.cons _ ?_
  show List.Sublist _ (dirLabels _)
  rw [dirLabels_globals]
  exact List.Sublist.refl _

/-- **Two defined objects of a unit with one label are one.** -/
theorem globalLabel_inj {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hwf : L.wfErrors = [])
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {y y' : Lc.Global} (hy : y ∈ un.globals) (hy' : y' ∈ un.globals)
    {items items' : Array LeanCFrontend.Ast.DataItem} (hi : y.init = some items) (hi' : y'.init = some items')
    (heq : symLabel (optsOf os u) y.name = symLabel (optsOf os u) y'.name) : y = y' := by
  obtain ⟨o, ho, heo⟩ := objs_get os ms objs he hl u un hu
  obtain ⟨s, hs, hk, -, pre, post, pad, hd, -⟩ := section_of_global (optsOf os u) un al hy hi
  obtain ⟨s', hs', hk', -, pre', post', pad', hd', -⟩ := section_of_global (optsOf os u) un al hy' hi'
  have hsE := hs
  rw [← (emit_ok_eq heo).2.1] at hs hs'
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hs'
  obtain ⟨b, base, -, -, hmem⟩ := our_piece hb hL hbs ho (emit_defs_strong heo) hj
  obtain ⟨b', base', -, -, hmem'⟩ := our_piece hb hL hbs ho (emit_defs_strong heo) hj'
  have hx : symLabel (optsOf os u) y.name ∈
      Link.Piece.labels { foreign := false, kind := o.sections[j].kind, base, dirs := o.sections[j].dirs } := by
    simp [Link.Piece.labels, hd, List.filterMap_append]
  have hx' : symLabel (optsOf os u) y.name ∈
      Link.Piece.labels { foreign := false, kind := o.sections[j'].kind, base := base', dirs := o.sections[j'].dirs } := by
    rw [heq]; simp [Link.Piece.labels, hd', List.filterMap_append]
  have hpe := eq_of_nodup_flatMap (wf_labels_nodup hwf) hmem hmem' hx hx'
  have hk2 : o.sections[j].kind = o.sections[j'].kind := congrArg Link.Piece.kind hpe
  have hnd : (dirLabels o.sections[j].dirs).Nodup :=
    (wf_labels_nodup hwf).sublist (sublist_flatMap_of_mem (f := Link.Piece.labels) hmem)
  have hkt : o.sections[j].kind ≠ .text := by rw [hk]; exact globalKind_ne_text y items
  have hsub := data_labels (optsOf os u) un al hsE hkt
  have hm : ∀ {z : Lc.Global} {its : Array LeanCFrontend.Ast.DataItem}, z ∈ un.globals → z.init = some its →
      globalKind z its = o.sections[j].kind →
      (z, its, globalKind z its) ∈ (un.globals.filterMap fun g => g.init.map fun items => (g, items, globalKind g items)).filter
        (·.2.2 == o.sections[j].kind) := by
    intro z its hz hzi hzk
    exact List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨z, hz, by simp [hzi]⟩, by simp [hzk]⟩
  have := inj_of_nodup_map (hnd.sublist hsub) (hm hy hi hk.symm) (hm hy' hi' (by rw [← hk', hk2])) heq
  exact (Prod.mk.inj this).1

/-- `r` is defined by the unit: one of its functions or of its objects
with an initialiser. -/
def DefIn (un : Mx.Unit) (r : SymRef) : Prop :=
  (∃ fn ∈ un.funcs, fn.name = r) ∨ ∃ y ∈ un.globals, ∃ items, y.init = some items ∧ y.name = r

theorem defIn_label_mem {o : Opts} {un : Mx.Unit} {obj : Obj} (h : emit o un al = .ok obj) {r : SymRef}
    (hr : DefIn un r) : symLabel o r ∈ obj.labels := by
  rcases hr with ⟨fn, hf, rfl⟩ | ⟨y, hy, items, hi, rfl⟩
  · exact func_label_mem h hf
  · exact global_label_mem h hy hi

/-- **Two definitions with one label are of one symbol.** -/
theorem defLabel_inj {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hwf : L.wfErrors = [])
    {u u' : Nat} {un un' : Mx.Unit} (hu : ms[u]? = some un) (hu' : ms[u']? = some un') {r r' : SymRef}
    (hr : DefIn un r) (hr' : DefIn un' r') (heq : symLabel (optsOf os u) r = symLabel (optsOf os u') r') :
    u = u' ∧ r = r' := by
  obtain ⟨o, ho, heo⟩ := objs_get os ms objs he hl u un hu
  obtain ⟨o', ho', heo'⟩ := objs_get os ms objs he hl u' un' hu'
  have huu : u = u' := objLabel_unit hb hL hwf hbs ho ho' (emit_defs_strong heo) (emit_defs_strong heo')
    (defIn_label_mem heo hr) (heq ▸ defIn_label_mem heo' hr')
  subst huu
  rw [hu] at hu'; cases hu'
  refine ⟨rfl, ?_⟩
  rcases hr with ⟨fn, hfn, rfl⟩ | ⟨y, hy, items, hi, rfl⟩ <;>
    rcases hr' with ⟨fn', hfn', rfl⟩ | ⟨y', hy', items', hi', rfl⟩
  · obtain ⟨fi, hfi⟩ := List.getElem?_of_mem hfn
    obtain ⟨fi', hfi'⟩ := List.getElem?_of_mem hfn'
    have hD := funcLabelsDistinct_of he hl hb hL hwf (fun i o b ho hb' => Nat.le_of_eq (hbs i o b ho hb').symm)
    obtain ⟨-, rfl⟩ := hD u u un un fi fi' fn fn' hu hu hfi hfi' heq
    rw [hfi] at hfi'; cases hfi'; rfl
  · exfalso
    obtain ⟨fi, hfi⟩ := List.getElem?_of_mem hfn
    obtain ⟨p, hp, -, hpk⟩ := func_runIn he hl hb hbs hf hL hwf hu hfi
    obtain ⟨p', a', hp', -, hpk', -⟩ := global_runIn he hl hb hbs hL hwf hu hy' hi'
    rw [← heq] at hp'
    exact hpk' (labelRun_piece hwf hp hp' ▸ hpk)
  · exfalso
    obtain ⟨fi, hfi⟩ := List.getElem?_of_mem hfn'
    obtain ⟨p, hp, -, hpk⟩ := func_runIn he hl hb hbs hf hL hwf hu hfi
    obtain ⟨p', a', hp', -, hpk', -⟩ := global_runIn he hl hb hbs hL hwf hu hy hi
    rw [heq] at hp'
    exact hpk' (labelRun_piece hwf hp hp' ▸ hpk)
  · rw [globalLabel_inj he hl hb hbs hL hwf hu hy hy' hi hi' heq]

/-! ## The four kinds of symbol -/

/-- **Where a symbol of the units is**, at address `a` with size `n`:
(1) an object unit `u` defines, its label starting a run of `n` bytes
in our non-text piece `p`; (2) a function unit `u` defines, its label
starting a run of a byte in our `.text` piece `p`; (3) a foreign object
the units declare, of its effective extent (`Open.effObjs`: the
declarations' size `n`, or, for an object only the image sizes, its
selected symbol's, #1207); (4) a foreign function the units declare
(`F.extNames`), of size `1`. -/
def SymClass (os : List Opts) (ms : List Mx.Unit) (L : Link.Linked) (F : Open.Iface) (s : C.Sym) (n a : Nat) :
    Prop :=
  (∃ (u : Nat) (un : Mx.Unit) (y : Lc.Global) (items : Array LeanCFrontend.Ast.DataItem) (p : Link.Piece),
      ms[u]? = some un ∧ y ∈ un.globals ∧ y.init = some items ∧ s = Cfg.symOfRef u y.name ∧ n = y.size ∧
      LabelRunIn L (symLabel (optsOf os u) y.name) n p ∧ p.foreign = false ∧ p.kind ≠ .text ∧
      symNat L (symLabel (optsOf os u) y.name) = some a) ∨
  (∃ (u : Nat) (un : Mx.Unit) (fn : Mx.Func) (p : Link.Piece),
      ms[u]? = some un ∧ fn ∈ un.funcs ∧ s = Cfg.symOfRef u fn.name ∧ n = 1 ∧
      LabelRunIn L (symLabel (optsOf os u) fn.name) 1 p ∧ p.foreign = false ∧ p.kind = .text ∧
      symNat L (symLabel (optsOf os u) fn.name) = some a) ∨
  (s.unit = none ∧ (s.name, n) ∈ Open.effObjs L F ∧ Open.addrNat L s.name = some a) ∨
  (s.unit = none ∧ n = 1 ∧ s.name ∈ F.extNames ∧ Open.addrNat L s.name = some a)

theorem mx_symsOf_mem {ms : List Mx.Unit} {s : C.Sym} {n : Nat} (h : (s, n) ∈ Mx.symsOf ms) :
    ∃ u un, ms[u]? = some un ∧ ((∃ y ∈ un.globals, s = Cfg.symOfRef u y.name ∧ n = y.size ∧
      (y.init.isSome = true ∨ 0 < y.size)) ∨
      (∃ d ∈ un.decls, s = Cfg.symOfRef u d.name ∧ n = 1) ∨ (∃ fn ∈ un.funcs, s = Cfg.symOfRef u fn.name ∧ n = 1)) := by
  simp only [Mx.symsOf, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨un, u⟩, hz, h⟩ := h
  refine ⟨u, un, List.mem_zipIdx_iff_getElem?.mp hz, ?_⟩
  rcases h with (⟨y, ⟨hy, hp⟩, he⟩ | ⟨d, hd, he⟩) | ⟨fn, hf, he⟩ <;> simp only [Prod.mk.injEq] at he
  · exact .inl ⟨y, hy, he.1.symm, he.2.symm, by simpa using hp⟩
  · exact .inr (.inl ⟨d, hd, he.1.symm, he.2.symm⟩)
  · exact .inr (.inr ⟨fn, hf, he.1.symm, he.2.symm⟩)

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {x : α} {y : β} :
    ∀ {l : List (α × β)}, l.lookup x = some y → x ∈ l.map (·.1)
  | [], h => by simp at h
  | (a, b) :: t, h => by
    simp only [List.lookup_cons] at h
    by_cases hx : x = a
    · simp [hx]
    · have : (x == a) = false := by simpa using hx
      rw [this] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem symAddr_ext {L : Link.Linked} {objs : List Obj} {st : Link.Linked.Stack} {F : Open.Iface} {s : C.Sym} (hs : s.unit = none) :
    (Emit.layout L objs st F).symAddr s = Open.addrNat L s.name := by
  rw [layout_symAddr]
  simp only [Emit.symName, hs, Option.bind_some]
  rfl

section classify

variable {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
  {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked} {st : Link.Linked.Stack}
  {F : Open.Iface} {s₀ : MachineState}

theorem ourObj_class (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hwf : L.wfErrors = [])
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {y : Lc.Global} (hy : y ∈ un.globals)
    {items : Array LeanCFrontend.Ast.DataItem} (hi : y.init = some items) {s : C.Sym} (hs : s = Cfg.symOfRef u y.name) :
    ∃ a, (Emit.layout L objs st F).symAddr s = some a ∧ SymClass os ms L F s y.size a := by
  obtain ⟨p, a, hrun, hpf, hpk, ha, -⟩ := global_runIn he hl hb hbs hL hwf hu hy hi
  refine ⟨a, ?_, .inl ⟨u, un, y, items, p, hu, hy, hi, hs, rfl, hrun, hpf, hpk, ha⟩⟩
  rw [layout_symAddr, hs, symName_of he hl hu y.name (fun _ o ho => by
    obtain ⟨o', ho', heo⟩ := objs_get os ms objs he hl u un hu
    rw [ho] at ho'; cases ho'; exact global_label_mem heo hy hi), Option.bind_some, ha]

theorem ourFun_class (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hwf : L.wfErrors = [])
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {fn : Mx.Func} (hfn : fn ∈ un.funcs)
    {s : C.Sym} (hs : s = Cfg.symOfRef u fn.name) :
    ∃ a, (Emit.layout L objs st F).symAddr s = some a ∧ SymClass os ms L F s 1 a := by
  obtain ⟨fi, hfi⟩ := List.getElem?_of_mem hfn
  obtain ⟨p, hrun, hpf, hpk⟩ := func_runIn he hl hb hbs hf hL hwf hu hfi
  obtain ⟨a, ha, -⟩ := labelRun_addr hwf hrun
  refine ⟨a, ?_, .inr (.inl ⟨u, un, fn, p, hu, hfn, hs, rfl, hrun, hpf, hpk, ha⟩)⟩
  rw [layout_symAddr, hs, symName_func he hl hu hfn, Option.bind_some, ha]

/-- **The classification**: every symbol of the units has an address,
and is one of the four kinds (`SymClass`) there. -/
theorem symClass_of (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hld : Open.LinkLoaded L st F s₀ prof)
    (hI : IfaceMx os ms F) {s : C.Sym} {n : Nat} (h : (s, n) ∈ Mx.symsOf ms ++ (Emit.layout L objs st F).ext) :
    ∃ a, (Emit.layout L objs st F).symAddr s = some a ∧ SymClass os ms L F s n a := by
  have hwf := hld.link.wf
  rcases List.mem_append.mp h with h | h
  rotate_left
  · -- The effective extent of an object declared `T a[];` (#1207).
    obtain ⟨l, e, rfl, -, hlk⟩ := Emit.mem_layout_ext.mp h
    have hm := mem_of_lookup_eq hlk
    obtain ⟨a, ha, -⟩ := effObj_placed hld.declsFit hm
    exact ⟨a, by rw [symAddr_ext rfl]; exact ha, .inr (.inr (.inl ⟨rfl, hm, ha⟩))⟩
  obtain ⟨u, un, hu, hcase⟩ := mx_symsOf_mem h
  rcases hcase with ⟨y, hy, rfl, rfl, hyp⟩ | ⟨d, hd, rfl, rfl⟩ | ⟨fn, hfn, rfl, rfl⟩
  · cases hi : y.init with
    | some items => exact ourObj_class he hl hb hbs hL hwf hu hy hi rfl
    | none =>
      cases hint : y.name.internal with
      | true =>
        obtain ⟨y', hy', hn', hi'⟩ := hI.objLocalDef u un y hu hy hint
        obtain ⟨items', hi'⟩ := Option.isSome_iff_exists.mp hi'
        have hsz := hI.sameSize u u un un y y' hu hu hy hy' hyp (.inl (by simp [hi'])) (by rw [hn'])
        rw [hsz]
        exact ourObj_class he hl hb hbs hL hwf hu hy' hi' (by rw [hn'])
      | false =>
        by_cases hex : ∃ (u' : Nat) (un' : Mx.Unit) (y' : Lc.Global), ms[u']? = some un' ∧ y' ∈ un'.globals ∧ y'.name = y.name ∧ y'.init.isSome
        · obtain ⟨u', un', y', hu', hy', hn', hi'⟩ := hex
          obtain ⟨items', hi'⟩ := Option.isSome_iff_exists.mp hi'
          have hsym : Cfg.symOfRef u y.name = Cfg.symOfRef u' y'.name := by
            simp [Cfg.symOfRef, hn', hint]
          rw [hI.sameSize u u' un un' y y' hu hu' hy hy' hyp (.inl (by simp [hi'])) hsym]
          exact ourObj_class he hl hb hbs hL hwf hu' hy' hi' hsym
        · have hm := hI.objDecl u un y hu hy hi hint (fun u' un' y' hu' hy' hn' => by
            cases h' : y'.init with
            | none => rfl
            | some _ => exact absurd ⟨u', un', y', hu', hy', hn', by simp [h']⟩ hex)
          have hsu : (Cfg.symOfRef u y.name).unit = none := by simp [Cfg.symOfRef, hint]
          have hsn : (Cfg.symOfRef u y.name).name = y.name.name := by simp [Cfg.symOfRef, hint]
          rcases hm with hm | ⟨h0, -⟩
          rotate_left
          · rw [h0] at hyp; simp [hi] at hyp
          obtain ⟨-, a, ha, -⟩ := declObj_placed hld.declsFit hm
          refine ⟨a, by rw [symAddr_ext hsu, hsn, ha],
            .inr (.inr (.inl ⟨hsu, by rw [hsn]; exact mem_effObjs_of_objs hm, by rw [hsn]; exact ha⟩))⟩
  · have hint := hI.declExt u un d hu hd
    cases hfd : Mx.findDef ms (Cfg.symOfRef u d.name) with
    | some p =>
      obtain ⟨u', fn⟩ := p
      obtain ⟨⟨un', hu', hfn⟩, hsym⟩ := mx_findDef_spec hfd
      exact ourFun_class he hl hb hbs hf hL hwf hu' hfn hsym.symm
    | none =>
      have hlk := hI.extDecl u un d hu hd hint hfd
      have hsu : (Cfg.symOfRef u d.name).unit = none := by simp [Cfg.symOfRef, hint]
      have hsn : (Cfg.symOfRef u d.name).name = d.name.name := by simp [Cfg.symOfRef, hint]
      obtain ⟨a, ha⟩ := declFun_addr hld.declsFit hlk
      exact ⟨a, by rw [symAddr_ext hsu, hsn, ha], .inr (.inr (.inr ⟨hsu, rfl, by rw [hsn]; exact hlk, by rw [hsn]; exact ha⟩))⟩
  · exact ourFun_class he hl hb hbs hf hL hwf hu hfn rfl

end classify

/-! ## The fields -/

theorem run_bounds {L : Link.Linked} (hwf : L.wfErrors = []) {l : Kraken.Label} {n : Nat} {p : Link.Piece}
    (h : LabelRunIn L l n p) {a : Nat} (ha : symNat L l = some a) : p ∈ L.pieces ∧ p.base ≤ a ∧ a + n ≤ p.hi := by
  obtain ⟨a', ha', h1, h2⟩ := labelRun_addr hwf h
  rw [ha] at ha'; cases ha'
  exact ⟨h.1, h1, h2⟩

theorem lookup_of_mem {α β : Type} [BEq α] [LawfulBEq α] {x : α} :
    ∀ {l : List (α × β)}, x ∈ l.map (·.1) → ∃ y, l.lookup x = some y
  | [], h => by simp at h
  | (a, b) :: t, h => by
    simp only [List.lookup_cons]
    by_cases hx : x = a
    · subst hx; simp
    · have : (x == a) = false := by simpa using hx
      rw [this]
      simp only [List.map_cons, List.mem_cons, hx, false_or] at h
      exact lookup_of_mem h

theorem fun_bounds {L : Link.Linked} {F : Open.Iface} (h : Open.declsFit L F = true) {g : _root_.Label}
    (hg : g ∈ F.extNames) {a : Nat} (ha : Open.addrNat L g = some a) :
    ∃ p ∈ L.pieces, p.foreign = true ∧ p.kind = .text ∧ p.base ≤ a ∧ a + 1 ≤ p.hi := by
  obtain ⟨⟨p, hp, h1, h2, -, h3, h4⟩, -⟩ := declFun_placed h (List.mem_append_left _ hg) ha
  exact ⟨p, hp, h1, h2, h3, h4⟩

theorem obj_bounds {L : Link.Linked} {F : Open.Iface} (h : Open.declsFit L F = true) {l : _root_.Label} {n : Nat}
    (hm : (l, n) ∈ Open.effObjs L F) {a : Nat} (ha : Open.addrNat L l = some a) :
    ∃ p ∈ L.pieces, p.foreign = true ∧ p.kind ≠ .text ∧ p.base ≤ a ∧ a + n ≤ p.hi := by
  obtain ⟨a', ha', p, hp, h1, h2, h3, h4⟩ := effObj_placed h hm
  rw [ha] at ha'; cases ha'
  exact ⟨p, hp, h1, h2, h3, h4⟩

/-- Every symbol of the units with an address lies inside a linked piece. -/
theorem symClass_piece {os : List Opts} {ms : List Mx.Unit} {L : Link.Linked} {F : Open.Iface}
    (hwf : L.wfErrors = []) (hfit : Open.declsFit L F = true) {s : C.Sym} {n a : Nat}
    (h : SymClass os ms L F s n a) : ∃ p ∈ L.pieces, p.base ≤ a ∧ a + n ≤ p.hi := by
  rcases h with ⟨u, un, y, items, p, -, -, -, -, -, hrun, -, -, ha⟩ | ⟨u, un, fn, p, -, -, -, rfl, hrun, -, -, ha⟩ |
    ⟨-, hm, ha⟩ | ⟨-, rfl, hm, ha⟩
  · obtain ⟨hp, h1, h2⟩ := run_bounds hwf hrun ha; exact ⟨p, hp, h1, h2⟩
  · obtain ⟨hp, h1, h2⟩ := run_bounds hwf hrun ha; exact ⟨p, hp, h1, h2⟩
  · obtain ⟨p, hp, -, -, h1, h2⟩ := obj_bounds hfit hm ha; exact ⟨p, hp, h1, h2⟩
  · obtain ⟨p, hp, -, -, h1, h2⟩ := fun_bounds hfit hm ha; exact ⟨p, hp, h1, h2⟩

theorem pieces_meets {L : Link.Linked} (hwf : L.wfErrors = []) {p q : Link.Piece} (hp : p ∈ L.pieces)
    (hq : q ∈ L.pieces) (hne : p.foreign ≠ q.foreign ∨ p.kind ≠ q.kind) {a n a' n' : Nat} (h1 : p.base ≤ a)
    (h2 : a + n ≤ p.hi) (h3 : q.base ≤ a') (h4 : a' + n' ≤ q.hi) : ¬ Bridge.Meets a n a' n' :=
  pieces_disjoint hwf hp hq (fun he => by subst he; rcases hne with h | h <;> exact h rfl) h1 h2 h3 h4

section fields

variable {os : List Opts} {gs : List Cfg.Unit} {O : Nat → List Rules.Rule} {objs : List Obj} {bases : List (List Nat)}
  {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked} {st : Link.Linked.Stack}
  {F : Open.Iface} {s₀ : MachineState}

theorem symClass_at (he : (os.zip ((Select.selUnits O gs).map prepare)).mapM (fun p => emit p.1 p.2 al) = .ok objs)
    (hl : os.length = ((Select.selUnits O gs).map prepare).length) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hld : Open.LinkLoaded L st F s₀ prof)
    (hI : IfaceMx os ((Select.selUnits O gs).map prepare) F) {s : C.Sym} {n a : Nat}
    (h : (s, n) ∈ (Emit.layout L objs st F).syms gs)
    (ha : (Emit.layout L objs st F).symAddr s = some a) : SymClass os ((Select.selUnits O gs).map prepare) L F s n a := by
  unfold Bridge.FlatLayout.syms at h
  rw [← Select.symsOf_selUnits, ← Destruct.symsOf_prepare] at h
  obtain ⟨a', ha', hc⟩ := symClass_of he hl hb hbs hf hL hld hI h
  rw [ha] at ha'; cases ha'
  exact hc

/-- **`LayoutGaps.symAddr`**: every symbol of the units has an address. -/
theorem symAddr_of (he : (os.zip ((Select.selUnits O gs).map prepare)).mapM (fun p => emit p.1 p.2 al) = .ok objs)
    (hl : os.length = ((Select.selUnits O gs).map prepare).length) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hld : Open.LinkLoaded L st F s₀ prof)
    (hI : IfaceMx os ((Select.selUnits O gs).map prepare) F) :
    ∀ s n, (s, n) ∈ (Emit.layout L objs st F).syms gs → s ∈ Cfg.syms gs →
      ((Emit.layout L objs st F).symAddr s).isSome := by
  intro s n h _
  unfold Bridge.FlatLayout.syms at h
  rw [← Select.symsOf_selUnits, ← Destruct.symsOf_prepare] at h
  obtain ⟨a, ha, -⟩ := symClass_of (st := st) he hl hb hbs hf hL hld hI h
  rw [ha]; rfl

/-- **`LayoutGaps.sym`**: a symbol's extent is above address 0, below
`addrBound`, and off the stack and the 16 bytes below it. -/
theorem symBounds_of (he : (os.zip ((Select.selUnits O gs).map prepare)).mapM (fun p => emit p.1 p.2 al) = .ok objs)
    (hl : os.length = ((Select.selUnits O gs).map prepare).length) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hld : Open.LinkLoaded L st F s₀ prof)
    (hI : IfaceMx os ((Select.selUnits O gs).map prepare) F) :
    ∀ s n a, (s, n) ∈ (Emit.layout L objs st F).syms gs → (Emit.layout L objs st F).symAddr s = some a → 0 < a ∧
      a + n ≤ C.Mem.addrBound ∧ (a + n + 16 ≤ st.stackLo ∨ st.top ≤ a) := by
  intro s n a h ha
  obtain ⟨p, hp, h1, h2⟩ := symClass_piece hld.link.wf hld.declsFit (symClass_at he hl hb hbs hf hL hld hI h ha)
  exact inPiece_bounds hld hp h1 h2

/-- An effective extent of a label `F.objs` lists is the size `F.objs`
gives it (`effObjs` takes an `F.incs` label's symbol size only when
`F.objs` has no entry of it). -/
theorem effObjs_objs {L : Link.Linked} {F : Open.Iface} {l : _root_.Label} {n m al : Nat}
    (hs : ∀ (l : _root_.Label) (n n' al al' : Nat), (l, n, al) ∈ F.objs → (l, n', al') ∈ F.objs → n = n')
    (h : (Open.effObjs L F).lookup l = some n) (ho : (l, m, al) ∈ F.objs) : n = m := by
  rcases mem_effObjs (mem_of_lookup_eq h) with ⟨al', ho'⟩ | ⟨-, -, hno, -⟩
  · exact hs _ _ _ _ _ ho' ho
  · have : F.objs.any (·.1 == l) = true := List.any_eq_true.2 ⟨_, ho, by simp⟩
    rw [hno] at this; cases this

theorem symOfRef_eq_none {u : Nat} {r : SymRef} {l : String} (h : Cfg.symOfRef u r = ⟨none, l⟩) :
    r.internal = false ∧ r.name = l := by
  unfold Cfg.symOfRef at h
  split at h
  · cases h
  · simp only [C.Sym.mk.injEq, true_and] at h
    exact ⟨by simpa using ‹¬r.internal = true›, h⟩

/-- **`LayoutGaps.oneSize`**: the entries of one symbol have one size
(`IfaceMx.sameSize` for objects; declarations and functions have size
`1`, and no symbol is both, `IfaceMx.oneKind`). An object of `F.incs`
(the layout's `ext`) is defined by no unit (`IfaceMx.incNoDef`), so a
lowered global of it with a positive size is an object of `F.objs`
(`IfaceMx.objDecl`), whose size is its effective extent
(`IfaceMx.objsSize`); it is no function (`IfaceMx.incLowered`,
`IfaceMx.oneKind`). -/
theorem oneSize_of (hI : IfaceMx os ((Select.selUnits O gs).map prepare) F) :
    ∀ s n n', (s, n) ∈ (Emit.layout L objs st F).syms gs → (s, n') ∈ (Emit.layout L objs st F).syms gs → n = n' := by
  have base : ∀ s n n', (s, n) ∈ Bridge.symsOf gs → (s, n') ∈ Bridge.symsOf gs → n = n' := by
    intro s n n' h h'
    rw [← Select.symsOf_selUnits, ← Destruct.symsOf_prepare] at h h'
    obtain ⟨u, un, hu, hc⟩ := mx_symsOf_mem h
    obtain ⟨u', un', hu', hc'⟩ := mx_symsOf_mem h'
    rcases hc with ⟨y, hy, hs, rfl, hyp⟩ | ⟨d, hd, hs, rfl⟩ | ⟨fn, hfn, hs, rfl⟩ <;>
      rcases hc' with ⟨y', hy', hs', rfl, hyp'⟩ | ⟨d', hd', hs', rfl⟩ | ⟨fn', hfn', hs', rfl⟩
    · exact hI.sameSize u u' un un' y y' hu hu' hy hy' hyp hyp' (hs.symm.trans hs')
    · exact absurd (hs.symm.trans hs') (hI.oneKind u u' un un' y d'.name hu hu' hy (.inl (List.mem_map_of_mem hd')))
    · exact absurd (hs.symm.trans hs') (hI.oneKind u u' un un' y fn'.name hu hu' hy (.inr (List.mem_map_of_mem hfn')))
    · exact absurd (hs'.symm.trans hs) (hI.oneKind u' u un' un y' d.name hu' hu hy' (.inl (List.mem_map_of_mem hd)))
    · rfl
    · rfl
    · exact absurd (hs'.symm.trans hs) (hI.oneKind u' u un' un y' fn.name hu' hu hy' (.inr (List.mem_map_of_mem hfn)))
    · rfl
    · rfl
  have mixed : ∀ s n n', (s, n) ∈ Bridge.symsOf gs → (s, n') ∈ (Emit.layout L objs st F).ext → n = n' := by
    intro s n n' h h'
    obtain ⟨l, e, rfl, he, hlk⟩ := Emit.mem_layout_ext.mp h'
    rw [← Select.symsOf_selUnits, ← Destruct.symsOf_prepare] at h
    obtain ⟨u, un, hu, hc⟩ := mx_symsOf_mem h
    obtain ⟨u₀, un₀, y₀, hu₀, hy₀, hs₀⟩ := hI.incLowered _ he
    rcases hc with ⟨y, hy, hs, rfl, hyp⟩ | ⟨d, hd, hs, rfl⟩ | ⟨fn, hfn, hs, rfl⟩
    · obtain ⟨hint, hname⟩ := symOfRef_eq_none hs.symm
      have hi := hI.incNoDef _ he u un y hu hy hint hname
      rcases hyp with hyp | hyp
      · rw [hi] at hyp; cases hyp
      rcases hI.objDecl u un y hu hy hi hint (fun u' un' y' hu' hy' hn =>
          hI.incNoDef _ he u' un' y' hu' hy' (hn ▸ hint) (hn ▸ hname)) with ho | ⟨h0, -⟩
      · rw [hname] at ho
        exact (effObjs_objs hI.objsSize hlk ho).symm
      · omega
    · exact absurd (hs₀.trans hs) (hI.oneKind u₀ u un₀ un y₀ d.name hu₀ hu hy₀ (.inl (List.mem_map_of_mem hd)))
    · exact absurd (hs₀.trans hs) (hI.oneKind u₀ u un₀ un y₀ fn.name hu₀ hu hy₀ (.inr (List.mem_map_of_mem hfn)))
  intro s n n' h h'
  rcases List.mem_append.1 h with h | h <;> rcases List.mem_append.1 h' with h' | h'
  · exact base s n n' h h'
  · exact mixed s n n' h h'
  · exact (mixed s n' n h' h).symm
  · obtain ⟨l, e, rfl, -, hlk⟩ := Emit.mem_layout_ext.mp h
    obtain ⟨l', e', he', -, hlk'⟩ := Emit.mem_layout_ext.mp h'
    simp only [C.Sym.mk.injEq, true_and] at he'
    subst he'
    rw [hlk] at hlk'
    exact Option.some.inj hlk'

end fields

theorem ours_meets {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hwf : L.wfErrors = [])
    {u u' : Nat} {un un' : Mx.Unit} (hu : ms[u]? = some un) (hu' : ms[u']? = some un') {r r' : SymRef}
    (hr : DefIn un r) (hr' : DefIn un' r') (hne : Cfg.symOfRef u r ≠ Cfg.symOfRef u' r') {n n' a a' : Nat}
    {p p' : Link.Piece} (hrun : LabelRunIn L (symLabel (optsOf os u) r) n p)
    (hrun' : LabelRunIn L (symLabel (optsOf os u') r') n' p')
    (ha : symNat L (symLabel (optsOf os u) r) = some a) (ha' : symNat L (symLabel (optsOf os u') r') = some a') :
    ¬ Bridge.Meets a n a' n' := by
  by_cases heq : symLabel (optsOf os u) r = symLabel (optsOf os u') r'
  · obtain ⟨rfl, rfl⟩ := defLabel_inj he hl hb hbs hf hL hwf hu hu' hr hr' heq
    exact absurd rfl hne
  · exact labelRun_disjoint hwf hrun hrun' heq ha ha'

theorem sym_eq_of_ext {s s' : C.Sym} (hs : s.unit = none) (hs' : s'.unit = none) (hn : s.name = s'.name) : s = s' := by
  cases s; cases s'; simp_all

theorem addrNat_some {L : Link.Linked} {l : _root_.Label} {a : Nat} (h : Open.addrNat L l = some a) :
    ∃ pc, L.addr l = some pc ∧ pc.toBitVec.toNat = a := by
  unfold Open.addrNat at h
  cases hp : L.addr l with
  | none => rw [hp] at h; cases h
  | some pc => rw [hp] at h; cases h; exact ⟨pc, rfl, rfl⟩

section disjoint

variable {os : List Opts} {gs : List Cfg.Unit} {O : Nat → List Rules.Rule} {objs : List Obj} {bases : List (List Nat)}
  {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked} {st : Link.Linked.Stack}
  {F : Open.Iface} {s₀ : MachineState}

/-- **`LayoutGaps.disjoint`**: distinct symbols of the units have disjoint
extents. Ours are runs of distinct labels (`defLabel_inj`,
`labelRun_disjoint`); ours and the environment's are in distinct pieces,
as are foreign objects and foreign functions (`pieces_disjoint`); foreign
objects are disjoint (`declsFit`); foreign functions have distinct
addresses (`Open.Boundary.extInj`) and size `1`. -/
theorem disjoint_of (he : (os.zip ((Select.selUnits O gs).map prepare)).mapM (fun p => emit p.1 p.2 al) = .ok objs)
    (hl : os.length = ((Select.selUnits O gs).map prepare).length) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hld : Open.LinkLoaded L st F s₀ prof)
    (hI : IfaceMx os ((Select.selUnits O gs).map prepare) F) :
    ∀ s n s' n' a a', (s, n) ∈ (Emit.layout L objs st F).syms gs → (s', n') ∈ (Emit.layout L objs st F).syms gs →
      s ≠ s' →
      (Emit.layout L objs st F).symAddr s = some a → (Emit.layout L objs st F).symAddr s' = some a' →
      ¬ Bridge.Meets a n a' n' := by
  intro s n s' n' a a' h h' hne ha ha'
  have hwf := hld.link.wf
  have hfit := hld.declsFit
  have hc := symClass_at he hl hb hbs hf hL hld hI h ha
  have hc' := symClass_at he hl hb hbs hf hL hld hI h' ha'
  rcases hc with ⟨u, un, y, items, p, hu, hy, hi, rfl, -, hrun, hpf, hpk, hsa⟩ |
      ⟨u, un, fn, p, hu, hfn, rfl, rfl, hrun, hpf, hpk, hsa⟩ | ⟨hsu, hm, hsa⟩ | ⟨hsu, rfl, hm, hsa⟩ <;>
    rcases hc' with ⟨u', un', y', items', p', hu', hy', hi', rfl, -, hrun', hpf', hpk', hsa'⟩ |
      ⟨u', un', fn', p', hu', hfn', rfl, rfl, hrun', hpf', hpk', hsa'⟩ | ⟨hsu', hm', hsa'⟩ | ⟨hsu', rfl, hm', hsa'⟩
  -- ours and ours
  · exact ours_meets he hl hb hbs hf hL hwf hu hu' (.inr ⟨y, hy, items, hi, rfl⟩) (.inr ⟨y', hy', items', hi', rfl⟩)
      hne hrun hrun' hsa hsa'
  · exact ours_meets he hl hb hbs hf hL hwf hu hu' (.inr ⟨y, hy, items, hi, rfl⟩) (.inl ⟨fn', hfn', rfl⟩)
      hne hrun hrun' hsa hsa'
  -- ours and foreign
  · obtain ⟨hp, h1, h2⟩ := run_bounds hwf hrun hsa
    obtain ⟨q, hq, hqf, -, h3, h4⟩ := obj_bounds hfit hm' hsa'
    exact pieces_meets hwf hp hq (.inl (by rw [hpf, hqf]; decide)) h1 h2 h3 h4
  · obtain ⟨hp, h1, h2⟩ := run_bounds hwf hrun hsa
    obtain ⟨q, hq, hqf, -, h3, h4⟩ := fun_bounds hfit hm' hsa'
    exact pieces_meets hwf hp hq (.inl (by rw [hpf, hqf]; decide)) h1 h2 h3 h4
  · exact ours_meets he hl hb hbs hf hL hwf hu hu' (.inl ⟨fn, hfn, rfl⟩) (.inr ⟨y', hy', items', hi', rfl⟩)
      hne hrun hrun' hsa hsa'
  · exact ours_meets he hl hb hbs hf hL hwf hu hu' (.inl ⟨fn, hfn, rfl⟩) (.inl ⟨fn', hfn', rfl⟩)
      hne hrun hrun' hsa hsa'
  · obtain ⟨hp, h1, h2⟩ := run_bounds hwf hrun hsa
    obtain ⟨q, hq, hqf, -, h3, h4⟩ := obj_bounds hfit hm' hsa'
    exact pieces_meets hwf hp hq (.inl (by rw [hpf, hqf]; decide)) h1 h2 h3 h4
  · obtain ⟨hp, h1, h2⟩ := run_bounds hwf hrun hsa
    obtain ⟨q, hq, hqf, -, h3, h4⟩ := fun_bounds hfit hm' hsa'
    exact pieces_meets hwf hp hq (.inl (by rw [hpf, hqf]; decide)) h1 h2 h3 h4
  -- foreign and ours
  · obtain ⟨q, hq, hqf, -, h3, h4⟩ := obj_bounds hfit hm hsa
    obtain ⟨hp, h1, h2⟩ := run_bounds hwf hrun' hsa'
    exact pieces_meets hwf hq hp (.inl (by rw [hpf', hqf]; decide)) h3 h4 h1 h2
  · obtain ⟨q, hq, hqf, -, h3, h4⟩ := obj_bounds hfit hm hsa
    obtain ⟨hp, h1, h2⟩ := run_bounds hwf hrun' hsa'
    exact pieces_meets hwf hq hp (.inl (by rw [hpf', hqf]; decide)) h3 h4 h1 h2
  -- foreign objects
  · have hn : s.name ≠ s'.name := fun hn => hne (sym_eq_of_ext hsu hsu' hn)
    have := effObjs_disjoint hfit hm hm' hn hsa hsa'
    unfold Bridge.Meets; omega
  · obtain ⟨q, hq, -, hqk, h3, h4⟩ := obj_bounds hfit hm hsa
    obtain ⟨q', hq', -, hqk', h5, h6⟩ := fun_bounds hfit hm' hsa'
    exact pieces_meets hwf hq hq' (.inr (by rw [hqk']; exact hqk)) h3 h4 h5 h6
  · obtain ⟨q, hq, hqf, -, h3, h4⟩ := fun_bounds hfit hm hsa
    obtain ⟨hp, h1, h2⟩ := run_bounds hwf hrun' hsa'
    exact pieces_meets hwf hq hp (.inl (by rw [hpf', hqf]; decide)) h3 h4 h1 h2
  · obtain ⟨q, hq, hqf, -, h3, h4⟩ := fun_bounds hfit hm hsa
    obtain ⟨hp, h1, h2⟩ := run_bounds hwf hrun' hsa'
    exact pieces_meets hwf hq hp (.inl (by rw [hpf', hqf]; decide)) h3 h4 h1 h2
  · obtain ⟨q, hq, -, hqk, h3, h4⟩ := fun_bounds hfit hm hsa
    obtain ⟨q', hq', -, hqk', h5, h6⟩ := obj_bounds hfit hm' hsa'
    exact pieces_meets hwf hq hq' (.inr (by rw [hqk]; exact fun h => hqk' h.symm)) h3 h4 h5 h6
  -- foreign functions
  · intro hmt
    have hae : a = a' := by unfold Bridge.Meets at hmt; omega
    subst hae
    obtain ⟨pc, hpc, hpa⟩ := addrNat_some hsa
    obtain ⟨pc', hpc', hpa'⟩ := addrNat_some hsa'
    have hpe : pc' = pc := Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (hpa'.trans hpa.symm))
    subst hpe
    exact hne (sym_eq_of_ext hsu hsu' (hld.boundary.extInj _ hm _ hm' pc'
      ((L.addr_eq _).trans hpc) ((L.addr_eq _).trans hpc')))

end disjoint

/-! ## The units' symbols in the footprint -/

theorem objsFit_le {L : Link.Linked} {F : Open.Iface} (h : Open.objsFit L F = true) {l : _root_.Label}
    {n al : Nat} (hm : (l, n, al) ∈ F.objs) {m : Nat} (hs : Open.symSize L l = some m) : n ≤ m := by
  unfold Open.objsFit at h
  simp only [List.all_eq_true] at h
  have := h _ hm
  rw [hs] at this
  simpa using this

/-- **An effective extent lies in its symbol's**: the selected object
symbol of a declared object is at least the declared size (`objsFit`);
an object only the image sizes has its symbol's size; and the interface
declares either (`Iface.declares`, given that every object of `F.incs`
has an alignment in `F.objAligns`). -/
theorem effObj_row {L : Link.Linked} {F : Open.Iface} (hfit : Open.declsFit L F = true) (h : Open.objsFit L F = true)
    (hia : ∀ x ∈ F.incs, ∃ al, (x.1, al) ∈ F.objAligns) {l : _root_.Label} {n : Nat}
    (hm : (l, n) ∈ Open.effObjs L F) :
    ∃ d ∈ L.symbols, d.name = l ∧ d.func = false ∧ n ≤ d.size ∧ F.declares l = true := by
  rcases mem_effObjs hm with ⟨al, hm⟩ | ⟨e, hi, -, hs⟩
  · obtain ⟨m, hs, hnm⟩ := objs_le_symSize hfit h hm
    obtain ⟨d, hd, hdn, hdf, hds⟩ := symSize_row hs
    exact ⟨d, hd, hdn, hdf, by omega, declares_of_mem hm⟩
  · obtain ⟨d, hd, hdn, hdf, hds⟩ := symSize_row hs
    obtain ⟨al, hal⟩ := hia _ hi
    refine ⟨d, hd, hdn, hdf, by omega, ?_⟩
    simp only [Open.Iface.declares, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
    exact .inr ⟨_, hal, rfl⟩

theorem symsOf_global {gs : List Cfg.Unit} {u : Nat} {g : Cfg.Unit} (hg : gs[u]? = some g) {y : Lc.Global}
    (hy : y ∈ g.globals) (hp : y.init.isSome = true ∨ 0 < y.size) : (Cfg.symOfRef u y.name, y.size) ∈ Bridge.symsOf gs := by
  unfold Bridge.symsOf
  exact List.mem_flatMap.mpr ⟨(g, u), List.mem_zipIdx_iff_getElem?.mpr hg, Bridge.mem_unitSymSizes_global hy hp⟩

theorem symsOf_func {gs : List Cfg.Unit} {u : Nat} {g : Cfg.Unit} (hg : gs[u]? = some g) {f : Cfg.Func}
    (hf : f ∈ g.funcs) : (Cfg.symOfRef u f.name, 1) ∈ Bridge.symsOf gs := by
  unfold Bridge.symsOf
  refine List.mem_flatMap.mpr ⟨(g, u), List.mem_zipIdx_iff_getElem?.mpr hg, ?_⟩
  simp only [Bridge.unitSymSizes, List.mem_append, List.mem_map]
  exact .inr ⟨f, hf, rfl⟩

/-- A byte the units own outside the stack is in a symbol's extent. -/
theorem inSym_of_owned {gs : List Cfg.Unit} {FL : Bridge.FlatLayout} {x : Nat} (h : Cfg.Owned gs FL x)
    (hs : ¬ (FL.stackLo - 16 ≤ x ∧ x < FL.stackLo)) : Bridge.InSym gs FL x := by
  rcases h with h | ⟨u, g, y, a, hg, hy, -, ha, h1, h2⟩ | ⟨u, f, hf, ha⟩
  · exact absurd h hs
  · exact ⟨_, _, a, Bridge.FlatLayout.mem_syms_of (symsOf_global hg hy (.inr (by omega))), ha, h1, h2⟩
  · obtain ⟨g, fi, hg, hfi⟩ := funcsOf_get hf
    exact ⟨_, _, x, Bridge.FlatLayout.mem_syms_of (symsOf_func hg (List.mem_of_getElem? hfi)), ha, Nat.le_refl _,
      Nat.lt_succ_self _⟩

section footprint

variable {os : List Opts} {gs : List Cfg.Unit} {O : Nat → List Rules.Rule} {objs : List Obj} {bases : List (List Nat)}
  {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked} {st : Link.Linked.Stack}
  {F : Open.Iface} {s₀ : MachineState}

theorem visible_ours {p : Link.Piece} (hp : p ∈ L.pieces) (hpf : p.foreign = false) {x : Nat}
    (h1 : p.base ≤ x) (h2 : x < p.hi) : Open.footprint L st F x :=
  .inr (.inr ⟨(p.base, p.hi), List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hpf]⟩, rfl⟩),
    h1, h2⟩)

/-- **`SymsInFootprint`, unfolded**: every byte the units own, and every
byte of a symbol's extent, is in the loaded image's footprint, for
either profile: the 16 bytes below the stack in its margin, ours in our
pieces (`Image.visible`), a foreign object in its symbol's extent
(`declsFit`, `objsFit`), a foreign function in the `.text` hull. -/
theorem symsInFootprint_of (he : (os.zip ((Select.selUnits O gs).map prepare)).mapM (fun p => emit p.1 p.2 al) = .ok objs)
    (hl : os.length = ((Select.selUnits O gs).map prepare).length) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hld : Open.LinkLoaded L st F s₀ prof)
    (hI : IfaceMx os ((Select.selUnits O gs).map prepare) F) :
    ∀ x, Cfg.Owned gs (Emit.layout L objs st F) x ∨ Bridge.InSym gs (Emit.layout L objs st F) x →
      Open.footprint L st F x := by
  intro x hx
  have hwf := hld.link.wf
  by_cases hs : (Emit.layout L objs st F).stackLo - 16 ≤ x ∧ x < (Emit.layout L objs st F).stackLo
  · have horder := hld.link.loaded.order
    refine .inl ⟨hs.1, ?_⟩
    have h2 : x < st.stackLo := hs.2
    have h3 : st.stackLo ≤ st.top := horder.2
    split <;> omega
  obtain ⟨s, n, b, h, ha, h1, h2⟩ : Bridge.InSym gs (Emit.layout L objs st F) x := by
    rcases hx with hx | hx
    · exact inSym_of_owned hx hs
    · exact hx
  rcases symClass_at he hl hb hbs hf hL hld hI h ha with ⟨u, un, y, items, p, -, -, -, -, -, hrun, hpf, -, hsa⟩ |
      ⟨u, un, fn, p, -, -, -, rfl, hrun, hpf, -, hsa⟩ | ⟨hsu, hm, hsa⟩ | ⟨hsu, rfl, hm, hsa⟩
  · obtain ⟨hp, h3, h4⟩ := run_bounds hwf hrun hsa
    exact visible_ours hp hpf (by omega) (by omega)
  · obtain ⟨hp, h3, h4⟩ := run_bounds hwf hrun hsa
    exact visible_ours hp hpf (by omega) (by omega)
  · obtain ⟨d, hd, hdn, hdf, hle, -⟩ := effObj_row hld.declsFit hld.objsFit hI.incAligns hm
    obtain ⟨pc, hpc, hpa⟩ := addrNat_some hsa
    refine .inr (.inr ⟨(pc.toBitVec.toNat, pc.toBitVec.toNat + d.size), List.mem_append_right _ ?_, by omega, by omega⟩)
    exact List.mem_filterMap.mpr ⟨d, hd, by simp [hdf, hdn, hpc]⟩
  · obtain ⟨q, hq, -, hqk, h3, h4⟩ := fun_bounds hld.declsFit hm hsa
    obtain ⟨r, hr, h5, h6⟩ := text_hull hwf hq hqk
    exact .inr (.inl ⟨r, hr, by omega, by omega⟩)

end footprint

/-- **`LayoutGaps` but for `globalAlign`** (the section alignment of the
units' objects, proved apart). -/
theorem layoutGaps_of {os : List Opts} {gs : List Cfg.Unit} {O : Nat → List Rules.Rule} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked} {st : Link.Linked.Stack}
    {F : Open.Iface} {s₀ : MachineState}
    (he : (os.zip ((Select.selUnits O gs).map prepare)).mapM (fun p => emit p.1 p.2 al) = .ok objs)
    (hl : os.length = ((Select.selUnits O gs).map prepare).length) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hld : Open.LinkLoaded L st F s₀ prof)
    (hI : IfaceMx os ((Select.selUnits O gs).map prepare) F)
    (hga : ∀ u g x, gs[u]? = some g → x ∈ g.globals → ∀ a,
      (Emit.layout L objs st F).symAddr (Cfg.symOfRef u x.name) = some a → 0 < x.align ∧ a % x.align = 0)
    (hvi : ∀ x, (Emit.layout L objs st F).volB x = true →
      ∃ s n a, (s, n) ∈ Bridge.symsOf gs ∧ (Emit.layout L objs st F).symAddr s = some a ∧ a ≤ x ∧ x < a + n) :
    LayoutGaps os gs objs L st F :=
  ⟨hga, symAddr_of he hl hb hbs hf hL hld hI, symBounds_of he hl hb hbs hf hL hld hI, oneSize_of hI,
    disjoint_of he hl hb hbs hf hL hld hI, hvi⟩

end VerifiedCC.Proof.Emit
