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

Every symbol of the units with an address is one of five kinds
(`symClass_of`): an object a unit stores, in our non-text piece of its
kind; a function a unit defines, in our `.text` piece; a foreign object
the units declare (`Open.Iface.objs`), inside a foreign data piece; a
foreign function the units declare (`Open.Iface.extNames`), inside a foreign
`.text` piece; a common of a unit (`isComm`, issue #1077) the link gives
common storage (`CommAt`), the linker's nonforeign blank `.bss` piece.
A common with a strong regular row of its name is that row's symbol: a
stored object of another unit, or a foreign object of `F` (`CommEnv.env`)
(`comm_class`, from `LinkOut.commonRes`; for a successful `linkWith`,
the row the link resolves the name to, `ourCommon_resolves`). A
common's storage is disjoint from every other symbol (`comm_meets`) in
two steps: no stored object's label is in the storage's piece
(`stored_not_common`), so every other symbol's extent is in another
piece (another common's storage has its own label; a function is in
`.text`; a foreign symbol in a foreign piece), and the link's pieces do
not overlap. From it, the `symAddr`, `sym`, `oneSize` and `disjoint`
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

/-- A stored global's (`stored`) label is among its unit's. -/
theorem global_label_mem {o : Opts} {u : Mx.Unit} {obj : Obj} (h : emit o u al = .ok obj) {g : Lc.Global}
    (hg : g ∈ u.globals) {items : Array LeanCFrontend.Ast.DataItem} (hi : stored g = some items) :
    symLabel o g.name ∈ obj.labels := by
  obtain ⟨s, hs, -, -, pre, post, pad, hd, -⟩ := section_of_global o u al hg hi
  unfold Obj.labels
  rw [(emit_ok_eq h).2.1, List.mem_flatMap]
  exact ⟨s, hs, by simp [hd, List.filterMap_append]⟩

/-- A label of a unit's object is among its component's linked labels. -/
theorem objLabel_comp {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component}
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    {u : Nat} {o : Obj} (ho : objs[u]? = some o) {l : Kraken.Label}
    (hl : l ∈ o.labels) :
    ∃ c, (compsOf objs bases foreign)[u]? = some c ∧ l ∈ compLabels (c, u) := by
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
  exact List.mem_flatMap.mpr ⟨p, hpc, hls⟩

/-- **A label of two units' objects is of one unit** (the link's
duplicate-label check). -/
theorem objLabel_unit {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {L : Link.Linked}
    (hb : bases.length = objs.length) (hL : LinkOut (compsOf objs bases foreign) L)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    {u u' : Nat} {o o' : Obj} (ho : objs[u]? = some o) (ho' : objs[u']? = some o') {l : Kraken.Label}
    (hl : l ∈ o.labels) (hl' : l ∈ o'.labels) : u = u' := by
  obtain ⟨c, hc, hx⟩ := objLabel_comp (foreign := foreign) hb hbs ho hl
  obtain ⟨c', hc', hy⟩ := objLabel_comp (foreign := foreign) hb hbs ho' hl'
  have hm : ∀ {i : Nat} {c : Link.Component}, (compsOf objs bases foreign)[i]? = some c →
      (c, i) ∈ (compsOf objs bases foreign).zipIdx := by
    intro i c h; rw [List.mem_zipIdx_iff_getElem?]; simpa using h
  have := eq_of_nodup_flatMap (compLabels_nodup hL) (hm hc) (hm hc') hx hy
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

/-- **The labels of a data section of a unit** include its stored
objects' (`stored`) of that kind. -/
theorem data_labels (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment) {s : ObjSection}
    (hs : s ∈ (emitUnit o u alloc).sections) (hk : s.kind ≠ .text) :
    (((u.globals.filterMap fun g => (stored g).map fun items => (g, items, globalKind g items)).filter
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
  have hes : es = ((u.globals.filterMap fun g => (stored g).map fun items => (g, items, globalKind g items)).filter
      (·.2.2 == k')).flatMap fun x => emitGlobal o u x.1 x.2.1 (k' == .bss) := by
    rcases hk' with ⟨rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hk
    all_goals rfl
  rw [hes]
  refine List.Sublist.cons _ ?_
  show List.Sublist _ (dirLabels _)
  rw [dirLabels_globals]
  exact List.Sublist.refl _

/-- **Two stored objects (`stored`) of a unit with one label are one.** -/
theorem globalLabel_inj {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {L : Link.Linked}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hL : LinkOut (compsOf objs bases foreign) L) (hwf : L.wfErrors = [])
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {y y' : Lc.Global} (hy : y ∈ un.globals) (hy' : y' ∈ un.globals)
    {items items' : Array LeanCFrontend.Ast.DataItem} (hi : stored y = some items) (hi' : stored y' = some items')
    (heq : symLabel (optsOf os u) y.name = symLabel (optsOf os u) y'.name) : y = y' := by
  obtain ⟨o, ho, heo⟩ := objs_get os ms objs he hl u un hu
  obtain ⟨s, hs, hk, -, pre, post, pad, hd, -⟩ := section_of_global (optsOf os u) un al hy hi
  obtain ⟨s', hs', hk', -, pre', post', pad', hd', -⟩ := section_of_global (optsOf os u) un al hy' hi'
  have hsE := hs
  rw [← (emit_ok_eq heo).2.1] at hs hs'
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hs'
  obtain ⟨b, base, -, -, hmem⟩ := our_piece hb hL hbs ho hj
  obtain ⟨b', base', -, -, hmem'⟩ := our_piece hb hL hbs ho hj'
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
  have hm : ∀ {z : Lc.Global} {its : Array LeanCFrontend.Ast.DataItem}, z ∈ un.globals → stored z = some its →
      globalKind z its = o.sections[j].kind →
      (z, its, globalKind z its) ∈ (un.globals.filterMap fun g => (stored g).map fun items => (g, items, globalKind g items)).filter
        (·.2.2 == o.sections[j].kind) := by
    intro z its hz hzi hzk
    exact List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨z, hz, by simp [hzi]⟩, by simp [hzk]⟩
  have := inj_of_nodup_map (hnd.sublist hsub) (hm hy hi hk.symm) (hm hy' hi' (by rw [← hk', hk2])) heq
  exact (Prod.mk.inj this).1

/-- `r` is defined by the unit with storage in its object: one of its
functions or of its stored objects (`stored`; a common is not). -/
def DefIn (un : Mx.Unit) (r : SymRef) : Prop :=
  (∃ fn ∈ un.funcs, fn.name = r) ∨ ∃ y ∈ un.globals, ∃ items, stored y = some items ∧ y.name = r

theorem defIn_label_mem {o : Opts} {un : Mx.Unit} {obj : Obj} (h : emit o un al = .ok obj) {r : SymRef}
    (hr : DefIn un r) : symLabel o r ∈ obj.labels := by
  rcases hr with ⟨fn, hf, rfl⟩ | ⟨y, hy, items, hi, rfl⟩
  · exact func_label_mem h hf
  · exact global_label_mem h hy hi

/-- **Two definitions with one label are of one symbol.** -/
theorem defLabel_inj {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {L : Link.Linked}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : LinkOut (compsOf objs bases foreign) L) (hwf : L.wfErrors = [])
    {u u' : Nat} {un un' : Mx.Unit} (hu : ms[u]? = some un) (hu' : ms[u']? = some un') {r r' : SymRef}
    (hr : DefIn un r) (hr' : DefIn un' r') (heq : symLabel (optsOf os u) r = symLabel (optsOf os u') r') :
    u = u' ∧ r = r' := by
  obtain ⟨o, ho, heo⟩ := objs_get os ms objs he hl u un hu
  obtain ⟨o', ho', heo'⟩ := objs_get os ms objs he hl u' un' hu'
  have huu : u = u' := objLabel_unit hb hL hbs ho ho'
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

/-! ## The five kinds of symbol -/

/-- **A common of the units in its storage** (kind (5) of `SymClass`):
the symbol `s` is a common of unit `u` (`isComm`), of size `n`, at `a`,
the base of a nonforeign blank `.bss` piece of the link of `o ≥ n` bytes
labelled with its name, `a` a multiple of its alignment. This records
the piece's shape and placement only, with no correspondence to the
link's inputs; that the piece is the name's common storage holds of the
witness `comm_class` gives, for the emitted units and a successful
`linkWith` (`ourCommon_resolves`). -/
def CommAt (ms : List Mx.Unit) (L : Link.Linked) (s : C.Sym) (n a : Nat) : Prop :=
  ∃ (u : Nat) (un : Mx.Unit) (y : Lc.Global) (o : Nat),
    ms[u]? = some un ∧ y ∈ un.globals ∧ isComm y = true ∧ s = Cfg.symOfRef u y.name ∧ n = y.size ∧ n ≤ o ∧
    a % y.align = 0 ∧
    ({ foreign := false, kind := .bss, base := a, dirs := [⟨.label y.name.name, 0⟩, Link.blank o] } : Link.Piece) ∈
      L.pieces

/-- **Where a symbol of the units is**, at address `a` with size `n`:
(1) an object unit `u` stores (`DefIn`), its label starting a run of `n` bytes
in our non-text piece `p`; (2) a function unit `u` defines, its label
starting a run of a byte in our `.text` piece `p`; (3) a foreign object
the units declare (`F.objs`, with the declarations' size `n`); (4) a
foreign function the units declare (`F.extNames`), of size `1`; (5) a
common of unit `u` (`isComm`, issue #1077) in common storage
(`CommAt`): a nonforeign blank `.bss` piece `[a, a + o)` of the link,
labelled with the name at `a`, of at least the common's size `n`, `a` a
multiple of its alignment. -/
def SymClass (os : List Opts) (ms : List Mx.Unit) (L : Link.Linked) (F : Open.Iface) (s : C.Sym) (n a : Nat) :
    Prop :=
  (∃ (u : Nat) (un : Mx.Unit) (y : Lc.Global) (items : Array LeanCFrontend.Ast.DataItem) (p : Link.Piece),
      ms[u]? = some un ∧ y ∈ un.globals ∧ stored y = some items ∧ s = Cfg.symOfRef u y.name ∧ n = y.size ∧
      LabelRunIn L (symLabel (optsOf os u) y.name) n p ∧ p.foreign = false ∧ p.kind ≠ .text ∧
      symNat L (symLabel (optsOf os u) y.name) = some a) ∨
  (∃ (u : Nat) (un : Mx.Unit) (fn : Mx.Func) (p : Link.Piece),
      ms[u]? = some un ∧ fn ∈ un.funcs ∧ s = Cfg.symOfRef u fn.name ∧ n = 1 ∧
      LabelRunIn L (symLabel (optsOf os u) fn.name) 1 p ∧ p.foreign = false ∧ p.kind = .text ∧
      symNat L (symLabel (optsOf os u) fn.name) = some a) ∨
  (∃ al, s.unit = none ∧ (s.name, n, al) ∈ F.objs ∧ Open.addrNat L s.name = some a) ∨
  (s.unit = none ∧ n = 1 ∧ s.name ∈ F.extNames ∧ Open.addrNat L s.name = some a) ∨
  CommAt ms L s n a

theorem mx_symsOf_mem {ms : List Mx.Unit} {s : C.Sym} {n : Nat} (h : (s, n) ∈ Mx.symsOf ms) :
    ∃ u un, ms[u]? = some un ∧ ((∃ y ∈ un.globals, s = Cfg.symOfRef u y.name ∧ n = y.size) ∨
      (∃ d ∈ un.decls, s = Cfg.symOfRef u d.name ∧ n = 1) ∨ (∃ fn ∈ un.funcs, s = Cfg.symOfRef u fn.name ∧ n = 1)) := by
  simp only [Mx.symsOf, List.mem_flatMap, List.mem_append, List.mem_map] at h
  obtain ⟨⟨un, u⟩, hz, h⟩ := h
  refine ⟨u, un, List.mem_zipIdx_iff_getElem?.mp hz, ?_⟩
  rcases h with (⟨y, hy, he⟩ | ⟨d, hd, he⟩) | ⟨fn, hf, he⟩ <;> simp only [Prod.mk.injEq] at he
  · exact .inl ⟨y, hy, he.1.symm, he.2.symm⟩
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
  {foreign : List Link.Component} {L : Link.Linked} {st : Link.Linked.Stack}
  {F : Open.Iface} {s₀ : MachineState}

theorem ourObj_class (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hL : LinkOut (compsOf objs bases foreign) L) (hwf : L.wfErrors = [])
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {y : Lc.Global} (hy : y ∈ un.globals)
    {items : Array LeanCFrontend.Ast.DataItem} (hi : stored y = some items) {s : C.Sym} (hs : s = Cfg.symOfRef u y.name) :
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
    (hL : LinkOut (compsOf objs bases foreign) L) (hwf : L.wfErrors = [])
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {fn : Mx.Func} (hfn : fn ∈ un.funcs)
    {s : C.Sym} (hs : s = Cfg.symOfRef u fn.name) :
    ∃ a, (Emit.layout L objs st F).symAddr s = some a ∧ SymClass os ms L F s 1 a := by
  obtain ⟨fi, hfi⟩ := List.getElem?_of_mem hfn
  obtain ⟨p, hrun, hpf, hpk⟩ := func_runIn he hl hb hbs hf hL hwf hu hfi
  obtain ⟨a, ha, -⟩ := labelRun_addr hwf hrun
  refine ⟨a, ?_, .inr (.inl ⟨u, un, fn, p, hu, hfn, hs, rfl, hrun, hpf, hpk, ha⟩)⟩
  rw [layout_symAddr, hs, symName_func he hl hu hfn, Option.bind_some, ha]

/-- A component of the link is one of our objects' or a foreign one. -/
theorem compsOf_get {objs : List Obj} {bases : List (List Nat)} {foreign : List Link.Component}
    (hb : bases.length = objs.length) {j : Nat} {c : Link.Component} (hc : (compsOf objs bases foreign)[j]? = some c) :
    (∃ o b, objs[j]? = some o ∧ bases[j]? = some b ∧ c = o.component b) ∨ c ∈ foreign := by
  rcases Nat.lt_or_ge j objs.length with hj | hj
  · left
    rw [compsOf, List.getElem?_append_left (by simp; omega), List.getElem?_map] at hc
    have hz : (objs.zip bases)[j]? = some (objs[j], bases[j]'(by omega)) := by
      rw [List.getElem?_zip_eq_some]; exact ⟨List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega)⟩
    rw [hz] at hc
    simp only [Option.map_some, Option.some.injEq] at hc
    exact ⟨_, _, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega), hc.symm⟩
  · right
    rw [compsOf, List.getElem?_append_right (by simp; omega)] at hc
    exact List.mem_of_getElem? hc

/-- **A regular definition of an emitted unit** is one of its external
functions' or of its external stored objects' (`stored`). -/
theorem emit_def_regular {o : Opts} {un : Mx.Unit} {obj : Obj} (h : emit o un al = .ok obj) {d : Link.SymDef}
    (hd : d ∈ obj.defs) (hr : d.form = .regular) :
    (∃ fn ∈ un.funcs, fn.name.internal = false ∧ d.name = fn.name.name) ∨
      (∃ y ∈ un.globals, ∃ items, stored y = some items ∧ y.name.internal = false ∧ d.name = y.name.name) := by
  rw [(emit_ok_eq h).2.2.1] at hd
  simp only [emitUnit, List.mem_append, List.mem_map, List.mem_filter, Bool.not_eq_true'] at hd
  rcases hd with (⟨⟨f, c⟩, ⟨hx, hi⟩, rfl⟩ | ⟨⟨y, items, k⟩, ⟨hy, hi⟩, rfl⟩) | ⟨g, -, rfl⟩
  · obtain ⟨⟨f', fi⟩, hf', he⟩ := hx
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact .inl ⟨f', List.mem_of_getElem? (i := fi) (by simpa using List.mem_zipIdx_iff_getElem?.mp hf'), hi, rfl⟩
  · obtain ⟨y', hy', he⟩ := List.mem_filterMap.mp hy
    cases hs : stored y' with
    | none => rw [hs] at he; cases he
    | some its =>
      rw [hs] at he
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, -⟩ := he
      exact .inr ⟨y', hy', its, hs, hi, rfl⟩
  · cases hr

/-- **A common of an emitted unit is a common request** of its object,
of its size and alignment. -/
theorem emit_def_comm {o : Opts} {un : Mx.Unit} {obj : Obj} (h : emit o un al = .ok obj) {y : Lc.Global}
    (hy : y ∈ un.globals) (hc : isComm y = true) :
    ({ name := y.name.name, func := false, size := y.size, form := .common y.align } : Link.SymDef) ∈ obj.defs := by
  rw [(emit_ok_eq h).2.2.1]
  simp only [emitUnit]
  exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hy, hc⟩))

theorem isComm_external {y : Lc.Global} (h : isComm y = true) : y.name.internal = false := by
  simp only [isComm, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1.2

/-- **A stored external object of an emitted unit is a strong regular
definition** of its object. -/
theorem emit_def_stored {o : Opts} {un : Mx.Unit} {obj : Obj} (h : emit o un al = .ok obj) {y : Lc.Global}
    (hy : y ∈ un.globals) {items : Array LeanCFrontend.Ast.DataItem} (hs : stored y = some items)
    (hint : y.name.internal = false) :
    ({ name := y.name.name, func := false, size := y.size } : Link.SymDef) ∈ obj.defs := by
  rw [(emit_ok_eq h).2.2.1]
  simp only [emitUnit]
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(y, items, globalKind y items), ?_, rfl⟩))
  refine List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨y, hy, by rw [hs]; rfl⟩, by simp [hint]⟩

/-- **Where a common of the units is** (issue #1077): the link preempts
it by a strong regular definition, of one of our units (a stored object,
kind (1); a function of the name is excluded by `IfaceMx.oneKind`) or of
a foreign component (an object of `F`, kind (3), by `CommEnv.env`), or,
with neither, gives it common storage (kind (5), `LinkOut.commonRes`). -/
theorem comm_class (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hL : LinkOut (compsOf objs bases foreign) L) (hld : Open.LinkLoaded L st F s₀ prof)
    (hI : IfaceMx os ms F) (hce : CommEnv ms foreign F)
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {y : Lc.Global} (hy : y ∈ un.globals) (hc : isComm y = true) :
    ∃ a, (Emit.layout L objs st F).symAddr (Cfg.symOfRef u y.name) = some a ∧
      SymClass os ms L F (Cfg.symOfRef u y.name) y.size a ∧
      ((∃ (u' : Nat) (un' : Mx.Unit) (y' : Lc.Global) (items' : Array LeanCFrontend.Ast.DataItem),
          ms[u']? = some un' ∧ y' ∈ un'.globals ∧ stored y' = some items' ∧
          Cfg.symOfRef u y.name = Cfg.symOfRef u' y'.name) ∨
        ((∃ c ∈ foreign, ∃ d ∈ c.defs, d.name = y.name.name ∧ d.form = .regular ∧ d.weak = false) ∧
          (y.name.name, y.size, y.align) ∈ F.objs) ∨
        (a % y.align = 0 ∧ CommAt ms L (Cfg.symOfRef u y.name) y.size a ∧
          (¬ ∃ c ∈ foreign, ∃ d ∈ c.defs, d.name = y.name.name ∧ d.form = .regular ∧ d.weak = false) ∧
          ∀ (u' : Nat) (un' : Mx.Unit) (y' : Lc.Global), ms[u']? = some un' → y' ∈ un'.globals →
            Cfg.symOfRef u' y'.name = Cfg.symOfRef u y.name → (stored y').isNone)) := by
  have hwf := hld.link.wf
  have hint := isComm_external hc
  have hsu : (Cfg.symOfRef u y.name).unit = none := by simp [Cfg.symOfRef, hint]
  have hsn : (Cfg.symOfRef u y.name).name = y.name.name := by simp [Cfg.symOfRef, hint]
  obtain ⟨o, ho, heo⟩ := objs_get os ms objs he hl u un hu
  obtain ⟨b, -, hcu⟩ := comps_get (foreign := foreign) hb ho
  rcases hL.commonRes u _ hcu rfl _ (emit_def_comm heo hy hc) y.align rfl with
    ⟨j, c', d', hc', hd', hn, hr, hw⟩ | ⟨hns, a, w, hal, hle, hp⟩
  · rcases compsOf_get hb hc' with ⟨o', b', ho', -, rfl⟩ | hcf
    · -- preempted by one of our units
      have hj : j < ms.length := by
        rw [← objs_length os ms objs he hl]
        exact (List.getElem?_eq_some_iff.mp ho').1
      obtain ⟨un', hu'⟩ : ∃ un', ms[j]? = some un' := ⟨ms[j], List.getElem?_eq_getElem hj⟩
      obtain ⟨o'', ho'', heo'⟩ := objs_get os ms objs he hl j un' hu'
      rw [ho'] at ho''; cases ho''
      rcases emit_def_regular heo' hd' hr with ⟨fn, hfn, hfi, hdn⟩ | ⟨y', hy', items', hi', hyi, hdn⟩
      · exfalso
        refine hI.oneKind u j un un' y fn.name hu hu' hy (.inr (List.mem_map_of_mem hfn)) ?_
        simp only [Cfg.symOfRef, hint, hfi]
        rw [← hdn, hn]; rfl
      · have hsym : Cfg.symOfRef u y.name = Cfg.symOfRef j y'.name := by
          simp only [Cfg.symOfRef, hint, hyi]
          rw [← hdn, hn]; rfl
        obtain ⟨a, ha, hcl⟩ := ourObj_class (st := st) he hl hb hbs hL hwf hu' hy' hi' hsym
        rw [← hI.sameSize u j un un' y y' hu hu' hy hy' hsym] at hcl
        exact ⟨a, ha, hcl, .inl ⟨j, un', y', items', hu', hy', hi', hsym⟩⟩
    · -- preempted by a foreign component: the environment's object
      have hfr : ∃ c ∈ foreign, ∃ d ∈ c.defs, d.name = y.name.name ∧ d.form = .regular ∧ d.weak = false :=
        ⟨c', hcf, d', hd', hn, hr, hw⟩
      have hm := hce.env u un y hu hy hint ⟨u, un, y, hu, hy, hc, rfl⟩ hfr
      obtain ⟨-, a, ha, -⟩ := declObj_placed hld.declsFit hm
      exact ⟨a, by rw [symAddr_ext hsu, hsn, ha],
        .inr (.inr (.inl ⟨y.align, hsu, by rw [hsn]; exact hm, by rw [hsn]; exact ha⟩)), .inr (.inl ⟨hfr, hm⟩)⟩
  · -- common storage
    have hsa : symNat L y.name.name = some a := by
      have := labelRun_at hwf hp (A := []) (G := [Link.blank w]) (C := []) rfl
      simpa [Emit.sizeOf] using this
    have h5 : CommAt ms L (Cfg.symOfRef u y.name) y.size a := ⟨u, un, y, w, hu, hy, hc, rfl, rfl, hle, hal, hp⟩
    have hnf : ¬ ∃ c ∈ foreign, ∃ d ∈ c.defs, d.name = y.name.name ∧ d.form = .regular ∧ d.weak = false := by
      rintro ⟨c', hcf, d', hd', hn, hr, hw⟩
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_append_right _ hcf : c' ∈ compsOf objs bases foreign)
      exact hns ⟨j, c', d', hj, hd', hn, hr, hw⟩
    have hno : ∀ (u' : Nat) (un' : Mx.Unit) (y' : Lc.Global), ms[u']? = some un' → y' ∈ un'.globals →
        Cfg.symOfRef u' y'.name = Cfg.symOfRef u y.name → (stored y').isNone := by
      intro u' un' y' hu' hy' hsym
      cases hs : stored y' with
      | none => rfl
      | some items =>
        exfalso
        have hint' : y'.name.internal = false := by
          cases hi : y'.name.internal
          · rfl
          · simp [Cfg.symOfRef, hi, hint] at hsym
        have hnm : y'.name.name = y.name.name := by
          have := congrArg C.Sym.name hsym
          simpa [Cfg.symOfRef, hint, hint'] using this
        obtain ⟨o', ho', heo'⟩ := objs_get os ms objs he hl u' un' hu'
        obtain ⟨b', -, hcu'⟩ := comps_get (foreign := foreign) hb ho'
        exact hns ⟨u', _, _, hcu', emit_def_stored heo' hy' hs hint', hnm, rfl, rfl⟩
    exact ⟨a, by rw [symAddr_ext hsu, hsn]; exact hsa, .inr (.inr (.inr (.inr h5))), .inr (.inr ⟨hal, h5, hnf, hno⟩)⟩

/-- **The classification**: every symbol of the units has an address,
and is one of the five kinds (`SymClass`) there. -/
theorem symClass_of (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : LinkOut (compsOf objs bases foreign) L) (hld : Open.LinkLoaded L st F s₀ prof)
    (hI : IfaceMx os ms F) (hce : CommEnv ms foreign F) {s : C.Sym} {n : Nat} (h : (s, n) ∈ Mx.symsOf ms) :
    ∃ a, (Emit.layout L objs st F).symAddr s = some a ∧ SymClass os ms L F s n a := by
  have hwf := hld.link.wf
  -- a definition `y'` (unit `u'`) of the symbol: stored, or a common
  have viaDef : ∀ (u' : Nat) (un' : Mx.Unit) (y' : Lc.Global) (items' : Array LeanCFrontend.Ast.DataItem),
      ms[u']? = some un' → y' ∈ un'.globals → y'.init = some items' →
      ∃ a, (Emit.layout L objs st F).symAddr (Cfg.symOfRef u' y'.name) = some a ∧
        SymClass os ms L F (Cfg.symOfRef u' y'.name) y'.size a := by
    intro u' un' y' items' hu' hy' hi'
    cases hc : isComm y' with
    | false => exact ourObj_class he hl hb hbs hL hwf hu' hy' ((stored_of_not_comm hc).trans hi') rfl
    | true =>
      obtain ⟨a, ha, hcl, -⟩ := comm_class he hl hb hbs hL hld hI hce hu' hy' hc
      exact ⟨a, ha, hcl⟩
  obtain ⟨u, un, hu, hcase⟩ := mx_symsOf_mem h
  rcases hcase with ⟨y, hy, rfl, rfl⟩ | ⟨d, hd, rfl, rfl⟩ | ⟨fn, hfn, rfl, rfl⟩
  · cases hi : y.init with
    | some items => exact viaDef u un y items hu hy hi
    | none =>
      cases hint : y.name.internal with
      | true =>
        obtain ⟨y', hy', hn', hi'⟩ := hI.objLocalDef u un y hu hy hint
        obtain ⟨items', hi'⟩ := Option.isSome_iff_exists.mp hi'
        have hsz := hI.sameSize u u un un y y' hu hu hy hy' (by rw [hn'])
        have hsym : Cfg.symOfRef u y.name = Cfg.symOfRef u y'.name := by rw [hn']
        rw [hsz, hsym]
        exact viaDef u un y' items' hu hy' hi'
      | false =>
        by_cases hex : ∃ (u' : Nat) (un' : Mx.Unit) (y' : Lc.Global), ms[u']? = some un' ∧ y' ∈ un'.globals ∧ y'.name = y.name ∧ y'.init.isSome
        · obtain ⟨u', un', y', hu', hy', hn', hi'⟩ := hex
          obtain ⟨items', hi'⟩ := Option.isSome_iff_exists.mp hi'
          have hsym : Cfg.symOfRef u y.name = Cfg.symOfRef u' y'.name := by
            simp [Cfg.symOfRef, hn', hint]
          rw [hI.sameSize u u' un un' y y' hu hu' hy hy' hsym, hsym]
          exact viaDef u' un' y' items' hu' hy' hi'
        · have hm := hI.objDecl u un y hu hy hi hint (fun u' un' y' hu' hy' hn' => by
            cases h' : y'.init with
            | none => rfl
            | some _ => exact absurd ⟨u', un', y', hu', hy', hn', by simp [h']⟩ hex)
          have hsu : (Cfg.symOfRef u y.name).unit = none := by simp [Cfg.symOfRef, hint]
          have hsn : (Cfg.symOfRef u y.name).name = y.name.name := by simp [Cfg.symOfRef, hint]
          obtain ⟨-, a, ha, -⟩ := declObj_placed hld.declsFit hm
          refine ⟨a, by rw [symAddr_ext hsu, hsn, ha], .inr (.inr (.inl ⟨y.align, hsu, by rw [hsn]; exact hm, by rw [hsn]; exact ha⟩))⟩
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
      exact ⟨a, by rw [symAddr_ext hsu, hsn, ha], .inr (.inr (.inr (.inl ⟨hsu, rfl, by rw [hsn]; exact hlk, by rw [hsn]; exact ha⟩)))⟩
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

theorem obj_bounds {L : Link.Linked} {F : Open.Iface} (h : Open.declsFit L F = true) {l : _root_.Label} {n al : Nat}
    (hm : (l, n, al) ∈ F.objs) {a : Nat} (ha : Open.addrNat L l = some a) :
    ∃ p ∈ L.pieces, p.foreign = true ∧ p.kind ≠ .text ∧ p.base ≤ a ∧ a + n ≤ p.hi := by
  obtain ⟨-, a', ha', -, ⟨p, hp, h1, h2, h3, h4⟩, -⟩ := declObj_placed h hm
  rw [ha] at ha'; cases ha'
  exact ⟨p, hp, h1, h2, h3, h4⟩

/-- A common's storage piece ends at least its size past its base. -/
theorem comm_hi {nm : Kraken.Label} {a n o : Nat} (h : n ≤ o) :
    a + n ≤ ({ foreign := false, kind := .bss, base := a, dirs := [⟨.label nm, 0⟩, Link.blank o] } : Link.Piece).hi := by
  simp [Link.Piece.hi, Link.Piece.size, Emit.sizeOf, Link.blank]; omega

/-- Every symbol of the units with an address lies inside a linked piece. -/
theorem symClass_piece {os : List Opts} {ms : List Mx.Unit} {L : Link.Linked} {F : Open.Iface}
    (hwf : L.wfErrors = []) (hfit : Open.declsFit L F = true) {s : C.Sym} {n a : Nat}
    (h : SymClass os ms L F s n a) : ∃ p ∈ L.pieces, p.base ≤ a ∧ a + n ≤ p.hi := by
  rcases h with ⟨u, un, y, items, p, -, -, -, -, -, hrun, -, -, ha⟩ | ⟨u, un, fn, p, -, -, -, rfl, hrun, -, -, ha⟩ |
    ⟨al, -, hm, ha⟩ | ⟨-, rfl, hm, ha⟩
  · obtain ⟨hp, h1, h2⟩ := run_bounds hwf hrun ha; exact ⟨p, hp, h1, h2⟩
  · obtain ⟨hp, h1, h2⟩ := run_bounds hwf hrun ha; exact ⟨p, hp, h1, h2⟩
  · obtain ⟨p, hp, -, -, h1, h2⟩ := obj_bounds hfit hm ha; exact ⟨p, hp, h1, h2⟩
  · obtain ⟨p, hp, -, -, h1, h2⟩ := fun_bounds hfit hm ha; exact ⟨p, hp, h1, h2⟩
  · rename_i hc
    obtain ⟨u, un, y, o, -, -, -, -, -, hno, -, hp⟩ := hc
    exact ⟨_, hp, Nat.le_refl _, comm_hi hno⟩

theorem pieces_meets {L : Link.Linked} (hwf : L.wfErrors = []) {p q : Link.Piece} (hp : p ∈ L.pieces)
    (hq : q ∈ L.pieces) (hne : p.foreign ≠ q.foreign ∨ p.kind ≠ q.kind) {a n a' n' : Nat} (h1 : p.base ≤ a)
    (h2 : a + n ≤ p.hi) (h3 : q.base ≤ a') (h4 : a' + n' ≤ q.hi) : ¬ Bridge.Meets a n a' n' :=
  pieces_disjoint hwf hp hq (fun he => by subst he; rcases hne with h | h <;> exact h rfl) h1 h2 h3 h4

section fields

variable {os : List Opts} {gs : List Cfg.Unit} {O : Nat → List Rules.Rule × Bool} {objs : List Obj} {bases : List (List Nat)}
  {foreign : List Link.Component} {L : Link.Linked} {st : Link.Linked.Stack}
  {F : Open.Iface} {s₀ : MachineState}

theorem symClass_at (he : (os.zip ((Select.selUnits O gs).map prepare)).mapM (fun p => emit p.1 p.2 al) = .ok objs)
    (hl : os.length = ((Select.selUnits O gs).map prepare).length) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : LinkOut (compsOf objs bases foreign) L) (hld : Open.LinkLoaded L st F s₀ prof)
    (hI : IfaceMx os ((Select.selUnits O gs).map prepare) F) (hce : CommEnv ((Select.selUnits O gs).map prepare) foreign F) {s : C.Sym} {n a : Nat} (h : (s, n) ∈ Bridge.symsOf gs)
    (ha : (Emit.layout L objs st F).symAddr s = some a) : SymClass os ((Select.selUnits O gs).map prepare) L F s n a := by
  rw [← Select.symsOf_selUnits, ← Destruct.symsOf_prepare] at h
  obtain ⟨a', ha', hc⟩ := symClass_of he hl hb hbs hf hL hld hI hce h
  rw [ha] at ha'; cases ha'
  exact hc

/-- **`LayoutGaps.symAddr`**: every symbol of the units has an address. -/
theorem symAddr_of (he : (os.zip ((Select.selUnits O gs).map prepare)).mapM (fun p => emit p.1 p.2 al) = .ok objs)
    (hl : os.length = ((Select.selUnits O gs).map prepare).length) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : LinkOut (compsOf objs bases foreign) L) (hld : Open.LinkLoaded L st F s₀ prof)
    (hI : IfaceMx os ((Select.selUnits O gs).map prepare) F) (hce : CommEnv ((Select.selUnits O gs).map prepare) foreign F) :
    ∀ s n, (s, n) ∈ Bridge.symsOf gs → s ∈ Cfg.syms gs → ((Emit.layout L objs st F).symAddr s).isSome := by
  intro s n h _
  rw [← Select.symsOf_selUnits, ← Destruct.symsOf_prepare] at h
  obtain ⟨a, ha, -⟩ := symClass_of (st := st) he hl hb hbs hf hL hld hI hce h
  rw [ha]; rfl

/-- **`LayoutGaps.sym`**: a symbol's extent is above address 0, below
`addrBound`, and off the stack and the 16 bytes below it. -/
theorem symBounds_of (he : (os.zip ((Select.selUnits O gs).map prepare)).mapM (fun p => emit p.1 p.2 al) = .ok objs)
    (hl : os.length = ((Select.selUnits O gs).map prepare).length) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : LinkOut (compsOf objs bases foreign) L) (hld : Open.LinkLoaded L st F s₀ prof)
    (hI : IfaceMx os ((Select.selUnits O gs).map prepare) F) (hce : CommEnv ((Select.selUnits O gs).map prepare) foreign F) :
    ∀ s n a, (s, n) ∈ Bridge.symsOf gs → (Emit.layout L objs st F).symAddr s = some a → 0 < a ∧
      a + n ≤ C.Mem.addrBound ∧ (a + n + 16 ≤ st.stackLo ∨ st.top ≤ a) := by
  intro s n a h ha
  obtain ⟨p, hp, h1, h2⟩ := symClass_piece hld.link.wf hld.declsFit (symClass_at he hl hb hbs hf hL hld hI hce h ha)
  exact inPiece_bounds hld hp h1 h2

/-- **`LayoutGaps.oneSize`**: the entries of one symbol have one size
(`IfaceMx.sameSize` for objects; declarations and functions have size
`1`, and no symbol is both, `IfaceMx.oneKind`). -/
theorem oneSize_of (hI : IfaceMx os ((Select.selUnits O gs).map prepare) F) :
    ∀ s n n', (s, n) ∈ Bridge.symsOf gs → (s, n') ∈ Bridge.symsOf gs → n = n' := by
  intro s n n' h h'
  rw [← Select.symsOf_selUnits, ← Destruct.symsOf_prepare] at h h'
  obtain ⟨u, un, hu, hc⟩ := mx_symsOf_mem h
  obtain ⟨u', un', hu', hc'⟩ := mx_symsOf_mem h'
  rcases hc with ⟨y, hy, hs, rfl⟩ | ⟨d, hd, hs, rfl⟩ | ⟨fn, hfn, hs, rfl⟩ <;>
    rcases hc' with ⟨y', hy', hs', rfl⟩ | ⟨d', hd', hs', rfl⟩ | ⟨fn', hfn', hs', rfl⟩
  · exact hI.sameSize u u' un un' y y' hu hu' hy hy' (hs.symm.trans hs')
  · exact absurd (hs.symm.trans hs') (hI.oneKind u u' un un' y d'.name hu hu' hy (.inl (List.mem_map_of_mem hd')))
  · exact absurd (hs.symm.trans hs') (hI.oneKind u u' un un' y fn'.name hu hu' hy (.inr (List.mem_map_of_mem hfn')))
  · exact absurd (hs'.symm.trans hs) (hI.oneKind u' u un' un y' d.name hu' hu hy' (.inl (List.mem_map_of_mem hd)))
  · rfl
  · rfl
  · exact absurd (hs'.symm.trans hs) (hI.oneKind u' u un' un y' fn.name hu' hu hy' (.inr (List.mem_map_of_mem hfn)))
  · rfl
  · rfl

end fields

theorem ours_meets {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {L : Link.Linked}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : LinkOut (compsOf objs bases foreign) L) (hwf : L.wfErrors = [])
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

/-- **No stored object's label is in a common's storage piece**: a
stored object's section has a blank before the object's label
(`section_of_global`), a common's piece only the label and then a blank;
labels being unique (`wf_labels_nodup`), the two pieces would be one. -/
theorem stored_not_common {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {L : Link.Linked}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hL : LinkOut (compsOf objs bases foreign) L) (hwf : L.wfErrors = [])
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {y : Lc.Global} (hy : y ∈ un.globals)
    {items : Array LeanCFrontend.Ast.DataItem} (hi : stored y = some items) {P : Link.Piece} (hP : P ∈ L.pieces)
    {nm : Kraken.Label} {o : Nat} (hd : P.dirs = [⟨.label nm, 0⟩, Link.blank o])
    (hlab : symLabel (optsOf os u) y.name ∈ P.labels) : False := by
  obtain ⟨ob, hob, heo⟩ := objs_get os ms objs he hl u un hu
  obtain ⟨sc, hs, -, -, pre, post, pad, hsd, -⟩ := section_of_global (optsOf os u) un al hy hi
  rw [← (emit_ok_eq heo).2.1] at hs
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨b, base, -, -, hmem⟩ := our_piece hb hL hbs hob hj
  have hx : symLabel (optsOf os u) y.name ∈
      Link.Piece.labels { foreign := false, kind := ob.sections[j].kind, base, dirs := ob.sections[j].dirs } := by
    simp [Link.Piece.labels, hsd, List.filterMap_append]
  have hpe := eq_of_nodup_flatMap (wf_labels_nodup hwf) hmem hP hx hlab
  have hdd := congrArg Link.Piece.dirs hpe
  simp only at hdd
  rw [hsd, hd] at hdd
  rcases pre with _ | ⟨x, _ | ⟨x2, pre⟩⟩ <;> simp [Link.blank] at hdd

/-- **A common's storage is disjoint from every other symbol** of the
units, each in another piece, which the link's pieces' non-overlap
separates: another common's storage by its one label; a stored
object's run (possibly in `.bss` too) by the storage's directive shape
and label uniqueness (`stored_not_common`); a function's by its piece's
kind, `.text`; a foreign symbol by its piece's foreign flag. -/
theorem comm_meets {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {L : Link.Linked} {F : Open.Iface}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hL : LinkOut (compsOf objs bases foreign) L) (hwf : L.wfErrors = []) (hfit : Open.declsFit L F = true)
    {u : Nat} {un : Mx.Unit} {y : Lc.Global} {o : Nat} (hu : ms[u]? = some un) (hy : y ∈ un.globals)
    (hc : isComm y = true) {n a : Nat} (hno : n ≤ o)
    (hp : ({ foreign := false, kind := .bss, base := a, dirs := [⟨.label y.name.name, 0⟩, Link.blank o] } : Link.Piece) ∈
      L.pieces)
    {s' : C.Sym} {n' a' : Nat} (hc' : SymClass os ms L F s' n' a') (hne : Cfg.symOfRef u y.name ≠ s') :
    ¬ Bridge.Meets a n a' n' := by
  let P : Link.Piece := { foreign := false, kind := .bss, base := a, dirs := [⟨.label y.name.name, 0⟩, Link.blank o] }
  have h1 : P.base ≤ a := Nat.le_refl _
  have h2 : a + n ≤ P.hi := comm_hi hno
  rcases hc' with ⟨u', un', y', items', p', hu', hy', hi', rfl, -, hrun', -, -, hsa'⟩ |
      ⟨u', un', fn', p', -, -, rfl, rfl, hrun', -, hpk', hsa'⟩ | ⟨al', -, hm', hsa'⟩ | ⟨-, rfl, hm', hsa'⟩ |
      ⟨u', un', y', o', hu', hy', hc'', rfl, rfl, hno', -, hp'⟩
  · obtain ⟨hp', h3, h4⟩ := run_bounds hwf hrun' hsa'
    by_cases hpe : P = p'
    · subst hpe
      exact (stored_not_common he hl hb hbs hL hwf hu' hy' hi' hp rfl (labelRun_mem hrun')).elim
    · exact pieces_disjoint hwf hp hp' hpe h1 h2 h3 h4
  · obtain ⟨hp', h3, h4⟩ := run_bounds hwf hrun' hsa'
    exact pieces_meets hwf hp hp' (.inr (by rw [hpk']; simp)) h1 h2 h3 h4
  · obtain ⟨q, hq, hqf, -, h3, h4⟩ := obj_bounds hfit hm' hsa'
    exact pieces_meets hwf hp hq (.inl (by rw [hqf]; simp)) h1 h2 h3 h4
  · obtain ⟨q, hq, hqf, -, h3, h4⟩ := fun_bounds hfit hm' hsa'
    exact pieces_meets hwf hp hq (.inl (by rw [hqf]; simp)) h1 h2 h3 h4
  · by_cases hpe : P = { foreign := false, kind := .bss, base := a', dirs := [⟨.label y'.name.name, 0⟩, Link.blank o'] }
    · have hn : y.name.name = y'.name.name := by
        have := congrArg Link.Piece.dirs hpe
        simp [P] at this
        exact this.1
      exact absurd (by simp [Cfg.symOfRef, isComm_external hc, isComm_external hc'', hn]) hne
    · exact pieces_disjoint hwf hp hp' hpe h1 h2 (Nat.le_refl _) (comm_hi hno')

section disjoint

variable {os : List Opts} {gs : List Cfg.Unit} {O : Nat → List Rules.Rule × Bool} {objs : List Obj} {bases : List (List Nat)}
  {foreign : List Link.Component} {L : Link.Linked} {st : Link.Linked.Stack}
  {F : Open.Iface} {s₀ : MachineState}

/-- **`LayoutGaps.disjoint`**: distinct symbols of the units have disjoint
extents. Ours are runs of distinct labels (`defLabel_inj`,
`labelRun_disjoint`), or a common's storage, alone in its piece
(`comm_meets`; a common a foreign row preempts is that foreign object);
ours and the environment's are in distinct pieces,
as are foreign objects and foreign functions (`pieces_disjoint`); foreign
objects are disjoint (`declsFit`); foreign functions have distinct
addresses (`Open.Boundary.extInj`) and size `1`. -/
theorem disjoint_of (he : (os.zip ((Select.selUnits O gs).map prepare)).mapM (fun p => emit p.1 p.2 al) = .ok objs)
    (hl : os.length = ((Select.selUnits O gs).map prepare).length) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : LinkOut (compsOf objs bases foreign) L) (hld : Open.LinkLoaded L st F s₀ prof)
    (hI : IfaceMx os ((Select.selUnits O gs).map prepare) F) (hce : CommEnv ((Select.selUnits O gs).map prepare) foreign F) :
    ∀ s n s' n' a a', (s, n) ∈ Bridge.symsOf gs → (s', n') ∈ Bridge.symsOf gs → s ≠ s' →
      (Emit.layout L objs st F).symAddr s = some a → (Emit.layout L objs st F).symAddr s' = some a' →
      ¬ Bridge.Meets a n a' n' := by
  intro s n s' n' a a' h h' hne ha ha'
  have hwf := hld.link.wf
  have hfit := hld.declsFit
  have hc := symClass_at he hl hb hbs hf hL hld hI hce h ha
  have hc' := symClass_at he hl hb hbs hf hL hld hI hce h' ha'
  -- a common in its storage
  by_cases h5 : CommAt ((Select.selUnits O gs).map prepare) L s n a
  · obtain ⟨u, un, y, o, hu, hy, hcm, rfl, rfl, hno, -, hp⟩ := h5
    exact comm_meets he hl hb hbs hL hwf hfit hu hy hcm hno hp hc' hne
  by_cases h5' : CommAt ((Select.selUnits O gs).map prepare) L s' n' a'
  · obtain ⟨u, un, y, o, hu, hy, hcm, rfl, rfl, hno, -, hp⟩ := h5'
    intro hmt
    exact comm_meets he hl hb hbs hL hwf hfit hu hy hcm hno hp hc (Ne.symm hne)
      (by unfold Bridge.Meets at hmt ⊢; omega)
  rcases hc with ⟨u, un, y, items, p, hu, hy, hi, rfl, -, hrun, hpf, hpk, hsa⟩ |
      ⟨u, un, fn, p, hu, hfn, rfl, rfl, hrun, hpf, hpk, hsa⟩ | ⟨al, hsu, hm, hsa⟩ | ⟨hsu, rfl, hm, hsa⟩ | e5
  rotate_right
  · exact absurd e5 h5
  all_goals
    rcases hc' with ⟨u', un', y', items', p', hu', hy', hi', rfl, -, hrun', hpf', hpk', hsa'⟩ |
      ⟨u', un', fn', p', hu', hfn', rfl, rfl, hrun', hpf', hpk', hsa'⟩ | ⟨al', hsu', hm', hsa'⟩ | ⟨hsu', rfl, hm', hsa'⟩ | e5'
  all_goals try (exact absurd e5' h5')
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
    have := declObjs_disjoint hfit hm hm' hn hsa hsa'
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
    {n al : Nat} (hm : (l, n, al) ∈ F.objs) {d : Link.SymDef} (hd : d ∈ L.symbols) (hn : d.name = l)
    (hfn : d.func = false) : n ≤ d.size := by
  unfold Open.objsFit at h
  simp only [List.all_eq_true] at h
  have := h _ hm d hd
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hn, not_true_eq_false, false_or, hfn, Bool.false_eq_true,
    decide_eq_true_eq] at this
  exact this

theorem symsOf_global {gs : List Cfg.Unit} {u : Nat} {g : Cfg.Unit} (hg : gs[u]? = some g) {y : Lc.Global}
    (hy : y ∈ g.globals) : (Cfg.symOfRef u y.name, y.size) ∈ Bridge.symsOf gs := by
  unfold Bridge.symsOf
  refine List.mem_flatMap.mpr ⟨(g, u), List.mem_zipIdx_iff_getElem?.mpr hg, ?_⟩
  simp only [Bridge.unitSymSizes, List.mem_append, List.mem_map]
  exact .inl (.inl ⟨y, hy, rfl⟩)

theorem symsOf_func {gs : List Cfg.Unit} {u : Nat} {g : Cfg.Unit} (hg : gs[u]? = some g) {f : Cfg.Func}
    (hf : f ∈ g.funcs) : (Cfg.symOfRef u f.name, 1) ∈ Bridge.symsOf gs := by
  unfold Bridge.symsOf
  refine List.mem_flatMap.mpr ⟨(g, u), List.mem_zipIdx_iff_getElem?.mpr hg, ?_⟩
  simp only [Bridge.unitSymSizes, List.mem_append, List.mem_map]
  exact .inr ⟨f, hf, rfl⟩

/-- A byte the units own outside the profile's exclusion below the stack
is in a symbol's extent. -/
theorem inSym_of_owned {gs : List Cfg.Unit} {FL : Bridge.FlatLayout} {x : Nat} (h : Cfg.Owned gs FL x)
    (hs : ¬ (FL.stackLo - FL.prof.excl ≤ x ∧ x < FL.stackLo)) : Bridge.InSym gs FL x := by
  rcases h with h | ⟨u, g, y, a, hg, hy, -, ha, h1, h2⟩ | ⟨u, f, hf, ha⟩
  · exact absurd h hs
  · exact ⟨_, _, a, symsOf_global hg hy, ha, h1, h2⟩
  · obtain ⟨g, fi, hg, hfi⟩ := funcsOf_get hf
    exact ⟨_, _, x, symsOf_func hg (List.mem_of_getElem? hfi), ha, Nat.le_refl _, Nat.lt_succ_self _⟩

section footprint

variable {os : List Opts} {gs : List Cfg.Unit} {O : Nat → List Rules.Rule × Bool} {objs : List Obj} {bases : List (List Nat)}
  {foreign : List Link.Component} {L : Link.Linked} {st : Link.Linked.Stack}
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
    (hL : LinkOut (compsOf objs bases foreign) L) (hld : Open.LinkLoaded L st F s₀ prof)
    (hI : IfaceMx os ((Select.selUnits O gs).map prepare) F) (hce : CommEnv ((Select.selUnits O gs).map prepare) foreign F) :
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
  rcases symClass_at he hl hb hbs hf hL hld hI hce h ha with ⟨u, un, y, items, p, -, -, -, -, -, hrun, hpf, -, hsa⟩ |
      ⟨u, un, fn, p, -, -, -, rfl, hrun, hpf, -, hsa⟩ | ⟨al, hsu, hm, hsa⟩ | ⟨hsu, rfl, hm, hsa⟩ |
      ⟨u, un, y, o, -, -, -, -, rfl, hno, -, hp⟩
  rotate_right
  · have h4 := comm_hi (a := b) (nm := y.name.name) hno
    exact visible_ours hp rfl (by simp; omega) (by omega)
  · obtain ⟨hp, h3, h4⟩ := run_bounds hwf hrun hsa
    exact visible_ours hp hpf (by omega) (by omega)
  · obtain ⟨hp, h3, h4⟩ := run_bounds hwf hrun hsa
    exact visible_ours hp hpf (by omega) (by omega)
  · obtain ⟨-, a', ha', -, -, d, hd, hdn, hdf⟩ := declObj_placed hld.declsFit hm
    rw [hsa] at ha'; cases ha'
    have hle := objsFit_le hld.objsFit hm hd hdn hdf
    obtain ⟨pc, hpc, hpa⟩ := addrNat_some hsa
    refine .inr (.inr ⟨(pc.toBitVec.toNat, pc.toBitVec.toNat + d.size), List.mem_append_right _ ?_, by omega, by omega⟩)
    exact List.mem_filterMap.mpr ⟨d, hd, by simp [hdf, hdn, hpc]⟩
  · obtain ⟨q, hq, -, hqk, h3, h4⟩ := fun_bounds hld.declsFit hm hsa
    obtain ⟨r, hr, h5, h6⟩ := text_hull hwf hq hqk
    exact .inr (.inl ⟨r, hr, by omega, by omega⟩)

end footprint

/-- **`LayoutGaps` but for `globalAlign`** (the section alignment of the
units' objects, proved apart). -/
theorem layoutGaps_of {os : List Opts} {gs : List Cfg.Unit} {O : Nat → List Rules.Rule × Bool} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {L : Link.Linked} {st : Link.Linked.Stack}
    {F : Open.Iface} {s₀ : MachineState}
    (he : (os.zip ((Select.selUnits O gs).map prepare)).mapM (fun p => emit p.1 p.2 al) = .ok objs)
    (hl : os.length = ((Select.selUnits O gs).map prepare).length) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : LinkOut (compsOf objs bases foreign) L) (hld : Open.LinkLoaded L st F s₀ prof)
    (hI : IfaceMx os ((Select.selUnits O gs).map prepare) F) (hce : CommEnv ((Select.selUnits O gs).map prepare) foreign F)
    (hga : ∀ u g x, gs[u]? = some g → x ∈ g.globals → ∀ a,
      (Emit.layout L objs st F).symAddr (Cfg.symOfRef u x.name) = some a → 0 < x.align ∧ a % x.align = 0)
    (hvi : ∀ x, (Emit.layout L objs st F).volB x = true →
      ∃ s n a, (s, n) ∈ Bridge.symsOf gs ∧ (Emit.layout L objs st F).symAddr s = some a ∧ a ≤ x ∧ x < a + n) :
    LayoutGaps os gs objs L st F :=
  ⟨hga, symAddr_of he hl hb hbs hf hL hld hI hce, symBounds_of he hl hb hbs hf hL hld hI hce, oneSize_of hI,
    disjoint_of he hl hb hbs hf hL hld hI hce, hvi⟩

end VerifiedCC.Proof.Emit
