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

/-- A label of a unit's object that its component does not lose is
among its component's linked labels. -/
theorem objLabel_comp {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (hb : bases.length = objs.length) (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    {u : Nat} {o : Obj} (ho : objs[u]? = some o) {l : Kraken.Label}
    (hk : ∀ b, (compsOf objs bases foreign)[u]? = some (o.component b) →
      ((o.component b).defs.any (·.name == l) && Link.preempted (compsOf objs bases foreign) u l) = false)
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
  show l ∈ dirLabels (Link.erase _ u p _).dirs
  rw [erase_dirs]
  exact mem_dirLabels_erase (hk b hc) hls

/-- **A label of two units' objects that neither loses is of one unit**
(the link's duplicate-label check). -/
theorem objLabel_unit {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (hb : bases.length = objs.length) (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L)
    (hwf : L.wfErrors = [])
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    {u u' : Nat} {o o' : Obj} (ho : objs[u]? = some o) (ho' : objs[u']? = some o') {l : Kraken.Label}
    (hk : ∀ b, (compsOf objs bases foreign)[u]? = some (o.component b) →
      ((o.component b).defs.any (·.name == l) && Link.preempted (compsOf objs bases foreign) u l) = false)
    (hk' : ∀ b, (compsOf objs bases foreign)[u']? = some (o'.component b) →
      ((o'.component b).defs.any (·.name == l) && Link.preempted (compsOf objs bases foreign) u' l) = false)
    (hl : l ∈ o.labels) (hl' : l ∈ o'.labels) : u = u' := by
  obtain ⟨c, hc, hx⟩ := objLabel_comp hb hL hbs ho hk hl
  obtain ⟨c', hc', hy⟩ := objLabel_comp hb hL hbs ho' hk' hl'
  have hm : ∀ {i : Nat} {c : Link.Component}, (compsOf objs bases foreign)[i]? = some c →
      (c, i) ∈ (compsOf objs bases foreign).zipIdx := by
    intro i c h; rw [List.mem_zipIdx_iff_getElem?]; simpa using h
  have := eq_of_nodup_flatMap (compLabels_nodup hL hwf) (hm hc) (hm hc') hx hy
  exact (Prod.mk.inj this).2

/-- **Two defined objects of a unit with one label are one.** -/
theorem globalLabel_inj {os : List Opts} {ms : List Mx.Unit} {objs : List Obj}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {y y' : Lc.Global} (hy : y ∈ un.globals) (hy' : y' ∈ un.globals)
    {items items' : Array LeanCFrontend.Ast.DataItem} (hi : y.init = some items) (hi' : y'.init = some items')
    (heq : symLabel (optsOf os u) y.name = symLabel (optsOf os u) y'.name) : y = y' := by
  obtain ⟨o, -, heo⟩ := objs_get os ms objs he hl u un hu
  exact globalLabel_inj_obj heo hy hy' hi hi' heq

/-- `r` is defined by the unit: one of its functions or of its objects
with an initialiser. -/
def DefIn (un : Mx.Unit) (r : SymRef) : Prop :=
  (∃ fn ∈ un.funcs, fn.name = r) ∨ ∃ y ∈ un.globals, ∃ items, y.init = some items ∧ y.name = r

/-- `r` is defined by unit `u` and keeps its label in the link `cs`: one
of its functions, or of its objects with an initialiser that is not a
common object losing resolution (`Link.preempted`). -/
def KDefIn (cs : List Link.Component) (o : Opts) (u : Nat) (un : Mx.Unit) (r : SymRef) : Prop :=
  (∃ fn ∈ un.funcs, fn.name = r) ∨ ∃ y ∈ un.globals, ∃ items, y.init = some items ∧ y.name = r ∧
    (y.common = true → y.name.internal = false → Link.preempted cs u (symLabel o y.name) = false)

theorem KDefIn.defIn {cs : List Link.Component} {o : Opts} {u : Nat} {un : Mx.Unit} {r : SymRef}
    (h : KDefIn cs o u un r) : DefIn un r := by
  rcases h with h | ⟨y, hy, items, hi, hn, -⟩
  · exact .inl h
  · exact .inr ⟨y, hy, items, hi, hn⟩

theorem defIn_label_mem {o : Opts} {un : Mx.Unit} {obj : Obj} (h : emit o un al = .ok obj) {r : SymRef}
    (hr : DefIn un r) : symLabel o r ∈ obj.labels := by
  rcases hr with ⟨fn, hf, rfl⟩ | ⟨y, hy, items, hi, rfl⟩
  · exact func_label_mem h hf
  · exact global_label_mem h hy hi

/-- A kept definition's label is not erased by its unit's resolution:
a function's label is in `.text`, where no weak definition is
(`emit_weak_not_text`). -/
theorem keep_of_kdefIn {cs : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (hL : Link.link cs envRet prof = .ok L) {u : Nat} {o : Opts} {un : Mx.Unit} {obj : Obj} {b : List Nat}
    (heo : emit o un al = .ok obj) (hc : cs[u]? = some (obj.component b)) {r : SymRef} (hr : KDefIn cs o u un r) :
    ((obj.component b).defs.any (·.name == symLabel o r) && Link.preempted cs u (symLabel o r)) = false := by
  rcases hr with ⟨fn, hfn, rfl⟩ | ⟨y, hy, items, hi, rfl, hwin⟩
  · cases hany : (obj.component b).defs.any (·.name == symLabel o fn.name)
    · rfl
    · obtain ⟨d, hd, hn⟩ := List.any_eq_true.mp hany
      have hn' : d.name = symLabel o fn.name := by simpa using hn
      cases hw : d.weak
      · have := not_preempted hL hc hd hw
        rw [hn'] at this; simp [this]
      · exfalso
        obtain ⟨s, hs, hk, hsub⟩ := text_labels o un al (List.ne_nil_of_mem hfn)
        rw [← (emit_ok_eq heo).2.1] at hs
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
        refine emit_weak_not_text heo hd hw hj hk ?_
        rw [hn']; exact hsub.subset (List.mem_map_of_mem hfn)
  · exact keep_of_win hL heo hc hy hi hwin

/-- **Two kept definitions with one label are of one symbol.** -/
theorem defLabel_inj {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hwf : L.wfErrors = [])
    {u u' : Nat} {un un' : Mx.Unit} (hu : ms[u]? = some un) (hu' : ms[u']? = some un') {r r' : SymRef}
    (hr : KDefIn (compsOf objs bases foreign) (optsOf os u) u un r)
    (hr' : KDefIn (compsOf objs bases foreign) (optsOf os u') u' un' r')
    (heq : symLabel (optsOf os u) r = symLabel (optsOf os u') r') :
    u = u' ∧ r = r' := by
  obtain ⟨o, ho, heo⟩ := objs_get os ms objs he hl u un hu
  obtain ⟨o', ho', heo'⟩ := objs_get os ms objs he hl u' un' hu'
  have huu : u = u' := objLabel_unit hb hL hwf hbs ho ho'
    (fun _ hc => keep_of_kdefIn hL heo hc hr) (fun _ hc => heq ▸ keep_of_kdefIn hL heo' hc hr')
    (defIn_label_mem heo hr.defIn) (heq ▸ defIn_label_mem heo' hr'.defIn)
  subst huu
  rw [hu] at hu'; cases hu'
  refine ⟨rfl, ?_⟩
  rcases hr with ⟨fn, hfn, rfl⟩ | ⟨y, hy, items, hi, rfl, hw⟩ <;>
    rcases hr' with ⟨fn', hfn', rfl⟩ | ⟨y', hy', items', hi', rfl, hw'⟩
  · obtain ⟨fi, hfi⟩ := List.getElem?_of_mem hfn
    obtain ⟨fi', hfi'⟩ := List.getElem?_of_mem hfn'
    have hD := funcLabelsDistinct_of he hl hb hL hwf (fun i o b ho hb' => Nat.le_of_eq (hbs i o b ho hb').symm)
    obtain ⟨-, rfl⟩ := hD u u un un fi fi' fn fn' hu hu hfi hfi' heq
    rw [hfi] at hfi'; cases hfi'; rfl
  · exfalso
    obtain ⟨fi, hfi⟩ := List.getElem?_of_mem hfn
    obtain ⟨p, hp, -, hpk⟩ := func_runIn he hl hb hbs hf hL hwf hu hfi
    obtain ⟨p', a', hp', -, hpk', -⟩ := global_runIn he hl hb hbs hL hwf hu hy' hi' hw'
    rw [← heq] at hp'
    exact hpk' (labelRun_piece hwf hp hp' ▸ hpk)
  · exfalso
    obtain ⟨fi, hfi⟩ := List.getElem?_of_mem hfn'
    obtain ⟨p, hp, -, hpk⟩ := func_runIn he hl hb hbs hf hL hwf hu hfi
    obtain ⟨p', a', hp', -, hpk', -⟩ := global_runIn he hl hb hbs hL hwf hu hy hi hw
    rw [heq] at hp'
    exact hpk' (labelRun_piece hwf hp hp' ▸ hpk)
  · rw [globalLabel_inj he hl hu hy hy' hi hi' heq]

/-! ## The four kinds of symbol -/

/-- **Where a symbol of the units is**, at address `a` with size `n`:
(1) an object unit `u` defines and keeps (not a common object losing
resolution in `cs`), its label starting a run of `n` bytes in our
non-text piece `p`; (2) a function unit `u` defines, its label
starting a run of a byte in our `.text` piece `p`; (3) a foreign object
the units declare (`F.objs`, with the declarations' size `n`); (4) a
foreign function the units declare (`F.extNames`), of size `1`. -/
def SymClass (cs : List Link.Component) (os : List Opts) (ms : List Mx.Unit) (L : Link.Linked) (F : Open.Iface)
    (s : C.Sym) (n a : Nat) : Prop :=
  (∃ (u : Nat) (un : Mx.Unit) (y : Lc.Global) (items : Array LeanCFrontend.Ast.DataItem) (p : Link.Piece),
      ms[u]? = some un ∧ y ∈ un.globals ∧ y.init = some items ∧ s = Cfg.symOfRef u y.name ∧ n = y.size ∧
      (y.common = true → y.name.internal = false → Link.preempted cs u (symLabel (optsOf os u) y.name) = false) ∧
      LabelRunIn L (symLabel (optsOf os u) y.name) n p ∧ p.foreign = false ∧ p.kind ≠ .text ∧
      symNat L (symLabel (optsOf os u) y.name) = some a) ∨
  (∃ (u : Nat) (un : Mx.Unit) (fn : Mx.Func) (p : Link.Piece),
      ms[u]? = some un ∧ fn ∈ un.funcs ∧ s = Cfg.symOfRef u fn.name ∧ n = 1 ∧
      LabelRunIn L (symLabel (optsOf os u) fn.name) 1 p ∧ p.foreign = false ∧ p.kind = .text ∧
      symNat L (symLabel (optsOf os u) fn.name) = some a) ∨
  (∃ al, s.unit = none ∧ (s.name, n, al) ∈ F.objs ∧ Open.addrNat L s.name = some a) ∨
  (s.unit = none ∧ n = 1 ∧ s.name ∈ F.extNames ∧ Open.addrNat L s.name = some a)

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
  {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked} {st : Link.Linked.Stack}
  {F : Open.Iface} {s₀ : MachineState}

/-- A component of the link that is not foreign is one of our objects. -/
theorem comp_ours (hf : ∀ c ∈ foreign, c.foreign = true) (hb : bases.length = objs.length) {j : Nat}
    {c : Link.Component} (hc : (compsOf objs bases foreign)[j]? = some c) (hcf : c.foreign = false) :
    ∃ o b, objs[j]? = some o ∧ bases[j]? = some b ∧ c = o.component b := by
  unfold compsOf at hc
  by_cases hj : j < ((objs.zip bases).map fun (o, b) => o.component b).length
  · rw [List.getElem?_append_left hj, List.getElem?_map] at hc
    have hj' : j < objs.length := by simp at hj; omega
    have hjb : j < bases.length := by omega
    have hz : j < (objs.zip bases).length := by simp; omega
    rw [List.getElem?_eq_getElem hz, List.getElem_zip] at hc
    simp only [Option.map_some] at hc
    exact ⟨_, _, List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hjb, (Option.some.inj hc).symm⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at hc
    rw [hf c (List.mem_of_getElem? hc)] at hcf; cases hcf

/-- **The winner of an external common object** of our units is a common
object of ours, which its unit's resolution keeps (`LinkError.commonForeign`,
`IfaceMx.commonAgree`). -/
theorem common_winner (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length) (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hI : IfaceMx os ms F)
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {y : Lc.Global} (hy : y ∈ un.globals)
    {items : Array LeanCFrontend.Ast.DataItem} (hi : y.init = some items) (hc : y.common = true)
    (hint : y.name.internal = false) :
    ∃ u' un' y' items', ms[u']? = some un' ∧ y' ∈ un'.globals ∧ y'.init = some items' ∧ y'.name = y.name ∧
      y'.common = true ∧ Link.preempted (compsOf objs bases foreign) u' (symLabel (optsOf os u') y'.name) = false ∧
      ∃ w, Link.winner (compsOf objs bases foreign) (symLabel (optsOf os u) y.name) = some (u', w) ∧ w.weak = true := by
  obtain ⟨o, ho, heo⟩ := objs_get os ms objs he hl u un hu
  obtain ⟨b, -, hcu⟩ := comps_get (foreign := foreign) hb ho
  obtain ⟨d, hd, hw, hdc, hn⟩ := def_of_external heo hy hi hint
  have hmem : (u, d) ∈ Link.defsOf (compsOf objs bases foreign) d.name := defsOf_mem_iff.mpr ⟨_, hcu, hd, rfl⟩
  obtain ⟨⟨j, w⟩, hwin⟩ := winner_exists hmem
  have hjf := link_commonForeign hL hcu rfl hd (hdc.trans hc) hwin
  obtain ⟨cj, hcj, hwd, hwn⟩ := defsOf_mem_iff.mp (winner_mem' hwin)
  have hcjf : cj.foreign = false := by rw [hcj] at hjf; simpa using hjf
  obtain ⟨o', b', ho', -, rfl⟩ := comp_ours hf hb hcj hcjf
  have hjm : j < ms.length := by
    rw [← objs_length os ms objs he hl]; exact (List.getElem?_eq_some_iff.mp ho').1
  obtain ⟨un', hu'⟩ : ∃ un', ms[j]? = some un' := ⟨_, List.getElem?_eq_getElem hjm⟩
  obtain ⟨o'', ho'', heo'⟩ := objs_get os ms objs he hl j un' hu'
  rw [ho'] at ho''; cases ho''
  have hdn : d.name = y.name.name := by rw [hn]; simp [symLabel, hint]
  have hext : ∀ r r' : SymRef, r.name = r'.name → r.internal = r'.internal → r = r' := by
    intro r r' h1 h2; cases r; cases r'; simp only at h1 h2; subst h1; subst h2; rfl
  rcases emit_def_cases heo' hwd with ⟨f, hf', hfi, hfn, -, -⟩ | ⟨g, its, hg, hgi, hgint, hgn, hgw, -⟩
  · exfalso
    refine hI.oneKind u j un un' y f.name hu hu' hy (.inr (List.mem_map_of_mem hf')) ?_
    simp only [Cfg.symOfRef, hint, hfi, Bool.false_eq_true, if_false]
    rw [← hfn, hwn, hdn]
  · have hname : g.name = y.name := hext _ _ (by rw [← hgn, hwn, hdn]) (by rw [hgint, hint])
    have hgc : g.common = true := hI.commonAgree u j un un' y g hu hu' hy hg
      (by rw [hname]; simp [Cfg.symOfRef, hint]) (by simp [hi]) (by simp [hgi]) hc
    refine ⟨j, un', g, its, hu', hg, hgi, hname, hgc, ?_, w, by rw [← hn]; exact hwin, hgw.trans hgc⟩
    have : symLabel (optsOf os j) g.name = d.name := by
      rw [hdn, hname]; simp [symLabel, hint]
    rw [this]; unfold Link.preempted; rw [hwin]; simp

/-- **The first of our units with a common definition of a name keeps
it**: the link's winner is a weak definition of ours (`common_winner`),
so the first in link order (`winner_le`). -/
theorem first_common_wins (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length) (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hI : IfaceMx os ms F)
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {y : Lc.Global} (hy : y ∈ un.globals)
    {items : Array LeanCFrontend.Ast.DataItem} (hi : y.init = some items)
    (hfirst : y.common = true → y.name.internal = false →
      ∀ j un' y', ms[j]? = some un' → y' ∈ un'.globals → y'.init.isSome → y'.name = y.name → u ≤ j) :
    y.common = true → y.name.internal = false →
      Link.preempted (compsOf objs bases foreign) u (symLabel (optsOf os u) y.name) = false := by
  intro hc hint
  obtain ⟨u', un', y', items', hu', hy', hi', hn, -, -, w, hwin, hww⟩ := common_winner he hl hb hf hL hI hu hy hi hc hint
  obtain ⟨o, ho, heo⟩ := objs_get os ms objs he hl u un hu
  obtain ⟨b, -, hcu⟩ := comps_get (foreign := foreign) hb ho
  obtain ⟨d, hd, -, -, hdn⟩ := def_of_external heo hy hi hint
  have hle := winner_le hwin hww (defsOf_mem_iff.mpr ⟨_, hcu, hd, hdn⟩)
  have hge := hfirst hc hint u' un' y' hu' hy' (by simp [hi']) hn
  have : u' = u := by omega
  subst this
  unfold Link.preempted; rw [hwin]; simp

theorem ourObj_class (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hwf : L.wfErrors = [])
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {y : Lc.Global} (hy : y ∈ un.globals)
    {items : Array LeanCFrontend.Ast.DataItem} (hi : y.init = some items)
    (hwin : y.common = true → y.name.internal = false →
      Link.preempted (compsOf objs bases foreign) u (symLabel (optsOf os u) y.name) = false)
    {s : C.Sym} (hs : s = Cfg.symOfRef u y.name) :
    ∃ a, (Emit.layout L objs st F).symAddr s = some a ∧ SymClass (compsOf objs bases foreign) os ms L F s y.size a := by
  obtain ⟨p, a, hrun, hpf, hpk, ha, -⟩ := global_runIn he hl hb hbs hL hwf hu hy hi hwin
  refine ⟨a, ?_, .inl ⟨u, un, y, items, p, hu, hy, hi, hs, rfl, hwin, hrun, hpf, hpk, ha⟩⟩
  rw [layout_symAddr, hs, symName_of he hl hu y.name (fun _ o ho => by
    obtain ⟨o', ho', heo⟩ := objs_get os ms objs he hl u un hu
    rw [ho] at ho'; cases ho'; exact global_label_mem heo hy hi), Option.bind_some, ha]

/-- A defined object's symbol, at the kept definition of it: its own, or
that of the common object that wins its resolution (`common_winner`). -/
theorem ourObj_win (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hwf : L.wfErrors = []) (hI : IfaceMx os ms F)
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {y : Lc.Global} (hy : y ∈ un.globals)
    {items : Array LeanCFrontend.Ast.DataItem} (hi : y.init = some items) {s : C.Sym} (hs : s = Cfg.symOfRef u y.name) :
    ∃ a, (Emit.layout L objs st F).symAddr s = some a ∧ SymClass (compsOf objs bases foreign) os ms L F s y.size a := by
  by_cases hw : y.common = true → y.name.internal = false →
      Link.preempted (compsOf objs bases foreign) u (symLabel (optsOf os u) y.name) = false
  · exact ourObj_class he hl hb hbs hL hwf hu hy hi hw hs
  · have hc : y.common = true := Classical.byContradiction fun h => hw fun h' => absurd h' h
    have hint : y.name.internal = false := Classical.byContradiction fun h => hw fun _ h' => absurd h' h
    obtain ⟨u', un', y', items', hu', hy', hi', hn, -, hwin, -⟩ := common_winner he hl hb hf hL hI hu hy hi hc hint
    have hsym : Cfg.symOfRef u y.name = Cfg.symOfRef u' y'.name := by
      simp [Cfg.symOfRef, hn, hint]
    rw [hI.sameSize u u' un un' y y' hu hu' hy hy' hsym]
    exact ourObj_class he hl hb hbs hL hwf hu' hy' hi' (fun _ _ => hwin) (hs.trans hsym)

theorem ourFun_class (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hwf : L.wfErrors = [])
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {fn : Mx.Func} (hfn : fn ∈ un.funcs)
    {s : C.Sym} (hs : s = Cfg.symOfRef u fn.name) :
    ∃ a, (Emit.layout L objs st F).symAddr s = some a ∧ SymClass (compsOf objs bases foreign) os ms L F s 1 a := by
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
    (hI : IfaceMx os ms F) {s : C.Sym} {n : Nat} (h : (s, n) ∈ Mx.symsOf ms) :
    ∃ a, (Emit.layout L objs st F).symAddr s = some a ∧ SymClass (compsOf objs bases foreign) os ms L F s n a := by
  have hwf := hld.link.wf
  obtain ⟨u, un, hu, hcase⟩ := mx_symsOf_mem h
  rcases hcase with ⟨y, hy, rfl, rfl⟩ | ⟨d, hd, rfl, rfl⟩ | ⟨fn, hfn, rfl, rfl⟩
  · cases hi : y.init with
    | some items => exact ourObj_win he hl hb hbs hf hL hwf hI hu hy hi rfl
    | none =>
      cases hint : y.name.internal with
      | true =>
        obtain ⟨y', hy', hn', hi'⟩ := hI.objLocalDef u un y hu hy hint
        obtain ⟨items', hi'⟩ := Option.isSome_iff_exists.mp hi'
        have hsz := hI.sameSize u u un un y y' hu hu hy hy' (by rw [hn'])
        rw [hsz]
        exact ourObj_win he hl hb hbs hf hL hwf hI hu hy' hi' (by rw [hn'])
      | false =>
        by_cases hex : ∃ (u' : Nat) (un' : Mx.Unit) (y' : Lc.Global), ms[u']? = some un' ∧ y' ∈ un'.globals ∧ y'.name = y.name ∧ y'.init.isSome
        · obtain ⟨u', un', y', hu', hy', hn', hi'⟩ := hex
          obtain ⟨items', hi'⟩ := Option.isSome_iff_exists.mp hi'
          have hsym : Cfg.symOfRef u y.name = Cfg.symOfRef u' y'.name := by
            simp [Cfg.symOfRef, hn', hint]
          rw [hI.sameSize u u' un un' y y' hu hu' hy hy' hsym]
          exact ourObj_win he hl hb hbs hf hL hwf hI hu' hy' hi' hsym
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

theorem obj_bounds {L : Link.Linked} {F : Open.Iface} (h : Open.declsFit L F = true) {l : _root_.Label} {n al : Nat}
    (hm : (l, n, al) ∈ F.objs) {a : Nat} (ha : Open.addrNat L l = some a) :
    ∃ p ∈ L.pieces, p.foreign = true ∧ p.kind ≠ .text ∧ p.base ≤ a ∧ a + n ≤ p.hi := by
  obtain ⟨-, a', ha', -, ⟨p, hp, h1, h2, h3, h4⟩, -⟩ := declObj_placed h hm
  rw [ha] at ha'; cases ha'
  exact ⟨p, hp, h1, h2, h3, h4⟩

/-- Every symbol of the units with an address lies inside a linked piece. -/
theorem symClass_piece {cs : List Link.Component} {os : List Opts} {ms : List Mx.Unit} {L : Link.Linked}
    {F : Open.Iface} (hwf : L.wfErrors = []) (hfit : Open.declsFit L F = true) {s : C.Sym} {n a : Nat}
    (h : SymClass cs os ms L F s n a) : ∃ p ∈ L.pieces, p.base ≤ a ∧ a + n ≤ p.hi := by
  rcases h with ⟨u, un, y, items, p, -, -, -, -, -, -, hrun, -, -, ha⟩ | ⟨u, un, fn, p, -, -, -, rfl, hrun, -, -, ha⟩ |
    ⟨al, -, hm, ha⟩ | ⟨-, rfl, hm, ha⟩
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
    (hI : IfaceMx os ((Select.selUnits O gs).map prepare) F) {s : C.Sym} {n a : Nat} (h : (s, n) ∈ Bridge.symsOf gs)
    (ha : (Emit.layout L objs st F).symAddr s = some a) :
    SymClass (compsOf objs bases foreign) os ((Select.selUnits O gs).map prepare) L F s n a := by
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
    ∀ s n, (s, n) ∈ Bridge.symsOf gs → s ∈ Cfg.syms gs → ((Emit.layout L objs st F).symAddr s).isSome := by
  intro s n h _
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
    ∀ s n a, (s, n) ∈ Bridge.symsOf gs → (Emit.layout L objs st F).symAddr s = some a → 0 < a ∧
      a + n ≤ C.Mem.addrBound ∧ (a + n + 16 ≤ st.stackLo ∨ st.top ≤ a) := by
  intro s n a h ha
  obtain ⟨p, hp, h1, h2⟩ := symClass_piece hld.link.wf hld.declsFit (symClass_at he hl hb hbs hf hL hld hI h ha)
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
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hwf : L.wfErrors = [])
    {u u' : Nat} {un un' : Mx.Unit} (hu : ms[u]? = some un) (hu' : ms[u']? = some un') {r r' : SymRef}
    (hr : KDefIn (compsOf objs bases foreign) (optsOf os u) u un r)
    (hr' : KDefIn (compsOf objs bases foreign) (optsOf os u') u' un' r') (hne : Cfg.symOfRef u r ≠ Cfg.symOfRef u' r')
    {n n' a a' : Nat}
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
    ∀ s n s' n' a a', (s, n) ∈ Bridge.symsOf gs → (s', n') ∈ Bridge.symsOf gs → s ≠ s' →
      (Emit.layout L objs st F).symAddr s = some a → (Emit.layout L objs st F).symAddr s' = some a' →
      ¬ Bridge.Meets a n a' n' := by
  intro s n s' n' a a' h h' hne ha ha'
  have hwf := hld.link.wf
  have hfit := hld.declsFit
  have hc := symClass_at he hl hb hbs hf hL hld hI h ha
  have hc' := symClass_at he hl hb hbs hf hL hld hI h' ha'
  rcases hc with ⟨u, un, y, items, p, hu, hy, hi, rfl, -, hw, hrun, hpf, hpk, hsa⟩ |
      ⟨u, un, fn, p, hu, hfn, rfl, rfl, hrun, hpf, hpk, hsa⟩ | ⟨al, hsu, hm, hsa⟩ | ⟨hsu, rfl, hm, hsa⟩ <;>
    rcases hc' with ⟨u', un', y', items', p', hu', hy', hi', rfl, -, hw', hrun', hpf', hpk', hsa'⟩ |
      ⟨u', un', fn', p', hu', hfn', rfl, rfl, hrun', hpf', hpk', hsa'⟩ | ⟨al', hsu', hm', hsa'⟩ | ⟨hsu', rfl, hm', hsa'⟩
  -- ours and ours
  · exact ours_meets he hl hb hbs hf hL hwf hu hu' (.inr ⟨y, hy, items, hi, rfl, hw⟩) (.inr ⟨y', hy', items', hi', rfl, hw'⟩)
      hne hrun hrun' hsa hsa'
  · exact ours_meets he hl hb hbs hf hL hwf hu hu' (.inr ⟨y, hy, items, hi, rfl, hw⟩) (.inl ⟨fn', hfn', rfl⟩)
      hne hrun hrun' hsa hsa'
  -- ours and foreign
  · obtain ⟨hp, h1, h2⟩ := run_bounds hwf hrun hsa
    obtain ⟨q, hq, hqf, -, h3, h4⟩ := obj_bounds hfit hm' hsa'
    exact pieces_meets hwf hp hq (.inl (by rw [hpf, hqf]; decide)) h1 h2 h3 h4
  · obtain ⟨hp, h1, h2⟩ := run_bounds hwf hrun hsa
    obtain ⟨q, hq, hqf, -, h3, h4⟩ := fun_bounds hfit hm' hsa'
    exact pieces_meets hwf hp hq (.inl (by rw [hpf, hqf]; decide)) h1 h2 h3 h4
  · exact ours_meets he hl hb hbs hf hL hwf hu hu' (.inl ⟨fn, hfn, rfl⟩) (.inr ⟨y', hy', items', hi', rfl, hw'⟩)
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

/-- A byte the units own outside the stack is in a symbol's extent. -/
theorem inSym_of_owned {gs : List Cfg.Unit} {FL : Bridge.FlatLayout} {x : Nat} (h : Cfg.Owned gs FL x)
    (hs : ¬ (FL.stackLo - 16 ≤ x ∧ x < FL.stackLo)) : Bridge.InSym gs FL x := by
  rcases h with h | ⟨u, g, y, a, hg, hy, -, ha, h1, h2⟩ | ⟨u, f, hf, ha⟩
  · exact absurd h hs
  · exact ⟨_, _, a, symsOf_global hg hy, ha, h1, h2⟩
  · obtain ⟨g, fi, hg, hfi⟩ := funcsOf_get hf
    exact ⟨_, _, x, symsOf_func hg (List.mem_of_getElem? hfi), ha, Nat.le_refl _, Nat.lt_succ_self _⟩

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
  rcases symClass_at he hl hb hbs hf hL hld hI h ha with ⟨u, un, y, items, p, -, -, -, -, -, -, hrun, hpf, -, hsa⟩ |
      ⟨u, un, fn, p, -, -, -, rfl, hrun, hpf, -, hsa⟩ | ⟨al, hsu, hm, hsa⟩ | ⟨hsu, rfl, hm, hsa⟩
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
    obtain ⟨h5, h6⟩ := text_hull hwf hq hqk
    exact .inr (.inl ⟨by omega, by omega⟩)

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
