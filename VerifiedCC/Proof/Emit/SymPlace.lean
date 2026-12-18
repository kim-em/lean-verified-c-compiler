/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.LinkFacts
import VerifiedCC.Proof.Emit.EmitChecks

/-!
# Where the link places our symbols

For the flat layout's symbol fields (`Bridge.FlatLayout.WF`: `sym`,
`globalAlign`, `disjoint`), of our own symbols:

* **runs** (`LabelRunIn`): a label of a linked piece followed by at
  least `n` bytes of directives with no label. In a well-formed link
  (`L.wfErrors = []`) the run lies inside its piece (`labelRun_addr`) and
  two runs of distinct labels are disjoint (`labelRun_disjoint`: one
  piece holds a label once and runs end at the next label; distinct
  pieces are disjoint, `wf_sorted`);
* **our defined objects** (`global_run`): the label of a defined global
  is followed by its data (`globalSds`, at least `g.size` bytes, no
  label), in our piece of its kind, at an offset from the piece's base
  that is a multiple of `2 ^ Nat.log2 g.align` (emission's `.align`);
* **our functions** (`func_run`): a function's label is followed by its
  prologue and the jump to its entry block, instructions only, the jump
  of positive size (`PiecesPlaceable`), in our `.text` piece;
* **one function at an address** (`funcAddr_inj`, `findByAddr_of`).
-/

set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

variable {prof : VerifiedCC.Target.Link.Profile}

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

variable {al : Mx.Func → Assignment}

/-! ## Runs -/

/-- The label `l` of the linked piece `p`, followed by at least `n` bytes
of directives with no label (`G`). -/
def LabelRunIn (L : Link.Linked) (l : Kraken.Label) (n : Nat) (p : Link.Piece) : Prop :=
  p ∈ L.pieces ∧ ∃ A G C, p.dirs = A ++ ⟨.label l, 0⟩ :: (G ++ C) ∧ (∀ d ∈ G, NoLabel d) ∧ n ≤ sizeOf G

/-- Some piece holds such a run. -/
def LabelRun (L : Link.Linked) (l : Kraken.Label) (n : Nat) : Prop := ∃ p, LabelRunIn L l n p

theorem LabelRunIn.mono {L : Link.Linked} {l : Kraken.Label} {n m : Nat} {p : Link.Piece}
    (h : LabelRunIn L l n p) (hm : m ≤ n) : LabelRunIn L l m p := by
  obtain ⟨hp, A, G, C, hd, hG, hn⟩ := h
  exact ⟨hp, A, G, C, hd, hG, by omega⟩

theorem piece_size_eq (p : Link.Piece) : p.size = sizeOf p.dirs := rfl

/-- **A run lies inside its piece**, at the label's address. -/
theorem labelRun_addr {L : Link.Linked} (hwf : L.wfErrors = []) {l : Kraken.Label} {n : Nat} {p : Link.Piece}
    (h : LabelRunIn L l n p) : ∃ a, symNat L l = some a ∧ p.base ≤ a ∧ a + n ≤ p.hi := by
  obtain ⟨hp, A, G, C, hd, -, hn⟩ := h
  refine ⟨_, labelPlacement hwf p hp A l (G ++ C) hd, Nat.le_add_right _ _, ?_⟩
  have : p.size = sizeOf A + (0 + (sizeOf G + sizeOf C)) := by
    rw [piece_size_eq, hd, sizeOf_append, sizeOf_cons, sizeOf_append]
  simp only [Link.Piece.hi]
  omega

/-- The address of a run's label. -/
theorem labelRun_at {L : Link.Linked} (hwf : L.wfErrors = []) {l : Kraken.Label} {p : Link.Piece}
    (hp : p ∈ L.pieces) {A G C : List Link.SDir} (hd : p.dirs = A ++ ⟨.label l, 0⟩ :: (G ++ C)) :
    symNat L l = some (p.base + sizeOf A) :=
  labelPlacement hwf p hp A l (G ++ C) hd

/-- A list of directives without labels is a prefix of everything before
the next label. -/
theorem prefix_of_noLabel : ∀ (G C M R : List Link.SDir) (y : Link.SDir), G ++ C = M ++ y :: R →
    (∀ d ∈ G, NoLabel d) → ¬ NoLabel y → ∃ K, M = G ++ K
  | [], _, M, _, _, _, _, _ => ⟨M, rfl⟩
  | g :: G, C, [], R, y, h, hG, hy => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ hG g (List.mem_cons_self ..)) hy
  | g :: G, C, m :: M, R, y, h, hG, hy => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨K, hK⟩ := prefix_of_noLabel G C M R y h (fun d hd => hG d (List.mem_cons_of_mem _ hd)) hy
    exact ⟨K, by rw [hK]; rfl⟩

theorem label_not_noLabel (l : Kraken.Label) : ¬ NoLabel (⟨.label l, 0⟩ : Link.SDir) := fun h => h l rfl

/-- In one directive list, a run of `l` ends before the label `l'`. -/
theorem run_before {A G C A' R' : List Link.SDir} {l l' : Kraken.Label} {M : List Link.SDir}
    (hA' : A' = A ++ ⟨.label l, 0⟩ :: M) (hR : G ++ C = M ++ ⟨.label l', 0⟩ :: R')
    (hG : ∀ d ∈ G, NoLabel d) : sizeOf A + sizeOf G ≤ sizeOf A' := by
  obtain ⟨K, rfl⟩ := prefix_of_noLabel G C M R' _ hR hG (label_not_noLabel l')
  rw [hA', sizeOf_append, sizeOf_cons, sizeOf_append]
  show _ ≤ sizeOf A + (0 + (sizeOf G + sizeOf K))
  omega

/-- **Runs of distinct labels are disjoint.** -/
theorem labelRun_disjoint {L : Link.Linked} (hwf : L.wfErrors = []) {l l' : Kraken.Label} {n n' : Nat}
    {p p' : Link.Piece} (h : LabelRunIn L l n p) (h' : LabelRunIn L l' n' p') (hne : l ≠ l') {a a' : Nat}
    (ha : symNat L l = some a) (ha' : symNat L l' = some a') : ¬ Bridge.Meets a n a' n' := by
  obtain ⟨a₁, ha₁, hlo, hhi⟩ := labelRun_addr hwf h
  obtain ⟨a₁', ha₁', hlo', hhi'⟩ := labelRun_addr hwf h'
  rw [ha] at ha₁; cases ha₁
  rw [ha'] at ha₁'; cases ha₁'
  obtain ⟨hp, A, G, C, hd, hG, hn⟩ := h
  obtain ⟨hp', A', G', C', hd', hG', hn'⟩ := h'
  unfold Bridge.Meets
  rcases pairwise_total (wf_sorted hwf) hp hp' with rfl | hle | hle
  · have e1 := labelRun_at hwf hp hd
    have e2 := labelRun_at hwf hp hd'
    rw [ha] at e1; cases e1
    rw [ha'] at e2; cases e2
    have hdd := hd.symm.trans hd'
    rcases List.append_eq_append_iff.mp hdd with ⟨a', hA', hrest⟩ | ⟨c', hA, hrest⟩
    · cases a' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Kraken.Sized.mk.injEq, Kraken.Directive.label.injEq] at hrest
        exact absurd hrest.1.1 hne
      | cons x M =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, hR⟩ := hrest
        have := run_before hA' hR hG
        omega
    · cases c' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Kraken.Sized.mk.injEq, Kraken.Directive.label.injEq] at hrest
        exact absurd hrest.1.1.symm hne
      | cons x M =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, hR⟩ := hrest
        have := run_before hA hR hG'
        omega
  · have := hle.1; omega
  · have := hle.1; omega

/-! ## Our pieces -/

/-- A section of one of our objects, placed at its base, is a linked piece. -/
theorem our_piece {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (hb : bases.length = objs.length) (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    {u : Nat} {o : Obj} (ho : objs[u]? = some o) (hstrong : ∀ d ∈ o.defs, d.weak = false)
    {j : Nat} (hj : j < o.sections.length) :
    ∃ b base, bases[u]? = some b ∧ b[j]? = some base ∧
      ({ foreign := false, kind := o.sections[j].kind, base, dirs := o.sections[j].dirs } : Link.Piece) ∈ L.pieces := by
  obtain ⟨b, hbu, hc⟩ := comps_get (foreign := foreign) hb ho
  have hjb : j < b.length := by have := hbs u o b ho hbu; omega
  refine ⟨b, b[j], hbu, List.getElem?_eq_getElem hjb, ?_⟩
  let p : Link.Piece := { foreign := false, kind := o.sections[j].kind, base := b[j], dirs := o.sections[j].dirs }
  have hpc : p ∈ (o.component b).pieces := by
    simp only [Object.component, List.mem_map]
    exact ⟨(o.sections[j], b[j]), List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩, rfl⟩
  have hci : (o.component b, u) ∈ (compsOf objs bases foreign).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]; simpa using hc
  have he := erase_emitted hL hc (fun d hd => hstrong d hd) p
  have hmem : Link.erase (compsOf objs bases foreign) u p (o.component b) ∈ L.pieces := by
    rw [link_pieces hL, mem_sortBy, List.mem_flatMap]
    exact ⟨_, hci, List.mem_map.mpr ⟨p, hpc, rfl⟩⟩
  rw [he] at hmem
  exact hmem

/-! ## Our defined objects -/

/-- **A defined global's run**: in our piece of its kind (section `j` of
its unit's object, at base `base`), its label at an offset `sizeOf A`
that is a multiple of `2 ^ Nat.log2 g.align`, followed by at least
`g.size` bytes with no label. -/
theorem global_run {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L)
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {g : Lc.Global} (hg : g ∈ un.globals)
    {items : Array LeanCFrontend.Ast.DataItem} (hi : g.init = some items) :
    ∃ (o : Obj) (b : List Nat) (j base : Nat) (A G C : List Link.SDir),
      objs[u]? = some o ∧ bases[u]? = some b ∧ b[j]? = some base ∧ o.sections[j]?.map (·.kind) = some (globalKind g items) ∧
      ({ foreign := false, kind := globalKind g items, base, dirs := A ++ ⟨.label (symLabel (optsOf os u) g.name), 0⟩ :: (G ++ C) } : Link.Piece) ∈ L.pieces ∧
      (∀ d ∈ G, NoLabel d) ∧ g.size ≤ sizeOf G ∧ sizeOf A % 2 ^ Nat.log2 g.align = 0 ∧
      o.sections[j]?.map (·.align) = some (secAlign un (globalKind g items)) := by
  obtain ⟨o, ho, heo⟩ := objs_get os ms objs he hl u un hu
  obtain ⟨s, hs, hk, hsa, pre, post, pad, hd, hpad⟩ := section_of_global (optsOf os u) un al hg hi
  rw [← (emit_ok_eq heo).2.1] at hs
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨b, base, hbu, hbj, hmem⟩ := our_piece hb hL hbs ho (emit_defs_strong heo) hj
  refine ⟨o, b, j, base, pre ++ [Link.blank pad], globalSds (optsOf os u) un g items (globalKind g items == .bss), post,
    ho, hbu, hbj, by simp [List.getElem?_eq_getElem hj, hk], ?_, globalSds_noLabel _ _ _ _ _, ?_, ?_,
    by simp [List.getElem?_eq_getElem hj, hsa]⟩
  · rw [hk, hd] at hmem; simpa using hmem
  · rw [sizeOf_globalSds]; omega
  · rw [sizeOf_append]; exact hpad

/-- The defined global's label starts a run of `g.size` bytes in our
piece of its kind, at an address `a` with `(a - base) % 2 ^ Nat.log2 g.align = 0`
from the piece's base. -/
theorem global_runIn {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hwf : L.wfErrors = [])
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {g : Lc.Global} (hg : g ∈ un.globals)
    {items : Array LeanCFrontend.Ast.DataItem} (hi : g.init = some items) :
    ∃ p a, LabelRunIn L (symLabel (optsOf os u) g.name) g.size p ∧ p.foreign = false ∧ p.kind ≠ .text ∧
      symNat L (symLabel (optsOf os u) g.name) = some a ∧ p.base ≤ a ∧ (a - p.base) % 2 ^ Nat.log2 g.align = 0 := by
  obtain ⟨o, b, j, base, A, G, C, -, -, -, -, hmem, hG, hn, hal, -⟩ := global_run he hl hb hbs hL hu hg hi
  refine ⟨_, _, ⟨hmem, A, G, C, rfl, hG, hn⟩, rfl, globalKind_ne_text g items, labelRun_at hwf hmem rfl,
    Nat.le_add_right _ _, ?_⟩
  simpa using hal

/-! ## Our functions -/

theorem le_sizeOf_of_mem {d : Link.SDir} : ∀ {ds : List Link.SDir}, d ∈ ds → d.size ≤ sizeOf ds
  | [], h => by cases h
  | x :: xs, h => by
    rw [sizeOf_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := le_sizeOf_of_mem h; omega

theorem sized_noLabel {c : Code} (h : AllI c) : ∀ d ∈ sized c, NoLabel d := by
  intro d hd l he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  obtain ⟨i, rfl⟩ := h x hx
  cases he

/-- **A function's run**: its label in our `.text` piece is followed by at
least one byte of instructions (its prologue and the jump to its entry
block). -/
theorem func_runIn {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hwf : L.wfErrors = [])
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {fi : Nat} {fn : Mx.Func} (hfn : un.funcs[fi]? = some fn) :
    ∃ p, LabelRunIn L (symLabel (optsOf os u) fn.name) 1 p ∧ p.foreign = false ∧ p.kind = .text := by
  obtain ⟨o, ho, heo⟩ := objs_get os ms objs he hl u un hu
  obtain ⟨s, hs, hk, -, pre, post, hd⟩ := section_of_func (optsOf os u) un al hfn
  rw [← (emit_ok_eq heo).2.1] at hs
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨b, base, hbu, hbj, hmem⟩ := our_piece hb hL hbs ho (emit_defs_strong heo) hj
  let c := sctxOf (optsOf os u) (funcNames un) fi fn (al fn)
  let G := sized (prologue c.toFCtx fn.params ++ jumpTo (blockLabel (optsOf os u) fi fn.entry))
  let C := sized (blocksCode c 0 fn.blocks ++ trampsCode c 0 fn.blocks ++ [.label (endLabel (optsOf os u) fi)]) ++ post
  have hdirs : o.sections[j].dirs = (⟨.label (startLabel (optsOf os u) .text), 0⟩ :: pre ++
      sized (aliasCode (optsOf os u) fi fn)) ++ ⟨.label (symLabel (optsOf os u) fn.name), 0⟩ :: (G ++ C) := by
    rw [hd, emitFunc_eq]
    simp only [G, C, c, entryLabels, sized_append, List.append_assoc, List.cons_append, sized_cons]
    rfl
  have hp : ({ foreign := false, kind := o.sections[j].kind, base, dirs := o.sections[j].dirs } : Link.Piece) ∈ L.pieces :=
    hmem
  have hG : ∀ d ∈ G, NoLabel d := sized_noLabel ((allI_prologue _ _).append (allI_jumpTo _))
  have hjmp : (⟨jmpR .r11, dirSize (jmpR .r11)⟩ : Link.SDir) ∈ G := by
    simp only [G, sized_append, List.mem_append]
    right; rw [jumpTo_eq]; simp [sized]
  have hpos : 0 < dirSize (jmpR .r11) := by
    have hS := piecesPlaceable_of he hl hf hL hwf
    obtain ⟨i, hi⟩ := allI_jumpTo (blockLabel (optsOf os u) fi fn.entry) (jmpR .r11) (by rw [jumpTo_eq]; simp)
    have := hS.instrSized _ hp ⟨jmpR .r11, dirSize (jmpR .r11)⟩
      (by show _ ∈ o.sections[j].dirs; rw [hdirs]; simp [hjmp]) i hi
    exact this
  refine ⟨_, ⟨hp, _, G, C, hdirs, hG, ?_⟩, rfl, by rw [hk]⟩
  have := le_sizeOf_of_mem hjmp
  simp only at this
  omega

/-! ## One function at an address -/

/-- **Two of our functions at one address have one label.** -/
theorem funcAddr_inj {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hwf : L.wfErrors = [])
    {u u' : Nat} {un un' : Mx.Unit} (hu : ms[u]? = some un) (hu' : ms[u']? = some un')
    {fi fi' : Nat} {fn fn' : Mx.Func} (hfn : un.funcs[fi]? = some fn) (hfn' : un'.funcs[fi']? = some fn') {a : Nat}
    (ha : symNat L (symLabel (optsOf os u) fn.name) = some a) (ha' : symNat L (symLabel (optsOf os u') fn'.name) = some a) :
    symLabel (optsOf os u) fn.name = symLabel (optsOf os u') fn'.name := by
  obtain ⟨p, hp, -⟩ := func_runIn he hl hb hbs hf hL hwf hu hfn
  obtain ⟨p', hp', -⟩ := func_runIn he hl hb hbs hf hL hwf hu' hfn'
  apply Classical.byContradiction
  intro hne
  exact labelRun_disjoint hwf hp hp' hne ha ha' ⟨by omega, by omega⟩

/-- **`Mx.findByAddr` at a function's address finds that function**: of
the units' functions only it is at its symbol's address. -/
theorem findByAddr_at {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked} {st : Link.Linked.Stack}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hwf : L.wfErrors = [])
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) {fn : Mx.Func} (hfn : fn ∈ un.funcs) {a : Nat}
    (ha : (Emit.layout L objs st).symAddr (Cfg.symOfRef u fn.name) = some a) :
    Mx.findByAddr ms (Emit.layout L objs st) a = some (u, fn) := by
  have hD := funcLabelsDistinct_of he hl hb hL hwf (fun i o b ho hb' => Nat.le_of_eq (hbs i o b ho hb').symm)
  have hsym : ∀ {u : Nat} {un : Mx.Unit}, ms[u]? = some un → ∀ x ∈ un.funcs,
      (Emit.layout L objs st).symAddr (Cfg.symOfRef u x.name) = symNat L (symLabel (optsOf os u) x.name) := by
    intro u un hu x hx
    rw [layout_symAddr, symName_func he hl hu hx, Option.bind_some]
  have hmem : (u, fn) ∈ Mx.funcsOf ms := mx_funcsOf_mem hu hfn
  unfold Mx.findByAddr
  cases hfind : (Mx.funcsOf ms).find? (fun (x : Nat × Mx.Func) =>
      (Emit.layout L objs st).symAddr (Cfg.symOfRef x.1 x.2.name) == some a) with
  | none =>
    rw [List.find?_eq_none] at hfind
    exact absurd (by simpa using ha) (hfind _ hmem)
  | some w =>
    obtain ⟨u', fn'⟩ := w
    have hw := List.mem_of_find?_eq_some hfind
    have hwa : (Emit.layout L objs st).symAddr (Cfg.symOfRef u' fn'.name) = some a := by
      simpa using List.find?_some hfind
    obtain ⟨un', hu', hfn'⟩ := mx_mem_funcsOf hw
    rw [hsym hu' fn' hfn'] at hwa
    rw [hsym hu fn hfn] at ha
    have hidx := getElem?_idxOf hfn
    have hidx' := getElem?_idxOf hfn'
    have heq := funcAddr_inj he hl hb hbs hf hL hwf hu hu' hidx hidx' ha hwa
    obtain ⟨rfl, hfi⟩ := hD u u' un un' _ _ fn fn' hu hu' hidx hidx' heq
    rw [hu] at hu'; cases hu'
    rw [hfi] at hidx; rw [hidx] at hidx'; cases hidx'
    rfl

/-- **`findByAddr_at` for a link's context**: every function of the units
is what `Mx.findByAddr` finds at its symbol's address. -/
theorem findByAddr_of {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked} {st : Link.Linked.Stack}
    {F : Open.Iface} {pl : Placement}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hwf : L.wfErrors = []) :
    let E := ctxOf os ms al objs L st F pl
    ∀ (u : Nat) (un : Mx.Unit) (fn : Mx.Func) (a : Nat), E.P[u]? = some un → fn ∈ un.funcs →
      E.FL.symAddr (Cfg.symOfRef u fn.name) = some a → Mx.findByAddr E.P E.FL a = some (u, fn) :=
  fun u un fn a hu hfn ha => findByAddr_at he hl hb hbs hf hL hwf hu hfn ha

end VerifiedCC.Proof.Emit
