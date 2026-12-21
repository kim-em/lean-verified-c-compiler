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
  of positive size (`PiecesPlaceable`), in our `.text` piece.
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

/-- **Two defined objects of an emitted unit with one label are one**
(`Obj.labelsNodup`). -/
theorem globalLabel_inj_obj {o : Opts} {u : Mx.Unit} {obj : Obj} (heo : emit o u al = .ok obj) {y y' : Lc.Global}
    (hy : y ∈ u.globals) (hy' : y' ∈ u.globals) {items items' : Array LeanCFrontend.Ast.DataItem}
    (hi : y.init = some items) (hi' : y'.init = some items')
    (heq : symLabel o y.name = symLabel o y'.name) : y = y' := by
  obtain ⟨s, hs, hk, -, pre, post, pad, hd, -⟩ := section_of_global o u al hy hi
  obtain ⟨s', hs', hk', -, pre', post', pad', hd', -⟩ := section_of_global o u al hy' hi'
  have hsE := hs
  rw [← (emit_ok_eq heo).2.1] at hs hs'
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hs'
  have hx : symLabel o y.name ∈ dirLabels obj.sections[j].dirs := by
    simp [dirLabels, hd, List.filterMap_append]
  have hx' : symLabel o y.name ∈ dirLabels obj.sections[j'].dirs := by
    rw [heq]; simp [dirLabels, hd', List.filterMap_append]
  have hjj := label_section_unique hj hj' hx hx'
  subst hjj
  have hnd : (dirLabels obj.sections[j].dirs).Nodup :=
    obj.labelsNodup.sublist (sublist_flatMap_of_mem (f := fun s : ObjSection => dirLabels s.dirs) (List.getElem_mem hj))
  have hkt : obj.sections[j].kind ≠ .text := by rw [hk]; exact globalKind_ne_text y items
  have hsub := data_labels o u al hsE hkt
  have hm : ∀ {z : Lc.Global} {its : Array LeanCFrontend.Ast.DataItem}, z ∈ u.globals → z.init = some its →
      globalKind z its = obj.sections[j].kind →
      (z, its, globalKind z its) ∈ (u.globals.filterMap fun g => g.init.map fun items => (g, items, globalKind g items)).filter
        (·.2.2 == obj.sections[j].kind) := by
    intro z its hz hzi hzk
    exact List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨z, hz, by simp [hzi]⟩, by simp [hzk]⟩
  have := inj_of_nodup_map (hnd.sublist hsub) (hm hy hi hk.symm) (hm hy' hi' hk'.symm) heq
  exact (Prod.mk.inj this).1

/-- The directive map of resolution (`Link.erase`) on component `i`. -/
def eraseDir (cs : List Link.Component) (i : Nat) (c : Link.Component) (d : Link.SDir) : Link.SDir :=
  match d.directive with
  | .label l => if c.defs.any (·.name == l) && Link.preempted cs i l then ⟨.byteArray ByteArray.empty, d.size⟩ else d
  | _ => d

theorem erase_dirs (cs : List Link.Component) (i : Nat) (p : Link.Piece) (c : Link.Component) :
    (Link.erase cs i p c).dirs = p.dirs.map (eraseDir cs i c) := rfl

theorem eraseDir_size (cs : List Link.Component) (i : Nat) (c : Link.Component) (d : Link.SDir) :
    (eraseDir cs i c d).size = d.size := by
  unfold eraseDir; split
  · split <;> rfl
  · rfl

theorem sizeOf_eraseDir (cs : List Link.Component) (i : Nat) (c : Link.Component) (ds : List Link.SDir) :
    sizeOf (ds.map (eraseDir cs i c)) = sizeOf ds := by
  simp only [sizeOf, List.map_map]
  congr 1
  exact List.map_congr_left fun d _ => eraseDir_size cs i c d

theorem eraseDir_noLabel {cs : List Link.Component} {i : Nat} {c : Link.Component} {d : Link.SDir} (h : NoLabel d) :
    eraseDir cs i c d = d := by
  unfold eraseDir; split
  · next l hl => exact absurd hl (h l)
  · rfl

theorem eraseDir_noLabels {cs : List Link.Component} {i : Nat} {c : Link.Component} {ds : List Link.SDir}
    (h : ∀ d ∈ ds, NoLabel d) : ds.map (eraseDir cs i c) = ds := by
  conv => rhs; rw [← List.map_id ds]
  exact List.map_congr_left fun d hd => eraseDir_noLabel (h d hd)

theorem eraseDir_label {cs : List Link.Component} {i : Nat} {c : Link.Component} {l : Kraken.Label}
    (h : (c.defs.any (·.name == l) && Link.preempted cs i l) = false) :
    eraseDir cs i c ⟨.label l, 0⟩ = ⟨.label l, 0⟩ := by
  simp only [eraseDir, h]; rfl

theorem eraseDir_noLabel_of {cs : List Link.Component} {i : Nat} {c : Link.Component} {d : Link.SDir}
    (h : NoLabel d) : NoLabel (eraseDir cs i c d) := by
  rw [eraseDir_noLabel h]; exact h

/-- Resolution keeps a label its component does not lose. -/
theorem mem_dirLabels_erase {cs : List Link.Component} {i : Nat} {c : Link.Component} {l : Kraken.Label}
    (hk : (c.defs.any (·.name == l) && Link.preempted cs i l) = false) {ds : List Link.SDir}
    (h : l ∈ dirLabels ds) : l ∈ dirLabels (ds.map (eraseDir cs i c)) := by
  unfold dirLabels at h ⊢
  obtain ⟨d, hd, hdl⟩ := List.mem_filterMap.mp h
  refine List.mem_filterMap.mpr ⟨d, List.mem_map.mpr ⟨d, hd, ?_⟩, hdl⟩
  unfold eraseDir
  split
  · next l' hl' =>
    rw [hl'] at hdl
    simp only [Option.some.injEq] at hdl
    subst hdl
    simp [hk]
  · rfl

/-- A label of an emitted unit's own defined object is kept by
resolution unless the object is a common one that loses (a strong
definition is never preempted, and a weak one is a common object's,
`emit_weak_def`, with its own label, `globalLabel_inj_obj`). -/
theorem keep_of_win {cs : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (hL : Link.link cs envRet prof = .ok L) {u : Nat} {o : Opts} {un : Mx.Unit} {obj : Obj} {b : List Nat}
    (heo : emit o un al = .ok obj) (hc : cs[u]? = some (obj.component b)) {g : Lc.Global} (hg : g ∈ un.globals)
    {items : Array LeanCFrontend.Ast.DataItem} (hi : g.init = some items)
    (hwin : g.common = true → g.name.internal = false → Link.preempted cs u (symLabel o g.name) = false) :
    ((obj.component b).defs.any (·.name == symLabel o g.name) && Link.preempted cs u (symLabel o g.name)) = false := by
  cases hany : (obj.component b).defs.any (·.name == symLabel o g.name)
  · rfl
  · obtain ⟨d, hd, hn⟩ := List.any_eq_true.mp hany
    have hn' : d.name = symLabel o g.name := by simpa using hn
    cases hw : d.weak
    · have := not_preempted hL hc hd hw
      rw [hn'] at this; simp [this]
    · obtain ⟨g', items', hg', hi', hc', hint', hn''⟩ := emit_weak_def heo hd hw
      have := globalLabel_inj_obj heo hg hg' hi hi' (hn'.symm.trans hn'')
      subst this
      simp [hwin hc' hint']

/-! ## Our pieces -/

/-- A section of one of our objects, placed at its base and resolved
(`eraseDir`), is a linked piece. -/
theorem our_piece {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (hb : bases.length = objs.length) (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    {u : Nat} {o : Obj} (ho : objs[u]? = some o)
    {j : Nat} (hj : j < o.sections.length) :
    ∃ b base, bases[u]? = some b ∧ b[j]? = some base ∧ (compsOf objs bases foreign)[u]? = some (o.component b) ∧
      ({ foreign := false, kind := o.sections[j].kind, base,
         dirs := o.sections[j].dirs.map (eraseDir (compsOf objs bases foreign) u (o.component b)) } : Link.Piece) ∈
        L.pieces := by
  obtain ⟨b, hbu, hc⟩ := comps_get (foreign := foreign) hb ho
  have hjb : j < b.length := by have := hbs u o b ho hbu; omega
  refine ⟨b, b[j], hbu, List.getElem?_eq_getElem hjb, hc, ?_⟩
  let p : Link.Piece := { foreign := false, kind := o.sections[j].kind, base := b[j], dirs := o.sections[j].dirs }
  have hpc : p ∈ (o.component b).pieces := by
    simp only [Object.component, List.mem_map]
    exact ⟨(o.sections[j], b[j]), List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩, rfl⟩
  have hci : (o.component b, u) ∈ (compsOf objs bases foreign).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]; simpa using hc
  have hmem : Link.erase (compsOf objs bases foreign) u p (o.component b) ∈ L.pieces := by
    rw [link_pieces hL, mem_sortBy, List.mem_flatMap]
    exact ⟨_, hci, List.mem_map.mpr ⟨p, hpc, rfl⟩⟩
  exact hmem

/-- Resolution leaves an emitted unit's `.text` section alone: no weak
definition is labelled there (`emit_weak_not_text`). -/
theorem eraseDirs_text {cs : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (hL : Link.link cs envRet prof = .ok L) {u : Nat} {o : Opts} {un : Mx.Unit} {obj : Obj} {b : List Nat}
    (heo : emit o un al = .ok obj) (hc : cs[u]? = some (obj.component b)) {j : Nat} (hj : j < obj.sections.length)
    (hk : obj.sections[j].kind = .text) :
    obj.sections[j].dirs.map (eraseDir cs u (obj.component b)) = obj.sections[j].dirs := by
  let p : Link.Piece := { foreign := false, kind := obj.sections[j].kind, base := 0, dirs := obj.sections[j].dirs }
  have h := congrArg Link.Piece.dirs (erase_of_labels hL hc p fun l hl' d hd' hn hw =>
    absurd (hn ▸ hl') (emit_weak_not_text heo hd' hw hj hk))
  rw [erase_dirs] at h
  exact h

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
    {items : Array LeanCFrontend.Ast.DataItem} (hi : g.init = some items)
    (hwin : g.common = true → g.name.internal = false →
      Link.preempted (compsOf objs bases foreign) u (symLabel (optsOf os u) g.name) = false) :
    ∃ (o : Obj) (b : List Nat) (j base : Nat) (A G C : List Link.SDir),
      objs[u]? = some o ∧ bases[u]? = some b ∧ b[j]? = some base ∧ o.sections[j]?.map (·.kind) = some (globalKind g items) ∧
      ({ foreign := false, kind := globalKind g items, base, dirs := A ++ ⟨.label (symLabel (optsOf os u) g.name), 0⟩ :: (G ++ C) } : Link.Piece) ∈ L.pieces ∧
      (∀ d ∈ G, NoLabel d) ∧ g.size ≤ sizeOf G ∧ sizeOf A % 2 ^ Nat.log2 g.align = 0 ∧
      o.sections[j]?.map (·.align) = some (secAlign un (globalKind g items)) := by
  obtain ⟨o, ho, heo⟩ := objs_get os ms objs he hl u un hu
  obtain ⟨s, hs, hk, hsa, pre, post, pad, hd, hpad⟩ := section_of_global (optsOf os u) un al hg hi
  rw [← (emit_ok_eq heo).2.1] at hs
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨b, base, hbu, hbj, hc, hmem⟩ := our_piece hb hL hbs ho hj
  let f := eraseDir (compsOf objs bases foreign) u (o.component b)
  have hkeep := keep_of_win hL heo hc hg hi hwin
  refine ⟨o, b, j, base, (pre ++ [Link.blank pad]).map f, globalSds (optsOf os u) un g items (globalKind g items == .bss),
    post.map f, ho, hbu, hbj, by simp [List.getElem?_eq_getElem hj, hk], ?_, globalSds_noLabel _ _ _ _ _, ?_, ?_,
    by simp [List.getElem?_eq_getElem hj, hsa]⟩
  · rw [hk, hd] at hmem
    have hG := eraseDir_noLabels (cs := compsOf objs bases foreign) (i := u) (c := o.component b)
      (globalSds_noLabel (optsOf os u) un g items (globalKind g items == .bss))
    simp only [List.map_append, List.map_cons, eraseDir_label hkeep, hG] at hmem
    simpa [f] using hmem
  · rw [sizeOf_globalSds]; omega
  · rw [sizeOf_eraseDir, sizeOf_append]; exact hpad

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
    {items : Array LeanCFrontend.Ast.DataItem} (hi : g.init = some items)
    (hwin : g.common = true → g.name.internal = false →
      Link.preempted (compsOf objs bases foreign) u (symLabel (optsOf os u) g.name) = false) :
    ∃ p a, LabelRunIn L (symLabel (optsOf os u) g.name) g.size p ∧ p.foreign = false ∧ p.kind ≠ .text ∧
      symNat L (symLabel (optsOf os u) g.name) = some a ∧ p.base ≤ a ∧ (a - p.base) % 2 ^ Nat.log2 g.align = 0 := by
  obtain ⟨o, b, j, base, A, G, C, -, -, -, -, hmem, hG, hn, hal, -⟩ := global_run he hl hb hbs hL hu hg hi hwin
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
  obtain ⟨b, base, hbu, hbj, hc, hmem⟩ := our_piece hb hL hbs ho hj
  rw [eraseDirs_text hL heo hc hj hk] at hmem
  let c := sctxOf (optsOf os u) (funcNames un) fi fn (al fn)
  let G := sized (prologue c.toFCtx fn.params fn.pflt ++ jumpTo (blockLabel (optsOf os u) fi fn.entry))
  let C := sized (blocksCode c 0 fn.blocks ++ trampsCode c 0 fn.blocks ++ [.label (endLabel (optsOf os u) fi)]) ++ post
  have hdirs : o.sections[j].dirs = (⟨.label (startLabel (optsOf os u) .text), 0⟩ :: pre ++
      sized (aliasCode (optsOf os u) fi fn)) ++ ⟨.label (symLabel (optsOf os u) fn.name), 0⟩ :: (G ++ C) := by
    rw [hd, emitFunc_eq]
    simp only [G, C, c, entryLabels, sized_append, List.append_assoc, List.cons_append, sized_cons]
    rfl
  have hp : ({ foreign := false, kind := o.sections[j].kind, base, dirs := o.sections[j].dirs } : Link.Piece) ∈ L.pieces :=
    hmem
  have hG : ∀ d ∈ G, NoLabel d := sized_noLabel ((allI_prologue _ _ _).append (allI_jumpTo _))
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

end VerifiedCC.Proof.Emit
