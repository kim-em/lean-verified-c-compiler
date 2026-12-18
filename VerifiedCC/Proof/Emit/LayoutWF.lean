/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.PlacedLink
import VerifiedCC.Proof.Emit.LinkFacts
import VerifiedCC.Compile.Pipeline
import VerifiedCC.Proof.Destruct.Prepare
import VerifiedCC.Proof.Select.Syms

/-!
# The layout emission gives the linked image is well formed

`Bridge.FlatLayout.WF` of `Emit.layout L objs st` for the linearised units
`gs`, emitted after selection and register allocation, from the link,
the loader and emission (`layout_wf_of_gaps`):

* **the stack's bounds** (`stackLo`, `top`): at least 16 bytes of guard
  below the stack (`Open.Boundary.guard`), the stack in order
  (`Loaded.order`), canonical (`Canonical`) and 16-byte aligned
  (`Loaded.stackAlign`);
* **the frames** (`frame`): each function's frame is emission's
  (`framesPlaced`, under `FuncLabelsDistinct`, which the link's
  `duplicateLabel` check gives with one base per section:
  `funcLabelsDistinct_of`), which is well formed for
  the function (`frameOf_wf`) when its slot identifiers are distinct
  (`Cfg.Ok`) and its slots' alignments divide 16 (the pipeline's
  `progExtra`).

What is not derived yet is gathered in `LayoutGaps`:

* `globalAlign`, `sym`, `oneSize`, `disjoint`: the symbols' fields of
  `FlatLayout.WF` as they are. They need the link's placement of every
  symbol (ours in our pieces; the environment's from `L.symbols` with
  `objsFit`), the alignment of foreign objects (not in the link model),
  positive addresses, and the sizes of one external object across units
  (`C.Linked.WF.sameObjType`).

Owner: lane E (with lane C's `FlatLayout.WF`).
-/

namespace VerifiedCC.Proof.Emit

variable {prof : VerifiedCC.Target.Link.Profile}

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile VerifiedCC.Bridge

variable {al : Mx.Func → Assignment}

/-! ## The frame of one function -/

theorem lookup_isSome_of_mem {x : SlotId} :
    ∀ {Z : List (SlotDecl × Nat)}, x ∈ (Z.map Prod.fst).map (·.id) →
      ((Z.map (fun p => (p.1.id, p.2))).lookup x).isSome
  | [], h => by simp at h
  | q :: Z, h => by
    simp only [List.map_cons, List.lookup_cons]
    by_cases hx : x = q.1.id
    · subst hx; simp
    · have hne : (x == q.1.id) = false := by simpa using hx
      rw [hne]
      simp only [List.map_cons, List.mem_cons, hx, false_or] at h
      exact lookup_isSome_of_mem h

theorem find_id_eq_of_nodup {d : SlotDecl} :
    ∀ {ss : List SlotDecl}, (ss.map (·.id)).Nodup → d ∈ ss → ss.find? (·.id == d.id) = some d
  | [], _, h => by simp at h
  | s :: ss, hnd, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have hne : s.id ≠ d.id := by
        intro he
        exact (List.nodup_cons.mp hnd).1 (by simpa [he] using List.mem_map_of_mem (f := (·.id)) h)
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact find_id_eq_of_nodup (List.nodup_cons.mp hnd).2 h

/-- **Emission's frame is well formed for the function** whose slot
identifiers are distinct and whose slots' alignments divide 16: the frame
of any machine function `mf` with the function's slots (its selection,
after register allocation), whatever its registers. -/
theorem frameOf_wf (f : Cfg.Func) (mf : Mx.Func) (hslots : mf.slots = f.slots) (a : Assignment)
    (hnd : (f.slots.map (·.id)).Nodup)
    (hal : ∀ d ∈ f.slots, 0 < d.align ∧ 16 % d.align = 0) : (frameOf mf a).WF f := by
  have hL := ofFunc_layout mf a
  have hsize : (frameOf mf a).size = (Frame.ofFunc mf a).size := rfl
  have hsave : Frame.saveBase mf ≤ (Frame.ofFunc mf a).size := by
    have := hL.edgeEnd; rw [hL.edgeBase, hL.spillBase] at this; omega
  have hat : ∀ d ∈ f.slots, ∀ o, (frameOf mf a).slotOff d.id = some o →
      d.size + 8 ≤ o ∧ o ≤ (frameOf mf a).size ∧ o % d.align = 0 := by
    intro d hd o ho
    obtain ⟨s, hs, h1, h2, h3⟩ := slotOff_at ho
    rw [hslots, find_id_eq_of_nodup hnd hd] at hs
    cases hs
    have hsa : slotAlign d.align = d.align := by unfold slotAlign; simp [hal d hd]
    rw [hsa] at h3
    exact ⟨by omega, by rw [hsize]; omega, h3⟩
  refine ⟨hL.size16, hL.size8, ?_, ?_⟩
  · intro d hd
    obtain ⟨Z, h1, h2, -, -, -⟩ := layoutSlots_spec 8 mf.slots
    have hsome : ((frameOf mf a).slotOff d.id).isSome := by
      show ((layoutSlots 8 mf.slots).1.lookup d.id).isSome
      rw [h1]
      apply lookup_isSome_of_mem
      rw [h2, hslots]; exact List.mem_map_of_mem hd
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨h1, h2, h3⟩ := hat d hd o ho
    exact ⟨o, ho, h1, h2, (hal d hd).1, (hal d hd).2, h3⟩
  · intro d hd d' hd' hne o o' ho ho'
    have hx := find_id_eq_of_nodup hnd hd
    have hy := find_id_eq_of_nodup hnd hd'
    rw [← hslots] at hx hy
    have hdis := slot_disjoint hne ho ho' hx hy
    obtain ⟨a1, a2, -⟩ := hat d hd o ho
    obtain ⟨b1, b2, -⟩ := hat d' hd' o' ho'
    unfold Meets
    omega

/-! ## The layout -/

/-- What `layout_wf_of_gaps` does not derive (see the module
documentation). -/
structure LayoutGaps (os : List Opts) (gs : List Cfg.Unit) (objs : List Obj) (L : Link.Linked)
    (st : Link.Linked.Stack) : Prop where
  globalAlign : ∀ u g x, gs[u]? = some g → x ∈ g.globals → ∀ a,
    (Emit.layout L objs st).symAddr (Cfg.symOfRef u x.name) = some a → 0 < x.align ∧ a % x.align = 0
  symAddr : ∀ s n, (s, n) ∈ symsOf gs → s ∈ Cfg.syms gs → ((Emit.layout L objs st).symAddr s).isSome
  sym : ∀ s n a, (s, n) ∈ symsOf gs → (Emit.layout L objs st).symAddr s = some a → 0 < a ∧
    a + n ≤ C.Mem.addrBound ∧ (a + n + 16 ≤ st.stackLo ∨ st.top ≤ a)
  oneSize : ∀ s n n', (s, n) ∈ symsOf gs → (s, n') ∈ symsOf gs → n = n'
  disjoint : ∀ s n s' n' a a', (s, n) ∈ symsOf gs → (s', n') ∈ symsOf gs → s ≠ s' →
    (Emit.layout L objs st).symAddr s = some a → (Emit.layout L objs st).symAddr s' = some a' → ¬ Meets a n a' n'

theorem funcsOf_get {gs : List Cfg.Unit} {u : Nat} {f : Cfg.Func} (h : (u, f) ∈ funcsOf gs) :
    ∃ (g : Cfg.Unit) (fi : Nat), gs[u]? = some g ∧ g.funcs[fi]? = some f := by
  simp only [funcsOf, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨⟨g, u'⟩, hg, f', hf, rfl, rfl⟩ := h
  obtain ⟨fi, hfi⟩ := List.getElem?_of_mem hf
  exact ⟨g, fi, (List.mem_zipIdx_iff_getElem?.mp hg), hfi⟩

/-- **`FlatLayout.WF` of the layout emission gives the linked image**,
under `LayoutGaps`. -/
theorem layout_wf_of_gaps {os : List Opts} {gs : List Cfg.Unit} {O : Nat → List Rules.Rule} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    {st : Link.Linked.Stack} {F : Open.Iface} {s₀ : MachineState}
    (he : (os.zip ((Select.selUnits O gs).map prepare)).mapM (fun p => emit p.1 p.2 al) = .ok objs)
    (hl : os.length = ((Select.selUnits O gs).map prepare).length) (hb : bases.length = objs.length)
    (hbs : ∀ (u : Nat) (o : Obj) (b : List Nat), objs[u]? = some o → bases[u]? = some b → b.length = o.sections.length)
    (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L) (hld : Open.LinkLoaded L st F s₀ prof)
    (hok : ∀ g ∈ gs, Cfg.Ok g) (hx : ∀ g ∈ gs, progExtra g = true) (G : LayoutGaps os gs objs L st) :
    (Emit.layout L objs st).WF gs := by
  have hguard := hld.boundary.guard
  have horder := hld.link.loaded.order
  have hcan := hld.link.loaded.canonical
  have hal := hld.link.loaded.stackAlign
  simp only [Open.image, Open.guardMin, Link.Linked.toImage] at hguard horder hcan hal
  have hFL := funcLabelsDistinct_of he hl hb hL hld.link.wf
    (fun u o b ho hb' => Nat.le_of_eq (hbs u o b ho hb').symm)
  refine ⟨⟨by show 16 ≤ st.stackLo; omega, hal.1⟩,
    ⟨horder.2, hal.2, by show st.top ≤ 2 ^ 47; exact hcan.2.1⟩, ?_, G.globalAlign, G.symAddr, G.sym, G.oneSize,
    G.disjoint⟩
  intro u f hf
  obtain ⟨g, fi, hg, hfi⟩ := funcsOf_get hf
  have hgm : g ∈ gs := List.mem_of_getElem? hg
  have hpl := framesPlaced (L := L) (st := st) (F := F) (pl := ⟨fun _ _ _ _ => 0, fun _ _ => 0, fun _ _ _ _ => 0⟩) he hl hFL u
    (prepare (selectWith (O u) g)) fi (prepareFunc (Select.selFunc (O u) f))
    (by show ((Select.selUnits O gs).map prepare)[u]? = _; simp [Select.selUnits, hg])
    (by show ((g.funcs.map (Select.selFunc (O u))).map prepareFunc)[fi]? = _; rw [List.getElem?_map, List.getElem?_map, hfi]; rfl)
  refine ⟨_, hpl, frameOf_wf f _ rfl _ ?_ ?_⟩
  · have := hok g hgm f (List.mem_of_getElem? hfi)
    exact this.slotIds
  · intro d hd
    have h := List.all_eq_true.mp (hx g hgm) f (List.mem_of_getElem? hfi)
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact (h.1 d hd).2

end VerifiedCC.Proof.Emit
