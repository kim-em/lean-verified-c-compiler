/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.EmitLayout
import VerifiedCC.Proof.Emit.PlacedLink
import VerifiedCC.Proof.Emit.LinkFacts
import VerifiedCC.Compile.Pipeline
import VerifiedCC.Proof.Destruct.Prepare
import VerifiedCC.Proof.Select.Syms

/-!
# The layout emission gives the linked image is well formed

`Bridge.FlatLayout.WF` of `Emit.layout L objs st F` for the linearised units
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

* `vols`: every volatile byte lies in a symbol's extent (`FlatLayout.WF.vols`),
  which the chain derives from the lowering;
* `globalAlign`, `sym`, `oneSize`, `disjoint`: the symbols' fields of
  `FlatLayout.WF` as they are. They need the link's placement of every
  symbol (ours in our pieces; the environment's from `L.symbols` with
  `objsFit`), the alignment of foreign objects (not in the link model),
  positive addresses, and the sizes of one external object across units
  (`C.Linked.WF.sameSize`).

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

/-! ## A function that may call out has its outgoing area -/

/-- The two argument windows agree. -/
theorem argWindow_eq : Flat.argWindow = Open.argWindow := rfl

/-- An instruction that gives a function named `n` its outgoing
argument area (`callsOut`). -/
def outInstr (n : SymRef) : Mx.Instr → Bool
  | .call g args _ => (!g.internal && g != n) || decide (6 < args.length)
  | .callInd _ _ _ => true
  | _ => false

theorem callsOut_of_mem {f : Mx.Func} {l : IR.Label} {b : Mx.Block} {i : Mx.Instr} (hb : (l, b) ∈ f.blocks)
    (hi : i ∈ b.body) (h : outInstr f.name i = true) : callsOut f = true := by
  unfold callsOut
  rw [Bool.or_eq_true]
  refine .inl <| List.any_eq_true.mpr ⟨(l, b), hb, List.any_eq_true.mpr ⟨i, hi, ?_⟩⟩
  cases i <;> simp_all [outInstr]

theorem outInstr_rename (σ : Mx.VReg → Mx.VReg) (n : SymRef) (i : Mx.Instr) :
    outInstr n (i.rename σ) = outInstr n i := by
  cases i <;> simp [Mx.Instr.rename, outInstr]

/-- Register allocation and SSA destruction keep an instruction that
gives the function its outgoing area. -/
theorem callsOut_prepare {f : Mx.Func} {l : IR.Label} {b : Mx.Block} {i : Mx.Instr} (hb : (l, b) ∈ f.blocks)
    (hi : i ∈ b.body) (h : outInstr f.name i = true) : callsOut (prepareFunc f) = true := by
  unfold prepareFunc
  rw [Destruct.func_eq, Regalloc.func_eq]
  refine callsOut_of_mem (l := l)
    (b := Destruct.dBlock (f.rename (Regalloc.colour f)).block (Destruct.scratch (f.rename (Regalloc.colour f)))
      (Destruct.splitBase (f.rename (Regalloc.colour f))) l (b.rename (Regalloc.colour f)))
    (i := i.rename (Regalloc.colour f)) ?_ ?_ (by rw [← h]; exact outInstr_rename _ _ _)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨(l, b), hb, rfl⟩, rfl⟩)
  · refine List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_map_of_mem hi, ?_⟩)
    cases i <;> simp_all [outInstr, Mx.Instr.rename, Destruct.isSelf]

theorem mem_selBlocks_of {opt : List Rules.Rule} {cb : Bool} {va : Select.VaOffs} {l : IR.Label} {b : Cfg.Block} :
    ∀ {bs : List (IR.Label × Cfg.Block)} {k : Nat}, (l, b) ∈ bs →
      ∃ k', (l, (Select.selBlock opt cb va b k').1) ∈ Select.selBlocks opt cb va bs k
  | [], _, h => by cases h
  | (l', b') :: bs, k, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact ⟨k, List.mem_cons_self⟩
    · obtain ⟨k', hk⟩ := mem_selBlocks_of (bs := bs) (k := (Select.selBlock opt cb va b' k).2) h
      exact ⟨k', List.mem_cons_of_mem _ hk⟩

theorem selBody_sub {opt : List Rules.Rule} {va : Select.VaOffs} {x : Cfg.Inst} :
    ∀ {is : List Cfg.Inst} {k : Nat}, x ∈ is →
      ∃ k', ∀ y ∈ (Select.selInst opt va x k').1, y ∈ (Select.selBody opt va is k).1
  | [], _, h => by cases h
  | i :: is, k, h => by
    rw [Select.selBody_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨k, fun y hy => List.mem_append_left _ hy⟩
    · obtain ⟨k', hk⟩ := selBody_sub (is := is) (k := (Select.selInst opt va i k).2) h
      exact ⟨k', fun y hy => List.mem_append_right _ (hk y hy)⟩

/-- Register allocation and SSA destruction keep a function's variadic
records (`Mx.Func.va`, `Mx.Func.callsVa`). -/
theorem prepareFunc_va (f : Mx.Func) : (prepareFunc f).va = f.va ∧ (prepareFunc f).callsVa = f.callsVa := by
  unfold prepareFunc
  rw [Destruct.func_eq, Regalloc.func_eq]
  exact ⟨rfl, rfl⟩

/-- **A function that may call out selects to one that has the outgoing
area** (`Cfg.Func.callsOut`, `callsOut`): a direct call out selects to
a `call` of the same symbol, an indirect one to a `callInd` through the
register holding the selected pointer, and register allocation and SSA
destruction keep both. -/
theorem callsOut_selFunc (opt : List Rules.Rule) (cb : Bool) (f : Cfg.Func) (h : f.callsOut = true) :
    callsOut (prepareFunc (Select.selFunc opt cb f)) = true := by
  unfold Cfg.Func.callsOut at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  rotate_left
  · unfold callsOut
    rw [(prepareFunc_va _).2]
    simp [Select.selFunc, h]
  obtain ⟨⟨l, b⟩, hb, h⟩ := List.any_eq_true.mp h
  obtain ⟨x, hx, h⟩ := List.any_eq_true.mp h
  obtain ⟨k, hk⟩ := mem_selBlocks_of (opt := opt) (va := f.va) (k := 0) hb
  obtain ⟨k', hk'⟩ := selBody_sub (opt := opt) (va := f.va) (k := k) hx
  have : ∃ i ∈ (Select.selInst opt f.va x k').1, outInstr f.name i = true := by
    split at h
    next dst g sig args =>
      refine ⟨.call g (Select.selArgs (Select.ET opt) args k').2.1 (Select.selDst sig.ret dst), ?_, ?_⟩
      · rw [Select.selInst_op, Select.selInstr_direct]; exact List.mem_append_right _ (List.mem_singleton_self _)
      · simpa only [outInstr, Select.selArgs_length] using h
    next dst p sig args =>
      exact ⟨_, by rw [Select.selInst_op, Select.selInstr_indirect]; exact List.mem_append_right _ (List.mem_singleton_self _),
        rfl⟩
    next => cases h
  obtain ⟨i, hi, ho⟩ := this
  exact callsOut_prepare (List.mem_cons_of_mem _ hk)
    (by rw [Select.selBlock_body]; exact List.mem_append_left _ (hk' i hi)) ho

/-- **Emission's frame is well formed for the function** whose header,
under the profile `P`, is 8 bytes (`f.headerSize P = 8`: at x86-64's
profile, a function with no dynamic allocation), whose slot identifiers
are distinct and whose
slots' alignments divide 16: the frame of any machine function `mf` with
the function's slots (its selection, after register allocation),
whatever its registers, that has the outgoing area if the function may
call out. -/
theorem frameOf_wf (f : Cfg.Func) (mf : Mx.Func) (hslots : mf.slots = f.slots) (hva : mf.va = f.va) (a : Assignment)
    (hnd : (f.slots.map (·.id)).Nodup) {P : Bridge.FlatProfile} (hh : f.headerSize P = 8)
    (hal : ∀ d ∈ f.slots, 0 < d.align ∧ 16 % d.align = 0) (hco : f.callsOut = true → callsOut mf = true) :
    (frameOf mf a).WF P f := by
  have hL := ofFunc_layout mf a
  have hsize : (frameOf mf a).size = (Frame.ofFunc mf a).size := rfl
  have hO : (frameOf mf a).outArea = outAreaOf mf := rfl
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
  have h1 := hL.outEnd
  have h2 := hL.edgeBase
  have h3 := hL.spillBase
  have h4 := hL.slotEnd
  refine ⟨hL.size16, ?_, ?_, ?_, fun hc => ?_, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨Z, h1, h2, -, -, -⟩ := layoutSlots_spec 8 mf.slots
    have hsome : ((frameOf mf a).slotOff d.id).isSome := by
      show ((layoutSlots 8 mf.slots).1.lookup d.id).isSome
      rw [h1]
      apply lookup_isSome_of_mem
      rw [h2, hslots]; exact List.mem_map_of_mem hd
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨h1, h2, h3⟩ := hat d hd o ho
    exact ⟨o, ho, hh ▸ h1, h2, (hal d hd).1, (hal d hd).2, h3⟩
  · intro d hd d' hd' hne o o' ho ho'
    have hx := find_id_eq_of_nodup hnd hd
    have hy := find_id_eq_of_nodup hnd hd'
    rw [← hslots] at hx hy
    have hdis := slot_disjoint hne ho ho' hx hy
    obtain ⟨a1, a2, -⟩ := hat d hd o ho
    obtain ⟨b1, b2, -⟩ := hat d' hd' o' ho'
    unfold Meets
    omega
  · rw [hO]; unfold outAreaOf Bridge.outAreaFor; split <;> simp
  · rw [hO]; simp only [outAreaOf, Bridge.outAreaFor, hco hc, ↓reduceIte]
  · rw [hO, hh, hsize]; omega
  · intro d _ o ho
    obtain ⟨s, -, -, h5, -⟩ := slotOff_at ho
    rw [hO, hsize]; omega
  · intro hv
    rw [← hva] at hv
    have hr16 := roundUp_mod ((layoutSlots 8 mf.slots).2 + C.vaRegSaveSize) 16
    have hrg := roundUp_ge ((layoutSlots 8 mf.slots).2 + C.vaRegSaveSize) 16 (by decide)
    have hcur := (layoutSlots_spec 8 mf.slots).choose_spec.2.2.1
    have hsb := roundUp_ge (vaEnd mf (layoutSlots 8 mf.slots).2) 8 (by decide)
    have hve : vaEnd mf (layoutSlots 8 mf.slots).2 = roundUp ((layoutSlots 8 mf.slots).2 + C.vaRegSaveSize) 16 := by
      simp [vaEnd, hv]
    refine ⟨vaEnd mf (layoutSlots 8 mf.slots).2, ?_, ?_, ?_, ?_, ?_⟩
    · show (Frame.ofFunc mf a).va = _
      rw [ofFunc_va]; simp [hv, slotStart]
    · rw [hve]; exact hr16
    · rw [hve, hh]; simp only [C.vaRegSaveSize] at hrg ⊢; omega
    · have : Frame.saveBase mf = roundUp (vaEnd mf (layoutSlots 8 mf.slots).2) 8 := rfl
      rw [hO, hsize]; omega
    · intro d _ o ho
      have hle : o ≤ (layoutSlots 8 mf.slots).2 := slot_le_end (p := false) ho
      have hsv : Frame.saveBase mf ≤ (Frame.ofFunc mf a).size := hsave
      have h2 : Frame.saveBase mf = roundUp (vaEnd mf (layoutSlots 8 mf.slots).2) 8 := rfl
      have h3 : vaEnd mf (layoutSlots 8 mf.slots).2 ≤ Frame.saveBase mf := h2 ▸ hsb
      have h4 : (layoutSlots 8 mf.slots).2 + C.vaRegSaveSize ≤ vaEnd mf (layoutSlots 8 mf.slots).2 := hve ▸ hrg
      unfold Meets; rw [hsize]; simp only [C.vaRegSaveSize] at h4 ⊢; omega

/-! ## The layout -/

/-- What `layout_wf_of_gaps` does not derive (see the module
documentation). -/
structure LayoutGaps (os : List Opts) (gs : List Cfg.Unit) (objs : List Obj) (L : Link.Linked)
    (st : Link.Linked.Stack) (F : Open.Iface) : Prop where
  globalAlign : ∀ u g x, gs[u]? = some g → x ∈ g.globals → ∀ a,
    (Emit.layout L objs st F).symAddr (Cfg.symOfRef u x.name) = some a → 0 < x.align ∧ a % x.align = 0
  symAddr : ∀ s n, (s, n) ∈ symsOf gs → s ∈ Cfg.syms gs → ((Emit.layout L objs st F).symAddr s).isSome
  sym : ∀ s n a, (s, n) ∈ symsOf gs → (Emit.layout L objs st F).symAddr s = some a → 0 < a ∧
    a + n ≤ C.Mem.addrBound ∧ (a + n + 16 ≤ st.stackLo ∨ st.top ≤ a)
  oneSize : ∀ s n n', (s, n) ∈ symsOf gs → (s, n') ∈ symsOf gs → n = n'
  disjoint : ∀ s n s' n' a a', (s, n) ∈ symsOf gs → (s', n') ∈ symsOf gs → s ≠ s' →
    (Emit.layout L objs st F).symAddr s = some a → (Emit.layout L objs st F).symAddr s' = some a' → ¬ Meets a n a' n'
  /-- Every volatile byte of the layout (`Open.volRangesOf`) lies in the
  extent of a symbol of the units: the link's volatile objects are the
  units' objects (`Main.vols_in`, from the lowering). -/
  vols : ∀ x, (Emit.layout L objs st F).volB x = true →
    ∃ s n a, (s, n) ∈ symsOf gs ∧ (Emit.layout L objs st F).symAddr s = some a ∧ a ≤ x ∧ x < a + n

theorem funcsOf_get {gs : List Cfg.Unit} {u : Nat} {f : Cfg.Func} (h : (u, f) ∈ funcsOf gs) :
    ∃ (g : Cfg.Unit) (fi : Nat), gs[u]? = some g ∧ g.funcs[fi]? = some f := by
  simp only [funcsOf, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨⟨g, u'⟩, hg, f', hf, rfl, rfl⟩ := h
  obtain ⟨fi, hfi⟩ := List.getElem?_of_mem hf
  exact ⟨g, fi, (List.mem_zipIdx_iff_getElem?.mp hg), hfi⟩

/-- **`FlatLayout.WF` of the layout emission gives the linked image**,
under `LayoutGaps`. -/
theorem layout_wf_of_gaps {os : List Opts} {gs : List Cfg.Unit} {O : Nat → List Rules.Rule × Bool} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {L : Link.Linked}
    {st : Link.Linked.Stack} {F : Open.Iface} {s₀ : MachineState}
    (he : (os.zip ((Select.selUnits O gs).map prepare)).mapM (fun p => emit p.1 p.2 al) = .ok objs)
    (hl : os.length = ((Select.selUnits O gs).map prepare).length) (hb : bases.length = objs.length)
    (hbs : ∀ (u : Nat) (o : Obj) (b : List Nat), objs[u]? = some o → bases[u]? = some b → b.length = o.sections.length)
    (hL : LinkOut (compsOf objs bases foreign) L) (hld : Open.LinkLoaded L st F s₀ prof)
    (hok : ∀ g ∈ gs, Cfg.Ok g) (hx : ∀ g ∈ gs, progExtra g = true) (hh : ∀ u f, (u, f) ∈ Bridge.funcsOf gs → f.headerSize .x86_64 = 8)
    (G : LayoutGaps os gs objs L st F) :
    (Emit.layout L objs st F).WF gs := by
  have hguard := hld.boundary.guard
  have horder := hld.link.loaded.order
  have hcan := hld.link.loaded.canonical
  have hal := hld.link.loaded.stackAlign
  simp only [Open.image, Open.guardMin, Link.Linked.toImage] at hguard horder hcan hal
  have hFL := funcLabelsDistinct_of he hl hb hL hld.link.wf
    (fun u o b ho hb' => Nat.le_of_eq (hbs u o b ho hb').symm)
  refine ⟨⟨by show 16 ≤ st.stackLo; omega, hal.1⟩,
    ⟨horder.2, hal.2, by show st.top ≤ 2 ^ 47; exact hcan.2.1⟩, ?_, G.globalAlign, G.symAddr, G.sym, G.oneSize,
    G.disjoint, G.vols, Bridge.FlatProfile.x86_64_wf⟩
  intro u f hf
  obtain ⟨g, fi, hg, hfi⟩ := funcsOf_get hf
  have hgm : g ∈ gs := List.mem_of_getElem? hg
  have hpl := framesPlaced (L := L) (st := st) (F := F) (pl := ⟨fun _ _ _ _ => 0, fun _ _ => 0, fun _ _ _ _ => 0⟩) he hl hFL u
    (prepare (selectWith (O u).1 (O u).2 g)) fi (prepareFunc (Select.selFunc (O u).1 (O u).2 f))
    (by show ((Select.selUnits O gs).map prepare)[u]? = _; simp [Select.selUnits, hg])
    (by show ((g.funcs.map (Select.selFunc (O u).1 (O u).2)).map prepareFunc)[fi]? = _; rw [List.getElem?_map, List.getElem?_map, hfi]; rfl)
  refine ⟨_, hpl, frameOf_wf f _ rfl (prepareFunc_va _).1 _ ?_ (hh u f hf) ?_ (callsOut_selFunc (O u).1 (O u).2 f)⟩
  · have := hok g hgm f (List.mem_of_getElem? hfi)
    exact this.slotIds
  · intro d hd
    have h := List.all_eq_true.mp (hx g hgm) f (List.mem_of_getElem? hfi)
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact (h.1 d hd).2

end VerifiedCC.Proof.Emit
