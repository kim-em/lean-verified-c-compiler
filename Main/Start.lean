/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.Compose

/-!
# The startup memory of a loaded linked image (`bridge_init`, in pieces)

`Chain.bridge_init` (`Main/Compose.lean`) asks, for a loaded linked image
of the emitted units, a startup memory `m` of the source (`C.InitMem`)
matching the image (`ImageMem`) and, if the static initialisers of its
pinned form `m₀ = pin units (srcAt .x86_64_linux units foreign) L m` (the image's placement
recorded) are defined (`C.StartupOK`), the bridge's startup relation
between `m₀` and the image's flat memory (`Bridge.InitRel`). `Bridge.init` (`Bridge/Start.lean`) gives the
relation from a well-formed layout (`layout_wf`), the stack mapped (the
loader's, `stack_of_loaded`), and two facts of `m₀`: its blocks are of
the units' shape (`Bridge.StartMem`, from `m`'s by `startMem_pin`) and
the loaded bytes are related to its bytes under the layout
(`Bridge.DataImage`, through `ByteRel`: a pointer's fragments to the
address's bytes). `Bridge.DataImage` reads only the block table, which
pinning leaves as it is, so it holds of `m₀` under the same layout and
loaded bytes as of `m`. Pieces 1 to 3 are of the unpinned `m`.

The proof is split in three pieces, each stated here as a `Prop`, and
the assembly (`bridgeInit_of_pieces`, `Chain.ofPieces`) is proved from
them:

1. `StartMemPiece`: some startup memory `m` of the source, of the shape
   `StartShape` (one block per entry of `C.Linked.statics`, the symbols
and then the units' string literals, none of the environment's own
   static storage; a revealed address is the layout's; an object of the
   environment holds the loaded bytes as integers).
2. `StartBlocksPiece`: such an `m` is a `Bridge.StartMem` of the
   units after the passes (`middles`) under the layout.
3. `DataImagePiece`: if each flattened relocation of its static
   initialisers resolves to a block, within it or one past its end
   (`C.InitAddrsOK`, which the pinned `C.StartupOK` gives), the loaded flat
   memory is its data image (`Bridge.DataImage`; lane E's `Emit.data`
   for the units' objects, `StartShape` for the environment's).

`StartShape` is what pieces 2 and 3 may assume of the memory piece 1
builds, beyond `C.InitMem`. The chain's other field, `Chain.links`
(`LinksPiece`), gives the link's facts on the commons that the pieces'
premises (`StartPremises`) include.
-/

-- The chain is generic in the schedule: no proof here may unfold it.
attribute [local irreducible] VerifiedCC.Compile.Opt.schedule

namespace VerifiedCC.Main

variable {prof : VerifiedCC.Target.Link.Profile}

open LeanCFrontend VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Compile VerifiedCC.IR VerifiedCC.Backend

/-- The premises of `bridge_init`: those of `RefinesStatement`
(`LinkedFrom`, `C.Linked.WF`, the loader assumption) for the pipeline's
units, lowerings and objects, at the source the link resolves (`srcAt`),
and the link's facts on the commons (`Chain.links`). -/
def StartPremises (prof : Link.Profile) (units : List (Opts × Ast.Program)) (lcs : List Lc.Unit) (objs : List X64.Obj)
    (bases : List (List Nat)) (commons : List (_root_.Label × Nat)) (foreign : List Link.Component) (envRet : _root_.Label)
    (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState) : Prop :=
  Pipeline units lcs objs ∧ bases.length = objs.length ∧
    (∀ (i : Nat) (o : X64.Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length) ∧
    BasesAligned objs bases ∧ (∀ c ∈ foreign, c.foreign = true) ∧
    Link.linkWith commons ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet prof = .ok L ∧
    (srcAt .x86_64_linux units foreign).WF ∧ Open.LinkLoaded L st (ifaceAt .x86_64_linux units foreign) s₀ prof ∧
    Proof.Iface.OneStrong units foreign ∧ CommonsStored units foreign L

/-- **The commons of the resolved source are the link's common storage**
(`CommonsStored`), from the premises of `bridge_init`. -/
theorem commonStorage_of_start {prof : Link.Profile} {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit}
    {objs : List X64.Obj} {bases : List (List Nat)} {commons : List (_root_.Label × Nat)} {foreign : List Link.Component}
    {envRet : _root_.Label} {L : Link.Linked} {st : Link.Linked.Stack} {s₀ : MachineState}
    (hP : StartPremises prof units lcs objs bases commons foreign envRet L st s₀) :
    ∀ s ∈ (srcAt .x86_64_linux units foreign).syms, ∀ x ∈ (srcAt .x86_64_linux units foreign).objDefs s,
      x.2.isCommonDef = true → ∃ sz al, L.resolution x.2.symbol = some (.commonStorage sz al) :=
  hP.2.2.2.2.2.2.2.2.2

/-- **The shape of the startup memory** `m` of the linked source `S`
for the layout `FL` and the loaded flat memory `f₀`, beyond `C.InitMem`:
* its blocks are the static objects' (`C.Linked.statics`: the symbols',
  then the string literals'; no block of the environment's own static
  storage, `C.EnvStatic`);
* a revealed address is the static object's address in the layout;
* each byte of an object of the environment (an object the units declare
  and no unit defines) is mapped at the symbol's address, and the block
  holds it as an integer (`C.EnvBytes` allows it). -/
structure StartShape (S : C.Linked) (FL : Bridge.FlatLayout) (f₀ : X64.Mx.FMem) (m : C.Mem) : Prop where
  next : m.next = S.statics.length
  revealed : ∀ b s blk a, S.statics[b]? = some s → m.blocks b = some blk → blk.addr = some a → FL.symAddr s = some a
  envBytes : ∀ b s blk, S.syms[b]? = some s → m.blocks b = some blk → blk.owner = .env → blk.isObject = true →
    ∀ i, i < blk.size → ∃ a w, FL.symAddr s = some a ∧ f₀ (a + i) = some w ∧ blk.contents i = .int w

/-- **Piece 1**: a startup memory of the source of the shape
`StartShape`. -/
def StartMemPiece : Prop :=
  ∀ (prof : Link.Profile) (units : List (Opts × Ast.Program)) lcs objs bases commons foreign envRet L st s₀,
    StartPremises prof units lcs objs bases commons foreign envRet L st s₀ →
    ∃ m, C.InitMem (srcAt .x86_64_linux units foreign) m ∧ StartShape (srcAt .x86_64_linux units foreign) (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)) (Proof.Emit.flatOf s₀) m

/-- **Piece 2**: such a memory is of the shape of the units after the
passes (`middles`, `Bridge.StartMem`), through the headers they keep. -/
def StartBlocksPiece : Prop :=
  ∀ (prof : Link.Profile) (units : List (Opts × Ast.Program)) lcs objs bases commons foreign envRet L st s₀ m,
    StartPremises prof units lcs objs bases commons foreign envRet L st s₀ → C.InitMem (srcAt .x86_64_linux units foreign) m →
    StartShape (srcAt .x86_64_linux units foreign) (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)) (Proof.Emit.flatOf s₀) m →
    Bridge.StartMem (middles (units.map (·.1)) lcs) (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)) m

/-- **Piece 3**: if each flattened relocation of its static initialisers
resolves to a block, within it or one past its end (`C.InitAddrsOK`,
which reads only the blocks, so holds of the pinned memory exactly when
of `m`), the loaded flat memory holds its
bytes (`Bridge.DataImage`). -/
def DataImagePiece : Prop :=
  ∀ (prof : Link.Profile) (units : List (Opts × Ast.Program)) lcs objs bases commons foreign envRet L st s₀ m,
    StartPremises prof units lcs objs bases commons foreign envRet L st s₀ → C.InitMem (srcAt .x86_64_linux units foreign) m →
    StartShape (srcAt .x86_64_linux units foreign) (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)) (Proof.Emit.flatOf s₀) m → C.InitAddrsOK (srcAt .x86_64_linux units foreign) m →
    Bridge.DataImage (middles (units.map (·.1)) lcs) (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)) m (Proof.Emit.flatOf s₀)

/-- The loader maps the stack (`X64.Loaded.stack`), which is the layout's. -/
theorem stack_of_loaded {L : Link.Linked} {objs : List X64.Obj} {st : Link.Linked.Stack} {F : Open.Iface}
    {s₀ : MachineState} (hld : Open.LinkLoaded L st F s₀ prof) :
    ∀ x, (X64.Emit.layout L objs st F).stackLo ≤ x → x < (X64.Emit.layout L objs st F).top →
      (Proof.Emit.flatOf s₀ x).isSome :=
  fun x h1 h2 => hld.link.loaded.stack x h1 h2

theorem mapM_getElem? {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = .ok ys → ∀ {i : Nat} {y : β}, ys[i]? = some y →
      ∃ x, l[i]? = some x ∧ f x = .ok y
  | [], ys, h, i, y, hy => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp at hy
  | x :: l, ys, h, i, y, hy => by
    simp only [List.mapM_cons] at h
    cases hf : f x with
    | error e => simp [hf, bind, Except.bind] at h
    | ok z =>
      cases hr : l.mapM f with
      | error e => simp [hf, hr, bind, Except.bind] at h
      | ok zs =>
        simp only [hf, hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        cases i with
        | zero => simp at hy; subst hy; exact ⟨x, rfl, hf⟩
        | succ i => simp at hy; obtain ⟨x', h1, h2⟩ := mapM_getElem? hr hy; exact ⟨x', by simpa using h1, h2⟩

/-- The linked name emission gives a symbol of the units is its label
`imageLabel` (the trusted statement's). -/
theorem symName_symLabel {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objs : List X64.Obj}
    (hp : Pipeline units lcs objs) {s : C.Sym} {n : String} (h : X64.Emit.symName objs s = some n) :
    imageLabel units s = some n := by
  unfold X64.Emit.symName at h
  unfold imageLabel
  cases hu : s.unit with
  | none => rw [hu] at h; exact h
  | some u =>
    rw [hu] at h
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨x, lc⟩, hx, he⟩ := mapM_getElem? hp.2.1 ho
    rw [List.getElem?_zip_eq_some] at hx
    have ht := Proof.Emit.emit_tag he
    split at h
    · cases h; simp [hx.1, Open.localLabel, ht]
    · cases h

/-- The address `Emit.layout` gives a symbol is its label's in the link. -/
theorem symAddr_label {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objs : List X64.Obj}
    (hp : Pipeline units lcs objs) {L : Link.Linked} {st : Link.Linked.Stack} {F : Open.Iface} {s : C.Sym} {a : Nat}
    (h : (X64.Emit.layout L objs st F).symAddr s = some a) :
    ∃ l, imageLabel units s = some l ∧ Open.addrNat L l = some a := by
  obtain ⟨n, hn, ha⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨n, symName_symLabel hp hn, ha⟩

/-- **The image's placement agrees with the layout**: the startup memory
with the image's placement of its blocks recorded (`pin`) is a
`Bridge.StartMem` too, since each recorded fact puts a symbol's block at
its address in the layout, the address of its label in the link
(`symAddr_label`). -/
theorem startMem_pin {units : List (Opts × Ast.Program)} {foreign : List Link.Component} {lcs : List Lc.Unit}
    {objs : List X64.Obj} (hp : Pipeline units lcs objs) {L : Link.Linked} {st : Link.Linked.Stack}
    (hWF : (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)).WF (middles (units.map (·.1)) lcs)) {m : C.Mem}
    (hm : Bridge.StartMem (middles (units.map (·.1)) lcs) (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)) m) :
    Bridge.StartMem (middles (units.map (·.1)) lcs) (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)) (pin units (srcAt .x86_64_linux units foreign) L m) where
  next := hm.next
  clock := hm.clock
  blocks := hm.blocks
  noOther := hm.noOther
  constraints c hc := by
    rcases List.mem_append.1 hc with hc | hc
    · unfold pins at hc
      obtain ⟨⟨s, b⟩, hsb, hc⟩ := List.mem_filterMap.1 hc
      obtain ⟨l, hl, hc⟩ := Option.bind_eq_some_iff.1 hc
      obtain ⟨a, ha, hc⟩ := Option.bind_eq_some_iff.1 hc
      cases hc
      have hsb' : (srcAt .x86_64_linux units foreign).statics[b]? = some s :=
        List.mem_zipIdx_iff_getElem?.1 hsb
      have hat : Bridge.symAt (middles (units.map (·.1)) lcs) b = some s := by
        unfold Bridge.symAt
        rw [syms_middles, syms_middle, Linearise.syms_linearise, lcSyms_at foreign hp.1]
        exact hsb'
      obtain ⟨blk, -, hS⟩ := hm.blocks b s hat
      have hmem : s ∈ IR.Cfg.syms (middles (units.map (·.1)) lcs) := by
        obtain ⟨hb', e⟩ := List.getElem?_eq_some_iff.1 hat; exact e ▸ List.getElem_mem hb'
      obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 (hWF.symAddr s blk.size hS.size hmem)
      obtain ⟨l', hl', ha''⟩ := symAddr_label hp ha'
      rw [hl] at hl'; cases hl'
      rw [ha] at ha''; cases ha''
      refine ⟨b, a, rfl, by rw [Bridge.startTa_eq hat]; exact ha', ?_⟩
      unfold Open.addrNat at ha
      obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 ha
      exact x.toBitVec.isLt
    · exact hm.constraints c hc

/-- **The startup memory of the shape `StartShape` matches the image**
(`ImageMem`, the statements' `ImageStart`). -/
theorem imageMem_of_shape {units : List (Opts × Ast.Program)} {foreign : List Link.Component} {lcs : List Lc.Unit}
    {objs : List X64.Obj}
    (hp : Pipeline units lcs objs) {L : Link.Linked} {st : Link.Linked.Stack} {s₀ : MachineState} {m : C.Mem}
    (hsh : StartShape (srcAt .x86_64_linux units foreign) (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)) (Proof.Emit.flatOf s₀) m) :
    ImageMem units (srcAt .x86_64_linux units foreign) L s₀ m := by
  rw [ImageMem]
  refine ⟨hsh.next, fun b s blk a hs hb ha => symAddr_label hp (hsh.revealed b s blk a hs hb ha), ?_⟩
  intro b s blk hs hb ho hob i hi
  obtain ⟨a, w, ha, hw, hc⟩ := hsh.envBytes b s blk hs hb ho hob i hi
  obtain ⟨l, hl, hla⟩ := symAddr_label hp ha
  exact ⟨l, a, w, hl, hla, hw, hc⟩

/-- **`bridge_init` from the three pieces.** -/
theorem bridgeInit_of_pieces (h1 : StartMemPiece) (h2 : StartBlocksPiece) (h3 : DataImagePiece) :
    ∀ (prof : Link.Profile) (units : List (Opts × Ast.Program)) lcs objs bases commons foreign envRet L st s₀,
      Pipeline units lcs objs → bases.length = objs.length →
      (∀ (i : Nat) (o : X64.Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length) →
      BasesAligned objs bases → (∀ c ∈ foreign, c.foreign = true) →
      Link.linkWith commons ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet prof = .ok L →
      (srcAt .x86_64_linux units foreign).WF → Open.LinkLoaded L st (ifaceAt .x86_64_linux units foreign) s₀ prof →
      Proof.Iface.OneStrong units foreign → CommonsStored units foreign L →
      ∃ m, C.InitMem (srcAt .x86_64_linux units foreign) m ∧ ImageMem units (srcAt .x86_64_linux units foreign) L s₀ m ∧
        (C.StartupOK (srcAt .x86_64_linux units foreign) (pin units (srcAt .x86_64_linux units foreign) L m) →
          InitRel (middles (units.map (·.1)) lcs) (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)) (pin units (srcAt .x86_64_linux units foreign) L m) (Proof.Emit.flatOf s₀)) := by
  intro prof units lcs objs bases commons foreign envRet L st s₀ hp hb hbs hal hf hl hwf hld hos hcs
  have hP : StartPremises prof units lcs objs bases commons foreign envRet L st s₀ :=
    ⟨hp, hb, hbs, hal, hf, hl, hwf, hld, hos, hcs⟩
  obtain ⟨m, hm₀, hsh⟩ := h1 prof units lcs objs bases commons foreign envRet L st s₀ hP
  refine ⟨m, hm₀, imageMem_of_shape hp hsh, fun hok => ?_⟩
  have he := (emit_of_pipeline hp).1
  have hlen := (emit_of_pipeline hp).2
  have hI := iface_lower units foreign lcs objs hp hwf
  have hlo := linkOut_of_pipeline hp hf hl
  have hce := commEnv_lower hp hos hwf
  have hWF := layout_wf hp hb hbs hlo hld
    (Proof.Emit.layoutGaps_of he hlen hb hbs hf hlo hld hI hce (Proof.Emit.globalAlign_of he hlen hb hbs hal hlo hld hI hce)
      (vols_in hp hb hbs hf hl hwf hld hos))
  exact Bridge.init hWF (Nat.le_refl _) (startMem_pin hp hWF (h2 prof units lcs objs bases commons foreign envRet L st s₀ m hP hm₀ hsh))
    (h3 prof units lcs objs bases commons foreign envRet L st s₀ m hP hm₀ hsh hok.1) (stack_of_loaded hld)

/-- **The link's facts on the commons** (`Chain.links`), proved after
the emission lemmas (`Main/OneStrong.lean`). -/
def LinksPiece : Prop :=
  ∀ (prof : Link.Profile) (units : List (Opts × Ast.Program)) lcs objs bases commons foreign envRet L,
    Pipeline units lcs objs → bases.length = objs.length →
    Link.linkWith commons ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet prof = .ok L →
    (srcAt .x86_64_linux units foreign).WF →
    Proof.Iface.OneStrong units foreign ∧ CommonsStored units foreign L

/-- **The chain from the three pieces** and the link's facts on the
commons. -/
def Chain.ofPieces (h1 : StartMemPiece) (h2 : StartBlocksPiece) (h3 : DataImagePiece) (h4 : LinksPiece) : Chain where
  bridge_init := bridgeInit_of_pieces h1 h2 h3
  links := h4

/-- **Theorem 2 from the three pieces** and the link's facts on the
commons. -/
theorem refines_of_pieces (h1 : StartMemPiece) (h2 : StartBlocksPiece) (h3 : DataImagePiece) (h4 : LinksPiece) :
    RefinesStatement compileObj :=
  (Chain.ofPieces h1 h2 h3 h4).refines

end VerifiedCC.Main
