/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.Compose
import Main.EnvExt

/-!
# The startup memory of a loaded linked image (`bridge_init`, in pieces)

`Chain.bridge_init` (`Main/Compose.lean`) asks, for a loaded linked image
of the emitted units, a startup memory `m` of the source (`C.InitMem`)
matching the image (`ImageMem`) and, if the static initialisers of its
pinned form `m₀ = pin .x86_64_linux units L m` (the image's placement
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
   environment holds the loaded bytes as integers, and one no
   declaration sizes has a layout extent of its size).
2. `StartBlocksPiece`: such an `m` is a `Bridge.StartMem` of the
   units after the passes (`middles`) under the layout.
3. `DataImagePiece`: if each flattened relocation of its static
   initialisers resolves to a block, within it or one past its end
   (`C.InitAddrsOK`, which the pinned `C.StartupOK` gives), the loaded flat
   memory is its data image (`Bridge.DataImage`; lane E's `Emit.data`
   for the units' objects, `StartShape` for the environment's).

`StartShape` is what pieces 2 and 3 may assume of the memory piece 1
builds, beyond `C.InitMem`.
-/

-- The chain is generic in the schedule: no proof here may unfold it.
attribute [local irreducible] VerifiedCC.Compile.Opt.schedule

namespace VerifiedCC.Main

variable {prof : VerifiedCC.Target.Link.Profile}

open LeanCFrontend VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Compile VerifiedCC.IR VerifiedCC.Backend

/-- The premises of `bridge_init`: those of `RefinesStatement`
(`LinkedFrom`, `C.Linked.WF`, the loader assumption) for the pipeline's
units, lowerings and objects. -/
def StartPremises (prof : Link.Profile) (units : List (Opts × Ast.Program)) (lcs : List Lc.Unit) (objs : List X64.Obj)
    (bases : List (List Nat)) (foreign : List Link.Component) (envRet : _root_.Label) (L : Link.Linked)
    (st : Link.Linked.Stack) (s₀ : MachineState) : Prop :=
  Pipeline units lcs objs ∧ bases.length = objs.length ∧
    (∀ (i : Nat) (o : X64.Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length) ∧
    BasesAligned objs bases ∧ (∀ c ∈ foreign, c.foreign = true) ∧
    Link.link ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet prof = .ok L ∧
    (srcOf .x86_64_linux units).WF ∧ Open.LinkLoaded L st (ifaceOf .x86_64_linux units) s₀ prof

/-- **The shape of the startup memory** `m` of the linked source `S`
for the layout `FL` and the loaded flat memory `f₀`, beyond `C.InitMem`:
* its blocks are the static objects' (`C.Linked.statics`: the symbols',
  then the string literals'; no block of the environment's own static
  storage, `C.EnvStatic`);
* a revealed address is the static object's address in the layout;
* each byte of an object of the environment (an object the units declare
  and no unit defines) is mapped at the symbol's address, and the block
  holds it as an integer (`C.EnvBytes` allows it);
* an object of the environment that no declaration gives a size (every
  unit declares it `T a[];`) has a layout extent of its block's size
  (`Bridge.FlatLayout.ext`: under `Emit.layout`, the size of the object
  symbol the link selects for its label; issue #1207). -/
structure StartShape (S : C.Linked) (FL : Bridge.FlatLayout) (f₀ : X64.Mx.FMem) (m : C.Mem) : Prop where
  next : m.next = S.statics.length
  revealed : ∀ b s blk a, S.statics[b]? = some s → m.blocks b = some blk → blk.addr = some a → FL.symAddr s = some a
  envBytes : ∀ b s blk, S.syms[b]? = some s → m.blocks b = some blk → blk.owner = .env → blk.isObject = true →
    ∀ i, i < blk.size → ∃ a w, FL.symAddr s = some a ∧ f₀ (a + i) = some w ∧ blk.contents i = .int w
  envExt : ∀ b s blk, S.syms[b]? = some s → m.blocks b = some blk → blk.owner = .env → blk.isObject = true →
    (S.objDecls s).findSome? (fun d => C.objSize S.target (S.comps d.1) d.2.type.ty) = none → (s, blk.size) ∈ FL.ext

/-- **Piece 1**: a startup memory of the source of the shape
`StartShape`. -/
def StartMemPiece : Prop :=
  ∀ (prof : Link.Profile) (units : List (Opts × Ast.Program)) lcs objs bases foreign envRet L st s₀,
    StartPremises prof units lcs objs bases foreign envRet L st s₀ →
    ∃ m, C.InitMem (srcOf .x86_64_linux units) m ∧ StartShape (srcOf .x86_64_linux units) (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)) (Proof.Emit.flatOf s₀) m

/-- **Piece 2**: such a memory is of the shape of the units after the
passes (`middles`, `Bridge.StartMem`), through the headers they keep. -/
def StartBlocksPiece : Prop :=
  ∀ (prof : Link.Profile) (units : List (Opts × Ast.Program)) lcs objs bases foreign envRet L st s₀ m,
    StartPremises prof units lcs objs bases foreign envRet L st s₀ → C.InitMem (srcOf .x86_64_linux units) m →
    StartShape (srcOf .x86_64_linux units) (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)) (Proof.Emit.flatOf s₀) m →
    Bridge.StartMem (middles (units.map (·.1)) lcs) (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)) m

/-- **Piece 3**: if each flattened relocation of its static initialisers
resolves to a block, within it or one past its end (`C.InitAddrsOK`,
which reads only the blocks, so holds of the pinned memory exactly when
of `m`), the loaded flat memory holds its
bytes (`Bridge.DataImage`). -/
def DataImagePiece : Prop :=
  ∀ (prof : Link.Profile) (units : List (Opts × Ast.Program)) lcs objs bases foreign envRet L st s₀ m,
    StartPremises prof units lcs objs bases foreign envRet L st s₀ → C.InitMem (srcOf .x86_64_linux units) m →
    StartShape (srcOf .x86_64_linux units) (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)) (Proof.Emit.flatOf s₀) m → C.InitAddrsOK (srcOf .x86_64_linux units) m →
    Bridge.DataImage (middles (units.map (·.1)) lcs) (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)) m (Proof.Emit.flatOf s₀)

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
    (hp : Pipeline units lcs objs) {L : Link.Linked} {st : Link.Linked.Stack} {s : C.Sym} {a : Nat}
    (h : (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)).symAddr s = some a) :
    ∃ l, imageLabel units s = some l ∧ Open.addrNat L l = some a := by
  obtain ⟨n, hn, ha⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨n, symName_symLabel hp hn, ha⟩

/-- **The image's placement agrees with the layout**: the startup memory
with the image's placement of its blocks recorded (`pin`) is a
`Bridge.StartMem` too, since each recorded fact puts a symbol's block at
its address in the layout, the address of its label in the link
(`symAddr_label`). -/
theorem startMem_pin {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objs : List X64.Obj}
    (hp : Pipeline units lcs objs) {L : Link.Linked} {st : Link.Linked.Stack}
    (hWF : (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)).WF (middles (units.map (·.1)) lcs)) {m : C.Mem}
    (hm : Bridge.StartMem (middles (units.map (·.1)) lcs) (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)) m) :
    Bridge.StartMem (middles (units.map (·.1)) lcs) (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)) (pin .x86_64_linux units L m) where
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
      have hsb' : (srcOf .x86_64_linux units).statics[b]? = some s :=
        List.mem_zipIdx_iff_getElem?.1 hsb
      have hlw : (units.map (·.2)).mapM lower = .ok lcs := by rw [List.mapM_map]; exact hp.1
      have hat : Bridge.symAt (middles (units.map (·.1)) lcs) b = some s := by
        unfold Bridge.symAt
        rw [syms_middles, syms_middle, Linearise.syms_linearise, Proof.Lower.lower_syms (T := .x86_64_linux) (pf := (srcOf .x86_64_linux units).profile) hlw]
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
theorem imageMem_of_shape {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objs : List X64.Obj}
    (hp : Pipeline units lcs objs) {L : Link.Linked} {st : Link.Linked.Stack} {s₀ : MachineState} {m : C.Mem}
    (hm : C.InitMem (srcOf .x86_64_linux units) m)
    (hsh : StartShape (srcOf .x86_64_linux units) (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)) (Proof.Emit.flatOf s₀) m) :
    ImageMem .x86_64_linux units L s₀ m := by
  rw [ImageMem]
  refine ⟨hsh.next, fun b s blk a hs hb ha => symAddr_label hp (hsh.revealed b s blk a hs hb ha), ?_, ?_⟩
  · intro b s blk hs hb ho hob i hi
    obtain ⟨a, w, ha, hw, hc⟩ := hsh.envBytes b s blk hs hb ho hob i hi
    obtain ⟨l, hl, hla⟩ := symAddr_label hp ha
    exact ⟨l, a, w, hl, hla, hw, hc⟩
  · intro b s blk hs hb ho hob
    obtain ⟨blk', hb', hib, -⟩ := hm.blocks b s hs
    rw [hb] at hb'; cases hb'
    cases hf : ((srcOf .x86_64_linux units).objDecls s).findSome? (fun d =>
        C.objSize (srcOf .x86_64_linux units).target ((srcOf .x86_64_linux units).comps d.1) d.2.type.ty) with
    | some n =>
      -- A declaration gives the size: the block's (`C.InitBlock.objEnv`).
      obtain ⟨d, hd, hn⟩ := List.exists_of_findSome?_eq_some hf
      cases hib with
      | fnUnit _ _ hown _ _ => rw [hown] at ho; cases ho
      | fnEnv _ _ hk _ _ _ => simp [C.Block.isObject, hk] at hob
      | objUnit _ _ _ _ _ _ hown _ => rw [hown] at ho; cases ho
      | objEnv _ _ hsizes _ _ _ _ _ hpos _ =>
        obtain ⟨a, w, ha, -, -⟩ := hsh.envBytes b s blk hs hb ho hob 0 hpos
        obtain ⟨l, hl, -⟩ := symAddr_label hp ha
        exact ⟨l, hl, hsizes d hd n hn⟩
    | none =>
      -- None does: the layout's extent, the selected symbol's size.
      obtain ⟨l, rfl, d, hd, hfn, hsz⟩ := EnvExt.ext_symbol hf (hsh.envExt b s blk hs hb ho hob hf)
      exact ⟨l, rfl, d, hd, hfn, hsz⟩

/-- **The layout extent of an object whose used declaration has no
size** (an array of unknown length, issue #1207), in a startup memory of
the shape `StartShape`: the size of its block. When a declaration gives
the object a size, the interface records it (`Open.objsOf`) and the
layout's extent is that size (`EnvExt.ext_of_sized`); when none does,
`StartShape.envExt`. -/
theorem ext_of_shape {S : C.Linked} {tags : List String} {L : Link.Linked} {objs : List X64.Obj}
    {st : Link.Linked.Stack} {f₀ : X64.Mx.FMem} {m : C.Mem} (hwf : S.WF) (hm : C.InitMem S m)
    (hsh : StartShape S (X64.Emit.layout L objs st (Open.ifaceOf S tags)) f₀ m) :
    ∀ b s blk, S.syms[b]? = some s → m.blocks b = some blk → S.objDefs s = [] → ∀ d ∈ S.objDecls s, S.DeclUsed d →
      C.objSize S.target (S.comps d.1) d.2.type.ty = none →
      (s, blk.size) ∈ (X64.Emit.layout L objs st (Open.ifaceOf S tags)).ext := by
  intro b s blk hs hb hdefs d hd hu hn
  have hsm := List.mem_of_getElem? hs
  obtain ⟨blk', hb', hib, -⟩ := hm.blocks b s hs
  rw [hb] at hb'; cases hb'
  have hfd : S.funDecls s = [] := by
    rcases hwf.oneKind s hsm with h | h
    · rw [h] at hd; cases hd
    · exact h
  have hfdefs : S.funDefs s = [] := by unfold C.Linked.funDefs; rw [hfd]; rfl
  cases hib with
  | fnUnit hd' _ _ _ _ => rw [hfdefs] at hd'; cases hd'
  | fnEnv hdecl _ _ _ _ _ => exact absurd hfd hdecl
  | objUnit hd' _ _ _ _ _ _ _ => rw [hdefs] at hd'; cases hd'
  | objEnv _ _ hsizes _ _ _ hk ho _ _ =>
    obtain ⟨e, he⟩ : ∃ e, C.incElemSize S.target (S.comps d.1) d.2.type.ty = some e := by
      rcases hwf.objTypes s hsm d hd hu with h | h
      · rw [hn] at h; cases h
      · exact Option.isSome_iff_exists.1 h
    cases hf : (S.objDecls s).findSome? (fun d => C.objSize S.target (S.comps d.1) d.2.type.ty) with
    | some n' =>
      obtain ⟨d', hd', hn'⟩ := List.exists_of_findSome?_eq_some hf
      exact EnvExt.ext_of_sized hwf hsm hdefs hd hu he hd' hn' hsizes
    | none => exact hsh.envExt b s blk hs hb ho (by simp [C.Block.isObject, hk]) hf

/-- **The layout extent of an object whose used declaration has no
size**, in a startup memory that matches the image (`ImageMem`): the size
of its block. When a declaration gives the object a size, as
`ext_of_shape`; when none does, `ImageMem` gives the block the size of
the object symbol the link selects for its label, which is the
object's effective extent (`Open.effObjs`), so a layout extent. -/
theorem ext_of_imageMem {units : List (Opts × Ast.Program)} {L : Link.Linked} {objs : List X64.Obj}
    {st : Link.Linked.Stack} {s₀ : MachineState} {m : C.Mem} (hwf : (srcOf .x86_64_linux units).WF)
    (hm : C.InitMem (srcOf .x86_64_linux units) m) (hi : ImageMem .x86_64_linux units L s₀ m) :
    ∀ b s blk, (srcOf .x86_64_linux units).syms[b]? = some s → m.blocks b = some blk →
      (srcOf .x86_64_linux units).objDefs s = [] → ∀ d ∈ (srcOf .x86_64_linux units).objDecls s,
      (srcOf .x86_64_linux units).DeclUsed d →
      C.objSize (srcOf .x86_64_linux units).target ((srcOf .x86_64_linux units).comps d.1) d.2.type.ty = none →
      (s, blk.size) ∈ (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)).ext := by
  intro b s blk hs hb hdefs d hd hu hn
  have hsm := List.mem_of_getElem? hs
  obtain ⟨blk', hb', hib, -⟩ := hm.blocks b s hs
  rw [hb] at hb'; cases hb'
  have hfd : (srcOf .x86_64_linux units).funDecls s = [] := by
    rcases hwf.oneKind s hsm with h | h
    · rw [h] at hd; cases hd
    · exact h
  have hfdefs : (srcOf .x86_64_linux units).funDefs s = [] := by unfold C.Linked.funDefs; rw [hfd]; rfl
  cases hib with
  | fnUnit hd' _ _ _ _ => rw [hfdefs] at hd'; cases hd'
  | fnEnv hdecl _ _ _ _ _ => exact absurd hfd hdecl
  | objUnit hd' _ _ _ _ _ _ _ => rw [hdefs] at hd'; cases hd'
  | objEnv _ _ hsizes _ _ _ hk ho _ _ =>
    obtain ⟨e, he⟩ : ∃ e, C.incElemSize (srcOf .x86_64_linux units).target
        ((srcOf .x86_64_linux units).comps d.1) d.2.type.ty = some e := by
      rcases hwf.objTypes s hsm d hd hu with h | h
      · rw [hn] at h; cases h
      · exact Option.isSome_iff_exists.1 h
    cases hf : ((srcOf .x86_64_linux units).objDecls s).findSome? (fun d =>
        C.objSize (srcOf .x86_64_linux units).target ((srcOf .x86_64_linux units).comps d.1) d.2.type.ty) with
    | some n' =>
      obtain ⟨d', hd', hn'⟩ := List.exists_of_findSome?_eq_some hf
      exact EnvExt.ext_of_sized hwf hsm hdefs hd hu he hd' hn' hsizes
    | none =>
      have h4 := hi.2.2.2 b s blk hs hb ho (by simp [C.Block.isObject, hk])
      rw [hf] at h4
      obtain ⟨l, hl, d', hfind, hfunc, hsz⟩ := h4
      obtain ⟨-, rfl⟩ := EnvExt.env_external hwf hsm hdefs hd
      cases hl
      have hss : Open.symSize L d.2.symbol = some blk.size := by
        unfold Open.symSize; rw [hfind, hsz]; simp [hfunc]
      have hinc := EnvExt.incsOf_of_decl hwf hsm hdefs hd hu he
      have ho' := EnvExt.objs_none (S := srcOf .x86_64_linux units) (l := d.2.symbol)
        (fun d hd => List.findSome?_eq_none_iff.1 hf d hd)
      exact X64.Emit.mem_layout_ext.2 ⟨d.2.symbol, e, rfl, hinc,
        EnvExt.effObjs_lookup_inc (F := ifaceOf .x86_64_linux units) ho' hinc hss⟩

/-- **`bridge_init` from the three pieces.** -/
theorem bridgeInit_of_pieces (h1 : StartMemPiece) (h2 : StartBlocksPiece) (h3 : DataImagePiece) :
    ∀ (prof : Link.Profile) (units : List (Opts × Ast.Program)) lcs objs bases foreign envRet L st s₀,
      Pipeline units lcs objs → bases.length = objs.length →
      (∀ (i : Nat) (o : X64.Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length) →
      BasesAligned objs bases → (∀ c ∈ foreign, c.foreign = true) →
      Link.link ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet prof = .ok L →
      (srcOf .x86_64_linux units).WF → Open.LinkLoaded L st (ifaceOf .x86_64_linux units) s₀ prof →
      ∃ m, C.InitMem (srcOf .x86_64_linux units) m ∧ ImageMem .x86_64_linux units L s₀ m ∧
        (C.StartupOK (srcOf .x86_64_linux units) (pin .x86_64_linux units L m) →
          InitRel (middles (units.map (·.1)) lcs) (X64.Emit.layout L objs st (ifaceOf .x86_64_linux units)) (pin .x86_64_linux units L m) (Proof.Emit.flatOf s₀)) := by
  intro prof units lcs objs bases foreign envRet L st s₀ hp hb hbs hal hf hl hwf hld
  have hP : StartPremises prof units lcs objs bases foreign envRet L st s₀ := ⟨hp, hb, hbs, hal, hf, hl, hwf, hld⟩
  obtain ⟨m, hm₀, hsh⟩ := h1 prof units lcs objs bases foreign envRet L st s₀ hP
  refine ⟨m, hm₀, imageMem_of_shape hp hm₀ hsh, fun hok => ?_⟩
  have he := (emit_of_pipeline hp).1
  have hlen := (emit_of_pipeline hp).2
  have hI := iface_lower units lcs objs hp hwf
  have hWF := layout_wf hp hb hbs hl hld
    (Proof.Emit.layoutGaps_of he hlen hb hbs hf hl hld hI (Proof.Emit.globalAlign_of he hlen hb hbs hal hl hld hI)
      (vols_in hp hb hbs hf hl hwf hld))
  exact Bridge.init hWF (startMem_pin hp hWF (h2 prof units lcs objs bases foreign envRet L st s₀ m hP hm₀ hsh))
    (h3 prof units lcs objs bases foreign envRet L st s₀ m hP hm₀ hsh hok.1) (stack_of_loaded hld)

/-- **The chain from the three pieces.** -/
def Chain.ofPieces (h1 : StartMemPiece) (h2 : StartBlocksPiece) (h3 : DataImagePiece) : Chain where
  bridge_init := bridgeInit_of_pieces h1 h2 h3

/-- **Theorem 2 from the three pieces.** -/
theorem refines_of_pieces (h1 : StartMemPiece) (h2 : StartBlocksPiece) (h3 : DataImagePiece) :
    RefinesStatement compileObj :=
  (Chain.ofPieces h1 h2 h3).refines

end VerifiedCC.Main
