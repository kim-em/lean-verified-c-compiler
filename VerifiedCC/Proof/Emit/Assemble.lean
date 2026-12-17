/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimEnv
import VerifiedCC.Proof.Emit.SimCall
import VerifiedCC.Proof.Emit.SimEntry
import VerifiedCC.Proof.Emit.PlacedLink
import VerifiedCC.Proof.Emit.LinkFacts
import VerifiedCC.Proof.Emit.EmitChecks
import VerifiedCC.Proof.Emit.ShapeStep

/-!
# Assembling `Emit.correct`

The obligations proved so far (`simAt_instr_bodyM`, `simAt_jmp_body`,
`simAt_br_body`, `simAt_ret_body`, `emitSim_extRet`), together with what is not yet proved,
stated as the fields of `EmitHyps`, give `EmitSim` (`emitSim_of_hyps`),
and so `EmitCorrectStatement` (`emitCorrect_of_hyps`).

`RetMapped` (`retMapped`) and `WaitFrames` (`waitFrames`, from
`GuardBig`) are proved: `Match` carries `StackMapped`, in `MemAgree` and
`WaitAgree`.

`EmitHyps` collects the obligations' premises; `emitHyps_of` derives
it from the link's placement (`placed_ctxOf`, under `LinkGaps`), `Mx.Ok`
(`UnitsOk`: `SlotsNodup`, `TermInv.edges`, the entry blocks and distinct
parameters) and `EmitGaps`, so that `emitCorrect_of_gaps` gives
`EmitCorrectStatement` from `LinkGaps` and `EmitGaps` alone.
`EntryCont` follows from the body positions (`entryCont_of_body`), the
calls from `simAt_call_body` and `simAt_callInd_body`, the call in from
`emitSim_callIn`, its fault from `emitSim_pfault`.

`RetNotExt` is the second half of `Open.ForeignRet` (`retNotExt`), and
`GuardBig` is `Open.Boundary.guard` of the loaded image (`guardBig_of`).
Derived too (lane E5):

* `TermInv.frame` (`termFrame_of`): `Match`'s `FrameOK` puts the frame in
  the stack, which the machine has mapped (`MemShape`, so the field now
  takes it) and which holds no read-only byte (`X64.Loaded.readOnly`,
  `stackRW_of_loaded`);
* `CallPlaced.direct` and `.indirect` from the functions' labels
  (`callDirect_of`, `callIndirect_of`, `Proof/Emit/LinkFacts.lean`),
  `CallPlaced.guardRW` from `X64.Loaded.readOnly` (`guardRW_of`);
* `ExtIntercepted.extInj` from `Open.Boundary.extInj`;
* from emission's checks (`unitChecks`, `Proof/Emit/EmitChecks.lean`):
  `CallPlaced.noUndefInternal`, `EntryIface.retW` and at most six
  parameters (`ParamsFit`);
* `StoreWritable` (`storeWritable_of`, lane E6): no read-only byte of the
  image is `Mx.writable` for live allocations holding none (`HeapRO`,
  part of `OInv`): the stack by the loader, our modifiable objects by the
  link (`link_writable_not_readOnly`: the `.rodata` hull by
  `Link.LinkError.readOnlyObject`, the kept `PT_GNU_RELRO` ranges by
  `Link.Linked.relroKept`), the allocations because
  `Open.Ops.alloc` allocates no read-only byte;
* `ShapeStep` (`shapeStep_of`, `Proof/Emit/ShapeStep.lean`, lane E6):
  Kraken's step keeps the mapped bytes (`X64.keeps_step`), the
  environment's unlisted changes keep the guard, the stack and the last
  byte (none is private), its operations write only mapped bytes and
  allocate no read-only byte.

What `EmitGaps` still assumes, none of it derivable from the premises
of `EmitCorrectStatement`:

* `ExtIntercepted.direct`, `ExtDecl` and `EntryIface.entry` (the
  interface `F` against the units' functions and calls): `F` is any
  interface in `EmitCorrectStatement`, so these need a premise relating
  `F` to `ms` (`IfaceMx`, with `F := ifaceOf .x86_64_linux units`; derived in
  `Proof/Emit/IfaceFacts.lean`). `ExtIntercepted.indirect` follows from `ExtDecl`
  (`extIndirect_of`, lane E6): an indirect call's widths are its
  pointer type's, and `Mx.callIndExt` now asks them to fit the
  declarations (`Mx.declFits`; undefined otherwise, C17 6.5.2.2p9 with
  6.2.7p2, which the C semantics has through `ExtDefOK`, see
  `ExtIntercepted`);
-/

set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

/-! ## What `Mx.Ok` gives -/

/-- Every unit of the context is well formed (`Mx.Unit.Ok`). -/
def UnitsOk (E : ECtx) : Prop := ∀ un ∈ E.P, un.Ok

theorem UnitsOk.func {E : ECtx} (hOk : UnitsOk E) {u : Nat} {un : Mx.Unit} {f : Mx.Func}
    (hu : E.P[u]? = some un) (hf : f ∈ un.funcs) : f.Ok :=
  (hOk un (List.mem_of_getElem? hu)).funcs f hf

/-- **`SlotsNodup` from `Mx.Ok`.** -/
theorem slotsNodup_of_ok {E : ECtx} (hOk : UnitsOk E) : SlotsNodup E :=
  fun _ _ _ hu hf => (hOk.func hu hf).slots

/-- **The edges of `TermInv` from `Mx.Ok`.** -/
theorem termEdges_of_ok {E : ECtx} (hOk : UnitsOk E) :
    ∀ (u : Nat) (un : Mx.Unit) (f : Mx.Func) (l : IR.Label) (b : Mx.Block) (e : Mx.Edge),
      E.P[u]? = some un → f ∈ un.funcs → f.block l = some b → e ∈ b.term.edges →
      ∃ b', f.block e.target = some b' ∧ b'.params.length = e.args.length ∧ b'.params.Nodup := by
  intro u un f l b e hu hf hb he
  have hok := hOk.func hu hf
  have hm := block_mem hb
  have hedge := hok.edges _ hm e he
  unfold Mx.Func.edgeOk at hedge
  cases hb' : f.block e.target with
  | none => rw [hb'] at hedge; cases hedge
  | some b' =>
    rw [hb'] at hedge
    exact ⟨b', rfl, by simpa using hedge, hok.blockParams _ (block_mem hb')⟩

/-- **The calls at body positions** (`call`, `callInd`: the argument
moves, the push, the callee's entry or the boundary's call out). -/
def CallBodySim (E : ECtx) : Prop :=
  ∀ s ctl h a i is term stk m l b k, ((∃ f args ret, i = .call f args ret) ∨ ∃ g args ret, i = .callInd g args ret) →
    a.fn.block l = some b → b.body.drop k = i :: is → term = b.term → a.heap = h → s.data.df = false →
    MemAgree E h (fun x => a.reserved x || Mx.stkReserved stk x) s.data.dmem m →
    OInv E.I (.run s ctl h) → BodyAt E s a l k stk ctl → SimAtI E (.run s ctl h) (.run a (i :: is) term stk m)

/-- **Every body position simulates** (`BodySim`): the instructions
(`simAt_instr_bodyM`), the calls, and the terminators. -/
theorem bodySim_of {E : ECtx} (hP : Placed E) (hI : TermInv E) (hT : TrampPlaced E) (hN : SlotsNodup E)
    (hSW : StoreWritable E) (hRX : RetNotExt E) (hC : CallBodySim E) : BodySim E := by
  intro s ctl h a code term stk m l b k hb hcode hterm hk hhp hdf hMA hi hbody
  subst hcode hterm
  cases hd : b.body.drop k with
  | nil =>
    have hkl := drop_eq_nil_len hd hk
    subst hkl
    cases ht : b.term with
    | jmp e => exact (simAt_jmp_body hP hI hhp hdf hMA hb ht hbody hi.1).toI
    | br w cc x y t f => exact (simAt_br_body hP hI hT hhp hdf hMA hb ht hbody hi.1).toI
    | ret v => exact (simAt_ret_body hP hRX hhp hdf hMA hi hb ht hbody).toI
    | trap => exact (simAt_trap_body hP hb ht hbody).toI
  | cons i is =>
    by_cases hcall : (∃ f args ret, i = .call f args ret) ∨ ∃ g args ret, i = .callInd g args ret
    · exact hC s ctl h a i is _ stk m l b k hcall hb hd rfl hhp hdf hMA hi hbody
    · refine (simAt_instr_bodyM hP hN hSW (fun f args ret he => hcall (.inl ⟨f, args, ret, he⟩))
        (fun g args ret he => hcall (.inr ⟨g, args, ret, he⟩)) hhp hdf hMA hb hd rfl hbody hi.2).toI

/-- **`CallBodySim` from the calls' lemmas** (`simAt_call_body`,
`simAt_callInd_body`). -/
theorem callBodySim_of {E : ECtx} (hP : Placed E) (hC : CallPlaced E) (hX : ExtIntercepted E)
    (hRX : RetNotExt E) (hN : SlotsNodup E) (hGB : GuardBig E) : CallBodySim E := by
  intro s ctl h a i is term stk m l b k hcall hb hd hterm hhp hdf hMA hi hbody
  rcases hcall with ⟨f, args, ret, rfl⟩ | ⟨g, args, ret, rfl⟩
  · exact (simAt_call_body hP hC hX hRX hN hGB hi hhp hdf hMA hb hd hterm hbody).toI
  · exact (simAt_callInd_body hP hC hX hRX hN hGB hi hhp hdf hMA hb hd hterm hbody).toI

/-- **What `Emit.correct` still assumes** (see the module documentation). -/
structure EmitHyps (E : ECtx) : Prop where
  term : TermInv E
  tramp : TrampPlaced E
  slots : SlotsNodup E
  store : StoreWritable E
  retNotExt : RetNotExt E
  callBody : CallBodySim E
  paramsFit : ParamsFit E
  envAgree : EnvAgree E
  entryIface : EntryIface E
  guardBig : GuardBig E
  shape : ShapeStep E.I

theorem EmitHyps.entryCont {E : ECtx} (hP : Placed E) (H : EmitHyps E) : EntryCont E :=
  entryCont_of_body hP H.term H.paramsFit H.shape
    (bodySim_of hP H.term H.tramp H.slots H.store H.retNotExt H.callBody)

/-- **Any position** of a body: `BodySim` there, `EntryCont` at an entry
or after a call. -/
theorem simAt_match {E : ECtx} (hP : Placed E) (H : EmitHyps E) :
    ∀ s ctl h a code term stk m, OInv E.I (.run s ctl h) → Match E (.run s ctl h) (.run a code term stk m) →
      SimAtI E (.run s ctl h) (.run a code term stk m) := by
  intro s ctl h a code term stk m hi hm
  obtain ⟨hhp, hdf, hMA, l, b, k, hb, hcode, hterm, hk, hpos⟩ := hm
  rcases hpos with hbody | hec
  · exact bodySim_of hP H.term H.tramp H.slots H.store H.retNotExt H.callBody
      s ctl h a code term stk m l b k hb hcode hterm hk hhp hdf hMA hi hbody
  · exact H.entryCont hP s ctl h a code term stk m l b k hb hterm hcode hk hhp hdf hMA hi hec

/-- `WaitFrames` from `GuardBig` (the guard lies below the stack). -/
theorem EmitHyps.waitFrames {E : ECtx} (H : EmitHyps E) : WaitFrames E :=
  Emit.waitFrames (by have := H.guardBig; unfold GuardBig at this; omega)

/-- **The obligations from the hypotheses.** -/

theorem emitSim_of_hyps {E : ECtx} (hP : Placed E) (H : EmitHyps E) : EmitSim E where
  instr := fun s ctl h a i is term stk m _ _ => simAt_match hP H s ctl h a _ term stk m
  call := fun s ctl h a f args ret is term stk m => simAt_match hP H s ctl h a _ term stk m
  callInd := fun s ctl h a g args ret is term stk m => simAt_match hP H s ctl h a _ term stk m
  jmp := fun s ctl h a e stk m => simAt_match hP H s ctl h a _ _ stk m
  br := fun s ctl h a w c x y e₁ e₂ stk m => simAt_match hP H s ctl h a _ _ stk m
  ret := fun s ctl h a v stk m => simAt_match hP H s ctl h a _ _ stk m
  trap := fun s ctl h a stk m => simAt_match hP H s ctl h a _ _ stk m
  extRet := emitSim_extRet hP.valid H.slots H.envAgree H.waitFrames
  envStep := emitSim_envStep hP.valid H.slots H.envAgree H.waitFrames
  envEnd := emitSim_envEnd H.envAgree H.waitFrames
  callIn := emitSim_callIn hP H.slots H.envAgree H.waitFrames H.shape H.entryIface
  pfault := emitSim_pfault hP H.guardBig
  shape := H.shape

/-- **`Emit.correct` from the hypotheses**: a placement of every link of
emitted units meeting `Placed` and `EmitHyps`. -/
theorem emitCorrect_of_hyps
    (h : ∀ (os : List Opts) (ms : List Mx.Unit) (al : Mx.Func → Assignment) (objs : List Obj)
      (bases : List (List Nat)) (foreign : List Link.Component) (envRet : _root_.Label) (L : Link.Linked)
      (st : Link.Linked.Stack) (F : Open.Iface) (s₀ : MachineState),
      (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs → (∀ m ∈ ms, m.Ok) →
      (∀ m ∈ ms, ∀ f ∈ m.funcs, (al f).Valid f) →
      os.length = ms.length → bases.length = objs.length →
      (∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length) →
      (∀ c ∈ foreign, c.foreign = true) →
      Link.link ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet = .ok L →
      Open.LinkLoaded L st F s₀ → IfaceMx os ms F →
      ∃ pl, Placed (ctxOf os ms al objs L st F pl) ∧ EmitHyps (ctxOf os ms al objs L st F pl)) :
    EmitCorrectStatement :=
  correct_of_sims writeWZext fun _ os ms al objs bases foreign envRet L st F s₀ he hok hv hl hb hbs hf hL hld hif =>
    let ⟨pl, hP, H⟩ := h os ms al objs bases foreign envRet L st F s₀ he hok hv hl hb hbs hf hL hld hif
    ⟨pl, emitSim_of_hyps hP H⟩

/-! ## The units' foreign functions -/

/-- **The units' declared foreign functions are the boundary's**: a
function a unit declares with external linkage, at most six parameters
and no unit defines is a foreign function of the interface, at its
declared widths. `un.decls` are the declarations `un` uses (lowering
keeps those of `C.usedSyms`, as `C.unitSyms`): an unused declaration has
no block in the C semantics, so no pointer to it is ever called. One
fact of the interface `F` against the units, which
`ExtIntercepted.indirect` follows from (`extIndirect_of`); `F :=
ifaceOf .x86_64_linux units` gives it (`Open.extOf`, filtered likewise, and to at most
six arguments; the call's own bound is `callArgsOk`). -/
def ExtDecl (E : ECtx) : Prop :=
  ∀ (u : Nat) (un : Mx.Unit) (d : Lc.FuncDecl), E.P[u]? = some un → d ∈ un.decls → d.name.internal = false →
    Mx.findDef E.P ⟨none, d.name.name⟩ = none → d.sig.params.length ≤ 6 →
    E.I.ext d.name.name = some ⟨d.sig.params.map (fun t => .int (Mx.width t).n), d.sig.ret.map (fun t => .int (Mx.width t).n)⟩

theorem findDef_none {P : List Mx.Unit} {s : C.Sym} (h : Mx.findDef P s = none) :
    ∀ (u : Nat) (un : Mx.Unit) (f : Mx.Func), P[u]? = some un → f ∈ un.funcs → Cfg.symOfRef u f.name ≠ s := by
  intro u un f hu hf heq
  have hmem : (u, f) ∈ Mx.funcsOf P := by
    simp only [Mx.funcsOf, List.mem_flatMap, List.mem_map]
    exact ⟨(un, u), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hu), f, hf, rfl⟩
  have := List.find?_eq_none.mp h _ hmem
  simp [heq] at this

/-- The function symbol at an address is declared by a unit when no unit
defines it. -/
theorem decl_of_symAt {P : List Mx.Unit} {FL : Bridge.FlatLayout} {x : Nat} {sym : C.Sym}
    (hsym : Mx.symAt P FL x = some sym) (hfd : Mx.findDef P sym = none) :
    FL.symAddr sym = some x ∧ ∃ (u : Nat) (un : Mx.Unit) (d : Lc.FuncDecl), P[u]? = some un ∧ d ∈ un.decls ∧
      Cfg.symOfRef u d.name = sym := by
  unfold Mx.symAt at hsym
  rw [Option.map_eq_some_iff] at hsym
  obtain ⟨⟨s', n⟩, hfind, rfl⟩ := hsym
  have hp := List.find?_some hfind
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨hfs, hadr⟩ := hp
  refine ⟨hadr, ?_⟩
  unfold Mx.isFuncSym at hfs
  simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hfs
  obtain ⟨⟨un, u⟩, hz, hd | hf⟩ := hfs
  · obtain ⟨d, hd, he⟩ := hd
    exact ⟨u, un, d, by simpa using List.mem_zipIdx_iff_getElem?.mp hz, hd, he⟩
  · obtain ⟨f, hf, he⟩ := hf
    exact absurd he (findDef_none hfd u un f (by simpa using List.mem_zipIdx_iff_getElem?.mp hz) hf)

/-- **`ExtIntercepted.indirect` from `ExtDecl`**, where the layout's
external symbols are at their labels (`hAddr`) and an indirect call
passes at most six arguments (`hArgs`, `callArgsOk`). -/
theorem extIndirect_of {E : ECtx} (hD : ExtDecl E)
    (hAddr : ∀ (n : String) (x : BitVec 64), E.FL.symAddr ⟨none, n⟩ = some x.toNat →
      E.I.base.addr n = some (Int64.ofBitVec x))
    (hArgs : ∀ u g args ret, CallIn E u (.callInd g args ret) → args.length ≤ Backend.X64.argRegs.length) :
    ∀ u g args ret (x : BitVec 64) sym, CallIn E u (.callInd g args ret) →
      Mx.symAt E.P E.FL x.toNat = some sym → Mx.findDef E.P sym = none → sym.unit = none →
      Mx.declFits E.P sym.name args ret = true →
      ∃ r, E.I.ext sym.name = some ⟨args.map (fun a => .int a.w.n), r.map .int⟩ ∧ (∀ p ∈ ret, r = some p.1.n) ∧
        args.length ≤ 6 ∧ E.I.base.addr sym.name = some (Int64.ofBitVec x) := by
  intro u g args ret x sym hc hsym hfd hun hfits
  have hal : args.length ≤ 6 := hArgs u g args ret hc
  obtain ⟨hadr, u', un, d, hu, hd, hs⟩ := decl_of_symAt hsym hfd
  obtain ⟨un0, nm⟩ := sym
  simp only at hun; subst hun
  obtain ⟨dn, di⟩ := d.name
  have hdn : d.name = { name := nm, internal := false } := by
    revert hs; unfold Cfg.symOfRef; obtain ⟨⟨dn, di⟩, _⟩ := d; cases di <;> simp
  have hnm : d.name.name = nm := by rw [hdn]
  have hint : d.name.internal = false := by rw [hdn]
  -- the declaration's widths are the call's
  unfold Mx.declFits at hfits
  simp only [List.all_eq_true] at hfits
  have hd' := hfits un (List.mem_of_getElem? hu) d hd
  simp only [hdn, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hd'
  obtain ⟨hps, hrs⟩ := hd'
  have hlen : d.sig.params.length ≤ 6 := by
    have := congrArg List.length hps; simp at this; omega
  have hext := hD u' un d hu hd hint (by rw [hnm]; exact hfd) hlen
  rw [hnm] at hext
  refine ⟨d.sig.ret.map fun t => (Mx.width t).n, ?_, fun p hp => ?_, hal, hAddr nm x hadr⟩
  · rw [hext]
    have := congrArg (List.map Open.AbiSlot.int) hps
    simp only [List.map_map, Function.comp_def] at this
    simp only [Option.map_map, Function.comp_def, this]
  rw [Option.mem_def] at hp; subst hp
  simpa using hrs

/-! ## From the link -/

/-- **What `Emit.correct` assumes beyond the link's placement**
(`placed_ctxOf`) and `Mx.Ok`. -/
structure EmitGaps (E : ECtx) : Prop where
  /-- `ExtIntercepted.direct`: a direct call of a function no unit
  defines is a call of the interface's foreign function, at the call's
  widths. -/
  extDirect : ∀ u f args ret, CallIn E u (.call f args ret) → f.internal = false → Mx.findDirect E.P u f = none →
    E.I.ext f.name = some ⟨args.map (fun a => .int a.w.n), ret.map (fun p => .int p.1.n)⟩ ∧ args.length ≤ 6 ∧
      ∃ pc, E.I.base.addr f.name = some pc
  /-- The units' declared foreign functions are the interface's, at their
  declared widths (`ExtDecl`); `ExtIntercepted.indirect` follows
  (`extIndirect_of`). -/
  extDecl : ExtDecl E
  /-- `EntryIface.entry`: the open image's entries are the units'
  functions, by name. -/
  entry : ∀ e ∈ E.I.entries, ∃ (u : Nat) (un : Mx.Unit) (fn : Mx.Func), (∀ pc, E.I.base.addr e.label = some pc → Mx.findByAddr E.P E.FL pc.toBitVec.toNat = some (u, fn)) ∧
    E.P[u]? = some un ∧ fn ∈ un.funcs ∧ E.I.base.addr e.label = some (E.addr (E.pl.entry u (un.funcs.idxOf fn))) ∧
    e.sig.args = fn.params.map (fun p => .int p.1.n) ∧ e.sig.ret = fn.sig.ret.map (fun t => .int (Mx.width t).n)

/-- **`RetNotExt`** is the second half of `Open.ForeignRet`: the
environment's return addresses are no foreign function's (lane G3). -/
theorem retNotExt (E : ECtx) : RetNotExt E := fun _ hra g sig hg => hra.2 g sig hg

/-- **`GuardBig`** of a context whose image has the boundary's guard of
at least a page (`Open.Boundary.guard`). -/
theorem guardBig_of {E : ECtx} (hb : Open.Boundary E.I) : GuardBig E := hb.guard

/-- **`CallPlaced.guardRW`** of a loaded image: its read-only data lies
outside the guard and the stack (`X64.Loaded.readOnly`). -/
theorem guardRW_of {I : X64.Image} {s₀ : MachineState} (hld : X64.Loaded I s₀) :
    ∀ x, I.guardLo ≤ x → x < I.stackLo → ¬ I.ReadOnlyAt x := by
  rintro x h1 h2 ⟨r, hr, hr1, hr2⟩
  have := hld.readOnly r hr
  have := hld.order
  omega

/-- A matched running activation is of a function of its unit, with
emission's frame, in the stack (`FrameOK`, from `Rest`). -/
theorem match_frameOK {E : ECtx} {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap} {a : Mx.Act}
    {code : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem}
    (hm : Match E (.run s ctl h) (.run a code term stk m)) : FrameOK E a := by
  obtain ⟨-, -, -, l, b, k, -, -, -, -, hpos⟩ := hm
  rcases hpos with hb | he | hc
  · exact hb.2.2.2.frameOK
  · exact he.2.2.2.2.2.2.frameOK
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hr⟩ := hc
    exact hr.frameOK

/-- **`TermInv.frame`**: a matched running activation's frame lies in the
stack (`FrameOK`), which the machine has mapped (`MemShape`) and which
holds no read-only byte. -/
theorem termFrame_of {E : ECtx} (hRO : ∀ x, E.I.base.stackLo ≤ x → x < E.I.base.top → ¬ E.I.base.ReadOnlyAt x) :
    ∀ (s : MachineState) (ctl : List Open.Ctl) (h : Open.Heap) (a : Mx.Act) (code : List Mx.Instr)
      (term : Mx.Term) (stk : List Mx.Frame) (m : Mx.FMem),
      Match E (.run s ctl h) (.run a code term stk m) → MemShape E.I s.data.dmem →
      (s.data.regs.get64 .rsp).toNat = a.sp → FrameOk E.I.base s.data (fctx E a).fr ∧ a.frame.size ≤ a.base := by
  intro s ctl h a code term stk m hm hms hsp
  obtain ⟨-, hfr, -, h1, h2, h3, h4⟩ := match_frameOK hm
  have hsz : (fctx E a).fr.size = a.frame.size := by rw [hfr]; rfl
  have hspd : a.sp = a.base - a.frame.size := rfl
  refine ⟨⟨by omega, fun x hx1 hx2 => ⟨hms.2.1 x (by omega) (by omega), hRO x (by omega) (by omega)⟩⟩, h2⟩

/-- **`EmitHyps` from the link's placement, `Mx.Ok` and `EmitGaps`.** -/
theorem emitHyps_of {E : ECtx} (hP : Placed E) (hOk : UnitsOk E) (hL : LabelsPlaced E) (hT : TrampPlaced E)
    (hF : FramesPlaced E) (hEA : EnvAgree E) (hlo : E.FL.stackLo = E.I.base.stackLo) (hGB : GuardBig E)
    (hRW : ∀ x, E.I.base.guardLo ≤ x → x < E.I.base.stackLo → ¬ E.I.base.ReadOnlyAt x)
    (hRO : ∀ x, E.I.base.stackLo ≤ x → x < E.I.base.top → ¬ E.I.base.ReadOnlyAt x)
    (hB : Open.Boundary E.I) (hFL : FuncLabels E)
    (hAddr : ∀ (n : String) (x : BitVec 64), E.FL.symAddr ⟨none, n⟩ = some x.toNat →
      E.I.base.addr n = some (Int64.ofBitVec x))
    (hArgs : ∀ u g args ret, CallIn E u (.callInd g args ret) → args.length ≤ Backend.X64.argRegs.length)
    (hCI : ∀ (x : BitVec 64) sym u' fn, Mx.symAt E.P E.FL x.toNat = some sym →
      Mx.findDef E.P sym = some (u', fn) →
      ∃ un, E.P[u']? = some un ∧ fn ∈ un.funcs ∧ Int64.ofBitVec x = E.addr (E.pl.entry u' (un.funcs.idxOf fn)))
    (hNU : ∀ u f args ret, CallIn E u (.call f args ret) → Mx.findDirect E.P u f = none → f.internal = false)
    (hRet : ∀ (u : Nat) (un : Mx.Unit) (fn : Mx.Func), E.P[u]? = some un → fn ∈ un.funcs →
      ∀ (l : IR.Label) (b : Mx.Block) (w' : Bits) (r : Mx.VReg), fn.block l = some b →
      b.term = .ret (some (w', r)) → fn.sig.ret.map (fun t => (Mx.width t).n) = some w'.n)
    (hPL : ∀ (u : Nat) (un : Mx.Unit) (f : Mx.Func), E.P[u]? = some un → f ∈ un.funcs →
      f.params.length ≤ Backend.X64.argRegs.length)
    (hSW : StoreWritable E) (hSh : ShapeStep E.I) (G : EmitGaps E) :
    EmitHyps E where
  term := ⟨termEdges_of_ok hOk, hL, termFrame_of hRO⟩
  tramp := hT
  slots := slotsNodup_of_ok hOk
  store := hSW
  retNotExt := retNotExt E
  callBody := callBodySim_of hP
    { direct := callDirect_of hFL, indirect := hCI, noUndefInternal := hNU
      frame := fun u un fn hu hf => hF u un _ fn hu (getElem?_idxOf hf)
      entry := fun u un fn hu hf => let ⟨b, hb, _⟩ := (hOk.func hu hf).entry; ⟨b, hb⟩
      paramsNodup := fun u un fn hu hf => (hOk.func hu hf).params
      stackLo := hlo, guardRW := hRW }
    ⟨G.extDirect, extIndirect_of G.extDecl hAddr hArgs, hB.extInj, hB.arity⟩ (retNotExt E) (slotsNodup_of_ok hOk) hGB
  paramsFit := fun u un f hu hf => ⟨(hOk.func hu hf).params, hPL u un f hu hf⟩
  envAgree := hEA
  entryIface :=
    { entry := G.entry
      frame := fun u un fn hu hf => hF u un _ fn hu (getElem?_idxOf hf)
      entryBlock := fun u un fn hu hf => let ⟨b, hb, _⟩ := (hOk.func hu hf).entry; ⟨b, hb⟩
      paramsNodup := fun u un fn hu hf => (hOk.func hu hf).params
      retW := hRet }
  guardBig := hGB
  shape := hSh

/-- The layout puts an external symbol at its label's address. -/
theorem extAddr_ctxOf (os : List Opts) (ms : List Mx.Unit) (al : Mx.Func → Assignment) (objs : List Obj) (L : Link.Linked)
    (st : Link.Linked.Stack) (F : Open.Iface) (pl : Placement) :
    ∀ (n : String) (x : BitVec 64), (ctxOf os ms al objs L st F pl).FL.symAddr ⟨none, n⟩ = some x.toNat →
      (ctxOf os ms al objs L st F pl).I.base.addr n = some (Int64.ofBitVec x) := by
  intro n x h
  simp only [ctxOf, Emit.layout, Emit.symName, Option.bind_some, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, hax⟩ := h
  show (L.toImage st).exe.labels.label? n = _
  rw [show (L.toImage st).exe = L.exe from rfl, Link.Linked.addr_eq, ha]
  congr 1
  apply Int64.toBitVec_inj.mp
  exact BitVec.eq_of_toNat_eq (by simpa using hax)

/-- **`Emit.correct` from the link's gaps** (`LinkGaps`) and `EmitGaps`,
for every placement meeting `Placed`. -/
theorem emitCorrect_of_gaps
    (h : ∀ (os : List Opts) (ms : List Mx.Unit) (al : Mx.Func → Assignment) (objs : List Obj)
      (bases : List (List Nat)) (foreign : List Link.Component) (envRet : _root_.Label) (L : Link.Linked)
      (st : Link.Linked.Stack) (F : Open.Iface) (s₀ : MachineState),
      (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs → (∀ m ∈ ms, m.Ok) →
      (∀ m ∈ ms, ∀ f ∈ m.funcs, (al f).Valid f) →
      os.length = ms.length → bases.length = objs.length →
      (∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length) →
      (∀ c ∈ foreign, c.foreign = true) →
      Link.link ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet = .ok L →
      Open.LinkLoaded L st F s₀ → IfaceMx os ms F →
      LinkGaps os ms objs bases L st F ∧ ∀ pl, Placed (ctxOf os ms al objs L st F pl) → EmitGaps (ctxOf os ms al objs L st F pl)) :
    EmitCorrectStatement :=
  emitCorrect_of_hyps fun os ms al objs bases foreign envRet L st F s₀ he hok hv hl hb hbs hf hL hld hif =>
    let ⟨hLG, hG⟩ := h os ms al objs bases foreign envRet L st F s₀ he hok hv hl hb hbs hf hL hld hif
    let ⟨pl, hP, hLP, hT, hFP, hFL, hEA⟩ :=
      placed_ctxOf he hok hl hb hf hL hld hLG (basesCover_of hbs) (piecesPlaceable_of he hl hf hL hld.link.wf)
        (funcLabelsDistinct_of he hl hb hL hld.link.wf (basesCover_of hbs)) hv
    ⟨pl, hP, emitHyps_of hP hok hLP hT hFP hEA rfl (guardBig_of hld.boundary)
      (guardRW_of hld.link.loaded) (stackRW_of_loaded hld.link.loaded) hld.boundary hFL (extAddr_ctxOf os ms al objs L st F pl)
      (callIndArgs_of he hl)
      (callIndirect_of he hl hFL) (noUndefInternal_of he hl)
      (retW_of he hl) (paramsLe_of he hl) (storeWritable_of he hl hb hL hld.link.loaded)
      (shapeStep_of hld.link.loaded.order) (hG pl hP)⟩

end VerifiedCC.Proof.Emit
