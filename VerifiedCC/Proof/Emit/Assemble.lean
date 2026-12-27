/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimEnv
import VerifiedCC.Proof.Emit.SimCall
import VerifiedCC.Proof.Emit.SimEntry
import VerifiedCC.Proof.Emit.SimAtomHit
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

`GuardBig` is `Open.Boundary.guard` of the loaded image (`guardBig_of`).
Derived too (lane E5):

* `TermInv.frame` (`termFrame_of`): `Match`'s `FrameOK` puts the frame in
  the stack, which the machine has mapped (`MemShape`, so the field now
  takes it) and which holds no read-only byte (`X64.Loaded.readOnly`,
  `stackRW_of_loaded`);
* `CallPlaced.direct` and `.indirect` from the functions' labels
  (`callDirect_of`, `callIndirect_of`, `Proof/Emit/LinkFacts.lean`),
  `CallPlaced.guardRW` from `X64.Loaded.readOnly` (`guardRW_of`);
  likewise `EntryIface.entry` (`findByAddr_entry_of`) and
  `ExtIntercepted.addr` (`abiAddr_ctxOf`);
* from emission's checks (`unitChecks`, `Proof/Emit/EmitChecks.lean`):
  `CallPlaced.noUndefInternal` and parameters that fit, per bank (`regsFit`: `ParamsFit`,
  `EntryIface.regsFit`); a call's argument counts and widths
  (`callArgsOk`) are `Placed.callsOk`;
* `StoreWritable` (`storeWritable_of`, lane E6): no read-only byte of the
  image is `Mx.writable` for live allocations holding none (`HeapRO`,
  part of `OInv`): the stack by the loader, our modifiable objects by the
  link (`LinkOut.writable`: the `.rodata` hull by
  `Link.LinkError.readOnlyObject`, the kept `PT_GNU_RELRO` ranges by
  `Link.Linked.relroKept`), the allocations because
  `Open.Ops.alloc` allocates no read-only byte;
* `ShapeStep` (`shapeStep_of`, `Proof/Emit/ShapeStep.lean`, lane E6):
  Kraken's step keeps the mapped bytes (`X64.keeps_step`), the
  environment's unlisted changes keep the guard, the stack and the last
  byte (none is private), its operations write only mapped bytes and
  allocate no read-only byte.

What `EmitGaps` still assumes: the targets of the units' foreign calls
(`ExtIntercepted.direct` and `.indirect`) have an address outside our
code that is no return address of the environment's (`Open.ForeignRet`),
so that the open process calls out there.
-/

set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open scoped VerifiedCC.Backend.X64.Mx.FuncEq

variable {prof : VerifiedCC.Target.Link.Profile}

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
    a.fn.block l = some b → b.body.drop k = i :: is → term = b.term → HeapOK E a stk h → s.data.df = false →
    MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m →
    OInv E.I (.run s ctl h) → BodyAt E s a l k stk ctl → SimAtI E (.run s ctl h) (.run a (i :: is) term stk m)

/-- **Every body position simulates** (`BodySim`): the instructions
(`simAt_instr_bodyM`), the calls, and the terminators. -/
theorem bodySim_of {E : ECtx} (hP : Placed E) (hI : TermInv E) (hT : TrampPlaced E) (hN : SlotsNodup E)
    (hSW : StoreWritable E) (hlo : E.FL.stackLo = E.I.base.stackLo) (hflt : E.FL.prof.flt = .x86_64)
    (hC : CallBodySim E) : BodySim E := by
  intro s ctl h a code term stk m l b k hb hcode hterm hk hhp hdf hMA hi hbody
  subst hcode hterm
  cases hd : b.body.drop k with
  | nil =>
    have hkl := drop_eq_nil_len hd hk
    subst hkl
    cases ht : b.term with
    | jmp e => exact (simAt_jmp_body hP hI hhp hdf hMA hb ht hbody hi.1).toI
    | br w cc x y t f => exact (simAt_br_body hP hI hT hhp hdf hMA hb ht hbody hi.1).toI
    | ret v => exact (simAt_ret_body hP hlo hhp hdf hMA hi hb ht hbody).toI
    | trap => exact (simAt_trap_body hP hb ht hbody).toI
  | cons i is =>
    by_cases hcall : (∃ f args ret, i = .call f args ret) ∨ ∃ g args ret, i = .callInd g args ret
    · exact hC s ctl h a i is _ stk m l b k hcall hb hd rfl hhp hdf hMA hi hbody
    · refine (simAt_instr_bodyM hP hN hSW hflt (fun f args ret he => hcall (.inl ⟨f, args, ret, he⟩))
        (fun g args ret he => hcall (.inr ⟨g, args, ret, he⟩)) hhp hdf hMA hb hd rfl hbody hi.2).toI

/-- **`CallBodySim` from the calls' lemmas** (`simAt_call_body`,
`simAt_callInd_body`). -/
theorem callBodySim_of {E : ECtx} (hP : Placed E) (hC : CallPlaced E) (hX : ExtIntercepted E)
    (hN : SlotsNodup E) (hGB : GuardBig E) : CallBodySim E := by
  intro s ctl h a i is term stk m l b k hcall hb hd hterm hhp hdf hMA hi hbody
  rcases hcall with ⟨f, args, ret, rfl⟩ | ⟨g, args, ret, rfl⟩
  · exact simAt_call_body hP hC hX hN hGB hi hhp hdf hMA hb hd hterm hbody
  · exact simAt_callInd_body hP hC hX hN hGB hi hhp hdf hMA hb hd hterm hbody

/-- **What `Emit.correct` still assumes** (see the module documentation). -/
structure EmitHyps (E : ECtx) : Prop where
  term : TermInv E
  tramp : TrampPlaced E
  slots : SlotsNodup E
  store : StoreWritable E
  callBody : CallBodySim E
  paramsFit : ParamsFit E
  envAgree : EnvAgree E
  entryIface : EntryIface E
  guardBig : GuardBig E
  shape : ShapeStep E.I

theorem EmitHyps.entryCont {E : ECtx} (hP : Placed E) (H : EmitHyps E) : EntryCont E :=
  entryCont_of_body hP H.term H.paramsFit H.shape
    (bodySim_of hP H.term H.tramp H.slots H.store H.envAgree.stackLo H.envAgree.flt H.callBody)

/-- **Any position** of a body: `BodySim` there, `EntryCont` at an entry,
after a call or after a volatile load's access. -/
theorem simAt_match {E : ECtx} (hP : Placed E) (H : EmitHyps E) :
    ∀ s ctl h a code term stk m, OInv E.I (.run s ctl h) → Match E (.run s ctl h) (.run a code term stk m) →
      SimAtI E (.run s ctl h) (.run a code term stk m) := by
  intro s ctl h a code term stk m hi hm
  obtain ⟨hhp, hdf, hMA, l, b, k, hb, hcode, hterm, hk, hpos⟩ := hm
  rcases hpos with hbody | hec
  · exact bodySim_of hP H.term H.tramp H.slots H.store H.envAgree.stackLo H.envAgree.flt H.callBody
      s ctl h a code term stk m l b k hb hcode hterm hk hhp hdf hMA hi hbody
  · exact H.entryCont hP s ctl h a code term stk m l b k hb hterm hcode hk hhp hdf hMA hi hec

/-- The guard lies below the stack (`GuardBig`). -/
theorem EmitHyps.guardLo {E : ECtx} (H : EmitHyps E) : E.I.base.guardLo ≤ E.I.base.stackLo := by
  have := H.guardBig; unfold GuardBig at this; omega

/-- `WaitFrames` from `GuardBig` (`EmitHyps.guardLo`). -/
theorem EmitHyps.waitFrames {E : ECtx} (H : EmitHyps E) : WaitFrames E :=
  Emit.waitFrames H.guardLo

/-- **The obligations from the hypotheses.** -/

theorem emitSim_of_hyps {E : ECtx} (hP : Placed E) (H : EmitHyps E) : EmitSim E where
  instr := fun s ctl h a i is term stk m _ _ => simAt_match hP H s ctl h a _ term stk m
  call := fun s ctl h a f args ret is term stk m => simAt_match hP H s ctl h a _ term stk m
  callInd := fun s ctl h a g args ret is term stk m => simAt_match hP H s ctl h a _ term stk m
  jmp := fun s ctl h a e stk m => simAt_match hP H s ctl h a _ _ stk m
  br := fun s ctl h a w c x y e₁ e₂ stk m => simAt_match hP H s ctl h a _ _ stk m
  ret := fun s ctl h a v stk m => simAt_match hP H s ctl h a _ _ stk m
  trap := fun s ctl h a stk m => simAt_match hP H s ctl h a _ _ stk m
  extRet := emitSim_extRet hP H.slots H.envAgree H.waitFrames H.guardLo
  envStep := emitSim_envStep hP.valid H.slots H.envAgree H.waitFrames H.guardLo
  envEnd := emitSim_envEnd H.envAgree H.waitFrames H.guardLo
  callIn := emitSim_callIn hP H.slots H.envAgree H.waitFrames H.guardLo H.shape H.entryIface
  pfault := emitSim_pfault hP H.guardBig
  shape := H.shape

/-- **`Emit.correct` from the hypotheses**: a placement of every link of
emitted units meeting `Placed` and `EmitHyps`. -/
theorem emitCorrect_of_hyps
    (h : ∀ (prof : Link.Profile) (os : List Opts) (ms : List Mx.Unit) (al : Mx.Func → Assignment) (objs : List Obj)
      (bases : List (List Nat)) (foreign : List Link.Component) (L : Link.Linked)
      (st : Link.Linked.Stack) (F : Open.Iface) (s₀ : MachineState),
      (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs → (∀ m ∈ ms, m.Ok) →
      (∀ m ∈ ms, ∀ f ∈ m.funcs, (al f).Valid f) →
      os.length = ms.length → bases.length = objs.length →
      (∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length) →
      (∀ c ∈ foreign, c.foreign = true) →
      LinkOut ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) L →
      Open.LinkLoaded L st F s₀ prof → IfaceMx os ms F → CommEnv ms foreign F →
      (∀ x, st.stackLo ≤ x → x < st.top → (Emit.layout L objs st F).volB x = false) →
      ∃ pl, Placed (ctxOf os ms al objs L st F pl) ∧ EmitHyps (ctxOf os ms al objs L st F pl)) :
    EmitCorrectStatement :=
  correct_of_sims writeWZext fun _ prof os ms al objs bases foreign L st F s₀ he hok hv hl hb hbs hf hL hld hif hce hvo =>
    let ⟨pl, hP, H⟩ := h prof os ms al objs bases foreign L st F s₀ he hok hv hl hb hbs hf hL hld hif hce hvo
    ⟨pl, emitSim_of_hyps hP H⟩

/-! ## The units' foreign functions -/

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

/-! ## From the link -/

/-- **What `Emit.correct` assumes beyond the link's placement**
(`placed_ctxOf`) and `Mx.Ok`: the units' foreign calls leave our code
for an address that is no return address of the environment's. -/
structure EmitGaps (E : ECtx) : Prop where
  /-- `ExtIntercepted.direct`'s target. -/
  extDirect : ∀ u f args ret, CallIn E u (.call f args ret) → f.internal = false → Mx.findDirect E.P u f = none →
    ∃ pc, E.I.base.addr f.name = some pc ∧ ¬ Open.OurCode E.I pc ∧ ∀ ra, Open.ForeignRet E.I ra → pc.toBitVec ≠ ra
  /-- `ExtIntercepted.indirect`'s target: the address of a function
  symbol with outside linkage that no unit defines. -/
  extIndirect : ∀ (x : BitVec 64) sym, Mx.symAt E.P E.FL x.toNat = some sym → Mx.findDef E.P sym = none →
    sym.unit = none → ¬ Open.OurCode E.I (Int64.ofBitVec x) ∧ ∀ ra, Open.ForeignRet E.I ra → x ≠ ra

/-- **`ExtIntercepted`** from `EmitGaps`, where the layout's external
symbols are at their labels (`hAddr`). -/
theorem extIntercepted_of {E : ECtx} (G : EmitGaps E)
    (hAddr : ∀ (n : String) (x : BitVec 64), E.FL.symAddr ⟨none, n⟩ = some x.toNat →
      E.I.base.addr n = some (Int64.ofBitVec x))
    (hAbi : ∀ l pc, E.I.base.addr l = some pc → E.abiAddr l = some pc.toBitVec.toNat) : ExtIntercepted E where
  direct u f args ret hc hint hfd := G.extDirect u f args ret hc hint hfd
  indirect u g args ret x sym hc hsym hfd hun hfits := by
    obtain ⟨hadr, -⟩ := decl_of_symAt hsym hfd
    obtain ⟨un0, nm⟩ := sym
    simp only at hun; subst hun
    exact ⟨hAddr nm x hadr, G.extIndirect x _ hsym hfd rfl⟩
  addr := hAbi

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
  · exact he.1.2.2.2.2.2.2.2.2.frameOK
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
  have hspd : a.sp = a.base - a.frame.size := (match_frameOK hm).sp
  refine ⟨⟨by omega, fun x hx1 hx2 => ⟨hms.2.1 x (by omega) (by omega), hRO x (by omega) (by omega)⟩⟩, h2⟩

/-- A function of `Mx.Ok` has a class for each parameter. -/
theorem pfltLen_of {f : Mx.Func} (h : f.Ok) : f.pflt.length = f.params.length := by
  have := congrArg List.length h.sig
  simpa [Mx.Func.pflt] using this.symm

/-- **`EmitHyps` from the link's placement, `Mx.Ok` and `EmitGaps`.** -/
theorem emitHyps_of {E : ECtx} (hP : Placed E) (hOk : UnitsOk E) (hL : LabelsPlaced E) (hT : TrampPlaced E)
    (hF : FramesPlaced E) (hEA : EnvAgree E) (hlo : E.FL.stackLo = E.I.base.stackLo) (hGB : GuardBig E)
    (hRW : ∀ x, E.I.base.guardLo ≤ x → x < E.I.base.stackLo → ¬ E.I.base.ReadOnlyAt x)
    (hRO : ∀ x, E.I.base.stackLo ≤ x → x < E.I.base.top → ¬ E.I.base.ReadOnlyAt x)
    (hFL : FuncLabels E)
    (hAddr : ∀ (n : String) (x : BitVec 64), E.FL.symAddr ⟨none, n⟩ = some x.toNat →
      E.I.base.addr n = some (Int64.ofBitVec x))
    (hAbi : ∀ l pc, E.I.base.addr l = some pc → E.abiAddr l = some pc.toBitVec.toNat)
    (hEntry : ∀ (pc : Int64) (u : Nat) (fn : Mx.Func), Mx.findByAddr E.P E.FL pc.toBitVec.toNat = some (u, fn) →
      ∃ un, E.P[u]? = some un ∧ fn ∈ un.funcs ∧ pc = E.addr (E.pl.entry u (un.funcs.idxOf fn)))
    (hCI : ∀ (x : BitVec 64) sym u' fn, Mx.symAt E.P E.FL x.toNat = some sym →
      Mx.findDef E.P sym = some (u', fn) →
      ∃ un, E.P[u']? = some un ∧ fn ∈ un.funcs ∧ Int64.ofBitVec x = E.addr (E.pl.entry u' (un.funcs.idxOf fn)))
    (hNU : ∀ u f args ret, CallIn E u (.call f args ret) → Mx.findDirect E.P u f = none → f.internal = false)
    (hPL : ∀ (u : Nat) (un : Mx.Unit) (f : Mx.Func), E.P[u]? = some un → f ∈ un.funcs →
      regsFit f.pflt = true)
    (hVF : ∀ (u : Nat) (un : Mx.Unit) (f : Mx.Func), E.P[u]? = some un → f ∈ un.funcs →
      ∀ v, f.va = some v → v = IR.fvaFix 0 C.vaGpEnd 0 f.sig.params)
    (hSW : StoreWritable E) (hSh : ShapeStep E.I) (G : EmitGaps E) :
    EmitHyps E where
  term := ⟨termEdges_of_ok hOk, hL, termFrame_of hRO⟩
  tramp := hT
  slots := slotsNodup_of_ok hOk
  store := hSW
  callBody := callBodySim_of hP
    { direct := callDirect_of hFL, indirect := hCI, noUndefInternal := hNU
      frame := fun u un fn hu hf => hF u un _ fn hu (getElem?_idxOf hf)
      entry := fun u un fn hu hf => let ⟨b, hb, _⟩ := (hOk.func hu hf).entry; ⟨b, hb⟩
      paramsNodup := fun u un fn hu hf => (hOk.func hu hf).params
      stackLo := hlo, top := hEA.top, guardRW := hRW
      termInv := ⟨termEdges_of_ok hOk, hL, termFrame_of hRO⟩
      paramsFit := fun u un f hu hf => ⟨(hOk.func hu hf).params, hPL u un f hu hf, pfltLen_of (hOk.func hu hf)⟩
      vaFixed := hVF }
    (extIntercepted_of G hAddr hAbi) (slotsNodup_of_ok hOk) hGB
  paramsFit := fun u un f hu hf => ⟨(hOk.func hu hf).params, hPL u un f hu hf, pfltLen_of (hOk.func hu hf)⟩
  envAgree := hEA
  entryIface :=
    { entry := hEntry
      frame := fun u un fn hu hf => hF u un _ fn hu (getElem?_idxOf hf)
      entryBlock := fun u un fn hu hf => let ⟨b, hb, _⟩ := (hOk.func hu hf).entry; ⟨b, hb⟩
      paramsNodup := fun u un fn hu hf => (hOk.func hu hf).params
      regsFit := hPL
      sig := fun u un fn hu hf => (hOk.func hu hf).sig
      pfltLen := fun u un fn hu hf => pfltLen_of (hOk.func hu hf) }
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
    (h : ∀ (prof : Link.Profile) (os : List Opts) (ms : List Mx.Unit) (al : Mx.Func → Assignment) (objs : List Obj)
      (bases : List (List Nat)) (foreign : List Link.Component) (L : Link.Linked)
      (st : Link.Linked.Stack) (F : Open.Iface) (s₀ : MachineState),
      (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs → (∀ m ∈ ms, m.Ok) →
      (∀ m ∈ ms, ∀ f ∈ m.funcs, (al f).Valid f) →
      os.length = ms.length → bases.length = objs.length →
      (∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length) →
      (∀ c ∈ foreign, c.foreign = true) →
      LinkOut ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) L →
      Open.LinkLoaded L st F s₀ prof → IfaceMx os ms F → CommEnv ms foreign F →
      LinkGaps os ms objs bases L st F ∧ ∀ pl, Placed (ctxOf os ms al objs L st F pl) → EmitGaps (ctxOf os ms al objs L st F pl)) :
    EmitCorrectStatement :=
  emitCorrect_of_hyps fun prof os ms al objs bases foreign L st F s₀ he hok hv hl hb hbs hf hL hld hif hce hvo =>
    let ⟨hLG, hG⟩ := h prof os ms al objs bases foreign L st F s₀ he hok hv hl hb hbs hf hL hld hif hce
    let ⟨pl, hP, hLP, hT, hFP, hFL, hEA⟩ :=
      placed_ctxOf he hok hl hb hf hL hld hLG (basesCover_of hbs) (piecesPlaceable_of he hl hf hL hld.link.wf)
        (funcLabelsDistinct_of he hl hb hL hld.link.wf (basesCover_of hbs)) hv hvo
    ⟨pl, hP, emitHyps_of hP hok hLP hT hFP hEA rfl (guardBig_of hld.boundary)
      (have h := guardRW_of hld.link.loaded; h) (have h := stackRW_of_loaded hld.link.loaded; h) hFL (extAddr_ctxOf os ms al objs L st F pl)
      (abiAddr_ctxOf os ms objs L st F pl) (findByAddr_entry_of he hl hFL)
      (callIndirect_of he hl hFL) (noUndefInternal_of he hl)
      (regsFit_of he hl) (vaFixed_of_emit he hl) (storeWritable_of he hl hb hL hld.link.loaded)
      (shapeStep_of hld.link.loaded.order) (hG pl hP)⟩

end VerifiedCC.Proof.Emit
