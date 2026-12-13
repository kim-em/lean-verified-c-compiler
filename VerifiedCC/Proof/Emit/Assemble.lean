/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimEnv
import VerifiedCC.Proof.Emit.PlacedLink

/-!
# Assembling `Emit.correct`

The obligations proved so far (`simAt_instr_bodyM`, `simAt_jmp_body`,
`simAt_br_body`, `simAt_ret_body`, `emitSim_extRet`), together with what is not yet proved,
stated as the fields of `EmitHyps`, give `EmitSim` (`emitSim_of_hyps`),
and so `EmitCorrectStatement` (`emitCorrect_of_hyps`).

What `EmitHyps` still assumes:

* invariants of the link and of `Mx.Ok` (`TermInv`, `TrampPlaced`,
  `SlotsNodup`), and of the relation (`RetMapped`);
* `StoreWritable` (foreign read-only data, lane D2's change (1)) and
  `RetNotExt` (an overlap of `Open`'s `retOut` and `extCall`);
* the code at the positions after a call in or a call (`EntryCont`: the
  prologue, the result's store), before an instruction or a terminator;
* `EnvAgree` (the layout's private bytes contain the open process's,
  `Proof/Emit/EnvMirror.lean`) and `WaitFrames` (a waiting source's
  reserved bytes lie above the free stack and are mapped: `Match` is to
  carry it);
* the `call`, `callInd` and `callIn` fields.
-/

set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

/-- A source state whose match is after a call in (`EntryAt`) or a call
(`ContAt`) simulates: the code there (the prologue, the result's store)
runs to the body position. -/
def EntryCont (E : ECtx) : Prop :=
  ∀ s ctl h a code term stk m l b k, a.fn.block l = some b → term = b.term → code = b.body.drop k →
    k ≤ b.body.length → a.heap = h → s.data.df = false →
    MemAgree E h (fun x => a.reserved x || Mx.stkReserved stk x) s.data.dmem m →
    OInv E.I (.run s ctl h) → (EntryAt E s a l k stk ctl ∨ ContAt E s a l k stk ctl) →
    SimAtI E (.run s ctl h) (.run a code term stk m)

theorem EntryCont.term {E : ECtx} (h : EntryCont E) (t : Mx.Term) : EntryContSim E t :=
  fun s ctl hp a stk m l b k hb ht hd hk hhp hdf hMA hi hpos =>
    h s ctl hp a [] t stk m l b k hb ht.symm hd.symm hk hhp hdf hMA hi hpos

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

/-- **What `Emit.correct` still assumes** (see the module documentation). -/
structure EmitHyps (E : ECtx) : Prop where
  term : TermInv E
  tramp : TrampPlaced E
  slots : SlotsNodup E
  store : StoreWritable E
  retMapped : RetMapped E
  retNotExt : RetNotExt E
  entryCont : EntryCont E
  call : ∀ s ctl h a f args ret is term stk m,
    OInv E.I (.run s ctl h) → Match E (.run s ctl h) (.run a (.call f args ret :: is) term stk m) →
    SimAtI E (.run s ctl h) (.run a (.call f args ret :: is) term stk m)
  callInd : ∀ s ctl h a g args ret is term stk m,
    OInv E.I (.run s ctl h) → Match E (.run s ctl h) (.run a (.callInd g args ret :: is) term stk m) →
    SimAtI E (.run s ctl h) (.run a (.callInd g args ret :: is) term stk m)
  envAgree : EnvAgree E
  waitFrames : WaitFrames E
  callIn : ∀ s ctl h stk m sp hp f args ops t',
    OInv E.I (.wait s ctl h) → Match E (.wait s ctl h) (.wait stk m sp hp) →
    E.tgt.step (.wait s ctl h) (some (.callIn f args ops)) t' →
    ∃ s', Plus E.src (.wait stk m sp hp) [.callIn f args ops] s' ∧ Match E t' s'
  pfault : ∀ s ctl h, OInv E.I (.run s ctl h) → PFault E s ctl → SimAtI E (.run s ctl h) .fault
  shape : ShapeStep E.I

/-- **The `instr` field**: body positions, and `EntryCont`. -/
theorem emitSim_instr {E : ECtx} (hP : Placed E) (H : EmitHyps E) :
    ∀ s ctl h a i is term stk m, (∀ f args ret, i ≠ .call f args ret) →
    (∀ g args ret, i ≠ .callInd g args ret) →
    OInv E.I (.run s ctl h) → Match E (.run s ctl h) (.run a (i :: is) term stk m) →
    SimAtI E (.run s ctl h) (.run a (i :: is) term stk m) := by
  intro s ctl h a i is term stk m hc hci hi hm
  obtain ⟨hhp, hdf, hMA, l, b, k, hb, hcode, hterm, hk, hpos⟩ := hm
  rcases hpos with hbody | hec
  · exact (simAt_instr_bodyM hP H.slots H.store hc hci hhp hdf hMA hb hcode.symm hterm hbody).toI
  · exact H.entryCont s ctl h a _ term stk m l b k hb hterm hcode hk hhp hdf hMA hi hec

/-- **The obligations from the hypotheses.** -/
theorem emitSim_of_hyps {E : ECtx} (hP : Placed E) (H : EmitHyps E) : EmitSim E where
  instr := emitSim_instr hP H
  call := H.call
  callInd := H.callInd
  jmp := emitSim_jmp hP H.term fun e => H.entryCont.term _
  br := emitSim_br' hP H.term H.tramp fun _ _ _ _ _ _ => H.entryCont.term _
  ret := emitSim_ret hP H.retMapped H.retNotExt fun _ => H.entryCont.term _
  extRet := emitSim_extRet H.slots H.envAgree H.waitFrames
  envEnd := emitSim_envEnd H.envAgree H.waitFrames
  callIn := H.callIn
  pfault := H.pfault
  shape := H.shape

/-- **`Emit.correct` from the hypotheses**: a placement of every link of
emitted units meeting `Placed` and `EmitHyps`. -/
theorem emitCorrect_of_hyps
    (h : ∀ (os : List Opts) (ms : List Mx.Unit) (objs : List Obj) (bases : List (List Nat))
      (foreign : List Link.Component) (envRet : _root_.Label) (L : Link.Linked) (st : Link.Linked.Stack)
      (F : Open.Iface) (s₀ : MachineState),
      (os.zip ms).mapM (fun p => emit p.1 p.2 spillAll) = .ok objs → (∀ m ∈ ms, m.Ok) →
      os.length = ms.length → bases.length = objs.length → (∀ c ∈ foreign, c.foreign = true) →
      Link.link ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet = .ok L →
      Open.LinkLoaded L st F s₀ →
      ∃ pl, Placed (ctxOf os ms objs L st F pl) ∧ EmitHyps (ctxOf os ms objs L st F pl)) :
    EmitCorrectStatement :=
  correct_of_sims writeWZext fun _ os ms objs bases foreign envRet L st F s₀ he hok hl hb hf hL hld =>
    let ⟨pl, hP, H⟩ := h os ms objs bases foreign envRet L st F s₀ he hok hl hb hf hL hld
    ⟨pl, emitSim_of_hyps hP H⟩

end VerifiedCC.Proof.Emit
