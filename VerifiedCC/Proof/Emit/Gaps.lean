/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.IfaceFacts
import VerifiedCC.Proof.Emit.SymFields

/-!
# `Emit.correct`, assembled

`LinkGaps` of a link of emitted units (`linkGaps_of`: every byte of a
symbol of the units lies in the code, the stack or the bytes the open
process gives the units' objects, by the symbols' classification
`symClass_of`), `EmitGaps` of its context (`emitGaps_of`, from
`entry_of_iface`, `extDirect_of_iface` and `extDecl_of_iface`), and so
`EmitCorrectStatement` with no further premise (`emitCorrect`).
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64 VerifiedCC.Compile

section gaps

variable {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
  {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked} {st : Link.Linked.Stack}
  {F : Open.Iface} {s₀ : MachineState}

/-- A byte of a piece of ours is visible to the open process. -/
theorem visible_of_ours {p : Link.Piece} (hp : p ∈ L.pieces) (hpf : p.foreign = false) {x : Nat}
    (h1 : p.base ≤ x) (h2 : x < p.hi) : Open.InRanges (Open.image L st F).visible x :=
  ⟨(p.base, p.hi), List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hpf]⟩, rfl⟩),
    h1, h2⟩

/-- **`LinkGaps.symsCovered`**: our objects and functions lie in our
pieces, a declared foreign object in its symbol's extent (`declsFit`,
`objsFit`), a declared foreign function (one byte) in a foreign `.text`
piece, so in the code. -/
theorem symsCovered_of (he : (os.zip ms).mapM (fun p => emit p.1 p.2 spillAll) = .ok objs)
    (hl : os.length = ms.length) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet = .ok L) (hld : Open.LinkLoaded L st F s₀)
    (hI : IfaceMx os ms F) :
    ∀ (sym : C.Sym) (n b : Nat), (sym, n) ∈ Mx.symsOf ms → (Emit.layout L objs st).symAddr sym = some b →
      ∀ x, b ≤ x → x < b + n →
        ((L.toImage st).codeLo ≤ x ∧ x < (L.toImage st).codeHi) ∨ Open.InRanges (Open.image L st F).visible x ∨
          ((L.toImage st).guardLo ≤ x ∧ x < (L.toImage st).top) := by
  intro sym n b h hb' x hx1 hx2
  have hwf := hld.link.wf
  obtain ⟨b', hb'', hc⟩ := symClass_of (st := st) he hl hb hbs hf hL hld hI h
  rw [hb'] at hb''; cases hb''
  rcases hc with ⟨u, un, y, items, p, -, -, -, -, -, hrun, hpf, -, hsa⟩ |
      ⟨u, un, fn, p, -, -, -, rfl, hrun, hpf, -, hsa⟩ | ⟨al, hsu, hm, hsa⟩ | ⟨hsu, rfl, hm, hsa⟩
  · obtain ⟨hp, h3, h4⟩ := run_bounds hwf hrun hsa
    exact .inr (.inl (visible_of_ours hp hpf (by omega) (by omega)))
  · obtain ⟨hp, h3, h4⟩ := run_bounds hwf hrun hsa
    exact .inr (.inl (visible_of_ours hp hpf (by omega) (by omega)))
  · obtain ⟨-, a', ha', -, -, d, hd, hdn, hdf⟩ := declObj_placed hld.declsFit hm
    rw [hsa] at ha'; cases ha'
    have hle := objsFit_le hld.objsFit hm hd hdn hdf
    obtain ⟨pc, hpc, hpa⟩ := addrNat_some hsa
    refine .inr (.inl ⟨(pc.toBitVec.toNat, pc.toBitVec.toNat + d.size), List.mem_append_right _ ?_, by omega, by omega⟩)
    have hdc := declares_of_mem hm
    exact List.mem_filterMap.mpr ⟨d, hd, by simp [hdf, hdn, hdc, hpc]⟩
  · obtain ⟨q, hq, -, hqk, h3, h4⟩ := fun_bounds hld.declsFit hm hsa
    obtain ⟨h5, h6⟩ := text_hull hwf hq hqk
    exact .inl ⟨show (L.hull .text).1 ≤ x by omega, show x < (L.hull .text).2 by omega⟩

/-- **`LinkGaps`** of a link of emitted units. -/
theorem linkGaps_of (he : (os.zip ms).mapM (fun p => emit p.1 p.2 spillAll) = .ok objs)
    (hl : os.length = ms.length) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet = .ok L) (hld : Open.LinkLoaded L st F s₀)
    (hI : IfaceMx os ms F) : LinkGaps os ms objs bases L st F :=
  ⟨symsCovered_of he hl hb hbs hf hL hld hI⟩

/-- **`EmitGaps`** of a link's context, for a placement with the
functions at their labels (`FuncLabels`). -/
theorem emitGaps_of {pl : Placement} (he : (os.zip ms).mapM (fun p => emit p.1 p.2 spillAll) = .ok objs)
    (hl : os.length = ms.length) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.link (compsOf objs bases foreign) envRet = .ok L) (hld : Open.LinkLoaded L st F s₀)
    (hI : IfaceMx os ms F) (hFL : FuncLabels (ctxOf os ms objs L st F pl)) :
    EmitGaps (ctxOf os ms objs L st F pl) where
  extDirect := extDirect_of_iface he hl hld hI
  extDecl := extDecl_of_iface hI
  entry := entry_of_iface he hl hI hFL (findByAddr_of he hl hb hbs hf hL hld.link.wf)

end gaps

/-- **`Emit.correct`** (`EmitCorrectStatement`), with no premise beyond
the statement's. -/
theorem emitCorrect : EmitCorrectStatement :=
  emitCorrect_of_hyps fun os ms objs _ _ _ L st F _ he hok hl hb hbs hf hL hld hif =>
    let hLG := linkGaps_of he hl hb hbs hf hL hld hif
    let ⟨pl, hP, hLP, hT, hFP, hFL, hEA⟩ :=
      placed_ctxOf he hok hl hb hf hL hld hLG (basesCover_of hbs) (piecesPlaceable_of he hl hf hL hld.link.wf)
        (funcLabelsDistinct_of he hl hb hL hld.link.wf (basesCover_of hbs))
    ⟨pl, hP, emitHyps_of hP hok hLP hT hFP hEA rfl (guardBig_of hld.boundary)
      (guardRW_of hld.link.loaded) (stackRW_of_loaded hld.link.loaded) hld.boundary hFL (extAddr_ctxOf os ms objs L st F pl)
      (callIndArgs_of he hl)
      (callIndirect_of he hl hFL) (noUndefInternal_of he hl)
      (retW_of he hl) (paramsLe_of he hl) (storeWritable_of he hl hb hL hld.link.loaded)
      (shapeStep_of hld.link.loaded.order) (emitGaps_of he hl hb hbs hf hL hld hif hFL)⟩

end VerifiedCC.Proof.Emit
