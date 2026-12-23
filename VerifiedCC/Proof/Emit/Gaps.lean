/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.EmitLayout
import VerifiedCC.Proof.Emit.IfaceFacts
import VerifiedCC.Proof.Emit.SymFields

/-!
# `Emit.correct`, assembled

`LinkGaps` of a link of emitted units (`linkGaps_of`: every byte of a
symbol of the units lies in the code, the stack or the bytes the open
process gives the units' objects, by the symbols' classification
`symClass_of`), `EmitGaps` of its context (`emitGaps_of`, from
`extDirect_of` and `extIndirect_of`), and so
`EmitCorrectStatement` with no further premise (`emitCorrect`).
-/

namespace VerifiedCC.Proof.Emit

variable {prof : VerifiedCC.Target.Link.Profile}

open VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64 VerifiedCC.Compile

variable {al : Mx.Func → Assignment}

section gaps

variable {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
  {foreign : List Link.Component} {L : Link.Linked} {st : Link.Linked.Stack}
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
theorem symsCovered_of (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs)
    (hl : os.length = ms.length) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : LinkOut (compsOf objs bases foreign) L) (hld : Open.LinkLoaded L st F s₀ prof)
    (hI : IfaceMx os ms F) (hce : CommEnv ms foreign F) :
    ∀ (sym : C.Sym) (n b : Nat), (sym, n) ∈ Mx.symsOf ms → (Emit.layout L objs st F).symAddr sym = some b →
      ∀ x, b ≤ x → x < b + n →
        (L.toImage st).InCode x ∨ Open.InRanges (Open.image L st F).visible x ∨
          ((L.toImage st).guardLo ≤ x ∧ x < (L.toImage st).top) := by
  intro sym n b h hb' x hx1 hx2
  have hwf := hld.link.wf
  obtain ⟨b', hb'', hc⟩ := symClass_of (st := st) he hl hb hbs hf hL hld hI hce h
  rw [hb'] at hb''; cases hb''
  rcases hc with ⟨u, un, y, items, p, -, -, -, -, -, hrun, hpf, -, hsa⟩ |
      ⟨u, un, fn, p, -, -, -, rfl, hrun, hpf, -, hsa⟩ | ⟨al, hsu, hm, hsa⟩ | ⟨hsu, rfl, hm, hsa⟩ |
      ⟨u, un, y, o, -, -, -, -, rfl, hno, -, hp⟩
  rotate_right
  · have h4 := comm_hi (a := b) (nm := y.name.name) hno
    exact .inr (.inl (visible_of_ours hp rfl (by simp; omega) (by omega)))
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
    obtain ⟨r, hr, h5, h6⟩ := text_hull hwf hq hqk
    exact .inl ⟨r, hr, by omega, by omega⟩

/-- **`LinkGaps`** of a link of emitted units. -/
theorem linkGaps_of (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs)
    (hl : os.length = ms.length) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : LinkOut (compsOf objs bases foreign) L) (hld : Open.LinkLoaded L st F s₀ prof)
    (hI : IfaceMx os ms F) (hce : CommEnv ms foreign F) : LinkGaps os ms objs bases L st F :=
  ⟨symsCovered_of he hl hb hbs hf hL hld hI hce⟩

/-- **`EmitGaps`** of a link's context. -/
theorem emitGaps_of {pl : Placement} (hld : Open.LinkLoaded L st F s₀ prof) (hI : IfaceMx os ms F) :
    EmitGaps (ctxOf os ms al objs L st F pl) where
  extDirect := extDirect_of hld hI
  extIndirect := extIndirect_of hld hI

end gaps

/-- **`Emit.correct`** (`EmitCorrectStatement`), with no premise beyond
the statement's. -/
theorem emitCorrect : EmitCorrectStatement :=
  emitCorrect_of_gaps fun _ _ _ _ _ _ _ _ _ _ _ he _ _ hl hb hbs hf hL hld hif hce =>
    ⟨linkGaps_of he hl hb hbs hf hL hld hif hce, fun _ _ => emitGaps_of hld hif⟩

end VerifiedCC.Proof.Emit
