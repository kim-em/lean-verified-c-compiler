/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.PlacedLink
import VerifiedCC.Proof.Emit.SimCall

/-!
# What emission's checks give (`unitChecks`)

`emit` succeeds only on units that pass `unitChecks`
(`emit_unitChecks`). From a link of emitted units:

* **at most six parameters** (`paramsLe_of`, `EmitGaps.paramsLe`);
* **the returns' widths** (`retW_of`, `EntryIface.retW`);
* **no call of an undefined internal function** (`noUndefInternal_of`,
  `CallPlaced.noUndefInternal`);
* **every directive of the linked program is placeable**
  (`piecesPlaceable_of`: our pieces by `unitChecks`, the foreign ones by
  the link's opacity check, `LinkError.notOpaque`), so every instruction
  has a size and every directive of size zero is inert
  (`LinkGaps.instrSized`, `LinkGaps.zeroInert`).
-/

set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

variable {prof : VerifiedCC.Target.Link.Profile}

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

variable {al : Mx.Func → Assignment}

/-! ## The checks, unfolded -/

theorem unitChecks_funcs {un : Mx.Unit} {ss : List ObjSection} (h : unitChecks un ss = true) :
    ∀ f ∈ un.funcs, f.params.length ≤ argRegs.length ∧
      ∀ lb ∈ f.blocks, (∀ i ∈ lb.2.body, callResolved un i = true) ∧ retWidthOk f lb.2.term = true := by
  simp only [unitChecks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact fun f hf => ⟨(h.1.1.1.1.1.1 f hf).1, fun lb hlb => ⟨((h.1.1.1.1.1.1 f hf).2 lb hlb).1, ((h.1.1.1.1.1.1 f hf).2 lb hlb).2⟩⟩

theorem unitChecks_dirs {un : Mx.Unit} {ss : List ObjSection} (h : unitChecks un ss = true) :
    ∀ s ∈ ss, ∀ d ∈ s.dirs, dirPlaceable d = true := by
  simp only [unitChecks, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.1.1.1.1.2

theorem unitChecks_callArgs {un : Mx.Unit} {ss : List ObjSection} (h : unitChecks un ss = true) :
    ∀ f ∈ un.funcs, ∀ lb ∈ f.blocks, ∀ i ∈ lb.2.body, callArgsOk i = true := by
  simp only [unitChecks, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.1.1.1.2

theorem unitChecks_decls {un : Mx.Unit} {ss : List ObjSection} (h : unitChecks un ss = true) :
    ∀ d ∈ un.decls, d.sig.params.length ≤ argRegs.length := by
  simp only [unitChecks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact fun d hd => (h.1.1.1.2 d hd).1

/-- Every defined object's alignment is a positive power of two. -/
theorem unitChecks_globals {un : Mx.Unit} {ss : List ObjSection} (h : unitChecks un ss = true) :
    ∀ g ∈ un.globals, ∀ items, g.init = some items → 0 < g.align ∧ 2 ^ Nat.log2 g.align = g.align := by
  simp only [unitChecks, Bool.and_eq_true, List.all_eq_true] at h
  intro g hg items hi
  have := h.1.1.2 g hg
  simp only [globalAlignOk, hi, Option.isNone_some, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at this
  exact this

/-- Every direct call of an external function the unit does not define
has a declaration of its widths (`callDeclared`). -/
theorem unitChecks_callDeclared {un : Mx.Unit} {ss : List ObjSection} (h : unitChecks un ss = true) :
    ∀ f ∈ un.funcs, ∀ lb ∈ f.blocks, ∀ i ∈ lb.2.body, callDeclared un i = true := by
  simp only [unitChecks, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.2

/-- Unit `u` of a link of emitted units passed `unitChecks`. -/
theorem unitChecks_of {os : List Opts} {ms : List Mx.Unit} {objs : List Obj}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    {u : Nat} {un : Mx.Unit} (hu : ms[u]? = some un) :
    unitChecks un (emitUnit (optsOf os u) un al).sections = true := by
  obtain ⟨o, -, heo⟩ := objs_get os ms objs he hl u un hu
  exact emit_unitChecks heo

/-! ## Parameters, returns, internal calls -/

/-- **At most six parameters** (`EmitGaps.paramsLe`). -/
theorem paramsLe_of {os : List Opts} {ms : List Mx.Unit} {objs : List Obj}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length) :
    ∀ (u : Nat) (un : Mx.Unit) (f : Mx.Func), ms[u]? = some un → f ∈ un.funcs →
      f.params.length ≤ Backend.X64.argRegs.length :=
  fun _ _ f hu hf => (unitChecks_funcs (unitChecks_of he hl hu) f hf).1

/-- **A return's width is the result's** (`EntryIface.retW`). -/
theorem retW_of {os : List Opts} {ms : List Mx.Unit} {objs : List Obj}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length) :
    ∀ (u : Nat) (un : Mx.Unit) (fn : Mx.Func), ms[u]? = some un → fn ∈ un.funcs →
      ∀ (l : IR.Label) (b : Mx.Block) (w' : Bits) (r : Mx.VReg), fn.block l = some b →
      b.term = .ret (some (w', r)) → fn.sig.ret.map (fun t => (Mx.width t).n) = some w'.n := by
  intro u un fn hu hf l b w' r hb ht
  have h := ((unitChecks_funcs (unitChecks_of he hl hu) fn hf).2 (l, b) (block_mem hb)).2
  simp only [ht, retWidthOk, beq_iff_eq] at h
  exact h

theorem mx_funcsOf_mem {P : List Mx.Unit} {u : Nat} {un : Mx.Unit} {fn : Mx.Func} (hu : P[u]? = some un)
    (hf : fn ∈ un.funcs) : (u, fn) ∈ Mx.funcsOf P := by
  unfold Mx.funcsOf
  refine List.mem_flatMap.mpr ⟨(un, u), ?_, List.mem_map.mpr ⟨fn, hf, rfl⟩⟩
  rw [List.mem_zipIdx_iff_getElem?]; simpa using hu

/-- **No direct call of an internal function no unit defines**
(`CallPlaced.noUndefInternal`). -/
theorem noUndefInternal_of {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {L : Link.Linked}
    {st : Link.Linked.Stack} {F : Open.Iface} {pl : Placement}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length) :
    let E := ctxOf os ms al objs L st F pl
    ∀ u f args ret, CallIn E u (.call f args ret) → Mx.findDirect E.P u f = none → f.internal = false := by
  intro E u f args ret hc hnone
  obtain ⟨un, fn, l, b, k, hu, hf, hb, hk⟩ := hc
  have hu' : ms[u]? = some un := hu
  have h := ((unitChecks_funcs (unitChecks_of he hl hu') fn hf).2 (l, b) (block_mem hb)).1 _
    (List.mem_of_getElem? hk)
  simp only [callResolved, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨g, hg, hgf⟩
  · exact h
  · exfalso
    unfold Mx.findDirect Mx.findDef at hnone
    have := List.find?_eq_none.mp hnone (u, g) (mx_funcsOf_mem hu hg)
    simp [hgf] at this

/-- **An indirect call passes at most six arguments** (`callArgsOk`). -/
theorem callIndArgs_of {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {L : Link.Linked}
    {st : Link.Linked.Stack} {F : Open.Iface} {pl : Placement}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length) :
    let E := ctxOf os ms al objs L st F pl
    ∀ u g args ret, CallIn E u (.callInd g args ret) → args.length ≤ Backend.X64.argRegs.length := by
  intro E u g args ret hc
  obtain ⟨un, fn, l, b, k, hu, hf, hb, hk⟩ := hc
  have hu' : ms[u]? = some un := hu
  have h := unitChecks_callArgs (unitChecks_of he hl hu') fn hf (l, b) (block_mem hb) _ (List.mem_of_getElem? hk)
  simpa [callArgsOk] using h

/-- **A declared function has at most six parameters**. -/
theorem declsLe_of {os : List Opts} {ms : List Mx.Unit} {objs : List Obj}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length) :
    ∀ (u : Nat) (un : Mx.Unit) (d : Lc.FuncDecl), ms[u]? = some un → d ∈ un.decls →
      d.sig.params.length ≤ Backend.X64.argRegs.length :=
  fun _ _ d hu hd => unitChecks_decls (unitChecks_of he hl hu) d hd

/-! ## The linked program's directives -/

/-- Resolution's erasure keeps directives placeable (a label becomes
empty data). -/
theorem erase_placeable {cs : List Link.Component} {i : Nat} {q : Link.Piece} {c : Link.Component}
    (hq : ∀ d ∈ q.dirs, dirPlaceable d = true) : ∀ d ∈ (Link.erase cs i q c).dirs, dirPlaceable d = true := by
  intro d hd
  simp only [Link.erase, List.mem_map] at hd
  obtain ⟨d0, hd0, rfl⟩ := hd
  have h0 := hq d0 hd0
  split
  · split
    · simp only [dirPlaceable]
      cases d0.size <;> rfl
    · exact h0
  · exact h0

/-- Every foreign piece of a well-formed link is opaque: labels and empty
data only (`LinkError.notOpaque`). -/
theorem wf_opaque {L : Link.Linked} (h : L.wfErrors = []) :
    ∀ p ∈ L.pieces, p.foreign = true → ∀ d ∈ p.dirs, dirPlaceable d = true := by
  unfold Link.Linked.wfErrors at h
  simp only [List.append_eq_nil_iff] at h
  have hopq := h.1.1.2
  rw [List.filterMap_eq_nil_iff] at hopq
  intro p hp hpf d hd
  have := hopq p hp
  simp only [hpf, Bool.not_true, Bool.false_or] at this
  split at this
  · next hok =>
    have hd' := List.all_eq_true.mp hok d hd
    unfold dirPlaceable
    split at hd' <;> simp_all [ByteArray.isEmpty]
  · cases this

/-- An object of a link of emitted units passed `unitChecks`. -/
theorem obj_placeable {os : List Opts} {ms : List Mx.Unit} {objs : List Obj}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    {o : Obj} (ho : o ∈ objs) : ∀ s ∈ o.sections, ∀ d ∈ s.dirs, dirPlaceable d = true := by
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ho
  have hum : u < ms.length := by rw [← objs_length os ms objs he hl]; exact hu
  obtain ⟨o', ho', heo⟩ := objs_get os ms objs he hl u ms[u] (List.getElem?_eq_getElem hum)
  rw [List.getElem?_eq_getElem hu, Option.some.injEq] at ho'
  rw [ho', (emit_ok_eq heo).2.1]
  exact unitChecks_dirs (emit_unitChecks heo)

/-- **Every directive of a link of emitted units is placeable.** -/
theorem piecesPlaceable_of {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hf : ∀ c ∈ foreign, c.foreign = true) (hL : Link.link (compsOf objs bases foreign) envRet prof = .ok L)
    (hwf : L.wfErrors = []) : PiecesPlaceable L := by
  intro p hp
  cases hpf : p.foreign
  · rw [link_pieces hL, mem_sortBy, List.mem_flatMap] at hp
    obtain ⟨⟨c, i⟩, hci, hq⟩ := hp
    obtain ⟨q, hqc, rfl⟩ := List.mem_map.mp hq
    have hcf : c.foreign = false := hpf
    have hc : c ∈ compsOf objs bases foreign := by
      rw [List.mem_zipIdx_iff_getElem?] at hci
      exact List.mem_of_getElem? (by simpa using hci)
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨⟨o, b⟩, hob, rfl⟩ := List.mem_map.mp hc
      simp only [Object.component, List.mem_map] at hqc
      obtain ⟨⟨sec, base⟩, hsb, rfl⟩ := hqc
      exact erase_placeable (obj_placeable he hl (List.of_mem_zip hob).1 sec (List.of_mem_zip hsb).1)
    · rw [hf c hc] at hcf; cases hcf
  · exact wf_opaque hwf p hp hpf

end VerifiedCC.Proof.Emit
