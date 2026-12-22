/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Assemble
import VerifiedCC.Proof.Emit.SymFields

/-!
# The targets of the units' foreign calls

`EmitGaps` of a link's context: a foreign function our units declare
(`IfaceMx.extDecl`: a name of `F.extNames`) at an address lies, by
`Open.declsFit` (c), in a foreign `.text` piece that labels it, with a
function symbol. So its address is outside our code (the link's pieces
do not overlap) and a foreign function symbol's (`Image.foreignFuns`),
which `Open.ForeignRet` excludes as a return address (`extTarget_of`).
-/

namespace VerifiedCC.Proof.Emit

variable {prof : VerifiedCC.Target.Link.Profile}

open VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64 VerifiedCC.Compile

variable {al : Mx.Func → Assignment}

/-- **A declared foreign function at an address is a call out's target**:
outside our code, and no return address of the environment's. -/
theorem extTarget_of {L : Link.Linked} {st : Link.Linked.Stack} {F : Open.Iface} {s₀ : MachineState}
    (hld : Open.LinkLoaded L st F s₀ prof) {g : _root_.Label} (hg : g ∈ F.extNames) {pc : Int64}
    (hpc : L.addr g = some pc) :
    ¬ Open.OurCode (Open.image L st F) pc ∧ ∀ ra, Open.ForeignRet (Open.image L st F) ra → pc.toBitVec ≠ ra := by
  have ha : Open.addrNat L g = some pc.toBitVec.toNat := by simp [Open.addrNat, hpc]
  obtain ⟨⟨p, hp, hpf, -, hpl, h1, h2⟩, d, hd, hdn, hdf⟩ :=
    declFun_placed hld.declsFit (List.mem_append_left _ hg) ha
  have hwf := hld.link.wf
  refine ⟨?_, fun ra hra heq => ?_⟩
  · rintro ⟨r, hr, hr1, hr2⟩
    simp only [Open.image, Open.ourTextOf, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hr
    obtain ⟨q, ⟨hq, hqf, -⟩, rfl⟩ := hr
    simp only at hr1 hr2
    rcases pairwise_total (wf_sorted hwf) hp hq with rfl | hpq | hqp
    · rw [hpf] at hqf; cases hqf
    · have : (_ : Nat) ≤ _ := hpq; omega
    · have : (_ : Nat) ≤ _ := hqp
      have : q.base ≤ q.hi := Nat.le_add_right _ _
      omega
  · subst heq
    rcases hra with ⟨-, hff, -⟩ | ⟨-, hpcs⟩
    · apply hff
      simp only [Open.image, Open.foreignFunsOf, List.mem_filterMap, List.mem_filter, Bool.and_eq_true,
        List.any_eq_true, List.contains_iff_mem]
      exact ⟨d, ⟨hd, hdf, p, hp, hpf, by rw [hdn]; exact hpl⟩, by rw [hdn]; exact ha⟩
    · exact hpcs ⟨(p.base, p.hi), List.mem_map.mpr ⟨p, hp, rfl⟩, h1, h2⟩

/-- A declared foreign function's label has an address (`declsFit` (c)),
at which it is a call out's target (`extTarget_of`). -/
theorem extAt_of {L : Link.Linked} {st : Link.Linked.Stack} {F : Open.Iface} {s₀ : MachineState}
    (hld : Open.LinkLoaded L st F s₀ prof) {g : _root_.Label} (hg : g ∈ F.extNames) :
    ∃ pc, (L.toImage st).addr g = some pc ∧ ¬ Open.OurCode (Open.image L st F) pc ∧
      ∀ ra, Open.ForeignRet (Open.image L st F) ra → pc.toBitVec ≠ ra := by
  obtain ⟨a, ha⟩ := declFun_addr hld.declsFit hg
  obtain ⟨pc, hpc, -⟩ := addrNat_some ha
  exact ⟨pc, (L.addr_eq _).trans hpc, extTarget_of hld hg hpc⟩

section gaps

variable {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {L : Link.Linked} {st : Link.Linked.Stack}
  {F : Open.Iface} {pl : Placement} {s₀ : MachineState}

/-- **`EmitGaps.extDirect`** of a link's context: a direct call of an
external function no unit defines has a declaration (`callDecl`), which
the interface lists (`extDecl`). -/
theorem extDirect_of (hld : Open.LinkLoaded L st F s₀ prof) (hI : IfaceMx os ms F) :
    let E := ctxOf os ms al objs L st F pl
    ∀ u f args ret, CallIn E u (.call f args ret) → f.internal = false → Mx.findDirect E.P u f = none →
      ∃ pc, E.I.base.addr f.name = some pc ∧ ¬ Open.OurCode E.I pc ∧ ∀ ra, Open.ForeignRet E.I ra → pc.toBitVec ≠ ra := by
  intro E u f args ret ⟨un, fn, l, b, k, hu, hfn, hb, hk⟩ hint hfd
  obtain ⟨d, hd, hdn, -, -, -⟩ := hI.callDecl u un fn l b k f args ret hu hfn hb hk hint hfd
  subst hdn
  exact extAt_of hld (hI.extDecl u un d hu hd hint hfd)

/-- **`EmitGaps.extIndirect`** of a link's context: the function symbol
at an address, which no unit defines, is a declaration of a unit
(`decl_of_symAt`), which the interface lists (`extDecl`), at its label's
address (`symAddr_ext`). -/
theorem extIndirect_of (hld : Open.LinkLoaded L st F s₀ prof) (hI : IfaceMx os ms F) :
    let E := ctxOf os ms al objs L st F pl
    ∀ (x : BitVec 64) sym, Mx.symAt E.P E.FL x.toNat = some sym → Mx.findDef E.P sym = none →
      sym.unit = none → ¬ Open.OurCode E.I (Int64.ofBitVec x) ∧ ∀ ra, Open.ForeignRet E.I ra → x ≠ ra := by
  intro E x sym hsym hfd hun
  obtain ⟨hadr, u, un, d, hu, hd, rfl⟩ := decl_of_symAt hsym hfd
  have hint := hI.declExt u un d hu hd
  have hsn : (Cfg.symOfRef u d.name).name = d.name.name := by simp [Cfg.symOfRef, hint]
  have hg := hI.extDecl u un d hu hd hint hfd
  have ha : Open.addrNat L d.name.name = some x.toNat := by
    rw [← hsn, ← symAddr_ext hun]; exact hadr
  obtain ⟨pc, hpc, hpa⟩ := addrNat_some ha
  have hx : pc = Int64.ofBitVec x := Int64.toBitVec_inj.mp (by rw [Int64.toBitVec_ofBitVec]; exact BitVec.eq_of_toNat_eq hpa)
  subst hx
  have := extTarget_of hld hg hpc
  rw [Int64.toBitVec_ofBitVec] at this
  exact this

end gaps

end VerifiedCC.Proof.Emit
