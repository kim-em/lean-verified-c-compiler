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

open VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64 VerifiedCC.Compile

variable {al : Mx.Func → Assignment}

/-- **A declared foreign function at an address is a call out's target**:
outside our code, and no return address of the environment's. -/
theorem extTarget_of {L : Link.Linked} {st : Link.Linked.Stack} {F : Open.Iface} {s₀ : MachineState}
    (hld : Open.LinkLoaded L st F s₀) {g : _root_.Label} (hg : g ∈ F.extNames) {pc : Int64}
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
    · have := hpq.1; omega
    · have := hqp.1
      have : q.base ≤ q.hi := Nat.le_add_right _ _
      omega
  · subst heq
    rcases hra with ⟨-, hff, -⟩ | ⟨-, hpcs⟩
    · apply hff
      simp only [Open.image, Open.foreignFunsOf, List.mem_filterMap, List.mem_filter, Bool.and_eq_true,
        List.any_eq_true, List.contains_iff_mem]
      exact ⟨d, ⟨hd, hdf, p, hp, hpf, by rw [hdn]; exact hpl⟩, by rw [hdn]; exact ha⟩
    · exact hpcs ⟨(p.base, p.hi), List.mem_map.mpr ⟨p, hp, rfl⟩, h1, h2⟩

end VerifiedCC.Proof.Emit
