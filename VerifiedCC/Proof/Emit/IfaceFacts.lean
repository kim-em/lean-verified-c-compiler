/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Assemble

/-!
# The entries from the interface

`EmitGaps.entry` of a link's context from `IfaceMx` (the interface's
entries are the units' functions, at their labels, with their widths),
the functions' labels (`FuncLabels`) and the uniqueness of the function
at an address (`FindByAddr`).
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64 VerifiedCC.Compile

/-- The function the environment calls at the address of a function of
the units is that function. -/
def FindByAddr (E : ECtx) : Prop :=
  ∀ (u : Nat) (un : Mx.Unit) (fn : Mx.Func) (a : Nat), E.P[u]? = some un → fn ∈ un.funcs →
    E.FL.symAddr (Cfg.symOfRef u fn.name) = some a → Mx.findByAddr E.P E.FL a = some (u, fn)

/-- **`EmitGaps.entry`** of a link's context. -/
theorem entry_of_iface {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {L : Link.Linked}
    {st : Link.Linked.Stack} {F : Open.Iface} {pl : Placement}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 spillAll) = .ok objs) (hl : os.length = ms.length)
    (hI : IfaceMx os ms F) (hFL : FuncLabels (ctxOf os ms objs L st F pl))
    (hU : FindByAddr (ctxOf os ms objs L st F pl)) :
    let E := ctxOf os ms objs L st F pl
    ∀ e ∈ E.I.entries, ∃ (u : Nat) (un : Mx.Unit) (fn : Mx.Func),
      (∀ pc, E.I.base.addr e.label = some pc → Mx.findByAddr E.P E.FL pc.toBitVec.toNat = some (u, fn)) ∧
      E.P[u]? = some un ∧ fn ∈ un.funcs ∧ E.I.base.addr e.label = some (E.addr (E.pl.entry u (un.funcs.idxOf fn))) ∧
      e.sig.args = fn.params.map (·.1.n) ∧ e.sig.ret = fn.sig.ret.map (fun t => (Mx.width t).n) := by
  intro E e he'
  obtain ⟨u, un, fn, hu, hf, hlab, hargs, hret⟩ := hI.entries e he'
  have hlab' := hFL u un _ fn hu (getElem?_idxOf hf)
  have hl' : E.I.base.addr e.label = some (E.addr (E.pl.entry u (un.funcs.idxOf fn))) := by
    rw [hlab]; exact hlab'
  refine ⟨u, un, fn, fun pc hpc => ?_, hu, hf, hl', hargs, hret⟩
  apply hU u un fn _ hu hf
  change ((Emit.symName objs (Cfg.symOfRef u fn.name)).bind fun n => (L.addr n).map (·.toBitVec.toNat)) = _
  rw [symName_func he hl hu hf, Option.bind_some]
  have : E.I.base.addr (symLabel (optsOf os u) fn.name) = some pc := hlab ▸ hpc
  change L.exe.labels.label? _ = _ at this
  rw [L.addr_eq] at this
  rw [this]; rfl

end VerifiedCC.Proof.Emit
