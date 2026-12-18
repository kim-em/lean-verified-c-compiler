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
at an address (`FindByAddr`); `EmitGaps.extDirect` from `IfaceMx`'s
declarations (`callDecl`, `extDecl`; at most six parameters, emission's
`unitChecks`, `declsLe_of`) and the boundary's addresses
(`Open.Boundary.extAddr`); `EmitGaps.extDecl` (`ExtDecl`) from
`IfaceMx.extDecl`.
-/

namespace VerifiedCC.Proof.Emit

variable {prof : VerifiedCC.Target.Link.Profile}

open VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64 VerifiedCC.Compile

variable {al : Mx.Func → Assignment}

/-- The function the environment calls at the address of a function of
the units is that function. -/
def FindByAddr (E : ECtx) : Prop :=
  ∀ (u : Nat) (un : Mx.Unit) (fn : Mx.Func) (a : Nat), E.P[u]? = some un → fn ∈ un.funcs →
    E.FL.symAddr (Cfg.symOfRef u fn.name) = some a → Mx.findByAddr E.P E.FL a = some (u, fn)

/-- **`EmitGaps.entry`** of a link's context. -/
theorem entry_of_iface {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {L : Link.Linked}
    {st : Link.Linked.Stack} {F : Open.Iface} {pl : Placement}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hI : IfaceMx os ms F) (hFL : FuncLabels (ctxOf os ms al objs L st F pl))
    (hU : FindByAddr (ctxOf os ms al objs L st F pl)) :
    let E := ctxOf os ms al objs L st F pl
    ∀ e ∈ E.I.entries, ∃ (u : Nat) (un : Mx.Unit) (fn : Mx.Func),
      (∀ pc, E.I.base.addr e.label = some pc → Mx.findByAddr E.P E.FL pc.toBitVec.toNat = some (u, fn)) ∧
      E.P[u]? = some un ∧ fn ∈ un.funcs ∧ E.I.base.addr e.label = some (E.addr (E.pl.entry u (un.funcs.idxOf fn))) ∧
      e.sig.args = fn.params.map (fun p => .int p.1.n) ∧ e.sig.ret = fn.sig.ret.map (fun t => .int (Mx.width t).n) := by
  intro E e he'
  obtain ⟨u, un, fn, hu, hf, hlab, hargs, hret⟩ := hI.entries e he'
  have hlab' := (hFL u un _ fn hu (getElem?_idxOf hf)).1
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

/-- **`EmitGaps.extDirect`** (`ExtIntercepted.direct`) of a link's
context: a direct call of an external function no unit defines has a
declaration of the call's widths (`callDecl`), at most six parameters
(`declsLe_of`), so the interface intercepts it at those widths
(`extDecl`), at an address (`Boundary.extAddr`). -/
theorem extDirect_of_iface {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {L : Link.Linked}
    {st : Link.Linked.Stack} {F : Open.Iface} {pl : Placement} {s₀ : MachineState}
    (he : (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs) (hl : os.length = ms.length)
    (hld : Open.LinkLoaded L st F s₀ prof) (hI : IfaceMx os ms F) :
    let E := ctxOf os ms al objs L st F pl
    ∀ u f args ret, CallIn E u (.call f args ret) → f.internal = false → Mx.findDirect E.P u f = none →
      E.I.ext f.name = some ⟨args.map (fun a => .int a.w.n), ret.map (fun p => .int p.1.n)⟩ ∧ args.length ≤ 6 ∧
        ∃ pc, E.I.base.addr f.name = some pc := by
  intro E u f args ret ⟨un, fn, l, b, k, hu, hfn, hb, hk⟩ hint hfd
  obtain ⟨d, hd, hdn, hargs, hret⟩ := hI.callDecl u un fn l b k f args ret hu hfn hb hk hint hfd
  subst hdn
  have hlen : d.sig.params.length ≤ 6 := declsLe_of he hl u un d hu hd
  have hlk := hI.extDecl u un d hu hd hint hfd hlen
  have hsig : abiOfSig d.sig = ⟨args.map (fun a => .int a.w.n), ret.map (fun p => .int p.1.n)⟩ := by
    rw [← hargs, ← hret]
  have hext : E.I.ext d.name.name = some ⟨args.map (fun a => .int a.w.n), ret.map (fun p => .int p.1.n)⟩ := by
    show F.ext.lookup d.name.name = _
    rw [hlk, hsig]
  refine ⟨hext, ?_, hld.boundary.extAddr _ _ hext⟩
  have := congrArg List.length hargs
  simp only [abiOfSig, List.length_map] at this
  omega

/-- **`EmitGaps.extDecl`** (`ExtDecl`) of a link's context: the units'
declared foreign functions of at most six parameters are the
interface's, at their declared widths (`IfaceMx.extDecl`; `F :=
ifaceOf .x86_64_linux units`, `Open.extOf`). -/
theorem extDecl_of_iface {os : List Opts} {ms : List Mx.Unit} {objs : List Obj} {L : Link.Linked}
    {st : Link.Linked.Stack} {F : Open.Iface} {pl : Placement} (hI : IfaceMx os ms F) :
    ExtDecl (ctxOf os ms al objs L st F pl) := by
  intro u un d hu hd hint hfd hlen
  have hfd' : Mx.findDef ms (Cfg.symOfRef u d.name) = none := by
    have : Mx.findDef ms ⟨none, d.name.name⟩ = none := hfd
    simpa [Cfg.symOfRef, hint] using this
  exact hI.extDecl u un d hu hd hint hfd' hlen

end VerifiedCC.Proof.Emit
