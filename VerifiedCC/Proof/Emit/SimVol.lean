/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimInstr
import VerifiedCC.Proof.Emit.OpenAccess

/-!
# Emission proof: code whose designated instruction completes the source step

Volatile part (c). When the source's `vexec` succeeds (a failed one
goes wrong at the source first), a volatile access's code runs quietly (a prefix)
up to a designated instruction, the access's, whose step is labelled by
the access (`OpenAccess.lean`) and completes the source's labelled step
there (`simAt_body_last`); code may follow it (a suffix), unlike
`simAt_body_run`'s, which completes the source step at the code's end.
For a `vstore` the access is the last instruction of its code; for a
`vload` it is the last of `callPre`'s part, before the zero extension
and the move to the destination's home (`callRet`, run as a call's
continuation from `ContAt`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64

/-- **The code of an instruction at a body position whose last
directive completes the source step** (or, with `post` after it,
whose instruction `i'` does): `pre` runs quietly (`SeqWpA`, no
faults, every access avoiding the volatile ranges) to `Q1`, from where the instruction `i'` after it (which may
execute; `post` may follow it) makes no fault and
each of its successors, with its accesses, matches a source run. -/
theorem simAt_body_last {E : ECtx} (hP : Placed E) {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem}
    {l : IR.Label} {b : Mx.Block} {k : Nat} {un : Mx.Unit} {fi : Nat}
    (hu : E.P[a.unit]? = some un) (hf : un.funcs[fi]? = some a.fn) (hfi : fidx E a = fi)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = i :: is)
    (hpc : s.pc = E.addr (E.pl.body a.unit (fidx E a) l k)) (henv : EnvForeign E.I ctl)
    {pre post : Code} {i' : _root_.Instr} (hcode : (ectxOf E a.unit fi a.fn).instrAt l k i = pre ++ .instr i' :: post)
    {Q1 : MachineData → Prop}
    (hw : SeqWpA E.I.base (fun _ => False) (SpanAvoid E.X.volRanges) Q1 (E.addr (E.pl.body a.unit fi l k))
      (sized pre) s.data)
    (hlast : ∀ t : MachineState, t.pc = E.addr (E.pl.body a.unit fi l k + pre.length) →
      E.I.base.canExec ⟨t.pc, E.addr (E.pl.body a.unit fi l k + pre.length + 1)⟩ →
      t.pc + .ofNat (dirSize (.instr i')) = E.addr (E.pl.body a.unit fi l k + pre.length + 1) →
      InstrAt E.I.base (E.pl.body a.unit fi l k + pre.length) i' → Q1 t.data →
      ∃ Q : MachineState → Prop, (letI := E.I.base.exe.labels; letI := E.I.base.exe.resolver
        WpF E.I.base t.data.dmem (fun _ => False) Q
          (Directive.interp (.instr i') t.data ⟨t.pc, E.addr (E.pl.body a.unit fi l k + pre.length + 1)⟩
            (fun d => .done ⟨d, E.addr (E.pl.body a.unit fi l k + pre.length + 1)⟩) (fun pc d => .done ⟨d, pc⟩))) ∧
        ∀ t' accs, Q t' → (letI := E.I.base.exe.labels; letI := E.I.base.exe.resolver
          OutA (E.I.base.perms t.data.dmem)
            (Directive.interp (.instr i') t.data ⟨t.pc, E.addr (E.pl.body a.unit fi l k + pre.length + 1)⟩
              (fun d => .done ⟨d, E.addr (E.pl.body a.unit fi l k + pre.length + 1)⟩) (fun pc d => .done ⟨d, pc⟩))
            (.next t') accs) →
          ∃ bl s', LblBy E.EM (Open.memLabel E.I t (some t'.data.dmem) accs) bl ∧
            Plus E.src (.run a (i :: is) term stk m) bl s' ∧ Match E (.run t' ctl h) s') :
    SimAt E (.run s ctl h) (.run a (i :: is) term stk m) := by
  subst hfi
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv k
  rw [hdrop, bodyFrom_cons, hcode] at hpl hrun
  simp only [List.append_assoc, List.cons_append, sized_append, sized_cons] at hpl hrun
  have hpl1 := hpl.append.1
  have hrun1 := hrun.append.1
  have hpl2 := hpl.append.2
  have hrun2 := hrun.append.2
  generalize hj : E.pl.body a.unit (fidx E a) l k = j at hpl1 hrun1 hpl2 hrun2 hw hlast hpc
  rw [sized_length] at hpl2 hrun2
  obtain ⟨hc, -⟩ := hpl2.cons
  obtain ⟨hk, -⟩ := hrun2.cons
  have hk' : OInstrAt E.I ctl (j + pre.length) i' := by
    rcases hk with ⟨i'', hi'', hk⟩ | hz
    · cases hi''; exact hk
    · exact absurd hz (Nat.pos_iff_ne_zero.mp
        (hP.good.instrSized _ (List.mem_of_getElem? hc) i' rfl))
  refine Or.inr ⟨_, ev_of_oreach' (k := 1) (fun hl => ECtx.quiet hl) (fun t ht => ?_)
    (oreach_of_seqWpA (h := h) hP.good (sized pre) j s hpl1 hrun1 hpc hw)⟩
  obtain ⟨htpc, hq⟩ := ht
  rw [sized_length] at htpc
  obtain ⟨Q, hwq, hS⟩ := hlast t htpc (by rw [htpc]; exact hk'.at_.exec) (by rw [htpc]; exact addrOf_succ_eq hc)
    hk'.at_ hq
  exact ev_accessAt hP.good hk' htpc hwq hS

end VerifiedCC.Proof.Emit
