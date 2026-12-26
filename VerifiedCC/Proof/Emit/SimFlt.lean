/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimInstr
import VerifiedCC.Proof.Emit.SeqFlt

/-!
# The floating instructions at a body position

`simAt_flt`: each floating instruction (`fbin`, `fneg`, `fcvt`, `itof`,
`ftoi`, `fsetcc`, `ftest`) is `SimAt`. Where `Mx.exec` is defined, its
code (`SeqFlt`'s `instr_f*`) ends with the destination's home holding the
value `Mx.exec` writes (`simAt_write`); where it is not (`ftoi` out of
range or of a NaN or an infinity), the source goes wrong. `fbin` and
`fcvt` compute the layout profile's operations (`FlatProfile.flt`); the
code is x86-64's instructions, so the profile's must be x86-64's
(`hflt`, from `EnvAgree.flt`).
-/

set_option linter.unusedSimpArgs false

namespace VerifiedCC.Proof.Emit
open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

/-- The floating instructions. -/
def FltK : Mx.Instr → Prop
  | .fbin .. | .fneg .. | .fcvt .. | .itof .. | .ftoi .. | .fsetcc .. | .ftest .. => True
  | _ => False

/-- **A floating instruction at a body position.** -/
theorem simAt_flt {E : ECtx} (hP : Placed E) {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem}
    {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = i :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (hin : FrameIn E a) (henv : EnvForeign E.I ctl) (hi : FltK i)
    (hflt : E.FL.prof.flt = .x86_64) :
    SimAt E (.run s ctl h) (.run a (i :: is) term stk m) := by
  have hib : i ∈ b.body := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
  have hvs : ∀ v ∈ i.vregs, v ∈ a.fn.vregs := fun v hv => vregs_of_block hb hib hv
  have hsafe : HomesSafe (E.al a.fn) a.fn.vregs := Assignment.Valid.homesSafe (hP.valid.of hbody.2.2.2.frameOK)
  have hall : AllI ((ectxOf E a.unit (fidx E a) a.fn).instr i) :=
    allI_instr _ i (fun f args ret he => by subst he; exact hi) (fun g args ret he => by subst he; exact hi)
      (fun sg w q r x y he => by subst he; exact hi)
  have hne : (ectxOf E a.unit (fidx E a) a.fn).instr i ≠ [] := by
    cases i <;> first | exact absurd hi id | exact List.append_ne_nil_of_right_ne_nil _ (stV_ne_nil _ _ _)
  have hW := fun {v} (hv : v ∈ a.fn.vregs) => homeWritable_of_body hP hbody hin hv
  have hV := fun {v} (hv : v ∈ a.fn.vregs) => homeVal_of_body hbody hv
  have hA := fun v (hv : v ∈ i.vregs) => homeAv_of_body hP hbody hin (hvs v hv)
  have hna : Mx.atomHit E.FL a stk i = false := by cases i <;> first | exact absurd hi id | rfl
  have wrong : Mx.exec E.P E.FL (Mx.accReserved E.FL a stk) a m i = .wrong →
      SimAt E (.run s ctl h) (.run a (i :: is) term stk m) := fun he =>
    .inl ⟨.wrong, Star.step (l := none) (Mx.Step.execWrong hna (exec_ord_wrong he)) (Star.refl _), Or.inl trivial⟩
  cases i with
  | fbin f op dst x y =>
    exact simAt_write hP hhp hdf hmem hb hdrop hterm hbody hin henv hall hne (dst := dst)
      (X := Mx.fput (farithBits op f (Mx.fget f (a.regs x)) (Mx.fget f (a.regs y)))) (by simp [Mx.Instr.vregs])
      (by simp only [Mx.exec, hflt]; rfl) fun Q hS hQ => instr_fbin hS hsafe hvs (hV (hvs x (by simp [Mx.Instr.vregs])))
        (hV (hvs y (by simp [Mx.Instr.vregs]))) (hW (hvs dst (by simp [Mx.Instr.vregs]))) hA hQ
  | fneg f dst x =>
    cases hv : (C.fltNeg f (fltVal f (Mx.fget f (a.regs x)))).bind (fltBits f) with
    | none => exact wrong (by simp [Mx.exec, hv, bind, Mx.Res.ofOption])
    | some v =>
      exact simAt_write hP hhp hdf hmem hb hdrop hterm hbody hin henv hall hne (dst := dst) (X := Mx.fput v)
        (by simp [Mx.Instr.vregs]) (by simp [Mx.exec, hv, bind, Mx.Res.ofOption]; rfl)
        fun Q hS hQ => instr_fneg hv hS (hV (hvs x (by simp [Mx.Instr.vregs])))
          (hW (hvs dst (by simp [Mx.Instr.vregs]))) hA hQ
  | fcvt f f' dst x =>
    exact simAt_write hP hhp hdf hmem hb hdrop hterm hbody hin henv hall hne (dst := dst)
      (X := Mx.fput (fconvBits f f' (Mx.fget f (a.regs x)))) (by simp [Mx.Instr.vregs])
      (by simp only [Mx.exec, hflt]; rfl) fun Q hS hQ => instr_fcvt hS (hV (hvs x (by simp [Mx.Instr.vregs])))
        (hW (hvs dst (by simp [Mx.Instr.vregs]))) hA hQ
  | itof w sg f dst x =>
    cases hv : fltBits f (intToFltS sg f (ival sg (Mx.low w (a.regs x)))) with
    | none => exact wrong (by simp [Mx.exec, hv, bind, Mx.Res.ofOption])
    | some v =>
      exact simAt_write hP hhp hdf hmem hb hdrop hterm hbody hin henv hall hne (dst := dst) (X := Mx.fput v)
        (by simp [Mx.Instr.vregs]) (by simp [Mx.exec, hv, bind, Mx.Res.ofOption]; rfl)
        fun Q hS hQ => instr_itof hv hS (hV (hvs x (by simp [Mx.Instr.vregs])))
          (hW (hvs dst (by simp [Mx.Instr.vregs]))) hA hQ
  | ftoi f w sg dst x =>
    cases ht : fltToIntS w sg f (fltVal f (Mx.fget f (a.regs x))) with
    | none => exact wrong (by simp [Mx.exec, ht, bind, Mx.Res.ofOption])
    | some t =>
      exact simAt_write hP hhp hdf hmem hb hdrop hterm hbody hin henv hall hne (dst := dst)
        (X := (BitVec.ofInt w.n t).setWidth 64)
        (by simp [Mx.Instr.vregs]) (by simp [Mx.exec, ht, bind, Mx.Res.ofOption]; rfl)
        fun Q hS hQ => instr_ftoi ht hS (hV (hvs x (by simp [Mx.Instr.vregs])))
          (hW (hvs dst (by simp [Mx.Instr.vregs]))) hA hQ
  | fsetcc f op dst x y =>
    exact simAt_write hP hhp hdf hmem hb hdrop hterm hbody hin henv hall hne (dst := dst)
      (X := BitVec.ofNat 64 (fcmpK f op (Mx.fget f (a.regs x)) (Mx.fget f (a.regs y))).toNat)
      (by simp [Mx.Instr.vregs])
      (by simp only [Mx.exec, fltCmp_eq, bind, Mx.Res.ofOption]; rw [← boolBits_val]; rfl)
      fun Q hS hQ => instr_fsetcc hS hsafe hvs (hV (hvs x (by simp [Mx.Instr.vregs])))
        (hV (hvs y (by simp [Mx.Instr.vregs]))) (hW (hvs dst (by simp [Mx.Instr.vregs]))) hA hQ
  | ftest f dst x =>
    exact simAt_write hP hhp hdf hmem hb hdrop hterm hbody hin henv hall hne (dst := dst)
      (X := BitVec.ofNat 64 (fcmpK f .ne (Mx.fget f (a.regs x)) 0).toNat)
      (by simp [Mx.Instr.vregs])
      (by simp only [Mx.exec, fltTruth_eq, bind, Mx.Res.ofOption]; rw [← boolBits_val]; rfl)
      fun Q hS hQ => instr_ftest hS hsafe hvs (hV (hvs x (by simp [Mx.Instr.vregs])))
        (hW (hvs dst (by simp [Mx.Instr.vregs]))) hA hQ
  | _ => exact absurd hi id

end VerifiedCC.Proof.Emit
