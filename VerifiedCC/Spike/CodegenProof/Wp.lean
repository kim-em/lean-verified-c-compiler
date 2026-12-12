/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.X64

/-!
# Codegen proof: a weakest precondition for Kraken effect trees

`Wp I Q e`: every outcome of the effect tree `e` under the image's
permissions is a successor state satisfying `Q` or a guard fault, and no
outcome is unimplemented. One instruction step whose effect tree satisfies
`Wp` is a silent step of `X64.Step` into `Q` (or the guard fault), and some
such step exists (`steps_of_wp`).
-/

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Target VerifiedCC.Target.X64

/-- Every outcome of the effect tree is a state in `Q` or a guard fault. -/
def Wp (I : Image) (Q : MachineState → Prop) : Effects → Prop
  | .done s => Q s
  | @Kraken.Effects.undefined _ α _ ret => ∀ a : α, Wp I Q (ret a)
  | .require_read_access _ ok => Wp I Q (ok ())
  | .require_write_access _ ok => Wp I Q (ok ())
  | .require_exec_access span ok => I.perms.exec span ∧ Wp I Q (ok ())
  | .nonmem_load _ addr _ _ => GuardFault I (.unmappedLoad addr)
  | .nonmem_store _ addr _ _ => GuardFault I (.unmappedStore addr)
  | _ => False

theorem Wp.out {I : Image} {Q : MachineState → Prop} {e : Effects} {o : Outcome MachineData}
    (hw : Wp I Q e) (ho : Out I.perms e o) :
    (∀ s, o = .next s → Q s) ∧ (∀ f, o = .fault f → GuardFault I f) ∧ (∀ m, o ≠ .unimplemented m) := by
  induction ho with
  | done s =>
    simp only [Wp] at hw
    exact ⟨fun _ h => by cases h; exact hw, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | unimplemented | gpUnaligned | divide | unalignedSp => simp [Wp] at hw
  | readBad h | writeBad h => exact absurd trivial h
  | execBad h => simp only [Wp] at hw; exact absurd hw.1 h
  | nonmemLoad | nonmemStore =>
    simp only [Wp] at hw
    exact ⟨fun _ h => (by cases h), fun _ h => by cases h; exact hw, fun _ h => (by cases h)⟩
  | undefined ret a _ ih => simp only [Wp] at hw; exact ih (hw a)
  | readOk _ _ ih | writeOk _ _ ih => simp only [Wp] at hw; exact ih hw
  | execOk _ _ ih => simp only [Wp] at hw; exact ih hw.2

theorem Wp.mono {I : Image} {Q Q' : MachineState → Prop} (hQ : ∀ s, Q s → Q' s)
    {e : Effects} (h : Wp I Q e) : Wp I Q' e := by
  induction e with
  | done => exact hQ _ h
  | @undefined α _ ret ih => simp only [Wp] at h ⊢; exact fun a => ih a (h a)
  | require_read_access _ _ ih | require_write_access _ _ ih => simp only [Wp] at h ⊢; exact ih () h
  | require_exec_access _ _ ih => simp only [Wp] at h ⊢; exact ⟨h.1, ih () h.2⟩
  | _ => exact h

/-- A pc where the boundary does not intercept and an instruction lies. -/
def Plain (I : Image) (pc : Int64) : Prop :=
  ¬ Intercepted I pc ∧ ∃ d ∈ I.exe.directivesAtAddress pc, 0 < d.size

/-- An instruction step whose effects satisfy `Wp`: every step is silent and
lands in `Q` or faults in the guard, and a step exists. -/
theorem steps_of_wp {I : Image} {Q : MachineState → Prop} {s : MachineState} {ctl : List Ctl}
    (hp : Plain I s.pc) (hw : Wp I Q (Executable.step I.exe s .done)) :
    (∀ l t', X64.Step I (.run s ctl) l t' → l = none ∧ (t' = .fault ∨ ∃ s', t' = XState.run s' ctl ∧ Q s')) ∧
      ∃ t', X64.Step I (.run s ctl) none t' := by
  refine ⟨fun l t' h => ?_, ?_⟩
  · cases h with
    | exec _ _ ho => exact ⟨rfl, Or.inr ⟨_, rfl, (hw.out ho).1 _ rfl⟩⟩
    | guard => exact ⟨rfl, Or.inl rfl⟩
    | extCall h1 _ h3 => exact absurd (Or.inr ⟨_, _, h1, h3⟩) hp.1
    | retOut h1 => exact absurd (Or.inl h1) hp.1
  · obtain ⟨o, ho⟩ := Out.exists I.perms (Executable.step I.exe s .done)
    have := hw.out ho
    match o, this with
    | .next s', h => exact ⟨_, .exec hp.1 hp.2 ho⟩
    | .fault f, h => exact ⟨_, .guard hp.1 hp.2 ho (h.2.1 f rfl)⟩
    | .unimplemented m, h => exact absurd rfl (h.2.2 m)

end VerifiedCC.Spike.CodegenProof
