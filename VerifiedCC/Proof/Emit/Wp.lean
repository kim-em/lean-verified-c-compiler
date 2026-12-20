/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Machine

/-!
# Emission proof toolkit: a weakest precondition for Kraken effect trees

A copy of the spike's `CodegenProof/Wp.lean` (unchanged there).

`Wp I m Q e`: every outcome of the effect tree `e` under the image's
permissions for memory `m` is a successor state satisfying `Q` or a guard fault, and no
outcome is unimplemented. One instruction step whose effect tree satisfies
`Wp` is a silent step of `X64.Step` into `Q` (or the guard fault), and some
such step exists (`steps_of_wp`).
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Target VerifiedCC.Target.X64

/-- Every outcome of the effect tree, under the permissions of memory `m`,
is a state in `Q` or a fault satisfying `F`. -/
def WpF (I : Image) (m : DataMem) (F : Fault → Prop) (Q : MachineState → Prop) : Effects → Prop
  | .done s => Q s
  | @Kraken.Effects.undefined _ α _ ret => ∀ a : α, WpF I m F Q (ret a)
  | .require_read_access span ok =>
      ((I.perms m).read span → WpF I m F Q (ok ())) ∧ (¬ (I.perms m).read span → F (.noRead span))
  | .require_write_access span ok =>
      ((I.perms m).write span → WpF I m F Q (ok ())) ∧ (¬ (I.perms m).write span → F (.noWrite span))
  | .require_exec_access span ok => I.canExec span ∧ WpF I m F Q (ok ())
  | .nonmem_load m' addr bits _ => F (.unmappedLoad m' addr bits)
  | @Kraken.Effects.nonmem_store _ m' addr bits _ _ => F (.unmappedStore m' addr bits)
  | _ => False

/-- Every outcome of the effect tree is a state in `Q` or a guard fault. -/
abbrev Wp (I : Image) (m : DataMem) (Q : MachineState → Prop) : Effects → Prop := WpF I m (GuardFault I m) Q

theorem WpF.out {I : Image} {m : DataMem} {F : Fault → Prop} {Q : MachineState → Prop} {e : Effects}
    {o : Outcome MachineData} (hw : WpF I m F Q e) (ho : Out (I.perms m) e o) :
    (∀ s, o = .next s → Q s) ∧ (∀ f, o = .fault f → F f) ∧ (∀ m, o ≠ .unimplemented m) := by
  induction ho with
  | done s =>
    simp only [WpF] at hw
    exact ⟨fun _ h => by cases h; exact hw, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | unimplemented | gpUnaligned | divide | invalidOpcode | halt | unalignedSp | breakpoint | pacFail =>
    simp [WpF] at hw
  | readBad h | writeBad h =>
    simp only [WpF] at hw
    exact ⟨fun _ h => (by cases h), fun _ e => by cases e; exact hw.2 h, fun _ h => (by cases h)⟩
  | execBad h => simp only [WpF] at hw; exact absurd hw.1 h
  | nonmemLoad | nonmemStore =>
    simp only [WpF] at hw
    exact ⟨fun _ h => (by cases h), fun _ h => by cases h; exact hw, fun _ h => (by cases h)⟩
  | undefined ret a _ ih => simp only [WpF] at hw; exact ih (hw a)
  | readOk h _ ih | writeOk h _ ih => simp only [WpF] at hw; exact ih (hw.1 h)
  | execOk _ _ ih => simp only [WpF] at hw; exact ih hw.2

/-- No outcome of an effect tree satisfying `WpF` is the invalid-opcode
exception (`ud2`'s, the target's trap). -/
theorem WpF.ne_invalidOpcode {I : Image} {m : DataMem} {F : Fault → Prop} {Q : MachineState → Prop} {e : Effects}
    {o : Outcome MachineData} (hw : WpF I m F Q e) (ho : Out (I.perms m) e o) : o ≠ .fault .invalidOpcode := by
  induction ho with
  | done s => intro he; cases he
  | unimplemented | gpUnaligned | divide | invalidOpcode | halt | unalignedSp | breakpoint | pacFail =>
    simp [WpF] at hw
  | readBad _ | writeBad _ | execBad _ | nonmemLoad | nonmemStore => intro he; cases he
  | undefined ret a _ ih => simp only [WpF] at hw; exact ih (hw a)
  | readOk h _ ih | writeOk h _ ih => simp only [WpF] at hw; exact ih (hw.1 h)
  | execOk _ _ ih => simp only [WpF] at hw; exact ih hw.2

theorem WpF.mono {I : Image} {m : DataMem} {F : Fault → Prop} {Q Q' : MachineState → Prop}
    (hQ : ∀ s, Q s → Q' s) {e : Effects} (h : WpF I m F Q e) : WpF I m F Q' e := by
  induction e with
  | done => exact hQ _ h
  | @undefined α _ ret ih => simp only [WpF] at h ⊢; exact fun a => ih a (h a)
  | require_read_access _ _ ih | require_write_access _ _ ih =>
    simp only [WpF] at h ⊢; exact ⟨fun hp => ih () (h.1 hp), h.2⟩
  | require_exec_access _ _ ih => simp only [WpF] at h ⊢; exact ⟨h.1, ih () h.2⟩
  | _ => exact h

/-! ### Granted accesses

`AccA P A e`: every data access of the effect tree `e` that the
permissions `P` grant satisfies `A`. Each permission request gates its
continuation: `AccA` constrains what follows a read, write or fetch only
where `P` grants it, as the outcomes do (`Out`, `OutA`), so a refused
request (a denied fetch included) contributes no access and stops the
tree. The accesses `OutA` lists, which label the open process's step
(`Open.memLabel`), satisfy `A` (`AccA.out`).
`WpA` is `WpF` with it. With `A` the avoidance of the volatile ranges
(`SpanAvoid`, `OpenRun.lean`), a step whose effect tree satisfies `WpA`
has a label quiet in them (`QuietIn`), which the boundary relation
matches to no event (`ECtx.quiet`, issue #998). -/

/-- Every data access of the effect tree that the permissions `P` grant
satisfies `A`: past each read, write or fetch request only where `P`
grants it (a refused request ends the tree's outcomes). -/
def AccA (P : Perms) (A : DataAccess → Prop) : Effects → Prop
  | @Kraken.Effects.undefined _ α _ ret => ∀ a : α, AccA P A (ret a)
  | .require_read_access span ok => P.read span → A (.read span) ∧ AccA P A (ok ())
  | .require_write_access span ok => P.write span → A (.write span) ∧ AccA P A (ok ())
  | .require_exec_access span ok => P.exec span → AccA P A (ok ())
  | _ => True

/-- The accesses `OutA` lists satisfy `A`. -/
theorem AccA.out {P : Perms} {A : DataAccess → Prop} {e : Effects} {o : Outcome MachineData}
    {accs : List DataAccess} (hA : AccA P A e) (ho : OutA P e o accs) : ∀ a ∈ accs, A a := by
  induction ho with
  | undefined ret a _ ih => simp only [AccA] at hA; exact ih (hA a)
  | readOk h _ ih | writeOk h _ ih =>
    simp only [AccA] at hA
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (hA h).1
    · exact ih (hA h).2 x hx
  | execOk h _ ih => simp only [AccA] at hA; exact ih (hA h)
  | _ => intro _ hx; cases hx

theorem AccA.mono {P : Perms} {A A' : DataAccess → Prop} (hA : ∀ a, A a → A' a) {e : Effects}
    (h : AccA P A e) : AccA P A' e := by
  induction e with
  | @undefined α _ ret ih => simp only [AccA] at h ⊢; exact fun a => ih a (h a)
  | require_read_access _ _ ih | require_write_access _ _ ih =>
    simp only [AccA] at h ⊢; exact fun hp => ⟨hA _ (h hp).1, ih () (h hp).2⟩
  | require_exec_access _ _ ih => simp only [AccA] at h ⊢; exact fun hp => ih () (h hp)
  | _ => trivial

/-- Every effect tree meets a condition every access meets. -/
theorem AccA.of_all {P : Perms} {A : DataAccess → Prop} (hA : ∀ a, A a) (e : Effects) : AccA P A e := by
  induction e with
  | @undefined α _ ret ih => simp only [AccA]; exact fun a => ih a
  | require_read_access _ _ ih | require_write_access _ _ ih =>
    simp only [AccA]; exact fun _ => ⟨hA _, ih ()⟩
  | require_exec_access _ _ ih => simp only [AccA]; exact fun _ => ih ()
  | _ => trivial

/-- `WpF`, and every access the permissions grant satisfies `A`. -/
def WpA (I : Image) (m : DataMem) (A : DataAccess → Prop) (F : Fault → Prop) (Q : MachineState → Prop)
    (e : Effects) : Prop :=
  WpF I m F Q e ∧ AccA (I.perms m) A e

theorem WpA.out {I : Image} {m : DataMem} {A : DataAccess → Prop} {F : Fault → Prop} {Q : MachineState → Prop}
    {e : Effects} {o : Outcome MachineData} {accs : List DataAccess} (hw : WpA I m A F Q e)
    (ho : OutA (I.perms m) e o accs) :
    (∀ a ∈ accs, A a) ∧ (∀ s, o = .next s → Q s) ∧ (∀ f, o = .fault f → F f) ∧ (∀ m, o ≠ .unimplemented m) :=
  ⟨hw.2.out ho, WpF.out hw.1 ho.out⟩

theorem WpA.mono {I : Image} {m : DataMem} {A : DataAccess → Prop} {F : Fault → Prop} {Q Q' : MachineState → Prop}
    (hQ : ∀ s, Q s → Q' s) {e : Effects} (h : WpA I m A F Q e) : WpA I m A F Q' e :=
  ⟨h.1.mono hQ, h.2⟩

theorem WpA.monoA {I : Image} {m : DataMem} {A A' : DataAccess → Prop} {F : Fault → Prop} {Q : MachineState → Prop}
    (hA : ∀ a, A a → A' a) {e : Effects} (h : WpA I m A F Q e) : WpA I m A' F Q e :=
  ⟨h.1, h.2.mono hA⟩

/-- **The bridge**: `WpF` is `WpA` for a condition every access meets. -/
theorem WpA.of_wpF {I : Image} {m : DataMem} {A : DataAccess → Prop} {F : Fault → Prop} {Q : MachineState → Prop}
    (hA : ∀ a, A a) {e : Effects} (h : WpF I m F Q e) : WpA I m A F Q e :=
  ⟨h, AccA.of_all hA e⟩

/-- A pc where the boundary does not intercept and an instruction may be
fetched. -/
def Plain (I : Image) (pc : Int64) : Prop :=
  ¬ Intercepted I pc ∧ Fetch I pc

/-- Every step of an instruction whose effects satisfy `WpF` is silent and
lands in `Q`, faults in the guard, or records a fault `f` satisfying `F`
that is not a permitted stack exhaustion (`failHw`). -/
theorem steps_all {I : Image} {F : Fault → Prop} {Q : MachineState → Prop} {s : MachineState} {ctl : List Ctl}
    (hp : ¬ Intercepted I s.pc) (hw : WpF I s.data.dmem F Q (Executable.step I.exe s .done)) :
    ∀ l t', X64.Step I (.run s ctl) l t' → l = none ∧ (t' = .fault ∨
      (∃ f, F f ∧ ¬ (GuardFault I s.data.dmem f ∧ StackFaultAt I s.pc s.data.regs f) ∧ t' = .failHw s f) ∨
      ∃ s', t' = XState.run s' ctl ∧ Q s') := by
  intro l t' h
  cases h with
  | exec _ _ ho => exact ⟨rfl, Or.inr (Or.inr ⟨_, rfl, (WpF.out hw ho).1 _ rfl⟩)⟩
  | guard => exact ⟨rfl, Or.inl rfl⟩
  | hwFault _ _ ho hn => exact ⟨rfl, Or.inr (Or.inl ⟨_, (WpF.out hw ho).2.1 _ rfl, hn, rfl⟩)⟩
  | unimpl _ _ ho => exact absurd rfl ((WpF.out hw ho).2.2 _)
  | extCall h1 _ h3 => exact absurd (Or.inr ⟨_, _, h1, h3⟩) hp
  | retOut h1 => exact absurd (Or.inl h1) hp

/-- A stack-access step whose effects satisfy `Wp`: every step is silent and
lands in `Q` or faults in the guard, and a step exists. -/
theorem steps_of_wp {I : Image} {Q : MachineState → Prop} {s : MachineState} {ctl : List Ctl}
    (hp : Plain I s.pc) (hst : StackAccessAt I s.pc) (hw : Wp I s.data.dmem Q (Executable.step I.exe s .done)) :
    (∀ l t', X64.Step I (.run s ctl) l t' → l = none ∧ (t' = .fault ∨ ∃ s', t' = XState.run s' ctl ∧ Q s')) ∧
      ∃ t', X64.Step I (.run s ctl) none t' := by
  refine ⟨fun l t' h => ?_, ?_⟩
  · cases h with
    | exec _ _ ho => exact ⟨rfl, Or.inr ⟨_, rfl, (WpF.out hw ho).1 _ rfl⟩⟩
    | guard => exact ⟨rfl, Or.inl rfl⟩
    | hwFault _ _ ho hn => exact absurd ⟨(WpF.out hw ho).2.1 _ rfl, hst.fault _ _⟩ hn
    | unimpl _ _ ho => exact absurd rfl ((WpF.out hw ho).2.2 _)
    | extCall h1 _ h3 => exact absurd (Or.inr ⟨_, _, h1, h3⟩) hp.1
    | retOut h1 => exact absurd (Or.inl h1) hp.1
  · obtain ⟨o, ho⟩ := Out.exists (I.perms s.data.dmem) (Executable.step I.exe s .done)
    have := WpF.out hw ho
    match o, this with
    | .next s', h => exact ⟨_, .exec hp.1 hp.2 ho⟩
    | .fault f, h => exact ⟨_, .guard hp.1 hp.2 ho (h.2.1 f rfl) (hst.fault _ _)⟩
    | .unimplemented m, h => exact absurd rfl (h.2.2 m)

end VerifiedCC.Proof.Emit
