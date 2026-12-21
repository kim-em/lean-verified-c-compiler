/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Machine

/-!
# Emission proof toolkit: a weakest precondition for Kraken effect trees

Adapted from the spike's `CodegenProof/Wp.lean`.

* `WpF I m F Q e`: every outcome of the effect tree `e` under the
  image's permissions for memory `m` is a successor state satisfying `Q`
  or a fault satisfying `F`, and no outcome is unimplemented (`WpF.out`).
* `AccA P A e`: every data access the effect tree is granted on the way
  to an outcome satisfies `A` (refused accesses contribute nothing,
  `AccA.out`).
* `WpA I m A F Q e`: both, `WpF` and `AccA` (`WpA.out`).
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

end VerifiedCC.Proof.Emit
