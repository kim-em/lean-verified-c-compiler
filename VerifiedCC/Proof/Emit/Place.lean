/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Run
import VerifiedCC.Proof.Emit.Exec

/-!
# Emission proof toolkit: placed code

Sized `code` placed at indices `[j, j + code.length)` of the image's
executable (`PlacedAt`), and the weakening of a weakest precondition's
fault predicate (`WpF.monoF`, `SeqWp.monoF`, and their `A` forms). The
open process runs placed code in `OpenRun.lean` (`oreach_of_seqWpA`). A
stack probe that may fault in the guard is one instruction:
`reach_of_step1` takes it with `F` the guard faults of the memory at
that step.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Target VerifiedCC.Target.X64

variable {I : Image}

theorem WpF.monoF {m : DataMem} {F F' : Fault → Prop} {Q : MachineState → Prop}
    (hF : ∀ f, F f → F' f) {e : Effects} (h : WpF I m F Q e) : WpF I m F' Q e := by
  induction e with
  | done => exact h
  | @undefined α _ ret ih => simp only [WpF] at h ⊢; exact fun a => ih a (h a)
  | require_read_access _ _ ih | require_write_access _ _ ih =>
    simp only [WpF] at h ⊢; exact ⟨fun hp => ih () (h.1 hp), fun hn => hF _ (h.2 hn)⟩
  | require_exec_access _ _ ih => simp only [WpF] at h ⊢; exact ⟨h.1, ih () h.2⟩
  | nonmem_load => simp only [WpF] at h ⊢; exact hF _ h
  | nonmem_store => simp only [WpF] at h ⊢; exact hF _ h
  | _ => exact h

theorem SeqWp.monoF {F F' : Fault → Prop} (hF : ∀ f, F f → F' f) {Q : MachineData → Prop} :
    ∀ {pc : Int64} {code : List (Kraken.Sized Directive)} {s : MachineData},
      SeqWp I F Q pc code s → SeqWp I F' Q pc code s
  | _, [], _, h => h
  | _, _ :: _, _, h => WpF.monoF hF (WpF.mono (fun _ h => ⟨h.1, SeqWp.monoF hF h.2⟩) h)

theorem WpA.monoF {m : DataMem} {A : DataAccess → Prop} {F F' : Fault → Prop} {Q : MachineState → Prop}
    (hF : ∀ f, F f → F' f) {e : Effects} (h : WpA I m A F Q e) : WpA I m A F' Q e :=
  ⟨WpF.monoF hF h.1, h.2⟩

theorem SeqWpA.monoF {A : DataAccess → Prop} {F F' : Fault → Prop} (hF : ∀ f, F f → F' f)
    {Q : MachineData → Prop} :
    ∀ {pc : Int64} {code : List (Kraken.Sized Directive)} {s : MachineData},
      SeqWpA I F A Q pc code s → SeqWpA I F' A Q pc code s
  | _, [], _, h => h
  | _, _ :: _, _, h => WpA.monoF hF (WpA.mono (fun _ h => ⟨h.1, SeqWpA.monoF hF h.2⟩) h)

/-- `code` sits at indices `[j, j + code.length)` of the executable. -/
def PlacedAt (I : Image) (j : Nat) (code : List (Kraken.Sized Directive)) : Prop :=
  ∀ m, m < code.length → I.exe.program[j + m]? = code[m]?

theorem PlacedAt.cons {j : Nat} {c : Kraken.Sized Directive} {cs : List (Kraken.Sized Directive)}
    (h : PlacedAt I j (c :: cs)) : I.exe.program[j]? = some c ∧ PlacedAt I (j + 1) cs :=
  ⟨by simpa using h 0 (by simp), fun m hm => by
    have := h (m + 1) (by simp; omega); rw [show j + 1 + m = j + (m + 1) by omega, this]; simp⟩

theorem PlacedAt.append {j : Nat} {a b : List (Kraken.Sized Directive)} (h : PlacedAt I j (a ++ b)) :
    PlacedAt I j a ∧ PlacedAt I (j + a.length) b :=
  ⟨fun m hm => by rw [h m (by simp; omega), List.getElem?_append_left hm],
   fun m hm => by
    rw [show j + a.length + m = j + (a.length + m) by omega, h _ (by simp; omega),
      List.getElem?_append_right (by omega)]; simp⟩

/-- **One placed instruction**, from its `Step1` (for a stack probe, with
`F` the guard faults of the memory at that step). -/
theorem reach_of_step1 {ctl : List Ctl} {stk : Prop} {F : Fault → Prop} {R : MachineState → Prop}
    {k : MachineData → Prop} {j : Nat} {i : Instr} {c : Kraken.Sized Directive} {s : MachineState} {n : Nat}
    (hG : ExeGood I) (hc : I.exe.program[j]? = some c) (hi : c.directive = .instr i) (hk : InstrAt I j i)
    (hpc : s.pc = I.exe.addrOf j)
    (hF : (∀ f, F f → GuardFault I s.data.dmem f ∧ StackInstr i) ∨ stk)
    (h : Step1 I F (I.exe.addrOf j) c k s.data)
    (hR : ∀ t, t.pc = I.exe.addrOf (j + 1) → k t.data → Reach I ctl stk R n t) :
    Reach1 I ctl stk R n s := by
  simp only [Step1] at h
  rw [addrOf_succ_eq hc] at h
  refine Reach.instr1 hG hk hpc hF ?_
  rw [← hi, hpc]
  exact WpF.mono (fun t ht => hR t ht.1 ht.2) h

/-- A label of the placed code resolves to its address, under unique
labels in the executable. -/
theorem label_placed {j m : Nat} {code : List (Kraken.Sized Directive)} {l : Kraken.Label}
    {c : Kraken.Sized Directive} (hnd : (exeLabels I.exe).Nodup) (hP : PlacedAt I j code)
    (hm : m < code.length) (hc : code[m]? = some c) (hl : c.directive = .label l) :
    I.exe.labels.label? l = some (I.exe.addrOf (j + m)) :=
  label_at hnd (by rw [hP m hm]; exact hc) hl

end VerifiedCC.Proof.Emit
