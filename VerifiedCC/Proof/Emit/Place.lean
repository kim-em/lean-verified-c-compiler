/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Run
import VerifiedCC.Proof.Emit.Exec

/-!
# Emission proof toolkit: placed straight-line code runs

The bridge from `SeqWp` (straight-line code, run directive by directive
from an address) to `Reach` (the machine's runs). Sized `code` placed at
indices `[j, j + code.length)` of the image's executable (`PlacedAt`),
each directive an instruction meeting `InstrAt` or of size zero, runs from
`addrOf j` to `addrOf (j + code.length)`, taking at most one step per
directive (`reach_of_seqWp`).

Faults: the `SeqWp`'s fault predicate `F` is a fixed predicate while a
guard fault depends on the memory at its step, so the multi-directive
bridge takes either the stuck flag or a fault-free `F` (`¬ F f` for every
`f`, which `SeqWp.monoF` reaches from `F := fun _ => False`). A stack
probe that may fault in the guard is one instruction: `reach_of_step1`
takes it with `F` the guard faults of the memory at that step, and
`Reach.trans` / `Reach.then1` compose it with the rest.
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

/-- Every directive of the placed code is an instruction meeting
`InstrAt` or has size zero. -/
def Runnable (I : Image) (j : Nat) (code : List (Kraken.Sized Directive)) : Prop :=
  ∀ m, ∀ c, m < code.length → code[m]? = some c →
    (∃ i, c.directive = .instr i ∧ InstrAt I (j + m) i) ∨ c.size = 0

theorem Runnable.cons {j : Nat} {c : Kraken.Sized Directive} {cs : List (Kraken.Sized Directive)}
    (h : Runnable I j (c :: cs)) :
    ((∃ i, c.directive = .instr i ∧ InstrAt I j i) ∨ c.size = 0) ∧ Runnable I (j + 1) cs :=
  ⟨by simpa using h 0 c (by simp) rfl, fun m c' hm hc' => by
    have := h (m + 1) c' (by simp; omega) (by simpa using hc')
    rwa [show j + (m + 1) = j + 1 + m by omega] at this⟩

/-- **Placed straight-line code runs.** From `addrOf j`, code placed at
`[j, j + code.length)` whose `SeqWp` holds reaches `addrOf (j +
code.length)` with `Q`, in at most `code.length` steps; it faults only in
the guard, and fails only when `stk` holds. -/
theorem reach_of_seqWp {ctl : List Ctl} {stk : Prop} {F : Fault → Prop} {Q : MachineData → Prop}
    (hG : ExeGood I) (hF : stk ∨ ∀ f, ¬ F f) :
    ∀ (code : List (Kraken.Sized Directive)) (j : Nat) (s : MachineState),
      PlacedAt I j code → Runnable I j code → s.pc = I.exe.addrOf j →
      SeqWp I F Q (I.exe.addrOf j) code s.data →
      Reach I ctl stk (fun t => t.pc = I.exe.addrOf (j + code.length) ∧ Q t.data) code.length s
  | [], j, s, _, _, hpc, h => .done ⟨by simpa using hpc, h⟩
  | c :: cs, j, s, hP, hR, hpc, h => by
    obtain ⟨hc, hP'⟩ := hP.cons
    obtain ⟨hk, hR'⟩ := hR.cons
    have hnext := addrOf_succ_eq hc
    have ih := reach_of_seqWp (ctl := ctl) (Q := Q) hG hF cs (j + 1)
    rw [show j + (c :: cs).length = j + 1 + cs.length by simp; omega]
    simp only [SeqWp, Step1] at h
    rw [hnext] at h
    rcases hk with ⟨i, hi, hk⟩ | hz
    · -- an instruction: one machine step
      rw [List.length_cons]
      refine Reach.instr (F := F) hG hk hpc ?_ ?_
      · rcases hF with hF | hF
        · exact .inr hF
        · exact .inl fun f hf => absurd hf (hF f)
      · rw [← hi, hpc]
        exact WpF.mono (fun t ht => ih t hP' hR' ht.1 ht.2) h
    · -- a zero-size directive: inert, no machine step
      have hm : c ∈ I.exe.program := List.mem_of_getElem? hc
      have hinert := hG.inert c hm hz
      rw [hinert] at h
      simp only [WpF] at h
      have hpc' : s.pc = I.exe.addrOf (j + 1) := by rw [hpc, ← hnext, hz]; simp
      exact (ih s hP' hR' hpc' h.2).mono (fun _ h => h) (by simp)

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
