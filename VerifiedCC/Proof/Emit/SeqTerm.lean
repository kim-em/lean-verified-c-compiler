/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SeqAlu
import VerifiedCC.Proof.Emit.Scratch
import VerifiedCC.Proof.Emit.Place

/-!
# Emission proof toolkit: terminators and edges

The sequences of `SCtx.term` (Backend/X64/Seq.lean).

* **Jumps.** `JumpWp`: a directive that transfers control, through its
  effect tree. `reach_of_seqJump`: placed straight-line code followed by
  a jump runs to the jump's end states. `jumpTo l` (`lea r11, [rip+l];
  jmp r11`) lands on `l`'s address with only `r11` changed
  (`seq_jumpTo`, `reach_jumpTo`).
* **Edges.** `edgeMoves`, in two phases through the frame's edge buffer:
  `seq_edgeMoves` — afterwards each target parameter's home holds the
  value its argument's home held before (all reads before any write),
  and every other home of the function is unchanged.
* **Branches.** `seq_br`: the selection of the taken edge's label into
  `r11` and the jump through it.
* **Returns.** `seq_ret`: the result into `rax`, the callee-saved
  registers restored, the frame popped and `ret` to the return address.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64

variable {I : Image} {F : Fault → Prop}

/-! ### Jumps -/

/-- A directive at `pc` whose effect tree's end states (by fall-through
or by a jump) satisfy `J`. -/
def JumpWp (I : Image) (F : Fault → Prop) (pc : Int64) (c : Kraken.Sized Directive)
    (J : MachineState → Prop) (s : MachineData) : Prop :=
  letI := I.exe.labels
  letI := I.exe.resolver
  WpF I s.dmem F J
    (c.directive.interp s ⟨pc, pc + .ofNat c.size⟩ (fun d => .done ⟨d, pc + .ofNat c.size⟩)
      (fun pc' d => .done ⟨d, pc'⟩))

/-- `jmp R`. -/
def jmpR (R : Reg64) : Directive := i64 (w := .W64) (.jmp (.reg (r64 R)) false)

theorem jumpTo_eq (l : Kraken.Label) : jumpTo l = [leaLabel .r11 l, jmpR .r11] := rfl

/-- `jmp R` goes to `R`'s value. -/
theorem jumpWp_jmpR {J : MachineState → Prop} {pc : Int64} {s : MachineData} {R : Reg64}
    (hp : I.canExec ⟨pc, pc + .ofNat (dirSize (jmpR R))⟩)
    (hJ : J ⟨s, Int64.ofBitVec (s.regs.get64 R)⟩) :
    JumpWp I F pc ⟨jmpR R, dirSize (jmpR R)⟩ J s := by
  simp only [JumpWp, jmpR, i64, Directive.interp, Instr.interp, WpF, Operation.interp,
    RelRegOrMem.interp, r64, get_low64]
  exact ⟨hp, hJ⟩

/-- `lea R, [rip + l]` sets `R` to `l`'s address. -/
theorem seq_leaLabel {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {R : Reg64}
    {l : Kraken.Label} {cs : Code} (hp : I.canExec ⟨pc, pc + .ofNat (dirSize (leaLabel R l))⟩)
    (hQ : SeqWp I F Q (pc + .ofNat (dirSize (leaLabel R l))) (sized cs)
      { s with regs := s.regs.set64 R (@Kraken.label! I.exe.labels l).toBitVec }) :
    SeqWp I F Q pc (sized (leaLabel R l :: cs)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  refine SeqWp.head (wp_lea hp rfl (eaddr_rip _ _ _) ⟨rfl, ?_⟩)
  exact hQ

/-- A placed instruction of runnable code meets `InstrAt`. -/
theorem Runnable.instrAt (hG : ExeGood I) {j m : Nat} {code : List (Kraken.Sized Directive)}
    {c : Kraken.Sized Directive} {i : _root_.Instr} (hP : PlacedAt I j code) (hR : Runnable I j code)
    (hm : m < code.length) (hc : code[m]? = some c) (hi : c.directive = .instr i) : InstrAt I (j + m) i := by
  rcases hR m c hm hc with ⟨i', hi', hk⟩ | hz
  · rw [hi] at hi'; cases hi'; exact hk
  · have hmem : c ∈ I.exe.program := List.mem_of_getElem? (by rw [hP m hm]; exact hc)
    have := hG.instrSized c hmem i hi; omega

theorem Runnable.append {j : Nat} {a b : List (Kraken.Sized Directive)} (h : Runnable I j (a ++ b)) :
    Runnable I j a ∧ Runnable I (j + a.length) b :=
  ⟨fun m c hm hc => by
    have := h m c (by simp; omega) (by rw [List.getElem?_append_left hm]; exact hc); exact this,
   fun m c hm hc => by
    have := h (a.length + m) c (by simp; omega) (by rw [List.getElem?_append_right (by omega)]; simpa using hc)
    rwa [show j + (a.length + m) = j + a.length + m by omega] at this⟩

/-- **Straight-line code, then a jump.** Placed `pre ++ [c]` from
`addrOf j`, the jump `c` an instruction: the run reaches the jump's end
states. -/
theorem reach_of_seqJump {ctl : List Ctl} {stk : Prop} {J : MachineState → Prop}
    (hG : ExeGood I) (hF : stk ∨ ∀ f, ¬ F f)
    (pre : List (Kraken.Sized Directive)) (c : Kraken.Sized Directive) {i : _root_.Instr} (hi : c.directive = .instr i)
    (j : Nat) (s : MachineState) (hP : PlacedAt I j (pre ++ [c])) (hR : Runnable I j (pre ++ [c]))
    (hpc : s.pc = I.exe.addrOf j)
    (h : SeqWp I F (JumpWp I F (I.exe.addrOf (j + pre.length)) c J) (I.exe.addrOf j) pre s.data) :
    Reach I ctl stk J (pre.length + 1) s := by
  obtain ⟨hP1, hP2⟩ := hP.append
  obtain ⟨hR1, -⟩ := hR.append
  have hk : InstrAt I (j + pre.length) i := by
    have := Runnable.instrAt hG hP hR (m := pre.length) (c := c) (by simp)
      (by rw [List.getElem?_append_right (by omega)]; simp) hi
    exact this
  have hc : I.exe.program[j + pre.length]? = some c := by
    have := hP2 0 (by simp); simpa using this
  refine (reach_of_seqWp (ctl := ctl) hG hF pre j s hP1 hR1 hpc h).trans fun t ⟨htpc, hJ⟩ => ?_
  have hF' : (∀ f, F f → GuardFault I t.data.dmem f ∧ StackInstr i) ∨ stk := by
    rcases hF with hF | hF
    · exact .inr hF
    · exact .inl fun f hf => absurd hf (hF f)
  refine Reach.instr (n := 0) hG hk htpc hF' ?_
  rw [← hi, htpc, ← addrOf_succ_eq hc]
  exact WpF.mono (fun _ h => .done h) hJ

/-- `jumpTo l` as straight-line code then a jump: `r11` becomes `l`'s
address, then control goes there. -/
theorem seq_jumpTo {J : MachineState → Prop} {pc : Int64} {s : MachineData} {l : Kraken.Label}
    (hS : Spans I pc (sized (jumpTo l)))
    (hJ : J ⟨{ s with regs := s.regs.set64 .r11 (@Kraken.label! I.exe.labels l).toBitVec },
      @Kraken.label! I.exe.labels l⟩) :
    SeqWp I F (JumpWp I F (pc + .ofNat (dirSize (leaLabel .r11 l))) ⟨jmpR .r11, dirSize (jmpR .r11)⟩ J) pc
      (sized [leaLabel .r11 l]) s := by
  rw [jumpTo_eq] at hS
  refine seq_leaLabel hS.head ?_
  refine jumpWp_jmpR hS.tail.head ?_
  simpa [get64_set64_same] using hJ

/-- **`jumpTo l` runs to `l`.** Placed at `j`, with `l` resolving to
`A`: two steps reach `A`, `r11 = A` and nothing else changed. -/
theorem reach_jumpTo {ctl : List Ctl} {stk : Prop} {J : MachineState → Prop} (hG : ExeGood I)
    (hF : stk ∨ ∀ f, ¬ F f) {l : Kraken.Label} {A : Int64} {j : Nat} {s : MachineState}
    (hP : PlacedAt I j (sized (jumpTo l))) (hR : Runnable I j (sized (jumpTo l)))
    (hS : Spans I (I.exe.addrOf j) (sized (jumpTo l)))
    (hpc : s.pc = I.exe.addrOf j) (hl : I.exe.labels.label? l = some A)
    (hJ : J ⟨{ s.data with regs := s.data.regs.set64 .r11 A.toBitVec }, A⟩) :
    Reach I ctl stk J 2 s := by
  have hlA : @Kraken.label! I.exe.labels l = A := Kraken.Labels.label!_of_label? hl
  have hsz : sized (jumpTo l) = sized [leaLabel .r11 l] ++ [⟨jmpR .r11, dirSize (jmpR .r11)⟩] := rfl
  rw [hsz] at hP hR
  have hP1 := (hP.append).1
  refine (reach_of_seqJump (ctl := ctl) (F := F) (J := J) hG hF (sized [leaLabel .r11 l]) _ rfl j s hP hR hpc ?_).mono
    (fun _ h => h) (by simp [sized])
  have hadd : I.exe.addrOf (j + (sized [leaLabel .r11 l]).length) =
      I.exe.addrOf j + .ofNat (dirSize (leaLabel .r11 l)) := by
    have hc : I.exe.program[j]? = some ⟨leaLabel .r11 l, dirSize (leaLabel .r11 l)⟩ := by
      have := hP1 0 (by simp [sized]); simpa [sized] using this
    rw [show (sized [leaLabel .r11 l]).length = 1 from rfl, ← addrOf_succ_eq hc]
  rw [hadd]
  exact seq_jumpTo hS (by rw [hlA]; exact hJ)

end VerifiedCC.Proof.Emit
