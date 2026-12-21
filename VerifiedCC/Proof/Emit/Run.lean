/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Wp
import VerifiedCC.Proof.Emit.Bytes
import VerifiedCC.Backend.X64.Emit

/-!
# Emission proof toolkit: running straight-line code

`SeqWp I F Q pc code s`: running the sized directives `code`, laid out
from address `pc`, from machine data `s`: every outcome of each
directive's Kraken interpretation (under the image's permissions for the
memory at that point, over all machine choices) falls through to the next
directive's address or is a fault satisfying `F`, and every state at the
end satisfies `Q`. Nothing here depends on how the code is placed in an
image; `Proof/Emit/Place.lean` (to come) turns `SeqWp` of code at its
place in a linked image into steps of the target lifting (`X64.Step`),
as the spike's `Reach.instr` does one instruction at a time.

Each `Mx` instruction's sequence is straight-line code (`Seq.lean`), so
its correctness is a `SeqWp` statement (`Proof/Emit/Seq*.lean`).
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64

/-- Directives with the sizes emission gives them. -/
def sized (c : Code) : List (Kraken.Sized Directive) := c.map fun d => ⟨d, dirSize d⟩

/-- The total size of laid-out code. -/
def codeSize (c : List (Kraken.Sized Directive)) : Nat := (c.map (·.size)).sum

/-- One directive at `pc`, then `k` from the next address. -/
def Step1 (I : Image) (F : Fault → Prop) (pc : Int64) (c : Kraken.Sized Directive)
    (k : MachineData → Prop) (s : MachineData) : Prop :=
  letI := I.exe.labels
  letI := I.exe.resolver
  WpF I s.dmem F (fun st => st.pc = pc + .ofNat c.size ∧ k st.data)
    (c.directive.interp s ⟨pc, pc + .ofNat c.size⟩ (fun d => .done ⟨d, pc + .ofNat c.size⟩)
      (fun pc' d => .done ⟨d, pc'⟩))

/-- Straight-line code from `pc`: every directive falls through, faults
satisfy `F`, the end state satisfies `Q`. -/
def SeqWp (I : Image) (F : Fault → Prop) (Q : MachineData → Prop) :
    Int64 → List (Kraken.Sized Directive) → MachineData → Prop
  | _, [], s => Q s
  | pc, c :: cs, s => Step1 I F pc c (SeqWp I F Q (pc + .ofNat c.size) cs) s

variable {I : Image} {F : Fault → Prop}

theorem SeqWp.nil {Q : MachineData → Prop} {pc : Int64} {s : MachineData} (h : Q s) : SeqWp I F Q pc [] s := h

theorem Step1.mono {pc : Int64} {c : Kraken.Sized Directive} {k k' : MachineData → Prop}
    (hk : ∀ d, k d → k' d) {s : MachineData} (h : Step1 I F pc c k s) : Step1 I F pc c k' s :=
  WpF.mono (fun _ h => ⟨h.1, hk _ h.2⟩) h

theorem SeqWp.mono {Q Q' : MachineData → Prop} (hQ : ∀ d, Q d → Q' d) :
    ∀ {pc : Int64} {code : List (Kraken.Sized Directive)} {s : MachineData},
      SeqWp I F Q pc code s → SeqWp I F Q' pc code s
  | _, [], _, h => hQ _ h
  | _, _ :: _, _, h => Step1.mono (fun _ h' => SeqWp.mono hQ h') h

theorem int64_ofNat_add (a b : Nat) : (Int64.ofNat (a + b) : Int64) = Int64.ofNat a + Int64.ofNat b := by
  apply Int64.toBitVec_inj.mp
  simp [Int64.toBitVec_add]

/-- Running `a ++ b` is running `a`, then `b` from the end of `a`. -/
theorem SeqWp.append {Q : MachineData → Prop} :
    ∀ {pc : Int64} {a b : List (Kraken.Sized Directive)} {s : MachineData},
      SeqWp I F (SeqWp I F Q (pc + .ofNat (codeSize a)) b) pc a s → SeqWp I F Q pc (a ++ b) s
  | pc, [], b, s, h => by simpa [SeqWp, codeSize] using h
  | pc, c :: a, b, s, h => by
    refine Step1.mono (fun d hd => SeqWp.append (pc := pc + .ofNat c.size) ?_) h
    refine SeqWp.mono (fun d' h' => ?_) hd
    have : pc + Int64.ofNat c.size + Int64.ofNat (codeSize a) = pc + Int64.ofNat (codeSize (c :: a)) := by
      simp only [codeSize, List.map_cons, List.sum_cons, int64_ofNat_add, Int64.add_assoc]
    rwa [this]

theorem sized_append (a b : Code) : sized (a ++ b) = sized a ++ sized b := List.map_append

theorem sized_cons (d : Directive) (c : Code) : sized (d :: c) = ⟨d, dirSize d⟩ :: sized c := rfl

/-- Running `a ++ b` for code with emission's sizes. -/
theorem SeqWp.append' {Q : MachineData → Prop} {pc : Int64} {a b : Code} {s : MachineData}
    (h : SeqWp I F (SeqWp I F Q (pc + .ofNat (codeSize (sized a))) (sized b)) pc (sized a) s) :
    SeqWp I F Q pc (sized (a ++ b)) s := by
  rw [sized_append]; exact SeqWp.append h

/-- One directive whose effect tree, with fall-through continuation
`next`, satisfies `WpF` of the rest. -/
theorem SeqWp.cons {Q : MachineData → Prop} {pc : Int64} {c : Kraken.Sized Directive}
    {cs : List (Kraken.Sized Directive)} {s : MachineData}
    (h : Step1 I F pc c (SeqWp I F Q (pc + .ofNat c.size) cs) s) : SeqWp I F Q pc (c :: cs) s := h

/-- A label after straight-line code (a volatile access's label, before
its access instruction) is run as nothing: it has size zero and falls
through. -/
theorem SeqWp.snoc_label {Q : MachineData → Prop} {pc : Int64} {a : Code} {l : Kraken.Label} {s : MachineData}
    (h : SeqWp I F Q pc (sized a) s) : SeqWp I F Q pc (sized (a ++ [.label l])) s := by
  rw [sized_append]
  refine SeqWp.append (SeqWp.mono (fun d hd => ?_) h)
  simp only [sized, List.map, SeqWp, Step1, Directive.interp, WpF, dirSize]
  exact ⟨trivial, hd⟩

/-- Every directive of `code` laid out from `pc` may execute (the image's
execute permission covers its span). -/
def Spans (I : Image) : Int64 → List (Kraken.Sized Directive) → Prop
  | _, [] => True
  | pc, c :: cs => I.canExec ⟨pc, pc + .ofNat c.size⟩ ∧ Spans I (pc + .ofNat c.size) cs

theorem Spans.append : ∀ {pc : Int64} {a b : List (Kraken.Sized Directive)},
    Spans I pc (a ++ b) ↔ Spans I pc a ∧ Spans I (pc + .ofNat (codeSize a)) b
  | pc, [], b => by simp [Spans, codeSize]
  | pc, c :: a, b => by
    have ih := @Spans.append (pc + .ofNat c.size) a b
    have : pc + Int64.ofNat c.size + Int64.ofNat (codeSize a) = pc + Int64.ofNat (codeSize (c :: a)) := by
      simp only [codeSize, List.map_cons, List.sum_cons, int64_ofNat_add, Int64.add_assoc]
    simp only [List.cons_append, Spans, ih, this, and_assoc]

/-- `d` has the registers of `s` except possibly `rs`. -/
def RegsKeep (s d : MachineData) (rs : List Reg64) : Prop := ∀ r, r ∉ rs → d.regs.get64 r = s.regs.get64 r

/-- The low 64 bits of vector register `r` (`%xmm`r's, where an SSE
argument or result of up to 64 bits lies). -/
def xlo (d : MachineData) (r : RegMm) : BitVec 64 := (d.zmms.get512 r).setWidth 64

/-- `d` has the SSE argument registers of `s` (all of `%zmm0`-`%zmm7`,
whose low 128 bits are `%xmm0`-`%xmm7`, `xmmRegs`). -/
def ZKeep (s d : MachineData) : Prop := ∀ r ∈ xmmRegs, d.zmms.get512 r = s.zmms.get512 r

theorem ZKeep.refl (s : MachineData) : ZKeep s s := fun _ _ => rfl

theorem ZKeep.trans {s d e : MachineData} (h₁ : ZKeep s d) (h₂ : ZKeep d e) : ZKeep s e :=
  fun r hr => (h₂ r hr).trans (h₁ r hr)

/-- A state with `s`'s vector registers keeps them. -/
theorem ZKeep.of_eq {s d : MachineData} (h : d.zmms = s.zmms) : ZKeep s d := fun r _ => by rw [h]

/-- The effect of a sequence that computes in registers: memory and the
direction flag unchanged, registers outside `rs` unchanged, and the SSE
argument registers too (`ZKeep`; the flags and the other vector
registers arbitrary: the floating cores use `%xmm13`-`%xmm15`). -/
structure RegEffect (s d : MachineData) (rs : List Reg64) : Prop where
  regs : RegsKeep s d rs
  dmem : d.dmem = s.dmem
  df : d.df = s.df
  zmms : ZKeep s d

theorem RegsKeep.refl (s : MachineData) (rs : List Reg64) : RegsKeep s s rs := fun _ _ => rfl

theorem RegsKeep.trans {s d e : MachineData} {rs : List Reg64} (h₁ : RegsKeep s d rs) (h₂ : RegsKeep d e rs) :
    RegsKeep s e rs := fun r hr => (h₂ r hr).trans (h₁ r hr)

theorem RegsKeep.mono {s d : MachineData} {rs rs' : List Reg64} (h : RegsKeep s d rs) (hs : ∀ r ∈ rs, r ∈ rs') :
    RegsKeep s d rs' := fun r hr => h r fun h' => hr (hs r h')

end VerifiedCC.Proof.Emit
