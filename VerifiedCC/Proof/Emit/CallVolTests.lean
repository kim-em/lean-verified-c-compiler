/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.QuietInTests
import VerifiedCC.Proof.Emit.SimCall
import VerifiedCC.Proof.Emit.SimCallIn

/-!
# Tests of the call push and the stack probes under volatile ranges (issue #998)

On the link `dL` of `LayoutVolTests`, whose volatile range is
`[0x402000, 0x402004)` (`dX`), off the stack.

* **The call push** (`call l` and `call R`). `push_granted`: from
  `rsp = 0x11008`, the push's one granted access is the 8-byte write
  `[0x11000, 0x11008)`, which avoids the range (`jumpWp_callRel`,
  `jumpWp_callReg`), and `push_label`: its label matches the empty block
  (`ECtx.quiet`). `push_stackLo`: in any placed context, a push from
  `stackLo + 8`, the lower boundary of the stack, avoids the ranges
  (`push_av`). `push_guard`: a push starting in the unmapped guard grants
  no access (the granted set is empty) and its one outcome is the refusal
  of its write (`jumpWp_callRel_none`, `jumpWp_callReg_none`).
* **The probes of a growth of 4097 bytes from `stackLo + 4096`**, in any
  placed context: after `sub rsp, 4096`, `probe_first`: the probe at
  `stackLo` reads one mapped byte, granted and avoiding the ranges
  (`wp_probeC`, `natAv_stack`), and its label matches the empty block;
  after `sub rsp, 1`, `probe_second`: the probe at `stackLo - 1` reads
  the unmapped guard, grants no access, and its one outcome is the
  refusal of its read (`wp_probe_none'`).
-/

namespace VerifiedCC.Proof.Emit.CallVolTests

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Proof.Emit.LayoutVolTests VerifiedCC.Proof.Emit.QuietInTests

/-! ### The call push -/

/-- The push's write, and nothing else, avoiding `dX`'s range. -/
def PushAv (a : DataAccess) : Prop :=
  a.span.lower.val = 0x11000 ∧ a.span.upper.val = 0x11008 ∧ SpanAvoid dX.volRanges a

theorem rsp8 {s : MachineData} (hsp : s.regs.get64 .rsp = 0x11008#64) : (s.regs.get64 .rsp - 8).toNat = 0x11000 := by
  rw [hsp]; decide

theorem pushAv : NatAv PushAv 0x11000 8 := fun a h1 h2 => ⟨h1, h2, by
  rw [dX_volRanges]; intro r hr; simp only [List.mem_singleton] at hr; subst hr; omega⟩

theorem push_granted {I : Image} {pc : Int64} {s : MachineData} {l : Kraken.Label} {R : Reg64}
    {old : List (BitVec 8)} (hsp : s.regs.get64 .rsp = 0x11008#64)
    (hr : readBytes (byte s.dmem) 0x11000 8 = some old) (hW : ∀ x, 0x11000 ≤ x → x < 0x11008 → ¬ I.ReadOnlyAt x)
    (hpl : I.canExec ⟨pc, pc + .ofNat (dirSize (callRel l))⟩) (hpr : I.canExec ⟨pc, pc + .ofNat (dirSize (callReg R))⟩) :
    JumpWpA I (fun _ => False) PushAv pc ⟨callRel l, dirSize (callRel l)⟩ (fun _ => True) s ∧
      JumpWpA I (fun _ => False) PushAv pc ⟨callReg R, dirSize (callReg R)⟩ (fun _ => True) s := by
  have e := rsp8 hsp
  exact ⟨jumpWp_callRel hpl (by rw [e]; exact hr) (by rw [e]; exact hW) (by rw [e]; exact pushAv) trivial,
    jumpWp_callReg hpr (by rw [e]; exact hr) (by rw [e]; exact hW) (by rw [e]; exact pushAv) trivial⟩

/-- The push's write is `wr 0x11000 8`; its label matches the empty block. -/
theorem push_label (al : Mx.Func → Assignment) (pl : Placement) {s : MachineData}
    (hsp : s.regs.get64 .rsp = 0x11008#64) (t : MachineState) (m' : Option DataMem) :
    DataAccess.write (accSpan (s.regs.get64 .rsp - 8) 8) = wr 0x11000 8 ∧
      LblBy (dE al pl).EM (Open.memLabel (dE al pl).I t m' [wr 0x11000 8]) [] := by
  refine ⟨by rw [hsp]; rfl, ECtx.quiet (E := dE al pl) (memLabel_quietIn _ t m' fun x hx => ?_)⟩
  rw [List.mem_singleton] at hx; subst hx
  exact (pushAv _ (by decide) (by decide)).2.2

/-- A push from the lower boundary of the stack avoids the ranges. -/
theorem push_stackLo {E : ECtx} (hP : Placed E) {d : MachineData}
    (hsp : (d.regs.get64 .rsp).toNat = E.I.base.stackLo + 8) (htop : E.I.base.stackLo + 8 ≤ E.I.base.top) :
    NatAv (SpanAvoid E.X.volRanges) (d.regs.get64 .rsp - 8).toNat 8 :=
  push_av hP hsp (Nat.le_refl _) htop

/-- A push starting in the unmapped guard grants nothing: its only outcome
is the refusal of its write. -/
theorem push_guard {I : Image} {pc : Int64} {s : MachineData} {l : Kraken.Label} {R : Reg64} {J : MachineState → Prop}
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rsp - 8).toNat 8 = none) (htop : byte s.dmem (2 ^ 64 - 1) = none)
    (hpl : I.canExec ⟨pc, pc + .ofNat (dirSize (callRel l))⟩) (hpr : I.canExec ⟨pc, pc + .ofNat (dirSize (callReg R))⟩) :
    JumpWpA I (· = .noWrite (accSpan (s.regs.get64 .rsp - 8) 8)) (fun _ => False) pc
        ⟨callRel l, dirSize (callRel l)⟩ J s ∧
      JumpWpA I (· = .noWrite (accSpan (s.regs.get64 .rsp - 8) 8)) (fun _ => False) pc
        ⟨callReg R, dirSize (callReg R)⟩ J s :=
  ⟨jumpWp_callRel_none hpl hr htop rfl, jumpWp_callReg_none hpr hr htop rfl⟩

/-! ### The probes of a growth of 4097 bytes -/

/-- The first probe, at `stackLo`, reads a mapped byte: granted, avoiding
the ranges, with a label matching the empty block. -/
theorem probe_first [Kraken.Labels] [SymbolResolver] {E : ECtx} (hP : Placed E) {s : MachineData}
    {p : Std.Rco Int64} {jmp : Int64 → MachineData → Effects} {bs : List (BitVec 8)}
    (hsp : (s.regs.get64 .rsp).toNat = E.I.base.stackLo) (htop : E.I.base.stackLo + 1 ≤ E.I.base.top)
    (hp : E.I.base.canExec p) (hr : readBytes (byte s.dmem) E.I.base.stackLo 1 = some bs)
    (t : MachineState) (m' : Option DataMem) :
    WpA E.I.base s.dmem (SpanAvoid E.X.volRanges) (fun _ => False) (fun _ => True)
        (Directive.interp (i64 (w := .W8) (.cmp (.mem (Ad .rsp 0)) (.imm (.int64 0)))) s p
          (fun d => .done ⟨d, 0⟩) jmp) ∧
      LblBy E.EM (Open.memLabel E.I t m' [.read (accSpan (s.regs.get64 .rsp) 1)]) [] := by
  have hav : NatAv (SpanAvoid E.X.volRanges) (s.regs.get64 .rsp).toNat 1 := by
    rw [hsp]; exact natAv_stack hP (Nat.le_refl _) htop
  refine ⟨wp_probeC hp (by rw [hsp]; exact hr) hav fun _ => ⟨trivial, trivial⟩, ECtx.quiet (memLabel_quietIn _ t m' ?_)⟩
  intro x hx; rw [List.mem_singleton] at hx; subst hx
  exact hav.read rfl (Nat.succ_le_of_lt (s.regs.get64 .rsp).isLt)

/-- The second probe, at `stackLo - 1`, reads the unmapped guard: no
access is granted, and its only outcome is the refusal of its read. -/
theorem probe_second [Kraken.Labels] [SymbolResolver] {I : Image} {s : MachineData} {p : Std.Rco Int64}
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects} {Q : MachineState → Prop}
    (hp : I.canExec p) (hr : readBytes (byte s.dmem) (s.regs.get64 .rsp).toNat 1 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none) :
    WpA I s.dmem (fun _ => False) (· = .noRead (accSpan (s.regs.get64 .rsp) 1)) Q
      (Directive.interp (i64 (w := .W8) (.cmp (.mem (Ad .rsp 0)) (.imm (.int64 0)))) s p next jmp) :=
  wp_probe_none' hp hr htop rfl

end VerifiedCC.Proof.Emit.CallVolTests
