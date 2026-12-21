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

* **The call push** (`call l` and `call R`), from `rsp = 0x11008`.
  `push_granted`: every access the push is granted is of
  `[0x11000, 0x11008)` and avoids the range (`jumpWp_callRel`,
  `jumpWp_callReg`). `push_accs`: every run of either call to a successor
  makes exactly one access, the write of that span (`outA_callRel`,
  `outA_callReg`). `push_label`: the step's label (`memLabel` of the
  pre-state, the successor's memory and the outcome's accesses) is the
  memory event `[.write 0x11000 8 bytes]`, the bytes the successor's,
  and matches the empty block (`ECtx.quiet`). `push_stackLo`: in any placed context, a push from
  `stackLo + 8`, the lower boundary of the stack, avoids the ranges
  (`push_av`). `push_guard`: a push starting in the unmapped guard grants
  no access (the granted set is empty) and its one outcome is the refusal
  of its write (`jumpWp_callRel_none`, `jumpWp_callReg_none`).
* **The probes of a growth of 4097 bytes from `stackLo + 4096`**, in any
  placed context: after `sub rsp, 4096`, `probe_first`: the probe at
  `stackLo` reads one mapped byte, granted and avoiding the ranges
  (`wp_probeC`, `natAv_stack`), every run to a successor makes exactly
  that read (`outA_probe`), and the step's label is the memory event
  `[.read stackLo 1 bytes]`, the bytes the pre-state's, matching the
  empty block;
  after `sub rsp, 1`, `probe_second`: the probe at `stackLo - 1` reads
  the unmapped guard, grants no access, and its one outcome is the
  refusal of its read (`wp_probe_none'`).
-/

namespace VerifiedCC.Proof.Emit.CallVolTests

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Proof.Emit.LayoutVolTests VerifiedCC.Proof.Emit.QuietInTests

/-! ### The exact accesses of a call and of a probe -/

section exact
variable {P : Perms} {L : Kraken.Labels} {SR : SymbolResolver} {p : Std.Rco Int64} {q : Int64}
  {s : MachineData} {o : Outcome MachineData} {accs : List DataAccess}

/-- A span of `n` bytes from `A`, not wrapping, is `accSpan A n`. -/
theorem span_eq {span : Std.Rco Kraken.AddressBound} {A : BitVec 64} {n : Nat} (hn : A.toNat + n ≤ 2 ^ 64)
    (h1 : span.lower.val = A.toNat) (h2 : span.upper.val = A.toNat + n) : span = accSpan A n := by
  rcases span with ⟨⟨lo, hlo⟩, ⟨hi, hhi⟩⟩
  simp only at h1 h2; subst h1 h2
  simp only [accSpan, Std.Rco.mk.injEq]
  exact ⟨rfl, Fin.ext (by simp only; omega)⟩

/-- `call l`, run to a successor, writes exactly the 8 bytes below `rsp`. -/
theorem outA_callRel {l : Kraken.Label} (hA : (s.regs.get64 .rsp - 8).toNat + 8 ≤ 2 ^ 64)
    (h : OutA P (@Directive.interp L SR (callRel l) s p (fun d => .done ⟨d, q⟩) (fun pc d => .done ⟨d, pc⟩)) o accs) :
    ∀ s', o = .next s' → accs = [.write (accSpan (s.regs.get64 .rsp - 8) 8)] := by
  simp only [callRel, relTo, i64, Directive.interp, Instr.interp, Operation.interp,
    RelRegOrMem.interp, ConstExpr.interp!] at h
  cases h with
  | execBad _ => intro s' ho; cases ho
  | execOk _ h =>
    intro s' ho
    obtain ⟨span, rfl, h1, h2⟩ := outA_mstore (w := .W64) (by simpa using hA) h s' ho
    rw [span_eq (span := span) (A := s.regs.get64 .rsp - 8) (n := 8) hA ?_ ?_]
    · rfl
    · rw [h1]; rfl
    · rw [h2]; rfl

/-- `call R`, run to a successor, writes exactly the 8 bytes below `rsp`. -/
theorem outA_callReg {R : Reg64} (hA : (s.regs.get64 .rsp - 8).toNat + 8 ≤ 2 ^ 64)
    (h : OutA P (@Directive.interp L SR (callReg R) s p (fun d => .done ⟨d, q⟩) (fun pc d => .done ⟨d, pc⟩)) o accs) :
    ∀ s', o = .next s' → accs = [.write (accSpan (s.regs.get64 .rsp - 8) 8)] := by
  simp only [callReg, i64, Directive.interp, Instr.interp, Operation.interp,
    RelRegOrMem.interp, r64, get_low64] at h
  cases h with
  | execBad _ => intro s' ho; cases ho
  | execOk _ h =>
    intro s' ho
    obtain ⟨span, rfl, h1, h2⟩ := outA_mstore (w := .W64) (by simpa using hA) h s' ho
    rw [span_eq (span := span) (A := s.regs.get64 .rsp - 8) (n := 8) hA ?_ ?_]
    · rfl
    · rw [h1]; rfl
    · rw [h2]; rfl

/-- The probe `cmp byte [rsp], 0`, run to a successor, reads exactly the
byte at `rsp`. -/
theorem outA_probe (hA : (s.regs.get64 .rsp).toNat + 1 ≤ 2 ^ 64)
    (h : OutA P (@Directive.interp L SR (i64 (w := .W8) (.cmp (.mem (Ad .rsp 0)) (.imm (.int64 0)))) s p
      (fun d => .done ⟨d, q⟩) (fun pc d => .done ⟨d, pc⟩)) o accs) :
    ∀ s', o = .next s' → accs = [.read (accSpan (s.regs.get64 .rsp) 1)] := by
  simp only [i64, Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.linear, AddrExpr.interp, Ad, ConstExpr.interp!] at h
  cases h with
  | execBad _ => intro s' ho; cases ho
  | execOk _ h =>
    intro s' ho
    rw [addr_eq _ _, addr_ofNat] at h
    simp only [Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
    obtain ⟨span, rfl, h1, h2⟩ := outA_mload (w := .W8) hA h s' ho
    rw [span_eq (span := span) (A := s.regs.get64 .rsp) (n := 1) hA ?_ ?_]
    · rfl
    · rw [h1]
    · rw [h2]

end exact

/-! ### The call push -/

/-- An access of the span `[0x11000, 0x11008)` avoiding `dX`'s range
(any kind; `push_accs` pins the kind and count). -/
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

/-- The steps of `call l` and `call R` from `rsp = 0x11008`: every run to
a successor makes exactly one access, the write `wr 0x11000 8` (not a
read, not two writes). -/
theorem push_accs {P : Perms} {L : Kraken.Labels} {SR : SymbolResolver} {p : Std.Rco Int64} {q : Int64}
    {s : MachineData} {l : Kraken.Label} {R : Reg64} (hsp : s.regs.get64 .rsp = 0x11008#64)
    {o : Outcome MachineData} {accs : List DataAccess}
    (h : OutA P (@Directive.interp L SR (callRel l) s p (fun d => .done ⟨d, q⟩) (fun pc d => .done ⟨d, pc⟩)) o accs ∨
      OutA P (@Directive.interp L SR (callReg R) s p (fun d => .done ⟨d, q⟩) (fun pc d => .done ⟨d, pc⟩)) o accs)
    (s' : MachineState) (ho : o = .next s') : accs = [wr 0x11000 8] := by
  have hA : (s.regs.get64 .rsp - 8).toNat + 8 ≤ 2 ^ 64 := by rw [rsp8 hsp]; decide
  have hw : DataAccess.write (accSpan (s.regs.get64 .rsp - 8) 8) = wr 0x11000 8 := by rw [hsp]; rfl
  rcases h with h | h
  · rw [outA_callRel hA h s' ho, hw]
  · rw [outA_callReg hA h s' ho, hw]

/-- **The label of each call's step** (`Open.Step.exec`'s, `memLabel` of
the pre-state `t`, the successor's memory and the outcome's accesses):
a memory event with exactly one access, the 8-byte write at `0x11000`
carrying the successor's bytes there, and it matches the empty block. -/
theorem push_label (al : Mx.Func → Assignment) (pl : Placement) {L : Kraken.Labels} {SR : SymbolResolver}
    {p : Std.Rco Int64} {q : Int64} {t : MachineState} {l : Kraken.Label} {R : Reg64}
    (hsp : t.data.regs.get64 .rsp = 0x11008#64) {accs : List DataAccess} {s' : MachineState}
    (h : OutA ((dE al pl).I.base.perms t.data.dmem)
        (@Directive.interp L SR (callRel l) t.data p (fun d => .done ⟨d, q⟩) (fun pc d => .done ⟨d, pc⟩))
          (.next s') accs ∨
      OutA ((dE al pl).I.base.perms t.data.dmem)
        (@Directive.interp L SR (callReg R) t.data p (fun d => .done ⟨d, q⟩) (fun pc d => .done ⟨d, pc⟩))
          (.next s') accs)
    (hd : ∀ d ∈ (dE al pl).I.base.exe.directivesAtAddress t.pc, d.directive = callRel l ∨ d.directive = callReg R) :
    Open.memLabel (dE al pl).I t (some s'.data.dmem) accs =
        some (.mem false
          [.write 0x11000 8 ((List.range 8).mapM fun i => X64.byte s'.data.dmem (0x11000 + i))]) ∧
      LblBy (dE al pl).EM (Open.memLabel (dE al pl).I t (some s'.data.dmem) accs) [] := by
  rw [push_accs hsp h s' rfl]
  have hx : Open.xchgAt (dE al pl).I.base t.pc = false := by
    unfold Open.xchgAt; rw [List.any_eq_false]
    intro d hdm; rcases hd d hdm with e | e <;> simp [e, callRel, callReg, relTo, i64]
  refine ⟨?_, ECtx.quiet (E := dE al pl) (memLabel_quietIn _ t _ fun x hx => ?_)⟩
  · simp only [Open.memLabel, Abi.liftAccesses, Abi.liftFrom, Abi.liftAccess, wr, DataAccess.span,
      accSpan_lower, accSpan_upper, hx]
    congr 3
  · rw [List.mem_singleton] at hx; subst hx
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

/-- The first probe, at `stackLo`, reads a mapped byte: granted and
avoiding the ranges; every run to a successor makes exactly the one-byte
read at `stackLo`, and the step's label (`memLabel` of the pre-state
`t`, the successor's memory and those accesses) is a memory event with
that one read, of `t`'s byte at `stackLo`, matching the empty block. -/
theorem probe_first {L : Kraken.Labels} {SR : SymbolResolver} {E : ECtx} (hP : Placed E) {t : MachineState}
    {p : Std.Rco Int64} {q : Int64} {bs : List (BitVec 8)}
    (hsp : (t.data.regs.get64 .rsp).toNat = E.I.base.stackLo) (htop : E.I.base.stackLo + 1 ≤ E.I.base.top)
    (hp : E.I.base.canExec p) (hr : readBytes (byte t.data.dmem) E.I.base.stackLo 1 = some bs)
    (hd : ∀ d ∈ E.I.base.exe.directivesAtAddress t.pc,
      d.directive = i64 (w := .W8) (.cmp (.mem (Ad .rsp 0)) (.imm (.int64 0)))) :
    WpA E.I.base t.data.dmem (SpanAvoid E.X.volRanges) (fun _ => False) (fun _ => True)
        (@Directive.interp L SR (i64 (w := .W8) (.cmp (.mem (Ad .rsp 0)) (.imm (.int64 0)))) t.data p
          (fun d => .done ⟨d, q⟩) (fun pc d => .done ⟨d, pc⟩)) ∧
      ∀ accs (s' : MachineState), OutA (E.I.base.perms t.data.dmem)
          (@Directive.interp L SR (i64 (w := .W8) (.cmp (.mem (Ad .rsp 0)) (.imm (.int64 0)))) t.data p
            (fun d => .done ⟨d, q⟩) (fun pc d => .done ⟨d, pc⟩)) (.next s') accs →
        accs = [.read (accSpan (BitVec.ofNat 64 E.I.base.stackLo) 1)] ∧
          Open.memLabel E.I t (some s'.data.dmem) accs =
            some (.mem false
              [.read E.I.base.stackLo 1 ((List.range 1).mapM fun i => X64.byte t.data.dmem (E.I.base.stackLo + i))]) ∧
          LblBy E.EM (Open.memLabel E.I t (some s'.data.dmem) accs) [] := by
  have hav : NatAv (SpanAvoid E.X.volRanges) (t.data.regs.get64 .rsp).toNat 1 := by
    rw [hsp]; exact natAv_stack hP (Nat.le_refl _) htop
  have hlt := Nat.succ_le_of_lt (t.data.regs.get64 .rsp).isLt
  have hb : BitVec.ofNat 64 E.I.base.stackLo = t.data.regs.get64 .rsp := by
    rw [← hsp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨wp_probeC hp (by rw [hsp]; exact hr) hav fun _ => ⟨trivial, trivial⟩, fun accs s' h => ?_⟩
  rw [outA_probe hlt h s' rfl, hb]
  refine ⟨rfl, ?_, ECtx.quiet (memLabel_quietIn _ t _ ?_)⟩
  · have hm : min (E.I.base.stackLo + 1) (2 ^ 64) = E.I.base.stackLo + 1 := Nat.min_eq_left (hsp ▸ hlt)
    have hx : Open.xchgAt E.I.base t.pc = false := by
      unfold Open.xchgAt; rw [List.any_eq_false]
      intro d hdm; simp [hd d hdm, i64]
    simp only [Open.memLabel, Abi.liftAccesses, Abi.liftFrom, Abi.liftAccess, DataAccess.span,
      accSpan_lower, accSpan_upper, hsp, hm, Nat.add_sub_cancel_left, Abi.accByte, Abi.writesAt,
      List.filter_nil, List.length_nil, Bool.not_false, Bool.true_and, decide_true, ite_true, hx]
  · intro x hx; rw [List.mem_singleton] at hx; subst hx
    exact hav.read rfl hlt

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
