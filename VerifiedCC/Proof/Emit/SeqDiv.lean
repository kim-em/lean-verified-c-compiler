/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SeqAlu
import VerifiedCC.Proof.Emit.SeqMov

/-!
# Register-level correctness of the division core

`divCore signed w` (Backend/X64/Seq.lean) is `divPre ++ [divOp] ++ divNorm`
(`divCore_eq`): operand extension and the high half (`xor edx, edx`,
`cdq`/`cqo`), the 32- or 64-bit `div`/`idiv`, and for 8/16 bits the
zero-extension of quotient and remainder. `divCore_ok`: where `Mx`'s `div`
is defined (divisor nonzero, no signed overflow) it computes `Val.quotW`
and `Val.remW`.

The step lemmas keep the dividend and divisor abstract (`divN`/`idivN`,
generalised before the machine state is rebuilt) and rebuild states with
propositional projection lemmas (`setReg_regs` …) rather than by
unfolding: definitional unfolding of a state holding `n * 2 ^ 32` or
`n * 2 ^ 64` sends the kernel into deep recursion.
-/

namespace VerifiedCC.Proof.Emit
open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64

variable {I : Image} {F : Fault → Prop}

theorem setReg_regs (s : MachineData) {w : Width} (r : Reg w) (v : w.type) :
    (s.setReg r v).regs = s.regs.set r v := rfl
theorem setReg_zmms (s : MachineData) {w : Width} (r : Reg w) (v : w.type) : (s.setReg r v).zmms = s.zmms := rfl
theorem setReg_df (s : MachineData) {w : Width} (r : Reg w) (v : w.type) : (s.setReg r v).df = s.df := rfl
theorem setReg_fsBase (s : MachineData) {w : Width} (r : Reg w) (v : w.type) :
    (s.setReg r v).fsBase = s.fsBase := rfl
theorem setReg_gsBase (s : MachineData) {w : Width} (r : Reg w) (v : w.type) :
    (s.setReg r v).gsBase = s.gsBase := rfl
theorem setReg_dmem (s : MachineData) {w : Width} (r : Reg w) (v : w.type) : (s.setReg r v).dmem = s.dmem := rfl

section steps
variable [Kraken.Labels] [SymbolResolver] {Q : MachineState → Prop} {s : MachineData} {p : Std.Rco Int64}
  {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}

/-- The dividend of a 16/32/64-bit `div`: `rdx:rax` at width `w`. -/
def divN (r : Reg64s) (w : Width) : Nat :=
  (r.get (.low .rdx w)).toNat * 2 ^ w.bits + (r.get (.low .rax w)).toNat

/-- The state after a 16/32/64-bit division writes quotient `q` and remainder `r`. -/
def divRes (s : MachineData) (st : StatusFlags) (w : Width) (q r : BitVec w.bits) : MachineData :=
  { s with status := st, regs := (s.regs.set (.low .rax w) q).set (.low .rdx w) r }

theorem wp_div (w : Width) (hw : w ≠ .W8) (hb : s.regs.get (.low .rcx w) ≠ 0)
    (hq : divN s.regs w / (s.regs.get (.low .rcx w)).toNat < 2 ^ w.bits)
    (hn : ∀ st, WpF I s.dmem F Q (next (divRes s st w
      (.ofNat _ (divN s.regs w / (s.regs.get (.low .rcx w)).toNat))
      (.ofNat _ (divN s.regs w % (s.regs.get (.low .rcx w)).toNat))))) :
    WpF I s.dmem F Q (Operation.interp (address_size := ⟨.W64⟩)
      (Operation.div (w := w) (.reg (.low .rcx w))) p s next jmp) := by
  have h1 : (s.regs.get (.low .rcx w) == 0) = false := by simpa using hb
  have hf : (s.regs.get (.low .rdx w)).toNat * 2 ^ w.bits + (s.regs.get (.low .rax w)).toNat = divN s.regs w := rfl
  cases w
  · exact absurd rfl hw
  all_goals
    simp only [Operation.interp, RegOrMem.interp, Reg.interp]
    rw [hf]
    generalize divN s.regs _ = N at hq hn ⊢
    generalize s.regs.get (.low .rcx _) = B at hq hn h1 ⊢
    have h2 : ∀ m, N / B.toNat < 2 ^ m → ((BitVec.ofNat m (N / B.toNat)).toNat != N / B.toNat) = false := by
      intro m hq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]; simp
    rw [h2 _ hq]
    simp only [h1, Bool.or_false, Bool.false_eq_true, ite_false, wpF_undefined_iff]
    intro st
    have h := hn st
    rw [divRes] at h
    rw [setReg_regs, setReg_regs, setReg_zmms, setReg_zmms, setReg_df, setReg_df, setReg_fsBase,
      setReg_fsBase, setReg_gsBase, setReg_gsBase, setReg_dmem, setReg_dmem]
    exact h

/-- The dividend of a 16/32/64-bit `idiv`: `rdx:rax` at width `w`, signed. -/
def idivN (r : Reg64s) (w : Width) : Int :=
  (r.get (.low .rdx w)).toInt * 2 ^ w.bits + (r.get (.low .rax w)).toNat

theorem wp_idiv (w : Width) (hw : w ≠ .W8) (hb : s.regs.get (.low .rcx w) ≠ 0)
    (hq : (BitVec.ofInt w.bits (idivN s.regs w |>.tdiv (s.regs.get (.low .rcx w)).toInt)).toInt =
      (idivN s.regs w).tdiv (s.regs.get (.low .rcx w)).toInt)
    (hn : ∀ st, WpF I s.dmem F Q (next (divRes s st w
      (.ofInt _ ((idivN s.regs w).tdiv (s.regs.get (.low .rcx w)).toInt))
      (.ofInt _ ((idivN s.regs w).tmod (s.regs.get (.low .rcx w)).toInt))))) :
    WpF I s.dmem F Q (Operation.interp (address_size := ⟨.W64⟩)
      (Operation.idiv (w := w) (.reg (.low .rcx w))) p s next jmp) := by
  have h1 : (s.regs.get (.low .rcx w) == 0) = false := by simpa using hb
  have hf : (s.regs.get (.low .rdx w)).toInt * 2 ^ w.bits + ((s.regs.get (.low .rax w)).toNat : Int) =
    idivN s.regs w := rfl
  cases w
  · exact absurd rfl hw
  all_goals
    simp only [Operation.interp, RegOrMem.interp]
    rw [hf]
    generalize idivN s.regs _ = N at hq hn ⊢
    generalize s.regs.get (.low .rcx _) = B at hq hn h1 ⊢
    have h2 : ∀ m, (BitVec.ofInt m (N.tdiv B.toInt)).toInt = N.tdiv B.toInt →
        ((BitVec.ofInt m (N.tdiv B.toInt)).toInt != N.tdiv B.toInt) = false := by
      intro m hq; rw [hq]; simp
    rw [h2 _ hq]
    simp only [h1, Bool.or_false, Bool.false_eq_true, ite_false, wpF_undefined_iff]
    intro st
    have h := hn st
    rw [divRes] at h
    rw [setReg_regs, setReg_regs, setReg_zmms, setReg_zmms, setReg_df, setReg_df, setReg_fsBase,
      setReg_fsBase, setReg_gsBase, setReg_gsBase, setReg_dmem, setReg_dmem]
    exact h

end steps

section instrs
variable [Kraken.Labels] [SymbolResolver] {Q : MachineState → Prop} {s : MachineData} {p : Std.Rco Int64}
  {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}

/-- `xor edx, edx`. -/
theorem wp_xor_edx (hp : I.canExec p)
    (hn : ∀ st, WpF I s.dmem F Q (next { s with regs := s.regs.set64 .rdx 0, status := st })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W32) (.xor (.reg (r32 .rdx)) (.reg (r32 .rdx)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, r32, set_low32, get_low]
  refine ⟨hp, fun _ => ?_⟩
  have h0 : BitVec.zeroExtend 64 (BitVec.truncate Width.W32.bits (s.regs.get64 Reg64.rdx) ^^^
      BitVec.truncate Width.W32.bits (s.regs.get64 Reg64.rdx)) = 0 := by simp
  rw [h0]
  exact hn _

/-- `movsx R32, S8`. -/
theorem wp_movsx32_8 {R S : Reg64} (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 R ((((s.regs.get64 S).truncate 8).signExtend 32).zeroExtend 64) })) :
    WpF I s.dmem F Q (Directive.interp
      (i64 (w := .W32) (.movsx (w' := .W8) (.reg (r32 R)) (.reg (rw .W8 S)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, r32, rw, set_low32, get_low]
  exact ⟨hp, hn⟩

/-- `movsx R32, S16`. -/
theorem wp_movsx32_16 {R S : Reg64} (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 R ((((s.regs.get64 S).truncate 16).signExtend 32).zeroExtend 64) })) :
    WpF I s.dmem F Q (Directive.interp
      (i64 (w := .W32) (.movsx (w' := .W16) (.reg (r32 R)) (.reg (rw .W16 S)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, r32, rw, set_low32, get_low]
  exact ⟨hp, hn⟩

/-- `cdq`. -/
theorem wp_cdq (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 .rdx ((((s.regs.get64 .rax).truncate 32).sshiftRight 31).zeroExtend 64) })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W32) .cwd) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp,
    MachineData.set, MachineData.setReg, set_low32, get_low]
  exact ⟨hp, hn⟩

/-- `cqo`. -/
theorem wp_cqo (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 .rdx ((s.regs.get64 .rax).sshiftRight 63) })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W64) .cwd) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp,
    MachineData.set, MachineData.setReg, set_low64, get_low64]
  exact ⟨hp, hn⟩

end instrs

/-! ### The part before the division -/

/-- The width of the division instruction for an `Mx` width. -/
def dwOf : IR.Bits → Width
  | .b64 => .W64
  | _ => .W32

/-- After `divPre false w`: the dividend `rdx:rax` and the divisor `rcx`, at
the division's width, are the zero-extended `w`-bit operands. -/
structure DivPreU (w : IR.Bits) (a b : BitVec 64) (s d : MachineData) : Prop where
  eff : RegEffect s d [.rax, .rcx, .rdx]
  n : divN d.regs (dwOf w) = (Val.zext w a).toNat
  b : (d.regs.get (.low .rcx (dwOf w))).toNat = (Val.zext w b).toNat

/-- After `divPre true w`: the same, sign-extended. -/
structure DivPreS (w : IR.Bits) (a b : BitVec 64) (s d : MachineData) : Prop where
  eff : RegEffect s d [.rax, .rcx, .rdx]
  n : idivN d.regs (dwOf w) = (Val.sext w a).toInt
  b : (d.regs.get (.low .rcx (dwOf w))).toInt = (Val.sext w b).toInt

theorem seq_zext_then {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {w : IR.Bits} {R : Reg64}
    {rest : Code} (hS : Spans I pc (sized (zext w R ++ rest)))
    (h : ∀ d, RegEffect s d [R] → d.regs.get64 R = Val.zext w (s.regs.get64 R) →
      Spans I (pc + .ofNat (codeSize (sized (zext w R)))) (sized rest) →
      SeqWp I F Q (pc + .ofNat (codeSize (sized (zext w R)))) (sized rest) d) :
    SeqWp I F Q pc (sized (zext w R ++ rest)) s :=
  seq_then (P := fun d => RegEffect s d [R] ∧ d.regs.get64 R = Val.zext w (s.regs.get64 R)) hS
    (fun hs hq => seq_zext hs (fun d he hv => hq d ⟨he, hv⟩)) (fun d hd hs => h d hd.1 hd.2 hs)

theorem zext_toNat_lt (w : IR.Bits) (x : BitVec 64) : (Val.zext w x).toNat < 2 ^ w.n := by
  simp only [Val.zext, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  have := Nat.mod_lt x.toNat (Nat.two_pow_pos w.n)
  have : 2 ^ w.n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (Bits.n_le w)
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem zext_trunc32 (w : IR.Bits) (hw : w.n ≤ 16) (x : BitVec 64) :
    ((Val.zext w x).truncate 32).toNat = (Val.zext w x).toNat := by
  have := zext_toNat_lt w x
  have : 2 ^ w.n ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hw
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by omega)

theorem divPreU_ok (w : IR.Bits) (a b : BitVec 64) (s : MachineData) (pc : Int64)
    (ha : s.regs.get64 .rax = a) (hb : s.regs.get64 .rcx = b) (hp : Spans I pc (sized (divPre false w))) :
    SeqWp I F (DivPreU w a b s) pc (sized (divPre false w)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  cases w
  case b64 | b32 =>
    exact SeqWp.one (wp_xor_edx hp.head (fun st => ⟨rfl, RegEffect.setRegSt (by simp),
      by have := a.isLt; simp [divN, dwOf, get_low, get64_set64, ha, Val.zext, IR.Bits.n] <;> omega,
      by have := b.isLt; simp [dwOf, get_low, get64_set64, hb, Val.zext, IR.Bits.n] <;> omega⟩))
  all_goals
    simp only [divPre, List.append_assoc] at hp ⊢
    refine seq_zext_then hp (fun d1 e1 v1 hs1 => seq_zext_then hs1 (fun d2 e2 v2 hs2 =>
      SeqWp.one (wp_xor_edx hs2.head (fun st => ⟨rfl, ?_⟩))))
    rw [ha] at v1
    rw [e1.regs .rcx (by simp), hb] at v2
    have hra := (e2.regs .rax (by simp)).trans v1
    refine ⟨RegEffect.comp e1 (RegEffect.comp (rs := [.rcx, .rdx]) e2
      (RegEffect.setRegSt (rs := [.rdx]) (by simp)) (by simp) (by simp)) (by simp) (by simp), ?_, ?_⟩
    · simp only [dwOf]
      rw [divN, get_low, get_low, get64_set64_same, get64_set64_other _ (by simp), hra,
        zext_trunc32 _ (by decide)]
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_zero, Nat.zero_mod,
        Nat.zero_mul, Nat.zero_add, BitVec.toNat_ofNat]
      have h0 : ∀ x : Nat, BitVec.toNat (0 : BitVec 64) % 2 ^ Width.W32.bits * 2 ^ Width.W32.bits + x = x := by
        intro x; simp
      exact h0 _
    · simp only [dwOf]
      rw [get_low, get64_set64_other _ (by simp), v2, zext_trunc32 _ (by decide)]

theorem trunc32_zext64 (y : BitVec 32) : (y.zeroExtend 64).truncate 32 = y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  have := y.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem sext_toInt (w : IR.Bits) (x : BitVec 64) : (Val.sext w x).toInt = (x.truncate w.n).toInt :=
  BitVec.toInt_signExtend_of_le (Bits.n_le w)

theorem idivN32 (r : Reg64s) (hd : r.get64 .rdx = ((((r.get64 .rax).truncate 32).sshiftRight 31).zeroExtend 64)) :
    idivN r .W32 = ((r.get64 .rax).truncate 32).toInt := by
  rw [idivN, get_low, get_low, hd, trunc32_zext64]
  exact cwd_id 32 (.inl rfl) _

theorem divPreS_ok (w : IR.Bits) (a b : BitVec 64) (s : MachineData) (pc : Int64)
    (ha : s.regs.get64 .rax = a) (hb : s.regs.get64 .rcx = b) (hp : Spans I pc (sized (divPre true w))) :
    SeqWp I F (DivPreS w a b s) pc (sized (divPre true w)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  cases w
  case b64 =>
    refine SeqWp.one (wp_cqo hp.head ⟨rfl, RegEffect.setReg (by simp), ?_, ?_⟩)
    · simp only [dwOf]
      rw [idivN, get_low64, get_low64, get64_set64_same, get64_set64_other _ (by simp), ha, sext_toInt]
      simp only [IR.Bits.n, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]
      exact cwd_id 64 (.inr rfl) a
    · simp only [dwOf]
      rw [get_low64, get64_set64_other _ (by simp), hb, sext_toInt]
      simp only [IR.Bits.n, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]
  case b32 =>
    refine SeqWp.one (wp_cdq hp.head ⟨rfl, RegEffect.setReg (by simp), ?_, ?_⟩)
    · simp only [dwOf]
      rw [idivN32 _ (by rw [get64_set64_same, get64_set64_other _ (by simp)]),
        get64_set64_other _ (by simp), ha, sext_toInt]
      rfl
    · simp only [dwOf]
      rw [get_low, get64_set64_other _ (by simp), hb, sext_toInt]
      rfl
  case b8 =>
    refine SeqWp.head (wp_movsx32_8 hp.head ⟨rfl, SeqWp.head (wp_movsx32_8 hp.tail.head ⟨rfl,
      SeqWp.one (wp_cdq hp.tail.tail.head ⟨rfl, ?_, ?_, ?_⟩)⟩)⟩)
    · exact RegEffect.comp (RegEffect.setReg (rs := [.rax]) (by simp))
        (RegEffect.comp (rs := [.rcx, .rdx]) (RegEffect.setReg (rs := [.rcx]) (by simp))
          (RegEffect.setReg (rs := [.rdx]) (by simp)) (by simp) (by simp)) (by simp) (by simp)
    · simp only [dwOf]
      rw [idivN32 _ (by simp only [get64_set64_same, get64_set64_other _ (by simp : Reg64.rax ≠ .rdx),
          get64_set64_other _ (by simp : Reg64.rax ≠ .rcx)]),
        get64_set64_other _ (by simp), get64_set64_other _ (by simp), get64_set64_same, ha, sext_toInt,
        trunc32_zext64]
      exact BitVec.toInt_signExtend_of_le (by decide)
    · simp only [dwOf]
      rw [get_low, get64_set64_other _ (by simp), get64_set64_same, get64_set64_other _ (by simp), hb,
        sext_toInt, trunc32_zext64]
      exact BitVec.toInt_signExtend_of_le (by decide)
  case b16 =>
    refine SeqWp.head (wp_movsx32_16 hp.head ⟨rfl, SeqWp.head (wp_movsx32_16 hp.tail.head ⟨rfl,
      SeqWp.one (wp_cdq hp.tail.tail.head ⟨rfl, ?_, ?_, ?_⟩)⟩)⟩)
    · exact RegEffect.comp (RegEffect.setReg (rs := [.rax]) (by simp))
        (RegEffect.comp (rs := [.rcx, .rdx]) (RegEffect.setReg (rs := [.rcx]) (by simp))
          (RegEffect.setReg (rs := [.rdx]) (by simp)) (by simp) (by simp)) (by simp) (by simp)
    · simp only [dwOf]
      rw [idivN32 _ (by simp only [get64_set64_same, get64_set64_other _ (by simp : Reg64.rax ≠ .rdx),
          get64_set64_other _ (by simp : Reg64.rax ≠ .rcx)]),
        get64_set64_other _ (by simp), get64_set64_other _ (by simp), get64_set64_same, ha, sext_toInt,
        trunc32_zext64]
      exact BitVec.toInt_signExtend_of_le (by decide)
    · simp only [dwOf]
      rw [get_low, get64_set64_other _ (by simp), get64_set64_same, get64_set64_other _ (by simp), hb,
        sext_toInt, trunc32_zext64]
      exact BitVec.toInt_signExtend_of_le (by decide)

/-! ### Arithmetic of the results -/

theorem zext_b64 (x : BitVec 64) : Val.zext .b64 x = x := by
  simp [Val.zext, IR.Bits.n]

theorem zext_ofNat_small (w : IR.Bits) (X : Nat) (h : X < 2 ^ w.n) :
    Val.zext w (BitVec.ofNat 64 X) = BitVec.ofNat 64 X := by
  have : 2 ^ w.n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (Bits.n_le w)
  have e1 : X % 2 ^ 64 = X := Nat.mod_eq_of_lt (by omega)
  have e2 : X % 2 ^ w.n = X := Nat.mod_eq_of_lt h
  apply BitVec.eq_of_toNat_eq
  simp only [Val.zext, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, e1, e2]

theorem zext64_ofNat32 (X : Nat) (h : X < 2 ^ 32) :
    (BitVec.ofNat 32 X).zeroExtend 64 = BitVec.ofNat 64 X := by
  have e1 : X % 2 ^ 64 = X := Nat.mod_eq_of_lt (by omega)
  have e2 : X % 2 ^ 32 = X := Nat.mod_eq_of_lt h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, e1, e2]

theorem setWidth_ofInt {k m : Nat} (h : k ≤ m) (z : Int) :
    (BitVec.ofInt m z).setWidth k = BitVec.ofInt k z := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hk : (0 : Int) < ((2 ^ k : Nat) : Int) := by have := Nat.two_pow_pos k; omega
  have hm : (0 : Int) < ((2 ^ m : Nat) : Int) := by have := Nat.two_pow_pos m; omega
  have h1 : 0 ≤ z % ((2 ^ m : Nat) : Int) := Int.emod_nonneg _ (by omega)
  have hd : ((2 ^ k : Nat) : Int) ∣ ((2 ^ m : Nat) : Int) := Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 h)
  rw [← Int.emod_emod_of_dvd z hd, Int.toNat_emod h1 (by omega), Int.toNat_natCast]

theorem zext_ofInt32 (w : IR.Bits) (hw : w.n ≤ 32) (z : Int) :
    Val.zext w ((BitVec.ofInt 32 z).zeroExtend 64) = Val.zext w (BitVec.ofInt 64 z) := by
  simp only [Val.zext, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth]
  rw [BitVec.setWidth_setWidth_of_le (k := w.n) (l := 64) (BitVec.ofInt 32 z) (by have := Bits.n_le w; omega),
    setWidth_ofInt hw, setWidth_ofInt (Bits.n_le w)]

theorem ofInt32_eq_zext (z : Int) :
    (BitVec.ofInt 32 z).zeroExtend 64 = Val.zext .b32 (BitVec.ofInt 64 z) := by
  simp only [Val.zext, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, IR.Bits.n]
  rw [setWidth_ofInt (k := 32) (m := 64) (by decide)]

/-! ### The division's results -/

theorem divRes_rax64 (s : MachineData) (st : StatusFlags) (q r : BitVec 64) :
    (divRes s st .W64 q r).regs.get64 .rax = q := by
  rw [divRes, set_low64, set_low64, get64_set64_other _ (by simp), get64_set64_same]

theorem divRes_rdx64 (s : MachineData) (st : StatusFlags) (q r : BitVec 64) :
    (divRes s st .W64 q r).regs.get64 .rdx = r := by
  rw [divRes, set_low64, set_low64, get64_set64_same]

theorem divRes_rax32 (s : MachineData) (st : StatusFlags) (q r : BitVec 32) :
    (divRes s st .W32 q r).regs.get64 .rax = q.zeroExtend 64 := by
  rw [divRes, set_low32, set_low32, get64_set64_other _ (by simp), get64_set64_same]

theorem divRes_rdx32 (s : MachineData) (st : StatusFlags) (q r : BitVec 32) :
    (divRes s st .W32 q r).regs.get64 .rdx = r.zeroExtend 64 := by
  rw [divRes, set_low32, set_low32, get64_set64_same]

theorem divRes_eff64 (s : MachineData) (st : StatusFlags) (q r : BitVec 64) :
    RegEffect s (divRes s st .W64 q r) [.rax, .rdx] := by
  refine ⟨fun R hR => ?_, rfl, rfl, fun _ _ => rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hR
  rw [divRes, set_low64, set_low64, get64_set64_other _ hR.2, get64_set64_other _ hR.1]

theorem divRes_eff32 (s : MachineData) (st : StatusFlags) (q r : BitVec 32) :
    RegEffect s (divRes s st .W32 q r) [.rax, .rdx] := by
  refine ⟨fun R hR => ?_, rfl, rfl, fun _ _ => rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hR
  rw [divRes, set_low32, set_low32, get64_set64_other _ hR.2, get64_set64_other _ hR.1]

theorem zext_toNat (w : IR.Bits) (x : BitVec 64) : (Val.zext w x).toNat = (x.truncate w.n).toNat := by
  have := (x.truncate w.n).isLt
  have : 2 ^ w.n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (Bits.n_le w)
  simp only [Val.zext, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by omega)

/-! ### The division core -/

theorem lt32_of_small (w : IR.Bits) (hw : w.n ≤ 16) (X : Nat) (h : X < 2 ^ w.n) : X < 2 ^ 32 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))

theorem divCoreU_ok (w : IR.Bits) (a b : BitVec 64) (s : MachineData) (pc : Int64)
    (ha : s.regs.get64 .rax = a) (hb : s.regs.get64 .rcx = b) (h0 : b.truncate w.n ≠ 0)
    (hp : Spans I pc (sized (divCore false w))) :
    SeqWp I F (fun d => d.regs.get64 .rax = Val.quotW false w a b ∧ d.regs.get64 .rdx = Val.remW false w a b ∧
      RegEffect s d [.rax, .rcx, .rdx]) pc (sized (divCore false w)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  rw [divCore_eq, List.append_assoc] at hp ⊢
  refine seq_then hp (fun hs hq => SeqWp.mono hq (divPreU_ok w a b s pc ha hb hs)) (fun d hd hs => ?_)
  rw [List.singleton_append] at hs ⊢
  have hA := zext_toNat_lt w a
  have hB0 : (Val.zext w b).toNat ≠ 0 := by
    rw [zext_toNat]; intro h; exact h0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  have hQ : (Val.zext w a).toNat / (Val.zext w b).toNat < 2 ^ w.n := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hA
  have hR : (Val.zext w a).toNat % (Val.zext w b).toNat < 2 ^ w.n := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hA
  have hq : Val.quotW false w a b = BitVec.ofNat 64 ((Val.zext w a).toNat / (Val.zext w b).toNat) := by
    simp only [Val.quotW, Bool.false_eq_true, ite_false]; exact zext_ofNat_small w _ hQ
  have hr : Val.remW false w a b = BitVec.ofNat 64 ((Val.zext w a).toNat % (Val.zext w b).toNat) := by
    simp only [Val.remW, Bool.false_eq_true, ite_false]; exact zext_ofNat_small w _ hR
  cases w
  case b64 =>
    have hn : divN d.regs .W64 = _ := hd.n
    have hbn : (d.regs.get (.low .rcx .W64)).toNat = _ := hd.b
    refine SeqWp.head ?_
    simp only [divOp, i64, Directive.interp, Instr.interp, WpF, rw]
    refine ⟨hs.head, wp_div _ (by decide) (fun h => hB0 (by rw [← hbn, h]; rfl))
      (by rw [hn, hbn]; exact hQ) (fun st => ⟨rfl, ?_⟩)⟩
    simp only [divNorm, sized, List.map_nil, SeqWp]
    rw [divRes_rax64, divRes_rdx64, hn, hbn, hq, hr]
    exact ⟨rfl, rfl, RegEffect.comp hd.eff (divRes_eff64 _ _ _ _) (by simp) (by simp)⟩
  case b32 =>
    have hn : divN d.regs .W32 = _ := hd.n
    have hbn : (d.regs.get (.low .rcx .W32)).toNat = _ := hd.b
    refine SeqWp.head ?_
    simp only [divOp, i64, Directive.interp, Instr.interp, WpF, rw]
    refine ⟨hs.head, wp_div _ (by decide) (fun h => hB0 (by rw [← hbn, h]; rfl))
      (by rw [hn, hbn]; exact hQ) (fun st => ⟨rfl, ?_⟩)⟩
    simp only [divNorm, sized, List.map_nil, SeqWp]
    rw [divRes_rax32, divRes_rdx32, hn, hbn, hq, hr, zext64_ofNat32 _ hQ, zext64_ofNat32 _ hR]
    exact ⟨rfl, rfl, RegEffect.comp hd.eff (divRes_eff32 _ _ _ _) (by simp) (by simp)⟩
  all_goals
    have hn : divN d.regs .W32 = _ := hd.n
    have hbn : (d.regs.get (.low .rcx .W32)).toNat = _ := hd.b
    refine SeqWp.head ?_
    simp only [divOp, i64, Directive.interp, Instr.interp, WpF, rw]
    refine ⟨hs.head, wp_div _ (by decide) (fun h => hB0 (by rw [← hbn, h]; rfl))
      (by rw [hn, hbn]; exact lt32_of_small _ (by decide) _ hQ)
      (fun st => ⟨rfl, ?_⟩)⟩
    simp only [divNorm]
    have hs' := hs.tail
    simp only [divNorm] at hs'
    refine seq_zext_then hs' (fun d1 e1 v1 hs1 => seq_zext hs1 (fun d2 e2 v2 => ?_))
    rw [e1.regs .rdx (by simp), divRes_rdx32, hn, hbn, zext64_ofNat32 _ (lt32_of_small _ (by decide) _ hR),
      zext_ofNat_small _ _ hR] at v2
    rw [divRes_rax32, hn, hbn, zext64_ofNat32 _ (lt32_of_small _ (by decide) _ hQ), zext_ofNat_small _ _ hQ] at v1
    rw [e2.regs .rax (by simp), v1, v2, hq, hr]
    exact ⟨rfl, rfl, RegEffect.comp hd.eff (RegEffect.comp (rs := [.rax, .rdx]) (divRes_eff32 _ _ _ _)
      (RegEffect.comp (rs := [.rax, .rdx]) e1 e2 (by simp) (by simp)) (by simp) (by simp)) (by simp) (by simp)⟩

theorem Bits.n_pos (w : IR.Bits) : 8 ≤ w.n := by cases w <;> decide

/-- The signed quotient and remainder of `w`-bit operands, when the divisor
is nonzero and the quotient does not overflow, fit every width `m ≥ w.n`. -/
theorem sdiv_fits (w : IR.Bits) (a b : BitVec 64) (h0 : b.truncate w.n ≠ 0)
    (hov : ¬(a.truncate w.n = BitVec.intMin w.n ∧ b.truncate w.n = BitVec.allOnes w.n))
    (m : Nat) (hm : w.n ≤ m) :
    (BitVec.ofInt m ((Val.sext w a).toInt.tdiv (Val.sext w b).toInt)).toInt =
        (Val.sext w a).toInt.tdiv (Val.sext w b).toInt ∧
      (BitVec.ofInt m ((Val.sext w a).toInt.tmod (Val.sext w b).toInt)).toInt =
        (Val.sext w a).toInt.tmod (Val.sext w b).toInt := by
  rw [sext_toInt, sext_toInt]
  have h8 := Bits.n_pos w
  generalize hx : a.truncate w.n = x at h0 hov
  generalize hy : b.truncate w.n = y at h0 hov
  generalize w.n = n at h8 hm x y hx hy
  have hX1 := BitVec.le_toInt x
  have hX2 := BitVec.toInt_lt (x := x)
  have hY1 := BitVec.le_toInt y
  have hY2 := BitVec.toInt_lt (x := y)
  have hH : (((2 ^ (n - 1) : Nat) : Int)) = (2 : Int) ^ (n - 1) := by rw [Int.natCast_pow]; rfl
  have hM : (((2 ^ (m - 1) : Nat) : Int)) = (2 : Int) ^ (m - 1) := by rw [Int.natCast_pow]; rfl
  have hHM : 2 ^ (n - 1) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
  have hy0 : y.toInt ≠ 0 := fun h => h0 (BitVec.eq_of_toInt_eq (by rw [h]; simp))
  have hov' : ¬(x.toInt = -((2 ^ (n - 1) : Nat) : Int) ∧ y.toInt = -1) := by
    rintro ⟨h1, h2⟩
    apply hov
    refine ⟨BitVec.eq_of_toInt_eq ?_, BitVec.eq_of_toInt_eq ?_⟩
    · rw [h1, BitVec.toInt_intMin, Nat.mod_eq_of_lt hlt]
    · rw [h2, BitVec.toInt_allOnes, if_pos (by omega)]
  obtain ⟨q1, q2⟩ := tdiv_fits (2 ^ (n - 1)) x.toInt y.toInt (by omega) (by omega) hy0 hov'
  obtain ⟨r1, r2⟩ := tmod_fits (2 ^ (n - 1)) x.toInt y.toInt (by omega) (by omega) hy0
  exact ⟨BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega),
    BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)⟩

theorem divCoreS_ok (w : IR.Bits) (a b : BitVec 64) (s : MachineData) (pc : Int64)
    (ha : s.regs.get64 .rax = a) (hb : s.regs.get64 .rcx = b) (h0 : b.truncate w.n ≠ 0)
    (hov : ¬(a.truncate w.n = BitVec.intMin w.n ∧ b.truncate w.n = BitVec.allOnes w.n))
    (hp : Spans I pc (sized (divCore true w))) :
    SeqWp I F (fun d => d.regs.get64 .rax = Val.quotW true w a b ∧ d.regs.get64 .rdx = Val.remW true w a b ∧
      RegEffect s d [.rax, .rcx, .rdx]) pc (sized (divCore true w)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  rw [divCore_eq, List.append_assoc] at hp ⊢
  refine seq_then hp (fun hs hq => SeqWp.mono hq (divPreS_ok w a b s pc ha hb hs)) (fun d hd hs => ?_)
  rw [List.singleton_append] at hs ⊢
  have hfit := sdiv_fits w a b h0 hov
  have hB0 : (Val.sext w b).toInt ≠ 0 := by
    rw [sext_toInt]; intro h; exact h0 (BitVec.eq_of_toInt_eq (by rw [h]; simp))
  have hq : Val.quotW true w a b = Val.zext w (BitVec.ofInt 64 ((Val.sext w a).toInt.tdiv (Val.sext w b).toInt)) := by
    simp only [Val.quotW, ite_true]
  have hr : Val.remW true w a b = Val.zext w (BitVec.ofInt 64 ((Val.sext w a).toInt.tmod (Val.sext w b).toInt)) := by
    simp only [Val.remW, ite_true]
  cases w
  case b64 =>
    have hn : idivN d.regs .W64 = _ := hd.n
    have hbn : (d.regs.get (.low .rcx .W64)).toInt = _ := hd.b
    refine SeqWp.head ?_
    simp only [divOp, i64, Directive.interp, Instr.interp, WpF, rw]
    refine ⟨hs.head, wp_idiv _ (by decide) (fun h => hB0 (by rw [← hbn, h]; rfl))
      (by rw [hn, hbn]; exact (hfit 64 (by decide)).1) (fun st => ⟨rfl, ?_⟩)⟩
    simp only [divNorm, sized, List.map_nil, SeqWp]
    rw [divRes_rax64, divRes_rdx64, hn, hbn, hq, hr, zext_b64, zext_b64]
    exact ⟨rfl, rfl, RegEffect.comp hd.eff (divRes_eff64 _ _ _ _) (by simp) (by simp)⟩
  case b32 =>
    have hn : idivN d.regs .W32 = _ := hd.n
    have hbn : (d.regs.get (.low .rcx .W32)).toInt = _ := hd.b
    refine SeqWp.head ?_
    simp only [divOp, i64, Directive.interp, Instr.interp, WpF, rw]
    refine ⟨hs.head, wp_idiv _ (by decide) (fun h => hB0 (by rw [← hbn, h]; rfl))
      (by rw [hn, hbn]; exact (hfit 32 (by decide)).1) (fun st => ⟨rfl, ?_⟩)⟩
    simp only [divNorm, sized, List.map_nil, SeqWp]
    rw [divRes_rax32, divRes_rdx32, hn, hbn, hq, hr, ofInt32_eq_zext, ofInt32_eq_zext]
    exact ⟨rfl, rfl, RegEffect.comp hd.eff (divRes_eff32 _ _ _ _) (by simp) (by simp)⟩
  all_goals
    have hn : idivN d.regs .W32 = _ := hd.n
    have hbn : (d.regs.get (.low .rcx .W32)).toInt = _ := hd.b
    refine SeqWp.head ?_
    simp only [divOp, i64, Directive.interp, Instr.interp, WpF, rw]
    refine ⟨hs.head, wp_idiv _ (by decide) (fun h => hB0 (by rw [← hbn, h]; rfl))
      (by rw [hn, hbn]; exact (hfit 32 (by decide)).1) (fun st => ⟨rfl, ?_⟩)⟩
    simp only [divNorm]
    have hs' := hs.tail
    simp only [divNorm] at hs'
    refine seq_zext_then hs' (fun d1 e1 v1 hs1 => seq_zext hs1 (fun d2 e2 v2 => ?_))
    rw [e1.regs .rdx (by simp), divRes_rdx32, hn, hbn, zext_ofInt32 _ (by decide)] at v2
    rw [divRes_rax32, hn, hbn, zext_ofInt32 _ (by decide)] at v1
    rw [e2.regs .rax (by simp), v1, v2, hq, hr]
    exact ⟨rfl, rfl, RegEffect.comp hd.eff (RegEffect.comp (rs := [.rax, .rdx]) (divRes_eff32 _ _ _ _)
      (RegEffect.comp (rs := [.rax, .rdx]) e1 e2 (by simp) (by simp)) (by simp) (by simp)) (by simp) (by simp)⟩

/-- **The division core**: from `rax = a`, `rcx = b`, with the `w`-bit
divisor nonzero and, signed, no overflow (`Mx`'s `div` is defined exactly
then), `divCore signed w` leaves the `w`-bit quotient in `rax` and the
remainder in `rdx`, zero-extended, touching only `rax`, `rcx`, `rdx`. -/
theorem divCore_ok (signed : Bool) (w : IR.Bits) (a b : BitVec 64) (s : MachineData) (pc : Int64)
    (ha : s.regs.get64 .rax = a) (hb : s.regs.get64 .rcx = b) (h0 : b.truncate w.n ≠ 0)
    (hov : signed = true → ¬(a.truncate w.n = BitVec.intMin w.n ∧ b.truncate w.n = BitVec.allOnes w.n))
    (hp : Spans I pc (sized (divCore signed w))) :
    SeqWp I F (fun d => d.regs.get64 .rax = Val.quotW signed w a b ∧ d.regs.get64 .rdx = Val.remW signed w a b ∧
      RegEffect s d [.rax, .rcx, .rdx]) pc (sized (divCore signed w)) s := by
  cases signed
  · exact divCoreU_ok w a b s pc ha hb h0 hp
  · exact divCoreS_ok w a b s pc ha hb h0 (hov rfl) hp

/-! ### Division by zero -/

section zero
variable [Kraken.Labels] [SymbolResolver] {s : MachineData} {p : Std.Rco Int64}
  {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}

theorem div_zero (w : Width) (hw : w ≠ .W8) (hb : s.regs.get (.low .rcx w) = 0) :
    Operation.interp (address_size := ⟨.W64⟩) (Operation.div (w := w) (.reg (.low .rcx w))) p s next jmp =
      .divide_error := by
  cases w
  · exact absurd rfl hw
  all_goals
    simp only [Operation.interp, RegOrMem.interp]
    generalize s.regs.get (.low .rcx _) = B at hb ⊢
    subst hb
    simp

theorem idiv_zero (w : Width) (hw : w ≠ .W8) (hb : s.regs.get (.low .rcx w) = 0) :
    Operation.interp (address_size := ⟨.W64⟩) (Operation.idiv (w := w) (.reg (.low .rcx w))) p s next jmp =
      .divide_error := by
  cases w
  · exact absurd rfl hw
  all_goals
    simp only [Operation.interp, RegOrMem.interp]
    generalize s.regs.get (.low .rcx _) = B at hb ⊢
    subst hb
    simp

theorem divOp_zero (signed : Bool) (w : IR.Bits) (hb : s.regs.get (.low .rcx (dwOf w)) = 0) :
    Directive.interp (divOp signed w) s p next jmp = .require_exec_access p (fun _ => .divide_error) := by
  cases signed <;> cases w <;>
  simp only [divOp, i64, Directive.interp, Instr.interp, rw] <;>
  first
  | exact congrArg (require_exec_access p) (funext fun _ => div_zero _ (by decide) hb)
  | exact congrArg (require_exec_access p) (funext fun _ => idiv_zero _ (by decide) hb)

end zero

/-- **Division by zero**: with a zero `w`-bit divisor, `divCore` runs its
set-up and reaches its division instruction in a state where that
instruction raises the divide error (`#DE`; `Out.divide`, the fault
`.divide`), whatever the instruction's span and continuations. -/
theorem divCore_zero (signed : Bool) (w : IR.Bits) (a b : BitVec 64) (s : MachineData) (pc : Int64)
    (ha : s.regs.get64 .rax = a) (hb : s.regs.get64 .rcx = b) (h0 : b.truncate w.n = 0)
    (hp : Spans I pc (sized (divPre signed w))) :
    SeqWp I F (fun d => letI := I.exe.labels; letI := I.exe.resolver
      ∀ p next jmp, Directive.interp (divOp signed w) d p next jmp = .require_exec_access p (fun _ => .divide_error))
      pc (sized (divPre signed w)) s := by
  cases signed
  · refine SeqWp.mono (fun d hd => ?_) (divPreU_ok w a b s pc ha hb hp)
    have hz : d.regs.get (.low .rcx (dwOf w)) = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [hd.b, zext_toNat, h0]
      simp
    intro _ _ _
    exact @divOp_zero I.exe.labels I.exe.resolver _ _ _ _ _ _ hz
  · refine SeqWp.mono (fun d hd => ?_) (divPreS_ok w a b s pc ha hb hp)
    have hz : d.regs.get (.low .rcx (dwOf w)) = 0 := by
      apply BitVec.eq_of_toInt_eq
      rw [hd.b, sext_toInt, h0]
      simp
    intro _ _ _
    exact @divOp_zero I.exe.labels I.exe.resolver _ _ _ _ _ _ hz

/-! ## Division makes no data access

`divCore` reads and writes registers only, so its `SeqWp` lifts to
`SeqWpA` for any access condition (`SeqWp.toA_noAcc`). -/

theorem noAcc_idivW (w : Width) (R : Reg64) : NoAccDir (i64 (w := w) (.idiv (.reg (rw w R)))) := by
  noacc
theorem noAcc_divW (w : Width) (R : Reg64) : NoAccDir (i64 (w := w) (.div (.reg (rw w R)))) := by
  noacc
theorem noAcc_divPre (sg : Bool) (w : IR.Bits) : NoAccCode (divPre sg w) := by
  cases sg <;> cases w <;> simp only [divPre, zext, rw, r32] <;> noacc_code
theorem noAcc_divOp (sg : Bool) (w : IR.Bits) : NoAccDir (divOp sg w) := by
  cases sg <;> cases w <;> first | exact noAcc_divW _ _ | exact noAcc_idivW _ _
theorem noAcc_divNorm (w : IR.Bits) : NoAccCode (divNorm w) := by
  cases w <;> simp only [divNorm, zext, rw, r32] <;> noacc_code
theorem noAcc_divCore (sg : Bool) (w : IR.Bits) : NoAccCode (divCore sg w) := by
  rw [divCore_eq]
  exact ((noAcc_divPre sg w).append (b := [divOp sg w]) ⟨noAcc_divOp sg w, trivial⟩).append (noAcc_divNorm w)

end VerifiedCC.Proof.Emit
