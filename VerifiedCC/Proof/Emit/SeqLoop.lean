/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SeqAtomic
import VerifiedCC.Proof.Emit.SeqTerm

/-!
# Emission proof toolkit: the `cmpxchg` loop

The code of an `Mx.Instr.aloop` (`loopCore`, Backend/X64/Seq.lean, PR A7
of docs/design/ATOMICS.md) under the sequential semantics: the object's
old value is loaded, the new one computed, and the `lock cmpxchg`, which
compares the accumulator with the object, finds them equal (the
register code between the load and it leaves the object's bytes
unchanged, and the sequential semantics has no other action in
between), so it stores the new value and sets `ZF`; the `cmovne`
then keeps the exit label, and the indirect jump goes to the exit, the
next address. So the loop runs once, as straight-line code.

* `wpA_cmpxchgM`: `lock cmpxchg [a], R` when the accumulator holds the
  object's value: one read and one write of its bytes, `ZF` set.
* `seq_loopCore`: the whole loop on `[rcx]`, the source in `rax`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64

variable {I : Image} {F : Fault → Prop} {Av : DataAccess → Prop}

section One
variable {Q : MachineState → Prop} {s : MachineData} {p : Std.Rco Int64} {next : MachineData → Effects}
  {jmp : Int64 → MachineData → Effects} [Kraken.Labels] [SymbolResolver]

/-- `lock cmpxchg [a], R` at width `w` when the accumulator's low `w`
bits are the object's value: one read and one write of the `w.bytes`
bytes at `A`; `[A] := R`, with `ZF` set. -/
theorem wpA_cmpxchgM {w : Width} {lock : Bool} {R : Reg64} {a : AddrExpr} {A : BitVec 64} {bs : List (BitVec 8)}
    (hp : I.canExec p) (ha : eaddr s a p = A) (hr : readBytes (byte s.dmem) A.toNat w.bytes = some bs)
    (hW : ∀ x, A.toNat ≤ x → x < A.toNat + w.bytes → ¬ I.ReadOnlyAt x) (hS : NatAv Av A.toNat w.bytes)
    (heq : s.regs.get (.low .rax w) = leVal w bs)
    (hn : ∀ fl : StatusFlags, fl.zf = true → WpA I s.dmem Av F Q (next
      { s with status := fl, dmem := Mem.storeInt s.dmem A w.bytes ((s.regs.get64 R).truncate w.bits).toInt })) :
    WpA I s.dmem Av F Q
      (Directive.interp (.instr (.regular .W64 w (.cmpxchg (.mem a) (.low R w)) lock)) s p next jmp) := by
  have hlt := add_le_of_readBytes (by rw [hr]; rfl)
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set]
  refine wpA_exec hp ?_
  have ha' : @MachineData.linear ⟨.W64⟩ s a.seg (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := ha
  have ha2 : ∀ fl : StatusFlags, @MachineData.linear ⟨.W64⟩ { s with status := fl } a.seg
      (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := fun _ => ha
  rw [ha']
  refine wpA_mload hr (hS.read rfl hlt) ?_
  simp only [heq, beq_self_eq_true, ite_true]
  rw [ha2]
  refine wpA_mstoreSt hr hW (hS.write rfl hlt) ?_
  rw [get_low]
  exact hn _ (by simp [StatusFlags.from_result])

end One

/-! ### Labels -/

theorem int64_add_ofNat_zero (pc : Int64) : pc + Int64.ofNat 0 = pc := by
  apply Int64.toBitVec_inj.mp; simp

/-- A label is run as nothing (it has size zero and falls through). -/
theorem SeqWp.label_cons {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {l : Kraken.Label} {cs : Code}
    (h : SeqWp I F Q pc (sized cs) s) : SeqWp I F Q pc (sized (.label l :: cs)) s := by
  refine SeqWp.head ?_
  simp only [Directive.interp, WpF, dirSize, true_and]
  rw [int64_add_ofNat_zero]; exact h

theorem Spans.label_tail {pc : Int64} {l : Kraken.Label} {cs : Code} (h : Spans I pc (sized (.label l :: cs))) :
    Spans I pc (sized cs) := by
  have := h.tail; simp only [dirSize] at this; rwa [int64_add_ofNat_zero] at this

theorem noAcc_label (l : Kraken.Label) : NoAccDir (.label l) := by noacc

/-! ### The loop's register code -/

section Regs
variable {pc : Int64} {s : MachineData}

/-- `r10 := rax`. -/
theorem seq_movR10 {Q : MachineData → Prop} {cs : Code}
    (hS : Spans I pc (sized (movReg .r10 .rax :: cs)))
    (hQ : SeqWpA I F Av Q (pc + .ofNat (dirSize (movReg .r10 .rax))) (sized cs)
      { s with regs := s.regs.set64 .r10 (s.regs.get64 .rax) }) :
    SeqWpA I F Av Q pc (sized (movReg .r10 .rax :: cs)) s := by
  refine SeqWpA.cons (Step1.toA (by unfold movReg; noacc) (step1_reg hS.1 ?_))
  simp only [Operation.interp, Operand.interp, RegOrMem.interp, Reg.interp, MachineData.set, WpF,
    MachineData.setReg, true_and, r64, Reg64s.set, get_low']
  simpa [sized] using hQ

theorem SeqWpA.label_cons {Q : MachineData → Prop} {l : Kraken.Label} {cs : Code}
    (h : SeqWpA I F Av Q pc (sized cs) s) : SeqWpA I F Av Q pc (sized (.label l :: cs)) s := by
  refine SeqWpA.head ⟨?_, by simp [Directive.interp, AccA]⟩
  simp only [Directive.interp, WpF, dirSize, true_and]
  rw [int64_add_ofNat_zero]; exact h

/-- `r11 := rax`, then `r11 := r11 op r10` at 64 bits (the flags any). -/
theorem seq_loopAlu {Q : MachineData → Prop} {cs : Code} (op : Mx.LockOp)
    (hS : Spans I pc (sized (movReg .r11 .rax :: loopAlu op :: cs)))
    (hQ : ∀ d, RegEffect s d [.r11] → d.regs.get64 .r11 = op.eval (s.regs.get64 .rax) (s.regs.get64 .r10) →
      SeqWpA I F Av Q (pc + .ofNat (dirSize (movReg .r11 .rax)) + .ofNat (dirSize (loopAlu op))) (sized cs) d) :
    SeqWpA I F Av Q pc (sized (movReg .r11 .rax :: loopAlu op :: cs)) s := by
  refine SeqWpA.cons (Step1.toA (by unfold movReg; noacc) (step1_reg hS.1 ?_))
  simp only [Operation.interp, Operand.interp, RegOrMem.interp, Reg.interp, MachineData.set, WpF,
    MachineData.setReg, true_and, r64, Reg64s.set, get_low']
  have hS2 := hS.2.1
  cases op <;> simp only [loopAlu] at hS2 hQ ⊢ <;>
    refine SeqWpA.cons (Step1.toA (by noacc) (step1_reg hS2 ?_)) <;>
    simp only [Operation.interp, Operand.interp, RegOrMem.interp, Reg.interp, MachineData.set, WpF,
      MachineData.setReg, true_and, r64, Reg64s.set, get_low'] <;>
    (try intro) <;>
    refine hQ _ ⟨fun r hr => ?_, rfl, rfl, fun _ _ => rfl⟩ ?_ <;>
    first
    | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; simp [get64_set64, hr])
    | (simp only [Mx.LockOp.eval]; exact BitVec.add_comm _ _)
    | simp [Mx.LockOp.eval]

/-- `cmovne r11, rdx`. -/
abbrev cmovR : Directive := i64 (w := .W64) (.cmovcc .nz (r64 .rdx) (.reg (r64 .r11)))

/-- The loop's exit when `ZF` is set: both labels' addresses to `r11` and
`rdx`, the `cmovne` keeps `rdx`'s (the exit's), and the jump goes there,
the next address. -/
theorem seq_loopExit {Q : MachineData → Prop} {lr le : Kraken.Label}
    (hS : Spans I pc (sized [leaLabel .r11 lr, leaLabel .rdx le, cmovR, jmpR .rdx, .label le]))
    (hz : s.status.zf = true)
    (hle : @Kraken.label! I.exe.labels le =
      pc + .ofNat (codeSize (sized [leaLabel .r11 lr, leaLabel .rdx le, cmovR, jmpR .rdx, .label le])))
    (hQ : ∀ d, RegEffect s d [.r11, .rdx] → Q d) :
    SeqWpA I F Av Q pc (sized [leaLabel .r11 lr, leaLabel .rdx le, cmovR, jmpR .rdx, .label le]) s := by
  refine SeqWp.toA_noAcc ⟨noAcc_leaLabel _ _, noAcc_leaLabel _ _, by noacc, noAcc_jmpR _, noAcc_label _, trivial⟩ ?_
  letI := I.exe.labels; letI := I.exe.resolver
  refine seq_leaLabel hS.head ?_
  refine seq_leaLabel hS.tail.head ?_
  have h3 := hS.tail.tail
  refine SeqWp.cons (step1_reg h3.head ?_)
  simp only [Operation.interp, Operand.interp, RegOrMem.interp, Reg.interp, MachineData.set, WpF,
    MachineData.setReg, true_and, r64, Reg64s.set, get_low', CondCode.interp, hz, Bool.not_true,
    Bool.false_eq_true, ite_false]
  refine SeqWp.cons (step1_reg h3.tail.head ?_)
  simp only [jmpR, Operation.interp, RelRegOrMem.interp, Reg.interp, WpF, r64, get_low', get64_set64_same,
    BitVec.setWidth_eq, Int64.ofBitVec_toBitVec]
  refine ⟨?_, SeqWp.label_cons (SeqWp.nil (hQ _ ⟨fun r hr => ?_, rfl, rfl, fun _ _ => rfl⟩))⟩
  · rw [hle]
    simp only [codeSize, sized, List.map, List.sum_cons, List.sum_nil, Nat.add_zero, int64_ofNat_add, Int64.add_assoc,
      show dirSize (.label le) = 0 from rfl]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [get64_set64, hr.1, hr.2]

/-- `lock cmpxchg r11, (rcx)` at width `w` when `rax`'s low bits are the
object's: the object gets `r11`'s low bits, `ZF` is set. -/
theorem seq_cmpxchg {Q : MachineData → Prop} {w : Bits} {bs : List (BitVec 8)} {cs : Code}
    (hS : Spans I pc (sized (X86Asm.Atomic.cmpxchgIns (kw w) atomAt .r11 :: cs)))
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rcx).toNat (kw w).bytes = some bs)
    (hW : ∀ x, (s.regs.get64 .rcx).toNat ≤ x → x < (s.regs.get64 .rcx).toNat + (kw w).bytes → ¬ I.ReadOnlyAt x)
    (hav : NatAv Av (s.regs.get64 .rcx).toNat (kw w).bytes)
    (heq : (s.regs.get64 .rax).truncate (kw w).bits = leVal (kw w) bs)
    (hQ : ∀ fl : StatusFlags, fl.zf = true →
      SeqWpA I F Av Q (pc + .ofNat (dirSize (X86Asm.Atomic.cmpxchgIns (kw w) atomAt .r11))) (sized cs)
        { s with status := fl, dmem := (Mem.storeInt s.dmem (s.regs.get64 .rcx) (kw w).bytes
          ((s.regs.get64 .r11).truncate (kw w).bits).toInt) }) :
    SeqWpA I F Av Q pc (sized (X86Asm.Atomic.cmpxchgIns (kw w) atomAt .r11 :: cs)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  exact SeqWpA.head (wpA_cmpxchgM hS.head (eaddr_atReg0 _ _ _) hr hW hav (by rw [get_low]; exact heq)
    fun fl hz => ⟨⟨rfl, hQ fl hz⟩, trivial⟩)

end Regs

theorem ldVal_trunc (w : Bits) (bs : List (BitVec 8)) : (ldVal w bs).truncate (kw w).bits = leVal (kw w) bs := by
  simp only [ldVal, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth]
  rw [BitVec.setWidth_setWidth_of_le _ (by cases w <;> decide), BitVec.setWidth_eq]

/-- **The `cmpxchg` loop** on `[rcx]`, the source in `rax`, its exit
label at the address after it: it runs once, leaving the object's old
value's low bits in `rax`, writing `old op src` at width `w`, and
changing no general register but `rax`, `rdx`, `r10` and `r11`. -/
theorem seq_loopCore {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {op : Mx.LockOp} {w : Bits}
    {lr le : Kraken.Label} {bs : List (BitVec 8)}
    (hS : Spans I pc (sized (loopCore op w lr le)))
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rcx).toNat (kw w).bytes = some bs)
    (hW : ∀ x, (s.regs.get64 .rcx).toNat ≤ x → x < (s.regs.get64 .rcx).toNat + (kw w).bytes → ¬ I.ReadOnlyAt x)
    (hav : NatAv Av (s.regs.get64 .rcx).toNat (kw w).bytes)
    (hle : @Kraken.label! I.exe.labels le = pc + .ofNat (codeSize (sized (loopCore op w lr le))))
    (hQ : ∀ d, RegsKeep s d [.rax, .rdx, .r10, .r11] → d.df = s.df →
      d.dmem = Mem.storeInt s.dmem (s.regs.get64 .rcx) (kw w).bytes
        ((op.eval (ldVal w bs) (s.regs.get64 .rax)).truncate (kw w).bits).toInt →
      (d.regs.get64 .rax).truncate (kw w).bits = leVal (kw w) bs → Q d) :
    SeqWpA I F Av Q pc (sized (loopCore op w lr le)) s := by
  have hcode : loopCore op w lr le = movReg .r10 .rax :: (loadAt w .rax ++
      (.label lr :: movReg .r11 .rax :: loopAlu op :: X86Asm.Atomic.cmpxchgIns (kw w) atomAt .r11 ::
        [leaLabel .r11 lr, leaLabel .rdx le, cmovR, jmpR .rdx, .label le])) := rfl
  rw [hcode] at hS hle ⊢
  refine seq_movR10 hS ?_
  have hS1 := hS.tail
  rw [sized_append] at hS1 ⊢
  obtain ⟨hSa, hSb⟩ := Spans.append.mp hS1
  refine SeqWpA.append ?_
  have hc1 : ({ s with regs := s.regs.set64 .r10 (s.regs.get64 .rax) } : MachineData).regs.get64 .rcx =
      s.regs.get64 .rcx := get64_set64_other (R := .r10) (S := .rcx) _ (by decide) _
  refine seq_loadAtA hSa (by rw [hc1]; exact hr) (by rw [hc1]; exact hav) fun d1 hd1 hd1a => ?_
  refine SeqWpA.label_cons ?_
  have hSc := Spans.label_tail hSb
  refine seq_loopAlu op hSc fun d2 hd2 hd2r => ?_
  have hSd := hSc.tail.tail
  have h1 : ∀ r, r ≠ .rax → r ≠ .r10 → d1.regs.get64 r = s.regs.get64 r := fun r h h' => by
    rw [hd1.regs r (by simp [h])]; exact get64_set64_other _ h' _
  have h2 : ∀ r, r ≠ .r11 → d2.regs.get64 r = d1.regs.get64 r := fun r h => hd2.regs r (by simp [h])
  have hrcx : d2.regs.get64 .rcx = s.regs.get64 .rcx := by rw [h2 .rcx (by decide), h1 .rcx (by decide) (by decide)]
  have hdm : d2.dmem = s.dmem := hd2.dmem.trans hd1.dmem
  have hrax : d2.regs.get64 .rax = ldVal w bs := by rw [h2 .rax (by decide), hd1a]
  have hr10 : d1.regs.get64 .r10 = s.regs.get64 .rax := by
    rw [hd1.regs .r10 (by simp)]; exact get64_set64_same s.regs .r10 _
  refine seq_cmpxchg hSd (by rw [hrcx, hdm]; exact hr) (by rw [hrcx]; exact hW) (by rw [hrcx]; exact hav)
    (by rw [hrax]; exact ldVal_trunc w bs) fun fl hz => ?_
  refine seq_loopExit hSd.tail hz ?_ fun d3 hd3 => ?_
  · rw [hle]
    simp only [codeSize, sized, List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_nil,
      List.sum_nil, Nat.add_zero, int64_ofNat_add, Int64.add_assoc, show dirSize (.label lr) = 0 from rfl,
      show dirSize (.label le) = 0 from rfl, Nat.zero_add]
  · refine hQ d3 (fun r hr' => ?_) (by rw [hd3.df]; exact hd2.df.trans hd1.df) ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
      rw [hd3.regs r (by simp [hr'.2.1, hr'.2.2.2])]
      show d2.regs.get64 r = _
      rw [h2 r hr'.2.2.2, h1 r hr'.1 hr'.2.2.1]
    · rw [hd3.dmem]; show Mem.storeInt d2.dmem (d2.regs.get64 .rcx) _ _ = _
      rw [hdm, hrcx, hd2r, hd1a, hr10]
    · rw [hd3.regs .rax (by simp)]; show (d2.regs.get64 .rax).truncate _ = _
      rw [hrax]; exact ldVal_trunc w bs


/-! ### The whole instruction -/

section Instrs
variable {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx}

/-- `seq_rmwDst` with a core that may change the scratch registers `K`
(not only `rax`), run at its own address (a core with a label to resolve
needs it). -/
theorem seq_rmwDstK {w : Bits} {dst src : Mx.VReg} {a : Mx.Addr} {core : Code} {A x : BitVec 64}
    {bs : List (BitVec 8)} {V : Int} {K : List Reg64} (hK : ∀ r ∈ K, r ∈ scratchRegs)
    (hS : Spans I pc (sized (c.ldV .rax src ++ c.addr a ++ core ++ zext w .rax ++ c.stV dst .rax)))
    (hx : HomeVal c.toFCtx s src x) (ha : AddrVal c I s a A) (ho : AddrOut c a [.rax, .rcx, .rdx])
    (hA : A.toNat + (kw w).bytes ≤ 2 ^ 64) (hd : HomeWritable c.toFCtx I s dst)
    (hxv : HomeAv c.toFCtx Av s src) (haa : AddrAv c Av s a) (hdv : HomeAv c.toFCtx Av s dst)
    (hcore : ∀ {Q' : MachineData → Prop} (m : MachineData),
      Spans I (pc + .ofNat (codeSize (sized (c.ldV .rax src ++ c.addr a)))) (sized core) →
      RegEffect s m [.rax, .rcx, .rdx] → m.regs.get64 .rax = x → m.regs.get64 .rcx = A →
      (∀ d, RegsKeep m d K → d.df = m.df → d.dmem = Mem.storeInt s.dmem A (kw w).bytes V →
        (d.regs.get64 .rax).truncate (kw w).bits = leVal (kw w) bs → Q' d) →
      SeqWpA I F Av Q' (pc + .ofNat (codeSize (sized (c.ldV .rax src ++ c.addr a)))) (sized core) m)
    (hQ : ∀ e, RmwPost c.toFCtx s e A (kw w).bytes V dst (ldVal w bs) → Q e) :
    SeqWpA I F Av Q pc (sized (c.ldV .rax src ++ c.addr a ++ core ++ zext w .rax ++ c.stV dst .rax)) s := by
  have hsr : Reg64.rsp ∉ scratchRegs := rsp_not_mem (fun _ h => h)
  refine seq_thenA (P := fun d => RegsKeep s d scratchRegs ∧ d.df = s.df ∧
      d.dmem = Mem.storeInt s.dmem A (kw w).bytes V ∧ d.regs.get64 .rax = ldVal w bs) hS ?_ ?_
  · intro Q1 hS1 hk1
    refine seq_thenA (P := fun d => RegsKeep s d scratchRegs ∧ d.df = s.df ∧
        d.dmem = Mem.storeInt s.dmem A (kw w).bytes V ∧ (d.regs.get64 .rax).truncate (kw w).bits = leVal (kw w) bs)
      hS1 ?_ ?_
    · intro Q2 hS2 hk2
      refine seq_thenA (P := fun m => RegEffect s m [.rax, .rcx, .rdx] ∧ m.regs.get64 .rax = x ∧
          m.regs.get64 .rcx = A) hS2
        (fun hS3 hk3 => seq_srcAddr hS3 hx ha ho hxv haa fun m h1 h2 h3 => hk3 m ⟨h1, h2, h3⟩) ?_
      intro m ⟨hm, hmx, hmA⟩ hS4
      refine hcore m hS4 hm hmx hmA fun d h1 h2 h3 h4 => hk2 d ⟨?_, by rw [h2, hm.df], h3, h4⟩
      exact (hm.regs.mono (mem_scratchRegs_of (by simp))).trans (h1.mono hK)
    · intro d ⟨h1, h2, h3, h4⟩ hS5
      refine seq_zextA hS5 fun e he hev => hk1 e ⟨h1.trans (he.regs.mono (by simp [scratchRegs])),
        by rw [he.df, h2], by rw [he.dmem, h3], by rw [hev]; exact zext_of_trunc h4⟩
  · intro d ⟨h1, h2, h3, h4⟩ hS6
    refine seq_stVA hS6 (by decide) (HomeWritable.of_store (h1 .rsp hsr) h3 hA hd) (HomeAv.of_rsp (h1 .rsp hsr) hdv)
      fun e he => hQ e ⟨d, h1, h2, h3, h4 ▸ he⟩

variable {vs : List Mx.VReg}

/-- **`aloop`** at its position `j` of block `l` (`SCtx.instrAt`), its
exit label resolved to the address after the loop: the old value to
`dst`, `op` of it and the source to the object. -/
theorem instrAt_aloop {op : Mx.LockOp} {w : Bits} {dst src : Mx.VReg} {a : Mx.Addr} {A x : BitVec 64}
    {bs : List (BitVec 8)} {l : IR.Label} {j : Nat}
    (hS : Spans I pc (sized (c.instrAt l j (.aloop op w dst a src))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.aloop op w dst a src).vregs, v ∈ vs)
    (hx : HomeVal c.toFCtx s src x) (ha : AddrVal c I s a A)
    (hr : readBytes (byte s.dmem) A.toNat (kw w).bytes = some bs)
    (hW : ∀ y, A.toNat ≤ y → y < A.toNat + (kw w).bytes → ¬ I.ReadOnlyAt y)
    (hd : HomeWritable c.toFCtx I s dst)
    (hav : ∀ v ∈ (Mx.Instr.aloop op w dst a src).vregs, HomeAv c.toFCtx Av s v)
    (hAv : NatAv Av A.toNat (kw w).bytes)
    (hle : @Kraken.label! I.exe.labels (loopEndLabel c.o c.fi l j) = pc + .ofNat (codeSize (sized
      (c.ldV .rax src ++ c.addr a ++ loopCore op w (loopLabel c.o c.fi l j) (loopEndLabel c.o c.fi l j)))))
    (hQ : ∀ e, RmwPost c.toFCtx s e A (kw w).bytes ((op.eval (ldVal w bs) x).truncate (kw w).bits).toInt
      dst (ldVal w bs) → Q e) :
    SeqWpA I F Av Q pc (sized (c.instrAt l j (.aloop op w dst a src))) s := by
  have hao : AddrOut c a [.rax, .rcx, .rdx] :=
    hsafe.addrOut (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) (by simp [scratchRegs])
  simp only [SCtx.instrAt] at hS ⊢
  refine seq_rmwDstK (K := [.rax, .rdx, .r10, .r11]) (by simp [scratchRegs]) hS hx ha hao
    (add_le_of_readBytes (by rw [hr]; rfl)) hd (hav src (by simp [Mx.Instr.vregs]))
    (addrAv_of fun v hv => hav v (by simp [Mx.Instr.vregs, hv])) (hav dst (by simp [Mx.Instr.vregs])) ?_ hQ
  intro Q' m hS' hm hmx hmA hk
  refine seq_loopCore hS' (by rw [hmA, hm.dmem]; exact hr) (by rw [hmA]; exact hW) (by rw [hmA]; exact hAv)
    ?_ fun d h1 h2 h3 h4 => hk d h1 h2 (by rw [h3, hmA, hmx, hm.dmem]) h4
  rw [hle, sized_append, codeSize, List.map_append, List.sum_append, int64_ofNat_add, Int64.add_assoc]; rfl

end Instrs

end VerifiedCC.Proof.Emit
