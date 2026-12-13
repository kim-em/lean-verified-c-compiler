/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Instr

/-!
# Register-level correctness of the arithmetic cores

The Kraken sequences of `Backend/X64/Seq.lean` for ALU operations, `neg`,
`not`, shifts, comparisons (`setcc`) and branch selection (`cmovcc`) compute
the `Val` functions of that file, for every operation and width and over
every machine choice (undefined flags), touching only the registers listed.

The division core is split into `divPre ++ [divOp] ++ divNorm`
(`divCore_eq`); the arithmetic facts its proof needs (`tdiv_fits`,
`tmod_fits`, `cwd_id`) are here, the stepping proof is not yet.
-/
namespace VerifiedCC.Proof.Emit
open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64

variable {I : Image} {F : Fault → Prop}

theorem step1_reg {pc : Int64} {w : Width} {op : Operation w} {k : MachineData → Prop} {s : MachineData}
    (hp : I.canExec ⟨pc, pc + .ofNat (dirSize (i64 op))⟩)
    (h : letI := I.exe.labels; letI := I.exe.resolver
      WpF I s.dmem F (fun st => st.pc = pc + .ofNat (dirSize (i64 op)) ∧ k st.data)
        (Operation.interp (address_size := ⟨.W64⟩) op ⟨pc, pc + .ofNat (dirSize (i64 op))⟩ s
              (fun d => .done ⟨d, pc + .ofNat (dirSize (i64 op))⟩) (fun pc' d => .done ⟨d, pc'⟩))) :
    Step1 I F pc ⟨i64 op, dirSize (i64 op)⟩ k s := by
  unfold Step1
  simp only [i64, Directive.interp, Instr.interp, WpF]
  exact ⟨hp, h⟩

@[simp] theorem get64_set64_same (s : Reg64s) (r : Reg64) (v : BitVec 64) : (s.set64 r v).get64 r = v := by
  cases r <;> simp [Reg64s.set64, Reg64s.get64]

@[simp] theorem get64_set64_ne (s : Reg64s) {r r' : Reg64} (v : BitVec 64) (h : r ≠ r') :
    (s.set64 r v).get64 r' = s.get64 r' := by
  cases r <;> cases r' <;> simp_all [Reg64s.set64, Reg64s.get64]

theorem get64_set64 (s : Reg64s) (r r' : Reg64) (v : BitVec 64) :
    (s.set64 r v).get64 r' = if r' = r then v else s.get64 r' := by
  cases r <;> cases r' <;> simp [Reg64s.set64, Reg64s.get64]

theorem setWidth_replaceLow (x : BitVec 64) {n : Nat} (v : BitVec n) (h : n ≤ 64) :
    (x.replaceLow v).setWidth n = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.replaceLow, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi]
  omega

theorem extractLsb'_zero_eq (x : BitVec 64) (n : Nat) : x.extractLsb' 0 n = x.setWidth n := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat]

theorem get_low' (s : Reg64s) (r : Reg64) (w : Width) : s.get (.low r w) = (s.get64 r).setWidth w.bits := by
  cases w <;> simp [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take, extractLsb'_zero_eq]

theorem seq_reg {pc : Int64} {w : Width} {op : Operation w} {rest : List (Kraken.Sized Directive)}
    {Q : MachineData → Prop} {s : MachineData}
    (hsp : Spans I pc (⟨i64 op, dirSize (i64 op)⟩ :: rest))
    (h : Spans I (pc + .ofNat (dirSize (i64 op))) rest → letI := I.exe.labels; letI := I.exe.resolver
      WpF I s.dmem F (fun st => st.pc = pc + .ofNat (dirSize (i64 op)) ∧
          SeqWp I F Q (pc + .ofNat (dirSize (i64 op))) rest st.data)
        (Operation.interp (address_size := ⟨.W64⟩) op ⟨pc, pc + .ofNat (dirSize (i64 op))⟩ s
              (fun d => .done ⟨d, pc + .ofNat (dirSize (i64 op))⟩) (fun pc' d => .done ⟨d, pc'⟩))) :
    SeqWp I F Q pc (⟨i64 op, dirSize (i64 op)⟩ :: rest) s :=
  SeqWp.cons (step1_reg hsp.1 (h hsp.2))

/-- Run the register instructions of a sequence, one at a time. -/
macro "krun" : tactic => `(tactic| repeat (first
  | (refine seq_reg ‹Spans _ _ (_ :: _)› (fun _ => ?_)
     simp only [Operation.interp, Operand.interp, RegOrMem.interp, Reg.interp, MachineData.set, WpF,
       MachineData.setReg, true_and, SeqWp]
     try intros)))

theorem aluCore_ok (op : Mx.Alu) (w : IR.Bits) (a b : BitVec 64) (s : MachineData) (pc : Int64)
    (ha : s.regs.get64 .rax = a) (hb : s.regs.get64 .rcx = b) (hp : Spans I pc (sized (aluCore op w))) :
    SeqWp I F (fun d => d.regs.get64 .rax = Val.aluW op w a b ∧ RegEffect s d [.rax]) pc
      (sized (aluCore op w)) s := by
  cases op <;> cases w <;>
  simp only [aluCore, aluCore.zextSmall, zext, sized, List.map, List.cons_append, List.nil_append,
    List.append_nil, kw, rw, r32] at hp ⊢ <;>
  krun <;>
  simp only [Reg64s.set, get_low', get64_set64_same, ha, hb] <;>
  refine ⟨?_, fun r hr => ?_, rfl, rfl⟩ <;>
  first
  | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; simp [get64_set64, hr])
  | simp [setWidth_replaceLow, Val.aluW, Val.alu, Val.zext, IR.Bits.n, BitVec.setWidth_add, BitVec.add_comm,
      BitVec.setWidth_mul, BitVec.mul_comm, BitVec.sub_eq_add_neg, BitVec.setWidth_neg_of_le]


theorem negCore_ok (w : IR.Bits) (a : BitVec 64) (s : MachineData) (pc : Int64)
    (ha : s.regs.get64 .rax = a)
    (hp : Spans I pc (sized ([i64 (w := kw w) (.neg (.reg (rw (kw w) .rax)))] ++ aluCore.zextSmall w))) :
    SeqWp I F (fun d => d.regs.get64 .rax = Val.negW w a ∧ RegEffect s d [.rax]) pc
      (sized ([i64 (w := kw w) (.neg (.reg (rw (kw w) .rax)))] ++ aluCore.zextSmall w)) s := by
  cases w <;>
  simp only [aluCore.zextSmall, zext, sized, List.map, List.cons_append, List.nil_append,
    List.append_nil, kw, rw, r32] at hp ⊢ <;>
  krun <;>
  simp only [Reg64s.set, get_low', get64_set64_same, ha] <;>
  refine ⟨?_, fun r hr => ?_, rfl, rfl⟩ <;>
  first
  | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; simp [get64_set64, hr])
  | simp [setWidth_replaceLow, Val.negW, Val.zext, IR.Bits.n, BitVec.setWidth_neg_of_le]

theorem notCore_ok (w : IR.Bits) (a : BitVec 64) (s : MachineData) (pc : Int64)
    (ha : s.regs.get64 .rax = a)
    (hp : Spans I pc (sized ([i64 (w := kw w) (.not (.reg (rw (kw w) .rax)))] ++ aluCore.zextSmall w))) :
    SeqWp I F (fun d => d.regs.get64 .rax = Val.notW w a ∧ RegEffect s d [.rax]) pc
      (sized ([i64 (w := kw w) (.not (.reg (rw (kw w) .rax)))] ++ aluCore.zextSmall w)) s := by
  cases w <;>
  simp only [aluCore.zextSmall, zext, sized, List.map, List.cons_append, List.nil_append,
    List.append_nil, kw, rw, r32] at hp ⊢ <;>
  krun <;>
  simp only [Reg64s.set, get_low', get64_set64_same, ha] <;>
  refine ⟨?_, fun r hr => ?_, rfl, rfl⟩ <;>
  first
  | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; simp [get64_set64, hr])
  | simp [setWidth_replaceLow, Val.notW, Val.zext, IR.Bits.n, BitVec.setWidth_not]


theorem rcx_toBitVec (r : Reg64s) : r.rcx.toBitVec = r.get64 .rcx := rfl

/-- The count a shift by `cl` at width `w` uses. -/
def shCount (w : Width) (r : Reg64s) : Nat :=
  ((r.get64 .rcx).setWidth 8).toNat &&& (match w with | .W64 => 0x3f | _ => 0x1f)

/-- The state after a shift writes `v` to `rax` at width `w` with flags `st`. -/
def shRes (s : MachineData) (st : StatusFlags) (w : Width) (v : BitVec w.bits) : MachineData :=
  { s with status := st, regs := s.regs.set (.low .rax w) v }

theorem wpF_ite_iff {m : DataMem} {Q : MachineState → Prop} {c : Prop} [Decidable c] {t e : Effects} :
    WpF I m F Q (if c then t else e) ↔ (c → WpF I m F Q t) ∧ (¬c → WpF I m F Q e) := by
  split <;> simp_all

theorem wpF_undefined_iff {m : DataMem} {Q : MachineState → Prop} {α : Type} [Kraken.NondetSupportingType α]
    {g : α → Effects} : WpF I m F Q (undefined g) ↔ ∀ a, WpF I m F Q (g a) := Iff.rfl

section shifts
variable [Kraken.Labels] [SymbolResolver] {Q : MachineState → Prop} {s : MachineData} {p : Std.Rco Int64}
  {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}

/-- The Kraken shift of `rax` by `cl` for an `Mx` shift. -/
def shOp (op : Mx.ShiftOp) (w : Width) : Operation w :=
  match op with
  | .shl => .shl (.reg (.low .rax w)) .cl
  | .shr => .shr (.reg (.low .rax w)) .cl
  | .sar => .sar (.reg (.low .rax w)) .cl

/-- What the shift computes on its operand. -/
def shV (op : Mx.ShiftOp) {n : Nat} (a : BitVec n) (c : Nat) : BitVec n :=
  match op with
  | .shl => a <<< c
  | .shr => a.ushiftRight c
  | .sar => a.sshiftRight c

theorem wp_shift (op : Mx.ShiftOp) {w : Width}
    (hn : ∀ st, WpF I s.dmem F Q (next (shRes s st w (shV op (s.regs.get (.low .rax w)) (shCount w s.regs))))) :
    WpF I s.dmem F Q (Operation.interp (address_size := ⟨.W64⟩) (shOp op w) p s next jmp) := by
  have hc : ShiftCountExpr.cl.interpMasked s p w = shCount w s.regs := by
    cases w <;> rfl
  cases op <;> simp only [shOp, Operation.interp, RegOrMem.interp, hc] <;>
  by_cases h0 : shCount w s.regs = 0
  all_goals first
  | (have := hn s.status
     simp only [h0, shV, BitVec.shiftLeft_zero, BitVec.ushiftRight_zero, BitVec.sshiftRight_zero] at this
     simpa [h0, MachineData.set, MachineData.setReg, shRes] using this)
  | (simp only [h0, beq_iff_eq, ite_false, WpF]
     simp only [wpF_ite_iff, wpF_undefined_iff]
     intros
     repeat' (first | intro _ | refine ⟨fun _ => ?_, fun _ => ?_⟩ | simp only [wpF_ite_iff, wpF_undefined_iff, MachineData.set, MachineData.setReg])
     all_goals exact hn _)
end shifts

theorem shr_lift {m : Nat} (hm : m ≤ 64) (x : BitVec m) (k : Nat) :
    ((x.setWidth 64) >>> k).setWidth m = x >>> k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi]
  intro h; have := BitVec.lt_of_getLsbD h; omega

theorem sar_lift {m : Nat} (hm : m ≤ 64) (x : BitVec m) (k : Nat) :
    ((x.signExtend 64).sshiftRight k).setWidth m = x.sshiftRight k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, hi, BitVec.getElem_sshiftRight,
    BitVec.msb_signExtend]
  by_cases h1 : k + i < m
  · have h2 : ¬ 64 ≤ i := by omega
    have h3 : k + i < 64 := by omega
    simp [h1, h2, h3]
  · have h2 : ¬ 64 ≤ i := by omega
    simp [h1, h2]
    split
    · simp_all
    · split
      · obtain rfl : m = 64 := by omega
        rfl
      · rfl

theorem and31 (x : Nat) : x &&& 31 = x % 32 := Nat.and_two_pow_sub_one_eq_mod x 5
theorem and63 (x : Nat) : x &&& 63 = x % 64 := Nat.and_two_pow_sub_one_eq_mod x 6
theorem and7 (x : Nat) : x &&& 7 = x % 8 := Nat.and_two_pow_sub_one_eq_mod x 3
theorem and15 (x : Nat) : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4

theorem cnt8 (n : BitVec 64) :
    ((BitVec.setWidth 8 (BitVec.zeroExtend 64 (n.setWidth 32 &&& BitVec.truncate 32 (Int64.ofNat (8 - 1)).toBitVec))).toNat &&& 31) = n.toNat % 8 := by
  simp [BitVec.toNat_setWidth, BitVec.toNat_and, and7, and31]
  omega
theorem cnt16 (n : BitVec 64) :
    ((BitVec.setWidth 8 (BitVec.zeroExtend 64 (n.setWidth 32 &&& BitVec.truncate 32 (Int64.ofNat (16 - 1)).toBitVec))).toNat &&& 31) = n.toNat % 16 := by
  simp [BitVec.toNat_setWidth, BitVec.toNat_and, and15, and31]
  omega

theorem Bits.n_le (w : IR.Bits) : w.n ≤ 64 := by cases w <;> decide

theorem shV_val (op : Mx.ShiftOp) (w : IR.Bits) (a n : BitVec 64) :
    (shV op (a.setWidth w.n) (n.toNat % w.n)).setWidth 64 = Val.shiftW op w a n := by
  cases op <;> simp only [shV, Val.shiftW, Val.zext, Val.sext, BitVec.truncate_eq_setWidth,
    BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_shiftLeft_of_le (Bits.n_le w), shr_lift (Bits.n_le w),
    sar_lift (Bits.n_le w), BitVec.ushiftRight_eq]

theorem shiftCore_eq (op : Mx.ShiftOp) (w : IR.Bits) :
    shiftCore op w = (match w with
      | .b8 | .b16 => [i64 (w := .W32) (.and (.reg (r32 .rcx)) (.imm (.int64 (Int64.ofNat (w.n - 1)))))]
      | _ => []) ++ [i64 (shOp op (kw w))] ++ aluCore.zextSmall w := by
  cases op <;> rfl

theorem shiftCore_ok (op : Mx.ShiftOp) (w : IR.Bits) (a n : BitVec 64) (s : MachineData) (pc : Int64)
    (ha : s.regs.get64 .rax = a) (hn : s.regs.get64 .rcx = n) (hp : Spans I pc (sized (shiftCore op w))) :
    SeqWp I F (fun d => d.regs.get64 .rax = Val.shiftW op w a n ∧ RegEffect s d [.rax, .rcx]) pc
      (sized (shiftCore op w)) s := by
  rw [shiftCore_eq] at hp ⊢
  cases w <;> simp only [aluCore.zextSmall, zext, sized, List.map, List.cons_append, List.nil_append,
    List.append_nil, kw, rw, r32, IR.Bits.n] at hp ⊢
  all_goals
    try (refine seq_reg hp (fun hp => ?_)
         simp only [Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set, WpF,
           MachineData.setReg, true_and, ConstExpr.interp!]
         intro _)
    refine seq_reg hp (fun hp => ?_)
    letI := I.exe.labels; letI := I.exe.resolver
    refine wp_shift op (fun st => ?_)
    simp only [WpF, true_and, shRes]
    krun
    simp only [SeqWp, Reg64s.set, get_low', get64_set64, ha, hn, reduceCtorEq, if_true, if_false, shCount]
    refine ⟨?_, fun r hr => ?_, rfl, rfl⟩
    · first
      | rw [cnt8]
      | rw [cnt16]
      | rw [and31]
      | rw [and63]
      have h8 : ∀ m, m ∣ 256 → (BitVec.setWidth 8 n).toNat % m = n.toNat % m := by
        intro m hm; simp only [BitVec.toNat_setWidth]; exact Nat.mod_mod_of_dvd _ hm
      first
      | rw [h8 32 (by decide)]
      | rw [h8 64 (by decide)]
      | skip
      first
      | (rw [← shV_val op .b8 a n]; simp only [IR.Bits.n])
      | (rw [← shV_val op .b16 a n]; simp only [IR.Bits.n])
      | (rw [← shV_val op .b32 a n]; simp only [IR.Bits.n])
      | (rw [← shV_val op .b64 a n]; simp only [IR.Bits.n])
      all_goals
        simp only [Width.bits, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
        try rw [setWidth_replaceLow _ _ (by decide)]
        try rw [BitVec.setWidth_setWidth (by decide)]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [get64_set64, hr.1, hr.2]

theorem lt_flag (m : Nat) (hm : m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64) (x y : BitVec m) :
    ((x - y).msb != ((x - y).toInt != x.toInt - y.toInt)) = decide (x.toInt < y.toInt) := by
  have hx1 := BitVec.toInt_lt (x := x); have hx2 := BitVec.le_toInt (x := x)
  have hy1 := BitVec.toInt_lt (x := y); have hy2 := BitVec.le_toInt (x := y)
  rw [BitVec.msb_eq_toInt, BitVec.toInt_sub]
  generalize x.toInt = X at *; generalize y.toInt = Y at *
  rcases hm with rfl | rfl | rfl | rfl <;>
  simp only [Int.bmod] at * <;> norm_cast at * <;> simp at * <;> split <;> (by_cases h1 : X < Y <;> simp only [h1, decide_true, decide_false] <;> simp [bne] <;> rw [Bool.eq_iff_iff] <;> simp only [decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] <;> omega)

theorem cf_flag (m : Nat) (hm : m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64) (x y : BitVec m) :
    (((x - y).toNat : Int) != (x.toNat : Int) - y.toNat) = decide (x.toNat < y.toNat) := by
  have hx := x.isLt; have hy := y.isLt
  rw [BitVec.toNat_sub]
  generalize x.toNat = X at *; generalize y.toNat = Y at *
  rcases hm with rfl | rfl | rfl | rfl <;> simp at * <;>
    (by_cases h1 : X < Y <;> simp only [h1, decide_true, decide_false] <;> simp [bne] <;> omega)

theorem zf_flag {m : Nat} (x y : BitVec m) : (x - y == BitVec.zero m) = (x == y) := by
  rw [show BitVec.zero m = 0#m from rfl]
  by_cases h : x = y
  · subst h; rw [BitVec.sub_self]; exact (beq_self_eq_true _).trans (beq_self_eq_true _).symm
  · have : x - y ≠ 0#m := fun h' => h (by rw [← BitVec.sub_add_cancel x y, h', BitVec.zero_add])
    rw [beq_false_of_ne this, beq_false_of_ne h]

/-- `Val.cond` on two `m`-bit values. -/
def condBV (c : Mx.Cond) {m : Nat} (x y : BitVec m) : Bool :=
  match c with
  | .e => x == y | .ne => x != y
  | .l => x.slt y | .le => x.sle y | .g => y.slt x | .ge => y.sle x
  | .b => x.ult y | .be => x.ule y | .a => y.ult x | .ae => y.ule x

theorem kcond_cmp (cc : Mx.Cond) (m : Nat) (hm : m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64) (x y : BitVec m) (af : Bool) :
    (kcond cc).interp (StatusFlags.from_result (x - y)
      { cf := (x - y).unsigned != x.unsigned - y.unsigned, af,
        of := (x - y).signed != x.signed - y.signed }) = condBV cc x y := by
  have hz := zf_flag x y
  have hc := cf_flag m hm x y
  have hl := lt_flag m hm x y
  have hl' : ((x - y).msb == ((x - y).toInt != x.toInt - y.toInt)) = !decide (x.toInt < y.toInt) := by
    rw [← hl]; cases (x - y).msb <;> cases ((x - y).toInt != x.toInt - y.toInt) <;> rfl
  simp only [BitVec.unsigned, BitVec.signed] at *
  have ei : (x == y) = decide (x.toInt = y.toInt) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toInt_inj]
  have en : (x == y) = decide (x.toNat = y.toNat) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_inj]
  cases cc <;> simp only [kcond, CondCode.interp, StatusFlags.from_result, condBV, hz, hc, hl, hl',
    BitVec.slt_eq_decide, BitVec.sle_eq_decide, BitVec.ult_eq_decide, BitVec.ule_eq_decide]
  case ne => simp [bne]
  all_goals first
    | (by_cases h1 : x.toInt < y.toInt <;> simp [h1] <;> omega)
    | (by_cases h1 : x.toNat < y.toNat <;> simp [h1] <;> omega)
    | (rw [ei]; generalize x.toInt = X; generalize y.toInt = Y
       by_cases h1 : X < Y <;> by_cases h2 : X = Y <;> simp [h1, h2] <;> omega)
    | (rw [en]; generalize x.toNat = X; generalize y.toNat = Y
       by_cases h1 : X < Y <;> by_cases h2 : X = Y <;> simp [h1, h2] <;> omega)

theorem cond_eq (cc : Mx.Cond) (w : IR.Bits) (a b : BitVec 64) :
    Val.cond cc w a b = condBV cc (a.setWidth w.n) (b.setWidth w.n) := by
  cases cc <;> rfl

theorem condBV_negCond (cc : Mx.Cond) {m : Nat} (x y : BitVec m) :
    condBV (negCond cc) x y = !condBV cc x y := by
  cases cc <;> simp [negCond, condBV, bne, BitVec.slt_eq_decide, BitVec.sle_eq_decide,
    BitVec.ult_eq_decide, BitVec.ule_eq_decide, ← decide_not, Int.not_lt, Int.not_le, Nat.not_lt, Nat.not_le]

theorem setcc_val (c : Bool) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (BitVec.ofNat 8 c.toNat)) = if c then 1 else 0 := by
  cases c <;> decide

theorem setccCore_ok (cc : Mx.Cond) (w : IR.Bits) (a b : BitVec 64) (s : MachineData) (pc : Int64)
    (ha : s.regs.get64 .rax = a) (hb : s.regs.get64 .rcx = b)
    (hp : Spans I pc (sized (cmpCore w ++ [i64 (w := .W8) (.setcc (kcond cc) (.reg (rw .W8 .rax)))] ++ zext .b8 .rax))) :
    SeqWp I F (fun d => d.regs.get64 .rax = (if Val.cond cc w a b then 1 else 0) ∧ RegEffect s d [.rax]) pc
      (sized (cmpCore w ++ [i64 (w := .W8) (.setcc (kcond cc) (.reg (rw .W8 .rax)))] ++ zext .b8 .rax)) s := by
  cases w <;> simp only [cmpCore, zext, sized, List.map, List.cons_append, List.nil_append,
    List.append_nil, kw, rw, r32] at hp ⊢
  all_goals
    refine seq_reg hp (fun hp => ?_)
    simp only [Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set, WpF,
      MachineData.setReg, true_and]
    refine seq_reg hp (fun hp => ?_)
    simp only [Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set, WpF,
      MachineData.setReg, true_and]
    rw [kcond_cmp cc _ (by decide)]
    krun
    simp only [SeqWp, Reg64s.set, get_low', get64_set64, ha, hb, reduceCtorEq, ite_true, ite_false]
    refine ⟨?_, fun r hr => ?_, rfl, rfl⟩
    · simp only [Width.bits]
      rw [setWidth_replaceLow _ _ (by decide), cond_eq]
      exact setcc_val _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp [get64_set64, hr]

theorem sel_val (c : Bool) (t f : BitVec 64) :
    (if (!c) = true then f.setWidth 64 else t.setWidth 64) = if c then t else f := by
  cases c <;> simp

theorem branchSel_ok (cc : Mx.Cond) (w : IR.Bits) (a b t f : BitVec 64) (s : MachineData) (pc : Int64)
    (ha : s.regs.get64 .rax = a) (hb : s.regs.get64 .rcx = b)
    (ht : s.regs.get64 .r11 = t) (hf : s.regs.get64 .r10 = f)
    (hp : Spans I pc (sized (cmpCore w ++ [i64 (w := .W64) (.cmovcc (kcond (negCond cc)) (r64 .r11) (.reg (r64 .r10)))]))) :
    SeqWp I F (fun d => d.regs.get64 .r11 = (if Val.cond cc w a b then t else f) ∧ RegEffect s d [.r11]) pc
      (sized (cmpCore w ++ [i64 (w := .W64) (.cmovcc (kcond (negCond cc)) (r64 .r11) (.reg (r64 .r10)))])) s := by
  cases w <;> simp only [cmpCore, sized, List.map, List.cons_append, List.nil_append, kw, rw, r64] at hp ⊢
  all_goals
    refine seq_reg hp (fun hp => ?_)
    simp only [Operation.interp, Operand.interp, RegOrMem.interp, WpF, true_and]
    refine seq_reg hp (fun hp => ?_)
    simp only [Operation.interp, Operand.interp, RegOrMem.interp, MachineData.setReg, WpF, true_and]
    rw [kcond_cmp _ _ (by decide), condBV_negCond]
    simp only [SeqWp, Reg64s.set, get_low', get64_set64, ha, hb, ht, hf, reduceCtorEq, ite_true, ite_false]
    refine ⟨?_, fun r hr => ?_, rfl, rfl⟩
    · rw [cond_eq]; exact sel_val _ _ _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp [get64_set64, hr]

theorem tdiv_fits (H : Nat) (X Y : Int) (hx1 : -(H:Int) ≤ X) (hx2 : X < H)
    (hy0 : Y ≠ 0) (hov : ¬(X = -H ∧ Y = -1)) : -(H:Int) ≤ X.tdiv Y ∧ X.tdiv Y < H := by
  have h := Int.natAbs_tdiv X Y
  by_cases h1 : Y = 1
  · subst h1; simp; omega
  by_cases h2 : Y = -1
  · subst h2; simp; omega
  have hb : 2 ≤ Y.natAbs := by omega
  have : X.natAbs.div Y.natAbs ≤ X.natAbs / 2 := Nat.div_le_div_left hb (by decide)
  have : X.natAbs ≤ H := by omega
  omega

theorem tmod_fits (H : Nat) (X Y : Int) (hy1 : -(H:Int) ≤ Y) (hy2 : Y < H) (hy0 : Y ≠ 0) :
    -(H:Int) ≤ X.tmod Y ∧ X.tmod Y < H := by
  have h := Int.natAbs_tmod X Y
  have : X.natAbs % Y.natAbs < Y.natAbs := Nat.mod_lt _ (by omega)
  omega

theorem cwd_id (m : Nat) (hm : m = 32 ∨ m = 64) (x : BitVec m) :
    (x.sshiftRight (m - 1)).toInt * 2 ^ m + x.toNat = x.toInt := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  generalize x.toNat = N at *
  rcases hm with rfl | rfl <;> split <;> simp only [Nat.reduceSub, Nat.reducePow, Int.reducePow] at * <;> omega

theorem ofNat_div_toNat (m n d : Nat) (hn : n < 2 ^ m) : (BitVec.ofNat m (n / d)).toNat = n / d := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem ofNat_mod_toNat (m n d : Nat) (hn : n < 2 ^ m) : (BitVec.ofNat m (n % d)).toNat = n % d := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hn)]

/-- The part of `divCore` before the division: operand extension and the
high half. -/
def divPre : Bool → IR.Bits → Code
  | true, .b8 => [i64 (w := .W32) (.movsx (w' := .W8) (.reg (r32 .rax)) (.reg (rw .W8 .rax))),
                  i64 (w := .W32) (.movsx (w' := .W8) (.reg (r32 .rcx)) (.reg (rw .W8 .rcx))),
                  i64 (w := .W32) .cwd]
  | true, .b16 => [i64 (w := .W32) (.movsx (w' := .W16) (.reg (r32 .rax)) (.reg (rw .W16 .rax))),
                   i64 (w := .W32) (.movsx (w' := .W16) (.reg (r32 .rcx)) (.reg (rw .W16 .rcx))),
                   i64 (w := .W32) .cwd]
  | true, .b32 => [i64 (w := .W32) .cwd]
  | true, .b64 => [i64 (w := .W64) .cwd]
  | false, .b8 => zext .b8 .rax ++ zext .b8 .rcx ++ [i64 (w := .W32) (.xor (.reg (r32 .rdx)) (.reg (r32 .rdx)))]
  | false, .b16 => zext .b16 .rax ++ zext .b16 .rcx ++ [i64 (w := .W32) (.xor (.reg (r32 .rdx)) (.reg (r32 .rdx)))]
  | false, _ => [i64 (w := .W32) (.xor (.reg (r32 .rdx)) (.reg (r32 .rdx)))]

/-- The division instruction of `divCore`. -/
def divOp : Bool → IR.Bits → Directive
  | true, .b64 => i64 (w := .W64) (.idiv (.reg (rw .W64 .rcx)))
  | true, _ => i64 (w := .W32) (.idiv (.reg (rw .W32 .rcx)))
  | false, .b64 => i64 (w := .W64) (.div (.reg (rw .W64 .rcx)))
  | false, _ => i64 (w := .W32) (.div (.reg (rw .W32 .rcx)))

/-- The normalisation after the division. -/
def divNorm (w : IR.Bits) : Code :=
  match w with
  | .b8 | .b16 => zext w .rax ++ zext w .rdx
  | _ => []

theorem divCore_eq (signed : Bool) (w : IR.Bits) :
    divCore signed w = divPre signed w ++ [divOp signed w] ++ divNorm w := by
  cases signed <;> cases w <;> rfl

end VerifiedCC.Proof.Emit
