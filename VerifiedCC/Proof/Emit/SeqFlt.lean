/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SeqInstr
import VerifiedCC.Backend.X64.Mx.Sem

set_option linter.unusedSimpArgs false

namespace VerifiedCC.Proof.Emit
open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64

variable {I : Image} {F : Fault → Prop}

theorem seq_sse {pc : Int64} {op : AvxOperation .W128} {rest : List (Kraken.Sized Directive)}
    {Q : MachineData → Prop} {s : MachineData}
    (hsp : Spans I pc (⟨isse op, dirSize (isse op)⟩ :: rest))
    (h : Spans I (pc + .ofNat (dirSize (isse op))) rest → letI := I.exe.labels; letI := I.exe.resolver
      WpF I s.dmem F (fun st => st.pc = pc + .ofNat (dirSize (isse op)) ∧
          SeqWp I F Q (pc + .ofNat (dirSize (isse op))) rest st.data)
        (AvxOperation.interp (address_size := ⟨.W64⟩) op ⟨pc, pc + .ofNat (dirSize (isse op))⟩ s
              (fun d => .done ⟨d, pc + .ofNat (dirSize (isse op))⟩))) :
    SeqWp I F Q pc (⟨isse op, dirSize (isse op)⟩ :: rest) s := by
  refine SeqWp.cons ?_
  unfold Step1
  simp only [isse, Directive.interp, Instr.interp, WpF]
  exact ⟨hsp.1, h hsp.2⟩

/-! ### The vector registers -/

theorem replaceLow_take {w n : Nat} (old : BitVec w) (v : BitVec n) (h : n ≤ w) :
    (old.replaceLow v).take n = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.take, BitVec.replaceLow, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  rw [BitVec.append_eq, BitVec.getLsbD_append]
  simp [hi, show i < w by omega]

@[simp] theorem xget_setLegacy_self (z : RegZmms) (r : RegMm) (v : BitVec 128) :
    (z.setLegacy (AvxReg.xmm r) v).get (AvxReg.xmm r) = v := by
  cases r <;> simp only [RegZmms.get, RegZmms.setLegacy, RegZmms.get512, RegZmms.set512, AvxReg.base] <;>
    exact replaceLow_take _ _ (by decide)

@[simp] theorem xget_setLegacy_ne (z : RegZmms) {r r' : RegMm} (v : BitVec 128) (h : r ≠ r') :
    (z.setLegacy (AvxReg.xmm r) v).get (AvxReg.xmm r') = z.get (AvxReg.xmm r') := by
  cases r <;> cases r' <;> simp_all [RegZmms.get, RegZmms.setLegacy, RegZmms.get512, RegZmms.set512, AvxReg.base]

theorem take_zeroExtend {m n : Nat} (x : BitVec m) (k : Nat) (h : k ≤ n) :
    (x.zeroExtend n).take k = x.setWidth k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.take, hi, show i < n by omega]

@[simp] theorem take64_zext128 (x : BitVec 64) : (x.zeroExtend 128).take 64 = x := by
  rw [take_zeroExtend _ _ (by decide)]; simp
@[simp] theorem take32_zext128 (x : BitVec 64) : (x.zeroExtend 128).take 32 = x.setWidth 32 :=
  take_zeroExtend _ _ (by decide)
@[simp] theorem take64_replaceLow (old : BitVec 128) (v : BitVec 64) : (old.replaceLow v).take 64 = v :=
  replaceLow_take _ _ (by decide)
@[simp] theorem setWidth32_take64_replaceLow (old : BitVec 128) (v : BitVec 32) :
    ((old.replaceLow v).take 64).setWidth 32 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (·.getLsbD i) (replaceLow_take old v (by decide))
  simp only [BitVec.take, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth] at this ⊢
  simpa [hi, show i < 64 by omega] using this
@[simp] theorem take32_replaceLow (old : BitVec 128) (v : BitVec 32) : (old.replaceLow v).take 32 = v :=
  replaceLow_take _ _ (by decide)

/-- The floating cores' scratch registers `%xmm13`-`%xmm15` are not
SSE argument registers (`xmmRegs`): writing them keeps `ZKeep`. -/
theorem get512_setLegacy_scratch (z : RegZmms) {r r' : RegMm} (v : BitVec 128) (hr : r ∈ xmmRegs)
    (h' : r' = .mm13 ∨ r' = .mm14 ∨ r' = .mm15) :
    (z.setLegacy (AvxReg.xmm r') v).get512 r = z.get512 r := by
  simp only [xmmRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases h' with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Discharges `∀ r ∈ xmmRegs, z.get512 r = s.zmms.get512 r` for `z` a
chain of writes to `%xmm13`-`%xmm15` over `s.zmms`. -/
macro "zkeep" : tactic => `(tactic|
  (intro r hr
   simp only [get512_setLegacy_scratch _ _ hr (Or.inl rfl), get512_setLegacy_scratch _ _ hr (Or.inr (Or.inl rfl)),
     get512_setLegacy_scratch _ _ hr (Or.inr (Or.inr rfl)), x13, x14, x15]))

/-- One SSE instruction (`isse`; a general-register one is `rstep`). -/
macro "sstep" : tactic => `(tactic|
  (refine seq_sse ‹Spans _ _ (_ :: _)› (fun _ => ?_)
   simp only [AvxOperation.interp, RegOrMem.interp, AvxRegOrMem.interpScalar, MachineData.sseScalar,
     MachineData.set, WpF, MachineData.setReg, MachineData.setAvxLegacyReg, true_and]
   try intros))

theorem imm1_count [Kraken.Labels] [SymbolResolver] (s : MachineData) (p : Std.Rco Int64) (w : Width) :
    (ShiftCountExpr.imm8 (.int64 1)).interpMasked s p w = 1 := by
  cases w <;> simp [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!, BitVec.take]

/-! ### Moves between general and vector registers (`toX`, `fromX`) -/

theorem get512_setLegacy_ne (z : RegZmms) {r r' : RegMm} (v : BitVec 128) (h : r ≠ r') :
    (z.setLegacy (AvxReg.xmm r) v).get512 r' = z.get512 r' := by
  cases r <;> cases r' <;> first | rfl | exact absurd rfl h

theorem get512_setLegacy_self (z : RegZmms) (r : RegMm) (v : BitVec 128) :
    (z.setLegacy (AvxReg.xmm r) v).get512 r = (z.get512 r).replaceLow v := by
  cases r <;> rfl

theorem take_take512 (x : BitVec 512) : (x.take 128).take 64 = x.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.take, hi]

theorem setWidth64_replaceLow_zext (old : BitVec 512) (x : BitVec 64) :
    ((old.replaceLow (x.zeroExtend 128)).setWidth 64) = x := by
  rw [← take_take512, replaceLow_take _ _ (by decide), take64_zext128]

theorem seq_toX {pc : Int64} {r : RegMm} {R : Reg64} {rest : List (Kraken.Sized Directive)} {Q : MachineData → Prop}
    {s : MachineData} (hsp : Spans I pc (⟨toX (.xmm r) R, dirSize (toX (.xmm r) R)⟩ :: rest))
    (h : Spans I (pc + .ofNat (dirSize (toX (.xmm r) R))) rest →
      SeqWp I F Q (pc + .ofNat (dirSize (toX (.xmm r) R))) rest
        { s with zmms := s.zmms.setLegacy (AvxReg.xmm r) ((s.regs.get64 R).zeroExtend 128) }) :
    SeqWp I F Q pc (⟨toX (.xmm r) R, dirSize (toX (.xmm r) R)⟩ :: rest) s := by
  simp only [toX] at hsp h ⊢
  sstep
  simp only [r64, get_low'] at *
  exact h ‹_›

theorem seq_fromX {pc : Int64} {r : RegMm} {R : Reg64} {rest : List (Kraken.Sized Directive)} {Q : MachineData → Prop}
    {s : MachineData} (hsp : Spans I pc (⟨fromX R (.xmm r), dirSize (fromX R (.xmm r))⟩ :: rest))
    (h : Spans I (pc + .ofNat (dirSize (fromX R (.xmm r)))) rest →
      SeqWp I F Q (pc + .ofNat (dirSize (fromX R (.xmm r)))) rest
        { s with regs := s.regs.set64 R (xlo s r) }) :
    SeqWp I F Q pc (⟨fromX R (.xmm r), dirSize (fromX R (.xmm r))⟩ :: rest) s := by
  simp only [fromX] at hsp h ⊢
  sstep
  simp only [r64, Reg64s.set, xlo, RegZmms.get, AvxReg.base, AvxWidth.bits, Width.bits] at *
  rw [take_take512]; exact h ‹_›

/-- One general-purpose instruction. -/
macro "rstep" : tactic => `(tactic|
  (refine seq_reg ‹Spans _ _ (_ :: _)› (fun _ => ?_)
   simp only [Operation.interp, Operand.interp, RegOrMem.interp, Reg.interp, MachineData.set, WpF,
     MachineData.setReg, true_and, imm1_count, Width.bits, Reg64s.set, get_low', get64_set64, reduceCtorEq,
     ↓reduceIte, beq_self_eq_true, Nat.reduceBEq, Nat.reduceLT, ConstExpr.interp!]
   try intros))

/-- The simp set that reads the registers back after a run. -/
macro "fregs" : tactic => `(tactic|
  simp only [SeqWp, x13, x14, x15, xget_setLegacy_self, ne_eq, reduceCtorEq, not_false_eq_true, xget_setLegacy_ne,
    AvxWidth.bits, Width.bits, take64_zext128, take32_zext128, take64_replaceLow, take32_replaceLow, r64, r32,
    Reg64s.set, get_low', get64_set64_same, get64_set64, reduceCtorEq, ↓reduceIte, BitVec.setWidth_eq] at *)

/-- After a sequence: `rax` is `v`, no other general register changed, memory and
the direction flag are kept, and the SSE argument bank `%xmm0`-`%xmm7` is kept
(`hz`, `ZKeep`); the other vector registers and the status flags are any. -/
theorem regEffect_rax {s : MachineData} {v : BitVec 64} {z : RegZmms} {st : StatusFlags}
    (hz : ∀ r ∈ xmmRegs, z.get512 r = s.zmms.get512 r := by zkeep) :
    RegEffect s { s with regs := s.regs.set64 .rax v, zmms := z, status := st } [.rax] :=
  ⟨fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; simp [get64_set64, hr], rfl, rfl, hz⟩

theorem fbinCore_ok (f : C.FFmt) (op : IR.FBin) (a b : BitVec 64) (s : MachineData) (pc : Int64)
    (ha : s.regs.get64 .rax = a) (hb : s.regs.get64 .rcx = b) (hp : Spans I pc (sized (fbinCore f op))) :
    SeqWp I F (fun d => d.regs.get64 .rax = Mx.fput (IR.farithBits op f (Mx.fget f a) (Mx.fget f b)) ∧
      RegEffect s d [.rax]) pc (sized (fbinCore f op)) s := by
  cases f <;> cases op <;>
  simp only [fbinCore, fbinOp, toX, ofX, sized, List.map] at hp ⊢ <;>
  sstep <;> sstep <;> sstep <;> sstep <;>
  fregs <;> simp only [ha, hb] <;> exact ⟨rfl, regEffect_rax⟩

/-- `rax := rax` converted from `f` to `f'`. -/
theorem fcvtCore_ok (f f' : C.FFmt) (a : BitVec 64) (s : MachineData) (pc : Int64)
    (ha : s.regs.get64 .rax = a) (hp : Spans I pc (sized (fcvtCore f f'))) :
    SeqWp I F (fun d => d.regs.get64 .rax = Mx.fput (IR.fconvBits f f' (Mx.fget f a)) ∧
      RegEffect s d [.rax]) pc (sized (fcvtCore f f')) s := by
  cases f <;> cases f' <;> simp only [fcvtCore, fbits] at hp ⊢
  · exact seq_zext hp fun d hd hv => ⟨by rw [hv, ha]; simp [Val.zext, Mx.fput, Mx.fget, IR.fconvBits, IR.Bits.n], hd⟩
  · simp only [toX, ofX, sized, List.map] at hp ⊢
    sstep; sstep; sstep; fregs; simp only [ha]; exact ⟨rfl, regEffect_rax⟩
  · simp only [toX, ofX, sized, List.map] at hp ⊢
    sstep; sstep; sstep; fregs; simp only [ha]; exact ⟨rfl, regEffect_rax⟩
  · exact seq_zext hp fun d hd hv => ⟨by rw [hv, ha]; simp [Val.zext, Mx.fput, Mx.fget, IR.fconvBits, IR.Bits.n], hd⟩

/-- `rax := -rax` in format `f`: the sign bit flipped at the format's width. -/
theorem fnegCore_ok (f : C.FFmt) (a : BitVec 64) (s : MachineData) (pc : Int64)
    (ha : s.regs.get64 .rax = a) (hp : Spans I pc (sized (fnegCore f))) :
    SeqWp I F (fun d => d.regs.get64 .rax = Val.aluW .xor (fbits f) a (signBit f) ∧
      RegEffect s d [.rax, .rcx]) pc (sized (fnegCore f)) s :=
  seq_then (P := fun m => RegEffect s m [.rcx] ∧ m.regs.get64 .rcx = signBit f) hp
    (fun hS hk => seq_ldImm hS fun d h1 h2 => hk d ⟨h1, h2⟩)
    fun m ⟨h1, h2⟩ hS2 => SeqWp.mono (fun d ⟨hv, he⟩ => ⟨hv, RegEffect.comp h1 he (by simp) (by simp)⟩)
      (aluCore_ok .xor (fbits f) a _ m _ (by rw [h1.regs .rax (by simp), ha]) h2 hS2)

/-- The 64-bit integer to format `f` (`cvtsi2ss`/`cvtsi2sd` from 64 bits). -/
def cvtsiK : C.FFmt → BitVec 64 → BitVec 64
  | .f32, x => Mx.fput (f := .f32) (X86Float.F32.ofInt64 (.ofBitVec x)).toBits
  | .f64, x => Mx.fput (f := .f64) (X86Float.F64.ofInt64 (.ofBitVec x)).toBits

/-- Format `f` truncated to a 64-bit integer (`cvttss2si`/`cvttsd2si`). -/
def cvttK : (f : C.FFmt) → BitVec f.bits → BitVec 64
  | .f32, x => (X86Float.F32.cvtt64 (.ofBits x)).toBitVec
  | .f64, x => (X86Float.F64.cvtt64 (.ofBits x)).toBitVec

/-- The conversion and the move back. -/
theorem cvtsiTail_ok (f : C.FFmt) (x : BitVec 64) (s : MachineData) (pc : Int64)
    (ha : s.regs.get64 .rax = x) (hp : Spans I pc (sized [isse (cvtsiOp f x14 .rax), ofX f .rax x14])) :
    SeqWp I F (fun d => d.regs.get64 .rax = cvtsiK f x ∧ RegEffect s d [.rax]) pc
      (sized [isse (cvtsiOp f x14 .rax), ofX f .rax x14]) s := by
  cases f <;> simp only [cvtsiOp, ofX, sized, List.map] at hp ⊢ <;> sstep <;> sstep <;> fregs <;>
    simp only [ha, Width.cvtsi2ss, Width.cvtsi2sd] <;> exact ⟨rfl, regEffect_rax⟩

theorem cvttHead_ok (f : C.FFmt) (a : BitVec 64) (s : MachineData) (pc : Int64)
    (ha : s.regs.get64 .rax = a) (hp : Spans I pc (sized [toX x14 .rax, isse (cvttOp f .rax x14)])) :
    SeqWp I F (fun d => d.regs.get64 .rax = cvttK f (Mx.fget f a) ∧ RegEffect s d [.rax]) pc
      (sized [toX x14 .rax, isse (cvttOp f .rax x14)]) s := by
  cases f <;> simp only [cvttOp, toX, sized, List.map] at hp ⊢ <;> sstep <;> sstep <;> fregs <;>
    simp only [ha, Width.cvttss2si, Width.cvttsd2si] <;> exact ⟨rfl, regEffect_rax⟩

/-- The IEEE predicate of a comparison. -/
def cmpPredOf : IR.Cmp → IEEEFloat.CmpPred
  | .eq => .eq | .ne => .ne | .lt => .lt | .le => .le | .gt => .gt | .ge => .ge

/-- The comparison `x op y` in format `f` (one `ucomis*`, then the
predicate's truth table). -/
def fcmpK : (f : C.FFmt) → IR.Cmp → BitVec f.bits → BitVec f.bits → Bool
  | .f32, op, x, y => X86Float.F32.cmpPred (cmpPredOf op) (.ofBits x) (.ofBits y)
  | .f64, op, x, y => X86Float.F64.cmpPred (cmpPredOf op) (.ofBits x) (.ofBits y)

/-- The flag tests after `ucomis*`, for each outcome of the comparison. -/
macro "fcmp_fin" : tactic => `(tactic|
  (refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, by zkeep⟩⟩
   · generalize X86Float.F64.cmp _ _ = c
     cases c <;> simp [get64_set64, setWidth_replaceLow, CondCode.interp, StatusFlags.ofRflags,
       X86Float.SSE.rflags, IEEEFloat.CmpPred.holds, IEEEFloat.CmpPred.onLt, IEEEFloat.CmpPred.onEq,
       IEEEFloat.CmpPred.onGt, IEEEFloat.CmpPred.onUnordered]
   · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; simp [get64_set64, hr]))

macro "fcmp_fin32" : tactic => `(tactic|
  (refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, by zkeep⟩⟩
   · generalize X86Float.F32.cmp _ _ = c
     cases c <;> simp [get64_set64, setWidth_replaceLow, CondCode.interp, StatusFlags.ofRflags,
       X86Float.SSE.rflags, IEEEFloat.CmpPred.holds, IEEEFloat.CmpPred.onLt, IEEEFloat.CmpPred.onEq,
       IEEEFloat.CmpPred.onGt, IEEEFloat.CmpPred.onUnordered]
   · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; simp [get64_set64, hr]))

/-- `rax := (rax op rcx) ? 1 : 0` in format `f`. -/
theorem fsetccCore_ok (f : C.FFmt) (op : IR.Cmp) (a b : BitVec 64) (s : MachineData) (pc : Int64)
    (ha : s.regs.get64 .rax = a) (hb : s.regs.get64 .rcx = b) (hp : Spans I pc (sized (fsetccCore f op))) :
    SeqWp I F (fun d => d.regs.get64 .rax = BitVec.ofNat 64 (fcmpK f op (Mx.fget f a) (Mx.fget f b)).toNat ∧
      RegEffect s d [.rax, .rcx]) pc (sized (fsetccCore f op)) s := by
  cases f <;> cases op <;>
  simp only [fsetccCore, fcmpSet, fcmpSwap, ucomiOp, toX, zext, sized, List.map, List.cons_append, List.nil_append,
    ite_true, ite_false, Bool.false_eq_true, rw, r32] at hp ⊢
  all_goals (sstep; sstep; sstep)
  case' f32.eq | f32.ne | f64.eq | f64.ne => rstep; rstep
  all_goals (rstep; rstep; fregs)
  all_goals simp only [ha, hb, fcmpK, cmpPredOf, Mx.fget, C.FFmt.bits, BitVec.setWidth_eq]
  case' f32.lt => simp only [← X86Float.F32.cmpPred_swap IEEEFloat.CmpPred.lt]
  case' f32.le => simp only [← X86Float.F32.cmpPred_swap IEEEFloat.CmpPred.le]
  case' f64.lt => simp only [← X86Float.F64.cmpPred_swap IEEEFloat.CmpPred.lt]
  case' f64.le => simp only [← X86Float.F64.cmpPred_swap IEEEFloat.CmpPred.le]
  all_goals simp only [IEEEFloat.CmpPred.swap, X86Float.F64.cmpPred, X86Float.F64.cmpRflags,
    X86Float.F32.cmpPred, X86Float.F32.cmpRflags]
  case' f32.eq | f32.ne | f32.lt | f32.le | f32.gt | f32.ge => fcmp_fin32
  all_goals fcmp_fin

/-- The unsigned 64-bit integer to format `f`. -/
def cvtuK : C.FFmt → BitVec 64 → BitVec 64
  | .f32, x => Mx.fput (f := .f32) (X86Float.F32.ofUInt64 (.ofBitVec x)).toBits
  | .f64, x => Mx.fput (f := .f64) (X86Float.F64.ofUInt64 (.ofBitVec x)).toBits

theorem add_self_shl (x : BitVec 64) : x + x = x <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- The halving of `u64ToFltCore`'s first five instructions. -/
theorem halve_eq (a : BitVec 64) :
    BitVec.ushiftRight
      (BitVec.zeroExtend 64 (BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.setWidth 32 a)) &&& BitVec.truncate 32 1#64) +
        BitVec.zeroExtend 64 (BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.setWidth 32 a)) &&& BitVec.truncate 32 1#64) |||
        a) 1 = (a >>> 1) ||| (a &&& 1#64) := by
  rw [add_self_shl]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [← BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.truncate_eq_setWidth]
  by_cases h0 : i = 0
  · subst h0; simp [Bool.or_comm]
  · have h1 : (1#64).getLsbD i = false := by
      simp [BitVec.getLsbD_one, h0]
    by_cases h63 : 1 + i < 64
    · simp [h0, h1, show ¬ (1 + i < 1) by omega, h63, show 1 + i - 1 ≠ 0 by omega]
    · simp [h1, h63, show 1 + i ≥ 64 by omega]

/-- The sign test of the library's `uint64` sequences (`0x8000000000000000 ≤ n`) is the
most significant bit of the register. -/
theorem u64_le_iff_msb (a : BitVec 64) : ((0x8000000000000000 : UInt64) ≤ ⟨a⟩) ↔ a.msb = true := by
  rw [BitVec.msb_eq_decide]
  simp only [UInt64.le_iff_toNat_le, decide_eq_true_eq]
  show 2 ^ 63 ≤ a.toNat ↔ _
  simp

/-- The unsigned 64-bit integer to format `f` (`u64ToFltCore`). -/
theorem u64ToFltCore_ok (f : C.FFmt) (a : BitVec 64) (s : MachineData) (pc : Int64)
    (ha : s.regs.get64 .rax = a) (hp : Spans I pc (sized (u64ToFltCore f))) :
    SeqWp I F (fun d => d.regs.get64 .rax = cvtuK f a ∧ RegEffect s d [.rax, .rcx, .rdx]) pc
      (sized (u64ToFltCore f)) s := by
  cases f <;> simp only [u64ToFltCore, cvtsiOp, fbinOp, ofX, movReg, sized, List.map, r32] at hp ⊢ <;>
  rstep <;> rstep <;> rstep <;> rstep <;> rstep <;> rstep <;> rstep <;>
  sstep <;> sstep <;> sstep <;> sstep <;> sstep <;>
  rstep <;> rstep <;> rstep <;>
  fregs <;>
  simp only [ha, StatusFlags.from_result, CondCode.interp, Int64.toBitVec_one, BitVec.and_self, halve_eq] at * <;>
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, by zkeep⟩⟩
  · rw [cvtuK, ← X86Float.Consumer.u64ToF32_eq]
    cases hm : a.msb <;> simp [X86Float.Consumer.u64ToF32With, hm, u64_le_iff_msb, Width.cvtsi2ss, Mx.fput] <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; simp [get64_set64, hr]
  · rw [cvtuK, ← X86Float.Consumer.u64ToF64_eq]
    cases hm : a.msb <;> simp [X86Float.Consumer.u64ToF64With, hm, u64_le_iff_msb, Width.cvtsi2sd, Mx.fput] <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; simp [get64_set64, hr]

theorem nc_ofRflags (c : IEEEFloat.Spec.Cmp) :
    CondCode.nc.interp (StatusFlags.ofRflags (UInt64.ofNat (X86Float.SSE.rflags c)).toBitVec) =
      !(c == .lt || c == .unordered) := by
  cases c <;> simp [CondCode.interp, StatusFlags.ofRflags, X86Float.SSE.rflags]

/-- The library's comparisons on the values of register lanes, as the
specification's on the lanes. -/
theorem cmp_ofBits32 (x y : BitVec 32) :
    X86Float.F32.cmp (.ofBits x) (.ofBits y) = IEEEFloat.Spec.cmp X86Float.F32.fmt x y := rfl
theorem cmp_ofBits64 (x y : BitVec 64) :
    X86Float.F64.cmp (.ofBits x) (.ofBits y) = IEEEFloat.Spec.cmp X86Float.F64.fmt x y := rfl
theorem comi_ofBits32 (x y : BitVec 32) :
    (X86Float.F32.comi (.ofBits x) (.ofBits y)).1 = IEEEFloat.Spec.cmp X86Float.F32.fmt x y := rfl
theorem comi_ofBits64 (x y : BitVec 64) :
    (X86Float.F64.comi (.ofBits x) (.ofBits y)).1 = IEEEFloat.Spec.cmp X86Float.F64.fmt x y := rfl

/-- Format `f` truncated to an unsigned 64-bit integer (`fltToU64Core`). -/
def toU64K : (f : C.FFmt) → BitVec f.bits → BitVec 64
  | .f32, x => (X86Float.Consumer.f32ToU64With .nearestEven (.ofBits x)).1.toBitVec
  | .f64, x => (X86Float.Consumer.f64ToU64With .nearestEven (.ofBits x)).1.toBitVec

theorem fltToU64Core_ok (f : C.FFmt) (a : BitVec 64) (s : MachineData) (pc : Int64)
    (ha : s.regs.get64 .rax = a) (hp : Spans I pc (sized (fltToU64Core f))) :
    SeqWp I F (fun d => d.regs.get64 .rax = toU64K f (Mx.fget f a) ∧ RegEffect s d [.rax, .rcx, .rdx]) pc
      (sized (fltToU64Core f)) s := by
  cases f <;> simp only [fltToU64Core, ldImm, two63, immSpecial, cvttOp, fbinOp, ucomiOp, toX, movImm, sized,
    List.map, List.cons_append, List.nil_append, List.append_assoc, List.singleton_append] at hp ⊢ <;> simp (config := {decide := true}) only [ite_true, ite_false, List.cons_append, List.nil_append, List.append_assoc, List.singleton_append, List.map_cons, List.map_nil, List.map_append] at hp ⊢
  all_goals (sstep; rstep; sstep; sstep; sstep; sstep; rstep; rstep; rstep; sstep; sstep; rstep; fregs)
  all_goals refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, by zkeep⟩⟩
  rotate_left
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; simp [get64_set64, hr]
  rotate_left
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; simp [get64_set64, hr]
  · have h2 : BitVec.setWidth 32 (Int64.ofBitVec 1593835520).toBitVec = X86Float.Consumer.F32two63 := by decide
    have h3 : ~~~(Int64.ofBitVec (~~~BitVec.ofNat 64 (2 ^ 63))).toBitVec = X86Float.Consumer.signBit64 := by decide
    simp only [ha, h2, h3, toU64K, Mx.fget, C.FFmt.bits, X86Float.Consumer.f32ToU64With, comi_ofBits32,
      X86Float.F32.cmpRflags, cmp_ofBits32]
    simp only [nc_ofRflags]
    by_cases hP : (IEEEFloat.Spec.cmp X86Float.F32.fmt (BitVec.setWidth 32 a) X86Float.Consumer.F32two63 == .lt ||
      IEEEFloat.Spec.cmp X86Float.F32.fmt (BitVec.setWidth 32 a) X86Float.Consumer.F32two63 == .unordered) = true <;>
      simp only [hP, ite_true, ite_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, not_true_eq_false, not_false_eq_true] <;> rfl
  · have h2 : (Int64.ofBitVec 4890909195324358656).toBitVec = X86Float.Consumer.F64two63 := by decide
    have h3 : ~~~(Int64.ofBitVec (~~~BitVec.ofNat 64 (2 ^ 63))).toBitVec = X86Float.Consumer.signBit64 := by decide
    simp only [ha, h2, h3, toU64K, Mx.fget, C.FFmt.bits, BitVec.setWidth_eq, X86Float.Consumer.f64ToU64With,
      comi_ofBits64,
      X86Float.F64.cmpRflags, cmp_ofBits64]
    simp only [nc_ofRflags]
    by_cases hP : (IEEEFloat.Spec.cmp X86Float.F64.fmt a X86Float.Consumer.F64two63 == .lt ||
      IEEEFloat.Spec.cmp X86Float.F64.fmt a X86Float.Consumer.F64two63 == .unordered) = true <;>
      simp only [hP, ite_true, ite_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, not_true_eq_false, not_false_eq_true] <;> rfl

/-! ### The values: the cores compute what `Mx.exec` does -/

theorem fltCmp_eq (f : C.FFmt) (op : IR.Cmp) (x y : BitVec f.bits) :
    C.fltCmp f op.op (IR.fltVal f x) (IR.fltVal f y) = some (fcmpK f op x y) := by
  cases f <;> cases op <;>
    simp [C.fltCmp, IR.fltVal, IR.Cmp.op, fcmpK, cmpPredOf, X86Float.C.Single.eq, X86Float.C.Single.ne,
      X86Float.C.Single.lt, X86Float.C.Single.le, X86Float.C.Single.gt, X86Float.C.Single.ge,
      X86Float.C.Double.eq, X86Float.C.Double.ne, X86Float.C.Double.lt, X86Float.C.Double.le,
      X86Float.C.Double.gt, X86Float.C.Double.ge]

theorem fltTruth_eq (f : C.FFmt) (x : BitVec f.bits) :
    C.fltTruth (IR.fltVal f x) = some (fcmpK f .ne x 0) := by
  cases f <;> simp [C.fltTruth, IR.fltVal, fcmpK, cmpPredOf, X86Float.C.Single.ne, X86Float.C.Double.ne]

theorem boolBits_val (b : Bool) : (IR.boolBits b).setWidth 64 = BitVec.ofNat 64 b.toNat := by
  cases b <;> rfl

theorem fneg_val (f : C.FFmt) (a : BitVec 64) {v : BitVec f.bits}
    (hv : (C.fltNeg f (IR.fltVal f (Mx.fget f a))).bind (IR.fltBits f) = some v) :
    Val.aluW .xor (fbits f) a (signBit f) = Mx.fput v := by
  cases f <;> simp only [C.fltNeg, IR.fltVal, IR.fltBits, Option.bind_some, Option.some.injEq] at hv <;> subst hv
  · show ((a ^^^ 0x80000000#64).setWidth 32).setWidth 64 = ((a.setWidth 32) ^^^ 0x80000000#32).setWidth 64
    rw [BitVec.setWidth_xor]; rfl
  · show ((a ^^^ 0x8000000000000000#64).setWidth 64).setWidth 64 = (a ^^^ 0x8000000000000000#64).setWidth 64
    rw [BitVec.setWidth_eq]

theorem ofInt_setWidth (w : IR.Bits) (t : Int) :
    (BitVec.ofInt 64 t).setWidth w.n = BitVec.ofInt w.n t := by
  apply BitVec.eq_of_toNat_eq
  cases w <;> simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt, IR.Bits.n] <;> omega

theorem f32_ofUInt64_lt (n : BitVec 64) (h : n.toNat < 2 ^ 63) :
    X86Float.F32.ofUInt64 (.ofBitVec n) = X86Float.F32.ofInt64 (.ofBitVec n) := by
  have hm : ¬ ((0x8000000000000000 : UInt64) ≤ ⟨n⟩) := by
    rw [u64_le_iff_msb, BitVec.msb_eq_decide]; simp; lia
  rw [← X86Float.Consumer.u64ToF32_eq]; simp only [X86Float.Consumer.u64ToF32With, hm, ite_false]; rfl

theorem f64_ofUInt64_lt (n : BitVec 64) (h : n.toNat < 2 ^ 63) :
    X86Float.F64.ofUInt64 (.ofBitVec n) = X86Float.F64.ofInt64 (.ofBitVec n) := by
  have hm : ¬ ((0x8000000000000000 : UInt64) ≤ ⟨n⟩) := by
    rw [u64_le_iff_msb, BitVec.msb_eq_decide]; simp; lia
  rw [← X86Float.Consumer.u64ToF64_eq]; simp only [X86Float.Consumer.u64ToF64With, hm, ite_false]; rfl

theorem itof_s_val (w : IR.Bits) (f : C.FFmt) (x : BitVec 64) {v : BitVec f.bits}
    (hv : IR.fltBits f (IR.intToFltS true f (IR.ival true (Mx.low w x))) = some v) :
    cvtsiK f (Val.sext w x) = Mx.fput v := by
  cases f <;> simp only [IR.intToFltS, IR.fltBits, IR.ival, ite_true, Option.some.injEq] at hv <;> subst hv <;> rfl

theorem zext_ofNat (w : IR.Bits) (x : BitVec 64) :
    Val.zext w x = BitVec.ofInt 64 ((Mx.low w x).toNat : Int) := by
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  cases w <;> simp [Val.zext, Mx.low, IR.Bits.n]

theorem itof_u_val (w : IR.Bits) (hw : w ≠ .b64) (f : C.FFmt) (x : BitVec 64) {v : BitVec f.bits}
    (hv : IR.fltBits f (IR.intToFltS false f (IR.ival false (Mx.low w x))) = some v) :
    cvtsiK f (Val.zext w x) = Mx.fput v := by
  have hlt : (Val.zext w x).toNat < 2 ^ 63 := by
    cases w <;> simp [Val.zext, IR.Bits.n] at hw ⊢ <;> omega
  rw [zext_ofNat] at hlt ⊢
  cases f <;> simp only [IR.intToFltS, IR.fltBits, IR.ival, Bool.false_eq_true, ite_false, Option.some.injEq] at hv <;>
    subst hv
  · show Mx.fput (f := .f32) (X86Float.F32.ofInt64 _).toBits =
      Mx.fput (f := .f32) (X86Float.F32.ofUInt64 _).toBits
    rw [f32_ofUInt64_lt _ hlt]
  · show Mx.fput (f := .f64) (X86Float.F64.ofInt64 _).toBits =
      Mx.fput (f := .f64) (X86Float.F64.ofUInt64 _).toBits
    rw [f64_ofUInt64_lt _ hlt]

theorem itof_u64_val (f : C.FFmt) (x : BitVec 64) {v : BitVec f.bits}
    (hv : IR.fltBits f (IR.intToFltS false f (IR.ival false (Mx.low .b64 x))) = some v) :
    cvtuK f x = Mx.fput v := by
  have hx : BitVec.ofInt 64 ((Mx.low .b64 x).toNat : Int) = x := by
    rw [BitVec.ofInt_natCast]; simp [Mx.low, IR.Bits.n]
  cases f <;> simp only [IR.intToFltS, IR.fltBits, IR.ival, Bool.false_eq_true, ite_false, Option.some.injEq, hx] at hv <;>
    subst hv <;> rfl

theorem cvtt_val (f : C.FFmt) (w : IR.Bits) (s : Bool) (hu : ¬(s = false ∧ w = .b64)) (x : BitVec f.bits) {t : Int}
    (ht : IR.fltToIntS w s f (IR.fltVal f x) = some t) : cvttK f x = BitVec.ofInt 64 t := by
  have hb : ∀ lo hi : Int, -(2 ^ 63 : Int) ≤ lo → hi ≤ 2 ^ 63 - 1 → ∀ (F : IEEEFloat.Format) (y : IEEEFloat.Bits F),
      IEEEFloat.Spec.toInt? F lo hi y = some t →
      IEEEFloat.Spec.toInt? F (X86Float.SSE.cvttLo 64) (X86Float.SSE.cvttHi 64) y = some t := by
    intro lo hi hlo hhi F y h
    obtain ⟨h1, h2, h3, h4⟩ := (X86Float.SSE.toInt?_eq_some_iff _ _ _ _).mp h
    exact (X86Float.SSE.toInt?_eq_some_iff _ _ _ _).mpr ⟨h1, h2, by unfold X86Float.SSE.cvttLo; lia,
      by unfold X86Float.SSE.cvttHi; lia⟩
  have hr : -(2 ^ 63 : Int) ≤ w.min s ∧ ((w.max s : Nat) : Int) ≤ 2 ^ 63 - 1 := by
    cases w <;> cases s <;> simp_all [IR.Bits.min, IR.Bits.max, IR.Bits.n]
  cases f <;> simp only [IR.fltToIntS, IR.fltVal] at ht
  · show (IEEEFloat.Spec.toInt X86Float.x86Policy IEEEFloat.Format.binary32 .towardZero true 64 x).1 = _
    rw [X86Float.SSE.cvtt_of_toInt?_some 64 (hb _ _ hr.1 hr.2 _ _ ht)]
  · show (IEEEFloat.Spec.toInt X86Float.x86Policy IEEEFloat.Format.binary64 .towardZero true 64 x).1 = _
    rw [X86Float.SSE.cvtt_of_toInt?_some 64 (hb _ _ hr.1 hr.2 _ _ ht)]

theorem toU64_val (f : C.FFmt) (x : BitVec f.bits) {t : Int}
    (ht : IR.fltToIntS .b64 false f (IR.fltVal f x) = some t) : toU64K f x = BitVec.ofInt 64 t := by
  have hr : IR.Bits.min .b64 false = 0 ∧ ((IR.Bits.max .b64 false : Nat) : Int) = 2 ^ 64 - 1 := by
    simp [IR.Bits.min, IR.Bits.max, IR.Bits.n]
  cases f <;> simp only [IR.fltToIntS, IR.fltVal, hr.1, hr.2] at ht <;>
    have h0 := ((X86Float.SSE.toInt?_eq_some_iff _ _ _ _).mp ht).2.2.1
  · rw [toU64K, X86Float.Consumer.f32ToU64With_eq]
    show (X86Float.Consumer.toU64Seq IEEEFloat.Format.binary32 .nearestEven X86Float.Consumer.F32two63 x).1 = _
    rw [(X86Float.Consumer.toU64Seq_of_toInt? IEEEFloat.Format.binary32_wf
      (by decide) X86Float.Consumer.F32two63_toRat _ ht).1, ← Int.toNat_of_nonneg h0, BitVec.ofInt_natCast,
      Int.toNat_natCast]
  · rw [toU64K, X86Float.Consumer.f64ToU64With_eq]
    show (X86Float.Consumer.toU64Seq IEEEFloat.Format.binary64 .nearestEven X86Float.Consumer.F64two63 x).1 = _
    rw [(X86Float.Consumer.toU64Seq_of_toInt? IEEEFloat.Format.binary64_wf
      (by decide) X86Float.Consumer.F64two63_toRat _ ht).1, ← Int.toNat_of_nonneg h0, BitVec.ofInt_natCast,
      Int.toNat_natCast]

/-- `rax :=` the `w`-bit integer `rax` of signedness `s` in format `f`. -/
theorem itofCore_ok (w : IR.Bits) (sg : Bool) (f : C.FFmt) (a : BitVec 64) (s : MachineData) (pc : Int64)
    {v : BitVec f.bits} (hv : IR.fltBits f (IR.intToFltS sg f (IR.ival sg (Mx.low w a))) = some v)
    (ha : s.regs.get64 .rax = a) (hp : Spans I pc (sized (itofCore w sg f))) :
    SeqWp I F (fun d => d.regs.get64 .rax = Mx.fput v ∧ RegEffect s d [.rax, .rcx, .rdx]) pc
      (sized (itofCore w sg f)) s := by
  unfold itofCore at hp ⊢
  cases sg
  · by_cases hw : w = .b64
    · subst hw
      simp only [Bool.false_eq_true, ite_false, ite_true] at hp ⊢
      exact SeqWp.mono (fun d ⟨h1, h2⟩ => ⟨h1.trans (itof_u64_val f a hv), h2⟩) (u64ToFltCore_ok f a s pc ha hp)
    · simp only [Bool.false_eq_true, ite_false, hw] at hp ⊢
      exact seq_then (P := fun m => RegEffect s m [.rax] ∧ m.regs.get64 .rax = Val.zext w a) hp
        (fun hS hk => seq_zext hS fun d h1 h2 => hk d ⟨h1, by rw [h2, ha]⟩)
        fun m ⟨h1, h2⟩ hS2 => SeqWp.mono (fun d ⟨hd, he⟩ =>
          ⟨hd.trans (itof_u_val w hw f a hv), RegEffect.comp h1 he (by simp) (by simp)⟩)
          (cvtsiTail_ok f _ m _ h2 hS2)
  · simp only [ite_true] at hp ⊢
    exact seq_then (P := fun m => RegEffect s m [.rax] ∧ m.regs.get64 .rax = Val.sext w a) hp
      (fun hS hk => seq_sextRax hS fun d h1 h2 => hk d ⟨h1, by rw [h2, ha]⟩)
      fun m ⟨h1, h2⟩ hS2 => SeqWp.mono (fun d ⟨hd, he⟩ =>
        ⟨hd.trans (itof_s_val w f a hv), RegEffect.comp h1 he (by simp) (by simp)⟩)
        (cvtsiTail_ok f _ m _ h2 hS2)

/-- `rax :=` `rax` in format `f` truncated to a `w`-bit integer of
signedness `s`, where that is defined. -/
theorem ftoiCore_ok (f : C.FFmt) (w : IR.Bits) (sg : Bool) (a : BitVec 64) (s : MachineData) (pc : Int64)
    {t : Int} (ht : IR.fltToIntS w sg f (IR.fltVal f (Mx.fget f a)) = some t)
    (ha : s.regs.get64 .rax = a) (hp : Spans I pc (sized (ftoiCore f w sg))) :
    SeqWp I F (fun d => d.regs.get64 .rax = (BitVec.ofInt w.n t).setWidth 64 ∧ RegEffect s d [.rax, .rcx, .rdx]) pc
      (sized (ftoiCore f w sg)) s := by
  unfold ftoiCore at hp ⊢
  by_cases hu : sg = false ∧ w = .b64
  · obtain ⟨rfl, rfl⟩ := hu
    simp only [Bool.not_false, Bool.true_and, decide_true, ite_true] at hp ⊢
    exact SeqWp.mono (fun d ⟨h1, h2⟩ => ⟨by rw [h1, toU64_val f _ ht]; exact (BitVec.setWidth_eq _).symm, h2⟩)
      (fltToU64Core_ok f a s pc ha hp)
  · have hc : (!sg && decide (w = .b64)) = false := by
      cases sg <;> simp_all
    simp only [hc, Bool.false_eq_true, ite_false] at hp ⊢
    exact seq_then (P := fun m => RegEffect s m [.rax] ∧ m.regs.get64 .rax = cvttK f (Mx.fget f a)) hp
      (fun hS hk => SeqWp.mono (fun d ⟨h1, h2⟩ => hk d ⟨h2, h1⟩) (cvttHead_ok f a s _ ha hS))
      fun m ⟨h1, h2⟩ hS2 => seq_zext hS2 fun d he hd =>
        ⟨by rw [hd, h2, cvtt_val f w sg hu _ ht, Val.zext, BitVec.truncate_eq_setWidth, ofInt_setWidth],
          RegEffect.comp h1 he (by simp) (by simp)⟩

/-! ### The floating instructions -/

section Instr
variable {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {vs : List Mx.VReg}

/-- `fbin f op d a b`. -/
theorem instr_fbin {f : C.FFmt} {op : IR.FBin} {dst a b : Mx.VReg} {x y : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.fbin f op dst a b))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.fbin f op dst a b).vregs, v ∈ vs)
    (hx : HomeVal c.toFCtx s a x) (hy : HomeVal c.toFCtx s b y) (hd : HomeWritable c.toFCtx I s dst)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (Mx.fput (IR.farithBits op f (Mx.fget f x) (Mx.fget f y))) → Q e) :
    SeqWp I F Q pc (sized (c.instr (.fbin f op dst a b))) s := by
  have heq : c.instr (.fbin f op dst a b) =
      (c.ldOp .b64 .rcx (.reg b) ++ c.ldV .rax a ++ fbinCore f op) ++ c.stV dst .rax := by
    simp [SCtx.instr, SCtx.ldOp, List.append_assoc]
  rw [heq] at hS ⊢
  have hout : HomeOut c.toFCtx a [.rcx, .rdx] :=
    hsafe.homeOut (c := c.toFCtx) (hvs a (by simp [Mx.Instr.vregs])) (by simp [scratchRegs])
  exact seq_then_stV hS (fun hS1 hk => seq_ld2_core (by simp [scratchRegs]) hS1 hy trivial hx hout
    (fun m pc' h1 h2 hp => fbinCore_ok f op x y m pc' h1 h2 hp) hk) hd hQ

/-- `fneg f d a`. -/
theorem instr_fneg {f : C.FFmt} {dst a : Mx.VReg} {x : BitVec 64} {v : BitVec f.bits}
    (hv : (C.fltNeg f (IR.fltVal f (Mx.fget f x))).bind (IR.fltBits f) = some v)
    (hS : Spans I pc (sized (c.instr (.fneg f dst a))))
    (hx : HomeVal c.toFCtx s a x) (hd : HomeWritable c.toFCtx I s dst)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (Mx.fput v) → Q e) :
    SeqWp I F Q pc (sized (c.instr (.fneg f dst a))) s := by
  have heq : c.instr (.fneg f dst a) = (c.ldV .rax a ++ fnegCore f) ++ c.stV dst .rax := by
    simp [SCtx.instr, List.append_assoc]
  rw [heq] at hS ⊢
  exact seq_then_stV hS (fun hS1 hk => seq_ld1_core (by simp [scratchRegs]) hS1 hx
    (fun m pc' h1 hp => SeqWp.mono (fun d ⟨h, he⟩ => ⟨h.trans (fneg_val f x hv), he⟩)
      (fnegCore_ok f x m pc' h1 hp)) hk) hd hQ

/-- `fcvt f f' d a`. -/
theorem instr_fcvt {f f' : C.FFmt} {dst a : Mx.VReg} {x : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.fcvt f f' dst a))))
    (hx : HomeVal c.toFCtx s a x) (hd : HomeWritable c.toFCtx I s dst)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (Mx.fput (IR.fconvBits f f' (Mx.fget f x))) → Q e) :
    SeqWp I F Q pc (sized (c.instr (.fcvt f f' dst a))) s := by
  have heq : c.instr (.fcvt f f' dst a) = (c.ldV .rax a ++ fcvtCore f f') ++ c.stV dst .rax := by
    simp [SCtx.instr, List.append_assoc]
  rw [heq] at hS ⊢
  exact seq_then_stV hS (fun hS1 hk => seq_ld1_core (by simp [scratchRegs]) hS1 hx
    (fun m pc' h1 hp => fcvtCore_ok f f' x m pc' h1 hp) hk) hd hQ

/-- `itof w s f d a`. -/
theorem instr_itof {w : IR.Bits} {sg : Bool} {f : C.FFmt} {dst a : Mx.VReg} {x : BitVec 64} {v : BitVec f.bits}
    (hv : IR.fltBits f (IR.intToFltS sg f (IR.ival sg (Mx.low w x))) = some v)
    (hS : Spans I pc (sized (c.instr (.itof w sg f dst a))))
    (hx : HomeVal c.toFCtx s a x) (hd : HomeWritable c.toFCtx I s dst)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (Mx.fput v) → Q e) :
    SeqWp I F Q pc (sized (c.instr (.itof w sg f dst a))) s := by
  have heq : c.instr (.itof w sg f dst a) = (c.ldV .rax a ++ itofCore w sg f) ++ c.stV dst .rax := by
    simp [SCtx.instr, List.append_assoc]
  rw [heq] at hS ⊢
  exact seq_then_stV hS (fun hS1 hk => seq_ld1_core (by simp [scratchRegs]) hS1 hx
    (fun m pc' h1 hp => itofCore_ok w sg f x m pc' hv h1 hp) hk) hd hQ

/-- `ftoi f w s d a`. -/
theorem instr_ftoi {f : C.FFmt} {w : IR.Bits} {sg : Bool} {dst a : Mx.VReg} {x : BitVec 64} {t : Int}
    (ht : IR.fltToIntS w sg f (IR.fltVal f (Mx.fget f x)) = some t)
    (hS : Spans I pc (sized (c.instr (.ftoi f w sg dst a))))
    (hx : HomeVal c.toFCtx s a x) (hd : HomeWritable c.toFCtx I s dst)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst ((BitVec.ofInt w.n t).setWidth 64) → Q e) :
    SeqWp I F Q pc (sized (c.instr (.ftoi f w sg dst a))) s := by
  have heq : c.instr (.ftoi f w sg dst a) = (c.ldV .rax a ++ ftoiCore f w sg) ++ c.stV dst .rax := by
    simp [SCtx.instr, List.append_assoc]
  rw [heq] at hS ⊢
  exact seq_then_stV hS (fun hS1 hk => seq_ld1_core (by simp [scratchRegs]) hS1 hx
    (fun m pc' h1 hp => ftoiCore_ok f w sg x m pc' ht h1 hp) hk) hd hQ

/-- `fsetcc f op d a b`. -/
theorem instr_fsetcc {f : C.FFmt} {op : IR.Cmp} {dst a b : Mx.VReg} {x y : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.fsetcc f op dst a b))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.fsetcc f op dst a b).vregs, v ∈ vs)
    (hx : HomeVal c.toFCtx s a x) (hy : HomeVal c.toFCtx s b y) (hd : HomeWritable c.toFCtx I s dst)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (BitVec.ofNat 64 (fcmpK f op (Mx.fget f x) (Mx.fget f y)).toNat) → Q e) :
    SeqWp I F Q pc (sized (c.instr (.fsetcc f op dst a b))) s := by
  have heq : c.instr (.fsetcc f op dst a b) =
      (c.ldOp .b64 .rcx (.reg b) ++ c.ldV .rax a ++ fsetccCore f op) ++ c.stV dst .rax := by
    simp [SCtx.instr, SCtx.ldOp, List.append_assoc]
  rw [heq] at hS ⊢
  have hout : HomeOut c.toFCtx a [.rcx, .rdx] :=
    hsafe.homeOut (c := c.toFCtx) (hvs a (by simp [Mx.Instr.vregs])) (by simp [scratchRegs])
  exact seq_then_stV hS (fun hS1 hk => seq_ld2_core (by simp [scratchRegs]) hS1 hy trivial hx hout
    (fun m pc' h1 h2 hp => fsetccCore_ok f op x y m pc' h1 h2 hp) hk) hd hQ

/-- `ftest f d a`: `a != +0.0`. -/
theorem instr_ftest {f : C.FFmt} {dst a : Mx.VReg} {x : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.ftest f dst a))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.ftest f dst a).vregs, v ∈ vs)
    (hx : HomeVal c.toFCtx s a x) (hd : HomeWritable c.toFCtx I s dst)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (BitVec.ofNat 64 (fcmpK f .ne (Mx.fget f x) 0).toNat) → Q e) :
    SeqWp I F Q pc (sized (c.instr (.ftest f dst a))) s := by
  have heq : c.instr (.ftest f dst a) =
      (c.ldOp .b64 .rcx (.imm 0) ++ c.ldV .rax a ++ fsetccCore f .ne) ++ c.stV dst .rax := by
    simp [SCtx.instr, SCtx.ldOp, List.append_assoc]
  rw [heq] at hS ⊢
  have hout : HomeOut c.toFCtx a [.rcx, .rdx] :=
    hsafe.homeOut (c := c.toFCtx) (hvs a (by simp [Mx.Instr.vregs])) (by simp [scratchRegs])
  have h0 : Mx.fget f 0 = 0 := by simp [Mx.fget]
  exact seq_then_stV hS (fun hS1 hk => seq_ld2_core (rs := [.rax, .rcx]) (by simp [scratchRegs]) hS1
    (rfl : OpVal c I s .b64 (.imm 0) 0)
    trivial hx hout (fun m pc' h1 h2 hp => by
      have := fsetccCore_ok (F := F) f .ne x 0 m pc' h1 h2 hp; rwa [h0] at this) hk) hd hQ

end Instr

/-! ### Granted accesses (issue #998)

The floating cores make no data access (`NoAccCode`); the `A` forms of the
instructions take `HomeAv` of their homes. -/

section Granted
variable {Av : DataAccess → Prop}

theorem noAcc_fbinCore (f : C.FFmt) (op : IR.FBin) : NoAccCode (fbinCore f op) := by
  cases f <;> cases op <;> simp only [fbinCore] <;> noacc_code

theorem noAcc_fnegCore (f : C.FFmt) : NoAccCode (fnegCore f) :=
  NoAccCode.append (noAcc_ldImm _ _) (noAcc_aluCore _ _)

theorem noAcc_fcvtCore (f f' : C.FFmt) : NoAccCode (fcvtCore f f') := by
  cases f <;> cases f' <;> simp only [fcvtCore] <;> first | exact noAcc_zext _ _ | noacc_code

theorem noAcc_itofCore (w : IR.Bits) (sg : Bool) (f : C.FFmt) : NoAccCode (itofCore w sg f) := by
  unfold itofCore
  split
  · exact NoAccCode.append (noAcc_sextRax _) (by cases f <;> noacc_code)
  · split
    · cases f <;> simp only [u64ToFltCore] <;> noacc_code
    · exact NoAccCode.append (noAcc_zext _ _) (by cases f <;> noacc_code)

theorem noAcc_ftoiCore (f : C.FFmt) (w : IR.Bits) (sg : Bool) : NoAccCode (ftoiCore f w sg) := by
  unfold ftoiCore
  split
  · simp only [fltToU64Core]
    refine NoAccCode.append (NoAccCode.append (NoAccCode.append (NoAccCode.append (by noacc_code)
      (noAcc_ldImm _ _)) (by cases f <;> noacc_code)) (noAcc_ldImm _ _)) (by cases f <;> noacc_code)
  · exact NoAccCode.append (by cases f <;> noacc_code) (noAcc_zext _ _)

theorem noAcc_fsetccCore (f : C.FFmt) (op : IR.Cmp) : NoAccCode (fsetccCore f op) := by
  unfold fsetccCore
  refine NoAccCode.append (NoAccCode.append ?_ ?_) (noAcc_zext _ _)
  · cases f <;> cases op <;> simp only [fcmpSwap, ite_true, ite_false, Bool.false_eq_true] <;> noacc_code
  · cases op <;> simp only [fcmpSet] <;> noacc_code

section Instr
variable {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {vs : List Mx.VReg}

theorem instr_fbinA {f : C.FFmt} {op : IR.FBin} {dst a b : Mx.VReg} {x y : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.fbin f op dst a b))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.fbin f op dst a b).vregs, v ∈ vs)
    (hx : HomeVal c.toFCtx s a x) (hy : HomeVal c.toFCtx s b y) (hd : HomeWritable c.toFCtx I s dst)
    (hav : ∀ v ∈ (Mx.Instr.fbin f op dst a b).vregs, HomeAv c.toFCtx Av s v)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (Mx.fput (IR.farithBits op f (Mx.fget f x) (Mx.fget f y))) → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.fbin f op dst a b))) s := by
  have heq : c.instr (.fbin f op dst a b) =
      (c.ldOp .b64 .rcx (.reg b) ++ c.ldV .rax a ++ fbinCore f op) ++ c.stV dst .rax := by
    simp [SCtx.instr, SCtx.ldOp, List.append_assoc]
  rw [heq] at hS ⊢
  have hout : HomeOut c.toFCtx a [.rcx, .rdx] :=
    hsafe.homeOut (c := c.toFCtx) (hvs a (by simp [Mx.Instr.vregs])) (by simp [scratchRegs])
  exact seq_then_stVA hS (fun hS1 hk => seq_ld2_coreA (by simp [scratchRegs]) (noAcc_fbinCore f op) hS1 hy trivial
    hx hout (hav b (by simp [Mx.Instr.vregs])) (hav a (by simp [Mx.Instr.vregs]))
    (fun m pc' h1 h2 hp => fbinCore_ok f op x y m pc' h1 h2 hp) hk) hd (hav dst (by simp [Mx.Instr.vregs])) hQ

theorem instr_fnegA {f : C.FFmt} {dst a : Mx.VReg} {x : BitVec 64} {v : BitVec f.bits}
    (hv : (C.fltNeg f (IR.fltVal f (Mx.fget f x))).bind (IR.fltBits f) = some v)
    (hS : Spans I pc (sized (c.instr (.fneg f dst a))))
    (hx : HomeVal c.toFCtx s a x) (hd : HomeWritable c.toFCtx I s dst)
    (hav : ∀ v ∈ (Mx.Instr.fneg f dst a).vregs, HomeAv c.toFCtx Av s v)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (Mx.fput v) → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.fneg f dst a))) s := by
  have heq : c.instr (.fneg f dst a) = (c.ldV .rax a ++ fnegCore f) ++ c.stV dst .rax := by
    simp [SCtx.instr, List.append_assoc]
  rw [heq] at hS ⊢
  exact seq_then_stVA hS (fun hS1 hk => seq_ld1_coreA (by simp [scratchRegs]) (noAcc_fnegCore f) hS1 hx
    (hav a (by simp [Mx.Instr.vregs]))
    (fun m pc' h1 hp => SeqWp.mono (fun d ⟨h, he⟩ => ⟨h.trans (fneg_val f x hv), he⟩)
      (fnegCore_ok f x m pc' h1 hp)) hk) hd (hav dst (by simp [Mx.Instr.vregs])) hQ

theorem instr_fcvtA {f f' : C.FFmt} {dst a : Mx.VReg} {x : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.fcvt f f' dst a))))
    (hx : HomeVal c.toFCtx s a x) (hd : HomeWritable c.toFCtx I s dst)
    (hav : ∀ v ∈ (Mx.Instr.fcvt f f' dst a).vregs, HomeAv c.toFCtx Av s v)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (Mx.fput (IR.fconvBits f f' (Mx.fget f x))) → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.fcvt f f' dst a))) s := by
  have heq : c.instr (.fcvt f f' dst a) = (c.ldV .rax a ++ fcvtCore f f') ++ c.stV dst .rax := by
    simp [SCtx.instr, List.append_assoc]
  rw [heq] at hS ⊢
  exact seq_then_stVA hS (fun hS1 hk => seq_ld1_coreA (by simp [scratchRegs]) (noAcc_fcvtCore f f') hS1 hx
    (hav a (by simp [Mx.Instr.vregs]))
    (fun m pc' h1 hp => fcvtCore_ok f f' x m pc' h1 hp) hk) hd (hav dst (by simp [Mx.Instr.vregs])) hQ

theorem instr_itofA {w : IR.Bits} {sg : Bool} {f : C.FFmt} {dst a : Mx.VReg} {x : BitVec 64} {v : BitVec f.bits}
    (hv : IR.fltBits f (IR.intToFltS sg f (IR.ival sg (Mx.low w x))) = some v)
    (hS : Spans I pc (sized (c.instr (.itof w sg f dst a))))
    (hx : HomeVal c.toFCtx s a x) (hd : HomeWritable c.toFCtx I s dst)
    (hav : ∀ v ∈ (Mx.Instr.itof w sg f dst a).vregs, HomeAv c.toFCtx Av s v)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (Mx.fput v) → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.itof w sg f dst a))) s := by
  have heq : c.instr (.itof w sg f dst a) = (c.ldV .rax a ++ itofCore w sg f) ++ c.stV dst .rax := by
    simp [SCtx.instr, List.append_assoc]
  rw [heq] at hS ⊢
  exact seq_then_stVA hS (fun hS1 hk => seq_ld1_coreA (by simp [scratchRegs]) (noAcc_itofCore w sg f) hS1 hx
    (hav a (by simp [Mx.Instr.vregs]))
    (fun m pc' h1 hp => itofCore_ok w sg f x m pc' hv h1 hp) hk) hd (hav dst (by simp [Mx.Instr.vregs])) hQ

theorem instr_ftoiA {f : C.FFmt} {w : IR.Bits} {sg : Bool} {dst a : Mx.VReg} {x : BitVec 64} {t : Int}
    (ht : IR.fltToIntS w sg f (IR.fltVal f (Mx.fget f x)) = some t)
    (hS : Spans I pc (sized (c.instr (.ftoi f w sg dst a))))
    (hx : HomeVal c.toFCtx s a x) (hd : HomeWritable c.toFCtx I s dst)
    (hav : ∀ v ∈ (Mx.Instr.ftoi f w sg dst a).vregs, HomeAv c.toFCtx Av s v)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst ((BitVec.ofInt w.n t).setWidth 64) → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.ftoi f w sg dst a))) s := by
  have heq : c.instr (.ftoi f w sg dst a) = (c.ldV .rax a ++ ftoiCore f w sg) ++ c.stV dst .rax := by
    simp [SCtx.instr, List.append_assoc]
  rw [heq] at hS ⊢
  exact seq_then_stVA hS (fun hS1 hk => seq_ld1_coreA (by simp [scratchRegs]) (noAcc_ftoiCore f w sg) hS1 hx
    (hav a (by simp [Mx.Instr.vregs]))
    (fun m pc' h1 hp => ftoiCore_ok f w sg x m pc' ht h1 hp) hk) hd (hav dst (by simp [Mx.Instr.vregs])) hQ

theorem instr_fsetccA {f : C.FFmt} {op : IR.Cmp} {dst a b : Mx.VReg} {x y : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.fsetcc f op dst a b))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.fsetcc f op dst a b).vregs, v ∈ vs)
    (hx : HomeVal c.toFCtx s a x) (hy : HomeVal c.toFCtx s b y) (hd : HomeWritable c.toFCtx I s dst)
    (hav : ∀ v ∈ (Mx.Instr.fsetcc f op dst a b).vregs, HomeAv c.toFCtx Av s v)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (BitVec.ofNat 64 (fcmpK f op (Mx.fget f x) (Mx.fget f y)).toNat) → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.fsetcc f op dst a b))) s := by
  have heq : c.instr (.fsetcc f op dst a b) =
      (c.ldOp .b64 .rcx (.reg b) ++ c.ldV .rax a ++ fsetccCore f op) ++ c.stV dst .rax := by
    simp [SCtx.instr, SCtx.ldOp, List.append_assoc]
  rw [heq] at hS ⊢
  have hout : HomeOut c.toFCtx a [.rcx, .rdx] :=
    hsafe.homeOut (c := c.toFCtx) (hvs a (by simp [Mx.Instr.vregs])) (by simp [scratchRegs])
  exact seq_then_stVA hS (fun hS1 hk => seq_ld2_coreA (by simp [scratchRegs]) (noAcc_fsetccCore f op) hS1 hy
    trivial hx hout (hav b (by simp [Mx.Instr.vregs])) (hav a (by simp [Mx.Instr.vregs]))
    (fun m pc' h1 h2 hp => fsetccCore_ok f op x y m pc' h1 h2 hp) hk) hd (hav dst (by simp [Mx.Instr.vregs])) hQ

theorem instr_ftestA {f : C.FFmt} {dst a : Mx.VReg} {x : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.ftest f dst a))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.ftest f dst a).vregs, v ∈ vs)
    (hx : HomeVal c.toFCtx s a x) (hd : HomeWritable c.toFCtx I s dst)
    (hav : ∀ v ∈ (Mx.Instr.ftest f dst a).vregs, HomeAv c.toFCtx Av s v)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (BitVec.ofNat 64 (fcmpK f .ne (Mx.fget f x) 0).toNat) → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.ftest f dst a))) s := by
  have heq : c.instr (.ftest f dst a) =
      (c.ldOp .b64 .rcx (.imm 0) ++ c.ldV .rax a ++ fsetccCore f .ne) ++ c.stV dst .rax := by
    simp [SCtx.instr, SCtx.ldOp, List.append_assoc]
  rw [heq] at hS ⊢
  have hout : HomeOut c.toFCtx a [.rcx, .rdx] :=
    hsafe.homeOut (c := c.toFCtx) (hvs a (by simp [Mx.Instr.vregs])) (by simp [scratchRegs])
  have h0 : Mx.fget f 0 = 0 := by simp [Mx.fget]
  exact seq_then_stVA hS (fun hS1 hk => seq_ld2_coreA (rs := [.rax, .rcx]) (by simp [scratchRegs])
    (noAcc_fsetccCore f .ne) hS1 (rfl : OpVal c I s .b64 (.imm 0) 0)
    trivial hx hout trivial (hav a (by simp [Mx.Instr.vregs])) (fun m pc' h1 h2 hp => by
      have := fsetccCore_ok (F := F) f .ne x 0 m pc' h1 h2 hp; rwa [h0] at this) hk) hd
    (hav dst (by simp [Mx.Instr.vregs])) hQ

end Instr

end Granted

end VerifiedCC.Proof.Emit
