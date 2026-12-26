/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.TotalText
import VerifiedCC.Proof.Emit.ArgSrcs

/-!
# Every emitted directive is placeable

`unitChecks`' clause `dirPlaceable` asks that every instruction of the
model has a positive size, that is, that the asm library's encoder
(`X86Asm.Encode.encode`, near form) encodes it (`instrSize` is `0` on
failure; a successful encoding has an opcode). This file proves it of
every unit and every assignment with no premise (`emitUnit_placeable'`;
`emitUnit_placeable` is its form with the pipeline's unused premises):

* the instructions with a number or a label in them, symbolically: `mov`
  of a 64-bit immediate (`movImm`), the `rsp`-relative accesses with a
  32-bit displacement (`leaRsp`, `ldRsp`, `stRsp`, which route every
  larger offset through `ldImm`), an address's displacement
  (`SCtx.addr`), the stack steps (`growStep`, `shrink`: below `2 ^ 31`),
  and the `rip`-relative `lea` and the direct `call` of a label;
* every other instruction by evaluating the encoder (`decide`), over
  every register, width, operation and condition emission can use;
* then each sequence of `Seq.lean` and `Frame.lean`, the functions, and
  the sections, where a directive other than an instruction is always
  placeable (`dirPlaceable` of a label, of data of its own size, and of
  blank fill).

The one register premise of a sequence is that `rsp` is not the register
a large `ldRsp` indexes with; emission's registers (scratch, argument and
callee-saved ones) never are.

Owner: lane T (totality).
-/

namespace VerifiedCC.Proof.Emit.Placeable

open VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Backend.X64 VerifiedCC.Target X86Asm.Encode

set_option maxRecDepth 10000

/-! ## The encoder -/

/-- An encoding with an opcode. -/
def posB : Except EncodeError Encoding → Bool
  | .ok e => !e.opcode.isEmpty
  | .error _ => false

@[simp] theorem posB_ok (e : Encoding) : posB (.ok e) = !e.opcode.isEmpty := rfl
@[simp] theorem posB_err (e : EncodeError) : posB (.error e) = false := rfl
@[simp] theorem bind_ok' {ε α β : Type} (a : α) (f : α → Except ε β) :
    ((Except.ok a : Except ε α) >>= f) = f a := rfl
@[simp] theorem bind_err' {ε α β : Type} (e : ε) (f : α → Except ε β) :
    ((Except.error e : Except ε α) >>= f) = .error e := rfl
@[simp] theorem map_ok' {ε α β : Type} (a : α) (f : α → β) : (f <$> (Except.ok a : Except ε α)) = .ok (f a) := rfl
@[simp] theorem map_err' {ε α β : Type} (e : ε) (f : α → β) :
    (f <$> (Except.error e : Except ε α)) = .error e := rfl

/-- An instruction whose normal form encodes with an opcode has a positive size. -/
theorem size_pos {i : _root_.Instr} (n : NormInstr Value) (hl : lower i = .ok n)
    (h : posB (encodeNorm .near n) = true) (hr : layoutBranch i = false)
    (haw : addr64 i = true) : 0 < instrSize i := by
  cases he : encodeNorm .near n false with
  | error e => rw [he] at h; simp at h
  | ok e =>
    rw [he] at h
    simp only [posB_ok, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    have hpos : 0 < (Encoding.serialize e).size := by
      simp only [Encoding.serialize, Fragment.size, Encoding.head, List.length_append]
      have := List.length_pos_iff.2 h
      omega
    have henc : encode i .near = .ok (Encoding.serialize e) := by
      unfold encode; rw [hl]; simp only [bind_ok', he]; rfl
    unfold instrSize
    simp only [hr, haw, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false, henc]
    exact hpos

/-- Evaluate the encoder of a normal form, symbolically. -/
macro "enc_simp" : tactic => `(tactic| simp (config := {decide := true}) [encodeNorm, moffs?, gprOf, encodeRm,
  encodeMem, withModRM, rexOf, disp32, Reg64.num, Arg.isMem, NormInstr.notrackOk, NormInstr.hasMem,
  Mnem.sizeless, Mnem.usesAddrSize, Mnem.lockable, sizeBits, opc8, RegField.ofReg, regInfo, Arg.hasSeg, rmOf,
  immZ, imm8s, checkImm, Value.fitsI8, Value.constIn, symField, List.filter_cons, List.filter_nil, withOpReg,
  plain, relField, isAcc, immRange, RelocKind.withModifier, encodeChecks, encodeBody, modifierCheck,
  Arg.pcTls, Value.pcTls, NormInstr.pushGot, List.findSome?_cons, List.findSome?_nil, Mem.segGot, encodeMemBody,
  baseDisp]
  at *)

macro "enc_tac" : tactic =>
  `(tactic| (enc_simp; repeat (first | rfl | (exfalso; omega) | (split <;> enc_simp))))

/-- Evaluate the lowering to the normal form, symbolically. -/
macro "low_simp" : tactic => `(tactic| simp (config := {decide := true}) [lower, lowerOp, lowerRm, lowerOperand,
  lowerImm, lowerMem, lowerTarget, cexpr, Value.ofConstExpr, lin, Lin.add, Lin.scale, normAddr, atReg, r64,
  immKind, noPcModifier, NormInstr.hasMem, Mnem.usesAddrSize, signed, i64, relTo, unanchoredPcTls, modifierCheck,
  Arg.pcTls, Value.pcTls, NormInstr.pushGot, List.findSome?_cons, List.findSome?_nil, fitsImm] at *)

macro "low_tac" : tactic => `(tactic| (low_simp; all_goals first | rfl | exact bmod_self (by omega) (by omega)))

theorem bmod_self {c : Int} (h1 : -2 ^ 63 ≤ c) (h2 : c < 2 ^ 63) : c.bmod Int64.size = c :=
  Int.bmod_eq_of_le h1 h2

/-! ### The instructions with a number or a label -/

/-- `mov R, x` at 64 bits, for any 64-bit `x`. -/
theorem norm_movImm (R : Reg64) (x : Int) (h1 : -2 ^ 63 ≤ x) (h2 : x < 2 ^ 63) :
    posB (encodeNorm .near ({ mnem := .mov, args := [.reg ⟨.W64, .low R .W64⟩, .imm (Value.const x)] } :
      NormInstr Value)) = true := by
  cases R <;> enc_tac

/-- `rsp + c`, for a 32-bit `c`. -/
abbrev atRsp (c : Int) : Mem Value := Mem.mk (some (.reg .rsp)) none (Value.const c) none

/-- `mov R, [rsp + c]`, for a 32-bit `c`. -/
theorem norm_load (R : Reg64) (c : Int) (h1 : -2 ^ 31 ≤ c) (h2 : c < 2 ^ 31) :
    posB (encodeNorm .near ({ mnem := .mov, args := [.reg ⟨.W64, .low R .W64⟩, .mem (atRsp c)] } :
      NormInstr Value)) = true := by
  cases R <;> enc_tac

/-- `mov [rsp + c], R`, for a 32-bit `c`. -/
theorem norm_store (R : Reg64) (c : Int) (h1 : -2 ^ 31 ≤ c) (h2 : c < 2 ^ 31) :
    posB (encodeNorm .near ({ mnem := .mov, args := [.mem (atRsp c), .reg ⟨.W64, .low R .W64⟩] } :
      NormInstr Value)) = true := by
  cases R <;> enc_tac

/-- `lea R, [rsp + c]`, for a 32-bit `c`. -/
theorem norm_leaRsp (R : Reg64) (c : Int) (h1 : -2 ^ 31 ≤ c) (h2 : c < 2 ^ 31) :
    posB (encodeNorm .near ({ mnem := .lea, args := [.reg ⟨.W64, .low R .W64⟩, .mem (atRsp c)] } :
      NormInstr Value)) = true := by
  cases R <;> enc_tac

/-- `lea rcx, [rcx + c]`, for a 32-bit `c`. -/
theorem norm_leaRcx (c : Int) (h1 : -2 ^ 31 ≤ c) (h2 : c < 2 ^ 31) :
    posB (encodeNorm .near ({ mnem := .lea, args := [.reg ⟨.W64, .low .rcx .W64⟩,
      .mem (Mem.mk (some (.reg .rcx)) none (Value.const c) none)] } : NormInstr Value)) = true := by
  enc_tac

/-- `add rsp, c` and `sub rsp, c`, for a nonnegative 31-bit `c`. -/
theorem norm_aluRsp (op : AluOp) (c : Int) (h1 : 0 ≤ c) (h2 : c < 2 ^ 31) :
    posB (encodeNorm .near ({ mnem := .alu op, args := [.reg ⟨.W64, .low .rsp .W64⟩, .imm (Value.const c)] } :
      NormInstr Value)) = true := by
  cases op <;> enc_tac

/-- `lea R, [rip + l]` (to the end of the instruction). -/
theorem norm_leaLabel (R : Reg64) (l : Kraken.Label) :
    posB (encodeNorm .near ({ mnem := .lea, args := [.reg ⟨.W64, .low R .W64⟩,
      .mem (Mem.mk (some .rip) none (Value.sym l 0 (some .finish) none) none)] } : NormInstr Value)) = true := by
  cases R <;> enc_tac

/-- `call l`. -/
theorem norm_call (l : Kraken.Label) :
    posB (encodeNorm .near ({ mnem := .call, args := [.imm (Value.sym l 0 (some .finish) none)] } :
      NormInstr Value)) = true := by
  enc_tac

/-! ## Placeable code -/

/-- A directive is placeable as code: an instruction encodes. -/
def encB : Directive → Bool
  | .instr i => decide (0 < instrSize i)
  | .word n e => wordOk n e
  | _ => true

/-- Every instruction of `code` encodes. -/
def Enc (code : Code) : Prop := ∀ d ∈ code, encB d = true

theorem Enc.nil : Enc [] := fun _ h => nomatch h
theorem Enc.append {a b : Code} (ha : Enc a) (hb : Enc b) : Enc (a ++ b) := fun d hd =>
  (List.mem_append.mp hd).elim (ha d) (hb d)
theorem Enc.cons {d : Directive} {a : Code} (hd : encB d = true) (ha : Enc a) : Enc (d :: a) := by
  intro d' h; rcases List.mem_cons.1 h with rfl | h
  · exact hd
  · exact ha d' h
theorem Enc.one {d : Directive} (hd : encB d = true) : Enc [d] := Enc.cons hd Enc.nil
theorem Enc.of_all {a : Code} (h : a.all encB = true) : Enc a := fun d hd => List.all_eq_true.1 h d hd
theorem Enc.flatMap {α : Type} {l : List α} {f : α → Code} (h : ∀ x ∈ l, Enc (f x)) : Enc (l.flatMap f) := by
  intro d hd
  obtain ⟨x, hx, hd⟩ := List.mem_flatMap.1 hd
  exact h x hx d hd
theorem Enc.label (l : Kraken.Label) : encB (.label l) = true := rfl

theorem encB_instr {i : _root_.Instr} (h : 0 < instrSize i) : encB (.instr i) = true := by
  simp [encB, h]

/-- An instruction whose normal form encodes is placeable. -/
theorem encB_of (i : _root_.Instr) (n : NormInstr Value) (hl : lower i = .ok n)
    (h : posB (encodeNorm .near n) = true) (hr : layoutBranch i = false := by rfl)
    (haw : addr64 i = true := by rfl) : encB (.instr i) = true :=
  encB_instr (size_pos n hl h hr haw)

theorem fits32_iff {d : Int} (h : fits32 d = true) : -2 ^ 31 ≤ d ∧ d < 2 ^ 31 := by
  unfold fits32 at h; simpa using h

theorem toInt_ofInt32 {d : Int} (h : fits32 d = true) : (Int64.ofInt d).toInt = d := by
  have := fits32_iff h
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

/-! ### The instructions with a number or a label -/

theorem encB_movImm (R : Reg64) (v : BitVec 64) : encB (movImm R v) = true := by
  have h1 := Int64.le_toInt (Int64.ofBitVec v)
  have h2 := Int64.toInt_lt (Int64.ofBitVec v)
  refine encB_of _ { mnem := .mov, args := [.reg ⟨.W64, .low R .W64⟩, .imm (Value.const (Int64.ofBitVec v).toInt)] }
    ?_ (norm_movImm R _ (by simpa using h1) (by simpa using h2))
  low_simp
  exact bmod_self (by simpa using h1) (by simpa using h2)

theorem encB_not (R : Reg64) : encB (i64 (.not (.reg (r64 R)))) = true := by
  cases R <;> decide +kernel

theorem enc_ldImm (R : Reg64) (v : BitVec 64) : Enc (ldImm R v) := by
  unfold ldImm; split
  · exact Enc.cons (encB_movImm _ _) (Enc.one (encB_not R))
  · exact Enc.one (encB_movImm _ _)

theorem encB_movReg (R S : Reg64) : encB (movReg R S) = true := by
  cases R <;> cases S <;> decide +kernel

theorem encB_addReg (R S : Reg64) : encB (i64 (.add (.reg (r64 R)) (.reg (r64 S)))) = true := by
  cases R <;> cases S <;> decide +kernel

/-- `mov R, [rsp + R]` (not with `rsp` as the index). -/
theorem encB_ldIdx (R : Reg64) (hR : R ≠ .rsp) :
    encB (i64 (.mov (.reg (r64 R)) (.mem (atRegIdx .rsp R)))) = true := by
  cases R <;> first | exact absurd rfl hR | decide +kernel

theorem encB_stIdx (R : Reg64) :
    encB (i64 (.mov (.mem (atRegIdx .rsp storeScratch)) (.reg (r64 R)))) = true := by
  cases R <;> decide +kernel

theorem enc_leaRsp (R : Reg64) (n : Nat) : Enc (leaRsp R n) := by
  unfold leaRsp; split
  · rename_i h
    have := fits32_iff h
    refine Enc.one (encB_of _ { mnem := .lea, args := [.reg ⟨.W64, .low R .W64⟩, .mem (atRsp n)] } ?_
      (norm_leaRsp R n this.1 this.2))
    low_simp
    exact bmod_self (by omega) (by omega)
  · exact (enc_ldImm _ _).append (Enc.one (encB_addReg _ _))

theorem enc_ldRsp (R : Reg64) (hR : R ≠ .rsp) (n : Nat) : Enc (ldRsp R n) := by
  unfold ldRsp; split
  · rename_i h
    have := fits32_iff h
    refine Enc.one (encB_of _ { mnem := .mov, args := [.reg ⟨.W64, .low R .W64⟩, .mem (atRsp n)] } ?_
      (norm_load R n this.1 this.2))
    low_simp
    exact bmod_self (by omega) (by omega)
  · exact (enc_ldImm _ _).append (Enc.one (encB_ldIdx _ hR))

theorem enc_stRsp (n : Nat) (R : Reg64) : Enc (stRsp n R) := by
  unfold stRsp; split
  · rename_i h
    have := fits32_iff h
    refine Enc.one (encB_of _ { mnem := .mov, args := [.mem (atRsp n), .reg ⟨.W64, .low R .W64⟩] } ?_
      (norm_store R n this.1 this.2))
    low_simp
    exact bmod_self (by omega) (by omega)
  · exact (enc_ldImm _ _).append (Enc.one (encB_stIdx _))

/-- `movaps [rsp + c], %xmmk`, for a 32-bit `c` and `k < 8`. -/
theorem norm_movapsSt (k : Nat) (hk : k < 8) (c : Int) (h1 : -2 ^ 31 ≤ c) (h2 : c < 2 ^ 31) :
    posB (encodeNorm .near ({ mnem := .sseMov .movaps, args := [.mem (atRsp c), .xmm k] } :
      NormInstr Value)) = true := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
    omega
  all_goals enc_tac

/-- `movaps [rsp + c], %xmmk` lowers to its normal form, for a 32-bit `c`. -/
theorem lower_movapsSt (c : Int) (h1 : -2 ^ 31 ≤ c) (h2 : c < 2 ^ 31) (x : RegMm) (hx : x.num < 16) :
    lower (.avx .W64 .W128 (.movaps (.mem (atReg .rsp c)) (.avx (.xmm x)))) =
      .ok { mnem := .sseMov .movaps, args := [.mem (atRsp c), .xmm x.num] } := by
  simp only [lower, lowerAvxOp, lowerAvxRm, lowerXmm, hx, ite_true]
  low_simp
  all_goals first | rfl | exact bmod_self (by omega) (by omega)

theorem enc_stRspX (n : Nat) (x : RegMm) (hx : x ∈ xmmRegs) : Enc (stRspX n x) := by
  simp only [xmmRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
  unfold stRspX; split
  · rename_i h
    have := fits32_iff h
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact Enc.one (encB_of _ _ (lower_movapsSt n this.1 this.2 _ (by decide))
      (norm_movapsSt _ (by decide) n this.1 this.2))
  · refine (enc_ldImm _ _).append (Enc.one ?_)
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem enc_vaSpill (c : FCtx) : Enc (vaSpill c) := by
  unfold vaSpill; split
  · exact Enc.nil
  · refine (Enc.flatMap fun _ _ => enc_stRsp _ _).append (Enc.flatMap fun p hp => enc_stRspX _ _ ?_)
    exact List.fst_mem_of_mem_zipIdx hp

theorem toInt_ofNat31 {k : Nat} (hk : k < 2 ^ 31) : (Int64.ofNat k).toInt = k :=
  Int64.toInt_ofNat_of_lt (by omega)

theorem encB_subRsp {k : Nat} (hk : k < 2 ^ 31) :
    encB (i64 (.sub (.reg (r64 .rsp)) (.imm (.int64 (Int64.ofNat k))))) = true := by
  refine encB_of _ { mnem := .alu .sub, args := [.reg ⟨.W64, .low .rsp .W64⟩, .imm (Value.const k)] } ?_
    (norm_aluRsp .sub k (by omega) (by omega))
  have := toInt_ofNat31 hk
  low_simp
  exact bmod_self (by omega) (by omega)

theorem encB_addRsp {k : Nat} (hk : k < 2 ^ 31) :
    encB (i64 (.add (.reg (r64 .rsp)) (.imm (.int64 (Int64.ofNat k))))) = true := by
  refine encB_of _ { mnem := .alu .add, args := [.reg ⟨.W64, .low .rsp .W64⟩, .imm (Value.const k)] } ?_
    (norm_aluRsp .add k (by omega) (by omega))
  have := toInt_ofNat31 hk
  low_simp
  exact bmod_self (by omega) (by omega)

theorem enc_growStep {k : Nat} (hk : k ≤ guardSize) : Enc (growStep k) := by
  unfold guardSize at hk
  refine Enc.cons (encB_subRsp (by omega)) (Enc.one ?_)
  decide +kernel

theorem enc_grow : ∀ n, Enc (grow n)
  | n => by
    rw [grow]; split
    · split
      · exact Enc.nil
      · exact enc_growStep (by omega)
    · exact (enc_growStep (Nat.le_refl _)).append (enc_grow _)
termination_by n => n
decreasing_by unfold guardSize at *; omega

theorem enc_shrink : ∀ n, Enc (shrink n)
  | n => by
    rw [shrink]; split
    · split
      · exact Enc.nil
      · exact Enc.one (encB_addRsp (by unfold shrinkMax at *; omega))
    · exact Enc.cons (encB_addRsp (by unfold shrinkMax; omega)) (enc_shrink _)
termination_by n => n
decreasing_by unfold shrinkMax at *; omega

theorem encB_leaLabel (R : Reg64) (l : Kraken.Label) : encB (leaLabel R l) = true := by
  refine encB_of _ { mnem := .lea, args := [.reg ⟨.W64, .low R .W64⟩,
      .mem (Mem.mk (some .rip) none (Value.sym l 0 (some .finish) none) none)] } ?_ (norm_leaLabel R l)
  low_tac

theorem encB_alZero : encB alZero = true := by decide +kernel

theorem encB_call (l : Kraken.Label) : encB (i64 (w := .W64) (.call (relTo l) false)) = true := by
  refine encB_of _ { mnem := .call, args := [.imm (Value.sym l 0 (some .finish) none)] } ?_ (norm_call l)
  low_simp

/-! ### Frame sequences -/

theorem enc_ldV (c : FCtx) (R : Reg64) (hR : R ≠ .rsp) (v : Mx.VReg) : Enc (c.ldV R v) := by
  unfold FCtx.ldV; split
  · exact Enc.one (encB_movReg _ _)
  · exact enc_ldRsp R hR _

theorem enc_stV (c : FCtx) (v : Mx.VReg) (R : Reg64) : Enc (c.stV v R) := by
  unfold FCtx.stV; split
  · exact Enc.one (encB_movReg _ _)
  · exact enc_stRsp _ R

theorem enc_zext (w : Bits) (R : Reg64) : Enc (zext w R) :=
  Enc.of_all (by cases w <;> cases R <;> decide +kernel)

/-- `movq` from a general register into `%xmm0`-`%xmm7`, or back. -/
theorem encB_toX (r : RegMm) (R : Reg64) (hr : r ∈ xmmRegs) : encB (toX (.xmm r) R) = true := by
  simp only [xmmRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases R <;> decide +kernel

theorem encB_fromX (R : Reg64) (r : RegMm) (hr : r ∈ xmmRegs) : encB (fromX R (.xmm r)) = true := by
  simp only [xmmRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases R <;> decide +kernel

theorem encB_srcMove {fl : List Bool} {j : Nat} {q : ArgSrc} (h : (argSrcs fl)[j]? = some (some q)) :
    encB (srcMove q) = true := by
  cases q with
  | gpr R => exact encB_movReg _ _
  | xmm r => exact encB_fromX _ _ (argSrcs_xmm h)

theorem enc_loadAt (w : Bits) (R : Reg64) : Enc (loadAt w R) :=
  Enc.of_all (by cases w <;> cases R <;> decide +kernel)

theorem enc_prologue (c : FCtx) (ps : List (Bits × Mx.VReg)) (fl : List Bool) : Enc (prologue c ps fl) := by
  unfold prologue
  refine ((((enc_grow _).append (Enc.flatMap fun x _ => enc_stRsp _ _)).append (enc_vaSpill c)).append
      (Enc.flatMap fun x hx => ?_)).append
    (Enc.flatMap fun _ _ => ((enc_leaRsp _ _).append (enc_loadAt _ _)).append (enc_stV _ _ _))
  obtain ⟨j, -, hj⟩ := mem_paramSrcs.mp hx
  exact Enc.cons (encB_srcMove hj) ((enc_zext _ _).append (enc_stV _ _ _))

theorem encB_ret : encB (i64 (w := .W64) .ret) = true := by decide +kernel

theorem enc_epilogue (c : FCtx) (hs : ∀ p ∈ c.fr.saves, p.1 ≠ .rsp) : Enc (epilogue c) := by
  unfold epilogue
  exact ((Enc.flatMap fun p hp => enc_ldRsp _ (hs p hp) _).append (enc_shrink _)).append (Enc.one encB_ret)

theorem enc_argExt (a : Mx.Arg) (R : Reg64) : Enc (argExt a R) := by
  obtain ⟨w, sg, v⟩ := a
  unfold argExt
  cases w <;> cases sg <;> dsimp only <;>
    first | exact enc_zext _ _ | exact Enc.nil | exact Enc.of_all (by cases R <;> decide +kernel)

theorem argRegs_ne {r : Reg64} (h : r ∈ argRegs) : r ≠ .rsp := by
  simp only [argRegs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem enc_argMoves (c : FCtx) (args : List Mx.Arg) : Enc (argMoves c args) := by
  unfold argMoves
  exact Enc.flatMap fun x hx => (enc_ldV _ _ (argRegs_ne (List.of_mem_zip hx).2) _).append (enc_argExt _ _)

theorem enc_stackArgs (c : FCtx) (args : List Mx.Arg) : Enc (stackArgs c args) := by
  unfold stackArgs
  exact Enc.flatMap fun _ _ => ((enc_ldV _ _ (by decide) _).append (enc_argExt _ _)).append (enc_stRsp _ _)

theorem enc_sseMoves (c : FCtx) (args : List Mx.Arg) : Enc (sseMoves c args) := by
  unfold sseMoves
  exact Enc.flatMap fun x hx => (enc_ldV _ _ (by decide) _).append (Enc.one (encB_toX _ _ (List.of_mem_zip hx).2))

theorem encB_alSet (n : Nat) : encB (alSet n) = true := by
  unfold alSet; split
  · exact encB_alZero
  · exact encB_movImm _ _

theorem enc_ite {fl : Bool} {d : Directive} (h : encB d = true) : Enc (if fl then [d] else []) := by
  cases fl
  · exact Enc.nil
  · exact Enc.one h

theorem enc_callRet (c : FCtx) (fl : Bool) (r : Option (Bits × Mx.VReg)) : Enc (callRet c fl r) := by
  unfold callRet; split
  · exact ((enc_ite (encB_fromX _ _ (by simp [xmmRegs]))).append (enc_zext _ _)).append (enc_stV _ _ _)
  · exact Enc.nil

theorem enc_callSeq (c : FCtx) (l : Kraken.Label) (args : List Mx.Arg) (r : Option (Bits × Bool × Option Mx.VReg)) :
    Enc (callSeq c l args r) :=
  ((((enc_stackArgs c args).append (enc_argMoves c args)).append (enc_sseMoves c args)).append
    (Enc.cons (encB_alSet _) (Enc.one (encB_call l)))).append (enc_callRet c _ _)

theorem enc_callIndSeq (c : FCtx) (f : Mx.VReg) (args : List Mx.Arg) (r : Option (Bits × Bool × Option Mx.VReg)) :
    Enc (callIndSeq c f args r) :=
  (((((enc_stackArgs c args).append (enc_argMoves c args)).append (enc_ldV _ _ (by decide) _)).append
    (enc_sseMoves c args)).append (Enc.cons (encB_alSet _) (Enc.one (by decide +kernel)))).append (enc_callRet c _ _)

/-! ### Instruction sequences -/

theorem encB_leaRcx {d : Int} (h : fits32 d = true) : encB (i64 (.lea (r64 .rcx) (atReg .rcx d))) = true := by
  have := fits32_iff h
  refine encB_of _ { mnem := .lea, args := [.reg ⟨.W64, .low .rcx .W64⟩,
      .mem (Mem.mk (some (.reg .rcx)) none (Value.const d) none)] } ?_ (norm_leaRcx d this.1 this.2)
  have := toInt_ofInt32 h
  low_simp
  exact bmod_self (by omega) (by omega)

theorem enc_addr (c : SCtx) (a : Mx.Addr) : Enc (c.addr a) := by
  unfold SCtx.addr
  refine (Enc.append ?_ ?_).append ?_
  · split
    · exact enc_ldV _ _ (by decide) _
    · exact enc_leaRsp _ _
    · exact Enc.one (encB_leaLabel _ _)
    · exact enc_leaRsp _ _
    · exact enc_leaRsp _ _
  · split
    · rename_i v sc _
      exact (enc_ldV _ _ (by decide) _).append (Enc.one (by cases sc <;> decide +kernel))
    · exact Enc.nil
  · split
    · exact Enc.nil
    · split
      · exact Enc.one (encB_leaRcx (by assumption))
      · exact (enc_ldImm _ _).append (Enc.one (encB_addReg _ _))

theorem enc_ldOp (c : SCtx) (w : Bits) (R : Reg64) (hR : R ≠ .rsp) (o : Mx.Opnd) : Enc (c.ldOp w R o) := by
  cases o with
  | reg v => exact enc_ldV _ _ hR _
  | imm v => exact enc_ldImm _ _
  | mem a => exact (enc_addr _ _).append (enc_loadAt _ _)

theorem enc_storeAt (w : Bits) : Enc (storeAt w) := Enc.of_all (by cases w <;> decide +kernel)
theorem enc_sextRax (w : Bits) : Enc (sextRax w) := Enc.of_all (by cases w <;> decide +kernel)
theorem enc_zextSmall (w : Bits) : Enc (aluCore.zextSmall w) := Enc.of_all (by cases w <;> decide +kernel)
theorem enc_aluCore (op : Mx.Alu) (w : Bits) : Enc (aluCore op w) :=
  Enc.of_all (by cases op <;> cases w <;> decide +kernel)
theorem enc_divCore (sg : Bool) (w : Bits) : Enc (divCore sg w) :=
  Enc.of_all (by cases sg <;> cases w <;> decide +kernel)
theorem enc_shiftCore (op : Mx.ShiftOp) (w : Bits) : Enc (shiftCore op w) :=
  Enc.of_all (by cases op <;> cases w <;> decide +kernel)
theorem enc_cmpCore (w : Bits) : Enc (cmpCore w) := Enc.of_all (by cases w <;> decide +kernel)

theorem enc_instr (c : SCtx) (i : Mx.Instr) : Enc (c.instr i) := by
  have ha : Reg64.rax ≠ .rsp := by decide
  have hc : Reg64.rcx ≠ .rsp := by decide
  cases i with
  | mov w d s => exact ((enc_ldOp _ _ _ ha _).append (enc_zext _ _)).append (enc_stV _ _ _)
  | store w a s => exact ((enc_ldOp _ _ _ ha _).append (enc_addr _ _)).append (enc_storeAt _)
  | vload w d a => exact ((enc_ldOp _ _ _ ha _).append (enc_zext _ _)).append (enc_stV _ _ _)
  | vstore w a s => exact ((enc_ldOp _ _ _ ha _).append (enc_addr _ _)).append (enc_storeAt _)
  | aload w d a => exact ((enc_ldOp _ _ _ ha _).append (enc_zext _ _)).append (enc_stV _ _ _)
  | astore w o a s =>
    exact ((enc_ldV _ _ ha _).append (enc_addr _ _)).append (Enc.of_all (by cases w <;> cases o <;> decide +kernel))
  | axchg w d a s =>
    exact ((((enc_ldV _ _ ha _).append (enc_addr _ _)).append (Enc.of_all (by cases w <;> decide +kernel))).append
      (enc_zext _ _)).append (enc_stV _ _ _)
  | axadd sub w d a s =>
    exact ((((enc_ldV _ _ ha _).append (enc_addr _ _)).append
      (Enc.of_all (by cases sub <;> cases w <;> decide +kernel))).append (enc_zext _ _)).append (enc_stV _ _ _)
  | alock op w a s =>
    exact ((enc_ldV _ _ ha _).append (enc_addr _ _)).append (Enc.of_all (by cases op <;> cases w <;> decide +kernel))
  | afence => exact show Enc (X86Asm.Atomic.fenceProg .seqCst) from Enc.of_all (by decide +kernel)
  | aloop => exact Enc.of_all rfl
  | movx e w d s =>
    refine ((enc_ldOp _ _ _ ha _).append ?_).append (enc_stV _ _ _)
    cases e
    · exact enc_zext _ _
    · exact enc_sextRax _
  | lea d a => exact (enc_addr _ _).append (enc_stV _ _ _)
  | alu op w d a b =>
    exact (((enc_ldOp _ _ _ hc _).append (enc_ldV _ _ ha _)).append (enc_aluCore _ _)).append (enc_stV _ _ _)
  | neg w d a =>
    exact (((enc_ldV _ _ ha _).append (Enc.of_all (by cases w <;> decide +kernel))).append
      (enc_zextSmall _)).append (enc_stV _ _ _)
  | not w d a =>
    exact (((enc_ldV _ _ ha _).append (Enc.of_all (by cases w <;> decide +kernel))).append
      (enc_zextSmall _)).append (enc_stV _ _ _)
  | div sg w q r a b =>
    refine ((((enc_ldV _ _ ha _).append (enc_ldV _ _ hc _)).append (enc_divCore _ _)).append ?_).append ?_
    · cases q
      · exact Enc.nil
      · exact enc_stV _ _ _
    · cases r
      · exact Enc.nil
      · exact enc_stV _ _ _
  | shift op w d a n =>
    exact (((enc_ldOp _ _ _ hc _).append (enc_ldV _ _ ha _)).append (enc_shiftCore _ _)).append (enc_stV _ _ _)
  | setcc w cc d a b =>
    exact (((((enc_ldOp _ _ _ hc _).append (enc_ldV _ _ ha _)).append (enc_cmpCore _)).append
      (Enc.of_all (by cases cc <;> decide +kernel))).append (enc_zext _ _)).append (enc_stV _ _ _)
  | call f args ret => exact enc_callSeq _ _ _ _
  | callInd f args ret => exact enc_callIndSeq _ _ _ _
  | dynAlloc _ _ _ => exact Enc.nil
  | alloca _ _ => exact Enc.nil
  | release _ => exact Enc.nil
  | fbin f op d a b =>
    exact (((enc_ldV _ _ hc _).append (enc_ldV _ _ ha _)).append
      (Enc.of_all (by cases f <;> cases op <;> decide +kernel))).append (enc_stV _ _ _)
  | fneg f d a =>
    exact (((enc_ldV _ _ ha _).append ((enc_ldImm _ _).append (enc_aluCore _ _)))).append (enc_stV _ _ _)
  | fcvt f f' d a =>
    exact ((enc_ldV _ _ ha _).append (Enc.of_all (by cases f <;> cases f' <;> decide +kernel))).append
      (enc_stV _ _ _)
  | itof w sg f d a =>
    exact ((enc_ldV _ _ ha _).append (Enc.of_all (by cases w <;> cases sg <;> cases f <;> decide +kernel))).append
      (enc_stV _ _ _)
  | ftoi f w sg d a =>
    exact ((enc_ldV _ _ ha _).append (Enc.of_all (by cases f <;> cases w <;> cases sg <;> decide +kernel))).append
      (enc_stV _ _ _)
  | fsetcc f op d a b =>
    exact (((enc_ldV _ _ hc _).append (enc_ldV _ _ ha _)).append
      (Enc.of_all (by cases f <;> cases op <;> decide +kernel))).append (enc_stV _ _ _)
  | ftest f d a =>
    exact (((enc_ldImm _ _).append (enc_ldV _ _ ha _)).append
      (Enc.of_all (by cases f <;> decide +kernel))).append (enc_stV _ _ _)

theorem enc_jumpTo (l : Kraken.Label) : Enc (jumpTo l) :=
  Enc.cons (encB_leaLabel _ _) (Enc.one (by decide +kernel))

theorem enc_edgeMoves (c : SCtx) (e : Mx.Edge) : Enc (c.edgeMoves e) := by
  unfold SCtx.edgeMoves
  exact (Enc.flatMap fun _ _ => (enc_ldV _ _ (by decide) _).append (enc_stRsp _ _)).append
    (Enc.flatMap fun _ _ => (enc_ldRsp _ (by decide) _).append (enc_stV _ _ _))

theorem enc_edge (c : SCtx) (e : Mx.Edge) : Enc (c.edge e) := (enc_edgeMoves c e).append (enc_jumpTo _)

theorem enc_term (c : SCtx) (hs : ∀ p ∈ c.fr.saves, p.1 ≠ .rsp) (n : Nat) (t : Mx.Term) :
    Enc (c.term n t).1 ∧ Enc (c.term n t).2 := by
  cases t with
  | jmp e => exact ⟨enc_edge _ _, Enc.nil⟩
  | br w cc a b t f =>
    have tr : ∀ (e : Mx.Edge) (k : Nat),
        Enc (if e.args.isEmpty then [] else (.label (trampLabel c.o c.fi k) : _root_.Directive) :: c.edge e) := by
      intro e k; split
      · exact Enc.nil
      · exact Enc.cons (Enc.label _) (enc_edge _ _)
    refine ⟨?_, (tr t n).append (tr f (n + 1))⟩
    refine (((((Enc.cons (encB_leaLabel _ _) (Enc.one (encB_leaLabel _ _))).append
      (enc_ldOp _ _ _ (by decide) _)).append (enc_ldV _ _ (by decide) _)).append (enc_cmpCore _)).append ?_)
    exact Enc.cons (by cases cc <;> decide +kernel) (Enc.one (by decide +kernel))
  | ret v =>
    refine ⟨Enc.append ?_ (enc_epilogue _ hs), Enc.nil⟩
    unfold retLd; split
    · exact (enc_ldV _ _ (by decide) _).append (enc_ite (encB_toX _ _ (by simp [xmmRegs])))
    · exact Enc.nil
  | trap => exact ⟨Enc.one (by decide +kernel), Enc.nil⟩

/-! ### Functions -/

theorem saves_ne (f : Mx.Func) (a : Assignment) : ∀ p ∈ (Frame.ofFunc f a).saves, p.1 ≠ .rsp := by
  intro p hp
  have : p.1 ∈ usedSaved f a := by
    simp only [Frame.ofFunc] at hp
    obtain ⟨⟨r, i⟩, hm, rfl⟩ := List.mem_map.1 hp
    show r ∈ _
    exact List.fst_mem_of_mem_zipIdx hm
  have : p.1 ∈ allocatable := (List.mem_filter.1 this).1
  simp only [allocatable, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h | h | h | h <;> rw [h] <;> decide

theorem enc_loopCore (op : Mx.LockOp) (w : Bits) (lr le : Kraken.Label) : Enc (loopCore op w lr le) := by
  unfold loopCore
  refine Enc.cons (by decide +kernel) ((enc_loadAt w .rax).append (Enc.cons (Enc.label _) (Enc.cons
    (by decide +kernel) (Enc.cons ?_ (Enc.cons ?_ (Enc.cons (encB_leaLabel _ _) (Enc.cons (encB_leaLabel _ _)
      (Enc.cons (by decide +kernel) (Enc.cons (by decide +kernel) (Enc.one (Enc.label _)))))))))))
  · cases op <;> decide +kernel
  · cases w <;> decide +kernel

theorem enc_instrAt (c : SCtx) (l : IR.Label) (j : Nat) (i : Mx.Instr) : Enc (c.instrAt l j i) := by
  have ha : Reg64.rax ≠ .rsp := by decide
  by_cases hv : i.atPos = false
  · rw [show c.instrAt l j i = c.instr i by
      cases i <;> first | rfl | simp [Mx.Instr.atPos, Mx.Instr.isVol, Mx.Instr.isLoop] at hv]
    exact enc_instr c i
  cases i <;> simp only [Mx.Instr.atPos, Mx.Instr.isVol, Mx.Instr.isLoop, Bool.or_false, Bool.false_or,
    not_true_eq_false] at hv
  case aloop op w d a s =>
    exact ((((enc_ldV _ _ ha _).append (enc_addr _ _)).append (enc_loopCore _ _ _ _)).append (enc_zext _ _)).append
      (enc_stV _ _ _)
  case vload w d a =>
    exact (((enc_addr _ _).append (Enc.cons (Enc.label _) (enc_loadAt _ _))).append (enc_zext _ _)).append
      (enc_stV _ _ _)
  case vstore w a s =>
    exact ((enc_ldOp _ _ _ ha _).append (enc_addr _ _)).append (Enc.cons (Enc.label _) (enc_storeAt _))

theorem enc_bodyFrom (c : SCtx) (l : IR.Label) : ∀ (j : Nat) (is : List Mx.Instr), Enc (c.bodyFrom l j is)
  | _, [] => Enc.nil
  | j, i :: is => (enc_instrAt c l j i).append (enc_bodyFrom c l (j + 1) is)

theorem enc_blocks (c : SCtx) (hs : ∀ p ∈ c.fr.saves, p.1 ≠ .rsp) (o : Opts) (fi : Nat) :
    ∀ (bl : List (IR.Label × Mx.Block)) (acc : Code × Code × Nat), Enc acc.1 → Enc acc.2.1 →
      Enc (bl.foldl (fun (acc : Code × Code × Nat) (l, b) =>
        let (bs, ts, n) := acc
        let (tc, tt) := c.term n b.term
        (bs ++ [.label (blockLabel o fi l)] ++ c.bodyFrom l 0 b.body ++ tc, ts ++ tt, n + 2)) acc).1 ∧
      Enc (bl.foldl (fun (acc : Code × Code × Nat) (l, b) =>
        let (bs, ts, n) := acc
        let (tc, tt) := c.term n b.term
        (bs ++ [.label (blockLabel o fi l)] ++ c.bodyFrom l 0 b.body ++ tc, ts ++ tt, n + 2)) acc).2.1
  | [], _, h1, h2 => ⟨h1, h2⟩
  | (l, b) :: bl, ⟨bs, ts, n⟩, h1, h2 => by
    rw [List.foldl_cons]
    have ht := enc_term c hs n b.term
    exact enc_blocks c hs o fi bl _
      (((h1.append (Enc.one (Enc.label _))).append (enc_bodyFrom c l 0 b.body)).append ht.1)
      (h2.append ht.2)

/-- The context `emitFunc` emits a function in. -/
abbrev fnCtx (o : Opts) (fns : List IR.SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) : SCtx :=
  SCtx.ofFunc o fns fi f a

theorem enc_emitFunc (o : Opts) (fns : List IR.SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) :
    Enc (emitFunc o fns fi f a) := by
  unfold emitFunc entryLabels
  have hs := saves_ne f a
  have hb := enc_blocks (fnCtx o fns fi f a) hs o fi f.blocks ([], [], 0) Enc.nil Enc.nil
  have he : Enc (aliasCode o fi f) := by
    unfold aliasCode
    split
    · exact Enc.one (Enc.label _)
    · exact Enc.nil
  refine (he.append (Enc.one (Enc.label _))).append ?_
  exact ((((enc_prologue _ _ _).append (enc_jumpTo _)).append hb.1).append hb.2).append (Enc.one (Enc.label _))

/-! ## Sections -/

/-- An item whose directive, if an instruction, encodes. -/
def EOk : EItem → Prop
  | .dir d => encB d = true
  | _ => True

theorem dirPlaceable_dir {d : Directive} (h : encB d = true) : dirPlaceable ⟨d, dirSize d⟩ = true := by
  cases d with
  | instr i => exact decide_eq_true (by simpa [encB, dirSize] using h)
  | label l => rfl
  | byteArray b =>
    simp only [dirPlaceable, dirSize, bne_iff_ne, ne_eq, Bool.or_eq_true]
    by_cases hb : b.size = 0
    · right; simp [ByteArray.isEmpty, hb]
    · left; exact hb
  | word n e =>
    simp only [encB] at h
    simp only [dirPlaceable, dirSize, h, ite_true]
    cases n with
    | zero => simp [wordOk, X86Asm.X86.wordShape, VerifiedAsm.validWidth] at h
    | succ => rfl

theorem dirPlaceable_blank (n : Nat) : dirPlaceable (Link.blank n) = true := by
  simp only [dirPlaceable, Link.blank]; cases n <;> rfl

theorem lower_placeable : ∀ (pos : Nat) (es : List EItem), (∀ e ∈ es, EOk e) →
    ∀ d ∈ (EItem.lower pos es).2, dirPlaceable d = true
  | _, [], _, d, hd => nomatch hd
  | pos, e :: es, h, d, hd => by
    have he := h e (List.mem_cons_self ..)
    have hes := fun e' he' => h e' (List.mem_cons_of_mem _ he')
    cases e with
    | dir d' =>
      simp only [EItem.lower, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact dirPlaceable_dir he
      · exact lower_placeable _ es hes d hd
    | zero n =>
      simp only [EItem.lower, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact dirPlaceable_blank n
      · exact lower_placeable _ es hes d hd
    | align k =>
      simp only [EItem.lower, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact dirPlaceable_blank _
      · exact lower_placeable _ es hes d hd

theorem ofCode_ok {c : Code} (h : Enc c) : ∀ e ∈ EItem.ofCode c, EOk e := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
  exact h d hd

theorem emitGlobal_ok (o : Opts) (u : Mx.Unit) (g : Lc.Global) (items : Array LeanCFrontend.Ast.DataItem) (bss : Bool) :
    ∀ e ∈ emitGlobal o u g items bss, EOk e := by
  intro e he
  simp only [emitGlobal, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((rfl | rfl) | he) | he
  · trivial
  · rfl
  · split at he
    · simp only [List.mem_singleton] at he; subst he; trivial
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
      cases x with
      | addr s off => by_cases h : off < 0 <;> simp [EOk, dataItem, encB, h]
      | _ => first | trivial | rfl
  · split at he
    · simp only [List.mem_singleton] at he; subst he; trivial
    · nomatch he

/-- **Every directive emission produces is placeable**, for every unit
and every assignment: every instruction encodes (`instrSize` is
positive). -/
theorem emitUnit_placeable' (o : Opts) (m : Mx.Unit) (alloc : Mx.Func → Assignment) :
    (emitUnit o m alloc).sections.all (fun s => s.dirs.all dirPlaceable) = true := by
  simp only [List.all_eq_true]
  intro s hs d hd
  simp only [emitUnit, List.mem_map] at hs
  obtain ⟨⟨k, its, sds⟩, hk, rfl⟩ := hs
  obtain ⟨⟨k', es⟩, hp, he⟩ := hk
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  have hes : ∀ e ∈ (.dir (.label (startLabel o k')) :: es : List EItem), EOk e := by
    intro e he'
    rcases List.mem_cons.1 he' with rfl | he'
    · rfl
    have hp := (List.mem_filter.1 hp).1
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · obtain ⟨⟨f, c⟩, hfc, he'⟩ := List.mem_flatMap.1 he'
      obtain ⟨⟨f', fi⟩, -, hfc⟩ := List.mem_map.1 hfc
      simp only [Prod.mk.injEq] at hfc
      obtain ⟨rfl, rfl⟩ := hfc
      exact ofCode_ok (enc_emitFunc o (funcNames m) fi f' (alloc f')) e he'
    all_goals
      obtain ⟨⟨g, items, kd⟩, -, he'⟩ := List.mem_flatMap.1 he'
      exact emitGlobal_ok o m g items _ e he'
  have := lower_placeable 0 _ hes d
  rw [he] at this
  exact this hd

/-- `unitChecks`' clause `dirPlaceable`, as `Emit.total'` takes it. -/
theorem emitUnit_placeable {o : Opts} {m : Mx.Unit} {al : Mx.Func → Assignment} (_hm : Mx.Unit.Ok m)
    (_hn : NamesOk' o m) : (emitUnit o m al).sections.all (fun s => s.dirs.all dirPlaceable) = true :=
  emitUnit_placeable' o m al

end VerifiedCC.Proof.Emit.Placeable
