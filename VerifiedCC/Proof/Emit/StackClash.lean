/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.TotalText
import VerifiedCC.Proof.Emit.SimInstr
import VerifiedCC.Target.StackProbed
import VerifiedCC.Compile.X64
import VerifiedCC.Proof.Prune.Pipeline

/-!
# Every emitted code section is `StackProbed` (milestone 11, S1)

`StackProbed` (`VerifiedCC/Target/StackProbed.lean`) says that
the only instructions of a code section that may write `%rsp` are a
`GrowStep` (`sub rsp, k`, `0 ≤ k ≤ guardMin`) immediately followed by a
`Probe` (`cmp [rsp], imm`), and the `RspSafe` forms: `add rsp` of a
nonnegative immediate, a direct `call` or one through a register (not
through memory, not `notrack`), and `ret`, all at the 64-bit sizes and
without a `lock` prefix. Emission writes
`%rsp` only in the prologue's `grow` (`growStep`: `sub rsp, k` then
`cmp byte [rsp], 0`), the epilogue's `shrink` and the `call`s and `ret`s;
every other instruction it emits writes only the scratch registers, the
argument registers and the homes the assignment gives, which are the
callee-saved `allocatable` registers when the assignment is `place`'s.
The theorems for `emitFunc` (`emitFunc_probed`) and `emit`
(`emit_stackProbed`) therefore assume an assignment whose registers are
never `%rsp` (`RegsOk`), for every function, not only those of the unit:
`emit` with a used value homed in `%rsp` can succeed and emit a
`mov rsp, …`. `compileObj` uses `place`, which satisfies it, so
every code section of every object `compileObj` produces is
`StackProbed` (`compileObj_stackProbed`), with no premise.
-/

namespace VerifiedCC.Proof.Emit.StackClash
open VerifiedCC.Backend.X64 VerifiedCC.Compile VerifiedCC.IR
open VerifiedCC.Target.X64 (StackProbed RspSafe GrowStep Probe rspTop Instr.regWrites)

/-! ## Composition -/

/-- A directive that writes no `%rsp`: an instruction whose
`Instr.regWrites` omits it, or a directive that is not an instruction. -/
def QuietD : Directive → Prop
  | .instr i => ∀ r ∈ Instr.regWrites i, r ≠ .rsp
  | _ => True

instance : DecidablePred QuietD
  | .instr _ => List.decidableBAll _ _
  | .label _ | .byteArray _ | .word _ _ => isTrue trivial

/-- Code of directives that write no `%rsp`. -/
def QCode (c : Code) : Prop := ∀ d ∈ c, QuietD d

@[simp] theorem QCode_nil : QCode [] := fun _ h => nomatch h
@[simp] theorem QCode_cons {d : Directive} {c : Code} : QCode (d :: c) ↔ QuietD d ∧ QCode c := by
  simp [QCode]
@[simp] theorem QCode_append {a b : Code} : QCode (a ++ b) ↔ QCode a ∧ QCode b := by
  simp [QCode, or_imp, forall_and]
theorem QCode_flatMap {α : Type} {l : List α} {g : α → Code} (h : ∀ x ∈ l, QCode (g x)) :
    QCode (l.flatMap g) := by
  intro d hd
  simp only [List.mem_flatMap] at hd
  obtain ⟨x, hx, hd⟩ := hd
  exact h x hx d hd

@[simp] theorem stackProbed_nil : StackProbed [] := fun n i h => by simp at h

theorem stackProbed_append {a b : List Directive} (ha : StackProbed a) (hb : StackProbed b) :
    StackProbed (a ++ b) := by
  intro n i hn hw
  by_cases hlt : n < a.length
  · rw [List.getElem?_append_left hlt] at hn
    rcases ha n i hn hw with h | ⟨hg, p, hp, hpr⟩
    · exact .inl h
    · refine .inr ⟨hg, p, ?_, hpr⟩
      have : n + 1 < a.length := by
        rcases Nat.lt_or_ge (n + 1) a.length with h | h
        · exact h
        · rw [List.getElem?_eq_none (by omega)] at hp; cases hp
      rw [List.getElem?_append_left this]; exact hp
  · have hge : a.length ≤ n := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge] at hn
    rcases hb (n - a.length) i hn hw with h | ⟨hg, p, hp, hpr⟩
    · exact .inl h
    · refine .inr ⟨hg, p, ?_, hpr⟩
      rw [List.getElem?_append_right (by omega)]
      rwa [show n + 1 - a.length = n - a.length + 1 by omega]

theorem stackProbed_flatMap {α : Type} {g : α → List Directive} :
    ∀ {l : List α}, (∀ x ∈ l, StackProbed (g x)) → StackProbed (l.flatMap g)
  | [], _ => by simp
  | x :: l, h => by
    rw [List.flatMap_cons]
    exact stackProbed_append (h x (.head _)) (stackProbed_flatMap fun y hy => h y (.tail _ hy))

theorem QCode.stackProbed {c : Code} (h : QCode c) : StackProbed c := by
  intro n i hn hw
  exact absurd rfl (h _ (List.mem_of_getElem? hn) _ hw)

/-- An instruction that writes `%rsp` safely, at the head of probed code. -/
theorem stackProbed_cons_safe {i : _root_.Instr} {c : Code} (hi : RspSafe i) (hc : StackProbed c) :
    StackProbed (.instr i :: c) := by
  have := stackProbed_append (a := [.instr i]) (b := c) (fun n j hn _ => by
    cases n with
    | zero => simp at hn; subst hn; exact .inl hi
    | succ n => simp at hn) hc
  simpa using this


/-! ## The builders -/

open VerifiedCC.Target.X64 (Operation.regWrites AvxOperation.regWrites RegOrMem.regDst Reg.reg64)

macro "q_ok" : tactic => `(tactic| simp [QuietD, Instr.regWrites, Operation.regWrites,
  AvxOperation.regWrites, RegOrMem.regDst, Reg.reg64, i64, movReg, movImm, r64, r32, rw, atReg, atRegIdx,
  leaLabel, relTo, alZero, isse, toX, ofX, fromX, srcMove])

section builders

theorem movImm_q {A : Reg64} (hA : A ≠ .rsp) (v : BitVec 64) : QuietD (movImm A v) := by q_ok; exact hA

theorem ldImm_q {A : Reg64} (hA : A ≠ .rsp) (v : BitVec 64) : QCode (ldImm A v) := by
  unfold ldImm; split <;> simp only [QCode_cons, QCode_nil, and_true] <;>
    first | exact ⟨movImm_q hA _, by q_ok; exact hA⟩ | exact movImm_q hA _

theorem movReg_q {A : Reg64} (hA : A ≠ .rsp) (S : Reg64) : QuietD (movReg A S) := by q_ok; exact hA

theorem leaRsp_q {A : Reg64} (hA : A ≠ .rsp) (n : Nat) : QCode (leaRsp A n) := by
  unfold leaRsp; split
  · simp only [QCode_cons, QCode_nil, and_true]; q_ok; exact hA
  · simp only [QCode_append, QCode_cons, QCode_nil, and_true]
    exact ⟨ldImm_q hA _, by q_ok; exact hA⟩

theorem ldRsp_q {A : Reg64} (hA : A ≠ .rsp) (n : Nat) : QCode (ldRsp A n) := by
  unfold ldRsp; split
  · simp only [QCode_cons, QCode_nil, and_true]; q_ok; exact hA
  · simp only [QCode_append, QCode_cons, QCode_nil, and_true]
    exact ⟨ldImm_q hA _, by q_ok; exact hA⟩

theorem stRsp_q (n : Nat) (A : Reg64) : QCode (stRsp n A) := by
  unfold stRsp; split
  · simp only [QCode_cons, QCode_nil, and_true]; q_ok
  · simp only [QCode_append, QCode_cons, QCode_nil, and_true]
    exact ⟨ldImm_q (by decide) _, by q_ok⟩

/-- The homes of an emission context are never `%rsp`. -/
def HomesOk (c : FCtx) : Prop := ∀ v r, c.a.loc v = .reg r → r ≠ .rsp

theorem ldV_q {c : FCtx} {A : Reg64} (hA : A ≠ .rsp) (v : Mx.VReg) : QCode (c.ldV A v) := by
  unfold FCtx.ldV; split
  · simp only [QCode_cons, QCode_nil, and_true]; exact movReg_q hA _
  · exact ldRsp_q hA _

theorem stV_q {c : FCtx} (hc : HomesOk c) (v : Mx.VReg) (A : Reg64) : QCode (c.stV v A) := by
  unfold FCtx.stV; split
  · next S hS => simp only [QCode_cons, QCode_nil, and_true]; exact movReg_q (hc v S hS) _
  · exact stRsp_q _ _

theorem zext_q (w : Bits) {A : Reg64} (hA : A ≠ .rsp) : QCode (zext w A) := by
  cases w <;> simp only [zext, QCode_cons, QCode_nil, and_true] <;> first | trivial | (q_ok; exact hA)


theorem toInt_ofNat_small {k : Nat} (h : k < 2 ^ 63) : (Int64.ofNat k).toInt = k := by
  rw [Int64.toInt_ofNat_of_lt h]

theorem stackProbed_step {i p : _root_.Instr} (hg : GrowStep i) (hp : Probe p) :
    StackProbed [.instr i, .instr p] := by
  intro n j hn hw
  match n, hn with
  | 0, hn =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Kraken.Directive.instr.injEq] at hn
    subst hn
    exact .inr ⟨hg, p, rfl, hp⟩
  | 1, hn =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Kraken.Directive.instr.injEq] at hn
    subst hn
    revert hp hw
    unfold Probe; split
    · intro _ hw; simp [Instr.regWrites, Operation.regWrites] at hw
    · exact False.elim
  | n + 2, hn => simp at hn

theorem growStep_probed {k : Nat} (hk : k ≤ guardSize) : StackProbed (growStep k) := by
  unfold growStep
  apply stackProbed_step
  · show 0 ≤ (Int64.ofNat k).toInt ∧ (Int64.ofNat k).toInt ≤ VerifiedCC.Target.Open.guardMin
    unfold guardSize at hk
    rw [toInt_ofNat_small (by omega)]
    simp [VerifiedCC.Target.Open.guardMin]; omega
  · show atReg .rsp 0 = rspTop
    simp [atReg, rspTop]

theorem grow_probed (n : Nat) : StackProbed (grow n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [grow]
    split
    · next h => split
                · exact stackProbed_nil
                · exact growStep_probed h
    · next h =>
      exact stackProbed_append (growStep_probed (Nat.le_refl _)) (ih _ (by unfold guardSize at *; omega))

theorem addRsp_safe {n : Nat} (h : n ≤ shrinkMax) :
    RspSafe (.regular .W64 .W64 (.add (.reg (r64 .rsp)) (.imm (.int64 (Int64.ofNat n)))) false) := by
  show 0 ≤ (Int64.ofNat n).toInt
  unfold shrinkMax at h
  rw [toInt_ofNat_small (by omega)]; omega

theorem shrink_probed (n : Nat) : StackProbed (shrink n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [shrink]
    split
    · next h => split
                · exact stackProbed_nil
                · exact stackProbed_cons_safe (addRsp_safe h) stackProbed_nil
    · next h =>
      exact stackProbed_cons_safe (addRsp_safe (Nat.le_refl _)) (ih _ (by unfold shrinkMax at *; omega))

/-- The saved registers of an emission context are never `%rsp`. -/
def SavesOk (c : FCtx) : Prop := ∀ p ∈ c.fr.saves, p.1 ≠ .rsp

theorem argRegs_ne {r : Reg64} (h : r ∈ argRegs) : r ≠ .rsp := by
  simp [argRegs] at h; rcases h with h | h | h | h | h | h <;> subst h <;> decide

/-- A stack parameter's move writes no `%rsp`: `rcx`, `rax` and a home. -/
theorem stackParamMove_q {c : FCtx} (hc : HomesOk c) (w : Bits) (v : Mx.VReg) (n : Nat) :
    QCode (stackParamMove c w v n) := by
  unfold stackParamMove
  refine QCode_append.mpr ⟨QCode_append.mpr ⟨leaRsp_q (by decide) _, ?_⟩, stV_q hc _ _⟩
  cases w <;> simp only [loadAt, QCode_cons, QCode_nil, and_true] <;> q_ok

/-- A register parameter's move writes no `%rsp`: `rax` and a home. -/
theorem paramMove_q {c : FCtx} (hc : HomesOk c) (q : (Bits × Mx.VReg) × ArgSrc) : QCode (paramMove c q) := by
  unfold paramMove
  refine QCode_cons.mpr ⟨?_, QCode_append.mpr ⟨zext_q _ (by decide), stV_q hc _ _⟩⟩
  cases q.2 with
  | gpr r => exact movReg_q (by decide) _
  | xmm r => q_ok

/-- A `movaps` store of an `%xmm` register to the frame writes no `%rsp`. -/
theorem stRspX_q (n : Nat) (x : RegMm) : QCode (stRspX n x) := by
  unfold stRspX; split
  · simp only [QCode_cons, QCode_nil, and_true]; q_ok
  · simp only [QCode_append, QCode_cons, QCode_nil, and_true]
    exact ⟨ldImm_q (by decide) _, by q_ok⟩

/-- The register save area's spill writes no `%rsp`. -/
theorem vaSpill_q (c : FCtx) : QCode (vaSpill c) := by
  unfold vaSpill; split
  · exact QCode_nil
  · exact QCode_append.mpr ⟨QCode_flatMap fun _ _ => stRsp_q _ _, QCode_flatMap fun _ _ => stRspX_q _ _⟩

theorem prologue_probed {c : FCtx} (hc : HomesOk c) (ps : List (Bits × Mx.VReg)) (fl : List Bool) :
    StackProbed (prologue c ps fl) := by
  unfold prologue
  exact stackProbed_append (stackProbed_append (stackProbed_append (stackProbed_append (grow_probed _)
    (QCode.stackProbed (QCode_flatMap fun _ _ => stRsp_q _ _))) (QCode.stackProbed (vaSpill_q c)))
    (QCode.stackProbed (QCode_flatMap fun _ _ => paramMove_q hc _)))
    (QCode.stackProbed (QCode_flatMap fun _ _ => stackParamMove_q hc _ _ _))

theorem ret_safe : RspSafe (.regular .W64 .W64 .ret false) := trivial

theorem epilogue_probed {c : FCtx} (hs : SavesOk c) : StackProbed (epilogue c) := by
  unfold epilogue
  refine stackProbed_append (stackProbed_append (QCode.stackProbed (QCode_flatMap fun p hp => ldRsp_q (hs p hp) _))
    (shrink_probed _)) (stackProbed_cons_safe ret_safe stackProbed_nil)


instance (c : Code) : Decidable (QCode c) := List.decidableBAll _ _

theorem argExt_q (a : Mx.Arg) {A : Reg64} (hA : A ≠ .rsp) : QCode (argExt a A) := by
  unfold argExt
  split <;> first | exact QCode_nil | exact zext_q _ hA | (simp only [QCode_cons, QCode_nil, and_true]; q_ok; exact hA)

theorem argMoves_q {c : FCtx} (args : List Mx.Arg) : QCode (argMoves c args) :=
  QCode_flatMap fun _ hx => QCode_append.mpr ⟨ldV_q (argRegs_ne (List.of_mem_zip hx).2) _,
    argExt_q _ (argRegs_ne (List.of_mem_zip hx).2)⟩

theorem stackArgs_q {c : FCtx} (args : List Mx.Arg) : QCode (stackArgs c args) :=
  QCode_flatMap fun _ _ => QCode_append.mpr ⟨QCode_append.mpr ⟨ldV_q (by decide) _, argExt_q _ (by decide)⟩,
    stRsp_q _ _⟩

theorem callRet_q {c : FCtx} (hc : HomesOk c) (fl : Bool) (r : Option (Bits × Mx.VReg)) :
    QCode (callRet c fl r) := by
  unfold callRet
  split
  · refine QCode_append.mpr ⟨QCode_append.mpr ⟨?_, zext_q _ (by decide)⟩, stV_q hc _ _⟩
    split
    · simp only [QCode_cons, QCode_nil, and_true]; q_ok
    · exact QCode_nil
  · exact QCode_nil

theorem sseMoves_q {c : FCtx} (args : List Mx.Arg) : QCode (sseMoves c args) :=
  QCode_flatMap fun _ _ => QCode_append.mpr ⟨ldV_q (by decide) _, by simp only [QCode_cons, QCode_nil, and_true]; q_ok⟩

theorem callRel_safe (t : ConstExpr) : RspSafe (.regular .W64 .W64 (.call (.rel t) false) false) := trivial

theorem callReg_safe (r : Reg .W64) : RspSafe (.regular .W64 .W64 (.call (.reg r) false) false) := trivial

theorem alZero_q : QuietD alZero := by q_ok

theorem alSet_q (n : Nat) : QuietD (alSet n) := by
  unfold alSet; split
  · exact alZero_q
  · exact movImm_q (by decide) _

theorem callIndSeq_probed {c : FCtx} (hc : HomesOk c) (f : Mx.VReg) (args : List Mx.Arg)
    (r : Option (Bits × Bool × Option Mx.VReg)) : StackProbed (callIndSeq c f args r) := by
  unfold callIndSeq
  refine stackProbed_append (stackProbed_append (QCode.stackProbed ?_) ?_) (callRet_q hc _ _).stackProbed
  · exact QCode_append.mpr ⟨QCode_append.mpr ⟨QCode_append.mpr ⟨stackArgs_q _, argMoves_q _⟩,
      ldV_q (by decide) _⟩, sseMoves_q _⟩
  · exact stackProbed_append (a := [alSet _]) (QCode_cons.mpr ⟨alSet_q _, QCode_nil⟩).stackProbed
      (stackProbed_cons_safe (callReg_safe _) stackProbed_nil)

theorem callSeq_probed {c : FCtx} (hc : HomesOk c) (l : String) (args : List Mx.Arg)
    (r : Option (Bits × Bool × Option Mx.VReg)) : StackProbed (callSeq c l args r) := by
  unfold callSeq
  refine stackProbed_append (stackProbed_append (QCode.stackProbed ?_) ?_) (callRet_q hc _ _).stackProbed
  · exact QCode_append.mpr ⟨QCode_append.mpr ⟨stackArgs_q _, argMoves_q _⟩, sseMoves_q _⟩
  · exact stackProbed_append (a := [alSet _]) (QCode_cons.mpr ⟨alSet_q _, QCode_nil⟩).stackProbed
      (stackProbed_cons_safe (callRel_safe _) stackProbed_nil)


theorem addr_q {c : SCtx} (a : Mx.Addr) : QCode (c.addr a) := by
  unfold SCtx.addr
  simp only [QCode_append]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · split
    · exact ldV_q (c := c.toFCtx) (by decide) _
    · exact leaRsp_q (by decide) _
    · simp only [QCode_cons, QCode_nil, and_true]; q_ok
    · exact leaRsp_q (by decide) _
    · exact leaRsp_q (by decide) _
  · split
    · simp only [QCode_append, QCode_cons, QCode_nil, and_true]
      exact ⟨ldV_q (c := c.toFCtx) (by decide) _, by q_ok⟩
    · exact QCode_nil
  · split
    · exact QCode_nil
    · split
      · simp only [QCode_cons, QCode_nil, and_true]; q_ok
      · simp only [QCode_append, QCode_cons, QCode_nil, and_true]
        exact ⟨ldImm_q (by decide) _, by q_ok⟩

theorem loadAt_q (w : Bits) {A : Reg64} (hA : A ≠ .rsp) : QCode (loadAt w A) := by
  cases w <;> simp only [loadAt, QCode_cons, QCode_nil, and_true] <;> q_ok <;> exact hA

theorem storeAt_q (w : Bits) : QCode (storeAt w) := by
  cases w <;> decide

theorem sextRax_q (w : Bits) : QCode (sextRax w) := by
  cases w <;> decide

theorem ldOp_q {c : SCtx} (w : Bits) {A : Reg64} (hA : A ≠ .rsp) (o : Mx.Opnd) : QCode (c.ldOp w A o) := by
  cases o with
  | reg v => exact ldV_q (c := c.toFCtx) hA _
  | imm v => exact ldImm_q hA _
  | mem a => exact QCode_append.mpr ⟨addr_q a, loadAt_q _ hA⟩

theorem zextSmall_q (w : Bits) : QCode (aluCore.zextSmall w) := by cases w <;> decide
theorem aluCore_q (op : Mx.Alu) (w : Bits) : QCode (aluCore op w) := by cases op <;> cases w <;> decide
theorem divCore_q (sg : Bool) (w : Bits) : QCode (divCore sg w) := by cases sg <;> cases w <;> decide
theorem shiftCore_q (op : Mx.ShiftOp) (w : Bits) : QCode (shiftCore op w) := by cases op <;> cases w <;> decide
theorem cmpCore_q (w : Bits) : QCode (cmpCore w) := by cases w <;> decide
theorem fbinCore_q (f : C.FFmt) (op : FBin) : QCode (fbinCore f op) := by cases f <;> cases op <;> decide
theorem fnegCore_q (f : C.FFmt) : QCode (fnegCore f) := by cases f <;> decide
theorem fcvtCore_q (f f' : C.FFmt) : QCode (fcvtCore f f') := by cases f <;> cases f' <;> decide
theorem itofCore_q (w : Bits) (sg : Bool) (f : C.FFmt) : QCode (itofCore w sg f) := by
  cases w <;> cases sg <;> cases f <;> decide
theorem ftoiCore_q (f : C.FFmt) (w : Bits) (sg : Bool) : QCode (ftoiCore f w sg) := by
  cases w <;> cases sg <;> cases f <;> decide
theorem fsetccCore_q (f : C.FFmt) (op : Cmp) : QCode (fsetccCore f op) := by
  cases f <;> cases op <;> decide


theorem instr_probed {c : SCtx} (hc : HomesOk c.toFCtx) (i : Mx.Instr) : StackProbed (c.instr i) := by
  have ld := fun (A : Reg64) (h : A ≠ .rsp) v => ldV_q (c := c.toFCtx) h v
  have st := stV_q hc
  cases i with
  | call f args ret => exact callSeq_probed hc _ _ _
  | callInd f args ret => exact callIndSeq_probed hc _ _ _
  | dynAlloc _ _ _ => exact QCode.stackProbed QCode_nil
  | alloca _ _ => exact QCode.stackProbed QCode_nil
  | release _ => exact QCode.stackProbed QCode_nil
  | astore w o a s =>
    apply QCode.stackProbed
    simp only [SCtx.instr, QCode_append]
    exact ⟨⟨ld _ (by decide) _, addr_q _⟩, by cases w <;> cases o <;> decide⟩
  | axchg w d a s =>
    apply QCode.stackProbed
    simp only [SCtx.instr, QCode_append]
    exact ⟨⟨⟨⟨ld _ (by decide) _, addr_q _⟩, by cases w <;> decide⟩, zext_q _ (by decide)⟩, st _ _⟩
  | axadd sub w d a s =>
    apply QCode.stackProbed
    simp only [SCtx.instr, QCode_append]
    exact ⟨⟨⟨⟨ld _ (by decide) _, addr_q _⟩, by cases sub <;> cases w <;> decide⟩, zext_q _ (by decide)⟩, st _ _⟩
  | alock op w a s =>
    apply QCode.stackProbed
    simp only [SCtx.instr, QCode_append]
    exact ⟨⟨ld _ (by decide) _, addr_q _⟩, by cases op <;> cases w <;> decide⟩
  | afence => exact QCode.stackProbed (show QCode (X86Asm.Atomic.fenceProg .seqCst) by decide)
  | aloop => exact QCode.stackProbed QCode_nil
  | _ =>
    apply QCode.stackProbed
    simp only [SCtx.instr, QCode_append, QCode_cons, QCode_nil, and_true]
    first
    | exact ⟨⟨ldOp_q _ (by decide) _, zext_q _ (by decide)⟩, st _ _⟩
    | exact ⟨⟨ldOp_q _ (by decide) _, addr_q _⟩, storeAt_q _⟩
    | exact ⟨addr_q _, st _ _⟩
    | exact ⟨⟨⟨ldOp_q _ (by decide) _, ld _ (by decide) _⟩, aluCore_q _ _⟩, st _ _⟩
    | exact ⟨⟨⟨ld _ (by decide) _, by q_ok⟩, zextSmall_q _⟩, st _ _⟩
    | exact ⟨⟨⟨ldOp_q _ (by decide) _, ld _ (by decide) _⟩, shiftCore_q _ _⟩, st _ _⟩
    | exact ⟨⟨⟨⟨⟨ldOp_q _ (by decide) _, ld _ (by decide) _⟩, cmpCore_q _⟩, by q_ok⟩, zext_q _ (by decide)⟩, st _ _⟩
    | exact ⟨⟨⟨ld _ (by decide) _, ld _ (by decide) _⟩, fbinCore_q _ _⟩, st _ _⟩
    | exact ⟨⟨ld _ (by decide) _, fnegCore_q _⟩, st _ _⟩
    | exact ⟨⟨ld _ (by decide) _, fcvtCore_q _ _⟩, st _ _⟩
    | exact ⟨⟨ld _ (by decide) _, itofCore_q _ _ _⟩, st _ _⟩
    | exact ⟨⟨ld _ (by decide) _, ftoiCore_q _ _ _⟩, st _ _⟩
    | exact ⟨⟨⟨ld _ (by decide) _, ld _ (by decide) _⟩, fsetccCore_q _ _⟩, st _ _⟩
    | exact ⟨⟨⟨ldImm_q (by decide) _, ld _ (by decide) _⟩, fsetccCore_q _ _⟩, st _ _⟩
    | (refine ⟨⟨ldOp_q _ (by decide) _, ?_⟩, st _ _⟩; split
       · exact zext_q _ (by decide)
       · exact sextRax_q _)
    | (refine ⟨⟨⟨⟨ld _ (by decide) _, ld _ (by decide) _⟩, divCore_q _ _⟩, ?_⟩, ?_⟩ <;> split <;>
        first | exact st _ _ | exact QCode_nil)


/-- A `cmpxchg` loop writes no `%rsp`. -/
theorem loopCore_q (op : Mx.LockOp) (w : Bits) (lr le : Kraken.Label) : QCode (loopCore op w lr le) := by
  unfold loopCore
  simp only [List.cons_append, QCode_append, QCode_cons, QCode_nil, and_true]
  refine ⟨by decide, loadAt_q w (by decide), trivial, by decide, ?_, ?_, ?_, ?_, by decide, by decide, trivial⟩
  · cases op <;> decide
  · cases w <;> decide
  all_goals q_ok

theorem instrAt_probed {c : SCtx} (hc : HomesOk c.toFCtx) (l : IR.Label) (j : Nat) (i : Mx.Instr) :
    StackProbed (c.instrAt l j i) := by
  by_cases hv : i.atPos = false
  · rw [show c.instrAt l j i = c.instr i by
      cases i <;> first | rfl | simp [Mx.Instr.atPos, Mx.Instr.isVol, Mx.Instr.isLoop] at hv]
    exact instr_probed hc i
  cases i <;> simp only [Mx.Instr.atPos, Mx.Instr.isVol, Mx.Instr.isLoop, Bool.or_false, Bool.false_or,
    not_true_eq_false] at hv
  case aloop op w d a s =>
    apply QCode.stackProbed
    simp only [SCtx.instrAt, QCode_append]
    exact ⟨⟨⟨⟨ldV_q (by decide) _, addr_q _⟩, loopCore_q _ _ _ _⟩, zext_q _ (by decide)⟩, stV_q hc _ _⟩
  case vload w d a =>
    apply QCode.stackProbed
    simp only [SCtx.instrAt, QCode_append, QCode_cons]
    exact ⟨⟨⟨addr_q _, trivial, loadAt_q _ (by decide)⟩, zext_q _ (by decide)⟩, stV_q hc _ _⟩
  case vstore w a s =>
    apply QCode.stackProbed
    simp only [SCtx.instrAt, QCode_append, QCode_cons]
    exact ⟨⟨ldOp_q _ (by decide) _, addr_q _⟩, trivial, storeAt_q _⟩

theorem bodyFrom_probed {c : SCtx} (hc : HomesOk c.toFCtx) (l : IR.Label) :
    ∀ (j : Nat) (is : List Mx.Instr), StackProbed (c.bodyFrom l j is)
  | _, [] => stackProbed_nil
  | j, i :: is => stackProbed_append (instrAt_probed hc l j i) (bodyFrom_probed hc l (j + 1) is)

theorem jumpTo_q (l : String) : QCode (jumpTo l) := by
  simp only [jumpTo, QCode_cons, QCode_nil, and_true]; exact ⟨by q_ok, by q_ok⟩

theorem edgeMoves_q {c : SCtx} (hc : HomesOk c.toFCtx) (e : Mx.Edge) : QCode (c.edgeMoves e) := by
  unfold SCtx.edgeMoves
  exact QCode_append.mpr ⟨QCode_flatMap fun _ _ => QCode_append.mpr ⟨ldV_q (c := c.toFCtx) (by decide) _,
      stRsp_q _ _⟩,
    QCode_flatMap fun _ _ => QCode_append.mpr ⟨ldRsp_q (by decide) _, stV_q hc _ _⟩⟩

theorem edge_q {c : SCtx} (hc : HomesOk c.toFCtx) (e : Mx.Edge) : QCode (c.edge e) :=
  QCode_append.mpr ⟨edgeMoves_q hc e, jumpTo_q _⟩

theorem term_probed {c : SCtx} (hc : HomesOk c.toFCtx) (hs : SavesOk c.toFCtx) (n : Nat) (t : Mx.Term) :
    StackProbed (c.term n t).1 ∧ StackProbed (c.term n t).2 := by
  have tr : ∀ (e : Mx.Edge) (k : Nat),
      QCode (if e.args.isEmpty then [] else (.label (trampLabel c.o c.fi k) : Directive) :: c.edge e) := by
    intro e k; split
    · exact QCode_nil
    · exact QCode_cons.mpr ⟨trivial, edge_q hc e⟩
  cases t with
  | jmp e => exact ⟨(edge_q hc e).stackProbed, stackProbed_nil⟩
  | ret v =>
    refine ⟨stackProbed_append ?_ (epilogue_probed hs), stackProbed_nil⟩
    cases v
    · exact stackProbed_nil
    · refine (QCode_append.mpr ⟨ldV_q (c := c.toFCtx) (A := .rax) (by decide) _, ?_⟩).stackProbed
      split
      · simp only [QCode_cons, QCode_nil, and_true]; q_ok
      · exact QCode_nil
  | trap => exact ⟨QCode.stackProbed (by simp only [SCtx.term]; decide), stackProbed_nil⟩
  | br w cc a b tt ff =>
    refine ⟨QCode.stackProbed ?_, QCode.stackProbed ?_⟩
    · simp only [SCtx.term, QCode_append, QCode_cons, QCode_nil, and_true]
      exact ⟨⟨⟨⟨⟨by q_ok, by q_ok⟩, ldOp_q _ (by decide) _⟩, ldV_q (c := c.toFCtx) (by decide) _⟩,
        cmpCore_q _⟩, by q_ok, by q_ok⟩
    · simp only [SCtx.term, QCode_append]
      exact ⟨tr tt n, tr ff (n + 1)⟩

theorem blocksOf_probed {c : SCtx} (hc : HomesOk c.toFCtx) (hs : SavesOk c.toFCtx) :
    ∀ (n : Nat) (bs : List (IR.Label × Mx.Block)),
    StackProbed (blocksOf c n bs).1 ∧ StackProbed (blocksOf c n bs).2
  | _, [] => ⟨stackProbed_nil, stackProbed_nil⟩
  | n, (l, b) :: bs => by
    have ih := blocksOf_probed hc hs (n + 2) bs
    have ht := term_probed hc hs n b.term
    simp only [blocksOf]
    refine ⟨stackProbed_append (stackProbed_append (stackProbed_append
      (QCode.stackProbed (QCode_cons.mpr ⟨trivial, QCode_nil⟩))
      (bodyFrom_probed hc l 0 b.body)) ht.1) ih.1, stackProbed_append ht.2 ih.2⟩

end builders

/-! ## A function, a unit -/

/-- An assignment whose registers are never `%rsp` (`place`'s, whose
registers are the `allocatable` ones). -/
def RegsOk (a : Assignment) : Prop := ∀ v r, a.loc v = .reg r → r ≠ .rsp

theorem allocatable_ne {r : Reg64} (h : r ∈ allocatable) : r ≠ .rsp := by
  simp [allocatable] at h; rcases h with h | h | h | h | h | h <;> subst h <;> decide

theorem saves_ok (f : Mx.Func) (a : Assignment) : ∀ p ∈ (Frame.ofFunc f a).saves, p.1 ≠ .rsp :=
  fun p hp => allocatable_ne (saves_allocatable (o := p.2) hp)

theorem emitFunc_probed (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) {a : Assignment}
    (ha : RegsOk a) : StackProbed (emitFunc o fns fi f a) := by
  have hc : HomesOk (emitCtx o fns fi f a).toFCtx := ha
  have hs : SavesOk (emitCtx o fns fi f a).toFCtx := saves_ok f a
  have hb := blocksOf_probed hc hs 0 f.blocks
  rw [emitFunc_eq_text]
  refine stackProbed_append (stackProbed_append (stackProbed_append (stackProbed_append
    (stackProbed_append ?_ (prologue_probed hc _ _)) (jumpTo_q _).stackProbed) hb.1) hb.2)
    (QCode.stackProbed (QCode_cons.mpr ⟨trivial, QCode_nil⟩))
  unfold entryLabels aliasCode
  split <;> exact QCode.stackProbed (by simp [QuietD])

/-! ## Units -/

/-- The code section of `emitUnit` is `StackProbed` when the allocator's
assignment of every `Mx.Func` (not only those of `u`) keeps its values
out of `%rsp`. -/
theorem emitUnit_stackProbed (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment)
    (ha : ∀ f, RegsOk (alloc f)) :
    ∀ s ∈ (emitUnit o u alloc).sections, s.kind = .text → StackProbed (s.dirs.map (·.directive)) := by
  intro s hs hk
  simp only [emitUnit, List.map_map, List.mem_map, List.mem_filter, List.mem_cons,
    List.mem_nil_iff, or_false] at hs
  obtain ⟨⟨k, es⟩, ⟨hx, -⟩, rfl⟩ := hs
  rcases hx with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp only [Function.comp_apply] at hk
  · simp only [Function.comp_apply]
    have : EItem.dir (.label (startLabel o .text)) ::
        (u.funcs.zipIdx.map fun x => (x.1, emitFunc o (funcNames u) x.2 x.1 (alloc x.1))).flatMap
          (fun x => EItem.ofCode x.2) =
        EItem.ofCode (.label (startLabel o .text) ::
          (u.funcs.zipIdx.map fun x => (x.1, emitFunc o (funcNames u) x.2 x.1 (alloc x.1))).flatMap (·.2)) := by
      simp [EItem.ofCode, List.map_flatMap]
    rw [this, lower_ofCode_snd, List.map_map]
    simp only [Function.comp_def, List.map_id']
    refine stackProbed_append (a := [_]) (QCode.stackProbed (QCode_cons.mpr ⟨trivial, QCode_nil⟩)) ?_
    exact stackProbed_flatMap fun x hx => by
      obtain ⟨⟨f, fi⟩, -, rfl⟩ := List.mem_map.mp hx
      exact emitFunc_probed o _ fi f (ha f)
  all_goals cases hk

/-- **S1a**: every code section of every unit `emit` produces from an
allocator whose assignment of every `Mx.Func` (not only those of `u`)
keeps values out of `%rsp` is `StackProbed`. -/
theorem emit_stackProbed {o : Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj}
    (ha : ∀ f, RegsOk (alloc f)) (h : emit o u alloc = .ok obj) :
    ∀ s ∈ obj.sections, s.kind = .text → StackProbed (s.dirs.map (·.directive)) := by
  unfold emit at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · cases h; exact emitUnit_stackProbed o u alloc ha
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem place_regsOk (f : Mx.Func) : RegsOk (place f) :=
  fun _ _ h => allocatable_ne (Place.locOf_reg h)

/-- **S1a, the compiler**: every code section of every object
`compileObj` produces is `StackProbed`. -/
theorem compileObj_stackProbed {o : Opts} {p : LeanCFrontend.Ast.Program} {obj : Object}
    (h : compileObj o p = .ok obj) :
    ∀ s ∈ obj.sections, s.kind = .text → StackProbed (s.dirs.map (·.directive)) := by
  unfold compileObj at h
  cases hc : compileUnit o p with
  | error e => rw [hc] at h; cases h
  | ok ob =>
    rw [hc] at h; cases h
    obtain ⟨_, -, -, -, -, -, -, obj₀, he, rfl⟩ := compileUnit_ok.mp hc
    exact emit_stackProbed place_regsOk he (obj := obj₀)

end VerifiedCC.Proof.Emit.StackClash
