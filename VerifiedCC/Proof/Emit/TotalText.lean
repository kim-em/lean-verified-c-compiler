/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.TotalOk

namespace VerifiedCC.Proof.Emit

open scoped VerifiedCC.Backend.X64.Mx.FuncEq
open VerifiedCC.Backend.X64 VerifiedCC.Compile VerifiedCC.IR
open VerifiedAsm (Item Symbol Section SectionName Program Pos)
open X86Asm (x86_64)

/-- An instruction the checker accepts, its names satisfying `R`. -/
def InsOk (R : String → Prop) (i : _root_.Instr) : Prop :=
  X86Asm.X86.instrIssues i = [] ∧ X86Asm.X86.instrModRefs i = [] ∧
    X86Asm.X86.instrPltRefs i = [] ∧ X86Asm.X86.instrDiffs i = [] ∧
    ∀ l ∈ X86Asm.X86.instrRefs i, R l

/-- An instruction directive the checker accepts. -/
def DOk (R : String → Prop) : Directive → Prop
  | .instr i => InsOk R i
  | _ => False

/-- Code of instructions only, each as `InsOk`. -/
def ICode (R : String → Prop) (c : Code) : Prop := ∀ d ∈ c, DOk R d

/-- A directive of emitted code: an instruction as `InsOk`, or a label. -/
def DirOk (R : String → Prop) : Directive → Prop
  | .instr i => InsOk R i
  | .label _ => True
  | _ => False

def CodeOk (R : String → Prop) (c : Code) : Prop := ∀ d ∈ c, DirOk R d

section basics
variable {R : String → Prop}

@[simp] theorem ICode_nil : ICode R [] := fun _ h => nomatch h
@[simp] theorem ICode_cons {d : Directive} {c : Code} : ICode R (d :: c) ↔ DOk R d ∧ ICode R c := by
  simp [ICode]
@[simp] theorem ICode_append {a b : Code} : ICode R (a ++ b) ↔ ICode R a ∧ ICode R b := by
  simp [ICode, or_imp, forall_and]
theorem ICode_flatMap {α : Type} {l : List α} {g : α → Code} (h : ∀ x ∈ l, ICode R (g x)) :
    ICode R (l.flatMap g) := by
  intro d hd
  simp only [List.mem_flatMap] at hd
  obtain ⟨x, hx, hd⟩ := hd
  exact h x hx d hd

theorem DOk.mono {R R' : String → Prop} (h : ∀ l, R l → R' l) {d : Directive} (hd : DOk R d) : DOk R' d := by
  cases d with
  | instr i => exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, fun l hl => h l (hd.2.2.2.2 l hl)⟩
  | _ => exact hd.elim

theorem ICode.mono {R R' : String → Prop} (h : ∀ l, R l → R' l) {c : Code} (hc : ICode R c) : ICode R' c :=
  fun d hd => (hc d hd).mono h

theorem ICode.codeOk {c : Code} (h : ICode R c) : CodeOk R c := by
  intro d hd
  have := h d hd
  cases d with
  | instr i => exact this
  | _ => exact this.elim

/-- Code with no label: `labels` of it is empty. -/
theorem ICode.noLabel {c : Code} (h : ICode R c) (l : String) : (.label l : Directive) ∉ c :=
  fun hl => h _ hl

end basics

theorem ofInt_ne_min {d : Int} (h : fits32 d = true) : Int64.ofInt d ≠ Int64.minValue := by
  unfold fits32 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  intro he
  have := congrArg Int64.toInt he
  rw [Int64.toInt_ofInt, Int64.toInt_minValue] at this
  simp [Int.bmod] at this
  omega

theorem ofNat_ne_min {n : Nat} (h : n < 2 ^ 63) : Int64.ofNat n ≠ Int64.minValue := by
  intro he
  have := congrArg (fun x => x.toBitVec.toNat) he
  simp at this
  omega

theorem ofBitVec_ne_min {v : BitVec 64} (h : v ≠ immSpecial) : Int64.ofBitVec v ≠ Int64.minValue := by
  intro he; apply h
  have := congrArg Int64.toBitVec he
  simpa [immSpecial] using this

theorem ofBitVec_ofNat_ne {n : Nat} (h : n < 2 ^ 63) : BitVec.ofNat 64 n ≠ immSpecial := by
  intro he
  have := congrArg BitVec.toNat he
  simp [immSpecial] at this
  omega

theorem w64_ne_8 : (Width.W64 == Width.W8) = false := by decide
theorem w64_ne_16 : (Width.W64 == Width.W16) = false := by decide
theorem w64_ne_32 : (Width.W64 == Width.W32) = false := by decide

theorem zero_ne_min : (0 : Int64) ≠ Int64.minValue := by decide

macro "dir_ok" : tactic => `(tactic| simp [DOk, DirOk, InsOk, zero_ne_min, i64, movReg, movImm, r64, r32, rw, atReg, atRegIdx,
  leaLabel, relTo, X86Asm.X86.instrIssues, X86Asm.X86.instrConsts, X86Asm.X86.operation,
  X86Asm.X86.rm, X86Asm.X86.addr, X86Asm.X86.operand, X86Asm.X86.count,
  X86Asm.X86.target, X86Asm.X86.constIssues, X86Asm.X86.simpleShape, X86Asm.X86.modIssues,
  X86Asm.X86.fieldIssues, X86Asm.X86.tlsRelaxIssues, X86Asm.X86.constMods,
  X86Asm.X86.instrModRefs, X86Asm.X86.instrPltRefs, X86Asm.X86.instrDiffs,
  X86Asm.X86.instrRefs, X86Asm.X86.branchLabels, X86Asm.X86.constRefs, X86Asm.X86.isTarget,
  X86Asm.X86.isAtom, X86Asm.X86.branchModIssues, w64_ne_8, w64_ne_16, w64_ne_32])

section builders
variable {R : String → Prop}

theorem movImm_ok {A : Reg64} {v : BitVec 64} (h : v ≠ immSpecial) : DOk R (movImm A v) := by
  dir_ok

theorem ldImm_ok (A : Reg64) (v : BitVec 64) : ICode R (ldImm A v) := by
  unfold ldImm
  split
  · next h =>
    subst h
    simp only [ICode_cons, ICode_nil, and_true]
    exact ⟨movImm_ok (by decide), by dir_ok⟩
  · next h => simp only [ICode_cons, ICode_nil, and_true]; exact movImm_ok h

theorem movReg_ok (A S : Reg64) : DOk R (movReg A S) := by dir_ok

theorem leaRsp_ok {A : Reg64} {n : Nat} : ICode R (leaRsp A n) := by
  unfold leaRsp
  split
  · next h => simp only [ICode_cons, ICode_nil, and_true]; dir_ok
  · simp only [ICode_append, ICode_cons, ICode_nil, and_true]
    exact ⟨ldImm_ok _ _, by dir_ok⟩

theorem ldRsp_ok {A : Reg64} {n : Nat} : ICode R (ldRsp A n) := by
  unfold ldRsp
  split
  · next h => simp only [ICode_cons, ICode_nil, and_true]; dir_ok
  · simp only [ICode_append, ICode_cons, ICode_nil, and_true]
    exact ⟨ldImm_ok _ _, by dir_ok⟩

theorem stRsp_ok {A : Reg64} {n : Nat} : ICode R (stRsp n A) := by
  unfold stRsp
  split
  · next h => simp only [ICode_cons, ICode_nil, and_true]; dir_ok
  · simp only [ICode_append, ICode_cons, ICode_nil, and_true]
    exact ⟨ldImm_ok _ _, by dir_ok⟩

theorem ldV_ok {c : FCtx} (A : Reg64) (v : Mx.VReg) : ICode R (c.ldV A v) := by
  unfold FCtx.ldV
  split
  · simp only [ICode_cons, ICode_nil, and_true]; exact movReg_ok _ _
  · exact ldRsp_ok

theorem stV_ok {c : FCtx} (v : Mx.VReg) (A : Reg64) : ICode R (c.stV v A) := by
  unfold FCtx.stV
  split
  · simp only [ICode_cons, ICode_nil, and_true]; exact movReg_ok _ _
  · exact stRsp_ok

theorem zext_ok (w : Bits) (A : Reg64) : ICode R (zext w A) := by
  cases w <;> simp only [zext, ICode_cons, ICode_nil, and_true] <;> dir_ok

theorem growStep_ok {k : Nat} (hk : k ≤ guardSize) : ICode R (growStep k) := by
  simp only [growStep, ICode_cons, ICode_nil, and_true]
  refine ⟨?_, by dir_ok⟩
  dir_ok

theorem grow_ok (n : Nat) : ICode R (grow n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [grow]
    split
    · next h => split
                · exact ICode_nil
                · exact growStep_ok h
    · next h =>
      rw [ICode_append]
      exact ⟨growStep_ok (Nat.le_refl _), ih _ (by unfold guardSize at *; omega)⟩

theorem shrink_ok (n : Nat) : ICode R (shrink n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [shrink]
    split
    · next h => split
                · exact ICode_nil
                · simp only [ICode_cons, ICode_nil, and_true]
                  dir_ok
    · next h =>
      rw [ICode_cons]
      refine ⟨?_, ih _ (by unfold shrinkMax at *; omega)⟩
      dir_ok

theorem loadAt_ok (w : Bits) (A : Reg64) : ICode R (loadAt w A) := by
  cases w <;> simp only [loadAt, ICode_cons, ICode_nil, and_true] <;> dir_ok

theorem epilogue_ok {c : FCtx} : ICode R (epilogue c) := by
  simp only [epilogue, ICode_append, ICode_cons, ICode_nil, and_true]
  exact ⟨⟨ICode_flatMap fun x _ => ldRsp_ok, shrink_ok _⟩, by dir_ok⟩

theorem argExt_ok (a : Mx.Arg) (A : Reg64) : ICode R (argExt a A) := by
  unfold argExt
  split <;> first | exact ICode_nil | exact zext_ok _ _ | (simp only [ICode_cons, ICode_nil, and_true]; dir_ok)

theorem argMoves_ok {c : FCtx} (args : List Mx.Arg) : ICode R (argMoves c args) :=
  ICode_flatMap fun _ _ => ICode_append.mpr ⟨ldV_ok _ _, argExt_ok _ _⟩

theorem stackArgs_ok {c : FCtx} (args : List Mx.Arg) : ICode R (stackArgs c args) :=
  ICode_flatMap fun _ _ => ICode_append.mpr ⟨ICode_append.mpr ⟨ldV_ok _ _, argExt_ok _ _⟩, stRsp_ok⟩

theorem addr_ok {c : SCtx} {a : Mx.Addr}
    (hs : ∀ g ∈ addrSyms a, R (symLabel c.o g)) : ICode R (c.addr a) := by
  unfold SCtx.addr
  simp only [ICode_append]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · split
    · exact ldV_ok (c := c.toFCtx) _ _
    · exact leaRsp_ok
    · next g hb =>
      simp only [ICode_cons, ICode_nil, and_true]
      dir_ok; exact hs g (by simp [addrSyms, hb])
    · exact leaRsp_ok
    · exact leaRsp_ok
  · split
    · simp only [ICode_append, ICode_cons, ICode_nil, and_true]
      exact ⟨ldV_ok (c := c.toFCtx) _ _, by dir_ok⟩
    · exact ICode_nil
  · split
    · exact ICode_nil
    · split
      · next hf => simp only [ICode_cons, ICode_nil, and_true]; dir_ok
      · simp only [ICode_append, ICode_cons, ICode_nil, and_true]
        exact ⟨ldImm_ok _ _, by dir_ok⟩

theorem storeAt_ok (w : Bits) : ICode R (storeAt w) := by
  cases w <;> simp only [storeAt, ICode_cons, ICode_nil, and_true] <;> dir_ok

theorem sextRax_ok (w : Bits) : ICode R (sextRax w) := by
  cases w <;> simp only [sextRax, ICode_cons, ICode_nil, and_true] <;> first | trivial | dir_ok

theorem ldOp_ok {c : SCtx} (w : Bits) (A : Reg64) {o : Mx.Opnd}
    (hs : ∀ g ∈ opndSyms o, R (symLabel c.o g)) : ICode R (c.ldOp w A o) := by
  cases o with
  | reg v => exact ldV_ok (c := c.toFCtx) _ _
  | imm v => exact ldImm_ok _ _
  | mem a => exact ICode_append.mpr ⟨addr_ok hs, loadAt_ok _ _⟩

theorem zextSmall_ok (w : Bits) : ICode R (aluCore.zextSmall w) := by
  cases w <;> simp only [aluCore.zextSmall] <;> first | exact zext_ok _ _ | exact ICode_nil

/-- The atomic operations' directives (`X86Asm.Atomic`, on `[rcx]`). -/
theorem storeProg_ok (w : Bits) (o : LeanCFrontend.Ast.MemOrder) :
    ICode R (X86Asm.Atomic.storeProg (kw w) (atomOrder o) atomAt .rax) := by
  cases w <;> cases o <;>
    simp only [X86Asm.Atomic.storeProg, atomOrder, X86Asm.Atomic.Order.plainStore, kw, ICode_cons, ICode_nil,
      and_true, if_true, if_false, Bool.false_eq_true] <;>
    simp [DOk, X86Asm.Atomic.storeIns, X86Asm.Atomic.xchgIns, X86Asm.Atomic.ins, X86Asm.Block.Addr.op,
      X86Asm.Block.Addr.at, atomAt] <;> dir_ok

theorem exchangeProg_ok (w : Bits) : ICode R (X86Asm.Atomic.exchangeProg (kw w) atomAt .rax) := by
  cases w <;>
    simp [X86Asm.Atomic.exchangeProg, kw, ICode_cons, ICode_nil, DOk, X86Asm.Atomic.xchgIns, X86Asm.Atomic.ins,
      X86Asm.Block.Addr.op, X86Asm.Block.Addr.at, atomAt] <;> dir_ok

theorem xaddCore_ok (sub : Bool) (w : Bits) : ICode R (xaddCore sub w) := by
  cases sub <;> cases w <;>
    simp [xaddCore, X86Asm.Atomic.fetchAddProg, X86Asm.Atomic.fetchSubProg, kw, ICode_cons, ICode_nil, DOk,
      X86Asm.Atomic.ins, X86Asm.Atomic.reg, X86Asm.Block.Addr.op, X86Asm.Block.Addr.at, atomAt] <;> dir_ok

theorem rmwProg_ok (op : Mx.LockOp) (w : Bits) :
    ICode R (X86Asm.Atomic.rmwProg (kw w) (atomOp op) atomAt .rax) := by
  cases op <;> cases w <;>
    simp [X86Asm.Atomic.rmwProg, X86Asm.Atomic.aluOp, atomOp, kw, ICode_cons, ICode_nil, DOk,
      X86Asm.Atomic.ins, X86Asm.Atomic.reg, X86Asm.Block.Addr.op, X86Asm.Block.Addr.at, atomAt] <;> dir_ok

theorem fenceProg_ok : ICode R (X86Asm.Atomic.fenceProg .seqCst) := by
  simp [X86Asm.Atomic.fenceProg, ICode_cons, ICode_nil, DOk, X86Asm.Atomic.ins]; dir_ok


theorem aluCore_ok' (op : Mx.Alu) (w : Bits) : ICode R (aluCore op w) := by
  cases op <;> cases w <;>
    simp only [aluCore, aluCore.zextSmall, zext, kw, ICode_append, ICode_cons, ICode_nil, and_true] <;>
    first | trivial | dir_ok

theorem divCore_ok' (sg : Bool) (w : Bits) : ICode R (divCore sg w) := by
  cases sg <;> cases w <;>
    simp only [divCore, zext, ite_true, ite_false, Bool.false_eq_true, rw,
      ICode_append, ICode_cons, ICode_nil, and_true] <;>
    dir_ok

theorem shiftCore_ok' (op : Mx.ShiftOp) (w : Bits) : ICode R (shiftCore op w) := by
  cases op <;> cases w <;>
    simp only [shiftCore, aluCore.zextSmall, zext, kw, ICode_append, ICode_cons, ICode_nil, and_true] <;>
    first | trivial | dir_ok

theorem cmpCore_ok (w : Bits) : ICode R (cmpCore w) := by
  cases w <;> simp only [cmpCore, kw, ICode_cons, ICode_nil, and_true] <;> dir_ok

/-- A closed instruction the checker accepts, by evaluation. -/
theorem dOk_of_eval {i : _root_.Instr}
    (h : ((X86Asm.X86.instrIssues i).isEmpty && (X86Asm.X86.instrModRefs i).isEmpty &&
      (X86Asm.X86.instrPltRefs i).isEmpty && (X86Asm.X86.instrDiffs i).isEmpty &&
      (X86Asm.X86.instrRefs i).isEmpty) = true) : DOk R (.instr i) := by
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, by simp [h5]⟩

/-- The floating cores' instructions (`Seq.lean`, *Floating point*). -/
macro "fdir_ok" : tactic => `(tactic| first | exact dOk_of_eval (by decide +kernel) | (dir_ok; done))

theorem toX_ok (x : AvxReg .W128) (A : Reg64) : DOk R (toX x A) := by
  cases x with
  | xmm r => cases r <;> cases A <;> exact dOk_of_eval (by decide +kernel)

theorem fromX_ok (A : Reg64) (x : AvxReg .W128) : DOk R (fromX A x) := by
  cases x with
  | xmm r => cases r <;> cases A <;> exact dOk_of_eval (by decide +kernel)

theorem srcMove_ok (q : ArgSrc) : DOk R (srcMove q) := by
  cases q
  · exact movReg_ok _ _
  · exact fromX_ok _ _

theorem stRspX_ok {x : RegMm} {n : Nat} : ICode R (stRspX n x) := by
  unfold stRspX
  split
  · simp only [ICode_cons, ICode_nil, and_true, isse]; dir_ok <;>
      simp [X86Asm.X86.avxOperation, X86Asm.X86.avxRm, X86Asm.X86.addr, X86Asm.X86.constMods,
        X86Asm.X86.constRefs]
  · simp only [ICode_append, ICode_cons, ICode_nil, and_true, isse]
    exact ⟨ldImm_ok _ _, by dir_ok <;> simp [X86Asm.X86.avxOperation, X86Asm.X86.avxRm, X86Asm.X86.addr,
      X86Asm.X86.constMods, X86Asm.X86.constRefs]⟩

theorem vaSpill_ok {c : FCtx} : ICode R (vaSpill c) := by
  unfold vaSpill
  split
  · exact ICode_nil
  · exact ICode_append.mpr ⟨ICode_flatMap fun _ _ => stRsp_ok, ICode_flatMap fun _ _ => stRspX_ok⟩

theorem prologue_ok {c : FCtx} (ps : List (Bits × Mx.VReg)) (fl : List Bool) :
    ICode R (prologue c ps fl) := by
  simp only [prologue, ICode_append]
  refine ⟨⟨⟨⟨grow_ok _, ICode_flatMap fun x _ => stRsp_ok⟩, vaSpill_ok⟩, ICode_flatMap fun x _ => ?_⟩,
    ICode_flatMap fun x _ => ?_⟩
  · exact ICode_append.mpr ⟨ICode_cons.mpr ⟨srcMove_ok _, zext_ok _ _⟩, stV_ok _ _⟩
  · simp only [stackParamMove, ICode_append]
    exact ⟨⟨leaRsp_ok, loadAt_ok _ _⟩, stV_ok _ _⟩

theorem sseMoves_ok {c : FCtx} (args : List Mx.Arg) : ICode R (sseMoves c args) :=
  ICode_flatMap fun _ _ => ICode_append.mpr ⟨ldV_ok _ _, ICode_cons.mpr ⟨toX_ok _ _, ICode_nil⟩⟩

theorem alSet_ok (n : Nat) : DOk R (alSet n) := by
  unfold alSet
  split
  · unfold alZero; dir_ok
  · exact movImm_ok (ofBitVec_ofNat_ne (by omega))

theorem callRet_ok {c : FCtx} (fl : Bool) (r : Option (Bits × Mx.VReg)) : ICode R (callRet c fl r) := by
  unfold callRet
  split
  · refine ICode_append.mpr ⟨ICode_append.mpr ⟨?_, zext_ok _ _⟩, stV_ok _ _⟩
    cases fl
    · exact ICode_nil
    · exact ICode_cons.mpr ⟨fromX_ok _ _, ICode_nil⟩
  · exact ICode_nil

theorem retLd_ok {c : FCtx} (fl : Bool) (v : Option (Bits × Mx.VReg)) : ICode R (retLd c fl v) := by
  unfold retLd
  split
  · refine ICode_append.mpr ⟨ldV_ok _ _, ?_⟩
    cases fl
    · exact ICode_nil
    · exact ICode_cons.mpr ⟨toX_ok _ _, ICode_nil⟩
  · exact ICode_nil

theorem callIndSeq_ok {c : FCtx} (f : Mx.VReg) (args : List Mx.Arg)
    (r : Option (Bits × Bool × Option Mx.VReg)) :
    ICode R (callIndSeq c f args r) := by
  unfold callIndSeq
  refine ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr
    ⟨stackArgs_ok _, argMoves_ok _⟩, ldV_ok _ _⟩, sseMoves_ok _⟩,
    ICode_cons.mpr ⟨alSet_ok _, ICode_cons.mpr ⟨by dir_ok, ICode_nil⟩⟩⟩, callRet_ok _ _⟩

theorem callSeq_ok {c : FCtx} {l : String} (hl : R l) (args : List Mx.Arg)
    (r : Option (Bits × Bool × Option Mx.VReg)) :
    ICode R (callSeq c l args r) := by
  unfold callSeq
  refine ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr
    ⟨stackArgs_ok _, argMoves_ok _⟩, sseMoves_ok _⟩,
    ICode_cons.mpr ⟨alSet_ok _, ICode_cons.mpr ⟨by dir_ok; exact hl, ICode_nil⟩⟩⟩, callRet_ok _ _⟩


theorem fbinCore_text (f : C.FFmt) (op : FBin) : ICode R (fbinCore f op) := by
  cases f <;> cases op <;> simp only [fbinCore, fbinOp, toX, ofX, ICode_cons, ICode_nil, and_true] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> fdir_ok

theorem fnegCore_text (f : C.FFmt) : ICode R (fnegCore f) :=
  ICode_append.mpr ⟨ldImm_ok _ _, aluCore_ok' _ _⟩

theorem fcvtCore_text (f f' : C.FFmt) : ICode R (fcvtCore f f') := by
  cases f <;> cases f' <;> simp only [fcvtCore, fbits] <;> first
    | exact zext_ok _ _
    | (simp only [toX, ofX, ICode_cons, ICode_nil, and_true]; refine ⟨?_, ?_, ?_⟩ <;> fdir_ok)

theorem cvtsiTail_text (f : C.FFmt) : ICode R [isse (cvtsiOp f x14 .rax), ofX f .rax x14] := by
  cases f <;> simp only [cvtsiOp, ofX, ICode_cons, ICode_nil, and_true] <;> refine ⟨?_, ?_⟩ <;> fdir_ok

theorem u64ToFltCore_text (f : C.FFmt) : ICode R (u64ToFltCore f) := by
  cases f <;> simp only [u64ToFltCore, cvtsiOp, fbinOp, ofX, ICode_cons, ICode_nil, and_true] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> fdir_ok

theorem itofCore_text (w : Bits) (sg : Bool) (f : C.FFmt) : ICode R (itofCore w sg f) := by
  unfold itofCore
  split
  · exact ICode_append.mpr ⟨sextRax_ok _, cvtsiTail_text _⟩
  · split
    · exact u64ToFltCore_text _
    · exact ICode_append.mpr ⟨zext_ok _ _, cvtsiTail_text _⟩

theorem fltToU64Core_text (f : C.FFmt) : ICode R (fltToU64Core f) := by
  unfold fltToU64Core
  refine ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨?_, ldImm_ok _ _⟩, ?_⟩,
    ldImm_ok _ _⟩, ?_⟩ <;>
  cases f <;> simp only [toX, fbinOp, cvttOp, ucomiOp, ICode_cons, ICode_nil, and_true] <;>
    first | (refine ⟨?_, ?_, ?_, ?_⟩ <;> fdir_ok) | fdir_ok

theorem ftoiCore_text (f : C.FFmt) (w : Bits) (sg : Bool) : ICode R (ftoiCore f w sg) := by
  unfold ftoiCore
  split
  · exact fltToU64Core_text _
  · refine ICode_append.mpr ⟨?_, zext_ok _ _⟩
    cases f <;> simp only [toX, cvttOp, ICode_cons, ICode_nil, and_true] <;> refine ⟨?_, ?_⟩ <;> fdir_ok

theorem fsetccCore_text (f : C.FFmt) (op : Cmp) : ICode R (fsetccCore f op) := by
  unfold fsetccCore
  refine ICode_append.mpr ⟨ICode_append.mpr ⟨?_, ?_⟩, zext_ok _ _⟩
  · cases f <;> cases h : fcmpSwap op <;> simp only [toX, ucomiOp, ite_true, ite_false, Bool.false_eq_true,
      ICode_cons, ICode_nil, and_true] <;> refine ⟨?_, ?_, ?_⟩ <;> fdir_ok
  · cases op <;> simp only [fcmpSet, ICode_cons, ICode_nil, and_true] <;>
      first | dir_ok | (refine ⟨?_, ?_, ?_⟩ <;> dir_ok)

theorem instr_ok {c : SCtx} {i : Mx.Instr}
    (hs : ∀ g ∈ instrSyms i, R (symLabel c.o g))
    (ha : ∀ g, hasAlias c.o g = true → g ∈ c.fns → R (aliasLabel c.o (c.fns.idxOf g))) : ICode R (c.instr i) := by
  have ld := ldV_ok (R := R) (c := c.toFCtx)
  have st := stV_ok (R := R) (c := c.toFCtx)
  cases i with
  | mov w d src =>
    exact ICode_append.mpr ⟨ICode_append.mpr ⟨ldOp_ok _ _ hs, zext_ok _ _⟩, st _ _⟩
  | store w a src =>
    simp only [instrSyms, List.mem_append] at hs
    exact ICode_append.mpr ⟨ICode_append.mpr ⟨ldOp_ok _ _ (fun g hg => hs g (.inr hg)),
      addr_ok (fun g hg => hs g (.inl hg))⟩, storeAt_ok _⟩
  | movx e w d src =>
    refine ICode_append.mpr ⟨ICode_append.mpr ⟨ldOp_ok _ _ hs, ?_⟩, st _ _⟩
    cases e
    · exact zext_ok _ _
    · exact sextRax_ok _
  | lea d a => exact ICode_append.mpr ⟨addr_ok hs, st _ _⟩
  | alu op w d a b =>
    exact ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ldOp_ok _ _ hs, ld _ _⟩, aluCore_ok' _ _⟩, st _ _⟩
  | neg w d a =>
    refine ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ld _ _, ?_⟩, zextSmall_ok _⟩, st _ _⟩
    simp only [ICode_cons, ICode_nil, and_true]; dir_ok
  | not w d a =>
    refine ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ld _ _, ?_⟩, zextSmall_ok _⟩, st _ _⟩
    simp only [ICode_cons, ICode_nil, and_true]; dir_ok
  | div sg w q r a b =>
    refine ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ld _ _, ld _ _⟩,
      divCore_ok' _ _⟩, ?_⟩, ?_⟩
    · cases q
      · exact ICode_nil
      · exact st _ _
    · cases r
      · exact ICode_nil
      · exact st _ _
  | shift op w d a n =>
    exact ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ldOp_ok _ _ hs, ld _ _⟩, shiftCore_ok' _ _⟩, st _ _⟩
  | setcc w cc d a b =>
    refine ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr
      ⟨ldOp_ok _ _ hs, ld _ _⟩, cmpCore_ok _⟩, ?_⟩, zext_ok _ _⟩, st _ _⟩
    simp only [ICode_cons, ICode_nil, and_true]; dir_ok
  | call f args ret =>
    refine callSeq_ok (c := c.toFCtx) ?_ _ _
    unfold callLabel
    split
    · next h =>
      simp only [Bool.and_eq_true, List.contains_iff_mem] at h
      exact ha f h.1 h.2
    · exact hs f (by simp [instrSyms])
  | callInd f args ret => exact callIndSeq_ok (c := c.toFCtx) _ _ _
  | vload w d a =>
    exact ICode_append.mpr ⟨ICode_append.mpr ⟨ldOp_ok (o := .mem a) _ _ hs, zext_ok _ _⟩, st _ _⟩
  | vstore w a src =>
    simp only [instrSyms, List.mem_append] at hs
    exact ICode_append.mpr ⟨ICode_append.mpr ⟨ldOp_ok _ _ (fun g hg => hs g (.inr hg)),
      addr_ok (fun g hg => hs g (.inl hg))⟩, storeAt_ok _⟩
  | dynAlloc _ _ _ => exact ICode_nil
  | alloca _ _ => exact ICode_nil
  | release _ => exact ICode_nil
  | aload w d a => exact ICode_append.mpr ⟨ICode_append.mpr ⟨ldOp_ok (o := .mem a) _ _ hs, zext_ok _ _⟩, st _ _⟩
  | astore w o a s => exact ICode_append.mpr ⟨ICode_append.mpr ⟨ld _ _, addr_ok hs⟩, storeProg_ok _ _⟩
  | axchg w d a s =>
    exact ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ld _ _, addr_ok hs⟩,
      exchangeProg_ok _⟩, zext_ok _ _⟩, st _ _⟩
  | axadd sub w d a s =>
    exact ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ld _ _, addr_ok hs⟩,
      xaddCore_ok _ _⟩, zext_ok _ _⟩, st _ _⟩
  | alock op w a s => exact ICode_append.mpr ⟨ICode_append.mpr ⟨ld _ _, addr_ok hs⟩, rmwProg_ok _ _⟩
  | aloop => exact ICode_nil
  | afence => exact fenceProg_ok
  | fbin f op d a b =>
    exact ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ld _ _, ld _ _⟩, fbinCore_text _ _⟩, st _ _⟩
  | fneg f d a => exact ICode_append.mpr ⟨ICode_append.mpr ⟨ld _ _, fnegCore_text _⟩, st _ _⟩
  | fcvt f f' d a => exact ICode_append.mpr ⟨ICode_append.mpr ⟨ld _ _, fcvtCore_text _ _⟩, st _ _⟩
  | itof w sg f d a => exact ICode_append.mpr ⟨ICode_append.mpr ⟨ld _ _, itofCore_text _ _ _⟩, st _ _⟩
  | ftoi f w sg d a => exact ICode_append.mpr ⟨ICode_append.mpr ⟨ld _ _, ftoiCore_text _ _ _⟩, st _ _⟩
  | fsetcc f op d a b =>
    exact ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ld _ _, ld _ _⟩, fsetccCore_text _ _⟩, st _ _⟩
  | ftest f d a =>
    exact ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ldImm_ok _ _, ld _ _⟩, fsetccCore_text _ _⟩, st _ _⟩

theorem jumpTo_ok {l : String} (hl : R l) : ICode R (jumpTo l) := by
  simp only [jumpTo, ICode_cons, ICode_nil, and_true]
  exact ⟨by dir_ok; exact hl, by dir_ok⟩

theorem edgeMoves_ok {c : SCtx} (e : Mx.Edge) : ICode R (c.edgeMoves e) := by
  unfold SCtx.edgeMoves Frame.edgeOff
  exact ICode_append.mpr ⟨ICode_flatMap fun _ _ => ICode_append.mpr ⟨ldV_ok (c := c.toFCtx) _ _,
      stRsp_ok⟩,
    ICode_flatMap fun _ _ => ICode_append.mpr ⟨ldRsp_ok, stV_ok (c := c.toFCtx) _ _⟩⟩

theorem edge_ok {c : SCtx} {e : Mx.Edge} (he : R (blockLabel c.o c.fi e.target)) :
    ICode R (c.edge e) :=
  ICode_append.mpr ⟨edgeMoves_ok e, jumpTo_ok he⟩

@[simp] theorem CodeOk_nil : CodeOk R [] := fun _ h => nomatch h
@[simp] theorem CodeOk_cons {d : Directive} {c : Code} : CodeOk R (d :: c) ↔ DirOk R d ∧ CodeOk R c := by
  simp [CodeOk]
@[simp] theorem CodeOk_append {a b : Code} : CodeOk R (a ++ b) ↔ CodeOk R a ∧ CodeOk R b := by
  simp [CodeOk, or_imp, forall_and]

/-- A terminator's code, and its trampolines. -/
theorem term_ok {c : SCtx} (n : Nat) {t : Mx.Term}
    (hs : ∀ g ∈ termSyms t, R (symLabel c.o g)) (he : ∀ e ∈ t.edges, R (blockLabel c.o c.fi e.target))
    (ht : ∀ k, (.label (trampLabel c.o c.fi k) : Directive) ∈ (c.term n t).2 → R (trampLabel c.o c.fi k)) :
    ICode R (c.term n t).1 ∧ CodeOk R (c.term n t).2 := by
  cases t with
  | jmp e => exact ⟨edge_ok (he e (by simp [Mx.Term.edges])), CodeOk_nil⟩
  | ret v =>
    exact ⟨ICode_append.mpr ⟨retLd_ok (c := c.toFCtx) _ _, epilogue_ok (c := c.toFCtx)⟩, CodeOk_nil⟩
  | trap => exact ⟨by simp only [SCtx.term, ICode_cons, ICode_nil, and_true]; dir_ok, CodeOk_nil⟩
  | br w cc a b tt ff =>
    have htr : ∀ (e : Mx.Edge) (k : Nat), e ∈ [tt, ff] →
        (∀ d ∈ (if e.args.isEmpty then [] else (.label (trampLabel c.o c.fi k) : Directive) :: c.edge e),
          d ∈ (c.term n (.br w cc a b tt ff)).2) →
        R (c.edgeLabel e k) ∧ CodeOk R (if e.args.isEmpty then [] else .label (trampLabel c.o c.fi k) :: c.edge e) := by
      intro e k hm hsub
      unfold SCtx.edgeLabel
      split
      · next hE => simp only [CodeOk_nil, and_true]; exact he e (by simpa [Mx.Term.edges] using hm)
      · next hE =>
        simp only [CodeOk_cons]
        refine ⟨ht k (hsub _ (by simp [hE])), trivial, ?_⟩
        exact (edge_ok (he e (by simpa [Mx.Term.edges] using hm))).codeOk
    have h1 := htr tt n (by simp) (fun d hd => by simp only [SCtx.term, List.mem_append]; exact .inl hd)
    have h2 := htr ff (n + 1) (by simp) (fun d hd => by simp only [SCtx.term, List.mem_append]; exact .inr hd)
    refine ⟨?_, ?_⟩
    · simp only [SCtx.term, ICode_append, ICode_cons, ICode_nil, and_true]
      refine ⟨⟨⟨⟨⟨by dir_ok; exact h1.1, by dir_ok; exact h2.1⟩, ldOp_ok _ _ hs⟩, ldV_ok (c := c.toFCtx) _ _⟩,
        cmpCore_ok _⟩, by dir_ok, by dir_ok⟩
    · simp only [SCtx.term, CodeOk_append]
      exact ⟨h1.2, h2.2⟩

/-- The `cmpxchg` loop: its instructions, and its two labels, which its
`lea`s refer to. -/
theorem loopCore_ok (op : Mx.LockOp) (w : Bits) {lr le : String} (hr : R lr) (he : R le) :
    CodeOk R (loopCore op w lr le) := by
  cases op <;> cases w <;>
    simp [loopCore, X86Asm.Atomic.loopOp, X86Asm.Atomic.aluOp, X86Asm.Atomic.movRR,
      X86Asm.Atomic.loadIns, X86Asm.Atomic.cmpxchgIns, atomOp, kw, CodeOk_cons, CodeOk_append, CodeOk_nil, DirOk,
      X86Asm.Atomic.ins, X86Asm.Atomic.reg, X86Asm.Block.Addr.op, X86Asm.Block.Addr.at, atomAt] <;> dir_ok <;>
    exact ⟨hr, he⟩

end builders

/-- The code of a block's instruction at a position: `SCtx.instr`'s,
with a volatile access's label before its access instruction. -/
theorem instrAt_ok {R : String → Prop} {c : SCtx} {l : IR.Label} {j : Nat} {i : Mx.Instr}
    (hs : ∀ g ∈ instrSyms i, R (symLabel c.o g))
    (ha : ∀ g, hasAlias c.o g = true → g ∈ c.fns → R (aliasLabel c.o (c.fns.idxOf g)))
    (hL : ∀ x, (.label x : Directive) ∈ c.instrAt l j i → R x) :
    CodeOk R (c.instrAt l j i) := by
  have hI := instr_ok (c := c) (i := i) hs ha
  cases i
  case aloop op w d a s =>
    simp only [instrSyms] at hs
    have hr : R (loopLabel c.o c.fi l j) := hL _ (by simp [SCtx.instrAt, loopCore])
    have he : R (loopEndLabel c.o c.fi l j) := hL _ (by simp [SCtx.instrAt, loopCore])
    simp only [SCtx.instrAt, CodeOk_append]
    exact ⟨⟨⟨⟨(ldV_ok (c := c.toFCtx) _ _).codeOk, (addr_ok (c := c) (a := a) hs).codeOk⟩, loopCore_ok op w hr he⟩,
      (zext_ok _ _).codeOk⟩, (stV_ok (c := c.toFCtx) _ _).codeOk⟩
  case vload w d a =>
    simp only [SCtx.instrAt, CodeOk_append, CodeOk_cons]
    exact ⟨⟨⟨(addr_ok (c := c) (a := a) (by simpa [instrSyms] using hs)).codeOk, trivial,
      (loadAt_ok _ _).codeOk⟩, (zext_ok _ _).codeOk⟩, (stV_ok (c := c.toFCtx) _ _).codeOk⟩
  case vstore w a o =>
    simp only [instrSyms, List.mem_append] at hs
    simp only [SCtx.instrAt, CodeOk_append, CodeOk_cons]
    exact ⟨⟨(ldOp_ok (c := c) (o := o) _ _ (fun g hg => hs g (.inr hg))).codeOk,
      (addr_ok (c := c) (a := a) (fun g hg => hs g (.inl hg))).codeOk⟩, trivial, (storeAt_ok _).codeOk⟩
  all_goals exact hI.codeOk

theorem bodyFrom_ok {R : String → Prop} {c : SCtx} {l : IR.Label}
    (ha : ∀ g, hasAlias c.o g = true → g ∈ c.fns → R (aliasLabel c.o (c.fns.idxOf g))) :
    ∀ (j : Nat) (is : List Mx.Instr), (∀ i ∈ is, ∀ g ∈ instrSyms i, R (symLabel c.o g)) →
      (∀ x, (.label x : Directive) ∈ c.bodyFrom l j is → R x) → CodeOk R (c.bodyFrom l j is)
  | _, [], _, _ => CodeOk_nil
  | j, i :: is, hs, hL => by
    simp only [SCtx.bodyFrom_cons, CodeOk_append]
    rw [SCtx.bodyFrom_cons] at hL
    exact ⟨instrAt_ok (hs i (.head _)) ha (fun x hx => hL x (List.mem_append_left _ hx)),
      bodyFrom_ok ha (j + 1) is (fun i' hi' => hs i' (.tail _ hi')) (fun x hx => hL x (List.mem_append_right _ hx))⟩

/-! ## A function's code -/

/-- The context `emitFunc` emits a function in. -/
abbrev emitCtx (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) : SCtx :=
  SCtx.ofFunc o fns fi f a

/-- The blocks of a function and their trampolines, the trampolines of
the block at position `k` numbered from `n + 2 k`. -/
def blocksOf (c : SCtx) : Nat → List (IR.Label × Mx.Block) → Code × Code
  | _, [] => ([], [])
  | n, (l, b) :: bs =>
    ([.label (blockLabel c.o c.fi l)] ++ c.bodyFrom l 0 b.body ++ (c.term n b.term).1 ++ (blocksOf c (n + 2) bs).1,
      (c.term n b.term).2 ++ (blocksOf c (n + 2) bs).2)

theorem foldl_blocks (c : SCtx) (F : Code × Code × Nat → IR.Label × Mx.Block → Code × Code × Nat)
    (hF : ∀ x y n l b, F (x, y, n) (l, b) =
      (x ++ [.label (blockLabel c.o c.fi l)] ++ c.bodyFrom l 0 b.body ++ (c.term n b.term).1,
        y ++ (c.term n b.term).2, n + 2)) :
    ∀ (bs : List (IR.Label × Mx.Block)) (x y : Code) (n : Nat),
    bs.foldl F (x, y, n) = (x ++ (blocksOf c n bs).1, y ++ (blocksOf c n bs).2, n + 2 * bs.length)
  | [], x, y, n => by simp [blocksOf]
  | (l, b) :: bs, x, y, n => by
    rw [List.foldl_cons, hF, foldl_blocks c F hF bs]
    simp only [blocksOf, List.append_assoc, List.length_cons, Prod.mk.injEq, true_and]
    omega

theorem emitFunc_eq_text (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) :
    emitFunc o fns fi f a = entryLabels o fi f ++ prologue (emitCtx o fns fi f a).toFCtx f.params f.pflt ++
      jumpTo (blockLabel o fi f.entry) ++ (blocksOf (emitCtx o fns fi f a) 0 f.blocks).1 ++
      (blocksOf (emitCtx o fns fi f a) 0 f.blocks).2 ++ [.label (endLabel o fi)] := by
  unfold emitFunc entryLabels
  dsimp only
  rw [foldl_blocks (emitCtx o fns fi f a) _ (fun _ _ _ _ _ => rfl)]
  simp only [List.nil_append, List.append_assoc]

theorem blocksOf_ok {R : String → Prop} {c : SCtx} :
    ∀ (n : Nat) (bs : List (IR.Label × Mx.Block)),
    (∀ lb ∈ bs, ∀ i ∈ lb.2.body, ∀ g ∈ instrSyms i, R (symLabel c.o g)) →
    (∀ g, hasAlias c.o g = true → g ∈ c.fns → R (aliasLabel c.o (c.fns.idxOf g))) →
    (∀ lb ∈ bs, ∀ g ∈ termSyms lb.2.term, R (symLabel c.o g)) →
    (∀ lb ∈ bs, ∀ e ∈ lb.2.term.edges, R (blockLabel c.o c.fi e.target)) →
    (∀ l, (.label l : Directive) ∈ (blocksOf c n bs).2 → R l) →
    (∀ l, (.label l : Directive) ∈ (blocksOf c n bs).1 → R l) →
    CodeOk R (blocksOf c n bs).1 ∧ CodeOk R (blocksOf c n bs).2
  | _, [], _, _, _, _, _, _ => ⟨CodeOk_nil, CodeOk_nil⟩
  | n, (l, b) :: bs, hi, ha, hs, he, ht, hb => by
    have ih := blocksOf_ok (c := c) (n + 2) bs (fun lb hm => hi lb (.tail _ hm)) ha (fun lb hm => hs lb (.tail _ hm))
      (fun lb hm => he lb (.tail _ hm)) (fun l hl => ht l (by simp only [blocksOf, List.mem_append]; exact .inr hl))
      (fun l hl => hb l (by simp only [blocksOf, List.mem_append]; exact .inr hl))
    have ht' := term_ok (R := R) (c := c) n (t := b.term) (hs _ (.head _)) (he _ (.head _))
      (fun k hk => ht _ (by simp only [blocksOf, List.mem_append]; exact .inl hk))
    simp only [blocksOf, CodeOk_append, CodeOk_cons, CodeOk_nil, and_true]
    refine ⟨⟨⟨⟨trivial, ?_⟩, ht'.1.codeOk⟩, ih.1⟩, ht'.2, ih.2⟩
    exact bodyFrom_ok ha 0 b.body (hi _ (.head _))
      (fun x hx => hb x (by
        simp only [blocksOf]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))))

/-- The names a function's code may refer to: labels it defines, the
labels of the unit's symbols, and the aliases of the unit's functions. -/
def FuncRef (o : Opts) (m : Mx.Unit) (code : Code) (l : String) : Prop :=
  (.label l : Directive) ∈ code ∨ (∃ g ∈ unitRefs o m, l = symLabel o g) ∨
    ∃ p ∈ m.funcs.zipIdx, hasAlias o p.1.name = true ∧ l = aliasLabel o p.2

/-- The index of a name in `funcNames` is that of an entry of
`m.funcs.zipIdx` with that name. -/
theorem alias_of_mem {m : Mx.Unit} {g : SymRef} (h : g ∈ funcNames m) :
    ∃ f, (f, (funcNames m).idxOf g) ∈ m.funcs.zipIdx ∧ f.name = g := by
  obtain ⟨f, hf, hn⟩ := funcNames_idxOf h
  exact ⟨f, by rw [List.mem_zipIdx_iff_getElem?]; simpa using hf, hn⟩

theorem entryLabels_ok {R : String → Prop} (o : Opts) (fi : Nat) (f : Mx.Func) : CodeOk R (entryLabels o fi f) := by
  unfold entryLabels aliasCode; split <;> simp only [CodeOk_append, CodeOk_cons, CodeOk_nil, and_true] <;>
    first | exact ⟨trivial, trivial⟩ | trivial

theorem mem_blocksOf_label {c : SCtx} : ∀ {n : Nat} {bs : List (IR.Label × Mx.Block)} {l : IR.Label},
    l ∈ bs.map (·.1) → (.label (blockLabel c.o c.fi l) : Directive) ∈ (blocksOf c n bs).1
  | _, [], _, h => by cases h
  | n, (l', b) :: bs, l, h => by
    simp only [List.map_cons, List.mem_cons] at h
    simp only [blocksOf, List.mem_append, List.mem_cons]
    rcases h with rfl | h
    · exact .inl (.inl (.inl (.inl rfl)))
    · exact .inr (mem_blocksOf_label h)

theorem block_target {f : Mx.Func} {e : Mx.Edge} (h : f.edgeOk e = true) : e.target ∈ f.blocks.map (·.1) := by
  unfold Mx.Func.edgeOk Mx.Func.block at h
  cases hf : f.blocks.find? (·.1 == e.target) with
  | none => rw [hf] at h; cases h
  | some lb =>
    have hm := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    simp only [beq_iff_eq] at he
    exact List.mem_map.mpr ⟨lb, hm, he⟩

theorem block_entry {f : Mx.Func} (h : f.Ok) : f.entry ∈ f.blocks.map (·.1) := by
  obtain ⟨b, hb, -⟩ := h.entry
  unfold Mx.Func.block at hb
  cases hf : f.blocks.find? (·.1 == f.entry) with
  | none => rw [hf] at hb; cases hb
  | some lb =>
    have hm := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    simp only [beq_iff_eq] at he
    exact List.mem_map.mpr ⟨lb, hm, he⟩

/-- **The code of a function**: every directive is an instruction the
checker accepts or a label, and every name it refers to is a label of
the function, the label of one of the unit's symbols or the alias of one
of the unit's functions. -/
theorem emitFunc_ok {o : Opts} {m : Mx.Unit} {fi : Nat} {f : Mx.Func} {a : Assignment}
    (hf : f ∈ m.funcs) (hok : f.Ok) (hn : NamesOk o m) :
    CodeOk (FuncRef o m (emitFunc o (funcNames m) fi f a)) (emitFunc o (funcNames m) fi f a) := by
  generalize hRd : FuncRef o m (emitFunc o (funcNames m) fi f a) = R
  have hR : ∀ l, (.label l : Directive) ∈ emitFunc o (funcNames m) fi f a → R l :=
    fun l hl => hRd ▸ .inl hl
  have hsym : ∀ g ∈ unitRefs o m, R (symLabel o g) := fun g hg => hRd ▸ .inr (.inl ⟨g, hg, rfl⟩)
  have hal : ∀ g, hasAlias o g = true → g ∈ funcNames m → R (aliasLabel o ((funcNames m).idxOf g)) := by
    intro g hg hm
    obtain ⟨f', hp, rfl⟩ := alias_of_mem hm
    exact hRd ▸ .inr (.inr ⟨_, hp, hg, rfl⟩)
  have hblk : ∀ l ∈ f.blocks.map (·.1), R (blockLabel o fi l) := by
    intro l hl
    apply hR
    rw [emitFunc_eq_text]
    simp only [List.mem_append]
    exact .inl (.inl (.inr (mem_blocksOf_label (c := emitCtx o (funcNames m) fi f a) (n := 0) hl)))
  have hb := blocksOf_ok (R := R) (c := emitCtx o (funcNames m) fi f a) 0 f.blocks
    (fun lb hlb i hi g hg => hsym g ((hn.refs f hf lb hlb).1 i hi g hg)) hal
    (fun lb hlb g hg => hsym g ((hn.refs f hf lb hlb).2 g hg))
    (fun lb hlb e he => hblk _ (block_target (hok.edges lb hlb e he)))
    (fun l hl => hR l (by rw [emitFunc_eq_text]; simp only [List.mem_append]; exact .inl (.inr hl)))
    (fun l hl => hR l (by rw [emitFunc_eq_text]; simp only [List.mem_append]; exact .inl (.inl (.inr hl))))
  rw [emitFunc_eq_text]
  simp only [CodeOk_append, CodeOk_cons, CodeOk_nil, and_true]
  exact ⟨⟨⟨⟨⟨entryLabels_ok o fi f, (prologue_ok (c := (emitCtx o (funcNames m) fi f a).toFCtx) _ _).codeOk⟩,
    (jumpTo_ok (hblk _ (block_entry hok))).codeOk⟩, hb.1⟩, hb.2⟩, trivial⟩

/-! ## Label strings -/

theorem toString_str (s : String) : toString s = s := rfl
theorem lv_toList : ".Lv".toList = ['.', 'L', 'v'] := by decide
theorem us_toList : "_".toList = ['_'] := by decide
theorem ust_toList : "_t".toList = ['_', 't'] := by decide
theorem uend_toList : "_end".toList = ['_', 'e', 'n', 'd'] := by decide
theorem ua_toList : "_a".toList = ['_', 'a'] := by decide
theorem vcc_toList : "__vcc_".toList = ['_', '_', 'v', 'c', 'c', '_'] := by decide
theorem dot_toList : ".".toList = ['.'] := by decide

/-- The decimal digits of `n`. -/
abbrev D (n : Nat) : List Char := Nat.toDigits 10 n

theorem blockLabel_toList (o : Opts) (fi l : Nat) : (blockLabel o fi l).toList =
    ['.', 'L', 'v'] ++ (encTag o.unitTag).toList ++ '_' :: D fi ++ '_' :: D l := by
  simp [blockLabel, String.toList_append, Nat.toString_eq_repr, Nat.toList_repr, toString_str, lv_toList, us_toList]

theorem trampLabel_toList (o : Opts) (fi n : Nat) : (trampLabel o fi n).toList =
    ['.', 'L', 'v'] ++ (encTag o.unitTag).toList ++ '_' :: D fi ++ '_' :: 't' :: D n := by
  simp [trampLabel, String.toList_append, Nat.toString_eq_repr, Nat.toList_repr, toString_str, lv_toList, us_toList,
    ust_toList]

theorem aliasLabel_toList (o : Opts) (fi : Nat) : (aliasLabel o fi).toList =
    ['.', 'L', 'v'] ++ (encTag o.unitTag).toList ++ '_' :: D fi ++ '_' :: ['a'] := by
  simp [aliasLabel, String.toList_append, Nat.toString_eq_repr, Nat.toList_repr, toString_str, lv_toList, us_toList,
    ua_toList]

theorem endLabel_toList (o : Opts) (fi : Nat) : (endLabel o fi).toList =
    ['.', 'L', 'v'] ++ (encTag o.unitTag).toList ++ '_' :: D fi ++ '_' :: ['e', 'n', 'd'] := by
  simp [endLabel, String.toList_append, Nat.toString_eq_repr, Nat.toList_repr, toString_str, lv_toList, us_toList,
    uend_toList]

theorem uv_toList : "_v".toList = ['_', 'v'] := by decide
theorem v_toList : "v".toList = ['v'] := by decide
theorem ur_toList : "_r".toList = ['_', 'r'] := by decide
theorem ud_toList : "_d".toList = ['_', 'd'] := by decide

theorem volLabel_toList (o : Opts) (fi l j : Nat) : (volLabel o fi l j).toList =
    ['.', 'L', 'v'] ++ (encTag o.unitTag).toList ++ '_' :: D fi ++ '_' :: 'v' :: (D l ++ 'v' :: D j) := by
  simp [volLabel, String.toList_append, Nat.toString_eq_repr, Nat.toList_repr, toString_str, lv_toList, us_toList,
    uv_toList, v_toList]

theorem loopLabel_toList (o : Opts) (fi l j : Nat) : (loopLabel o fi l j).toList =
    ['.', 'L', 'v'] ++ (encTag o.unitTag).toList ++ '_' :: D fi ++ '_' :: 'r' :: (D l ++ 'v' :: D j) := by
  simp [loopLabel, String.toList_append, Nat.toString_eq_repr, Nat.toList_repr, toString_str, lv_toList, us_toList,
    ur_toList, v_toList]

theorem loopEndLabel_toList (o : Opts) (fi l j : Nat) : (loopEndLabel o fi l j).toList =
    ['.', 'L', 'v'] ++ (encTag o.unitTag).toList ++ '_' :: D fi ++ '_' :: 'd' :: (D l ++ 'v' :: D j) := by
  simp [loopEndLabel, String.toList_append, Nat.toString_eq_repr, Nat.toList_repr, toString_str, lv_toList,
    us_toList, ud_toList, v_toList]

theorem startLabel_toList (o : Opts) (k : Target.Link.SecKind) : (startLabel o k).toList =
    ['_', '_', 'v', 'c', 'c', '_'] ++ (secTag k).toList ++ ['.', 'L', 'v'] ++ (encTag o.unitTag).toList := by
  simp [startLabel, String.toList_append, toString_str, vcc_toList, lv_toList]

theorem symLabel_toList (o : Opts) (g : SymRef) : (symLabel o g).toList =
    if g.internal then o.unitTag.toList ++ '.' :: g.name.toList else g.name.toList := by
  unfold symLabel; split <;> simp [String.toList_append, dot_toList]

/-- The labels local to a function. -/
inductive LocalLbl where
  | alias (fi : Nat)
  | blk (fi l : Nat)
  | tramp (fi n : Nat)
  | fin (fi : Nat)
  | vol (fi l j : Nat)
  | loop (fi l j : Nat)
  | loopEnd (fi l j : Nat)
  deriving DecidableEq

def LocalLbl.fi : LocalLbl → Nat
  | .alias fi | .blk fi _ | .tramp fi _ | .fin fi | .vol fi _ _ | .loop fi _ _ | .loopEnd fi _ _ => fi

def LocalLbl.tail : LocalLbl → List Char
  | .alias _ => ['a']
  | .blk _ l => D l
  | .tramp _ n => 't' :: D n
  | .fin _ => ['e', 'n', 'd']
  | .vol _ l j => 'v' :: (D l ++ 'v' :: D j)
  | .loop _ l j => 'r' :: (D l ++ 'v' :: D j)
  | .loopEnd _ l j => 'd' :: (D l ++ 'v' :: D j)

def LocalLbl.str (o : Opts) : LocalLbl → String
  | .alias fi => aliasLabel o fi
  | .blk fi l => blockLabel o fi l
  | .tramp fi n => trampLabel o fi n
  | .fin fi => endLabel o fi
  | .vol fi l j => volLabel o fi l j
  | .loop fi l j => loopLabel o fi l j
  | .loopEnd fi l j => loopEndLabel o fi l j

theorem LocalLbl.str_toList (o : Opts) (x : LocalLbl) :
    (x.str o).toList = ['.', 'L', 'v'] ++ (encTag o.unitTag).toList ++ '_' :: D x.fi ++ '_' :: x.tail := by
  cases x <;> simp only [LocalLbl.str, LocalLbl.fi, LocalLbl.tail, aliasLabel_toList, blockLabel_toList,
    trampLabel_toList, endLabel_toList, volLabel_toList, loopLabel_toList, loopEndLabel_toList]

theorem split_us : ∀ {a b x y : List Char}, '_' ∉ a → '_' ∉ b → a ++ '_' :: x = b ++ '_' :: y → a = b ∧ x = y
  | [], [], _, _, _, _, h => by simpa using h
  | [], c :: b, _, _, _, hb, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hb
  | c :: a, [], _, _, ha, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) ha
  | c :: a, d :: b, _, _, ha, hb, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have := split_us (fun hm => ha (.tail _ hm)) (fun hm => hb (.tail _ hm)) h
    exact ⟨by rw [this.1], this.2⟩

theorem D_inj {a b : Nat} (h : D a = D b) : a = b := by
  have ha := Nat.ofDigitChars_ten_toDigits (n := a)
  have hb := Nat.ofDigitChars_ten_toDigits (n := b)
  have h' : Nat.toDigits 10 a = Nat.toDigits 10 b := h
  rw [h'] at ha
  exact ha.symm.trans hb

theorem D_head (n : Nat) : ∃ c cs, D n = c :: cs ∧ c.isDigit = true := by
  cases h : D n with
  | nil => exact absurd h Nat.toDigits_ne_nil
  | cons c cs => exact ⟨c, cs, rfl, Nat.isDigit_of_mem_toDigits (by decide) (by decide) (h ▸ List.mem_cons_self)⟩

theorem D_ne_letter (n : Nat) {c : Char} (hc : c.isDigit = false) (cs : List Char) : D n ≠ c :: cs := by
  obtain ⟨c', cs', h, hd⟩ := D_head n
  rw [h]; intro he; simp only [List.cons.injEq] at he; rw [he.1] at hd; rw [hd] at hc; cases hc

theorem v_not_in_D {n : Nat} : 'v' ∉ D n := fun h => by
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  revert this; decide

theorem split_v : ∀ {a b x y : List Char}, 'v' ∉ a → 'v' ∉ b → a ++ 'v' :: x = b ++ 'v' :: y → a = b ∧ x = y
  | [], [], _, _, _, _, h => by simpa using h
  | [], c :: b, _, _, _, hb, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hb
  | c :: a, [], _, _, ha, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) ha
  | c :: a, d :: b, _, _, ha, hb, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have := split_v (fun hm => ha (.tail _ hm)) (fun hm => hb (.tail _ hm)) h
    exact ⟨by rw [this.1], this.2⟩

theorem LocalLbl.str_toList' (o : Opts) (x : LocalLbl) :
    (x.str o).toList = (['.', 'L', 'v'] ++ (encTag o.unitTag).toList ++ ['_']) ++ (D x.fi ++ '_' :: x.tail) := by
  rw [LocalLbl.str_toList]; simp

theorem LocalLbl.str_inj (o : Opts) {x y : LocalLbl} (h : x.str o = y.str o) : x = y := by
  have h' := congrArg String.toList h
  rw [LocalLbl.str_toList', LocalLbl.str_toList'] at h'
  have h3 := List.append_cancel_left h'
  obtain ⟨hfi, ht⟩ := split_us Nat.underscore_not_in_toDigits Nat.underscore_not_in_toDigits h3
  have hfi' := D_inj hfi
  cases x <;> cases y <;> simp only [LocalLbl.fi, LocalLbl.tail] at hfi' ht ⊢ <;> subst hfi'
  all_goals first
    | (have := D_inj ht; subst this; rfl)
    | (simp only [List.cons.injEq, true_and] at ht; have := D_inj ht; subst this; rfl)
    | rfl
    | exact absurd ht (D_ne_letter _ (by decide) _)
    | exact absurd ht.symm (D_ne_letter _ (by decide) _)
    | (simp only [List.cons.injEq] at ht; exact absurd ht.1 (by decide))
    | (simp only [List.cons.injEq, true_and] at ht
       obtain ⟨h1, h2⟩ := split_v v_not_in_D v_not_in_D ht
       have := D_inj h1; have := D_inj h2; subst_vars; rfl)

/-! ## Plain names -/

section plain
open VerifiedAsm.Names

theorem char_eq_iff (a b : Char) : a = b ↔ a.toNat = b.toNat :=
  ⟨fun h => h ▸ rfl, fun h => Char.ext (UInt32.toNat_inj.mp h)⟩

theorem plainChar_ok {c : Char} (h : isPlainChar c = true) : (!isControl c && c != '@') = true := by
  simp only [isPlainChar, isAsciiAlpha, isAsciiDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Char.le_def, UInt32.le_iff_toNat_le, char_eq_iff] at h
  simp only [isControl, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
    bne_iff_ne, ne_eq, beq_eq_false_iff_ne, char_eq_iff]
  simp at h ⊢
  omega

theorem plainTail_ok {c : Char} (h : (isPlainChar c || c == '$') = true) : (!isControl c && c != '@') = true := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact plainChar_ok h
  · rw [beq_iff_eq] at h; subst h; decide

theorem alnum_plain {c : Char} (h : c.isAlphanum = true) : isPlainChar c = true := by
  simp only [Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [isPlainChar, isAsciiAlpha, isAsciiDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Char.le_def, UInt32.le_iff_toNat_le, beq_iff_eq, char_eq_iff]
  simp [UInt32.le_iff_toNat_le] at h ⊢
  omega

theorem digit_plain {c : Char} (h : c.isDigit = true) : isPlainChar c = true :=
  alnum_plain (by simp [Char.isAlphanum, h])

theorem hex_plain : ∀ d, d < 16 → isPlainChar (Nat.digitChar d) = true := by decide

theorem toDigitsCore16_plain {c : Char} (fuel : Nat) : ∀ {n : Nat} {cs : List Char},
    (∀ x ∈ cs, isPlainChar x = true) → c ∈ Nat.toDigitsCore 16 fuel n cs → isPlainChar c = true := by
  induction fuel with
  | zero => intro n cs hc h; exact hc _ h
  | succ fuel ih =>
    intro n cs hc h
    simp only [Nat.toDigitsCore] at h
    have hd := hex_plain (n % 16) (Nat.mod_lt _ (by decide))
    split at h
    · cases h with
      | head => exact hd
      | tail _ hm => exact hc _ hm
    · refine ih (fun x hx => ?_) h
      cases hx with
      | head => exact hd
      | tail _ hm => exact hc _ hm

theorem toDigits16_plain {c : Char} {n : Nat} (h : c ∈ Nat.toDigits 16 n) : isPlainChar c = true :=
  toDigitsCore16_plain _ (fun _ h => by cases h) h

theorem D_plain {c : Char} {n : Nat} (h : c ∈ D n) : isPlainChar c = true :=
  digit_plain (Nat.isDigit_of_mem_toDigits (by decide) (by decide) h)

theorem encTag_plain {t : String} {c : Char} (h : c ∈ (encTag t).toList) : isPlainChar c = true := by
  simp only [encTag, String.toList_join, List.mem_flatMap, List.mem_map] at h
  obtain ⟨_, ⟨d, -, rfl⟩, hc⟩ := h
  unfold encChar at hc
  split at hc
  · next ha => simp [Char.toString] at hc
               subst hc; exact alnum_plain ha
  · simp only [String.toList_append, String.toList_ofList, us_toList, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | hc) | rfl
    · decide
    · exact toDigits16_plain hc
    · decide

/-- A character a plain name may continue with: a plain character, or `$`
(plain after the first character since lean-verified-asm 5982692). -/
abbrev PlainTail (x : Char) : Prop := (isPlainChar x || x == '$') = true

theorem plainTail_of {x : Char} (h : isPlainChar x = true) : PlainTail x := by
  simp [PlainTail, h]

theorem isPlain_of {s : String} {c : Char} {cs : List Char} (h : s.toList = c :: cs)
    (hc : (isAsciiAlpha c || c == '_' || (c == '.' && cs.head? == some 'L')) = true)
    (hcs : ∀ x ∈ cs, PlainTail x) : isPlain s = true := by
  unfold isPlain; rw [h]; simp only [hc, Bool.true_and]; exact List.all_eq_true.mpr hcs

theorem isPlain_iff {s : String} : isPlain s = true ↔ ∃ c cs, s.toList = c :: cs ∧
    (isAsciiAlpha c || c == '_' || (c == '.' && cs.head? == some 'L')) = true ∧ ∀ x ∈ cs, PlainTail x := by
  unfold isPlain
  cases h : s.toList with
  | nil => simp
  | cons c cs =>
    simp only [List.all_eq_true, Bool.and_eq_true, List.cons.injEq]
    exact ⟨fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨h1, h2⟩, h3⟩ => h1 ▸ h2 ▸ h3⟩

theorem plain_chars {s : String} (h : isPlain s = true) : ∀ x ∈ s.toList, PlainTail x := by
  obtain ⟨c, cs, hs, hc, hcs⟩ := isPlain_iff.mp h
  rw [hs]; intro x hx
  cases hx with
  | head =>
    simp only [isAsciiAlpha, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    refine plainTail_of ?_
    simp only [isPlainChar, isAsciiAlpha, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    rcases hc with (h | h) | h
    · exact .inl (.inl (.inl h))
    · exact .inl (.inr h)
    · exact .inr h.1
  | tail _ hm => exact hcs x hm

theorem validName_of_plain {s : String} (h : isPlain s = true) : validName s = true := by
  obtain ⟨c, cs, hs, -, -⟩ := isPlain_iff.mp h
  have hne : s.isEmpty = false := by
    cases he : s.isEmpty
    · rfl
    · rw [String.isEmpty_iff] at he; subst he; simp at hs
  unfold validName
  rw [hne]
  simp only [Bool.not_false, Bool.true_and]
  exact List.all_eq_true.mpr fun x hx => plainTail_ok (plain_chars h x hx)

theorem LocalLbl.plain (o : Opts) (x : LocalLbl) : isPlain (x.str o) = true := by
  have h : (x.str o).toList = '.' :: ('L' :: 'v' :: ((encTag o.unitTag).toList ++ '_' :: (D x.fi ++ '_' :: x.tail))) := by
    rw [LocalLbl.str_toList]; simp
  refine isPlain_of h (by simp [isAsciiAlpha]) ?_
  simp only [List.forall_mem_cons, List.forall_mem_append]
  refine ⟨by decide, by decide, fun _ hc => plainTail_of (encTag_plain hc), by decide,
    fun _ hc => plainTail_of (D_plain hc), by decide, ?_⟩
  cases x <;> simp only [LocalLbl.tail, List.forall_mem_cons, List.forall_mem_append] <;>
    first
    | exact fun _ hc => plainTail_of (D_plain hc)
    | exact ⟨by decide, fun _ hc => plainTail_of (D_plain hc)⟩
    | exact ⟨by decide, fun _ hc => plainTail_of (D_plain hc), by decide, fun _ hc => plainTail_of (D_plain hc)⟩
    | decide

end plain

/-! ## Symbol labels -/

section syms
open VerifiedAsm.Names

theorem startsWith_iff {s p : String} : s.startsWith p = true ↔ p.toList <+: s.toList :=
  String.startsWith_string_iff

theorem vcc_tl : "__vcc_".toList = ['_', '_', 'v', 'c', 'c', '_'] := by decide
theorem dotL_tl : ".L".toList = ['.', 'L'] := by decide

/-- The facts about a label of one of the unit's symbols that the checker's
tables need. -/
structure SymFacts (s : String) : Prop where
  plain : isPlain s = true
  notReserved : s ∉ VerifiedAsm.Check.reservedNames
  head : ∃ c cs, s.toList = c :: cs ∧ c ≠ '.'
  notVcc : ¬ ['_', '_', 'v', 'c', 'c', '_'] <+: s.toList

theorem prefix_of_append_dot : ∀ {p t r : List Char}, '.' ∉ p → p <+: t ++ '.' :: r → p <+: t
  | [], _, _, _, _ => List.nil_prefix
  | c :: p, [], r, hp, h => by
    obtain ⟨u, hu⟩ := h
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at hu
    exact absurd (hu.1 ▸ List.mem_cons_self) hp
  | c :: p, d :: t, r, hp, h => by
    obtain ⟨u, hu⟩ := h
    simp only [List.cons_append, List.cons.injEq] at hu
    obtain ⟨rfl, hu⟩ := hu
    have := prefix_of_append_dot (fun hm => hp (.tail _ hm)) ⟨u, hu⟩
    exact List.cons_prefix_cons.mpr ⟨rfl, this⟩

/-- What `NamesOk.tag` asks of the unit's tag. -/
def TagOk (t : String) : Prop :=
  isPlain t = true ∧ (t.front.isAlpha ∨ t.front = '_') ∧ ¬ t.startsWith "__vcc_"

/-- What `NamesOk.plain` asks of a symbol's name. -/
def NameOk (s : String) : Prop :=
  isPlain s = true ∧ s ∉ VerifiedAsm.Check.reservedNames ∧ ¬ s.startsWith ".L" ∧ ¬ s.startsWith "__vcc_" ∧
    '.' ∉ s.toList

/-- The label `tag.name` of an internal symbol whose name has plain
characters. -/
theorem symLabel_facts_int {o : Opts} (ht : TagOk o.unitTag) {g : SymRef} (hi : g.internal = true)
    (hcs : ∀ x ∈ g.name.toList, PlainTail x) : SymFacts (symLabel o g) := by
  obtain ⟨htp, hfront, htv⟩ := ht
  rw [startsWith_iff, vcc_tl] at htv
  unfold symLabel
  rw [if_pos hi]
  obtain ⟨t, ts, ht, htc, hts⟩ := isPlain_iff.mp htp
  have htl : (o.unitTag ++ "." ++ g.name).toList = t :: (ts ++ '.' :: g.name.toList) := by
    simp [String.toList_append, ht, dot_toList]
  have ht' : t ≠ '.' := by
    rw [String.front_eq, String.front?_eq, ht] at hfront
    simp only [List.head?_cons, Option.getD_some] at hfront
    rintro rfl
    rcases hfront with h | h
    · revert h; decide
    · exact absurd h (by decide)
  refine ⟨?_, ?_, ⟨t, _, htl, ht'⟩, ?_⟩
  · refine isPlain_of htl ?_ ?_
    · simp only [isAsciiAlpha, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at htc ⊢
      rcases htc with h | ⟨h, -⟩
      · exact .inl h
      · exact absurd h ht'
    · simp only [List.forall_mem_append, List.forall_mem_cons]
      exact ⟨hts, by decide, hcs⟩
  · intro h
    simp only [VerifiedAsm.Check.reservedNames, List.mem_cons, List.not_mem_nil, or_false] at h
    have := congrArg (fun x => '.' ∈ String.toList x) h
    simp [String.toList_append, dot_toList] at this
  · intro h
    have h1 : ['_', '_', 'v', 'c', 'c', '_'] <+: o.unitTag.toList := by
      rw [ht]
      rw [htl] at h
      exact prefix_of_append_dot (by decide) (by simpa using h)
    exact htv h1

theorem symLabel_facts' {o : Opts} (ht : TagOk o.unitTag) {g : SymRef} (hg : NameOk g.name) :
    SymFacts (symLabel o g) := by
  cases hi : g.internal
  case true => exact symLabel_facts_int ht hi (plain_chars hg.1)
  obtain ⟨hp, hr, hL, hv, hdot⟩ := hg
  rw [startsWith_iff, dotL_tl] at hL
  rw [startsWith_iff, vcc_tl] at hv
  obtain ⟨c, cs, hs, hc, hcs⟩ := isPlain_iff.mp hp
  have hc' : c ≠ '.' := by
    rintro rfl
    simp only [isAsciiAlpha, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with (h | h) | ⟨-, h⟩
    · revert h; decide
    · exact absurd h (by decide)
    · apply hL; rw [hs]
      cases cs with
      | nil => cases h
      | cons d ds => simp only [List.head?_cons, Option.some.injEq] at h; subst h; exact ⟨ds, rfl⟩
  unfold symLabel
  rw [if_neg (by simp [hi])]
  exact ⟨hp, hr, ⟨c, cs, hs, hc'⟩, hv⟩

/-- A digit is a plain character. -/
theorem plainTail_digit {x : Char} (h : x.isDigit = true) : PlainTail x := by
  apply plainTail_of
  simp only [isPlainChar, isAsciiDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact .inl (.inl (.inr h))

/-- The characters of a generated symbol's tail (`OwnedTail`) are plain. -/
theorem ownedTail_chars {r : List Char} (h : OwnedTail r) : ∀ x ∈ r, PlainTail x := by
  obtain ⟨w, c, cs, hr, -, -, hw, hd⟩ := h
  rw [hr]
  intro x hx
  simp only [List.mem_append, List.mem_cons] at hx
  rcases hx with hx | rfl | rfl | hx
  · exact plainTail_of (hw x hx)
  · exact plainTail_of (by decide)
  · exact plainTail_digit (hd _ List.mem_cons_self)
  · exact plainTail_digit (hd x (List.mem_cons_of_mem _ hx))

/-- The characters of a literal's name (`LitName`) are plain. -/
theorem litName_chars {s : String} (h : LitName s) : ∀ x ∈ s.toList, PlainTail x := by
  obtain ⟨r, hs, hr⟩ := h
  rw [hs]
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | hx
  · exact plainTail_of (by decide)
  · exact plainTail_of (by decide)
  · exact plainTail_of (by decide)
  · exact plainTail_of (by decide)
  · exact plainTail_of (by decide)
  · exact ownedTail_chars hr x hx

/-- No plain name starts with a digit. -/
theorem digit_not_start {c : Char} {cs : List Char} (h : c.isDigit = true) :
    (isAsciiAlpha c || c == '_' || (c == '.' && cs.head? == some 'L')) = false := by
  have hn : '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat := by
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, h.2⟩
  have e0 : '0'.toNat = 48 := rfl
  have e9 : '9'.toNat = 57 := rfl
  have ne : ∀ d : Char, d.toNat < 48 ∨ 57 < d.toNat → c ≠ d := by
    rintro d hd rfl; omega
  have ha : ¬ ('a' ≤ c) := fun hz => by
    have : 'a'.toNat ≤ c.toNat := hz
    have : 'a'.toNat = 97 := rfl
    omega
  have hA : ¬ ('A' ≤ c) := fun hz => by
    have : 'A'.toNat ≤ c.toNat := hz
    have : 'A'.toNat = 65 := rfl
    omega
  have hu := ne '_' (by decide)
  have hd := ne '.' (by decide)
  simp [isAsciiAlpha, ha, hA, hu, hd]

/-- The characters of a block-scope static's name (`StaticName`) are
plain. -/
theorem staticName_chars {s : String} (h : StaticName s) : ∀ x ∈ s.toList, PlainTail x := by
  obtain ⟨n, r, hs, -, -, hn, hr⟩ := h
  rw [hs]
  intro x hx
  simp only [List.mem_append, List.mem_cons] at hx
  rcases hx with hx | rfl | hx
  · exact plainTail_of (hn x hx)
  · exact plainTail_of (by decide)
  · exact ownedTail_chars hr x hx

/-- What `NamesOk.plain` asks of a symbol: a plain name, or an internal
literal's (`LitName`) or block-scope static's (`StaticName`). -/
def RefOk (g : SymRef) : Prop :=
  NameOk g.name ∨ (g.internal = true ∧ LitName g.name) ∨ (g.internal = true ∧ StaticName g.name)

theorem symLabel_facts'' {o : Opts} (ht : TagOk o.unitTag) {g : SymRef} (hg : RefOk g) :
    SymFacts (symLabel o g) := by
  rcases hg with hg | ⟨hi, hl⟩ | ⟨hi, hl⟩
  · exact symLabel_facts' ht hg
  · exact symLabel_facts_int ht hi (litName_chars hl)
  · exact symLabel_facts_int ht hi (staticName_chars hl)

theorem symLabel_facts {o : Opts} {m : Mx.Unit} (hn : NamesOk o m) {g : SymRef} (hg : g ∈ unitRefs o m) :
    SymFacts (symLabel o g) :=
  symLabel_facts'' hn.tag (hn.plain g hg)

end syms


/-! ## List facts -/

section lists

theorem nodup_map_on {α β : Type} {f : α → β} : ∀ {l : List α}, (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) →
    l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hf, hl => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on (fun x hx y hy => hf x (.tail _ hx) y (.tail _ hy)) hl.2⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    exact hl.1 (hf b (.tail _ hb) a (.head _) he ▸ hb)

theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) {l : List α} (hl : l.Nodup) :
    (l.map f).Nodup :=
  nodup_map_on (fun a _ b _ => hf a b) hl

theorem nodup_of_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map_of_mem hm), nodup_of_map h.2⟩

theorem map_inj_of_nodup {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, _, ha, _, _, _ => by cases ha
  | x :: l, h, a, ha, b, hb, he => by
    rw [List.map_cons, List.nodup_cons] at h
    cases ha with
    | head => cases hb with
      | head => rfl
      | tail _ hb => exact absurd (he ▸ List.mem_map_of_mem hb) h.1
    | tail _ ha => cases hb with
      | head => exact absurd (he.symm ▸ List.mem_map_of_mem ha) h.1
      | tail _ hb => exact map_inj_of_nodup h.2 a ha b hb he

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ (l : List α), l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: l => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_eraseDups _⟩
    rw [List.mem_eraseDups, List.mem_filter] at hm
    simp at hm
  termination_by l => l.length
  decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem sublist_flatMap {α β : Type} {F G : α → List β} : ∀ {l : List α}, (∀ x ∈ l, List.Sublist (F x) (G x)) →
    List.Sublist (l.flatMap F) (l.flatMap G)
  | [], _ => List.Sublist.slnil
  | x :: l, h => by
    simp only [List.flatMap_cons]
    exact (h x (.head _)).append (sublist_flatMap fun y hy => h y (.tail _ hy))

theorem flatMap_cons_perm {α β : Type} (a : α → β) (b : α → List β) : ∀ (l : List α),
    (l.flatMap fun x => a x :: b x).Perm (l.map a ++ l.flatMap b)
  | [] => .nil
  | x :: l => by
    simp only [List.flatMap_cons, List.map_cons, List.cons_append]
    refine .cons _ ?_
    exact ((flatMap_cons_perm a b l).append_left (b x)).trans (by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _)

theorem perm_flatMap_of {α β : Type} {F G : α → List β} : ∀ {l : List α}, (∀ x ∈ l, (F x).Perm (G x)) →
    (l.flatMap F).Perm (l.flatMap G)
  | [], _ => .nil
  | x :: l, h => by
    simp only [List.flatMap_cons]
    exact (h x (.head _)).append (perm_flatMap_of fun y hy => h y (.tail _ hy))

theorem flatMap_filter_of {α β : Type} (p : α → Bool) (F : α → List β) (h : ∀ x, p x = false → F x = []) :
    ∀ (l : List α), (l.filter p).flatMap F = l.flatMap F
  | [] => rfl
  | x :: l => by
    cases hp : p x
    · simp [hp, h x hp, flatMap_filter_of p F h l]
    · simp [hp, flatMap_filter_of p F h l]

theorem nodup_zipIdx_flatMap {α β : Type} (F : α → Nat → List β) (key : β → Nat) :
    ∀ (l : List α) (k : Nat), (∀ a ∈ l, ∀ i, (F a i).Nodup) → (∀ a ∈ l, ∀ i, ∀ x ∈ F a i, key x = i) →
      ((l.zipIdx k).flatMap (fun p => F p.1 p.2)).Nodup ∧
      ∀ x ∈ (l.zipIdx k).flatMap (fun p => F p.1 p.2), k ≤ key x
  | [], _, _, _ => ⟨List.nodup_nil, fun _ h => by cases h⟩
  | a :: l, k, hF, hk => by
    obtain ⟨ih1, ih2⟩ := nodup_zipIdx_flatMap F key l (k + 1) (fun b hb => hF b (.tail _ hb))
      (fun b hb => hk b (.tail _ hb))
    simp only [List.zipIdx_cons, List.flatMap_cons]
    refine ⟨List.nodup_append.mpr ⟨hF a (.head _) k, ih1, fun x hx y hy he => ?_⟩, fun x hx => ?_⟩
    · have := ih2 y hy; rw [← he, hk a (.head _) k x hx] at this; omega
    · rcases List.mem_append.mp hx with hx | hx
      · exact Nat.le_of_eq (hk a (.head _) k x hx).symm
      · exact Nat.le_of_succ_le (ih2 x hx)

theorem flatMap_congr' {α β : Type} {F G : α → List β} : ∀ {l : List α}, (∀ x ∈ l, F x = G x) →
    l.flatMap F = l.flatMap G
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.flatMap_cons, h x (.head _), flatMap_congr' fun y hy => h y (.tail _ hy)]

end lists

/-! ## The labels of emitted code -/

/-- The labels a piece of code defines, in order. -/
def labs (c : Code) : List String := c.filterMap fun | .label l => some l | _ => none

@[simp] theorem labs_nil : labs [] = [] := rfl
@[simp] theorem labs_append (a b : Code) : labs (a ++ b) = labs a ++ labs b := List.filterMap_append
@[simp] theorem labs_label (l : String) (c : Code) : labs (.label l :: c) = l :: labs c := rfl

theorem ICode.labs_nil {R : String → Prop} : ∀ {c : Code}, ICode R c → labs c = []
  | [], _ => rfl
  | d :: c, h => by
    rw [ICode_cons] at h
    cases d with
    | instr i => simp only [labs, List.filterMap_cons]; exact ICode.labs_nil h.2
    | _ => exact h.1.elim

theorem term_labs {c : SCtx} (n : Nat) (t : Mx.Term) :
    ∃ T : List Nat, List.Sublist T [n, n + 1] ∧ labs (c.term n t).2 = T.map (trampLabel c.o c.fi) := by
  cases t with
  | jmp e => exact ⟨[], List.nil_sublist _, rfl⟩
  | ret v => exact ⟨[], List.nil_sublist _, rfl⟩
  | trap => exact ⟨[], List.nil_sublist _, rfl⟩
  | br w cc a b tt ff =>
    have hE : ∀ e, labs (c.edge e) = [] := fun e => (edge_ok (R := fun _ => True) trivial).labs_nil
    simp only [SCtx.term, labs_append]
    cases tt.args.isEmpty <;> cases ff.args.isEmpty <;>
      simp only [ite_true, ite_false, Bool.false_eq_true, labs_label, hE, labs_nil, List.nil_append,
        List.append_nil, List.cons_append]
    · exact ⟨[n, n + 1], .refl _, rfl⟩
    · exact ⟨[n], (List.nil_sublist _).cons_cons _, rfl⟩
    · exact ⟨[n + 1], (List.Sublist.refl _).cons _, rfl⟩
    · exact ⟨[], List.nil_sublist _, rfl⟩

/-- A `cmpxchg` loop's labels: its retry and exit labels. -/
theorem loopCore_labs (op : Mx.LockOp) (w : Bits) (lr le : String) : labs (loopCore op w lr le) = [lr, le] := by
  cases op <;> cases w <;> rfl

/-- The labels of the code of a block's instruction at position `j`:
a volatile access's label (`volLabel`), a `cmpxchg` loop's retry and
exit labels (`loopLabel`, `loopEndLabel`), and none for any other instruction. -/
theorem instrAt_labs (c : SCtx) (l : IR.Label) (j : Nat) (i : Mx.Instr) :
    labs (c.instrAt l j i) =
      if i.isVol then [volLabel c.o c.fi l j]
      else if i.isLoop then [loopLabel c.o c.fi l j, loopEndLabel c.o c.fi l j] else [] := by
  have hT : ∀ {x : Code}, ICode (fun _ => True) x → labs x = [] := fun h => h.labs_nil
  have hI := instr_ok (R := fun _ => True) (c := c) (i := i) (fun _ _ => trivial) (fun _ _ _ => trivial)
  cases i
  case vload w d a =>
    simp [SCtx.instrAt, Mx.Instr.isVol, hT (addr_ok (c := c) (a := a) (fun _ _ => trivial)), hT (loadAt_ok _ _),
      hT (zext_ok _ _), hT (stV_ok (c := c.toFCtx) _ _)]
  case vstore w a o =>
    simp [SCtx.instrAt, Mx.Instr.isVol, hT (addr_ok (c := c) (a := a) (fun _ _ => trivial)),
      hT (ldOp_ok (c := c) (o := o) _ _ (fun _ _ => trivial)), hT (storeAt_ok _)]
  case aloop op w d a s =>
    simp [SCtx.instrAt, Mx.Instr.isVol, Mx.Instr.isLoop, hT (addr_ok (c := c) (a := a) (fun _ _ => trivial)),
      hT (ldV_ok (c := c.toFCtx) _ _), hT (zext_ok _ _), hT (stV_ok (c := c.toFCtx) _ _), loopCore_labs]
  all_goals exact hT hI

/-- The labels local to position `j` of block `l` of function `fi`: a
volatile access's and a `cmpxchg` loop's two. -/
def posLoc (fi l j : Nat) : List LocalLbl := [.vol fi l j, .loop fi l j, .loopEnd fi l j]

/-- The labels of a block's code from position `j`: the volatile
accesses' and the `cmpxchg` loops' labels, at some of its positions. -/
theorem bodyFrom_labs (c : SCtx) (l : IR.Label) : ∀ (j : Nat) (is : List Mx.Instr),
    ∃ B, List.Sublist B ((List.range' j is.length).flatMap (posLoc c.fi l)) ∧
      labs (c.bodyFrom l j is) = B.map (·.str c.o)
  | _, [] => ⟨[], List.nil_sublist _, rfl⟩
  | j, i :: is => by
    obtain ⟨B, hB, h⟩ := bodyFrom_labs c l (j + 1) is
    have hr : List.range' j (i :: is).length = j :: List.range' (j + 1) is.length := by
      simp [List.range'_succ]
    rw [hr, List.flatMap_cons]
    simp only [SCtx.bodyFrom_cons, labs_append, instrAt_labs, h, posLoc]
    cases i.isVol
    · cases i.isLoop
      · exact ⟨B, (((hB.cons _).cons _).cons _), by simp⟩
      · exact ⟨.loop c.fi l j :: .loopEnd c.fi l j :: B, (((hB.cons_cons _).cons_cons _).cons _),
          by simp [LocalLbl.str]⟩
    · exact ⟨.vol c.fi l j :: B, (((hB.cons _).cons _).cons_cons _), by simp [LocalLbl.str]⟩

/-- The labels local to block `lb` of function `fi`: its block label
and those of each of its positions (`posLoc`; those of its volatile
accesses and `cmpxchg` loops are defined). -/
def blockLoc (fi : Nat) (lb : IR.Label × Mx.Block) : List LocalLbl :=
  .blk fi lb.1 :: (List.range' 0 lb.2.body.length).flatMap (posLoc fi lb.1)

theorem blockLoc_lbl {fi : Nat} {lb : IR.Label × Mx.Block} {x : LocalLbl} (h : x ∈ blockLoc fi lb) :
    x = .blk fi lb.1 ∨ (∃ j, x = .vol fi lb.1 j) ∨ (∃ j, x = .loop fi lb.1 j) ∨ ∃ j, x = .loopEnd fi lb.1 j := by
  simp only [blockLoc, posLoc, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at h
  rcases h with rfl | ⟨j, -, rfl | rfl | rfl⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨j, rfl⟩)
  · exact .inr (.inr (.inl ⟨j, rfl⟩))
  · exact .inr (.inr (.inr ⟨j, rfl⟩))

theorem blocksLoc_nodup (fi : Nat) {bs : List (IR.Label × Mx.Block)} (h : (bs.map (·.1)).Nodup) :
    (bs.flatMap (blockLoc fi)).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun lb _ => ?_, ?_⟩
  · refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · simp [posLoc, List.mem_flatMap]
    · refine List.pairwise_flatMap.mpr ⟨fun j _ => by simp [posLoc], ?_⟩
      refine (List.nodup_range' ..).imp fun {a b} hab => ?_
      intro x hxa y hxb hxy
      subst hxy
      simp only [posLoc, List.mem_cons, List.not_mem_nil, or_false] at hxa hxb
      rcases hxa with rfl | rfl | rfl <;> rcases hxb with h' | h' | h' <;>
        simp only [LocalLbl.vol.injEq, LocalLbl.loop.injEq, LocalLbl.loopEnd.injEq, reduceCtorEq, true_and] at h' <;>
        exact hab h'
  · refine (List.pairwise_map.mp h).imp fun {a b} hab => ?_
    intro x hxa y hyb hxy
    subst hxy
    rcases blockLoc_lbl hxa with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases blockLoc_lbl hyb with h' | ⟨j', h'⟩ | ⟨j', h'⟩ | ⟨j', h'⟩ <;>
      simp only [LocalLbl.blk.injEq, LocalLbl.vol.injEq, LocalLbl.loop.injEq, LocalLbl.loopEnd.injEq,
        reduceCtorEq, true_and] at h' <;>
      first | exact hab h' | exact hab h'.1

theorem blocksOf_labs {c : SCtx} : ∀ (n : Nat) (bs : List (IR.Label × Mx.Block)),
    (∃ B : List LocalLbl, List.Sublist B (bs.flatMap (blockLoc c.fi)) ∧ labs (blocksOf c n bs).1 = B.map (·.str c.o)) ∧
    ∃ T : List Nat, List.Sublist T (List.range' n (2 * bs.length)) ∧ labs (blocksOf c n bs).2 = T.map (trampLabel c.o c.fi)
  | n, [] => ⟨⟨[], List.nil_sublist _, rfl⟩, [], List.nil_sublist _, rfl⟩
  | n, (l, b) :: bs => by
    obtain ⟨⟨B, hB, ih1⟩, T', hT', ih2⟩ := blocksOf_labs (c := c) (n + 2) bs
    obtain ⟨T, hT, hl⟩ := term_labs (c := c) n b.term
    obtain ⟨J, hJ, hb⟩ := bodyFrom_labs c l 0 b.body
    have h1 : labs (c.term n b.term).1 = [] :=
      (term_ok (R := fun _ => True) (c := c) n (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)).1.labs_nil
    refine ⟨⟨(.blk c.fi l :: J) ++ B, ?_, ?_⟩, T ++ T', ?_, ?_⟩
    · rw [List.flatMap_cons]
      exact (hJ.cons_cons _).append hB
    · simp only [blocksOf, labs_append, hb, h1, ih1, labs_label, List.map_cons, List.map_append,
        List.append_nil, List.cons_append, List.nil_append]
      rfl
    · have : List.range' n (2 * (bs.length + 1)) = [n, n + 1] ++ List.range' (n + 2) (2 * bs.length) := by
        rw [show 2 * (bs.length + 1) = 2 + 2 * bs.length by omega, ← List.range'_append]
        simp [List.range'_succ]
      simp only [List.length_cons]; rw [this]; exact hT.append hT'
    · simp only [blocksOf, labs_append, hl, ih2, List.map_append]

/-- Every label a function's code may define besides its symbol label. -/
def fullLoc (fi : Nat) (f : Mx.Func) : List LocalLbl :=
  [.alias fi] ++ f.blocks.flatMap (blockLoc fi) ++ (List.range' 0 (2 * f.blocks.length)).map (.tramp fi) ++
    [.fin fi]

/-- A function's code after its symbol label. -/
def funcRest (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) : Code :=
  prologue (emitCtx o fns fi f a).toFCtx f.params f.pflt ++ jumpTo (blockLabel o fi f.entry) ++
    (blocksOf (emitCtx o fns fi f a) 0 f.blocks).1 ++ (blocksOf (emitCtx o fns fi f a) 0 f.blocks).2 ++
    [.label (endLabel o fi)]

theorem emitFunc_split (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) :
    emitFunc o fns fi f a = aliasCode o fi f ++ .label (symLabel o f.name) :: funcRest o fns fi f a := by
  rw [emitFunc_eq_text]; simp [entryLabels, funcRest]

/-- The labels a function's code defines, its symbol label excluded. -/
def locLabs (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) : List String :=
  labs (aliasCode o fi f) ++ labs (funcRest o fns fi f a)

theorem labs_emitFunc (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) :
    labs (emitFunc o fns fi f a) = labs (aliasCode o fi f) ++ symLabel o f.name :: labs (funcRest o fns fi f a) := by
  rw [emitFunc_split]; simp

theorem emitFunc_labs (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) :
    ∃ L, List.Sublist L (fullLoc fi f) ∧ locLabs o fns fi f a = L.map (·.str o) := by
  obtain ⟨⟨B, hB, hb1⟩, T, hT, hb2⟩ := blocksOf_labs (c := emitCtx o fns fi f a) 0 f.blocks
  have hp := (prologue_ok (R := fun _ => True) (c := (emitCtx o fns fi f a).toFCtx) f.params f.pflt).labs_nil
  have hj := (jumpTo_ok (R := fun _ => True) (l := blockLabel o fi f.entry) trivial).labs_nil
  have hA : List.Sublist (if hasAlias o f.name then [LocalLbl.alias fi] else []) [.alias fi] := by
    split
    · exact .refl _
    · exact List.nil_sublist _
  refine ⟨(if hasAlias o f.name then [LocalLbl.alias fi] else []) ++ B ++
      T.map (.tramp fi) ++ [.fin fi],
    ((hA.append hB).append (hT.map _)).append (.refl _), ?_⟩
  unfold locLabs funcRest aliasCode
  split <;>
  simp only [labs_append, labs_label, labs_nil, hp, hj, hb1, hb2, List.map_append, List.map_map, List.map_cons,
    List.map_nil, List.nil_append, List.cons_append, List.append_nil] <;>
  rfl

theorem fullLoc_nodup (fi : Nat) {f : Mx.Func} (hok : f.Ok) : (fullLoc fi f).Nodup := by
  unfold fullLoc
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨by simp,
    blocksLoc_nodup fi hok.labels, ?_⟩,
    nodup_map_inj (fun a b h => by cases h; rfl) (List.nodup_range' _), ?_⟩, by simp, ?_⟩
  · intro x hx y hy he; subst he
    simp only [List.mem_singleton] at hx
    subst hx; obtain ⟨lb, -, hlb⟩ := List.mem_flatMap.mp hy
    rcases blockLoc_lbl hlb with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · intro x hx y hy he; subst he
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hy
    rcases hx with h | hb
    · cases h
    · obtain ⟨lb, -, hlb⟩ := List.mem_flatMap.mp hb
      rcases blockLoc_lbl hlb with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · intro x hx y hy he; subst he
    simp only [List.mem_singleton] at hy; subst hy
    simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap] at hx
    rcases hx with (h | ⟨lb, -, hlb⟩) | ⟨_, _, h⟩
    · cases h
    · rcases blockLoc_lbl hlb with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · cases h

theorem fullLoc_fi {fi : Nat} {f : Mx.Func} {x : LocalLbl} (h : x ∈ fullLoc fi f) : x.fi = fi := by
  simp only [fullLoc, List.mem_append, List.mem_map, List.mem_singleton, List.mem_flatMap] at h
  rcases h with ((rfl | ⟨lb, -, hlb⟩) | ⟨_, _, rfl⟩) | rfl
  · rfl
  · rcases blockLoc_lbl hlb with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  · rfl
  · rfl


/-! ## The emitted program -/

section unit
variable (o : Opts) (m : Mx.Unit) (a : Mx.Func → Assignment)

/-- The unit's stored objects (`stored`), with their initialisers and sections. -/
def uDefined : List (Lc.Global × Array LeanCFrontend.Ast.DataItem × Target.Link.SecKind) :=
  m.globals.filterMap fun g => (stored g).map fun items => (g, items, globalKind g items)

def uText : List EItem :=
  (m.funcs.zipIdx.map fun (f, fi) => (f, emitFunc o (funcNames m) fi f (a f))).flatMap fun (_, c) => EItem.ofCode c

def uData (k : Target.Link.SecKind) : List EItem :=
  ((uDefined m).filter (·.2.2 == k)).flatMap fun (g, items, _) => emitGlobal o m g items (k == .bss)

def uParts : List (Target.Link.SecKind × List EItem) :=
  [(.text, uText o m a), (.rodata, uData o m .rodata), (.data, uData o m .data), (.bss, uData o m .bss)].filter
    (!·.2.isEmpty)

def uFunSyms : List Symbol := m.funcs.zipIdx.map fun (f, fi) =>
  { name := symLabel o f.name, binding := binding f.name, visibility := visOf o (visIndex m) f.name true, type := .function,
    definition := some (.atLabel (.untilLabel (endLabel o fi))) }

def uObjSyms : List Symbol := (uDefined m).map fun (g, _, _) =>
  { name := symLabel o g.name, binding := binding g.name, visibility := visOf o (visIndex m) g.name true, type := .object,
    definition := some (.atLabel (.bytes g.size) (Nat.log2 g.align)) }

def uCommSyms : List Symbol := (m.globals.filter isComm).map fun g =>
  { name := symLabel o g.name, binding := binding g.name, visibility := visOf o (visIndex m) g.name true, type := .object,
    definition := some (.common g.size g.align) }

def uStartSyms : List Symbol := (uParts o m a).map fun (k, _) =>
  { name := startLabel o k, binding := .local, type := .notype, definition := some (.atLabel (.bytes 0)) }

def uDefNames : List String := (uFunSyms o m ++ uObjSyms o m ++ uCommSyms o m ++ uStartSyms o m a).map (·.name)

def uDataRefs : List String :=
  (uDefined m).flatMap fun (_, items, _) => items.toList.filterMap fun
    | .addr s _ => some (refLabel o m s) | _ => none

def uRefNames : List String :=
  (m.decls.map (symLabel o ·.name)) ++
  (m.globals.filter (·.init.isNone)).map (symLabel o ·.name) ++ uDataRefs o m

def uUndefSyms : List Symbol := ((uRefNames o m).eraseDups.filter (· ∉ uDefNames o m a)).map fun n =>
  { name := n, binding := .global, visibility := undefVis (visIndex m) (undefRefs m (uDataRefs o m)) n }

/-- The items of the `.text` section: the functions' code with its CFI (`funcItems`), and
its rows when the unit asks for them (`textItems`). -/
def uTextItems : List (Item x86_64) := textItems o m a

def uSection : Target.Link.SecKind × List EItem → Section x86_64 := fun (k, es) =>
  { name := secName k,
    items := if k = .text then uTextItems o m a else (EItem.dir (.label (startLabel o k)) :: es).map EItem.toItem }

theorem emitUnit_asm : (emitUnit o m a).asm =
    { sections := (uParts o m a).map (uSection o m a),
      symbols := uFunSyms o m ++ uObjSyms o m ++ uCommSyms o m ++ uStartSyms o m a ++ uUndefSyms o m a,
      files := if o.debugLines then filesOf (lineTbl o m) (textItems o m a) else [] } := by
  simp only [emitUnit, List.map_map, Function.comp_def, EItem.lower_fst]
  rfl

/-- The items without their rows and CFI directives: as in the model. -/
theorem uSection_erase {x : Target.Link.SecKind × List EItem} (hx : x ∈ uParts o m a) :
    eraseCfi (eraseLocs (uSection o m a x).items) = (EItem.dir (.label (startLabel o x.1)) :: x.2).map EItem.toItem := by
  obtain ⟨k, es⟩ := x
  by_cases hk : k = .text
  · subst hk
    have : es = uText o m a := by
      simp only [uParts, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
      rcases hx.1 with h | h | h | h <;> first | exact h.2 | exact absurd h.1 (by decide)
    subst this
    simp only [uSection, ite_true, uTextItems, uText]
    rw [eraseLocs_textItems]
    have := eraseCfi_text o m a
    rw [EItem.lower_fst] at this
    exact this
  · simp only [uSection, hk, ite_false]
    rw [eraseLocs_of_noLoc (fun it hit => by
      simp only [List.mem_map] at hit
      obtain ⟨e, -, rfl⟩ := hit
      cases e <;> rfl)]
    apply List.filter_eq_self.mpr
    intro it hit
    simp only [List.mem_map] at hit
    obtain ⟨e, -, rfl⟩ := hit
    cases e <;> rfl

end unit


/-! ## The labels of the emitted program -/

section labelsSec
variable {o : Opts} {m : Mx.Unit} {a : Mx.Func → Assignment}

/-- The labels a list of items defines, in order. -/
def elabs (es : List EItem) : List String := (es.map EItem.toItem).filterMap itemLabel

@[simp] theorem elabs_nil : elabs [] = [] := rfl
@[simp] theorem elabs_append (x y : List EItem) : elabs (x ++ y) = elabs x ++ elabs y := by
  simp [elabs, List.filterMap_append]
theorem elabs_flatMap {α : Type} (l : List α) (F : α → List EItem) :
    elabs (l.flatMap F) = l.flatMap (fun x => elabs (F x)) := by
  simp only [elabs, List.map_flatMap, List.filterMap_flatMap]

theorem elabs_ofCode (c : Code) : elabs (EItem.ofCode c) = labs c := by
  simp only [elabs, EItem.ofCode, List.map_map, List.filterMap_map, labs]
  congr 1; funext d; cases d <;> rfl

@[simp] theorem elabs_align (k : Nat) (es : List EItem) : elabs (.align k :: es) = elabs es := rfl
@[simp] theorem elabs_zero (n : Nat) (es : List EItem) : elabs (.zero n :: es) = elabs es := rfl
@[simp] theorem elabs_label (l : String) (es : List EItem) : elabs (.dir (.label l) :: es) = l :: elabs es := rfl

theorem flatMap_single {α β : Type} (f : α → β) : ∀ l : List α, l.flatMap (fun x => [f x]) = l.map f
  | [] => rfl
  | x :: l => by simp [flatMap_single f l]

theorem elabs_emitGlobal (g : Lc.Global) (items : Array LeanCFrontend.Ast.DataItem) (bss : Bool) :
    elabs (emitGlobal o m g items bss) = [symLabel o g.name] := by
  have hd : ∀ d, itemLabel (EItem.toItem (dataItem o m d)) = none := by
    intro d; cases d <;> simp only [dataItem, EItem.toItem, itemLabel] <;> split <;> rfl
  have hb : ∀ es : List LeanCFrontend.Ast.DataItem, elabs (es.map (dataItem o m)) = [] := by
    intro es; simp only [elabs, List.map_map, List.filterMap_map]
    exact List.filterMap_eq_nil_iff.mpr fun d _ => hd d
  unfold emitGlobal
  cases bss <;> by_cases hl : (List.map DataItem.size items.toList).sum < g.size <;> simp [hb, hl]

theorem labelsOf_eq (p : Program x86_64) :
    (labelsOf p).map (·.1) = p.sections.flatMap (fun s => s.items.filterMap itemLabel) := by
  unfold labelsOf; rw [List.map_flatMap]; exact flatMap_congr' (fun s _ => labelsOf_sec s)

/-- An item of the items without their CFI is an item of the items, with
the rest of the items after it. -/
theorem eraseCfi_split {its pre post : List (Item x86_64)} {x : Item x86_64}
    (h : eraseCfi its = pre ++ [x] ++ post) : ∃ pre' post', its = pre' ++ [x] ++ post' ∧ eraseCfi post' = post := by
  rw [List.append_assoc, List.singleton_append] at h
  obtain ⟨l1, l2, rfl, -, h2⟩ := List.filter_eq_append_iff.mp h
  obtain ⟨m1, m2, rfl, -, -, h3⟩ := List.filter_eq_cons_iff.mp h2
  exact ⟨l1 ++ m1, m2, by simp, h3⟩

/-- `eraseCfi_split`, for the items without their rows. -/
theorem eraseLocs_split {its pre post : List (Item x86_64)} {x : Item x86_64}
    (h : eraseLocs its = pre ++ [x] ++ post) : ∃ pre' post', its = pre' ++ [x] ++ post' ∧ eraseLocs post' = post := by
  rw [List.append_assoc, List.singleton_append] at h
  obtain ⟨l1, l2, rfl, -, h2⟩ := List.filter_eq_append_iff.mp h
  obtain ⟨m1, m2, rfl, -, -, h3⟩ := List.filter_eq_cons_iff.mp h2
  exact ⟨l1 ++ m1, m2, by simp, h3⟩

theorem labels_eraseLocs (its : List (Item x86_64)) : (eraseLocs its).filterMap itemLabel = its.filterMap itemLabel := by
  induction its with
  | nil => rfl
  | cons it its ih =>
    rw [eraseLocs_cons]
    cases it <;> simp only [isLoc, ite_true, ite_false, Bool.false_eq_true, List.filterMap_cons, ih] <;> rfl

theorem labels_eraseCfi (its : List (Item x86_64)) : (eraseCfi its).filterMap itemLabel = its.filterMap itemLabel := by
  induction its with
  | nil => rfl
  | cons it its ih =>
    cases it with
    | cfi c => rw [eraseCfi_cfi, ih]; rfl
    | _ =>
      rw [show eraseCfi (_ :: its) = _ :: eraseCfi its from rfl, List.filterMap_cons, List.filterMap_cons, ih]

theorem emitUnit_labels : (labelsOf (emitUnit o m a).asm).map (·.1) =
    (uParts o m a).flatMap (fun x => startLabel o x.1 :: elabs x.2) := by
  rw [labelsOf_eq, emitUnit_asm, List.flatMap_map]
  refine flatMap_congr' fun x hx => ?_
  rw [← labels_eraseLocs, ← labels_eraseCfi, uSection_erase _ _ _ hx]; rfl

theorem mem_zipIdx_fst {α : Type} {l : List α} {p : α × Nat} (h : p ∈ l.zipIdx) : p.1 ∈ l := by
  have := List.mem_map_of_mem (f := Prod.fst) h
  rwa [List.zipIdx_map_fst] at this

theorem mem_zipIdx_of {α : Type} {l : List α} {x : α} (h : x ∈ l) : ∃ i, (x, i) ∈ l.zipIdx := by
  rw [← List.zipIdx_map_fst 0 l] at h
  obtain ⟨⟨y, i⟩, hp, rfl⟩ := List.mem_map.mp h
  exact ⟨i, hp⟩

theorem uDefined_mem {x : Lc.Global × Array LeanCFrontend.Ast.DataItem × Target.Link.SecKind}
    (hx : x ∈ uDefined m) : x.1 ∈ m.globals ∧ x.1.init = some x.2.1 ∧ x.2.2 = globalKind x.1 x.2.1 ∧
      x.2.2 ≠ .text := by
  simp only [uDefined, List.mem_filterMap] at hx
  obtain ⟨g, hg, he⟩ := hx
  cases hi : stored g with
  | none => rw [hi] at he; cases he
  | some its =>
    rw [hi] at he
    simp only [Option.map_some, Option.some.injEq] at he
    subst he
    refine ⟨hg, (stored_some hi).1, rfl, ?_⟩
    simp only [globalKind]
    split
    · simp
    · split <;> simp

/-- A stored object (`uDefined`) is stored with its initialiser. -/
theorem uDefined_stored {x : Lc.Global × Array LeanCFrontend.Ast.DataItem × Target.Link.SecKind}
    (hx : x ∈ uDefined m) : stored x.1 = some x.2.1 := by
  simp only [uDefined, List.mem_filterMap] at hx
  obtain ⟨g, -, he⟩ := hx
  cases hi : stored g with
  | none => rw [hi] at he; cases he
  | some its =>
    rw [hi] at he
    simp only [Option.map_some, Option.some.injEq] at he
    subst he; exact hi

theorem uDefined_sublist : ∀ l : List Lc.Global,
    List.Sublist ((l.filterMap fun g => (stored g).map fun items => (g, items, globalKind g items)).map (·.1)) l
  | [] => .slnil
  | g :: l => by
    cases hi : stored g with
    | none => simp only [List.filterMap_cons, hi, Option.map_none]; exact (uDefined_sublist l).cons _
    | some its =>
      simp only [List.filterMap_cons, hi, Option.map_some, List.map_cons]
      exact (uDefined_sublist l).cons_cons _

/-- The objects the unit stores and its common symbols are, together, a
permutation of a sublist of its globals: a common global (`isComm`) is
not stored. -/
theorem uDefined_comm_perm : ∀ l : List Lc.Global, ∃ l', l'.Sublist l ∧
    (((l.filterMap fun g => (stored g).map fun items => (g, items, globalKind g items)).map (·.1)) ++
      l.filter isComm).Perm l'
  | [] => ⟨[], .slnil, .nil⟩
  | g :: l => by
    obtain ⟨l', hs, hp⟩ := uDefined_comm_perm l
    by_cases hc : isComm g = true
    · have hi : stored g = none := by simp [stored, hc]
      refine ⟨g :: l', hs.cons_cons _, ?_⟩
      simp only [List.filterMap_cons, hi, Option.map_none, List.filter_cons, hc, ite_true]
      exact List.perm_middle.trans (hp.cons _)
    · have hc' : isComm g = false := by simpa using hc
      cases hi : stored g with
      | none =>
        refine ⟨l', hs.cons _, ?_⟩
        simp only [List.filterMap_cons, hi, Option.map_none, List.filter_cons, hc', Bool.false_eq_true, ite_false]
        exact hp
      | some its =>
        refine ⟨g :: l', hs.cons_cons _, ?_⟩
        simp only [List.filterMap_cons, hi, Option.map_some, List.map_cons, List.filter_cons, hc',
          Bool.false_eq_true, ite_false, List.cons_append]
        exact hp.cons _

abbrev DTriple := Lc.Global × Array LeanCFrontend.Ast.DataItem × Target.Link.SecKind

theorem kind_perm {β : Type} (F : DTriple → β) : ∀ D : List DTriple, (∀ x ∈ D, x.2.2 ≠ .text) →
    ((D.filter (·.2.2 == .rodata)).map F ++ ((D.filter (·.2.2 == .data)).map F ++
      (D.filter (·.2.2 == .bss)).map F)).Perm (D.map F)
  | [], _ => .nil
  | x :: D, h => by
    have ih := kind_perm F D (fun y hy => h y (.tail _ hy))
    obtain ⟨g, its, k⟩ := x
    cases k
    · exact absurd rfl (h _ (.head _))
    · simpa [List.filter_cons] using ih
    · simp only [List.filter_cons, List.map_cons]
      simp
      exact List.perm_middle.trans (ih.cons _)
    · simp only [List.filter_cons, List.map_cons]
      simp
      rw [← List.append_assoc]
      exact List.perm_middle.trans (by rw [List.append_assoc]; exact ih.cons _)

/-- The emitted program's labels, rearranged: section starts, symbols,
local labels. -/
def uLabels (o : Opts) (m : Mx.Unit) (a : Mx.Func → Assignment) : List String :=
  (uParts o m a).map (startLabel o ·.1) ++
    ((m.funcs.zipIdx.map (fun p => symLabel o p.1.name) ++ (uDefined m).map (fun x => symLabel o x.1.name)) ++
      m.funcs.zipIdx.flatMap (fun p => locLabs o (funcNames m) p.2 p.1 (a p.1)))

theorem emitUnit_labels_perm :
    ((labelsOf (emitUnit o m a).asm).map (·.1)).Perm (uLabels o m a) := by
  rw [emitUnit_labels]
  refine (flatMap_cons_perm _ _ _).trans (.append_left _ ?_)
  unfold uParts
  rw [flatMap_filter_of _ _ (fun x hx => by
    simp only [Bool.not_eq_false', List.isEmpty_iff] at hx; simp [hx])]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have ht : (elabs (uText o m a)).Perm (m.funcs.zipIdx.flatMap
      (fun p => symLabel o p.1.name :: locLabs o (funcNames m) p.2 p.1 (a p.1))) := by
    simp only [uText, elabs_flatMap, List.flatMap_map, elabs_ofCode]
    exact perm_flatMap_of fun p _ => by rw [labs_emitFunc]; exact List.perm_middle
  have hd : ∀ k, elabs (uData o m k) = ((uDefined m).filter (·.2.2 == k)).map (fun x => symLabel o x.1.name) := by
    intro k
    simp only [uData, elabs_flatMap, elabs_emitGlobal]
    exact flatMap_single _ _
  rw [hd, hd, hd]
  refine (ht.append_right _).trans ?_
  have h1 := (flatMap_cons_perm (fun p : Mx.Func × Nat => symLabel o p.1.name)
    (fun p => locLabs o (funcNames m) p.2 p.1 (a p.1)) m.funcs.zipIdx).append
    (kind_perm (fun x => symLabel o x.1.name) (uDefined m) (fun x hx => (uDefined_mem hx).2.2.2))
  refine h1.trans ?_
  rw [List.append_assoc, List.append_assoc]
  exact .append_left _ List.perm_append_comm

end labelsSec


/-! ## The classes of labels -/

section classes
open VerifiedAsm.Names

theorem startLabel_cons (o : Opts) (k : Target.Link.SecKind) : (startLabel o k).toList =
    '_' :: '_' :: 'v' :: 'c' :: 'c' :: '_' :: ((secTag k).toList ++ ['.', 'L', 'v'] ++ (encTag o.unitTag).toList) := by
  rw [startLabel_toList]; simp

theorem LocalLbl.str_cons (o : Opts) (x : LocalLbl) : ∃ r, (x.str o).toList = '.' :: 'L' :: r :=
  ⟨'v' :: ((encTag o.unitTag).toList ++ '_' :: (D x.fi ++ '_' :: x.tail)), by rw [LocalLbl.str_toList]; simp⟩

def secTagL : Target.Link.SecKind → List Char
  | .text => ['t', 'e', 'x', 't'] | .rodata => ['r', 'o', 'd', 'a', 't', 'a']
  | .data => ['d', 'a', 't', 'a'] | .bss => ['b', 's', 's']

theorem secTag_toList (k : Target.Link.SecKind) : (secTag k).toList = secTagL k := by
  cases k <;> decide

theorem startLabel_inj {o : Opts} {j k : Target.Link.SecKind} (h : startLabel o j = startLabel o k) : j = k := by
  have h' := congrArg String.toList h
  rw [startLabel_cons, startLabel_cons, secTag_toList, secTag_toList] at h'
  cases j <;> cases k <;> simp [secTagL] at h' ⊢

theorem SymFacts.ne_start {s : String} (hf : SymFacts s) (o : Opts) (k : Target.Link.SecKind) :
    s ≠ startLabel o k := by
  rintro rfl
  apply hf.notVcc
  rw [startLabel_cons]
  exact ⟨_, rfl⟩

theorem SymFacts.ne_loc {s : String} (hf : SymFacts s) (o : Opts) (x : LocalLbl) : s ≠ x.str o := by
  rintro rfl
  obtain ⟨c, cs, hc, hne⟩ := hf.head
  obtain ⟨r, hr⟩ := x.str_cons o
  rw [hr] at hc
  simp only [List.cons.injEq] at hc
  exact hne hc.1.symm

theorem start_ne_loc (o : Opts) (k : Target.Link.SecKind) (x : LocalLbl) : startLabel o k ≠ x.str o := by
  intro h
  have h' := congrArg String.toList h
  obtain ⟨r, hr⟩ := x.str_cons o
  rw [hr, startLabel_cons] at h'
  simp at h'

theorem startLabel_plain (o : Opts) (k : Target.Link.SecKind) : isPlain (startLabel o k) = true := by
  refine isPlain_of (startLabel_cons o k) (by simp [isAsciiAlpha]) ?_
  simp only [List.forall_mem_cons, List.forall_mem_append, secTag_toList]
  refine ⟨by decide, by decide, by decide, by decide, by decide, ⟨⟨?_, by decide⟩, fun _ hc => plainTail_of (encTag_plain hc)⟩⟩
  cases k <;> decide

theorem reserved_toList : "_GLOBAL_OFFSET_TABLE_".toList = '_' :: 'G' :: "LOBAL_OFFSET_TABLE_".toList := by
  decide

theorem not_reserved_of {s : String} {c d : Char} {r : List Char} (h : s.toList = c :: d :: r) (hd : d ≠ 'G') :
    s ∉ VerifiedAsm.Check.reservedNames := by
  intro hm
  simp only [VerifiedAsm.Check.reservedNames, List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  rw [reserved_toList] at h
  simp only [List.cons.injEq] at h
  exact hd h.2.1.symm

theorem startLabel_not_reserved (o : Opts) (k : Target.Link.SecKind) :
    startLabel o k ∉ VerifiedAsm.Check.reservedNames :=
  not_reserved_of (startLabel_cons o k) (by decide)

theorem LocalLbl.not_reserved (o : Opts) (x : LocalLbl) : x.str o ∉ VerifiedAsm.Check.reservedNames := by
  obtain ⟨r, hr⟩ := x.str_cons o
  exact not_reserved_of hr (by decide)

/-- A name of a section: a dot, then a character other than `L`. -/
abbrev SecLike (s : String) : Prop := s.toList.head? = some '.' ∧ s.toList.tail.head? ≠ some 'L'

theorem secName_like (k : Target.Link.SecKind) : SecLike (secName k).name := by
  cases k <;> decide

theorem standardNames_like : ∀ s ∈ SectionName.standardNames ++ [".note.GNU-stack", ".note.gnu.property"],
    SecLike s := by
  intro s hs
  simp only [SectionName.standardNames, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem SymFacts.not_secLike {s : String} (hf : SymFacts s) : ¬ SecLike s := by
  rintro ⟨hs, -⟩
  obtain ⟨c', cs, hc, hne⟩ := hf.head
  rw [hc] at hs; simp only [List.head?_cons, Option.some.injEq] at hs; exact hne hs

theorem start_not_secLike (o : Opts) (k : Target.Link.SecKind) : ¬ SecLike (startLabel o k) := by
  rintro ⟨hs, -⟩
  rw [startLabel_cons] at hs; simp at hs

theorem LocalLbl.not_secLike (o : Opts) (x : LocalLbl) : ¬ SecLike (x.str o) := by
  rintro ⟨-, hc⟩
  obtain ⟨r', hr⟩ := x.str_cons o
  rw [hr] at hc; exact hc rfl

theorem SymFacts.notLocal {s : String} (hf : SymFacts s) : isLocalLabel s = false := by
  obtain ⟨c, cs, hc, hne⟩ := hf.head
  cases h : isLocalLabel s
  · rfl
  · unfold isLocalLabel at h
    rw [startsWith_iff, dotL_tl, hc] at h
    obtain ⟨t, ht⟩ := h
    simp only [List.cons_append, List.cons.injEq] at ht
    exact absurd ht.1.symm hne

theorem start_notLocal (o : Opts) (k : Target.Link.SecKind) : isLocalLabel (startLabel o k) = false := by
  cases h : isLocalLabel (startLabel o k)
  · rfl
  · unfold isLocalLabel at h
    rw [startsWith_iff, dotL_tl, startLabel_cons] at h
    obtain ⟨t, ht⟩ := h
    simp at ht

theorem LocalLbl.isLocal (o : Opts) (x : LocalLbl) : isLocalLabel (x.str o) = true := by
  unfold isLocalLabel
  rw [startsWith_iff, dotL_tl]
  obtain ⟨r, hr⟩ := x.str_cons o
  rw [hr]; exact ⟨r, rfl⟩

end classes


/-! ## The label table -/

section labelTable
variable {o : Opts} {m : Mx.Unit} {a : Mx.Func → Assignment}

theorem map_zipIdx_fst {α β : Type} (f : α → β) (l : List α) : l.zipIdx.map (fun p => f p.1) = l.map f := by
  rw [show (fun p : α × Nat => f p.1) = f ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst]

theorem uParts_keys : List.Sublist ((uParts o m a).map (·.1)) [.text, .rodata, .data, .bss] := by
  unfold uParts; exact List.filter_sublist.map _

theorem func_ref {f : Mx.Func} (hf : f ∈ m.funcs) : f.name ∈ unitRefs o m := by
  simp only [unitRefs, List.mem_append, List.mem_map]; exact .inl (.inl ⟨f, hf, rfl⟩)
theorem glob_ref {g : Lc.Global} (hg : g ∈ m.globals) : g.name ∈ unitRefs o m := by
  simp only [unitRefs, List.mem_append, List.mem_map]; exact .inl (.inr ⟨g, hg, rfl⟩)
theorem decl_ref {d : Lc.FuncDecl} (hd : d ∈ m.decls) : d.name ∈ unitRefs o m := by
  simp only [unitRefs, List.mem_append, List.mem_map]; exact .inr ⟨d, hd, rfl⟩

theorem mem_uLabels {l : String}
    (h : l ∈ uLabels o m a) :
    (∃ x ∈ uParts o m a, l = startLabel o x.1) ∨
    (∃ p ∈ m.funcs.zipIdx, l = symLabel o p.1.name) ∨
    (∃ x ∈ uDefined m, l = symLabel o x.1.name) ∨
    (∃ y : LocalLbl, l = y.str o) := by
  simp only [uLabels, List.mem_append, List.mem_map, List.mem_flatMap] at h
  rcases h with ⟨x, hx, rfl⟩ | (⟨p, hp, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨p, hp, hl⟩
  · exact .inl ⟨x, hx, rfl⟩
  · exact .inr (.inl ⟨p, hp, rfl⟩)
  · exact .inr (.inr (.inl ⟨x, hx, rfl⟩))
  · obtain ⟨L, -, he⟩ := emitFunc_labs o (funcNames m) p.2 p.1 (a p.1)
    rw [he] at hl
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hl
    exact .inr (.inr (.inr ⟨y, rfl⟩))

theorem starts_nodup : ((uParts o m a).map (startLabel o ·.1)).Nodup := by
  rw [show (uParts o m a).map (startLabel o ·.1) = ((uParts o m a).map (·.1)).map (startLabel o) by
    simp [List.map_map, Function.comp_def]]
  exact nodup_map_inj (fun _ _ h => startLabel_inj h) (uParts_keys.nodup (by decide))

theorem syms_nodup (hn : NamesOk o m) : (m.funcs.zipIdx.map (fun p => symLabel o p.1.name) ++
    (uDefined m).map (fun x => symLabel o x.1.name)).Nodup := by
  rw [map_zipIdx_fst (fun f : Mx.Func => symLabel o f.name)]
  have e : (m.funcs.map fun f => symLabel o f.name) ++ (uDefined m).map (fun x => symLabel o x.1.name) =
      (m.funcs.map (·.name) ++ ((uDefined m).map (·.1)).map (·.name)).map (symLabel o) := by
    simp [List.map_map, Function.comp_def]
  rw [e]
  exact hn.distinct.sublist (((List.Sublist.refl _).append ((uDefined_sublist m.globals).map _)).map _)

/-- The names of the unit's defined symbols other than section starts:
its functions, the objects it stores, and its common symbols (which
have no section label), distinct. -/
theorem syms_comm_nodup (hn : NamesOk o m) : (m.funcs.zipIdx.map (fun p => symLabel o p.1.name) ++
    (uDefined m).map (fun x => symLabel o x.1.name) ++ (m.globals.filter isComm).map (symLabel o ·.name)).Nodup := by
  rw [map_zipIdx_fst (fun f : Mx.Func => symLabel o f.name)]
  obtain ⟨l', hs, hp⟩ := uDefined_comm_perm m.globals
  have e : (m.funcs.map fun f => symLabel o f.name) ++ (uDefined m).map (fun x => symLabel o x.1.name) ++
      (m.globals.filter isComm).map (symLabel o ·.name) =
      (m.funcs.map (·.name) ++ (((uDefined m).map (·.1)) ++ m.globals.filter isComm).map (·.name)).map (symLabel o) := by
    simp [List.map_map, Function.comp_def]
  rw [e]
  have h1 : (m.funcs.map (·.name) ++ l'.map (·.name)).map (symLabel o) |>.Nodup :=
    hn.distinct.sublist (((List.Sublist.refl _).append (hs.map _)).map _)
  exact (((List.Perm.refl _).append (hp.map _)).map _).nodup_iff.mpr h1

theorem syms_facts (hn : NamesOk o m) : ∀ l ∈ m.funcs.zipIdx.map (fun p => symLabel o p.1.name) ++
    (uDefined m).map (fun x => symLabel o x.1.name), SymFacts l := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
    exact symLabel_facts hn (func_ref (mem_zipIdx_fst hp))
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    exact symLabel_facts hn (glob_ref (uDefined_mem hx).1)

theorem uLabels_nodup (hok : Mx.Unit.Ok m) (hn : NamesOk o m) :
    (uLabels o m a).Nodup := by
  have hS := starts_nodup (o := o) (m := m) (a := a)
  have hY := syms_nodup hn
  have hL : (m.funcs.zipIdx.flatMap fun p => locLabs o (funcNames m) p.2 p.1 (a p.1)).Nodup := by
    have hsub : List.Sublist (m.funcs.zipIdx.flatMap fun p => locLabs o (funcNames m) p.2 p.1 (a p.1))
        ((m.funcs.zipIdx.flatMap fun p => fullLoc p.2 p.1).map (·.str o)) := by
      rw [List.map_flatMap]
      exact sublist_flatMap fun p hp => by obtain ⟨L, hL, he⟩ := emitFunc_labs o (funcNames m) p.2 p.1 (a p.1); rw [he]; exact hL.map _
    refine hsub.nodup (nodup_map_inj (fun _ _ h => LocalLbl.str_inj o h) ?_)
    exact (nodup_zipIdx_flatMap (fun f i => fullLoc i f) LocalLbl.fi m.funcs 0
      (fun f hf i => fullLoc_nodup i (hok.funcs f hf)) (fun f _ i x hx => fullLoc_fi hx)).1
  have hYf := syms_facts hn
  have hLf : ∀ l ∈ m.funcs.zipIdx.flatMap (fun p => locLabs o (funcNames m) p.2 p.1 (a p.1)),
      ∃ y : LocalLbl, l = y.str o := by
    intro l hl
    obtain ⟨p, hp, hl⟩ := List.mem_flatMap.mp hl
    obtain ⟨L, -, he⟩ := emitFunc_labs o (funcNames m) p.2 p.1 (a p.1)
    rw [he] at hl
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hl
    exact ⟨y, rfl⟩
  unfold uLabels
  refine List.nodup_append.mpr ⟨hS, List.nodup_append.mpr ⟨hY, hL, ?_⟩, ?_⟩
  · intro x hx y hy he; obtain ⟨z, rfl⟩ := hLf y hy; exact (hYf x hx).ne_loc o z he
  · intro x hx y hy he
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hy with hy | hy
    · exact (hYf y hy).ne_start o q.1 he.symm
    · obtain ⟨z, rfl⟩ := hLf y hy; exact start_ne_loc o q.1 z he

theorem emitUnit_labelsNodup (hok : Mx.Unit.Ok m) (hn : NamesOk o m) :
    ((labelsOf (emitUnit o m a).asm).map (·.1)).Nodup :=
  emitUnit_labels_perm.nodup_iff.mpr (uLabels_nodup hok hn)

theorem not_mem_sectionNames {l : String} (h : ¬ SecLike l) : l ∉ sectionNames (emitUnit o m a).asm := by
  intro hm
  unfold sectionNames at hm
  rw [List.append_assoc] at hm
  rcases List.mem_append.mp hm with hm | hm
  · rw [emitUnit_asm] at hm
    simp only [List.map_map, List.mem_map, Function.comp_def] at hm
    obtain ⟨x, -, rfl⟩ := hm
    exact h (secName_like x.1)
  · exact h (standardNames_like l hm)

theorem not_mem_secNames {l : String} (h : ¬ SecLike l) :
    l ∉ (emitUnit o m a).asm.sections.map (·.name.name) ++ SectionName.standardNames := by
  intro hm
  apply not_mem_sectionNames (m := m) (a := a) h
  unfold sectionNames
  exact List.mem_append_left _ hm

theorem mem_funSyms {p : Mx.Func × Nat} (hp : p ∈ m.funcs.zipIdx) :
    ({ name := symLabel o p.1.name, binding := binding p.1.name, visibility := visOf o (visIndex m) p.1.name true, type := .function,
        definition := some (.atLabel (.untilLabel (endLabel o p.2))) } : Symbol) ∈ (emitUnit o m a).asm.symbols := by
  rw [emitUnit_asm]
  simp only [List.mem_append]
  exact .inl (.inl (.inl (.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))))

theorem mem_objSyms {x : DTriple} (hx : x ∈ uDefined m) :
    ({ name := symLabel o x.1.name, binding := binding x.1.name, visibility := visOf o (visIndex m) x.1.name true, type := .object,
        definition := some (.atLabel (.bytes x.1.size) (Nat.log2 x.1.align)) } : Symbol) ∈
        (emitUnit o m a).asm.symbols := by
  rw [emitUnit_asm]
  simp only [List.mem_append]
  exact .inl (.inl (.inl (.inr (List.mem_map.mpr ⟨x, hx, rfl⟩))))

theorem mem_commSyms {g : Lc.Global} (hg : g ∈ m.globals) (hc : isComm g = true) :
    ({ name := symLabel o g.name, binding := binding g.name, visibility := visOf o (visIndex m) g.name true, type := .object,
        definition := some (.common g.size g.align) } : Symbol) ∈ (emitUnit o m a).asm.symbols := by
  rw [emitUnit_asm]
  simp only [List.mem_append]
  exact .inl (.inl (.inr (List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, hc⟩, rfl⟩)))

theorem mem_startSyms {x : Target.Link.SecKind × List EItem} (hx : x ∈ uParts o m a) :
    ({ name := startLabel o x.1, binding := .local, type := .notype, definition := some (.atLabel (.bytes 0)) } :
      Symbol) ∈ (emitUnit o m a).asm.symbols := by
  rw [emitUnit_asm]
  simp only [List.mem_append]
  exact .inl (.inr (List.mem_map.mpr ⟨x, hx, rfl⟩))

open VerifiedAsm.Names in
theorem emitUnit_labelsOk (hn : NamesOk o m) :
    ∀ l ∈ (labelsOf (emitUnit o m a).asm).map (·.1), validName l = true ∧
      l ∉ VerifiedAsm.Check.reservedNames ∧
      l ∉ (emitUnit o m a).asm.sections.map (·.name.name) ++ SectionName.standardNames ∧
      (isLocalLabel l = false →
        ∃ s ∈ (emitUnit o m a).asm.symbols, s.name = l ∧ ∃ size k, s.definition = some (.atLabel size k)) := by
  intro l hl
  rcases mem_uLabels (emitUnit_labels_perm.mem_iff.mp hl) with
    ⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨y, rfl⟩
  · exact ⟨validName_of_plain (startLabel_plain o x.1), startLabel_not_reserved o x.1,
      not_mem_secNames (start_not_secLike o x.1), fun _ => ⟨_, mem_startSyms hx, rfl, .bytes 0, 0, rfl⟩⟩
  · have hf := symLabel_facts hn (func_ref (mem_zipIdx_fst hp))
    exact ⟨validName_of_plain hf.plain, hf.notReserved, not_mem_secNames hf.not_secLike,
      fun _ => ⟨_, mem_funSyms hp, rfl, .untilLabel (endLabel o p.2), 0, rfl⟩⟩
  · have hf := symLabel_facts hn (glob_ref (uDefined_mem hx).1)
    exact ⟨validName_of_plain hf.plain, hf.notReserved, not_mem_secNames hf.not_secLike,
      fun _ => ⟨_, mem_objSyms hx, rfl, .bytes x.1.size, Nat.log2 x.1.align, rfl⟩⟩
  · refine ⟨validName_of_plain (y.plain o), y.not_reserved o, not_mem_secNames (y.not_secLike o), fun h => ?_⟩
    rw [y.isLocal o] at h; cases h

end labelTable


/-! ## The functions' code, as the checker requires -/

section textSec
variable {o : Opts} {m : Mx.Unit} {a : Mx.Func → Assignment}

theorem mem_labs {l : String} : ∀ {c : Code}, (.label l : Directive) ∈ c → l ∈ labs c
  | [], h => by cases h
  | d :: c, h => by
    cases h with
    | head => exact .head _
    | tail _ h =>
      have := mem_labs h
      cases d <;> simp only [labs, List.filterMap_cons] <;> first | exact this | exact .tail _ this

theorem mem_refNames_undef {n : String} (hn : n ∈ uRefNames o m) :
    n ∈ (emitUnit o m a).asm.symbols.map (·.name) := by
  rw [emitUnit_asm]
  exact mem_names_undef (A := uFunSyms o m ++ uObjSyms o m ++ uCommSyms o m ++ uStartSyms o m a) hn

theorem unitRef_symbol {g : SymRef} (hg : g ∈ unitRefs o m) :
    symLabel o g ∈ (emitUnit o m a).asm.symbols.map (·.name) := by
  simp only [unitRefs, List.mem_append, List.mem_map] at hg
  rcases hg with (⟨f, hf, rfl⟩ | ⟨gl, hgl, rfl⟩) | ⟨d, hd, rfl⟩
  · obtain ⟨i, hi⟩ := mem_zipIdx_of hf
    exact List.mem_map_of_mem (mem_funSyms (a := a) hi)
  · cases hi : gl.init with
    | some items =>
      by_cases hc : isComm gl = true
      · exact List.mem_map_of_mem (mem_commSyms (o := o) (a := a) hgl hc)
      have hx : (gl, items, globalKind gl items) ∈ uDefined m := by
        simp only [uDefined, List.mem_filterMap]
        exact ⟨gl, hgl, by simp [stored_of_not_comm (by simpa using hc), hi]⟩
      exact List.mem_map_of_mem (mem_objSyms (a := a) hx)
    | none =>
      apply mem_refNames_undef
      simp only [uRefNames, List.mem_append, List.mem_map, List.mem_filter]
      exact .inl (.inr ⟨gl, ⟨hgl, by simp [hi]⟩, rfl⟩)
  · apply mem_refNames_undef
    simp only [uRefNames, List.mem_append, List.mem_map]
    exact .inl (.inl ⟨d, hd, rfl⟩)

theorem alias_mem_emitFunc {o : Opts} {fns : List SymRef} {fi : Nat} {f : Mx.Func} {a : Assignment}
    (h : hasAlias o f.name = true) : (.label (aliasLabel o fi) : Directive) ∈ emitFunc o fns fi f a := by
  rw [emitFunc_eq_text]; simp [entryLabels, aliasCode, h]

theorem code_label {f : Mx.Func} {fi : Nat} (hn : NamesOk o m)
    (hp : (f, fi) ∈ m.funcs.zipIdx) {l : String}
    (hl : (.label l : Directive) ∈ emitFunc o (funcNames m) fi f (a f)) :
    l ∈ (labelsOf (emitUnit o m a).asm).map (·.1) ∧ VerifiedAsm.Names.isPlain l = true ∧
      l ∉ VerifiedAsm.Check.reservedNames := by
  have hl' := mem_labs hl
  obtain ⟨L, -, he⟩ := emitFunc_labs o (funcNames m) fi f (a f)
  rw [labs_emitFunc] at hl'
  have hl'' : l = symLabel o f.name ∨ l ∈ locLabs o (funcNames m) fi f (a f) := by
    unfold locLabs
    rcases List.mem_append.mp hl' with h | h
    · exact .inr (List.mem_append.mpr (.inl h))
    · rcases List.mem_cons.mp h with h | h
      · exact .inl h
      · exact .inr (List.mem_append.mpr (.inr h))
  have hu : l ∈ uLabels o m a := by
    simp only [uLabels, List.mem_append, List.mem_map, List.mem_flatMap]
    rcases hl'' with rfl | hm
    · exact .inr (.inl (.inl ⟨_, hp, rfl⟩))
    · exact .inr (.inr ⟨_, hp, hm⟩)
  refine ⟨emitUnit_labels_perm.mem_iff.mpr hu, ?_⟩
  rcases hl'' with rfl | hm
  · have hf := symLabel_facts hn (func_ref (o := o) (mem_zipIdx_fst hp))
    exact ⟨hf.plain, hf.notReserved⟩
  · rw [he] at hm
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hm
    exact ⟨y.plain o, y.not_reserved o⟩

/-- **The `text` clause**: every directive of a function's code is an item
the checker accepts. -/
theorem emitUnit_text (hok : Mx.Unit.Ok m) (hn : NamesOk o m) :
    ∀ fi f, (f, fi) ∈ m.funcs.zipIdx → ∀ d ∈ emitFunc o (funcNames m) fi f (a f),
      ItemOk (emitUnit o m a).asm .text (.kraken d) := by
  intro fi f hp d hd
  have hf := mem_zipIdx_fst hp
  have hc := emitFunc_ok (fi := fi) hf (hok.funcs f hf) hn d hd
  cases d with
  | instr i =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc
    refine ⟨rfl, h1, h2, h3, h4, fun l hl => ?_⟩
    rcases h5 l hl with hl | ⟨g, hg, rfl⟩ | ⟨q, hq, hal, rfl⟩
    · obtain ⟨hk, hpl, hr⟩ := code_label hn hp hl
      exact ⟨hpl, .inl hk, hr⟩
    · have hs := symLabel_facts hn hg
      exact ⟨hs.plain, .inr (unitRef_symbol hg), hs.notReserved⟩
    · obtain ⟨hk, hpl, hr⟩ := code_label hn hq (alias_mem_emitFunc (fns := funcNames m) (a := a q.1) hal)
      exact ⟨hpl, .inl hk, hr⟩
  | label l => trivial
  | _ => exact hc.elim

end textSec


/-! ## The symbol table -/

section symbolTable
variable {o : Opts} {m : Mx.Unit} {a : Mx.Func → Assignment}

/-- **The names clause `NamesOk` lacks**: every name a defined object's
initialiser refers to is as `NamesOk.plain` asks of the unit's own symbol
names (`RefOk`), with the linkage emission gives it (`refInternal`): a
plain name, or an internal symbol spelt as a string literal's (`LitName`)
or a block-scope static's (`StaticName`). Such a name that is not one of
the unit's symbols becomes an undefined symbol of the emitted program, so
it must be a valid, non-local name that is not a section's; for a
lowered unit of the intake, a literal's spelling resolves to its object
of the literal (`TotalUnit.refInternal_lit`). `NamesOk.dataRefs` only
excludes the reserved name. -/
structure NamesOk' (o : Opts) (m : Mx.Unit) : Prop extends NamesOk o m where
  dataNames : ∀ g ∈ m.globals, ∀ items, g.init = some items → ∀ s off,
    LeanCFrontend.Ast.DataItem.addr s off ∈ items.toList → RefOk ⟨s, refInternal m s⟩

theorem mem_labelsOf_of {p : Program x86_64} {s : Section x86_64} (hs : s ∈ p.sections) {l : String}
    (hi : (.kraken (.label l) : Item x86_64) ∈ s.items) : (l, s.name) ∈ labelsOf p := by
  unfold labelsOf
  exact List.mem_flatMap.mpr ⟨s, hs, List.mem_filterMap.mpr ⟨_, hi, rfl⟩⟩

theorem uSection_mem {x : Target.Link.SecKind × List EItem} (hx : x ∈ uParts o m a) :
    uSection o m a x ∈ (emitUnit o m a).asm.sections := by
  rw [emitUnit_asm]; exact List.mem_map_of_mem hx

theorem flatMap_split {α β : Type} {l : List α} {x : α} (F : α → List β) (h : x ∈ l) :
    ∃ X Y, l.flatMap F = X ++ F x ++ Y := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem h
  exact ⟨A.flatMap F, B.flatMap F, by simp⟩

theorem ne_nil_isEmpty {α : Type} {l : List α} (h : l ≠ []) : (!l.isEmpty) = true := by
  cases l
  · exact absurd rfl h
  · rfl

theorem defNames_eq : uDefNames o m a = (m.funcs.zipIdx.map (fun p => symLabel o p.1.name) ++
    (uDefined m).map (fun x => symLabel o x.1.name) ++ (m.globals.filter isComm).map (symLabel o ·.name)) ++
      (uParts o m a).map (startLabel o ·.1) := by
  simp only [uDefNames, uFunSyms, uObjSyms, uCommSyms, uStartSyms, List.map_append, List.map_map]
  rfl

theorem refName_facts (hn : NamesOk' o m) {n : String} (h : n ∈ uRefNames o m) : SymFacts n := by
  simp only [uRefNames, uDataRefs, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
    List.mem_filterMap] at h
  rcases h with (⟨d, hd, rfl⟩ | ⟨g, ⟨hg, -⟩, rfl⟩) | ⟨x, hx, d, hd, he⟩
  · exact symLabel_facts hn.toNamesOk (decl_ref hd)
  · exact symLabel_facts hn.toNamesOk (glob_ref hg)
  · obtain ⟨hg, hi, -⟩ := uDefined_mem hx
    cases d with
    | addr s off =>
      simp only [Option.some.injEq] at he
      subst he
      exact symLabel_facts'' hn.tag (hn.dataNames _ hg _ hi s off hd)
    | _ => cases he

theorem emitUnit_symbolsNodup (hn : NamesOk o m) : ((emitUnit o m a).asm.symbols.map (·.name)).Nodup := by
  rw [emitUnit_asm]
  simp only [List.map_append]
  have hU : (uUndefSyms o m a).map (·.name) = (uRefNames o m).eraseDups.filter (· ∉ uDefNames o m a) := by
    simp only [uUndefSyms, List.map_map]; exact List.map_id' _
  have hD : (uFunSyms o m).map (·.name) ++ (uObjSyms o m).map (·.name) ++ (uCommSyms o m).map (·.name) ++
      (uStartSyms o m a).map (·.name) = uDefNames o m a := by simp only [uDefNames, List.map_append]
  rw [hU, hD]
  refine List.nodup_append.mpr ⟨?_, (nodup_eraseDups _).sublist List.filter_sublist, fun x hx y hy he => ?_⟩
  · rw [defNames_eq]
    refine List.nodup_append.mpr ⟨syms_comm_nodup hn, starts_nodup, fun x hx y hy he => ?_⟩
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with hx | hx
    · exact (syms_facts hn x hx).ne_start o q.1 he
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      exact (symLabel_facts hn (glob_ref (List.mem_filter.mp hg).1)).ne_start o q.1 he
  · subst he
    simp only [List.mem_filter, decide_eq_true_eq] at hy
    exact hy.2 hx

theorem text_section {p : Mx.Func × Nat}
    (hp : p ∈ m.funcs.zipIdx) :
    uSection o m a (.text, uText o m a) ∈ (emitUnit o m a).asm.sections ∧
    ∃ pre mid post, (uSection o m a (.text, uText o m a)).items = pre ++ [.kraken (.label (symLabel o p.1.name))] ++
      mid ++ [.kraken (.label (endLabel o p.2))] ++ post := by
  obtain ⟨X, Y, hXY⟩ := flatMap_split (fun (x : Mx.Func × Code) => EItem.ofCode x.2)
    (List.mem_map_of_mem (f := fun (x : Mx.Func × Nat) => (x.1, emitFunc o (funcNames m) x.2 x.1 (a x.1))) hp)
  have hT : uText o m a = X ++ EItem.ofCode (emitFunc o (funcNames m) p.2 p.1 (a p.1)) ++ Y := hXY
  have hE : emitFunc o (funcNames m) p.2 p.1 (a p.1) = aliasCode o p.2 p.1 ++ .label (symLabel o p.1.name) ::
      ((prologue (emitCtx o (funcNames m) p.2 p.1 (a p.1)).toFCtx p.1.params p.1.pflt ++
        jumpTo (blockLabel o p.2 p.1.entry) ++
        (blocksOf (emitCtx o (funcNames m) p.2 p.1 (a p.1)) 0 p.1.blocks).1 ++ (blocksOf (emitCtx o (funcNames m) p.2 p.1 (a p.1)) 0 p.1.blocks).2)
        ++ [.label (endLabel o p.2)]) := by
    rw [emitFunc_split]; simp [funcRest]
  generalize (prologue (emitCtx o (funcNames m) p.2 p.1 (a p.1)).toFCtx p.1.params p.1.pflt ++ jumpTo (blockLabel o p.2 p.1.entry) ++
        (blocksOf (emitCtx o (funcNames m) p.2 p.1 (a p.1)) 0 p.1.blocks).1 ++
        (blocksOf (emitCtx o (funcNames m) p.2 p.1 (a p.1)) 0 p.1.blocks).2) = M at hE
  have hmem : (Target.Link.SecKind.text, uText o m a) ∈ uParts o m a :=
    List.mem_filter.mpr ⟨by simp, ne_nil_isEmpty (by rw [hT, hE]; simp [EItem.ofCode])⟩
  refine ⟨uSection_mem hmem, ?_⟩
  have hOld : (EItem.dir (.label (startLabel o .text)) :: uText o m a).map EItem.toItem =
      (EItem.dir (.label (startLabel o .text)) :: (X ++ EItem.ofCode (aliasCode o p.2 p.1))).map EItem.toItem ++
      [.kraken (.label (symLabel o p.1.name))] ++
      ((EItem.ofCode M).map EItem.toItem ++ [.kraken (.label (endLabel o p.2))] ++ Y.map EItem.toItem) := by
    simp only [hT, hE, EItem.ofCode, List.map_append, List.map_cons, List.map_map, List.cons_append,
      List.append_assoc, List.nil_append, List.map_nil]
    rfl
  have hErase := uSection_erase o m a hmem
  rw [hOld] at hErase
  obtain ⟨A, B, hAB, hB⟩ := eraseCfi_split hErase
  obtain ⟨C, D, hCD, -⟩ := eraseCfi_split hB
  rw [hCD] at hAB
  obtain ⟨A', B', hAB', hB'⟩ := eraseLocs_split (by rw [hAB] :
    eraseLocs (uSection o m a (.text, uText o m a)).items = A ++ [_] ++ (C ++ [.kraken (.label (endLabel o p.2))] ++ D))
  obtain ⟨C', D', hCD', -⟩ := eraseLocs_split hB'
  exact ⟨A', C', D', by rw [hAB', hCD']; simp⟩

theorem data_section {x : DTriple} (hx : x ∈ uDefined m) :
    uSection o m a (x.2.2, uData o m x.2.2) ∈ (emitUnit o m a).asm.sections ∧
    ∃ pre post, (uSection o m a (x.2.2, uData o m x.2.2)).items = pre ++ [.align (Nat.log2 x.1.align) .explicit] ++ [] ++
      [.kraken (.label (symLabel o x.1.name))] ++ post := by
  have hk := (uDefined_mem hx).2.2.2
  obtain ⟨X, Y, hXY⟩ := flatMap_split (fun (y : DTriple) => emitGlobal o m y.1 y.2.1 (x.2.2 == .bss))
    ((List.mem_filter (p := fun y : DTriple => y.2.2 == x.2.2)).mpr ⟨hx, beq_self_eq_true _⟩)
  have hD : uData o m x.2.2 = X ++ emitGlobal o m x.1 x.2.1 (x.2.2 == .bss) ++ Y := hXY
  have hG : ∀ b, emitGlobal o m x.1 x.2.1 b = .align (Nat.log2 x.1.align) :: .dir (.label (symLabel o x.1.name)) ::
      ((if b then [EItem.zero (x.2.1.toList.map DataItem.size).sum] else x.2.1.toList.map (dataItem o m)) ++
        (if (x.2.1.toList.map DataItem.size).sum < x.1.size then
          [.zero (x.1.size - (x.2.1.toList.map DataItem.size).sum)] else [])) := by
    intro b; simp [emitGlobal]
  refine ⟨uSection_mem (a := a) (List.mem_filter.mpr ⟨?_, ne_nil_isEmpty ?_⟩), ?_⟩
  · have hall : ∀ k : Target.Link.SecKind, k ≠ .text → (k, uData o m k) ∈
        [(.text, uText o m a), (.rodata, uData o m .rodata), (.data, uData o m .data), (.bss, uData o m .bss)] := by
      intro k hk; cases k <;> simp_all
    exact hall _ hk
  · rw [hD, hG]; simp
  · obtain ⟨R, hR⟩ : ∃ R, emitGlobal o m x.1 x.2.1 (x.2.2 == .bss) =
        .align (Nat.log2 x.1.align) :: .dir (.label (symLabel o x.1.name)) :: R := ⟨_, hG _⟩
    refine ⟨(EItem.dir (.label (startLabel o x.2.2)) :: X).map EItem.toItem, (R ++ Y).map EItem.toItem, ?_⟩
    simp only [uSection, hk, ite_false, hD, hR, List.map_append, List.map_cons, List.cons_append, List.append_assoc,
      List.nil_append, EItem.toItem]

theorem visOf_ok (o : Opts) (u : Std.HashMap String Bool) (g : IR.SymRef) (d : Bool) :
    visOf o u g d = .default ∨ (visOf o u g d = .hidden ∧ binding g = .global) := by
  unfold visOf binding
  by_cases hi : g.internal = true
  · simp [hi]
  · simp only [hi, Bool.false_eq_true, if_false]
    split <;> (try split) <;> simp

theorem undefVis_ok (u : Std.HashMap String Bool) (r : Std.HashSet String) (n : String) :
    undefVis u r n = .default ∨ (undefVis u r n = .hidden ∧ (VerifiedAsm.Binding.global) = .global) := by
  unfold undefVis; split <;> simp

theorem symType_ne {t : VerifiedAsm.SymType} (h : t = .function ∨ t = .object ∨ t = .notype) : t ≠ .tlsObject := by
  rcases h with rfl | rfl | rfl <;> nofun

open VerifiedAsm.Names in
/-- **The `symbols` clause**. -/
theorem emitUnit_symbols (hn : NamesOk' o m) :
    ∀ s ∈ (emitUnit o m a).asm.symbols, SymbolOk (emitUnit o m a).asm s := by
  intro s hs
  have hs' := hs
  rw [emitUnit_asm] at hs'
  simp only [List.mem_append, uFunSyms, uObjSyms, uCommSyms, uStartSyms, uUndefSyms, List.mem_map] at hs'
  rcases hs' with (((⟨⟨f, fi⟩, hp, rfl⟩ | ⟨⟨g, items, k⟩, hx, rfl⟩) | ⟨g, hx, rfl⟩) | ⟨⟨k, es⟩, hx, rfl⟩) | ⟨n, hm, rfl⟩
  · have hf := symLabel_facts hn.toNamesOk (func_ref (o := o) (mem_zipIdx_fst hp))
    obtain ⟨hsec, pre, mid, post, hit⟩ := text_section (a := a) hp
    refine ⟨validName_of_plain hf.plain, hf.notReserved, hf.notLocal, not_mem_sectionNames hf.not_secLike, visOf_ok o (visIndex m) f.name true,
      symType_ne (.inl rfl), ⟨.text, mem_labelsOf_of hsec (by rw [hit]; simp), fun _ => rfl⟩, by decide, .inl rfl,
      _, hsec, pre, mid, post, hit⟩
  · have hf := symLabel_facts hn.toNamesOk (glob_ref (o := o) (uDefined_mem hx).1)
    obtain ⟨hsec, pre, post, hit⟩ := data_section (o := o) (a := a) hx
    obtain ⟨⟨j, hj, hj16⟩, hsz, -⟩ := hn.align g (uDefined_mem hx).1 _ (uDefined_mem hx).2.1
    have hl : Nat.log2 g.align = j := by rw [hj, Nat.log2_two_pow]
    refine ⟨validName_of_plain hf.plain, hf.notReserved, hf.notLocal, not_mem_sectionNames hf.not_secLike, visOf_ok o (visIndex m) g.name true,
      symType_ne (.inr (.inl rfl)), ⟨_, mem_labelsOf_of hsec (by rw [hit]; simp), fun h => nomatch h⟩,
      by rw [hl]; exact hj16, .inr ⟨_, hsec, pre, [], post, _, _, hit, Nat.le_refl _, fun _ h => nomatch h⟩, ?_⟩
    show g.size < 2 ^ 64
    omega
  · obtain ⟨hg, hc⟩ := List.mem_filter.mp hx
    have hf := symLabel_facts hn.toNamesOk (glob_ref (o := o) hg)
    have hint : g.name.internal = false := by
      simp only [isComm, Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.1.2
    obtain ⟨items, hi⟩ := Option.isSome_iff_exists.mp (by
      simp only [isComm, Bool.and_eq_true] at hc; exact hc.2)
    obtain ⟨⟨j, hj, hj16⟩, hsz, -⟩ := hn.align g hg items hi
    refine ⟨validName_of_plain hf.plain, hf.notReserved, hf.notLocal, not_mem_sectionNames hf.not_secLike,
      visOf_ok o (visIndex m) g.name true, symType_ne (.inr (.inl rfl)), by simp [binding, hint], rfl, by omega,
      j, hj, hj16⟩
  · refine ⟨validName_of_plain (startLabel_plain o k), startLabel_not_reserved o k, start_notLocal o k,
      not_mem_sectionNames (start_not_secLike o k), .inl rfl, symType_ne (.inr (.inr rfl)),
      ⟨_, mem_labelsOf_of (uSection_mem hx) (by simp only [uSection, List.map_cons]; split <;> (try subst_vars) <;> first | exact .head _ | (simp only [uTextItems, textItems]; exact .head _)), fun h => nomatch h⟩, by decide, .inl rfl, ?_⟩
    show 0 < 2 ^ 64
    decide
  · simp only [List.mem_filter, List.mem_eraseDups] at hm
    have hf := refName_facts hn hm.1
    exact ⟨validName_of_plain hf.plain, hf.notReserved, hf.notLocal, not_mem_sectionNames hf.not_secLike, undefVis_ok _ _ n,
      symType_ne (.inr (.inr rfl)), nofun⟩

/-- A label of the model's sections is a label of the emitted program. -/
theorem lower_label {l : String} : ∀ (pos : Nat) (es : List EItem) (x : Target.Link.SDir),
    x ∈ (EItem.lower pos es).2 → x.directive = .label l → l ∈ elabs es
  | _, [], x, h, _ => by simp [EItem.lower] at h
  | pos, e :: es, x, h, hl => by
    rw [show e :: es = [e] ++ es from rfl, elabs_append, List.mem_append]
    cases e with
    | dir d =>
      simp only [EItem.lower, List.mem_cons] at h
      rcases h with rfl | h
      · simp only at hl; subst hl; exact .inl (by simp [elabs, EItem.toItem, itemLabel])
      · exact .inr (lower_label _ es x h hl)
    | zero n =>
      simp only [EItem.lower, List.mem_cons] at h
      rcases h with rfl | h
      · simp [Target.Link.blank] at hl
      · exact .inr (lower_label _ es x h hl)
    | align k =>
      simp only [EItem.lower, List.mem_cons] at h
      rcases h with rfl | h
      · simp [Target.Link.blank] at hl
      · exact .inr (lower_label _ es x h hl)

theorem model_label {s : ObjSection} (hs : s ∈ (emitUnit o m a).sections) {x : Target.Link.SDir}
    (hx : x ∈ s.dirs) {l : String} (hl : x.directive = .label l) :
    l ∈ (labelsOf (emitUnit o m a).asm).map (·.1) := by
  rw [emitUnit_labels]
  simp only [emitUnit, List.map_map, List.mem_map] at hs
  obtain ⟨⟨k, es⟩, hk, rfl⟩ := hs
  have hm := lower_label 0 _ x hx hl
  rw [show EItem.dir (.label (startLabel o k)) :: es = [EItem.dir (.label (startLabel o k))] ++ es from rfl,
    elabs_append, List.mem_append] at hm
  refine List.mem_flatMap.mpr ⟨(k, es), hk, ?_⟩
  rcases hm with hm | hm
  · simp [elabs, EItem.toItem, itemLabel] at hm; exact hm ▸ List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ hm

/-- **No section labels a common symbol** (`commLabelFree`, which `emit`
checks): a label of the emitted program of a name that is not a local
label's is a symbol defined at it, and a common global's symbol, of the
same name, is defined as a common one; symbols are named once. -/
theorem emitUnit_commLabelFree (hn : NamesOk o m) : commLabelFree o m (emitUnit o m a).sections = true := by
  unfold commLabelFree
  simp only [Bool.or_eq_true]
  refine .inr (List.all_eq_true.mpr fun s hs => List.all_eq_true.mpr fun x hx => ?_)
  split
  · next l hl =>
    simp only [Bool.not_eq_true', Std.HashSet.contains_ofList]
    cases hc : ((m.globals.filter isComm).map (symLabel o ·.name)).contains l
    · rfl
    · exfalso
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.elem_iff.mp hc)
      obtain ⟨hgm, hgc⟩ := List.mem_filter.mp hg
      have hf := symLabel_facts hn (glob_ref (o := o) hgm)
      obtain ⟨-, -, -, hsym⟩ := emitUnit_labelsOk (a := a) hn _ (model_label hs hx hl)
      obtain ⟨sy, hsy, hname, size, k, hd⟩ := hsym hf.notLocal
      have := eq_of_nodup_map' (emitUnit_symbolsNodup (a := a) hn) hsy (mem_commSyms (o := o) (a := a) hgm hgc) hname
      rw [this] at hd; cases hd
  · rfl

end symbolTable

/-! ## The residual, and `Emit.total` -/

/-- **`EmitResidual`, discharged**: on an `Mx.Ok` unit satisfying
`NamesOk'`, the clauses of `CheckOk` that `NamesOk` alone does not give. -/
theorem emitResidual {o : Opts} {m : Mx.Unit} {al : Mx.Func → Assignment} (hok : Mx.Unit.Ok m) (hn : NamesOk' o m) :
    EmitResidual o m al where
  text := emitUnit_text hok hn.toNamesOk
  labelsNodup := emitUnit_labelsNodup hok hn.toNamesOk
  labels := emitUnit_labelsOk hn.toNamesOk
  symbolsNodup := emitUnit_symbolsNodup hn.toNamesOk
  symbols := emitUnit_symbols hn

/-- **`Emit.total`**: from the checker's specification on emission's
fragment (`CheckSpec`, requested from the asm library), emission succeeds
on every `Mx.Ok` unit satisfying `NamesOk'` and emission's checks
(`unitChecks`, a premise here, which `Main.total_intake` discharges) with
no dynamic-stack instruction (`Emit.NoDynForms`, the interim condition:
`emit` refuses every other unit). -/
theorem Emit.total' (hspec : CheckSpec) {o : Opts} {m : Mx.Unit} {al : Mx.Func → Assignment} :
    Mx.Unit.Ok m → NamesOk' o m → unitChecks m (emitUnit o m al).sections = true → Emit.NoDynForms m →
      ∃ obj, emit o m al = .ok obj :=
  fun hok hn hc hd =>
    Emit.total hspec hok hn.toNamesOk (emitResidual hok hn) hc (emitUnit_commLabelFree hn.toNamesOk) hd

end VerifiedCC.Proof.Emit
