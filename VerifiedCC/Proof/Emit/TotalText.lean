/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.TotalOk

namespace VerifiedCC.Proof.Emit
open VerifiedCC.Backend.X64 VerifiedCC.Compile VerifiedCC.IR
open LeanX86Asm (Item Symbol Section SectionName Program x86_64 Pos)

/-- An instruction the checker accepts, its names satisfying `R`. -/
def InsOk (R : String → Prop) (i : _root_.Instr) : Prop :=
  LeanX86Asm.X86.instrIssues i = [] ∧ LeanX86Asm.X86.instrModRefs i = [] ∧
    LeanX86Asm.X86.instrPltRefs i = [] ∧ LeanX86Asm.X86.instrDiffs i = [] ∧
    ∀ l ∈ LeanX86Asm.X86.instrRefs i, R l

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
  leaLabel, relTo, LeanX86Asm.X86.instrIssues, LeanX86Asm.X86.instrConsts, LeanX86Asm.X86.operation,
  LeanX86Asm.X86.rm, LeanX86Asm.X86.addr, LeanX86Asm.X86.operand, LeanX86Asm.X86.count,
  LeanX86Asm.X86.target, LeanX86Asm.X86.constIssues, LeanX86Asm.X86.simpleShape, LeanX86Asm.X86.modIssues,
  LeanX86Asm.X86.fieldIssues, LeanX86Asm.X86.tlsRelaxIssues, LeanX86Asm.X86.constMods,
  LeanX86Asm.X86.instrModRefs, LeanX86Asm.X86.instrPltRefs, LeanX86Asm.X86.instrDiffs,
  LeanX86Asm.X86.instrRefs, LeanX86Asm.X86.branchLabels, LeanX86Asm.X86.constRefs, LeanX86Asm.X86.isTarget,
  LeanX86Asm.X86.isAtom, LeanX86Asm.X86.branchModIssues, w64_ne_8, w64_ne_16, w64_ne_32])

section builders
variable {R : String → Prop}

theorem movImm_ok {A : Reg64} {v : BitVec 64} (h : v ≠ immSpecial) : DOk R (movImm A v) := by
  dir_ok; exact ofBitVec_ne_min h

theorem ldImm_ok (A : Reg64) (v : BitVec 64) : ICode R (ldImm A v) := by
  unfold ldImm
  split
  · next h =>
    subst h
    simp only [ICode_cons, ICode_nil, and_true]
    exact ⟨movImm_ok (by decide), by dir_ok⟩
  · next h => simp only [ICode_cons, ICode_nil, and_true]; exact movImm_ok h

theorem movReg_ok (A S : Reg64) : DOk R (movReg A S) := by dir_ok

theorem leaRsp_ok {A : Reg64} {n : Nat} (hn : n < 2 ^ 63) : ICode R (leaRsp A n) := by
  unfold leaRsp
  split
  · next h => simp only [ICode_cons, ICode_nil, and_true]; dir_ok; exact ofInt_ne_min h
  · simp only [ICode_cons, ICode_nil, and_true]
    exact ⟨movImm_ok (ofBitVec_ofNat_ne hn), by dir_ok⟩

theorem ldRsp_ok {A : Reg64} {n : Nat} (hn : n < 2 ^ 63) : ICode R (ldRsp A n) := by
  unfold ldRsp
  split
  · next h => simp only [ICode_cons, ICode_nil, and_true]; dir_ok; exact ofInt_ne_min h
  · simp only [ICode_cons, ICode_nil, and_true]
    exact ⟨movImm_ok (ofBitVec_ofNat_ne hn), by dir_ok⟩

theorem stRsp_ok {A : Reg64} {n : Nat} (hn : n < 2 ^ 63) : ICode R (stRsp n A) := by
  unfold stRsp
  split
  · next h => simp only [ICode_cons, ICode_nil, and_true]; dir_ok; exact ofInt_ne_min h
  · simp only [ICode_cons, ICode_nil, and_true]
    exact ⟨movImm_ok (ofBitVec_ofNat_ne hn), by dir_ok⟩

theorem rspOff_lt {fr : Frame} (h : fr.size < 2 ^ 63) (o : Nat) : fr.rspOff o < 2 ^ 63 :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) h

theorem ldV_ok {c : FCtx} (h : c.fr.size < 2 ^ 63) (A : Reg64) (v : Mx.VReg) : ICode R (c.ldV A v) := by
  unfold FCtx.ldV
  split
  · simp only [ICode_cons, ICode_nil, and_true]; exact movReg_ok _ _
  · exact ldRsp_ok (rspOff_lt h _)

theorem stV_ok {c : FCtx} (h : c.fr.size < 2 ^ 63) (v : Mx.VReg) (A : Reg64) : ICode R (c.stV v A) := by
  unfold FCtx.stV
  split
  · simp only [ICode_cons, ICode_nil, and_true]; exact movReg_ok _ _
  · exact stRsp_ok (rspOff_lt h _)

theorem zext_ok (w : Bits) (A : Reg64) : ICode R (zext w A) := by
  cases w <;> simp only [zext, ICode_cons, ICode_nil, and_true] <;> dir_ok

theorem growStep_ok {k : Nat} (hk : k ≤ guardSize) : ICode R (growStep k) := by
  simp only [growStep, ICode_cons, ICode_nil, and_true]
  refine ⟨?_, by dir_ok⟩
  dir_ok; exact ofNat_ne_min (by unfold guardSize at hk; omega)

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
                  dir_ok; exact ofNat_ne_min (by unfold shrinkMax at h; omega)
    · next h =>
      rw [ICode_cons]
      refine ⟨?_, ih _ (by unfold shrinkMax at *; omega)⟩
      dir_ok; exact ofNat_ne_min (by unfold shrinkMax; omega)

theorem prologue_ok {c : FCtx} (h : c.fr.size < 2 ^ 63) (ps : List (Bits × Mx.VReg)) : ICode R (prologue c ps) := by
  simp only [prologue, ICode_append]
  refine ⟨⟨grow_ok _, ICode_flatMap fun x _ => stRsp_ok (rspOff_lt h _)⟩, ICode_flatMap fun x _ => ?_⟩
  simp only [ICode_cons, ICode_append]
  exact ⟨⟨movReg_ok _ _, zext_ok _ _⟩, stV_ok h _ _⟩

theorem epilogue_ok {c : FCtx} (h : c.fr.size < 2 ^ 63) : ICode R (epilogue c) := by
  simp only [epilogue, ICode_append, ICode_cons, ICode_nil, and_true]
  exact ⟨⟨ICode_flatMap fun x _ => ldRsp_ok (rspOff_lt h _), shrink_ok _⟩, by dir_ok⟩

theorem argExt_ok (a : Mx.Arg) (A : Reg64) : ICode R (argExt a A) := by
  unfold argExt
  split <;> first | exact ICode_nil | exact zext_ok _ _ | (simp only [ICode_cons, ICode_nil, and_true]; dir_ok)

theorem argMoves_ok {c : FCtx} (h : c.fr.size < 2 ^ 63) (args : List Mx.Arg) : ICode R (argMoves c args) :=
  ICode_flatMap fun _ _ => ICode_append.mpr ⟨ldV_ok h _ _, argExt_ok _ _⟩

theorem callRet_ok {c : FCtx} (h : c.fr.size < 2 ^ 63) (r : Option (Bits × Mx.VReg)) : ICode R (callRet c r) := by
  unfold callRet
  split
  · exact ICode_append.mpr ⟨zext_ok _ _, stV_ok h _ _⟩
  · exact ICode_nil

theorem callIndSeq_ok {c : FCtx} (h : c.fr.size < 2 ^ 63) (f : Mx.VReg) (args : List Mx.Arg)
    (r : Option (Bits × Mx.VReg)) : ICode R (callIndSeq c f args r) := by
  simp only [callIndSeq, ICode_append, ICode_cons, ICode_nil, and_true]
  exact ⟨⟨⟨argMoves_ok h _, ldV_ok h _ _⟩, by dir_ok⟩, callRet_ok h _⟩

theorem callSeq_ok {c : FCtx} (h : c.fr.size < 2 ^ 63) {l : String} (hl : R l) (args : List Mx.Arg)
    (r : Option (Bits × Mx.VReg)) : ICode R (callSeq c l args r) := by
  simp only [callSeq, ICode_append, ICode_cons, ICode_nil, and_true]
  exact ⟨⟨argMoves_ok h _, by dir_ok; exact hl⟩, callRet_ok h _⟩

theorem addr_ok {c : SCtx} (h : c.fr.size < 2 ^ 63) {a : Mx.Addr}
    (hs : ∀ g ∈ addrSyms a, R (symLabel c.o g)) : ICode R (c.addr a) := by
  unfold SCtx.addr
  simp only [ICode_append]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · split
    · exact ldV_ok (c := c.toFCtx) h _ _
    · exact leaRsp_ok (rspOff_lt h _)
    · next g hb =>
      simp only [ICode_cons, ICode_nil, and_true]
      dir_ok; exact hs g (by simp [addrSyms, hb])
  · split
    · simp only [ICode_append, ICode_cons, ICode_nil, and_true]
      exact ⟨ldV_ok (c := c.toFCtx) h _ _, by dir_ok⟩
    · exact ICode_nil
  · split
    · exact ICode_nil
    · split
      · next hf => simp only [ICode_cons, ICode_nil, and_true]; dir_ok; exact ofInt_ne_min hf
      · simp only [ICode_append, ICode_cons, ICode_nil, and_true]
        exact ⟨ldImm_ok _ _, by dir_ok⟩

theorem loadAt_ok (w : Bits) (A : Reg64) : ICode R (loadAt w A) := by
  cases w <;> simp only [loadAt, ICode_cons, ICode_nil, and_true] <;> dir_ok

theorem storeAt_ok (w : Bits) : ICode R (storeAt w) := by
  cases w <;> simp only [storeAt, ICode_cons, ICode_nil, and_true] <;> dir_ok

theorem sextRax_ok (w : Bits) : ICode R (sextRax w) := by
  cases w <;> simp only [sextRax, ICode_cons, ICode_nil, and_true] <;> first | trivial | dir_ok

theorem ldOp_ok {c : SCtx} (h : c.fr.size < 2 ^ 63) (w : Bits) (A : Reg64) {o : Mx.Opnd}
    (hs : ∀ g ∈ opndSyms o, R (symLabel c.o g)) : ICode R (c.ldOp w A o) := by
  cases o with
  | reg v => exact ldV_ok (c := c.toFCtx) h _ _
  | imm v => exact ldImm_ok _ _
  | mem a => exact ICode_append.mpr ⟨addr_ok h hs, loadAt_ok _ _⟩

theorem zextSmall_ok (w : Bits) : ICode R (aluCore.zextSmall w) := by
  cases w <;> simp only [aluCore.zextSmall] <;> first | exact zext_ok _ _ | exact ICode_nil

theorem aluCore_ok' (op : Mx.Alu) (w : Bits) : ICode R (aluCore op w) := by
  cases op <;> cases w <;>
    simp only [aluCore, aluCore.zextSmall, zext, kw, ICode_append, ICode_cons, ICode_nil, and_true] <;>
    first | trivial | dir_ok

theorem divCore_ok' (sg : Bool) (w : Bits) : ICode R (divCore sg w) := by
  cases sg <;> cases w <;>
    simp only [divCore, zext, reduceCtorEq, ite_true, ite_false, Bool.false_eq_true, rw,
      ICode_append, ICode_cons, ICode_nil, and_true, and_self] <;>
    dir_ok

theorem shiftCore_ok' (op : Mx.ShiftOp) (w : Bits) : ICode R (shiftCore op w) := by
  cases op <;> cases w <;>
    simp only [shiftCore, aluCore.zextSmall, zext, kw, ICode_append, ICode_cons, ICode_nil, and_true] <;>
    first | trivial | dir_ok

theorem cmpCore_ok (w : Bits) : ICode R (cmpCore w) := by
  cases w <;> simp only [cmpCore, kw, ICode_cons, ICode_nil, and_true] <;> dir_ok

theorem instr_ok {c : SCtx} (h : c.fr.size < 2 ^ 63) {i : Mx.Instr}
    (hs : ∀ g ∈ instrSyms i, R (symLabel c.o g)) : ICode R (c.instr i) := by
  have ld := ldV_ok (R := R) (c := c.toFCtx) h
  have st := stV_ok (R := R) (c := c.toFCtx) h
  cases i with
  | mov w d src =>
    exact ICode_append.mpr ⟨ICode_append.mpr ⟨ldOp_ok h _ _ hs, zext_ok _ _⟩, st _ _⟩
  | store w a src =>
    simp only [instrSyms, List.mem_append] at hs
    exact ICode_append.mpr ⟨ICode_append.mpr ⟨ldOp_ok h _ _ (fun g hg => hs g (.inr hg)),
      addr_ok h (fun g hg => hs g (.inl hg))⟩, storeAt_ok _⟩
  | movx e w d src =>
    refine ICode_append.mpr ⟨ICode_append.mpr ⟨ldOp_ok h _ _ hs, ?_⟩, st _ _⟩
    cases e
    · exact zext_ok _ _
    · exact sextRax_ok _
  | lea d a => exact ICode_append.mpr ⟨addr_ok h hs, st _ _⟩
  | alu op w d a b =>
    exact ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ldOp_ok h _ _ hs, ld _ _⟩, aluCore_ok' _ _⟩, st _ _⟩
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
    exact ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ldOp_ok h _ _ hs, ld _ _⟩, shiftCore_ok' _ _⟩, st _ _⟩
  | setcc w cc d a b =>
    refine ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr ⟨ICode_append.mpr
      ⟨ldOp_ok h _ _ hs, ld _ _⟩, cmpCore_ok _⟩, ?_⟩, zext_ok _ _⟩, st _ _⟩
    simp only [ICode_cons, ICode_nil, and_true]; dir_ok
  | call f args ret => exact callSeq_ok (c := c.toFCtx) h (hs f (by simp [instrSyms])) _ _
  | callInd f args ret => exact callIndSeq_ok (c := c.toFCtx) h _ _ _

theorem jumpTo_ok {l : String} (hl : R l) : ICode R (jumpTo l) := by
  simp only [jumpTo, ICode_cons, ICode_nil, and_true]
  exact ⟨by dir_ok; exact hl, by dir_ok⟩

theorem edgeMoves_ok {c : SCtx} (h : c.fr.size < 2 ^ 63) (e : Mx.Edge) : ICode R (c.edgeMoves e) := by
  unfold SCtx.edgeMoves Frame.edgeOff
  exact ICode_append.mpr ⟨ICode_flatMap fun _ _ => ICode_append.mpr ⟨ldV_ok (c := c.toFCtx) h _ _,
      stRsp_ok (rspOff_lt h _)⟩,
    ICode_flatMap fun _ _ => ICode_append.mpr ⟨ldRsp_ok (rspOff_lt h _), stV_ok (c := c.toFCtx) h _ _⟩⟩

theorem edge_ok {c : SCtx} (h : c.fr.size < 2 ^ 63) {e : Mx.Edge} (he : R (blockLabel c.o c.fi e.target)) :
    ICode R (c.edge e) :=
  ICode_append.mpr ⟨edgeMoves_ok h e, jumpTo_ok he⟩

@[simp] theorem CodeOk_nil : CodeOk R [] := fun _ h => nomatch h
@[simp] theorem CodeOk_cons {d : Directive} {c : Code} : CodeOk R (d :: c) ↔ DirOk R d ∧ CodeOk R c := by
  simp [CodeOk]
@[simp] theorem CodeOk_append {a b : Code} : CodeOk R (a ++ b) ↔ CodeOk R a ∧ CodeOk R b := by
  simp [CodeOk, or_imp, forall_and]

/-- A terminator's code, and its trampolines. -/
theorem term_ok {c : SCtx} (h : c.fr.size < 2 ^ 63) (n : Nat) {t : Mx.Term}
    (hs : ∀ g ∈ termSyms t, R (symLabel c.o g)) (he : ∀ e ∈ t.edges, R (blockLabel c.o c.fi e.target))
    (ht : ∀ k, (.label (trampLabel c.o c.fi k) : Directive) ∈ (c.term n t).2 → R (trampLabel c.o c.fi k)) :
    ICode R (c.term n t).1 ∧ CodeOk R (c.term n t).2 := by
  cases t with
  | jmp e => exact ⟨edge_ok h (he e (by simp [Mx.Term.edges])), CodeOk_nil⟩
  | ret v =>
    refine ⟨ICode_append.mpr ⟨?_, epilogue_ok (c := c.toFCtx) h⟩, CodeOk_nil⟩
    cases v
    · exact ICode_nil
    · exact ldV_ok (c := c.toFCtx) h _ _
  | br w cc a b tt ff =>
    have htr : ∀ (e : Mx.Edge) (k : Nat), e ∈ [tt, ff] →
        (∀ d ∈ (if e.args.isEmpty then [] else (.label (trampLabel c.o c.fi k) : Directive) :: c.edge e),
          d ∈ (c.term n (.br w cc a b tt ff)).2) →
        R (c.edgeLabel e k) ∧ CodeOk R (if e.args.isEmpty then [] else .label (trampLabel c.o c.fi k) :: c.edge e) := by
      intro e k hm hsub
      unfold SCtx.edgeLabel
      split
      · next hE => simp only [hE, ite_true, CodeOk_nil, and_true]; exact he e (by simpa [Mx.Term.edges] using hm)
      · next hE =>
        simp only [hE, ite_false, Bool.false_eq_true, CodeOk_cons]
        refine ⟨ht k (hsub _ (by simp [hE])), trivial, ?_⟩
        exact (edge_ok h (he e (by simpa [Mx.Term.edges] using hm))).codeOk
    have h1 := htr tt n (by simp) (fun d hd => by simp only [SCtx.term, List.mem_append]; exact .inl hd)
    have h2 := htr ff (n + 1) (by simp) (fun d hd => by simp only [SCtx.term, List.mem_append]; exact .inr hd)
    refine ⟨?_, ?_⟩
    · simp only [SCtx.term, ICode_append, ICode_cons, ICode_nil, and_true]
      refine ⟨⟨⟨⟨⟨by dir_ok; exact h1.1, by dir_ok; exact h2.1⟩, ldOp_ok h _ _ hs⟩, ldV_ok (c := c.toFCtx) h _ _⟩,
        cmpCore_ok _⟩, by dir_ok, by dir_ok⟩
    · simp only [SCtx.term, CodeOk_append]
      exact ⟨h1.2, h2.2⟩

end builders

/-! ## A function's code -/

/-- The context `emitFunc` emits a function in. -/
def emitCtx (o : Opts) (fi : Nat) (f : Mx.Func) (a : Assignment) : SCtx :=
  { fr := Frame.ofFunc f a, a, o, fi, params := fun l => ((f.blocks.lookup l).map (·.params)).getD [] }

/-- The blocks of a function and their trampolines, the trampolines of
the block at position `k` numbered from `n + 2 k`. -/
def blocksOf (c : SCtx) : Nat → List (IR.Label × Mx.Block) → Code × Code
  | _, [] => ([], [])
  | n, (l, b) :: bs =>
    ([.label (blockLabel c.o c.fi l)] ++ b.body.flatMap c.instr ++ (c.term n b.term).1 ++ (blocksOf c (n + 2) bs).1,
      (c.term n b.term).2 ++ (blocksOf c (n + 2) bs).2)

theorem foldl_blocks (c : SCtx) (F : Code × Code × Nat → IR.Label × Mx.Block → Code × Code × Nat)
    (hF : ∀ x y n l b, F (x, y, n) (l, b) =
      (x ++ [.label (blockLabel c.o c.fi l)] ++ b.body.flatMap c.instr ++ (c.term n b.term).1,
        y ++ (c.term n b.term).2, n + 2)) :
    ∀ (bs : List (IR.Label × Mx.Block)) (x y : Code) (n : Nat),
    bs.foldl F (x, y, n) = (x ++ (blocksOf c n bs).1, y ++ (blocksOf c n bs).2, n + 2 * bs.length)
  | [], x, y, n => by simp [blocksOf]
  | (l, b) :: bs, x, y, n => by
    rw [List.foldl_cons, hF, foldl_blocks c F hF bs]
    simp only [blocksOf, List.append_assoc, List.length_cons, Prod.mk.injEq, true_and]
    omega

theorem emitFunc_eq (o : Opts) (fi : Nat) (f : Mx.Func) (a : Assignment) :
    emitFunc o fi f a = [.label (symLabel o f.name)] ++ prologue (emitCtx o fi f a).toFCtx f.params ++
      jumpTo (blockLabel o fi f.entry) ++ (blocksOf (emitCtx o fi f a) 0 f.blocks).1 ++
      (blocksOf (emitCtx o fi f a) 0 f.blocks).2 ++ [.label (endLabel o fi)] := by
  unfold emitFunc
  dsimp only
  rw [foldl_blocks (emitCtx o fi f a) _ (fun _ _ _ _ _ => rfl)]
  simp only [List.nil_append]
  rfl

theorem blocksOf_ok {R : String → Prop} {c : SCtx} (h : c.fr.size < 2 ^ 63) :
    ∀ (n : Nat) (bs : List (IR.Label × Mx.Block)),
    (∀ lb ∈ bs, ∀ i ∈ lb.2.body, ∀ g ∈ instrSyms i, R (symLabel c.o g)) →
    (∀ lb ∈ bs, ∀ g ∈ termSyms lb.2.term, R (symLabel c.o g)) →
    (∀ lb ∈ bs, ∀ e ∈ lb.2.term.edges, R (blockLabel c.o c.fi e.target)) →
    (∀ l, (.label l : Directive) ∈ (blocksOf c n bs).2 → R l) →
    CodeOk R (blocksOf c n bs).1 ∧ CodeOk R (blocksOf c n bs).2
  | _, [], _, _, _, _ => ⟨CodeOk_nil, CodeOk_nil⟩
  | n, (l, b) :: bs, hi, hs, he, ht => by
    have ih := blocksOf_ok h (n + 2) bs (fun lb hm => hi lb (.tail _ hm)) (fun lb hm => hs lb (.tail _ hm))
      (fun lb hm => he lb (.tail _ hm)) (fun l hl => ht l (by simp only [blocksOf, List.mem_append]; exact .inr hl))
    have ht' := term_ok (R := R) h n (t := b.term) (hs _ (.head _)) (he _ (.head _))
      (fun k hk => ht _ (by simp only [blocksOf, List.mem_append]; exact .inl hk))
    simp only [blocksOf, CodeOk_append, CodeOk_cons, CodeOk_nil, and_true]
    refine ⟨⟨⟨⟨trivial, ?_⟩, ht'.1.codeOk⟩, ih.1⟩, ht'.2, ih.2⟩
    exact (ICode_flatMap fun i hi' => instr_ok h (hi _ (.head _) i hi')).codeOk

/-- The names a function's code refers to: labels it defines, and the
labels of symbols it names. -/
def FuncRef (o : Opts) (m : Mx.Unit) (code : Code) (l : String) : Prop :=
  (.label l : Directive) ∈ code ∨ ∃ g ∈ unitRefs o m, l = symLabel o g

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
the function or the label of one of the unit's symbols. -/
theorem emitFunc_ok {o : Opts} {m : Mx.Unit} {fi : Nat} {f : Mx.Func} {a : Assignment}
    (hf : f ∈ m.funcs) (hok : f.Ok) (hn : NamesOk o m) (hsz : (Frame.ofFunc f a).size < 2 ^ 63) :
    CodeOk (FuncRef o m (emitFunc o fi f a)) (emitFunc o fi f a) := by
  generalize hRd : FuncRef o m (emitFunc o fi f a) = R
  have hR : ∀ l, (.label l : Directive) ∈ emitFunc o fi f a → R l :=
    fun l hl => hRd ▸ .inl hl
  have hsym : ∀ g ∈ unitRefs o m, R (symLabel o g) := fun g hg => hRd ▸ .inr ⟨g, hg, rfl⟩
  have hblk : ∀ l ∈ f.blocks.map (·.1), R (blockLabel o fi l) := by
    intro l hl
    apply hR
    rw [emitFunc_eq]
    simp only [List.mem_append]
    exact .inl (.inl (.inr (mem_blocksOf_label (c := emitCtx o fi f a) (n := 0) hl)))
  have h : (emitCtx o fi f a).fr.size < 2 ^ 63 := hsz
  have hb := blocksOf_ok (R := R) h 0 f.blocks
    (fun lb hlb i hi g hg => hsym g ((hn.refs f hf lb hlb).1 i hi g hg))
    (fun lb hlb g hg => hsym g ((hn.refs f hf lb hlb).2 g hg))
    (fun lb hlb e he => hblk _ (block_target (hok.edges lb hlb e he)))
    (fun l hl => hR l (by rw [emitFunc_eq]; simp only [List.mem_append]; exact .inl (.inr hl)))
  rw [emitFunc_eq]
  simp only [CodeOk_append, CodeOk_cons, CodeOk_nil, and_true]
  exact ⟨⟨⟨⟨⟨trivial, (prologue_ok (c := (emitCtx o fi f a).toFCtx) h _).codeOk⟩,
    (jumpTo_ok (hblk _ (block_entry hok))).codeOk⟩, hb.1⟩, hb.2⟩, trivial⟩

/-! ## Label strings -/

theorem toString_str (s : String) : toString s = s := rfl
theorem lv_toList : ".Lv".toList = ['.', 'L', 'v'] := by decide
theorem us_toList : "_".toList = ['_'] := by decide
theorem ust_toList : "_t".toList = ['_', 't'] := by decide
theorem uend_toList : "_end".toList = ['_', 'e', 'n', 'd'] := by decide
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

theorem endLabel_toList (o : Opts) (fi : Nat) : (endLabel o fi).toList =
    ['.', 'L', 'v'] ++ (encTag o.unitTag).toList ++ '_' :: D fi ++ '_' :: ['e', 'n', 'd'] := by
  simp [endLabel, String.toList_append, Nat.toString_eq_repr, Nat.toList_repr, toString_str, lv_toList, us_toList,
    uend_toList]

theorem startLabel_toList (o : Opts) (k : Target.Link.SecKind) : (startLabel o k).toList =
    ['_', '_', 'v', 'c', 'c', '_'] ++ (secTag k).toList ++ ['.', 'L', 'v'] ++ (encTag o.unitTag).toList := by
  simp [startLabel, String.toList_append, toString_str, vcc_toList, lv_toList]

theorem symLabel_toList (o : Opts) (g : SymRef) : (symLabel o g).toList =
    if g.internal then o.unitTag.toList ++ '.' :: g.name.toList else g.name.toList := by
  unfold symLabel; split <;> simp [String.toList_append, dot_toList]

/-- The labels local to a function. -/
inductive LocalLbl where
  | blk (fi l : Nat)
  | tramp (fi n : Nat)
  | fin (fi : Nat)
  deriving DecidableEq

def LocalLbl.fi : LocalLbl → Nat
  | .blk fi _ | .tramp fi _ | .fin fi => fi

def LocalLbl.tail : LocalLbl → List Char
  | .blk _ l => D l
  | .tramp _ n => 't' :: D n
  | .fin _ => ['e', 'n', 'd']

def LocalLbl.str (o : Opts) : LocalLbl → String
  | .blk fi l => blockLabel o fi l
  | .tramp fi n => trampLabel o fi n
  | .fin fi => endLabel o fi

theorem LocalLbl.str_toList (o : Opts) (x : LocalLbl) :
    (x.str o).toList = ['.', 'L', 'v'] ++ (encTag o.unitTag).toList ++ '_' :: D x.fi ++ '_' :: x.tail := by
  cases x <;> simp only [LocalLbl.str, LocalLbl.fi, LocalLbl.tail, blockLabel_toList, trampLabel_toList,
    endLabel_toList]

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

/-! ## Plain names -/

section plain
open LeanX86Asm.Names

theorem char_eq_iff (a b : Char) : a = b ↔ a.toNat = b.toNat :=
  ⟨fun h => h ▸ rfl, fun h => Char.ext (UInt32.toNat_inj.mp h)⟩

theorem plainChar_ok {c : Char} (h : isPlainChar c = true) : (!isControl c && c != '@') = true := by
  simp only [isPlainChar, isAsciiAlpha, isAsciiDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Char.le_def, UInt32.le_iff_toNat_le, char_eq_iff] at h
  simp only [isControl, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
    bne_iff_ne, ne_eq, beq_eq_false_iff_ne, char_eq_iff]
  simp at h ⊢
  omega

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

theorem isPlain_of {s : String} {c : Char} {cs : List Char} (h : s.toList = c :: cs)
    (hc : (isAsciiAlpha c || c == '_' || (c == '.' && cs.head? == some 'L')) = true)
    (hcs : ∀ x ∈ cs, isPlainChar x = true) : isPlain s = true := by
  unfold isPlain; rw [h]; simp only [hc, Bool.true_and]; exact List.all_eq_true.mpr hcs

theorem isPlain_iff {s : String} : isPlain s = true ↔ ∃ c cs, s.toList = c :: cs ∧
    (isAsciiAlpha c || c == '_' || (c == '.' && cs.head? == some 'L')) = true ∧ ∀ x ∈ cs, isPlainChar x = true := by
  unfold isPlain
  cases h : s.toList with
  | nil => simp
  | cons c cs =>
    simp only [List.all_eq_true, Bool.and_eq_true, List.cons.injEq]
    exact ⟨fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨h1, h2⟩, h3⟩ => h1 ▸ h2 ▸ h3⟩

theorem plain_chars {s : String} (h : isPlain s = true) : ∀ x ∈ s.toList, isPlainChar x = true := by
  obtain ⟨c, cs, hs, hc, hcs⟩ := isPlain_iff.mp h
  rw [hs]; intro x hx
  cases hx with
  | head =>
    simp only [isAsciiAlpha, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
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
  exact List.all_eq_true.mpr fun x hx => plainChar_ok (plain_chars h x hx)

theorem LocalLbl.plain (o : Opts) (x : LocalLbl) : isPlain (x.str o) = true := by
  have h : (x.str o).toList = '.' :: ('L' :: 'v' :: ((encTag o.unitTag).toList ++ '_' :: (D x.fi ++ '_' :: x.tail))) := by
    rw [LocalLbl.str_toList]; simp
  refine isPlain_of h (by simp [isAsciiAlpha]) ?_
  simp only [List.forall_mem_cons, List.forall_mem_append]
  refine ⟨by decide, by decide, fun _ hc => encTag_plain hc, by decide, fun _ hc => D_plain hc, by decide, ?_⟩
  cases x <;> simp only [LocalLbl.tail, List.forall_mem_cons, List.forall_mem_nil] <;>
    first | exact fun _ hc => D_plain hc | exact ⟨by decide, fun _ hc => D_plain hc⟩ | decide

end plain

end VerifiedCC.Proof.Emit
