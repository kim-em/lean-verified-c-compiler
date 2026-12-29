/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AllocNullOr
import TrackerTheorems.VCG.Examples.Dynalloc
import TrackerTheorems.VCG.Examples.HeapAssignPtr
import TrackerTheorems.Logic.CallIn

/-!
# nauty.c:576 and :736 by `reach_vcg_iteAllocNullOr`

`ALLOCS(x, y)` is `malloc((size_t)(x)*(size_t)(y))` (nauty.h:1262):

    if ((tcnode_this = (TCNODE*)ALLOCS(1, sizeof(TCNODE))) == NULL ||
        (tcnode_this->tcellptr = (set*)ALLOCS(alloc_m, sizeof(set))) == NULL)
        alloc_error("tcell");

* `stmt576_eq`, `stmt736_eq`: the frontend's tree of nauty
  (`TrackerTheorems.NautyCanonIO.nauty`) has this `if` at nauty.c:576 in
  `firstpathnode0` (function 521) and at :736 in `othernode0` (function
  522), the first statement of a `then` block (`thenStmt`), as
  `cond₁ || cond₂`, its `else` branch empty. The positions are free, and so
  is the `then` branch (the trees differ only in its string).
* `member_tcellptr`, `compSize_tcnode`, `layOK_tTcP`, `layOK_tSetP`,
  `nullP_null`, `pv_arg₁`, `pv_arg₂`, `abi_ul`: the syntactic premises and
  the arguments' values in nauty's unit: `tcellptr` is member 1 of
  `tcnode` (composite 50) at offset 8, `tcnode` is 16 bytes, the first
  size is 16 and the second `8 · alloc_m`.
* `readVal_eqB`, `va_cast`, `va_sizeof`, `allSub_fnD`, `allSub_arg₂`: the
  second call's operands have the same values in memories with
  `alloc_m`'s block the same.
* `fix576`: `reach_vcg_iteAllocNullOr` on the tree of `stmt576_eq` (and
  `stmt736_eq`'s, which is the same), the syntactic, argument-value and
  operand-agreement premises discharged. Left to the caller: `IKeep`, the
  frame and memory premises, the calls' `ExtOK`, the initial invariant
  (`hI`), its closure under the trace's extensions (`hIa`), the waiting
  states' coverage (`hW`) and the continuation. The second call's `ExtOK`
  at each memory it may be made in (`hx₂`) is an open premise for nauty.
* `extOK_afterMalloc`, `hx₂_576`: a witness that `hx₂` can be met: it
  follows from `ExtOK` of the *second* call's syntax and argument at the
  first call's memory `M`, with `MemOK M`, the first call made with its
  definition checked (`ExtCallOK`), `x`'s slot private (not shared) and
  not `M.next`, no live shared block of `M` (heap or static) holding a
  pointer fragment, and every live exposed block shared. nauty's run at
  576 is not covered: the tcnode chain's blocks hold pointers
  (nauty.c:580).
* `extOK_afterMalloc_nv`: the witness is not vacuous: its hypotheses hold
  together in a concrete link of the allocator example's unit, with a
  memory of `malloc`'s block and a private slot, the first call
  `malloc(16)` returning `4096`.
-/

namespace VerifiedCC.Logic.VCG.Examples.AllocNullOrEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run
open VerifiedCC.Logic.VCG.Examples.Dyn (fnD tV tPV tSz tI)

/-! ### The syntax -/

/-- `unsigned long`. -/
abbrev tUL : QualType := .mk (.int .ulong) {} none
/-- `tcnode` (composite 50). -/
abbrev tTc : QualType := .mk (.composite 50) {} (some "tcnode")
/-- `tcnode *`. -/
abbrev tTcP : QualType := .mk (.pointer tTc) {} none
/-- `set` (`unsigned long`). -/
abbrev tSet : QualType := .mk (.int .ulong) {} (some "set")
/-- `set *`. -/
abbrev tSetP : QualType := .mk (.pointer tSet) {} none
/-- `void *malloc(size_t)`, as nauty's tree has it. -/
abbrev mFty : FunType := .mk tPV [tSz] false true

/-- `(size_t)(e)`. -/
abbrev castSz (e : Ast.Expr) (p : SrcPos) : Ast.Expr := .mk (.conv .cast e true false []) tSz .rvalue p

/-- `ALLOCS(1, sizeof(TCNODE))`'s argument, `(size_t)(1)*(size_t)(sizeof(TCNODE))`. -/
abbrev arg₁ (p₁ p₂ p₃ : SrcPos) : Ast.Expr :=
  .mk (.arith .mul (.unsigned 64) (castSz (.mk (.intConst 1) tI .rvalue p₁) p₁)
    (castSz (.mk (.sizeofType tTc 16 false) tUL .rvalue p₂) p₂) false) tUL .rvalue p₃

/-- `alloc_m`, read. -/
abbrev rdAm (p : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.global "alloc_m" none)) tI .lvalue p) false false []) tI .rvalue p

/-- `ALLOCS(alloc_m, sizeof(set))`'s argument, `(size_t)(alloc_m)*(size_t)(sizeof(set))`. -/
abbrev arg₂ (p₁ p₂ p₃ : SrcPos) : Ast.Expr :=
  .mk (.arith .mul (.unsigned 64) (castSz (rdAm p₁) p₁) (castSz (.mk (.sizeofType tSet 8 false) tUL .rvalue p₂) p₂)
    false) tUL .rvalue p₃

/-- `NULL` converted to `pt`. -/
abbrev nullP (pt : QualType) (p : SrcPos) : Ast.Expr := HeapAssignPtrEx.nullE tI tPV pt p

/-- `(tcnode_this = (TCNODE*)ALLOCS(1, sizeof(TCNODE))) == NULL`. -/
abbrev cond₁ (lx lf a₁ a₂ a₃ lg lA lN loc : SrcPos) : Ast.Expr :=
  allocNullE (.mk (.var (.local "tcnode_this")) tTcP .lvalue lx) (fnD "malloc" mFty lf) #[arg₁ a₁ a₂ a₃] mFty false
    tPV .rvalue lg true false [] tTcP .rvalue lg tTcP .rvalue lA (nullP tTcP lN) false tI .rvalue loc

/-- `(tcnode_this->tcellptr = (set*)ALLOCS(alloc_m, sizeof(set))) == NULL`. -/
abbrev cond₂ (lr ld lf a₁ a₂ a₃ lg lA lN loc : SrcPos) : Ast.Expr :=
  allocNullE (arrowE "tcnode_this" tTcP tTc tSetP lr ld ld 50 1) (fnD "malloc" mFty lf) #[arg₂ a₁ a₂ a₃] mFty false
    tPV .rvalue lg true false [] tSetP .rvalue lg tSetP .rvalue lA (nullP tSetP lN) false tI .rvalue loc

/-- The `then` block's first statement of statement `j` of the body of function `i` of nauty's
tree. -/
def thenStmt (i j : Nat) : Option Stmt :=
  match TrackerTheorems.NautyCanonIO.nauty.functions[i]? with
  | some d => match d.body with
    | some b => match b.body with
      | .block _ ss => match ss[j]? with
        | some (Stmt.ite _ (Stmt.block _ ts) _) => ts[0]?
        | _ => none
      | _ => none
    | none => none
  | none => none

set_option maxRecDepth 200000 in
/-- **The frontend's nauty.c:576 is the `if` of the module documentation**, in `firstpathnode0`
(function 521, statement 12's `then` block, its first statement). -/
theorem stmt576_eq : ∃ (lx lf a₁ a₂ a₃ lg lA lN loc lr ld lf' b₁ b₂ b₃ lg' lA' lN' loc' lO : SrcPos) (t : Stmt),
    TrackerTheorems.NautyCanonIO.nauty.functions[521]?.map (·.symbol) = some "firstpathnode0" ∧
    thenStmt 521 12 = some (.ite (.mk (.logOr (cond₁ lx lf a₁ a₂ a₃ lg lA lN loc)
      (cond₂ lr ld lf' b₁ b₂ b₃ lg' lA' lN' loc')) tI .rvalue lO) t .null) ∧ lO.line = 576 :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl⟩

set_option maxRecDepth 200000 in
/-- **The frontend's nauty.c:736 is the same `if`**, in `othernode0` (function 522,
statement 11's `then` block, its first statement). -/
theorem stmt736_eq : ∃ (lx lf a₁ a₂ a₃ lg lA lN loc lr ld lf' b₁ b₂ b₃ lg' lA' lN' loc' lO : SrcPos) (t : Stmt),
    TrackerTheorems.NautyCanonIO.nauty.functions[522]?.map (·.symbol) = some "othernode0" ∧
    thenStmt 522 11 = some (.ite (.mk (.logOr (cond₁ lx lf a₁ a₂ a₃ lg lA lN loc)
      (cond₂ lr ld lf' b₁ b₂ b₃ lg' lA' lN' loc')) tI .rvalue lO) t .null) ∧ lO.line = 736 :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl⟩

/-! ### The syntactic premises -/

section
variable {L : Linked} {A : Act} {M : Mem}

theorem nullP_null {pt : QualType} {p : SrcPos} {q : QualType} (hq : pt = .mk (.pointer q) {} none) :
    NullE (nullP pt p) := by
  subst hq; exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl⟩

theorem layOK_tTcP (hT : L.target = Target.x86_64_linux) : LayOK L A tTcP .ptr :=
  ⟨rfl, by rw [hT]; rfl⟩

theorem layOK_tSetP (hT : L.target = Target.x86_64_linux) : LayOK L A tSetP .ptr :=
  ⟨rfl, by rw [hT]; rfl⟩

set_option maxRecDepth 200000 in
/-- `tcnode`'s member 1, `tcellptr`, at offset 8. -/
theorem member_tcellptr : ∃ mb, memberOf TrackerTheorems.NautyCanonIO.nauty.composites 50 1 = some mb ∧
    mb.offset = 8 := ⟨_, rfl, rfl⟩

set_option maxRecDepth 200000 in
/-- `tcnode` is 16 bytes. -/
theorem compSize_tcnode : compSize TrackerTheorems.NautyCanonIO.nauty.composites 50 = some 16 := rfl

theorem pv_arg₁ (hT : L.target = Target.x86_64_linux) {p₁ p₂ p₃ : SrcPos} :
    pureVal ⟨L, A⟩ M (arg₁ p₁ p₂ p₃) = some 16 := by
  simp [pureVal, convInt, intTy, Ast.Expr.ty, intConvKind, tSz, tI, tUL, hT, Target.isSigned, Target.intWidth,
    wrapU, QualType.ty, QualType.quals, arithIntOf, intArith]
  rw [show (Target.x86_64_linux.intLayout IntKind.ulong).size = 8 from rfl]
  rfl

theorem pv_arg₂ (hT : L.target = Target.x86_64_linux) {am : Int} {p₁ p₂ p₃ : SrcPos}
    (hn : readVal ⟨L, A⟩ M (.global "alloc_m" none) tI = some am) (h0 : 0 < am) (h1 : am < 2 ^ 31) :
    pureVal ⟨L, A⟩ M (arg₂ p₁ p₂ p₃) = some (am * 8) := by
  simp only [pureVal, hn]
  simp [convInt, intTy, Ast.Expr.ty, intConvKind, tSz, tI, tUL, hT, Target.isSigned, Target.intWidth,
    wrapU, QualType.ty, QualType.quals, arithIntOf, intArith]
  rw [show (Target.x86_64_linux.intLayout IntKind.ulong).size = 8 from rfl]
  have e1 : am % 2 ^ (8 * 8) = am := Int.emod_eq_of_lt (by omega) (by omega)
  rw [e1, show (8 : Int) % 2 ^ (8 * 8) = 8 from rfl]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem abi_ul (hT : L.target = Target.x86_64_linux) {cs : Array Composite} {es : Array EnumInfo} {m m' : Mem}
    {nd : ExprNode} {p : SrcPos} {v : Int} {abis : List AbiVal}
    (h : ToAbiList L.target cs es m ((argTys #[Ast.Expr.mk nd tUL .rvalue p]).zip [.int v]) m' abis) :
    abis = [.mk 64 (BitVec.ofInt 64 v)] := by
  rcases h with _ | ⟨ha, hr⟩
  rcases hr with _ | ⟨_, _⟩
  rcases ha with ⟨hs⟩
  rw [hT] at hs
  simp [scalarSize] at hs
  subst hs; rfl

end

/-! ### The second call's premises -/

section
variable {L : Linked} {A : Act}

theorem readVal_eqB {m m' : Mem} {r : VarRef} {t : QualType} {b : BlockId} (hb : refBlock ⟨L, A⟩ r = some b)
    (he : m'.blocks b = m.blocks b) : readVal ⟨L, A⟩ m' r t = readVal ⟨L, A⟩ m r t := by
  simp only [readVal, hb]
  split
  · generalize accessOf L.target (L.enums A.unit) t = o
    rcases o with _ | ⟨_ | _, al⟩ <;> simp [cellVal, he]
  · rfl

theorem va_cast {e : Ast.Expr} {f₁ f₂ : Bool} {t : QualType} {p : SrcPos} {m m' : Mem}
    (h : ValsAgree ⟨L, A⟩ m' m e) : ValsAgree ⟨L, A⟩ m' m (.mk (.conv .cast e f₁ f₂ []) t .rvalue p) := by
  refine ⟨?_, ?_, by simp [locVal]⟩
  · simp only [pureVal, h.1]
  · simp only [VerifiedCC.Logic.ptrVal, h.2.1]

theorem va_sizeof {q t : QualType} {n : Nat} {b : Bool} {p : SrcPos} {m m' : Mem} :
    ValsAgree ⟨L, A⟩ m' m (.mk (.sizeofType q n b) t .rvalue p) :=
  ⟨by simp [pureVal], by simp [VerifiedCC.Logic.ptrVal], by simp [locVal]⟩

/-- **`malloc`, decayed, has the same values in any two memories.** -/
theorem allSub_fnD {s : String} {fty : FunType} {p : SrcPos} {m m' : Mem} :
    AllSub (ValsAgree ⟨L, A⟩ m' m) (fnD s fty p) :=
  allSub_conv ⟨by simp [pureVal, intConvKind], by simp [VerifiedCC.Logic.ptrVal], by simp [locVal]⟩
    (allSub_var va_var)

/-- **`alloc_m`'s product has the same values** in two memories with `alloc_m`'s block the same. -/
theorem allSub_arg₂ {ba : BlockId} (hb : refBlock ⟨L, A⟩ (.global "alloc_m" none) = some ba) {m m' : Mem}
    (he : m'.blocks ba = m.blocks ba) {p₁ p₂ p₃ : SrcPos} :
    AllSub (ValsAgree ⟨L, A⟩ m' m) (arg₂ p₁ p₂ p₃) := by
  have hrd : ValsAgree ⟨L, A⟩ m' m (rdAm p₁) := va_rdVar hb he
  exact allSub_arith (va_arith (va_cast hrd) (va_cast va_sizeof))
    (allSub_conv (va_cast hrd) (allSub_conv hrd (allSub_var va_var)))
    (allSub_conv (va_cast va_sizeof) (allSub_leaf va_sizeof fun k hk => by cases hk))

end

/-! ### nauty.c:576 -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- The first call's argument values. -/
abbrev vs₁ : List Val := [.int 16]
/-- The first call's size. -/
abbrev n₁ : BitVec 64 := BitVec.ofInt 64 16

/-- **nauty.c:576 by `reach_vcg_iteAllocNullOr`** (module documentation): the statement of
`stmt576_eq`, its positions free and its `then` branch any `t`. The syntactic premises, the
values of both calls' arguments (`alloc_m`, block `ba`, holding `am`, `1 ≤ am < 2 ^ 31`), their
ABI values, the function designators and the agreement of the second call's operands are
discharged here; `n₂ = 8 · am ≠ 0`. Left to the caller: the frame and memory premises at `M`,
the first call's `ExtOK`, and the second's at each memory it may be made in (`hx₂`, open for
nauty: `extOK_afterMalloc` meets it when no shared block holds a pointer fragment, which nauty's
run at 576 does not give), `I`'s closure under the trace's extensions (`hIa`), and the
waiting states' coverage (`hW`), the initial invariant (`hI`), `IKeep` and the continuation. -/
theorem fix576 (hT : L.target = Target.x86_64_linux) (hu : L.units[A.unit]? = some TrackerTheorems.NautyCanonIO.nauty)
    (hIK : IKeep I K) (hstk : Internal stk) (hF : FrB true L m₀ A S M) {s : Slot}
    (hl : look S "tcnode_this" = some s) (hlay : s.lay = .ptr)
    {bg ba : BlockId} (hrm : L.resolve A.unit "malloc" = some bg) (hra : L.resolve A.unit "alloc_m" = some ba)
    (hbaM : ba < M.next) (hbas : ba ≠ s.b) {am : Int}
    (ham : readVal ⟨L, A⟩ M (.global "alloc_m" none) tI = some am) (h0 : 1 ≤ am) (h1 : am < 2 ^ 31)
    (hK : ∀ b, K b → b < m₀.next)
    (hKl : ∀ b blk, K b → M.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    (hfa : ∀ i, M.ambNext ≤ i → M.choiceOf i = none) (hz : NoEmptyExposed M)
    (hE : E.contract "malloc" = Libc.malloc)
    {lx lf a₁ a₂ a₃ lg lA lN loc lr ld lf' b₁ b₂ b₃ lg' lA' lN' loc' lO : SrcPos} {t : Stmt}
    (hk₁ : ExtOK L E A "malloc" mFty bg #[arg₁ a₁ a₂ a₃] vs₁ M)
    (hx₂ : ∀ hh₁ p₁ q₁ M₁ M₁' M₂,
      (∃ t knr, ExtCallOK L E M A.unit "malloc" mFty (argTys #[arg₁ a₁ a₂ a₃]) vs₁ hh₁ t knr) →
      MallocRet M hh₁ ⟨A.unit, mFty, argTys #[arg₁ a₁ a₂ a₃], vs₁⟩ n₁ p₁ (.ptr q₁) M₁ →
      Observed (storePtrMem M₁ s.b 0 q₁) M₁' → HInv M₁' [⟨s.b, 0, q₁, M.next, 0⟩] M₂ →
      ExtOK L E A "malloc" mFty bg #[arg₂ b₁ b₂ b₃] [.int (am * 8)] M₂)
    (hIa : ∀ st lg evs, I (st, lg) → I (st, lg ++ evs)) (hW : ∀ c', MallocW c' → W c')
    (hI : I (.stmt (.ite (.mk (.logOr (cond₁ lx lf a₁ a₂ a₃ lg lA lN loc) (cond₂ lr ld lf' b₁ b₂ b₃ lg' lA' lN' loc'))
      tI .rvalue lO) t .null) k A stk M, log))
    (h : ∀ sp₁ sp₂ p₁ p₂ q₁ q₂ m₀' M',
      HeapPtr M' q₁ M.next → HeapLive M' M.next 16 p₁.toNat → p₁ ≠ 0 →
      HeapPtr M' q₂ (M.next + 1) → HeapLive M' (M.next + 1) (BitVec.ofInt 64 (am * 8)).toNat p₂.toNat →
      HeapBlk M' (M.next + 1) (BitVec.ofInt 64 (am * 8)).toNat p₂.toNat → p₂ ≠ 0 →
      ptrCellAt M' s.b 0 8 = some q₁ → ptrCellAt M' M.next 8 8 = some q₂ →
      (∀ blk, M'.blocks M.next = some blk → ∀ i, i < 8 ∨ 8 + 8 ≤ i → blk.contents i = .undef) →
      M'.next = M.next + 2 → M'.ambNext = M.ambNext + 2 →
      (∀ b, b < M.next → b ≠ s.b → M'.blocks b = M.blocks b) →
      (∀ i, M'.choiceOf i = M.choiceOf i ∨ (M.choiceOf i = none ∧ M'.choiceOf i = some true)) →
      (∀ i, M'.ambNext ≤ i → M'.choiceOf i = none) →
      MemOK M' → Kept K M M' → NoEmptyExposed M' → (HeapNonEmpty M → HeapNonEmpty M') →
      (∀ b blk a, b < M.next → M.blocks b = some blk → blk.alive = true → blk.owner = .envHeap →
        blk.addr = some a → 0 < blk.size → a ≠ p₁.toNat ∧ a ≠ p₂.toNat) → p₁ ≠ p₂ →
      FrB true L m₀' A (upd S "tcnode_this" (.ptr q₁)) M' → HeapFrame m₀ m₀' [M.next] → m₀'.next = m₀.next →
      Libc.mallocLive (log ++ mallocEvs n₁ p₁ sp₁ ++ mallocEvs (BitVec.ofInt 64 (am * 8)) p₂ sp₂) p₁.toNat = true →
      Libc.mallocLive (log ++ mallocEvs n₁ p₁ sp₁ ++ mallocEvs (BitVec.ofInt 64 (am * 8)) p₂ sp₂) p₂.toNat = true →
      I (.stmt .null k A stk M', log ++ mallocEvs n₁ p₁ sp₁ ++ mallocEvs (BitVec.ofInt 64 (am * 8)) p₂ sp₂) →
      Reach (openLTS L E) I W Q
        (.stmt .null k A stk M', log ++ mallocEvs n₁ p₁ sp₁ ++ mallocEvs (BitVec.ofInt 64 (am * 8)) p₂ sp₂)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (.mk (.logOr (cond₁ lx lf a₁ a₂ a₃ lg lA lN loc)
      (cond₂ lr ld lf' b₁ b₂ b₃ lg' lA' lN' loc')) tI .rvalue lO) t .null) k A stk M, log) := by
  have hc : L.comps A.unit = TrackerTheorems.NautyCanonIO.nauty.composites := by simp [Linked.comps, hu]
  obtain ⟨mb, hmb, hoff⟩ := member_tcellptr
  have hrb : refBlock ⟨L, A⟩ (.global "alloc_m" none) = some ba := by simp [refBlock, hra]
  have hn₂ : BitVec.ofInt 64 (am * 8) ≠ 0 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [Dyn.ofInt_toNat (by omega) (by omega)] at this
    simp at this; omega
  refine reach_vcg_iteAllocNullOr (n₁ := n₁) (n₂ := BitVec.ofInt 64 (am * 8)) (vs₁ := vs₁) (vs₂ := [.int (am * 8)])
    (tv₁ := tV) (tv₂ := tV) (mb := mb) (sz := 16) hIK hstk hF hl hlay (layOK_tTcP hT)
    (by rw [hc]; exact hmb) (by rw [hc]; exact compSize_tcnode) (by omega) (by omega) (by decide)
    (layOK_tSetP hT) rfl hK hKl hfa hz hE hk₁ (Dyn.fnG_lib hrm)
    (by simp [argVals, argVal_of_pureVal (pv_arg₁ hT)]) (fun _ h' => abi_ul hT h') rfl rfl rfl ⟨_, rfl⟩
    (nullP_null rfl) ?_ hn₂ rfl rfl rfl ⟨_, rfl⟩ (nullP_null rfl) hI (fun _ _ h' => hIa _ _ _ h')
    (fun _ _ _ _ _ _ h' => hIa _ _ _ h') (fun _ _ _ _ h' => hIa _ _ _ h')
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h' => hIa _ _ _ h') hW ?_
  · intro hh₁ p₁ q₁ M₁ M₁' M₂ hx hret ho hIn
    have hbaM₁ : M₁.blocks ba = M.blocks ba := by
      rcases hret with ⟨e, -⟩ | ⟨-, -, -, -, -, hbo, -⟩
      · exact absurd e (by decide)
      · exact hbo ba (Nat.ne_of_lt hbaM)
    have he₁ : M₁'.blocks ba = M.blocks ba := by
      rw [congrFun ho.blocks ba, setMem_blocks_ne hbas, hbaM₁]
    have he₂ : M₂.blocks ba = M₁'.blocks ba := congrFun hIn.blocks ba
    have hrd : readVal ⟨L, A⟩ M₂ (.global "alloc_m" none) tI = some am := by
      rw [readVal_eqB hrb (he₂.trans he₁)]; exact ham
    refine ⟨hx₂ hh₁ p₁ q₁ M₁ M₁' M₂ hx hret ho hIn, Dyn.fnG_lib hrm,
      by simp [argVals, argVal_of_pureVal (pv_arg₂ hT hrd (by omega) h1)], allSub_fnD, ?_,
      fun _ h' => abi_ul hT h'⟩
    intro e₀ he₀
    simp only [List.mem_singleton] at he₀
    subst he₀
    exact allSub_arg₂ hrb he₂
  · intro sp₁ sp₂ p₁ p₂ q₁ q₂ m₀' M' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
    rw [hoff] at h₉ h₁₀
    exact h sp₁ sp₂ p₁ p₂ q₁ q₂ m₀' M' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀

end

/-! ### `ExtOK` at the second call's memory: a witness -/

section
variable {L : Linked} {E : EnvSpec} {A : Act} {M : Mem}

/-- The blocks of the memory of the second call (`M₂`), from those of the first's (`M`): the
new block `M.next` live, shared and indeterminate (its exposure is `MallocRet`'s, not returned
here), `sb`'s with its contents rewritten, every other block as in `M`. -/
theorem blocks_afterMalloc {sb : BlockId} {hh₁ : Nat} {c₁ : ExtCall} {n₁ p₁ : BitVec 64} {q₁ : Ptr}
    {M₁ M₁' M₂ : Mem} {E' : List HCell} (hret : MallocRet M hh₁ c₁ n₁ p₁ (.ptr q₁) M₁) (hn : n₁ ≠ 0)
    (ho : Observed (storePtrMem M₁ sb 0 q₁) M₁') (hI : HInv M₁' E' M₂) (hsbM : sb ≠ M.next) {b : BlockId}
    {blk' : Block}
    (hb : M₂.blocks b = some blk') :
    (b = M.next ∧ blk'.alive = true ∧ blk'.shared = true ∧ (∀ i, blk'.contents i = .undef)) ∨
    (b = sb ∧ ∃ blk, M.blocks sb = some blk ∧ blk'.alive = blk.alive ∧ blk'.shared = blk.shared ∧
      blk'.exposed = blk.exposed ∧ blk'.kind = blk.kind) ∨
    M.blocks b = some blk' := by
  rw [congrFun hI.blocks b, congrFun ho.blocks b] at hb
  rcases hret with ⟨e, -⟩ | ⟨-, -, -, -, ⟨⟨blk₀, hb₀, hal₀, -, -, -, -, -, hsh₀, -⟩, hun⟩, hbo, -⟩
  · exact absurd e hn
  by_cases es : b = sb
  · subst es
    right; left
    refine ⟨rfl, ?_⟩
    have en : b ≠ M.next := hsbM
    cases hb₁ : M₁.blocks b with
    | none => simp [VerifiedCC.Logic.setMem, hb₁] at hb
    | some blk₁ =>
      rw [setMem_blocks_self hb₁] at hb; cases hb
      exact ⟨blk₁, by rw [← hbo b en]; exact hb₁, rfl, rfl, rfl, rfl⟩
  · rw [setMem_blocks_ne es] at hb
    by_cases en : b = M.next
    · subst en; rw [hb₀] at hb; cases hb
      exact .inl ⟨rfl, hal₀, hsh₀, hun _ hb₀⟩
    · exact .inr (.inr (by rw [← hbo b en]; exact hb))

/-- **The conversion of an integer changes no memory, and is the same in any memory.** -/
theorem toAbi_int {T : Target} {cs : Array Composite} {ens : Array EnumInfo} {m m' : Mem} {t : CType} {v : Int}
    {a : AbiVal} (h : ToAbi T cs ens m t (.int v) m' a) : m' = m ∧ ∀ m₀, ToAbi T cs ens m₀ t (.int v) m₀ a := by
  generalize hv : (Val.int v) = w at h
  induction h with
  | int hs => cases hv; exact ⟨rfl, fun _ => .int hs⟩
  | enum he hc _ ih => obtain ⟨rfl, h'⟩ := ih hv; exact ⟨rfl, fun m₀ => .enum he hc (h' m₀)⟩
  | _ => cases hv

/-- **The conversion of one integer argument changes no memory, and is the same in any memory.** -/
theorem toAbiList_int {T : Target} {cs : Array Composite} {ens : Array EnumInfo} {m m' : Mem} {ts : List CType}
    {v : Int} {abis : List AbiVal} (h : ToAbiList T cs ens m (ts.zip [.int v]) m' abis) :
    m' = m ∧ ∀ m₀, ToAbiList T cs ens m₀ (ts.zip [.int v]) m₀ abis := by
  generalize hl : ts.zip ([Val.int v] : List Val) = l at h
  cases h with
  | nil => exact ⟨rfl, fun _ => .nil⟩
  | cons ha hr =>
    cases ts with
    | nil => simp at hl
    | cons t₀ ts' =>
      simp only [List.zip_cons_cons, List.zip_nil_right, List.cons.injEq, Prod.mk.injEq] at hl
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hl
      cases hr
      obtain ⟨rfl, h'⟩ := toAbi_int ha
      exact ⟨rfl, fun m₀ => .cons (h' m₀) .nil⟩

theorem extCalls_afterMalloc {sb : BlockId} {hh₁ : Nat} {c₁ : ExtCall} {n₁ p₁ : BitVec 64} {q₁ : Ptr}
    {M₁ M₁' M₂ : Mem} {E' : List HCell} (hret : MallocRet M hh₁ c₁ n₁ p₁ (.ptr q₁) M₁) (hn : n₁ ≠ 0)
    (ho : Observed (storePtrMem M₁ sb 0 q₁) M₁') (hI : HInv M₁' E' M₂) :
    M₂.extCalls = (M.recordExt "malloc" hh₁ c₁).extCalls := by
  obtain ⟨f, rfl⟩ := hI.eq
  obtain ⟨cs, rfl, -⟩ := ho
  rcases hret with ⟨e, -⟩ | ⟨-, -, -, -, -, -, rfl⟩
  · exact absurd e hn
  show (VerifiedCC.Logic.setMem _ sb 0 _).extCalls = _
  unfold VerifiedCC.Logic.setMem
  split <;> simp [mallocMem, envAlloc, Mem.alloc, Mem.update, Mem.bumpAmb, Mem.pushView, Mem.popView]

/-- **`ExtOK` of a call of `malloc` with one integer argument at the memory after another
call of `malloc`** (`M₂`, the second call of `reach_vcg_iteAllocNullOr`'s `hc₂`), from `ExtOK`
of the same call at the memory of the first (`M`): a witness that `hx₂` of `fix576` can be met.
Its limits: it asks that no live shared block of `M`, of the heap or static, hold a pointer
fragment (`hnf`) and that every live exposed block of `M` be shared (`hxs`), so that the handoff
at `M₂` closes nothing and resolves nothing (`HandoffSame`); also that the destination slot `sb`
be private (`hsb`) and not `M.next` (`hsbM`), `MemOK M`, and the first call made with its
definition checked (`hx`). That covers a memory whose live shared blocks hold no pointer, not
nauty's run at 576 and 736, where the tcnode chain's blocks hold the `next` pointers stored at
nauty.c:580; there `ExtOK` at `M₂` is an open premise. -/
theorem extOK_afterMalloc {fty : FunType} {bg : BlockId} {es : Array Ast.Expr} {v : Int} {sb : BlockId}
    {E' : List HCell} (hk : ExtOK L E A "malloc" fty bg es [.int v] M) (hE : E.contract "malloc" = Libc.malloc)
    (hnf : ∀ b blk, M.blocks b = some blk → blk.alive = true → blk.shared = true →
      ∀ i p k, blk.contents i ≠ .frag p k)
    (hxs : ∀ b blk, M.blocks b = some blk → blk.alive = true → blk.exposed = true → blk.shared = true)
    (hsb : ∀ blk, M.blocks sb = some blk → blk.shared = false) (hsbM : sb ≠ M.next) (hok : MemOK M)
    {hh₁ : Nat} {c₁ : ExtCall} {n₁ p₁ : BitVec 64} {q₁ : Ptr} {M₁ M₁' M₂ : Mem}
    (hx : ∃ t knr, ExtCallOK L E M c₁.unit "malloc" c₁.fty c₁.argTys c₁.vals hh₁ t knr)
    (hret : MallocRet M hh₁ c₁ n₁ p₁ (.ptr q₁) M₁) (hn : n₁ ≠ 0)
    (ho : Observed (storePtrMem M₁ sb 0 q₁) M₁') (hI : HInv M₁' E' M₂) :
    ExtOK L E A "malloc" fty bg es [.int v] M₂ := by
  have hB := fun {b} {blk'} (h : M₂.blocks b = some blk') => blocks_afterMalloc hret hn ho hI hsbM h
  have hok := hk.blk
  obtain ⟨blkg, hbg, halg, hkg⟩ := hok
  -- the function's block
  have hblk : ∃ blk, M₂.blocks bg = some blk ∧ blk.alive = true ∧ blk.kind = .function none "malloc" := by
    have hbgn : bg ≠ M.next := by
      intro e; rw [e, hok.fresh _ (Nat.le_refl _)] at hbg; cases hbg
    have hM₁ : M₁.blocks bg = M.blocks bg := by
      rcases hret with ⟨e, -⟩ | ⟨-, -, -, -, -, hbo, -⟩
      · exact absurd e hn
      · exact hbo bg hbgn
    rw [congrFun hI.blocks bg, congrFun ho.blocks bg]
    by_cases e : bg = sb
    · subst e
      exact ⟨_, setMem_blocks_self (hM₁.trans hbg), halg, hkg⟩
    · exact ⟨blkg, (setMem_blocks_ne e).trans (hM₁.trans hbg), halg, hkg⟩
  -- no live shared block of `M₂` holds a fragment, every live exposed one is shared
  have hnf₂ : ∀ b blk, M₂.blocks b = some blk → blk.alive = true → blk.shared = true →
      ∀ i p k, blk.contents i ≠ .frag p k := by
    intro b blk hb hal hsh i p k
    rcases hB hb with ⟨-, -, -, hun⟩ | ⟨rfl, blk₀, hb₀, -, e2, -, -⟩ | hb'
    · rw [hun i]; exact fun h => by cases h
    · rw [hsb blk₀ hb₀] at e2; rw [e2] at hsh; cases hsh
    · exact hnf b blk hb' hal hsh i p k
  have hxs₂ : ∀ b blk, M₂.blocks b = some blk → blk.alive = true → blk.exposed = true → blk.shared = true := by
    intro b blk hb hal hex
    rcases hB hb with ⟨-, -, hsh, -⟩ | ⟨rfl, blk₀, hb₀, e1, e2, e3, -⟩ | hb'
    · exact hsh
    · rw [e2]; exact hxs _ blk₀ hb₀ (e1 ▸ hal) (e3 ▸ hex)
    · exact hxs b blk hb' hal hex
  have hcl : M₂.EnvClosed := by
    rintro b blk ⟨⟨y, hy, hya⟩, hr⟩ hb
    rw [hb] at hy; cases hy
    rcases hr with ⟨z, hz, hze⟩ | ⟨w, hw, -⟩ | ⟨b', blk', i, hb', ha', hs', -, p, hp, -⟩
    · rw [hb] at hz; cases hz; exact hxs₂ b _ hb hya hze
    · simp at hw
    · exfalso
      simp only [Mem.wholePtr, Mem.getBytes] at hp
      split at hp
      · rename_i p' t he
        have h0 : blk'.contents (i + 0) = .frag p' 0 := by
          simpa [List.range_succ_eq_map] using congrArg List.head? he
        exact hnf₂ b' blk' hb' ha' hs' (i + 0) p' 0 h0
      · cases hp
  have hres : M₂.SharedResolved := Mem.sharedResolved_of_noFrag (by
    rintro p ⟨a, b, blk, base, i, ⟨hb, hal, -, hsh, -⟩, hc⟩
    exact hnf₂ b blk hb hal hsh _ p i hc)
  obtain ⟨⟨abis, hta, hlen⟩, -, -, -⟩ := hk.handoff
  have hta₂ : ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M₂ ((argTys es).zip [.int v]) M₂ abis :=
    (toAbiList_int hta).2 M₂
  refine ⟨hblk, ?_, hk.noAbi, hk.retMem, hk.noret, ⟨⟨abis, hta₂, hlen⟩, CallIn.expose_int_done hcl,
    Mem.revealShared_self hres, fun m₁ abis' m₂ m₃ h₁ h₂ h₃ => ?_⟩, hk.outDest⟩
  · obtain ⟨h, t, knr, ⟨hdef, hag, hty⟩, hva⟩ := hk.call
    obtain ⟨t₁, knr₁, hdef₁, -, hty₁⟩ := hx
    have hct : (E.contract "malloc").type = some (0, Libc.mallocTy) := by rw [hE]; rfl
    obtain ⟨rfl, rfl, rfl⟩ := hdef.2.2.2.1 _ _ hct
    obtain ⟨rfl, rfl, rfl⟩ := hdef₁.2.2.2.1 _ _ hct
    refine ⟨0, Libc.mallocTy, _, ⟨hdef, ?_, hty⟩, hva⟩
    intro r hr
    rw [extCalls_afterMalloc hret hn ho hI] at hr
    simp only [Mem.recordExt, ite_true] at hr
    cases hr
    refine ⟨rfl, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hty₁
    · cases hM : M.extCalls "malloc" with
      | none => simp [hM] at hc
      | some r₀ => simp [hM] at hc; exact (hag r₀ hM).2 c hc
  · obtain ⟨rfl, -⟩ := toAbiList_int h₁
    obtain rfl := CallIn.expose_int_eq hcl h₂
    exact ⟨rfl, h₃.eq_of_resolved hres⟩


/-- **`fix576`'s `hx₂` from the memory of the first call** (`extOK_afterMalloc`, and its
limits): `ExtOK` of the second call's syntax at `M`, no pointer fragment in a live shared block
of `M`, every live exposed block shared, `tcnode_this`'s slot not shared and not `M.next`, and
`MemOK M`. -/
theorem hx₂_576 {sb bg : BlockId} {am : Int} {a₁ a₂ a₃ b₁ b₂ b₃ : SrcPos}
    (hk₂ : ExtOK L E A "malloc" mFty bg #[arg₂ b₁ b₂ b₃] [.int (am * 8)] M) (hE : E.contract "malloc" = Libc.malloc)
    (hnf : ∀ b blk, M.blocks b = some blk → blk.alive = true → blk.shared = true →
      ∀ i p k, blk.contents i ≠ .frag p k)
    (hxs : ∀ b blk, M.blocks b = some blk → blk.alive = true → blk.exposed = true → blk.shared = true)
    (hsb : ∀ blk, M.blocks sb = some blk → blk.shared = false) (hsbM : sb ≠ M.next) (hok : MemOK M) :
    ∀ hh₁ p₁ q₁ M₁ M₁' M₂,
      (∃ t knr, ExtCallOK L E M A.unit "malloc" mFty (argTys #[arg₁ a₁ a₂ a₃]) vs₁ hh₁ t knr) →
      MallocRet M hh₁ ⟨A.unit, mFty, argTys #[arg₁ a₁ a₂ a₃], vs₁⟩ n₁ p₁ (.ptr q₁) M₁ →
      Observed (storePtrMem M₁ sb 0 q₁) M₁' → HInv M₁' [⟨sb, 0, q₁, M.next, 0⟩] M₂ →
      ExtOK L E A "malloc" mFty bg #[arg₂ b₁ b₂ b₃] [.int (am * 8)] M₂ :=
  fun _ _ _ _ _ _ hx hret ho hIn => extOK_afterMalloc hk₂ hE hnf hxs hsb hsbM hok hx hret (by decide) ho hIn

end

/-! ### `extOK_afterMalloc` is not vacuous

Its hypotheses hold together in a concrete link, environment and memory
(`extOK_afterMalloc_nv`). -/

/-- A link of one unit, the allocator example's, which declares `void *malloc(size_t)`. -/
def nvL : Linked := { target := .x86_64_linux, units := [Dyn.program], profile := fun _ => default }
/-- An environment whose `malloc` is the library's. -/
def nvE : EnvSpec := { contract := fun s => if s = "malloc" then Libc.malloc else Contract.any }
/-- An activation of unit 0, no call pending. -/
def nvA : Act := { unit := 0, fn := default, body := default, locals := fun _ => none, va := none }
/-- `malloc`'s function block (0) and an 8-byte private pointer slot (1), neither exposed nor
shared. -/
def nvM : Mem :=
  ((Mem.empty.alloc 1 1 .unknown (.function none "malloc") .unit false).1.alloc 8 8 .unknown (.object true) .unit false).1

theorem nvM_ok : MemOK nvM :=
  (Dyn.allocMemOK_empty.1.alloc (by decide) (by decide)).alloc (by decide) (by decide)

theorem nv_decls : nvL.funDecls ⟨none, "malloc"⟩ = [(0, Dyn.program.functions[0]!)] := by
  rfl

theorem nv_compat : ∀ d ∈ nvL.funDecls ⟨none, "malloc"⟩,
    nvL.CompatTy d.1 0 (.function d.2.type) (.function Libc.mallocTy) := by
  rw [nv_decls]; intro d hd; simp only [List.mem_singleton] at hd; subst hd
  exact Linked.compatTy_none (by decide +kernel)

theorem nv_noret : ¬ ∃ d ∈ nvL.funDecls ⟨none, "malloc"⟩, d.2.noreturn = true := by
  rw [nv_decls]; rintro ⟨d, hd, h⟩; simp only [List.mem_singleton] at hd; subst hd
  exact absurd h (by decide +kernel)


theorem nvM_b0 : ∃ blk, nvM.blocks 0 = some blk ∧ blk.alive = true ∧ blk.kind = .function none "malloc" :=
  ⟨_, rfl, rfl, rfl⟩

theorem nv_hct : (nvE.contract "malloc").type = some (0, Libc.mallocTy) := rfl

/-- A call of `malloc` with one `unsigned long` argument agrees with `Libc.malloc`'s type, at home 0. -/
theorem nv_callOK {es : Array Ast.Expr} (hes : argTys es = [.int .ulong]) (v : Int) :
    ExtCallOK nvL nvE nvM 0 "malloc" mFty (argTys es) [.int v] 0 Libc.mallocTy Libc.malloc.knr := by
  refine ⟨⟨by decide, rfl, by decide +kernel, fun h' t' e => ?_, nv_compat⟩, fun r hr => ?_, ?_⟩
  · rw [nv_hct] at e; cases e; exact ⟨rfl, rfl, rfl⟩
  · cases hr
  · rw [hes]
    exact ⟨Linked.compatTy_none (by decide +kernel), fun _ => .cons (.inl (Linked.compatTy_none (by decide +kernel))) .nil⟩

theorem nv_extOK {es : Array Ast.Expr} (hes : argTys es = [.int .ulong]) (v : Int) :
    ExtOK nvL nvE nvA "malloc" mFty 0 es [.int v] nvM := by
  have hcl := nvM_ok.envClosed
  have hres := nvM_ok.sharedResolved
  refine ⟨nvM_b0, ⟨0, _, _, nv_callOK hes v, ?_⟩, rfl, rfl, nv_noret,
    ⟨⟨[.mk 64 (BitVec.ofInt 64 v)], ?_, rfl⟩, CallIn.expose_int_done hcl, Mem.revealShared_self hres, fun m₁ abis' m₂ m₃ h₁ h₂ h₃ => ?_⟩, rfl⟩
  · rw [hes]; rintro ⟨t, ht, c, rfl⟩; simp [Libc.mallocTy, FunType.params] at ht
  · rw [hes]; exact .cons (.int rfl) .nil
  · obtain ⟨rfl, -⟩ := toAbiList_int h₁
    obtain rfl := CallIn.expose_int_eq hcl h₂
    exact ⟨rfl, h₃.eq_of_resolved hres⟩

theorem nvM_blocks {b : BlockId} {blk : Block} (h : nvM.blocks b = some blk) :
    blk.shared = false ∧ blk.exposed = false := by
  simp only [nvM, Mem.alloc, Mem.update, Mem.empty] at h
  by_cases h1 : b = 1
  · subst h1; simp at h; subst h; exact ⟨rfl, rfl⟩
  · by_cases h0 : b = 0
    · subst h0; simp at h; subst h; exact ⟨rfl, rfl⟩
    · simp [h1, h0] at h

abbrev nvC₁ {a₁ a₂ a₃ : SrcPos} : ExtCall := ⟨0, mFty, argTys #[arg₁ a₁ a₂ a₃], vs₁⟩
abbrev nvP₁ : BitVec 64 := 4096
abbrev nvQ₁ : Ptr := .blk 2 0 .whole

/-- The block `malloc` returns. -/
abbrev nvBlk (m : Mem) : Block := { envBlk m 16 with addr := some 4096, exposed := true, shared := true }

/-- `malloc(16)` in `nvM` may return `4096`, as the block pointer to the new block 2. -/
theorem nv_mallocRet {a₁ a₂ a₃ : SrcPos} :
    MallocRet nvM 0 (nvC₁ (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)) n₁ nvP₁ (.ptr nvQ₁)
      (mallocMem nvM 0 (nvC₁ (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)) n₁.toNat nvP₁.toNat) := by
  refine .inr ⟨by decide, by decide, by decide, ⟨nvQ₁, rfl, PtrTo.blk 2 0, ?_, .inl rfl⟩, ?_, fun b hb => ?_, rfl⟩
  · refine (Mem.IntToPtr.one (b := 2) (a := 4096)
      (blk := nvBlk ((nvM.recordExt "malloc" 0 (nvC₁ (a₁ := a₁) (a₂ := a₂) (a₃ := a₃))).pushView)) ?_ ?_ : Mem.IntToPtr _ _ (.blk 2 (nvP₁.toNat - 4096) .whole))
    · simp [Mem.Cand, envAlloc, nvM, Mem.alloc, Mem.update, Mem.empty, Mem.recordExt, Mem.pushView, envBlk,
        Block.isObject]
    · rintro b' blk' a' ⟨hb, -, hobj, hex, -⟩
      simp only [envAlloc, nvM, Mem.alloc, Mem.update, Mem.empty, Mem.recordExt, Mem.pushView] at hb
      by_cases h2 : b' = 2
      · exact h2
      · by_cases h1 : b' = 1
        · subst h1; simp at hb; subst hb; cases hex
        · by_cases h0 : b' = 0
          · subst h0; simp at hb; subst hb; cases hobj
          · simp [h2, h1, h0] at hb
  · refine ⟨⟨nvBlk ((nvM.recordExt "malloc" 0 (nvC₁ (a₁ := a₁) (a₂ := a₂) (a₃ := a₃))).pushView), ?_, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩, fun blk hb i => ?_⟩
    · simp [mallocMem, envAlloc, nvM, Mem.alloc, Mem.update, Mem.empty, Mem.recordExt, Mem.pushView, Mem.popView,
        Mem.bumpAmb, envBlk]
    · simp [mallocMem, envAlloc, nvM, Mem.alloc, Mem.update, Mem.empty, Mem.recordExt, Mem.pushView, Mem.popView,
        Mem.bumpAmb, envBlk] at hb
      subst hb; rfl
  · have : b ≠ 2 := hb
    simp [mallocMem, envAlloc, nvM, Mem.alloc, Mem.update, Mem.empty, Mem.recordExt, Mem.pushView, Mem.popView,
      Mem.bumpAmb, this]

/-- **`extOK_afterMalloc`'s hypotheses hold together**: its conclusion in the concrete link
`nvL`, environment `nvE` and memory `nvM`, the first call `malloc(16)` returning `4096` and its
pointer stored into the private slot `1`, the second call's argument `8`. -/
theorem extOK_afterMalloc_nv {a₁ a₂ a₃ b₁ b₂ b₃ : SrcPos} :
    ExtOK nvL nvE nvA "malloc" mFty 0 #[arg₂ b₁ b₂ b₃] [.int 8]
      (storePtrMem (mallocMem nvM 0 (nvC₁ (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)) n₁.toNat nvP₁.toNat) 1 0 nvQ₁) :=
  extOK_afterMalloc (E' := [⟨1, 0, nvQ₁, 2, 0⟩]) (nv_extOK rfl 8) rfl
    (fun _ _ hb _ hsh => by rw [(nvM_blocks hb).1] at hsh; cases hsh)
    (fun _ _ hb _ hex => by rw [(nvM_blocks hb).2] at hex; cases hex)
    (fun _ hb => (nvM_blocks hb).1) (by decide) nvM_ok
    ⟨_, _, nv_callOK (es := #[arg₁ a₁ a₂ a₃]) rfl 16⟩ nv_mallocRet (by decide) (Observed.refl _) (HInv.refl _ _)

end VerifiedCC.Logic.VCG.Examples.AllocNullOrEx
