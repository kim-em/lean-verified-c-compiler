/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.LibcStmt
import TrackerTheorems.VCG.Tactic
import TrackerTheorems.NautyCanonIO.Program

/-!
# The libc statement rules on `canonio.c`'s statements

The statements are the frontend's, from the elaborated unit
`TrackerTheorems.NautyCanonIO.canonio` (`c_body`), not rebuilt by hand:
each `_eq` lemma is `rfl` against the `c_body` definition.

* `canonio.c:65`, the source's `g = malloc(…);`, which the frontend
  elaborates with the implicit conversion to `graph *` (`mainB.L65`): an
  instance of `reach_vcg_asgMallocStmt`. For a non-empty allocation the
  continuation gets the new block as the environment's heap
  (`HeapBlock`, the premise `FrT.mallocRet` derives), still so after the
  store into `g` (the store's `KeptOut`), the pointer's two forms, and
  the block's liveness in the trace from this call's own events
  (`log ++ mallocEvs n p sp`, the premise `reach_vcgT_freeTrackedStmt`
  takes). The empty allocation is a hypothetical instantiation of the
  same statement with a byte count `n = 0` supplied: canonio's request
  at line 65 is at least 8 bytes. It checks the null pointer stored in
  `g`, the value `canonio.c:70`'s `!g` tests.
* `canonio.c:41`, `int c = getchar();`, the first statement of
  `getbyte`'s block (`getbyteInit p`, taken from `getbyteB.L41`): an
  instance of `reach_vcg_initGetchar`, `c` a 4-byte `int`
  (`getbyteC_layout`); with the input's next byte `0xff` it stores 255
  and the response is the input of that byte, at the input's end it
  stores `EOF` and the response is empty.
* `canonio.c:36`, `return putchar((int)(b & 255)) != EOF;`
  (`putbyteB.L36`): an instance of `reach_vcg_retPutcharCmp`, the value
  returned 0 exactly when `putchar` returns `EOF`, including after the
  byte is output (`putcharS_eofOut`). The same statement with `>` for
  `!=` checks the comparison's operand order and signedness: 255 is
  greater than `-1`.
-/

namespace VerifiedCC.Logic.VCG.Examples.LibcCanonio

open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.NautyCanonIO TrackerTheorems.Run

/-- The body of `canonio`'s function `sym`. -/
def cbody (sym : String) : FunctionBody :=
  ((canonio.functions.toList.find? (·.symbol == sym)).get!).body.get!

c_body putbyteB := (cbody "putbyte").body
c_body getbyteB := (cbody "getbyte").body
c_body mainB := (cbody "main").body


/-! ### `canonio.c:65` -/

/-- The arguments of `canonio.c:65`'s call of `malloc`. -/
noncomputable def gArgs (p : Nat → SrcPos) : Array Ast.Expr :=
  match mainB.L65 p with
  | .expr (.mk (.assign _ (.mk (.conv _ (.mk (.call _ es _ _) _ _ _) _ _ _) _ _ _)) _ _ _) => es
  | _ => #[]

/-- `malloc`, as `canonio.c:65` designates it. -/
noncomputable def mallocF (p : Nat → SrcPos) : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global "malloc")) mainB.ty8 .lvalue (p 57)) false false []) mainB.ty9
    .rvalue (p 58)

/-- `malloc`'s type, as `canonio.c:65` calls it. -/
noncomputable abbrev mallocTy : FunType := .mk mainB.ty11 [mainB.ty6] false true

theorem L65_eq (p : Nat → SrcPos) :
    mainB.L65 p = .expr (asgCE (.mk (.var (.local "g")) mainB.ty7 .lvalue (p 56)) (mallocF p) (gArgs p) mallocTy
      false mainB.ty11 .rvalue (p 67) false false [] mainB.ty7 .rvalue (p 68) mainB.ty7 .rvalue (p 69)) := rfl

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {bg : BlockId} {vs : List Val}
  {s : Slot} {n : BitVec 64} {p : Nat → SrcPos}

/-- **`canonio.c:65`, a non-empty allocation**: the continuation is
given the pointer's two forms, the new block as the environment's heap
after the store into `g` (the store keeps every other block, and `g`'s
block is the frame's, below the new one), and the block's liveness
taken from this call's own events. -/
example (hF : FrB true L m₀ A S M) (hl : look S "g" = some s) (hlay : s.lay = .ptr)
    (hacc : accessOf L.target (L.enums A.unit) mainB.ty7 = some (.ptr, 8))
    (hK : ∀ b, K b → b < m₀.next) (hKl : ∀ b blk, K b → M.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    (hE : E.contract "malloc" = Libc.malloc) (hk : ExtOK L E A "malloc" mallocTy bg (gArgs p) vs M)
    (hab : ∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M ((argTys (gArgs p)).zip vs) M abis →
      abis = [.mk 64 n])
    (hfa : M.choiceOf M.ambNext = none) (hz : NoEmptyExposed M) (hIK : IKeep I K)
    (hI : I (.stmt (mainB.L65 p) k A stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "malloc" [.mk 64 n] sp]))
    (hIr : ∀ s sp hh p', MallocAddr n p' →
      (n ≠ 0 → MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp]))
        (callMem L A M "malloc" hh mallocTy (gArgs p) vs) n.toNat p'.toNat) →
      I (s, log) → I (s, log ++ mallocEvs n p' sp))
    (hW : ∀ c', MallocW c' → W c')
    (hfs : FnG ⟨L, A⟩ M bg (mallocF p) (.src (mallocF p))) (hv : argVals ⟨L, A⟩ M (gArgs p).toList = some vs)
    (hn : n ≠ 0)
    (hc : ∀ sp hh p' q Mr, MallocRet M hh ⟨A.unit, mallocTy, argTys (gArgs p), vs⟩ n p' (.ptr q) Mr →
      MemOK Mr → p' ≠ 0 → HeapPtr Mr q M.next →
      (q = .blk M.next 0 .whole ∨ ∃ b₁, b₁ ≠ M.next ∧ q = .amb b₁ M.next M.ambNext .whole) →
      HeapBlock (storePtrMem Mr s.b 0 q) M.next →
      Libc.mallocLive (log ++ mallocEvs n p' sp) p'.toNat = true →
      FrB true L m₀ A (upd S "g" (.ptr q)) (storePtrMem Mr s.b 0 q) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storePtrMem Mr s.b 0 q), log ++ mallocEvs n p' sp)) :
    Reach (openLTS L E) I W Q (.stmt (mainB.L65 p) k A stk M, log) := by
  rw [L65_eq] at hI ⊢
  refine reach_vcg_asgMallocStmt hF hl hlay ⟨rfl, hacc⟩ hK hKl hE hk rfl rfl rfl ⟨_, rfl⟩ hab hfa hz hIK hI hIc hIr
    hW hfs hv fun sp hh p' q Mr hret _ hnz _ hokM _ _ _ _ hF₂ hko _ => ?_
  obtain ⟨⟨blk, hb, heh⟩, -, hp0, hhp, hq, hml⟩ := hnz hn
  have hlt : M.next < Mr.next := Nat.lt_of_not_le fun h => by rw [hokM.fresh _ h] at hb; cases hb
  have hne : M.next ∉ [s.b] := by
    intro h
    rw [List.mem_singleton] at h
    have := hF.base.slot_lt (lookL_mem hl).1
    rw [← h] at this
    exact Nat.lt_irrefl _ this
  exact hc sp hh p' q Mr hret hokM hp0 hhp hq ⟨blk, (hko.blocks _ hlt hne).trans hb, heh⟩ hml hF₂

/-- **`canonio.c:65` with a byte count `n = 0` supplied** (a hypothetical
instantiation: canonio's request is at least 8 bytes): the fixture
checks that the null pointer is stored in `g`, the value
`canonio.c:70`'s `!g` tests. -/
example (hF : FrB true L m₀ A S M) (hl : look S "g" = some s) (hlay : s.lay = .ptr)
    (hacc : accessOf L.target (L.enums A.unit) mainB.ty7 = some (.ptr, 8))
    (hK : ∀ b, K b → b < m₀.next) (hKl : ∀ b blk, K b → M.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    (hE : E.contract "malloc" = Libc.malloc) (hk : ExtOK L E A "malloc" mallocTy bg (gArgs p) vs M)
    (hab : ∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M ((argTys (gArgs p)).zip vs) M abis →
      abis = [.mk 64 n])
    (hfa : M.choiceOf M.ambNext = none) (hz : NoEmptyExposed M) (hIK : IKeep I K)
    (hI : I (.stmt (mainB.L65 p) k A stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "malloc" [.mk 64 n] sp]))
    (hIr : ∀ s sp hh p', MallocAddr n p' →
      (n ≠ 0 → MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp]))
        (callMem L A M "malloc" hh mallocTy (gArgs p) vs) n.toNat p'.toNat) →
      I (s, log) → I (s, log ++ mallocEvs n p' sp))
    (hW : ∀ c', MallocW c' → W c')
    (hfs : FnG ⟨L, A⟩ M bg (mallocF p) (.src (mallocF p))) (hv : argVals ⟨L, A⟩ M (gArgs p).toList = some vs)
    (hn : n = 0)
    (hc : ∀ sp Mr, FrB true L m₀ A (upd S "g" (.ptr (.addr 0))) (storePtrMem Mr s.b 0 (.addr 0)) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storePtrMem Mr s.b 0 (.addr 0)), log ++ mallocEvs n 0 sp)) :
    Reach (openLTS L E) I W Q (.stmt (mainB.L65 p) k A stk M, log) := by
  rw [L65_eq] at hI ⊢
  refine reach_vcg_asgMallocStmt hF hl hlay ⟨rfl, hacc⟩ hK hKl hE hk rfl rfl rfl ⟨_, rfl⟩ hab hfa hz hIK hI hIc hIr
    hW hfs hv fun sp hh p' q Mr _ _ _ hz0 _ _ _ _ _ hF₂ _ _ => ?_
  obtain ⟨rfl, rfl⟩ := hz0 hn
  exact hc sp Mr hF₂

end

/-! ### `canonio.c:41` -/

/-- `getbyte`'s first statement, `int c = getchar();`. -/
noncomputable def getbyteInit (p : Nat → SrcPos) : Stmt :=
  match getbyteB.L41 p with
  | .block _ ss => ss[0]!
  | _ => .null

/-- `getchar`, as `canonio.c:41` designates it. -/
noncomputable def getcharF (p : Nat → SrcPos) : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global "getchar")) getbyteB.ty0 .lvalue (p 0)) false false []) getbyteB.ty1
    .rvalue (p 1)

/-- `getchar`'s type, as `canonio.c:41` calls it. -/
noncomputable abbrev getcharTy : FunType := .mk getbyteB.ty2 [] false true

theorem getbyteInit_eq (p : Nat → SrcPos) :
    getbyteInit p = .init "c" #[.store #[] (callGE (getcharF p) #[] getcharTy false getbyteB.ty2 .rvalue (p 2))] :=
  rfl

/-- **`c`'s type is a 4-byte `int`** on x86-64: the width the rule's
slot, declaration and store take, in bytes. -/
theorem getbyteC_layout (es : Array EnumInfo) (cs : Array Composite) :
    accessOf .x86_64_linux es getbyteB.ty2 = some (.int 4 true, 4) ∧
      objSize .x86_64_linux cs es getbyteB.ty2.ty = some 4 := ⟨rfl, rfl⟩

/-- No argument has the empty list of ABI values. -/
theorem toAbiList_nil {T : Target} {cs : Array Composite} {es : Array EnumInfo} {M : Mem} {abis : List AbiVal}
    (h : ToAbiList T cs es M ((argTys (#[] : Array Ast.Expr)).zip []) M abis) : abis = [] := by
  cases h; rfl

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {bg : BlockId}
  {s : Slot} {p : Nat → SrcPos} {al : Nat} {inp : List (BitVec 8)}

/-- **`canonio.c:41`**: `c` holds the byte read, or `EOF`. The call has
no arguments: their values and ABI list are derived. -/
example (hF : FrB true L m₀ A S M) (hl : look S "c" = some s) (hlay : s.lay = .int 4 true al)
    (hd : IntDecl L A "c" 4 true al)
    (hE : E.contract "getchar" = Libc.getcharFrom inp) (hk : ExtOK L E A "getchar" getcharTy bg #[] [] M)
    (hsg : L.target.isSigned .int = true)
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (getbyteInit p) k A stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "getchar" [] sp]))
    (hIr : ∀ s sp hh r ops, (callMem L A M "getchar" hh getcharTy #[] []).EnvOps
        (E.area (log ++ [.extCall "getchar" [] sp])) ops (callMem L A M "getchar" hh getcharTy #[] []) →
      GetcharRes inp (Libc.doneCalls "getchar" log) r ops →
      I (s, log) → I (s, log ++ [.extCall "getchar" [] sp, .extRet (some (.mk 32 r)) ops]))
    (hW : ∀ c', GetWx c' → W c')
    (hfs : FnG ⟨L, A⟩ M bg (getcharF p) (.src (getcharF p)))
    (hc : ∀ sp r ops Mr, GetcharRes inp (Libc.doneCalls "getchar" log) r ops → Mr.blocks = M.blocks →
      FrB true L m₀ A (upd S "c" (.int (wrapInt true 4 r.toInt))) (storeMem Mr s.b 4 r.toInt) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storeMem Mr s.b 4 r.toInt),
        log ++ [.extCall "getchar" [] sp, .extRet (some (.mk 32 r)) ops])) :
    Reach (openLTS L E) I W Q (.stmt (getbyteInit p) k A stk M, log) := by
  rw [getbyteInit_eq] at hI ⊢
  exact reach_vcg_initGetchar hF hl hlay hd hE hk rfl hsg (fun _ h => toAbiList_nil h) hIK hK hI hIc hIr hW hfs rfl
    fun sp _ r ops Mr _ hres _ hbl _ _ _ hF₂ _ _ => hc sp r ops Mr hres hbl hF₂

/-- **`canonio.c:41`, the input's next byte `0xff`**: `c` holds 255 (the
byte converted, not `EOF`), and the response is the input of the byte. -/
example (hF : FrB true L m₀ A S M) (hl : look S "c" = some s) (hlay : s.lay = .int 4 true al)
    (hd : IntDecl L A "c" 4 true al)
    (hE : E.contract "getchar" = Libc.getcharFrom inp) (hk : ExtOK L E A "getchar" getcharTy bg #[] [] M)
    (hsg : L.target.isSigned .int = true)
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (getbyteInit p) k A stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "getchar" [] sp]))
    (hIr : ∀ s sp hh r ops, (callMem L A M "getchar" hh getcharTy #[] []).EnvOps
        (E.area (log ++ [.extCall "getchar" [] sp])) ops (callMem L A M "getchar" hh getcharTy #[] []) →
      GetcharRes inp (Libc.doneCalls "getchar" log) r ops →
      I (s, log) → I (s, log ++ [.extCall "getchar" [] sp, .extRet (some (.mk 32 r)) ops]))
    (hW : ∀ c', GetWx c' → W c')
    (hfs : FnG ⟨L, A⟩ M bg (getcharF p) (.src (getcharF p)))
    (hinp : inp[Libc.doneCalls "getchar" log]? = some 0xff)
    (hc : ∀ sp Mr, Mr.blocks = M.blocks →
      FrB true L m₀ A (upd S "c" (.int 255)) (storeMem Mr s.b 4 255) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storeMem Mr s.b 4 255),
        log ++ [.extCall "getchar" [] sp, .extRet (some (.mk 32 255)) [.input 0 0xff]])) :
    Reach (openLTS L E) I W Q (.stmt (getbyteInit p) k A stk M, log) := by
  rw [getbyteInit_eq] at hI ⊢
  refine reach_vcg_initGetchar hF hl hlay hd hE hk rfl hsg (fun _ h => toAbiList_nil h) hIK hK hI hIc hIr hW hfs rfl
    fun sp _ r ops Mr _ hres _ hbl _ _ _ hF₂ _ _ => ?_
  simp only [GetcharRes, hinp] at hres
  obtain ⟨rfl, rfl⟩ := hres
  have e₁ : ((0xff : BitVec 8).zeroExtend 32 : BitVec 32) = 255 := by decide
  have e₂ : (255 : BitVec 32).toInt = 255 := by decide
  have e₃ : wrapInt true 4 255 = 255 := by decide
  rw [e₁, e₂] at hF₂ ⊢
  rw [e₃] at hF₂
  exact hc sp Mr hbl hF₂

/-- **`canonio.c:41`, at the input's end**: `c` holds `EOF`, and the
response is empty. -/
example (hF : FrB true L m₀ A S M) (hl : look S "c" = some s) (hlay : s.lay = .int 4 true al)
    (hd : IntDecl L A "c" 4 true al)
    (hE : E.contract "getchar" = Libc.getcharFrom inp) (hk : ExtOK L E A "getchar" getcharTy bg #[] [] M)
    (hsg : L.target.isSigned .int = true)
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (getbyteInit p) k A stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "getchar" [] sp]))
    (hIr : ∀ s sp hh r ops, (callMem L A M "getchar" hh getcharTy #[] []).EnvOps
        (E.area (log ++ [.extCall "getchar" [] sp])) ops (callMem L A M "getchar" hh getcharTy #[] []) →
      GetcharRes inp (Libc.doneCalls "getchar" log) r ops →
      I (s, log) → I (s, log ++ [.extCall "getchar" [] sp, .extRet (some (.mk 32 r)) ops]))
    (hW : ∀ c', GetWx c' → W c')
    (hfs : FnG ⟨L, A⟩ M bg (getcharF p) (.src (getcharF p)))
    (hinp : inp[Libc.doneCalls "getchar" log]? = none)
    (hc : ∀ sp Mr, Mr.blocks = M.blocks →
      FrB true L m₀ A (upd S "c" (.int (-1))) (storeMem Mr s.b 4 (-1)) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storeMem Mr s.b 4 (-1)),
        log ++ [.extCall "getchar" [] sp, .extRet (some (.mk 32 Libc.eof)) []])) :
    Reach (openLTS L E) I W Q (.stmt (getbyteInit p) k A stk M, log) := by
  rw [getbyteInit_eq] at hI ⊢
  refine reach_vcg_initGetchar hF hl hlay hd hE hk rfl hsg (fun _ h => toAbiList_nil h) hIK hK hI hIc hIr hW hfs rfl
    fun sp _ r ops Mr _ hres _ hbl _ _ _ hF₂ _ _ => ?_
  simp only [GetcharRes, hinp] at hres
  obtain ⟨rfl, rfl⟩ := hres
  have e₂ : (Libc.eof : BitVec 32).toInt = -1 := by decide
  have e₃ : wrapInt true 4 (-1) = -1 := by decide
  rw [e₂] at hF₂ ⊢
  rw [e₃] at hF₂
  exact hc sp Mr hbl hF₂

end

/-! ### `canonio.c:36` -/

/-- The arguments of `canonio.c:36`'s call of `putchar`. -/
noncomputable def pcArgs (p : Nat → SrcPos) : Array Ast.Expr :=
  match putbyteB.L36 p with
  | .ret (some (.mk (.cmp _ _ (.mk (.call _ es _ _) _ _ _) _ _) _ _ _)) => es
  | _ => #[]

/-- `putchar`, as `canonio.c:36` designates it. -/
noncomputable def putcharF (p : Nat → SrcPos) : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global "putchar")) putbyteB.ty0 .lvalue (p 0)) false false []) putbyteB.ty1
    .rvalue (p 1)

/-- `putchar`'s type, as `canonio.c:36` calls it. -/
noncomputable abbrev putcharTy : FunType := .mk putbyteB.ty3 [putbyteB.ty3] false true

/-- `EOF`, as `canonio.c:36` writes it. -/
noncomputable def eofE (p : Nat → SrcPos) : Ast.Expr :=
  .mk (.unary .neg (.signed 32) (.mk (.intConst 1) putbyteB.ty3 .rvalue (p 9))) putbyteB.ty3 .rvalue (p 10)

theorem L36_eq (p : Nat → SrcPos) :
    putbyteB.L36 p = .ret (some (.mk (.cmp .ne (.signed 32)
      (callGE (putcharF p) (pcArgs p) putcharTy false putbyteB.ty3 .rvalue (p 8)) (eofE p) false) putbyteB.ty3
      .rvalue (p 11))) := rfl

theorem eofE_negOne (p : Nat → SrcPos) : NegOneE (eofE p) := ⟨_, _, _, _, _, _, rfl, rfl⟩

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {bg : BlockId} {vs : List Val}
  {p : Nat → SrcPos} {so : Nat} {cv : BitVec 32}

/-- **`canonio.c:36`**: `putbyte` returns 0 exactly when `putchar`
returns `EOF`, and 1 otherwise. -/
example (hF : FrB true L m₀ A S M)
    (hE : E.contract "putchar" = Libc.putcharS so) (hk : ExtOK L E A "putchar" putcharTy bg (pcArgs p) vs M)
    (hsg : L.target.isSigned .int = true)
    (hab : ∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M ((argTys (pcArgs p)).zip vs) M abis →
      abis = [.mk 32 cv])
    (hset : ReadsSettled M (Libc.StdoutRange so)) (hIK : IKeep I K)
    (hI : I (.stmt (putbyteB.L36 p) k A stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "putchar" [.mk 32 cv] sp]))
    (hIr : ∀ s sp hh r ops, (callMem L A M "putchar" hh putcharTy (pcArgs p) vs).EnvOps
        (E.area (log ++ [.extCall "putchar" [.mk 32 cv] sp])) ops (callMem L A M "putchar" hh putcharTy (pcArgs p) vs) →
      PutcharSRes so cv r ops →
      I (s, log) → I (s, log ++ [.extCall "putchar" [.mk 32 cv] sp, .extRet (some (.mk 32 r)) ops]))
    (hW : ∀ c', PutWx c' → W c')
    (hfs : FnG ⟨L, A⟩ M bg (putcharF p) (.src (putcharF p))) (hv : argVals ⟨L, A⟩ M (pcArgs p).toList = some vs)
    (hc : ∀ sp rv ops Mr, PutcharSRes so cv rv ops → Mr.blocks = M.blocks → FrB true L m₀ A S Mr →
      Reach (openLTS L E) I W Q (.ret (.int (if rv.toInt = -1 then 0 else 1)) k A stk Mr,
        log ++ [.extCall "putchar" [.mk 32 cv] sp, .extRet (some (.mk 32 rv)) ops])) :
    Reach (openLTS L E) I W Q (.stmt (putbyteB.L36 p) k A stk M, log) := by
  rw [L36_eq] at hI ⊢
  refine reach_vcg_retPutcharCmp hF hE hk rfl hsg hab hset (eofE_negOne p) hIK hI hIc hIr hW hfs hv
    fun sp _ rv ops Mr _ hres _ hbl _ _ _ hF₂ _ => ?_
  have he : (if cmpNum .ne rv.toInt (-1) then (1 : Int) else 0) = if rv.toInt = -1 then 0 else 1 := by
    by_cases h : rv.toInt = -1 <;> simp [cmpNum, h]
  rw [he]
  exact hc sp rv ops Mr hres hbl hF₂

end

/-- **`EOF` after the byte is output** is a response `putcharS` allows,
with a read of `stdout` and the output, and `putbyte` returns 0 on it. -/
theorem putcharS_eofOut (so : Nat) (cv : BitVec 32) (v : BitVec 8) :
    PutcharSRes so cv Libc.eof [.read so v, .output 1 (cv.truncate 8)] ∧
      (if (Libc.eof : BitVec 32).toInt = -1 then (0 : Int) else 1) = 0 := by
  refine ⟨⟨?_, .inr ⟨rfl, .inr (by simp [Libc.outs])⟩⟩, by decide⟩
  intro op hop
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl
  · exact .inr ⟨so, v, rfl, Nat.le_refl _, by omega⟩
  · exact .inl ⟨_, rfl⟩

/-- `canonio.c:36`'s statement with `>` for `!=` (not in canonio): a
check of the comparison's operand order and signedness. -/
noncomputable def gtStmt (p : Nat → SrcPos) : Stmt :=
  .ret (some (.mk (.cmp .gt (.signed 32)
    (callGE (putcharF p) (pcArgs p) putcharTy false putbyteB.ty3 .rvalue (p 8)) (eofE p) false) putbyteB.ty3
    .rvalue (p 11)))

/-- **`putchar(…) > -1` is signed and in order**: the returned 255 is
greater than `-1`, `EOF` is not. -/
theorem gt_values : (if cmpNum .gt ((255 : BitVec 32).toInt) (-1) then (1 : Int) else 0) = 1 ∧
    (if cmpNum .gt ((Libc.eof : BitVec 32).toInt) (-1) then (1 : Int) else 0) = 0 := by decide

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {bg : BlockId} {vs : List Val}
  {p : Nat → SrcPos} {so : Nat} {cv : BitVec 32}

/-- **`return putchar(a) > -1;`**: the rule's value is the comparison of
the returned value with `-1`, in that order (the continuation's type);
a successful 255 returns 1 and `EOF` returns 0 (`gt_values`). -/
example (hF : FrB true L m₀ A S M)
    (hE : E.contract "putchar" = Libc.putcharS so) (hk : ExtOK L E A "putchar" putcharTy bg (pcArgs p) vs M)
    (hsg : L.target.isSigned .int = true)
    (hab : ∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M ((argTys (pcArgs p)).zip vs) M abis →
      abis = [.mk 32 cv])
    (hset : ReadsSettled M (Libc.StdoutRange so)) (hIK : IKeep I K)
    (hI : I (.stmt (gtStmt p) k A stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "putchar" [.mk 32 cv] sp]))
    (hIr : ∀ s sp hh r ops, (callMem L A M "putchar" hh putcharTy (pcArgs p) vs).EnvOps
        (E.area (log ++ [.extCall "putchar" [.mk 32 cv] sp])) ops (callMem L A M "putchar" hh putcharTy (pcArgs p) vs) →
      PutcharSRes so cv r ops →
      I (s, log) → I (s, log ++ [.extCall "putchar" [.mk 32 cv] sp, .extRet (some (.mk 32 r)) ops]))
    (hW : ∀ c', PutWx c' → W c')
    (hfs : FnG ⟨L, A⟩ M bg (putcharF p) (.src (putcharF p))) (hv : argVals ⟨L, A⟩ M (pcArgs p).toList = some vs)
    (hc : ∀ sp rv ops Mr, PutcharSRes so cv rv ops → FrB true L m₀ A S Mr →
      Reach (openLTS L E) I W Q (.ret (.int (if cmpNum .gt rv.toInt (-1) then 1 else 0)) k A stk Mr,
        log ++ [.extCall "putchar" [.mk 32 cv] sp, .extRet (some (.mk 32 rv)) ops])) :
    Reach (openLTS L E) I W Q (.stmt (gtStmt p) k A stk M, log) :=
  reach_vcg_retPutcharCmp hF hE hk rfl hsg hab hset (eofE_negOne p) hIK hI hIc hIr hW hfs hv
    fun sp _ rv ops Mr _ hres _ _ _ _ _ hF₂ _ => hc sp rv ops Mr hres hF₂

end

end VerifiedCC.Logic.VCG.Examples.LibcCanonio
