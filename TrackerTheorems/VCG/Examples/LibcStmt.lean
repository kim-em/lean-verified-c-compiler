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

* `canonio.c:65`, `g = (graph *)malloc(…);` (`mainB.L65`): an instance
  of `reach_vcg_asgMallocStmt`. For a non-empty allocation the
  continuation gets the new block as the environment's heap
  (`HeapBlock`, the premise `FrT.mallocRet` derives) and its liveness in
  the trace from this call's own events (`log ++ mallocEvs n p sp`, the
  premise `reach_vcgT_freeTrackedStmt` takes); for an empty one, the
  null pointer stored in `g`, the case `canonio.c:70`'s `!g` tests.
* `canonio.c:41`, `int c = getchar();` (the first statement of
  `getbyte`'s block, `getbyteB.L41`): an instance of
  `reach_vcg_initGetchar`.
* `canonio.c:36`, `return putchar((int)(b & 255)) != EOF;`
  (`putbyteB.L36`): an instance of `reach_vcg_retPutcharCmp`, the value
  returned 0 exactly when `putchar` returns `EOF`.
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

noncomputable section

/-! ### `canonio.c:65` -/

/-- The arguments of `canonio.c:65`'s call of `malloc`. -/
def gArgs (p : Nat → SrcPos) : Array Ast.Expr :=
  match mainB.L65 p with
  | .expr (.mk (.assign _ (.mk (.conv _ (.mk (.call _ es _ _) _ _ _) _ _ _) _ _ _)) _ _ _) => es
  | _ => #[]

/-- `malloc`, as `canonio.c:65` designates it. -/
def mallocF (p : Nat → SrcPos) : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global "malloc")) mainB.ty8 .lvalue (p 57)) false false []) mainB.ty9
    .rvalue (p 58)

/-- `malloc`'s type, as `canonio.c:65` calls it. -/
abbrev mallocTy : FunType := .mk mainB.ty11 [mainB.ty6] false true

theorem L65_eq (p : Nat → SrcPos) :
    mainB.L65 p = .expr (asgCE (.mk (.var (.local "g")) mainB.ty7 .lvalue (p 56)) (mallocF p) (gArgs p) mallocTy
      false mainB.ty11 .rvalue (p 67) false false [] mainB.ty7 .rvalue (p 68) mainB.ty7 .rvalue (p 69)) := rfl

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {bg : BlockId} {vs : List Val}
  {s : Slot} {n : BitVec 64} {p : Nat → SrcPos}

/-- **`canonio.c:65`, a non-empty allocation**: the continuation is
given the new block as the environment's heap and its liveness taken
from this call's own events. -/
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
      MemOK Mr → HeapBlock Mr M.next → p' ≠ 0 →
      Libc.mallocLive (log ++ mallocEvs n p' sp) p'.toNat = true →
      FrB true L m₀ A (upd S "g" (.ptr q)) (storePtrMem Mr s.b 0 q) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storePtrMem Mr s.b 0 q), log ++ mallocEvs n p' sp)) :
    Reach (openLTS L E) I W Q (.stmt (mainB.L65 p) k A stk M, log) := by
  rw [L65_eq] at hI ⊢
  exact reach_vcg_asgMallocStmt hF hl hlay ⟨rfl, hacc⟩ hK hKl hE hk rfl rfl rfl ⟨_, rfl⟩ hab hfa hz hIK hI hIc hIr
    hW hfs hv fun sp hh p' q Mr hret _ hnz _ hokM _ _ _ _ hF₂ _ _ =>
      hc sp hh p' q Mr hret hokM (hnz hn).1 (hnz hn).2.2.1 (hnz hn).2.2.2.2.2 hF₂

/-- **`canonio.c:65`, an empty allocation**: `g` holds the null pointer,
which `canonio.c:70`'s `!g` tests. -/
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
def getbyteInit (p : Nat → SrcPos) : Stmt :=
  match getbyteB.L41 p with
  | .block _ ss => ss[0]!
  | _ => .null

/-- `getchar`, as `canonio.c:41` designates it. -/
def getcharF (p : Nat → SrcPos) : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global "getchar")) getbyteB.ty0 .lvalue (p 0)) false false []) getbyteB.ty1
    .rvalue (p 1)

/-- `getchar`'s type, as `canonio.c:41` calls it. -/
abbrev getcharTy : FunType := .mk getbyteB.ty2 [] false true

theorem getbyteInit_eq (p : Nat → SrcPos) :
    getbyteInit p = .init "c" #[.store #[] (callGE (getcharF p) #[] getcharTy false getbyteB.ty2 .rvalue (p 2))] :=
  rfl

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {bg : BlockId} {vs : List Val}
  {s : Slot} {p : Nat → SrcPos} {al : Nat} {inp : List (BitVec 8)}

/-- **`canonio.c:41`**: `c` holds the byte read, or `EOF`. -/
example (hF : FrB true L m₀ A S M) (hl : look S "c" = some s) (hlay : s.lay = .int 32 true al)
    (hd : IntDecl L A "c" 32 true al)
    (hE : E.contract "getchar" = Libc.getcharFrom inp) (hk : ExtOK L E A "getchar" getcharTy bg #[] vs M)
    (hsg : L.target.isSigned .int = true)
    (hab : ∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M ((argTys #[]).zip vs) M abis → abis = [])
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (getbyteInit p) k A stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "getchar" [] sp]))
    (hIr : ∀ s sp hh r ops, (callMem L A M "getchar" hh getcharTy #[] vs).EnvOps
        (E.area (log ++ [.extCall "getchar" [] sp])) ops (callMem L A M "getchar" hh getcharTy #[] vs) →
      GetcharRes inp (Libc.doneCalls "getchar" log) r ops →
      I (s, log) → I (s, log ++ [.extCall "getchar" [] sp, .extRet (some (.mk 32 r)) ops]))
    (hW : ∀ c', GetWx c' → W c')
    (hfs : FnG ⟨L, A⟩ M bg (getcharF p) (.src (getcharF p))) (hv : argVals ⟨L, A⟩ M (#[] : Array Ast.Expr).toList = some vs)
    (hc : ∀ sp r ops Mr, GetcharRes inp (Libc.doneCalls "getchar" log) r ops → Mr.blocks = M.blocks →
      FrB true L m₀ A (upd S "c" (.int (wrapInt true 32 r.toInt))) (storeMem Mr s.b 32 r.toInt) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storeMem Mr s.b 32 r.toInt),
        log ++ [.extCall "getchar" [] sp, .extRet (some (.mk 32 r)) ops])) :
    Reach (openLTS L E) I W Q (.stmt (getbyteInit p) k A stk M, log) := by
  rw [getbyteInit_eq] at hI ⊢
  exact reach_vcg_initGetchar hF hl hlay hd hE hk rfl hsg hab hIK hK hI hIc hIr hW hfs hv
    fun sp _ r ops Mr _ hres _ hbl _ _ _ hF₂ _ _ => hc sp r ops Mr hres hbl hF₂

end

/-! ### `canonio.c:36` -/

/-- The arguments of `canonio.c:36`'s call of `putchar`. -/
def pcArgs (p : Nat → SrcPos) : Array Ast.Expr :=
  match putbyteB.L36 p with
  | .ret (some (.mk (.cmp _ _ (.mk (.call _ es _ _) _ _ _) _ _) _ _ _)) => es
  | _ => #[]

/-- `putchar`, as `canonio.c:36` designates it. -/
def putcharF (p : Nat → SrcPos) : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global "putchar")) putbyteB.ty0 .lvalue (p 0)) false false []) putbyteB.ty1
    .rvalue (p 1)

/-- `putchar`'s type, as `canonio.c:36` calls it. -/
abbrev putcharTy : FunType := .mk putbyteB.ty3 [putbyteB.ty3] false true

/-- `EOF`, as `canonio.c:36` writes it. -/
def eofE (p : Nat → SrcPos) : Ast.Expr :=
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

end

end VerifiedCC.Logic.VCG.Examples.LibcCanonio
