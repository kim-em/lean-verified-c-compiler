/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapNull
import TrackerTheorems.VCG.Examples.HeapAmb

/-!
# `if (q == NULL)` with `q`'s lower candidate dead

For `VCG/HeapNull.lean`: `q`, an `int *` local, holds the ambiguity
`.amb b₁ b i` of a `malloc` result with no choice made, its lower
candidate `b₁` dead (freed after the conversion that made the pointer)
and `b` alive. `ptrEqVal` of the raw pointers has no value
(`raw_none`: `ambNonNullB` asks both candidates alive). The load of `q`
gives the raw `.amb b₁ b i`; `Red.ptrEq` normalizes it to `.blk b 0` at
the comparison, and pointer equality with `NULL` is false
(`EqFacts.heapNullR`), so `q == NULL` is `0` and `q != NULL` is `1`
(`iteNullDeadLow` and its siblings).

* `iteNull`, `iteNullDeadLow`: `q == NULL`, `NULL` one conversion.
* `eqNullV`, `neNullV`, `nullEqV`, `nullNeV`: the four operator and
  operand orders, `NULL` as the frontend gives it (`nulV`:
  `(int *)(void *)0`, nauty.c:411's form), the lower candidate dead.
* `eqNullBlk`: `q` the start `.blk b 0` of a live block (`HeapPtr`'s
  normal-form arm).
-/

namespace VerifiedCC.Logic.VCG.Examples.HeapNullEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run
open VerifiedCC.Logic.VCG.Examples.HeapAmbEx

/-- The value of the `int *` local `x`. -/
abbrev pv (x : String) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) tP .lvalue l) false false []) tP .rvalue l

/-- `NULL`, `0` converted to `int *`. -/
abbrev nul (l : SrcPos) : Ast.Expr :=
  .mk (.conv .nullToPointer (.mk (.intConst 0) tI .rvalue l) false false []) tP .rvalue l

/-- `q == NULL`. -/
abbrev isNull (l : SrcPos) : Ast.Expr :=
  .mk (.cmp .eq .pointer (pv "q" l) (nul l) false) tI .rvalue l

/-- `void *`. -/
abbrev tVP : QualType := .mk (.pointer (.mk .void {} none)) {} none

/-- `NULL` as the frontend gives it (nauty.c:411): `0` converted to
`void *`, then to `int *`. -/
abbrev nulV (l : SrcPos) : Ast.Expr :=
  .mk (.conv .nullToPointer (.mk (.conv .nullToPointer (.mk (.intConst 0) tI .rvalue l) true false [])
    tVP .rvalue l) false false []) tP .rvalue l

/-- `a o b` at `int`. -/
abbrev cmpN (o : CmpOp) (a b : Ast.Expr) (l : SrcPos) : Ast.Expr :=
  .mk (.cmp o .pointer a b false) tI .rvalue l

/-- The nested `NULL` is the null address. -/
theorem nulV_val {L : Linked} {A : Act} {M : Mem} {l : SrcPos} :
    VerifiedCC.Logic.ptrVal ⟨L, A⟩ M (nulV l) = some (.addr 0) :=
  pv_nullPtr rfl (pv_null rfl (by simp [pureVal]))

/-- The gap: with `b₁` dead, `ptrEqVal` of the raw pointers has no value. -/
theorem raw_none {M : Mem} {b₁ b : BlockId} {i : Nat} (hd : M.aliveB b₁ = false) :
    ptrEqVal M (.amb b₁ b i .whole) (.addr 0) = none := by
  simp [ptrEqVal, ambNonNullB, hd]

section
variable {L : Linked} {E' : EnvSpec} {I : State × List Event → Prop} {K : BlockId → Prop} {W Q : State × List Event → Prop}
  {log : List Event} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`if (q == NULL) t else e` takes `e`**, `q` an uncommitted
ambiguity whatever `b₁`'s liveness: the branch runs at the memory with
the comparison's observation. -/
theorem iteNull (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sq : Slot}
    (hlq : look S "q" = some sq) (hlo : LayOK L A tP .ptr) {b₁ b : BlockId} {i : Nat}
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b i .whole)) (hne : b₁ ≠ b) (hch : M.choiceOf i = none)
    (hb : M.isAlive b) (hK : ∀ b, K b → b < m₀.next) {t e : Stmt}
    (hI : I (.stmt (.ite (isNull l) t e) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' →
      I (.stmt e k A stk M', log) → Reach (openLTS L E') I W Q (.stmt e k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (isNull l) t e) k A stk M, log) := by
  have hqv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ M (pv "q" l) = some (.amb b₁ b i .whole) := hF.ptrVal_at hlq hlo hq
  have hnv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ M (nul l) = some (.addr 0) := pv_null rfl (by simp [pureVal])
  have hhp : HeapPtr M (.amb b₁ b i .whole) b := .inr ⟨rfl, b₁, i, hne, rfl, hch⟩
  exact reach_vcg_iteHeapNullR hIK hF (.inl rfl) hqv hnv hhp hb hK hI
    (fun _ _ _ _ _ hx _ => absurd hx (by decide)) (fun cs M' hF' ho _ _ hI' => h cs M' hF' ho hI')

/-- **`q`'s lower candidate dead** (`raw_none`): `ptrEqVal`, and so
`condVal`, has no value, while the rule takes the `else` branch. -/
theorem iteNullDeadLow (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sq : Slot}
    (hlq : look S "q" = some sq) (hlo : LayOK L A tP .ptr) {b₁ b : BlockId} {i : Nat}
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b i .whole)) (hne : b₁ ≠ b) (hch : M.choiceOf i = none)
    (hd : M.aliveB b₁ = false) (hb : M.isAlive b) (hK : ∀ b, K b → b < m₀.next) {t e : Stmt}
    (hI : I (.stmt (.ite (isNull l) t e) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' →
      I (.stmt e k A stk M', log) → Reach (openLTS L E') I W Q (.stmt e k A stk M', log)) :
    ptrEqVal M (.amb b₁ b i .whole) (.addr 0) = none ∧
      Reach (openLTS L E') I W Q (.stmt (.ite (isNull l) t e) k A stk M, log) :=
  ⟨raw_none hd, iteNull hIK hF hlq hlo hq hne hch hb hK hI h⟩


/-- **`if (q == NULL)`, `NULL` nested** (nauty.c:411's form), `q`'s
lower candidate dead: the `else` branch. -/
theorem eqNullV (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sq : Slot}
    (hlq : look S "q" = some sq) (hlo : LayOK L A tP .ptr) {b₁ b : BlockId} {i : Nat}
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b i .whole)) (hne : b₁ ≠ b) (hch : M.choiceOf i = none)
    (hd : M.aliveB b₁ = false) (hb : M.isAlive b) (hK : ∀ b, K b → b < m₀.next) {t e : Stmt}
    (hI : I (.stmt (.ite (cmpN .eq (pv "q" l) (nulV l) l) t e) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' →
      I (.stmt e k A stk M', log) → Reach (openLTS L E') I W Q (.stmt e k A stk M', log)) :
    ptrEqVal M (.amb b₁ b i .whole) (.addr 0) = none ∧
      Reach (openLTS L E') I W Q (.stmt (.ite (cmpN .eq (pv "q" l) (nulV l) l) t e) k A stk M, log) :=
  ⟨raw_none hd, reach_vcg_iteHeapNullR hIK hF (.inl rfl) (hF.ptrVal_at hlq hlo hq) nulV_val
    (.inr ⟨rfl, b₁, i, hne, rfl, hch⟩) hb hK hI
    (fun _ _ _ _ _ hx _ => absurd hx (by decide)) (fun cs M' hF' ho _ _ hI' => h cs M' hF' ho hI')⟩

/-- **`if (q != NULL)`**, `NULL` nested, `q`'s lower candidate dead: the
`then` branch. -/
theorem neNullV (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sq : Slot}
    (hlq : look S "q" = some sq) (hlo : LayOK L A tP .ptr) {b₁ b : BlockId} {i : Nat}
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b i .whole)) (hne : b₁ ≠ b) (hch : M.choiceOf i = none)
    (hd : M.aliveB b₁ = false) (hb : M.isAlive b) (hK : ∀ b, K b → b < m₀.next) {t e : Stmt}
    (hI : I (.stmt (.ite (cmpN .ne (pv "q" l) (nulV l) l) t e) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' →
      I (.stmt t k A stk M', log) → Reach (openLTS L E') I W Q (.stmt t k A stk M', log)) :
    ptrEqVal M (.amb b₁ b i .whole) (.addr 0) = none ∧
      Reach (openLTS L E') I W Q (.stmt (.ite (cmpN .ne (pv "q" l) (nulV l) l) t e) k A stk M, log) :=
  ⟨raw_none hd, reach_vcg_iteHeapNullR hIK hF (.inr rfl) (hF.ptrVal_at hlq hlo hq) nulV_val
    (.inr ⟨rfl, b₁, i, hne, rfl, hch⟩) hb hK hI
    (fun cs M' hF' ho _ _ hI' => h cs M' hF' ho hI') (fun _ _ _ _ _ hx _ => absurd hx (by decide))⟩

/-- **`if (NULL == q)`**, `NULL` nested, `q`'s lower candidate dead: the
`else` branch. -/
theorem nullEqV (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sq : Slot}
    (hlq : look S "q" = some sq) (hlo : LayOK L A tP .ptr) {b₁ b : BlockId} {i : Nat}
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b i .whole)) (hne : b₁ ≠ b) (hch : M.choiceOf i = none)
    (hd : M.aliveB b₁ = false) (hb : M.isAlive b) (hK : ∀ b, K b → b < m₀.next) {t e : Stmt}
    (hI : I (.stmt (.ite (cmpN .eq (nulV l) (pv "q" l) l) t e) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' →
      I (.stmt e k A stk M', log) → Reach (openLTS L E') I W Q (.stmt e k A stk M', log)) :
    ptrEqVal M (.amb b₁ b i .whole) (.addr 0) = none ∧
      Reach (openLTS L E') I W Q (.stmt (.ite (cmpN .eq (nulV l) (pv "q" l) l) t e) k A stk M, log) :=
  ⟨raw_none hd, reach_vcg_iteHeapNullL hIK hF (.inl rfl) nulV_val (hF.ptrVal_at hlq hlo hq)
    (.inr ⟨rfl, b₁, i, hne, rfl, hch⟩) hb hK hI
    (fun _ _ _ _ _ hx _ => absurd hx (by decide)) (fun cs M' hF' ho _ _ hI' => h cs M' hF' ho hI')⟩

/-- **`if (NULL != q)`**, `NULL` nested, `q`'s lower candidate dead: the
`then` branch. -/
theorem nullNeV (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sq : Slot}
    (hlq : look S "q" = some sq) (hlo : LayOK L A tP .ptr) {b₁ b : BlockId} {i : Nat}
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b i .whole)) (hne : b₁ ≠ b) (hch : M.choiceOf i = none)
    (hd : M.aliveB b₁ = false) (hb : M.isAlive b) (hK : ∀ b, K b → b < m₀.next) {t e : Stmt}
    (hI : I (.stmt (.ite (cmpN .ne (nulV l) (pv "q" l) l) t e) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' →
      I (.stmt t k A stk M', log) → Reach (openLTS L E') I W Q (.stmt t k A stk M', log)) :
    ptrEqVal M (.amb b₁ b i .whole) (.addr 0) = none ∧
      Reach (openLTS L E') I W Q (.stmt (.ite (cmpN .ne (nulV l) (pv "q" l) l) t e) k A stk M, log) :=
  ⟨raw_none hd, reach_vcg_iteHeapNullL hIK hF (.inr rfl) nulV_val (hF.ptrVal_at hlq hlo hq)
    (.inr ⟨rfl, b₁, i, hne, rfl, hch⟩) hb hK hI
    (fun cs M' hF' ho _ _ hI' => h cs M' hF' ho hI') (fun _ _ _ _ _ hx _ => absurd hx (by decide))⟩

/-- **`if (q == NULL)`, `q` the start `.blk b 0` of a live block**
(`HeapPtr`'s normal-form arm): the `else` branch. -/
theorem eqNullBlk (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sq : Slot}
    (hlq : look S "q" = some sq) (hlo : LayOK L A tP .ptr) {b : BlockId}
    (hq : ptrCellAt M sq.b 0 8 = some (.blk b 0 .whole)) (hb : M.isAlive b) (hK : ∀ b, K b → b < m₀.next)
    {t e : Stmt} (hI : I (.stmt (.ite (cmpN .eq (pv "q" l) (nulV l) l) t e) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' →
      I (.stmt e k A stk M', log) → Reach (openLTS L E') I W Q (.stmt e k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (cmpN .eq (pv "q" l) (nulV l) l) t e) k A stk M, log) :=
  reach_vcg_iteHeapNullR hIK hF (.inl rfl) (hF.ptrVal_at hlq hlo hq) nulV_val (PtrTo.blk b 0) hb hK hI
    (fun _ _ _ _ _ hx _ => absurd hx (by decide)) (fun cs M' hF' ho _ _ hI' => h cs M' hF' ho hI')

end

end VerifiedCC.Logic.VCG.Examples.HeapNullEx
