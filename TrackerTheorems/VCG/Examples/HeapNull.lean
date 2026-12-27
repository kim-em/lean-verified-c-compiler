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
(`raw_none`: `ambNonNullB` asks both candidates alive); the memory reads
`q` as `.blk b 0`, and the comparison is false (`raw_none`).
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

end

end VerifiedCC.Logic.VCG.Examples.HeapNullEx
