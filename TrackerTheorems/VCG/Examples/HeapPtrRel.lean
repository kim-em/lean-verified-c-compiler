/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapPtrRel
import TrackerTheorems.VCG.Examples.HeapAmb

/-!
# A relational comparison of a heap pointer with itself, moved

`q + n > q`, with `q` a pointer local that holds the ambiguous pointer
`.amb b₁ b₂ i` of two adjacent blocks, no choice made for its class (the
cell of `HeapAmb`), the only cell. In the view, where `q` is `b₂`'s
literal, the comparison is of offsets `4 * n` and `0` of `b₂`: true
exactly when `n > 0`.

The real run reads the stored ambiguity for both operands. For `n > 0`
the step `q + n` commits `q`'s class (`Mem.PtrAdd.ambUp`), so whichever
operand runs second reads a block pointer, and the comparison is of two
block pointers into `b₂` (`Mem.SameObj.blk`) or, when `q` ran first, of
the ambiguity and a block pointer into its upper block
(`Mem.SameObj.ambSecond`, committing a class already committed). For
`n = 0` nothing commits and both operands are the one ambiguity
(`Mem.SameObj.ambSame`). The cells' premise `HSameAmb` holds for the
single cell by `hSameAmb_single`.

The comparison is the test of `if`, `while` and `for` (`reach_vcg_iteRel`,
`reach_vcg_whileRel`, `reach_vcg_forRel`): nauty's EMPTYSET loops
`for (es = …; --es >= g;)` and longprune's `while (bottom < top)` have
these forms; the `if` is a generic one.
-/

namespace VerifiedCC.Logic.VCG.Examples.HeapPtrRelEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run
open VerifiedCC.Logic.VCG.Examples.HeapAmbEx

/-- `q`, read. -/
abbrev qE (l : SrcPos) : Ast.Expr := .mk (.conv .lvalue (.mk (.var (.local "q")) tP .lvalue l) false false []) tP .rvalue l

/-- `q + n > q`. -/
abbrev relE (n : Nat) (l : SrcPos) : Ast.Expr :=
  .mk (.cmp .gt .pointer (.mk (.ptrAdd (qE l) (.mk (.intConst n) tI .rvalue l) 4 false) tP .rvalue l) (qE l) false)
    tI .rvalue l

/-- The only cell: `q`'s. -/
abbrev qcell (sq b₁ b₂ : BlockId) (i : Nat) : HCell := ⟨sq, 0, .amb b₁ b₂ i .whole, b₂, 0⟩

section
variable {L : Linked} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **The comparison's premises**: the view's value is `n > 0`. -/
theorem prelH (hF : FrB heap L m₀ A S M) {l : SrcPos} {sq : Slot} (hlq : look S "q" = some sq)
    (hlo : LayOK L A tP .ptr) {b₁ b₂ : BlockId} {i : Nat} (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) {blk : Block} (hb : M.blocks b₂ = some blk) (ha : blk.alive = true)
    (ho : blk.isObject = true) {n : Nat} (hn : 4 * n ≤ blk.size) (hs : 0 < blk.size) :
    PRelH ⟨L, A⟩ M [qcell sq.b b₁ b₂ i] .gt (.mk (.ptrAdd (qE l) (.mk (.intConst n) tI .rvalue l) 4 false) tP .rvalue l)
      (qE l) false tI .rvalue l (if 0 < n then 1 else 0) := by
  have hD : HDisj [qcell sq.b b₁ b₂ i] := by
    intro c hc d hd _ _ _; simp only [List.mem_singleton] at hc hd; subst hc hd; exact ⟨rfl, rfl⟩
  have hqv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M [qcell sq.b b₁ b₂ i]) (qE l) = some (.blk b₂ 0 .whole) :=
    hF.ptrVal_at hlq hlo (ptrCellAt_hview_lit hD (c := qcell sq.b b₁ b₂ i) (by simp) hq)
  have hbv : (hview M [qcell sq.b b₁ b₂ i]).blocks b₂ = some (wblk [qcell sq.b b₁ b₂ i] b₂ blk) := by
    rw [hview_blocks, hb]; rfl
  have hav := ptrVal_ptrAdd (X := ⟨L, A⟩) (sz := 4) (pt := tP) (cat := .rvalue) (l := l) (k := n)
    (i := .mk (.intConst n) tI .rvalue l) hqv rfl hbv ha ho (by simp [wblk]) (by omega) (by simp [wblk]; omega)
  have hav' : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M [qcell sq.b b₁ b₂ i])
      (.mk (.ptrAdd (qE l) (.mk (.intConst n) tI .rvalue l) 4 false) tP .rvalue l) = some (.blk b₂ (4 * n) .whole) := by
    rw [hav]; congr 2; omega
  have hlive : (hview M [qcell sq.b b₁ b₂ i]).isLiveObject b₂ := ⟨_, hbv, ha, ho⟩
  have hv := condVal_ptrRel (o := .gt) (fe := false) (ty := tI) (cat := .rvalue) (loc := l) (by simp) hav' hqv hlive
  refine ⟨by simp, .ptrAdd (.conv (.inl rfl) .var) .intConst, .conv (.inl rfl) .var, ?_, ?_,
    hSameAmb_single M _⟩
  · rw [hv]; congr 1; simp [cmpNum]; omega
  · intro c hc
    simp only [List.mem_singleton] at hc; subst hc
    exact ⟨hq, .inr ⟨rfl, b₁, i, hne, rfl, hch⟩, by simp [Mem.aliveB, hb, ha], by simp [Mem.blockSize, hb]; omega⟩

end

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {l : SrcPos}
  {sq : Slot} {b₁ b₂ : BlockId} {i : Nat} {blk : Block} {n : Nat}

/-- **`if (q + n > q) t else f`**: `t` exactly when `n > 0`, in a real
memory of the run with its frame, the cell still a heap cell. -/
theorem ite_rel (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hlq : look S "q" = some sq) (hlo : LayOK L A tP .ptr)
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole)) (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none)
    (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) (hn : 4 * n ≤ blk.size)
    (hs : 0 < blk.size) {t f : Stmt} (hI : I (.stmt (.ite (relE n l) t f) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' [qcell sq.b b₁ b₂ i] →
      I (.stmt (if 0 < n then t else f) k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt (if 0 < n then t else f) k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (relE n l) t f) k A stk M, log) := by
  refine reach_vcg_iteRel hIK hF (prelH hF hlq hlo hq hne hch hb ha ho hn hs) hI ?_
  intro m₀' M' hF' _ _ _ _ _ _ hE hI'
  have e : (if (if 0 < n then (1 : Int) else 0) ≠ 0 then t else f) = (if 0 < n then t else f) := by
    by_cases h0 : 0 < n <;> simp [h0]
  rw [e] at hI' ⊢
  exact h m₀' M' hF' hE hI'

/-- With `n = 1`: the comparison commits `q`'s class, and `t` runs. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hlq : look S "q" = some sq) (hlo : LayOK L A tP .ptr)
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole)) (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none)
    (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) (hn : 4 ≤ blk.size)
    {t f : Stmt} (hI : I (.stmt (.ite (relE 1 l) t f) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' [qcell sq.b b₁ b₂ i] → I (.stmt t k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt t k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (relE 1 l) t f) k A stk M, log) :=
  ite_rel hIK hF hlq hlo hq hne hch hb ha ho (by omega) (by omega) hI (by simpa using h)

/-- With `n = 0`: nothing commits, both operands are the ambiguity
(`SameObj.ambSame`), and `f` runs. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hlq : look S "q" = some sq) (hlo : LayOK L A tP .ptr)
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole)) (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none)
    (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) (hs : 0 < blk.size)
    {t f : Stmt} (hI : I (.stmt (.ite (relE 0 l) t f) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' [qcell sq.b b₁ b₂ i] → I (.stmt f k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt f k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (relE 0 l) t f) k A stk M, log) :=
  ite_rel hIK hF hlq hlo hq hne hch hb ha ho (by omega) hs hI (by simpa using h)

/-- **`while (q + n > q) body`**'s test. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hlq : look S "q" = some sq) (hlo : LayOK L A tP .ptr)
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole)) (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none)
    (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) (hn : 4 * n ≤ blk.size)
    (hs : 0 < blk.size) {body : Stmt} (hI : I (.stmt (.while (relE n l) body) k A stk M, log))
    (ht : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' [qcell sq.b b₁ b₂ i] → 0 < n →
      I (.stmt body (.loopWhile (relE n l) body k) A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt body (.loopWhile (relE n l) body k) A stk M', log))
    (hf : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' [qcell sq.b b₁ b₂ i] → n = 0 →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.while (relE n l) body) k A stk M, log) :=
  reach_vcg_whileRel hIK hF (prelH hF hlq hlo hq hne hch hb ha ho hn hs) hI
    (fun m₀' M' hF' _ _ _ _ _ _ hE hx hI' => ht m₀' M' hF' hE (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hx) hI')
    (fun m₀' M' hF' _ _ _ _ _ _ hE hx hI' => hf m₀' M' hF' hE (Nat.eq_zero_of_not_pos fun h0 => by simp [h0] at hx) hI')

/-- **`for (…; q + n > q; …) body`**'s test. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hlq : look S "q" = some sq) (hlo : LayOK L A tP .ptr)
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole)) (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none)
    (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) (hn : 4 * n ≤ blk.size)
    (hs : 0 < blk.size) {st : Option Ast.Expr} {body : Stmt} {fi : ForInit}
    (hI : I (.stmt (.for (some (relE n l)) st body fi) k A stk M, log))
    (ht : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' [qcell sq.b b₁ b₂ i] → 0 < n →
      I (.stmt body (.loopFor (some (relE n l)) st body fi k) A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt body (.loopFor (some (relE n l)) st body fi k) A stk M', log))
    (hf : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' [qcell sq.b b₁ b₂ i] → n = 0 →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.for (some (relE n l)) st body fi) k A stk M, log) :=
  reach_vcg_forRel hIK hF (prelH hF hlq hlo hq hne hch hb ha ho hn hs) hI
    (fun m₀' M' hF' _ _ _ _ _ _ hE hx hI' => ht m₀' M' hF' hE (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hx) hI')
    (fun m₀' M' hF' _ _ _ _ _ _ hE hx hI' => hf m₀' M' hF' hE (Nat.eq_zero_of_not_pos fun h0 => by simp [h0] at hx) hI')

end

end VerifiedCC.Logic.VCG.Examples.HeapPtrRelEx
