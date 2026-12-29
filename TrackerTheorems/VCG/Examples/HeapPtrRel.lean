/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapPtrRel
import TrackerTheorems.VCG.Examples.HeapAmb

/-!
# A relational comparison of a heap pointer with itself, moved

`q + n > q`, a synthetic test, with `q` a pointer local that holds the
ambiguous pointer `.amb b₁ b₂ i` of two adjacent blocks, no choice made
for its class (the cell of `HeapAmb`), the only cell. In the view, where
`q` is `b₂`'s literal, the comparison is of offsets `4 * n` and `0` of
`b₂`: true exactly when `n > 0`.

The real run's loads of `q` return the stored ambiguity, whatever has
been committed. For `n > 0` the step `q + n` (`Red.ptrAdd`) returns a
block pointer into `b₂` and commits `q`'s class: by `Mem.PtrAdd.ambUp`
with `b₁` alive, or, with `b₁` dead, by `Mem.PtrAdd.blk` on the
normalized `b₂` start, the commit recorded all the same (`commitAdd`);
the comparison's step (`Red.ptrRel`) then normalizes the raw `q`
to `b₂`'s start, whichever operand ran first, and compares two block
pointers (`Mem.SameObj.blk`). For `n = 0` nothing commits: with `b₁`
alive both operands are the one ambiguity (`Mem.SameObj.ambSame`); with
`b₁` dead both normalize to `b₂`'s start (`SameObj.blk`); the result is
false and the choice stays open either way. The cells' premise
`HSameAmb` holds for the single cell by `hSameAmb_single`.

Two cells: `q + n > p`, with `p` and `q` holding ambiguities of the same
candidate pair of blocks whose identifiers are of one class (copies of
one ambiguity, or two identifiers already linked, where
`SameObj.ambLink`'s step changes nothing), `HSameAmb` by
`hSameAmb_cells₂`. With classes that differ: for `n > 0`, `q + n > p`
and `p < q + n` (`prelH₂_o`, `prelH₂_o'`; with `b₁` live, the node's
steps `SameObj.secondAmb` and `ambSecond`), where `q + n`'s view value is no
cell's literal (`hSameAmb_cells₂_off`); and, with `b₁` dead, any `n`
(`prelH₂_dead`), where neither cell is ambiguous in `M`
(`hSameAmb_cells₂_dead`). The operators `<`, `<=` and `>=`, and both
operand orders for one cell, are `prelH_o` and `prelH_o'`, through
`ite_of`.

The comparison is the test of `if`, `while` and `for`
(`reach_vcg_iteRel`, `reach_vcg_whileRel`, `reach_vcg_forRel`), the
forms of nauty's EMPTYSET loops' test `es_ > (setword *)g` and
longprune's `while (bottom < top)`; the `if` is a generic one. The
fixtures' tests are synthetic, not the frozen conditions.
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
    fun _ _ => hSameAmb_single M _ _ _⟩
  · rw [hv]; congr 1; simp [cmpNum]; omega
  · intro c hc
    simp only [List.mem_singleton] at hc; subst hc
    exact ⟨hq, .inr ⟨rfl, b₁, i, hne, rfl, hch⟩, by simp [Mem.aliveB, hb, ha], by simp [Mem.blockSize, hb]; omega⟩


/-! ### Two cells: copies, or identifiers already linked -/

/-- `p`, read. -/
abbrev pE (l : SrcPos) : Ast.Expr := .mk (.conv .lvalue (.mk (.var (.local "p")) tP .lvalue l) false false []) tP .rvalue l

/-- `q + n > p`. -/
abbrev relE₂ (n : Nat) (l : SrcPos) : Ast.Expr :=
  .mk (.cmp .gt .pointer (.mk (.ptrAdd (qE l) (.mk (.intConst n) tI .rvalue l) 4 false) tP .rvalue l) (pE l) false)
    tI .rvalue l

/-- The cells of `p` and `q`: ambiguities of one pair of blocks, with
identifiers `j` and `i` (`j = i` for copies). -/
abbrev cells₂ (sp sq b₁ b₂ : BlockId) (i j : Nat) : List HCell :=
  [⟨sp, 0, .amb b₁ b₂ j .whole, b₂, 0⟩, qcell sq b₁ b₂ i]

/-- **Two cells meet `HSameAmb`**, for every pair of operand values,
when they are ambiguities of the same candidate pair of blocks and their
identifiers are of one class: copies of one ambiguity (`j = i`), or two
identifiers already linked (`ambLink`'s step changes nothing). -/
theorem hSameAmb_cells₂ {M : Mem} {sp sq b₁ b₂ : BlockId} {i j : Nat} (hrep : M.ambRep i = M.ambRep j)
    {pa pb : Ptr} : HSameAmb M (cells₂ sp sq b₁ b₂ i j) pa pb := by
  intro c hc d hd _ _ b b' b'' i' j' s s' e₁ e₂ _ _
  simp only [cells₂, List.mem_cons, List.not_mem_nil, or_false] at hc hd
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> cases e₁ <;> cases e₂ <;> simp [hrep]

theorem prelH₂ (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq : Slot} (hlp : look S "p" = some sp)
    (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr) {b₁ b₂ : BlockId} {i j : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.amb b₁ b₂ j .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) (hrep : M.ambRep i = M.ambRep j) {blk : Block}
    (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) {n : Nat}
    (hn : 4 * n ≤ blk.size) (hs : 0 < blk.size) :
    PRelH ⟨L, A⟩ M (cells₂ sp.b sq.b b₁ b₂ i j) .gt
      (.mk (.ptrAdd (qE l) (.mk (.intConst n) tI .rvalue l) 4 false) tP .rvalue l) (pE l) false tI .rvalue l
      (if 0 < n then 1 else 0) := by
  have hchj : M.choiceOf j = none := by simpa [Mem.choiceOf, hrep] using hch
  have hD : HDisj (cells₂ sp.b sq.b b₁ b₂ i j) := by
    intro c hc d hd hcd _ _
    simp only [cells₂, List.mem_cons, List.not_mem_nil, or_false] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all
  have hqv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cells₂ sp.b sq.b b₁ b₂ i j)) (qE l) = some (.blk b₂ 0 .whole) :=
    hF.ptrVal_at hlq hlo (ptrCellAt_hview_lit hD (c := qcell sq.b b₁ b₂ i) (by simp) hq)
  have hpv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cells₂ sp.b sq.b b₁ b₂ i j)) (pE l) = some (.blk b₂ 0 .whole) :=
    hF.ptrVal_at hlp hlo (ptrCellAt_hview_lit hD (c := ⟨sp.b, 0, .amb b₁ b₂ j .whole, b₂, 0⟩) (by simp) hp)
  have hbv : (hview M (cells₂ sp.b sq.b b₁ b₂ i j)).blocks b₂ = some (wblk (cells₂ sp.b sq.b b₁ b₂ i j) b₂ blk) := by
    rw [hview_blocks, hb]; rfl
  have hav := ptrVal_ptrAdd (X := ⟨L, A⟩) (sz := 4) (pt := tP) (cat := .rvalue) (l := l) (k := n)
    (i := .mk (.intConst n) tI .rvalue l) hqv rfl hbv ha ho (by simp [wblk]) (by omega) (by simp [wblk]; omega)
  have hav' : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cells₂ sp.b sq.b b₁ b₂ i j))
      (.mk (.ptrAdd (qE l) (.mk (.intConst n) tI .rvalue l) 4 false) tP .rvalue l) = some (.blk b₂ (4 * n) .whole) := by
    rw [hav]; congr 2; omega
  have hlive : (hview M (cells₂ sp.b sq.b b₁ b₂ i j)).isLiveObject b₂ := ⟨_, hbv, ha, ho⟩
  have hv := condVal_ptrRel (o := .gt) (fe := false) (ty := tI) (cat := .rvalue) (loc := l) (by simp) hav' hpv hlive
  refine ⟨by simp, .ptrAdd (.conv (.inl rfl) .var) .intConst, .conv (.inl rfl) .var, ?_, ?_,
    fun _ _ => hSameAmb_cells₂ hrep⟩
  · rw [hv]; congr 1; simp [cmpNum]; omega
  · intro c hc
    simp only [cells₂, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hp, .inr ⟨rfl, b₁, j, hne, rfl, hchj⟩, by simp [Mem.aliveB, hb, ha], by simp [Mem.blockSize, hb]; omega⟩
    · exact ⟨hq, .inr ⟨rfl, b₁, i, hne, rfl, hch⟩, by simp [Mem.aliveB, hb, ha], by simp [Mem.blockSize, hb]; omega⟩

/-! ### Any relational operator, either order; cells of different classes -/

/-- `q + n`. -/
abbrev qnE (n : Nat) (l : SrcPos) : Ast.Expr := .mk (.ptrAdd (qE l) (.mk (.intConst n) tI .rvalue l) 4 false) tP .rvalue l

/-- `a o b`. -/
abbrev cmpE (o : CmpOp) (a b : Ast.Expr) (l : SrcPos) : Ast.Expr := .mk (.cmp o .pointer a b false) tI .rvalue l

/-- The premises from the view's operand values. -/
theorem prelH_of {E : List HCell} {o : CmpOp} {a b : Ast.Expr} {l : SrcPos} {bk : BlockId} {x y : Nat}
    (ho : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge) (fa : HFrag a) (fb : HFrag b)
    (hav : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M E) a = some (.blk bk x .whole))
    (hbv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M E) b = some (.blk bk y .whole))
    (hl : (hview M E).isLiveObject bk) (hE : HCells M E)
    (hS : HSameAmb M E (.blk bk x .whole) (.blk bk y .whole)) :
    PRelH ⟨L, A⟩ M E o a b false tI .rvalue l (if cmpNum o (x : Int) (y : Int) then 1 else 0) := by
  refine ⟨by rcases ho with rfl | rfl | rfl | rfl <;> simp, fa, fb, condVal_ptrRel ho hav hbv hl, hE, ?_⟩
  intro pa pb hpa hpb
  rw [hav] at hpa; rw [hbv] at hpb; cases hpa; cases hpb; exact hS

/-- The view's values of `q` and `q + n`, for `q`'s cell among
disjoint cells, and `b₂` a live object. -/
theorem vals_q (hF : FrB heap L m₀ A S M) {E : List HCell} (hD : HDisj E) {l : SrcPos} {sq : Slot}
    (hlq : look S "q" = some sq) (hlo : LayOK L A tP .ptr) {b₁ b₂ : BlockId} {i : Nat}
    (hqE : qcell sq.b b₁ b₂ i ∈ E) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole)) {blk : Block}
    (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) {n : Nat}
    (hn : 4 * n ≤ blk.size) :
    VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M E) (qE l) = some (.blk b₂ 0 .whole) ∧
      VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M E) (qnE n l) = some (.blk b₂ (4 * n) .whole) ∧
      (hview M E).isLiveObject b₂ := by
  have hqv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M E) (qE l) = some (.blk b₂ 0 .whole) :=
    hF.ptrVal_at hlq hlo (ptrCellAt_hview_lit hD (c := qcell sq.b b₁ b₂ i) hqE hq)
  have hbv : (hview M E).blocks b₂ = some (wblk E b₂ blk) := by rw [hview_blocks, hb]; rfl
  have hav := ptrVal_ptrAdd (X := ⟨L, A⟩) (sz := 4) (pt := tP) (cat := .rvalue) (l := l) (k := n)
    (i := .mk (.intConst n) tI .rvalue l) hqv rfl hbv ha ho (by simp [wblk]) (by omega) (by simp [wblk]; omega)
  refine ⟨hqv, ?_, ⟨_, hbv, ha, ho⟩⟩
  rw [hav]; congr 2; omega

/-- **`(q + n) o q`, any relational `o`**: the view's value compares
`4 * n` with `0`. -/
theorem prelH_o (hF : FrB heap L m₀ A S M) {o : CmpOp} (hro : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge) {l : SrcPos}
    {sq : Slot} (hlq : look S "q" = some sq) (hlo : LayOK L A tP .ptr) {b₁ b₂ : BlockId} {i : Nat}
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole)) (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none)
    {blk : Block} (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) {n : Nat}
    (hn : 4 * n ≤ blk.size) (hs : 0 < blk.size) :
    PRelH ⟨L, A⟩ M [qcell sq.b b₁ b₂ i] o (qnE n l) (qE l) false tI .rvalue l
      (if cmpNum o ((4 * n : Nat) : Int) ((0 : Nat) : Int) then 1 else 0) := by
  have hD : HDisj [qcell sq.b b₁ b₂ i] := by
    intro c hc d hd _ _ _; simp only [List.mem_singleton] at hc hd; subst hc hd; exact ⟨rfl, rfl⟩
  obtain ⟨hqv, hav, hl⟩ := vals_q (l := l) hF hD hlq hlo (by simp) hq hb ha ho hn
  refine prelH_of hro (.ptrAdd (.conv (.inl rfl) .var) .intConst) (.conv (.inl rfl) .var) hav hqv hl ?_
    (hSameAmb_single M _ _ _)
  intro c hc
  simp only [List.mem_singleton] at hc; subst hc
  exact ⟨hq, .inr ⟨rfl, b₁, i, hne, rfl, hch⟩, by simp [Mem.aliveB, hb, ha], by simp [Mem.blockSize, hb]; omega⟩

/-- **`q o (q + n)`**, the operands in the other order. -/
theorem prelH_o' (hF : FrB heap L m₀ A S M) {o : CmpOp} (hro : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge) {l : SrcPos}
    {sq : Slot} (hlq : look S "q" = some sq) (hlo : LayOK L A tP .ptr) {b₁ b₂ : BlockId} {i : Nat}
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole)) (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none)
    {blk : Block} (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) {n : Nat}
    (hn : 4 * n ≤ blk.size) (hs : 0 < blk.size) :
    PRelH ⟨L, A⟩ M [qcell sq.b b₁ b₂ i] o (qE l) (qnE n l) false tI .rvalue l
      (if cmpNum o ((0 : Nat) : Int) ((4 * n : Nat) : Int) then 1 else 0) := by
  have hD : HDisj [qcell sq.b b₁ b₂ i] := by
    intro c hc d hd _ _ _; simp only [List.mem_singleton] at hc hd; subst hc hd; exact ⟨rfl, rfl⟩
  obtain ⟨hqv, hav, hl⟩ := vals_q (l := l) hF hD hlq hlo (by simp) hq hb ha ho hn
  refine prelH_of hro (.conv (.inl rfl) .var) (.ptrAdd (.conv (.inl rfl) .var) .intConst) hqv hav hl ?_
    (hSameAmb_single M _ _ _)
  intro c hc
  simp only [List.mem_singleton] at hc; subst hc
  exact ⟨hq, .inr ⟨rfl, b₁, i, hne, rfl, hch⟩, by simp [Mem.aliveB, hb, ha], by simp [Mem.blockSize, hb]; omega⟩

/-- **Two cells whose literals are not both the operand values meet
`HSameAmb`**, whatever their classes: both cells' literals are `b₂`'s
start, so an operand value elsewhere in `b₂` (`q + n`, `n > 0`) is no
cell's literal. -/
theorem hSameAmb_cells₂_off {M : Mem} {sp sq b₁ b₂ : BlockId} {i j : Nat} {pa pb : Ptr}
    (h : pa ≠ .blk b₂ 0 .whole ∨ pb ≠ .blk b₂ 0 .whole) : HSameAmb M (cells₂ sp sq b₁ b₂ i j) pa pb := by
  intro c hc d hd hcl hdl
  simp only [cells₂, List.mem_cons, List.not_mem_nil, or_false] at hc hd
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> subst hcl hdl <;> simp [HCell.lit] at h

/-- **Two cells with a dead lower block meet `HSameAmb`**, whatever
their classes and the operand values: `M.norm` changes both, so neither
remains ambiguous. -/
theorem hSameAmb_cells₂_dead {M : Mem} {sp sq b₁ b₂ : BlockId} {i j : Nat} (hd : M.aliveB b₁ = false)
    {pa pb : Ptr} : HSameAmb M (cells₂ sp sq b₁ b₂ i j) pa pb := by
  intro c hc d _ _ _ b b' b'' i' j' s s' e₁ _ hn₁ _
  simp only [cells₂, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> cases e₁ <;>
    (simp only [Mem.norm] at hn₁; split at hn₁ <;> (try split at hn₁) <;> simp_all)

/-- The two cells are disjoint and heap cells. -/
theorem cells₂_ok {sp sq : Slot} (hspq : sp.b ≠ sq.b) {b₁ b₂ : BlockId} {i j : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.amb b₁ b₂ j .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) (hchj : M.choiceOf j = none) {blk : Block}
    (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (hs : 0 < blk.size) :
    HDisj (cells₂ sp.b sq.b b₁ b₂ i j) ∧ HCells M (cells₂ sp.b sq.b b₁ b₂ i j) := by
  refine ⟨?_, ?_⟩
  · intro c hc d hd hcd _ _
    simp only [cells₂, List.mem_cons, List.not_mem_nil, or_false] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all
  · intro c hc
    simp only [cells₂, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hp, .inr ⟨rfl, b₁, j, hne, rfl, hchj⟩, by simp [Mem.aliveB, hb, ha], by simp [Mem.blockSize, hb]; omega⟩
    · exact ⟨hq, .inr ⟨rfl, b₁, i, hne, rfl, hch⟩, by simp [Mem.aliveB, hb, ha], by simp [Mem.blockSize, hb]; omega⟩

/-- The view's values of `p` and of `q + n`, and `b₂` a live object of
the view. -/
theorem vals₂ (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq : Slot} (hlp : look S "p" = some sp)
    (hlq : look S "q" = some sq) (hlo : LayOK L A tP .ptr) {b₁ b₂ : BlockId} {i j : Nat}
    (hD : HDisj (cells₂ sp.b sq.b b₁ b₂ i j)) (hp : ptrCellAt M sp.b 0 8 = some (.amb b₁ b₂ j .whole))
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole)) {blk : Block} (hb : M.blocks b₂ = some blk)
    (ha : blk.alive = true) (ho : blk.isObject = true) {n : Nat} (hn : 4 * n ≤ blk.size) :
    VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cells₂ sp.b sq.b b₁ b₂ i j)) (pE l) = some (.blk b₂ 0 .whole) ∧
      VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cells₂ sp.b sq.b b₁ b₂ i j)) (qnE n l) =
        some (.blk b₂ (4 * n) .whole) ∧ (hview M (cells₂ sp.b sq.b b₁ b₂ i j)).isLiveObject b₂ := by
  obtain ⟨-, hav, hl⟩ := vals_q (l := l) (n := n) hF hD hlq hlo (by simp) hq hb ha ho hn
  exact ⟨hF.ptrVal_at hlp hlo (ptrCellAt_hview_lit hD (c := ⟨sp.b, 0, .amb b₁ b₂ j .whole, b₂, 0⟩) (by simp) hp),
    hav, hl⟩

/-- **`(q + n) o p`, `p` and `q` of different classes, `n > 0`**: `q + n`
is no cell's literal (`hSameAmb_cells₂_off`); its step commits `q`'s
class, and, with `b₁` live and the classes' reps distinct, the node's
(`SameObj.secondAmb`) commits `p`'s. -/
theorem prelH₂_o (hF : FrB heap L m₀ A S M) {o : CmpOp} (hro : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge) {l : SrcPos}
    {sp sq : Slot} (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b)
    (hlo : LayOK L A tP .ptr) {b₁ b₂ : BlockId} {i j : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.amb b₁ b₂ j .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) (hchj : M.choiceOf j = none) {blk : Block}
    (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) {n : Nat} (hn0 : 0 < n)
    (hn : 4 * n ≤ blk.size) :
    PRelH ⟨L, A⟩ M (cells₂ sp.b sq.b b₁ b₂ i j) o (qnE n l) (pE l) false tI .rvalue l
      (if cmpNum o ((4 * n : Nat) : Int) ((0 : Nat) : Int) then 1 else 0) := by
  obtain ⟨hD, hE⟩ := cells₂_ok hspq hp hq hne hch hchj hb ha (by omega)
  obtain ⟨hpv, hav, hl⟩ := vals₂ (l := l) hF hlp hlq hlo hD hp hq hb ha ho hn
  exact prelH_of hro (.ptrAdd (.conv (.inl rfl) .var) .intConst) (.conv (.inl rfl) .var) hav hpv hl hE
    (hSameAmb_cells₂_off (.inl (by simp; omega)))

/-- **`p o (q + n)`**, the operands in the other order: with `b₁` live
and the classes' reps distinct, the node's step is `SameObj.ambSecond`;
otherwise `p` normalizes to a block pointer and it is `SameObj.blk`. -/
theorem prelH₂_o' (hF : FrB heap L m₀ A S M) {o : CmpOp} (hro : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge) {l : SrcPos}
    {sp sq : Slot} (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b)
    (hlo : LayOK L A tP .ptr) {b₁ b₂ : BlockId} {i j : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.amb b₁ b₂ j .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) (hchj : M.choiceOf j = none) {blk : Block}
    (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) {n : Nat} (hn0 : 0 < n)
    (hn : 4 * n ≤ blk.size) :
    PRelH ⟨L, A⟩ M (cells₂ sp.b sq.b b₁ b₂ i j) o (pE l) (qnE n l) false tI .rvalue l
      (if cmpNum o ((0 : Nat) : Int) ((4 * n : Nat) : Int) then 1 else 0) := by
  obtain ⟨hD, hE⟩ := cells₂_ok hspq hp hq hne hch hchj hb ha (by omega)
  obtain ⟨hpv, hav, hl⟩ := vals₂ (l := l) hF hlp hlq hlo hD hp hq hb ha ho hn
  exact prelH_of hro (.conv (.inl rfl) .var) (.ptrAdd (.conv (.inl rfl) .var) .intConst) hpv hav hl hE
    (hSameAmb_cells₂_off (.inr (by simp; omega)))

/-- **`(q + n) o p` with `b₁` dead, `p` and `q` of different classes,
any `n`**: the loads return the raw ambiguities, which normalize to
`b₂`'s start when used (`hSameAmb_cells₂_dead`), so the node compares
block pointers. -/
theorem prelH₂_dead (hF : FrB heap L m₀ A S M) {o : CmpOp} (hro : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge)
    {l : SrcPos} {sp sq : Slot} (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b)
    (hlo : LayOK L A tP .ptr) {b₁ b₂ : BlockId} {i j : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.amb b₁ b₂ j .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hd : M.aliveB b₁ = false) (hch : M.choiceOf i = none) (hchj : M.choiceOf j = none)
    {blk : Block} (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) {n : Nat}
    (hn : 4 * n ≤ blk.size) (hs : 0 < blk.size) :
    PRelH ⟨L, A⟩ M (cells₂ sp.b sq.b b₁ b₂ i j) o (qnE n l) (pE l) false tI .rvalue l
      (if cmpNum o ((4 * n : Nat) : Int) ((0 : Nat) : Int) then 1 else 0) := by
  obtain ⟨hD, hE⟩ := cells₂_ok hspq hp hq hne hch hchj hb ha hs
  obtain ⟨hpv, hav, hl⟩ := vals₂ (l := l) hF hlp hlq hlo hD hp hq hb ha ho hn
  exact prelH_of hro (.ptrAdd (.conv (.inl rfl) .var) .intConst) (.conv (.inl rfl) .var) hav hpv hl hE
    (hSameAmb_cells₂_dead hd)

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

/-- With `n = 1`: `if (q + 1 > q) t else f` reaches `t`, with the
cell still a heap cell; the step `q + 1` commits `q`'s class
(`Red.ptrAdd`). -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hlq : look S "q" = some sq) (hlo : LayOK L A tP .ptr)
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole)) (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none)
    (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) (hn : 4 ≤ blk.size)
    {t f : Stmt} (hI : I (.stmt (.ite (relE 1 l) t f) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' [qcell sq.b b₁ b₂ i] → I (.stmt t k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt t k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (relE 1 l) t f) k A stk M, log) :=
  ite_rel hIK hF hlq hlo hq hne hch hb ha ho (by omega) (by omega) hI (by simpa using h)

/-- With `n = 0`: nothing commits; both operands are the ambiguity
(`SameObj.ambSame`) with `b₁` alive, or `b₂`'s start (`SameObj.blk`)
with `b₁` dead; `f` runs. -/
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

/-- **`if (q + n > p) t else f`**, `p` and `q` two cells of one class:
`t` exactly when `n > 0`. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {sp : Slot} (hlp : look S "p" = some sp)
    (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr) {j : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.amb b₁ b₂ j .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) (hrep : M.ambRep i = M.ambRep j)
    (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) (hn : 4 * n ≤ blk.size)
    (hs : 0 < blk.size) {t f : Stmt} (hI : I (.stmt (.ite (relE₂ n l) t f) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' (cells₂ sp.b sq.b b₁ b₂ i j) →
      I (.stmt (if 0 < n then t else f) k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt (if 0 < n then t else f) k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (relE₂ n l) t f) k A stk M, log) := by
  refine reach_vcg_iteRel hIK hF (prelH₂ hF hlp hlq hspq hlo hp hq hne hch hrep hb ha ho hn hs) hI ?_
  intro m₀' M' hF' _ _ _ _ _ _ hE hI'
  have e : (if (if 0 < n then (1 : Int) else 0) ≠ 0 then t else f) = (if 0 < n then t else f) := by
    by_cases h0 : 0 < n <;> simp [h0]
  rw [e] at hI' ⊢
  exact h m₀' M' hF' hE hI'

/-- `if (a o b)` through `reach_vcg_iteRel`; the continuation keeps the
frame (`FrB`) and the cells (`HCells`), and omits the rule's memory
preservation and choice premises. -/
theorem ite_of (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {E : List HCell} {o : CmpOp} {a b : Ast.Expr} {x : Int}
    (hP : PRelH ⟨L, A⟩ M E o a b false tI .rvalue l x) {t f : Stmt}
    (hI : I (.stmt (.ite (cmpE o a b l) t f) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' E → I (.stmt (if x ≠ 0 then t else f) k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt (if x ≠ 0 then t else f) k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (cmpE o a b l) t f) k A stk M, log) :=
  reach_vcg_iteRel hIK hF hP hI (fun m₀' M' hF' _ _ _ _ _ _ hE hI' => h m₀' M' hF' hE hI')

/-- **`if (q < q + n)`**, `n > 0`: the operands in the other order; the
step `q + n` commits the one class, so the node's step is
`SameObj.blk`; `t` runs. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hlq : look S "q" = some sq) (hlo : LayOK L A tP .ptr)
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole)) (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none)
    (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) (hn0 : 0 < n)
    (hn : 4 * n ≤ blk.size) {t f : Stmt} (hI : I (.stmt (.ite (cmpE .lt (qE l) (qnE n l) l) t f) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' [qcell sq.b b₁ b₂ i] → I (.stmt t k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt t k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (cmpE .lt (qE l) (qnE n l) l) t f) k A stk M, log) :=
  ite_of hIK hF (prelH_o' hF (by simp) hlq hlo hq hne hch hb ha ho hn (by omega)) hI
    (by simpa [cmpNum, show (0 : Int) < 4 * n by omega] using h)

/-- **`if (q + 0 >= q)`**: equal offsets, `>=` true, nothing commits; `t`
runs. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hlq : look S "q" = some sq) (hlo : LayOK L A tP .ptr)
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole)) (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none)
    (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) (hs : 0 < blk.size)
    {t f : Stmt} (hI : I (.stmt (.ite (cmpE .ge (qnE 0 l) (qE l) l) t f) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' [qcell sq.b b₁ b₂ i] → I (.stmt t k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt t k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (cmpE .ge (qnE 0 l) (qE l) l) t f) k A stk M, log) :=
  ite_of hIK hF (prelH_o hF (by simp) hlq hlo hq hne hch hb ha ho (by omega) hs) hI (by simpa [cmpNum] using h)

/-- **`if (q <= q + 0)`**: equal offsets, `<=` true; `t` runs. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hlq : look S "q" = some sq) (hlo : LayOK L A tP .ptr)
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole)) (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none)
    (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) (hs : 0 < blk.size)
    {t f : Stmt} (hI : I (.stmt (.ite (cmpE .le (qE l) (qnE 0 l) l) t f) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' [qcell sq.b b₁ b₂ i] → I (.stmt t k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt t k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (cmpE .le (qE l) (qnE 0 l) l) t f) k A stk M, log) :=
  ite_of hIK hF (prelH_o' hF (by simp) hlq hlo hq hne hch hb ha ho (by omega) hs) hI (by simpa [cmpNum] using h)

/-- **`if (q + n <= q)`**, `n > 0`: false; `f` runs. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hlq : look S "q" = some sq) (hlo : LayOK L A tP .ptr)
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole)) (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none)
    (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) (hn0 : 0 < n)
    (hn : 4 * n ≤ blk.size) {t f : Stmt} (hI : I (.stmt (.ite (cmpE .le (qnE n l) (qE l) l) t f) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' [qcell sq.b b₁ b₂ i] → I (.stmt f k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt f k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (cmpE .le (qnE n l) (qE l) l) t f) k A stk M, log) :=
  ite_of hIK hF (prelH_o hF (by simp) hlq hlo hq hne hch hb ha ho hn (by omega)) hI
    (by simpa [cmpNum, show ¬ (4 * (n : Int) ≤ 0) by omega] using h)

/-- **`if (q + n > p)`, `p` and `q` of different classes, `n > 0`**: the
step `q + n` commits `q`'s class, and, with `b₁` live and the classes'
reps distinct, the node's (`SameObj.secondAmb`) `p`'s; `t` runs. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {sp : Slot} (hlp : look S "p" = some sp)
    (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr) {j : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.amb b₁ b₂ j .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) (hchj : M.choiceOf j = none)
    (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) (hn0 : 0 < n)
    (hn : 4 * n ≤ blk.size) {t f : Stmt} (hI : I (.stmt (.ite (cmpE .gt (qnE n l) (pE l) l) t f) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' (cells₂ sp.b sq.b b₁ b₂ i j) → I (.stmt t k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt t k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (cmpE .gt (qnE n l) (pE l) l) t f) k A stk M, log) :=
  ite_of hIK hF (prelH₂_o hF (by simp) hlp hlq hspq hlo hp hq hne hch hchj hb ha ho hn0 hn) hI
    (by simpa [cmpNum, show (0 : Int) < 4 * n by omega] using h)

/-- **`if (p < q + n)`**, the other order (`SameObj.ambSecond` with
`b₁` live and the classes' reps distinct); `t` runs. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {sp : Slot} (hlp : look S "p" = some sp)
    (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr) {j : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.amb b₁ b₂ j .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) (hchj : M.choiceOf j = none)
    (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) (hn0 : 0 < n)
    (hn : 4 * n ≤ blk.size) {t f : Stmt} (hI : I (.stmt (.ite (cmpE .lt (pE l) (qnE n l) l) t f) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' (cells₂ sp.b sq.b b₁ b₂ i j) → I (.stmt t k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt t k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (cmpE .lt (pE l) (qnE n l) l) t f) k A stk M, log) :=
  ite_of hIK hF (prelH₂_o' hF (by simp) hlp hlq hspq hlo hp hq hne hch hchj hb ha ho hn0 hn) hI
    (by simpa [cmpNum, show (0 : Int) < 4 * n by omega] using h)

/-- **`if (q + 0 >= p)` with `b₁` dead**, `p` and `q` of different
classes: both operands normalize to `b₂`'s start, where `>=` is true;
`t` runs. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {sp : Slot} (hlp : look S "p" = some sp)
    (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr) {j : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.amb b₁ b₂ j .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hd : M.aliveB b₁ = false) (hch : M.choiceOf i = none) (hchj : M.choiceOf j = none)
    (hb : M.blocks b₂ = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) (hs : 0 < blk.size)
    {t f : Stmt} (hI : I (.stmt (.ite (cmpE .ge (qnE 0 l) (pE l) l) t f) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' (cells₂ sp.b sq.b b₁ b₂ i j) → I (.stmt t k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt t k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (cmpE .ge (qnE 0 l) (pE l) l) t f) k A stk M, log) :=
  ite_of hIK hF (prelH₂_dead hF (by simp) hlp hlq hspq hlo hp hq hne hd hch hchj hb ha ho (by omega) hs) hI
    (by simpa [cmpNum] using h)

end

end VerifiedCC.Logic.VCG.Examples.HeapPtrRelEx
