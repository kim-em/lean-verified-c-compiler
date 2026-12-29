/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapCond
import TrackerTheorems.VCG.Examples.HeapAmb

/-!
# Heap conditions with `&&`, `||` and `!`, and the `do` test

`p` is an `int *` local whose cell holds a pointer to the start of the
block `b`, whose first `len` `int`s are `f` (`IntsAt`, an initialized
prefix: the block may be longer); `i` and `lvl` are `int` locals. In the
view the reads `p[k]` with `k < len` take the array's values
(`Arr.idx`), so `condVal` gives each condition its value there, and the
rules of `HeapCond.lean` take the statement to the branch that value
picks:

* `p[0] < p[1] && p[1] < p[2]` (`if`, `reach_vcg_iteToC`), and, with
  `p[0] >= p[1]`, the same test without evaluating `p[2]` (covering an
  array of exactly two elements);
* `p[0] < p[1] || p[1] < p[2]` (`while`, `reach_vcg_whileToC`);
* `!(p[0] < lvl)` (`for`, `reach_vcg_forToC`);
* `i >= 0 && p[i] > lvl` with `i == -1`, the first two conjuncts of
  targetcell's hint test: the right operand, a read before the array
  with no value in the view (`scR_none`), is not evaluated, and the `if`
  takes its else branch;
* targetcell's whole hint test,
  `(i >= 0 && p[i] > lvl) && (i == 0 || p[i-1] <= lvl)`, with `i == 0`
  and `p[0] > lvl`: true, without evaluating `p[i-1]`;
* targetcell's deep scan, `for (; i < n && p[i] <= lvl; ++i) ..`,
  entered at its test with `i == n` (the step abstracted as `st`): the
  loop ends without evaluating `p[i]`;
* `do ; while (p[0] > lvl);` with `p[0] <= lvl`: the body runs once
  (`reach_vcg_doTo`);
* `do ; while (lvl >= 0 && p[0] > lvl);` with `p[0] <= lvl`: the body
  runs once (`reach_vcg_doToC`);
* `do body while (p[i] > lvl);` from `i == 0`, with `p[1] > lvl` and
  `p[2] <= lvl`, and a premise for `body`'s two runs, from `i == 0` and `i == 1`, each
  taking `i` to `i + 1`: the two tests, true then false.

Each leaf's `hleaf` is discharged by `rfl` or `decide`.
-/

namespace VerifiedCC.Logic.VCG.Examples.HeapCondEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `int *`. -/
abbrev tP : QualType := .mk (.pointer tI) {} none

/-- The local `x` of type `t` as an rvalue. -/
abbrev rd (x : String) (t : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l) false false []) t .rvalue l

/-- `p[e]`. -/
abbrev at' (e : Ast.Expr) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (rd "p" tP l) e 4 false) tP .rvalue l) true) tI .lvalue l)
    false false []) tI .rvalue l

/-- The integer constant `v`. -/
abbrev cI (v : Int) (l : SrcPos) : Ast.Expr := .mk (.intConst v) tI .rvalue l

/-- `a o b` of two `int`s. -/
abbrev cmpE (o : CmpOp) (a b : Ast.Expr) (l : SrcPos) : Ast.Expr := .mk (.cmp o (.signed 32) a b false) tI .rvalue l

/-- `a && b`, `a || b`, `!a`. -/
abbrev andE (a b : Ast.Expr) (l : SrcPos) : Ast.Expr := .mk (.logAnd a b) tI .rvalue l
abbrev orE (a b : Ast.Expr) (l : SrcPos) : Ast.Expr := .mk (.logOr a b) tI .rvalue l
abbrev notE (a : Ast.Expr) (l : SrcPos) : Ast.Expr := .mk (.logNot a) tI .rvalue l

/-- `p`'s cell. -/
abbrev cells (sp b : BlockId) : List HCell := [⟨sp, 0, .blk b 0 .whole, b, 0⟩]

theorem hfrag_rd {x : String} {t : QualType} {l : SrcPos} : HFrag (rd x t l) := .conv (.inl rfl) .var

theorem hfrag_at {e : Ast.Expr} {l : SrcPos} (he : HFrag e) : HFrag (at' e l) :=
  .conv (.inl rfl) (.deref (.ptrAdd hfrag_rd he))

theorem hfrag_cmp {o : CmpOp} {a b : Ast.Expr} {l : SrcPos} (ha : HFrag a) (hb : HFrag b) : HFrag (cmpE o a b l) :=
  .cmp ha hb

/-- A comparison's leaf condition, its `hleaf` by `rfl`. -/
theorem hcond_cmp {o : CmpOp} {a b : Ast.Expr} {l : SrcPos} (ha : HFrag a) (hb : HFrag b) : HCond (cmpE o a b l) :=
  .frag (hfrag_cmp ha hb) rfl

/-- `hleaf` decides: a comparison of `int`s is a leaf; a pointer read and
a pointer comparison are not. -/
example (l : SrcPos) : hleaf (cmpE .lt (at' (cI 0 l) l) (rd "lvl" tI l) l) = true := rfl
example (l : SrcPos) : hleaf (rd "p" tP l) = false := rfl
example (l : SrcPos) : hleaf (.mk (.cmp .lt .pointer (rd "p" tP l) (rd "p" tP l) false) tI .rvalue l) = false := rfl
example : hleaf (cmpE .gt (at' (rd "i" tI default) default) (rd "lvl" tI default) default) = true := by decide

/-- **The array behind `p`** in the frame's memory. -/
structure Arr (L : Linked) (A : Act) (S : List Scope) (M : Mem) (sp : Slot) (b : BlockId) (len : Nat)
    (f : Nat → Int) : Prop where
  look : look S "p" = some sp
  lo : LayOK L A tP .ptr
  acc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)
  cell : ptrCellAt M sp.b 0 8 = some (.blk b 0 .whole)
  ints : IntsAt M b 0 4 true len f
  pos : 0 < len

section
variable {L : Linked} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {sp : Slot} {b : BlockId}
  {len : Nat} {f : Nat → Int}

theorem Arr.hcells (h : Arr L A S M sp b len f) : HCells M (cells sp.b b) := by
  obtain ⟨-, ⟨blk, hb, ha, -, hs⟩, -⟩ := h.ints
  intro c hc
  simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  refine ⟨h.cell, .inl rfl, ?_, ?_⟩
  · simp only [Mem.aliveB, hb]; exact ha
  · simp only [Mem.blockSize, hb]; have := h.pos; simp at hs ⊢; omega

theorem Arr.cells' (h : Arr L A S M sp b len f) : ∀ c ∈ cells sp.b b, ptrCellAt M c.sb c.so 8 = some c.q :=
  fun c hc => (h.hcells c hc).1

theorem Arr.ptrV (hF : FrB heap L m₀ A S M) (h : Arr L A S M sp b len f) {l : SrcPos} :
    VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cells sp.b b)) (rd "p" tP l) = some (.blk b 0 .whole) := by
  have hD : HDisj (cells sp.b b) := by
    intro c hc d hd _ _ _
    simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hc hd
    subst hc; subst hd; exact ⟨rfl, rfl⟩
  exact hF.ptrVal_at h.look h.lo (ptrCellAt_hview_lit hD (c := ⟨sp.b, 0, .blk b 0 .whole, b, 0⟩) (by simp) h.cell)

/-- **`p[e]` in the view** is the array's value at `e`'s. -/
theorem Arr.idx (hF : FrB heap L m₀ A S M) (h : Arr L A S M sp b len f) {e : Ast.Expr} {l : SrcPos} {k : Nat}
    (he : pureVal ⟨L, A⟩ (hview M (cells sp.b b)) e = some (k : Int)) (hk : k < len) :
    pureVal ⟨L, A⟩ (hview M (cells sp.b b)) (at' e l) = some (f k) :=
  pv_ptrIdx (h.ptrV hF) (HeapAmbEx.IntsAt.to_hview h.cells' h.ints) he hk rfl rfl h.acc

/-- **An `int` local in the view** reads its slot's value. -/
theorem intV (hF : FrB heap L m₀ A S M) {E : List HCell} (hE : ∀ c ∈ E, ptrCellAt M c.sb c.so 8 = some c.q)
    {x : String} {s : Slot} (hl : look S x = some s) (hlay : s.lay = .int 4 true 4) {z : Int} (hv : s.v = .int z)
    (hlo : LayOK L A tI (.int 4 true 4)) {l : SrcPos} :
    pureVal ⟨L, A⟩ (hview M E) (rd x tI l) = some z := by
  have h := readVal_to_hview hE (hF.readVal hl hlay hv hlo)
  simpa [pureVal] using h

end

theorem pv_cmp {X : Ctx} {m : Mem} {o : CmpOp} {a b : Ast.Expr} {l : SrcPos} {x y : Int}
    (ha : pureVal X m a = some x) (hb : pureVal X m b = some y) (hta : a.ty = tI) (htb : b.ty = tI) :
    pureVal X m (cmpE o a b l) = some (if cmpNum o x y then 1 else 0) := by
  have ht : intTy tI = true := rfl
  simp [pureVal, cmpIsInt, hta, htb, ht, ha, hb]

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {sp : Slot} {b : BlockId} {len : Nat} {f : Nat → Int} {l : SrcPos}

/-- `p[0] < p[1]`, `p[1] < p[2]`. -/
abbrev c01 (l : SrcPos) : Ast.Expr := cmpE .lt (at' (cI 0 l) l) (at' (cI 1 l) l) l
abbrev c12 (l : SrcPos) : Ast.Expr := cmpE .lt (at' (cI 1 l) l) (at' (cI 2 l) l) l

theorem hc01 : HCond (c01 l) := hcond_cmp (hfrag_at .intConst) (hfrag_at .intConst)
theorem hc12 : HCond (c12 l) := hcond_cmp (hfrag_at .intConst) (hfrag_at .intConst)

/-- The two comparisons in the view. -/
theorem cv01 (hF : FrB heap L m₀ A S M) (h : Arr L A S M sp b len f) (h3 : 3 ≤ len) :
    condVal ⟨L, A⟩ (hview M (cells sp.b b)) (c01 l) = some (if f 0 < f 1 then 1 else 0) ∧
    condVal ⟨L, A⟩ (hview M (cells sp.b b)) (c12 l) = some (if f 1 < f 2 then 1 else 0) := by
  have h0 := h.idx hF (e := cI 0 l) (l := l) (k := 0) rfl (by omega)
  have h1 := h.idx hF (e := cI 1 l) (l := l) (k := 1) rfl (by omega)
  have h2 := h.idx hF (e := cI 2 l) (l := l) (k := 2) rfl (by omega)
  rw [hleaf_condVal rfl, hleaf_condVal rfl, pv_cmp h0 h1 rfl rfl, pv_cmp h1 h2 rfl rfl]
  simp [cmpNum]

theorem ite_bool {P : Prop} [Decidable P] {α : Type} (t e : α) :
    (if (if P then (1 : Int) else 0) ≠ 0 then t else e) = if P then t else e := by
  by_cases hP : P <;> simp [hP]

/-- **`if (p[0] < p[1] && p[1] < p[2]) t else e`**: `t` exactly when
both hold. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (h : Arr L A S M sp b len f) (h3 : 3 ≤ len) {t e : Stmt}
    (hI : I (.stmt (.ite (andE (c01 l) (c12 l) l) t e) k A stk M, log))
    (hk : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' (cells sp.b b) →
      I (.stmt (if f 0 < f 1 ∧ f 1 < f 2 then t else e) k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt (if f 0 < f 1 ∧ f 1 < f 2 then t else e) k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (andE (c01 l) (c12 l) l) t e) k A stk M, log) := by
  obtain ⟨ha, hb⟩ := cv01 (l := l) hF h h3
  have hv : condVal ⟨L, A⟩ (hview M (cells sp.b b)) (andE (c01 l) (c12 l) l) =
      some (if f 0 < f 1 ∧ f 1 < f 2 then 1 else 0) := by
    rw [condVal_logAndH hc12 ha, hb]
    by_cases h₁ : f 0 < f 1 <;> by_cases h₂ : f 1 < f 2 <;> simp [h₁, h₂]
  refine reach_vcg_iteToC hIK hF h.hcells (.logAnd hc01 hc12) hv hI fun m₀' M' hF' _ _ _ _ _ _ hE₁ hI' => ?_
  rw [ite_bool] at hI' ⊢
  exact hk m₀' M' hF' hE₁ hI'

/-- **`if (p[0] < p[1] && p[1] < p[2]) t else e` over two elements**,
with `p[1] <= p[0]`: the else branch, without evaluating `p[2]`, even
when the array has exactly two elements and `p[2]` is past it. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (h : Arr L A S M sp b len f) (h2 : 2 ≤ len) {t e : Stmt}
    (h10 : f 1 ≤ f 0) (hI : I (.stmt (.ite (andE (c01 l) (c12 l) l) t e) k A stk M, log))
    (hk : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' (cells sp.b b) →
      I (.stmt e k A stk M', log) → Reach (openLTS L E') I W Q (.stmt e k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (andE (c01 l) (c12 l) l) t e) k A stk M, log) := by
  have h0 := h.idx hF (e := cI 0 l) (l := l) (k := 0) rfl (by omega)
  have h1 := h.idx hF (e := cI 1 l) (l := l) (k := 1) rfl (by omega)
  have hv : condVal ⟨L, A⟩ (hview M (cells sp.b b)) (andE (c01 l) (c12 l) l) = some 0 := by
    rw [condVal_logAndH hc12 (by rw [hleaf_condVal rfl, pv_cmp h0 h1 rfl rfl])]
    simp [cmpNum, Int.not_lt.mpr h10]
  refine reach_vcg_iteToC hIK hF h.hcells (.logAnd hc01 hc12) hv hI fun m₀' M' hF' _ _ _ _ _ _ hE₁ hI' => ?_
  simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hI' ⊢
  exact hk m₀' M' hF' hE₁ hI'

/-- **`while (p[0] < p[1] || p[1] < p[2]) body`**: the body runs when
at least one comparison holds, and the loop ends when neither does. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (h : Arr L A S M sp b len f) (h3 : 3 ≤ len) {body : Stmt}
    (hI : I (.stmt (.while (orE (c01 l) (c12 l) l) body) k A stk M, log))
    (ht : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' (cells sp.b b) → (f 0 < f 1 ∨ f 1 < f 2) →
      I (.stmt body (.loopWhile (orE (c01 l) (c12 l) l) body k) A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt body (.loopWhile (orE (c01 l) (c12 l) l) body k) A stk M', log))
    (he : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' (cells sp.b b) → f 1 ≤ f 0 → f 2 ≤ f 1 →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.while (orE (c01 l) (c12 l) l) body) k A stk M, log) := by
  obtain ⟨ha, hb⟩ := cv01 (l := l) hF h h3
  have hv : condVal ⟨L, A⟩ (hview M (cells sp.b b)) (orE (c01 l) (c12 l) l) =
      some (if f 0 < f 1 ∨ f 1 < f 2 then 1 else 0) := by
    rw [condVal_logOrH hc12 ha, hb]
    by_cases h₁ : f 0 < f 1 <;> by_cases h₂ : f 1 < f 2 <;> simp [h₁, h₂]
  refine reach_vcg_whileToC hIK hF h.hcells (.logOr hc01 hc12) hv hI
    (fun m₀' M' hF' _ _ _ _ _ _ hE₁ hx hI' => ht m₀' M' hF' hE₁ (Classical.byContradiction fun hn => by simp [hn] at hx) hI')
    (fun m₀' M' hF' _ _ _ _ _ _ hE₁ hx hI' => ?_)
  by_cases hc : f 0 < f 1 ∨ f 1 < f 2
  · simp [hc] at hx
  · simp only [not_or, Int.not_lt] at hc
    exact he m₀' M' hF' hE₁ hc.1 hc.2 hI'

/-- `!(p[0] < lvl)`. -/
abbrev cNot (l : SrcPos) : Ast.Expr := notE (cmpE .lt (at' (cI 0 l) l) (rd "lvl" tI l) l) l

/-- **`for (; !(p[0] < lvl); st) body`**: the body runs exactly when
`lvl <= p[0]`. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (h : Arr L A S M sp b len f)
    {sl : Slot} (hl : look S "lvl" = some sl) (hlay : sl.lay = .int 4 true 4) {z : Int} (hz : sl.v = .int z)
    (hlo : LayOK L A tI (.int 4 true 4)) {st : Option Ast.Expr} {body : Stmt} {i : ForInit}
    (hI : I (.stmt (.for (some (cNot l)) st body i) k A stk M, log))
    (ht : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' (cells sp.b b) → z ≤ f 0 →
      I (.stmt body (.loopFor (some (cNot l)) st body i k) A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt body (.loopFor (some (cNot l)) st body i k) A stk M', log))
    (he : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' (cells sp.b b) → f 0 < z →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.for (some (cNot l)) st body i) k A stk M, log) := by
  have h0 := h.idx hF (e := cI 0 l) (l := l) (k := 0) rfl h.pos
  have hz' := intV hF h.cells' hl hlay hz hlo (l := l)
  have hc : HCond (cmpE .lt (at' (cI 0 l) l) (rd "lvl" tI l) l) := hcond_cmp (hfrag_at .intConst) hfrag_rd
  have hv : condVal ⟨L, A⟩ (hview M (cells sp.b b)) (cNot l) = some (if z ≤ f 0 then 1 else 0) := by
    rw [condVal_logNotH (by rw [hleaf_condVal rfl, pv_cmp h0 hz' rfl rfl])]
    by_cases h₁ : f 0 < z <;> simp [cmpNum, h₁] <;> omega
  refine reach_vcg_forToC hIK hF h.hcells (.logNot hc) hv hI
    (fun m₀' M' hF' _ _ _ _ _ _ hE₁ hx hI' => ht m₀' M' hF' hE₁ (Classical.byContradiction fun hn => by simp [hn] at hx) hI')
    (fun m₀' M' hF' _ _ _ _ _ _ hE₁ hx hI' => he m₀' M' hF' hE₁ (Classical.byContradiction fun hn => by simp at hx; omega) hI')

end

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {sp : Slot} {b : BlockId} {len : Nat} {f : Nat → Int} {l : SrcPos}

/-- `p[i] > lvl`, the right operand of `scC`. -/
abbrev scR (l : SrcPos) : Ast.Expr := cmpE .gt (at' (rd "i" tI l) l) (rd "lvl" tI l) l
/-- `i >= 0 && p[i] > lvl`, the first two conjuncts of targetcell's
hint test. -/
abbrev scC (l : SrcPos) : Ast.Expr := andE (cmpE .ge (rd "i" tI l) (cI 0 l) l) (scR l) l

/-- A comparison whose first operand has no pure value has none. -/
theorem pv_cmp_none {X : Ctx} {m : Mem} {o : CmpOp} {a b : Ast.Expr} {l : SrcPos}
    (ha : pureVal X m a = none) : pureVal X m (cmpE o a b l) = none := by
  simp [pureVal, ha]

theorem pv_deref_none {X : Ctx} {m : Mem} {q : Ast.Expr} {l : SrcPos} (hq : VerifiedCC.Logic.ptrVal X m q = none) :
    pureVal X m (.mk (.conv .lvalue (.mk (.deref q true) tI .lvalue l) false false []) tI .rvalue l) = none := by
  simp only [pureVal, hq]
  split <;> rfl

theorem ptrVal_ptrAdd_eq {X : Ctx} {m : Mem} {a i : Ast.Expr} {sz : Nat} {ty : QualType} {c : ValueCat} {l : SrcPos}
    {p : Ptr} {n : Int} (ha : VerifiedCC.Logic.ptrVal X m a = some p) (hi : pureVal X m i = some n) :
    VerifiedCC.Logic.ptrVal X m (.mk (.ptrAdd a i sz false) ty c l) = addPtr m p (n * sz) := by
  simp [VerifiedCC.Logic.ptrVal, ha, hi]

/-- **`p[-1]` has no value in the view**: the pointer arithmetic leaves
the block, so the right operand, evaluated, would have none. -/
theorem scR_none (hF : FrB heap L m₀ A S M) (h : Arr L A S M sp b len f)
    (hi : pureVal ⟨L, A⟩ (hview M (cells sp.b b)) (rd "i" tI l) = some (-1)) :
    pureVal ⟨L, A⟩ (hview M (cells sp.b b)) (scR l) = none := by
  refine pv_cmp_none (pv_deref_none ?_)
  rw [ptrVal_ptrAdd_eq (h.ptrV hF) hi]
  simp only [addPtr]
  split <;> simp

/-- **`if (i >= 0 && p[i] > lvl) t else e` with `i == -1`** (the first
two conjuncts of targetcell's hint test): the else branch, without
evaluating `p[i]`, which has no value (`scR_none`). -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (h : Arr L A S M sp b len f)
    {si : Slot} (hli : look S "i" = some si) (hlay : si.lay = .int 4 true 4) (hz : si.v = .int (-1))
    (hlo : LayOK L A tI (.int 4 true 4)) {t e : Stmt}
    (hI : I (.stmt (.ite (scC l) t e) k A stk M, log))
    (hk : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' (cells sp.b b) →
      I (.stmt e k A stk M', log) → Reach (openLTS L E') I W Q (.stmt e k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (scC l) t e) k A stk M, log) := by
  have hi := intV hF h.cells' hli hlay hz hlo (l := l)
  have _ := scR_none hF h hi
  have hc : HCond (scR l) := hcond_cmp (hfrag_at hfrag_rd) hfrag_rd
  have hv : condVal ⟨L, A⟩ (hview M (cells sp.b b)) (scC l) = some 0 := by
    rw [condVal_logAndH hc (by rw [hleaf_condVal rfl, pv_cmp hi rfl rfl rfl])]
    simp [cmpNum]
  refine reach_vcg_iteToC hIK hF h.hcells (.logAnd (hcond_cmp hfrag_rd .intConst) hc) hv hI
    fun m₀' M' hF' _ _ _ _ _ _ hE₁ hI' => ?_
  simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hI' ⊢
  exact hk m₀' M' hF' hE₁ hI'

end

/-! ### The `do` test -/

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {sp : Slot} {b : BlockId} {len : Nat} {f : Nat → Int} {l : SrcPos}

/-- The array behind `p` in a memory of the test's exit: `M` with other
choices. -/
theorem Arr.choice (h : Arr L A S M sp b len f) (g : Nat → Option Bool) :
    Arr L A S { M with ambChoice := g } sp b len f :=
  ⟨h.look, h.lo, h.acc, h.cell, h.ints.of_blocks (Nat.le_refl _) rfl, h.pos⟩

/-- `i` holds `z` and `lvl` holds `v`. -/
def IVal (S : List Scope) (z v : Int) : Prop :=
  ∃ si sl, look S "i" = some si ∧ si.lay = .int 4 true 4 ∧ si.v = .int z ∧
    look S "lvl" = some sl ∧ sl.lay = .int 4 true 4 ∧ sl.v = .int v

/-- **`p[i] > lvl` in the view.** -/
theorem cv_scR (hF : FrB heap L m₀ A S M) (h : Arr L A S M sp b len f) {j : Nat} {v : Int} (hv : IVal S j v)
    (hlo : LayOK L A tI (.int 4 true 4)) (hj : j < len) :
    pureVal ⟨L, A⟩ (hview M (cells sp.b b)) (scR l) = some (if v < f j then 1 else 0) := by
  obtain ⟨si, sl, hli, hlai, hzi, hll, hlal, hzl⟩ := hv
  have hi := intV hF h.cells' hli hlai hzi hlo (l := l)
  have hl := intV hF h.cells' hll hlal hzl hlo (l := l)
  rw [pv_cmp (h.idx hF hi hj) hl rfl rfl]
  simp [cmpNum]

/-- `p[0] > lvl`. -/
abbrev c0 (l : SrcPos) : Ast.Expr := cmpE .gt (at' (cI 0 l) l) (rd "lvl" tI l) l

/-- **`do ; while (p[0] > lvl);` with `p[0] <= lvl`**: the body runs
once, and the loop ends. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (h : Arr L A S M sp b len f)
    {sl : Slot} (hl : look S "lvl" = some sl) (hlay : sl.lay = .int 4 true 4) {z : Int} (hz : sl.v = .int z)
    (hlo : LayOK L A tI (.int 4 true 4)) (hle : f 0 ≤ z)
    (hI : I (.stmt (.doWhile .null (c0 l)) k A stk M, log))
    (hk : ∀ m₀' M', FrB heap L m₀' A S M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.doWhile .null (c0 l)) k A stk M, log) := by
  have hv : pureVal ⟨L, A⟩ (hview M (cells sp.b b)) (c0 l) = some 0 := by
    rw [pv_cmp (h.idx hF (e := cI 0 l) (k := 0) rfl h.pos) (intV hF h.cells' hl hlay hz hlo) rfl rfl]
    simp [cmpNum]; omega
  refine reach_doWhile hIK hI fun hI' => reach_vcg_doTo hIK hF h.hcells (hfrag_cmp (hfrag_at .intConst) hfrag_rd)
    hv hI' (fun _ _ _ _ _ _ _ _ _ _ hx _ => absurd rfl hx) (fun m₀' M' hF' _ _ _ _ _ _ _ _ hI'' => hk m₀' M' hF' hI'')

/-- **`do ; while (lvl >= 0 && p[0] > lvl);` with `p[0] <= lvl`**: the
body runs once (`reach_vcg_doToC`). -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (h : Arr L A S M sp b len f)
    {sl : Slot} (hl : look S "lvl" = some sl) (hlay : sl.lay = .int 4 true 4) {z : Int} (hz : sl.v = .int z)
    (hlo : LayOK L A tI (.int 4 true 4)) (hle : f 0 ≤ z)
    (hI : I (.stmt (.doWhile .null (andE (cmpE .ge (rd "lvl" tI l) (cI 0 l) l) (c0 l) l)) k A stk M, log))
    (hk : ∀ m₀' M', FrB heap L m₀' A S M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.doWhile .null (andE (cmpE .ge (rd "lvl" tI l) (cI 0 l) l) (c0 l) l)) k A stk M, log) := by
  have hzv := intV hF h.cells' hl hlay hz hlo (l := l)
  have h0 : pureVal ⟨L, A⟩ (hview M (cells sp.b b)) (c0 l) = some 0 := by
    rw [pv_cmp (h.idx hF (e := cI 0 l) (k := 0) rfl h.pos) hzv rfl rfl]
    simp [cmpNum]; omega
  have hc : HCond (c0 l) := hcond_cmp (hfrag_at .intConst) hfrag_rd
  have hv : condVal ⟨L, A⟩ (hview M (cells sp.b b)) (andE (cmpE .ge (rd "lvl" tI l) (cI 0 l) l) (c0 l) l) =
      some 0 := by
    rw [condVal_logAndH hc (by rw [hleaf_condVal rfl, pv_cmp hzv rfl rfl rfl]), hleaf_condVal rfl, h0]
    split <;> rfl
  refine reach_doWhile hIK hI fun hI' => reach_vcg_doToC hIK hF h.hcells (.logAnd (hcond_cmp hfrag_rd .intConst) hc)
    hv hI' (fun _ _ _ _ _ _ _ _ _ _ hx _ => absurd rfl hx) (fun m₀' M' hF' _ _ _ _ _ _ _ _ hI'' => hk m₀' M' hF' hI'')

/-- **`do body while (p[i] > lvl);` from `i == 0`**, with
`p[1] > lvl` and `p[2] <= lvl`. The premise `hbody` gives the body's
run from an entry with `i == j`, `j` 0 or 1, in any frame of the loop's
scopes: a `Reach` derivation from the entry, given a continuation at the
test with `i == j + 1`, the array and `lvl` kept (so `I` holds at every
state that steps or waits, and `Q` may end the obligation earlier). The proof composes the two runs with the
two tests, the first true (back to the `do`) and the second false (out
of the loop). -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (h : Arr L A S M sp b len f) {body : Stmt} {v : Int}
    (hlo : LayOK L A tI (.int 4 true 4)) (h3 : 3 ≤ len) (h1 : v < f 1) (h2 : f 2 ≤ v) (hv0 : IVal S 0 v)
    (hI : I (.stmt (.doWhile body (scR l)) k A stk M, log))
    (hbody : ∀ (j : Nat), j < 2 → ∀ S₁ m₀₁ M₁, FrB heap L m₀₁ A S₁ M₁ → Arr L A S₁ M₁ sp b len f → IVal S₁ j v →
      I (.stmt body (.loopDo body (scR l) k) A stk M₁, log) →
      (∀ S₂ m₀₂ M₂, FrB heap L m₀₂ A S₂ M₂ → Arr L A S₂ M₂ sp b len f → IVal S₂ ((j + 1 : Nat) : Int) v →
        I (.stmt .null (.loopDo body (scR l) k) A stk M₂, log) →
        Reach (openLTS L E') I W Q (.stmt .null (.loopDo body (scR l) k) A stk M₂, log)) →
      Reach (openLTS L E') I W Q (.stmt body (.loopDo body (scR l) k) A stk M₁, log))
    (hk : ∀ S' m₀' M', FrB heap L m₀' A S' M' → IVal S' 2 v → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.doWhile body (scR l)) k A stk M, log) := by
  have hfs : HFrag (scR l) := hfrag_cmp (hfrag_at hfrag_rd) hfrag_rd
  refine reach_doWhile hIK hI fun hI₁ => hbody 0 (by decide) S m₀ M hF h hv0 hI₁ fun S₂ m₀₂ M₂ hF₂ h₂ hv₁ hI₂ => ?_
  -- The first test: `p[1] > lvl`, true.
  refine reach_vcg_doTo hIK hF₂ h₂.hcells hfs (cv_scR (j := 1) hF₂ h₂ hv₁ hlo (by omega)) hI₂
    (fun m₀' M' hF' _ _ _ _ hq _ _ _ hI₃ => ?_) (fun _ _ _ _ _ _ _ _ _ _ hx _ => by simp [h1] at hx)
  obtain ⟨g, rfl, rfl, -⟩ := hq
  refine reach_doWhile hIK hI₃ fun hI₄ => hbody 1 (by decide) S₂ _ _ hF' (h₂.choice g) hv₁ hI₄ fun S₃ m₀₃ M₃ hF₃ h₃ hv₂ hI₅ => ?_
  -- The second test: `p[2] > lvl`, false.
  refine reach_vcg_doTo hIK hF₃ h₃.hcells hfs (cv_scR (j := 2) hF₃ h₃ hv₂ hlo (by omega)) hI₅
    (fun _ _ _ _ _ _ _ _ _ _ hx _ => by simp [Int.not_lt.mpr h2] at hx)
    (fun m₀' M' hF' _ _ _ _ _ _ _ _ hI₆ => hk S₃ m₀' M' hF' (by simpa using hv₂) hI₆)

end

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {sp : Slot} {b : BlockId} {len : Nat} {f : Nat → Int} {l : SrcPos}

/-! ### targetcell's two tests -/

/-- `i - 1`. -/
abbrev iPred (l : SrcPos) : Ast.Expr := .mk (.arith .sub (.signed 32) (rd "i" tI l) (cI 1 l) false) tI .rvalue l

/-- **targetcell's hint test**,
`(i >= 0 && p[i] > lvl) && (i == 0 || p[i-1] <= lvl)`. -/
abbrev hintC (l : SrcPos) : Ast.Expr :=
  andE (scC l) (orE (cmpE .eq (rd "i" tI l) (cI 0 l) l) (cmpE .le (at' (iPred l) l) (rd "lvl" tI l) l) l) l

/-- **`if (hint test) t else e` with `i == 0` and `p[0] > lvl`**: `t`,
the inner `||` decided by `i == 0` without evaluating `p[i-1]`, a read
before the array. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (h : Arr L A S M sp b len f) {v : Int} (hv0 : IVal S 0 v)
    (hlo : LayOK L A tI (.int 4 true 4)) (hgt : v < f 0) {t e : Stmt}
    (hI : I (.stmt (.ite (hintC l) t e) k A stk M, log))
    (hk : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' (cells sp.b b) →
      I (.stmt t k A stk M', log) → Reach (openLTS L E') I W Q (.stmt t k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (hintC l) t e) k A stk M, log) := by
  obtain ⟨si, sl, hli, hlai, hzi, hll, hlal, hzl⟩ := hv0
  have hi := intV hF h.cells' hli hlai hzi hlo (l := l)
  have hc1 : HCond (scR l) := hcond_cmp (hfrag_at hfrag_rd) hfrag_rd
  have hc2 : HCond (cmpE .le (at' (iPred l) l) (rd "lvl" tI l) l) :=
    hcond_cmp (hfrag_at (.arith hfrag_rd .intConst)) hfrag_rd
  have hcr : HCond (orE (cmpE .eq (rd "i" tI l) (cI 0 l) l) (cmpE .le (at' (iPred l) l) (rd "lvl" tI l) l) l) :=
    .logOr (hcond_cmp hfrag_rd .intConst) hc2
  have hr : pureVal ⟨L, A⟩ (hview M (cells sp.b b)) (scR l) = some 1 := by
    rw [cv_scR (j := 0) hF h ⟨si, sl, hli, hlai, hzi, hll, hlal, hzl⟩ hlo h.pos]; simp [hgt]
  have hl : condVal ⟨L, A⟩ (hview M (cells sp.b b)) (scC l) = some 1 := by
    rw [condVal_logAndH hc1 (by rw [hleaf_condVal rfl, pv_cmp hi rfl rfl rfl]), hleaf_condVal rfl, hr]
    simp [cmpNum]
  have hv : condVal ⟨L, A⟩ (hview M (cells sp.b b)) (hintC l) = some 1 := by
    rw [condVal_logAndH hcr hl,
      condVal_logOrH hc2 (by rw [hleaf_condVal rfl, pv_cmp hi rfl rfl rfl])]
    simp [cmpNum]
  refine reach_vcg_iteToC hIK hF h.hcells (.logAnd (.logAnd (hcond_cmp hfrag_rd .intConst) hc1) hcr) hv hI
    fun m₀' M' hF' _ _ _ _ _ _ hE₁ hI' => ?_
  have h1 : ((1 : Int) ≠ 0) = True := eq_true (by decide)
  simp only [h1, ↓reduceIte] at hI' ⊢
  exact hk m₀' M' hF' hE₁ hI'

/-- `i < n && p[i] <= lvl`, targetcell's deep scan. -/
abbrev scanC (l : SrcPos) : Ast.Expr :=
  andE (cmpE .lt (rd "i" tI l) (rd "n" tI l) l) (cmpE .le (at' (rd "i" tI l) l) (rd "lvl" tI l) l) l

/-- **`for (; i < n && p[i] <= lvl; st) body` with `i == n`**: the loop
ends without evaluating `p[i]` (past the array when `n` is its length). -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (h : Arr L A S M sp b len f)
    {si sn : Slot} (hli : look S "i" = some si) (hln : look S "n" = some sn)
    (hlai : si.lay = .int 4 true 4) (hlan : sn.lay = .int 4 true 4) {z : Int} (hzi : si.v = .int z)
    (hzn : sn.v = .int z) (hlo : LayOK L A tI (.int 4 true 4)) {st : Option Ast.Expr} {body : Stmt} {i : ForInit}
    (hI : I (.stmt (.for (some (scanC l)) st body i) k A stk M, log))
    (he : ∀ m₀' M', FrB heap L m₀' A S M' → HCells M' (cells sp.b b) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.for (some (scanC l)) st body i) k A stk M, log) := by
  have hi := intV hF h.cells' hli hlai hzi hlo (l := l)
  have hn := intV hF h.cells' hln hlan hzn hlo (l := l)
  have hc : HCond (cmpE .le (at' (rd "i" tI l) l) (rd "lvl" tI l) l) := hcond_cmp (hfrag_at hfrag_rd) hfrag_rd
  have hv : condVal ⟨L, A⟩ (hview M (cells sp.b b)) (scanC l) = some 0 := by
    rw [condVal_logAndH hc (by rw [hleaf_condVal rfl, pv_cmp hi hn rfl rfl])]
    simp [cmpNum]
  refine reach_vcg_forToC hIK hF h.hcells (.logAnd (hcond_cmp hfrag_rd hfrag_rd) hc) hv hI
    (fun _ _ _ _ _ _ _ _ _ _ hx _ => absurd rfl hx)
    (fun m₀' M' hF' _ _ _ _ _ _ hE₁ _ hI' => he m₀' M' hF' hE₁ hI')

end

end VerifiedCC.Logic.VCG.Examples.HeapCondEx
