/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapAssign
import TrackerTheorems.VCG.AmbRedB
import TrackerTheorems.Logic.CallDiff
import VerifiedCC.C.MemRep

/-!
# Relational comparisons of pointers read through heap cells

`a o b` for `o` one of `<`, `>`, `<=`, `>=`, both operands pointers of
the fragment (`HFrag`) reading through the heap cells `E`, at the top of
a condition (nauty's EMPTYSET loops' test `es_ > (setword *)g`, with
`--es_` in the body, and longprune's `bottom < top`). The pure layer gives the comparison its value in the
view (`condVal`): both operands are block pointers into one live object
there, their literals (`litC`). The operands run as in the view, their
trees related (`RRel`), and the node's step (`Red.ptrRel`,
`Mem.SameObj`) is taken on the real pointers' forms (`Mem.norm`).

* `RNorm`, `leafRel_rnorm`: the real form of an operand whose view
  value is `pv`, with literal `.blk bk o _`: a block pointer there, or
  the ambiguity of a cell whose literal is `pv` and whose class has no
  choice, with upper block `bk` (`o = 0`).
* `rnorm_sameObj`: every step of `SameObj` on two such forms with one
  `bk` gives the view's offsets, in one of the run's memory steps
  (`MStep`): none, or the commit of a cell's pointer
  (`SameObj.ambSecond`, `secondAmb`). The linking step
  (`SameObj.ambLink`), of two operands both still ambiguous, changes
  nothing when the two identifiers are of one class already; the
  premise `HSameAmb`, on the operands' view values, gives that for the
  cells whose literals are those values and that are unresolved in the
  entry memory (`rnorm_entry`: an operand still ambiguous is such a
  cell).
* `rnorm_sameObj_exists`: a step exists, in every memory the placements
  reveal more of. For two operands both still ambiguous, `HSameAmb`'s
  common lower block is what gives one (`ambSame` or `ambLink`): two
  ambiguities with one upper block and two lower blocks have no step of
  `SameObj`. `HSameAmb` holds for one cell (`hSameAmb_single`); for two
  cells of the same candidate pair of blocks and one class, and for two
  cells whose literals are not both operand values (the fixtures'
  `hSameAmb_cells₂`, `hSameAmb_cells₂_off`).

`HSameAmb` is on the view's operand values, not on what each operand's
evaluation commits: two cells of different classes, both operands'
literals and both unresolved in the entry memory, are refused even when an integer subexpression of one operand
commits the other's class before the node (`p + *(q + 1)` with
`*(q + 1) = 0`).
* `PRelH`: the premises; `PRelH.red_node`, `PRelH.progress`,
  `PRelH.inert_node`: the node's steps, that one exists, and that it is
  inert. `PRH`, `step_PRH`, `step_PRH_exists`: the forms of the
  evaluation and its steps.
* `reach_ptrRelH`, `reach_ptrRelH_test`: the evaluation, and a test;
  `reach_vcg_iteRel`, `reach_vcg_whileRel`, `reach_vcg_forRel`: the
  statements, the frame carried as `reach_vcg_iteTo` carries it, and
  the moved entry memory's table keeping each raw choice of the entry
  memory (`FrB.heapInv_raw`).

A comparison nested under `&&` or `||`, and `==` or `!=` of heap
pointers, are not covered.
-/
open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

namespace VerifiedCC.Logic.VCG

/-- **The operands' unresolved cells with one upper block are one**:
for the view's operand values `pa` and `pb`, a cell `c` whose literal is
`pa` and a cell `d` whose literal is `pb`, whose pointers are
ambiguities with the same upper block, both still unresolved in `M`
(`M.norm` keeps them: no choice, both blocks alive), have the same lower
block and identifiers of one class (in `M`). Only such cells can be the
two operands' real pointers while both are still ambiguous at the node
(`RNorm`); other cells of `E`, and a cell `M` resolves (it stays
resolved in every memory of the run, `HInv`), are not constrained. -/
def HSameAmb (M : Mem) (E : List HCell) (pa pb : Ptr) : Prop :=
  ∀ c ∈ E, ∀ d ∈ E, c.lit = pa → d.lit = pb → ∀ {b₁ b₁' b₂ : BlockId} {i j : Nat} {s s' : PtrSub},
    c.q = .amb b₁ b₂ i s → d.q = .amb b₁' b₂ j s' → M.norm c.q = c.q → M.norm d.q = d.q →
      b₁ = b₁' ∧ M.ambRep i = M.ambRep j

/-- One cell meets `HSameAmb`, for every pair of operand values. -/
theorem hSameAmb_single (M : Mem) (c : HCell) (pa pb : Ptr) : HSameAmb M [c] pa pb := by
  intro c₁ h₁ c₂ h₂ _ _ b₁ b₁' b₂ i j s s' e₁ e₂ _ _
  simp only [List.mem_singleton] at h₁ h₂
  subst h₁ h₂
  rw [e₁] at e₂; cases e₂; exact ⟨rfl, rfl⟩

section
variable {M m : Mem} {E : List HCell}

theorem HInv.isLiveObject (hI : HInv M E m) {bk : BlockId} (h : (hview M E).isLiveObject bk) :
    m.isLiveObject bk := by
  obtain ⟨blk, hb, ha, ho⟩ := h
  rw [hview_blocks] at hb
  cases hM : M.blocks bk with
  | none => simp [hM] at hb
  | some B =>
    simp only [hM, Option.map_some, Option.some.injEq] at hb
    subst hb
    exact ⟨B, by rw [hI.blocks, hM], ha, ho⟩

/-- An unresolved ambiguity of a real memory of the run is unresolved
in its entry memory. -/
theorem HInv.norm_amb (hI : HInv M E m) {b₁ b₂ : BlockId} {i : Nat} {s : PtrSub} (hch : m.choiceOf i = none) :
    M.norm (.amb b₁ b₂ i s) = m.norm (.amb b₁ b₂ i s) := by
  have hM : M.choiceOf i = none := by
    cases h : M.choiceOf i with
    | none => rfl
    | some v => rw [hI.frame.choice_some h] at hch; cases hch
  simp only [Mem.norm, hM, hch, hI.frame.alive, hI.frame.size]

/-- **The real form of an operand** whose view value is `pv`, with
literal `.blk bk o _`: a block pointer there, or the ambiguity, with
upper block `bk` (`o = 0`), of a cell whose literal is `pv` and that the
memory leaves unresolved. -/
def RNorm (m : Mem) (E : List HCell) (pv p : Ptr) (bk : BlockId) (o : Nat) : Prop :=
  (∃ s, m.norm p = .blk bk o s) ∨
    (o = 0 ∧ ∃ c ∈ E, c.lit = pv ∧ ∃ b₁ i, c.q = .amb b₁ bk i .whole ∧ b₁ ≠ bk ∧ m.choiceOf i = none ∧
      m.norm p = .amb b₁ bk i .whole)

/-- The cell of `RNorm`'s second case is unresolved in the entry memory. -/
theorem rnorm_entry (hI : HInv M E m) {c : HCell} {b₁ bk : BlockId} {i : Nat} {p : Ptr}
    (hcq : c.q = .amb b₁ bk i .whole) (hch : m.choiceOf i = none) (hn : m.norm p = .amb b₁ bk i .whole) :
    M.norm c.q = c.q := by
  rw [hcq, hI.norm_amb hch]
  have hp := norm_eq_amb hn
  subst hp; exact hn

theorem leafRel_rnorm (hE : HCells M E) (hI : HInv M E m) {p pv : Ptr} (hl : LeafRel E p pv)
    {bk o : Nat} {s : PtrSub} (hlit : litC (hview M E) pv = .blk bk o s) : RNorm m E pv p bk o := by
  rcases hl with rfl | ⟨c, hc, rfl, rfl⟩
  · left; refine ⟨s, ?_⟩
    rcases litC_eq_blk hlit with rfl | ⟨b₁, i, rfl, rfl, hci⟩
    · rfl
    · have hcm : m.choiceOf i = some true := hI.frame.choice_some (by rwa [hview_choiceOf] at hci)
      simp [Mem.norm, hcm]
  · simp only [HCell.lit, litC_blk, Ptr.blk.injEq] at hlit
    obtain ⟨rfl, rfl, -⟩ := hlit
    obtain ⟨-, hP, hal, -⟩ := (hI.cells hE) c hc
    rcases hP.norm_live hal with hn | ⟨ho, b₁, i, hne, hq, hch, -, hn⟩
    · exact .inl ⟨_, hn⟩
    · exact .inr ⟨ho, c, hc, rfl, b₁, i, hq, hne, hch, by rw [hn, hq]⟩

/-- **The comparison's step on real forms** gives the view's offsets, in
one of the run's memory steps. -/
theorem rnorm_sameObj {pa pb : Ptr} (hS : HSameAmb M E pa pb) (hI : HInv M E m) {p q : Ptr} {bk o₁ o₂ : Nat}
    (h₁ : RNorm m E pa p bk o₁) (h₂ : RNorm m E pb q bk o₂) {m' : Mem} {bk' o₁' o₂' : Nat}
    (hso : m.SameObj (m.norm p) (m.norm q) m' bk' o₁' o₂') :
    o₁' = o₁ ∧ o₂' = o₂ ∧ MStep E m m' := by
  rcases h₁ with ⟨s₁, e₁⟩ | ⟨rfl, c, hc, hcl, b₁, i, hcq, hne, hch, e₁⟩ <;>
    rcases h₂ with ⟨s₂, e₂⟩ | ⟨rfl, d, hd, hdl, b₁', j, hdq, hne', hch', e₂⟩ <;>
    rw [e₁, e₂] at hso <;> cases hso
  all_goals first
    | exact ⟨rfl, rfl, .inl rfl⟩
    | exact absurd rfl hne
    | exact absurd rfl hne'
    | exact ⟨rfl, rfl, .inl (VerifiedCC.C.MemRep.link_same (by
        rw [hI.rep]; exact (hS c hc d hd hcl hdl hcq hdq (rnorm_entry hI hcq hch e₁) (rnorm_entry hI hdq hch' e₂)).2))⟩
    | exact ⟨rfl, rfl, .inr ⟨c, hc, hcq ▸ rfl⟩⟩
    | exact ⟨rfl, rfl, .inr ⟨d, hd, hdq ▸ rfl⟩⟩

/-- **The comparison has a step on real forms**, in every memory the
placements reveal more of. -/
theorem rnorm_sameObj_exists {pa pb : Ptr} (hS : HSameAmb M E pa pb) (hI : HInv M E m) {p q : Ptr}
    {bk o₁ o₂ : Nat} (h₁ : RNorm m E pa p bk o₁) (h₂ : RNorm m E pb q bk o₂) (hl : m.isLiveObject bk) {m₁ : Mem}
    (hr : RevealMore m m₁) : ∃ m', m₁.SameObj (m₁.norm p) (m₁.norm q) m' bk o₁ o₂ := by
  have hl₁ := isLiveObject_revealMore hr hl
  have hch₁ : ∀ i, m₁.choiceOf i = m.choiceOf i := fun i => by
    simp only [Mem.choiceOf, (revealMore_amb hr).1, (revealMore_amb hr).2]
  rw [revealMore_norm hr, revealMore_norm hr]
  rcases h₁ with ⟨s₁, e₁⟩ | ⟨rfl, c, hc, hcl, b₁, i, hcq, hne, hch, e₁⟩ <;>
    rcases h₂ with ⟨s₂, e₂⟩ | ⟨rfl, d, hd, hdl, b₁', j, hdq, hne', hch', e₂⟩ <;>
    rw [e₁, e₂]
  · exact ⟨_, .blk hl₁⟩
  · exact ⟨_, .secondAmb hl₁⟩
  · exact ⟨_, .ambSecond hl₁⟩
  · obtain ⟨rfl, -⟩ := hS c hc d hd hcl hdl hcq hdq (rnorm_entry hI hcq hch e₁) (rnorm_entry hI hdq hch' e₂)
    by_cases hij : i = j
    · subst hij; exact ⟨_, .ambSame hl₁⟩
    · exact ⟨_, .ambLink hij (by rw [hch₁]; exact hch) (by rw [hch₁]; exact hch') hl₁⟩

end

/-! ### The comparison's premises and its node -/

/-- **`a o b` for a relational `o`, both pointers of the fragment read
through the cells `E` of `M`**, with the value `x` the view gives it
(`condVal`: both operands into one live object of the view). -/
structure PRelH (X : Ctx) (M : Mem) (E : List HCell) (o : CmpOp) (a b : Ast.Expr) (fe : Bool) (ty : QualType)
    (cat : ValueCat) (loc : SrcPos) (x : Int) : Prop where
  rel : ¬ (o = .eq ∨ o = .ne)
  fa : HFrag a
  fb : HFrag b
  val : condVal X (hview M E) (.mk (.cmp o .pointer a b fe) ty cat loc) = some x
  cells : HCells M E
  same : ∀ {pa pb : Ptr}, ptrVal X (hview M E) a = some pa → ptrVal X (hview M E) b = some pb → HSameAmb M E pa pb

section
variable {X : Ctx} {M m : Mem} {E : List HCell} {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType}
  {cat : ValueCat} {loc : SrcPos} {x : Int}

/-- The view's operands: pointers whose literals are into one live
object. -/
theorem PRelH.ops (h : PRelH X M E o a b fe ty cat loc x) :
    ∃ p q bk o₁ o₂ s₁ s₂, ptrVal X (hview M E) a = some p ∧ ptrVal X (hview M E) b = some q ∧
      litC (hview M E) p = .blk bk o₁ s₁ ∧ litC (hview M E) q = .blk bk o₂ s₂ ∧ (hview M E).isLiveObject bk ∧
      x = if cmpNum o (o₁ : Int) (o₂ : Int) then 1 else 0 := by
  obtain ⟨p, q, hpa, hpb, ⟨ho, -⟩ | ⟨-, bk, o₁, o₂, s₁, s₂, hlp, hlq, hlo, rfl⟩⟩ := condVal_ptrCmp_inv h.val
  · exact absurd ho h.rel
  · exact ⟨p, q, bk, o₁, o₂, s₁, s₂, hpa, hpb, hlp, hlq, hlo, rfl⟩

theorem PRelH.a_good (h : PRelH X M E o a b fe ty cat loc x) : Good X (hview M E) a := by
  obtain ⟨p, -, -, -, -, -, -, hpa, -⟩ := h.ops
  exact .inr (.inr (.inl (by simp [hpa])))

theorem PRelH.b_good (h : PRelH X M E o a b fe ty cat loc x) : Good X (hview M E) b := by
  obtain ⟨-, q, -, -, -, -, -, -, hpb, -⟩ := h.ops
  exact .inr (.inr (.inl (by simp [hpb])))

/-- An operand evaluated: a real pointer whose real form is the view
literal's (`RNorm`). -/
theorem PRelH.done_a (h : PRelH X M E o a b fe ty cat loc x) (hI : HInv M E m) {k kv : RExpr}
    (hr : RRel E k kv) (hp : PE X (hview M E) a kv) (hd : k.done.isSome) :
    ∃ pa pb p' f bk o₁ o₂, HSameAmb M E pa pb ∧ Reads f ∧ k = .val (.ptr p') f ∧ RNorm m E pa p' bk o₁ ∧
      (hview M E).isLiveObject bk ∧
      ∀ {k₂ kv₂ : RExpr}, RRel E k₂ kv₂ → PE X (hview M E) b kv₂ → k₂.done.isSome →
        ∃ q' f₂, Reads f₂ ∧ k₂ = .val (.ptr q') f₂ ∧ RNorm m E pb q' bk o₂ ∧
          x = if cmpNum o (o₁ : Int) (o₂ : Int) then 1 else 0 := by
  obtain ⟨p, q, bk, o₁, o₂, s₁, s₂, hpa, hpb, hlp, hlq, hlo, rfl⟩ := h.ops
  obtain ⟨pv, f, hpv, hf, rfl⟩ := hp.done_ptr (hr.done_of hd) (by simp [hpa])
  rw [hpa] at hpv; cases hpv
  cases hr with
  | val hnp => exact absurd rfl (hnp _)
  | @ptr p' _ _ hl =>
    refine ⟨p, q, p', f, bk, o₁, o₂, h.same hpa hpb, hf, rfl, leafRel_rnorm h.cells hI hl hlp, hlo, ?_⟩
    intro k₂ kv₂ hr₂ hp₂ hd₂
    obtain ⟨qv, f₂, hqv, hf₂, rfl⟩ := hp₂.done_ptr (hr₂.done_of hd₂) (by simp [hpb])
    rw [hpb] at hqv; cases hqv
    cases hr₂ with
    | val hnp => exact absurd rfl (hnp _)
    | @ptr q' _ _ hl₂ => exact ⟨q', f₂, hf₂, rfl, leafRel_rnorm h.cells hI hl₂ hlq, rfl⟩

/-- **The steps of the node**: to the view's value, in one of the run's
memory steps. -/
theorem PRelH.red_node (h : PRelH X M E o a b fe ty cat loc x) (hI : HInv M E m) {k₁ kv₁ k₂ kv₂ : RExpr}
    (hr₁ : RRel E k₁ kv₁) (hp₁ : PE X (hview M E) a kv₁) (hr₂ : RRel E k₂ kv₂) (hp₂ : PE X (hview M E) b kv₂)
    {r' : RExpr} {m' : Mem} (hred : Red X (.op (.cmp o .pointer a b fe) ty [k₁, k₂]) m r' m') :
    ∃ fp, r' = .val (.int x) fp ∧ Reads fp ∧ MStep E m m' := by
  cases hred
  case ptrRel ho' hnc hso =>
    obtain ⟨pa, pb, p', f, bk, o₁, o₂, hS, hf, he, hn₁, -, hk₂⟩ := h.done_a hI hr₁ hp₁ (by simp [RExpr.done])
    cases he
    obtain ⟨q', f₂, hf₂, he₂, hn₂, rfl⟩ := hk₂ hr₂ hp₂ (by simp [RExpr.done])
    cases he₂
    obtain ⟨rfl, rfl, hms⟩ := rnorm_sameObj hS hI hn₁ hn₂ hso
    exact ⟨_, rfl, reads_append hf hf₂, hms⟩
  case ptrEq => exact absurd ‹o = .eq ∨ o = .ne› h.rel
  case cmpNullptr => exact absurd ‹o = .eq ∨ o = .ne› h.rel
  case pendLift hk =>
    exfalso
    have hm := List.mem_of_getElem? hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with he | he
    · exact hr₁.not_pend he.symm
    · exact hr₂.not_pend he.symm
  all_goals simp_all [cmpIsInt, cmpFltOf, cmpCplxOf, storeLhs, compoundLhs, vmStride, Ast.Expr.ty]

/-- **The node has a step** with its operands evaluated, in every memory
the placements reveal more of. -/
theorem PRelH.progress (h : PRelH X M E o a b fe ty cat loc x) (hI : HInv M E m) {k₁ kv₁ k₂ kv₂ : RExpr}
    (hr₁ : RRel E k₁ kv₁) (hp₁ : PE X (hview M E) a kv₁) (hr₂ : RRel E k₂ kv₂) (hp₂ : PE X (hview M E) b kv₂)
    (hd₁ : k₁.done.isSome) (hd₂ : k₂.done.isSome) {m₁ : Mem} (hrm : RevealMore m m₁) :
    ∃ r' m', Red X (.op (.cmp o .pointer a b fe) ty [k₁, k₂]) m₁ r' m' := by
  obtain ⟨pa, pb, p', f, bk, o₁, o₂, hS, hf, rfl, hn₁, hlo, hk₂⟩ := h.done_a hI hr₁ hp₁ hd₁
  obtain ⟨q', f₂, hf₂, rfl, hn₂, -⟩ := hk₂ hr₂ hp₂ hd₂
  obtain ⟨m', hso⟩ := rnorm_sameObj_exists hS hI hn₁ hn₂ (hI.isLiveObject hlo) hrm
  have ho : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge := by have := h.rel; cases o <;> simp_all
  exact ⟨_, _, .ptrRel ho (noConflict_reads (by simp [hf, hf₂])) hso⟩

end

section
variable {L : Linked} {A : Act} {M m : Mem} {E : List HCell} {o : CmpOp} {a b : Ast.Expr} {fe : Bool}
  {ty : QualType} {cat : ValueCat} {loc : SrcPos} {x : Int}

/-- **The node is inert** in a real memory of the run. -/
theorem PRelH.inert_node (h : PRelH ⟨L, A⟩ M E o a b fe ty cat loc x) (hI : HInv M E m) {k₁ kv₁ k₂ kv₂ : RExpr}
    (hr₁ : RRel E k₁ kv₁) (hp₁ : PE ⟨L, A⟩ (hview M E) a kv₁) (hr₂ : RRel E k₂ kv₂)
    (hp₂ : PE ⟨L, A⟩ (hview M E) b kv₂) : Inert L A m (.op (.cmp o .pointer a b fe) ty [k₁, k₂]) := by
  have hpr : ∀ m₁, RevealMore m m₁ → RedInSlice L.target (L.enums A.unit) (.op (.cmp o .pointer a b fe) ty [k₁, k₂]) →
      ∃ r' m', Red ⟨L, A⟩ (.op (.cmp o .pointer a b fe) ty [k₁, k₂]) m₁ r' m' := fun m₁ hrm hs =>
    h.progress hI hr₁ hp₁ hr₂ hp₂ (hs.1 _ (by simp)) (hs.1 _ (by simp)) hrm
  have hub : ¬ RedUB ⟨L, A⟩ (.op (.cmp o .pointer a b fe) ty [k₁, k₂]) m := by
    intro hu
    cases hu
    all_goals first
      | exact ‹¬ ∃ _ _, _› (hpr _ ‹_› ‹_›)
      | (cases ‹BFRedex _ _ _›; done)
      | simp_all [RedReadsPick, readTarget, accessed, NullptrRedex, vaAccessed, compoundLhs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hub, fun hs => hpr _ .refl hs⟩
  all_goals first
    | rfl
    | (intro _ _ _ _ _ _ he; cases he; done)
    | (intro _ _ _ _ hv; cases hv; done)
    | (intro _ _ _ _ _ hv; cases hv; done)
    | (intro _ _ _ _ _ _ hv; cases hv; done)
    | (intro _ _ _ _ _ _ _ hv; cases hv; done)
    | (intro _ _ hv; cases hv; done)
    | (intro _ _ _ he; cases he; simp [AggNodeIn]; done)
    | (intro _ _ _ he; cases he; done)
    | simp [VolRedex, AtomicRedex, AtomicNodeIn, VolRMWRedex]

theorem not_exprConflict_cmpH {k₁ kv₁ k₂ kv₂ : RExpr} (hr₁ : RRel E k₁ kv₁) (hp₁ : PE ⟨L, A⟩ (hview M E) a kv₁)
    (hr₂ : RRel E k₂ kv₂) (hp₂ : PE ⟨L, A⟩ (hview M E) b kv₂) :
    ¬ ExprConflict (.op (.cmp o .pointer a b fe) ty [k₁, k₂]) := by
  rintro ⟨n', ty', kids, r', e', hp, hc⟩
  rcases plug_pair hp with ⟨he, -⟩ | ⟨kl', hp', -⟩ | ⟨kr', hp', -⟩
  · cases he
    obtain ⟨i, j, ki, kj, -, hi, hj, hcf⟩ := hc.of_unseq
    have hall : ∀ k ∈ [k₁, k₂], Reads k.touched := by
      intro k hk; simp at hk; rcases hk with rfl | rfl
      · exact hr₁.reads hp₁
      · exact hr₂.reads hp₂
    exact conflict_reads (hall _ (List.mem_of_getElem? hi)) (hall _ (List.mem_of_getElem? hj)) hcf
  · exact hr₁.not_exprConflict hp₁ ⟨n', ty', kids, _, _, hp', hc⟩
  · exact hr₂.not_exprConflict hp₂ ⟨n', ty', kids, _, _, hp', hc⟩

/-- **The forms of the evaluation**, in real memories of the run. -/
inductive PRH (L : Linked) (A : Act) (M : Mem) (E : List HCell) (o : CmpOp) (a b : Ast.Expr) (fe : Bool)
    (ty : QualType) (cat : ValueCat) (loc : SrcPos) (x : Int) : RExpr → Mem → Prop
  | src : PRH L A M E o a b fe ty cat loc x (.src (.mk (.cmp o .pointer a b fe) ty cat loc)) M
  | node {m k₁ kv₁ k₂ kv₂} : HInv M E m → RRel E k₁ kv₁ → PE ⟨L, A⟩ (hview M E) a kv₁ → RRel E k₂ kv₂ →
      PE ⟨L, A⟩ (hview M E) b kv₂ → PRH L A M E o a b fe ty cat loc x (.op (.cmp o .pointer a b fe) ty [k₁, k₂]) m
  | done {m fp} : HInv M E m → Reads fp → PRH L A M E o a b fe ty cat loc x (.val (.int x) fp) m

theorem PRH.hInv {r : RExpr} {m' : Mem} (h : PRH L A M E o a b fe ty cat loc x r m') : HInv M E m' := by
  cases h with
  | src => exact .refl M E
  | node hI => exact hI
  | done hI => exact hI

/-- The measure: the operands' work, and the unfolding. -/
def prW (a b : Ast.Expr) : RExpr → Nat
  | .src _ => ew a + ew b + 2
  | r => W r

/-- **The steps of the evaluation.** -/
theorem step_PRH {E' : EnvSpec} {log : List Event} (hP : PRelH ⟨L, A⟩ M E o a b fe ty cat loc x) {r : RExpr}
    {m' : Mem} (h : PRH L A M E o a b fe ty cat loc x r m') (hd : r.done = none) {ec : ExprCont} {k : Cont}
    {stk : List Frame} (hc : NotAsm ec) {l : Option Event} {st : State} (hs : Step L E' log (.expr r ec k A stk m') l st) :
    l = none ∧ ∃ r' m'', st = .expr r' ec k A stk m'' ∧ PRH L A M E o a b fe ty cat loc x r' m'' ∧
      prW a b r' < prW a b r := by
  cases h with
  | src =>
    have hin : Inert L A M (.src (.mk (.cmp o .pointer a b fe) ty cat loc)) := inert_src (by intros; simp)
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plug_src hp; exact hin)
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plugRet_src hp; exact hin)
      not_exprConflict_src hd hc hs
    obtain ⟨rfl, rfl⟩ := plug_src hp
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node (.refl M E) (.src hP.fa) (.src hP.a_good) (.src hP.fb) (.src hP.b_good),
        by simp [prW, W, Wl]⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node m k₁ kv₁ k₂ kv₂ hI hr₁ hp₁ hr₂ hp₂ =>
    have hpos : ∀ r₀ x r', Plug (.op (.cmp o .pointer a b fe) ty [k₁, k₂]) r₀ x r' → Inert L A m' r₀ := by
      intro r₀ x r' hp
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact hP.inert_node hI hr₁ hp₁ hr₂ hp₂
      · exact hr₁.inert_at hP.cells hI hp₁ hp'
      · exact hr₂.inert_at hP.cells hI hp₂ hp'
    have hposr : ∀ r₀ x r', PlugRet (.op (.cmp o .pointer a b fe) ty [k₁, k₂]) r₀ x r' → Inert L A m' r₀ := by
      intro r₀ x r' hp
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact hP.inert_node hI hr₁ hp₁ hr₂ hp₂
      · exact hr₁.inert_ret hP.cells hI hp₁ hp'
      · exact hr₂.inert_ret hP.cells hI hp₂ hp'
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ :=
      step_inert hpos hposr (not_exprConflict_cmpH hr₁ hp₁ hr₂ hp₂) hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁', hp', rfl⟩ | ⟨k₂', hp', rfl⟩
    · obtain ⟨fp, rfl, hfp, hms⟩ := hP.red_node hI hr₁ hp₁ hr₂ hp₂ hred
      exact ⟨.done (hms.hInv hI) hfp, by simp [prW, W, Wl]⟩
    · obtain ⟨kv₁', hp₁', hr₁', hlt, hI'⟩ := hr₁.step hP.cells hI hp₁ hp' hred
      refine ⟨.node hI' hr₁' hp₁' hr₂ hp₂, ?_⟩
      have h₁ := hr₁.W_eq
      have h₂ := hr₁'.W_eq
      simp [prW, W, Wl]; omega
    · obtain ⟨kv₂', hp₂', hr₂', hlt, hI'⟩ := hr₂.step hP.cells hI hp₂ hp' hred
      refine ⟨.node hI' hr₁ hp₁ hr₂' hp₂', ?_⟩
      have h₁ := hr₂.W_eq
      have h₂ := hr₂'.W_eq
      simp [prW, W, Wl]; omega
  | done => simp [RExpr.done] at hd

theorem step_PRH_exists {E' : EnvSpec} {log : List Event} (hP : PRelH ⟨L, A⟩ M E o a b fe ty cat loc x)
    {r : RExpr} {m' : Mem} (h : PRH L A M E o a b fe ty cat loc x r m') (hd : r.done = none) {ec : ExprCont}
    {k : Cont} {stk : List Frame} : ∃ st, Step L E' log (.expr r ec k A stk m') none st := by
  cases h with
  | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
  | @node m k₁ kv₁ k₂ kv₂ hI hr₁ hp₁ hr₂ hp₂ =>
    have hnc := not_exprConflict_cmpH (o := o) (fe := fe) (ty := ty) hr₁ hp₁ hr₂ hp₂
    cases hd₁ : k₁.done with
    | none =>
      obtain ⟨r₀, x', r', m'', hp, hb, hred⟩ := hr₁.exists_red hP.cells hI hp₁ hd₁
      exact step_of_red hnc hb (.kid (i := 0) rfl hp) hred
    | some _ =>
      cases hd₂ : k₂.done with
      | none =>
        obtain ⟨r₀, x', r', m'', hp, hb, hred⟩ := hr₂.exists_red hP.cells hI hp₂ hd₂
        exact step_of_red hnc hb (.kid (i := 1) rfl hp) hred
      | some _ =>
        obtain ⟨r', m'', hred⟩ := hP.progress hI hr₁ hp₁ hr₂ hp₂ (by simp [hd₁]) (by simp [hd₂]) .refl
        exact step_of_red hnc rfl .here hred
  | done => simp [RExpr.done] at hd

end

/-! ### The Reach rules -/

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {A : Act} {M : Mem} {E : List HCell} {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat}
  {loc : SrcPos} {x : Int}

/-- **A relational comparison of pointers read through heap cells**
evaluates silently to the view's value, in a real memory of the run. -/
theorem reach_ptrRelH (hIK : IKeep I K) (hP : PRelH ⟨L, A⟩ M E o a b fe ty cat loc x) {ec : ExprCont} {k : Cont}
    {stk : List Frame} (hc : NotAsm ec) (hI : I (.expr (.src (.mk (.cmp o .pointer a b fe) ty cat loc)) ec k A stk M, log))
    (hk : ∀ M' fp, HInv M E M' → Reads fp → I (.expr (.val (.int x) fp) ec k A stk M', log) →
      Reach (openLTS L E') I W Q (.expr (.val (.int x) fp) ec k A stk M', log)) :
    Reach (openLTS L E') I W Q (.expr (.src (.mk (.cmp o .pointer a b fe) ty cat loc)) ec k A stk M, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (.mk (.cmp o .pointer a b fe) ty cat loc)) ec k A stk M) rfl
    (PRH L A M E o a b fe ty cat loc x) (prW a b) ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m' h; exact Kept.of_blocks h.hInv.blocks (Nat.le_of_eq h.hInv.next.symm)
  · intro r m' h hd; exact step_PRH_exists hP h hd
  · intro r m' h hd l st hs; exact step_PRH hP h hd hc hs
  · intro r m' h hd hI'
    cases h with
    | done hI'' hfp => exact hk _ _ hI'' hfp hI'
    | _ => simp [RExpr.done] at hd

/-- **A heap pointer comparison's test** (`reach_heap_test`). -/
theorem reach_ptrRelH_test (hIK : IKeep I K) (hP : PRelH ⟨L, A⟩ M E o a b fe ty cat loc x) {cn : ExprCont}
    {k : Cont} {stk : List Frame} {s : State} {s' : Mem → State} (hc : NotAsm cn)
    (h₀ : Only L E' log s (.expr (.src (.mk (.cmp o .pointer a b fe) ty cat loc)) cn k A stk M)) (hs : memOf s = some M)
    (hV : ∀ fp M', Only L E' log (.expr (.val (.int x) fp) cn k A stk M') (s' M'))
    (h₁ : ∀ M', memOf (s' M') = some M') (hI : I (s, log))
    (hk : ∀ M', HInv M E M' → I (s' M', log) → Reach (openLTS L E') I W Q (s' M', log)) :
    Reach (openLTS L E') I W Q (s, log) := by
  refine Only.reachSame hIK h₀ hs rfl hI fun hI₀ => reach_ptrRelH hIK hP hc hI₀ ?_
  intro M' fp hI' _ hI₁
  exact Only.reachSame hIK (hV fp M') rfl (h₁ M') hI₁ (hk M' hI')

variable {heap : Bool} {m₀ : Mem} {S : List Scope} {k : Cont} {stk : List Frame}

/-- **The entry memory's raw choices stay** in the moved entry memory
(`FrB.heapInv`'s `f`): the entry memory and the memory have the same
choice table (`FrB.choice`), and no raw choice of the memory is undone
in a real memory of the run (`HInv.mono`). -/
theorem FrB.heapInv_raw (hF : FrB heap L m₀ A S M) {M' m₀' : Mem} (hI : HInv M E M')
    (hq : ∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f }) :
    ∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
      ∀ i v, m₀.ambChoice i = some v → f i = some v := by
  obtain ⟨f, rfl, rfl⟩ := hq
  exact ⟨f, rfl, rfl, fun i v h => hI.mono i v (by rw [hF.choice.1]; exact h)⟩

/-- **`if (a o b) t else f`** for a relational `o` and pointers read
through the heap cells (`reach_vcg_iteTo`). -/
theorem reach_vcg_iteRel (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {t f : Stmt}
    (hP : PRelH ⟨L, A⟩ M E o a b fe ty cat loc x)
    (hI : I (.stmt (.ite (.mk (.cmp o .pointer a b fe) ty cat loc) t f) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) →
      ChoicesFromL M M' E → HCells M' E →
      I (.stmt (if x ≠ 0 then t else f) k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt (if x ≠ 0 then t else f) k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (.mk (.cmp o .pointer a b fe) ty cat loc) t f) k A stk M, log) := by
  refine reach_ptrRelH_test hIK (s' := fun M' => .stmt (if x ≠ 0 then t else f) k A stk M') hP notAsm_ite
    ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl (fun _ _ => only_iteV) (fun _ => rfl) hI ?_
  intro M' hI' hI''
  obtain ⟨m₀', hF', hm, hn, hq⟩ := hF.heapInv hI'
  have hq := hF.heapInv_raw hI' hq
  exact h m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hP.cells) hI''

/-- **A `while` loop's test** `a o b`, relational, of pointers read
through the heap cells (`reach_vcg_whileTo`). -/
theorem reach_vcg_whileRel (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {body : Stmt}
    (hP : PRelH ⟨L, A⟩ M E o a b fe ty cat loc x)
    (hI : I (.stmt (.while (.mk (.cmp o .pointer a b fe) ty cat loc) body) k A stk M, log))
    (ht : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) →
      ChoicesFromL M M' E → HCells M' E → x ≠ 0 →
      I (.stmt body (.loopWhile (.mk (.cmp o .pointer a b fe) ty cat loc) body k) A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt body (.loopWhile (.mk (.cmp o .pointer a b fe) ty cat loc) body k) A stk M', log))
    (hf' : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) →
      ChoicesFromL M M' E → HCells M' E → x = 0 →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.while (.mk (.cmp o .pointer a b fe) ty cat loc) body) k A stk M, log) := by
  refine reach_ptrRelH_test hIK
    (s' := fun M' => if x ≠ 0 then .stmt body (.loopWhile (.mk (.cmp o .pointer a b fe) ty cat loc) body k) A stk M'
      else .stmt .null k A stk M')
    hP notAsm_whileCond only_whileS rfl (fun _ _ => only_whileV) (fun _ => by split <;> rfl) hI ?_
  intro M' hI' hI''
  obtain ⟨m₀', hF', hm, hn, hq⟩ := hF.heapInv hI'
  have hq := hF.heapInv_raw hI' hq
  by_cases hx : x = 0
  · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte] at hI'' ⊢
    exact hf' m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hP.cells) hx hI''
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte] at hI'' ⊢
    exact ht m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hP.cells) hx hI''

/-- **A `for` loop's test** `a o b`, relational, of pointers read through
the heap cells (`reach_vcg_forTo`). -/
theorem reach_vcg_forRel (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {st : Option Ast.Expr} {body : Stmt}
    {i : ForInit} (hP : PRelH ⟨L, A⟩ M E o a b fe ty cat loc x)
    (hI : I (.stmt (.for (some (.mk (.cmp o .pointer a b fe) ty cat loc)) st body i) k A stk M, log))
    (ht : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) →
      ChoicesFromL M M' E → HCells M' E → x ≠ 0 →
      I (.stmt body (.loopFor (some (.mk (.cmp o .pointer a b fe) ty cat loc)) st body i k) A stk M', log) →
      Reach (openLTS L E') I W Q
        (.stmt body (.loopFor (some (.mk (.cmp o .pointer a b fe) ty cat loc)) st body i k) A stk M', log))
    (hf' : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) →
      ChoicesFromL M M' E → HCells M' E → x = 0 →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.for (some (.mk (.cmp o .pointer a b fe) ty cat loc)) st body i) k A stk M, log) := by
  refine reach_ptrRelH_test hIK
    (s' := fun M' => if x ≠ 0 then
      .stmt body (.loopFor (some (.mk (.cmp o .pointer a b fe) ty cat loc)) st body i k) A stk M'
      else .stmt .null k A stk M')
    hP notAsm_forCond only_forS rfl (fun _ _ => only_forV) (fun _ => by split <;> rfl) hI ?_
  intro M' hI' hI''
  obtain ⟨m₀', hF', hm, hn, hq⟩ := hF.heapInv hI'
  have hq := hF.heapInv_raw hI' hq
  by_cases hx : x = 0
  · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte] at hI'' ⊢
    exact hf' m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hP.cells) hx hI''
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte] at hI'' ⊢
    exact ht m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hP.cells) hx hI''

end

end VerifiedCC.Logic.VCG
