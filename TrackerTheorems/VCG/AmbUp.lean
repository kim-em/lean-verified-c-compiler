/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachPtrCompound
import TrackerTheorems.VCG.HeapIte
import TrackerTheorems.VCG.PermsetRules
import TrackerTheorems.Logic.CallValR
import TrackerTheorems.VCG.FreeFrame
import TrackerTheorems.VCG.AmbLoad
import TrackerTheorems.VCG.HeapFrame
import TrackerTheorems.VCG.CallFrame

/-!
# The first move of a `malloc` result up

On a successful allocation, the model's `malloc` (`MallocRet`) may
return an ambiguous pointer (`.amb b₁ b₂ i s`) when the new block's
address is also one past the end of an exposed object: the start of the
new block `b₂`, or one past the end of `b₁`, the class `i` not yet
committed to either (C17 7.22.3.4p3 returns a null pointer or a pointer
to the allocated space; the ambiguity is the model's, for the integer
view of the address). nauty's first upward arithmetic on such a pointer,
its class still uncommitted (after the null tests, which leave the class
uncommitted), is `es_ = (setword*)active + m` (`EMPTYSET`) or
`worktop = workspace + k`. The addition commits the class to `b₂`
(`Mem.commitAdd`, `Red.ptrAdd`). `addPtr` takes an ambiguity only once
its class is committed to its upper block (`litC`), so the pure layer
does not evaluate the right operand in the memory before the step. The forms here are an assignment's
(`ASL`) in the memory after the commit, preceded by the forms before the
addition fires: the left operand partly evaluated in the first memory,
the right the addition's source or its node with its operands partly
evaluated there (`UPre`). Every later use of the pointer sees the
committed class: `addPtr` moves it as the literal `.blk b₂ 0 s`;
`condVal`'s relational comparisons compare the literals; `==` and `!=`
(`eqOutcome`) use `ptrEqVal` on the pointers where it has an outcome
(against null, when both candidates are live and non-null) and the
literals' otherwise.

* `AsgUp`: the assignment's facts; `reach_assignAmbUp` its evaluation.
* `reach_vcg_assignAmbUp` (a pointer slot on the left),
  `reach_vcg_assignAmbUpStatic` (a static pointer variable of the unit):
  over the frame, the commit made at both its ends (`FrB.commit`).
  `reach_vcg_assignAmbUpStaticF`: the static form with the frame facts of
  its memories (`HeapFrame`, `KeepsOn`, `next`, the cell's `PtrToAt`).
* `cv_ptrRelC`, `cv_ptrEqC`, `cv_ptrNeC`: the comparisons with an
  operand a committed ambiguity, through its literal.
* The `c_val` rules: `cv_ptrRelAmbL`, …, `cv_ptrNeAmb2` (the relational
  and equality comparisons with the other operand into the same block,
  or a committed ambiguity of it), taking the choice itself;
  `cv_ptrEqNullAmbL`, …, `cv_ptrNeNullAmbR` (against null where
  `ambNonNullB` is false, by the literal).
* `c_side`: the literal of a committed ambiguity (`litC_amb_true`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### Commits -/

/-- A commit only adds a choice. -/
theorem choiceLE_commit (m : Mem) (p : Ptr) (c : Bool) : ChoiceLE (m.commit p c) m := by
  intro j hj
  cases p with
  | amb b₁ b₂ i s =>
    simp only [Mem.commit]
    split
    · rename_i hn
      simp only [Mem.choiceOf] at hj hn ⊢
      rw [ite_eq_right]
      · exact hj
      · intro e; rw [e] at hj; rw [hj] at hn; cases hn
    · exact hj
  | _ => exact hj

theorem liveLE_commit (m : Mem) (p : Ptr) (c : Bool) : LiveLE (m.commit p c) m :=
  ⟨fun b _ => ShapeLE.of_eq (by simp [shapeOf, PtrTo.commit_blocks]), choiceLE_commit m p c⟩

/-- **A move of an uncommitted ambiguity up** into its upper block `b₂`:
the block at offset `k`. -/
theorem ptrAdd_ambUp_inv {m : Mem} {b₁ b₂ : BlockId} {j : Nat} {s : PtrSub} (hj : m.choiceOf j = none)
    {blk : Block} (hb : m.blocks b₂ = some blk) (hal : blk.alive = true) {k : Int} (hk : 0 < k) {p : Ptr}
    (h : m.PtrAdd (m.norm (.amb b₁ b₂ j s)) k p) : p = .blk b₂ k.toNat s := by
  have ha : m.aliveB b₂ = true := by simp [Mem.aliveB, hb, hal]
  simp only [Mem.norm, hj, ha, ↓reduceIte] at h
  split at h
  · cases h with
    | ambZero => omega
    | ambUp => rfl
    | ambDown => omega
  · cases h with
    | blk => simp

/-- **The move exists** in a memory where `b₂` is a live object with room
for it and the class is uncommitted. -/
theorem ptrAdd_ambUp_exists {m : Mem} {b₁ b₂ : BlockId} {j : Nat} {s : PtrSub} (hj : m.choiceOf j = none)
    {blk : Block} (hb : m.blocks b₂ = some blk) (hal : blk.alive = true) (hob : blk.isObject = true) {k : Int}
    (hk : 0 < k) (hks : k ≤ blk.size) : m.PtrAdd (m.norm (.amb b₁ b₂ j s)) k (.blk b₂ k.toNat s) := by
  have ha : m.aliveB b₂ = true := by simp [Mem.aliveB, hb, hal]
  simp only [Mem.norm, hj, ha, ↓reduceIte]
  split
  · exact .ambUp hb hal hk hks
  · have := PtrAdd.blk (m := m) (off := 0) (s := s) (k := k) hb hal hob (Nat.zero_le _) (by omega) (by simpa using hks)
    simpa using this

/-! ### The assignment -/

/-- **`lhs = pa + i`, `pa` an uncommitted ambiguity moved up**: `lhs`
designates the pointer slot at offset 0 of `b`; `pa`'s value is
`.amb b₁ b₂ j s`, its class `j` uncommitted; `i`'s value `y` scaled by
the element size `sz` is a positive offset `k`, up to and including one
past the end, of the live object
`b₂`. The value stored is `.blk b₂ k s`. -/
structure AsgUp (X : Ctx) (m : Mem) (lhs pa i : Ast.Expr) (sz : Nat) (b : BlockId) (q : Ptr) (y : Int) (q' : Ptr) :
    Prop where
  loc : locVal X m lhs = some (.blk b 0 .whole)
  vol : volFree X lhs = true
  pty : ptrTy lhs.ty = true
  acc : accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some (.ptr, 8)
  slot : SlotAt m b 0 8 8
  pv : ptrVal X m pa = some q
  iv : pureVal X m i = some y
  amb : ∃ b₁ b₂ j s blk, q = .amb b₁ b₂ j s ∧ m.choiceOf j = none ∧ m.blocks b₂ = some blk ∧ blk.alive = true ∧
    blk.isObject = true ∧ 0 < y * sz ∧ y * sz ≤ blk.size ∧ q' = .blk b₂ (y * sz).toNat s

/-- The right operand `pa + i`. -/
abbrev upR (pa i : Ast.Expr) (sz : Nat) (rty : QualType) (rcat : ValueCat) (rloc : SrcPos) : Ast.Expr :=
  .mk (.ptrAdd pa i sz false) rty rcat rloc

section
variable {L : Linked} {a : Act} {m : Mem} {lhs pa i : Ast.Expr} {sz : Nat} {b : BlockId} {q : Ptr} {y : Int}
  {q' : Ptr} {rty : QualType} {rcat : ValueCat} {rloc : SrcPos}

theorem AsgUp.ptrVal₁ (h : AsgUp ⟨L, a⟩ m lhs pa i sz b q y q') :
    ptrVal ⟨L, a⟩ (m.commit q true) (upR pa i sz rty rcat rloc) = some q' := by
  obtain ⟨b₁, b₂, j, s, blk, rfl, hj, hb, hal, hob, hk, hks, rfl⟩ := h.amb
  have hLE := liveLE_commit m (.amb b₁ b₂ j s) true
  have hp₁ := (vals_liveLE_all (X := ⟨L, a⟩) hLE).2.2 _ _ h.pv
  have hi₁ := (vals_liveLE_all (X := ⟨L, a⟩) hLE).1 _ _ h.iv
  have hc : (m.commit (.amb b₁ b₂ j s) true).choiceOf j = some true := PtrTo.choiceOf_commit_self hj
  have hb₁ : (m.commit (.amb b₁ b₂ j s) true).blocks b₂ = some blk := by rw [PtrTo.commit_blocks]; exact hb
  simp only [ptrVal, hp₁, hi₁, Bool.false_eq_true, ↓reduceIte]
  rw [addPtr_amb, ite_eq_left hc]
  simp only [addPtr, hb₁]
  rw [ite_eq_left (by refine ⟨hal, hob, Nat.zero_le _, ?_, ?_⟩ <;> simp <;> omega)]
  simp

/-- **The assignment in the memory after the commit**, an `AsgL`. -/
theorem AsgUp.asgL (h : AsgUp ⟨L, a⟩ m lhs pa i sz b q y q') :
    AsgL ⟨L, a⟩ (m.commit q true) lhs (upR pa i sz rty rcat rloc) b 0 .ptr 8 (.ptr q') (ptrFrags q') :=
  asgL_ptr ((vals_liveLE_all (liveLE_commit m q true)).2.1 _ _ h.loc) h.vol h.pty h.acc
    (by obtain ⟨blk, hb, h₂⟩ := h.slot; exact ⟨blk, by rw [PtrTo.commit_blocks]; exact hb, h₂⟩) h.ptrVal₁

/-- The right operand before its addition fires, in the first memory. -/
inductive UPre (X : Ctx) (m : Mem) (pa i : Ast.Expr) (sz : Nat) (rty : QualType) (rcat : ValueCat) (rloc : SrcPos) :
    RExpr → Prop
  | src : UPre X m pa i sz rty rcat rloc (.src (upR pa i sz rty rcat rloc))
  | node {ka ki} : PE X m pa ka → PE X m i ki → UPre X m pa i sz rty rcat rloc (.op (.ptrAdd pa i sz false) rty [ka, ki])

/-- **The forms of the evaluation**: the source, the node before the
addition fires, all in `m`; then an assignment's forms in `m₁`, the
memory after the commit. -/
inductive AUF (X : Ctx) (m m₁ : Mem) (lhs pa i : Ast.Expr) (sz : Nat) (rty : QualType) (rcat : ValueCat)
    (rloc : SrcPos) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (b : BlockId) (q' : Ptr) : RExpr → Mem → Prop
  | src : AUF X m m₁ lhs pa i sz rty rcat rloc ty cat loc b q'
      (.src (.mk (.assign lhs (upR pa i sz rty rcat rloc)) ty cat loc)) m
  | pre {kl kr} : PE X m lhs kl → UPre X m pa i sz rty rcat rloc kr →
      AUF X m m₁ lhs pa i sz rty rcat rloc ty cat loc b q' (.op (.assign lhs (upR pa i sz rty rcat rloc)) ty [kl, kr]) m
  | post {r M} : ASL X m₁ lhs (upR pa i sz rty rcat rloc) ty cat loc b 0 (.ptr q') (ptrFrags q') r M →
      AUF X m m₁ lhs pa i sz rty rcat rloc ty cat loc b q' r M

theorem UPre.not_done {kr : RExpr} (h : UPre ⟨L, a⟩ m pa i sz rty rcat rloc kr) : kr.done = none := by
  cases h <;> rfl

theorem UPre.not_pend {kr : RExpr} (h : UPre ⟨L, a⟩ m pa i sz rty rcat rloc kr) : ∀ st e, kr ≠ .pend st e := by
  cases h <;> intros <;> simp

/-- Before the addition fires, the right operand is one partly evaluated
in the memory after the commit. -/
theorem UPre.pe₁ (h : AsgUp ⟨L, a⟩ m lhs pa i sz b q y q') {kr : RExpr} (hu : UPre ⟨L, a⟩ m pa i sz rty rcat rloc kr) :
    PE ⟨L, a⟩ (m.commit q true) (upR pa i sz rty rcat rloc) kr := by
  have hv : (ptrVal ⟨L, a⟩ (m.commit q true) (upR pa i sz rty rcat rloc)).isSome := by simp [h.ptrVal₁]
  cases hu with
  | src => exact .src (.inr (.inr (.inl hv)))
  | node ha hi => exact .ptrAdd hv (ha.liveLE (liveLE_commit m q true)) (hi.liveLE (liveLE_commit m q true))

/-- **The steps of the addition's node** in the first memory: the commit,
to the moved pointer. -/
theorem AsgUp.red_add (h : AsgUp ⟨L, a⟩ m lhs pa i sz b q y q') {ka ki : RExpr} (ha : PE ⟨L, a⟩ m pa ka)
    (hi : PE ⟨L, a⟩ m i ki) {r' : RExpr} {m' : Mem}
    (hr : Red ⟨L, a⟩ (.op (.ptrAdd pa i sz false) rty [ka, ki]) m r' m') :
    m' = m.commit q true ∧ ∃ fp, r' = .val (.ptr q') fp ∧ Reads fp := by
  obtain ⟨b₁, b₂, j, s, blk, rfl, hj, hb, hal, hob, hk, hks, rfl⟩ := h.amb
  cases hr
  case ptrAdd =>
    rename_i q₀ n₀ f₁ f₂ p' _ hpa
    obtain ⟨hq', hf₁⟩ := ha.ptr_inv
    obtain ⟨hn', hf₂⟩ := hi.int_inv
    rw [h.pv] at hq'; cases hq'
    rw [h.iv] at hn'; cases hn'
    simp only [Bool.false_eq_true, ↓reduceIte] at hpa ⊢
    obtain rfl := ptrAdd_ambUp_inv hj hb hal hk hpa
    refine ⟨?_, _, rfl, reads_append hf₁ hf₂⟩
    simp [Mem.commitAdd, show y * (sz : Int) ≠ 0 by omega, show (0 : Int) < y * sz from hk]
  all_goals simp_all [storeLhs, compoundLhs, liftThrough, vmStride]
  all_goals exact (getElem_pair_pend ha hi ‹_›).elim

/-- The addition's node has a step in any memory whose blocks read as
`m`'s (`ShapeLE`) with the same choices, when its operands are done. -/
theorem AsgUp.red_add_exists (h : AsgUp ⟨L, a⟩ m lhs pa i sz b q y q') {ka ki : RExpr} (ha : PE ⟨L, a⟩ m pa ka)
    (hi : PE ⟨L, a⟩ m i ki) (hda : ka.done.isSome) (hdi : ki.done.isSome) {m₁ : Mem}
    (hsh : ∀ b', ShapeLE m₁ m b')
    (hch : m₁.ambChoice = m.ambChoice ∧ m₁.ambRep = m.ambRep) :
    ∃ r' m', Red ⟨L, a⟩ (.op (.ptrAdd pa i sz false) rty [ka, ki]) m₁ r' m' := by
  obtain ⟨b₁, b₂, j, s, blk, rfl, hj, hb, hal, hob, hk, hks, rfl⟩ := h.amb
  obtain ⟨q₀, fa, hq₀, hfa, rfl⟩ := ha.done_ptr hda (by simp [h.pv])
  obtain ⟨n₀, fi, hn₀, hfi, rfl⟩ := hi.done_val hdi (by simp [h.iv])
  rw [h.pv] at hq₀; cases hq₀
  rw [h.iv] at hn₀; cases hn₀
  have hj₁ : m₁.choiceOf j = none := by simp only [Mem.choiceOf, hch.1, hch.2]; exact hj
  rcases (hsh b₂).core with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, e1, -, e3, e4, -, -⟩
  · rw [hb] at h₂; cases h₂
  · rw [hb] at h₂; cases h₂
    have hal₁ : blk₁.alive = true := by rw [e3]; exact hal
    have hob₁ : blk₁.isObject = true := by simpa [Block.isObject, e4] using hob
    exact ⟨_, _, .ptrAdd (p' := .blk b₂ (y * sz).toNat s) (noConflict_reads (by simp [hfa, hfi]))
      (by simpa using ptrAdd_ambUp_exists hj₁ h₁ hal₁ hob₁ hk (by rw [e1]; exact hks))⟩

/-- **The addition's node is inert** in the first memory. -/
theorem AsgUp.inert_add (h : AsgUp ⟨L, a⟩ m lhs pa i sz b q y q') {ka ki : RExpr} (ha : PE ⟨L, a⟩ m pa ka)
    (hi : PE ⟨L, a⟩ m i ki) : Inert L a m (.op (.ptrAdd pa i sz false) rty [ka, ki]) :=
  have hI := (PE.ptrAdd (cat := .rvalue) (loc := default) (by simp [h.ptrVal₁ (rty := rty) (rcat := .rvalue) (rloc := default)])
    (ha.liveLE (liveLE_commit m q true)) (hi.liveLE (liveLE_commit m q true))).inert
  { hI with
    notUB := by
      intro hu
      cases hu with
      | placed hrm hs hn =>
        exact hn (h.red_add_exists ha hi (hs.1 _ (by simp)) (hs.1 _ (by simp)) (shapeLE_revealMore hrm)
          (choice_revealMore hrm))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | nullptrAccess hn => cases ka <;> cases ki <;> simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | earlyRead hl' => simp [compoundLhs] at hl'
      | earlyVolObj hl' => simp [compoundLhs] at hl'
      | volObj hacc => simp [accessed] at hacc
      | volAgg hacc => simp [accessed] at hacc
      | volBitField hba => simp [bfAccessed] at hba
      | volVa hva => simp [vaAccessed] at hva
    slice := fun hs => h.red_add_exists ha hi (hs.1 _ (by simp)) (hs.1 _ (by simp)) (fun _ => .refl _ _) ⟨rfl, rfl⟩ }

/-- **The assignment's node is inert** in the first memory before the
addition fires. -/
theorem AsgUp.inert_pre (h : AsgUp ⟨L, a⟩ m lhs pa i sz b q y q') {ty : QualType} {kl kr : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) (hu : UPre ⟨L, a⟩ m pa i sz rty rcat rloc kr) :
    Inert L a m (.op (.assign lhs (upR pa i sz rty rcat rloc)) ty [kl, kr]) :=
  have hI := h.asgL.inert_node (ty := ty) (hl.liveLE (liveLE_commit m q true)) (hu.pe₁ h)
  have hnd : ¬ kr.done.isSome := by simp [hu.not_done]
  { hI with
    notUB := by
      intro hu'
      cases hu' with
      | placed _ hs _ => exact hnd (hs.1 _ (by simp))
      | picked _ _ _ hs _ => exact hnd (hs.1 _ (by simp))
      | volObj hacc => obtain ⟨_, _, _, _, -, rfl, -⟩ := accessed_assign hacc; cases hu
      | volAgg hacc => obtain ⟨_, _, _, _, -, rfl, -⟩ := accessed_assign hacc; cases hu
      | volCplxStore => cases hu
      | nullptrAccess hn => cases kl <;> cases hu <;> simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf; cases hl
      | volBitField hba => cases kl <;> cases hu <;> simp [bfAccessed] at hba
      | earlyRead hl' => simp [compoundLhs] at hl'
      | earlyVolObj hl' => simp [compoundLhs] at hl'
      | volVa hva => simp [vaAccessed] at hva
    slice := fun hs => absurd (hs.1 _ (by simp)) hnd }

variable {ty : QualType} {cat : ValueCat} {loc : SrcPos}

/-- **The forms of the evaluation** (`AUF`). -/
theorem AsgUp.forms (h : AsgUp ⟨L, a⟩ m lhs pa i sz b q y q') :
    Forms L a (AUF ⟨L, a⟩ m (m.commit q true) lhs pa i sz rty rcat rloc ty cat loc b q')
      (asgLW lhs (upR pa i sz rty rcat rloc)) where
  nc := by
    intro e M hF hd
    cases hF with
    | src => exact not_exprConflict_src
    | pre hl hu => exact not_exprConflict_node (hl.liveLE (liveLE_commit m q true)) (hu.pe₁ h)
    | post h' => exact (h.asgL.forms).nc h' hd
  inert := by
    intro e M hF hd r₀ x' r' hp
    cases hF with
    | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
    | pre hl hu =>
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact h.inert_pre hl hu
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
      · cases hu with
        | src => obtain ⟨rfl, -⟩ := plug_src hp'; exact inert_src (by intros; simp)
        | node ha hi =>
          rcases plug_pair hp' with ⟨rfl, -⟩ | ⟨_, hp'', -⟩ | ⟨_, hp'', -⟩
          · exact h.inert_add ha hi
          · obtain ⟨_, he₀, -⟩ := plug_PE hp'' ha; exact he₀.inert
          · obtain ⟨_, he₀, -⟩ := plug_PE hp'' hi; exact he₀.inert
    | post h' => exact (h.asgL.forms).inert h' hd hp
  inertRet := by
    intro e M hF hd r₀ x' r' hp
    cases hF with
    | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
    | pre hl hu =>
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact h.inert_pre hl hu
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
      · cases hu with
        | src => obtain ⟨rfl, -⟩ := plugRet_src hp'; exact inert_src (by intros; simp)
        | node ha hi =>
          rcases plugRet_pair hp' with rfl | ⟨_, hp''⟩ | ⟨_, hp''⟩
          · exact h.inert_add ha hi
          · obtain ⟨_, he₀⟩ := plugRet_PE hp'' ha; exact he₀.inert
          · obtain ⟨_, he₀⟩ := plugRet_PE hp'' hi; exact he₀.inert
    | post h' => exact (h.asgL.forms).inertRet h' hd hp
  step := by
    intro e M hF hd r₀ x r' M' hp hred
    cases hF with
    | src =>
      obtain ⟨rfl, rfl⟩ := plug_src hp
      cases hred with
      | unfold hk =>
        simp [kidsOf] at hk; subst hk
        exact ⟨.pre (.src (good_of_locVal h.loc)) .src, by simp [asgLW, Wl, W]⟩
      | vmUnfold hk => simp [vmKids] at hk
    | @pre kl kr hl hu =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
      · exact absurd (red_assign_rdone (fun st e he => by subst he; exact hl.not_pend) hu.not_pend hred)
          (by simp [hu.not_done])
      · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hl
        obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
        have := plug_W hp' hw
        exact ⟨.pre (back hx) hu, by simp [asgLW, Wl]; omega⟩
      · cases hu with
        | src =>
          obtain ⟨rfl, rfl⟩ := plug_src hp'
          cases hred with
          | unfold hk =>
            simp [kidsOf] at hk; subst hk
            exact ⟨.pre hl (.node (.src (.inr (.inr (.inl (by simp [h.pv]))))) (.src (.inl (by simp [h.iv])))),
              by simp [asgLW, Wl, W, ew]⟩
          | vmUnfold hk => simp [vmKids] at hk
        | @node ka ki ha hi =>
          rcases plug_pair hp' with ⟨rfl, rfl⟩ | ⟨ka', hp'', rfl⟩ | ⟨ki', hp'', rfl⟩
          · obtain ⟨rfl, fp, rfl, hfp⟩ := h.red_add ha hi hred
            exact ⟨.post (.node (hl.liveLE (liveLE_commit m q true)) (.ptr h.ptrVal₁ hfp)), by simp [asgLW, Wl, W]⟩
          · obtain ⟨e₀, he₀, back⟩ := plug_PE hp'' ha
            obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
            have := plug_W hp'' hw
            exact ⟨.pre hl (.node (back hx) hi), by simp [asgLW, Wl, W]; omega⟩
          · obtain ⟨e₀, he₀, back⟩ := plug_PE hp'' hi
            obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
            have := plug_W hp'' hw
            exact ⟨.pre hl (.node ha (back hx)), by simp [asgLW, Wl, W]; omega⟩
    | post h' =>
      obtain ⟨h'', hw⟩ := (h.asgL.forms).step h' hd hp hred
      exact ⟨.post h'', hw⟩
  ex := by
    intro e M hF hd
    cases hF with
    | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
    | @pre kl kr hl hu =>
      cases hdl : kl.done with
      | none =>
        obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
        exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, he₀.not_builtin⟩
      | some _ =>
        cases hu with
        | src => exact ⟨_, _, _, _, .kid (i := 1) rfl .here, .unfold rfl, rfl⟩
        | @node ka ki ha hi =>
          cases hda : ka.done with
          | none =>
            obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red ha hda
            exact ⟨_, _, _, _, .kid (i := 1) rfl (.kid (i := 0) rfl hp), hred, he₀.not_builtin⟩
          | some _ =>
            cases hdi : ki.done with
            | none =>
              obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hi hdi
              exact ⟨_, _, _, _, .kid (i := 1) rfl (.kid (i := 1) rfl hp), hred, he₀.not_builtin⟩
            | some _ =>
              obtain ⟨r', m', hred⟩ := h.red_add_exists (rty := rty) ha hi (by simp [hda]) (by simp [hdi])
                (fun _ => .refl _ _) ⟨rfl, rfl⟩
              exact ⟨_, _, _, _, .kid (i := 1) rfl .here, hred, rfl⟩
    | post h' => exact (h.asgL.forms).ex h' hd

/-- The done forms: the value, stored in the memory after the commit. -/
theorem AUF.done_inv {m₁ : Mem} {r : RExpr} {M : Mem}
    (h : AUF ⟨L, a⟩ m m₁ lhs pa i sz rty rcat rloc ty cat loc b q' r M) (hd : r.done.isSome) :
    ∃ fp, r = .val (.ptr q') fp ∧ M = setMem m₁ b 0 (ptrFrags q') := by
  cases h with
  | post h' => exact h'.done_inv hd
  | _ => simp [RExpr.done] at hd

end

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {a : Act} {m : Mem} {lhs pa i : Ast.Expr} {sz : Nat} {b : BlockId} {q : Ptr} {y : Int}
  {q' : Ptr} {rty : QualType} {rcat : ValueCat} {rloc : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
  {k : Cont} {stk : List Frame}

/-- **`lhs = pa + i;` with `pa` an uncommitted ambiguity moved up**
(`AsgUp`) evaluates silently, the class committed and the moved pointer
stored, into a block not protected. -/
theorem reach_assignAmbUp (hIK : IKeep I K) (h : AsgUp ⟨L, a⟩ m lhs pa i sz b q y q') (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.assign lhs (upR pa i sz rty rcat rloc)) ty cat loc)) k a stk m, log))
    (hk : I (.stmt .null k a stk (storePtrMem (m.commit q true) b 0 q'), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (storePtrMem (m.commit q true) b 0 q'), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs (upR pa i sz rty rcat rloc)) ty cat loc)) k a stk m, log) :=
  reach_formsStmt hIK h.forms .src
    (fun _ _ hF hd => by obtain ⟨fp, rfl, -⟩ := hF.done_inv hd; exact ⟨_, _, rfl⟩)
    (fun _ _ hF => by
      cases hF with
      | post h' =>
        have e : (m.commit q true).blocks = m.blocks := PtrTo.commit_blocks m q true
        exact Kept.trans ⟨fun b blk' hb => .inr ⟨blk', by rw [← e]; exact hb, rfl, fun _ => rfl⟩,
          fun b blk hb => ⟨blk, by rw [e]; exact hb⟩, Nat.le_of_eq (commit_next m q true).symm⟩ (h'.kept hK)
      | _ => exact Kept.refl _)
    hI (fun _ _ hF hd hI' => by obtain ⟨fp, rfl, rfl⟩ := hF.done_inv hd; exact hk hI')

end

/-! ### Over the frame -/

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`p = pa + i;`** for a pointer slot `p`, `pa`'s value an
uncommitted ambiguity `.amb b₁ b₂ j ps` and `i`'s value `y`, the offset
`y * sz` positive and at most one past the end of the live object `b₂`
(EMPTYSET's `es_ = (setword*)active + m`, the first upward arithmetic on
a `malloc` result's uncommitted class): the frame after the commit,
made at both its ends, with `p` holding `.blk b₂ (y * sz) ps` and the
class committed to `b₂`. -/
theorem reach_vcg_assignAmbUp (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) (hlay : s.lay = .ptr) {t : QualType} {l : SrcPos} (hlo : LayOK L A t .ptr)
    {pa i : Ast.Expr} {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub}
    (hq : ptrVal ⟨L, A⟩ M pa = some (.amb b₁ b₂ j ps)) (hj : M.choiceOf j = none) {y : Int}
    (hy : pureVal ⟨L, A⟩ M i = some y) {sz : Nat} {blk : Block} (hb : M.blocks b₂ = some blk)
    (hal : blk.alive = true) (hob : blk.isObject = true) (hk0 : 0 < y * sz) (hks : y * sz ≤ blk.size)
    {rty : QualType} {rcat : ValueCat} {rloc : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue l) (upR pa i sz rty rcat rloc)) ty cat loc))
      k A stk M, log))
    (h : ∀ M', FrB heap L (m₀.commit (.amb b₁ b₂ j ps) true) A (upd S x (.ptr (.blk b₂ (y * sz).toNat ps))) M' →
      (∀ b, K b → b < (m₀.commit (.amb b₁ b₂ j ps) true).next) → M'.choiceOf j = some true →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue l) (upR pa i sz rty rcat rloc)) ty cat loc)) k A
        stk M, log) := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay] at hva
  have hA : AsgUp ⟨L, A⟩ M (.mk (.var (.local s.x)) t .lvalue l) pa i sz s.b (.amb b₁ b₂ j ps) y
      (.blk b₂ (y * sz).toNat ps) :=
    ⟨locVal_var hok.loc, volFree_local hok.vol, hlo.1, hlo.2, hva.slotAt, hq, hy,
      ⟨b₁, b₂, j, ps, blk, rfl, hj, hb, hal, hob, hk0, hks, rfl⟩⟩
  have hc : (M.commit (.amb b₁ b₂ j ps) true).choiceOf j = some true := PtrTo.choiceOf_commit_self hj
  exact reach_assignAmbUp hIK hA (hF.notK hK hl) hI fun hI' =>
    h _ (((hF.commit (.amb b₁ b₂ j ps) true)).storePtr hl hlay _) (by simpa [commit_next] using hK)
      (by rw [setMem_choiceOf]; exact hc) hI'

/-- **`p = pa + i;` for a static pointer variable** `p` of the unit
(`.global sym none`), its block `b` below the entry memory's `next`
(nauty's `worktop = workspace + k`): as `reach_vcg_assignAmbUp`, with
`p`'s resolution, access and writable slot (`SlotAt`) as premises (not
its old value), its block unshared (`hsh`) and not protected (`hKb`), and
the store made in the entry memory too. -/
theorem reach_vcg_assignAmbUpStatic (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {sym : String} {b : BlockId}
    (hres : L.resolve A.unit sym = some b) (hdv : declVol ⟨L, A⟩ (.global sym none) = false) {t : QualType}
    {l : SrcPos} (hpt : ptrTy t = true) (hacc : accessOf L.target (L.enums A.unit) t = some (.ptr, 8))
    (hs : SlotAt M b 0 8 8) (hb0 : b < m₀.next) (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false)
    {pa i : Ast.Expr} {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub}
    (hq : ptrVal ⟨L, A⟩ M pa = some (.amb b₁ b₂ j ps)) (hj : M.choiceOf j = none) {y : Int}
    (hy : pureVal ⟨L, A⟩ M i = some y) {sz : Nat} {blk : Block} (hb : M.blocks b₂ = some blk)
    (hal : blk.alive = true) (hob : blk.isObject = true) (hk0 : 0 < y * sz) (hks : y * sz ≤ blk.size)
    {rty : QualType} {rcat : ValueCat} {rloc : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.global sym none)) t .lvalue l) (upR pa i sz rty rcat rloc)) ty cat
      loc)) k A stk M, log))
    (h : FrB heap L (storePtrMem (m₀.commit (.amb b₁ b₂ j ps) true) b 0 (.blk b₂ (y * sz).toNat ps)) A S
        (storePtrMem (M.commit (.amb b₁ b₂ j ps) true) b 0 (.blk b₂ (y * sz).toNat ps)) →
      (∀ b', K b' → b' < (storePtrMem (m₀.commit (.amb b₁ b₂ j ps) true) b 0 (.blk b₂ (y * sz).toNat ps)).next) →
      (storePtrMem (M.commit (.amb b₁ b₂ j ps) true) b 0 (.blk b₂ (y * sz).toNat ps)).choiceOf j = some true →
      I (.stmt .null k A stk (storePtrMem (M.commit (.amb b₁ b₂ j ps) true) b 0 (.blk b₂ (y * sz).toNat ps)), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null k A stk (storePtrMem (M.commit (.amb b₁ b₂ j ps) true) b 0 (.blk b₂ (y * sz).toNat ps)), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var (.global sym none)) t .lvalue l) (upR pa i sz rty rcat rloc)) ty cat loc))
        k A stk M, log) := by
  have hA : AsgUp ⟨L, A⟩ M (.mk (.var (.global sym none)) t .lvalue l) pa i sz b (.amb b₁ b₂ j ps) y
      (.blk b₂ (y * sz).toNat ps) :=
    ⟨by simp [locVal, refBlock, hres], volFree_global hdv, hpt, hacc, hs, hq, hy,
      ⟨b₁, b₂, j, ps, blk, rfl, hj, hb, hal, hob, hk0, hks, rfl⟩⟩
  have hc : (M.commit (.amb b₁ b₂ j ps) true).choiceOf j = some true := PtrTo.choiceOf_commit_self hj
  have hF₁ := hF.commit (.amb b₁ b₂ j ps) true
  exact reach_assignAmbUp hIK hA hKb hI fun hI' =>
    h (hF₁.setMem_lt (by simpa [commit_next] using hb0)
        (by rw [PtrTo.commit_blocks]; exact hsh) 0 _)
      (by simpa [commit_next] using hK) (by rw [setMem_choiceOf]; exact hc) hI'

/-- A byte write of block `b` writes only `b` (`HeapFrame`). -/
theorem heapFrame_setMem (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) :
    HeapFrame m (VerifiedCC.Logic.setMem m b off bs) [b] := by
  unfold VerifiedCC.Logic.setMem
  split
  · rename_i blk hb
    exact HeapFrame.update hb (by simp [Mem.setBytes]) (by simp [Mem.setBytes])
  · exact (HeapFrame.refl m).mono (by simp)

theorem fresh_commit {m : Mem} (hf : Mem.Fresh m) (p : Ptr) (c : Bool) : Mem.Fresh (m.commit p c) :=
  fun b hb => by rw [PtrTo.commit_blocks]; exact hf b (by rwa [commit_next] at hb)

/-- **A commit is a call's frame writing nothing** (`KeepsOn`): it records
a choice only for a class with none. -/
theorem keepsOn_commit {m : Mem} (hf : Mem.Fresh m) (p : Ptr) (c : Bool) : KeepsOn m (m.commit p c) [] [] where
  next_le := by rw [commit_next]; exact Nat.le_refl _
  old _ _ _ := by rw [PtrTo.commit_blocks]
  shape _ hb := by cases hb
  dead b _ hb hg := by rw [PtrTo.commit_blocks, hf b hb] at hg; cases hg
  priv b _ hb hg := by rw [PtrTo.commit_blocks, hf b hb] at hg; cases hg
  fresh := fresh_commit hf p c
  clock_le := by cases p <;> simp only [Mem.commit] <;> (try split) <;> exact Nat.le_refl _
  ambNext_le := by rw [commit_ambNext]; exact Nat.le_refl _
  choice i v hv := by
    cases p with
    | amb b₁ b₂ k s =>
      simp only [Mem.commit]
      split
      · rename_i hn
        simp only
        split
        · rename_i e; subst e; simp [Mem.choiceOf, hv] at hn
        · exact hv
      · exact hv
    | _ => exact hv
  rep i j e := by rw [commit_ambRep]; exact e
  choiceKept i c' e := by
    cases p with
    | amb b₁ b₂ k s =>
      simp only [Mem.commit]
      split
      · rename_i hn
        simp only [Mem.choiceOf] at e hn ⊢
        split
        · rename_i e'; rw [e'] at e; rw [hn] at e; cases e
        · exact e
      · exact e
    | _ => exact e
  cons := by rw [commit_constraints]; rfl
  rest := by cases p <;> simp only [Mem.commit] <;> (try split) <;> simp [callRest]

/-- **`p = pa + i;` for a static pointer variable, with the frame facts
of its memories** (nauty.c:488, `worktop = workspace + k`): as
`reach_vcg_assignAmbUpStatic` for a whole-object ambiguity (`malloc`'s),
the memories after the statement named (`m₀'`, `M'`) and the facts of
them derived: each side a `HeapFrame` of its memory before the statement
writing only `b`; the entry side a call's frame writing only `b`
(`KeepsOn`, given the entry memory's `Mem.Fresh`); `next` unchanged on
both sides; and `b`'s cell pointing to offset `y * sz` of `b₂` in `M'`
(`PtrToAt`, one past the end included). -/
theorem reach_vcg_assignAmbUpStaticF (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hf₀ : Mem.Fresh m₀)
    {sym : String} {b : BlockId}
    (hres : L.resolve A.unit sym = some b) (hdv : declVol ⟨L, A⟩ (.global sym none) = false) {t : QualType}
    {l : SrcPos} (hpt : ptrTy t = true) (hacc : accessOf L.target (L.enums A.unit) t = some (.ptr, 8))
    (hs : SlotAt M b 0 8 8) (hb0 : b < m₀.next) (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false)
    {pa i : Ast.Expr} {b₁ b₂ : BlockId} {j : Nat}
    (hq : ptrVal ⟨L, A⟩ M pa = some (.amb b₁ b₂ j .whole)) (hj : M.choiceOf j = none) {y : Int}
    (hy : pureVal ⟨L, A⟩ M i = some y) {sz : Nat} {blk : Block} (hb : M.blocks b₂ = some blk)
    (hal : blk.alive = true) (hob : blk.isObject = true) (hk0 : 0 < y * sz) (hks : y * sz ≤ blk.size)
    {rty : QualType} {rcat : ValueCat} {rloc : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.global sym none)) t .lvalue l) (upR pa i sz rty rcat rloc)) ty cat
      loc)) k A stk M, log))
    (h : ∀ m₀' M', m₀' = storePtrMem (m₀.commit (.amb b₁ b₂ j .whole) true) b 0 (.blk b₂ (y * sz).toNat .whole) →
      M' = storePtrMem (M.commit (.amb b₁ b₂ j .whole) true) b 0 (.blk b₂ (y * sz).toNat .whole) →
      FrB heap L m₀' A S M' → (∀ b', K b' → b' < m₀'.next) → M'.choiceOf j = some true →
      HeapFrame m₀ m₀' [b] → HeapFrame M M' [b] → (∃ cs, KeepsOn m₀ m₀' [b] cs) →
      m₀'.next = m₀.next → M'.next = M.next → PtrToAt M' b 0 b₂ (y * sz).toNat →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var (.global sym none)) t .lvalue l) (upR pa i sz rty rcat rloc)) ty cat loc))
        k A stk M, log) := by
  refine reach_vcg_assignAmbUpStatic hIK hF hres hdv hpt hacc hs hb0 hsh hq hj hy hb hal hob hk0 hks hKb hK hI
    fun hF' hK' hc hI' => h _ _ rfl rfl hF' hK' hc ?_ ?_ ?_ (by simp [commit_next]) (by simp [commit_next]) ?_ hI'
  · exact (HeapFrame.commit m₀ _).trans (heapFrame_setMem _ b 0 _)
  · exact (HeapFrame.commit M _).trans (heapFrame_setMem _ b 0 _)
  · exact ⟨[], (keepsOn_commit hf₀ _ true).trans
      (KeepsOn.setMem_left (KeepsOn.of_keeps (Keeps.refl (fresh_setMem (fresh_commit hf₀ _ true) _ _ _))))⟩
  · obtain ⟨blk', hb', hok⟩ := hs.readAt
    exact ⟨_, ptrCellAt_storePtrMem ⟨blk', by rw [PtrTo.commit_blocks]; exact hb', hok⟩ _, PtrTo.blk _ _⟩

end

/-! ### Comparisons with a committed ambiguity -/

section
variable {X : Ctx} {m : Mem}

/-- An ambiguity committed to its upper block is the pointer to that
block's start. -/
theorem litC_amb_true {b₁ b₂ : BlockId} {i : Nat} {s : PtrSub} (h : m.choiceOf i = some true) :
    litC m (.amb b₁ b₂ i s) = .blk b₂ 0 s := by
  simp [litC, h]

/-- **`p > q`, `p < q`, … with an operand a committed ambiguity**: the
comparison of the literals (`litC`) of two pointers into one live
object. -/
theorem cv_ptrRelC {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {p q : Ptr} {bk o₁ o₂ : Nat} {s₁ s₂ : PtrSub} (ho : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge)
    (ha : ptrVal X m a = some p) (hb : ptrVal X m b = some q) (hp : litC m p = .blk bk o₁ s₁)
    (hq : litC m q = .blk bk o₂ s₂) (hl : m.isLiveObject bk) :
    condVal X m (.mk (.cmp o .pointer a b fe) ty cat loc) = some (if cmpNum o (o₁ : Int) (o₂ : Int) then 1 else 0) := by
  have hne : ¬ (o = .eq ∨ o = .ne) := by rcases ho with rfl | rfl | rfl | rfl <;> simp
  simp [condVal, hne, ha, hb, hp, hq, ptrRelVal, liveObjB_iff.mpr hl, ho]

/-- **`p == q` with an operand a committed ambiguity**: where `ptrEqVal`
has no outcome for the pointers, its outcome for their literals. -/
theorem cv_ptrEqC {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {p q p₁ q₁ : Ptr} {r : Bool} (ha : ptrVal X m a = some p) (hb : ptrVal X m b = some q)
    (hn : ptrEqVal m p q = none) (hp : litC m p = p₁) (hq : litC m q = q₁) (hr : ptrEqVal m p₁ q₁ = some r) :
    condVal X m (.mk (.cmp .eq .pointer a b fe) ty cat loc) = some (if r then 1 else 0) := by
  have e : (CmpOp.eq == CmpOp.eq) = true := rfl
  cases r <;> simp [condVal, ha, hb, eqOutcome_eq, eqFall, hn, hp, hq, hr, e]

/-- **`p != q` with an operand a committed ambiguity.** -/
theorem cv_ptrNeC {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {p q p₁ q₁ : Ptr} {r : Bool} (ha : ptrVal X m a = some p) (hb : ptrVal X m b = some q)
    (hn : ptrEqVal m p q = none) (hp : litC m p = p₁) (hq : litC m q = q₁) (hr : ptrEqVal m p₁ q₁ = some r) :
    condVal X m (.mk (.cmp .ne .pointer a b fe) ty cat loc) = some (if r then 0 else 1) := by
  have e : (CmpOp.ne == CmpOp.eq) = false := rfl
  cases r <;> simp [condVal, ha, hb, eqOutcome_eq, eqFall, hn, hp, hq, hr, e]

variable {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
  {b₁ b₁' bk : BlockId} {j j' : Nat} {s₁ s₂ : PtrSub} {o₁ o₂ : Nat}

/-! The `c_val` rules: the committed operand's class `j` with its choice,
the other operand a literal into the same block, or a committed
ambiguity of the same upper block. -/

/-- `p op q`, `p` committed up to `bk`, `q` into `bk`. -/
@[c_val] theorem cv_ptrRelAmbL (ho : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge)
    (ha : ptrVal X m a = some (.amb b₁ bk j s₁)) (hc : m.choiceOf j = some true)
    (hb : ptrVal X m b = some (.blk bk o₂ s₂)) (hl : m.isLiveObject bk) :
    condVal X m (.mk (.cmp o .pointer a b fe) ty cat loc) = some (if cmpNum o 0 (o₂ : Int) then 1 else 0) :=
  cv_ptrRelC (o₁ := 0) ho ha hb (litC_amb_true hc) rfl hl

/-- `p op q`, `p` into `bk`, `q` committed up to `bk` (`EMPTYSET`'s test). -/
@[c_val] theorem cv_ptrRelAmbR (ho : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge)
    (ha : ptrVal X m a = some (.blk bk o₁ s₁)) (hb : ptrVal X m b = some (.amb b₁ bk j s₂))
    (hc : m.choiceOf j = some true) (hl : m.isLiveObject bk) :
    condVal X m (.mk (.cmp o .pointer a b fe) ty cat loc) = some (if cmpNum o (o₁ : Int) 0 then 1 else 0) :=
  cv_ptrRelC (o₂ := 0) ho ha hb rfl (litC_amb_true hc) hl

/-- `p op q`, both committed up to `bk`. -/
@[c_val] theorem cv_ptrRelAmb2 (ho : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge)
    (ha : ptrVal X m a = some (.amb b₁ bk j s₁)) (hc : m.choiceOf j = some true)
    (hb : ptrVal X m b = some (.amb b₁' bk j' s₂)) (hc' : m.choiceOf j' = some true) (hl : m.isLiveObject bk) :
    condVal X m (.mk (.cmp o .pointer a b fe) ty cat loc) = some (if cmpNum o 0 0 then 1 else 0) :=
  cv_ptrRelC (o₁ := 0) (o₂ := 0) ho ha hb (litC_amb_true hc) (litC_amb_true hc') hl

/-- `p == q`, `p` committed up to `bk`, `q` into `bk`. -/
@[c_val] theorem cv_ptrEqAmbL (ha : ptrVal X m a = some (.amb b₁ bk j s₁)) (hc : m.choiceOf j = some true)
    (hb : ptrVal X m b = some (.blk bk o₂ s₂)) (hal : m.isAlive bk) :
    condVal X m (.mk (.cmp .eq .pointer a b fe) ty cat loc) = some (if 0 = o₂ then 1 else 0) := by
  rw [cv_ptrEqC (r := (0 == o₂)) ha hb rfl (litC_amb_true hc) rfl (by simp [aliveB_iff.mpr hal])]
  cases o₂ <;> rfl

/-- `p == q`, `p` into `bk`, `q` committed up to `bk`. -/
@[c_val] theorem cv_ptrEqAmbR (ha : ptrVal X m a = some (.blk bk o₁ s₁)) (hb : ptrVal X m b = some (.amb b₁ bk j s₂))
    (hc : m.choiceOf j = some true) (hal : m.isAlive bk) :
    condVal X m (.mk (.cmp .eq .pointer a b fe) ty cat loc) = some (if o₁ = 0 then 1 else 0) := by
  rw [cv_ptrEqC (r := (o₁ == 0)) ha hb rfl rfl (litC_amb_true hc) (by simp [aliveB_iff.mpr hal])]
  cases o₁ <;> rfl

/-- `p == q`, both committed up to `bk`: equal. -/
@[c_val] theorem cv_ptrEqAmb2 (ha : ptrVal X m a = some (.amb b₁ bk j s₁)) (hc : m.choiceOf j = some true)
    (hb : ptrVal X m b = some (.amb b₁' bk j' s₂)) (hc' : m.choiceOf j' = some true) (hal : m.isAlive bk) :
    condVal X m (.mk (.cmp .eq .pointer a b fe) ty cat loc) = some 1 :=
  cv_ptrEqC (r := true) ha hb rfl (litC_amb_true hc) (litC_amb_true hc')
    (by simp [aliveB_iff.mpr hal])

/-- `p != q`, `p` committed up to `bk`, `q` into `bk`. -/
@[c_val] theorem cv_ptrNeAmbL (ha : ptrVal X m a = some (.amb b₁ bk j s₁)) (hc : m.choiceOf j = some true)
    (hb : ptrVal X m b = some (.blk bk o₂ s₂)) (hal : m.isAlive bk) :
    condVal X m (.mk (.cmp .ne .pointer a b fe) ty cat loc) = some (if 0 = o₂ then 0 else 1) := by
  rw [cv_ptrNeC (r := (0 == o₂)) ha hb rfl (litC_amb_true hc) rfl (by simp [aliveB_iff.mpr hal])]
  cases o₂ <;> rfl

/-- `p != q`, `p` into `bk`, `q` committed up to `bk`. -/
@[c_val] theorem cv_ptrNeAmbR (ha : ptrVal X m a = some (.blk bk o₁ s₁)) (hb : ptrVal X m b = some (.amb b₁ bk j s₂))
    (hc : m.choiceOf j = some true) (hal : m.isAlive bk) :
    condVal X m (.mk (.cmp .ne .pointer a b fe) ty cat loc) = some (if o₁ = 0 then 0 else 1) := by
  rw [cv_ptrNeC (r := (o₁ == 0)) ha hb rfl rfl (litC_amb_true hc) (by simp [aliveB_iff.mpr hal])]
  cases o₁ <;> rfl

/-- `p != q`, both committed up to `bk`: not unequal. -/
@[c_val] theorem cv_ptrNeAmb2 (ha : ptrVal X m a = some (.amb b₁ bk j s₁)) (hc : m.choiceOf j = some true)
    (hb : ptrVal X m b = some (.amb b₁' bk j' s₂)) (hc' : m.choiceOf j' = some true) (hal : m.isAlive bk) :
    condVal X m (.mk (.cmp .ne .pointer a b fe) ty cat loc) = some 0 :=
  cv_ptrNeC (r := true) ha hb rfl (litC_amb_true hc) (litC_amb_true hc')
    (by simp [aliveB_iff.mpr hal])

/-! Null against a committed ambiguity whose candidates are not both live
and non-null (`ambNonNullB` false, so `ptrEqVal` has no outcome): its
literal, the upper block's start, live and non-null, is unequal. -/

/-- `p == NULL`. -/
@[c_val] theorem cv_ptrEqNullAmbL (ha : ptrVal X m a = some (.amb b₁ bk j s₁)) (hc : m.choiceOf j = some true)
    (hb : ptrVal X m b = some (.addr 0)) (hn : ambNonNullB m b₁ bk = false) (hal : m.isAlive bk)
    (hnn : nonNullB m bk 0 = true) :
    condVal X m (.mk (.cmp .eq .pointer a b fe) ty cat loc) = some 0 :=
  cv_ptrEqC (r := false) ha hb (by simp [ptrEqVal, hn]) (litC_amb_true hc) rfl
    (by simp [ptrEqVal, aliveB_iff.mpr hal, hnn])

/-- `NULL == p`. -/
@[c_val] theorem cv_ptrEqNullAmbR (ha : ptrVal X m a = some (.addr 0)) (hb : ptrVal X m b = some (.amb b₁ bk j s₂))
    (hc : m.choiceOf j = some true) (hn : ambNonNullB m b₁ bk = false) (hal : m.isAlive bk)
    (hnn : nonNullB m bk 0 = true) :
    condVal X m (.mk (.cmp .eq .pointer a b fe) ty cat loc) = some 0 :=
  cv_ptrEqC (r := false) ha hb (by simp [ptrEqVal, hn]) rfl (litC_amb_true hc)
    (by simp [ptrEqVal, aliveB_iff.mpr hal, hnn])

/-- `p != NULL`. -/
@[c_val] theorem cv_ptrNeNullAmbL (ha : ptrVal X m a = some (.amb b₁ bk j s₁)) (hc : m.choiceOf j = some true)
    (hb : ptrVal X m b = some (.addr 0)) (hn : ambNonNullB m b₁ bk = false) (hal : m.isAlive bk)
    (hnn : nonNullB m bk 0 = true) :
    condVal X m (.mk (.cmp .ne .pointer a b fe) ty cat loc) = some 1 :=
  cv_ptrNeC (r := false) ha hb (by simp [ptrEqVal, hn]) (litC_amb_true hc) rfl
    (by simp [ptrEqVal, aliveB_iff.mpr hal, hnn])

/-- `NULL != p`. -/
@[c_val] theorem cv_ptrNeNullAmbR (ha : ptrVal X m a = some (.addr 0)) (hb : ptrVal X m b = some (.amb b₁ bk j s₂))
    (hc : m.choiceOf j = some true) (hn : ambNonNullB m b₁ bk = false) (hal : m.isAlive bk)
    (hnn : nonNullB m bk 0 = true) :
    condVal X m (.mk (.cmp .ne .pointer a b fe) ty cat loc) = some 1 :=
  cv_ptrNeC (r := false) ha hb (by simp [ptrEqVal, hn]) rfl (litC_amb_true hc)
    (by simp [ptrEqVal, aliveB_iff.mpr hal, hnn])

end

/-- `c_side`: the literal of an ambiguity whose class a hypothesis commits
up (`hlit` of `reach_vcg_ptrCompoundStmt` and `…Static`). -/
macro_rules | `(tactic| c_side_ext) => `(tactic| exact litC_amb_true (by assumption))

attribute [c_stmt] reach_vcg_assignAmbUp reach_vcg_assignAmbUpStatic

end VerifiedCC.Logic.VCG
