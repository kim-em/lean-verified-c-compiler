/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.IncLAmbZero
import TrackerTheorems.VCG.HeapSim

/-!
# `p += n` with `p` holding an uncommitted ambiguity

`p += n` (densenauty's `gi += m`, naugraph.c:664) for a non-volatile pointer variable `p`
(`sub = false`; `n` pure, `pureVal`) whose cell holds
an uncommitted ambiguous `malloc` result `.amb b₁ b₂ j s` (`AmbUp.lean`), `n`'s value `y`
scaled by the element size `sz` a positive offset, up to and including one past the end, of
the live object `b₂`. `Red.ptrCompound` reads the cell, moves the pointer up (`Mem.PtrAdd`
of its `norm`, `ptrAdd_ambUp_inv`), commits the class to `b₂` (`Mem.commitAdd`) and stores
`.blk b₂ (y * sz) s` in the committed memory, in one step. `addPtr` refuses the ambiguity,
so `PCpd` (`PtrCompound.lean`) does not hold; `PCU` replaces its `add` with the
ambiguity's facts (`AddUp`'s). The forms (`PCUF`) are `PCS`'s: the pending store in the
memory after the commit, then the value with the store made, in `storePtrMem` of it. The proofs follow `PtrCompound.lean`'s.

* `PCU`, `PCUF`, `PCU.forms`: the evaluation.
* `reach_ptrCompoundAmbUpStmt`, `reach_nullForIncPtrCompoundAmbUp`: the statement `p += n;`
  and the `for` step `++i, p += n`.
* `reach_vcg_ptrCompoundAmbUp`, `reach_vcg_nullForIncPtrCompoundAmbUp`: over the frame, for
  a pointer slot `p`, the commit made at both its ends (`FrB.commit`), every block below
  `M.next` other than the destination slots' as in the committed memory (`KeptOut`: by
  `keptOut_setMem` for the statement; for the `for` step, `keptOut_commit` carries the integer
  store's through the commit), with the class committed to `b₂`.
* `HInv.choice_cases`: a class uncommitted in the first memory of a run related by `HInv` in
  the heap-expression simulation (`HeapSim.lean`) is uncommitted or committed to its upper
  block; a proof splits on the two,
  the first by these rules, the second by the committed ones (`litC`).
* `reach_vcg_nullForIncPtrCompoundTo`: the `for` step `++i, p += n` for any pointer in `p`
  whose move (`addPtr`) is a block pointer, at the same entry memory.
* `reach_vcg_nullForIncPtrCompoundAmb`: the `for` step through an ambiguity uncommitted or
  committed to `b₂`, both cases in one, the continuation's frame at `m₀.commit … true` in both.
* `reach_vcg_nullForIncPtrCompoundLit`: the `for` step for a pointer whose literal is a block
  pointer (`litC`; updatecan's `++i, ph += M`, naugraph.c:155, after pass 1 committed `ph`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- `stepRest` agreeing is kept by a commit on both sides (`Mem.commit` reads only the choice
and representative maps, which `stepRest` keeps). -/
theorem stepRest_commit {m m' : Mem} (h : stepRest m' = stepRest m) (q : Ptr) (c : Bool) :
    stepRest (m'.commit q c) = stepRest (m.commit q c) := by
  have hc : (stepRest m').ambChoice = (stepRest m).ambChoice := by rw [h]
  have hr : (stepRest m').ambRep = (stepRest m).ambRep := by rw [h]
  simp only [stepRest] at hc hr
  have key : ∀ F R, stepRest { m' with ambChoice := F, ambRep := R } =
      stepRest { m with ambChoice := F, ambRep := R } := fun F R =>
    congrArg (fun x : Mem => { x with ambChoice := F, ambRep := R }) h
  unfold Mem.commit
  cases q with
  | amb b₁ b₂ i s =>
    simp only [Mem.choiceOf, hc, hr]
    by_cases hn : m.ambChoice (m.ambRep i) = none
    · simp only [hn, ite_true]; exact key _ _
    · simp only [hn, ite_false]; exact h
  | _ => exact h

/-- **`KeptOut` is kept by the same commit on both sides.** -/
theorem keptOut_commit {X : List BlockId} {m m' : Mem} (h : KeptOut X m m') (q : Ptr) (c : Bool) :
    KeptOut X (m.commit q c) (m'.commit q c) :=
  ⟨fun b hb hx => by
    rw [PtrTo.commit_blocks, PtrTo.commit_blocks]
    exact h.blocks b (by simpa [commit_next] using hb) hx, stepRest_commit h.rest q c⟩

/-- **A class uncommitted in the first memory of a run related by `HInv`** (the heap-expression
simulation) is uncommitted, or committed to its upper block (`HeapFrame.choice`). -/
theorem HInv.choice_cases {m₀ m : Mem} {E : List HCell} (h : HInv m₀ E m) {j : Nat}
    (hj : m₀.choiceOf j = none) : m.choiceOf j = none ∨ m.choiceOf j = some true := by
  rcases h.frame.choice j with e | ⟨-, e⟩
  · exact .inl (e.trans hj)
  · exact .inr e

/-- **`lhs += rhs` on a pointer variable holding an uncommitted ambiguity moved up**
(module documentation). -/
structure PCU (X : Ctx) (m : Mem) (lhs rhs : Ast.Expr) (sub : Bool) (sz : Nat) (b al : Nat) (q : Ptr) (y : Int)
    (q' : Ptr) : Prop where
  var : ∃ rr t l, lhs = .mk (.var rr) t .lvalue l ∧ refBlock X rr = some b ∧ declVol X rr = false ∧
    t.quals.volatile = false ∧ accessOf X.L.target (X.L.enums X.act.unit) t = some (.ptr, al)
  cell : ptrCellAt m b 0 al = some q
  slot : SlotAt m b 0 8 al
  val : pureVal X m rhs = some y
  nsub : sub = false
  amb : ∃ b₁ b₂ j s blk, q = .amb b₁ b₂ j s ∧ m.choiceOf j = none ∧ m.blocks b₂ = some blk ∧ blk.alive = true ∧
    blk.isObject = true ∧ 0 < y * sz ∧ y * sz ≤ blk.size ∧ q' = .blk b₂ (y * sz).toNat s

/-- The forms of the evaluation, storing `w` into cell `b`. -/
inductive PCUF (X : Ctx) (m m₁ : Mem) (lhs rhs : Ast.Expr) (sz : Nat) (sub : Bool) (ty : QualType) (cat : ValueCat)
    (loc : SrcPos) (b : Nat) (w : Ptr) : RExpr → Mem → Prop
  | src : PCUF X m m₁ lhs rhs sz sub ty cat loc b w (.src (.mk (.ptrCompoundAssign lhs rhs sz sub) ty cat loc)) m
  | node {kl kr} : PE X m lhs kl → PE X m rhs kr →
      PCUF X m m₁ lhs rhs sz sub ty cat loc b w (.op (.ptrCompoundAssign lhs rhs sz sub) ty [kl, kr]) m
  | held {kr blk} : PE X m rhs kr → m.blocks b = some blk →
      PCUF X m m₁ lhs rhs sz sub ty cat loc b w (.op (.ptrCompoundAssign lhs rhs sz sub) ty
        [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 8)) []]) m
  | pend {fp} : PCUF X m m₁ lhs rhs sz sub ty cat loc b w (.pend (ptrIncPend b w) (.val (.ptr w) fp)) m₁
  | done {fp} : PCUF X m m₁ lhs rhs sz sub ty cat loc b w (.val (.ptr w) fp) (storePtrMem m₁ b 0 w)

section
variable {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {sub : Bool} {sz b al : Nat} {q : Ptr} {y : Int} {q' : Ptr}

theorem PCU.lhs_PE (h : PCU X m lhs rhs sub sz b al q y q') : PE X m lhs (.loc (.blk b 0 .whole) []) := by
  obtain ⟨rr, t, l, rfl, hb, -⟩ := h.var
  exact .loc hb

/-- **The step of the node with its operands evaluated that makes a
value**: the read, the arithmetic and the store. -/
theorem PCU.red_val (h : PCU X m lhs rhs sub sz b al q y q') {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : PE X m rhs kr) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.ptrCompoundAssign lhs rhs sz sub) ty [kl, kr]) m (.val v' fp') m') :
    v' = .ptr q' ∧ m' = storePtrMem (m.commit q true) b 0 q' ∧ fp'.getLast? = some (ptrIncTouch lhs b) := by
  have hv := h.val
  have hsl := h.slot
  have hcl := h.cell
  obtain ⟨rr, t, l, rfl, hb, hdv, htv, ha⟩ := h.var
  obtain rfl := h.nsub
  obtain ⟨b₁, b₂, j, s, blk, rfl, hj, hb₂, hal, hob, hk, hks, rfl⟩ := h.amb
  cases hred
  case ptrCompound =>
    have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) (Expr.mk _ t _ _).ty = some _›
    have hload := ‹m.LoadV _ _ _ _ _ _ _›
    have hpa := ‹Mem.PtrAdd _ _ _ _›
    have hst := ‹Mem.Store _ _ _ _ _ _ _ _›
    simp only [Ast.Expr.ty] at hacc
    rw [ha] at hacc; cases hacc
    obtain ⟨b'', hb'', hkk⟩ := hl.var_done (by simp [RExpr.done])
    rw [hb] at hb''; cases hb''; cases hkk
    obtain ⟨y', f₂, hy', -, hkr⟩ := hr.done_val (by simp [RExpr.done]) (by simp [hv])
    cases hkr
    rw [hv] at hy'; cases hy'
    obtain ⟨rfl, rfl, rfl, hx⟩ := loadV_ptrCellAt_inv (.inl rfl) hcl hload
    cases hx
    simp only [Bool.false_eq_true, ↓reduceIte] at hpa hst
    obtain rfl := ptrAdd_ambUp_inv hj hb₂ hal hk hpa
    rw [Mem.commitAdd, ite_eq_right (show y * (sz : Int) ≠ 0 by omega),
      show decide ((0 : Int) < y * sz) = true from decide_eq_true hk] at hst
    obtain ⟨-, -, rfl⟩ := store_ptrCell_inv (slotAt_commit.mpr hsl) hst
    refine ⟨rfl, rfl, ?_⟩
    simp [ptrIncTouch, MemberRepr, memberPath, touchKindAt, rootedLv, touchKind, isPartLv, lvThrough, Chunk.isCplx]
  all_goals first
    | (simp [Ast.Expr.ty, htv] at *; done)
    | (cases hl; done)

/-- The node with its operands evaluated has a step, in any memory of the
same shapes, the same choice and representative maps, where the cell is a slot. -/
theorem PCU.red_exists (h : PCU X m lhs rhs sub sz b al q y q') {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : PE X m rhs kr) (hdl : kl.done.isSome) (hdr : kr.done.isSome) {m₁ : Mem}
    (hsh : ∀ b', ShapeLE m₁ m b') (hch : m₁.ambChoice = m.ambChoice ∧ m₁.ambRep = m.ambRep)
    (hs : SlotAt m₁ b 0 8 al) :
    ∃ v fp m', Red X (.op (.ptrCompoundAssign lhs rhs sz sub) ty [kl, kr]) m₁ (.val v fp) m' := by
  have hv := h.val
  have hc : ptrCellAt m₁ b 0 al = some q := ptrCellAt_le (hsh b) h.cell
  obtain ⟨rr, t, l, rfl, hb, hdv, htv, ha⟩ := h.var
  obtain rfl := h.nsub
  obtain ⟨b₁, b₂, j, s, blk, rfl, hj, hb₂, hal, hob, hk, hks, rfl⟩ := h.amb
  have hj₁ : m₁.choiceOf j = none := by simp only [Mem.choiceOf, hch.1, hch.2]; exact hj
  obtain ⟨blk₁, h₁, hal₁, hob₁, hks₁⟩ : ∃ blk₁, m₁.blocks b₂ = some blk₁ ∧ blk₁.alive = true ∧
      blk₁.isObject = true ∧ y * sz ≤ blk₁.size := by
    rcases (hsh b₂).core with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, e1, -, e3, e4, -, -⟩
    · rw [hb₂] at h₂; cases h₂
    · rw [hb₂] at h₂; cases h₂
      exact ⟨blk₁, h₁, by rw [e3]; exact hal, by simpa [Block.isObject, e4] using hob, by rw [e1]; exact hks⟩
  obtain ⟨b', hb', rfl⟩ := hl.var_done hdl
  rw [hb] at hb'; cases hb'
  obtain ⟨y', f₂, hy', hf, rfl⟩ := hr.done_val hdr (by simp [hv])
  rw [hv] at hy'; cases hy'
  have hpa := ptrAdd_ambUp_exists (b₁ := b₁) (s := s) hj₁ h₁ hal₁ hob₁ hk hks₁
  have hca : Mem.commitAdd m₁ (.amb b₁ b₂ j s) (y * sz) = m₁.commit (.amb b₁ b₂ j s) true := by
    simp [Mem.commitAdd, show y * (sz : Int) ≠ 0 by omega, show (0 : Int) < y * sz from hk]
  have hrd : Reads [(⟨false, b, 0, 8, false, false, MemberRepr m₁ b 0 (.mk (.var rr) t .lvalue l),
      touchKindAt m₁ b 0 .ptr (.mk (.var rr) t .lvalue l)⟩ : Touch)] := by
    intro t ht; simp at ht; subst ht; rfl
  have hrf : Reads (f₂.filter (·.byCall = false)) := fun t ht => hf t (List.mem_filter.mp ht).1
  exact ⟨_, _, _, .ptrCompound (by simpa [Ast.Expr.ty] using htv) (by simpa [Ast.Expr.ty] using ha)
    ⟨noConflict_reads (by simp [reads_nil, hf]), conflict_reads hrd hrf⟩ (loadV_ptrCellAt (.inl rfl) hc)
    (by simpa using hpa) (by simpa [hca] using store_ptrCell (slotAt_commit.mpr hs) _) (not_writeClash_reads (by simpa using hf) _)⟩

/-- The node with its read held has a step, in any memory of the same
shapes, the same choice and representative maps, where the cell is a slot. -/
theorem PCU.red_exists_held (h : PCU X m lhs rhs sub sz b al q y q') {ty : QualType} {kr : RExpr}
    (hr : PE X m rhs kr) (hdr : kr.done.isSome) {blk : Block} (hb : m.blocks b = some blk) {m₁ : Mem}
    (hsh : ∀ b', ShapeLE m₁ m b') (hch : m₁.ambChoice = m.ambChoice ∧ m₁.ambRep = m.ambRep)
    (hs : SlotAt m₁ b 0 8 al) :
    ∃ r' m', Red X (.op (.ptrCompoundAssign lhs rhs sz sub) ty
      [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 8)) []]) m₁ r' m' := by
  obtain ⟨blk₁, hb₁, hok, hwr⟩ := hs
  obtain ⟨y', f₂, -, -, rfl⟩ := hr.done_val hdr (by simp [h.val])
  have hg : Mem.getBytes blk 0 8 = Mem.getBytes blk₁ 0 8 := by
    rcases (hsh b).core with ⟨h₁, -⟩ | ⟨b₁, b₀, h₁, h₂, -, -, -, -, e, -⟩
    · rw [hb₁] at h₁; cases h₁
    · rw [hb₁] at h₁; cases h₁; rw [hb] at h₂; cases h₂; simp [Mem.getBytes, e]
  obtain ⟨rr, t, l, rfl, -, hdv, htv, ha⟩ := h.var
  obtain ⟨v, fp, m', hred⟩ := h.red_exists (ty := ty) h.lhs_PE hr (by simp [RExpr.done]) (by simp [RExpr.done]) hsh hch ⟨blk₁, hb₁, hok, hwr⟩
  refine ⟨_, m', Red.compoundHeld (l := Ast.Expr.mk (.var rr) t .lvalue l) (p := .blk b 0 .whole) (off := 0)
    (v := v) (fp := fp) rfl
    (by simpa [Ast.Expr.ty] using ha) (by simpa [Mem.norm, Chunk.size] using resolve_slot hb₁ hok) hb₁ ?_⟩
  rw [hg, update_setBytes_getBytes hb₁]; exact hred

/-- The step of the node with its read held that makes a value. -/
theorem PCU.red_val_held (h : PCU X m lhs rhs sub sz b al q y q') {ty : QualType} {kr : RExpr}
    (hr : PE X m rhs kr) {blk : Block} (hb : m.blocks b = some blk) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.ptrCompoundAssign lhs rhs sz sub) ty
      [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 8)) []]) m (.val v' fp') m') :
    v' = .ptr q' ∧ m' = storePtrMem (m.commit q true) b 0 q' ∧ fp'.getLast? = some (ptrIncTouch lhs b) := by
  obtain ⟨rr, t, l, rfl, -, hdv, htv, ha⟩ := h.var
  cases hred with
  | compoundHeld hl' ha' hres hb' hin =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    obtain ⟨rfl, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    rw [hb] at hb'; cases hb'
    rw [update_setBytes_getBytes hb] at hin
    exact h.red_val h.lhs_PE hr hin

/-- The pending store and memory of a deferred store of the node. -/
theorem PCU.defer_of (h : PCU X m lhs rhs sub sz b al q y q') {fp : Footprint} {blk₁ blk₂ : Block}
    (hb₁ : m.blocks (ptrIncTouch lhs b).blk = some blk₁)
    (hb₂ : (storePtrMem (m.commit q true) b 0 q').blocks (ptrIncTouch lhs b).blk = some blk₂) :
    ∃ fp', RExpr.pend ⟨(ptrIncTouch lhs b).blk, (ptrIncTouch lhs b).off,
        Mem.getBytes blk₂ (ptrIncTouch lhs b).off (ptrIncTouch lhs b).size, true⟩ (.val (.ptr q') fp) =
        .pend (ptrIncPend b q') (.val (.ptr q') fp') ∧
      (storePtrMem (m.commit q true) b 0 q').update (ptrIncTouch lhs b).blk (Mem.setBytes blk₂ (ptrIncTouch lhs b).off
        (Mem.getBytes blk₁ (ptrIncTouch lhs b).off (ptrIncTouch lhs b).size)) = m.commit q true := by
  obtain ⟨blk, hb, -, -⟩ := h.slot
  have hb' : (m.commit q true).blocks b = some blk := by rw [PtrTo.commit_blocks]; exact hb
  simp only [ptrIncTouch] at hb₁ hb₂ ⊢
  rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
  rw [setMem_blocks_self hb'] at hb₂
  have hbe := Option.some.inj hb₂; subst hbe
  have := getBytes_setBytes_at blk 0 (ptrFrags q')
  rw [ptrFrags_length] at this
  exact ⟨fp, by simp [ptrIncPend, this], setMem_revert hb' (ptrFrags_length _)⟩

/-- **The steps of the node**: the store, made or deferred, or the read
made early and held. -/
theorem PCU.red_node (h : PCU X m lhs rhs sub sz b al q y q') {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : PE X m rhs kr) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.ptrCompoundAssign lhs rhs sz sub) ty [kl, kr]) m r' m') :
    (∃ fp, r' = .val (.ptr q') fp ∧ m' = storePtrMem (m.commit q true) b 0 q') ∨
      (∃ fp, r' = .pend (ptrIncPend b q') (.val (.ptr q') fp) ∧ m' = m.commit q true) ∨
      (∃ blk, m.blocks b = some blk ∧
        r' = .op (.ptrCompoundAssign lhs rhs sz sub) ty [.loc (.blk b 0 .whole) [], kr,
          .val (.agg (Mem.getBytes blk 0 8)) []] ∧ m' = m) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := h.red_val hl hr hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl'⟩ := h.red_val hl hr hin
      rw [hl'] at hlast; cases hlast
      obtain ⟨fp', e1, e2⟩ := h.defer_of (fp := fp₀) hb₁ hb₂
      exact .inr (.inl ⟨fp', by simpa [rmwNode] using e1, e2⟩)
    | pendLift _ hk => exact absurd hk (fun hk => getElem_pair_pend hl hr hk)
  | .op _ _ _, hred =>
    cases hred
    case compoundRead =>
      have hl₀ := ‹compoundLhs _ = some _›
      have hacc := ‹accessOf _ _ _ = some _›
      have hload := ‹m.LoadV _ _ _ _ _ _ _›
      have hblk := ‹m.blocks _ = some _›
      have hheld := ‹heldBytes _ _ = some _›
      obtain ⟨rr, t, l, rfl, hb, hdv, htv, ha⟩ := h.var
      simp only [compoundLhs, Option.some.injEq] at hl₀
      subst hl₀
      obtain ⟨b'', hb'', hkk⟩ := hl.var_done (by simp [RExpr.done])
      rw [hb] at hb''; cases hb''; cases hkk
      simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at hacc
      obtain ⟨rfl, rfl⟩ := hacc
      obtain ⟨rfl, rfl, -, -⟩ := loadV_ptrCellAt_inv (.inl rfl) h.cell hload
      simp only [heldBytes, Chunk.size, Option.map_eq_some_iff] at hheld
      obtain ⟨-, -, rfl⟩ := hheld
      exact .inr (.inr ⟨_, hblk, rfl, rfl⟩)
    all_goals first
      | (cases hl; done)
      | (simp [vmStride] at *; done)
      | skip
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- **The steps of the node with its read held**: the store, made or
deferred. -/
theorem PCU.red_held (h : PCU X m lhs rhs sub sz b al q y q') {ty : QualType} {kr : RExpr}
    (hr : PE X m rhs kr) {blk : Block} (hb : m.blocks b = some blk) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.ptrCompoundAssign lhs rhs sz sub) ty
      [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 8)) []]) m r' m') :
    (∃ fp, r' = .val (.ptr q') fp ∧ m' = storePtrMem (m.commit q true) b 0 q') ∨
      (∃ fp, r' = .pend (ptrIncPend b q') (.val (.ptr q') fp) ∧ m' = m.commit q true) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := h.red_val_held hr hb hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl'⟩ := h.red_val_held hr hb hin
      rw [hl'] at hlast; cases hlast
      obtain ⟨fp', e1, e2⟩ := h.defer_of (fp := fp₀) hb₁ hb₂
      exact .inr ⟨fp', by simpa [rmwNode] using e1, e2⟩
    | pendLift _ hk => exact (getElem_triple_pend hr hk).elim
  | .op _ _ _, hred =>
    cases hred
    case compoundDrop => exact (hr.not_callReadyIn ‹_›).elim
    all_goals first
      | (simp [compoundLhs, vmStride] at *; done)
      | skip
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- **The node is not undefined.** -/
theorem PCU.not_redUB (h : PCU X m lhs rhs sub sz b al q y q') {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : PE X m rhs kr) :
    ¬ RedUB X (.op (.ptrCompoundAssign lhs rhs sz sub) ty [kl, kr]) m := by
  have hcell := h.cell
  have hslot := h.slot
  obtain ⟨rr, t, l, rfl, hb, hdv, htv, ha⟩ := h.var
  intro hu
  cases hu with
  | placed hrm hs hn =>
    obtain ⟨v, fp, m', hred⟩ := h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp))
      (shapeLE_revealMore hrm) (choice_revealMore hrm) (slotAt_revealMore hrm hslot)
    exact hn ⟨_, _, hred⟩
  | picked hrm hrc hpk =>
    obtain ⟨t', p, c', al', hrt, ha', -, hsz, hres⟩ := hrc
    rcases hl.var_cases with rfl | ⟨b'', hb'', rfl⟩
    · simp [readTarget] at hrt
    rw [hb] at hb''; cases hb''
    cases kr <;> simp only [readTarget, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hrt
    obtain ⟨rfl, rfl⟩ := hrt
    simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    subst hbe
    have hc := hcell
    replace hc := ptrCellAt_revealMore hrm hc
    obtain ⟨blk, hblk, -, hw⟩ := ptrCellAt_some hc
    cases hpk with
    | mk hb₀ _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      rw [hblk] at hb₀; cases hb₀
      exact wholePtr_getBytes_ne_undef hw (i := i) (by simp only [Chunk.size] at hsz; omega) (by simpa using hu)
  | volObj hacc htv' hen hva hres hb₁ hvt hs =>
    rcases hl.var_cases with rfl | ⟨b', hb', rfl⟩
    · simp [accessed] at hacc
    rw [hb] at hb'; cases hb'
    cases kr <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    subst hbe
    obtain ⟨blk, hbk, hok, -⟩ := hslot
    rw [hbk] at hb₁; cases hb₁
    exact not_volTouch (by simpa using namedObj_var hdv) hok.2.2.2.2.2.2.2 hvt
  | nullptrAccess hn =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [NullptrRedex] at hn
  | bitField _ hbf => cases hbf <;> cases hl
  | volBitField hba => rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [bfAccessed] at hba
  | earlyRead hl' hvol hacc hsl hdn hok hrm hno =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    obtain ⟨b', hb', hkk⟩ := hl.var_done (by simp [RExpr.done])
    rw [hb] at hb'; cases hb'; cases hkk
    simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    exact hno ⟨_, _, _, _, load_ptrCellAt (.inl rfl) (ptrCellAt_revealMore hrm hcell)⟩
  | earlyVolObj hl' hvol hacc hsl hdn hok hload hblk hheld hvt =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    obtain ⟨b', hb', hkk⟩ := hl.var_done (by simp [RExpr.done])
    rw [hb] at hb'; cases hb'; cases hkk
    have hpt : t.ty ≠ .nullptr := by
      intro he; simp [accessOf, chunkOf, he] at ha
    simp only [volAccessOf, Ast.Expr.ty] at hacc
    rw [ha] at hacc; cases hacc
    obtain ⟨rfl, rfl, -, -⟩ := load_ptrCellAt_inv (.inl rfl) hcell hload
    obtain ⟨blk', hbk, hok', -⟩ := hslot
    rw [hbk] at hblk; cases hblk
    exact not_volTouch (by simpa using namedObj_var hdv) hok'.2.2.2.2.2.2.2 hvt
  | volAgg hacc _ _ htc =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩
    · simp [accessed] at hacc
    cases kr <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    simp [Ast.Expr.ty, accessOf] at htc ha
    revert ha htc; cases t.ty <;> simp [chunkOf]
  | volVa hva => rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [vaAccessed] at hva

/-- **The node with its read held is not undefined.** -/
theorem PCU.not_redUB_held (h : PCU X m lhs rhs sub sz b al q y q') {ty : QualType} {kr : RExpr}
    (hr : PE X m rhs kr) {blk : Block} (hb : m.blocks b = some blk) :
    ¬ RedUB X (.op (.ptrCompoundAssign lhs rhs sz sub) ty
      [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 8)) []]) m := by
  intro hu
  cases hu with
  | placed hrm hs hn =>
    exact hn (h.red_exists_held hr (hs.1 _ (by simp)) hb (shapeLE_revealMore hrm) (choice_revealMore hrm) (slotAt_revealMore hrm h.slot))
  | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
  | volObj hacc => simp [accessed] at hacc
  | nullptrAccess hn => simp [NullptrRedex] at hn
  | bitField _ hbf => cases hbf
  | volBitField hba => simp [bfAccessed] at hba
  | volAgg hacc => simp [accessed] at hacc
  | volVa hva => simp [vaAccessed] at hva
  | held hl' ha' hres hb' hu' =>
    obtain ⟨rr, t, l, rfl, -, hdv, htv, ha⟩ := h.var
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    obtain ⟨rfl, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    rw [hb] at hb'; cases hb'
    rw [update_setBytes_getBytes hb] at hu'
    exact h.not_redUB h.lhs_PE hr hu'

end

/-! ### The forms -/

section
variable {L : Linked} {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {sub : Bool} {sz b al : Nat} {q : Ptr} {y : Int}
  {q' : Ptr}

theorem PCU.inert_node (h : PCU ⟨L, a⟩ m lhs rhs sub sz b al q y q') {ty : QualType} {kl kr : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) (hr : PE ⟨L, a⟩ m rhs kr) :
    Inert L a m (.op (.ptrCompoundAssign lhs rhs sz sub) ty [kl, kr]) := by
  obtain ⟨rr, t, l, rfl, hb, hdv, htv, ha⟩ := h.var
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by
      rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h <;> simp_all [Ast.Expr.ty]
    notVolRMWRedex := by
      rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [VolRMWRedex, Ast.Expr.ty, htv]
    notUB := h.not_redUB hl hr
    slice := fun hs => by
      obtain ⟨_, _, _, hred⟩ := h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp)) (fun _ => .refl _ _) ⟨rfl, rfl⟩ h.slot
      exact ⟨_, _, hred⟩ }

theorem PCU.inert_held (h : PCU ⟨L, a⟩ m lhs rhs sub sz b al q y q') {ty : QualType} {kr : RExpr}
    (hr : PE ⟨L, a⟩ m rhs kr) {blk : Block} (hb : m.blocks b = some blk) :
    Inert L a m (.op (.ptrCompoundAssign lhs rhs sz sub) ty
      [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 8)) []]) where
  notBuiltin := rfl
  notCall := by intros; simp
  notVol := by intro _ _ _ _ hv; cases hv
  notVolRedex := by simp [VolRedex]
  notAtomic := by intro _ _ _ _ _ h; cases h
  notAtomicVol := by intro _ _ _ _ _ h; cases h
  notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
  notAtomicUBSome := by intro _ _ h; cases h
  notAgg := by
    intro _ _ _ he hagg
    cases he
    simp [AggNodeIn] at hagg
  notStmtExpr := by intros; simp
  notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
  notVolRMWRedex := by simp [VolRMWRedex]
  notUB := h.not_redUB_held hr hb
  slice := fun hs => h.red_exists_held hr (hs.1 _ (by simp)) hb (fun _ => .refl _ _) ⟨rfl, rfl⟩ h.slot

/-- **The forms of `p += n` with `p` an uncommitted ambiguity** (`PCUF`). -/
theorem PCU.forms (ha : PCU ⟨L, a⟩ m lhs rhs sub sz b al q y q') {ty : QualType} {cat : ValueCat} {loc : SrcPos} :
    Forms L a (PCUF ⟨L, a⟩ m (m.commit q true) lhs rhs sz sub ty cat loc b q') (cpdW lhs rhs) where
  nc := by
    intro e M h hd
    cases h with
    | src => exact not_exprConflict_src
    | node hl hr => exact not_exprConflict_pair hl hr
    | held hr => exact not_exprConflict_held hr
    | pend => exact not_exprConflict_pend
    | done => simp [RExpr.done] at hd
  inert := by
    intro e M h hd r₀ x' r' hp
    cases h with
    | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
    | node hl hr =>
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact ha.inert_node hl hr
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hr; exact he₀.inert
    | held hr hb =>
      rcases plug_triple hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact ha.inert_held hr hb
      · obtain ⟨rfl, -⟩ := plug_loc hp'; exact ha.lhs_PE.inert
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hr; exact he₀.inert
      · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    | pend =>
      cases hp with
      | here => exact inert_ptrPend (slotAt_commit.mpr ha.slot)
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    | done => simp [RExpr.done] at hd
  inertRet := by
    intro e M h hd r₀ x' r' hp
    cases h with
    | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
    | node hl hr =>
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact ha.inert_node hl hr
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hr; exact he₀.inert
    | held hr hb =>
      rcases plugRet_triple hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact ha.inert_held hr hb
      · obtain ⟨rfl, -⟩ := plugRet_loc hp'; exact ha.lhs_PE.inert
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hr; exact he₀.inert
      · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    | pend =>
      cases hp with
      | here => exact inert_ptrPend (slotAt_commit.mpr ha.slot)
      | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    | done => simp [RExpr.done] at hd
  step := by
    intro e M h hd r₀ x' r' M' hp hred
    cases h with
    | src =>
      obtain ⟨rfl, rfl⟩ := plug_src hp
      have hl : Good ⟨L, a⟩ m lhs := by
        obtain ⟨rr, t, l, rfl, hb, -⟩ := ha.var
        exact .inr (.inl ⟨rr, t, l, rfl, by simp [hb]⟩)
      have hr : Good ⟨L, a⟩ m rhs := .inl (by simp [ha.val])
      cases hred with
      | unfold hk =>
        simp [kidsOf] at hk; subst hk
        exact ⟨.node (.src hl) (.src hr), by simp [cpdW, W]⟩
      | vmUnfold hk => simp [vmKids] at hk
    | @node kl kr hl hr =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
      · rcases ha.red_node hl hr hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩ | ⟨blk, hb, rfl, rfl⟩
        · exact ⟨.done, by simp [cpdW]⟩
        · exact ⟨.pend, by simp [cpdW]⟩
        · exact ⟨.held hr hb, by simp [cpdW]; omega⟩
      · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hl
        obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
        have := plug_W hp' hw
        exact ⟨.node (back hx) hr, by simp [cpdW]; omega⟩
      · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hr
        obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
        have := plug_W hp' hw
        exact ⟨.node hl (back hx), by simp [cpdW]; omega⟩
    | @held kr blk hr hb =>
      rcases plug_triple hp with ⟨rfl, rfl⟩ | ⟨_, hp', rfl⟩ | ⟨kr', hp', rfl⟩ | ⟨_, hp', rfl⟩
      · rcases ha.red_held hr hb hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
        · exact ⟨.done, by simp [cpdW]⟩
        · exact ⟨.pend, by simp [cpdW]⟩
      · obtain ⟨rfl, -⟩ := plug_loc hp'; cases hred
      · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hr
        obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
        have := plug_W hp' hw
        exact ⟨.held (back hx) hb, by simp [cpdW]; omega⟩
      · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
    | pend =>
      cases hp with
      | here =>
        obtain ⟨rfl, rfl⟩ := red_ptrPend (slotAt_commit.mpr ha.slot) hred
        exact ⟨.done, by simp [cpdW]⟩
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
    | done => simp [RExpr.done] at hd
  ex := by
    intro e M h hd
    cases h with
    | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
    | @node kl kr hl hr =>
      cases hdl : kl.done with
      | none =>
        obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
        exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, he₀.not_builtin⟩
      | some _ =>
        cases hdr : kr.done with
        | none =>
          obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hr hdr
          exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, he₀.not_builtin⟩
        | some _ =>
          obtain ⟨_, _, _, hred⟩ := ha.red_exists (ty := ty) hl hr (by simp [hdl]) (by simp [hdr]) (fun _ => .refl _ _) ⟨rfl, rfl⟩
            ha.slot
          exact ⟨_, _, _, _, .here, hred, rfl⟩
    | @held kr blk hr hb =>
      cases hdr : kr.done with
      | none =>
        obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hr hdr
        exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, he₀.not_builtin⟩
      | some _ =>
        obtain ⟨_, _, hred⟩ := ha.red_exists_held (ty := ty) hr (by simp [hdr]) hb (fun _ => .refl _ _) ⟨rfl, rfl⟩ ha.slot
        exact ⟨_, _, _, _, .here, hred, rfl⟩
    | pend =>
      obtain ⟨blk, hb, hok, -⟩ := (slotAt_commit (q := q) (c := true)).mpr ha.slot
      exact ⟨_, _, _, _, .here, .pendFire (by simpa [ptrIncPend] using hb) hok.2.1, rfl⟩
    | done => simp [RExpr.done] at hd

/-- The done forms: the new pointer, stored. -/theorem PCUF.done_inv {m₁ : Mem} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {w : Ptr} {e : RExpr} {M : Mem}
    (h : PCUF ⟨L, a⟩ m m₁ lhs rhs sz sub ty cat loc b w e M) (hd : e.done.isSome) :
    ∃ fp, e = .val (.ptr w) fp ∧ M = storePtrMem m₁ b 0 w := by
  cases h with
  | done => exact ⟨_, rfl, rfl⟩
  | _ => simp [RExpr.done] at hd

end

/-! ### Reach rules -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {sub : Bool} {sz : Nat} {b : BlockId} {al : Nat} {q : Ptr}
  {y : Int} {q' : Ptr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}

theorem PCUF.kept {m₁ : Mem} (he : m₁.blocks = m.blocks) (hn : m₁.next = m.next) {w : Ptr} (hK : ¬ K b) {r : RExpr}
    {M : Mem} (h : PCUF ⟨L, a⟩ m m₁ lhs rhs sz sub ty cat loc b w r M) : Kept K m M := by
  have hc : Kept K m m₁ :=
    ⟨fun b blk' hb => .inr ⟨blk', by rw [← he]; exact hb, rfl, fun _ => rfl⟩,
      fun b blk hb => ⟨blk, by rw [he]; exact hb⟩, Nat.le_of_eq hn.symm⟩
  cases h with
  | pend => exact hc
  | done => exact hc.trans (Kept.storePtrMem hK _ _)
  | _ => exact Kept.refl _

/-- **The statement `p += n;`, `p` holding an uncommitted ambiguity moved up** (`PCU`):
the class committed and the moved pointer stored, into a block not protected. -/
theorem reach_ptrCompoundAmbUpStmt (hIK : IKeep I K) (ha : PCU ⟨L, a⟩ m lhs rhs sub sz b al q y q') {k : Cont}
    {stk : List Frame} (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.ptrCompoundAssign lhs rhs sz sub) ty cat loc)) k a stk m, log))
    (h : I (.stmt .null k a stk (storePtrMem (m.commit q true) b 0 q'), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (storePtrMem (m.commit q true) b 0 q'), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.ptrCompoundAssign lhs rhs sz sub) ty cat loc)) k a stk m, log) :=
  reach_formsStmt hIK ha.forms .src (fun _ _ h hd => by obtain ⟨fp, rfl, -⟩ := h.done_inv hd; exact ⟨_, _, rfl⟩)
    (fun _ _ h => h.kept (PtrTo.commit_blocks m q true) (commit_next m q true) hK) hI fun _ _ hf hd hI' => by
      obtain ⟨fp, rfl, rfl⟩ := hf.done_inv hd
      exact h hI'

/-- **The `for` step `++i, p += n`**, `p` holding an uncommitted ambiguity moved up: the
increment's store into `b₁`, then the commit and the pointer's store into `b`, both blocks
not protected. -/
theorem reach_nullForIncPtrCompoundAmbUp (hIK : IKeep I K) {lhs₁ : Ast.Expr} {pre inc fe : Bool} {kd : ArithKind}
    {ct ty₁ : QualType} {cat₁ : ValueCat} {loc₁ : SrcPos} {b₁ n₁ : Nat} {s₁ : Bool} {al₁ : Nat} {x r : Int}
    {kl : IntKind} (ha₁ : Inc ⟨L, a⟩ m lhs₁ inc kd ct b₁ n₁ s₁ al₁ x r kl)
    {ty₂ : QualType} {cat₂ : ValueCat} {loc₂ : SrcPos}
    (ha : PCU ⟨L, a⟩ (storeMem m b₁ n₁ (convInt L.target kl r)) lhs rhs sub sz b al q y q')
    {cnd : Option Ast.Expr} {body : Stmt} {i : ForInit}
    {k : Cont} {stk : List Frame} (hK₁ : ¬ K b₁) (hK : ¬ K b)
    (hI : I (.stmt .null (.loopFor cnd (some (.mk (.comma (.mk (.incDec pre inc lhs₁ kd ct fe) ty₁ cat₁ loc₁)
      (.mk (.ptrCompoundAssign lhs rhs sz sub) ty₂ cat₂ loc₂)) ty cat loc)) body i k) a stk m, log))
    (h : I (.stmt (.for cnd (some (.mk (.comma (.mk (.incDec pre inc lhs₁ kd ct fe) ty₁ cat₁ loc₁)
        (.mk (.ptrCompoundAssign lhs rhs sz sub) ty₂ cat₂ loc₂)) ty cat loc)) body i) k a stk
        (storePtrMem ((storeMem m b₁ n₁ (convInt L.target kl r)).commit q true) b 0 q'), log) →
      Reach (openLTS L E) I W Q (.stmt (.for cnd (some (.mk (.comma (.mk (.incDec pre inc lhs₁ kd ct fe) ty₁ cat₁ loc₁)
        (.mk (.ptrCompoundAssign lhs rhs sz sub) ty₂ cat₂ loc₂)) ty cat loc)) body i) k a stk
        (storePtrMem ((storeMem m b₁ n₁ (convInt L.target kl r)).commit q true) b 0 q'), log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.loopFor cnd (some (.mk (.comma (.mk (.incDec pre inc lhs₁ kd ct fe) ty₁
      cat₁ loc₁) (.mk (.ptrCompoundAssign lhs rhs sz sub) ty₂ cat₂ loc₂)) ty cat loc)) body i k) a stk m, log) := by
  have hF := commaForms (A := .mk (.incDec pre inc lhs₁ kd ct fe) ty₁ cat₁ loc₁)
    (B := .mk (.ptrCompoundAssign lhs rhs sz sub) ty₂ cat₂ loc₂) (ty := ty) (cat := cat) (loc := loc)
    (ha₁.forms (pre := pre) (fe := fe) (ty := ty₁) (cat := cat₁) (loc := loc₁))
    (ha.forms (ty := ty₂) (cat := cat₂) (loc := loc₂))
    (fun h hd => by obtain ⟨fp, rfl, -⟩ := h.done_inv hd; exact ⟨_, _, rfl⟩)
    (fun h hd => by obtain ⟨fp, rfl, rfl⟩ := h.done_inv hd; exact .src)
    (fun h hd => by obtain ⟨fp, rfl, -⟩ := h.done_inv hd; exact ⟨_, _, rfl⟩)
    (fun h => by cases h; exact ⟨_, _, rfl⟩)
  refine reach_formsForStep hIK hF (.src .src)
    (fun _ _ h hd => by obtain ⟨v, fp, fp', g, rfl, -⟩ := h.done_inv hd; exact ⟨_, _, rfl⟩)
    (CmF.kept (fun _ _ h => h.kept hK₁) fun _ _ h => (Kept.storeMem hK₁ _ _).trans
      (h.kept (PtrTo.commit_blocks _ q true) (commit_next _ q true) hK)) hI
    fun _ _ hf hd hI' => ?_
  obtain ⟨v, fp, fp', g, rfl, hB⟩ := hf.done_inv hd
  obtain ⟨fp'', -, rfl⟩ := hB.done_inv rfl
  exact h hI'

end

/-! ### Over the frame -/

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`p += n` on a pointer slot's variable holding an uncommitted ambiguity moved up**:
`PCU`'s premises from the slot. -/
theorem FrB.pcu (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) (hlay : s.lay = .ptr)
    {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub} (hv : s.v = .ptr (.amb b₁ b₂ j ps)) {t : QualType}
    (hlo : LayOK L A t .ptr) (hvt : t.quals.volatile = false) {l : SrcPos} {rhs : Ast.Expr} {y : Int}
    (hy : VerifiedCC.Logic.pureVal ⟨L, A⟩ M rhs = some y) (hj : M.choiceOf j = none) {sz : Nat} {blk : Block}
    (hb : M.blocks b₂ = some blk) (hal : blk.alive = true) (hob : blk.isObject = true) (hk0 : 0 < y * sz)
    (hks : y * sz ≤ blk.size) :
    PCU ⟨L, A⟩ M (.mk (.var (.local x)) t .lvalue l) rhs false sz s.b 8 (.amb b₁ b₂ j ps) y
      (.blk b₂ (y * sz).toNat ps) := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  exact ⟨⟨.local s.x, t, l, rfl, hok.loc, hok.vol, hvt, hlo.2⟩, hva.1, hva.2, hy, rfl,
    ⟨b₁, b₂, j, ps, blk, rfl, hj, hb, hal, hob, hk0, hks, rfl⟩⟩

/-- **`p += n;`** for a pointer slot `p` holding an uncommitted ambiguity `.amb b₁ b₂ j ps`,
`n`'s value `y`, the offset `y * sz` positive and at most one past the end of the live
object `b₂`: the frame after the commit, made at both its ends, with `p` holding
`.blk b₂ (y * sz) ps` and the class committed to `b₂`. -/
theorem reach_vcg_ptrCompoundAmbUp (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) (hlay : s.lay = .ptr) {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub}
    (hv : s.v = .ptr (.amb b₁ b₂ j ps)) (hj : M.choiceOf j = none) {t : QualType} {l : SrcPos}
    (hlo : LayOK L A t .ptr) (hvt : t.quals.volatile = false) {rhs : Ast.Expr} {y : Int}
    (hy : VerifiedCC.Logic.pureVal ⟨L, A⟩ M rhs = some y) {sz : Nat} {blk : Block} (hb : M.blocks b₂ = some blk)
    (hal : blk.alive = true) (hob : blk.isObject = true) (hk0 : 0 < y * sz) (hks : y * sz ≤ blk.size)
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.ptrCompoundAssign (.mk (.var (.local x)) t .lvalue l) rhs sz false) ty cat loc)) k
      A stk M, log))
    (h : ∀ M', FrB heap L (m₀.commit (.amb b₁ b₂ j ps) true) A (upd S x (.ptr (.blk b₂ (y * sz).toNat ps))) M' →
      KeptOut [s.b] (M.commit (.amb b₁ b₂ j ps) true) M' →
      (∀ b, K b → b < (m₀.commit (.amb b₁ b₂ j ps) true).next) → M'.choiceOf j = some true →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.ptrCompoundAssign (.mk (.var (.local x)) t .lvalue l) rhs sz false) ty cat loc)) k A stk
        M, log) :=
  reach_ptrCompoundAmbUpStmt hIK (hF.pcu hl hlay hv hlo hvt hy hj hb hal hob hk0 hks) (hF.notK hK hl) hI
    fun hI' => h _ ((hF.commit (.amb b₁ b₂ j ps) true).storePtr hl hlay _) (keptOut_setMem _ _ _ _)
      (by simpa [commit_next] using hK)
      (by rw [setMem_choiceOf]; exact PtrTo.choiceOf_commit_self hj) hI'


/-- **The end of a pass through a `for` body whose step is `++i, p += n`** (densenauty's
`++i, gi += m`) for an integer slot `i` and a pointer slot `p` holding an uncommitted
ambiguity `.amb b₁ b₂ j ps` moved up (`b₂` not `i`'s block): the increment's premises as
`reach_vcg_nullForIncPtrCompound`'s, then `p`'s move over the frame the increment's store
leaves (`n`'s value `hy` there); the frame after the commit, made at both its ends, with the
class committed to `b₂`. -/
theorem reach_vcg_nullForIncPtrCompoundAmbUp (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String}
    {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType} {l : SrcPos}
    (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool} {kd : ArithKind}
    {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int} (hct : ct.ty = .int kc)
    (hkd : arithIntOf kd = some (sg', w)) {z' : Int} (hzc : convInt L.target kc z = z')
    (har : intArith (if inc then .add else .sub) sg' w z' 1 = some r) {r' : Int} (hrc : convInt L.target kl r = r')
    {v' : Int} (hw : wrapInt sg n r' = v') {ty₁ : QualType} {cat₁ : ValueCat} {loc₁ : SrcPos}
    {xp : String} {sp : Slot} (hlp : look (upd S x (.int v')) xp = some sp) (hlayp : sp.lay = .ptr)
    {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub} (hvp : sp.v = .ptr (.amb b₁ b₂ j ps)) (hj : M.choiceOf j = none)
    {blk : Block} (hb : M.blocks b₂ = some blk) (hne : b₂ ≠ s.b) (hal : blk.alive = true)
    (hob : blk.isObject = true) {tp : QualType} {lp : SrcPos}
    (hlop : LayOK L A tp .ptr) (hvtp : tp.quals.volatile = false) {rhs : Ast.Expr} {y : Int}
    (hy : ∀ M₁, FrB heap L m₀ A (upd S x (.int v')) M₁ → KeptOut [s.b] M M₁ →
      VerifiedCC.Logic.pureVal ⟨L, A⟩ M₁ rhs = some y) {sz : Nat} (hk0 : 0 < y * sz) (hks : y * sz ≤ blk.size)
    {ty₂ : QualType} {cat₂ : ValueCat} {loc₂ : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {c : Option Ast.Expr} {body : Stmt} {i : ForInit}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt .null (.loopFor c (some (.mk (.comma
      (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty₁ cat₁ loc₁)
      (.mk (.ptrCompoundAssign (.mk (.var (.local xp)) tp .lvalue lp) rhs sz false) ty₂ cat₂ loc₂)) ty cat loc)) body i k)
      A stk M, log))
    (h : ∀ M', FrB heap L (m₀.commit (.amb b₁ b₂ j ps) true) A
        (upd (upd S x (.int v')) xp (.ptr (.blk b₂ (y * sz).toNat ps))) M' →
      KeptOut [s.b, sp.b] (M.commit (.amb b₁ b₂ j ps) true) M' →
      (∀ b, K b → b < (m₀.commit (.amb b₁ b₂ j ps) true).next) → M'.choiceOf j = some true →
      I (.stmt (.for c (some (.mk (.comma
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty₁ cat₁ loc₁)
        (.mk (.ptrCompoundAssign (.mk (.var (.local xp)) tp .lvalue lp) rhs sz false) ty₂ cat₂ loc₂)) ty cat loc)) body i)
        k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (.for c (some (.mk (.comma
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty₁ cat₁ loc₁)
        (.mk (.ptrCompoundAssign (.mk (.var (.local xp)) tp .lvalue lp) rhs sz false) ty₂ cat₂ loc₂)) ty cat loc)) body i)
        k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.loopFor c (some (.mk (.comma
      (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty₁ cat₁ loc₁)
      (.mk (.ptrCompoundAssign (.mk (.var (.local xp)) tp .lvalue lp) rhs sz false) ty₂ cat₂ loc₂)) ty cat loc)) body i k)
      A stk M, log) := by
  subst hzc hrc
  have hnk := hF.notK hK hl
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  have hF₁ : FrB _ _ _ _ _ _ := hw ▸ hF.store hl hlay (convInt L.target kl r)
  have hj₁ : (storeMem M s.b n (convInt L.target kl r)).choiceOf j = none := by
    rw [storeMem_eq_setMem, setMem_choiceOf]; exact hj
  have hb₁ : (storeMem M s.b n (convInt L.target kl r)).blocks b₂ = some blk := by
    rw [storeMem_blocks_ne hne]; exact hb
  have ha := hF₁.pcu (l := lp) hlp hlayp hvp hlop hvtp (hy _ hF₁ (keptOut_storeMem _ _ _ _)) hj₁ hb₁ hal hob hk0 hks
  exact reach_nullForIncPtrCompoundAmbUp hIK
    ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, kc, sg', w, hct, hkd, har⟩ ha hnk
    (hF₁.notK hK hlp) hI (h _ ((hF₁.commit (.amb b₁ b₂ j ps) true).storePtr hlp hlayp _)
      ((keptOut_commit (keptOut_storeMem _ _ _ _) _ true).trans (keptOut_setMem _ _ _ _)
        (by simp [commit_next, storeMem_next]))
      (by simpa [commit_next] using hK)
      (by rw [setMem_choiceOf]; exact PtrTo.choiceOf_commit_self hj₁))


/-- **The end of a pass through a `for` body whose step is `++i, p += n`, `p` holding any
pointer `q` whose move (`hadd`) is a block pointer** (`reach_vcg_nullForIncPtrCompound`'s
`.blk` slot value generalised: an ambiguity committed to its upper block moves as its
literal, `addPtr_litC`): the frame at the same entry memory, every block below `M.next` other
than `i`'s and `p`'s slots as in `M` (`KeptOut`), and every choice as it was. -/
theorem reach_vcg_nullForIncPtrCompoundTo (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String}
    {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType} {l : SrcPos}
    (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool} {kd : ArithKind}
    {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int} (hct : ct.ty = .int kc)
    (hkd : arithIntOf kd = some (sg', w)) {z' : Int} (hzc : convInt L.target kc z = z')
    (har : intArith (if inc then .add else .sub) sg' w z' 1 = some r) {r' : Int} (hrc : convInt L.target kl r = r')
    {v' : Int} (hw : wrapInt sg n r' = v') {ty₁ : QualType} {cat₁ : ValueCat} {loc₁ : SrcPos}
    {xp : String} {sp : Slot} (hlp : look (upd S x (.int v')) xp = some sp) (hlayp : sp.lay = .ptr) {q : Ptr}
    (hvp : sp.v = .ptr q) {tp : QualType} {lp : SrcPos}
    (hlop : LayOK L A tp .ptr) (hvtp : tp.quals.volatile = false) {rhs : Ast.Expr} {y : Int}
    (hy : ∀ M₁, FrB heap L m₀ A (upd S x (.int v')) M₁ → KeptOut [s.b] M M₁ →
      VerifiedCC.Logic.pureVal ⟨L, A⟩ M₁ rhs = some y) {sub : Bool} {sz : Nat} {bq : BlockId} {o : Nat}
    {ps : PtrSub} (hadd : addPtr M q (cpdBy sub y sz) = some (.blk bq o ps))
    {ty₂ : QualType} {cat₂ : ValueCat} {loc₂ : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {c : Option Ast.Expr} {body : Stmt} {i : ForInit}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt .null (.loopFor c (some (.mk (.comma
      (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty₁ cat₁ loc₁)
      (.mk (.ptrCompoundAssign (.mk (.var (.local xp)) tp .lvalue lp) rhs sz sub) ty₂ cat₂ loc₂)) ty cat loc)) body i k)
      A stk M, log))
    (h : ∀ M', FrB heap L m₀ A (upd (upd S x (.int v')) xp (.ptr (.blk bq o ps))) M' →
      KeptOut [s.b, sp.b] M M' → (∀ j, M'.choiceOf j = M.choiceOf j) → I (.stmt (.for c (some (.mk (.comma
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty₁ cat₁ loc₁)
        (.mk (.ptrCompoundAssign (.mk (.var (.local xp)) tp .lvalue lp) rhs sz sub) ty₂ cat₂ loc₂)) ty cat loc)) body i)
        k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (.for c (some (.mk (.comma
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty₁ cat₁ loc₁)
        (.mk (.ptrCompoundAssign (.mk (.var (.local xp)) tp .lvalue lp) rhs sz sub) ty₂ cat₂ loc₂)) ty cat loc)) body i)
        k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.loopFor c (some (.mk (.comma
      (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty₁ cat₁ loc₁)
      (.mk (.ptrCompoundAssign (.mk (.var (.local xp)) tp .lvalue lp) rhs sz sub) ty₂ cat₂ loc₂)) ty cat loc)) body i k)
      A stk M, log) := by
  subst hzc hrc
  have hnk := hF.notK hK hl
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  have hF₁ : FrB _ _ _ _ _ _ := hw ▸ hF.store hl hlay (convInt L.target kl r)
  have ha := hF₁.pcpd (l := lp) hlp hlayp hvp hlop hvtp (hy _ hF₁ (keptOut_storeMem _ _ _ _))
    (by rw [storeMem_eq_setMem, addPtr_setMem]; exact hadd)
  exact reach_nullForIncPtrCompound hIK
    ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, kc, sg', w, hct, hkd, har⟩ ha hnk
    (hF₁.notK hK hlp) hI (h _ (hF₁.storePtr hlp hlayp _)
      ((keptOut_storeMem _ _ _ _).trans (keptOut_setMem _ _ _ _) (Nat.le_of_eq storeMem_next.symm))
      fun _ => by simp [storeMem_eq_setMem])

/-- **The end of a pass through a `for` body whose step is `++i, p += n`, `p` holding an
ambiguity `.amb b₁ b₂ j ps` moved up, uncommitted or committed to its upper block** (densenauty's
`++i, gi += m`, the class committed by naugraph.c:665's heap test, or not yet): the premises of
`reach_vcg_nullForIncPtrCompoundAmbUp` with the choice either case `HInv.choice_cases` leaves.
In both cases the continuation gets the frame at the entry memory after the commit
(`m₀.commit … true`, which is `m₀` when the class is committed already), every block below
`M.next` other than `i`'s and `p`'s slots as in the committed memory `M.commit … true`
(`KeptOut`), and the class committed to `b₂`. -/
theorem reach_vcg_nullForIncPtrCompoundAmb (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String}
    {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType} {l : SrcPos}
    (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool} {kd : ArithKind}
    {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int} (hct : ct.ty = .int kc)
    (hkd : arithIntOf kd = some (sg', w)) {z' : Int} (hzc : convInt L.target kc z = z')
    (har : intArith (if inc then .add else .sub) sg' w z' 1 = some r) {r' : Int} (hrc : convInt L.target kl r = r')
    {v' : Int} (hw : wrapInt sg n r' = v') {ty₁ : QualType} {cat₁ : ValueCat} {loc₁ : SrcPos}
    {xp : String} {sp : Slot} (hlp : look (upd S x (.int v')) xp = some sp) (hlayp : sp.lay = .ptr)
    {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub} (hvp : sp.v = .ptr (.amb b₁ b₂ j ps))
    (hch : M.choiceOf j = none ∨ M.choiceOf j = some true)
    {blk : Block} (hb : M.blocks b₂ = some blk) (hne : b₂ ≠ s.b) (hal : blk.alive = true)
    (hob : blk.isObject = true) {tp : QualType} {lp : SrcPos}
    (hlop : LayOK L A tp .ptr) (hvtp : tp.quals.volatile = false) {rhs : Ast.Expr} {y : Int}
    (hy : ∀ M₁, FrB heap L m₀ A (upd S x (.int v')) M₁ → KeptOut [s.b] M M₁ →
      VerifiedCC.Logic.pureVal ⟨L, A⟩ M₁ rhs = some y) {sz : Nat} (hk0 : 0 < y * sz) (hks : y * sz ≤ blk.size)
    {ty₂ : QualType} {cat₂ : ValueCat} {loc₂ : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {c : Option Ast.Expr} {body : Stmt} {i : ForInit}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt .null (.loopFor c (some (.mk (.comma
      (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty₁ cat₁ loc₁)
      (.mk (.ptrCompoundAssign (.mk (.var (.local xp)) tp .lvalue lp) rhs sz false) ty₂ cat₂ loc₂)) ty cat loc)) body i k)
      A stk M, log))
    (h : ∀ M', FrB heap L (m₀.commit (.amb b₁ b₂ j ps) true) A
        (upd (upd S x (.int v')) xp (.ptr (.blk b₂ (y * sz).toNat ps))) M' →
      KeptOut [s.b, sp.b] (M.commit (.amb b₁ b₂ j ps) true) M' → M'.choiceOf j = some true →
      I (.stmt (.for c (some (.mk (.comma
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty₁ cat₁ loc₁)
        (.mk (.ptrCompoundAssign (.mk (.var (.local xp)) tp .lvalue lp) rhs sz false) ty₂ cat₂ loc₂)) ty cat loc)) body i)
        k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (.for c (some (.mk (.comma
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty₁ cat₁ loc₁)
        (.mk (.ptrCompoundAssign (.mk (.var (.local xp)) tp .lvalue lp) rhs sz false) ty₂ cat₂ loc₂)) ty cat loc)) body i)
        k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.loopFor c (some (.mk (.comma
      (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty₁ cat₁ loc₁)
      (.mk (.ptrCompoundAssign (.mk (.var (.local xp)) tp .lvalue lp) rhs sz false) ty₂ cat₂ loc₂)) ty cat loc)) body i k)
      A stk M, log) := by
  rcases hch with hj | hc
  · exact reach_vcg_nullForIncPtrCompoundAmbUp hIK hF hl hlay hv hlo hkl hct hkd hzc har hrc hw hlp hlayp hvp hj hb hne
      hal hob hlop hvtp hy hk0 hks hK hI fun M' hF' hko _ hc' hI' => h M' hF' hko hc' hI'
  · -- committed to `b₂`: the commit is the identity on both memories, and the literal moves
    have hc₀ : m₀.choiceOf j = some true := by
      obtain ⟨e₁, e₂⟩ := hF.choice; simpa [Mem.choiceOf, e₁, e₂] using hc
    have eM : M.commit (.amb b₁ b₂ j ps) true = M := by simp [Mem.commit, hc]
    have e₀ : m₀.commit (.amb b₁ b₂ j ps) true = m₀ := by simp [Mem.commit, hc₀]
    have hadd : addPtr M (.amb b₁ b₂ j ps) (cpdBy false y sz) = some (.blk b₂ (y * sz).toNat ps) := by
      have h0 : 0 ≤ y * sz := by omega
      rw [addPtr_amb, ite_eq_left hc]
      simp [addPtr, cpdBy, hb, hal, hob, h0, hks]
    exact reach_vcg_nullForIncPtrCompoundTo hIK hF hl hlay hv hlo hkl hct hkd hzc har hrc hw hlp hlayp hvp hlop hvtp
      hy hadd hK hI fun M' hF' hko hch' hI' => h M' (by rw [e₀]; exact hF') (by rw [eM]; exact hko)
        (by rw [hch']; exact hc) hI'

/-- **The end of a pass through a `for` body whose step is `++i, p += n`, `p` holding a pointer
`q` whose literal is a block pointer** (`litC M q = .blk bq off ps`: a block pointer, or an
ambiguity already committed to its upper block, as `reach_vcg_ptrCompoundStmt`; updatecan's
`++i, ph += m` at naugraph.c:155 after pass 1 committed `ph`): `reach_vcg_nullForIncPtrCompound`
with the move of the literal (`hadd`, `addPtr_litC`). The continuation gets the frame, every
block below `M.next` other than `i`'s and `p`'s slots as in `M` (`KeptOut`), and every choice as
it was. -/
theorem reach_vcg_nullForIncPtrCompoundLit (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String}
    {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType} {l : SrcPos}
    (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool} {kd : ArithKind}
    {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int} (hct : ct.ty = .int kc)
    (hkd : arithIntOf kd = some (sg', w)) {z' : Int} (hzc : convInt L.target kc z = z')
    (har : intArith (if inc then .add else .sub) sg' w z' 1 = some r) {r' : Int} (hrc : convInt L.target kl r = r')
    {v' : Int} (hw : wrapInt sg n r' = v') {ty₁ : QualType} {cat₁ : ValueCat} {loc₁ : SrcPos}
    {xp : String} {sp : Slot} (hlp : look (upd S x (.int v')) xp = some sp) (hlayp : sp.lay = .ptr)
    {q : Ptr} (hvp : sp.v = .ptr q) {bq : BlockId} {off : Nat} {ps : PtrSub} (hlit : litC M q = .blk bq off ps)
    {tp : QualType} {lp : SrcPos}
    (hlop : LayOK L A tp .ptr) (hvtp : tp.quals.volatile = false) {rhs : Ast.Expr} {y : Int}
    (hy : ∀ M₁, FrB heap L m₀ A (upd S x (.int v')) M₁ → KeptOut [s.b] M M₁ →
      VerifiedCC.Logic.pureVal ⟨L, A⟩ M₁ rhs = some y) {sub : Bool} {sz : Nat}
    (hadd : addPtr M (.blk bq off ps) (cpdBy sub y sz) = some (.blk bq (((off : Int) + cpdBy sub y sz).toNat) ps))
    {ty₂ : QualType} {cat₂ : ValueCat} {loc₂ : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {c : Option Ast.Expr} {body : Stmt} {i : ForInit}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt .null (.loopFor c (some (.mk (.comma
      (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty₁ cat₁ loc₁)
      (.mk (.ptrCompoundAssign (.mk (.var (.local xp)) tp .lvalue lp) rhs sz sub) ty₂ cat₂ loc₂)) ty cat loc)) body i k)
      A stk M, log))
    (h : ∀ M', FrB heap L m₀ A (upd (upd S x (.int v')) xp (.ptr (.blk bq (((off : Int) + cpdBy sub y sz).toNat) ps))) M' →
      KeptOut [s.b, sp.b] M M' → (∀ j, M'.choiceOf j = M.choiceOf j) →
      I (.stmt (.for c (some (.mk (.comma
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty₁ cat₁ loc₁)
        (.mk (.ptrCompoundAssign (.mk (.var (.local xp)) tp .lvalue lp) rhs sz sub) ty₂ cat₂ loc₂)) ty cat loc)) body i)
        k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (.for c (some (.mk (.comma
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty₁ cat₁ loc₁)
        (.mk (.ptrCompoundAssign (.mk (.var (.local xp)) tp .lvalue lp) rhs sz sub) ty₂ cat₂ loc₂)) ty cat loc)) body i)
        k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.loopFor c (some (.mk (.comma
      (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty₁ cat₁ loc₁)
      (.mk (.ptrCompoundAssign (.mk (.var (.local xp)) tp .lvalue lp) rhs sz sub) ty₂ cat₂ loc₂)) ty cat loc)) body i k)
      A stk M, log) :=
  reach_vcg_nullForIncPtrCompoundTo hIK hF hl hlay hv hlo hkl hct hkd hzc har hrc hw hlp hlayp hvp hlop hvtp hy
    (by rw [addPtr_litC, hlit]; exact hadd) hK hI h

end

end VerifiedCC.Logic.VCG
