/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Forms
import VerifiedCCLogic.PtrStmt

/-!
# `p += n` and `p -= n` on a pointer variable

`lhs += rhs`, `lhs -= rhs` (C11 6.5.16.2p3, 6.5.6p8) for a non-volatile
pointer variable `lhs` whose cell `b`, a writable slot (`SlotAt`), holds
`q`, and a pure integer right operand of value `y` (`PCpd`), against
`Red.ptrCompound`: the pointer is read, moved by `y` elements of `sz`
bytes on (or back, for `-=`) within its object or one past its end
(`addPtr`, exactly `Mem.PtrAdd`'s case of a block pointer), and stored.
The read may be made early and held while `rhs` is evaluated
(`Red.compoundRead`; the cell holds a pointer copied whole, so it is held,
`heldBytes`), and the store may be deferred (`Red.defer`). The forms of
the evaluation are `PCS`, the `Forms` of `PCpd.forms`; it evaluates
silently to the new pointer, with it stored (`exec_ptrCompound`).
`exec_ptrCompoundStmt` is the statement `p += n;`, and
`exec_nullForPtrCompound` a `for` step `p += n`.
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- The distance `p += y` (`sub = false`) or `p -= y` moves a pointer to
elements of `sz` bytes. -/
abbrev cpdBy (sub : Bool) (y : Int) (sz : Nat) : Int := (if sub then -y else y) * (sz : Int)

/-- **`lhs += rhs` or `lhs -= rhs` on a pointer variable** (module
documentation). -/
structure PCpd (X : Ctx) (m : Mem) (lhs rhs : Ast.Expr) (sub : Bool) (sz : Nat) (b al : Nat) (q : Ptr) (y : Int)
    (q' : Ptr) : Prop where
  var : ∃ rr t l, lhs = .mk (.var rr) t .lvalue l ∧ refBlock X rr = some b ∧ declVol X rr = false ∧
    t.quals.volatile = false ∧ accessOf X.L.target (X.L.enums X.act.unit) t = some (.ptr, al)
  cell : ptrCellAt m b 0 al = some q
  slot : SlotAt m b 0 8 al
  val : pureVal X m rhs = some y
  add : addPtr m q (cpdBy sub y sz) = some q'

/-- The forms of the evaluation, storing `w` into cell `b`. -/
inductive PCS (X : Ctx) (m : Mem) (lhs rhs : Ast.Expr) (sz : Nat) (sub : Bool) (ty : QualType) (cat : ValueCat)
    (loc : SrcPos) (b : Nat) (w : Ptr) : RExpr → Mem → Prop
  | src : PCS X m lhs rhs sz sub ty cat loc b w (.src (.mk (.ptrCompoundAssign lhs rhs sz sub) ty cat loc)) m
  | node {kl kr} : PE X m lhs kl → PE X m rhs kr →
      PCS X m lhs rhs sz sub ty cat loc b w (.op (.ptrCompoundAssign lhs rhs sz sub) ty [kl, kr]) m
  | held {kr blk} : PE X m rhs kr → m.blocks b = some blk →
      PCS X m lhs rhs sz sub ty cat loc b w (.op (.ptrCompoundAssign lhs rhs sz sub) ty
        [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 8)) []]) m
  | pend {fp} : PCS X m lhs rhs sz sub ty cat loc b w (.pend (ptrIncPend b w) (.val (.ptr w) fp)) m
  | done {fp} : PCS X m lhs rhs sz sub ty cat loc b w (.val (.ptr w) fp) (storePtrMem m b 0 w)

section
variable {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {sub : Bool} {sz b al : Nat} {q : Ptr} {y : Int} {q' : Ptr}

theorem PCpd.lhs_PE (h : PCpd X m lhs rhs sub sz b al q y q') : PE X m lhs (.loc (.blk b 0 .whole) []) := by
  obtain ⟨rr, t, l, rfl, hb, -⟩ := h.var
  exact .loc hb

theorem PCpd.blk (h : PCpd X m lhs rhs sub sz b al q y q') :
    ∃ bq oq s, litC m q = .blk bq oq s ∧ q' = .blk bq (((oq : Int) + cpdBy sub y sz).toNat) s := by
  obtain ⟨bq, oq, s, blk, hl, -, -, -, -, -, -, rfl⟩ := addPtr_some h.add
  exact ⟨bq, oq, s, hl, rfl⟩

/-- **The step of the node with its operands evaluated that makes a
value**: the read, the arithmetic and the store. -/
theorem PCpd.red_val (h : PCpd X m lhs rhs sub sz b al q y q') {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : PE X m rhs kr) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.ptrCompoundAssign lhs rhs sz sub) ty [kl, kr]) m (.val v' fp') m') :
    v' = .ptr q' ∧ m' = storePtrMem m b 0 q' ∧ fp'.getLast? = some (ptrIncTouch lhs b) := by
  have hv := h.val
  obtain ⟨rr, t, l, rfl, hb, hdv, htv, ha⟩ := h.var
  obtain ⟨bq, oq, _, hlit, rfl⟩ := h.blk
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
    obtain ⟨rfl, rfl, rfl, hx⟩ := loadV_ptrCellAt_inv (.inl rfl) h.cell hload
    cases hx
    rw [norm_of_litC hlit] at hpa
    have hq := ptrAdd_blk_inv hpa
    subst hq
    rw [commitAdd_of_litC hlit] at hst
    obtain ⟨-, -, rfl⟩ := store_ptrCell_inv h.slot hst
    refine ⟨rfl, rfl, ?_⟩
    simp [ptrIncTouch, MemberRepr, memberPath, touchKindAt, rootedLv, touchKind, isPartLv, lvThrough, Chunk.isCplx]
  all_goals first
    | (simp [Ast.Expr.ty, htv] at *; done)
    | (cases hl; done)

/-- The node with its operands evaluated has a step, in any memory of the
same shapes where the cell is a slot. -/
theorem PCpd.red_exists (h : PCpd X m lhs rhs sub sz b al q y q') {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : PE X m rhs kr) (hdl : kl.done.isSome) (hdr : kr.done.isSome) {m₁ : Mem}
    (hsh : ∀ b', ShapeLE m₁ m b') (hch : ChoiceLE m₁ m) (hs : SlotAt m₁ b 0 8 al) :
    ∃ v fp m', Red X (.op (.ptrCompoundAssign lhs rhs sz sub) ty [kl, kr]) m₁ (.val v fp) m' := by
  have hv := h.val
  have hc : ptrCellAt m₁ b 0 al = some q := ptrCellAt_le (hsh b) h.cell
  obtain ⟨rr, t, l, rfl, hb, hdv, htv, ha⟩ := h.var
  obtain ⟨b', hb', rfl⟩ := hl.var_done hdl
  rw [hb] at hb'; cases hb'
  obtain ⟨y', f₂, hy', hf, rfl⟩ := hr.done_val hdr (by simp [hv])
  rw [hv] at hy'; cases hy'
  have hadd : addPtr m₁ q (cpdBy sub y sz) = some q' := by
    exact addPtr_liveLE ⟨fun b _ => hsh b, hch⟩ h.add
  obtain ⟨hpa, hca⟩ := ptrAdd_norm_of_addPtr hadd
  have hrd : Reads [(⟨false, b, 0, 8, false, false, MemberRepr m₁ b 0 (.mk (.var rr) t .lvalue l),
      touchKindAt m₁ b 0 .ptr (.mk (.var rr) t .lvalue l)⟩ : Touch)] := by
    intro t ht; simp at ht; subst ht; rfl
  have hrf : Reads (f₂.filter (·.byCall = false)) := fun t ht => hf t (List.mem_filter.mp ht).1
  exact ⟨_, _, _, .ptrCompound (by simpa [Ast.Expr.ty] using htv) (by simpa [Ast.Expr.ty] using ha)
    ⟨noConflict_reads (by simp [reads_nil, hf]), conflict_reads hrd hrf⟩ (loadV_ptrCellAt (.inl rfl) hc) hpa
    (by rw [hca]; exact store_ptrCell hs _) (not_writeClash_reads (by simpa using hf) _)⟩

/-- The node with its read held has a step, in any memory of the same
shapes where the cell is a slot. -/
theorem PCpd.red_exists_held (h : PCpd X m lhs rhs sub sz b al q y q') {ty : QualType} {kr : RExpr}
    (hr : PE X m rhs kr) (hdr : kr.done.isSome) {blk : Block} (hb : m.blocks b = some blk) {m₁ : Mem}
    (hsh : ∀ b', ShapeLE m₁ m b') (hch : ChoiceLE m₁ m) (hs : SlotAt m₁ b 0 8 al) :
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
theorem PCpd.red_val_held (h : PCpd X m lhs rhs sub sz b al q y q') {ty : QualType} {kr : RExpr}
    (hr : PE X m rhs kr) {blk : Block} (hb : m.blocks b = some blk) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.ptrCompoundAssign lhs rhs sz sub) ty
      [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 8)) []]) m (.val v' fp') m') :
    v' = .ptr q' ∧ m' = storePtrMem m b 0 q' ∧ fp'.getLast? = some (ptrIncTouch lhs b) := by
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
theorem PCpd.defer_of (h : PCpd X m lhs rhs sub sz b al q y q') {fp : Footprint} {blk₁ blk₂ : Block}
    (hb₁ : m.blocks (ptrIncTouch lhs b).blk = some blk₁)
    (hb₂ : (storePtrMem m b 0 q').blocks (ptrIncTouch lhs b).blk = some blk₂) :
    ∃ fp', RExpr.pend ⟨(ptrIncTouch lhs b).blk, (ptrIncTouch lhs b).off,
        Mem.getBytes blk₂ (ptrIncTouch lhs b).off (ptrIncTouch lhs b).size, true⟩ (.val (.ptr q') fp) =
        .pend (ptrIncPend b q') (.val (.ptr q') fp') ∧
      (storePtrMem m b 0 q').update (ptrIncTouch lhs b).blk (Mem.setBytes blk₂ (ptrIncTouch lhs b).off
        (Mem.getBytes blk₁ (ptrIncTouch lhs b).off (ptrIncTouch lhs b).size)) = m := by
  obtain ⟨blk, hb, -, -⟩ := h.slot
  simp only [ptrIncTouch] at hb₁ hb₂ ⊢
  rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
  rw [setMem_blocks_self hb] at hb₂
  have hbe := Option.some.inj hb₂; subst hbe
  have := getBytes_setBytes_at blk 0 (ptrFrags q')
  rw [ptrFrags_length] at this
  exact ⟨fp, by simp [ptrIncPend, this], setMem_revert hb (ptrFrags_length _)⟩

/-- **The steps of the node**: the store, made or deferred, or the read
made early and held. -/
theorem PCpd.red_node (h : PCpd X m lhs rhs sub sz b al q y q') {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : PE X m rhs kr) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.ptrCompoundAssign lhs rhs sz sub) ty [kl, kr]) m r' m') :
    (∃ fp, r' = .val (.ptr q') fp ∧ m' = storePtrMem m b 0 q') ∨
      (∃ fp, r' = .pend (ptrIncPend b q') (.val (.ptr q') fp) ∧ m' = m) ∨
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
theorem PCpd.red_held (h : PCpd X m lhs rhs sub sz b al q y q') {ty : QualType} {kr : RExpr}
    (hr : PE X m rhs kr) {blk : Block} (hb : m.blocks b = some blk) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.ptrCompoundAssign lhs rhs sz sub) ty
      [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 8)) []]) m r' m') :
    (∃ fp, r' = .val (.ptr q') fp ∧ m' = storePtrMem m b 0 q') ∨
      (∃ fp, r' = .pend (ptrIncPend b q') (.val (.ptr q') fp) ∧ m' = m) := by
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
theorem PCpd.not_redUB (h : PCpd X m lhs rhs sub sz b al q y q') {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : PE X m rhs kr) :
    ¬ RedUB X (.op (.ptrCompoundAssign lhs rhs sz sub) ty [kl, kr]) m := by
  have hcell := h.cell
  have hslot := h.slot
  obtain ⟨rr, t, l, rfl, hb, hdv, htv, ha⟩ := h.var
  intro hu
  cases hu with
  | placed hrm hs hn =>
    obtain ⟨v, fp, m', hred⟩ := h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp))
      (shapeLE_revealMore hrm) (cellsLE_revealMore hrm).2 (slotAt_revealMore hrm hslot)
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
theorem PCpd.not_redUB_held (h : PCpd X m lhs rhs sub sz b al q y q') {ty : QualType} {kr : RExpr}
    (hr : PE X m rhs kr) {blk : Block} (hb : m.blocks b = some blk) :
    ¬ RedUB X (.op (.ptrCompoundAssign lhs rhs sz sub) ty
      [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 8)) []]) m := by
  intro hu
  cases hu with
  | placed hrm hs hn =>
    exact hn (h.red_exists_held hr (hs.1 _ (by simp)) hb (shapeLE_revealMore hrm) (cellsLE_revealMore hrm).2 (slotAt_revealMore hrm h.slot))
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

theorem PCpd.inert_node (h : PCpd ⟨L, a⟩ m lhs rhs sub sz b al q y q') {ty : QualType} {kl kr : RExpr}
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
      obtain ⟨_, _, _, hred⟩ := h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp)) (fun _ => .refl _ _) (ChoiceLE.refl _) h.slot
      exact ⟨_, _, hred⟩ }

theorem PCpd.inert_held (h : PCpd ⟨L, a⟩ m lhs rhs sub sz b al q y q') {ty : QualType} {kr : RExpr}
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
  slice := fun hs => h.red_exists_held hr (hs.1 _ (by simp)) hb (fun _ => .refl _ _) (ChoiceLE.refl _) h.slot

/-- A pending store into a pointer slot is inert. -/
theorem inert_ptrPend {M : Mem} {b al : Nat} (hs : SlotAt M b 0 8 al) {w : Ptr} {e : RExpr} :
    Inert L a M (.pend (ptrIncPend b w) e) := by
  have hfire : ∀ m₁, SlotAt m₁ b 0 8 al → ∃ r' m', Red ⟨L, a⟩ (.pend (ptrIncPend b w) e) m₁ r' m' := by
    intro m₁ hc
    obtain ⟨blk, hb, hok, -⟩ := hc
    exact ⟨_, _, .pendFire (by simpa [ptrIncPend] using hb) hok.2.1⟩
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ h; cases h
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intros; simp_all
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm _ hn => exact hn (hfire _ (slotAt_revealMore hrm hs))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ hs }

/-- A pending store into a pointer slot fires: the pointer stored. -/
theorem red_ptrPend {M : Mem} {b al : Nat} (hs : SlotAt M b 0 8 al) {w : Ptr} {e r' : RExpr} {M' : Mem}
    (hred : Red ⟨L, a⟩ (.pend (ptrIncPend b w) e) M r' M') : r' = e ∧ M' = storePtrMem M b 0 w := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', -, -⟩ := hs
    simp only [ptrIncPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [setMem, hb', ptrIncPend]⟩

/-- **The forms of `p += n`, `p -= n`** (`PCS`). -/
theorem PCpd.forms (ha : PCpd ⟨L, a⟩ m lhs rhs sub sz b al q y q') {ty : QualType} {cat : ValueCat} {loc : SrcPos} :
    Forms L a (PCS ⟨L, a⟩ m lhs rhs sz sub ty cat loc b q') (cpdW lhs rhs) where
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
      | here => exact inert_ptrPend ha.slot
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
      | here => exact inert_ptrPend ha.slot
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
        obtain ⟨rfl, rfl⟩ := red_ptrPend ha.slot hred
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
          obtain ⟨_, _, _, hred⟩ := ha.red_exists (ty := ty) hl hr (by simp [hdl]) (by simp [hdr]) (fun _ => .refl _ _) (ChoiceLE.refl _)
            ha.slot
          exact ⟨_, _, _, _, .here, hred, rfl⟩
    | @held kr blk hr hb =>
      cases hdr : kr.done with
      | none =>
        obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hr hdr
        exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, he₀.not_builtin⟩
      | some _ =>
        obtain ⟨_, _, hred⟩ := ha.red_exists_held (ty := ty) hr (by simp [hdr]) hb (fun _ => .refl _ _) (ChoiceLE.refl _) ha.slot
        exact ⟨_, _, _, _, .here, hred, rfl⟩
    | pend =>
      obtain ⟨blk, hb, hok, -⟩ := ha.slot
      exact ⟨_, _, _, _, .here, .pendFire (by simpa [ptrIncPend] using hb) hok.2.1, rfl⟩
    | done => simp [RExpr.done] at hd

/-- The done forms: the new pointer, stored. -/
theorem PCS.done_inv {ty : QualType} {cat : ValueCat} {loc : SrcPos} {w : Ptr} {e : RExpr} {M : Mem}
    (h : PCS ⟨L, a⟩ m lhs rhs sz sub ty cat loc b w e M) (hd : e.done.isSome) :
    ∃ fp, e = .val (.ptr w) fp ∧ M = storePtrMem m b 0 w := by
  cases h with
  | done => exact ⟨_, rfl, rfl⟩
  | _ => simp [RExpr.done] at hd

/-- **`p += n`, `p -= n` evaluates silently** to the new pointer, stored. -/
theorem exec_ptrCompound {E : EnvSpec} {log : List Event} (ha : PCpd ⟨L, a⟩ m lhs rhs sub sz b al q y q')
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {c : ExprCont} {kc : Cont} {stk : List Frame} (hc : NotAsm c) :
    Exec L E log (fun st => ∃ fp, st = .expr (.val (.ptr q') fp) c kc a stk (storePtrMem m b 0 q'))
      (.expr (.src (.mk (.ptrCompoundAssign lhs rhs sz sub) ty cat loc)) c kc a stk m) :=
  (ha.forms.exec (E := E) (log := log) hc (k := kc) (stk := stk) _ _ .src).mono fun _ ⟨_, _, he, hF, hd⟩ => by
    obtain ⟨fp, rfl, rfl⟩ := hF.done_inv hd
    exact ⟨fp, he⟩

/-- **A pointer compound assignment statement** (`p += n;`, `p -= n;`). -/
theorem exec_ptrCompoundStmt {E : EnvSpec} {log : List Event} {Q : State → Prop} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {k : Cont} {stk : List Frame} (ha : PCpd ⟨L, a⟩ m lhs rhs sub sz b al q y q')
    (h : Exec L E log Q (.stmt .null k a stk (storePtrMem m b 0 q'))) :
    Exec L E log Q (.stmt (.expr (.mk (.ptrCompoundAssign lhs rhs sz sub) ty cat loc)) k a stk m) :=
  only_exprS.exec <| (exec_ptrCompound ha notAsm_discard).bind fun _ ⟨_, he⟩ => he ▸ only_discardV.exec h

/-- **A `for` step that is a pointer compound assignment** (`p += n`). -/
theorem exec_nullForPtrCompound {E : EnvSpec} {log : List Event} {Q : State → Prop} {cnd : Option Ast.Expr}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {body : Stmt} {i : ForInit} {k : Cont} {stk : List Frame}
    (ha : PCpd ⟨L, a⟩ m lhs rhs sub sz b al q y q')
    (h : Exec L E log Q (.stmt (.for cnd (some (.mk (.ptrCompoundAssign lhs rhs sz sub) ty cat loc)) body i) k a stk
      (storePtrMem m b 0 q'))) :
    Exec L E log Q (.stmt .null (.loopFor cnd (some (.mk (.ptrCompoundAssign lhs rhs sz sub) ty cat loc)) body i k)
      a stk m) :=
  exec_nullForStep (exec_ptrCompound ha notAsm_forStep) fun _ ⟨fp, he⟩ => ⟨_, fp, _, he, h⟩

end

end VerifiedCC.Logic
