/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.AssignLv

/-!
# An assignment to a pointer variable whose right operand is not pure

The pointer analogue of `AsgVar` (`TrackerTheorems.Logic.CallArg`):
`x = e` for a non-volatile variable `x` of pointer type whose object is
the slot `b` (`AsgPVar`), and a right operand `e` that is not a pending
store as it is evaluated and, once done, is the pointer `q` with a
footprint of reads (`RhsP`), such as `(T *)malloc(n)` after the call has
returned. The node's steps store `q`'s fragments into the slot
(`storePtrMem m b 0 q`) or defer that store (`asgPPend`), and the node
and the pending store are inert.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- The left operand of `lhs = …`: a non-volatile pointer variable whose
object is the writable slot `b`, accessed with chunk `.ptr` and alignment
`al`. -/
structure AsgPVar (X : Ctx) (m : Mem) (lhs : Ast.Expr) (b al : Nat) : Prop where
  var : ∃ r t l, lhs = .mk (.var r) t .lvalue l ∧ refBlock X r = some b ∧ ptrTy t = true ∧ declVol X r = false ∧
    accessOf X.L.target (X.L.enums X.act.unit) t = some (.ptr, al)
  slot : SlotAt m b 0 8 al

/-- The right operand of a pointer assignment as it is evaluated: not a
pending store, and, once done, the pointer `q` with a footprint of
reads. -/
def RhsP (q : Ptr) (kr : RExpr) : Prop :=
  (∀ st e, kr ≠ .pend st e) ∧ ∀ f, kr.done = some f → kr = .val (.ptr q) f ∧ Reads f

/-- The write of the assignment. -/
def asgPTouch (lhs : Ast.Expr) (b : Nat) : Touch := ⟨true, b, 0, 8, false, false, lvRepr lhs, .plain⟩

/-- The pending store of the assignment (`Red.defer`). -/
def asgPPend (b : Nat) (q : Ptr) : PendStore := ⟨b, 0, ptrFrags q, false⟩

section
variable {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {b al : Nat} {q : Ptr}

theorem AsgPVar.of_blocks {m' : Mem} (h : AsgPVar X m lhs b al) (hb : m'.blocks b = m.blocks b) :
    AsgPVar X m' lhs b al :=
  ⟨h.var, by obtain ⟨blk, hb', hok, hw⟩ := h.slot; exact ⟨blk, hb.trans hb', hok, hw⟩⟩

theorem AsgPVar.red_val (h : AsgPVar X m lhs b al) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : RhsP q kr) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m (.val v' fp') m') :
    v' = .ptr q ∧ m' = storePtrMem m b 0 q ∧ fp'.getLast? = some (asgPTouch lhs b) ∧ Reads fp'.dropLast := by
  have hslot := h.slot
  obtain ⟨r, t, l, rfl, hb, hpt, hdv, ha⟩ := h.var
  obtain ⟨pq, hpq, htv⟩ := ptrTy_ty hpt
  cases hred
  all_goals first
    | (simp [Ast.Expr.ty, htv] at *; done)
    | (simp [Ast.Expr.ty, hpq] at *; done)
    | (cases hl; done)
    | skip
  have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) (Expr.mk _ t _ _).ty = some _›
  have hst := ‹m.Store _ _ _ _ _ _ _›
  simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at hacc
  obtain ⟨rfl, rfl⟩ := hacc
  obtain ⟨b'', hb'', hkl⟩ := hl.var_done (by simp [RExpr.done])
  rw [hb] at hb''; cases hb''; cases hkl
  obtain ⟨hkr, hf⟩ := hr.2 _ rfl
  cases hkr
  obtain ⟨rfl, rfl, rfl⟩ := store_ptrCell_inv hslot hst
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [asgPTouch, Chunk.size, MemberRepr, memberPath, touchKindAt, rootedLv, touchKind, isPartLv, lvThrough,
      Chunk.isCplx]
  · simpa using hf

/-- **The steps of the node**: the store, made or deferred. -/
theorem AsgPVar.red_node (h : AsgPVar X m lhs b al) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : RhsP q kr) {r' : RExpr} {m' : Mem} (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m r' m') :
    (∃ fp, r' = .val (.ptr q) fp ∧ m' = storePtrMem m b 0 q) ∨
      (∃ fp, r' = .pend (asgPPend b q) (.val (.ptr q) fp) ∧ m' = m) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := h.red_val hl hr hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl', -⟩ := h.red_val hl hr hin
      rw [hl'] at hlast
      cases hlast
      obtain ⟨blk, hb, -⟩ := h.slot
      have hlen := ptrFrags_length q
      simp only [asgPTouch] at hb₁ hb₂ ⊢
      rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
      rw [setMem_blocks_self hb] at hb₂
      have hbe := Option.some.inj hb₂; subst hbe
      refine .inr ⟨fp₀, ?_, ?_⟩
      · have := getBytes_setBytes_at blk 0 (ptrFrags q)
        rw [hlen] at this
        simp [asgPPend, this, rmwNode]
      · exact setMem_revert hb hlen
    | @pendLift _ _ _ i _ _ _ _ hk =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact absurd hl PE.not_pend
      | 1, hk => simp at hk; exact (hr.1 _ _ hk).elim
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .op _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- The node with its operands done has a step, in any memory where the
slot is one. -/
theorem AsgPVar.red_exists (h : AsgPVar X m lhs b al) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : RhsP q kr) (hdl : kl.done.isSome) (hdr : kr.done.isSome) {m₁ : Mem} (hs : SlotAt m₁ b 0 8 al) :
    ∃ r' m', Red X (.op (.assign lhs rhs) ty [kl, kr]) m₁ r' m' := by
  obtain ⟨r, t, l, rfl, hb, hpt, hdv, ha⟩ := h.var
  obtain ⟨pq, hpq, htv⟩ := ptrTy_ty hpt
  obtain ⟨b', hb', rfl⟩ := hl.var_done hdl
  rw [hb] at hb'; cases hb'
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hdr
  obtain ⟨rfl, hfr⟩ := hr.2 f hf
  exact ⟨_, _, .assign (by simpa [Ast.Expr.ty] using htv) (by simpa [Ast.Expr.ty] using ha)
    (noConflict_reads (by simp [reads_nil, hfr])) (store_ptrCell hs q) (not_writeClash_reads (by simpa using hfr) _)⟩

/-- **The node is not undefined.** -/
theorem AsgPVar.not_redUB (h : AsgPVar X m lhs b al) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : RhsP q kr) : ¬ RedUB X (.op (.assign lhs rhs) ty [kl, kr]) m := by
  have hslot := h.slot
  obtain ⟨r, t, l, rfl, hb, hpt, hdv, ha⟩ := h.var
  obtain ⟨pq, hpq, htv⟩ := ptrTy_ty hpt
  intro hu
  cases hu with
  | placed hrm hs hn =>
    exact hn (h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp)) (slotAt_revealMore hrm hslot))
  | picked _ hrc =>
    obtain ⟨_, _, _, _, hrt, -⟩ := hrc
    simp [readTarget] at hrt
  | volObj hacc htv' hen hva hres hb₁ hvt hs =>
    rcases hl.var_cases with rfl | ⟨b', hb', rfl⟩
    · simp [accessed] at hacc
    rw [hb] at hb'; cases hb'
    cases kr <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    subst hbe
    exact not_volTouch (by simpa using namedObj_var hdv) (hslot.nonvol hb₁) hvt
  | volCplxStore hvol => simp [Ast.Expr.ty, htv] at hvol
  | nullptrAccess hn =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [NullptrRedex, Ast.Expr.ty, hpq] at hn
  | bitField _ hbf => cases hbf; cases hl
  | volBitField hba => rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [bfAccessed] at hba
  | volAgg hacc _ _ htc =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩
    · simp [accessed] at hacc
    cases kr <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    simp [Ast.Expr.ty, hpq] at htc
  | earlyRead hl' => simp [compoundLhs] at hl'
  | earlyVolObj hl' => simp [compoundLhs] at hl'
  | volVa hva => simp [vaAccessed] at hva

theorem AsgPVar.inert_node {L : Linked} {a : Act} (h : AsgPVar ⟨L, a⟩ m lhs b al) {ty : QualType} {kl kr : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) (hr : RhsP q kr) : Inert L a m (.op (.assign lhs rhs) ty [kl, kr]) := by
  have h' := h
  obtain ⟨r, t, l, rfl, hb, hpt, hdv, ha⟩ := h.var
  obtain ⟨pq, hpq, htv⟩ := ptrTy_ty hpt
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by
      intro _ _ _ _ hv
      cases hv with
      | store hvol => simp [Ast.Expr.ty, htv] at hvol
    notVolRedex := by
      rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [VolRedex, Ast.Expr.ty, htv]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn, Ast.Expr.ty, hpq] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := h'.not_redUB hl hr
    slice := fun hs => h'.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp)) h'.slot }

theorem AsgPVar.red_pend {L : Linked} {a : Act} (h : AsgPVar ⟨L, a⟩ m lhs b al) {fp : Footprint} {r' : RExpr}
    {m' : Mem} (hred : Red ⟨L, a⟩ (.pend (asgPPend b q) (.val (.ptr q) fp)) m r' m') :
    r' = .val (.ptr q) fp ∧ m' = storePtrMem m b 0 q := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', -⟩ := h.slot
    simp only [asgPPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [setMem, hb', asgPPend]⟩

theorem AsgPVar.inert_pend {L : Linked} {a : Act} (h : AsgPVar ⟨L, a⟩ m lhs b al) {fp : Footprint} :
    Inert L a m (.pend (asgPPend b q) (.val (.ptr q) fp)) := by
  have hfire : ∀ m₁, SlotAt m₁ b 0 8 al →
      ∃ r' m', Red ⟨L, a⟩ (.pend (asgPPend b q) (.val (.ptr q) fp)) m₁ r' m' := by
    intro m₁ hs
    obtain ⟨blk, hb, hok, -⟩ := hs
    exact ⟨_, _, .pendFire (by simpa [asgPPend] using hb) hok.2.1⟩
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
      | placed hrm _ hn => exact hn (hfire _ (slotAt_revealMore hrm h.slot))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ h.slot }

end

end VerifiedCC.Logic
