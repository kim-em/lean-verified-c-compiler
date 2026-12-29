/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.MallocCtx
import TrackerTheorems.VCG.HeapAssign
import TrackerTheorems.VCG.CallAsgCmp
import TrackerTheorems.VCG.AmbNull
import TrackerTheorems.VCG.AsgPtrVar
import TrackerTheorems.VCG.ReachCond
import TrackerTheorems.Logic.Observed
import VerifiedCCLogic.IncAsg
import TrackerTheorems.Logic.CallValR

/-!
# `(x = (T *)malloc(e)) == NULL`

The condition nauty's allocator macro `DYNALLOC1` tests. lean-cc's
frontend gives it as a pointer comparison `A == N` whose left operand is
the assignment `A` of the conversion `C` of the call `G` of `malloc` to
a pointer variable `x`, and whose right operand `N` is `NULL`
(`NullE`: `0` converted twice by `nullToPointer`).

* The target is read through a list of heap cells `Es` (`AsgHL`, `RRel`):
  none for a pointer variable; for `x->f` in
  `if ((x = malloc(..)) == NULL || (x->f = malloc(..)) == NULL)`, the cell
  of `x`'s slot, holding the pointer the first allocation returned (the
  member `f` itself lies in that allocated block). The run's memory changes
  are bounded by the closure of `Es`'s commits (`MStar`).
* Before the call (`CPre`, `APreH`, `EPre`): the source, or the nodes with
  `x` and `N` partly evaluated and the call as it is evaluated
  (`CallG`), under any wrapper free of pending stores. Every execution
  makes the call (`reach_mallocCtxM`).
* After the return of the pointer `q` (`AKH`, `ANPost`): the conversion's node
  over `q`, the assignment's node, its pending store under the
  comparison or lifted into the wrapper, the comparison of `q` with `N`, and
  its value. The store may be made before or after the comparison.
  The comparison of a successful `malloc`'s pointer with null is false
  (`NullFacts`: for the block pointer, `NullFacts.blk`; for the
  ambiguous pointer `Mem.IntToPtr.two` may give, of two live blocks,
  `NullFacts.amb`, the observation `ObsCon.nullAmbR`'s).
* `reach_allocNullW`: under a wrapper `w`, every execution in which the call
  returns a pointer (under `malloc`'s contract) ends with the comparison's
  value 0, the store still pending in the wrapper or made.
  `OpReach.allocNull` gives it as an operand. `reach_allocNullS` and
  `reach_allocNullG` are the instance with no wrapper and no cell: every
  such execution stores `q` into `x` and ends with the comparison's value 0,
  the memory the store's with the comparison's observation added
  (`Observed`). `reach_iteAllocNull`: the `if` statement on it takes its
  `else` branch.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### The syntax -/

/-- `NULL` as the frontend gives it: `0` converted to a pointer type
twice by `nullToPointer`. -/
def NullE (N : Ast.Expr) : Prop :=
  ∃ (ti : QualType) (ci : ValueCat) (li : SrcPos) (c₁ f₁ : Bool) (r₁ : List ConvKind) (tv : QualType) (cv : ValueCat)
    (lv : SrcPos) (c₂ f₂ : Bool) (r₂ : List ConvKind) (tn : QualType) (cn : ValueCat) (ln : SrcPos),
    N = .mk (.conv .nullToPointer (.mk (.conv .nullToPointer (.mk (.intConst 0) ti ci li) c₁ f₁ r₁) tv cv lv) c₂ f₂ r₂)
      tn cn ln ∧ ptrDst tv.ty = true ∧ ptrDst tn.ty = true

section
variable (lhs f : Ast.Expr) (es : Array Ast.Expr) (fty : FunType) (gen : Bool) (tyg : QualType) (catg : ValueCat)
  (lg : SrcPos) (cst fe' : Bool) (rp : List ConvKind) (tC : QualType) (catC : ValueCat) (lC : SrcPos)
  (tA : QualType) (catA : ValueCat) (lA : SrcPos) (N : Ast.Expr) (fe : Bool) (ty : QualType) (cat : ValueCat)
  (loc : SrcPos)

/-- The conversion `(T *)malloc(…)`. -/
abbrev convGE : Ast.Expr := .mk (.conv .pointerToPointer (callGE f es fty gen tyg catg lg) cst fe' rp) tC catC lC

/-- The assignment `x = (T *)malloc(…)`. -/
abbrev asgCE : Ast.Expr := .mk (.assign lhs (convGE f es fty gen tyg catg lg cst fe' rp tC catC lC)) tA catA lA

/-- **`(x = (T *)malloc(…)) == N`.** -/
abbrev allocNullE : Ast.Expr :=
  .mk (.cmp .eq .pointer (asgCE lhs f es fty gen tyg catg lg cst fe' rp tC catC lC tA catA lA) N fe) ty cat loc
end

/-! ### `NULL` -/

section
variable {X : Ctx} {N : Ast.Expr}

theorem NullE.ptrVal (h : NullE N) (m : Mem) : ptrVal X m N = some (.addr 0) := by
  obtain ⟨ti, ci, li, c₁, f₁, r₁, tv, cv, lv, c₂, f₂, r₂, tn, cn, ln, rfl, hv, hn⟩ := h
  simp [Logic.ptrVal, pureVal, hv, hn]

theorem NullE.agree (h : NullE N) (m m' : Mem) : ∀ e₀, Sub e₀ N → ValsAgree X m' m e₀ := by
  obtain ⟨ti, ci, li, c₁, f₁, r₁, tv, cv, lv, c₂, f₂, r₂, tn, cn, ln, rfl, hv, hn⟩ := h
  intro e₀ hs
  rcases hs with _ | ⟨hs, hk⟩
  · simp [ValsAgree, Logic.ptrVal, pureVal, locVal]
  · cases hk
    rcases hs with _ | ⟨hs, hk⟩
    · simp [ValsAgree, Logic.ptrVal, pureVal, locVal]
    · cases hk
      rcases hs with _ | ⟨hs, hk⟩
      · simp [ValsAgree, Logic.ptrVal, pureVal, locVal]
      · cases hk

/-- **`NULL`'s forms do not depend on the memory.** -/
theorem NullE.pe (h : NullE N) {m m' : Mem} {k : RExpr} (hk : PE X m N k) : PE X m' N k :=
  hk.agree (h.agree m m')

theorem NullE.loadsAvoid (h : NullE N) (m : Mem) (bx : BlockId) : LoadsAvoid X m bx N := by
  obtain ⟨ti, ci, li, c₁, f₁, r₁, tv, cv, lv, c₂, f₂, r₂, tn, cn, ln, rfl, hv, hn⟩ := h
  intro s cst fe rp ty cat loc hs
  rcases hs with _ | ⟨hs, hk⟩
  cases hk
  rcases hs with _ | ⟨hs, hk⟩
  cases hk
  rcases hs with _ | ⟨hs, hk⟩
  cases hk

/-- `NULL` done is the null pointer. -/
theorem NullE.done (h : NullE N) {m : Mem} {k : RExpr} (hk : PE X m N k) {fp : Footprint} (hd : k.done = some fp) :
    k = .val (.ptr (.addr 0)) fp ∧ Reads fp := by
  obtain ⟨q, fp', hq, hf, rfl⟩ := hk.done_ptr (by simp [hd]) (by simp [h.ptrVal m])
  rw [h.ptrVal m] at hq; cases hq
  simp [RExpr.done] at hd; subst hd
  exact ⟨rfl, hf⟩

theorem NullE.src (h : NullE N) (m : Mem) : PE X m N (.src N) := .src (.inr (.inr (.inl (by simp [h.ptrVal m]))))

end

/-! ### The nodes -/

section
variable {X : Ctx} {m m' : Mem} {G : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {tC : QualType} {r' : RExpr}

/-- **The conversion of a pointer has one step**, keeping it. -/
theorem red_pconv_val {q : Ptr} {fp : Footprint}
    (h : Red X (.op (.conv .pointerToPointer G cst fe rp) tC [.val (.ptr q) fp]) m r' m') :
    r' = .val (.ptr q) fp ∧ m' = m := by
  cases h with
  | conv hc =>
    cases hc with
    | ptrToPtr => exact ⟨rfl, rfl⟩
    | _ => simp_all
  | convQualImplicit => exact ⟨rfl, rfl⟩
  | pendLift _ hi =>
    rcases List.getElem?_eq_some_iff.mp hi with ⟨hlt, hget⟩
    simp at hlt; subst hlt
    simp at hget
  | _ => simp_all [storeLhs, Ast.Expr.ty]

/-- The conversion's node has no step before its operand is done. -/
theorem not_red_pconv {k : RExpr} (hd : k.done = none) (hk : ∀ st r, k ≠ .pend st r)
    (h : Red X (.op (.conv .pointerToPointer G cst fe rp) tC [k]) m r' m') : False := by
  cases h with
  | pendLift _ hi =>
    rcases List.getElem?_eq_some_iff.mp hi with ⟨hlt, hget⟩
    simp at hlt; subst hlt
    exact hk _ _ (by simpa using hget)
  | _ => simp_all [storeLhs, Ast.Expr.ty, RExpr.done]

end

section
variable {L : Linked} {a : Act} {m : Mem} {G : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {tC : QualType}

/-- **The conversion's node is inert** for a conversion from `void *` to
a pointer type, its operand a pointer once it is a value. -/
theorem inert_pconv {k : RExpr} (hvd : fromVoidPtr G.ty.ty = true) (htC : ∃ q, tC.ty = .pointer q)
    (hk : ∀ st r, k ≠ .pend st r) (hv : ∀ v fp, k = .val v fp → ∃ p, v = .ptr p) (hl : ∀ p fp, k ≠ .loc p fp) :
    Inert L a m (.op (.conv .pointerToPointer G cst fe rp) tC [k]) := by
  obtain ⟨qc, hqc⟩ := htC
  have hred : ∀ m₁, RedInSlice L.target (L.enums a.unit) (.op (.conv .pointerToPointer G cst fe rp) tC [k]) →
      ∃ r' m', Red ⟨L, a⟩ (.op (.conv .pointerToPointer G cst fe rp) tC [k]) m₁ r' m' := by
    intro m₁ hs
    simp only [RedInSlice, List.mem_singleton, forall_eq] at hs
    obtain ⟨hd, -⟩ := hs
    cases k with
    | val v fp => obtain ⟨p, rfl⟩ := hv v fp rfl; exact ⟨_, _, .conv (.ptrToPtr hqc (.inl hvd))⟩
    | loc p fp => exact (hl p fp rfl).elim
    | _ => simp [RExpr.done] at hd
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ h; cases h
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intro _ _ _ h; cases h; simp [AggNodeIn]
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro h
      cases h with
      | placed _ hs hn => exact hn (hred _ hs)
      | picked _ _ _ hs hn => exact hn (hred _ hs)
      | bitField _ hbf => cases hbf
      | _ => simp_all [NullptrRedex, accessed, bfAccessed, vaAccessed]
    slice := fun hs => hred _ hs }

end

section
variable {X : Ctx} {m m' : Mem} {o : CmpOp} {kc : CmpKind} {A B : Ast.Expr} {fe : Bool} {ty : QualType} {r' : RExpr}

/-- The comparison's node has no step before both operands are done,
neither a pending store. -/
theorem not_red_cmp {kA kN : RExpr} (hd : kA.done = none ∨ kN.done = none) (hA : ∀ st e, kA ≠ .pend st e)
    (hN : ∀ st e, kN ≠ .pend st e) (h : Red X (.op (.cmp o kc A B fe) ty [kA, kN]) m r' m') : False := by
  cases h with
  | @pendLift _ _ _ i _ _ _ _ hi =>
    match i, hi with
    | 0, hi => simp at hi; exact hA _ _ hi
    | 1, hi => simp at hi; exact hN _ _ hi
  | _ => simp_all [storeLhs, RExpr.done, compoundLhs, vmStride]

/-- The comparison's node over a pending store lifts it. -/
theorem red_cmp_pend {st : PendStore} {e kN : RExpr} (hN : ∀ st e, kN ≠ .pend st e)
    (h : Red X (.op (.cmp o kc A B fe) ty [.pend st e, kN]) m r' m') :
    r' = .pend st (.op (.cmp o kc A B fe) ty [e, kN]) ∧ m' = m := by
  cases h with
  | @pendLift _ _ _ i _ _ _ _ hi =>
    match i, hi with
    | 0, hi => simp at hi; obtain ⟨rfl, rfl⟩ := hi; exact ⟨rfl, rfl⟩
    | 1, hi => simp at hi; exact (hN _ _ hi).elim
  | _ => simp_all [storeLhs, compoundLhs, vmStride]

/-- **The pointer comparison `==`**: `Red.ptrEq`'s step. -/
theorem red_cmp_ptr {p q : Ptr} {f₁ f₂ : Footprint}
    (h : Red X (.op (.cmp .eq .pointer A B fe) ty [.val (.ptr p) f₁, .val (.ptr q) f₂]) m r' m') :
    ∃ r, m.PtrEq (m.norm p) (m.norm q) r ∧ r' = .val (.int (if r then 1 else 0)) (f₁ ++ f₂) ∧
      m' = m.observe (m.norm p) (m.norm q) r := by
  cases h with
  | @ptrEq _ _ _ _ _ _ _ _ _ _ r _ _ hpe => exact ⟨_, hpe, by cases r <;> rfl, rfl⟩
  | ptrRel ho => simp at ho
  | cmpFlt hf => simp [cmpFltOf] at hf
  | cmpCplx => simp_all [cmpCplxOf]
  | @pendLift _ _ _ i _ _ _ _ hi =>
    match i, hi with
    | 0, hi => simp at hi
    | 1, hi => simp at hi
  | _ => simp_all [vmStride]

end

section
variable {L : Linked} {a : Act} {m : Mem} {o : CmpOp} {kc : CmpKind} {A B : Ast.Expr} {fe : Bool} {ty : QualType}

/-- **The comparison's node is inert** when, with its operands done, it
has a step in every memory with more addresses revealed. -/
theorem inert_cmp {kA kN : RExpr}
    (hex : ∀ m₁, Mem.RevealMore m m₁ → (∀ k ∈ [kA, kN], k.done.isSome) →
      ∃ r' m', Red ⟨L, a⟩ (.op (.cmp o kc A B fe) ty [kA, kN]) m₁ r' m') :
    Inert L a m (.op (.cmp o kc A B fe) ty [kA, kN]) := by
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intro _ _ _ he hagg; cases he; simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm hs hn => exact hn (hex _ hrm hs.1)
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
      | earlyRead hl => simp [compoundLhs] at hl
      | earlyVolObj hl => simp [compoundLhs] at hl
    slice := fun hs => hex _ .refl hs.1 }

/-- Before its left operand is done, the comparison's node is inert. -/
theorem inert_cmp_pre {kA kN : RExpr} (hd : kA.done = none) :
    Inert L a m (.op (.cmp o kc A B fe) ty [kA, kN]) :=
  inert_cmp fun _ _ hk => by simp [hd] at hk

end

/-! ### The pending store, over any expression -/

section
variable {L : Linked} {a : Act} {m : Mem} {lhs : Ast.Expr} {b al : Nat} {q : Ptr}

theorem _root_.VerifiedCC.Logic.AsgPVar.red_pendE (h : AsgPVar ⟨L, a⟩ m lhs b al) {e r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.pend (asgPPend b q) e) m r' m') : r' = e ∧ m' = storePtrMem m b 0 q := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', -⟩ := h.slot
    simp only [asgPPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [setMem, hb', asgPPend]⟩

theorem _root_.VerifiedCC.Logic.AsgPVar.inert_pendE (h : AsgPVar ⟨L, a⟩ m lhs b al) {e : RExpr} :
    Inert L a m (.pend (asgPPend b q) e) := by
  have hfire : ∀ m₁, SlotAt m₁ b 0 8 al → ∃ r' m', Red ⟨L, a⟩ (.pend (asgPPend b q) e) m₁ r' m' := by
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

/-! ### Every redex inert -/

/-- Every redex of `r` is inert. -/
structure AllInert (L : Linked) (a : Act) (m : Mem) (r : RExpr) : Prop where
  plug : ∀ r₀ x r', Plug r r₀ x r' → Inert L a m r₀
  plugRet : ∀ r₀ x r', PlugRet r r₀ x r' → Inert L a m r₀

namespace AllInert
variable {L : Linked} {a : Act} {m : Mem}

theorem val {v : Val} {fp : Footprint} : AllInert L a m (.val v fp) where
  plug r₀ x r' h := by cases h; exact inert_val
  plugRet r₀ x r' h := by cases h; exact inert_val

theorem pe {e : Ast.Expr} {r : RExpr} (h : PE ⟨L, a⟩ m e r) : AllInert L a m r where
  plug r₀ x r' hp := by obtain ⟨e₀, he₀, -⟩ := plug_PE hp h; exact he₀.inert
  plugRet r₀ x r' hp := by obtain ⟨e₀, he₀⟩ := plugRet_PE hp h; exact he₀.inert

theorem op {n : ExprNode} {ty : QualType} {kids : List RExpr} (hr : Inert L a m (.op n ty kids))
    (hk : ∀ k ∈ kids, AllInert L a m k) : AllInert L a m (.op n ty kids) where
  plug r₀ x r' hp := by
    cases hp with
    | here => exact hr
    | kid hi hp' => exact (hk _ (List.mem_of_getElem? hi)).plug _ _ _ hp'
  plugRet r₀ x r' hp := by
    cases hp with
    | here => exact hr
    | kid hi hp' => exact (hk _ (List.mem_of_getElem? hi)).plugRet _ _ _ hp'

theorem pend {st : PendStore} {e : RExpr} (hr : Inert L a m (.pend st e)) (hk : AllInert L a m e) :
    AllInert L a m (.pend st e) where
  plug r₀ x r' hp := by
    cases hp with
    | here => exact hr
    | pend hp' => exact hk.plug _ _ _ hp'
  plugRet r₀ x r' hp := by
    cases hp with
    | here => exact hr
    | pend hp' => exact hk.plugRet _ _ _ hp'

theorem noCall {r : RExpr} (h : AllInert L a m r) {fn args fty gen ty kids x e'}
    (hp : Plug r (.op (.call fn args fty gen) ty kids) x e') : False :=
  (h.plug _ _ _ hp).notCall _ _ _ _ _ _ rfl

end AllInert

/-! ### The comparison with null -/

/-- **What the comparison of the pointer `q` with null needs, in the
memory `M` it is made in**: `Red.ptrEq` has an outcome in every memory
with more addresses revealed (so the comparison is not undefined,
`RedUB.placed`, and has a step), and every outcome in `M` is "unequal",
an observation that holds in every consistent placement (`ObsCon`). -/
def NullFacts (M : Mem) (q : Ptr) : Prop :=
  (∀ m₁, Mem.RevealMore M m₁ → ∃ r, m₁.PtrEq (m₁.norm q) (m₁.norm (.addr 0)) r) ∧
  ∀ r, M.PtrEq (M.norm q) (M.norm (.addr 0)) r →
    r = false ∧ ObsCon M ⟨(M.norm q).loc, (M.norm (.addr 0)).loc, false⟩

/-- **A pointer to the start of a live block not at address 0 is not
null.** -/
theorem NullFacts.blk {M : Mem} {b : BlockId} {blk : Block} {s : PtrSub} (hb : M.blocks b = some blk)
    (hal : blk.alive = true) (ha : ∀ x, blk.addr = some x → x ≠ 0) : NullFacts M (.blk b 0 s) := by
  have hlive : M.isAlive b := ⟨blk, hb, hal⟩
  have hn : nonNullB M b 0 = true := by
    unfold nonNullB
    cases e : blk.addr with
    | none => simp [hb, e]
    | some x => simpa [hb, e] using ha x e
  have hv : ptrEqVal M (.blk b 0 s) (.addr 0) = some false := by
    simp [ptrEqVal, aliveB_iff.mpr hlive, hn]
  refine ⟨fun m₁ hrm => ?_, fun r hr => ?_⟩
  · simpa [Mem.norm] using ptrEq_exists (livePtr_cellsLE (cellsLE_revealMore hrm) (p := .blk b 0 s) hlive)
      (q := .addr 0) trivial
  · simp only [Mem.norm] at hr ⊢
    exact ⟨ptrEqVal_det hv hr, ptrEqVal_obsCon hv⟩

/-- **An ambiguous pointer of two live blocks is not null**, in a sound
memory (`MemOK`, for `nonNullB`): every normal form is unequal to null
(`pe_ambNullR_ok`), and the observation is `ObsCon.nullAmbR`'s. -/
theorem NullFacts.amb {M : Mem} {b₁ b₂ : BlockId} {i : Nat} {s : PtrSub} (hok : MemOK M) (h₁ : M.isAlive b₁)
    (h₂ : M.isAlive b₂) : NullFacts M (.amb b₁ b₂ i s) := by
  have hv : ptrEqVal M (.amb b₁ b₂ i s) (.addr 0) = some false := pe_ambNullR_ok hok h₁ h₂
  have hv' := ptrEqVal_norm (m₁ := M) rfl hv
  refine ⟨fun m₁ hrm => ?_, fun r hr => ⟨ptrEqVal_det hv' hr, ptrEqVal_obsCon hv'⟩⟩
  obtain ⟨hl₁, hl₂⟩ := ptrEqVal_norm_live (cellsLE_revealMore hrm) hv
  exact ptrEq_exists hl₁ hl₂

/-! ### The syntax, bundled -/

/-- The syntax of `(x = (T *)malloc(…)) == N`. -/
structure ANS where
  lhs : Ast.Expr
  f : Ast.Expr
  es : Array Ast.Expr
  fty : FunType
  gen : Bool
  tyg : QualType
  catg : ValueCat
  lg : SrcPos
  cst : Bool
  fe' : Bool
  rp : List ConvKind
  tC : QualType
  catC : ValueCat
  lC : SrcPos
  tA : QualType
  catA : ValueCat
  lA : SrcPos
  N : Ast.Expr
  fe : Bool
  ty : QualType
  cat : ValueCat
  loc : SrcPos

namespace ANS
variable (S : ANS)

/-- The call `malloc(…)`. -/
abbrev G : Ast.Expr := callGE S.f S.es S.fty S.gen S.tyg S.catg S.lg
/-- The conversion. -/
abbrev C : Ast.Expr := convGE S.f S.es S.fty S.gen S.tyg S.catg S.lg S.cst S.fe' S.rp S.tC S.catC S.lC
/-- The assignment. -/
abbrev A : Ast.Expr :=
  asgCE S.lhs S.f S.es S.fty S.gen S.tyg S.catg S.lg S.cst S.fe' S.rp S.tC S.catC S.lC S.tA S.catA S.lA
/-- The comparison. -/
abbrev E : Ast.Expr :=
  allocNullE S.lhs S.f S.es S.fty S.gen S.tyg S.catg S.lg S.cst S.fe' S.rp S.tC S.catC S.lC S.tA S.catA S.lA S.N
    S.fe S.ty S.cat S.loc
/-- The conversion's node. -/
abbrev nC : ExprNode := .conv .pointerToPointer S.G S.cst S.fe' S.rp
/-- The assignment's node. -/
abbrev nA : ExprNode := .assign S.lhs S.C
/-- The comparison's node. -/
abbrev nE : ExprNode := .cmp .eq .pointer S.A S.N S.fe

end ANS

/-! ### Before the call -/

section
variable (X : Ctx) (m : Mem) (S : ANS) (bg bx : BlockId)

/-- The conversion before the call. -/
inductive CPre : RExpr → Prop
  | src : CPre (.src S.C)
  | node {kG} : CallG X m S.f S.es S.fty S.gen S.tyg S.catg S.lg bg kG → CPre (.op S.nC S.tC [kG])

/-- The assignment before the call. -/
inductive APre : RExpr → Prop
  | src : APre (.src S.A)
  | node {kx kC} : PE X m S.lhs kx → CPre X m S bg kC → APre (.op S.nA S.tA [kx, kC])

end

/-! ### After the return -/

section
variable (X : Ctx) (M : Mem) (S : ANS) (bx : BlockId) (q : Ptr)

/-- The assignment after the return of `q`. -/
inductive APost : RExpr → Prop
  | conv {kx fp} : PE X M S.lhs kx → Reads fp → APost (.op S.nA S.tA [kx, .op S.nC S.tC [.val (.ptr q) fp]])
  | val {kx fp} : PE X M S.lhs kx → Reads fp → APost (.op S.nA S.tA [kx, .val (.ptr q) fp])
  | pend {fp} : WAt bx fp → APost (.pend (asgPPend bx q) (.val (.ptr q) fp))

end

/-- The work left in the left operand after the return. -/
def νA : RExpr → Nat
  | .op _ _ [kx, kC] => μ kx + μ kC + 3
  | .pend _ _ => 2
  | _ => 0


/-! ### The assignment after the return -/

section
variable {L : Linked} {a : Act} {M : Mem} {S : ANS} {bx al : Nat} {q : Ptr}

theorem rhsP_conv {fp : Footprint} : RhsP q (.op S.nC S.tC [.val (.ptr q) fp]) := by
  unfold RhsP
  exact ⟨fun _ _ h => (by cases h), fun _ hf => by simp [RExpr.done] at hf⟩

theorem rhsP_val {fp : Footprint} (hf : Reads fp) : RhsP q (.val (.ptr q) fp) := by
  unfold RhsP
  exact ⟨fun _ _ h => (by cases h), fun f' hf' => by simp [RExpr.done] at hf'; subst hf'; exact ⟨rfl, hf⟩⟩

theorem not_red_val {X : Ctx} {v : Val} {fp : Footprint} {m m' : Mem} {r' : RExpr} (h : Red X (.val v fp) m r' m') :
    False := by cases h

theorem APost.not_done {k : RExpr} (h : APost ⟨L, a⟩ M S bx q k) : k.done = none := by cases h <;> rfl

theorem APost.wat {k : RExpr} (h : APost ⟨L, a⟩ M S bx q k) : WAt bx k.touched := by
  cases h with
  | conv hpe hf => exact wat_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe.reads hf)
  | val hpe hf => exact wat_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe.reads hf)
  | pend hf => simpa [RExpr.touched] using hf

theorem APost.nc {k : RExpr} (h : APost ⟨L, a⟩ M S bx q k) : ¬ ExprConflict k := by
  cases h with
  | conv hpe hf =>
    exact not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe.reads hf)
  | val hpe hf =>
    exact not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe.reads hf)
  | pend => exact not_exprConflict_pend

theorem APost.νA_pos {k : RExpr} (h : APost ⟨L, a⟩ M S bx q k) : 0 < νA k := by
  cases h <;> simp [νA]

variable (hlv : AsgPVar ⟨L, a⟩ M S.lhs bx al)
include hlv

theorem APost.allInert {k : RExpr} (h : APost ⟨L, a⟩ M S bx q k) (hvd : fromVoidPtr S.tyg.ty = true)
    (htC : ∃ t, S.tC.ty = .pointer t) : AllInert L a M k := by
  cases h with
  | conv hpe hf =>
    refine .op (hlv.inert_node hpe rhsP_conv) fun k hk => ?_
    simp at hk; rcases hk with rfl | rfl
    · exact .pe hpe
    · exact .op (inert_pconv hvd htC (fun _ _ h => by cases h) (fun v fp h => by cases h; exact ⟨_, rfl⟩)
        (fun _ _ h => by cases h)) fun k hk => by simp at hk; subst hk; exact .val
  | val hpe hf =>
    refine .op (hlv.inert_node hpe (rhsP_val hf)) fun k hk => ?_
    simp at hk; rcases hk with rfl | rfl
    · exact .pe hpe
    · exact .val
  | pend hf => exact .pend hlv.inert_pendE .val

theorem APost.progress {k : RExpr} (h : APost ⟨L, a⟩ M S bx q k) (hvd : fromVoidPtr S.tyg.ty = true)
    (htC : ∃ t, S.tC.ty = .pointer t) :
    ∃ r₀ x k' m', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ M x m' := by
  obtain ⟨tq, htq⟩ := htC
  cases h with
  | @conv kx fp hpe hf =>
    cases hdl : kx.done with
    | none =>
      obtain ⟨r₀, y, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hpe hdl
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, he₀.not_builtin, hred⟩
    | some _ =>
      exact ⟨_, _, _, _, .kid (i := 1) rfl .here, rfl, .conv (.ptrToPtr htq (.inl hvd))⟩
  | @val kx fp hpe hf =>
    cases hdl : kx.done with
    | none =>
      obtain ⟨r₀, y, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hpe hdl
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, he₀.not_builtin, hred⟩
    | some _ =>
      obtain ⟨r', m'', hred⟩ := hlv.red_exists (ty := S.tA) (rhs := S.C) hpe (rhsP_val hf) (by simp [hdl])
        (by simp [RExpr.done]) hlv.slot
      exact ⟨_, _, _, _, .here, rfl, hred⟩
  | pend =>
    obtain ⟨blk, hb, hok, -⟩ := hlv.slot
    exact ⟨_, _, _, _, .here, rfl, .pendFire (by simpa [asgPPend] using hb) hok.2.1⟩

/-- **The assignment's node stores `q`, or defers the store**, with the
value's footprint writing only `x`'s slot. -/
theorem asg_red_post {kx kr : RExpr} (hpe : PE ⟨L, a⟩ M S.lhs kx) (hr : RhsP q kr) {r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.op S.nA S.tA [kx, kr]) M r' m') :
    (∃ fp, r' = .val (.ptr q) fp ∧ m' = storePtrMem M bx 0 q ∧ WAt bx fp) ∨
      (∃ fp, r' = .pend (asgPPend bx q) (.val (.ptr q) fp) ∧ m' = M ∧ WAt bx fp) := by
  have hw : ∀ st e, r' = .pend st e → ∃ fp, e = .val (.ptr q) fp ∧ WAt bx fp := by
    intro st e he; subst he
    cases hred with
    | defer _ _ hin =>
      obtain ⟨rfl, -, hl, hrd⟩ := hlv.red_val hpe hr hin
      exact ⟨_, rfl, wat_of_last hl rfl hrd⟩
    | @pendLift _ _ _ i _ _ _ _ hk =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact absurd hpe PE.not_pend
      | 1, hk => simp at hk; exact (hr.1 _ _ hk).elim
  rcases hlv.red_node hpe hr hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
  · obtain ⟨-, -, hl, hrd⟩ := hlv.red_val hpe hr hred
    exact .inl ⟨fp, rfl, rfl, wat_of_last hl rfl hrd⟩
  · obtain ⟨fp', he, hw'⟩ := hw _ _ rfl
    cases he
    exact .inr ⟨fp, rfl, rfl, hw'⟩

/-- **The steps of the assignment after the return**: to another of its
forms, in the same memory, or to `q`, stored. -/
theorem APost.step {k r₀ x k' : RExpr} {m' : Mem} (h : APost ⟨L, a⟩ M S bx q k) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ M x m') :
    (m' = M ∧ APost ⟨L, a⟩ M S bx q k' ∧ νA k' < νA k) ∨
      (m' = storePtrMem M bx 0 q ∧ ∃ fp, k' = .val (.ptr q) fp ∧ WAt bx fp) := by
  cases h with
  | @conv kx fp hpe hf =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kx', hp', rfl⟩ | ⟨kr', hp', rfl⟩
    · have := red_assign_rdone (fun _ _ h => PE.not_pend (h ▸ hpe)) rhsP_conv.1 hred
      simp [RExpr.done] at this
    · obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red hpe hp' hred
      exact .inl ⟨rfl, .conv hpe' hf, by simp only [νA]; omega⟩
    · rcases plug_single hp' with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
      · obtain ⟨rfl, rfl⟩ := red_pconv_val hred
        exact .inl ⟨rfl, .val hpe hf, by simp [νA, μ, μl]⟩
      · obtain ⟨rfl, -⟩ := plug_val hp₁; exact (not_red_val hred).elim
  | @val kx fp hpe hf =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kx', hp', rfl⟩ | ⟨kr', hp', rfl⟩
    · rcases asg_red_post hlv hpe (rhsP_val hf) hred with ⟨fp', rfl, rfl, hw⟩ | ⟨fp', rfl, rfl, hw⟩
      · exact .inr ⟨rfl, fp', rfl, hw⟩
      · exact .inl ⟨rfl, .pend hw, by simp [νA]⟩
    · obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red hpe hp' hred
      exact .inl ⟨rfl, .val hpe' hf, by simp only [νA]; omega⟩
    · obtain ⟨rfl, -⟩ := plug_val hp'; exact (not_red_val hred).elim
  | @pend fp hf =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hlv.red_pendE hred
      exact .inr ⟨rfl, fp, rfl, hf⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact (not_red_val hred).elim

end

/-! ### The comparison after the return -/

section
variable {L : Linked} {a : Act} {S : ANS} {bx : Nat} {q : Ptr}

theorem cmp_hex {M₀ M₁ : Mem} (hnl : NullE S.N) (hnf : NullFacts M₁ q) {fp : Footprint} (hf : WAt bx fp)
    {kN : RExpr} (hN : PE ⟨L, a⟩ M₀ S.N kN) (ha : TAvoid bx kN) :
    ∀ m₁, Mem.RevealMore M₁ m₁ → (∀ k ∈ [RExpr.val (.ptr q) fp, kN], k.done.isSome) →
      ∃ r' m', Red ⟨L, a⟩ (.op S.nE S.ty [.val (.ptr q) fp, kN]) m₁ r' m' := by
  intro m₁ hrm hd
  obtain ⟨f₂, hf₂⟩ := Option.isSome_iff_exists.mp (hd kN (by simp))
  obtain ⟨rfl, hr₂⟩ := hnl.done hN hf₂
  obtain ⟨r, hr⟩ := hnf.1 m₁ hrm
  have ha' : ∀ t ∈ f₂, t.blk ≠ bx := fun t ht => ha t (by simpa [RExpr.touched] using ht)
  obtain ⟨h₁, h₂⟩ := not_conflict_avoid hr₂ ha' hf
  exact ⟨_, _, .ptrEq (.inl rfl) (noConflict_pair h₂ h₁) hr⟩

/-- **The comparison's step: unequal**, observed. -/
theorem cmp_red {M₀ M₁ : Mem} (hnl : NullE S.N) (hnf : NullFacts M₁ q) {fp : Footprint} {kN : RExpr}
    (hN : PE ⟨L, a⟩ M₀ S.N kN) {r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.op S.nE S.ty [.val (.ptr q) fp, kN]) M₁ r' m') :
    ∃ fp', r' = .val (.int 0) fp' ∧ Observed M₁ m' := by
  cases hd : kN.done with
  | none =>
    exact (not_red_cmp (.inr hd) (fun _ _ h => by cases h) (fun _ _ h => PE.not_pend (h ▸ hN)) hred).elim
  | some f₂ =>
    obtain ⟨rfl, -⟩ := hnl.done hN hd
    obtain ⟨r, hpe, rfl, rfl⟩ := red_cmp_ptr hred
    obtain ⟨rfl, ho⟩ := hnf.2 r hpe
    exact ⟨_, by simp; rfl, Observed.observe_obsCon ho⟩

theorem not_exprConflict_valN {M₀ : Mem} {fp : Footprint} (hf : WAt bx fp) {kN : RExpr} (hN : PE ⟨L, a⟩ M₀ S.N kN)
    (ha : TAvoid bx kN) : ¬ ExprConflict (.op S.nE S.ty [.val (.ptr q) fp, kN]) := by
  refine not_exprConflict_two (by rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1) hN.not_exprConflict ?_
  obtain ⟨h₁, h₂⟩ := hN.not_conflict ha (g := fp) hf
  exact not_kidsConflict_pair (k₁ := .val (.ptr q) fp) h₂ h₁

end

/-! ### Before the call: the steps -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : ANS} {bg bx : BlockId} {vs : List Val}

theorem CallG.plug_call {k y k' : RExpr} {fn args fty' gen' ty' kids}
    (h : CallG ⟨L, a⟩ m S.f S.es S.fty S.gen S.tyg S.catg S.lg bg k)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) y k') : k' = y := by
  cases h with
  | src => cases (plug_src hp).1
  | @op kf kas hf ha =>
    rcases plug_op hp with ⟨-, rfl⟩ | ⟨i, k₁, k₁', hk, hp₁, -⟩
    · rfl
    · cases i with
      | zero => simp at hk; subst hk; exact (hf.not_plug_call hp₁).elim
      | succ i =>
        simp at hk
        obtain ⟨e, -, hpe⟩ := ha.get hk
        obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀

theorem CPre.not_done {k : RExpr} (h : CPre ⟨L, a⟩ m S bg k) : k.done = none := by cases h <;> rfl

theorem CPre.not_pend {k : RExpr} (h : CPre ⟨L, a⟩ m S bg k) : ∀ st e, k ≠ .pend st e := by
  intro st e he; cases h <;> cases he

theorem CPre.reads {k : RExpr} (h : CPre ⟨L, a⟩ m S bg k) : Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | node hG => simpa [RExpr.touched, touchedList] using hG.reads

theorem CPre.rmwOpen {k : RExpr} (h : CPre ⟨L, a⟩ m S bg k) : k.rmwOpen = false := by
  cases h with
  | src => rfl
  | node hG => simp [RExpr.rmwOpen, heldRead, rmwOpenList, hG.rmwOpen]

theorem CPre.redexes {k : RExpr} (h : CPre ⟨L, a⟩ m S bg k) (hvd : fromVoidPtr S.tyg.ty = true)
    (htC : ∃ t, S.tC.ty = .pointer t) : Redexes L a m k := by
  cases h with
  | src => exact .src (by intros; simp)
  | node hG =>
    refine .op (.inl (inert_pconv hvd htC (fun st e he => by cases hG <;> cases he)
      (fun v fp he => by cases hG <;> cases he) (fun p fp he => by cases hG <;> cases he))) fun k hk => ?_
    simp at hk; subst hk; exact hG.redexes

theorem CPre.plug_call {k y k' : RExpr} {fn args fty' gen' ty' kids} (h : CPre ⟨L, a⟩ m S bg k)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) y k') : k' = .op S.nC S.tC [y] := by
  cases h with
  | src => cases (plug_src hp).1
  | node hG =>
    rcases plug_single hp with ⟨he, -⟩ | ⟨k₁, hp₁, rfl⟩
    · cases he
    · rw [CallG.plug_call hG hp₁]

theorem CPre.pos {k : RExpr} (h : CPre ⟨L, a⟩ m S bg k) (hv : argVals ⟨L, a⟩ m S.es.toList = some vs) :
    ReadyAt S.f S.es S.fty S.gen S.tyg bg vs k := by
  intro fn args fty' gen' ty' kids y e' hp hkd
  cases h with
  | src => cases (plug_src hp).1
  | node hG =>
    rcases plug_single hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · obtain ⟨-, fpf, kas, hrf, hav, rfl⟩ := hG.call_pos hv hp₁ hkd
      rcases readyG_plug hav hp₁ with ⟨he, -⟩ | ⟨_, _, he⟩
      · exact ⟨fpf, kas, hrf, hav, he⟩
      · cases he

theorem CPre.progress {k : RExpr} (h : CPre ⟨L, a⟩ m S bg k) (hv : argVals ⟨L, a⟩ m S.es.toList = some vs) :
    (∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ m x m) ∨
      ∃ fpf kas y k', Reads fpf ∧ ArgVals kas vs ∧ Plug k (readyG S.f S.es S.fty S.gen S.tyg bg fpf kas) y k' := by
  cases h with
  | src => exact .inl ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | node hG =>
    rcases hG.progress hv with ⟨r₀, y, k', hp, hb, hr⟩ | ⟨fpf, kas, hrf, hav, rfl⟩
    · exact .inl ⟨_, _, _, .kid (i := 0) rfl hp, hb, hr⟩
    · exact .inr ⟨fpf, kas, .hole [], _, hrf, hav, .kid (i := 0) rfl .here⟩

theorem CPre.step {k r₀ x k' : RExpr} {m' : Mem} (h : CPre ⟨L, a⟩ m S bg k) (hfs : FnG ⟨L, a⟩ m bg S.f (.src S.f))
    (hv : argVals ⟨L, a⟩ m S.es.toList = some vs) (hp : Plug k r₀ x k') (hin : Inert L a m r₀)
    (hred : Red ⟨L, a⟩ r₀ m x m') : m' = m ∧ CPre ⟨L, a⟩ m S bg k' ∧ μ k' < μ k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨rfl, .node .src, by simp [μ, μl, esz]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | node hG =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact (not_red_pconv hG.done (fun st e he => by cases hG <;> cases he) hred).elim
    · obtain ⟨rfl, hG', hlt⟩ := hG.step hfs hv hp₁ hin hred
      exact ⟨rfl, .node hG', by simp only [μ, μl] at hlt ⊢; omega⟩

end

section
variable {L : Linked} {a : Act} {m : Mem} {S : ANS} {bg bx : BlockId} {vs : List Val} {al : Nat}

theorem APre.not_done {k : RExpr} (h : APre ⟨L, a⟩ m S bg k) : k.done = none := by cases h <;> rfl

theorem APre.not_pend {k : RExpr} (h : APre ⟨L, a⟩ m S bg k) : ∀ st e, k ≠ .pend st e := by
  intro st e he; cases h <;> cases he

theorem APre.reads {k : RExpr} (h : APre ⟨L, a⟩ m S bg k) : Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | node hpe hC => simpa [RExpr.touched, touchedList] using reads_append hpe.reads hC.reads

theorem APre.rmwOpen {k : RExpr} (h : APre ⟨L, a⟩ m S bg k) : k.rmwOpen = false := by
  cases h with
  | src => rfl
  | node hpe hC => simp [RExpr.rmwOpen, heldRead, rmwOpenList, hpe.rmwOpen, hC.rmwOpen]

theorem CPre.rhsP {k : RExpr} (h : CPre ⟨L, a⟩ m S bg k) (q : Ptr) : RhsP q k := by
  unfold RhsP
  exact ⟨h.not_pend, fun f hf => by rw [h.not_done] at hf; cases hf⟩

theorem APre.redexes {k : RExpr} (h : APre ⟨L, a⟩ m S bg k) (hlv : AsgPVar ⟨L, a⟩ m S.lhs bx al)
    (hvd : fromVoidPtr S.tyg.ty = true) (htC : ∃ t, S.tC.ty = .pointer t) : Redexes L a m k := by
  cases h with
  | src => exact .src (by intros; simp)
  | node hpe hC =>
    refine .op (.inl (hlv.inert_node hpe (hC.rhsP (.addr 0)))) fun k hk => ?_
    simp at hk; rcases hk with rfl | rfl
    · exact .pe hpe
    · exact hC.redexes hvd htC

theorem APre.plug_call {k y k' : RExpr} {fn args fty' gen' ty' kids} (h : APre ⟨L, a⟩ m S bg k)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) y k') :
    ∃ kx, PE ⟨L, a⟩ m S.lhs kx ∧ k' = .op S.nA S.tA [kx, .op S.nC S.tC [y]] := by
  cases h with
  | src => cases (plug_src hp).1
  | @node kx kC hpe hC =>
    rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, rfl⟩
    · cases he
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
    · exact ⟨kx, hpe, by rw [hC.plug_call hp₁]⟩

theorem APre.pos {k : RExpr} (h : APre ⟨L, a⟩ m S bg k) (hv : argVals ⟨L, a⟩ m S.es.toList = some vs) :
    ReadyAt S.f S.es S.fty S.gen S.tyg bg vs k := by
  intro fn args fty' gen' ty' kids y e' hp hkd
  cases h with
  | src => cases (plug_src hp).1
  | node hpe hC =>
    rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
    · exact hC.pos hv _ _ _ _ _ _ _ _ hp₁ hkd

theorem APre.progress {k : RExpr} (h : APre ⟨L, a⟩ m S bg k) (hv : argVals ⟨L, a⟩ m S.es.toList = some vs) :
    (∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ m x m) ∨
      ∃ fpf kas y k', Reads fpf ∧ ArgVals kas vs ∧ Plug k (readyG S.f S.es S.fty S.gen S.tyg bg fpf kas) y k' := by
  cases h with
  | src => exact .inl ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | @node kx kC hpe hC =>
    cases hdl : kx.done with
    | none =>
      obtain ⟨r₀, y, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hpe hdl
      exact .inl ⟨_, _, _, .kid (i := 0) rfl hp, he₀.not_builtin, hred⟩
    | some _ =>
      rcases hC.progress hv with ⟨r₀, y, k', hp, hb, hr⟩ | ⟨fpf, kas, y, k', hrf, hav, hp⟩
      · exact .inl ⟨_, _, _, .kid (i := 1) rfl hp, hb, hr⟩
      · exact .inr ⟨fpf, kas, y, _, hrf, hav, .kid (i := 1) rfl hp⟩

theorem APre.step {k r₀ x k' : RExpr} {m' : Mem} (h : APre ⟨L, a⟩ m S bg k) (hlv : AsgPVar ⟨L, a⟩ m S.lhs bx al)
    (hfs : FnG ⟨L, a⟩ m bg S.f (.src S.f)) (hv : argVals ⟨L, a⟩ m S.es.toList = some vs) (hp : Plug k r₀ x k')
    (hin : Inert L a m r₀) (hred : Red ⟨L, a⟩ r₀ m x m') : m' = m ∧ APre ⟨L, a⟩ m S bg k' ∧ μa k' < μa k := by
  cases h with
  | src =>
    have hgood : Good ⟨L, a⟩ m S.lhs := by
      obtain ⟨r, t, l, he, hb, -⟩ := hlv.var
      rw [he]; exact .inr (.inl ⟨r, t, l, rfl, by simp [hb]⟩)
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨rfl, .node (.src hgood) .src, by simp [μa, μ, μl, esz]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | node hpe hC =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kx', hp', rfl⟩ | ⟨kC', hp', rfl⟩
    · have := red_assign_rdone (fun _ _ h => PE.not_pend (h ▸ hpe)) hC.not_pend hred
      simp [hC.not_done] at this
    · obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red hpe hp' hred
      exact ⟨rfl, .node hpe' hC, by simp only [μa, μl]; omega⟩
    · obtain ⟨rfl, hC', hlt⟩ := hC.step hfs hv hp' hin hred
      exact ⟨rfl, .node hpe hC', by simp only [μa, μl]; omega⟩

end

/-! ### The target read through the cells -/

section
variable {X : Ctx} {m : Mem} {Es : List HCell} {lhs : Ast.Expr} {b al : Nat}

/-- A non-volatile pointer target takes the store of every pointer related to `p`. -/
theorem asgHV_ptr (ht : lhs.ty.quals.volatile = false ∧ ∃ t, lhs.ty.ty = .pointer t) (p : Ptr) :
    AsgHV Es lhs .ptr (.ptr p) :=
  ⟨⟨ht.1, .inr ht.2⟩, fun w hw => by
    obtain ⟨p', rfl, -⟩ := hw.ptr
    exact ⟨_, encode_ptr p', by simp [ptrFrags, Chunk.size]⟩⟩

/-- A global variable not declared `volatile` designates no volatile object. -/
theorem volFree_global {s : String} {u : Option String} {t : QualType} {l : SrcPos} (h : declVol X (.global s u) = false) :
    volFree X (.mk (.var (.global s u)) t .lvalue l) = true := by
  simp only [declVol] at h
  cases u <;> unfold volFree namedObj <;> cases hP : X.L.units[X.act.unit]? <;> simp only [hP] at h ⊢ <;>
    first | rfl | simp at h | skip
  rename_i P
  simp only [Array.find?_toList] at h ⊢
  cases hg : Array.find? (·.symbol == s) P.globals <;> simp only [hg] at h ⊢
  · rfl
  · simpa using h

/-- **A pointer variable is a target**, read through no cell. -/
theorem _root_.VerifiedCC.Logic.AsgPVar.asgHL (h : AsgPVar X m lhs b al) : AsgHL X m [] lhs b 0 .ptr al := by
  obtain ⟨r, t, l, rfl, hb, hpt, hdv, ha⟩ := h.var
  refine ⟨.var, ⟨_, locVal_var hb, rfl⟩, ?_, ha, by simpa [Chunk.size] using h.slot, fun c hc => by simp at hc⟩
  cases r with
  | «local» x => exact volFree_local hdv
  | «global» s u => exact volFree_global hdv

theorem _root_.VerifiedCC.Logic.AsgPVar.ty (h : AsgPVar X m lhs b al) :
    lhs.ty.quals.volatile = false ∧ ∃ t, lhs.ty.ty = .pointer t := by
  obtain ⟨r, t, l, rfl, hb, hpt, -⟩ := h.var
  obtain ⟨pq, hpq, htv⟩ := ptrTy_ty hpt
  exact ⟨htv, pq, hpq⟩

end

mutual
theorem RRel.rmwOpen {E : List HCell} : ∀ {r r' : RExpr}, RRel E r r' → r.rmwOpen = false
  | _, _, .src _ => rfl
  | _, _, .val _ => rfl
  | _, _, .ptr _ => rfl
  | _, _, .loc _ => rfl
  | _, _, .op hn h => by
    obtain ⟨ty, cat, loc, hf⟩ := hn
    simp only [RExpr.rmwOpen, RRels.rmwOpen h, Bool.or_false]
    cases hf <;> (unfold heldRead; split <;> first | rfl | simp [compoundLhs])

theorem RRels.rmwOpen {E : List HCell} : ∀ {ks ks' : List RExpr}, RRels E ks ks' → rmwOpenList ks = false
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [rmwOpenList, RRel.rmwOpen h, RRels.rmwOpen hs, Bool.or_false]
end

/-- A related tree holds no call in progress. -/
theorem RRel.not_plugRet_hole {E : List HCell} {X : Ctx} {V : Mem} {e : Ast.Expr} {r rv x r' : RExpr} {fp : Footprint}
    (h : RRel E r rv) (hpe : PE X V e rv) (hp : PlugRet r (.hole fp) x r') : False := by
  obtain ⟨_, hp'⟩ := h.plug_of_ret hp
  obtain ⟨rv₀, e₀, h₀, -⟩ := h.sub hp' hpe
  cases h₀

/-! ### Before the call, the target read through the cells -/

section
variable {X : Ctx} {m m' : Mem} {S : ANS} {bg : BlockId}

theorem CPre.agree {k : RExpr} (h : CPre X m S bg k) (hf : ∀ e₀, Sub e₀ S.f → ValsAgree X m' m e₀)
    (ha : ∀ e ∈ S.es.toList, ∀ e₀, Sub e₀ e → ValsAgree X m' m e₀) : CPre X m' S bg k := by
  cases h with
  | src => exact .src
  | node hG => exact .node (hG.agree hf ha)

end

section
variable (X : Ctx) (m₀ : Mem) (Es : List HCell) (S : ANS) (bg bx : BlockId)

/-- **The assignment before the call**, its target read through the cells `Es` of `m₀`: the
source, or the node with the target partly evaluated (related, `RRel`, to a tree of the view)
and the conversion before the call (`CPre`, at `m₀`). -/
inductive APreH : RExpr → Prop
  | src : APreH (.src S.A)
  | node {kx kxv kC} : RRel Es kx kxv → PE X (hview m₀ Es) S.lhs kxv → CPre X m₀ S bg kC →
      APreH (.op S.nA S.tA [kx, kC])

/-- **The comparison before the call.** -/
inductive EPre : RExpr → Prop
  | src : EPre (.src S.E)
  | node {kA kN} : APreH X m₀ Es S bg kA → PE X m₀ S.N kN → TAvoid bx kN → EPre (.op S.nE S.ty [kA, kN])

end

/-- The work left in the assignment before the call. -/
def μaH : RExpr → Nat
  | .src (.mk (.assign l r) _ _ _) => VerifiedCC.Logic.W (.src l) + μ (.src r) + 1
  | .op _ _ [kx, kC] => VerifiedCC.Logic.W kx + μ kC
  | _ => 0

/-- The work left before the call. -/
def μpre : RExpr → Nat
  | .src (.mk (.cmp _ _ a b _) _ _ _) => μaH (.src a) + μ (.src b) + 2
  | .op _ _ [kA, kN] => μaH kA + μ kN + 1
  | _ => 0

open Classical in
/-- A measure of the term a wrapper holds. -/
noncomputable def μw (μ' : RExpr → Nat) (w : Wrap) (r : RExpr) : Nat :=
  if h : ∃ k, r = w.plug k then μ' h.choose else 0

theorem μw_plug (μ' : RExpr → Nat) (w : Wrap) (k : RExpr) : μw μ' w (w.plug k) = μ' k := by
  have h : ∃ k', w.plug k = w.plug k' := ⟨k, rfl⟩
  simp only [μw, h, dite_true]
  rw [← w.plug_inj h.choose_spec]

/-- What the steps before the call need, in a memory `m` of the run from `m₀`: the target
(`AsgHL`, a non-volatile pointer), `NULL`, the conversion from `void *`, the designator and the
arguments with `m₀`'s values. -/
structure PreH (L : Linked) (a : Act) (m₀ : Mem) (Es : List HCell) (S : ANS) (bx off al : Nat) (m : Mem) :
    Prop where
  lv : AsgHL ⟨L, a⟩ m₀ Es S.lhs bx off .ptr al
  ty : S.lhs.ty.quals.volatile = false ∧ ∃ t, S.lhs.ty.ty = .pointer t
  inv : HInv m₀ Es m
  nl : NullE S.N
  vg : fromVoidPtr S.tyg.ty = true
  tC : ∃ t, S.tC.ty = .pointer t
  agF : ∀ e₀, Sub e₀ S.f → ValsAgree ⟨L, a⟩ m m₀ e₀
  agA : ∀ e ∈ S.es.toList, ∀ e₀, Sub e₀ e → ValsAgree ⟨L, a⟩ m m₀ e₀

section
variable {L : Linked} {a : Act} {m₀ m : Mem} {Es : List HCell} {S : ANS} {bg bx : BlockId} {off al : Nat}
  {vs : List Val}

theorem APreH.not_done {k : RExpr} (h : APreH ⟨L, a⟩ m₀ Es S bg k) : k.done = none := by cases h <;> rfl

theorem APreH.not_pend {k : RExpr} (h : APreH ⟨L, a⟩ m₀ Es S bg k) : ∀ st e, k ≠ .pend st e := by
  intro st e he; cases h <;> cases he

theorem APreH.reads {k : RExpr} (h : APreH ⟨L, a⟩ m₀ Es S bg k) : Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | node hrl hpl hC => simpa [RExpr.touched, touchedList] using reads_append (hrl.reads hpl) hC.reads

theorem APreH.rmwOpen {k : RExpr} (h : APreH ⟨L, a⟩ m₀ Es S bg k) : k.rmwOpen = false := by
  cases h with
  | src => rfl
  | node hrl _ hC => simp [RExpr.rmwOpen, heldRead, rmwOpenList, hrl.rmwOpen, hC.rmwOpen]

theorem CPre.rhsH {k : RExpr} (h : CPre ⟨L, a⟩ m S bg k) (wv : Val) : RhsH Es wv k :=
  ⟨h.not_pend, h.reads, fun hd => by rw [h.not_done] at hd; cases hd⟩

theorem EPre.not_done {k : RExpr} (h : EPre ⟨L, a⟩ m₀ Es S bg bx k) : k.done = none := by cases h <;> rfl

theorem EPre.notPend {k : RExpr} (h : EPre ⟨L, a⟩ m₀ Es S bg bx k) : NotPend k := by
  cases h <;> simp [NotPend]

theorem EPre.reads {k : RExpr} (h : EPre ⟨L, a⟩ m₀ Es S bg bx k) : Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | node hA hN _ => simpa [RExpr.touched, touchedList] using reads_append hA.reads hN.reads

theorem EPre.rmwOpen {k : RExpr} (h : EPre ⟨L, a⟩ m₀ Es S bg bx k) : k.rmwOpen = false := by
  cases h with
  | src => rfl
  | node hA hN _ => simp [RExpr.rmwOpen, heldRead, rmwOpenList, hA.rmwOpen, hN.rmwOpen]

variable (hS : PreH L a m₀ Es S bx off al m)
include hS

theorem APreH.inert {k r₀ x k' : RExpr} (h : APreH ⟨L, a⟩ m₀ Es S bg k) :
    (Plug k r₀ x k' → InertOrCall L a m r₀) ∧ (PlugRet k r₀ x k' → InertOrCall L a m r₀) := by
  cases h with
  | src =>
    exact ⟨fun hp => by obtain ⟨rfl, -⟩ := plug_src hp; exact .inl (inert_src (by intros; simp)),
      fun hp => by obtain ⟨rfl, -⟩ := plugRet_src hp; exact .inl (inert_src (by intros; simp))⟩
  | @node kx kxv kC hrl hpl hC =>
    have hC' := hC.agree hS.agF hS.agA
    have hnode : Inert L a m (.op S.nA S.tA [kx, kC]) :=
      hS.lv.inert_node (asgHV_ptr hS.ty (.addr 0)) hS.inv hrl hpl (hC.rhsH _)
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact .inl hnode
      · exact .inl (hrl.inert_at hS.lv.cells hS.inv hpl hp')
      · exact (hC'.redexes hS.vg hS.tC).plug _ _ _ hp'
    · rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact .inl hnode
      · exact .inl (hrl.inert_ret hS.lv.cells hS.inv hpl hp')
      · exact (hC'.redexes hS.vg hS.tC).plugRet _ _ _ hp'

theorem EPre.inert {k r₀ x k' : RExpr} (h : EPre ⟨L, a⟩ m₀ Es S bg bx k) :
    (Plug k r₀ x k' → InertOrCall L a m r₀) ∧ (PlugRet k r₀ x k' → InertOrCall L a m r₀) := by
  cases h with
  | src =>
    exact ⟨fun hp => by obtain ⟨rfl, -⟩ := plug_src hp; exact .inl (inert_src (by intros; simp)),
      fun hp => by obtain ⟨rfl, -⟩ := plugRet_src hp; exact .inl (inert_src (by intros; simp))⟩
  | node hA hN _ =>
    have hN' := hS.nl.pe (m' := m) hN
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact .inl (inert_cmp_pre hA.not_done)
      · exact (hA.inert hS).1 hp'
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hN'; exact .inl he₀.inert
    · rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact .inl (inert_cmp_pre hA.not_done)
      · exact (hA.inert hS).2 hp'
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hN'; exact .inl he₀.inert

omit hS in
theorem EPre.plug_call {k y k' : RExpr} {fn args fty' gen' ty' kids} (h : EPre ⟨L, a⟩ m₀ Es S bg bx k)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) y k') :
    ∃ kx kxv kN, RRel Es kx kxv ∧ PE ⟨L, a⟩ (hview m₀ Es) S.lhs kxv ∧ PE ⟨L, a⟩ m₀ S.N kN ∧ TAvoid bx kN ∧
      k' = .op S.nE S.ty [.op S.nA S.tA [kx, .op S.nC S.tC [y]], kN] := by
  cases h with
  | src => cases (plug_src hp).1
  | @node kA kN hA hN ha =>
    rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · cases hA with
      | src => cases (plug_src hp₁).1
      | @node kx kxv kC hrl hpl hC =>
        rcases plug_pair hp₁ with ⟨he, -⟩ | ⟨k₂, hp₂, -⟩ | ⟨k₂, hp₂, rfl⟩
        · cases he
        · obtain ⟨rv₀, e₀, h₀, -⟩ := hrl.sub hp₂ hpl
          cases h₀ with
          | op hn _ => exact (not_hnode hn (fun _ _ _ hf => by cases hf)).elim
        · exact ⟨kx, kxv, kN, hrl, hpl, hN, ha, by rw [hC.plug_call hp₂]⟩
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hN; cases he₀

theorem EPre.pos {k : RExpr} (h : EPre ⟨L, a⟩ m₀ Es S bg bx k) (hv : argVals ⟨L, a⟩ m S.es.toList = some vs) :
    ReadyAt S.f S.es S.fty S.gen S.tyg bg vs k := by
  intro fn args fty' gen' ty' kids y e' hp hkd
  cases h with
  | src => cases (plug_src hp).1
  | node hA hN _ =>
    rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · cases hA with
      | src => cases (plug_src hp₁).1
      | node hrl hpl hC =>
        rcases plug_pair hp₁ with ⟨he, -⟩ | ⟨k₂, hp₂, -⟩ | ⟨k₂, hp₂, -⟩
        · cases he
        · obtain ⟨rv₀, e₀, h₀, -⟩ := hrl.sub hp₂ hpl
          cases h₀ with
          | op hn _ => exact (not_hnode hn (fun _ _ _ hf => by cases hf)).elim
        · exact (hC.agree hS.agF hS.agA).pos hv _ _ _ _ _ _ _ _ hp₂ hkd
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hN; cases he₀

theorem EPre.progress {k : RExpr} (h : EPre ⟨L, a⟩ m₀ Es S bg bx k)
    (hv : argVals ⟨L, a⟩ m S.es.toList = some vs) :
    (∃ r₀ x k' m', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ m x m') ∨
      ∃ fpf kas y k', Reads fpf ∧ ArgVals kas vs ∧ Plug k (readyG S.f S.es S.fty S.gen S.tyg bg fpf kas) y k' := by
  cases h with
  | src => exact .inl ⟨_, _, _, _, .here, rfl, .unfold rfl⟩
  | node hA hN _ =>
    cases hA with
    | src => exact .inl ⟨_, _, _, _, .kid (i := 0) rfl .here, rfl, .unfold rfl⟩
    | @node kx kxv kC hrl hpl hC =>
      cases hdl : kx.done with
      | none =>
        obtain ⟨r₀, y, r', m', hp, hb, hred⟩ := hrl.exists_red hS.lv.cells hS.inv hpl hdl
        exact .inl ⟨_, _, _, _, .kid (i := 0) rfl (.kid (i := 0) rfl hp), hb, hred⟩
      | some _ =>
        rcases (hC.agree hS.agF hS.agA).progress hv with ⟨r₀, y, k', hp, hb, hr⟩ | ⟨fpf, kas, y, k', hrf, hav, hp⟩
        · exact .inl ⟨_, _, _, _, .kid (i := 0) rfl (.kid (i := 1) rfl hp), hb, hr⟩
        · exact .inr ⟨fpf, kas, y, _, hrf, hav, .kid (i := 0) rfl (.kid (i := 1) rfl hp)⟩

/-- **A step before the call** keeps the forms and lowers `μpre`; the memory takes one of the
run's steps (`MStep`, a step of the target committing a cell's pointer). -/
theorem EPre.step {k r₀ x k' : RExpr} {m' : Mem} (h : EPre ⟨L, a⟩ m₀ Es S bg bx k)
    (hfs : FnG ⟨L, a⟩ m bg S.f (.src S.f)) (hv : argVals ⟨L, a⟩ m S.es.toList = some vs)
    (hp : Plug k r₀ x k') (hin : Inert L a m r₀) (hred : Red ⟨L, a⟩ r₀ m x m') :
    MStep Es m m' ∧ EPre ⟨L, a⟩ m₀ Es S bg bx k' ∧ μpre k' < μpre k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.inl rfl, .node .src (hS.nl.src m₀) TAvoid.src, by simp [μpre, μaH]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | node hA hN ha =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩ | ⟨kN', hp', rfl⟩
    · exact (not_red_cmp (.inl hA.not_done) hA.not_pend (fun _ _ h => PE.not_pend (h ▸ hN)) hred).elim
    · cases hA with
      | src =>
        obtain ⟨rfl, rfl⟩ := plug_src hp'
        cases hred with
        | unfold hk' =>
          simp [kidsOf] at hk'; subst hk'
          exact ⟨.inl rfl, .node (.node (.src hS.lv.lfrag) (.src hS.lv.lhs_good) .src) hN ha,
            by simp [μpre, μaH]⟩
        | vmUnfold hk' => simp [vmKids] at hk'
      | @node kx kxv kC hrl hpl hC =>
        rcases plug_pair hp' with ⟨rfl, rfl⟩ | ⟨kx', hp'', rfl⟩ | ⟨kC', hp'', rfl⟩
        · have := red_assign_rdone (fun _ _ h => hrl.not_pend h) hC.not_pend hred
          simp [hC.not_done] at this
        · obtain ⟨kxv', hpl', hrl', hlt, -, hms⟩ := hrl.step hS.lv.cells hS.inv hpl hp'' hred
          refine ⟨hms, .node (.node hrl' hpl' hC) hN ha, ?_⟩
          have h₁ := hrl.W_eq
          have h₂ := hrl'.W_eq
          simp only [μpre, μaH]; omega
        · have hC' := hC.agree hS.agF hS.agA
          obtain ⟨rfl, hC'', hlt⟩ := hC'.step hfs hv hp'' hin hred
          refine ⟨.inl rfl, .node (.node hrl hpl (hC''.agree (fun e₀ he => (hS.agF e₀ he).symm)
            (fun e he e₀ he₀ => (hS.agA e he e₀ he₀).symm))) hN ha, ?_⟩
          simp only [μpre, μaH]; omega
    · have hN' := hS.nl.pe (m' := m) hN
      obtain ⟨rfl, hN'', hlt⟩ := pe_plug_red hN' hp' hred
      exact ⟨.inl rfl, .node hA (hS.nl.pe hN'') (red_PE_avoid hN' ha (hS.nl.loadsAvoid _ _) hp' hred),
        by simp only [μpre]; omega⟩

end

/-! ### After the return, the target read through the cells -/

/-- The assignment's pending store of `q` into the target. -/
abbrev anSt (bx off : Nat) (q : Ptr) : PendStore := asgLPend bx off (ptrFrags q)

section
variable (L : Linked) (a : Act) (Mr : Mem) (Es : List HCell) (S : ANS) (bx off : Nat) (q : Ptr) (V : Wrap)

/-- **The assignment after the return of `q`**, in a memory of the run from the return memory
`Mr`, with the wrapper `V'` it leaves: the node over the conversion or its value (the target
partly evaluated, related to a tree of `Mr`'s view), the pending store over the value, the value
with the store lifted out into `V'`, or the value with the store made. -/
inductive AKH : Wrap → RExpr → Mem → Prop
  | conv {m kx kxv fp} : MStar Es Mr m → RRel Es kx kxv → PE ⟨L, a⟩ (hview Mr Es) S.lhs kxv → Reads fp →
      AKH V (.op S.nA S.tA [kx, .op S.nC S.tC [.val (.ptr q) fp]]) m
  | val {m kx kxv fp} : MStar Es Mr m → RRel Es kx kxv → PE ⟨L, a⟩ (hview Mr Es) S.lhs kxv → Reads fp →
      AKH V (.op S.nA S.tA [kx, .val (.ptr q) fp]) m
  | pend {m fp} : MStar Es Mr m → WAt bx fp → AKH V (.pend (anSt bx off q) (.val (.ptr q) fp)) m
  | lift {V' m fp} : MStar Es Mr m → Wrap.PendIn V [anSt bx off q] V' → WAt bx fp → AKH V' (.val (.ptr q) fp) m
  | fired {m fp} : MStar Es Mr m → WAt bx fp → AKH V (.val (.ptr q) fp) (storePtrMem m bx off q)

/-- **The comparison after the return**: the assignment's form and `NULL` partly evaluated. -/
def ANPost (V' : Wrap) (k : RExpr) (M : Mem) : Prop :=
  ∃ kA kN, k = .op S.nE S.ty [kA, kN] ∧ AKH L a Mr Es S bx off q V V' kA M ∧ PE ⟨L, a⟩ Mr S.N kN ∧ TAvoid bx kN

end

/-- What the steps after the return need: the target in the return memory `Mr`, a non-volatile
pointer, `NULL`, the conversion from `void *`, and the comparison of `q` with null false
(`NullFacts`) in every memory of the run from `Mr`, before the store and after it. -/
structure PostH (L : Linked) (a : Act) (Mr : Mem) (Es : List HCell) (S : ANS) (bx off al : Nat) (q : Ptr) :
    Prop where
  lv : AsgHL ⟨L, a⟩ Mr Es S.lhs bx off .ptr al
  ty : S.lhs.ty.quals.volatile = false ∧ ∃ t, S.lhs.ty.ty = .pointer t
  nl : NullE S.N
  vg : fromVoidPtr S.tyg.ty = true
  tC : ∃ t, S.tC.ty = .pointer t
  nf : ∀ m, MStar Es Mr m → NullFacts m q ∧ NullFacts (storePtrMem m bx off q) q

/-- The work left in the assignment's form. -/
def akH (N : Nat) (V' : Wrap) : RExpr → Nat
  | .op _ _ [kx, kr] => VerifiedCC.Logic.W kx + μ kr + 2 * N + 1
  | .pend _ _ => 2 * N
  | _ => V'.pm

/-- The work left after the return. -/
def postW (N : Nat) (V' : Wrap) : RExpr → Nat
  | .op _ _ [kA, kN] => μ kN + akH N V' kA
  | _ => 0

section
variable {L : Linked} {a : Act} {Mr : Mem} {Es : List HCell} {S : ANS} {bx off al : Nat} {q : Ptr} {V : Wrap}

theorem AKH.wat {V' : Wrap} {k : RExpr} {M : Mem} (h : AKH L a Mr Es S bx off q V V' k M) : WAt bx k.touched := by
  cases h with
  | conv _ hrl hpl hf =>
    exact wat_reads (by simpa [RExpr.touched, touchedList] using reads_append (hrl.reads hpl) hf)
  | val _ hrl hpl hf =>
    exact wat_reads (by simpa [RExpr.touched, touchedList] using reads_append (hrl.reads hpl) hf)
  | pend _ hf | lift _ _ hf | fired _ hf => simpa [RExpr.touched] using hf

theorem AKH.nc {V' : Wrap} {k : RExpr} {M : Mem} (h : AKH L a Mr Es S bx off q V V' k M) : ¬ ExprConflict k := by
  cases h with
  | conv _ hrl hpl hf => exact not_exprConflict_nodeHL hrl hpl (by simpa [RExpr.touched, touchedList] using hf)
  | val _ hrl hpl hf => exact not_exprConflict_nodeHL hrl hpl (by simpa [RExpr.touched] using hf)
  | pend => exact not_exprConflict_pend
  | lift | fired => rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1

theorem ANPost.nc {V' : Wrap} {k : RExpr} {M : Mem} (h : ANPost L a Mr Es S bx off q V V' k M) : ¬ ExprConflict k := by
  obtain ⟨kA, kN, rfl, hA, hN, hta⟩ := h
  obtain ⟨h₁, h₂⟩ := hN.not_conflict hta hA.wat
  exact not_exprConflict_two hA.nc hN.not_exprConflict (not_kidsConflict_pair h₂ h₁)

variable (hS : PostH L a Mr Es S bx off al q)
include hS

theorem PostH.slot {m : Mem} (hm : MStar Es Mr m) : SlotAt m bx off 8 al := hS.lv.slotAt hm.hInv

theorem PostH.live {m : Mem} (hm : MStar Es Mr m) : PendsLive [anSt bx off q] m := by
  intro st hst
  simp at hst; subst hst
  obtain ⟨blk, hb, hok, -⟩ := hS.slot hm
  exact ⟨blk, by simpa [asgLPend] using hb, hok.2.1⟩

/-- The stores the wrapper holds: none, or the assignment's, live and unprotected. -/
theorem AKH.pendIn {K : BlockId → Prop} (hkx : ¬ K bx) {V' : Wrap} {k : RExpr} {M : Mem}
    (h : AKH L a Mr Es S bx off q V V' k M) :
    ∃ ps, Wrap.PendIn V ps V' ∧ PendsLive ps M ∧ PendsOut K ps ∧ (ps = [] ∨ ps = [anSt bx off q]) := by
  cases h with
  | lift hm hP _ =>
    exact ⟨_, hP, hS.live hm, fun st hst => by simp at hst; subst hst; exact hkx, .inr rfl⟩
  | _ => exact ⟨[], .nil _, by simp [PendsLive], by simp [PendsOut], .inl rfl⟩

theorem ANPost.inert_node {V' : Wrap} {kA kN : RExpr} {M : Mem} (hA : AKH L a Mr Es S bx off q V V' kA M)
    (hN : PE ⟨L, a⟩ Mr S.N kN) (hta : TAvoid bx kN) : Inert L a M (.op S.nE S.ty [kA, kN]) := by
  cases hA with
  | conv | val | pend => exact inert_cmp_pre rfl
  | lift hm _ hf => exact inert_cmp (cmp_hex hS.nl (hS.nf _ hm).1 hf hN hta)
  | fired hm hf => exact inert_cmp (cmp_hex hS.nl (hS.nf _ hm).2 hf hN hta)

theorem AKH.inert {V' : Wrap} {k r₀ x k' : RExpr} {M : Mem} (h : AKH L a Mr Es S bx off q V V' k M) :
    (Plug k r₀ x k' → Inert L a M r₀) ∧ (PlugRet k r₀ x k' → Inert L a M r₀) := by
  have hcv : ∀ m fp, Inert L a m (.op S.nC S.tC [.val (.ptr q) fp]) := fun _ _ => inert_pconv hS.vg hS.tC
    (fun _ _ h => by cases h) (fun v fp h => by cases h; exact ⟨_, rfl⟩) (fun _ _ h => by cases h)
  cases h with
  | @conv m kx kxv fp hm hrl hpl hf =>
    have hnode : Inert L a M (.op S.nA S.tA [kx, .op S.nC S.tC [.val (.ptr q) fp]]) :=
      hS.lv.inert_node (asgHV_ptr hS.ty q) hm.hInv hrl hpl
        ⟨fun _ _ h => (by cases h), by simpa [RExpr.touched, touchedList] using hf,
          fun hd => by simp [RExpr.done] at hd⟩
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact hnode
      · exact hrl.inert_at hS.lv.cells hm.hInv hpl hp'
      · rcases plug_single hp' with ⟨rfl, -⟩ | ⟨_, hp'', -⟩
        · exact hcv _ _
        · obtain ⟨rfl, -⟩ := plug_val hp''; exact inert_val
    · rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact hnode
      · exact hrl.inert_ret hS.lv.cells hm.hInv hpl hp'
      · rcases plugRet_single hp' with rfl | ⟨_, hp''⟩
        · exact hcv _ _
        · obtain ⟨rfl, -⟩ := plugRet_val hp''; exact inert_val
  | @val m kx kxv fp hm hrl hpl hf =>
    have hnode : Inert L a M (.op S.nA S.tA [kx, .val (.ptr q) fp]) :=
      hS.lv.inert_node (asgHV_ptr hS.ty q) hm.hInv hrl hpl
        ⟨fun _ _ h => (by cases h), by simpa [RExpr.touched] using hf, fun _ =>
          ⟨_, _, hf, rfl, RRel.ptr (.refl _ _)⟩⟩
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact hnode
      · exact hrl.inert_at hS.lv.cells hm.hInv hpl hp'
      · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    · rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact hnode
      · exact hrl.inert_ret hS.lv.cells hm.hInv hpl hp'
      · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | pend hm hf =>
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · cases hp with
      | here => exact inert_pendSlot (hS.slot hm)
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    · cases hp with
      | here => exact inert_pendSlot (hS.slot hm)
      | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | lift | fired =>
    exact ⟨fun hp => by obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val,
      fun hp => by obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val⟩

theorem ANPost.inert {V' : Wrap} {k r₀ x k' : RExpr} {M : Mem} (h : ANPost L a Mr Es S bx off q V V' k M) :
    (Plug k r₀ x k' → Inert L a M r₀) ∧ (PlugRet k r₀ x k' → Inert L a M r₀) := by
  obtain ⟨kA, kN, rfl, hA, hN, hta⟩ := h
  have hN' := hS.nl.pe (m' := M) hN
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact ANPost.inert_node hS hA hN hta
    · exact (hA.inert hS).1 hp'
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' hN'; exact he₀.inert
  · rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact ANPost.inert_node hS hA hN hta
    · exact (hA.inert hS).2 hp'
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' hN'; exact he₀.inert

theorem ANPost.exists {V' : Wrap} {k : RExpr} {M : Mem} (h : ANPost L a Mr Es S bx off q V V' k M) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  obtain ⟨kA, kN, rfl, hA, hN, hta⟩ := h
  obtain ⟨tq, htq⟩ := hS.tC
  have hlf : ∀ {m'' : Mem} {fp : Footprint}, NullFacts m'' q → WAt bx fp →
      ∃ r₀ x k' M', Plug (.op S.nE S.ty [.val (.ptr q) fp, kN]) r₀ x k' ∧ Red ⟨L, a⟩ r₀ m'' x M' ∧
        r₀.isBuiltin = false := by
    intro m'' fp hnf hf
    have hN' := hS.nl.pe (m' := m'') hN
    cases hdn : kN.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hN' hdn
      exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, he₀.not_builtin⟩
    | some _ =>
      obtain ⟨r', m', hred⟩ := cmp_hex hS.nl hnf hf hN hta _ .refl (by
        intro k hk; simp at hk; rcases hk with rfl | rfl
        · simp [RExpr.done]
        · simp [hdn])
      exact ⟨_, _, _, _, .here, hred, rfl⟩
  cases hA with
  | @conv m kx kxv fp hm hrl hpl hf =>
    cases hdl : kx.done with
    | none =>
      obtain ⟨r₀, y, r', m', hp, hb, hred⟩ := hrl.exists_red hS.lv.cells hm.hInv hpl hdl
      exact ⟨_, _, _, _, .kid (i := 0) rfl (.kid (i := 0) rfl hp), hred, hb⟩
    | some _ =>
      exact ⟨_, _, _, _, .kid (i := 0) rfl (.kid (i := 1) rfl .here), .conv (.ptrToPtr htq (.inl hS.vg)), rfl⟩
  | @val m kx kxv fp hm hrl hpl hf =>
    cases hdl : kx.done with
    | none =>
      obtain ⟨r₀, y, r', m', hp, hb, hred⟩ := hrl.exists_red hS.lv.cells hm.hInv hpl hdl
      exact ⟨_, _, _, _, .kid (i := 0) rfl (.kid (i := 0) rfl hp), hred, hb⟩
    | some _ =>
      obtain ⟨r', m'', hred⟩ := hS.lv.red_exists (ty := S.tA) (rhs := S.C) (asgHV_ptr hS.ty q) hrl hpl
        ⟨fun _ _ h => (by cases h), by simpa [RExpr.touched] using hf, fun _ => ⟨_, _, hf, rfl, RRel.ptr (.refl _ _)⟩⟩
        (by simp [hdl]) (by simp [RExpr.done]) (hS.slot hm) (hS.lv.ptrTo hm.hInv hrl hpl)
      exact ⟨_, _, _, _, .kid (i := 0) rfl .here, hred, rfl⟩
  | pend hm hf =>
    obtain ⟨blk, hb, hok, -⟩ := hS.slot hm
    exact ⟨_, _, _, _, .kid (i := 0) rfl .here, .pendFire (by simpa [asgLPend] using hb) hok.2.1, rfl⟩
  | lift hm _ hf => exact hlf (hS.nf _ hm).1 hf
  | fired hm hf => exact hlf (hS.nf _ hm).2 hf

omit hS in
theorem MStep.kept {K : BlockId → Prop} {m m' : Mem} (h : MStep Es m m') : Kept K m m' := by
  rcases h with rfl | ⟨c, -, rfl⟩
  · exact Kept.refl _
  · exact Kept.blocks_congr (PtrTo.commit_blocks _ _ _)
      (by cases c.q <;> simp only [Mem.commit] <;> (try split) <;> rfl) (Kept.refl _)

/-- **A step of the comparison after the return**: it keeps its forms (the store lifted out
leaves it under one more pending frame) and lowers `postW`; or it gives the comparison's value
0, observed in a memory of the run from `Mr` before the store (the store still pending in
`V'`) or after it. -/
theorem ANPost.step {K : BlockId → Prop} (hkx : ¬ K bx) (hV : V.PendFree) {V' : Wrap} {k r₀ x k' : RExpr}
    {M M' : Mem} (h : ANPost L a Mr Es S bx off q V V' k M) (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ M x M') :
    Kept K M M' ∧
    ((∃ V'' k'', V'.plug k' = V''.plug k'' ∧ ANPost L a Mr Es S bx off q V V'' k'' M' ∧
        postW (V.length + 2) V'' k'' < postW (V.length + 2) V' k) ∨
     (∃ fp m, k' = .val (.int 0) fp ∧ MStar Es Mr m ∧
       ((Wrap.PendIn V [anSt bx off q] V' ∧ Observed m M') ∨ (V' = V ∧ Observed (storePtrMem m bx off q) M')))) := by
  obtain ⟨kA, kN, rfl, hA, hN, hta⟩ := h
  have hbp : ∀ st e, kN ≠ .pend st e := fun _ _ he => by subst he; exact hN.not_pend
  have hpm := Wrap.pm_free hV
  rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩ | ⟨kN', hp', rfl⟩
  · cases hA with
    | conv | val => exact (not_red_cmp (.inl rfl) (fun _ _ h => by cases h) hbp hred).elim
    | pend hm hf =>
      obtain ⟨rfl, rfl⟩ := red_cmp_pend hbp hred
      refine ⟨Kept.refl _, .inl ⟨.pend _ :: V, _, rfl, ⟨_, _, rfl, .lift hm (.pend _ (.nil V)) hf, hN, hta⟩, ?_⟩⟩
      simp [postW, akH, Wrap.pm, hpm]; omega
    | lift hm hP hf =>
      obtain ⟨fp', rfl, ho⟩ := cmp_red hS.nl (hS.nf _ hm).1 hN hred
      exact ⟨Observed.kept ho, .inr ⟨fp', _, rfl, hm, .inl ⟨hP, ho⟩⟩⟩
    | fired hm hf =>
      obtain ⟨fp', rfl, ho⟩ := cmp_red hS.nl (hS.nf _ hm).2 hN hred
      exact ⟨Observed.kept ho, .inr ⟨fp', _, rfl, hm, .inr ⟨rfl, ho⟩⟩⟩
  · cases hA with
    | @conv m kx kxv fp hm hrl hpl hf =>
      rcases plug_pair hp' with ⟨rfl, rfl⟩ | ⟨kx', hp'', rfl⟩ | ⟨kr', hp'', rfl⟩
      · have := red_assign_rdone (fun _ _ h => hrl.not_pend h) (fun _ _ h => by cases h) hred
        simp [RExpr.done] at this
      · obtain ⟨kxv', hpl', hrl', hlt, -, hms⟩ := hrl.step hS.lv.cells hm.hInv hpl hp'' hred
        refine ⟨MStep.kept hms, .inl ⟨V, _, rfl, ⟨_, _, rfl, .conv (hm.step hms) hrl' hpl' hf, hN, hta⟩, ?_⟩⟩
        have h₁ := hrl.W_eq
        have h₂ := hrl'.W_eq
        simp only [postW, akH]; omega
      · rcases plug_single hp'' with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
        · obtain ⟨rfl, rfl⟩ := red_pconv_val hred
          refine ⟨Kept.refl _, .inl ⟨V, _, rfl, ⟨_, _, rfl, .val hm hrl hpl hf, hN, hta⟩, ?_⟩⟩
          simp [postW, akH, μ, μl]
        · obtain ⟨rfl, -⟩ := plug_val hp₁; exact (not_red_val hred).elim
    | @val m kx kxv fp hm hrl hpl hf =>
      rcases plug_pair hp' with ⟨rfl, rfl⟩ | ⟨kx', hp'', rfl⟩ | ⟨kr', hp'', rfl⟩
      · obtain ⟨w, bs, fp', m₁, -, he, hms, hw, ⟨f₂, hkr⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
          hS.lv.red_node (asgHV_ptr hS.ty q) hm.hInv hrl hpl
            ⟨fun _ _ h => (by cases h), by simpa [RExpr.touched] using hf, fun _ =>
              ⟨_, _, hf, rfl, RRel.ptr (.refl _ _)⟩⟩ hred
        · cases hkr
          rw [encode_ptr] at he; cases he
          refine ⟨(MStep.kept hms).trans (Kept.setMem hkx _ _), .inl ⟨V, _, rfl,
            ⟨_, _, rfl, .fired (hm.step hms) hw, hN, hta⟩, ?_⟩⟩
          simp [postW, akH, hpm]
        · cases hkr
          rw [encode_ptr] at he; cases he
          refine ⟨Kept.refl _, .inl ⟨V, _, rfl, ⟨_, _, rfl, .pend hm hw, hN, hta⟩, ?_⟩⟩
          simp [postW, akH]; omega
      · obtain ⟨kxv', hpl', hrl', hlt, -, hms⟩ := hrl.step hS.lv.cells hm.hInv hpl hp'' hred
        refine ⟨MStep.kept hms, .inl ⟨V, _, rfl, ⟨_, _, rfl, .val (hm.step hms) hrl' hpl' hf, hN, hta⟩, ?_⟩⟩
        have h₁ := hrl.W_eq
        have h₂ := hrl'.W_eq
        simp only [postW, akH]; omega
      · obtain ⟨rfl, -⟩ := plug_val hp''; exact (not_red_val hred).elim
    | pend hm hf =>
      cases hp' with
      | here =>
        obtain ⟨rfl, rfl⟩ := red_pendSlot (hS.slot hm) hred
        refine ⟨Kept.setMem hkx _ _, .inl ⟨V, _, rfl, ⟨_, _, rfl, .fired hm hf, hN, hta⟩, ?_⟩⟩
        simp [postW, akH, hpm]
      | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; exact (not_red_val hred).elim
    | lift | fired => obtain ⟨rfl, -⟩ := plug_val hp'; exact (not_red_val hred).elim
  · have hN' := hS.nl.pe (m' := M) hN
    obtain ⟨rfl, hN'', hlt⟩ := pe_plug_red hN' hp' hred
    refine ⟨Kept.refl _, .inl ⟨V', _, rfl, ⟨_, _, rfl, hA, hS.nl.pe hN'',
      red_PE_avoid hN' hta (hS.nl.loadsAvoid _ _) hp' hred⟩, ?_⟩⟩
    simp only [postW]; omega

omit hS in
/-- The store lifted further out: the form is kept, `postW` follows the pending frames. -/
theorem ANPost.repend (hV : V.PendFree) {V' V'' : Wrap} {k : RExpr} {M : Mem}
    (h : ANPost L a Mr Es S bx off q V V' k M) {ps : List PendStore} (hP : Wrap.PendIn V ps V')
    (hps : ps = [] ∨ ps = [anSt bx off q]) (hP' : Wrap.PendIn V ps V'') (hlt : V''.pm < V'.pm) :
    ANPost L a Mr Es S bx off q V V'' k M ∧ postW (V.length + 2) V'' k < postW (V.length + 2) V' k := by
  obtain ⟨kA, kN, rfl, hA, hN, hta⟩ := h
  rcases hps with rfl | rfl
  · rw [hP.nil_inv, hP'.nil_inv] at hlt; omega
  · cases hA with
    | lift hm _ hf => exact ⟨⟨_, _, rfl, .lift hm hP' hf, hN, hta⟩, by simp [postW, akH]; omega⟩
    | _ => exact absurd hP.mem_pend (hV _)

omit hS in
/-- The store fired out of the wrapper. -/
theorem ANPost.fire (hV : V.PendFree) {V' : Wrap} {k : RExpr} {M : Mem} (h : ANPost L a Mr Es S bx off q V V' k M)
    (hP : Wrap.PendIn V [anSt bx off q] V') (hlt : V.pm < V'.pm) :
    ANPost L a Mr Es S bx off q V V k (storePtrMem M bx off q) ∧
      postW (V.length + 2) V k < postW (V.length + 2) V' k := by
  obtain ⟨kA, kN, rfl, hA, hN, hta⟩ := h
  cases hA with
  | lift hm _ hf => exact ⟨⟨_, _, rfl, .fired hm hf, hN, hta⟩, by simp [postW, akH]; omega⟩
  | _ => exact absurd hP.mem_pend (hV _)

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {a : Act}
  {Mr : Mem} {Es : List HCell} {S : ANS} {bx off al : Nat} {q : Ptr}

/-- **After the return of `q`**: every run of the comparison under the wrapper `V`, the target
read through the cells `Es`, compares `q` with `NULL` and reaches the value 0, observed in a
memory `m` bounded by `MStar Es` from the return memory `Mr`; at that point the store of `q`
into the target is either still pending in `V'` or made (before or after the comparison). -/
theorem reach_post (hIK : IKeep I K) (hS : PostH L a Mr Es S bx off al q) (hkx : ¬ K bx) {V : Wrap}
    (hV : V.PendFree) {c : ExprCont} {kk : Cont} {stk : List Frame} {log : List Event} (hc : NotAsm c)
    (hfin : ∀ V' m M fp, MStar Es Mr m →
      ((Wrap.PendIn V [anSt bx off q] V' ∧ Observed m M) ∨ (V' = V ∧ Observed (storePtrMem m bx off q) M)) →
      I (.expr (V'.plug (.val (.int 0) fp)) c kk a stk M, log) →
      Reach (openLTS L E) I W Q (.expr (V'.plug (.val (.int 0) fp)) c kk a stk M, log)) :
    ∀ V' k M, ANPost L a Mr Es S bx off q V V' k M → I (.expr (V'.plug k) c kk a stk M, log) →
      Reach (openLTS L E) I W Q (.expr (V'.plug k) c kk a stk M, log) := by
  intro V' k
  induction hμ : postW (V.length + 2) V' k using Nat.strongRecOn generalizing V' k with
  | _ N ih =>
  intro M h hI
  obtain ⟨kA, kN, hk, hA, -⟩ := id h
  obtain ⟨ps, hP, hlv, hko, hps⟩ := hA.pendIn hS hkx
  have hd : k.done = none := by rw [hk]; rfl
  have hn : NotPend k := by rw [hk]; simp [NotPend]
  have hnc := V'.not_conflict_any h.nc
  have hin : ∀ r₀ x r', Plug (V'.plug k) r₀ x r' → Inert L a M r₀ := by
    intro r₀ x r' hp
    rcases Wrap.plug_split _ hp with ⟨V₁, g, V₂, he, rfl, -⟩ | ⟨r'', hp', -⟩
    · exact pendsIn_inert hV hd hP hlv he
    · exact (h.inert hS).1 hp'
  have hinR : ∀ r₀ x r', PlugRet (V'.plug k) r₀ x r' → Inert L a M r₀ := by
    intro r₀ x r' hp
    rcases Wrap.plugRet_split _ hp with ⟨V₁, g, V₂, he, rfl⟩ | ⟨r'', hp'⟩
    · exact pendsIn_inert hV hd hP hlv he
    · exact (h.inert hS).2 hp'
  have hd' := Wrap.plug_done V' hd
  have hex : ∃ s', Step L E log (.expr (V'.plug k) c kk a stk M) none s' := by
    obtain ⟨r₀, x, k', M', hp, hred, hb⟩ := h.exists hS
    exact step_of_red hnc hb (V'.plug_lift hp) hred
  refine reach_silent hI hex (fun l s hs => (step_inert hin hinR hnc hd' hc hs).1) fun s hs => ?_
  obtain ⟨-, r₀, x, r', m', hp, hr, rfl⟩ := step_inert hin hinR hnc hd' hc hs
  rcases Wrap.plug_split _ hp with ⟨V₁, g, V₂, he, rfl, rfl⟩ | ⟨r'', hp', rfl⟩
  · rcases Wrap.frame_red hV hd hn hP he hr with ⟨V'', hP'', hlt, heq, rfl⟩ |
      ⟨i, st, blk, V'', hi, hb, ha, hP'', hlt, heq, rfl⟩
    · rw [heq]
      obtain ⟨h', hlt'⟩ := h.repend hV hP hps hP'' hlt
      exact ih _ (hμ ▸ hlt') V'' k rfl _ h' (hIK.same rfl rfl hI)
    · rw [heq]
      rcases hps with rfl | rfl
      · simp at hi
      · match i, hi with
        | 0, hi =>
          simp at hi; subst hi
          have hV'' : V'' = V := (show Wrap.PendIn V [] V'' by simpa using hP'').nil_inv
          subst V''
          obtain ⟨h', hlt'⟩ := h.fire hV hP hlt
          have hI' := hIK _ (.expr (V.plug k) c kk a stk _) log _ _ rfl rfl (kept_fire hb hkx) hI
          have hupd : M.update (anSt bx off q).blk (Mem.setBytes blk (anSt bx off q).off (anSt bx off q).bytes) =
              storePtrMem M bx off q := by
            simp [setMem, asgLPend, show M.blocks bx = some blk from hb]
          rw [hupd] at hI' ⊢
          exact ih _ (hμ ▸ hlt') V k rfl _ h' hI'
  · rcases h.step hS hkx hV hp' hr with ⟨hkept, ⟨V'', k'', heq, h', hlt⟩ | ⟨fp, m, rfl, hm, hcase⟩⟩
    · rw [heq]
      exact ih _ (hμ ▸ hlt) V'' k'' rfl m' h' (hIK _ _ log M m' rfl rfl hkept hI)
    · exact hfin V' m _ fp hm hcase (hIK _ _ log M m' rfl rfl hkept hI)

end

theorem MStar.kept {K : BlockId → Prop} {Es : List HCell} {m₀ m : Mem} (h : MStar Es m₀ m) : Kept K m₀ m := by
  induction h with
  | refl => exact Kept.refl _
  | tail _ hs ih => exact ih.trans (MStep.kept hs)

/-- The firing of the assignment's pending store is the store of `q`. -/
theorem anSt_fired {M M₁ : Mem} {bx off : Nat} {q : Ptr} (hp : PendsFired [anSt bx off q] M M₁) :
    M₁ = storePtrMem M bx off q := by
  cases hp with
  | fire i st hi hb _ hp' =>
    match i, hi with
    | 0, hi =>
      simp at hi; subst hi
      simp only [anSt, asgLPend, List.eraseIdx_cons_zero] at hb hp'
      cases hp' with
      | nil => simp [storePtrMem, setMem, hb]
      | fire _ _ hi' => simp at hi'

/-! ### The comparison, under a wrapper -/

section
variable {L : Linked} {a : Act} {X : Ctx} {m V : Mem} {Es : List HCell}

/-- The expression the return of `v` plugs, from the waiting one. -/
theorem plugRet_allocHole {S : ANS} {kx kxv kN : RExpr} {fp₀ fp : Footprint} {v : Val} {e : RExpr}
    (hrl : RRel Es kx kxv) (hpl : PE X V S.lhs kxv) (hN : PE X m S.N kN)
    (hpr : PlugRet (.op S.nE S.ty [.op S.nA S.tA [kx, .op S.nC S.tC [.hole fp₀]], kN]) (.hole fp)
      (.val v fp.settleCall) e) :
    e = .op S.nE S.ty [.op S.nA S.tA [kx, .op S.nC S.tC [.val v fp₀.settleCall]], kN] := by
  rcases plugRet_pair_eq hpr with ⟨he, -⟩ | ⟨k₁, hpr₁, rfl⟩ | ⟨k₂, hpr₂, -⟩
  · cases he
  · rcases plugRet_pair_eq hpr₁ with ⟨he, -⟩ | ⟨k₃, hpr₃, -⟩ | ⟨k₃, hpr₃, rfl⟩
    · cases he
    · exact (hrl.not_plugRet_hole hpl hpr₃).elim
    · rcases plugRet_single_eq hpr₃ with ⟨he, -⟩ | ⟨k₄, hpr₄, rfl⟩
      · cases he
      · obtain ⟨he, rfl⟩ := plugRet_hole hpr₄
        cases he; rfl
  · obtain ⟨e₀, he₀⟩ := plugRet_PE hpr₂ hN; cases he₀

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {a : Act}
  {c : ExprCont} {kk : Cont} {stk : List Frame} {bg : BlockId} {vs : List Val}

/-- **`(lhs = (T *)malloc(n)) == NULL` under a wrapper**, the syntax bundled (`ANS`), the
target `lhs` read through the cells `Es` of the memory `m₀` (`AsgHL`, at offset `off` of block
`bx`), `n ≠ 0`. The call's premises are `reach_mallocCtxM`'s, at every memory the run reaches
from `m₀` before the call (`MStar`: a step of the target may commit a cell's pointer), the
designator and the arguments with `m₀`'s values there; after each return of a pointer `q` in a
memory `Mr`, `hpost` gives the target and the comparison there (`PostH`) and `lhs`'s partly
evaluated trees in `Mr`'s view. Every execution makes the call; every one in which the call
returns a pointer `q` (under `malloc`'s contract; a run may also wait in the environment) compares
`q` with `NULL` and reaches the value 0 under the wrapper, observed in a memory `m` bounded by
`MStar Es` from `Mr`, with the store of `q` into the target either still pending in the wrapper
`V'` or made. -/
theorem reach_allocNullW {S : ANS} {m₀ : Mem} {log : List Event} {Es : List HCell} {n : BitVec 64}
    {bx off al : Nat} {tv : QualType} {w : Wrap} (hc : NotAsm c) (hw : w.PendFree) (hIK : IKeep I K)
    (hE : E.contract "malloc" = Libc.malloc)
    (hk : ∀ M, MStar Es m₀ M → ExtOK L E a "malloc" S.fty bg S.es vs M)
    (hrt : S.fty.ret.ty.nonAtomic = .pointer tv) (hvd : fromVoidPtr (.pointer tv) = true)
    (hvg : fromVoidPtr S.tyg.ty = true) (htC : ∃ t, S.tC.ty = .pointer t)
    (hab : ∀ M, MStar Es m₀ M → ∀ abis,
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) M ((argTys S.es).zip vs) M abis → abis = [.mk 64 n])
    (hn : n ≠ 0) (hok : ∀ M, MStar Es m₀ M → MemOK M) (hfa : ∀ M, MStar Es m₀ M → M.choiceOf M.ambNext = none)
    (hz : ∀ M, MStar Es m₀ M → NoEmptyExposed M) (hK : ∀ b, K b → b < m₀.next)
    (hKb : ∀ M, MStar Es m₀ M → ∀ b blk, K b → M.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    (hI : I (.expr (w.plug (.src S.E)) c kk a stk m₀, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "malloc" [.mk 64 n] sp]))
    (hIr : ∀ M s sp hh p, MStar Es m₀ M → MallocAddr n p →
      (n ≠ 0 → MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp]))
        (callMem L a M "malloc" hh S.fty S.es vs) n.toNat p.toNat) →
      I (s, log) → I (s, log ++ mallocEvs n p sp))
    (hW : ∀ c', MallocW c' → W c')
    (hfs : ∀ M, MStar Es m₀ M → FnG ⟨L, a⟩ M bg S.f (.src S.f))
    (hv : ∀ M, MStar Es m₀ M → argVals ⟨L, a⟩ M S.es.toList = some vs)
    (hagF : ∀ M, MStar Es m₀ M → ∀ e₀, Sub e₀ S.f → ValsAgree ⟨L, a⟩ M m₀ e₀)
    (hagA : ∀ M, MStar Es m₀ M → ∀ e ∈ S.es.toList, ∀ e₀, Sub e₀ e → ValsAgree ⟨L, a⟩ M m₀ e₀)
    (hlv : AsgHL ⟨L, a⟩ m₀ Es S.lhs bx off .ptr al)
    (hty : S.lhs.ty.quals.volatile = false ∧ ∃ t, S.lhs.ty.ty = .pointer t) (hkx : ¬ K bx) (hnl : NullE S.N)
    (hpost : ∀ sp hh p q M Mr, MStar Es m₀ M → MallocRet M hh ⟨a.unit, S.fty, argTys S.es, vs⟩ n p (.ptr q) Mr →
      MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp])) (callMem L a M "malloc" hh S.fty S.es vs)
        n.toNat p.toNat → MemOK Mr → AmbJoin Mr (BytesAmb (ptrFrags q)) → Kept K M Mr →
      PostH L a Mr Es S bx off al q ∧ ∀ kxv, PE ⟨L, a⟩ (hview m₀ Es) S.lhs kxv → PE ⟨L, a⟩ (hview Mr Es) S.lhs kxv)
    (h : ∀ ps V' sp hh p q M Mr m M' fp, Wrap.PendIn w.settleCall ps V' → MStar Es m₀ M →
      (∃ t knr, ExtCallOK L E M a.unit "malloc" S.fty (argTys S.es) vs hh t knr) →
      MallocRet M hh ⟨a.unit, S.fty, argTys S.es, vs⟩ n p (.ptr q) Mr →
      MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp])) (callMem L a M "malloc" hh S.fty S.es vs)
        n.toNat p.toNat → MemOK Mr → AmbJoin Mr (BytesAmb (ptrFrags q)) → Kept K M Mr → MStar Es Mr m →
      ((ps = [anSt bx off q] ∧ Observed m M') ∨ (ps = [] ∧ Observed (storePtrMem m bx off q) M')) →
      I (.expr (V'.plug (.val (.int 0) fp)) c kk a stk M', log ++ mallocEvs n p sp) →
      Reach (openLTS L E) I W Q (.expr (V'.plug (.val (.int 0) fp)) c kk a stk M', log ++ mallocEvs n p sp)) :
    Reach (openLTS L E) I W Q (.expr (w.plug (.src S.E)) c kk a stk m₀, log) := by
  have hrf : ∀ g, tv.ty ≠ .function g := by
    rcases tv with ⟨t, qs, x⟩
    cases t <;> simp [fromVoidPtr] at hvd
    intro g h; cases h
  have hS : ∀ M, MStar Es m₀ M → PreH L a m₀ Es S bx off al M := fun M hm =>
    ⟨hlv, hty, hm.hInv, hnl, hvg, htC, hagF M hm, hagA M hm⟩
  have hcall : ∀ {k r₀ x r'} {fn args fty' gen' ty' kids}, EPre ⟨L, a⟩ m₀ Es S bg bx k →
      r₀ = .op (.call fn args fty' gen') ty' kids → Plug (w.plug k) r₀ x r' → ∃ k', Plug k r₀ x k' ∧ r' = w.plug k' := by
    intro k r₀ x r' fn args fty' gen' ty' kids h' he hp
    rcases w.plug_inv hw h'.not_done h'.notPend hp with ⟨f', k₁, hf, he', -, -⟩ | h''
    · subst he; cases f' <;> first | exact (hf _ rfl).elim | simp [WFrame.fill] at he'
    · exact h''
  refine reach_mallocCtxM (f := S.f) (gen := S.gen) (ty := S.tyg)
    (P := fun M r => MStar Es m₀ M ∧ ∃ k, r = w.plug k ∧ EPre ⟨L, a⟩ m₀ Es S bg bx k)
    (μw μpre w) hc hE (fun M r h' => hk M h'.1) hrt hrf (fun M r h' => hab M h'.1) (fun M r h' => hok M h'.1)
    (fun M r h' => hv M h'.1) (fun M r h' => hfa M h'.1) (fun M r h' => hz M h'.1)
    (fun M r h' => by rw [h'.1.hInv.next]; exact hK) (fun M r h' => hKb M h'.1) ?_ ?_ ?_ ?_ ?_ ?_ hIK ?_ hIc
    (fun M r s sp hh p h' => hIr M s sp hh p h'.1) hW ?_ m₀ _ ⟨.refl, _, rfl, .src⟩
  · rintro M r ⟨-, k, rfl, h'⟩
    exact Wrap.plug_done w h'.not_done
  · rintro M r ⟨hm, k, rfl, h'⟩
    obtain ⟨blk₀, hb₀, -, hkd₀⟩ := (hk M hm).blk
    have hpos : ReadyAt S.f S.es S.fty S.gen S.tyg bg vs (w.plug k) := by
      intro fn args fty' gen' ty' kids y e' hp hkd
      obtain ⟨k', hp', rfl⟩ := hcall h' rfl hp
      obtain ⟨fpf, kas, hrf', hav, he⟩ := h'.pos (hS M hm) (hv M hm) _ _ _ _ _ _ _ _ hp' hkd
      exact ⟨fpf, kas, hrf', hav, he⟩
    refine ⟨preOK_ext (fty := S.fty) (es := S.es) (vs := vs) hb₀ hkd₀ (by rw [hE]; exact malloc_preAlways) fun fn args fty' gen' ty' kids y e' hp hkd => ?_,
      fun r₀ x r' hp => ?_, fun r₀ x r' hp => ?_,
      w.not_conflict hw h'.not_done h'.notPend (not_exprConflict_of_reads h'.reads), w.plug_rmwOpen hw h'.rmwOpen⟩
    · obtain ⟨fpf, kas, hrf', hav, he⟩ := hpos _ _ _ _ _ _ _ _ hp hkd
      exact ⟨_, _, _, fpf, kas, hrf', hav, he⟩
    · rcases w.plug_inv hw h'.not_done h'.notPend hp with ⟨f', k₁, hf, rfl, hk₁, -⟩ | ⟨r'', hp', -⟩
      · exact .inl (WFrame.inert_fill hf hk₁)
      · exact (h'.inert (hS M hm)).1 hp'
    · rcases w.plugRet_inv hw h'.not_done h'.notPend hp with ⟨f', k₁, hf, rfl, hk₁, -⟩ | ⟨r'', hp', -⟩
      · exact .inl (WFrame.inert_fill hf hk₁)
      · exact (h'.inert (hS M hm)).2 hp'
  · rintro M r ⟨hm, k, rfl, h'⟩ fn args fty' gen' ty' kids y e' hp hkd
    obtain ⟨k', hp', rfl⟩ := hcall h' rfl hp
    exact h'.pos (hS M hm) (hv M hm) _ _ _ _ _ _ _ _ hp' hkd
  · rintro M r ⟨hm, k, rfl, h'⟩
    rcases h'.progress (hS M hm) (hv M hm) with ⟨r₀, x, k', m', hp, hb, hr⟩ | ⟨fpf, kas, y, k', hrf', hav, hp⟩
    · exact .inl ⟨_, _, _, _, w.plug_lift hp, hb, hr⟩
    · exact .inr ⟨fpf, kas, y, _, hrf', hav, w.plug_lift hp⟩
  · rintro M r ⟨hm, k, rfl, h'⟩ r₀ x r' m' hp hin hred
    obtain ⟨k', hp', rfl⟩ := w.red_inv hw h'.not_done h'.notPend hp hred
    obtain ⟨hms, h'', hlt⟩ := h'.step (hS M hm) (hfs M hm) (hv M hm) hp' hin hred
    exact ⟨⟨hm.step hms, _, rfl, h''⟩, by rw [μw_plug, μw_plug]; exact hlt⟩
  · rintro M r fpf kas fp e' ⟨hm, k, rfl, h'⟩ hp v
    obtain ⟨k', hp', rfl⟩ := hcall h' rfl hp
    obtain ⟨kx, kxv, kN, -, -, -, -, rfl⟩ := h'.plug_call hp'
    exact ⟨_, w.plugRet_lift (.kid (i := 0) rfl (.kid (i := 1) rfl (.kid (i := 0) rfl .here)))⟩
  · rintro M r ⟨hm, k, rfl, -⟩
    exact hIK _ _ log m₀ M rfl rfl hm.kept hI
  · rintro M r e' e'' sp hh p v Mr fp ⟨hm, k, rfl, h'⟩ ⟨fpf, kas, fp₀, hp, hfp₀⟩ hpr hx hret hpl hokM hjn hKt hI'
    obtain ⟨k', hp', rfl⟩ := hcall h' rfl hp
    obtain ⟨kx, kxv, kN, hrl, hpvl, hN, ha, rfl⟩ := h'.plug_call hp'
    rcases w.plugRet_inv hw rfl (by simp [NotPend]) hpr with ⟨f', k₀, hf, he, -, -⟩ | ⟨r'', hpr', rfl⟩
    · cases f' <;> simp [WFrame.fill] at he
    obtain rfl := plugRet_allocHole hrl hpvl hN hpr'
    obtain ⟨q, rfl⟩ : ∃ q, v = .ptr q := by
      rcases hret with ⟨rfl, -⟩ | ⟨-, -, -, ⟨q, rfl, -⟩, -⟩
      · exact absurd rfl hn
      · exact ⟨q, rfl⟩
    obtain ⟨hP, htr⟩ := hpost sp hh p q M Mr hm hret (hpl hn) hokM (hjn q rfl) hKt
    refine reach_post hIK hP hkx hw.settleCall hc ?_ w.settleCall _ Mr
      ⟨_, _, rfl, .conv .refl hrl (htr _ hpvl) (reads_settleCall hfp₀), hnl.pe hN, ha⟩ hI'
    rintro V' m M' fp' hm' (⟨hPV, ho⟩ | ⟨rfl, ho⟩) hI''
    · exact h _ V' sp hh p q M Mr m M' fp' hPV hm hx hret (hpl hn) hokM (hjn q rfl) hKt hm' (.inl ⟨rfl, ho⟩) hI''
    · exact h [] _ sp hh p q M Mr m M' fp' (.nil _) hm hx hret (hpl hn) hokM (hjn q rfl) hKt hm' (.inr ⟨rfl, ho⟩) hI''

/-- **What `(lhs = (T *)malloc(n)) == NULL` gives as an operand** (`OpReach.allocNull`), from
the memory `m₀` and trace `log₀`: the value 0, and a call of `malloc` in a memory `M` of the run
from `m₀` (`MStar`) returning `q` in `Mr`, the store of `q` into offset `off` of `bx` still
pending (`ps`) in the memory `m` of the run from `Mr` with the comparison's observation added,
or made. -/
def ANOut (L : Linked) (E : EnvSpec) (K : BlockId → Prop) (a : Act) (S : ANS) (m₀ : Mem) (log₀ : List Event)
    (Es : List HCell) (n : BitVec 64) (vs : List Val) (bx off : Nat) :
    Int → List PendStore → Mem → List Event → Prop := fun z ps M' log' =>
  z = 0 ∧ ∃ sp hh p q M Mr m, MStar Es m₀ M ∧ (∃ t knr, ExtCallOK L E M a.unit "malloc" S.fty (argTys S.es) vs hh t knr) ∧ MallocRet M hh ⟨a.unit, S.fty, argTys S.es, vs⟩ n p (.ptr q) Mr ∧
    MallocPlaced (E.area (log₀ ++ [.extCall "malloc" [.mk 64 n] sp])) (callMem L a M "malloc" hh S.fty S.es vs)
      n.toNat p.toNat ∧ MemOK Mr ∧ AmbJoin Mr (BytesAmb (ptrFrags q)) ∧ Kept K M Mr ∧ MStar Es Mr m ∧
    PendsLive [anSt bx off q] m ∧ log' = log₀ ++ mallocEvs n p sp ∧
    ((ps = [anSt bx off q] ∧ Observed m M') ∨ (ps = [] ∧ Observed (storePtrMem m bx off q) M'))

/-- The stores `ANOut` leaves pending are live and unprotected. -/
theorem ANOut.live {L : Linked} {E : EnvSpec} {K : BlockId → Prop} {a : Act} {S : ANS} {m₀ : Mem}
    {log₀ : List Event} {Es : List HCell} {n : BitVec 64} {vs : List Val} {bx off : Nat} {z : Int}
    {ps : List PendStore} {M' : Mem} {log' : List Event} (hkx : ¬ K bx)
    (h : ANOut L E K a S m₀ log₀ Es n vs bx off z ps M' log') : PendsLive ps M' ∧ PendsOut K ps := by
  obtain ⟨_, _, _, _, _, _, _, m, _, _, _, _, _, _, _, _, hlv, _, hps⟩ := h
  rcases hps with ⟨rfl, ho⟩ | ⟨rfl, -⟩
  · refine ⟨fun st hst => ?_, fun st hst => by simp at hst; subst hst; exact hkx⟩
    obtain ⟨blk, hb, hal⟩ := hlv st hst
    exact ⟨blk, by rw [congrFun ho.blocks]; exact hb, hal⟩
  · exact ⟨by simp [PendsLive], by simp [PendsOut]⟩

/-- **`(lhs = (T *)malloc(n)) == NULL` is an operand** (`OpReach`, `reach_allocNullW`): its
value is 0, and the store of the pointer `q` returned is still pending (`ps`, in the memory
`m` of the run from the return memory `Mr`, with the comparison's observation) or made. -/
theorem OpReach.allocNull {S : ANS} {m₀ : Mem} {log₀ : List Event} {Es : List HCell} {n : BitVec 64}
    {bx off al : Nat} {tv : QualType} (hIK : IKeep I K)
    (hE : E.contract "malloc" = Libc.malloc)
    (hk : ∀ M, MStar Es m₀ M → ExtOK L E a "malloc" S.fty bg S.es vs M)
    (hrt : S.fty.ret.ty.nonAtomic = .pointer tv) (hvd : fromVoidPtr (.pointer tv) = true)
    (hvg : fromVoidPtr S.tyg.ty = true) (htC : ∃ t, S.tC.ty = .pointer t)
    (hab : ∀ M, MStar Es m₀ M → ∀ abis,
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) M ((argTys S.es).zip vs) M abis → abis = [.mk 64 n])
    (hn : n ≠ 0) (hok : ∀ M, MStar Es m₀ M → MemOK M) (hfa : ∀ M, MStar Es m₀ M → M.choiceOf M.ambNext = none)
    (hz : ∀ M, MStar Es m₀ M → NoEmptyExposed M) (hK : ∀ b, K b → b < m₀.next)
    (hKb : ∀ M, MStar Es m₀ M → ∀ b blk, K b → M.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    (hIc : ∀ s sp, I (s, log₀) → I (s, log₀ ++ [.extCall "malloc" [.mk 64 n] sp]))
    (hIr : ∀ M s sp hh p, MStar Es m₀ M → MallocAddr n p →
      (n ≠ 0 → MallocPlaced (E.area (log₀ ++ [.extCall "malloc" [.mk 64 n] sp]))
        (callMem L a M "malloc" hh S.fty S.es vs) n.toNat p.toNat) →
      I (s, log₀) → I (s, log₀ ++ mallocEvs n p sp))
    (hW : ∀ c', MallocW c' → W c')
    (hfs : ∀ M, MStar Es m₀ M → FnG ⟨L, a⟩ M bg S.f (.src S.f))
    (hv : ∀ M, MStar Es m₀ M → argVals ⟨L, a⟩ M S.es.toList = some vs)
    (hagF : ∀ M, MStar Es m₀ M → ∀ e₀, Sub e₀ S.f → ValsAgree ⟨L, a⟩ M m₀ e₀)
    (hagA : ∀ M, MStar Es m₀ M → ∀ e ∈ S.es.toList, ∀ e₀, Sub e₀ e → ValsAgree ⟨L, a⟩ M m₀ e₀)
    (hlv : AsgHL ⟨L, a⟩ m₀ Es S.lhs bx off .ptr al)
    (hty : S.lhs.ty.quals.volatile = false ∧ ∃ t, S.lhs.ty.ty = .pointer t) (hkx : ¬ K bx) (hnl : NullE S.N)
    (hpost : ∀ sp hh p q M Mr, MStar Es m₀ M → MallocRet M hh ⟨a.unit, S.fty, argTys S.es, vs⟩ n p (.ptr q) Mr →
      MallocPlaced (E.area (log₀ ++ [.extCall "malloc" [.mk 64 n] sp])) (callMem L a M "malloc" hh S.fty S.es vs)
        n.toNat p.toNat → MemOK Mr → AmbJoin Mr (BytesAmb (ptrFrags q)) → Kept K M Mr →
      PostH L a Mr Es S bx off al q ∧ ∀ kxv, PE ⟨L, a⟩ (hview m₀ Es) S.lhs kxv → PE ⟨L, a⟩ (hview Mr Es) S.lhs kxv) :
    OpReach L E I W Q a S.E (fun M log => M = m₀ ∧ log = log₀) (ANOut L E K a S m₀ log₀ Es n vs bx off) := by
  intro w c kk stk M log hc _ hw ⟨hM, hl⟩ hI hcont
  subst M log
  exact reach_allocNullW hc hw hIK hE hk hrt hvd hvg htC hab hn hok hfa hz hK hKb hI hIc hIr hW hfs hv hagF hagA
    hlv hty hkx hnl hpost fun ps V' sp hh p q M Mr m M' fp hP hm hx hret hpl hokM hjn hKt hm' hps hI' =>
      hcont _ ps V' (.inr rfl) hP 0 fp M' _ ⟨rfl, sp, hh, p, q, M, Mr, m, hm, hx, hret, hpl, hokM, hjn, hKt, hm',
        (hpost sp hh p q M Mr hm hret hpl hokM hjn hKt).1.live hm', rfl, hps⟩ hI'

end

/-! ### The rule -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {c : ExprCont} {kk : Cont} {stk : List Frame} {bg : BlockId} {vs : List Val}

/-- **`hpost` of `reach_allocNullW` for a pointer variable** (`AsgPVar`, no cell): after a
call of `malloc(n)`, `n ≠ 0`, that returns `q` in `Mr`, the target and the comparison hold
there (`PostH`), the store of `q` leaving a sound memory (`hokS`), and the variable's partly
evaluated trees are the same. -/
theorem PostH.var {L : Linked} {a : Act} {S : ANS} {m₀ Mr : Mem} {bx al : Nat} {hh : Nat} {c : ExtCall}
    {n p : BitVec 64} {q : Ptr} (hlv : AsgPVar ⟨L, a⟩ m₀ S.lhs bx al) (hnl : NullE S.N)
    (hvg : fromVoidPtr S.tyg.ty = true) (htC : ∃ t, S.tC.ty = .pointer t) (hn : n ≠ 0) (hok : MemOK m₀)
    (hret : MallocRet m₀ hh c n p (.ptr q) Mr) (hokM : MemOK Mr) (hokS : MemOK (storePtrMem Mr bx 0 q)) :
    PostH L a Mr [] S bx 0 al q ∧
      ∀ kxv, PE ⟨L, a⟩ (hview m₀ []) S.lhs kxv → PE ⟨L, a⟩ (hview Mr []) S.lhs kxv := by
  have hbx : bx ≠ m₀.next := by
    obtain ⟨blk, hb, -⟩ := hlv.slot
    intro he; rw [he, hok.fresh _ (Nat.le_refl _)] at hb; cases hb
  rcases hret with ⟨rfl, -⟩ | ⟨-, hp0, -, ⟨q', hq', hhp, hit, hq⟩, hhb, hbo, hM⟩
  · exact absurd rfl hn
  cases hq'
  have hMbx : Mr.blocks bx = m₀.blocks bx := hbo bx hbx
  have hnf : NullFacts Mr q ∧ NullFacts (storePtrMem Mr bx 0 q) q := by
    rcases hq with rfl | ⟨b₁, hne₁, rfl⟩
    · obtain ⟨⟨blk, hb, hal, -, -, -, ha', -⟩, -⟩ := hhb
      have hna : ∀ x, blk.addr = some x → x ≠ 0 := by
        intro x hx h0; rw [ha'] at hx; cases hx
        exact hp0 (BitVec.eq_of_toNat_eq (by simpa using h0))
      exact ⟨NullFacts.blk hb hal hna, NullFacts.blk ((setMem_blocks_ne hbx.symm).trans hb) hal hna⟩
    · obtain ⟨⟨blk₂, hb₂, hal₂, -⟩, -⟩ := hhb
      have h₂ : Mr.isAlive m₀.next := ⟨blk₂, hb₂, hal₂⟩
      have h₁ : Mr.isAlive b₁ := by
        subst hM
        cases hit with
        | two _ hc₁ _ _ _ => obtain ⟨hb₁, hal₁, -⟩ := hc₁; exact ⟨_, hb₁, hal₁⟩
      exact ⟨NullFacts.amb hokM h₁ h₂, NullFacts.amb hokS (isAlive_setMem h₁) (isAlive_setMem h₂)⟩
  refine ⟨⟨(hlv.of_blocks hMbx).asgHL, hlv.ty, hnl, hvg, htC, fun m hm' => by rw [hm'.nil]; exact hnf⟩,
    fun kxv hpe => ?_⟩
  obtain ⟨r, t, l, he, -⟩ := hlv.var
  show PE _ Mr _ _
  rw [he] at hpe ⊢; exact hpe.var_mem

/-- **`(x = (T *)malloc(n)) == NULL`**, the syntax bundled (`ANS`);
`reach_allocNullG`. The instance of `reach_allocNullW` with no wrapper and no cell, the
store fired at the end if it is still pending. -/
theorem reach_allocNullS {S : ANS} {m₀ : Mem} {n : BitVec 64} {bx al : Nat} {tv : QualType}
    (hc : NotAsm c) (hE : E.contract "malloc" = Libc.malloc) (hk : ExtOK L E a "malloc" S.fty bg S.es vs m₀)
    (hrt : S.fty.ret.ty.nonAtomic = .pointer tv) (hvd : fromVoidPtr (.pointer tv) = true)
    (hvg : fromVoidPtr S.tyg.ty = true) (htC : ∃ t, S.tC.ty = .pointer t)
    (hab : ∀ abis, ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m₀ ((argTys S.es).zip vs) m₀ abis →
      abis = [.mk 64 n]) (hn : n ≠ 0)
    (hok : MemOK m₀) (hfa : m₀.choiceOf m₀.ambNext = none) (hz : NoEmptyExposed m₀)
    (hK : ∀ b, K b → b < m₀.next) (hKb : ∀ b blk, K b → m₀.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    (hIK : IKeep I K) (hI : I (.expr (.src S.E) c kk a stk m₀, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "malloc" [.mk 64 n] sp]))
    (hIr : ∀ s sp hh p, MallocAddr n p →
      (n ≠ 0 → MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp]))
        (callMem L a m₀ "malloc" hh S.fty S.es vs) n.toNat p.toNat) →
      I (s, log) → I (s, log ++ mallocEvs n p sp))
    (hW : ∀ c', MallocW c' → W c')
    (hfs : FnG ⟨L, a⟩ m₀ bg S.f (.src S.f)) (hv : argVals ⟨L, a⟩ m₀ S.es.toList = some vs)
    (hlv : AsgPVar ⟨L, a⟩ m₀ S.lhs bx al) (hkx : ¬ K bx) (hxs : ∀ blk, m₀.blocks bx = some blk → blk.shared = false)
    (hnl : NullE S.N)
    (h : ∀ sp hh p q M M' fp, MallocRet m₀ hh ⟨a.unit, S.fty, argTys S.es, vs⟩ n p (.ptr q) M →
      MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp])) (callMem L a m₀ "malloc" hh S.fty S.es vs)
        n.toNat p.toNat →
      HeapPtr M q m₀.next → HeapBlk M m₀.next n.toNat p.toNat →
      Observed (storePtrMem M bx 0 q) M' → MemOK M' → Kept K m₀ M' →
      I (.expr (.val (.int 0) fp) c kk a stk M', log ++ mallocEvs n p sp) →
      Reach (openLTS L E) I W Q (.expr (.val (.int 0) fp) c kk a stk M', log ++ mallocEvs n p sp)) :
    Reach (openLTS L E) I W Q (.expr (.src S.E) c kk a stk m₀, log) := by
  have hrf : ∀ g, tv.ty ≠ .function g := by
    rcases tv with ⟨t, qs, x⟩
    cases t <;> simp [fromVoidPtr] at hvd
    intro g h; cases h
  have hbx : bx ≠ m₀.next := by
    obtain ⟨blk, hb, -⟩ := hlv.slot
    intro he; rw [he, hok.fresh _ (Nat.le_refl _)] at hb; cases hb
  refine reach_allocNullW (w := []) (Es := []) (off := 0) hc (fun _ h => by cases h) hIK hE
    (fun M hm => by rw [hm.nil]; exact hk) hrt hvd hvg htC (fun M hm => by rw [hm.nil]; exact hab) hn
    (fun M hm => by rw [hm.nil]; exact hok) (fun M hm => by rw [hm.nil]; exact hfa)
    (fun M hm => by rw [hm.nil]; exact hz) hK (fun M hm => by rw [hm.nil]; exact hKb) hI hIc
    (fun M s sp hh p hm => by rw [hm.nil]; exact hIr s sp hh p) hW (fun M hm => by rw [hm.nil]; exact hfs)
    (fun M hm => by rw [hm.nil]; exact hv) (fun M hm e₀ _ => by rw [hm.nil]; exact valsAgree_refl _)
    (fun M hm e _ e₀ _ => by rw [hm.nil]; exact valsAgree_refl _) hlv.asgHL hlv.ty hkx hnl ?_ ?_
  · intro sp hh p q M Mr hm hret hpl hokM hjn hKt
    obtain rfl := hm.nil
    have hMbx : Mr.blocks bx = M.blocks bx := by
      rcases hret with ⟨rfl, -⟩ | ⟨-, -, -, -, -, hbo, -⟩
      · exact absurd rfl hn
      · exact hbo bx hbx
    exact PostH.var hlv hnl hvg htC hn hok hret hokM (hokM.setMem (fun blk hb => hxs blk (hMbx ▸ hb)) 0 _ hjn)
  · intro ps V' sp hh p q M Mr m M' fp hPV hm _ hret hpl hokM hjn hKt hm' hps hI'
    obtain rfl := hm.nil
    obtain rfl := hm'.nil
    have hret' := hret
    rcases hret with ⟨rfl, -⟩ | ⟨-, hp0, -, ⟨q', hq', hhp, hit, hq⟩, hhb, hbo, hM⟩
    · exact absurd rfl hn
    cases hq'
    have hMbx : m.blocks bx = M.blocks bx := hbo bx hbx
    have hokS : MemOK (storePtrMem m bx 0 q) := hokM.setMem (fun blk hb => hxs blk (hMbx ▸ hb)) 0 _ hjn
    have hKS : Kept K M (storePtrMem m bx 0 q) := hKt.trans (Kept.setMem hkx _ _)
    rcases hps with ⟨rfl, ho⟩ | ⟨rfl, ho⟩
    · refine reach_firePends hIK ?_ (fun st hst => by simp at hst; subst hst; exact hkx) hc (fun M₁ hpf hI₁ => ?_)
        hPV hI'
      · intro st hst; simp at hst; subst hst
        obtain ⟨blk, hb, hok', -⟩ := (hlv.of_blocks ((congrFun ho.blocks bx).trans hMbx)).slot
        exact ⟨blk, by simpa [asgLPend] using hb, hok'.2.1⟩
      · rw [anSt_fired hpf] at hI₁ ⊢
        have ho' := ho.setMem bx 0 (ptrFrags q)
        exact h sp hh p q m _ fp hret' hpl hhp hhb ho' (hokS.observed ho') (hKS.trans (Observed.kept ho')) hI₁
    · rw [hPV.nil_inv] at hI' ⊢
      exact h sp hh p q m M' fp hret' hpl hhp hhb ho (hokS.observed ho) (hKS.trans (Observed.kept ho)) hI'

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {c : ExprCont} {kk : Cont} {stk : List Frame} {bg : BlockId} {vs : List Val}
  {lhs f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {tyg : QualType} {catg : ValueCat}
  {lg : SrcPos} {cst fe' : Bool} {rp : List ConvKind} {tC : QualType} {catC : ValueCat} {lC : SrcPos}
  {tA : QualType} {catA : ValueCat} {lA : SrcPos} {N : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat}
  {loc : SrcPos} {m₀ : Mem} {n : BitVec 64} {bx al : Nat} {tv : QualType}

/-- **`(x = (T *)malloc(n)) == NULL`** (module documentation): `x` a
pointer variable whose slot `bx` is not protected (`AsgPVar`, `¬ K bx`)
nor shared, `n ≠ 0`, `NULL` as the frontend gives it (`NullE`), the call
of `malloc` as `reach_mallocCtx` asks, its result converted from `void *`
(`fromVoidPtr`). Every execution makes the call, stores the pointer `q`
returned into `x`'s slot and compares `q` with `NULL`, in either order;
the comparison is false (`NullFacts`, for the block pointer `malloc`
may return and for the ambiguous one, `NullFacts.amb`). It
ends with the value 0, in a memory `M'` that is the store's with the
comparison's observation added (`Observed`). -/
theorem reach_allocNullG
    (hc : NotAsm c) (hE : E.contract "malloc" = Libc.malloc) (hk : ExtOK L E a "malloc" fty bg es vs m₀)
    (hrt : fty.ret.ty.nonAtomic = .pointer tv) (hvd : fromVoidPtr (.pointer tv) = true)
    (hvg : fromVoidPtr tyg.ty = true) (htC : ∃ t, tC.ty = .pointer t)
    (hab : ∀ abis, ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m₀ ((argTys es).zip vs) m₀ abis →
      abis = [.mk 64 n]) (hn : n ≠ 0)
    (hok : MemOK m₀) (hfa : m₀.choiceOf m₀.ambNext = none) (hz : NoEmptyExposed m₀)
    (hK : ∀ b, K b → b < m₀.next) (hKb : ∀ b blk, K b → m₀.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    (hIK : IKeep I K)
    (hI : I (.expr (.src (allocNullE lhs f es fty gen tyg catg lg cst fe' rp tC catC lC tA catA lA N fe ty cat loc))
      c kk a stk m₀, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "malloc" [.mk 64 n] sp]))
    (hIr : ∀ s sp hh p, MallocAddr n p →
      (n ≠ 0 → MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp]))
        (callMem L a m₀ "malloc" hh fty es vs) n.toNat p.toNat) →
      I (s, log) → I (s, log ++ mallocEvs n p sp))
    (hW : ∀ c', MallocW c' → W c')
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (hlv : AsgPVar ⟨L, a⟩ m₀ lhs bx al) (hkx : ¬ K bx) (hxs : ∀ blk, m₀.blocks bx = some blk → blk.shared = false)
    (hnl : NullE N)
    (h : ∀ sp hh p q M M' fp, MallocRet m₀ hh ⟨a.unit, fty, argTys es, vs⟩ n p (.ptr q) M →
      MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp])) (callMem L a m₀ "malloc" hh fty es vs)
        n.toNat p.toNat →
      HeapPtr M q m₀.next → HeapBlk M m₀.next n.toNat p.toNat →
      Observed (storePtrMem M bx 0 q) M' → MemOK M' → Kept K m₀ M' →
      I (.expr (.val (.int 0) fp) c kk a stk M', log ++ mallocEvs n p sp) →
      Reach (openLTS L E) I W Q (.expr (.val (.int 0) fp) c kk a stk M', log ++ mallocEvs n p sp)) :
    Reach (openLTS L E) I W Q
      (.expr (.src (allocNullE lhs f es fty gen tyg catg lg cst fe' rp tC catC lC tA catA lA N fe ty cat loc))
        c kk a stk m₀, log) :=
  reach_allocNullS (S := ⟨lhs, f, es, fty, gen, tyg, catg, lg, cst, fe', rp, tC, catC, lC, tA, catA, lA, N, fe, ty,
    cat, loc⟩) hc hE hk hrt hvd hvg htC hab hn hok hfa hz hK hKb hIK hI hIc hIr hW hfs hv hlv hkx hxs hnl h

/-- **`if ((x = (T *)malloc(n)) == NULL) t else e`** (`reach_allocNullG`):
the `else` branch, from the memory after the store and the comparison's
observation. -/
theorem reach_iteAllocNull {t e : Stmt}
    (hE : E.contract "malloc" = Libc.malloc) (hk : ExtOK L E a "malloc" fty bg es vs m₀)
    (hrt : fty.ret.ty.nonAtomic = .pointer tv) (hvd : fromVoidPtr (.pointer tv) = true)
    (hvg : fromVoidPtr tyg.ty = true) (htC : ∃ t, tC.ty = .pointer t)
    (hab : ∀ abis, ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m₀ ((argTys es).zip vs) m₀ abis →
      abis = [.mk 64 n]) (hn : n ≠ 0)
    (hok : MemOK m₀) (hfa : m₀.choiceOf m₀.ambNext = none) (hz : NoEmptyExposed m₀)
    (hK : ∀ b, K b → b < m₀.next) (hKb : ∀ b blk, K b → m₀.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    (hIK : IKeep I K)
    (hI : I (.stmt (.ite (allocNullE lhs f es fty gen tyg catg lg cst fe' rp tC catC lC tA catA lA N fe ty cat loc)
      t e) kk a stk m₀, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "malloc" [.mk 64 n] sp]))
    (hIr : ∀ s sp hh p, MallocAddr n p →
      (n ≠ 0 → MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp]))
        (callMem L a m₀ "malloc" hh fty es vs) n.toNat p.toNat) →
      I (s, log) → I (s, log ++ mallocEvs n p sp))
    (hW : ∀ c', MallocW c' → W c')
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (hlv : AsgPVar ⟨L, a⟩ m₀ lhs bx al) (hkx : ¬ K bx) (hxs : ∀ blk, m₀.blocks bx = some blk → blk.shared = false)
    (hnl : NullE N)
    (h : ∀ sp hh p q M M', MallocRet m₀ hh ⟨a.unit, fty, argTys es, vs⟩ n p (.ptr q) M →
      MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp])) (callMem L a m₀ "malloc" hh fty es vs)
        n.toNat p.toNat →
      HeapPtr M q m₀.next → HeapBlk M m₀.next n.toNat p.toNat →
      Observed (storePtrMem M bx 0 q) M' → MemOK M' → Kept K m₀ M' →
      I (.stmt e kk a stk M', log ++ mallocEvs n p sp) →
      Reach (openLTS L E) I W Q (.stmt e kk a stk M', log ++ mallocEvs n p sp)) :
    Reach (openLTS L E) I W Q
      (.stmt (.ite (allocNullE lhs f es fty gen tyg catg lg cst fe' rp tC catC lC tA catA lA N fe ty cat loc) t e)
        kk a stk m₀, log) :=
  Only.reachK ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ hI <|
    reach_allocNullG notAsm_ite hE hk hrt hvd hvg htC hab hn hok hfa hz hK hKb hIK (hIK.same rfl rfl hI) hIc hIr hW
      hfs hv hlv hkx hxs hnl fun sp hh p q M M' fp hr hpl hhp hhb ho hokM hKt hI' => by
        refine Only.reachK only_iteV hI' ?_
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        exact h sp hh p q M M' hr hpl hhp hhb ho hokM hKt (hIK.same rfl rfl hI')

end

end VerifiedCC.Logic.VCG
