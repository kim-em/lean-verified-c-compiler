/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.MallocCtx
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

* Before the call (`CPre`, `APre`, `EPre`): the source, or the nodes with
  `x` and `N` partly evaluated and the call as it is evaluated
  (`CallG`). Every execution makes the call (`reach_mallocCtx`).
* After the return of the pointer `q` (`Post`): the conversion's node
  over `q`, the assignment's node, its pending store under the
  comparison or lifted above it, the comparison of `q` with `N`, and
  its value. The store may be made before or after the comparison.
  The comparison of a successful `malloc`'s pointer with null is false
  (`NullFacts`: for the block pointer, `NullFacts.blk`; for the
  ambiguous pointer `Mem.IntToPtr.two` may give, of two live blocks,
  `NullFacts.amb`, the observation `ObsCon.nullAmbR`'s).
* `reach_allocNullG`: every execution stores `q` into `x` and ends with
  the comparison's value 0, the memory the store's with the comparison's
  observation added (`Observed`). `reach_iteAllocNull`: the `if`
  statement on it takes its `else` branch.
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

/-- **The comparison before the call.** -/
inductive EPre : RExpr → Prop
  | src : EPre (.src S.E)
  | node {kA kN} : APre X m S bg kA → PE X m S.N kN → TAvoid bx kN → EPre (.op S.nE S.ty [kA, kN])

end

/-- The work left before the call. -/
def μpre : RExpr → Nat
  | .src (.mk (.cmp _ _ a b _) _ _ _) => μa (.src a) + esz b + 3
  | .op _ _ [kA, kN] => μa kA + μ kN + 2
  | _ => 0

/-! ### After the return -/

section
variable (X : Ctx) (M : Mem) (S : ANS) (bx : BlockId) (q : Ptr)

/-- The assignment after the return of `q`. -/
inductive APost : RExpr → Prop
  | conv {kx fp} : PE X M S.lhs kx → Reads fp → APost (.op S.nA S.tA [kx, .op S.nC S.tC [.val (.ptr q) fp]])
  | val {kx fp} : PE X M S.lhs kx → Reads fp → APost (.op S.nA S.tA [kx, .val (.ptr q) fp])
  | pend {fp} : WAt bx fp → APost (.pend (asgPPend bx q) (.val (.ptr q) fp))

/-- **The comparison after the return of `q`**, in the memory `M` of the
return, after the store (`storePtrMem M bx 0 q`), or after the
comparison's observation. -/
inductive Post : Mem → RExpr → Prop
  | node {kA kN} : APost X M S bx q kA → PE X M S.N kN → TAvoid bx kN → Post M (.op S.nE S.ty [kA, kN])
  | lift {fp kN} : WAt bx fp → PE X M S.N kN → TAvoid bx kN →
      Post M (.pend (asgPPend bx q) (.op S.nE S.ty [.val (.ptr q) fp, kN]))
  | vd {fp kN} : WAt bx fp → PE X M S.N kN → TAvoid bx kN →
      Post (storePtrMem M bx 0 q) (.op S.nE S.ty [.val (.ptr q) fp, kN])
  | pval {M' fp} : Observed M M' → Post M' (.pend (asgPPend bx q) (.val (.int 0) fp))
  | done {M' fp} : Observed (storePtrMem M bx 0 q) M' → Post M' (.val (.int 0) fp)

end

/-- The work left in the left operand after the return. -/
def νA : RExpr → Nat
  | .op _ _ [kx, kC] => μ kx + μ kC + 3
  | .pend _ _ => 2
  | _ => 0

/-- The work left after the return. -/
def ν : RExpr → Nat
  | .op _ _ [kA, kN] => νA kA + μ kN + 3
  | .pend _ e => ν e + 1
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

section
variable {L : Linked} {a : Act} {M : Mem} {S : ANS} {bx al : Nat} {q : Ptr} {K : BlockId → Prop}

theorem Post.kept {M' : Mem} {r : RExpr} (hkx : ¬ K bx) (h : Post ⟨L, a⟩ M S bx q M' r) : Kept K M M' := by
  cases h with
  | node => exact Kept.refl _
  | lift => exact Kept.refl _
  | vd => exact Kept.setMem hkx _ _
  | pval ho => exact Observed.kept ho
  | done ho => exact (Kept.setMem hkx _ _).trans (Observed.kept ho)

theorem Post.heapSame {M' : Mem} {r : RExpr} (h : Post ⟨L, a⟩ M S bx q M' r) : HeapSame M M' := by
  cases h with
  | node => exact HeapSame.refl _
  | lift => exact HeapSame.refl _
  | vd => exact HeapSame.storePtrMem _ _ _ _
  | pval ho => exact HeapSame.of_blocks ho.blocks
  | done ho => exact (HeapSame.storePtrMem _ _ _ _).trans (HeapSame.of_blocks ho.blocks)

theorem Post.nc {M' : Mem} {r : RExpr} (h : Post ⟨L, a⟩ M S bx q M' r) : ¬ ExprConflict r := by
  cases h with
  | node hA hN ha =>
    refine not_exprConflict_two hA.nc hN.not_exprConflict ?_
    obtain ⟨h₁, h₂⟩ := hN.not_conflict ha hA.wat
    exact not_kidsConflict_pair h₂ h₁
  | lift hf hN ha => exact not_exprConflict_pend' (not_exprConflict_valN hf hN ha)
  | vd hf hN ha => exact not_exprConflict_valN hf hN ha
  | pval => exact not_exprConflict_pend
  | done => rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1

theorem APost.νA_pos {k : RExpr} (h : APost ⟨L, a⟩ M S bx q k) : 0 < νA k := by
  cases h <;> simp [νA]

variable (hlv : AsgPVar ⟨L, a⟩ M S.lhs bx al) (hnl : NullE S.N) (hvd : fromVoidPtr S.tyg.ty = true)
  (htC : ∃ t, S.tC.ty = .pointer t) (hnf : NullFacts M q) (hnf' : NullFacts (storePtrMem M bx 0 q) q)
include hlv hnl hvd htC hnf hnf'

theorem Post.allInert {M' : Mem} {r : RExpr} (h : Post ⟨L, a⟩ M S bx q M' r) (hd : r.done = none) :
    AllInert L a M' r := by
  cases h with
  | node hA hN ha =>
    refine .op (inert_cmp_pre hA.not_done) fun k hk => ?_
    simp at hk; rcases hk with rfl | rfl
    · exact hA.allInert hlv hvd htC
    · exact .pe hN
  | lift hf hN ha =>
    refine .pend hlv.inert_pendE (.op (inert_cmp (cmp_hex hnl hnf hf hN ha)) fun k hk => ?_)
    simp at hk; rcases hk with rfl | rfl
    · exact .val
    · exact .pe hN
  | vd hf hN ha =>
    refine .op (inert_cmp (cmp_hex hnl hnf' hf hN ha)) fun k hk => ?_
    simp at hk; rcases hk with rfl | rfl
    · exact .val
    · exact .pe (hnl.pe hN)
  | pval ho => exact .pend (hlv.of_blocks (congrFun ho.blocks bx)).inert_pendE .val
  | done => simp [RExpr.done] at hd

omit hnf in
theorem Post.progress {M' : Mem} {r : RExpr} (h : Post ⟨L, a⟩ M S bx q M' r) (hd : r.done = none) :
    ∃ r₀ x r' m', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ M' x m' := by
  cases h with
  | node hA hN ha =>
    obtain ⟨r₀, y, k', m', hp, hb, hred⟩ := hA.progress hlv hvd htC
    exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hb, hred⟩
  | lift hf hN ha =>
    obtain ⟨blk, hb, hok, -⟩ := hlv.slot
    exact ⟨_, _, _, _, .here, rfl, .pendFire (by simpa [asgPPend] using hb) hok.2.1⟩
  | @vd fp kN hf hN ha =>
    have hN' := hnl.pe (m' := storePtrMem M bx 0 q) hN
    cases hdn : kN.done with
    | none =>
      obtain ⟨r₀, y, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hN' hdn
      exact ⟨_, _, _, _, .kid (i := 1) rfl hp, he₀.not_builtin, hred⟩
    | some _ =>
      obtain ⟨r', m', hred⟩ := cmp_hex hnl hnf' hf hN ha _ .refl (by
        intro k hk; simp at hk; rcases hk with rfl | rfl
        · simp [RExpr.done]
        · simp [hdn])
      exact ⟨_, _, _, _, .here, rfl, hred⟩
  | pval ho =>
    obtain ⟨blk, hb, hok, -⟩ := (hlv.of_blocks (congrFun ho.blocks bx)).slot
    exact ⟨_, _, _, _, .here, rfl, .pendFire (by simpa [asgPPend] using hb) hok.2.1⟩
  | done => simp [RExpr.done] at hd

omit hvd htC in
/-- **The steps after the return** stay among the forms, and the work
decreases. -/
theorem Post.step {M' : Mem} {r r₀ x r' : RExpr} {m' : Mem} (h : Post ⟨L, a⟩ M S bx q M' r) (hd : r.done = none)
    (hp : Plug r r₀ x r') (hred : Red ⟨L, a⟩ r₀ M' x m') :
    Post ⟨L, a⟩ M S bx q m' r' ∧ ν r' < ν r := by
  cases h with
  | node hA hN ha =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩ | ⟨kN', hp', rfl⟩
    · cases hA with
      | conv => exact (not_red_cmp (.inl rfl) (fun _ _ h => by cases h) (fun _ _ h => PE.not_pend (h ▸ hN)) hred).elim
      | val => exact (not_red_cmp (.inl rfl) (fun _ _ h => by cases h) (fun _ _ h => PE.not_pend (h ▸ hN)) hred).elim
      | pend hf =>
        obtain ⟨rfl, rfl⟩ := red_cmp_pend (fun _ _ h => PE.not_pend (h ▸ hN)) hred
        exact ⟨.lift hf hN ha, by simp only [ν, νA]; omega⟩
    · have hpos := hA.νA_pos
      rcases hA.step hlv hp' hred with ⟨rfl, hA', hlt⟩ | ⟨rfl, fp, rfl, hw⟩
      · exact ⟨.node hA' hN ha, by simp only [ν]; omega⟩
      · refine ⟨.vd hw hN ha, ?_⟩
        simp only [ν]
        rw [show νA (RExpr.val (.ptr q) fp) = 0 from rfl]
        omega
    · obtain ⟨rfl, hN', hlt⟩ := pe_plug_red hN hp' hred
      exact ⟨.node hA hN' (red_PE_avoid hN ha (hnl.loadsAvoid _ _) hp' hred), by simp only [ν]; omega⟩
  | lift hf hN ha =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hlv.red_pendE hred
      exact ⟨.vd hf hN ha, by simp [ν]⟩
    | pend hp' =>
      rcases plug_pair hp' with ⟨rfl, rfl⟩ | ⟨kA', hp'', rfl⟩ | ⟨kN', hp'', rfl⟩
      · obtain ⟨fp', rfl, ho⟩ := cmp_red hnl hnf hN hred
        exact ⟨.pval ho, by simp [ν]⟩
      · obtain ⟨rfl, -⟩ := plug_val hp''; exact (not_red_val hred).elim
      · obtain ⟨rfl, hN', hlt⟩ := pe_plug_red hN hp'' hred
        exact ⟨.lift hf hN' (red_PE_avoid hN ha (hnl.loadsAvoid _ _) hp'' hred), by simp only [ν, νA]; omega⟩
  | @vd fp kN hf hN ha =>
    have hN₁ := hnl.pe (m' := storePtrMem M bx 0 q) hN
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩ | ⟨kN', hp', rfl⟩
    · obtain ⟨fp', rfl, ho⟩ := cmp_red hnl hnf' hN hred
      exact ⟨.done ho, by simp [ν]⟩
    · obtain ⟨rfl, -⟩ := plug_val hp'; exact (not_red_val hred).elim
    · obtain ⟨rfl, hN', hlt⟩ := pe_plug_red hN₁ hp' hred
      exact ⟨.vd hf (hnl.pe hN') (red_PE_avoid hN₁ ha (hnl.loadsAvoid _ _) hp' hred), by simp only [ν, νA]; omega⟩
  | pval ho =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := (hlv.of_blocks (congrFun ho.blocks bx)).red_pendE hred
      exact ⟨.done (ho.setMem bx 0 (ptrFrags q)), by simp [ν]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact (not_red_val hred).elim
  | done => simp [RExpr.done] at hd

end

/-- **After the return of `q`**: every execution stores `q` into `x`'s
slot `bx` and compares `q` with `NULL`, in either order, the comparison
false (`NullFacts`, in the memory of the return and in that of the
store). It ends with the value 0, in the store's memory with the
comparison's observation (`Observed`). -/
theorem reach_allocPost {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    {L : Linked} {a : Act} {c : ExprCont} {kk : Cont} {stk : List Frame} {M : Mem} {S : ANS} {bx al : Nat}
    {q : Ptr} (hc : NotAsm c) (hlv : AsgPVar ⟨L, a⟩ M S.lhs bx al) (hnl : NullE S.N)
    (hvd : fromVoidPtr S.tyg.ty = true) (htC : ∃ t, S.tC.ty = .pointer t) (hnf : NullFacts M q)
    (hnf' : NullFacts (storePtrMem M bx 0 q) q) (hIK : IKeep I K) (hkx : ¬ K bx) {r : RExpr}
    (hP : Post ⟨L, a⟩ M S bx q M r) (hI : I (.expr r c kk a stk M, log))
    (h : ∀ M' fp, Observed (storePtrMem M bx 0 q) M' → I (.expr (.val (.int 0) fp) c kk a stk M', log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int 0) fp) c kk a stk M', log)) :
    Reach (openLTS L E) I W Q (.expr r c kk a stk M, log) := by
  have hI' : ∀ M' r', Post ⟨L, a⟩ M S bx q M' r' → I (.expr r' c kk a stk M', log) :=
    fun M' r' hP' => hIK _ _ log M M' rfl rfl (hP'.kept hkx) hI hP'.heapSame.ok
  refine reach_calls (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M' r' => Post ⟨L, a⟩ M S bx q M' r') ν hc hI' ?_ ?_ ?_ ?_ ?_ M r hP
  · rintro M' r' hP' hd
    cases hP' with
    | done ho => exact h _ _ ho (hI' _ _ (.done ho))
    | _ => simp [RExpr.done] at hd
  · intro M' r' hP' hd
    have hai := hP'.allInert hlv hnl hvd htC hnf hnf' hd
    exact ⟨preOK_none fun _ _ _ _ _ _ _ _ hp => hai.noCall hp, fun _ _ _ hp => .inl (hai.plug _ _ _ hp),
      fun _ _ _ hp => .inl (hai.plugRet _ _ _ hp), hP'.nc, fun _ _ _ _ _ _ _ _ hp => (hai.noCall hp).elim⟩
  · intro M' r' hP' hd
    obtain ⟨r₀, x, r'', m', hp, hb, hred⟩ := hP'.progress hlv hnl hvd htC hnf' hd
    exact step_of_red hP'.nc hb hp hred
  · intro M' r' hP' hd r₀ x r'' m' hp _ hred
    exact hP'.step hlv hnl hnf hnf' hd hp hred
  · intro M' r' hP' hd l s hcs
    exfalso
    obtain ⟨fn, args, fty', gen', ty', kids, y, e', hp, -⟩ := callStep_call hcs
    exact (hP'.allInert hlv hnl hvd htC hnf hnf' hd).noCall hp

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

section
variable {L : Linked} {a : Act} {m : Mem} {S : ANS} {bg bx : BlockId} {vs : List Val} {al : Nat}

theorem EPre.not_done {k : RExpr} (h : EPre ⟨L, a⟩ m S bg bx k) : k.done = none := by cases h <;> rfl

theorem EPre.reads {k : RExpr} (h : EPre ⟨L, a⟩ m S bg bx k) : Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | node hA hN _ => simpa [RExpr.touched, touchedList] using reads_append hA.reads hN.reads

theorem EPre.rmwOpen {k : RExpr} (h : EPre ⟨L, a⟩ m S bg bx k) : k.rmwOpen = false := by
  cases h with
  | src => rfl
  | node hA hN _ => simp [RExpr.rmwOpen, heldRead, rmwOpenList, hA.rmwOpen, hN.rmwOpen]

theorem EPre.redexes {k : RExpr} (h : EPre ⟨L, a⟩ m S bg bx k) (hlv : AsgPVar ⟨L, a⟩ m S.lhs bx al)
    (hvd : fromVoidPtr S.tyg.ty = true) (htC : ∃ t, S.tC.ty = .pointer t) : Redexes L a m k := by
  cases h with
  | src => exact .src (by intros; simp)
  | node hA hN _ =>
    refine .op (.inl (inert_cmp_pre hA.not_done)) fun k hk => ?_
    simp at hk; rcases hk with rfl | rfl
    · exact hA.redexes hlv hvd htC
    · exact .pe hN

theorem EPre.plug_call {k y k' : RExpr} {fn args fty' gen' ty' kids} (h : EPre ⟨L, a⟩ m S bg bx k)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) y k') :
    ∃ kx kN, PE ⟨L, a⟩ m S.lhs kx ∧ PE ⟨L, a⟩ m S.N kN ∧ TAvoid bx kN ∧
      k' = .op S.nE S.ty [.op S.nA S.tA [kx, .op S.nC S.tC [y]], kN] := by
  cases h with
  | src => cases (plug_src hp).1
  | @node kA kN hA hN ha =>
    rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · obtain ⟨kx, hpe, rfl⟩ := hA.plug_call hp₁
      exact ⟨kx, kN, hpe, hN, ha, rfl⟩
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hN; cases he₀

theorem EPre.pos {k : RExpr} (h : EPre ⟨L, a⟩ m S bg bx k) (hv : argVals ⟨L, a⟩ m S.es.toList = some vs) :
    ReadyAt S.f S.es S.fty S.gen S.tyg bg vs k := by
  intro fn args fty' gen' ty' kids y e' hp hkd
  cases h with
  | src => cases (plug_src hp).1
  | node hA hN _ =>
    rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · exact hA.pos hv _ _ _ _ _ _ _ _ hp₁ hkd
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hN; cases he₀

theorem EPre.progress {k : RExpr} (h : EPre ⟨L, a⟩ m S bg bx k) (hv : argVals ⟨L, a⟩ m S.es.toList = some vs) :
    (∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ m x m) ∨
      ∃ fpf kas y k', Reads fpf ∧ ArgVals kas vs ∧ Plug k (readyG S.f S.es S.fty S.gen S.tyg bg fpf kas) y k' := by
  cases h with
  | src => exact .inl ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | node hA hN _ =>
    rcases hA.progress hv with ⟨r₀, y, k', hp, hb, hr⟩ | ⟨fpf, kas, y, k', hrf, hav, hp⟩
    · exact .inl ⟨_, _, _, .kid (i := 0) rfl hp, hb, hr⟩
    · exact .inr ⟨fpf, kas, y, _, hrf, hav, .kid (i := 0) rfl hp⟩

theorem EPre.step {k r₀ x k' : RExpr} {m' : Mem} (h : EPre ⟨L, a⟩ m S bg bx k) (hlv : AsgPVar ⟨L, a⟩ m S.lhs bx al)
    (hnl : NullE S.N) (hfs : FnG ⟨L, a⟩ m bg S.f (.src S.f)) (hv : argVals ⟨L, a⟩ m S.es.toList = some vs)
    (hp : Plug k r₀ x k') (hin : Inert L a m r₀) (hred : Red ⟨L, a⟩ r₀ m x m') :
    m' = m ∧ EPre ⟨L, a⟩ m S bg bx k' ∧ μpre k' < μpre k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨rfl, .node .src (hnl.src m) (fun t ht => by simp [RExpr.touched] at ht), by simp [μpre, μa, μ]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | node hA hN ha =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩ | ⟨kN', hp', rfl⟩
    · exact (not_red_cmp (.inl hA.not_done) hA.not_pend (fun _ _ h => PE.not_pend (h ▸ hN)) hred).elim
    · obtain ⟨rfl, hA', hlt⟩ := hA.step hlv hfs hv hp' hin hred
      exact ⟨rfl, .node hA' hN ha, by simp only [μpre]; omega⟩
    · obtain ⟨rfl, hN', hlt⟩ := pe_plug_red hN hp' hred
      exact ⟨rfl, .node hA hN' (red_PE_avoid hN ha (hnl.loadsAvoid _ _) hp' hred), by simp only [μpre]; omega⟩

end

/-! ### The rule -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {c : ExprCont} {kk : Cont} {stk : List Frame} {bg : BlockId} {vs : List Val}

/-- The expression the return of `v` plugs, from the waiting one. -/
theorem plugRet_allocHole {S : ANS} {m : Mem} {kx kN : RExpr} {fp₀ fp : Footprint} {v : Val} {e : RExpr}
    (hpe : PE ⟨L, a⟩ m S.lhs kx) (hN : PE ⟨L, a⟩ m S.N kN)
    (hpr : PlugRet (.op S.nE S.ty [.op S.nA S.tA [kx, .op S.nC S.tC [.hole fp₀]], kN]) (.hole fp)
      (.val v fp.settleCall) e) :
    e = .op S.nE S.ty [.op S.nA S.tA [kx, .op S.nC S.tC [.val v fp₀.settleCall]], kN] := by
  rcases plugRet_pair_eq hpr with ⟨he, -⟩ | ⟨k₁, hpr₁, rfl⟩ | ⟨k₂, hpr₂, -⟩
  · cases he
  · rcases plugRet_pair_eq hpr₁ with ⟨he, -⟩ | ⟨k₃, hpr₃, -⟩ | ⟨k₃, hpr₃, rfl⟩
    · cases he
    · obtain ⟨e₀, he₀⟩ := plugRet_PE hpr₃ hpe; cases he₀
    · rcases plugRet_single_eq hpr₃ with ⟨he, -⟩ | ⟨k₄, hpr₄, rfl⟩
      · cases he
      · obtain ⟨he, rfl⟩ := plugRet_hole hpr₄
        cases he; rfl
  · obtain ⟨e₀, he₀⟩ := plugRet_PE hpr₂ hN; cases he₀

/-- **`(x = (T *)malloc(n)) == NULL`**, the syntax bundled (`ANS`);
`reach_allocNullG`. -/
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
  obtain ⟨blk₀, hb₀, -, hkd₀⟩ := hk.blk
  have hpre : ∀ r, EPre ⟨L, a⟩ m₀ S bg bx r → PreOK L E log r a m₀ := fun r h' =>
    preOK_ext hb₀ hkd₀ (by rw [hE]; exact malloc_preAlways) fun fn args fty' gen' ty' kids y e' hp hkd => by
      obtain ⟨fpf, kas, hrf', hav, he⟩ := h'.pos hv _ _ _ _ _ _ _ _ hp hkd
      exact ⟨_, _, _, fpf, kas, hrf', hav, he⟩
  have hbx : bx ≠ m₀.next := by
    obtain ⟨blk, hb, -⟩ := hlv.slot
    intro he; rw [he, hok.fresh _ (Nat.le_refl _)] at hb; cases hb
  refine reach_mallocCtx (P := EPre ⟨L, a⟩ m₀ S bg bx) μpre hc hE hk hrt hrf hab hok hv hfa hz hK hKb
    (fun r h' => h'.not_done)
    (fun r h' => ⟨hpre r h', (h'.redexes hlv hvg htC).plug, (h'.redexes hlv hvg htC).plugRet,
      not_exprConflict_of_reads h'.reads, h'.rmwOpen⟩)
    (fun r h' => h'.pos hv) (fun r h' => h'.progress hv)
    (fun r h' r₀ x r' m' hp hin hred => h'.step hlv hnl hfs hv hp hin hred)
    ?_ hIK .src hI hIc hIr hW ?_
  · intro r fpf kas fp e' h' hp v
    obtain ⟨kx, kN, -, -, -, rfl⟩ := h'.plug_call hp
    exact ⟨_, .kid (i := 0) rfl (.kid (i := 1) rfl (.kid (i := 0) rfl .here))⟩
  · rintro r e' e'' sp hh p v M fp h' ⟨fpf, kas, fp₀, hp, hfp₀⟩ hpr - hret hpl hokM hjn hKt hI'
    obtain ⟨kx, kN, hpe, hN, ha, rfl⟩ := h'.plug_call hp
    obtain rfl := plugRet_allocHole hpe hN hpr
    have hret' := hret
    rcases hret with ⟨rfl, -⟩ | ⟨-, hp0, -, ⟨q, rfl, hhp, hit, hq⟩, hhb, hbo, hM⟩
    · exact absurd rfl hn
    have hMbx : M.blocks bx = m₀.blocks bx := hbo bx hbx
    have hlvM := hlv.of_blocks hMbx
    have hpeM : PE ⟨L, a⟩ M S.lhs kx := by
      obtain ⟨r, t, l, he, -⟩ := hlv.var
      rw [he] at hpe ⊢; exact hpe.var_mem
    have hokS : MemOK (storePtrMem M bx 0 q) := hokM.setMem (fun blk hb => hxs blk (hMbx ▸ hb)) 0 _ (hjn q rfl)
    have hnf : NullFacts M q ∧ NullFacts (storePtrMem M bx 0 q) q := by
      rcases hq with rfl | ⟨b₁, hne₁, rfl⟩
      · obtain ⟨⟨blk, hb, hal, -, -, -, ha', -⟩, -⟩ := hhb
        have hna : ∀ x, blk.addr = some x → x ≠ 0 := by
          intro x hx h0; rw [ha'] at hx; cases hx
          exact hp0 (BitVec.eq_of_toNat_eq (by simpa using h0))
        exact ⟨NullFacts.blk hb hal hna, NullFacts.blk ((setMem_blocks_ne hbx.symm).trans hb) hal hna⟩
      · obtain ⟨⟨blk₂, hb₂, hal₂, -⟩, -⟩ := hhb
        have h₂ : M.isAlive m₀.next := ⟨blk₂, hb₂, hal₂⟩
        have h₁ : M.isAlive b₁ := by
          subst hM
          cases hit with
          | two _ hc₁ _ _ _ => obtain ⟨hb₁, hal₁, -⟩ := hc₁; exact ⟨_, hb₁, hal₁⟩
        exact ⟨NullFacts.amb hokM h₁ h₂, NullFacts.amb hokS (isAlive_setMem h₁) (isAlive_setMem h₂)⟩
    refine reach_allocPost (S := S) hc hlvM hnl hvg htC hnf.1 hnf.2 hIK hkx
      (.node (.conv hpeM (reads_settleCall hfp₀)) (hnl.pe hN) ha) hI' fun M' fp' ho hI'' => ?_
    exact h sp hh p q M M' fp' hret' (hpl hn) hhp hhb ho (hokS.observed ho)
      (hKt.trans ((Kept.setMem hkx _ _).trans (Observed.kept ho))) hI''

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
