/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Rules
import VerifiedCCLogic.PtrCells

/-!
# Pointer values in statements

* `exec_ptr`: a pure pointer expression (`ptrVal`) evaluates silently to
  its pointer, leaving the memory as it is (`PtrOut`), as `exec_pure`
  does for an integer one.
* `exec_initPtr`: a declaration of a pointer object with a pure pointer
  initialiser, `int *end = table + 12;`: the object's cell then holds the
  pointer (`storePtrMem`). It is made of `exec_initEnter`, the start of
  the evaluation of any initialiser of a scalar, and `exec_initValPtr`,
  its value stored (`exec_initValInt` for an integer).
* `exec_retPtr`: `return e;` of a pure pointer expression.
* `exec_ptrIncDec`: `p++`, `p--`, `++p` and `--p` on a non-volatile
  pointer variable (C11 6.5.2.4, 6.5.3.1, 6.5.6p8), against
  `Red.ptrIncDec`: the operand designates its cell, then one step reads
  the pointer (`ptrCellAt`), moves it by the element size `sz` within
  its object or one past its end (`addPtr`) and stores it, at once or
  deferred (`Red.defer`, then `Red.pendFire`); the value is the new
  pointer for a prefix operator, the old one for a postfix one
  (`PInc`, `PIS`). `exec_ptrIncDecStmt` is the expression statement
  `p++;`.
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-! ### Pure pointer expressions -/

/-- The pointer a pure pointer expression evaluates to, in the state it
ends in. -/
def PtrOut (L : Linked) (a : Act) (m : Mem) (e : Ast.Expr) (c : ExprCont) (k : Cont) (stk : List Frame)
    (s : State) : Prop :=
  ∃ q fp, ptrVal ⟨L, a⟩ m e = some q ∧ Reads fp ∧ s = .expr (.val (.ptr q) fp) c k a stk m

/-- **A pure pointer expression evaluates silently to its pointer**
(`ptrVal`), leaving the memory as it is. -/
theorem exec_ptrPE {L : Linked} {E : EnvSpec} {log : List Event} {e : Ast.Expr} {c : ExprCont}
    {k : Cont} {a : Act} {stk : List Frame} {m : Mem} (hc : NotAsm c) (hv : (ptrVal ⟨L, a⟩ m e).isSome) :
    ∀ r, PE ⟨L, a⟩ m e r → Exec L E log (PtrOut L a m e c k stk) (.expr r c k a stk m) := by
  intro r
  induction hw : W r using Nat.strongRecOn generalizing r with
  | ind n ih =>
    intro h
    cases hd : r.done with
    | some fp =>
      obtain ⟨q, fp', hq, hf, rfl⟩ := h.done_ptr (by simp [hd]) hv
      exact .done ⟨q, fp', hq, hf, rfl⟩
    | none =>
      refine .step (step_PE_exists h hd) (fun l s hs => (step_PE h hd hc hs).1) ?_
      intro s hs
      obtain ⟨-, r', rfl, h', hw'⟩ := step_PE h hd hc hs
      exact ih _ (hw ▸ hw') r' rfl h'

/-- From the source expression. -/
theorem exec_ptr {L : Linked} {E : EnvSpec} {log : List Event} {e : Ast.Expr} {c : ExprCont}
    {k : Cont} {a : Act} {stk : List Frame} {m : Mem} (hc : NotAsm c) (hv : (ptrVal ⟨L, a⟩ m e).isSome) :
    Exec L E log (PtrOut L a m e c k stk) (.expr (.src e) c k a stk m) :=
  exec_ptrPE hc hv _ (.src (.inr (.inr (.inl hv))))

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop}

theorem only_retPtr {q : Ptr} {fp k a stk m} :
    Only L E log (.expr (.val (.ptr q) fp) .ret k a stk m) (.ret (.ptr q) k a stk m) := by
  refine ⟨.retV (by simp), ?_⟩
  intro l s hs
  cases hs
  all_goals first | (exact ⟨rfl, rfl⟩) | (exfalso; val_generic)

/-- **`return e;` of a pure pointer expression.** -/
theorem exec_retPtr {e : Ast.Expr} {k a stk m} {q : Ptr} (hv : ptrVal ⟨L, a⟩ m e = some q)
    (h : Exec L E log Q (.ret (.ptr q) k a stk m)) : Exec L E log Q (.stmt (.ret (some e)) k a stk m) := by
  refine only_retSome.exec <| (exec_ptr notAsm_ret (by simp [hv])).bind ?_
  rintro _ ⟨q', fp, hq', -, rfl⟩
  rw [hv] at hq'; cases hq'
  exact only_retPtr.exec h

/-- **A declaration with one initialiser, entered**: `T x = e;` for a
scalar object `x` starts evaluating `e` for the object's store
(`Step.initS`, `Step.initStore`). -/
theorem exec_initEnter {x : String} {e : Ast.Expr} {k a stk m} {b : BlockId} {lv : LocalVar}
    (hb : a.locals x = some b) (hlv : a.localVar x = some lv)
    (hcomp : holdsComp lv.type.ty = false) (hbf : bfSubobject L.target (L.comps a.unit) (L.enums a.unit) lv.type [] = none)
    (h : Exec L E log Q (.expr (.src e) (.init b 0 lv.type) (.initRest b lv.type [] k) a stk m)) :
    Exec L E log Q (.stmt (.init x #[.store #[] e]) k a stk m) := by
  have hbf' : bfSubobject L.target (L.comps a.unit) (L.enums a.unit) lv.type (#[] : Array SubobjectStep).toList = none := hbf
  refine Exec.det (.initS hb hlv (.inl hcomp)) ?_ ?_
  · intro l st hs
    cases hs with
    | initS hb' hlv' => rw [hb] at hb'; cases hb'; rw [hlv] at hlv'; cases hlv'; exact ⟨rfl, rfl⟩
    | initAgg hb' hlv' hc' => rw [hlv] at hlv'; cases hlv'; simp [hcomp] at hc'
  have hsub : subobject L.target (L.comps a.unit) (L.enums a.unit) lv.type (#[] : Array SubobjectStep).toList = some (0, lv.type) := rfl
  have hiv : inheritVol (L.comps a.unit) lv.type (#[] : Array SubobjectStep).toList lv.type = lv.type := by
    simp [inheritVol, inheritsVol, volAbove]
  refine Exec.det (.initStore hsub) ?_ (by rw [hiv]; exact h)
  intro l st hs
  cases hs with
  | initStore hs' => rw [hsub] at hs'; cases hs'; exact ⟨rfl, rfl⟩
  | initStoreBF hs' => rw [hbf'] at hs'; cases hs'

/-- **An integer initialiser's value stored**: the object's cell then
holds its bytes (`Step.initV`, `storeMem`), and the declaration is done:
it reads back the value's wrap (`cellValAt_storeMem`), the value itself
when representable (`cellValAt_storeMem_eq`; a C initialiser is
converted first, C17 6.7.9p11, 6.3.1.3). The block may be read-only
(`ReadAt`): `const long d = …;`. -/
theorem exec_initValInt {k a stk m} {b : BlockId} {ty : QualType} {n : Nat} {s : Bool} {al : Nat} {v : Int}
    {fp : Footprint} (hcomp : holdsComp ty.ty = false) (hacc : accessOf L.target (L.enums a.unit) ty = some (.int n s, al))
    (hvol : ty.quals.volatile = false) (hc : ReadAt m b 0 n al)
    (h : Exec L E log Q (.stmt .null k a stk (storeMem m b n v))) :
    Exec L E log Q (.expr (.val (.int v) fp) (.init b 0 ty) (.initRest b ty [] k) a stk m) := by
  have hinit := initialise_cellAt (s := s) hc v
  refine Exec.det (.initV hacc hvol hinit) ?_ ?_
  · intro l st hs
    cases hs
    all_goals first | (exfalso; val_generic) | skip
    case initV =>
      rename_i c' al' m'' _ hacc' hin
      rw [hacc] at hacc'; cases hacc'
      exact ⟨rfl, by rw [initialise_cellAt_inv hc hin]⟩
    all_goals exfalso
    case initAggUB => simp_all [holdsComp]
    all_goals (have hnp : ty.ty = .nullptr := ‹_›; simp [accessOf, chunkOf, hnp] at hacc)
  exact Exec.det .initNil (by intro l st hs; cases hs <;> simp_all) h

/-- **A pointer initialiser's value stored**: the object's cell then
holds it (`Step.initV`, `storePtrMem`), and the declaration is done. -/
theorem exec_initValPtr {k a stk m} {b : BlockId} {ty : QualType} {c : Chunk} {al : Nat} {q : Ptr} {fp : Footprint}
    (hch : c = .ptr ∨ c = .fnPtr)
    (hcomp : holdsComp ty.ty = false) (hacc : accessOf L.target (L.enums a.unit) ty = some (c, al))
    (hvol : ty.quals.volatile = false) (hc : ReadAt m b 0 8 al)
    (h : Exec L E log Q (.stmt .null k a stk (storePtrMem m b 0 q))) :
    Exec L E log Q (.expr (.val (.ptr q) fp) (.init b 0 ty) (.initRest b ty [] k) a stk m) := by
  have hinit := initialise_ptrCell hch hc q
  refine Exec.det (.initV hacc hvol hinit) ?_ ?_
  · intro l st hs
    cases hs
    all_goals first | (exfalso; val_generic) | skip
    case initV =>
      rename_i c' al' m'' _ hacc' hin
      rw [hacc] at hacc'; cases hacc'
      exact ⟨rfl, by rw [initialise_ptrCell_inv hch hc hin]⟩
    all_goals exfalso
    case initAggUB => simp_all [holdsComp]
    all_goals (have hnp : ty.ty = .nullptr := ‹_›; simp [accessOf, chunkOf, hnp] at hacc)
  exact Exec.det .initNil (by intro l st hs; cases hs <;> simp_all) h

/-- **A declaration of a pointer object with a pure initialiser**,
`int *end = table + 12;`: its cell holds the pointer. The block may be
read-only (`ReadAt`): `int *const end = table + 12;`. -/
theorem exec_initPtr {x : String} {e : Ast.Expr} {k a stk m} {b : BlockId} {lv : LocalVar} {c : Chunk} {al : Nat}
    {q : Ptr} (hch : c = .ptr ∨ c = .fnPtr) (hb : a.locals x = some b) (hlv : a.localVar x = some lv)
    (hcomp : holdsComp lv.type.ty = false) (hbf : bfSubobject L.target (L.comps a.unit) (L.enums a.unit) lv.type [] = none)
    (hacc : accessOf L.target (L.enums a.unit) lv.type = some (c, al)) (hvol : lv.type.quals.volatile = false)
    (hc : ReadAt m b 0 8 al) (hv : ptrVal ⟨L, a⟩ m e = some q)
    (h : Exec L E log Q (.stmt .null k a stk (storePtrMem m b 0 q))) :
    Exec L E log Q (.stmt (.init x #[.store #[] e]) k a stk m) := by
  refine exec_initEnter hb hlv hcomp hbf ((exec_ptr notAsm_init (by simp [hv])).bind ?_)
  rintro _ ⟨q', fp, hq', -, rfl⟩
  rw [hv] at hq'; cases hq'
  exact exec_initValPtr hch hcomp hacc hvol hc h
end

/-! ### `++` and `--` on a pointer variable -/

/-- The distance `++`/`--` moves a pointer to elements of `sz` bytes. -/
abbrev incBy (inc : Bool) (sz : Nat) : Int := (if inc then 1 else -1) * (sz : Int)

/-- **An increment or decrement `lhs` of a pointer variable** whose
elements are `sz` bytes: `lhs` is a non-volatile pointer variable whose
cell `b`, a writable slot (`SlotAt`), holds `q`, and `q` moved by `sz`
bytes on (or back) is `q'`, within its object or one past its end
(`addPtr`). -/
structure PInc (X : Ctx) (m : Mem) (lhs : Ast.Expr) (inc : Bool) (sz : Nat) (b al : Nat) (q q' : Ptr) : Prop where
  var : ∃ rr t l, lhs = .mk (.var rr) t .lvalue l ∧ refBlock X rr = some b ∧ declVol X rr = false ∧
    t.quals.volatile = false ∧ accessOf X.L.target (X.L.enums X.act.unit) t = some (.ptr, al)
  cell : ptrCellAt m b 0 al = some q
  slot : SlotAt m b 0 8 al
  add : addPtr m q (incBy inc sz) = some q'

/-- The write of the operation. -/
def ptrIncTouch (lhs : Ast.Expr) (b : Nat) : Touch := ⟨true, b, 0, 8, false, false, lvRepr lhs, .plain⟩

/-- The pending store of the operation (`Red.defer`, a read-modify-write). -/
def ptrIncPend (b : Nat) (w : Ptr) : PendStore := ⟨b, 0, ptrFrags w, true⟩

/-- The forms of the evaluation: the value `v`, the stored pointer `w`. -/
inductive PIS (X : Ctx) (m : Mem) (pre inc : Bool) (lhs : Ast.Expr) (sz : Nat) (ty : QualType) (cat : ValueCat)
    (loc : SrcPos) (b : Nat) (v w : Ptr) : RExpr → Mem → Prop
  | src : PIS X m pre inc lhs sz ty cat loc b v w (.src (.mk (.ptrIncDec pre inc lhs sz) ty cat loc)) m
  | node {kl} : PE X m lhs kl → PIS X m pre inc lhs sz ty cat loc b v w (.op (.ptrIncDec pre inc lhs sz) ty [kl]) m
  | pend {fp} : PIS X m pre inc lhs sz ty cat loc b v w (.pend (ptrIncPend b w) (.val (.ptr v) fp)) m
  | done {fp} : PIS X m pre inc lhs sz ty cat loc b v w (.val (.ptr v) fp) (storePtrMem m b 0 w)

section
variable {X : Ctx} {m : Mem} {lhs : Ast.Expr} {inc : Bool} {sz b al : Nat} {q q' : Ptr}

theorem PInc.blk (h : PInc X m lhs inc sz b al q q') :
    ∃ bq oq s, q = .blk bq oq s ∧ q' = .blk bq (((oq : Int) + incBy inc sz).toNat) s := by
  obtain ⟨bq, oq, s, blk, rfl, -, -, -, -, -, -, rfl⟩ := addPtr_some h.add
  exact ⟨bq, oq, s, rfl, rfl⟩

/-- **The step of the node with its operand evaluated that makes a
value**: the read, the arithmetic and the store. -/
theorem PInc.red_val (h : PInc X m lhs inc sz b al q q') {pre : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE X m lhs kk) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.ptrIncDec pre inc lhs sz) ty [kk]) m (.val v' fp') m') :
    v' = .ptr (if pre then q' else q) ∧ m' = storePtrMem m b 0 q' ∧
      fp'.getLast? = some (ptrIncTouch lhs b) ∧ Reads fp'.dropLast := by
  obtain ⟨rr, t, l, rfl, hb, hdv, htv, ha⟩ := h.var
  obtain ⟨bq, oq, _, rfl, rfl⟩ := h.blk
  cases hred
  case ptrIncDec =>
    have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) (Expr.mk _ t _ _).ty = some _›
    have hload := ‹m.LoadV _ _ _ _ _ _ _›
    have hpa := ‹Mem.PtrAdd _ _ _ _›
    have hst := ‹Mem.Store _ _ _ _ _ _ _ _›
    simp only [Ast.Expr.ty] at hacc
    rw [ha] at hacc; cases hacc
    obtain ⟨b'', hb'', hkk⟩ := hl.var_done (by simp [RExpr.done])
    rw [hb] at hb''; cases hb''; cases hkk
    obtain ⟨rfl, rfl, rfl, hx⟩ := loadV_ptrCellAt_inv (.inl rfl) h.cell hload
    cases hx
    have hq := ptrAdd_blk_inv (show Mem.PtrAdd _ (.blk bq oq _) _ _ from hpa)
    subst hq
    rw [commitAdd_blk] at hst
    obtain ⟨-, -, rfl⟩ := store_ptrCell_inv h.slot hst
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp [ptrIncTouch, MemberRepr, memberPath, touchKindAt, rootedLv, touchKind, isPartLv, lvThrough, Chunk.isCplx]
    · intro t ht; simp at ht; subst ht; rfl
  all_goals first
    | (cases hl; done)
    | (rename_i h; have := getElem_singleton_pend h; subst this; exact hl.not_pend.elim)

/-- The node with its operand evaluated has a step, in any memory where
the cell holds `q`, is a slot, and `q` moves to `q'`. -/
theorem PInc.red_exists (h : PInc X m lhs inc sz b al q q') {pre : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE X m lhs kk) (hd : kk.done.isSome) {m₁ : Mem} (hc : ptrCellAt m₁ b 0 al = some q)
    (hs : SlotAt m₁ b 0 8 al) (hadd : addPtr m₁ q (incBy inc sz) = some q') :
    ∃ r' m', Red X (.op (.ptrIncDec pre inc lhs sz) ty [kk]) m₁ r' m' := by
  obtain ⟨rr, t, l, rfl, hb, hdv, htv, ha⟩ := h.var
  obtain ⟨bq, oq, _, rfl, rfl⟩ := h.blk
  obtain ⟨b', hb', rfl⟩ := hl.var_done hd
  rw [hb] at hb'; cases hb'
  have hpa := ptrAdd_of_addPtr (m₁ := m₁) rfl hadd
  exact ⟨_, _, .ptrIncDec (by simpa [Ast.Expr.ty] using htv) (by simpa [Ast.Expr.ty] using ha)
    (loadV_ptrCellAt (.inl rfl) hc) hpa (by rw [commitAdd_blk]; exact store_ptrCell hs _)
    (not_writeClash_reads reads_nil _)⟩

/-- **The node is not undefined.** -/
theorem PInc.not_redUB (h : PInc X m lhs inc sz b al q q') {pre : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE X m lhs kk) : ¬ RedUB X (.op (.ptrIncDec pre inc lhs sz) ty [kk]) m := by
  have hcell := h.cell
  obtain ⟨rr, t, l, rfl, hb, hdv, htv, ha⟩ := h.var
  intro hu
  cases hu with
  | placed hrm hs hn =>
    obtain ⟨bq, oq, _, rfl, -⟩ := h.blk
    refine hn (h.red_exists hl (hs.1 _ (by simp)) (by rw [ptrCellAt_revealMore hrm]; exact hcell)
      (slotAt_revealMore hrm h.slot) ?_)
    rw [addPtr_congr (shapeOf_revealMore hrm bq)]; exact h.add
  | picked hrm hrc hpk =>
    obtain ⟨t', p, c', al', hrt, ha', -, hsz, hres⟩ := hrc
    rcases hl.var_cases with rfl | ⟨b'', hb'', rfl⟩
    · simp [readTarget] at hrt
    rw [hb] at hb''; cases hb''
    simp only [readTarget, Option.some.injEq, Prod.mk.injEq] at hrt
    obtain ⟨rfl, rfl⟩ := hrt
    simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    subst hbe
    have hc := hcell
    rw [← ptrCellAt_revealMore hrm] at hc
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
    simp only [accessed, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    subst hbe
    obtain ⟨blk, hbk, hok, -⟩ := h.slot
    rw [hbk] at hb₁; cases hb₁
    exact not_volTouch (by simpa using namedObj_var hdv) hok.2.2.2.2.2.2.2 hvt
  | nullptrAccess hn =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [NullptrRedex] at hn
  | bitField _ hbf => cases hbf <;> cases hl
  | volBitField hba => rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [bfAccessed] at hba
  | volAgg hacc _ _ htc =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩
    · simp [accessed] at hacc
    simp only [accessed, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    simp [Ast.Expr.ty, accessOf] at htc ha
    revert ha htc; cases t.ty <;> simp [chunkOf]
  | volVa hva => simp [vaAccessed] at hva

/-- **The steps of the node**: the store, made or deferred. -/
theorem PInc.red_node (h : PInc X m lhs inc sz b al q q') {pre : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE X m lhs kk) {r' : RExpr} {m' : Mem} (hred : Red X (.op (.ptrIncDec pre inc lhs sz) ty [kk]) m r' m') :
    (∃ fp, r' = .val (.ptr (if pre then q' else q)) fp ∧ m' = storePtrMem m b 0 q') ∨
      (∃ fp, r' = .pend (ptrIncPend b q') (.val (.ptr (if pre then q' else q)) fp) ∧ m' = m) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := h.red_val hl hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl', -⟩ := h.red_val hl hin
      rw [hl'] at hlast
      cases hlast
      obtain ⟨blk, hb, -, -⟩ := h.slot
      simp only [ptrIncTouch] at hb₁ hb₂ ⊢
      rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
      rw [setMem_blocks_self hb] at hb₂
      have hbe := Option.some.inj hb₂; subst hbe
      refine .inr ⟨fp₀, ?_, setMem_revert hb (ptrFrags_length _)⟩
      have := getBytes_setBytes_at blk 0 (ptrFrags q')
      rw [ptrFrags_length] at this
      simp [ptrIncPend, this, rmwNode]
    | pendLift _ hk => exact absurd (getElem_singleton_pend hk) (fun he => by subst he; exact hl.not_pend)
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .op _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

end

section
variable {L : Linked} {a : Act} {m : Mem} {lhs : Ast.Expr} {inc : Bool} {sz b al : Nat} {q q' : Ptr}

theorem PInc.inert_node (h : PInc ⟨L, a⟩ m lhs inc sz b al q q') {pre : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kk) : Inert L a m (.op (.ptrIncDec pre inc lhs sz) ty [kk]) := by
  obtain ⟨rr, t, l, rfl, hb, hdv, htv, ha⟩ := h.var
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by
      rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [VolRedex]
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
      rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [VolRMWRedex, Ast.Expr.ty, htv]
    notUB := h.not_redUB hl
    slice := fun hs => h.red_exists hl (hs.1 _ (by simp)) h.cell h.slot h.add }

theorem PInc.inert_pend (h : PInc ⟨L, a⟩ m lhs inc sz b al q q') {w : Ptr} {e : RExpr} :
    Inert L a m (.pend (ptrIncPend b w) e) := by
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
      | placed hrm _ hn => exact hn (hfire _ (slotAt_revealMore hrm h.slot))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ h.slot }

theorem PInc.red_pend (h : PInc ⟨L, a⟩ m lhs inc sz b al q q') {w : Ptr} {e r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.pend (ptrIncPend b w) e) m r' m') : r' = e ∧ m' = storePtrMem m b 0 w := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', -, -⟩ := h.slot
    simp only [ptrIncPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [setMem, hb', ptrIncPend]⟩

/-- **The steps of the evaluation.** -/
theorem step_PIS {E : EnvSpec} {log : List Event} (ha : PInc ⟨L, a⟩ m lhs inc sz b al q q') {pre : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {e : RExpr} {m' : Mem}
    (h : PIS ⟨L, a⟩ m pre inc lhs sz ty cat loc b (if pre then q' else q) q' e m')
    (hd : e.done = none) {c : ExprCont} {kc : Cont} {stk : List Frame} (hc : NotAsm c) {l : Option Event}
    {st : State} (hs : Step L E log (.expr e c kc a stk m') l st) :
    l = none ∧ ∃ e' m'', st = .expr e' c kc a stk m'' ∧
      PIS ⟨L, a⟩ m pre inc lhs sz ty cat loc b (if pre then q' else q) q' e' m'' ∧ incW lhs e' < incW lhs e := by
  cases h with
  | src =>
    have hin : Inert L a m (.src (.mk (.ptrIncDec pre inc lhs sz) ty cat loc)) := inert_src (by intros; simp)
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plug_src hp; exact hin)
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plugRet_src hp; exact hin)
      not_exprConflict_src hd hc hs
    obtain ⟨rfl, rfl⟩ := plug_src hp
    refine ⟨rfl, _, _, rfl, ?_⟩
    have hl : Good ⟨L, a⟩ m lhs := by
      obtain ⟨rr, t, l, rfl, hb, -⟩ := ha.var
      exact .inr (.inl ⟨rr, t, l, rfl, by simp [hb]⟩)
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node (.src hl), by simp [incW, Wl, W]⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node kk hl =>
    have hpos : ∀ r₀ x r', Plug (.op (.ptrIncDec pre inc lhs sz) ty [kk]) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
      · exact ha.inert_node hl
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
    have hposr : ∀ r₀ x r', PlugRet (.op (.ptrIncDec pre inc lhs sz) ty [kk]) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plugRet_single hp with rfl | ⟨_, hp'⟩
      · exact ha.inert_node hl
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert hpos hposr (not_exprConflict_single hl) hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨kk', hp', rfl⟩
    · rcases ha.red_node hl hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
      · exact ⟨.done, by simp [incW]⟩
      · exact ⟨.pend, by simp [incW]⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hl
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨.node (back hx), by simp [incW, Wl]; omega⟩
  | @pend fp =>
    have hpos : ∀ r₀ x₀ r', Plug (.pend (ptrIncPend b q') (.val (.ptr (if pre then q' else q)) fp)) r₀ x₀ r' →
        Inert L a m r₀ := by
      intro r₀ x₀ r' hp
      cases hp with
      | here => exact ha.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x₀ r', PlugRet (.pend (ptrIncPend b q') (.val (.ptr (if pre then q' else q)) fp)) r₀ x₀ r' →
        Inert L a m r₀ := by
      intro r₀ x₀ r' hp
      cases hp with
      | here => exact ha.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert hpos hposr not_exprConflict_pend hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := ha.red_pend hred
      exact ⟨.done, by simp [incW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => simp [RExpr.done] at hd

theorem step_PIS_exists {E : EnvSpec} {log : List Event} (ha : PInc ⟨L, a⟩ m lhs inc sz b al q q')
    {pre : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {e : RExpr} {m' : Mem} {v w : Ptr}
    (h : PIS ⟨L, a⟩ m pre inc lhs sz ty cat loc b v w e m') (hd : e.done = none) {c : ExprCont} {kc : Cont}
    {stk : List Frame} : ∃ st, Step L E log (.expr e c kc a stk m') none st := by
  cases h with
  | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
  | @node kk hl =>
    have hnc := not_exprConflict_single (nd := .ptrIncDec pre inc lhs sz) (ty := ty) hl
    cases hdl : kk.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
      exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
    | some _ =>
      obtain ⟨r', m'', hred⟩ := ha.red_exists (pre := pre) (ty := ty) hl (by simp [hdl]) ha.cell ha.slot ha.add
      exact step_of_red hnc rfl .here hred
  | pend =>
    obtain ⟨blk, hb, hok, -⟩ := ha.slot
    exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [ptrIncPend] using hb) hok.2.1)
  | done => simp [RExpr.done] at hd

/-- **`++`/`--` on a pointer evaluates silently** to its value (the new
pointer for a prefix operator, the old for a postfix one), with the new
pointer stored. -/
theorem exec_ptrIncDec {E : EnvSpec} {log : List Event} (ha : PInc ⟨L, a⟩ m lhs inc sz b al q q') {pre : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {c : ExprCont} {kc : Cont} {stk : List Frame} (hc : NotAsm c) :
    Exec L E log (fun st => ∃ fp, st = .expr (.val (.ptr (if pre then q' else q)) fp) c kc a stk
        (storePtrMem m b 0 q'))
      (.expr (.src (.mk (.ptrIncDec pre inc lhs sz) ty cat loc)) c kc a stk m) := by
  suffices key : ∀ e m', PIS ⟨L, a⟩ m pre inc lhs sz ty cat loc b (if pre then q' else q) q' e m' →
      Exec L E log (fun st => ∃ fp, st = .expr (.val (.ptr (if pre then q' else q)) fp) c kc a stk
        (storePtrMem m b 0 q')) (.expr e c kc a stk m') from key _ _ .src
  intro e
  induction hw : incW lhs e using Nat.strongRecOn generalizing e with
  | ind w ih =>
    intro m' h
    cases hd : e.done with
    | some _ =>
      cases h with
      | done => exact .done ⟨_, rfl⟩
      | _ => simp [RExpr.done] at hd
    | none =>
      refine .step (step_PIS_exists ha h hd) (fun l st hs => (step_PIS ha h hd hc hs).1) ?_
      intro st hs
      obtain ⟨-, e', m'', rfl, h', hw'⟩ := step_PIS ha h hd hc hs
      exact ih _ (hw ▸ hw') e' rfl m'' h'

/-- **A pointer increment or decrement statement** (`p++;`, `--p;`). -/
theorem exec_ptrIncDecStmt {E : EnvSpec} {log : List Event} {Q : State → Prop} {pre : Bool} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {k : Cont} {stk : List Frame} (ha : PInc ⟨L, a⟩ m lhs inc sz b al q q')
    (h : Exec L E log Q (.stmt .null k a stk (storePtrMem m b 0 q'))) :
    Exec L E log Q (.stmt (.expr (.mk (.ptrIncDec pre inc lhs sz) ty cat loc)) k a stk m) :=
  only_exprS.exec <| (exec_ptrIncDec ha notAsm_discard).bind fun _ ⟨_, he⟩ => he ▸ only_discardV.exec h

end

end VerifiedCC.Logic
