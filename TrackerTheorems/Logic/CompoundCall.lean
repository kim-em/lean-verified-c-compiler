/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.CallEff

/-!
# A compound assignment whose right operand is the cast of a call

`x op= (T)g(e₁, …, eₙ)` (C17 6.5.16.2) for a non-volatile integer
variable `x` (as `exec_compound`'s, `VerifiedCCLogic.Compound`), its
right operand the cast between integer types of a call of a function of
the units with pure arguments (`CastC`), the callee meeting
`CalleeSpecR` and its return relation leaving `x`'s block as it was
(`exec_cpdCastR`): every execution makes the call and stores the result
of the arithmetic on `x` and the converted value, in the memory the call
returned in.

(Sketch; the definition is normative.) On the way it passes through the
forms before the call (`CCPre`: the source; the node over `x` as it is
evaluated, `PE`, and the cast; the node with the read of `x` made early
and held, `Red.compoundRead`, which is given up when the call is ready,
`Red.compoundDrop`, and which no call starts under, `RExpr.rmwOpen`) and
after it (`CCPost`: the node over `x` and the cast after the call,
`CastV`; the node with its read held; the store deferred, `Red.defer`;
the value). The steps of the node after the call are those of
`VerifiedCCLogic.Compound`'s, for a right operand given by its value
(`RV`, `CpdV`: `Cpd` without the right operand, whose lemmas are those
of `Cpd`, `RV` in place of `PE`). The measure `μcc` counts the held read
against the call being ready, so that both the read and its giving up
decrease it.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-! ### The node, its right operand given by its value -/

/-- `Cpd` without its right operand: the left operand a non-volatile
integer variable of kind `kl` whose cell `b` holds `x`, and the
arithmetic on `x` converted and `y` giving `z`. -/
structure CpdV (X : Ctx) (m : Mem) (lhs : Ast.Expr) (o : ArithOp) (k : ArithKind) (ct : QualType)
    (tc fc : ConvKind) (b n : Nat) (s : Bool) (al : Nat) (x y z : Int) (kl : IntKind) : Prop where
  var : ∃ rr t l, lhs = .mk (.var rr) t .lvalue l ∧ refBlock X rr = some b ∧ intTy t = true ∧ declVol X rr = false ∧
    accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al) ∧ t.ty = .int kl
  cell : cellVal m b n s al = some x
  conv : intConvKind tc = true ∧ intConvKind fc = true
  arith : ∃ kc sg w, ct.ty = .int kc ∧ arithIntOf k = some (sg, w) ∧
    intArith o sg w (convInt X.L.target kc x) y = some z

/-- A right operand whose value, once done, is `y`: never pending, and
with no call ready in it. -/
structure RV (kr : RExpr) (y : Int) : Prop where
  done : ∀ fp, kr.done = some fp → kr = .val (.int y) fp ∧ Reads fp
  notPend : ∀ st r, kr ≠ .pend st r
  notReady : ¬ CallReadyIn kr

theorem CpdV.of_blocks {X : Ctx} {m M : Mem} {lhs : Ast.Expr} {o : ArithOp} {k : ArithKind} {ct : QualType}
    {tc fc : ConvKind} {b n : Nat} {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind}
    (h : CpdV X m lhs o k ct tc fc b n s al x y z kl) (hb : M.blocks b = m.blocks b) :
    CpdV X M lhs o k ct tc fc b n s al x y z kl where
  var := h.var
  cell := by unfold cellVal; rw [hb]; exact h.cell
  conv := h.conv
  arith := h.arith

theorem getElem_pair_pend' {X : Ctx} {m : Mem} {a : Ast.Expr} {ka kb r : RExpr} {i : Nat} {st : PendStore}
    (ha : PE X m a ka) (hb : ∀ st r, kb ≠ .pend st r) (h : [ka, kb][i]? = some (.pend st r)) : False := by
  match i, h with
  | 0, h => simp at h; subst h; exact ha.not_pend
  | 1, h => simp at h; subst h; exact hb _ _ rfl

theorem getElem_triple_pend' {p : Ptr} {kr r : RExpr} {v : Val} {i : Nat} {st : PendStore}
    (hr : ∀ st r, kr ≠ .pend st r) (h : [.loc p [], kr, .val v []][i]? = some (.pend st r)) : False := by
  match i, h with
  | 0, h => simp at h
  | 1, h => simp at h; subst h; exact hr _ _ rfl
  | 2, h => simp at h

theorem plugRet_triple_eq {nd : ExprNode} {ty : QualType} {k₀ k₁ k₂ r₀ x r' : RExpr}
    (h : PlugRet (.op nd ty [k₀, k₁, k₂]) r₀ x r') :
    (r₀ = .op nd ty [k₀, k₁, k₂] ∧ r' = x) ∨ (∃ k', PlugRet k₀ r₀ x k' ∧ r' = .op nd ty [k', k₁, k₂]) ∨
      (∃ k', PlugRet k₁ r₀ x k' ∧ r' = .op nd ty [k₀, k', k₂]) ∨ (∃ k', PlugRet k₂ r₀ x k' ∧ r' = .op nd ty [k₀, k₁, k']) := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | @kid _ _ _ i _ _ _ _ hk hp =>
    match i, hk with
    | 0, hk => simp at hk; subst hk; exact .inr (.inl ⟨_, hp, rfl⟩)
    | 1, hk => simp at hk; subst hk; exact .inr (.inr (.inl ⟨_, hp, rfl⟩))
    | 2, hk => simp at hk; subst hk; exact .inr (.inr (.inr ⟨_, hp, rfl⟩))

section
variable {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {o : ArithOp} {k : ArithKind} {ct : QualType} {tc fc : ConvKind}
  {b n : Nat} {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind}

theorem CpdV.lhs_PE (h : CpdV X m lhs o k ct tc fc b n s al x y z kl) : PE X m lhs (.loc (.blk b 0 .whole) []) := by
  obtain ⟨rr, t, l, rfl, hb, -⟩ := h.var
  exact .loc hb

/-- **The step of the node with its operands evaluated that makes a
value**: the read, the arithmetic and the store. -/
theorem CpdV.red_val (h : CpdV X m lhs o k ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType} {kl' kr : RExpr}
    (hl : PE X m lhs kl') (hr : RV kr y) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) m (.val v' fp') m') :
    v' = .int (convInt X.L.target kl z) ∧ m' = storeMem m b n (convInt X.L.target kl z) ∧
      fp'.getLast? = some (incTouch lhs b n s) := by
  have hcell := h.cell
  obtain ⟨htc, hfc⟩ := h.conv
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨kc, sg, w, hct, hk, har⟩ := h.arith
  obtain ⟨ik, htk', hkb, htv⟩ := intTy_ty hit
  cases hred
  case compound =>
    have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) (Expr.mk _ t _ _).ty = some _›
    have hload := ‹m.LoadV _ _ _ _ _ _ _›
    have hst := ‹Mem.Store _ _ _ _ _ _ _ _›
    have hk' := ‹arithIntOf k = _›
    have har' := ‹intArith _ _ _ _ _ = _›
    have hc₁ := ‹Conv _ _ _ tc _ _ _ _ _›
    have hc₂ := ‹Conv _ _ _ fc _ _ _ _ _›
    simp only [Ast.Expr.ty] at hacc hc₁ hc₂
    rw [ha] at hacc; cases hacc
    obtain ⟨b'', hb'', hkk⟩ := hl.var_done (by simp [RExpr.done])
    rw [hb] at hb''; cases hb''; cases hkk
    obtain ⟨hkr, hf⟩ := hr.done _ rfl
    cases hkr
    obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_cell_inv hcell hload
    rw [htk, hct] at hc₁ hc₂
    obtain ⟨rfl, hx⟩ := conv_int_inv htc hc₁
    cases hx
    rw [hk] at hk'; cases hk'
    rw [har] at har'; cases har'
    obtain ⟨rfl, rfl⟩ := conv_int_inv hfc hc₂
    obtain ⟨-, -, rfl⟩ := store_cell_inv (cellAt_of_cellVal hcell) hst
    exact ⟨rfl, rfl, by simp [incTouch, Chunk.size, MemberRepr, memberPath, touchKindAt, rootedLv]⟩
  case fcompound => cases k <;> simp_all [arithIntOf, arithFltOf]
  all_goals first
    | (simp [Ast.Expr.ty, htv] at *; done)
    | (cases hl; done)

/-- The node with its operands evaluated has a step, in any memory where
the cell holds `x`. -/
theorem CpdV.red_exists (h : CpdV X m lhs o k ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kl' kr : RExpr} (hl : PE X m lhs kl') (hr : RV kr y) (hdl : kl'.done.isSome) (hdr : kr.done.isSome)
    {m₁ : Mem} (hc : cellVal m₁ b n s al = some x) :
    ∃ v fp m', Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) m₁ (.val v fp) m' := by
  obtain ⟨htc, hfc⟩ := h.conv
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨kc, sg, w, hct, hk, har⟩ := h.arith
  obtain ⟨ik, htk', hkb, htv⟩ := intTy_ty hit
  obtain ⟨b', hb', rfl⟩ := hl.var_done hdl
  rw [hb] at hb'; cases hb'
  obtain ⟨f₂, hf₂⟩ := Option.isSome_iff_exists.mp hdr
  obtain ⟨rfl, hf⟩ := hr.done f₂ hf₂
  have hrd : Reads [(⟨false, b, 0, (Chunk.int n s).size, false, false, lvRepr (.mk (.var rr) t .lvalue l),
      touchKind (.int n s) (.mk (.var rr) t .lvalue l)⟩ : Touch)] := by
    intro t ht; simp at ht; subst ht; rfl
  have hrf : Reads (f₂.filter (·.byCall = false)) := fun t ht => hf t (List.mem_filter.mp ht).1
  have hc₁ : Conv X.L.target (X.L.prog X.act.unit) m₁ tc (Ast.Expr.mk (.var rr) t .lvalue l).ty.ty ct.ty (.int x) m₁
      (.int (convInt X.L.target kc x)) := by
    simp only [Ast.Expr.ty]; rw [htk, hct]; exact conv_int htc x
  have hc₂ : Conv X.L.target (X.L.prog X.act.unit) m₁ fc ct.ty (Ast.Expr.mk (.var rr) t .lvalue l).ty.ty (.int z) m₁
      (.int (convInt X.L.target kl z)) := by
    simp only [Ast.Expr.ty]; rw [htk, hct]; exact conv_int hfc z
  exact ⟨_, _, _, .compound (by simpa [Ast.Expr.ty] using htv) (by simpa [Ast.Expr.ty] using ha)
    ⟨noConflict_reads (by simp [reads_nil, hf]), conflict_reads hrd hrf⟩ (loadV_cell hc) hc₁ hk har hc₂
    (store_cell (cellAt_of_cellVal hc) _) (not_writeClash_reads (by simpa using hf) _)⟩

/-- The node with its read held has a step, in any memory where the cell
is one, when the bytes held are those of `x`. -/
theorem CpdV.red_exists_held (h : CpdV X m lhs o k ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kr : RExpr} (hr : RV kr y) (hdr : kr.done.isSome) {bs : List AByte} (hl : bs.length = n)
    (hbs : (intsOf bs).map (intOfBytes s) = some x) {m₁ : Mem} (hc : CellAt m₁ b n al) :
    ∃ r' m', Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [.loc (.blk b 0 .whole) [], kr, .val (.agg bs) []])
      m₁ r' m' := by
  obtain ⟨blk, hb, hok⟩ := hc
  obtain ⟨rr, t, l, rfl, -, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨f₂, hf₂⟩ := Option.isSome_iff_exists.mp hdr
  obtain ⟨rfl, -⟩ := hr.done f₂ hf₂
  have hc' := cellVal_update_setBytes (s := s) (m := m₁) (b := b) hok hl
  rw [hbs] at hc'
  obtain ⟨v, fp, m', hred⟩ := h.red_exists (fe := fe) (ty := ty) h.lhs_PE hr (by simp [RExpr.done]) (by simp [RExpr.done])
    hc'
  exact ⟨_, m', Red.compoundHeld (l := Ast.Expr.mk (.var rr) t .lvalue l) (p := .blk b 0 .whole) (off := 0) rfl (by simpa [Ast.Expr.ty] using ha)
    (by simpa [Mem.norm, Chunk.size] using resolve_cell hb hok) hb hred⟩

/-- The step of the node with its read held that makes a value. -/
theorem CpdV.red_val_held (h : CpdV X m lhs o k ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kr : RExpr} (hr : RV kr y) {blk : Block} (hb : m.blocks b = some blk) {v' : Val} {fp' : Footprint}
    {m' : Mem} (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []]) m (.val v' fp') m') :
    v' = .int (convInt X.L.target kl z) ∧ m' = storeMem m b n (convInt X.L.target kl z) ∧
      fp'.getLast? = some (incTouch lhs b n s) := by
  obtain ⟨rr, t, l, rfl, -, hit, hdv, ha, htk⟩ := h.var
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

/-- **The steps of the node**: the store, made or deferred, or the read
made early and held. -/
theorem CpdV.red_node (h : CpdV X m lhs o k ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kl' kr : RExpr} (hl : PE X m lhs kl') (hr : RV kr y) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) m r' m') :
    (∃ fp, r' = .val (.int (convInt X.L.target kl z)) fp ∧ m' = storeMem m b n (convInt X.L.target kl z)) ∨
      (∃ fp, r' = .pend (incPend b n (convInt X.L.target kl z)) (.val (.int (convInt X.L.target kl z)) fp) ∧
        m' = m) ∨
      (∃ blk, m.blocks b = some blk ∧
        r' = .op (.compoundAssign o k lhs rhs ct tc fc fe) ty [.loc (.blk b 0 .whole) [], kr,
          .val (.agg (Mem.getBytes blk 0 n)) []] ∧ m' = m) := by
  have hcell := cellAt_of_cellVal h.cell
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := h.red_val hl hr hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl'⟩ := h.red_val hl hr hin
      rw [hl'] at hlast
      cases hlast
      refine .inr (.inl ⟨fp₀, ?_, ?_⟩)
      · obtain ⟨blk, hb, hok⟩ := hcell
        simp only [incTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        simp [storeMem, hb, Mem.update] at hb₂
        subst hb₂
        have hlen : ((bytesOfInt n (convInt X.L.target kl z)).map VerifiedCC.C.AByte.int).length = n := by
          simp [bytesOfInt]
        have := getBytes_setBytes blk ((bytesOfInt n (convInt X.L.target kl z)).map VerifiedCC.C.AByte.int)
        rw [hlen] at this
        simp [incPend, this, rmwNode]
      · obtain ⟨blk, hb, hok⟩ := hcell
        simp only [incTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        have hb₂' := hb₂
        simp [storeMem, hb, Mem.update] at hb₂'
        subst hb₂'
        exact storeMem_revert hb
    | pendLift _ hk => exact absurd hk (fun hk => getElem_pair_pend' hl hr.notPend hk)
  | .op _ _ _, hred =>
    cases hred
    case compoundRead =>
      have hl₀ := ‹compoundLhs _ = some _›
      have hacc := ‹accessOf _ _ _ = some _›
      have hload := ‹m.LoadV _ _ _ _ _ _ _›
      have hm₀ := ‹_ = m›
      have hblk := ‹m.blocks _ = some _›
      have hheld := ‹heldBytes _ _ = some _›
      obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
      simp only [compoundLhs, Option.some.injEq] at hl₀
      subst hl₀
      obtain ⟨b'', hb'', hkk⟩ := hl.var_done (by simp [RExpr.done])
      rw [hb] at hb''; cases hb''; cases hkk
      simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at hacc
      obtain ⟨rfl, rfl⟩ := hacc
      obtain ⟨rfl, rfl, -, -⟩ := loadV_cell_inv h.cell hload
      simp only [heldBytes, Option.some.injEq, Chunk.size] at hheld
      subst hheld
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
theorem CpdV.red_held (h : CpdV X m lhs o k ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kr : RExpr} (hr : RV kr y) {blk : Block} (hb : m.blocks b = some blk) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []]) m r' m') :
    (∃ fp, r' = .val (.int (convInt X.L.target kl z)) fp ∧ m' = storeMem m b n (convInt X.L.target kl z)) ∨
      (∃ fp, r' = .pend (incPend b n (convInt X.L.target kl z)) (.val (.int (convInt X.L.target kl z)) fp) ∧
        m' = m) := by
  have hcell := cellAt_of_cellVal h.cell
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := h.red_val_held hr hb hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl'⟩ := h.red_val_held hr hb hin
      rw [hl'] at hlast
      cases hlast
      refine .inr ⟨fp₀, ?_, ?_⟩
      · obtain ⟨blk, hb, hok⟩ := hcell
        simp only [incTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        simp [storeMem, hb, Mem.update] at hb₂
        subst hb₂
        have hlen : ((bytesOfInt n (convInt X.L.target kl z)).map VerifiedCC.C.AByte.int).length = n := by
          simp [bytesOfInt]
        have := getBytes_setBytes blk ((bytesOfInt n (convInt X.L.target kl z)).map VerifiedCC.C.AByte.int)
        rw [hlen] at this
        simp [incPend, this, rmwNode]
      · obtain ⟨blk, hb, hok⟩ := hcell
        simp only [incTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        have hb₂' := hb₂
        simp [storeMem, hb, Mem.update] at hb₂'
        subst hb₂'
        exact storeMem_revert hb
    | pendLift _ hk => exact (getElem_triple_pend' hr.notPend hk).elim
  | .op _ _ _, hred =>
    cases hred
    case compoundDrop => exact (hr.notReady ‹_›).elim
    all_goals first
      | (simp [compoundLhs, vmStride] at *; done)
      | skip
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- **The node is not undefined.** -/
theorem CpdV.not_redUB (h : CpdV X m lhs o k ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kl' kr : RExpr} (hl : PE X m lhs kl') (hr : RV kr y) :
    ¬ RedUB X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) m := by
  have hcell := h.cell
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨kc, sg, w, hct, hk, har⟩ := h.arith
  obtain ⟨ik, htk', hkb, htv⟩ := intTy_ty hit
  intro hu
  cases hu with
  | placed hrm hs hn =>
    obtain ⟨v, fp, m', hred⟩ := h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp))
      (by rw [cellVal_revealMore hrm]; exact hcell)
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
    rw [← cellVal_revealMore hrm] at hc
    obtain ⟨blk, ints, hblk, hok, -, -⟩ := cellVal_some hc
    cases hpk with
    | mk hb₀ _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      rw [hblk] at hb₀; cases hb₀
      obtain ⟨x', hx'⟩ := cellVal_byte hc hblk (i := i) (by simp only [Chunk.size] at hsz; omega)
      rw [Nat.zero_add, hx'] at hu; cases hu
  | volObj hacc htv' hen hva hres hb₁ hvt hs =>
    rcases hl.var_cases with rfl | ⟨b', hb', rfl⟩
    · simp [accessed] at hacc
    rw [hb] at hb'; cases hb'
    cases kr <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    subst hbe
    obtain ⟨blk, hbk, hok⟩ := cellAt_of_cellVal hcell
    rw [hbk] at hb₁; cases hb₁
    exact not_volTouch (by simpa using namedObj_var hdv) hok.2.2.2.2.2.2.1 hvt
  | fcompoundBack hfs =>
    obtain ⟨-, ⟨fk, f, hct', -⟩, -⟩ := hfs
    rw [hct] at hct'; cases hct'
  | nullptrAccess hn =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [NullptrRedex] at hn
  | bfFcompoundBack => cases hl
  | bitField _ hbf => cases hbf <;> cases hl
  | volBitField hba => rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [bfAccessed] at hba
  | earlyRead hl' hvol hacc hsl hdn hok hrm hno =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    obtain ⟨b', hb', hkk⟩ := hl.var_done (by simp [RExpr.done])
    rw [hb] at hb'; cases hb'; cases hkk
    simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    exact hno ⟨_, _, _, _, load_cell (by rw [cellVal_revealMore hrm]; exact hcell)⟩
  | earlyVolObj hl' hvol hacc hsl hdn hok hload hblk hheld hvt =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    obtain ⟨b', hb', hkk⟩ := hl.var_done (by simp [RExpr.done])
    rw [hb] at hb'; cases hb'; cases hkk
    simp only [volAccessOf, Ast.Expr.ty, htk', ha, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    obtain ⟨rfl, rfl, -, -⟩ := load_cell_inv hcell hload
    obtain ⟨blk', hbk, hok'⟩ := cellAt_of_cellVal hcell
    rw [hbk] at hblk; cases hblk
    exact not_volTouch (by simpa using namedObj_var hdv) hok'.2.2.2.2.2.2.1 hvt
  | volAgg hacc _ _ htc =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩
    · simp [accessed] at hacc
    cases kr <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    simp [Ast.Expr.ty, htk'] at htc
  | volVa hva => rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [vaAccessed] at hva

/-- **The node with its read held is not undefined.** -/
theorem CpdV.not_redUB_held (h : CpdV X m lhs o k ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kr : RExpr} (hr : RV kr y) {blk : Block} (hb : m.blocks b = some blk) :
    ¬ RedUB X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []]) m := by
  have hcell := h.cell
  obtain ⟨blk₀, ints, hb₀, hok, hi, hx⟩ := cellVal_some hcell
  rw [hb] at hb₀; cases hb₀
  intro hu
  cases hu with
  | placed hrm hs hn =>
    exact hn (h.red_exists_held hr (hs.1 _ (by simp)) (by simp [Mem.getBytes]) (by simp [hi, hx])
      (cellAt_revealMore hrm ⟨_, hb, hok⟩))
  | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
  | volObj hacc => simp [accessed] at hacc
  | nullptrAccess hn => simp [NullptrRedex] at hn
  | bitField _ hbf => cases hbf
  | volBitField hba => simp [bfAccessed] at hba
  | volAgg hacc => simp [accessed] at hacc
  | volVa hva => simp [vaAccessed] at hva
  | held hl' ha' hres hb' hu' =>
    obtain ⟨rr, t, l, rfl, -, hit, hdv, ha, htk⟩ := h.var
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    obtain ⟨rfl, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    rw [hb] at hb'; cases hb'
    rw [update_setBytes_getBytes hb] at hu'
    exact h.not_redUB h.lhs_PE hr hu'

end

/-! ### The steps of the evaluation -/

section
variable {L : Linked} {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {o : ArithOp} {k : ArithKind} {ct : QualType}
  {tc fc : ConvKind} {b n : Nat} {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind}

theorem CpdV.inert_node (h : CpdV ⟨L, a⟩ m lhs o k ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kl' kr : RExpr} (hl : PE ⟨L, a⟩ m lhs kl') (hr : RV kr y) :
    Inert L a m (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) := by
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨ik, htk', hkb, htv⟩ := intTy_ty hit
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
      obtain ⟨_, _, _, hred⟩ := h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp)) h.cell
      exact ⟨_, _, hred⟩ }

theorem CpdV.inert_held (h : CpdV ⟨L, a⟩ m lhs o k ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kr : RExpr} (hr : RV kr y) {blk : Block} (hb : m.blocks b = some blk) :
    Inert L a m (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []]) := by
  obtain ⟨blk₀, ints, hb₀, hok, hi, hx⟩ := cellVal_some h.cell
  rw [hb] at hb₀; cases hb₀
  exact {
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
    slice := fun hs => h.red_exists_held hr (hs.1 _ (by simp)) (by simp [Mem.getBytes]) (by simp [hi, hx])
      ⟨_, hb, hok⟩ }

theorem CpdV.inert_pend (h : CpdV ⟨L, a⟩ m lhs o k ct tc fc b n s al x y z kl) {w : Int} {e : RExpr} :
    Inert L a m (.pend (incPend b n w) e) := by
  have hc := cellAt_of_cellVal h.cell
  have hfire : ∀ m₁, CellAt m₁ b n al → ∃ r' m', Red ⟨L, a⟩ (.pend (incPend b n w) e) m₁ r' m' := by
    intro m₁ hc
    obtain ⟨blk, hb, hok⟩ := hc
    exact ⟨_, _, .pendFire (by simpa [incPend] using hb) hok.2.1⟩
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
      | placed hrm _ hn => exact hn (hfire _ (cellAt_revealMore hrm hc))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ hc }

theorem CpdV.red_pend (h : CpdV ⟨L, a⟩ m lhs o k ct tc fc b n s al x y z kl) {w : Int} {e r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.pend (incPend b n w) e) m r' m') : r' = e ∧ m' = storeMem m b n w := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', hok⟩ := cellAt_of_cellVal h.cell
    simp only [incPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [storeMem, hb', incPend]⟩
end

/-! ### The node before the call -/

section
variable {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {o : ArithOp} {k : ArithKind} {ct : QualType} {tc fc : ConvKind}
  {b n : Nat} {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind} {fe : Bool} {ty : QualType} {kr : RExpr}

/-- Before its right operand is done, the node makes no value. -/
theorem CpdV.no_val_pre (h : CpdV X m lhs o k ct tc fc b n s al x y z kl) {kl' : RExpr} (hl : PE X m lhs kl')
    (hd : kr.done = none) {v : Val} {fp : Footprint} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) m (.val v fp) m') : False := by
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨ik, htk', hkb, htv⟩ := intTy_ty hit
  cases hred
  all_goals first
    | (simp [RExpr.done] at hd; done)
    | (cases hl; done)
    | (simp [Ast.Expr.ty, htv] at *; done)

/-- **The steps of the node before its right operand is done**: the
read of the variable, made early and held. -/
theorem CpdV.red_pre (h : CpdV X m lhs o k ct tc fc b n s al x y z kl) {kl' : RExpr} (hl : PE X m lhs kl')
    (hd : kr.done = none) (hnp : ∀ st r, kr ≠ .pend st r) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) m r' m') :
    ¬ CallReadyIn kr ∧ ∃ blk, m.blocks b = some blk ∧
      r' = .op (.compoundAssign o k lhs rhs ct tc fc fe) ty [.loc (.blk b 0 .whole) [], kr,
        .val (.agg (Mem.getBytes blk 0 n)) []] ∧ m' = m := by
  match r', hred with
  | .val v' fp', hred => exact (h.no_val_pre hl hd hred).elim
  | .pend st e, hred =>
    cases hred with
    | defer _ _ hin _ _ _ _ _ => exact (h.no_val_pre hl hd hin).elim
    | pendLift _ hk => exact (getElem_pair_pend' hl hnp hk).elim
  | .op _ _ _, hred =>
    cases hred
    case compoundRead =>
      have hl₀ := ‹compoundLhs _ = some _›
      have hacc := ‹accessOf _ _ _ = some _›
      have hload := ‹m.LoadV _ _ _ _ _ _ _›
      have hm₀ := ‹_ = m›
      have hblk := ‹m.blocks _ = some _›
      have hheld := ‹heldBytes _ _ = some _›
      have hnr := ‹¬ CallReadyIn _›
      obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
      simp only [compoundLhs, Option.some.injEq] at hl₀
      subst hl₀
      obtain ⟨b'', hb'', hkk⟩ := hl.var_done (by simp [RExpr.done])
      rw [hb] at hb''; cases hb''; cases hkk
      simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at hacc
      obtain ⟨rfl, rfl⟩ := hacc
      obtain ⟨rfl, rfl, -, -⟩ := loadV_cell_inv h.cell hload
      simp only [heldBytes, Option.some.injEq, Chunk.size] at hheld
      subst hheld
      exact ⟨hnr, _, hblk, rfl, rfl⟩
    all_goals first
      | (cases hl; done)
      | (simp [vmStride] at *; done)
      | skip
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- With its read held, before its right operand is done, the node makes
no value. -/
theorem no_val_held_pre (hd : kr.done = none) {bs : List AByte} {v : Val} {fp : Footprint} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [.loc (.blk b 0 .whole) [], kr, .val (.agg bs) []]) m
      (.val v fp) m') : False := by
  cases hred
  all_goals first
    | (simp [RExpr.done] at hd; done)
    | (simp [compoundLhs, vmStride] at *; done)

/-- **The steps of the node with its read held, before its right operand
is done**: the read given up, once the call is ready. -/
theorem red_held_pre (hd : kr.done = none) (hnp : ∀ st r, kr ≠ .pend st r) {bs : List AByte} {r' : RExpr}
    {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [.loc (.blk b 0 .whole) [], kr, .val (.agg bs) []]) m
      r' m') :
    CallReadyIn kr ∧ r' = .op (.compoundAssign o k lhs rhs ct tc fc fe) ty [.loc (.blk b 0 .whole) [], kr] ∧ m' = m := by
  match r', hred with
  | .val v' fp', hred => exact (no_val_held_pre hd hred).elim
  | .pend st e, hred =>
    cases hred with
    | defer _ _ hin _ _ _ _ _ => exact (no_val_held_pre hd hin).elim
    | pendLift _ hk => exact (getElem_triple_pend' hnp hk).elim
  | .op _ _ _, hred =>
    cases hred
    case compoundDrop => exact ⟨‹_›, rfl, rfl⟩
    all_goals first
      | (simp [compoundLhs, vmStride] at *; done)
      | skip
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- **The node before its right operand is done is not undefined.** -/
theorem CpdV.not_redUB_pre (h : CpdV X m lhs o k ct tc fc b n s al x y z kl) {kl' : RExpr} (hl : PE X m lhs kl')
    (hd : kr.done = none) :
    ¬ RedUB X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) m := by
  have hcell := h.cell
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨kc, sg, w, hct, hk, har⟩ := h.arith
  obtain ⟨ik, htk', hkb, htv⟩ := intTy_ty hit
  intro hu
  cases hu with
  | placed hrm hs hn => exact absurd (hs.1 kr (by simp)) (by simp [hd])
  | picked hrm hrc hpk =>
    obtain ⟨t', p, s', al', hrt, ha', hres⟩ := hrc
    rcases hl.var_cases with rfl | ⟨b'', hb'', rfl⟩
    · simp [readTarget] at hrt
    · cases kr <;> simp [readTarget, RExpr.done] at hrt hd
  | volObj hacc htv' hen hva hres hb₁ hvt hs =>
    rcases hl.var_cases with rfl | ⟨b', hb', rfl⟩
    · simp [accessed] at hacc
    · cases kr <;> simp [accessed, RExpr.done] at hacc hd
  | fcompoundBack hfs =>
    obtain ⟨-, ⟨fk, f, hct', -⟩, -⟩ := hfs
    rw [hct] at hct'; cases hct'
  | nullptrAccess hn =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [NullptrRedex] at hn
  | bfFcompoundBack => cases hl
  | bitField _ hbf => cases hbf <;> cases hl
  | volBitField hba => rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [bfAccessed] at hba
  | earlyRead hl' hvol hacc hsl hdn hok hrm hno =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    obtain ⟨b', hb', hkk⟩ := hl.var_done (by simp [RExpr.done])
    rw [hb] at hb'; cases hb'; cases hkk
    simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    exact hno ⟨_, _, _, _, load_cell (by rw [cellVal_revealMore hrm]; exact hcell)⟩
  | earlyVolObj hl' hvol hacc hsl hdn hok hload hblk hheld hvt =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    obtain ⟨b', hb', hkk⟩ := hl.var_done (by simp [RExpr.done])
    rw [hb] at hb'; cases hb'; cases hkk
    simp only [volAccessOf, Ast.Expr.ty, htk', ha, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    obtain ⟨rfl, rfl, -, -⟩ := load_cell_inv hcell hload
    obtain ⟨blk', hbk, hok'⟩ := cellAt_of_cellVal hcell
    rw [hbk] at hblk; cases hblk
    exact not_volTouch (by simpa using namedObj_var hdv) hok'.2.2.2.2.2.2.1 hvt
  | volAgg hacc _ _ htc =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩
    · simp [accessed] at hacc
    · cases kr <;> simp [accessed, RExpr.done] at hacc hd
  | volVa hva => rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [vaAccessed] at hva

/-- **The node with its read held, before its right operand is done, is
not undefined.** -/
theorem not_redUB_held_pre (hd : kr.done = none) {bs : List AByte} :
    ¬ RedUB X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [.loc (.blk b 0 .whole) [], kr, .val (.agg bs) []]) m := by
  intro hu
  cases hu with
  | placed hrm hs hn => exact absurd (hs.1 kr (by simp)) (by simp [hd])
  | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
  | volObj hacc => simp [accessed] at hacc
  | nullptrAccess hn => simp [NullptrRedex] at hn
  | bitField _ hbf => cases hbf
  | volBitField hba => simp [bfAccessed] at hba
  | volAgg hacc => simp [accessed] at hacc
  | volVa hva => simp [vaAccessed] at hva
  | held => simp [RExpr.done] at hd
end

section
variable {L : Linked} {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {o : ArithOp} {k : ArithKind} {ct : QualType}
  {tc fc : ConvKind} {b n : Nat} {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind} {fe : Bool} {ty : QualType}
  {kr : RExpr}

theorem CpdV.inert_pre (h : CpdV ⟨L, a⟩ m lhs o k ct tc fc b n s al x y z kl) {kl' : RExpr} (hl : PE ⟨L, a⟩ m lhs kl')
    (hd : kr.done = none) : Inert L a m (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) := by
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨ik, htk', hkb, htv⟩ := intTy_ty hit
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
    notUB := h.not_redUB_pre hl hd
    slice := fun hs => absurd (hs.1 kr (by simp)) (by simp [hd]) }

theorem inert_held_pre (hd : kr.done = none) {bs : List AByte} :
    Inert L a m (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [.loc (.blk b 0 .whole) [], kr, .val (.agg bs) []]) where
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
  notUB := not_redUB_held_pre hd
  slice := fun hs => absurd (hs.1 kr (by simp)) (by simp [hd])
end

/-! ### The forms of the evaluation -/

section
variable (X : Ctx) (m : Mem) (nd : ExprNode) (lhs : Ast.Expr) (ty : QualType) (cat : ValueCat) (loc : SrcPos)
  (b n : Nat) (rg : VarRef) (tg : QualType) (lvg : SrcPos) (pTg : QualType) (lfg : SrcPos) (es : Array Ast.Expr)
  (ftyg : FunType) (geng : Bool) (tyg : QualType) (catg : ValueCat) (lg : SrcPos) (bg : BlockId) (fe : Bool)
  (tyc : QualType) (catc : ValueCat) (lc : SrcPos)

/-- **`x op= (T)g(e₁, …, eₙ)` before the call**, in the memory of the
call: its source, the node over `x` as it is evaluated and the cast
(`CastC`), or the node with the read of `x` held. -/
inductive CCPre : RExpr → Prop
  | src : CCPre (.src (.mk nd ty cat loc))
  | node {kl kr} : PE X m lhs kl → CastC X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc kr →
      CCPre (.op nd ty [kl, kr])
  | held {kr blk} : CastC X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc kr → m.blocks b = some blk →
      CCPre (.op nd ty [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []])
end

section
variable (X : Ctx) (m : Mem) (nd : ExprNode) (lhs : Ast.Expr) (ty : QualType) (b n : Nat) (cn : ExprNode)
  (tyc : QualType) (w w' z' : Int)

/-- **`x op= (T)g(e₁, …, eₙ)` after the call**, in the memory `m` the
call returned in, the call's value `w`: the node over `x` and the cast
(`CastV`), the node with the read of `x` held, the store of `z'`
deferred, or the value, in the memory with the store. -/
inductive CCPost : RExpr → Mem → Prop
  | node {kl kr} : PE X m lhs kl → CastV cn tyc w w' kr → CCPost (.op nd ty [kl, kr]) m
  | held {kr blk} : CastV cn tyc w w' kr → m.blocks b = some blk →
      CCPost (.op nd ty [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []]) m
  | pend {fp} : CCPost (.pend (incPend b n z') (.val (.int z') fp)) m
  | done {fp} : CCPost (.val (.int z') fp) (storeMem m b n z')
end

open Classical in
/-- The work left: twice that of the operands, and the held read
counted against the call being ready (module documentation). -/
noncomputable def μcc : RExpr → Nat
  | .src (.mk (.compoundAssign _ _ l r _ _ _ _) _ _ _) => 2 * (esz l + esz r) + 5
  | .op _ _ [kl, kr] => 2 * (μ kl + μ kr) + (if CallReadyIn kr then 0 else 1) + 3
  | .op _ _ [_, kr, _] => 2 * μ kr + (if CallReadyIn kr then 1 else 0) + 3
  | .pend _ _ => 1
  | _ => 0

theorem μcc_node {nd : ExprNode} {ty : QualType} {kl kr : RExpr} :
    2 * (μ kl + μ kr) + 3 ≤ μcc (.op nd ty [kl, kr]) ∧ μcc (.op nd ty [kl, kr]) ≤ 2 * (μ kl + μ kr) + 4 := by
  simp only [μcc]; split <;> omega

theorem μcc_held {nd : ExprNode} {ty : QualType} {k₀ kr k₂ : RExpr} :
    2 * μ kr + 3 ≤ μcc (.op nd ty [k₀, kr, k₂]) ∧ μcc (.op nd ty [k₀, kr, k₂]) ≤ 2 * μ kr + 4 := by
  simp only [μcc]; split <;> omega

theorem μcc_node_ready {nd : ExprNode} {ty : QualType} {kl kr : RExpr} (h : CallReadyIn kr) :
    μcc (.op nd ty [kl, kr]) = 2 * (μ kl + μ kr) + 3 := by
  simp [μcc, h]

theorem μcc_node_notReady {nd : ExprNode} {ty : QualType} {kl kr : RExpr} (h : ¬ CallReadyIn kr) :
    μcc (.op nd ty [kl, kr]) = 2 * (μ kl + μ kr) + 4 := by
  simp [μcc, h]

theorem μcc_held_ready {nd : ExprNode} {ty : QualType} {k₀ kr k₂ : RExpr} (h : CallReadyIn kr) :
    μcc (.op nd ty [k₀, kr, k₂]) = 2 * μ kr + 4 := by
  simp [μcc, h]

theorem μcc_held_notReady {nd : ExprNode} {ty : QualType} {k₀ kr k₂ : RExpr} (h : ¬ CallReadyIn kr) :
    μcc (.op nd ty [k₀, kr, k₂]) = 2 * μ kr + 3 := by
  simp [μcc, h]

/-- A call ready to be made in the operand of a cast is ready in it. -/
theorem callReadyIn_cast {cn : ExprNode} {tyc : QualType} {rg : VarRef} {tg : QualType} {lvg : SrcPos}
    {pTg : QualType} {lfg : SrcPos} {es : Array Ast.Expr} {ftyg : FunType} {geng : Bool} {tyg : QualType}
    {bg : BlockId} {kas : List RExpr} {vs : List Val} (hav : ArgVals kas vs) :
    CallReadyIn (.op cn tyc [readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas]) := by
  refine .inl ⟨_, _, _, _, _, _, .hole [], _, .kid (i := 0) rfl .here, fun kd hkd => ?_⟩
  simp at hkd; rcases hkd with rfl | hkd
  · simp [RExpr.done]
  · exact hav.done kd hkd

theorem CastV.notReady {cn : ExprNode} {tyc : QualType} {w w' : Int} {k : RExpr} (hn : ∀ f a t g, cn ≠ .call f a t g)
    (hb : ∀ b a s f, cn ≠ .builtin b a s f) (h : CastV cn tyc w w' k) : ¬ CallReadyIn k := by
  rintro (⟨_, _, _, _, _, _, _, _, hp, -⟩ | ⟨_, _, _, _, _, _, _, _, -, hp, -⟩)
  · exact h.not_plug_call hn hp
  · exact h.not_plug_builtin hb hp

theorem CastV.rv {cn : ExprNode} {tyc : QualType} {w w' : Int} {k : RExpr} (hn : ∀ f a t g, cn ≠ .call f a t g)
    (hb : ∀ b a s f, cn ≠ .builtin b a s f) (h : CastV cn tyc w w' k) : RV k w' where
  done _ hd := h.done hd
  notPend := h.not_pend
  notReady := h.notReady hn hb

/-! ### The whole evaluation -/

/-- **`x op= (T)g(e₁, …, eₙ)`** (module documentation): from its source,
in a continuation not in an `asm` (`NotAsm`), with `x` and the
arithmetic as `CpdV` has them in the sound memory `m₀` of the call for
`y` the call's value `w` converted (`convInt`, C17 6.3.1.3), `g`'s
designator resolving to `bg`, its arguments having the values `vs`
(`argVals`), `g` meeting `CalleeSpecR` from `m₀` (`I m₀`), and every
memory that `R` relates to `m₀` having `x`'s block as `m₀` has it, every
execution makes the call and evaluates silently to the value it stores,
`z` converted back to `x`'s type, in a sound memory `M` that `R` relates
to `m₀`, with the store. -/
theorem exec_cpdCastR {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {a : Act} {I : Mem → Prop}
    {R : Mem → Mem → Prop} {lhs : Ast.Expr} {o : ArithOp} {k : ArithKind} {ct : QualType} {tc fc : ConvKind}
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {b n : Nat} {s : Bool} {al : Nat} {x z : Int}
    {kl : IntKind} {rg : VarRef} {tg : QualType} {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos} {es : Array Ast.Expr}
    {ftyg : FunType} {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {fe' : Bool}
    {tyc : QualType} {catc : ValueCat} {lc : SrcPos} {k₁ k₂ : IntKind} {w : Int} {vs : List Val} {c : ExprCont}
    {kk : Cont} {stk : List Frame} {m₀ : Mem}
    (hc : NotAsm c) (hs : CalleeSpecR L E log a I R bg es ftyg vs (.int w)) (hI : I m₀) (hok₀ : MemOK m₀)
    (hcpd : CpdV ⟨L, a⟩ m₀ lhs o k ct tc fc b n s al x (convInt L.target k₂ w) z kl)
    (hRb : ∀ M, R m₀ M → M.blocks b = m₀.blocks b)
    (hbg : refBlock ⟨L, a⟩ rg = some bg) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs) (htg : tyg.ty = .int k₁)
    (htc : tyc.ty = .int k₂) :
    Exec L E log (fun st => ∃ M fp, R m₀ M ∧ MemOK M ∧
        st = .expr (.val (.int (convInt L.target kl z)) fp) c kk a stk (storeMem M b n (convInt L.target kl z)))
      (.expr (.src (.mk (.compoundAssign o k lhs (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc)
        ct tc fc fe) ty cat loc)) c kk a stk m₀) := by
  have hcpdM : ∀ {M}, R m₀ M → CpdV ⟨L, a⟩ M lhs o k ct tc fc b n s al x (convInt L.target k₂ w) z kl :=
    fun hR => hcpd.of_blocks (hRb _ hR)
  have hvar := hcpd.var
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := hvar
  have hcn : ∀ f a t g, castCN rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' ≠ .call f a t g := by intros; simp
  have hcb : ∀ b a s f, castCN rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' ≠ .builtin b a s f := by intros; simp
  refine exec_calls_stop (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M' k' => (M' = m₀ ∧ CCPre ⟨L, a⟩ m₀ (.compoundAssign o k (.mk (.var rr) t .lvalue l)
        (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) (.mk (.var rr) t .lvalue l) ty
        cat loc b n rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe' tyc catc lc k') ∨
      (∃ M, R m₀ M ∧ MemOK M ∧ CCPost ⟨L, a⟩ M (.compoundAssign o k (.mk (.var rr) t .lvalue l)
        (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) (.mk (.var rr) t .lvalue l) ty
        b n (castCN rg tg lvg pTg lfg es ftyg geng tyg catg lg fe') tyc w (convInt L.target k₂ w)
        (convInt L.target kl z) k' M'))
    (fun _ _ => False) μcc hc ?_ ?_ ?_ ?_ ?_ m₀ _ (.inl ⟨rfl, .src⟩)
  -- Done.
  · rintro M' k' (⟨rfl, hf⟩ | ⟨M, hR, hok, hf⟩) (hd | hS)
    · cases hf <;> simp [RExpr.done] at hd
    · exact hS.elim
    · cases hf with
      | done => exact .done ⟨M, _, hR, hok, rfl⟩
      | _ => simp [RExpr.done] at hd
    · exact hS.elim
  -- The shape: redexes, no conflict, and a call step from every ready call.
  · rintro M' k' (⟨rfl, hf⟩ | ⟨M, hR, hok, hf⟩) hd -
    · cases hf with
      | src =>
        refine ⟨(Redexes.src (by intros; simp)).plug, (Redexes.src (by intros; simp)).plugRet, not_exprConflict_src, ?_⟩
        intro fn args fty' gen' ty' kids xx e' hplug; cases (plug_src hplug).1
      | @node kl' kr hl hr =>
        have hrd : Redexes L a M' (.op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
            (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) ty [kl', kr]) :=
          .op (.inl (hcpd.inert_pre hl hr.done)) fun k₀ hk₀ => by
            simp at hk₀; rcases hk₀ with rfl | rfl
            · exact .pe hl
            · exact hr.redexes htg htc
        refine ⟨hrd.plug, hrd.plugRet, not_exprConflict_of_reads (by
          simpa [RExpr.touched, touchedList] using reads_append hl.reads hr.reads), ?_⟩
        intro fn args fty' gen' ty' kids xx e' hplug hkd _
        rcases plug_pair hplug with ⟨he, -⟩ | ⟨k₁', hp₁, -⟩ | ⟨k₁', hp₁, rfl⟩
        · cases he
        · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hl; cases he₀
        · obtain ⟨kas, hav, rfl, rfl, he⟩ := hr.call_pos hv hp₁ hkd
          rw [he] at hplug
          obtain ⟨s', hs'⟩ := hs.step hok₀ hI hplug hav
          exact ⟨none, s', hs'⟩
      | @held kr blk hr hblk =>
        have hrd : Redexes L a M' (.op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
            (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) ty
            [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []]) :=
          .op (.inl (inert_held_pre hr.done)) fun k₀ hk₀ => by
            simp at hk₀; rcases hk₀ with rfl | rfl | rfl
            · exact .pe hcpd.lhs_PE
            · exact hr.redexes htg htc
            · exact .val
        refine ⟨hrd.plug, hrd.plugRet, not_exprConflict_of_reads (by
          simpa [RExpr.touched, touchedList] using hr.reads), ?_⟩
        intro fn args fty' gen' ty' kids xx e' hplug hkd hrmw
        simp [RExpr.rmwOpen, heldRead, compoundLhs] at hrmw
    · cases hf with
      | @node kl' kr hl hr =>
        have hc' := hcpdM hR
        have hrd : Redexes L a M' (.op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
            (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) ty [kl', kr]) :=
          .op (.inl (hc'.inert_node hl (hr.rv hcn hcb))) fun k₀ hk₀ => by
            simp at hk₀; rcases hk₀ with rfl | rfl
            · exact .pe hl
            · exact hr.redexes (e := callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) htg htc
        refine ⟨hrd.plug, hrd.plugRet, not_exprConflict_of_reads (by
          simpa [RExpr.touched, touchedList] using reads_append hl.reads hr.reads), ?_⟩
        intro fn args fty' gen' ty' kids xx e' hplug hkd _
        rcases plug_pair hplug with ⟨he, -⟩ | ⟨k₁', hp₁, -⟩ | ⟨k₁', hp₁, -⟩
        · cases he
        · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hl; cases he₀
        · exact (hr.not_plug_call hcn hp₁).elim
      | @held kr blk hr hblk =>
        have hc' := hcpdM hR
        have hrd : Redexes L a M' (.op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
            (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) ty
            [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []]) :=
          .op (.inl (hc'.inert_held (hr.rv hcn hcb) hblk)) fun k₀ hk₀ => by
            simp at hk₀; rcases hk₀ with rfl | rfl | rfl
            · exact .pe hc'.lhs_PE
            · exact hr.redexes (e := callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) htg htc
            · exact .val
        refine ⟨hrd.plug, hrd.plugRet, not_exprConflict_of_reads (by
          simpa [RExpr.touched, touchedList] using hr.reads), ?_⟩
        intro fn args fty' gen' ty' kids xx e' hplug hkd hrmw
        simp [RExpr.rmwOpen, heldRead, compoundLhs] at hrmw
      | @pend fp =>
        have hc' := hcpdM hR
        refine ⟨fun r₀ x₀ r' hp => ?_, fun r₀ x₀ r' hp => ?_, not_exprConflict_pend, ?_⟩
        · cases hp with
          | here => exact .inl hc'.inert_pend
          | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact .inl inert_val
        · cases hp with
          | here => exact .inl hc'.inert_pend
          | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact .inl inert_val
        · intro fn args fty' gen' ty' kids xx e' hplug
          cases hplug with
          | pend hp' => cases (plug_val hp').1
      | done => simp [RExpr.done] at hd
  -- Progress.
  · rintro M' k' (⟨rfl, hf⟩ | ⟨M, hR, hok, hf⟩) hd -
    · cases hf with
      | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
      | @node kl' kr hl hr =>
        have hnc : ¬ ExprConflict (.op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
            (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) ty [kl', kr]) :=
          not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hl.reads hr.reads)
        cases hdl : kl'.done with
        | none =>
          obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
          exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
        | some _ =>
          rcases hr.progress hv with ⟨r₀, x', r', hp, hb', hred⟩ | ⟨kas, hav, rfl⟩
          · exact step_of_red hnc hb' (.kid (i := 1) rfl hp) hred
          · obtain ⟨s', hs'⟩ := hs.step (c := c) (k := kk) (stk := stk)
              (r := .op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
                (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) ty
                [kl', .op (castCN rg tg lvg pTg lfg es ftyg geng tyg catg lg fe') tyc
                  [readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas]]) (x := .hole []) hok₀ hI
              (.kid (i := 1) rfl (.kid (i := 0) rfl .here)) hav
            exact ⟨s', .call hnc hs' (by simp [RExpr.rmwOpen, heldRead, rmwOpenList, hl.rmwOpen, hav.rmwOpen])⟩
      | @held kr blk hr hblk =>
        have hnc : ¬ ExprConflict (.op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
            (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) ty
            [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []]) :=
          not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using hr.reads)
        rcases hr.progress hv with ⟨r₀, x', r', hp, hb', hred⟩ | ⟨kas, hav, rfl⟩
        · exact step_of_red hnc hb' (.kid (i := 1) rfl hp) hred
        · exact step_of_red hnc rfl .here (.compoundDrop rfl (callReadyIn_cast hav))
    · cases hf with
      | @node kl' kr hl hr =>
        have hc' := hcpdM hR
        have hnc : ¬ ExprConflict (.op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
            (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) ty [kl', kr]) :=
          not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hl.reads hr.reads)
        cases hdl : kl'.done with
        | none =>
          obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
          exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
        | some _ =>
          cases hdr : kr.done with
          | none =>
            obtain ⟨r₀, x', r', hp, hb', hred⟩ :=
              hr.progress (X := ⟨L, a⟩) (m := M') (e := callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) htg htc hdr
            exact step_of_red hnc hb' (.kid (i := 1) rfl hp) hred
          | some _ =>
            obtain ⟨_, _, _, hred⟩ := hc'.red_exists (fe := fe) (ty := ty) (rhs := castCE rg tg lvg pTg lfg es ftyg geng
              tyg catg lg fe' tyc catc lc) hl (hr.rv hcn hcb) (by simp [hdl]) (by simp [hdr]) hc'.cell
            exact step_of_red hnc rfl .here hred
      | @held kr blk hr hblk =>
        have hc' := hcpdM hR
        have hnc : ¬ ExprConflict (.op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
            (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) ty
            [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []]) :=
          not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using hr.reads)
        cases hdr : kr.done with
        | none =>
          obtain ⟨r₀, x', r', hp, hb', hred⟩ :=
            hr.progress (X := ⟨L, a⟩) (m := M') (e := callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) htg htc hdr
          exact step_of_red hnc hb' (.kid (i := 1) rfl hp) hred
        | some _ =>
          obtain ⟨blk₀, ints, hb₀, hok', hi, hx⟩ := cellVal_some hc'.cell
          rw [hblk] at hb₀; cases hb₀
          obtain ⟨_, _, hred⟩ := hc'.red_exists_held (fe := fe) (ty := ty) (rhs := castCE rg tg lvg pTg lfg es ftyg
            geng tyg catg lg fe' tyc catc lc) (bs := Mem.getBytes blk 0 n) (hr.rv hcn hcb) (by simp [hdr])
            (by simp [Mem.getBytes]) (by simp [hi, hx]) ⟨_, hblk, hok'⟩
          exact step_of_red hnc rfl .here hred
      | pend =>
        obtain ⟨blk, hblk, hok'⟩ := cellAt_of_cellVal (hcpdM hR).cell
        exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [incPend] using hblk) hok'.2.1)
      | done => simp [RExpr.done] at hd
  -- The steps.
  · rintro M' k' (⟨rfl, hf⟩ | ⟨M, hR, hok, hf⟩) hd - r₀ x' r' m' hp₀ hin hred
    · cases hf with
      | src =>
        obtain ⟨rfl, rfl⟩ := plug_src hp₀
        cases hred with
        | unfold hk =>
          simp [kidsOf] at hk; subst hk
          refine ⟨.inl ⟨rfl, .node (.src (.inr (.inl ⟨rr, t, l, rfl, by simp [hb]⟩))) .src⟩, ?_⟩
          simp only [List.map_cons, List.map_nil, μcc, μ]; split <;> omega
        | vmUnfold hk => simp [vmKids] at hk
      | @node kl' kr hl hr =>
        rcases plug_pair hp₀ with ⟨rfl, rfl⟩ | ⟨kl'', hp', rfl⟩ | ⟨kr', hp', rfl⟩
        · obtain ⟨hnr, blk, hblk, rfl, rfl⟩ := hcpd.red_pre hl hr.done hr.not_pend hred
          refine ⟨.inl ⟨rfl, .held hr hblk⟩, ?_⟩
          rw [μcc_node_notReady hnr, μcc_held_notReady hnr]; omega
        · obtain ⟨rfl, hl', hlt⟩ := pe_plug_red hl hp' hred
          refine ⟨.inl ⟨rfl, .node hl' hr⟩, ?_⟩
          have h1 := (μcc_node (nd := .compoundAssign o k (.mk (.var rr) t .lvalue l)
            (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) (ty := ty) (kl := kl'')
            (kr := kr))
          by_cases hrd : CallReadyIn kr
          · rw [μcc_node_ready hrd, μcc_node_ready hrd]; omega
          · rw [μcc_node_notReady hrd, μcc_node_notReady hrd]; omega
        · obtain ⟨rfl, hr', hlt⟩ := hr.step hbg hv hp' hin hred
          refine ⟨.inl ⟨rfl, .node hl hr'⟩, ?_⟩
          have h1 := (μcc_node (nd := .compoundAssign o k (.mk (.var rr) t .lvalue l)
            (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) (ty := ty) (kl := kl')
            (kr := kr')).2
          have h2 := (μcc_node (nd := .compoundAssign o k (.mk (.var rr) t .lvalue l)
            (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) (ty := ty) (kl := kl')
            (kr := kr)).1
          omega
      | @held kr blk hr hblk =>
        rcases plug_triple hp₀ with ⟨rfl, rfl⟩ | ⟨_, hp', rfl⟩ | ⟨kr', hp', rfl⟩ | ⟨_, hp', rfl⟩
        · obtain ⟨hrd, rfl, rfl⟩ := red_held_pre hr.done hr.not_pend hred
          refine ⟨.inl ⟨rfl, .node hcpd.lhs_PE hr⟩, ?_⟩
          rw [μcc_held_ready hrd, μcc_node_ready hrd]; simp only [μ]; omega
        · obtain ⟨rfl, -⟩ := plug_loc hp'; cases hred
        · obtain ⟨rfl, hr', hlt⟩ := hr.step hbg hv hp' hin hred
          refine ⟨.inl ⟨rfl, .held hr' hblk⟩, ?_⟩
          have h1 := (μcc_held (nd := .compoundAssign o k (.mk (.var rr) t .lvalue l)
            (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) (ty := ty)
            (k₀ := .loc (.blk b 0 .whole) []) (kr := kr') (k₂ := .val (.agg (Mem.getBytes blk 0 n)) [])).2
          have h2 := (μcc_held (nd := .compoundAssign o k (.mk (.var rr) t .lvalue l)
            (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) (ty := ty)
            (k₀ := .loc (.blk b 0 .whole) []) (kr := kr) (k₂ := .val (.agg (Mem.getBytes blk 0 n)) [])).1
          omega
        · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
    · have hc' := hcpdM hR
      cases hf with
      | @node kl' kr hl hr =>
        rcases plug_pair hp₀ with ⟨rfl, rfl⟩ | ⟨kl'', hp', rfl⟩ | ⟨kr', hp', rfl⟩
        · have h1 := (μcc_node (nd := .compoundAssign o k (.mk (.var rr) t .lvalue l)
            (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) (ty := ty) (kl := kl')
            (kr := kr)).1
          rcases hc'.red_node hl (hr.rv hcn hcb) hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩ | ⟨blk, hblk, rfl, rfl⟩
          · exact ⟨.inr ⟨_, hR, hok, .done⟩, by simp [μcc] <;> omega⟩
          · exact ⟨.inr ⟨_, hR, hok, .pend⟩, by simp [μcc] <;> omega⟩
          · refine ⟨.inr ⟨_, hR, hok, .held hr hblk⟩, ?_⟩
            rw [μcc_node_notReady (hr.notReady hcn hcb), μcc_held_notReady (hr.notReady hcn hcb)]; omega
        · obtain ⟨rfl, hl', hlt⟩ := pe_plug_red hl hp' hred
          refine ⟨.inr ⟨_, hR, hok, .node hl' hr⟩, ?_⟩
          rw [μcc_node_notReady (hr.notReady hcn hcb), μcc_node_notReady (hr.notReady hcn hcb)]; omega
        · obtain ⟨rfl, hr', hlt⟩ := hr.step (X := ⟨L, a⟩) (e := callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg)
            htg htc rfl hp' hred
          refine ⟨.inr ⟨_, hR, hok, .node hl hr'⟩, ?_⟩
          rw [μcc_node_notReady (hr.notReady hcn hcb), μcc_node_notReady (hr'.notReady hcn hcb)]; omega
      | @held kr blk hr hblk =>
        rcases plug_triple hp₀ with ⟨rfl, rfl⟩ | ⟨_, hp', rfl⟩ | ⟨kr', hp', rfl⟩ | ⟨_, hp', rfl⟩
        · have h1 := (μcc_held (nd := .compoundAssign o k (.mk (.var rr) t .lvalue l)
            (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) (ty := ty)
            (k₀ := .loc (.blk b 0 .whole) []) (kr := kr) (k₂ := .val (.agg (Mem.getBytes blk 0 n)) [])).1
          rcases hc'.red_held (hr.rv hcn hcb) hblk hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
          · exact ⟨.inr ⟨_, hR, hok, .done⟩, by simp [μcc] <;> omega⟩
          · exact ⟨.inr ⟨_, hR, hok, .pend⟩, by simp [μcc] <;> omega⟩
        · obtain ⟨rfl, -⟩ := plug_loc hp'; cases hred
        · obtain ⟨rfl, hr', hlt⟩ := hr.step (X := ⟨L, a⟩) (e := callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg)
            htg htc rfl hp' hred
          refine ⟨.inr ⟨_, hR, hok, .held hr' hblk⟩, ?_⟩
          rw [μcc_held_notReady (hr.notReady hcn hcb), μcc_held_notReady (hr'.notReady hcn hcb)]; omega
        · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
      | @pend fp =>
        cases hp₀ with
        | here =>
          obtain ⟨rfl, rfl⟩ := hc'.red_pend hred
          exact ⟨.inr ⟨_, hR, hok, .done⟩, by simp [μcc]⟩
        | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
      | done => simp [RExpr.done] at hd
  -- The call of `g`.
  · rintro M' k' (⟨rfl, hf⟩ | ⟨M, hR, hok, hf⟩) hd - l' s' hcs'
    · -- The calls ready in the expression are those of `g`, in the cast.
      have hpos : ∀ fn args fty' gen' ty' kids xx e', Plug k' (.op (.call fn args fty' gen') ty' kids) xx e' →
          (∀ kd ∈ kids, kd.done.isSome) → ∃ kas, ArgVals kas vs ∧
            RExpr.op (.call fn args fty' gen') ty' kids = readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas ∧
            ((∃ kl', PE ⟨L, a⟩ M' (.mk (.var rr) t .lvalue l) kl' ∧
              k' = .op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
                (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) ty
                [kl', .op (castCN rg tg lvg pTg lfg es ftyg geng tyg catg lg fe') tyc
                  [readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas]] ∧
              e' = .op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
                (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) ty
                [kl', .op (castCN rg tg lvg pTg lfg es ftyg geng tyg catg lg fe') tyc [xx]]) ∨
            (∃ blk, M'.blocks b = some blk ∧
              k' = .op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
                (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) ty
                [.loc (.blk b 0 .whole) [], .op (castCN rg tg lvg pTg lfg es ftyg geng tyg catg lg fe') tyc
                  [readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas], .val (.agg (Mem.getBytes blk 0 n)) []] ∧
              e' = .op (.compoundAssign o k (.mk (.var rr) t .lvalue l)
                (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) ty
                [.loc (.blk b 0 .whole) [], .op (castCN rg tg lvg pTg lfg es ftyg geng tyg catg lg fe') tyc [xx],
                  .val (.agg (Mem.getBytes blk 0 n)) []])) := by
        intro fn args fty' gen' ty' kids xx e' hplug hkd
        cases hf with
        | src => cases (plug_src hplug).1
        | @node kl' kr hl hr =>
          rcases plug_pair hplug with ⟨he, -⟩ | ⟨k₁', hp₁, -⟩ | ⟨k₁', hp₁, rfl⟩
          · cases he
          · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hl; cases he₀
          · obtain ⟨kas, hav, rfl, rfl, he⟩ := hr.call_pos hv hp₁ hkd
            exact ⟨kas, hav, he, .inl ⟨kl', hl, rfl, rfl⟩⟩
        | @held kr blk hr hblk =>
          rcases plug_triple hplug with ⟨he, -⟩ | ⟨_, hp₁, -⟩ | ⟨k₁', hp₁, rfl⟩ | ⟨_, hp₁, -⟩
          · cases he
          · cases (plug_loc hp₁).1
          · obtain ⟨kas, hav, rfl, rfl, he⟩ := hr.call_pos hv hp₁ hkd
            exact ⟨kas, hav, he, .inr ⟨blk, hblk, rfl, rfl⟩⟩
          · cases (plug_val hp₁).1
      refine hs.exec hok₀ hI (fun fn args fty' gen' ty' kids xx e' hp hkd => ?_)
        (fun fn gen' ty' kas f e' hav hp hfr => ?_) hcs'
      · obtain ⟨kas, hav, he, -⟩ := hpos _ _ _ _ _ _ _ _ hp hkd
        exact ⟨_, _, _, kas, hav, he⟩
      · have hkd : ∀ kd ∈ RExpr.val (.ptr (.blk bg 0 .whole)) [] :: kas, kd.done.isSome := by
          intro kd hkd; simp at hkd; rcases hkd with rfl | hkd
          · simp [RExpr.done]
          · exact hav.done kd hkd
        obtain ⟨kas', hav', he, hsh⟩ := hpos _ _ _ _ _ _ _ _ hp hkd
        cases he
        rcases hsh with ⟨kl', hl, rfl, rfl⟩ | ⟨blk, hblk, rfl, rfl⟩
        · refine ⟨⟨f, _, .kid (i := 1) rfl (.kid (i := 0) rfl .here)⟩, fun M fp e'' hR hok hpr => ?_⟩
          rcases plugRet_pair_eq hpr with ⟨he, -⟩ | ⟨k₁, hpr₁, rfl⟩ | ⟨k₂, hpr₂, rfl⟩
          · cases he
          · obtain ⟨e₀, he₀⟩ := plugRet_PE hpr₁ hl; cases he₀
          rcases plugRet_single_eq hpr₂ with ⟨he, -⟩ | ⟨k₃, hpr₃, rfl⟩
          · cases he
          obtain ⟨he, rfl⟩ := plugRet_hole hpr₃
          cases he
          refine .done (.inr ⟨M, _, rfl, .inr ⟨M, hR, hok, .node hl.var_mem (.op (reads_settleCall hfr))⟩, ?_⟩)
          have h1 := (μcc_node (nd := .compoundAssign o k (.mk (.var rr) t .lvalue l)
            (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) (ty := ty) (kl := kl')
            (kr := .op (castCN rg tg lvg pTg lfg es ftyg geng tyg catg lg fe') tyc
              [.val (.int w) (Footprint.settleCall f)])).2
          have h2 := (μcc_node (nd := .compoundAssign o k (.mk (.var rr) t .lvalue l)
            (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) (ty := ty) (kl := kl')
            (kr := .op (castCN rg tg lvg pTg lfg es ftyg geng tyg catg lg fe') tyc
              [readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas])).1
          simp only [μ, μl] at h1 h2
          omega
        · refine ⟨⟨f, _, .kid (i := 1) rfl (.kid (i := 0) rfl .here)⟩, fun M fp e'' hR hok hpr => ?_⟩
          rcases plugRet_triple_eq hpr with ⟨he, -⟩ | ⟨k₁, hpr₁, rfl⟩ | ⟨k₂, hpr₂, rfl⟩ | ⟨k₂, hpr₂, rfl⟩
          · cases he
          · cases (plugRet_loc hpr₁).1
          · rcases plugRet_single_eq hpr₂ with ⟨he, -⟩ | ⟨k₃, hpr₃, rfl⟩
            · cases he
            obtain ⟨he, rfl⟩ := plugRet_hole hpr₃
            cases he
            refine .done (.inr ⟨M, _, rfl, .inr ⟨M, hR, hok, .held (.op (reads_settleCall hfr))
              (by rw [hRb M hR]; exact hblk)⟩, ?_⟩)
            have h1 := (μcc_held (nd := .compoundAssign o k (.mk (.var rr) t .lvalue l)
              (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) (ty := ty)
              (k₀ := .loc (.blk b 0 .whole) [])
              (kr := .op (castCN rg tg lvg pTg lfg es ftyg geng tyg catg lg fe') tyc
                [.val (.int w) (Footprint.settleCall f)]) (k₂ := .val (.agg (Mem.getBytes blk 0 n)) [])).2
            have h2 := (μcc_held (nd := .compoundAssign o k (.mk (.var rr) t .lvalue l)
              (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe' tyc catc lc) ct tc fc fe) (ty := ty)
              (k₀ := .loc (.blk b 0 .whole) [])
              (kr := .op (castCN rg tg lvg pTg lfg es ftyg geng tyg catg lg fe') tyc
                [readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas]) (k₂ := .val (.agg (Mem.getBytes blk 0 n)) [])).1
            simp only [μ, μl] at h1 h2
            omega
          · cases (plugRet_val hpr₂).1
    · obtain ⟨fn, args, fty', gen', ty', kids, xx, e', hp, -, -⟩ := callStep_plug hcs'
      exfalso
      cases hf with
      | @node kl' kr hl hr =>
        rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁', hp₁, -⟩ | ⟨k₁', hp₁, -⟩
        · cases he
        · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hl; cases he₀
        · exact hr.not_plug_call hcn hp₁
      | @held kr blk hr hblk =>
        rcases plug_triple hp with ⟨he, -⟩ | ⟨_, hp₁, -⟩ | ⟨k₁', hp₁, -⟩ | ⟨_, hp₁, -⟩
        · cases he
        · cases (plug_loc hp₁).1
        · exact hr.not_plug_call hcn hp₁
        · cases (plug_val hp₁).1
      | pend => cases hp with | pend hp' => cases (plug_val hp').1
      | done => cases (plug_val hp).1

end VerifiedCC.Logic
