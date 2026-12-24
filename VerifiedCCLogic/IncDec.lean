/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Assign

/-!
# `++` and `--` on an integer variable

`x++`, `x--`, `++x` and `--x` on a non-volatile integer variable of a
frontend type `.int k` other than `_Bool` (`intTy`; not an enumerated
type) (C11 6.5.2.4, 6.5.3.1), against `Red.incDec`: the operand designates its
cell, then one step reads it, computes in the promoted type with
`intArith` (undefined on signed overflow, C11 6.5p5: then there is
no `Red.incDec` step, only an undefined one, so `Inc` asks for a
result), converts back to
the variable's type and stores. A prefix operator's value is the new
value, a postfix one's the old (6.5.2.4p2).
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- An increment or decrement `lhs` of `++`/`--` with arithmetic `k` in
the promoted type `ct`: `lhs` is a non-volatile integer variable of
kind `kl` with cell `b` holding `x`, and the arithmetic gives `r`. -/
structure Inc (X : Ctx) (m : Mem) (lhs : Ast.Expr) (inc : Bool) (k : ArithKind) (ct : QualType) (b n : Nat) (s : Bool)
    (al : Nat) (x r : Int) (kl : IntKind) : Prop where
  var : ∃ rr t l, lhs = .mk (.var rr) t .lvalue l ∧ refBlock X rr = some b ∧ intTy t = true ∧ declVol X rr = false ∧
    accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al) ∧ t.ty = .int kl
  cell : cellVal m b n s al = some x
  arith : ∃ kc sg w, ct.ty = .int kc ∧ arithIntOf k = some (sg, w) ∧
    intArith (if inc then .add else .sub) sg w (convInt X.L.target kc x) 1 = some r

/-- The value of the operation: the new value for a prefix operator, the
old for a postfix one. -/
def incVal (T : Target) (pre : Bool) (kl : IntKind) (x r : Int) : Int := if pre then convInt T kl r else x

/-- The write of the operation. -/
def incTouch (lhs : Ast.Expr) (b n : Nat) (s : Bool) : Touch :=
  ⟨true, b, 0, n, false, false, lvRepr lhs, touchKind (.int n s) lhs⟩

/-- The pending store of the operation (`Red.defer`, a read-modify-write). -/
def incPend (b n : Nat) (w : Int) : PendStore :=
  ⟨b, 0, (bytesOfInt n w).map VerifiedCC.C.AByte.int, true⟩

/-- The forms of the evaluation. -/
inductive IS (X : Ctx) (m : Mem) (pre inc : Bool) (lhs : Ast.Expr) (k : ArithKind) (ct : QualType) (fe : Bool)
    (ty : QualType) (cat : ValueCat) (loc : SrcPos) (b n : Nat) (v w : Int) : RExpr → Mem → Prop
  | src : IS X m pre inc lhs k ct fe ty cat loc b n v w (.src (.mk (.incDec pre inc lhs k ct fe) ty cat loc)) m
  | node {kl} : PE X m lhs kl → IS X m pre inc lhs k ct fe ty cat loc b n v w (.op (.incDec pre inc lhs k ct fe) ty [kl]) m
  | pend {fp} : IS X m pre inc lhs k ct fe ty cat loc b n v w (.pend (incPend b n w) (.val (.int v) fp)) m
  | done {fp} : IS X m pre inc lhs k ct fe ty cat loc b n v w (.val (.int v) fp) (storeMem m b n w)

/-- The work left. -/
def incW (lhs : Ast.Expr) : RExpr → Nat
  | .src _ => ew lhs + 3
  | .op _ _ kids => Wl kids + 2
  | .pend _ _ => 1
  | _ => 0

theorem plug_single {nd : ExprNode} {ty : QualType} {k r₀ x r' : RExpr} (h : Plug (.op nd ty [k]) r₀ x r') :
    (r₀ = .op nd ty [k] ∧ r' = x) ∨ (∃ k', Plug k r₀ x k' ∧ r' = .op nd ty [k']) := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | kid hk hp =>
    rename_i i _ _
    match i, hk with
    | 0, hk => simp at hk; subst hk; exact .inr ⟨_, hp, rfl⟩

theorem plugRet_single {nd : ExprNode} {ty : QualType} {k r₀ x r' : RExpr} (h : PlugRet (.op nd ty [k]) r₀ x r') :
    r₀ = .op nd ty [k] ∨ ∃ k', PlugRet k r₀ x k' := by
  cases h with
  | here => exact .inl rfl
  | kid hk hp =>
    rename_i i _ _
    match i, hk with
    | 0, hk => simp at hk; subst hk; exact .inr ⟨_, hp⟩

section
variable {X : Ctx} {m : Mem} {lhs : Ast.Expr} {inc : Bool} {k : ArithKind} {ct : QualType} {b n : Nat} {s : Bool}
  {al : Nat} {x r : Int} {kl : IntKind}

/-- **The step of the node with its operand evaluated that makes a
value**: the read, the arithmetic and the store. -/
theorem Inc.red_val (h : Inc X m lhs inc k ct b n s al x r kl) {pre fe : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE X m lhs kk) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.incDec pre inc lhs k ct fe) ty [kk]) m (.val v' fp') m') :
    v' = .int (incVal X.L.target pre kl x r) ∧ m' = storeMem m b n (convInt X.L.target kl r) ∧
      fp'.getLast? = some (incTouch lhs b n s) ∧ Reads fp'.dropLast := by
  have hcell := h.cell
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨kc, sg, w, hct, hk, har⟩ := h.arith
  obtain ⟨ik, htk', hkb, htv⟩ := intTy_ty hit
  cases hred
  case incDec =>
    have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) (Expr.mk _ t _ _).ty = some _›
    have hload := ‹m.LoadV _ _ _ _ _ _ _›
    have hst := ‹Mem.Store _ _ _ _ _ _ _ _›
    have htl := ‹intKindIn (X.L.enums X.act.unit) (Expr.mk _ t _ _).ty.ty = _›
    have hctk := ‹ct.ty = _›
    have hk' := ‹arithIntOf k = _›
    have har' := ‹intArith _ _ _ _ _ = _›
    simp only [Ast.Expr.ty] at hacc htl
    rw [ha] at hacc; cases hacc
    obtain ⟨b'', hb'', hkk⟩ := hl.var_done (by simp [RExpr.done])
    rw [hb] at hb''; cases hb''; cases hkk
    obtain ⟨rfl, rfl, rfl, hx⟩ := loadV_cell_inv hcell hload
    cases hx
    rw [htk] at htl; cases htl
    rw [hct] at hctk; cases hctk
    rw [hk] at hk'; cases hk'
    rw [har] at har'; cases har'
    obtain ⟨-, -, rfl⟩ := store_cell_inv (cellAt_of_cellVal hcell) hst
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp [incTouch, Chunk.size, MemberRepr, memberPath, touchKindAt, rootedLv]
    · intro t ht; simp at ht; subst ht; rfl
  case fincDec => cases k <;> simp_all [arithIntOf, arithFltOf]
  all_goals first
    | (simp [Ast.Expr.ty, htv] at *; done)
    | (cases hl; done)
    | (rename_i h; have := getElem_singleton_pend h; subst this; exact hl.not_pend.elim)

/-- The node with its operand evaluated has a step, in any memory where
the cell holds `x`. -/
theorem Inc.red_exists (h : Inc X m lhs inc k ct b n s al x r kl) {pre fe : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE X m lhs kk) (hd : kk.done.isSome) {m₁ : Mem} (hc : cellVal m₁ b n s al = some x) :
    ∃ r' m', Red X (.op (.incDec pre inc lhs k ct fe) ty [kk]) m₁ r' m' := by
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨kc, sg, w, hct, hk, har⟩ := h.arith
  obtain ⟨ik, htk', hkb, htv⟩ := intTy_ty hit
  obtain ⟨b', hb', rfl⟩ := hl.var_done hd
  rw [hb] at hb'; cases hb'
  exact ⟨_, _, .incDec (by simpa [Ast.Expr.ty] using htv) (by simpa [Ast.Expr.ty] using ha)
    (by simp only [Ast.Expr.ty]; rw [htk]; rfl) hct hk (loadV_cell hc) har (store_cell (cellAt_of_cellVal hc) _)
    (not_writeClash_reads reads_nil _)⟩

/-- **The node is not undefined.** -/
theorem Inc.not_redUB (h : Inc X m lhs inc k ct b n s al x r kl) {pre fe : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE X m lhs kk) : ¬ RedUB X (.op (.incDec pre inc lhs k ct fe) ty [kk]) m := by
  have hcell := h.cell
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨ik, htk', hkb, htv⟩ := intTy_ty hit
  intro hu
  cases hu with
  | placed hrm hs hn =>
    exact hn (h.red_exists hl (hs.1 _ (by simp)) (by rw [cellVal_revealMore hrm]; exact hcell))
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
    simp only [accessed, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    subst hbe
    obtain ⟨blk, hbk, hok⟩ := cellAt_of_cellVal hcell
    rw [hbk] at hb₁; cases hb₁
    exact not_volTouch (by simpa using namedObj_var hdv) hok.2.2.2.2.2.2.1 hvt
  | nullptrAccess hn =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [NullptrRedex] at hn
  | bitField _ hbf => cases hbf; cases hl
  | volBitField hba => rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [bfAccessed] at hba
  | volAgg hacc _ _ htc =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩
    · simp [accessed] at hacc
    simp only [accessed, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    simp [Ast.Expr.ty, htk'] at htc
  | volVa hva => simp [vaAccessed] at hva


/-- **The steps of the node**: the store, made or deferred. -/
theorem Inc.red_node (h : Inc X m lhs inc k ct b n s al x r kl) {pre fe : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE X m lhs kk) {r' : RExpr} {m' : Mem} (hred : Red X (.op (.incDec pre inc lhs k ct fe) ty [kk]) m r' m') :
    (∃ fp, r' = .val (.int (incVal X.L.target pre kl x r)) fp ∧ m' = storeMem m b n (convInt X.L.target kl r)) ∨
      (∃ fp, r' = .pend (incPend b n (convInt X.L.target kl r)) (.val (.int (incVal X.L.target pre kl x r)) fp) ∧
        m' = m) := by
  have hcell := cellAt_of_cellVal h.cell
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
      refine .inr ⟨fp₀, ?_, ?_⟩
      · obtain ⟨blk, hb, hok⟩ := hcell
        simp only [incTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        simp [storeMem, hb, Mem.update] at hb₂
        subst hb₂
        have hlen : ((bytesOfInt n (convInt X.L.target kl r)).map VerifiedCC.C.AByte.int).length = n := by
          simp [bytesOfInt]
        have := getBytes_setBytes blk ((bytesOfInt n (convInt X.L.target kl r)).map VerifiedCC.C.AByte.int)
        rw [hlen] at this
        simp [incPend, this, rmwNode]
      · obtain ⟨blk, hb, hok⟩ := hcell
        simp only [incTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        have hb₂' := hb₂
        simp [storeMem, hb, Mem.update] at hb₂'
        subst hb₂'
        exact storeMem_revert hb
    | pendLift _ hk => exact absurd (getElem_singleton_pend hk) (fun he => by subst he; exact hl.not_pend)
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .op _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

end

section
variable {L : Linked} {a : Act} {m : Mem} {lhs : Ast.Expr} {inc : Bool} {k : ArithKind} {ct : QualType} {b n : Nat}
  {s : Bool} {al : Nat} {x r : Int} {kl : IntKind}

theorem Inc.inert_node (h : Inc ⟨L, a⟩ m lhs inc k ct b n s al x r kl) {pre fe : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kk) : Inert L a m (.op (.incDec pre inc lhs k ct fe) ty [kk]) := by
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨ik, htk', hkb, htv⟩ := intTy_ty hit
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
    slice := fun hs => h.red_exists hl (hs.1 _ (by simp)) h.cell }

theorem Inc.inert_pend (h : Inc ⟨L, a⟩ m lhs inc k ct b n s al x r kl) {w : Int} {e : RExpr} :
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

theorem Inc.red_pend (h : Inc ⟨L, a⟩ m lhs inc k ct b n s al x r kl) {w : Int} {e r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.pend (incPend b n w) e) m r' m') : r' = e ∧ m' = storeMem m b n w := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', hok⟩ := cellAt_of_cellVal h.cell
    simp only [incPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [storeMem, hb', incPend]⟩

theorem not_exprConflict_single {nd : ExprNode} {ty : QualType} {lhs : Ast.Expr} {kk : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kk) : ¬ ExprConflict (.op nd ty [kk]) := by
  rintro ⟨n', ty', kids, r', e', hp, hc⟩
  rcases plug_single hp with ⟨he, -⟩ | ⟨kk', hp', -⟩
  · cases he
    obtain ⟨i, j, ki, kj, hij, hi, hj, -⟩ := hc.of_unseq
    match i, j, hi, hj with
    | 0, 0, _, _ => exact hij rfl
  · exact hl.not_exprConflict ⟨n', ty', kids, _, _, hp', hc⟩

/-- **The steps of the evaluation.** -/
theorem step_IS {E : EnvSpec} {log : List Event} (ha : Inc ⟨L, a⟩ m lhs inc k ct b n s al x r kl) {pre fe : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {e : RExpr} {m' : Mem}
    (h : IS ⟨L, a⟩ m pre inc lhs k ct fe ty cat loc b n (incVal L.target pre kl x r) (convInt L.target kl r) e m')
    (hd : e.done = none) {c : ExprCont} {kc : Cont} {stk : List Frame} (hc : NotAsm c) {l : Option Event}
    {st : State} (hs : Step L E log (.expr e c kc a stk m') l st) :
    l = none ∧ ∃ e' m'', st = .expr e' c kc a stk m'' ∧
      IS ⟨L, a⟩ m pre inc lhs k ct fe ty cat loc b n (incVal L.target pre kl x r) (convInt L.target kl r) e' m'' ∧
      incW lhs e' < incW lhs e := by
  cases h with
  | src =>
    have hin : Inert L a m (.src (.mk (.incDec pre inc lhs k ct fe) ty cat loc)) := inert_src (by intros; simp)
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
    have hpos : ∀ r₀ x r', Plug (.op (.incDec pre inc lhs k ct fe) ty [kk]) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
      · exact ha.inert_node hl
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
    have hposr : ∀ r₀ x r', PlugRet (.op (.incDec pre inc lhs k ct fe) ty [kk]) r₀ x r' → Inert L a m r₀ := by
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
    have hpos : ∀ r₀ x₀ r', Plug (.pend (incPend b n (convInt L.target kl r))
        (.val (.int (incVal L.target pre kl x r)) fp)) r₀ x₀ r' → Inert L a m r₀ := by
      intro r₀ x₀ r' hp
      cases hp with
      | here => exact ha.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x₀ r', PlugRet (.pend (incPend b n (convInt L.target kl r))
        (.val (.int (incVal L.target pre kl x r)) fp)) r₀ x₀ r' → Inert L a m r₀ := by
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

theorem step_IS_exists {E : EnvSpec} {log : List Event} (ha : Inc ⟨L, a⟩ m lhs inc k ct b n s al x r kl)
    {pre fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {e : RExpr} {m' : Mem} {v w : Int}
    (h : IS ⟨L, a⟩ m pre inc lhs k ct fe ty cat loc b n v w e m') (hd : e.done = none) {c : ExprCont} {kc : Cont}
    {stk : List Frame} : ∃ st, Step L E log (.expr e c kc a stk m') none st := by
  cases h with
  | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
  | @node kk hl =>
    have hnc := not_exprConflict_single (nd := .incDec pre inc lhs k ct fe) (ty := ty) hl
    cases hdl : kk.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
      exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
    | some _ =>
      obtain ⟨r', m'', hred⟩ := ha.red_exists (pre := pre) (fe := fe) (ty := ty) hl (by simp [hdl]) ha.cell
      exact step_of_red hnc rfl .here hred
  | pend =>
    obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal ha.cell
    exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [incPend] using hb) hok.2.1)
  | done => simp [RExpr.done] at hd

/-- **`++`/`--` evaluates silently** to its value (`incVal`: the new
value for a prefix operator, the old for a postfix one), with the new
value stored. -/
theorem exec_incDec {E : EnvSpec} {log : List Event} (ha : Inc ⟨L, a⟩ m lhs inc k ct b n s al x r kl) {pre fe : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {c : ExprCont} {kc : Cont} {stk : List Frame} (hc : NotAsm c) :
    Exec L E log (fun st => ∃ fp, st = .expr (.val (.int (incVal L.target pre kl x r)) fp) c kc a stk
        (storeMem m b n (convInt L.target kl r)))
      (.expr (.src (.mk (.incDec pre inc lhs k ct fe) ty cat loc)) c kc a stk m) := by
  suffices key : ∀ e m', IS ⟨L, a⟩ m pre inc lhs k ct fe ty cat loc b n (incVal L.target pre kl x r)
      (convInt L.target kl r) e m' →
      Exec L E log (fun st => ∃ fp, st = .expr (.val (.int (incVal L.target pre kl x r)) fp) c kc a stk
        (storeMem m b n (convInt L.target kl r))) (.expr e c kc a stk m') from key _ _ .src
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
      refine .step (step_IS_exists ha h hd) (fun l st hs => (step_IS ha h hd hc hs).1) ?_
      intro st hs
      obtain ⟨-, e', m'', rfl, h', hw'⟩ := step_IS ha h hd hc hs
      exact ih _ (hw ▸ hw') e' rfl m'' h'

end

end VerifiedCC.Logic
