/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Stmt

/-!
# Assignment to an integer variable

`x = e`, for a non-volatile integer variable `x` (a frontend type
`.int k` other than `_Bool`, `intTy`; not an enumerated type) whose object is a cell
(`CellAt`) and a pure expression `e` (`pureVal`): it evaluates silently
to the value `v` of `e`, and stores `v` in the cell (`storeMem`), which
then reads back as `wrapInt s n v` (`cellVal_storeMem'`): `v` itself
when it is representable in the cell, as it is for a frontend
assignment, whose right operand has been converted to the variable's
type (C17 6.5.16.1p2) (`exec_assign`). On the
way it passes through the forms of `AS`: the source, the node with its
operands partly evaluated (`PE`), and, if the store is deferred
(`Red.defer`), the pending store over the value. The store is made
directly or by `Red.pendFire`; either way the memory is `storeMem`.
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- The assignment `lhs = rhs` stores the integer `v` into cell `b`,
read with chunk `.int n s` and alignment `al`. -/
structure Asg (X : Ctx) (m : Mem) (lhs rhs : Ast.Expr) (b n : Nat) (s : Bool) (al : Nat) (v : Int) : Prop where
  var : ∃ r t l, lhs = .mk (.var r) t .lvalue l ∧ refBlock X r = some b ∧ intTy t = true ∧ declVol X r = false ∧
    accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al)
  cell : CellAt m b n al
  val : pureVal X m rhs = some v

/-- The write of the assignment. -/
def asgTouch (lhs : Ast.Expr) (b n : Nat) (s : Bool) : Touch :=
  ⟨true, b, 0, n, false, false, lvRepr lhs, touchKind (.int n s) lhs⟩

/-- The pending store of the assignment (`Red.defer`). -/
def asgPend (b n : Nat) (v : Int) : PendStore :=
  ⟨b, 0, (bytesOfInt n v).map VerifiedCC.C.AByte.int, false⟩

/-- The forms of an assignment's evaluation. -/
inductive AS (X : Ctx) (m : Mem) (lhs rhs : Ast.Expr) (ty : QualType) (cat : ValueCat) (loc : SrcPos)
    (b n : Nat) (v : Int) : RExpr → Mem → Prop
  | src : AS X m lhs rhs ty cat loc b n v (.src (.mk (.assign lhs rhs) ty cat loc)) m
  | node {kl kr} : PE X m lhs kl → PE X m rhs kr → AS X m lhs rhs ty cat loc b n v (.op (.assign lhs rhs) ty [kl, kr]) m
  | pend {fp} : AS X m lhs rhs ty cat loc b n v (.pend (asgPend b n v) (.val (.int v) fp)) m
  | done {fp} : AS X m lhs rhs ty cat loc b n v (.val (.int v) fp) (storeMem m b n v)

/-- The work left in an assignment's evaluation. -/
def asgW (lhs rhs : Ast.Expr) : RExpr → Nat
  | .src _ => ew lhs + ew rhs + 3
  | .op _ _ kids => Wl kids + 2
  | .pend _ _ => 1
  | _ => 0

section
variable {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {b n : Nat} {s : Bool} {al : Nat} {v : Int}

theorem Asg.lhs_PE_done (h : Asg X m lhs rhs b n s al v) {kl : RExpr} (hk : PE X m lhs kl) (hd : kl.done.isSome) :
    kl = .loc (.blk b 0 .whole) [] := by
  obtain ⟨r, t, l, rfl, hb, -⟩ := h.var
  obtain ⟨b', hb', rfl⟩ := hk.var_done hd
  rw [hb] at hb'; cases hb'; rfl

/-- The steps of the node with its operands evaluated that make a
value: the store. -/
theorem Asg.red_val (h : Asg X m lhs rhs b n s al v) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : PE X m rhs kr) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m (.val v' fp') m') :
    v' = .int v ∧ m' = storeMem m b n v ∧ fp'.getLast? = some (asgTouch lhs b n s) ∧ Reads fp'.dropLast := by
  have hcell := h.cell
  have hv := h.val
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h.var
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hit
  cases hred
  all_goals first
    | (simp [Ast.Expr.ty, htv] at *; done)
    | (simp [Ast.Expr.ty, htk] at *; done)
    | (cases hl; done)
    | skip
  have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) (Expr.mk _ t _ _).ty = some _›
  have hst := ‹m.Store _ _ _ _ _ _ _›
  simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at hacc
  obtain ⟨rfl, rfl⟩ := hacc
  obtain ⟨b'', hb'', hkl⟩ := hl.var_done (by simp [RExpr.done])
  rw [hb] at hb''; cases hb''; cases hkl
  obtain ⟨x, f₂, hx, hf, hkr⟩ := hr.done_val (by simp [RExpr.done]) (by simp [hv])
  cases hkr
  rw [hv] at hx; cases hx
  obtain ⟨rfl, rfl, rfl⟩ := store_cell_inv hcell hst
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [asgTouch, Chunk.size, MemberRepr, memberPath, touchKindAt, rootedLv]
  · simpa using hf

/-- **The steps of the node**: the store, made or deferred. -/
theorem Asg.red_node (h : Asg X m lhs rhs b n s al v) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : PE X m rhs kr) {r' : RExpr} {m' : Mem} (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m r' m') :
    (∃ fp, r' = .val (.int v) fp ∧ m' = storeMem m b n v) ∨
      (∃ fp, r' = .pend (asgPend b n v) (.val (.int v) fp) ∧ m' = m) := by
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
      refine .inr ⟨fp₀, ?_, ?_⟩
      · obtain ⟨blk, hb, hok⟩ := h.cell
        simp only [asgTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        simp [storeMem, hb, Mem.update] at hb₂
        subst hb₂
        have hlen : ((bytesOfInt n v).map VerifiedCC.C.AByte.int).length = n := by simp [bytesOfInt]
        have := getBytes_setBytes blk ((bytesOfInt n v).map VerifiedCC.C.AByte.int)
        rw [hlen] at this
        simp [asgPend, this, rmwNode]
      · obtain ⟨blk, hb, hok⟩ := h.cell
        simp only [asgTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        have hb₂' := hb₂
        simp [storeMem, hb, Mem.update] at hb₂'
        subst hb₂'
        exact storeMem_revert hb
    | pendLift _ hk => exact absurd hk (fun hk => getElem_pair_pend hl hr hk)
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .op _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- The node with its operands evaluated has a step, in any memory where
the cell is one. -/
theorem Asg.red_exists (h : Asg X m lhs rhs b n s al v) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : PE X m rhs kr) (hdl : kl.done.isSome) (hdr : kr.done.isSome) {m₁ : Mem} (hc : CellAt m₁ b n al) :
    ∃ r' m', Red X (.op (.assign lhs rhs) ty [kl, kr]) m₁ r' m' := by
  have hv := h.val
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h.var
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hit
  obtain ⟨b', hb', rfl⟩ := hl.var_done hdl
  rw [hb] at hb'; cases hb'
  obtain ⟨x, f₂, hx, hf, rfl⟩ := hr.done_val hdr (by simp [hv])
  exact ⟨_, _, .assign (by simpa [Ast.Expr.ty] using htv) (by simpa [Ast.Expr.ty] using ha)
    (noConflict_reads (by simp [reads_nil, hf])) (store_cell hc x) (not_writeClash_reads (by simpa using hf) _)⟩

/-- **The node is not undefined.** -/
theorem Asg.not_redUB (h : Asg X m lhs rhs b n s al v) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : PE X m rhs kr) : ¬ RedUB X (.op (.assign lhs rhs) ty [kl, kr]) m := by
  have hcell := h.cell
  have hv := h.val
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h.var
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hit
  intro hu
  cases hu with
  | placed hrm hs hn =>
    exact hn (h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp)) (cellAt_revealMore hrm hcell))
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
    obtain ⟨blk, hbk, hok⟩ := hcell
    rw [hbk] at hb₁; cases hb₁
    exact not_volTouch (by simpa using namedObj_var hdv) hok.2.2.2.2.2.2.1 hvt
  | volCplxStore hvol => simp [Ast.Expr.ty, htv] at hvol
  | nullptrAccess hn =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [NullptrRedex, Ast.Expr.ty, htk] at hn
  | bitField _ hbf => cases hbf; cases hl
  | volBitField hba => rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [bfAccessed] at hba
  | volAgg hacc _ _ htc =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩
    · simp [accessed] at hacc
    cases kr <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    simp [Ast.Expr.ty, htk] at htc
  | earlyRead hl' => simp [compoundLhs] at hl'
  | earlyVolObj hl' => simp [compoundLhs] at hl'
  | volVa hva => simp [vaAccessed] at hva

end

theorem plug_pair {nd : ExprNode} {ty : QualType} {kl kr r₀ x r' : RExpr} (h : Plug (.op nd ty [kl, kr]) r₀ x r') :
    (r₀ = .op nd ty [kl, kr] ∧ r' = x) ∨ (∃ kl', Plug kl r₀ x kl' ∧ r' = .op nd ty [kl', kr]) ∨
      (∃ kr', Plug kr r₀ x kr' ∧ r' = .op nd ty [kl, kr']) := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | kid hk hp =>
    rename_i i _ _
    match i, hk with
    | 0, hk => simp at hk; subst hk; exact .inr (.inl ⟨_, hp, rfl⟩)
    | 1, hk => simp at hk; subst hk; exact .inr (.inr ⟨_, hp, rfl⟩)

theorem plugRet_pair {nd : ExprNode} {ty : QualType} {kl kr r₀ x r' : RExpr}
    (h : PlugRet (.op nd ty [kl, kr]) r₀ x r') :
    r₀ = .op nd ty [kl, kr] ∨ (∃ kl', PlugRet kl r₀ x kl') ∨ (∃ kr', PlugRet kr r₀ x kr') := by
  cases h with
  | here => exact .inl rfl
  | kid hk hp =>
    rename_i i _ _
    match i, hk with
    | 0, hk => simp at hk; subst hk; exact .inr (.inl ⟨_, hp⟩)
    | 1, hk => simp at hk; subst hk; exact .inr (.inr ⟨_, hp⟩)

section
variable {L : Linked} {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {b n : Nat} {s : Bool} {al : Nat} {v : Int}

theorem Asg.inert_node (h : Asg ⟨L, a⟩ m lhs rhs b n s al v) {ty : QualType} {kl kr : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) (hr : PE ⟨L, a⟩ m rhs kr) : Inert L a m (.op (.assign lhs rhs) ty [kl, kr]) := by
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h.var
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hit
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
      simp [AggNodeIn, Ast.Expr.ty, htk] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := h.not_redUB hl hr
    slice := fun hs => h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp)) h.cell }

theorem Asg.red_pend (h : Asg ⟨L, a⟩ m lhs rhs b n s al v) {fp : Footprint} {r' : RExpr} {m' : Mem} {m₀ : Mem}
    (hc : CellAt m₀ b n al) (hm : m₀ = m)
    (hred : Red ⟨L, a⟩ (.pend (asgPend b n v) (.val (.int v) fp)) m₀ r' m') :
    r' = .val (.int v) fp ∧ m' = storeMem m b n v := by
  subst hm
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', hok⟩ := hc
    simp only [asgPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [storeMem, hb', asgPend]⟩

theorem Asg.inert_pend (h : Asg ⟨L, a⟩ m lhs rhs b n s al v) {fp : Footprint} :
    Inert L a m (.pend (asgPend b n v) (.val (.int v) fp)) := by
  have hfire : ∀ m₁, CellAt m₁ b n al → ∃ r' m', Red ⟨L, a⟩ (.pend (asgPend b n v) (.val (.int v) fp)) m₁ r' m' := by
    intro m₁ hc
    obtain ⟨blk, hb, hok⟩ := hc
    exact ⟨_, _, .pendFire (by simpa [asgPend] using hb) hok.2.1⟩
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
      | placed hrm _ hn => exact hn (hfire _ (cellAt_revealMore hrm h.cell))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ h.cell }

theorem not_exprConflict_node {lhs rhs : Ast.Expr} {ty : QualType} {kl kr : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) (hr : PE ⟨L, a⟩ m rhs kr) : ¬ ExprConflict (.op (.assign lhs rhs) ty [kl, kr]) := by
  rintro ⟨n', ty', kids, r', e', hp, hc⟩
  rcases plug_pair hp with ⟨he, -⟩ | ⟨kl', hp', -⟩ | ⟨kr', hp', -⟩
  · cases he
    obtain ⟨i, j, ki, kj, -, hi, hj, hcf⟩ := hc.of_unseq
    have hall : ∀ k ∈ [kl, kr], Reads k.touched := by
      intro k hk; simp at hk; rcases hk with rfl | rfl
      · exact hl.reads
      · exact hr.reads
    exact conflict_reads (hall _ (List.mem_of_getElem? hi)) (hall _ (List.mem_of_getElem? hj)) hcf
  · exact hl.not_exprConflict ⟨n', ty', kids, _, _, hp', hc⟩
  · exact hr.not_exprConflict ⟨n', ty', kids, _, _, hp', hc⟩

theorem not_exprConflict_pend {st : PendStore} {w : Val} {fp : Footprint} : ¬ ExprConflict (.pend st (.val w fp)) := by
  rintro ⟨n', ty', kids, r', e', hp, -⟩
  cases hp with
  | pend hp' => cases (plug_val hp').1

/-- **The steps of an assignment's evaluation.** -/
theorem step_AS {E : EnvSpec} {log : List Event} (ha : Asg ⟨L, a⟩ m lhs rhs b n s al v) {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {r : RExpr} {m' : Mem} (h : AS ⟨L, a⟩ m lhs rhs ty cat loc b n v r m')
    (hd : r.done = none) {c : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm c) {l : Option Event}
    {st : State} (hs : Step L E log (.expr r c k a stk m') l st) :
    l = none ∧ ∃ r' m'', st = .expr r' c k a stk m'' ∧ AS ⟨L, a⟩ m lhs rhs ty cat loc b n v r' m'' ∧
      asgW lhs rhs r' < asgW lhs rhs r := by
  cases h with
  | src =>
    have hin : Inert L a m (.src (.mk (.assign lhs rhs) ty cat loc)) := inert_src (by intros; simp)
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plug_src hp; exact hin)
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plugRet_src hp; exact hin)
      not_exprConflict_src hd hc hs
    obtain ⟨rfl, rfl⟩ := plug_src hp
    refine ⟨rfl, _, _, rfl, ?_⟩
    have hl : Good ⟨L, a⟩ m lhs := by
      obtain ⟨r, t, l, rfl, hb, -⟩ := ha.var
      exact .inr (.inl ⟨r, t, l, rfl, by simp [hb]⟩)
    have hr : Good ⟨L, a⟩ m rhs := .inl (by simp [ha.val])
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node (.src hl) (.src hr), by simp [asgW, Wl, W]⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node kl kr hl hr =>
    have hpos : ∀ r₀ x r', Plug (.op (.assign lhs rhs) ty [kl, kr]) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact ha.inert_node hl hr
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hr; exact he₀.inert
    have hposr : ∀ r₀ x r', PlugRet (.op (.assign lhs rhs) ty [kl, kr]) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact ha.inert_node hl hr
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hr; exact he₀.inert
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert hpos hposr (not_exprConflict_node hl hr) hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
    · rcases ha.red_node hl hr hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
      · exact ⟨.done, by simp [asgW]⟩
      · exact ⟨.pend, by simp [asgW]⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hl
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨.node (back hx) hr, by simp [asgW, Wl]; omega⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hr
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨.node hl (back hx), by simp [asgW, Wl]; omega⟩
  | @pend fp =>
    have hpos : ∀ r₀ x r', Plug (.pend (asgPend b n v) (.val (.int v) fp)) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      cases hp with
      | here => exact ha.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x r', PlugRet (.pend (asgPend b n v) (.val (.int v) fp)) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      cases hp with
      | here => exact ha.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert hpos hposr not_exprConflict_pend hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := ha.red_pend ha.cell rfl hred
      exact ⟨.done, by simp [asgW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => simp [RExpr.done] at hd

theorem step_of_red {E : EnvSpec} {log : List Event} {r r₀ x r' : RExpr} {c : ExprCont} {k : Cont}
    {stk : List Frame} {m' : Mem} (hnc : ¬ ExprConflict r) (hb : r₀.isBuiltin = false) (hp : Plug r r₀ x r')
    (hr : Red ⟨L, a⟩ r₀ m x m') : ∃ st, Step L E log (.expr r c k a stk m) none st :=
  ⟨_, .exprStep (e' := r') hnc (by unfold PlugRed; simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact hp) hr⟩

theorem step_AS_exists {E : EnvSpec} {log : List Event} (ha : Asg ⟨L, a⟩ m lhs rhs b n s al v) {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {r : RExpr} {m' : Mem} (h : AS ⟨L, a⟩ m lhs rhs ty cat loc b n v r m')
    (hd : r.done = none) {c : ExprCont} {k : Cont} {stk : List Frame} :
    ∃ st, Step L E log (.expr r c k a stk m') none st := by
  cases h with
  | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
  | @node kl kr hl hr =>
    have hnc := not_exprConflict_node (ty := ty) hl hr
    cases hdl : kl.done with
    | none =>
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
      exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
    | some _ =>
      cases hdr : kr.done with
      | none =>
        obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hr hdr
        exact step_of_red hnc he₀.not_builtin (.kid (i := 1) rfl hp) hred
      | some _ =>
        obtain ⟨r', m'', hred⟩ := ha.red_exists (ty := ty) hl hr (by simp [hdl]) (by simp [hdr]) ha.cell
        exact step_of_red hnc rfl .here hred
  | pend =>
    obtain ⟨blk, hb, hok⟩ := ha.cell
    exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [asgPend] using hb) hok.2.1)
  | done => simp [RExpr.done] at hd

/-- **An assignment evaluates silently to the value it stores**
(`storeMem m b n v`; the cell reads back `wrapInt s n v`, which is `v`
when `v` is representable, module documentation). -/
theorem exec_assign {E : EnvSpec} {log : List Event} (ha : Asg ⟨L, a⟩ m lhs rhs b n s al v) {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {c : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm c) :
    Exec L E log (fun st => ∃ fp, st = .expr (.val (.int v) fp) c k a stk (storeMem m b n v))
      (.expr (.src (.mk (.assign lhs rhs) ty cat loc)) c k a stk m) := by
  suffices key : ∀ r m', AS ⟨L, a⟩ m lhs rhs ty cat loc b n v r m' →
      Exec L E log (fun st => ∃ fp, st = .expr (.val (.int v) fp) c k a stk (storeMem m b n v))
        (.expr r c k a stk m') from key _ _ .src
  intro r
  induction hw : asgW lhs rhs r using Nat.strongRecOn generalizing r with
  | ind w ih =>
    intro m' h
    cases hd : r.done with
    | some _ =>
      cases h with
      | done => exact .done ⟨_, rfl⟩
      | _ => simp [RExpr.done] at hd
    | none =>
      refine .step (step_AS_exists ha h hd) (fun l st hs => (step_AS ha h hd hc hs).1) ?_
      intro st hs
      obtain ⟨-, r', m'', rfl, h', hw'⟩ := step_AS ha h hd hc hs
      exact ih _ (hw ▸ hw') r' rfl m'' h'

end

end VerifiedCC.Logic