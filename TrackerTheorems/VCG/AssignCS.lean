/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachEngines

/-!
# Assignment of an integer expression with conditionals to a variable

`x = e`, for a non-volatile variable `x` of a frontend integer type
`.int k` other than `_Bool` (`intTy`: not an enumerated type) whose object
is a cell (`CellAt`), as in `VerifiedCCLogic/Assign.lean`, and a right
operand `e` of `CS` (`CondEval.lean`): pure parts (unary arithmetic only
inside them), conditionals `c ? t : e'` with a pure condition, and binary
integer arithmetic over them, of value `v`, as
nauty's `save = (allsamelevel > eqlev_canon ? allsamelevel-1 : eqlev_canon);`
(nauty.c:1051). `pureVal` has no conditional, so `Assign.lean` does not
take these. The value computation of the right operand is sequenced
before the store (C17 6.5.16p3) and is silent with the memory unchanged
(`CS.step`), so the assignment evaluates silently to `v`, stored in the
cell (`reach_assignCS`, `reach_assignCSStmt`). On the way it passes
through the forms of `ACS`: the source, the node with the left operand
partly evaluated (`PE`) and the right a partly evaluated `CS`, the
pending store over the value if the store is deferred (`Red.defer`), and
the value.

`v` is the value of the right operand as the frontend gives it, any
conversion to the variable's type included; a conversion around a
conditional (`unsigned char x; x = c ? 256 : 1;`) is not a form of `CS`,
so such an assignment is not taken. The store writes `bytesOfInt n v`,
and the cell reads back `wrapInt s n v`.

`reach_vcg_assignCS` is the statement over the frame (`FrB`), for an
integer slot, `@[c_stmt]`: `c_vcg` builds its `CS` premise with the
`@[c_val]` rules `CS.cond'`, `CS.condT`, `CS.condF` and `CS.asrc`, and the
`@[c_val_low]` fallback `CS.pure`; `c_vcg` tries these rules, and closes
the premise only when their side goals close. `CS.cond'` asks a value of
both arms; when the arm not selected has none, `CS.cond'` fails or leaves
side goals, and `CS.condT` or `CS.condF` (the selected arm alone) is
taken instead if its premises close: the condition's value proved
nonzero (or zero) and a value for the selected arm. A guard decided only
by a hypothesis (`y > 0` for a symbolic `y`) is not normalised by
`c_side`, so there neither closes.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- The assignment `lhs = rhs` stores the integer `v`, the value of the
expression `rhs` of `CS`, into cell `b`, read with chunk `.int n s` and
alignment `al`: the bytes `bytesOfInt n v`, which read back as
`wrapInt s n v`. -/
structure AsgCS (X : Ctx) (m : Mem) (lhs rhs : Ast.Expr) (b n : Nat) (s : Bool) (al : Nat) (v : Int) : Prop where
  var : ∃ r t l, lhs = .mk (.var r) t .lvalue l ∧ refBlock X r = some b ∧ intTy t = true ∧ declVol X r = false ∧
    accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al)
  cell : CellAt m b n al
  val : CS X m v (.src rhs)

/-- The forms of the evaluation of an assignment of an expression of
`CS`. -/
inductive ACS (X : Ctx) (m : Mem) (lhs rhs : Ast.Expr) (ty : QualType) (cat : ValueCat) (loc : SrcPos)
    (b n : Nat) (v : Int) : RExpr → Mem → Prop
  | src : ACS X m lhs rhs ty cat loc b n v (.src (.mk (.assign lhs rhs) ty cat loc)) m
  | node {kl kr} : PE X m lhs kl → CS X m v kr → ACS X m lhs rhs ty cat loc b n v (.op (.assign lhs rhs) ty [kl, kr]) m
  | pend {fp} : ACS X m lhs rhs ty cat loc b n v (.pend (asgPend b n v) (.val (.int v) fp)) m
  | done {fp} : ACS X m lhs rhs ty cat loc b n v (.val (.int v) fp) (storeMem m b n v)

/-- The work left in the evaluation of an assignment of an expression of
`CS`. -/
def acsW (lhs rhs : Ast.Expr) : RExpr → Nat
  | .src _ => μ (.src lhs) + μ (.src rhs) + 3
  | .op _ _ kids => μl kids + 2
  | .pend _ _ => 1
  | _ => 0

section
variable {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {b n : Nat} {s : Bool} {al : Nat} {v : Int}

theorem getElem_pair_pendCS {a : Ast.Expr} {ka kc r : RExpr} {i : Nat} {st : PendStore}
    (ha : PE X m a ka) (hc : CS X m v kc) (h : [ka, kc][i]? = some (.pend st r)) : False := by
  match i, h with
  | 0, h => simp at h; subst h; exact ha.not_pend
  | 1, h => simp at h; subst h; exact hc.not_pend _ _ rfl

/-- The steps of the node with its operands evaluated that make a
value: the store. -/
theorem AsgCS.red_val (h : AsgCS X m lhs rhs b n s al v) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : CS X m v kr) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m (.val v' fp') m') :
    v' = .int v ∧ m' = storeMem m b n v ∧ fp'.getLast? = some (asgTouch lhs b n s) ∧ Reads fp'.dropLast := by
  have hcell := h.cell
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
  obtain ⟨hkr, hf⟩ := hr.done rfl
  cases hkr
  obtain ⟨rfl, rfl, rfl⟩ := store_cell_inv hcell hst
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [asgTouch, Chunk.size, MemberRepr, memberPath, touchKindAt, rootedLv]
  · simpa using hf

/-- **The steps of the node**: the store, made or deferred. -/
theorem AsgCS.red_node (h : AsgCS X m lhs rhs b n s al v) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : CS X m v kr) {r' : RExpr} {m' : Mem} (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m r' m') :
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
    | pendLift _ hk => exact absurd hk (fun hk => getElem_pair_pendCS hl hr hk)
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .op _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- The node with its operands evaluated has a step, in any memory where
the cell is one. -/
theorem AsgCS.red_exists (h : AsgCS X m lhs rhs b n s al v) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : CS X m v kr) (hdl : kl.done.isSome) (hdr : kr.done.isSome) {m₁ : Mem} (hc : CellAt m₁ b n al) :
    ∃ r' m', Red X (.op (.assign lhs rhs) ty [kl, kr]) m₁ r' m' := by
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h.var
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hit
  obtain ⟨b', hb', rfl⟩ := hl.var_done hdl
  rw [hb] at hb'; cases hb'
  obtain ⟨f₂, hf₂⟩ := Option.isSome_iff_exists.mp hdr
  obtain ⟨rfl, hf⟩ := hr.done hf₂
  exact ⟨_, _, .assign (by simpa [Ast.Expr.ty] using htv) (by simpa [Ast.Expr.ty] using ha)
    (noConflict_reads (by simp [reads_nil, hf])) (store_cell hc v) (not_writeClash_reads (by simpa using hf) _)⟩

/-- **The node is not undefined.** -/
theorem AsgCS.not_redUB (h : AsgCS X m lhs rhs b n s al v) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : CS X m v kr) : ¬ RedUB X (.op (.assign lhs rhs) ty [kl, kr]) m := by
  have hcell := h.cell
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

section
variable {L : Linked} {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {b n : Nat} {s : Bool} {al : Nat} {v : Int}

theorem AsgCS.inert_node (h : AsgCS ⟨L, a⟩ m lhs rhs b n s al v) {ty : QualType} {kl kr : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) (hr : CS ⟨L, a⟩ m v kr) : Inert L a m (.op (.assign lhs rhs) ty [kl, kr]) := by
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

/-- The pending store is inert: `Asg.inert_pend`'s proof, which uses only
the cell. -/
theorem AsgCS.inert_pend (h : AsgCS ⟨L, a⟩ m lhs rhs b n s al v) {fp : Footprint} :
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

theorem AsgCS.red_pend (h : AsgCS ⟨L, a⟩ m lhs rhs b n s al v) {fp : Footprint} {r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.pend (asgPend b n v) (.val (.int v) fp)) m r' m') :
    r' = .val (.int v) fp ∧ m' = storeMem m b n v := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', hok⟩ := h.cell
    simp only [asgPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [storeMem, hb', asgPend]⟩

theorem not_exprConflict_nodeCS {lhs rhs : Ast.Expr} {ty : QualType} {kl kr : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) (hr : CS ⟨L, a⟩ m v kr) : ¬ ExprConflict (.op (.assign lhs rhs) ty [kl, kr]) :=
  not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hl.reads hr.reads)

/-- **The steps of the evaluation of an assignment of an expression of
`CS`.** -/
theorem step_ACS {E : EnvSpec} {log : List Event} (ha : AsgCS ⟨L, a⟩ m lhs rhs b n s al v) {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {r : RExpr} {m' : Mem} (h : ACS ⟨L, a⟩ m lhs rhs ty cat loc b n v r m')
    (hd : r.done = none) {c : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm c) {l : Option Event}
    {st : State} (hs : Step L E log (.expr r c k a stk m') l st) :
    l = none ∧ ∃ r' m'', st = .expr r' c k a stk m'' ∧ ACS ⟨L, a⟩ m lhs rhs ty cat loc b n v r' m'' ∧
      acsW lhs rhs r' < acsW lhs rhs r := by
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
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node (.src hl) ha.val, by simp [acsW, μl]⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node kl kr hl hr =>
    have hpos : ∀ r₀ x r', Plug (.op (.assign lhs rhs) ty [kl, kr]) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact ha.inert_node hl hr
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
      · exact hr.inert _ _ _ hp'
    have hposr : ∀ r₀ x r', PlugRet (.op (.assign lhs rhs) ty [kl, kr]) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact ha.inert_node hl hr
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
      · exact hr.inertRet _ _ _ hp'
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert hpos hposr (not_exprConflict_nodeCS hl hr) hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
    · rcases ha.red_node hl hr hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
      · exact ⟨.done, by simp [acsW]⟩
      · exact ⟨.pend, by simp [acsW]⟩
    · obtain ⟨rfl, hl', hlt⟩ := pe_plug_red hl hp' hred
      exact ⟨.node hl' hr, by simp only [acsW, μl]; omega⟩
    · obtain ⟨rfl, hr', hlt⟩ := hr.step hp' hred
      exact ⟨.node hl hr', by simp only [acsW, μl]; omega⟩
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
      obtain ⟨rfl, rfl⟩ := ha.red_pend hred
      exact ⟨.done, by simp [acsW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => simp [RExpr.done] at hd

theorem step_ACS_exists {E : EnvSpec} {log : List Event} (ha : AsgCS ⟨L, a⟩ m lhs rhs b n s al v) {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {r : RExpr} {m' : Mem} (h : ACS ⟨L, a⟩ m lhs rhs ty cat loc b n v r m')
    (hd : r.done = none) {c : ExprCont} {k : Cont} {stk : List Frame} :
    ∃ st, Step L E log (.expr r c k a stk m') none st := by
  cases h with
  | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
  | @node kl kr hl hr =>
    have hnc := not_exprConflict_nodeCS (ty := ty) (rhs := rhs) hl hr
    cases hdl : kl.done with
    | none =>
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
      exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
    | some _ =>
      cases hdr : kr.done with
      | none =>
        obtain ⟨r₀, x, r', hp, hb, hred⟩ := hr.progress hdr
        exact step_of_red hnc hb (.kid (i := 1) rfl hp) hred
      | some _ =>
        obtain ⟨r', m'', hred⟩ := ha.red_exists (ty := ty) hl hr (by simp [hdl]) (by simp [hdr]) ha.cell
        exact step_of_red hnc rfl .here hred
  | pend =>
    obtain ⟨blk, hb, hok⟩ := ha.cell
    exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [asgPend] using hb) hok.2.1)
  | done => simp [RExpr.done] at hd

end

/-! ### The selected arm alone (`c_val`) -/

section
variable {X : Ctx} {m : Mem}

/-- **`c ? t : e` with `c` true**: the value of `t`, nothing asked of `e`
(C17 6.5.15p4: only the selected operand is evaluated). Tagged `@[c_val]`
after `CS.cond'`, which asks a value of both arms: when `e` has none
(`y - 1` at `y = INT_MIN`, or a read with no value), `CS.cond'` fails or
leaves a side goal and this complete match wins (`c_val`'s fallback). -/
theorem CS.condT {c t e : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {x z : Int}
    (hc : pureVal X m c = some x) (hx : x ≠ 0) (hty : ∃ k, ty.ty = .int k) (ht : CS X m z (.src t)) :
    CS X m z (.src (.mk (.cond c t e) ty cat loc)) :=
  CS.cond hc hty (fun _ => ht) (fun h => absurd h hx)

/-- **`c ? t : e` with `c` false**: the value of `e`, nothing asked of
`t` (`CS.condT`). -/
theorem CS.condF {c t e : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {x z : Int}
    (hc : pureVal X m c = some x) (hx : x = 0) (hty : ∃ k, ty.ty = .int k) (he : CS X m z (.src e)) :
    CS X m z (.src (.mk (.cond c t e) ty cat loc)) :=
  CS.cond hc hty (fun h => absurd hx h) (fun _ => he)

end

attribute [c_val] CS.condT CS.condF

/-! ### Reach rules -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}

/-- **An assignment of an expression of `CS` evaluates silently**, its
store made, into a block not protected. -/
theorem reach_assignCS (hIK : IKeep I K) {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {b n : Nat} {s : Bool} {al : Nat}
    {v : Int} (ha : AsgCS ⟨L, a⟩ m lhs rhs b n s al v) {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {c : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm c) (hK : ¬ K b)
    (hI : I (.expr (.src (.mk (.assign lhs rhs) ty cat loc)) c k a stk m, log))
    (hk : ∀ fp, I (.expr (.val (.int v) fp) c k a stk (storeMem m b n v), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int v) fp) c k a stk (storeMem m b n v), log)) :
    Reach (openLTS L E) I W Q (.expr (.src (.mk (.assign lhs rhs) ty cat loc)) c k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (.mk (.assign lhs rhs) ty cat loc)) c k a stk m) rfl
    (ACS ⟨L, a⟩ m lhs rhs ty cat loc b n v) (acsW lhs rhs) ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m' h
    cases h with
    | done => exact Kept.storeMem hK _ _
    | _ => exact Kept.refl _
  · intro r m' h hd; exact step_ACS_exists ha h hd
  · intro r m' h hd l st hs; exact step_ACS ha h hd hc hs
  · intro r m' h hd hI'
    cases h with
    | done => exact hk _ hI'
    | _ => simp [RExpr.done] at hd

/-- **A statement assigning an expression of `CS`**, into a block not
protected. -/
theorem reach_assignCSStmt (hIK : IKeep I K) {lhs rhs : Ast.Expr} {ty cat loc} {k a stk m} {b n s al v}
    (ha : AsgCS ⟨L, a⟩ m lhs rhs b n s al v) (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m, log))
    (h : I (.stmt .null k a stk (storeMem m b n v), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (storeMem m b n v), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_assignCS hIK ha notAsm_discard hK hI₀ fun _ hI₁ => Only.reachSame hIK only_discardV rfl rfl hI₁ h

/-- **An assignment of an expression of `CS` to an integer slot's
variable**: the premises of `reach_assignCSStmt` from the slot. -/
theorem FrB.asgCS {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} (hF : FrB heap L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {t : QualType}
    (hlo : LayOK L A t (.int n sg al)) {l : SrcPos} {rhs : Ast.Expr} {v : Int} (hv : CS ⟨L, A⟩ M v (.src rhs)) :
    AsgCS ⟨L, A⟩ M (.mk (.var (.local x)) t .lvalue l) rhs s.b n sg al v := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have h := hF.base.slots s (by simpa [flat] using hs)
  have hva := h.val
  rw [hlay] at hva
  exact ⟨⟨_, _, _, rfl, h.loc, hlo.1, h.vol, hlo.2⟩, hva.cellAt, hv⟩

/-- **`x = e;`** for an integer slot `x` and an `e` of `CS`
(`reach_vcg_assign` for a right operand with conditionals). -/
theorem reach_vcg_assignCS {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont}
    {stk : List Frame} (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String}
    {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {t : QualType}
    {l : SrcPos} (hlo : LayOK L A t (.int n sg al)) {rhs : Ast.Expr} {v : Int} (hv : CS ⟨L, A⟩ M v (.src rhs))
    {v' : Int} (hw : wrapInt sg n v = v') {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue l) rhs) ty cat loc)) k A stk M, log))
    (h : ∀ M', FrB heap L m₀ A (upd S x (.int v')) M' → KeptOut [s.b] M M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue l) rhs) ty cat loc)) k A stk M, log) :=
  reach_assignCSStmt hIK (hF.asgCS hl hlay hlo hv) (hF.notK hK hl) hI
    (h _ (hw ▸ hF.store hl hlay v) (keptOut_storeMem _ _ _ _))

end

attribute [c_stmt] reach_vcg_assignCS

end VerifiedCC.Logic.VCG
