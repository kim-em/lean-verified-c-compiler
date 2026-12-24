/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Assign
import VerifiedCCLogic.Cond

/-!
# Assignment of a condition to an integer variable

`x = c`, for a non-volatile integer variable `x` whose object is a cell
(`CellAt`), as in `Assign.lean`, and a condition `c` with a value `v`
(`condVal`: `&&`, `||` and `!` over pure operands, which `pureVal` does
not take, since their second operands are evaluated only when the first
leaves the result open, C17 6.5.13p4, 6.5.14p4). The value computation
of the right operand is sequenced before the store (C17 6.5.16p3); its
steps only observe the memory (`Observed`: a comparison of pointers may
record a placement fact), so the assignment evaluates silently to `v`,
stored in the cell of a memory the start observes
(`exec_assignC`, `exec_assignCStmt`). On the way it passes through the
forms of `ASCnd`: the source, the node with the left operand partly
evaluated (`PE`) and the right a partly evaluated condition (`CE`), the
pending store over the value if the store is deferred, and the value.
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- The assignment `lhs = rhs` stores the integer `v`, the value of the
condition `rhs`, into cell `b`, read with chunk `.int n s` and
alignment `al`. -/
structure AsgCnd (X : Ctx) (m : Mem) (lhs rhs : Ast.Expr) (b n : Nat) (s : Bool) (al : Nat) (v : Int) : Prop where
  var : ∃ r t l, lhs = .mk (.var r) t .lvalue l ∧ refBlock X r = some b ∧ intTy t = true ∧ declVol X r = false ∧
    accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al)
  cell : CellAt m b n al
  val : condVal X m rhs = some v

/-- The forms of the evaluation of an assignment of a condition: each in
a memory the start observes. -/
inductive ASCnd (X : Ctx) (m : Mem) (lhs rhs : Ast.Expr) (ty : QualType) (cat : ValueCat) (loc : SrcPos)
    (b n : Nat) (v : Int) : RExpr → Mem → Prop
  | src : ASCnd X m lhs rhs ty cat loc b n v (.src (.mk (.assign lhs rhs) ty cat loc)) m
  | node {m' kl kr} : Observed m m' → PE X m' lhs kl → CE X m' rhs kr →
      ASCnd X m lhs rhs ty cat loc b n v (.op (.assign lhs rhs) ty [kl, kr]) m'
  | pend {m' fp} : Observed m m' → ASCnd X m lhs rhs ty cat loc b n v (.pend (asgPend b n v) (.val (.int v) fp)) m'
  | done {m' fp} : Observed m m' → ASCnd X m lhs rhs ty cat loc b n v (.val (.int v) fp) (storeMem m' b n v)

/-- The work left in the evaluation of an assignment of a condition. -/
def ascW (lhs rhs : Ast.Expr) : RExpr → Nat
  | .src _ => cw lhs + cw rhs + 3
  | .op _ _ kids => Wcl kids + 2
  | .pend _ _ => 1
  | _ => 0

section
variable {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {b n : Nat} {s : Bool} {al : Nat} {v : Int}

/-- The assignment's facts hold in every memory the start observes. -/
theorem AsgCnd.observed (h : AsgCnd X m lhs rhs b n s al v) {m' : Mem} (ho : Observed m m') :
    AsgCnd X m' lhs rhs b n s al v where
  var := h.var
  cell := by obtain ⟨blk, hb, hok⟩ := h.cell; exact ⟨blk, by rw [ho.blocks]; exact hb, hok⟩
  val := by rw [ho.condVal_eq]; exact h.val

theorem getElem_pair_pendC {a c : Ast.Expr} {ka kc r : RExpr} {i : Nat} {st : PendStore}
    (ha : PE X m a ka) (hc : CE X m c kc) (h : [ka, kc][i]? = some (.pend st r)) : False := by
  match i, h with
  | 0, h => simp at h; subst h; exact ha.not_pend
  | 1, h => simp at h; subst h; exact hc.not_pend

/-- The steps of the node with its operands evaluated that make a
value: the store. -/
theorem AsgCnd.red_val (h : AsgCnd X m lhs rhs b n s al v) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : CE X m rhs kr) {v' : Val} {fp' : Footprint} {m' : Mem}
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
theorem AsgCnd.red_node (h : AsgCnd X m lhs rhs b n s al v) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : CE X m rhs kr) {r' : RExpr} {m' : Mem} (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m r' m') :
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
    | pendLift _ hk => exact absurd hk (fun hk => getElem_pair_pendC hl hr hk)
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .op _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- The node with its operands evaluated has a step, in any memory where
the cell is one. -/
theorem AsgCnd.red_exists (h : AsgCnd X m lhs rhs b n s al v) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : CE X m rhs kr) (hdl : kl.done.isSome) (hdr : kr.done.isSome) {m₁ : Mem} (hc : CellAt m₁ b n al) :
    ∃ r' m', Red X (.op (.assign lhs rhs) ty [kl, kr]) m₁ r' m' := by
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h.var
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hit
  obtain ⟨b', hb', rfl⟩ := hl.var_done hdl
  rw [hb] at hb'; cases hb'
  obtain ⟨x, f₂, hx, hf, rfl⟩ := hr.done_val hdr (by simp [h.val])
  exact ⟨_, _, .assign (by simpa [Ast.Expr.ty] using htv) (by simpa [Ast.Expr.ty] using ha)
    (noConflict_reads (by simp [reads_nil, hf])) (store_cell hc x) (not_writeClash_reads (by simpa using hf) _)⟩

/-- **The node is not undefined.** -/
theorem AsgCnd.not_redUB (h : AsgCnd X m lhs rhs b n s al v) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : CE X m rhs kr) : ¬ RedUB X (.op (.assign lhs rhs) ty [kl, kr]) m := by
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

theorem AsgCnd.inert_node (h : AsgCnd ⟨L, a⟩ m lhs rhs b n s al v) {ty : QualType} {kl kr : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) (hr : CE ⟨L, a⟩ m rhs kr) : Inert L a m (.op (.assign lhs rhs) ty [kl, kr]) := by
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
theorem AsgCnd.inert_pend (h : AsgCnd ⟨L, a⟩ m lhs rhs b n s al v) {fp : Footprint} :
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

theorem AsgCnd.red_pend (h : AsgCnd ⟨L, a⟩ m lhs rhs b n s al v) {fp : Footprint} {r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.pend (asgPend b n v) (.val (.int v) fp)) m r' m') :
    r' = .val (.int v) fp ∧ m' = storeMem m b n v := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', hok⟩ := h.cell
    simp only [asgPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [storeMem, hb', asgPend]⟩

theorem not_exprConflict_nodeC {lhs rhs : Ast.Expr} {ty : QualType} {kl kr : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) (hr : CE ⟨L, a⟩ m rhs kr) : ¬ ExprConflict (.op (.assign lhs rhs) ty [kl, kr]) := by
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

/-- **The steps of the evaluation of an assignment of a condition.** -/
theorem step_ASCnd {E : EnvSpec} {log : List Event} (ha : AsgCnd ⟨L, a⟩ m lhs rhs b n s al v) {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {r : RExpr} {m' : Mem} (h : ASCnd ⟨L, a⟩ m lhs rhs ty cat loc b n v r m')
    (hd : r.done = none) {c : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm c) {l : Option Event}
    {st : State} (hs : Step L E log (.expr r c k a stk m') l st) :
    l = none ∧ ∃ r' m'', st = .expr r' c k a stk m'' ∧ ASCnd ⟨L, a⟩ m lhs rhs ty cat loc b n v r' m'' ∧
      ascW lhs rhs r' < ascW lhs rhs r := by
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
      refine ⟨.node (.refl m) (.src hl) (.src (by simp [ha.val])), ?_⟩
      simp [ascW, Wcl, Wc]
    | vmUnfold hk => simp [vmKids] at hk
  | @node m₁ kl kr ho hl hr =>
    have ha₁ := ha.observed ho
    have hpos : ∀ r₀ x r', Plug (.op (.assign lhs rhs) ty [kl, kr]) r₀ x r' → Inert L a m' r₀ := by
      intro r₀ x r' hp
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact ha₁.inert_node hl hr
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
      · exact hr.inert_at hp'
    have hposr : ∀ r₀ x r', PlugRet (.op (.assign lhs rhs) ty [kl, kr]) r₀ x r' → Inert L a m' r₀ := by
      intro r₀ x r' hp
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact ha₁.inert_node hl hr
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
      · exact hr.inert_ret hp'
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert hpos hposr (not_exprConflict_nodeC hl hr) hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
    · rcases ha₁.red_node hl hr hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
      · exact ⟨.done ho, by simp [ascW]⟩
      · exact ⟨.pend ho, by simp [ascW]⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hl
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      have h₁ := (back hx).wc
      have h₂ := hl.wc
      exact ⟨.node ho (back hx) hr, by simp [ascW, Wcl]; omega⟩
    · obtain ⟨ho', hr', hw⟩ := plug_red_CE hr hp' hred
      exact ⟨.node (ho.trans ho') (hl.liveAlike ho'.cellsEq.liveAlike) hr', by simp [ascW, Wcl]; omega⟩
  | @pend m₁ fp ho =>
    have ha₁ := ha.observed ho
    have hpos : ∀ r₀ x r', Plug (.pend (asgPend b n v) (.val (.int v) fp)) r₀ x r' → Inert L a m' r₀ := by
      intro r₀ x r' hp
      cases hp with
      | here => exact ha₁.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x r', PlugRet (.pend (asgPend b n v) (.val (.int v) fp)) r₀ x r' → Inert L a m' r₀ := by
      intro r₀ x r' hp
      cases hp with
      | here => exact ha₁.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert hpos hposr not_exprConflict_pend hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := ha₁.red_pend hred
      exact ⟨.done ho, by simp [ascW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => simp [RExpr.done] at hd

theorem step_ASCnd_exists {E : EnvSpec} {log : List Event} (ha : AsgCnd ⟨L, a⟩ m lhs rhs b n s al v) {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {r : RExpr} {m' : Mem} (h : ASCnd ⟨L, a⟩ m lhs rhs ty cat loc b n v r m')
    (hd : r.done = none) {c : ExprCont} {k : Cont} {stk : List Frame} :
    ∃ st, Step L E log (.expr r c k a stk m') none st := by
  cases h with
  | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
  | @node m₁ kl kr ho hl hr =>
    have ha₁ := ha.observed ho
    have hnc := not_exprConflict_nodeC (ty := ty) hl hr
    cases hdl : kl.done with
    | none =>
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
      exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
    | some _ =>
      cases hdr : kr.done with
      | none =>
        obtain ⟨r₀, x, r', m'', hp, hred⟩ := exists_red_CE hr hdr
        exact step_of_red hnc (hr.inert_at hp).notBuiltin (.kid (i := 1) rfl hp) hred
      | some _ =>
        obtain ⟨r', m'', hred⟩ := ha₁.red_exists (ty := ty) hl hr (by simp [hdl]) (by simp [hdr]) ha₁.cell
        exact step_of_red hnc rfl .here hred
  | @pend m₁ fp ho =>
    obtain ⟨blk, hb, hok⟩ := (ha.observed ho).cell
    exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [asgPend] using hb) hok.2.1)
  | done => simp [RExpr.done] at hd

/-- **An assignment of a condition evaluates silently to the value it
stores**, in a memory the start observes (module documentation). -/
theorem exec_assignC {E : EnvSpec} {log : List Event} (ha : AsgCnd ⟨L, a⟩ m lhs rhs b n s al v) {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {c : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm c) :
    Exec L E log (fun st => ∃ fp m', Observed m m' ∧ st = .expr (.val (.int v) fp) c k a stk (storeMem m' b n v))
      (.expr (.src (.mk (.assign lhs rhs) ty cat loc)) c k a stk m) := by
  suffices key : ∀ r m', ASCnd ⟨L, a⟩ m lhs rhs ty cat loc b n v r m' →
      Exec L E log (fun st => ∃ fp m', Observed m m' ∧ st = .expr (.val (.int v) fp) c k a stk (storeMem m' b n v))
        (.expr r c k a stk m') from key _ _ .src
  intro r
  induction hw : ascW lhs rhs r using Nat.strongRecOn generalizing r with
  | ind w ih =>
    intro m' h
    cases hd : r.done with
    | some _ =>
      cases h with
      | done ho => exact .done ⟨_, _, ho, rfl⟩
      | _ => simp [RExpr.done] at hd
    | none =>
      refine .step (step_ASCnd_exists ha h hd) (fun l st hs => (step_ASCnd ha h hd hc hs).1) ?_
      intro st hs
      obtain ⟨-, r', m'', rfl, h', hw'⟩ := step_ASCnd ha h hd hc hs
      exact ih _ (hw ▸ hw') r' rfl m'' h'

/-- **A statement assigning a condition** (`x = a || b;`). -/
theorem exec_assignCStmt {E : EnvSpec} {log : List Event} {Q : State → Prop} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {k : Cont} {stk : List Frame} (ha : AsgCnd ⟨L, a⟩ m lhs rhs b n s al v)
    (h : ∀ m', Observed m m' → Exec L E log Q (.stmt .null k a stk (storeMem m' b n v))) :
    Exec L E log Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m) :=
  only_exprS.exec <| (exec_assignC ha notAsm_discard).bind fun _ ⟨_, _, ho, he⟩ => he ▸ only_discardV.exec (h _ ho)

end

end VerifiedCC.Logic
