/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AssignCS
import TrackerTheorems.VCG.ReachStore

/-!
# Assignment of an integer expression with conditionals through an lvalue

`lhs = e`, for an lvalue `lhs` that `locVal` locates (a member `p->f`
of a pointer's object, a member of a static, an element), of a
non-volatile integer type other than `_Bool`, with no `volatile` object
declaration found through named variables (`volFree`), whose bytes are a
writable slot (`SlotAt`), as in `VerifiedCCLogic/AssignLv.lean`, and a
right operand `e` of `CS` (`CondEval.lean`, as in `AssignCS.lean`), of
value `v`: nauty's
`stats->invarsuclevel = (invarsuclevel == NAUTY_INFINITY ? 0 : invarsuclevel);`
(nauty.c:514). The assignment evaluates silently to `v`, its bytes written
at the location (`setMem m b off (intBytes n v)`, `reach_assignLCS`).

* `AsgLCS`, `ALCS` (the forms of the evaluation), `step_ALCS`.
* `reach_assignLCS`, `reach_assignLCSStmt`.
* `reach_vcg_assignLCSAt`: the statement over the frame, into a block no
  slot of the frame but an object slot's (`FrB.setMemAt`), its integer
  bytes always `StoreOK`. Not `@[c_stmt]`: the block's kind and `¬ K b`
  are the caller's facts.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- The bytes of the integer `v` in `n` bytes. -/
abbrev intBytes (n : Nat) (v : Int) : List AByte := (bytesOfInt n v).map AByte.int

/-- **The assignment `lhs = rhs` through an lvalue** writes the integer
`v`, the value of the expression `rhs` of `CS`, to the slot at offset
`off` of block `b`, accessed with chunk `.int n s` at alignment `al`. -/
structure AsgLCS (X : Ctx) (m : Mem) (lhs rhs : Ast.Expr) (b off n : Nat) (s : Bool) (al : Nat) (v : Int) : Prop where
  loc : locVal X m lhs = some (.blk b off .whole)
  vol : volFree X lhs = true
  ty : intTy lhs.ty = true
  acc : accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some (.int n s, al)
  slot : SlotAt m b off n al
  val : CS X m v (.src rhs)

/-- The forms of the evaluation. -/
inductive ALCS (X : Ctx) (m : Mem) (lhs rhs : Ast.Expr) (ty : QualType) (cat : ValueCat) (loc : SrcPos)
    (b off n : Nat) (v : Int) : RExpr → Mem → Prop
  | src : ALCS X m lhs rhs ty cat loc b off n v (.src (.mk (.assign lhs rhs) ty cat loc)) m
  | node {kl kr} : PE X m lhs kl → CS X m v kr → ALCS X m lhs rhs ty cat loc b off n v (.op (.assign lhs rhs) ty [kl, kr]) m
  | pend {fp} : ALCS X m lhs rhs ty cat loc b off n v (.pend (asgLPend b off (intBytes n v)) (.val (.int v) fp)) m
  | done {fp} : ALCS X m lhs rhs ty cat loc b off n v (.val (.int v) fp) (VerifiedCC.Logic.setMem m b off (intBytes n v))

section
variable {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {b off n : Nat} {s : Bool} {al : Nat} {v : Int}

theorem AsgLCS.len (_ : AsgLCS X m lhs rhs b off n s al v) : (intBytes n v).length = (Chunk.int n s).size := by
  simp [intBytes, bytesOfInt, Chunk.size]

theorem AsgLCS.slot' (h : AsgLCS X m lhs rhs b off n s al v) : SlotAt m b off (Chunk.int n s).size al := by
  simpa [Chunk.size] using h.slot

theorem AsgLCS.lhs_done (h : AsgLCS X m lhs rhs b off n s al v) {kl : RExpr} (hk : PE X m lhs kl)
    (hd : kl.done.isSome) : ∃ fp, Reads fp ∧ kl = .loc (.blk b off .whole) fp := by
  obtain ⟨q, fp, hq, hf, rfl⟩ := hk.done_loc hd (by simp [h.loc])
  rw [h.loc] at hq; cases hq; exact ⟨fp, hf, rfl⟩

/-- The steps of the node with its operands evaluated that make a
value: the store. -/
theorem AsgLCS.red_val (h : AsgLCS X m lhs rhs b off n s al v) {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : CS X m v kr) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m (.val v' fp') m') :
    v' = .int v ∧ m' = VerifiedCC.Logic.setMem m b off (intBytes n v) ∧
      fp'.getLast? = some (asgLTouch m lhs b off (.int n s)) ∧ Reads fp'.dropLast := by
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty h.ty
  have ha := h.acc
  cases hred
  all_goals first
    | (simp_all [Ast.Expr.ty]; done)
    | (cases hl; done)
    | skip
  have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) _ = some _›
  have hst := ‹m.Store _ _ _ _ _ _ _›
  rw [ha] at hacc
  simp only [Option.some.injEq, Prod.mk.injEq] at hacc
  obtain ⟨rfl, rfl⟩ := hacc
  obtain ⟨f₁, hf₁, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
  cases hkl
  obtain ⟨hkr, hf₂⟩ := hr.done rfl
  cases hkr
  obtain ⟨rfl, rfl, rfl⟩ := store_slot_inv h.slot' (encode_int n s v) hst
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [asgLTouch]
  · simpa using reads_append hf₁ hf₂

/-- **The steps of the node**: the store, made or deferred. -/
theorem AsgLCS.red_node (h : AsgLCS X m lhs rhs b off n s al v) {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : CS X m v kr) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m r' m') :
    (∃ fp, r' = .val (.int v) fp ∧ m' = VerifiedCC.Logic.setMem m b off (intBytes n v)) ∨
      (∃ fp, r' = .pend (asgLPend b off (intBytes n v)) (.val (.int v) fp) ∧ m' = m) := by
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
      have hlen := h.len
      simp only [asgLTouch] at hb₁ hb₂ ⊢
      rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
      rw [setMem_blocks_self hb] at hb₂
      have hbe := Option.some.inj hb₂; subst hbe
      refine .inr ⟨fp₀, ?_, ?_⟩
      · have := getBytes_setBytes_at blk off (intBytes n v)
        rw [hlen] at this
        simp [asgLPend, this, rmwNode]
      · rw [← hlen]; exact setMem_revert hb rfl
    | pendLift _ hk => exact absurd hk (fun hk => getElem_pair_pendCS hl hr hk)
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .op _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- The node with its operands evaluated has a step, in any memory where
the slot is one. -/
theorem AsgLCS.red_exists (h : AsgLCS X m lhs rhs b off n s al v) {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : CS X m v kr) (hdl : kl.done.isSome) (hdr : kr.done.isSome) {m₁ : Mem}
    (hs : SlotAt m₁ b off (Chunk.int n s).size al) : ∃ r' m', Red X (.op (.assign lhs rhs) ty [kl, kr]) m₁ r' m' := by
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty h.ty
  obtain ⟨f₁, hf₁, rfl⟩ := h.lhs_done hl hdl
  obtain ⟨f₂, hf₂⟩ := Option.isSome_iff_exists.mp hdr
  obtain ⟨rfl, hf⟩ := hr.done hf₂
  exact ⟨_, _, .assign htv h.acc (noConflict_reads (by simp [hf₁, hf])) (store_slot hs (encode_int n s v))
    (not_writeClash_reads (reads_append hf₁ hf) _)⟩

/-- **The node is not undefined.** -/
theorem AsgLCS.not_redUB (h : AsgLCS X m lhs rhs b off n s al v) {ty : QualType} {kl kr : RExpr}
    (hl : PE X m lhs kl) (hr : CS X m v kr) : ¬ RedUB X (.op (.assign lhs rhs) ty [kl, kr]) m := by
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty h.ty
  intro hu
  cases hu with
  | placed hrm hs hn =>
    exact hn (h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp)) (slotAt_revealMore hrm h.slot'))
  | picked _ hrc =>
    obtain ⟨_, _, _, _, hrt, -⟩ := hrc
    simp [readTarget] at hrt
  | volObj hacc htv' hen hva hres hb₁ hvt hs =>
    obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨f₁', -, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
    cases hkl
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    exact not_volTouch (by simpa using namedObj_volFree h.vol) (h.slot.nonvol hb₁) hvt
  | volCplxStore hvol => simp [htv] at hvol
  | nullptrAccess hn =>
    cases kl <;> cases kr <;> simp only [NullptrRedex] at hn <;> simp_all
  | bitField _ hbf => cases hbf; cases hl
  | volBitField hba =>
    cases kl <;> cases kr <;> first | (simp [bfAccessed] at hba; done) | (cases hl <;> simp_all [bfAccessed])
  | volAgg hacc _ _ htc =>
    obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    simp_all
  | earlyRead hl' => simp [compoundLhs] at hl'
  | earlyVolObj hl' => simp [compoundLhs] at hl'
  | volVa hva => simp [vaAccessed] at hva

end

section
variable {L : Linked} {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {b off n : Nat} {s : Bool} {al : Nat} {v : Int}

theorem AsgLCS.inert_node (h : AsgLCS ⟨L, a⟩ m lhs rhs b off n s al v) {ty : QualType} {kl kr : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) (hr : CS ⟨L, a⟩ m v kr) : Inert L a m (.op (.assign lhs rhs) ty [kl, kr]) := by
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty h.ty
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by
      intro _ _ _ _ hv
      cases hv with
      | store hvol => simp [htv] at hvol
    notVolRedex := by cases kl <;> cases kr <;> simp [VolRedex, htv]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn, htk] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := h.not_redUB hl hr
    slice := fun hs => h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp)) h.slot' }

theorem AsgLCS.red_pend (h : AsgLCS ⟨L, a⟩ m lhs rhs b off n s al v) {fp : Footprint} {r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.pend (asgLPend b off (intBytes n v)) (.val (.int v) fp)) m r' m') :
    r' = .val (.int v) fp ∧ m' = VerifiedCC.Logic.setMem m b off (intBytes n v) := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', -⟩ := h.slot
    simp only [asgLPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [VerifiedCC.Logic.setMem, hb', asgLPend]⟩

theorem AsgLCS.inert_pend (h : AsgLCS ⟨L, a⟩ m lhs rhs b off n s al v) {fp : Footprint} :
    Inert L a m (.pend (asgLPend b off (intBytes n v)) (.val (.int v) fp)) := by
  have hfire : ∀ m₁, SlotAt m₁ b off n al →
      ∃ r' m', Red ⟨L, a⟩ (.pend (asgLPend b off (intBytes n v)) (.val (.int v) fp)) m₁ r' m' := by
    intro m₁ hs
    obtain ⟨blk, hb, hok, -⟩ := hs
    exact ⟨_, _, .pendFire (by simpa [asgLPend] using hb) hok.2.1⟩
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

/-- **The steps of the evaluation.** -/
theorem step_ALCS {E : EnvSpec} {log : List Event} (ha : AsgLCS ⟨L, a⟩ m lhs rhs b off n s al v) {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {r : RExpr} {m' : Mem} (h : ALCS ⟨L, a⟩ m lhs rhs ty cat loc b off n v r m')
    (hd : r.done = none) {c : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm c) {l : Option Event}
    {st : State} (hs : Step L E log (.expr r c k a stk m') l st) :
    l = none ∧ ∃ r' m'', st = .expr r' c k a stk m'' ∧ ALCS ⟨L, a⟩ m lhs rhs ty cat loc b off n v r' m'' ∧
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
    have hl : Good ⟨L, a⟩ m lhs := good_of_locVal ha.loc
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
    have hpos : ∀ r₀ x r', Plug (.pend (asgLPend b off (intBytes n v)) (.val (.int v) fp)) r₀ x r' →
        Inert L a m r₀ := by
      intro r₀ x r' hp
      cases hp with
      | here => exact ha.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x r', PlugRet (.pend (asgLPend b off (intBytes n v)) (.val (.int v) fp)) r₀ x r' →
        Inert L a m r₀ := by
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

theorem step_ALCS_exists {E : EnvSpec} {log : List Event} (ha : AsgLCS ⟨L, a⟩ m lhs rhs b off n s al v)
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {r : RExpr} {m' : Mem}
    (h : ALCS ⟨L, a⟩ m lhs rhs ty cat loc b off n v r m') (hd : r.done = none) {c : ExprCont} {k : Cont}
    {stk : List Frame} : ∃ st, Step L E log (.expr r c k a stk m') none st := by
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
        obtain ⟨r', m'', hred⟩ := ha.red_exists (ty := ty) hl hr (by simp [hdl]) (by simp [hdr]) ha.slot'
        exact step_of_red hnc rfl .here hred
  | pend =>
    obtain ⟨blk, hb, hok, -⟩ := ha.slot
    exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [asgLPend] using hb) hok.2.1)
  | done => simp [RExpr.done] at hd

end

/-! ### Reach rules -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}

/-- **An assignment through an lvalue of an expression of `CS`
evaluates silently**, its bytes written, into a block not protected. -/
theorem reach_assignLCS (hIK : IKeep I K) {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {b off n : Nat} {s : Bool}
    {al : Nat} {v : Int} (ha : AsgLCS ⟨L, a⟩ m lhs rhs b off n s al v) {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {c : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm c) (hK : ¬ K b)
    (hI : I (.expr (.src (.mk (.assign lhs rhs) ty cat loc)) c k a stk m, log))
    (hk : ∀ fp, I (.expr (.val (.int v) fp) c k a stk (VerifiedCC.Logic.setMem m b off (intBytes n v)), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int v) fp) c k a stk (VerifiedCC.Logic.setMem m b off (intBytes n v)), log)) :
    Reach (openLTS L E) I W Q (.expr (.src (.mk (.assign lhs rhs) ty cat loc)) c k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (.mk (.assign lhs rhs) ty cat loc)) c k a stk m) rfl
    (ALCS ⟨L, a⟩ m lhs rhs ty cat loc b off n v) (acsW lhs rhs) ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m' h; cases h <;> first | exact Kept.refl _ | exact Kept.setMem hK _ _
  · intro r m' h hd; exact step_ALCS_exists ha h hd
  · intro r m' h hd l st hs; exact step_ALCS ha h hd hc hs
  · intro r m' h hd hI'
    cases h with
    | done => exact hk _ hI'
    | _ => simp [RExpr.done] at hd

/-- **A statement assigning an expression of `CS` through an lvalue**,
into a block not protected. -/
theorem reach_assignLCSStmt (hIK : IKeep I K) {lhs rhs : Ast.Expr} {ty cat loc} {k a stk m} {b off n s al v}
    (ha : AsgLCS ⟨L, a⟩ m lhs rhs b off n s al v) (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m, log))
    (h : I (.stmt .null k a stk (VerifiedCC.Logic.setMem m b off (intBytes n v)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (VerifiedCC.Logic.setMem m b off (intBytes n v)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_assignLCS hIK ha notAsm_discard hK hI₀ fun _ hI₁ => Only.reachSame hIK only_discardV rfl rfl hI₁ h

variable {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`lhs = e;` through an lvalue, `e` of `CS`, into a block no slot of
the frame but an object slot's** (`stats->invarsuclevel = (… ? 0 : …);`
into the caller's `stats`): an integer's bytes may go anywhere
(`StoreOK.ints`), and the frame holds after the write, made on both
sides, at the written memory (`FrB.setMemAt`). -/
theorem reach_vcg_assignLCSAt (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {lhs rhs : Ast.Expr} {b off n : Nat}
    {sg : Bool} {al : Nat} {v : Int} (ha : AsgLCS ⟨L, A⟩ M lhs rhs b off n sg al v)
    (hs : ∀ s ∈ flat S, s.b = b → ∃ n al, s.lay = .obj n al)
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log))
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ b off (intBytes n v)) A S
        (VerifiedCC.Logic.setMem M b off (intBytes n v)) →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off (intBytes n v)).next) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off (intBytes n v)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off (intBytes n v)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log) :=
  reach_assignLCSStmt hIK ha hKb hI (h (hF.setMemAt StoreOK.ints hs off) (by simpa using hK))

/-- **`lhs = e;` through an lvalue, `e` of `CS`, into a block below the
frame's entry memory's `next`** (a static, a caller's object). -/
theorem reach_vcg_assignLCSLt (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {lhs rhs : Ast.Expr} {b off n : Nat}
    {sg : Bool} {al : Nat} {v : Int} (ha : AsgLCS ⟨L, A⟩ M lhs rhs b off n sg al v) (hb : b < m₀.next)
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log))
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ b off (intBytes n v)) A S
        (VerifiedCC.Logic.setMem M b off (intBytes n v)) →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off (intBytes n v)).next) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off (intBytes n v)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off (intBytes n v)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log) :=
  reach_vcg_assignLCSAt hIK hF ha (fun s hs e => absurd e (by have := hF.slot_ge hs; bomega)) hKb hK hI h

end

end VerifiedCC.Logic.VCG
