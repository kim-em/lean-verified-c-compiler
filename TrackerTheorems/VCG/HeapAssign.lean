/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapIte
import TrackerTheorems.VCG.ReachPtrCompound

/-!
# Assignments whose right operand reads through heap pointers

`x = e;` for a local `x` whose slot is laid out for an integer or a
pointer (its old contents may be uninitialized), and
`e` an expression of the fragment (`HFrag`) reading through the pointer
cells `E` (`tcnode_this = tcnode_parent->next;`,
`save = stats->numorbits;`). The right operand runs in the real memory,
its tree related (`RRel`) to a partly evaluated tree of the view
(`hview`), as `reach_heap_pure` runs a whole expression; here it runs as
an operand of the assignment's node.

* `RRel.inert`: the redex at the root of a related tree is `Inert` in a
  real memory of the run (`HInv`), the facts `hstep` proves of a step;
  `RRel.inert_at` and `RRel.inert_ret` give the same at every position.
* `RRel.step`, `RRel.exists_red`: a step of a position of a related tree,
  and that one exists.
* `AsgH`, `ASH`: the assignment's premises, and the forms of its
  evaluation. The value stored is the real one, related to the view's
  (`VRel`): the same integer, the same pointer, or a cell's pointer
  where the view has that cell's literal.
* `step_ASH`, `step_ASH_exists`: a step of the evaluation, and that one
  exists; `reach_assignH`, `reach_assignHStmt`: the evaluation.
  `reach_vcg_assignHInt`, `reach_vcg_assignHPtr`: the statement for a
  local's slot, the frame carried. After a pointer assignment the slot
  holds the real pointer `q`, related to the view's (`LeafRel E q pv`),
  and the frame has the updated slot.
* `reach_vcg_retTo`: `return e;` for an integer `e` (only).
-/

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

namespace VerifiedCC.Logic.VCG

/-! ### Redexes of a related tree -/

section
variable {L : Linked} {a : Act} {m₀ m : Mem} {E : List HCell}

/-- **A redex of a related tree is inert** in a real memory of the run. -/
theorem RRel.inert (hE : HCells m₀ E) (hI : HInv m₀ E m) {e₀ : Ast.Expr} {r₀ rv₀ : RExpr}
    (h₀ : RRel E r₀ rv₀) (he₀ : PE ⟨L, a⟩ (hview m₀ E) e₀ rv₀) : Inert L a m r₀ where
  notBuiltin := h₀.not_builtin
  notCall := by
    intro _ _ _ _ _ _ he; subst he
    exact not_hnode (h₀.nodes rfl).1 (fun _ _ _ hf => by cases hf)
  notVol := by
    intro _ _ _ _ hv
    cases hv with
    | load hvol =>
      obtain ⟨_, _, _, -, hrc⟩ := lv_readCell he₀ h₀
      simp [hrc.1] at hvol
    | store => exact not_hnode (h₀.nodes rfl).1 (fun _ _ _ hf => by cases hf)
  notVolRedex := by
    intro hv
    unfold VolRedex at hv
    split at hv
    · obtain ⟨_, _, _, -, hrc⟩ := lv_readCell he₀ h₀
      simp [hrc.1] at hv
    · exact not_hnode (h₀.nodes rfl).1 (fun _ _ _ hf => by cases hf)
    · exact hv
  notAtomic := by
    intro _ _ _ _ _ ha
    cases ha <;> exact not_hnode (h₀.nodes rfl).1 (fun _ _ _ hf => by cases hf)
  notAtomicVol := by
    intro _ _ _ _ _ ha
    cases ha <;> exact not_hnode (h₀.nodes rfl).1 (fun _ _ _ hf => by cases hf)
  notAtomicRedex := by
    intro ha
    unfold AtomicRedex at ha
    split at ha
    · obtain ⟨_, _, _, hf⟩ := (h₀.nodes rfl).1
      cases hf <;> simp [AtomicNodeIn] at ha
    · exact ha
  notAtomicUBSome := by
    intro _ _ ha
    cases ha <;> exact not_hnode (h₀.nodes rfl).1 (fun _ _ _ hf => by cases hf)
  notAgg := by
    intro n ty kids he hagg
    subst he
    cases h₀ with
    | op hn hs =>
      obtain ⟨_, _, _, hf⟩ := hn
      cases hf with
      | @conv k _ _ _ _ _ _ _ _ _ =>
        cases k <;> first | (simp [AggNodeIn] at hagg; done) | exact he₀.not_aggNodeIn hagg
      | member _ =>
        cases he₀ with
        | member hv _ =>
          obtain ⟨q, hq⟩ := isSome_iff'.mp hv
          obtain ⟨q₀, hq₀, -⟩ := locVal_member_inv hq
          rcases locVal_cases hq₀ with ⟨_, _, _, _, rfl, -⟩ | ⟨_, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
            simp [AggNodeIn, Ast.Expr.cat] at hagg
      | _ => simp [AggNodeIn] at hagg
  notStmtExpr := by
    intro _ _ _ _ _ _ he; subst he
    cases h₀ with | src hf => cases hf
  notVolRMW := by
    intro _ _ _ _ _ _ _ hv
    cases hv <;> exact not_hnode (h₀.nodes rfl).1 (fun _ _ _ hf => by cases hf)
  notVolRMWRedex := by
    intro hv
    unfold VolRMWRedex at hv
    split at hv
    all_goals first
      | exact hv
      | exact not_hnode (h₀.nodes rfl).1 (fun _ _ _ hf => by cases hf)
  notUB := hnot_redUB hE hI he₀ h₀
  slice := fun hs => hfwd hE (hI.hfwd hE) he₀ h₀ hs

/-- Every position of a related tree is inert. -/
theorem RRel.inert_at (hE : HCells m₀ E) (hI : HInv m₀ E m) {e : Ast.Expr} {r rv : RExpr}
    (hrel : RRel E r rv) (hpe : PE ⟨L, a⟩ (hview m₀ E) e rv) {r₀ x r' : RExpr} (hp : Plug r r₀ x r') :
    Inert L a m r₀ := by
  obtain ⟨rv₀, e₀, h₀, he₀⟩ := hrel.sub hp hpe
  exact h₀.inert hE hI he₀

/-- A position a related tree returns into is a position it plugs (it
has no sequenced or pending node). -/
theorem RRel.plug_of_ret {r r₀ x r' : RExpr} (hp : PlugRet r r₀ x r') : ∀ {rv : RExpr}, RRel E r rv →
    ∃ r'', Plug r r₀ x r'' := by
  induction hp with
  | here => intro rv _; exact ⟨_, .here⟩
  | kid hk _ ih =>
    intro rv h
    cases h with
    | op _ hs =>
      obtain ⟨_, -, hrel⟩ := hs.get hk
      obtain ⟨_, hp'⟩ := ih hrel
      exact ⟨_, .kid hk hp'⟩
  | seqd _ _ => intro rv h; cases h
  | pend _ _ => intro rv h; cases h

/-- Every position a related tree returns into is inert. -/
theorem RRel.inert_ret (hE : HCells m₀ E) (hI : HInv m₀ E m) {e : Ast.Expr} {r rv : RExpr}
    (hrel : RRel E r rv) (hpe : PE ⟨L, a⟩ (hview m₀ E) e rv) {r₀ x r' : RExpr} (hp : PlugRet r r₀ x r') :
    Inert L a m r₀ := by
  obtain ⟨_, hp'⟩ := hrel.plug_of_ret hp
  exact hrel.inert_at hE hI hpe hp'

/-- **A step of a position of a related tree**: the view's twin steps
to a lighter tree, still related; the real memory after the step is
again one of the run (`HInv`). -/
theorem RRel.step (hE : HCells m₀ E) (hI : HInv m₀ E m) {e : Ast.Expr} {r rv : RExpr}
    (hrel : RRel E r rv) (hpe : PE ⟨L, a⟩ (hview m₀ E) e rv) {r₀ x r' : RExpr} (hp : Plug r r₀ x r')
    {m' : Mem} (hr : Red ⟨L, a⟩ r₀ m x m') :
    ∃ rv', PE ⟨L, a⟩ (hview m₀ E) e rv' ∧ RRel E r' rv' ∧ W rv' < W rv ∧ HInv m₀ E m' := by
  obtain ⟨rv₀, h₀, ex, back⟩ := hrel.plugE hp
  obtain ⟨_, hpa⟩ := ex rv₀
  obtain ⟨e₀, he₀, -⟩ := plug_PE hpa hpe
  obtain ⟨xv, hrv, hx, hm⟩ := hred hE hI he₀ h₀ hr
  obtain ⟨rv', hpb, hr'⟩ := back hx
  obtain ⟨e₁, he₁, bk⟩ := plug_PE hpb hpe
  obtain ⟨-, hx₁, hw⟩ := red_PE he₁ hrv
  refine ⟨rv', bk hx₁, hr', plug_W hpb hw, ?_⟩
  rcases hm with rfl | ⟨cl, hcl, rfl⟩
  · exact hI
  · exact hI.commit hcl

/-- **A related tree not done has a step** at a position. -/
theorem RRel.exists_red (hE : HCells m₀ E) (hI : HInv m₀ E m) {e : Ast.Expr} {r rv : RExpr}
    (hrel : RRel E r rv) (hpe : PE ⟨L, a⟩ (hview m₀ E) e rv) (hd : r.done = none) :
    ∃ r₀ x r' m', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ m x m' := by
  obtain ⟨rv₀, xv, _, hpv, ⟨e₀, he₀⟩, hrv⟩ := VerifiedCC.Logic.exists_red hpe (by rw [← hrel.done_eq]; exact hd)
  obtain ⟨_, hpv'⟩ := plug_refill hpv rv₀
  obtain ⟨r₀, h₀, back⟩ := hrel.plug' hpv'
  obtain ⟨_, hp₀, -⟩ := back h₀
  have hb := h₀.not_builtin
  have hx : ∃ x m', Red ⟨L, a⟩ r₀ m x m' := by
    cases h₀ with
    | src hf => exact ⟨_, _, (hf.src_red (E := E) hrv).2.1 m⟩
    | val => cases hrv
    | ptr => cases hrv
    | loc => cases hrv
    | op hn hs =>
      exact hfwd hE (hI.hfwd hE) he₀ (.op hn hs) ⟨hs.done_of_view (red_kids_done hn hs hrv), he₀.slice⟩
  obtain ⟨x, m', hr⟩ := hx
  obtain ⟨_, hp⟩ := plug_refill hp₀ x
  exact ⟨r₀, x, _, m', hp, hb, hr⟩

/-- A related tree has no conflict, and reads only. -/
theorem RRel.not_exprConflict {e : Ast.Expr} {r rv : RExpr} (hrel : RRel E r rv)
    (hpe : PE ⟨L, a⟩ (hview m₀ E) e rv) : ¬ ExprConflict r := fun hc =>
  hpe.not_exprConflict (hrel.exprConflict hc)

theorem RRel.reads {e : Ast.Expr} {r rv : RExpr} (hrel : RRel E r rv) (hpe : PE ⟨L, a⟩ (hview m₀ E) e rv) :
    Reads r.touched := by
  rw [hrel.touched_eq]; exact hpe.reads

theorem RRel.not_pend {r rv : RExpr} (hrel : RRel E r rv) {st : PendStore} {e : RExpr} : r ≠ .pend st e := by
  rintro rfl; cases hrel

end

/-! ### The values the real run stores -/

/-- **A real value against the view's**: the same, or a cell's pointer
where the view has its literal. -/
def VRel (E : List HCell) (w wv : Val) : Prop := RRel E (.val w []) (.val wv [])

theorem RRel.vrel {E : List HCell} {w wv : Val} {fp fp' : Footprint} (h : RRel E (.val w fp) (.val wv fp')) :
    fp = fp' ∧ VRel E w wv := by
  cases h with
  | val hnp => exact ⟨rfl, RRel.val hnp⟩
  | ptr hl => exact ⟨rfl, RRel.ptr hl⟩

theorem VRel.int {E : List HCell} {w : Val} {v : Int} (h : VRel E w (.int v)) : w = .int v := by
  unfold VRel at h; cases h; rfl

theorem VRel.ptr {E : List HCell} {w : Val} {pv : Ptr} (h : VRel E w (.ptr pv)) : ∃ p, w = .ptr p ∧ LeafRel E p pv := by
  unfold VRel at h
  cases h with
  | val hnp => exact absurd rfl (hnp pv)
  | ptr hl => exact ⟨_, rfl, hl⟩

end VerifiedCC.Logic.VCG

/-! ### The assignment's premises and its node -/

namespace VerifiedCC.Logic.VCG

/-- **`lhs = rhs`, `lhs` a variable of block `b`, `rhs` of the fragment
read through the cells `E` of `m₀`**: the slot written with chunk `c` at
alignment `al`, the view's value `wv` of `rhs`, of the slot's kind. -/
structure AsgH (X : Ctx) (m₀ : Mem) (E : List HCell) (lhs rhs : Ast.Expr) (b : BlockId) (c : Chunk) (al : Nat)
    (wv : Val) : Prop where
  var : ∃ r t l, lhs = .mk (.var r) t .lvalue l ∧ refBlock X r = some b
  vol : volFree X lhs = true
  acc : accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some (c, al)
  slot : SlotAt m₀ b 0 c.size al
  cells : HCells m₀ E
  frag : HFrag rhs
  val : AsgVal X (hview m₀ E) lhs rhs c wv

section
variable {X : Ctx} {m₀ m : Mem} {E : List HCell} {lhs rhs : Ast.Expr} {b : BlockId} {c : Chunk} {al : Nat}
  {wv : Val}

theorem AsgH.loc (h : AsgH X m₀ E lhs rhs b c al wv) (m : Mem) : locVal X m lhs = some (.blk b 0 .whole) := by
  obtain ⟨r, t, l, rfl, hb⟩ := h.var
  exact locVal_var hb

theorem AsgH.ty (h : AsgH X m₀ E lhs rhs b c al wv) :
    lhs.ty.quals.volatile = false ∧ ((∃ k, lhs.ty.ty = .int k ∧ k ≠ .bool) ∨ ∃ q, lhs.ty.ty = .pointer q) := by
  rcases h.val with ⟨n, s, v, -, -, ht, -⟩ | ⟨q, -, -, ht, -⟩
  · obtain ⟨k, hk, hb, hv⟩ := intTy_ty ht; exact ⟨hv, .inl ⟨k, hk, hb⟩⟩
  · obtain ⟨q', hq, hv⟩ := ptrTy_ty ht; exact ⟨hv, .inr ⟨q', hq⟩⟩

theorem AsgH.rhs_good (h : AsgH X m₀ E lhs rhs b c al wv) : Good X (hview m₀ E) rhs := by
  rcases h.val with ⟨n, s, v, -, -, -, hr⟩ | ⟨q, -, -, -, hr⟩
  · exact .inl (by simp [hr])
  · exact .inr (.inr (.inl (by simp [hr])))

/-- The left operand, partly evaluated in one memory, is so in any. -/
theorem AsgH.lhs_mem (h : AsgH X m₀ E lhs rhs b c al wv) {kl : RExpr} (hl : PE X m lhs kl) (m' : Mem) :
    PE X m' lhs kl := by
  obtain ⟨r, t, l, rfl, hb⟩ := h.var
  rcases hl.var_cases with rfl | ⟨b', hb', rfl⟩
  · exact .src (good_of_locVal (locVal_var (m := m') hb))
  · exact .loc hb'

theorem AsgH.lhs_done (h : AsgH X m₀ E lhs rhs b c al wv) {kl : RExpr} (hk : PE X m lhs kl)
    (hd : kl.done.isSome) : ∃ fp, Reads fp ∧ kl = .loc (.blk b 0 .whole) fp := by
  obtain ⟨q, fp, hq, hf, rfl⟩ := hk.done_loc hd (by simp [h.loc m])
  rw [h.loc m] at hq; cases hq; exact ⟨fp, hf, rfl⟩

theorem AsgH.rhs_done (h : AsgH X m₀ E lhs rhs b c al wv) {kr kv : RExpr} (hrel : RRel E kr kv)
    (hk : PE X (hview m₀ E) rhs kv) (hd : kr.done.isSome) : ∃ w fp, Reads fp ∧ kr = .val w fp ∧ VRel E w wv := by
  have hdv := hrel.done_of hd
  have hkv : ∃ fp, Reads fp ∧ kv = .val wv fp := by
    rcases h.val with ⟨n, s, v, -, rfl, -, hr⟩ | ⟨q, -, rfl, -, hr⟩
    · obtain ⟨x, fp, hx, hf, rfl⟩ := hk.done_val hdv (by simp [hr])
      rw [hr] at hx; cases hx; exact ⟨fp, hf, rfl⟩
    · obtain ⟨x, fp, hx, hf, rfl⟩ := hk.done_ptr hdv (by simp [hr])
      rw [hr] at hx; cases hx; exact ⟨fp, hf, rfl⟩
  obtain ⟨fp, hf, rfl⟩ := hkv
  cases hrel with
  | val hnp => exact ⟨_, _, hf, rfl, RRel.val hnp⟩
  | ptr hl => exact ⟨_, _, hf, rfl, RRel.ptr hl⟩

/-- **The real value's encoding**, of the slot's size. -/
theorem AsgH.enc (h : AsgH X m₀ E lhs rhs b c al wv) {w : Val} (hw : VRel E w wv) :
    ∃ bs, Mem.encode c w = some bs := by
  rcases h.val with ⟨n, s, v, rfl, rfl, -⟩ | ⟨q, rfl, rfl, -⟩
  · rw [hw.int]; exact ⟨_, encode_int n s v⟩
  · obtain ⟨p, rfl, -⟩ := hw.ptr; exact ⟨_, encode_ptr p⟩

theorem AsgH.len (h : AsgH X m₀ E lhs rhs b c al wv) {w : Val} (hw : VRel E w wv) {bs : List AByte}
    (he : Mem.encode c w = some bs) : bs.length = c.size := by
  rcases h.val with ⟨n, s, v, rfl, rfl, -⟩ | ⟨q, rfl, rfl, -⟩
  · rw [hw.int] at he; exact encode_length he (.inl ⟨n, s, v, rfl, rfl⟩)
  · obtain ⟨p, rfl, -⟩ := hw.ptr; exact encode_length he (.inr ⟨p, rfl, rfl⟩)

theorem AsgH.slotAt (h : AsgH X m₀ E lhs rhs b c al wv) (hI : HInv m₀ E m) : SlotAt m b 0 c.size al := by
  obtain ⟨blk, hb, hok, hw⟩ := h.slot
  exact ⟨blk, by rw [hI.blocks]; exact hb, hok, hw⟩

/-- The steps of the node with its operands evaluated that make a
value: the store of the real value. -/
theorem AsgH.red_val (h : AsgH X m₀ E lhs rhs b c al wv) {ty : QualType} {kl kr kv : RExpr}
    (hl : PE X m lhs kl) (hrel : RRel E kr kv) (hpv : PE X (hview m₀ E) rhs kv) (hs : SlotAt m b 0 c.size al)
    {v' : Val} {fp' : Footprint} {m' : Mem} (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m (.val v' fp') m') :
    VRel E v' wv ∧ ∃ bs, Mem.encode c v' = some bs ∧ m' = setMem m b 0 bs ∧
      fp'.getLast? = some (asgLTouch m lhs b 0 c) ∧ Reads fp'.dropLast := by
  obtain ⟨htv, hty⟩ := h.ty
  have ha := h.acc
  cases hred
  all_goals first
    | (rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all [Ast.Expr.ty]; done)
    | (cases hl; done)
    | skip
  have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) _ = some _›
  have hst := ‹m.Store _ _ _ _ _ _ _›
  rw [ha] at hacc
  simp only [Option.some.injEq, Prod.mk.injEq] at hacc
  obtain ⟨rfl, rfl⟩ := hacc
  obtain ⟨f₁, hf₁, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
  cases hkl
  obtain ⟨w, f₂, hf₂, hkr, hw⟩ := h.rhs_done hrel hpv (by simp [RExpr.done])
  cases hkr
  obtain ⟨bs, he⟩ := h.enc hw
  obtain ⟨rfl, rfl, rfl⟩ := store_slot_inv hs he hst
  exact ⟨hw, bs, he, rfl, by simp [asgLTouch], by simpa using reads_append hf₁ hf₂⟩


/-- **The steps of the node**: the store of a related value, made or
deferred. -/
theorem AsgH.red_node (h : AsgH X m₀ E lhs rhs b c al wv) {ty : QualType} {kl kr kv : RExpr}
    (hl : PE X m lhs kl) (hrel : RRel E kr kv) (hpv : PE X (hview m₀ E) rhs kv) (hs : SlotAt m b 0 c.size al)
    {r' : RExpr} {m' : Mem} (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m r' m') :
    ∃ w bs fp, VRel E w wv ∧ Mem.encode c w = some bs ∧
      ((r' = .val w fp ∧ m' = setMem m b 0 bs) ∨ (r' = .pend (asgLPend b 0 bs) (.val w fp) ∧ m' = m)) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨hw, bs, he, rfl, -⟩ := h.red_val hl hrel hpv hs hred
    exact ⟨_, bs, fp', hw, he, .inl ⟨rfl, rfl⟩⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₁ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨hwv, bs, he, rfl, hl', -⟩ := h.red_val hl hrel hpv hs hin
      rw [hl'] at hlast
      cases hlast
      obtain ⟨blk, hb, -⟩ := hs
      have hlen := h.len hwv he
      simp only [asgLTouch] at hb₁ hb₂ ⊢
      rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
      rw [setMem_blocks_self hb] at hb₂
      have hbe := Option.some.inj hb₂; subst hbe
      refine ⟨v₀, bs, fp₀, hwv, he, .inr ⟨?_, ?_⟩⟩
      · have := getBytes_setBytes_at blk 0 bs
        rw [hlen] at this
        simp [asgLPend, this, rmwNode]
      · rw [← hlen]; exact setMem_revert hb rfl
    | pendLift _ hk =>
      exfalso
      have hm := List.mem_of_getElem? hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with he | he
      · subst he; exact hl.not_pend
      · exact hrel.not_pend he.symm
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .op _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- The node with its operands evaluated has a step, in any memory where
the slot is one. -/
theorem AsgH.red_exists (h : AsgH X m₀ E lhs rhs b c al wv) {ty : QualType} {kl kr kv : RExpr}
    (hl : PE X m lhs kl) (hrel : RRel E kr kv) (hpv : PE X (hview m₀ E) rhs kv) (hdl : kl.done.isSome)
    (hdr : kr.done.isSome) {m₁ : Mem} (hs : SlotAt m₁ b 0 c.size al) :
    ∃ r' m', Red X (.op (.assign lhs rhs) ty [kl, kr]) m₁ r' m' := by
  obtain ⟨htv, -⟩ := h.ty
  obtain ⟨f₁, hf₁, rfl⟩ := h.lhs_done hl hdl
  obtain ⟨w, f₂, hf₂, rfl, hw⟩ := h.rhs_done hrel hpv hdr
  obtain ⟨bs, he⟩ := h.enc hw
  exact ⟨_, _, .assign htv h.acc (noConflict_reads (by simp [hf₁, hf₂])) (store_slot hs he)
    (not_writeClash_reads (reads_append hf₁ hf₂) _)⟩

/-- **The node is not undefined.** -/
theorem AsgH.not_redUB (h : AsgH X m₀ E lhs rhs b c al wv) {ty : QualType} {kl kr kv : RExpr}
    (hl : PE X m lhs kl) (hrel : RRel E kr kv) (hpv : PE X (hview m₀ E) rhs kv) (hs : SlotAt m b 0 c.size al) :
    ¬ RedUB X (.op (.assign lhs rhs) ty [kl, kr]) m := by
  obtain ⟨htv, hty⟩ := h.ty
  intro hu
  cases hu with
  | placed hrm hsl hn =>
    exact hn (h.red_exists hl hrel hpv (hsl.1 _ (by simp)) (hsl.1 _ (by simp)) (slotAt_revealMore hrm hs))
  | picked _ hrc =>
    obtain ⟨_, _, _, _, hrt, -⟩ := hrc
    simp [readTarget] at hrt
  | volObj hacc htv' hen hva hres hb₁ hvt hs' =>
    obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨f₁', -, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
    cases hkl
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    exact not_volTouch (by simpa using namedObj_volFree h.vol) (hs.nonvol hb₁) hvt
  | volCplxStore hvol => simp [htv] at hvol
  | nullptrAccess hn =>
    cases kl <;> cases kr <;> simp only [NullptrRedex] at hn <;>
      (rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all)
  | bitField _ hbf => cases hbf; cases hl
  | volBitField hba =>
    cases kl <;> cases kr <;> first | (simp [bfAccessed] at hba; done) | (cases hl <;> simp_all [bfAccessed])
  | volAgg hacc _ _ htc =>
    obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all
  | earlyRead hl' => simp [compoundLhs] at hl'
  | earlyVolObj hl' => simp [compoundLhs] at hl'
  | volVa hva => simp [vaAccessed] at hva

end

section
variable {L : Linked} {a : Act} {m₀ m : Mem} {E : List HCell} {lhs rhs : Ast.Expr} {b : BlockId} {c : Chunk}
  {al : Nat} {wv : Val}

theorem AsgH.inert_node (h : AsgH ⟨L, a⟩ m₀ E lhs rhs b c al wv) {ty : QualType} {kl kr kv : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) (hrel : RRel E kr kv) (hpv : PE ⟨L, a⟩ (hview m₀ E) rhs kv)
    (hs : SlotAt m b 0 c.size al) : Inert L a m (.op (.assign lhs rhs) ty [kl, kr]) := by
  obtain ⟨htv, hty⟩ := h.ty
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
      rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp [AggNodeIn, *] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := h.not_redUB hl hrel hpv hs
    slice := fun hsl => h.red_exists hl hrel hpv (hsl.1 _ (by simp)) (hsl.1 _ (by simp)) hs }

theorem red_pendSlot {n : Nat} {bs : List AByte} {w : Val} {fp : Footprint} (hs : SlotAt m b 0 n al)
    {r' : RExpr} {m' : Mem} (hred : Red ⟨L, a⟩ (.pend (asgLPend b 0 bs) (.val w fp)) m r' m') :
    r' = .val w fp ∧ m' = setMem m b 0 bs := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', -⟩ := hs
    simp only [asgLPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [setMem, hb', asgLPend]⟩

theorem inert_pendSlot {n : Nat} {bs : List AByte} {w : Val} {fp : Footprint} (hs : SlotAt m b 0 n al) :
    Inert L a m (.pend (asgLPend b 0 bs) (.val w fp)) := by
  have hfire : ∀ m₁, SlotAt m₁ b 0 n al →
      ∃ r' m', Red ⟨L, a⟩ (.pend (asgLPend b 0 bs) (.val w fp)) m₁ r' m' := by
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
      | placed hrm _ hn => exact hn (hfire _ (slotAt_revealMore hrm hs))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ hs }

theorem not_exprConflict_nodeH {ty : QualType} {kl kr kv : RExpr} (hl : PE ⟨L, a⟩ m lhs kl) (hrel : RRel E kr kv)
    (hpv : PE ⟨L, a⟩ (hview m₀ E) rhs kv) : ¬ ExprConflict (.op (.assign lhs rhs) ty [kl, kr]) := by
  rintro ⟨n', ty', kids, r', e', hp, hc⟩
  rcases plug_pair hp with ⟨he, -⟩ | ⟨kl', hp', -⟩ | ⟨kr', hp', -⟩
  · cases he
    obtain ⟨i, j, ki, kj, -, hi, hj, hcf⟩ := hc.of_unseq
    have hall : ∀ k ∈ [kl, kr], Reads k.touched := by
      intro k hk; simp at hk; rcases hk with rfl | rfl
      · exact hl.reads
      · exact hrel.reads hpv
    exact conflict_reads (hall _ (List.mem_of_getElem? hi)) (hall _ (List.mem_of_getElem? hj)) hcf
  · exact hl.not_exprConflict ⟨n', ty', kids, _, _, hp', hc⟩
  · exact hrel.not_exprConflict hpv ⟨n', ty', kids, _, _, hp', hc⟩

/-- **The forms of the evaluation**, in real memories of the run. -/
inductive ASH (L : Linked) (a : Act) (m₀ : Mem) (E : List HCell) (lhs rhs : Ast.Expr) (ty : QualType)
    (cat : ValueCat) (loc : SrcPos) (b : BlockId) (c : Chunk) (wv : Val) : RExpr → Mem → Prop
  | src : ASH L a m₀ E lhs rhs ty cat loc b c wv (.src (.mk (.assign lhs rhs) ty cat loc)) m₀
  | node {m kl kr kv} : HInv m₀ E m → PE ⟨L, a⟩ m lhs kl → RRel E kr kv → PE ⟨L, a⟩ (hview m₀ E) rhs kv →
      ASH L a m₀ E lhs rhs ty cat loc b c wv (.op (.assign lhs rhs) ty [kl, kr]) m
  | pend {m w bs fp} : HInv m₀ E m → VRel E w wv → Mem.encode c w = some bs →
      ASH L a m₀ E lhs rhs ty cat loc b c wv (.pend (asgLPend b 0 bs) (.val w fp)) m
  | done {m w bs fp} : HInv m₀ E m → VRel E w wv → Mem.encode c w = some bs →
      ASH L a m₀ E lhs rhs ty cat loc b c wv (.val w fp) (setMem m b 0 bs)

/-- **The steps of the evaluation.** -/
theorem step_ASH {E' : EnvSpec} {log : List Event} (ha : AsgH ⟨L, a⟩ m₀ E lhs rhs b c al wv) {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {r : RExpr} {m' : Mem} (h : ASH L a m₀ E lhs rhs ty cat loc b c wv r m')
    (hd : r.done = none) {ec : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm ec) {l : Option Event}
    {st : State} (hs : Step L E' log (.expr r ec k a stk m') l st) :
    l = none ∧ ∃ r' m'', st = .expr r' ec k a stk m'' ∧ ASH L a m₀ E lhs rhs ty cat loc b c wv r' m'' ∧
      asgLW lhs rhs r' < asgLW lhs rhs r := by
  cases h with
  | src =>
    have hin : Inert L a m₀ (.src (.mk (.assign lhs rhs) ty cat loc)) := inert_src (by intros; simp)
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plug_src hp; exact hin)
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plugRet_src hp; exact hin)
      not_exprConflict_src hd hc hs
    obtain ⟨rfl, rfl⟩ := plug_src hp
    refine ⟨rfl, _, _, rfl, ?_⟩
    have hl : Good ⟨L, a⟩ m₀ lhs := good_of_locVal (ha.loc m₀)
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node (.refl m₀ E) (.src hl) (.src ha.frag) (.src ha.rhs_good), by simp [asgLW, Wl, W]⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node m kl kr kv hI hl hrel hpv =>
    have hsl := ha.slotAt hI
    have hpos : ∀ r₀ x r', Plug (.op (.assign lhs rhs) ty [kl, kr]) r₀ x r' → Inert L a m' r₀ := by
      intro r₀ x r' hp
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact ha.inert_node hl hrel hpv hsl
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
      · exact hrel.inert_at ha.cells hI hpv hp'
    have hposr : ∀ r₀ x r', PlugRet (.op (.assign lhs rhs) ty [kl, kr]) r₀ x r' → Inert L a m' r₀ := by
      intro r₀ x r' hp
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact ha.inert_node hl hrel hpv hsl
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
      · exact hrel.inert_ret ha.cells hI hpv hp'
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ :=
      step_inert hpos hposr (not_exprConflict_nodeH hl hrel hpv) hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
    · obtain ⟨w, bs, fp, hw, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := ha.red_node hl hrel hpv hsl hred
      · exact ⟨.done hI hw he, by simp [asgLW]⟩
      · exact ⟨.pend hI hw he, by simp [asgLW]⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hl
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨.node hI (back hx) hrel hpv, by simp [asgLW, Wl]; omega⟩
    · obtain ⟨kv', hpv', hrel', hlt, hI'⟩ := hrel.step ha.cells hI hpv hp' hred
      refine ⟨.node hI' (ha.lhs_mem hl _) hrel' hpv', ?_⟩
      have h₁ := hrel.W_eq
      have h₂ := hrel'.W_eq
      simp [asgLW, Wl]; omega
  | @pend m w bs fp hI hw he =>
    have hsl := ha.slotAt hI
    have hpos : ∀ r₀ x r', Plug (.pend (asgLPend b 0 bs) (.val w fp)) r₀ x r' → Inert L a m' r₀ := by
      intro r₀ x r' hp
      cases hp with
      | here => exact inert_pendSlot hsl
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x r', PlugRet (.pend (asgLPend b 0 bs) (.val w fp)) r₀ x r' → Inert L a m' r₀ := by
      intro r₀ x r' hp
      cases hp with
      | here => exact inert_pendSlot hsl
      | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert hpos hposr not_exprConflict_pend hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_pendSlot hsl hred
      exact ⟨.done hI hw he, by simp [asgLW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => simp [RExpr.done] at hd

theorem step_ASH_exists {E' : EnvSpec} {log : List Event} (ha : AsgH ⟨L, a⟩ m₀ E lhs rhs b c al wv)
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {r : RExpr} {m' : Mem}
    (h : ASH L a m₀ E lhs rhs ty cat loc b c wv r m') (hd : r.done = none) {ec : ExprCont} {k : Cont}
    {stk : List Frame} : ∃ st, Step L E' log (.expr r ec k a stk m') none st := by
  cases h with
  | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
  | @node m kl kr kv hI hl hrel hpv =>
    have hnc := not_exprConflict_nodeH (ty := ty) hl hrel hpv
    cases hdl : kl.done with
    | none =>
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := VerifiedCC.Logic.exists_red hl hdl
      exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
    | some _ =>
      cases hdr : kr.done with
      | none =>
        obtain ⟨r₀, x, r', m'', hp, hb, hred⟩ := hrel.exists_red ha.cells hI hpv hdr
        exact step_of_red hnc hb (.kid (i := 1) rfl hp) hred
      | some _ =>
        obtain ⟨r', m'', hred⟩ :=
          ha.red_exists (ty := ty) hl hrel hpv (by simp [hdl]) (by simp [hdr]) (ha.slotAt hI)
        exact step_of_red hnc rfl .here hred
  | @pend m w bs fp hI hw he =>
    obtain ⟨blk, hb, hok, -⟩ := ha.slotAt hI
    exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [asgLPend] using hb) hok.2.1)
  | done => simp [RExpr.done] at hd

end


/-! ### The Reach rules -/

theorem Kept.blocks_congr {K : BlockId → Prop} {m m₁ m₂ : Mem} (h : m₁.blocks = m₂.blocks) (hn : m₁.next = m₂.next)
    (hk : Kept K m m₂) : Kept K m m₁ := by
  obtain ⟨h₁, h₂, h₃⟩ := hk
  refine ⟨?_, ?_, hn ▸ h₃⟩
  · unfold AddrApart at h₁ ⊢; rw [h]; exact h₁
  · rw [h]; exact h₂

theorem setMem_blocks_congr {m₁ m₂ : Mem} (h : m₁.blocks = m₂.blocks) (b : BlockId) (off : Nat) (bs : List AByte) :
    (setMem m₁ b off bs).blocks = (setMem m₂ b off bs).blocks := by
  funext x; simp only [setMem_blocks, h]

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {M : Mem} {E : List HCell} {lhs rhs : Ast.Expr} {b : BlockId} {c : Chunk} {al : Nat} {wv : Val}

/-- **An assignment whose right operand reads through heap pointers**
evaluates silently to a value related to the view's, written to the slot
of a real memory of the run. -/
theorem reach_assignH (hIK : IKeep I K) (ha : AsgH ⟨L, a⟩ M E lhs rhs b c al wv) {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {ec : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm ec) (hK : ¬ K b)
    (hI : I (.expr (.src (.mk (.assign lhs rhs) ty cat loc)) ec k a stk M, log))
    (hk : ∀ M' w bs fp, HInv M E M' → VRel E w wv → Mem.encode c w = some bs →
      I (.expr (.val w fp) ec k a stk (setMem M' b 0 bs), log) →
      Reach (openLTS L E') I W Q (.expr (.val w fp) ec k a stk (setMem M' b 0 bs), log)) :
    Reach (openLTS L E') I W Q (.expr (.src (.mk (.assign lhs rhs) ty cat loc)) ec k a stk M, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (.mk (.assign lhs rhs) ty cat loc)) ec k a stk M) rfl
    (ASH L a M E lhs rhs ty cat loc b c wv) (asgLW lhs rhs) ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m' h
    cases h with
    | src => exact Kept.refl _
    | node hI' => exact Kept.of_blocks hI'.blocks (Nat.le_of_eq hI'.next.symm)
    | pend hI' => exact Kept.of_blocks hI'.blocks (Nat.le_of_eq hI'.next.symm)
    | done hI' =>
      exact Kept.blocks_congr (setMem_blocks_congr hI'.blocks b 0 _) (by rw [setMem_next, setMem_next, hI'.next])
        (Kept.setMem hK _ _)
  · intro r m' h hd; exact step_ASH_exists ha h hd
  · intro r m' h hd l st hs; exact step_ASH ha h hd hc hs
  · intro r m' h hd hI'
    cases h with
    | done hI'' hw he => exact hk _ _ _ _ hI'' hw he hI'
    | _ => simp [RExpr.done] at hd

/-- **The statement** `lhs = rhs;`. -/
theorem reach_assignHStmt (hIK : IKeep I K) (ha : AsgH ⟨L, a⟩ M E lhs rhs b c al wv) {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {k : Cont} {stk : List Frame} (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk M, log))
    (h : ∀ M' w bs, HInv M E M' → VRel E w wv → Mem.encode c w = some bs →
      I (.stmt .null k a stk (setMem M' b 0 bs), log) →
      Reach (openLTS L E') I W Q (.stmt .null k a stk (setMem M' b 0 bs), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk M, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_assignH hIK ha notAsm_discard hK hI₀ fun M' w bs _ hI' hw he hI₁ =>
      Only.reachSame hIK only_discardV rfl rfl hI₁ (h M' w bs hI' hw he)

end

/-! ### For a local's slot, the frame carried -/

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`x = e;`** for an integer slot `x` and `e` of the fragment reading
through the heap pointer cells `E` (`save = stats->numorbits;`): the
slot holds the view's value of `e`, wrapped; the frame is carried with an
entry memory of the same choices (`Fr.heapInv`), and the memory before
the store is a real memory of the run (`HInv`). -/
theorem reach_vcg_assignHInt (hIK : IKeep I K) (hF : Fr L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {t : QualType}
    {l : SrcPos} (hlo : LayOK L A t (.int n sg al)) {rhs : Ast.Expr} {E : List HCell} (hE : HCells M E)
    (hf : HFrag rhs) {v : Int} (hv : pureVal ⟨L, A⟩ (hview M E) rhs = some v) {v' : Int} (hw : wrapInt sg n v = v')
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue l) rhs) ty cat loc)) k A stk M, log))
    (h : ∀ m₀' M₁, Fr L m₀' A S M₁ → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HInv M E M₁ →
      Fr L m₀' A (upd S x (.int v')) (storeMem M₁ s.b n v) →
      I (.stmt .null k A stk (storeMem M₁ s.b n v), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (storeMem M₁ s.b n v), log)) :
    Reach (openLTS L E') I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue l) rhs) ty cat loc)) k A stk M, log) := by
  have hnk := hF.notK hK hl
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay] at hva
  have ha : AsgH ⟨L, A⟩ M E (.mk (.var (.local s.x)) t .lvalue l) rhs s.b (.int n sg) al (.int v) :=
    ⟨⟨_, _, _, rfl, hok.loc⟩, volFree_local hok.vol, hlo.2, by simpa [Chunk.size] using slotAt_of_cellAt hva.cellAt,
      hE, hf, .inl ⟨n, sg, v, rfl, rfl, hlo.1, hv⟩⟩
  refine reach_assignHStmt hIK ha hnk hI fun M₁ w bs hI₁ hwr he hI' => ?_
  rw [hwr.int] at he; rw [encode_int] at he; cases he
  rw [← storeMem_eq_setMem] at hI' ⊢
  obtain ⟨m₀', hF', hm, hn, -⟩ := hF.heapInv hI₁
  exact h m₀' M₁ hF' hm hn hI₁ (hw ▸ hF'.store hl hlay v) hI'

/-- The view holds only ambiguities the memory holds: it commits
choices and writes block pointers (`hview`). -/
theorem hview_ambAt {m : Mem} {E : List HCell} {b₁ b₂ : BlockId} {j : Nat} (h : (hview m E).AmbAt b₁ b₂ j) :
    m.AmbAt b₁ b₂ j := by
  have hc : ∀ (E : List HCell) {m : Mem}, (commitAll m E).AmbAt b₁ b₂ j → m.AmbAt b₁ b₂ j := by
    intro E
    induction E with
    | nil => exact fun h => h
    | cons c E ih =>
      intro m h
      have h' := ih h
      unfold Mem.commit at h'
      split at h'
      · split at h'
        · exact h'
        · exact h'
      · exact h'
  have hw : ∀ (E : List HCell) {m : Mem}, (writeAll m E).AmbAt b₁ b₂ j → m.AmbAt b₁ b₂ j := by
    intro E
    induction E with
    | nil => exact fun h => h
    | cons c E ih =>
      intro m h
      exact (AmbAt.setMem (ih h)).resolve_right fun hb => by
        obtain ⟨_, he⟩ := BytesAmb.ptrFrags hb; cases he
  exact hc E (hw E h)

/-- A pointer the slot gets from a heap assignment (`LeafRel`: the view's
value, or a cell's pointer) names only ambiguities a real memory of the
run holds. -/
theorem leafRel_held {L : Linked} {A : Act} {M M₁ : Mem} {E : List HCell} (hE : HCells M E) {rhs : Ast.Expr}
    {pv q : Ptr} (hv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M E) rhs = some pv) (hI : HInv M E M₁)
    (hq : LeafRel E q pv) : PtrHeld M₁ q := by
  obtain ⟨f, rfl⟩ := hI.eq
  rcases hq with rfl | ⟨c, hc, rfl, -⟩
  · exact fun b₁ b₂ j s he => hview_ambAt (m := M) (ptrVal_held _ hv b₁ b₂ j s he)
  · exact fun b₁ b₂ j s he => ptrCellAt_held (m := M) (hE c hc).1 b₁ b₂ j s he

/-- **`p = e;`** for a pointer slot `p` and `e` of the fragment reading
through the heap pointer cells `E` (`tcnode_this = tcnode_parent->next;`):
the slot holds a pointer `q` related to the view's value of `e` (the
view's literal, or a cell's pointer whose literal it is). -/
theorem reach_vcg_assignHPtr (hIK : IKeep I K) (hF : Fr L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) (hlay : s.lay = .ptr) {t : QualType} {l : SrcPos} (hlo : LayOK L A t .ptr)
    {rhs : Ast.Expr} {E : List HCell} (hE : HCells M E) (hf : HFrag rhs) {pv : Ptr}
    (hv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M E) rhs = some pv) {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue l) rhs) ty cat loc)) k A stk M, log))
    (h : ∀ m₀' M₁ q, Fr L m₀' A S M₁ → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HInv M E M₁ →
      LeafRel E q pv → Fr L m₀' A (upd S x (.ptr q)) (storePtrMem M₁ s.b 0 q) →
      I (.stmt .null k A stk (storePtrMem M₁ s.b 0 q), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (storePtrMem M₁ s.b 0 q), log)) :
    Reach (openLTS L E') I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue l) rhs) ty cat loc)) k A stk M, log) := by
  have hnk := hF.notK hK hl
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay] at hva
  have ha : AsgH ⟨L, A⟩ M E (.mk (.var (.local s.x)) t .lvalue l) rhs s.b .ptr 8 (.ptr pv) :=
    ⟨⟨_, _, _, rfl, hok.loc⟩, volFree_local hok.vol, hlo.2, by simpa [Chunk.size] using hva.slotAt,
      hE, hf, .inr ⟨pv, rfl, rfl, hlo.1, hv⟩⟩
  refine reach_assignHStmt hIK ha hnk hI fun M₁ w bs hI₁ hwr he hI' => ?_
  obtain ⟨q, rfl, hq⟩ := hwr.ptr
  rw [encode_ptr] at he; cases he
  obtain ⟨m₀', hF', hm, hn, -⟩ := hF.heapInv hI₁
  exact h m₀' M₁ q hF' hm hn hI₁ hq
    (hF'.storePtr hl hlay q (hF'.base.ok.ambJoin_ptr (leafRel_held hE hv hI₁ hq))) hI'

/-- **`return e;`** with `e` of the fragment reading through the heap
pointer cells `E` (bestcell's `return (int)workperm[v1];`), for an
integer `e` only (a pointer-valued `e` has no rule here): the function
returns the view's integer value of `e`, from a real memory of the run. -/
theorem reach_vcg_retTo (hIK : IKeep I K) (hF : Fr L m₀ A S M) {e : Ast.Expr} {E : List HCell}
    (hE : HCells M E) (hf : HFrag e) {x : Int} (hv : pureVal ⟨L, A⟩ (hview M E) e = some x)
    (hI : I (.stmt (.ret (some e)) k A stk M, log))
    (h : ∀ m₀' M', Fr L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HInv M E M' →
      I (.ret (.int x) k A stk M', log) → Reach (openLTS L E') I W Q (.ret (.int x) k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ret (some e)) k A stk M, log) := by
  refine reach_heap_test hIK (s' := fun M' => .ret (.int x) k A stk M') notAsm_ret hE hf hv only_retSome rfl
    (fun _ _ => only_retV) (fun _ => rfl) hI ?_
  intro M' hI' hI''
  obtain ⟨m₀', hF', hm, hn, -⟩ := hF.heapInv hI'
  exact h m₀' M' hF' hm hn hI' hI''

end

end VerifiedCC.Logic.VCG
