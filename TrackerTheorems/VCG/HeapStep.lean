/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapUB
import TrackerTheorems.VCG.ReachCond

/-!
# The steps of the real run, and the Reach rule

The steps of an expression state whose tree is related (`RRel`) to a
partly evaluated tree of the view (`PE` in `hview`), in a real memory of
the run (`HInv`): silent, to a related state whose view twin is lighter
(`hstep`); and there is one (`hstep_exists`). `reach_heap_pure` runs an
expression of the fragment (`HFrag`) to the value the pure layer gives it
in the view.
-/
open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

namespace VerifiedCC.Logic.VCG

section
variable {E : List HCell}

/-- A position of a tree takes any replacement. -/
theorem plug_refill {r r₀ x r' : RExpr} (h : Plug r r₀ x r') (y : RExpr) : ∃ r'', Plug r r₀ y r'' := by
  induction h with
  | here => exact ⟨y, .here⟩
  | kid hk _ ih => obtain ⟨_, hp⟩ := ih; exact ⟨_, .kid hk hp⟩
  | seqd _ ih => obtain ⟨_, hp⟩ := ih; exact ⟨_, .seqd hp⟩
  | pend _ ih => obtain ⟨_, hp⟩ := ih; exact ⟨_, .pend hp⟩

/-- **Plugging, real to view**, with the view's position taking any
replacement. -/
theorem RRel.plugE {r r₀ x r' : RExpr} (hp : Plug r r₀ x r') : ∀ {rv : RExpr}, RRel E r rv →
    ∃ rv₀, RRel E r₀ rv₀ ∧ (∀ y, ∃ rv', Plug rv rv₀ y rv') ∧
      ∀ {xv : RExpr}, RRel E x xv → ∃ rv', Plug rv rv₀ xv rv' ∧ RRel E r' rv' := by
  induction hp with
  | here => intro rv h; exact ⟨rv, h, fun y => ⟨y, .here⟩, fun hx => ⟨_, .here, hx⟩⟩
  | @kid n ty kids i k r₀ x k' hk _ ih =>
    intro rv h
    cases h with
    | op hn hs =>
      obtain ⟨kv, hkv, hrel⟩ := hs.get hk
      obtain ⟨rv₀, h₀, ex, back⟩ := ih hrel
      exact ⟨rv₀, h₀, fun y => by obtain ⟨_, hp'⟩ := ex y; exact ⟨_, .kid hkv hp'⟩, fun hx => by
        obtain ⟨kv', hp', hr'⟩ := back hx
        exact ⟨_, .kid hkv hp', .op hn (hs.set i hr')⟩⟩
  | seqd _ _ => intro rv h; cases h
  | pend _ _ => intro rv h; cases h

/-- The redex a real tree plugs has a partly evaluated view twin. -/
theorem RRel.sub {X : Ctx} {V : Mem} {e : Ast.Expr} {r r₀ x r' rv : RExpr} (hp : Plug r r₀ x r')
    (h : RRel E r rv) (hpe : PE X V e rv) : ∃ rv₀ e₀, RRel E r₀ rv₀ ∧ PE X V e₀ rv₀ := by
  obtain ⟨rv₀, h₀, ex, -⟩ := h.plugE hp
  obtain ⟨_, hpv⟩ := ex rv₀
  obtain ⟨e₀, he₀, -⟩ := plug_PE hpv hpe
  exact ⟨rv₀, e₀, h₀, he₀⟩

/-- The redex a real tree returns into has a view twin. -/
theorem RRel.plugRet {r r₀ x r' : RExpr} (hp : PlugRet r r₀ x r') : ∀ {rv : RExpr}, RRel E r rv →
    ∃ rv₀, RRel E r₀ rv₀ := by
  induction hp with
  | here => intro rv h; exact ⟨rv, h⟩
  | kid hk _ ih =>
    intro rv h
    cases h with
    | op _ hs =>
      obtain ⟨_, -, hrel⟩ := hs.get hk
      exact ih hrel
  | seqd _ _ => intro rv h; cases h
  | pend _ _ => intro rv h; cases h

theorem RRel.not_builtin {r rv : RExpr} (h : RRel E r rv) : r.isBuiltin = false := by
  cases h with
  | op hn _ =>
    obtain ⟨_, _, _, hf⟩ := hn
    cases hf <;> rfl
  | _ => rfl

mutual
theorem RRel.touched_eq : ∀ {r r' : RExpr}, RRel E r r' → r.touched = r'.touched
  | _, _, .src _ => rfl
  | _, _, .val _ => rfl
  | _, _, .ptr _ => rfl
  | _, _, .loc _ => rfl
  | _, _, .op _ h => by simp only [RExpr.touched, RRels.touched_eq h]

theorem RRels.touched_eq : ∀ {ks ks' : List RExpr}, RRels E ks ks' → touchedList ks = touchedList ks'
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [touchedList, RRel.touched_eq h, RRels.touched_eq hs]
end

theorem RRels.take : ∀ {ks ks' : List RExpr}, RRels E ks ks' → ∀ n, RRels E (ks.take n) (ks'.take n)
  | _, _, .nil, _ => by simpa using RRels.nil
  | _, _, .cons _ _, 0 => by simpa using RRels.nil
  | _, _, .cons h hs, n + 1 => by simpa using RRels.cons h (hs.take n)

theorem RRels.kidsConflict {n : ExprNode} {ks ks' : List RExpr} (h : RRels E ks ks')
    (hc : KidsConflict (unseqKids n ks)) : KidsConflict (unseqKids n ks') := by
  have hu : RRels E (unseqKids n ks) (unseqKids n ks') := by
    unfold unseqKids; split
    · exact h.take 2
    · exact h
  obtain ⟨i, j, ki, kj, hij, hi, hj, hc⟩ := hc
  obtain ⟨ki', hi', hri⟩ := hu.get hi
  obtain ⟨kj', hj', hrj⟩ := hu.get hj
  exact ⟨i, j, ki', kj', hij, hi', hj', by rwa [← hri.touched_eq, ← hrj.touched_eq]⟩

/-- **A conflict of the real tree is the view's.** -/
theorem RRel.exprConflict {r rv : RExpr} (h : RRel E r rv) (hc : ExprConflict r) : ExprConflict rv := by
  obtain ⟨n, ty, kids, r', e', hp, hk⟩ := hc
  obtain ⟨rv₀, h₀, ex, -⟩ := h.plugE hp
  obtain ⟨_, hpv⟩ := ex rv₀
  cases h₀ with
  | op _ hs => exact ⟨n, ty, _, _, _, hpv, hs.kidsConflict hk⟩

theorem RRels.done_of_view {ks ks' : List RExpr} (hs : RRels E ks ks') (h : ∀ k ∈ ks', k.done.isSome) :
    ∀ k ∈ ks, k.done.isSome := by
  intro k hk
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hk
  obtain ⟨k', hk', hr⟩ := hs.get hi
  rw [hr.done_eq]; exact h k' (List.mem_of_getElem? hk')

theorem RRels.not_pend' {ks kv : List RExpr} (h : RRels E ks kv) {i : Nat} {st : PendStore} {r : RExpr}
    (hi : kv[i]? = some (.pend st r)) : False := by
  obtain ⟨k', -, hk⟩ := h.get' hi
  cases hk

/-- A step of a node of the fragment has its operands evaluated. -/
theorem red_kids_done {X : Ctx} {m m' : Mem} {n : ExprNode} {ty : QualType} {kr ks : List RExpr} {r' : RExpr}
    (hn : HNode n) (hs : RRels E kr ks) (hr : Red X (.op n ty ks) m r' m') : ∀ k ∈ ks, k.done.isSome := by
  obtain ⟨_, _, _, hf⟩ := hn
  cases hf <;> cases hr
  all_goals simp_all [RExpr.done, storeLhs, compoundLhs, liftThrough, vmStride, Ast.Expr.ty]
  all_goals first
    | exact (hs.not_pend' ‹_›).elim
    | (obtain ⟨_, -, h⟩ := hs.get' (i := 0) rfl
       cases h with | op hn _ => exact not_hnode hn (fun _ _ _ hf => by cases hf))

end

section
variable {L : Linked} {E' : EnvSpec} {log : List Event} {a : Act} {m₀ m : Mem} {E : List HCell}

/-- **The steps of the real run**: silent, to a related state in a real
memory of the run, whose view twin is lighter. -/
theorem hstep (hE : HCells m₀ E) (hI : HInv m₀ E m) {e : Ast.Expr} {r rv : RExpr}
    (hpe : PE ⟨L, a⟩ (hview m₀ E) e rv) (hrel : RRel E r rv) (hd : r.done = none)
    {c : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm c) {l : Option Event} {s : State}
    (hs : Step L E' log (.expr r c k a stk m) l s) :
    l = none ∧ ∃ r' m', s = .expr r' c k a stk m' ∧ HInv m₀ E m' ∧
      ∃ rv', PE ⟨L, a⟩ (hview m₀ E) e rv' ∧ RRel E r' rv' ∧ W rv' < W rv := by
  cases hs
  all_goals first
    | (simp [RExpr.done] at hd; done)
    | (exact absurd rfl (hc _ _ _ _ _))
    | skip
  case tmpsEnd hdone => simp [hd] at hdone
  case asmConflictTmpsUB hx => exact absurd hx (hc.noConflict _)
  case asmVolRMWConflictTmpsUB => exact absurd ‹ExprCont.asmConflict _ _› (hc.noConflict _)
  case exprStep =>
    rename_i r₀ x r' m' hnc hpr hr
    have hp : Plug r r₀ x r' := by
      unfold PlugRed at hpr
      split at hpr
      · rename_i hb
        obtain ⟨_, h₀⟩ := hrel.plugRet hpr
        simp [h₀.not_builtin] at hb
      · exact hpr
    obtain ⟨rv₀, h₀, ex, back⟩ := hrel.plugE hp
    obtain ⟨_, hpa⟩ := ex rv₀
    obtain ⟨e₀, he₀, -⟩ := plug_PE hpa hpe
    obtain ⟨xv, hrv, hx, hm⟩ := hred hE hI he₀ h₀ hr
    obtain ⟨rv', hpb, hr'⟩ := back hx
    obtain ⟨e₁, he₁, bk⟩ := plug_PE hpb hpe
    obtain ⟨-, hx₁, hw⟩ := red_PE he₁ hrv
    refine ⟨rfl, _, _, rfl, ?_, rv', bk hx₁, hr', plug_W hpb hw⟩
    rcases hm with rfl | ⟨cl, hcl, rfl⟩
    · exact hI
    · exact hI.commit hcl
  all_goals exfalso
  case alloca =>
    obtain ⟨_, h₀⟩ := hrel.plugRet ‹PlugRet _ _ _ _›
    exact not_hnode (h₀.nodes rfl).1 (fun _ _ _ hf => by cases hf)
  case allocaUB =>
    obtain ⟨_, _, h₀, -⟩ := hrel.sub ‹Plug _ _ _ _› hpe
    exact not_hnode (h₀.nodes rfl).1 (fun _ _ _ hf => by cases hf)
  case exprUB =>
    obtain ⟨_, _, h₀, he₀⟩ := hrel.sub ‹Plug _ _ _ _› hpe
    exact ‹¬ ∃ _ _, _› (hfwd hE (hI.hfwd hE) he₀ h₀ ‹RedInSlice _ _ _›)
  case exprUBSome =>
    obtain ⟨_, _, h₀, he₀⟩ := hrel.sub ‹Plug _ _ _ _› hpe
    exact hnot_redUB hE hI he₀ h₀ ‹RedUB _ _ _›
  case exprConflictUB => exact hpe.not_exprConflict (hrel.exprConflict ‹ExprConflict _›)
  case call =>
    cases ‹CallStep _ _ _ _ _ _ _ _ _ _ _› <;>
      (obtain ⟨_, _, h₀, -⟩ := hrel.sub ‹Plug _ (.op (.call _ _ _ _) _ _) _ _› hpe
       exact not_hnode (h₀.nodes rfl).1 (fun _ _ _ hf => by cases hf))
  case trap =>
    obtain ⟨_, _, h₀, -⟩ := hrel.sub ‹Plug _ _ _ _› hpe
    exact not_hnode (h₀.nodes rfl).1 (fun _ _ _ hf => by cases hf)
  case vol =>
    obtain ⟨_, _, h₀, he₀⟩ := hrel.sub ‹Plug _ _ _ _› hpe
    cases ‹VolStep _ _ _ _ _ _ _› with
    | load hvol =>
      obtain ⟨_, _, _, -, hrc⟩ := lv_readCell he₀ h₀
      simp [hrc.1] at hvol
    | store => exact not_hnode (h₀.nodes rfl).1 (fun _ _ _ hf => by cases hf)
  case volUB =>
    obtain ⟨_, _, h₀, he₀⟩ := hrel.sub ‹Plug _ _ _ _› hpe
    have hv := ‹VolRedex _ _ _›
    unfold VolRedex at hv
    split at hv
    · obtain ⟨_, _, _, -, hrc⟩ := lv_readCell he₀ h₀
      simp [hrc.1] at hv
    · exact not_hnode (h₀.nodes rfl).1 (fun _ _ _ hf => by cases hf)
    · exact hv
  case atomic =>
    obtain ⟨_, h₀⟩ := hrel.plugRet ‹PlugRet _ _ _ _›
    cases ‹AtomicStep _ _ _ _ _ _› <;> exact not_hnode (h₀.nodes rfl).1 (fun _ _ _ hf => by cases hf)
  case atomicVol =>
    obtain ⟨_, h₀⟩ := hrel.plugRet ‹PlugRet _ _ _ _›
    cases ‹AtomicVolStep _ _ _ _ _ _ _› <;> exact not_hnode (h₀.nodes rfl).1 (fun _ _ _ hf => by cases hf)
  case atomicUB | atomicVolUB | atomicHitUB =>
    obtain ⟨_, _, h₀, -⟩ := hrel.sub ‹Plug _ _ _ _› hpe
    have ha := ‹AtomicRedex _ _ _›
    unfold AtomicRedex at ha
    split at ha
    · obtain ⟨_, _, _, hf⟩ := (h₀.nodes rfl).1
      cases hf <;> simp [AtomicNodeIn] at ha
    · exact ha
  case atomicUBSome =>
    obtain ⟨_, _, h₀, -⟩ := hrel.sub ‹Plug _ _ _ _› hpe
    cases ‹AtomicUBSome _ _ _› <;> exact not_hnode (h₀.nodes rfl).1 (fun _ _ _ hf => by cases hf)
  case callUB | callPreUB | callPreCompUB =>
    obtain ⟨_, _, h₀, -⟩ := hrel.sub ‹Plug _ _ _ _› hpe
    exact not_hnode (h₀.nodes rfl).1 (fun _ _ _ hf => by cases hf)
  case exprAggUB =>
    obtain ⟨_, _, h₀, he₀⟩ := hrel.sub ‹Plug _ _ _ _› hpe
    have hagg := ‹AggNodeIn _ _ _ _ _ _›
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
  case stmtExprS | stmtExprUB =>
    obtain ⟨_, _, h₀, -⟩ := hrel.sub ‹Plug _ _ _ _› hpe
    cases h₀ with | src hf => cases hf
  case volRMW | volRMWReadConflictUB =>
    obtain ⟨_, _, h₀, -⟩ := hrel.sub ‹Plug2 _ _ _ _ _ _›.plug hpe
    cases ‹VolRMW _ _ _ _ _ _ _ _› <;> exact not_hnode (h₀.nodes rfl).1 (fun _ _ _ hf => by cases hf)
  case volRMWUB =>
    obtain ⟨_, _, h₀, -⟩ := hrel.sub ‹Plug _ _ _ _› hpe
    have hv := ‹VolRMWRedex _ _ _›
    unfold VolRMWRedex at hv
    split at hv
    all_goals first
      | exact hv
      | exact not_hnode (h₀.nodes rfl).1 (fun _ _ _ hf => by cases hf)

/-- **The real run has a step.** -/
theorem hstep_exists (hE : HCells m₀ E) (hI : HInv m₀ E m) {e : Ast.Expr} {r rv : RExpr}
    (hpe : PE ⟨L, a⟩ (hview m₀ E) e rv) (hrel : RRel E r rv) (hd : r.done = none)
    {c : ExprCont} {k : Cont} {stk : List Frame} :
    ∃ s, Step L E' log (.expr r c k a stk m) none s := by
  obtain ⟨rv₀, xv, _, hpv, ⟨e₀, he₀⟩, hrv⟩ := exists_red hpe (by rw [← hrel.done_eq]; exact hd)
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
  exact ⟨_, .exprStep (fun hc => hpe.not_exprConflict (hrel.exprConflict hc))
    (by unfold PlugRed; simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact hp) hr⟩

end

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}

/-- **An expression of the fragment through heap pointers**, with the
real memory it ends in: a real memory of the run (`HInv`). -/
theorem reach_heap_pureI (hIK : IKeep I K) {e : Ast.Expr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {M : Mem} (hc : NotAsm c) {E : List HCell} (hE : HCells M E) (hf : HFrag e) {x : Int}
    (hv : pureVal ⟨L, a⟩ (hview M E) e = some x) (hI : I (.expr (.src e) c k a stk M, log))
    (hk : ∀ M' fp, HInv M E M' → Reads fp → I (.expr (.val (.int x) fp) c k a stk M', log) →
      Reach (openLTS L E') I W Q (.expr (.val (.int x) fp) c k a stk M', log)) :
    Reach (openLTS L E') I W Q (.expr (.src e) c k a stk M, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src e) c k a stk M) rfl
    (fun r m' => HInv M E m' ∧ ∃ rv, PE ⟨L, a⟩ (hview M E) e rv ∧ RRel E r rv) VerifiedCC.Logic.W
    ?_ ?_ ?_ hI ?_ _ M ⟨.refl M E, _, .src (.inl (by simp [hv])), .src hf⟩
  · rintro r m' ⟨hI', -⟩; exact Kept.of_blocks hI'.blocks (Nat.le_of_eq hI'.next.symm)
  · rintro r m' ⟨hI', rv, hpe, hrel⟩ hd; exact hstep_exists hE hI' hpe hrel hd
  · rintro r m' ⟨hI', rv, hpe, hrel⟩ hd l s hs
    obtain ⟨hl, r', m'', rfl, hI'', rv', hpe', hrel', hw⟩ := hstep hE hI' hpe hrel hd hc hs
    exact ⟨hl, r', m'', rfl, ⟨hI'', rv', hpe', hrel'⟩, by rw [hrel.W_eq, hrel'.W_eq]; exact hw⟩
  · rintro r m' ⟨hI', rv, hpe, hrel⟩ hd hI''
    obtain ⟨v, fp, hv', hfp, rfl⟩ := hpe.done_val (hrel.done_of hd) (by simp [hv])
    rw [hv] at hv'; cases hv'
    cases hrel with
    | val _ => exact hk m' fp hI' hfp hI''

/-- **An expression of the fragment through heap pointers**: it runs to
the value the pure layer gives it in the view (`hview M E`), silently,
in a memory that is `M` with other choices, made only in the cells'
classes. -/
theorem reach_heap_pure (hIK : IKeep I K) {e : Ast.Expr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {M : Mem} (hc : NotAsm c) {E : List HCell} (hE : HCells M E) (hf : HFrag e) {x : Int}
    (hv : pureVal ⟨L, a⟩ (hview M E) e = some x) (hI : I (.expr (.src e) c k a stk M, log))
    (hk : ∀ M' fp, HeapFrame M M' [] → M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f }) →
      ChoicesFromL M M' E → HCells M' E → Reads fp →
      I (.expr (.val (.int x) fp) c k a stk M', log) →
      Reach (openLTS L E') I W Q (.expr (.val (.int x) fp) c k a stk M', log)) :
    Reach (openLTS L E') I W Q (.expr (.src e) c k a stk M, log) :=
  reach_heap_pureI hIK hc hE hf hv hI fun M' fp hI' hfp hI'' =>
    hk M' fp hI'.frame hI'.blocks hI'.eq hI'.choices (hI'.cells hE) hfp hI''

end

end VerifiedCC.Logic.VCG
