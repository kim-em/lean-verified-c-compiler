import TrackerTheorems.VCG.AmbExprInv
import TrackerTheorems.VCG.AmbDispatch
import TrackerTheorems.VCG.AmbHeld

namespace VerifiedCC.Logic.VCG
open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open TrackerTheorems.Run

/-! ### The reduct of a fragment redex is of the fragment -/

theorem exprOK_mk (n ty cat loc) : ExprOK (.mk n ty cat loc) = NodeOK' n := by
  simp only [ExprOK, VerifiedCC.Frontend.Slice.Expr.anyNode, NodeOK', Bool.not_or, Bool.not_not]

theorem nodeOK'_kids {n : ExprNode} (hn : NodeOK' n = true) : VerifiedCC.Frontend.Slice.ExprNode.anyKid (fun n => !NodeOK n) n = false := by
  simp only [NodeOK', Bool.and_eq_true, Bool.not_eq_true'] at hn; exact hn.2

theorem kidsOf_frag {n : ExprNode} {es : List Ast.Expr} (hk : kidsOf n = some es) (hn : NodeOK' n = true) :
    rfragList (es.map .src) = true := by
  have ha := nodeOK'_kids hn
  have hn₁ : NodeOK n = true := by simp only [NodeOK', Bool.and_eq_true] at hn; exact hn.1
  cases n <;> (try simp [NodeOK] at hn₁) <;> (clear hn hn₁; simp only [kidsOf, Option.some.injEq, reduceCtorEq] at hk) <;>
    (try subst hk) <;> simp_all [VerifiedCC.Frontend.Slice.ExprNode.anyKid, rfragList, rfragOK, ExprOK]

theorem nodeOK_of_vmStride {n : ExprNode} {sz} (h : vmStride n = some sz) : NodeOK n = false := by
  cases n <;> simp_all [vmStride, NodeOK]

set_option maxHeartbeats 4000000 in
theorem Red.frag {X : Ctx} {r m r' m'} (h : Red X r m r' m') (hf : rfragOK r = true) : rfragOK r' = true := by
  cases h
  all_goals (try (simp_all [rfragOK, rfragList]; done))
  all_goals (try (have := nodeOK_of_frag hf; simp [NodeOK] at this; done))
  all_goals (try (simp [rfragOK, ExprOK, VerifiedCC.Frontend.Slice.Expr.anyNode, VerifiedCC.Frontend.Slice.ExprNode.anyKid, NodeOK] at hf; done))
  all_goals (try (split <;> simp_all [rfragOK, rfragList, NodeOK', ExprOK, VerifiedCC.Frontend.Slice.ExprNode.anyKid]; done))
  all_goals (try (simp_all [rfragOK, rfragList, NodeOK', ExprOK, VerifiedCC.Frontend.Slice.Expr.anyNode, VerifiedCC.Frontend.Slice.ExprNode.anyKid]; done))
  case unfold =>
    rw [rfragOK, exprOK_mk] at hf
    simp only [rfragOK, hf, Bool.true_and]
    exact kidsOf_frag ‹_› hf
  case vmUnfold =>
    rw [rfragOK, exprOK_mk] at hf
    have := nodeOK_of_vmKids ‹_›
    simp [NodeOK', this] at hf
  case vmStride =>
    have := nodeOK_of_frag hf
    rw [nodeOK_of_vmStride ‹_›] at this; cases this
  case pendLift =>
    simp only [rfragOK, Bool.and_eq_true] at hf ⊢
    have hk := rfragList_get ‹_› hf.2
    simp only [rfragOK] at hk
    exact ⟨hf.1, rfragList_set hf.2 hk⟩
  all_goals
    have hn := nodeOK'_of_op hf
    have hk := nodeOK'_kids hn
    simp only [VerifiedCC.Frontend.Slice.ExprNode.anyKid, Bool.or_eq_false_iff] at hk
    (try split) <;> simp [rfragOK, hn, ExprOK, hk]


/-! ### Evaluation positions and redexes of the fragment -/

theorem plugRed_plug {e r r' e' : RExpr} (hf : rfragOK e = true) (h : PlugRed e r r' e') : Plug e r r' e' := by
  unfold PlugRed at h
  split at h
  · rename_i hb
    exfalso
    cases r <;> (try simp [RExpr.isBuiltin] at hb)
    rename_i n ty kids
    cases n <;> (try simp at hb)
    exact plugRet_builtin h hf
  · exact h

theorem plug_plugRed {e r r' e' : RExpr} (hf : rfragOK r = true) (h : Plug e r r' e') : PlugRed e r r' e' := by
  unfold PlugRed
  split
  · rename_i hb
    exfalso
    cases r <;> (try simp [RExpr.isBuiltin] at hb)
    rename_i n ty kids
    cases n <;> (try simp at hb)
    simp [rfragOK, NodeOK', NodeOK] at hf
  · exact h

theorem Plug.refill {e r x e₁ : RExpr} (h : Plug e r x e₁) (y : RExpr) : ∃ e₂, Plug e r y e₂ := by
  induction h with
  | here => exact ⟨y, .here⟩
  | kid hi _ ih => obtain ⟨_, h₂⟩ := ih; exact ⟨_, .kid hi h₂⟩
  | seqd _ ih => obtain ⟨_, h₂⟩ := ih; exact ⟨_, .seqd h₂⟩
  | pend _ ih => obtain ⟨_, h₂⟩ := ih; exact ⟨_, .pend h₂⟩

/-- `ERel.plug`, the result related at an extended ghost (`PLift`), and
the view's position refillable with anything. -/
theorem ERel.plugL {K : KG} {M : Mem} {e r r' e' : RExpr} (hp : Plug e r r' e') :
    ∀ {ev}, ERel K M e ev → ∃ rv, ERel K M r rv ∧ (∀ x, ∃ ev₁, Plug ev rv x ev₁) ∧
      ∀ {K' M' rv'}, PLift K M K' M' → ERel K' M' r' rv' → ∃ ev', Plug ev rv rv' ev' ∧ ERel K' M' e' ev' := by
  induction hp with
  | here => intro ev h; exact ⟨ev, h, fun x => ⟨x, .here⟩, fun _ h' => ⟨_, .here, h'⟩⟩
  | @kid n ty kids i k r r' k' hi _ ih =>
    intro ev h
    cases h with
    | op _ _ hs =>
      obtain ⟨kv, hkv, hk⟩ := hs.get hi
      obtain ⟨rv, hr, hre, hback⟩ := ih hk
      refine ⟨rv, hr, fun x => ?_, fun hM h' => ?_⟩
      · obtain ⟨_, hp₁⟩ := hre x; exact ⟨_, .kid hkv hp₁⟩
      · obtain ⟨kv', hp', hk'⟩ := hback hM h'
        exact ⟨_, .kid hkv hp', .op n ty (ERels.set (PKeep.refl _ _) (ERels.pkeep hM hs) hk' i)⟩
  | @seqd n ty fp e r r' e' _ ih =>
    intro ev h
    cases h with
    | seqd _ _ _ he =>
      obtain ⟨rv, hr, hre, hback⟩ := ih he
      refine ⟨rv, hr, fun x => ?_, fun hM h' => ?_⟩
      · obtain ⟨_, hp₁⟩ := hre x; exact ⟨_, .seqd hp₁⟩
      · obtain ⟨ev', hp', he'⟩ := hback hM h'
        exact ⟨_, .seqd hp', .seqd n ty fp he'⟩
  | @pend st e r r' e' _ ih =>
    intro ev h
    cases h with
    | pend hs he =>
      obtain ⟨rv, hr, hre, hback⟩ := ih he
      refine ⟨rv, hr, fun x => ?_, fun hM h' => ?_⟩
      · obtain ⟨_, hp₁⟩ := hre x; exact ⟨_, .pend hp₁⟩
      · obtain ⟨ev', hp', he'⟩ := hback hM h'
        exact ⟨_, .pend hp', .pend (hs.pkeep hM) he'⟩

theorem erel_loc1r {K : KG} {M : Mem} {n : ExprNode} {ty : QualType} {pv : Ptr} {fp : Footprint} {r : RExpr}
    (h : ERel K M r (.op n ty [.loc pv fp])) : ∃ p, r = .op n ty [.loc p fp] ∧ PRel K M p pv := by
  cases h with
  | op _ _ hs => cases hs with
    | cons h₁ h₂ => cases h₂; cases h₁ with
      | loc _ hp => exact ⟨_, rfl, hp⟩

theorem erel_locvalr {K : KG} {M : Mem} {n : ExprNode} {ty : QualType} {pv : Ptr} {vv : Val} {f₁ f₂ : Footprint}
    {r : RExpr} (h : ERel K M r (.op n ty [.loc pv f₁, .val vv f₂])) :
    ∃ p u, r = .op n ty [.loc p f₁, .val u f₂] ∧ PRel K M p pv := by
  cases h with
  | op _ _ hs => cases hs with
    | cons h₁ h₂ => cases h₂ with
      | cons h₃ h₄ =>
        cases h₄
        cases h₁ with
        | loc _ hp =>
          rcases h₃.val_r with ⟨u, rfl, -⟩ | ⟨bs, _, rfl, -, -⟩ <;> exact ⟨_, _, rfl, hp⟩

theorem ERel.nullptrRedex' {K : KG} {M : Mem} {r rv : RExpr} (h : ERel K M r rv) (hn : NullptrRedex rv) :
    NullptrRedex r := by
  unfold NullptrRedex at hn
  split at hn
  · obtain ⟨_, rfl, -⟩ := erel_loc1r h; exact hn
  · obtain ⟨_, _, rfl, -⟩ := erel_locvalr h; exact hn
  · exact hn.elim

theorem erel_accessed' {K : KG} {M : Mem} {r rv : RExpr} (h : ERel K M r rv) (hf : rfragOK r = true) {pv : Ptr}
    {t : QualType} {e : Option Ast.Expr} (ha : accessed rv = some (pv, t, e)) :
    ∃ p, accessed r = some (p, t, e) ∧ PRel K M p pv := by
  unfold accessed at ha
  split at ha <;> (try cases ha) <;>
    first
    | (obtain ⟨p, rfl, hp⟩ := erel_loc1r h; exact ⟨p, by simp [accessed], hp⟩)
    | (obtain ⟨p, u, rfl, hp⟩ := erel_locvalr h; exact ⟨p, by simp [accessed], hp⟩)
    | (obtain ⟨ks, rfl⟩ := erel_op_inv' h; simp [rfragOK, NodeOK', NodeOK] at hf)

theorem pendRedex_of_erel {K : KG} {M : Mem} {r rv : RExpr} (h : ERel K M r rv) (hp : PendRedex rv) : PendRedex r := by
  obtain ⟨n, ty, p, f₁, r₀, l, rfl, hl, hd⟩ := hp
  cases h with
  | op _ _ hs => cases hs with
    | cons h₁ hs => cases hs with
      | cons h₂ hs =>
        cases hs
        cases h₁ with
        | loc _ _ => exact ⟨n, ty, _, f₁, _, l, rfl, hl, h₂.done.symm.trans hd⟩

theorem pendRedex_slice {T : Target} {es : Array EnumInfo} {r : RExpr} (hp : PendRedex r)
    (hs : RedInSlice T es r ∨ NullptrRedex r) : False := by
  obtain ⟨n, ty, p, f₁, r₀, l, rfl, hl, hd⟩ := hp
  rcases hs with hs | hs
  · have := hs.1 r₀ (by simp); simp [hd] at this
  · cases n <;> simp [compoundLhs] at hl <;> simp [NullptrRedex] at hs

theorem nodeOK_aggNodeIn {T : Target} {cs : Array Composite} {es : Array EnumInfo} {n : ExprNode} {ty : QualType}
    {kids : List RExpr} (hn : NodeOK n = true) (h : AggNodeIn T cs es n ty kids) : False := by
  unfold AggNodeIn at h
  split at h
  · obtain ⟨-, -, ⟨c, hc⟩, -⟩ := h; simp [NodeOK, hc, NotComposite] at hn
  · obtain ⟨⟨c, hc⟩, -⟩ := h; simp [NodeOK, hc, NotComposite] at hn
  · simp [NodeOK] at hn
  · exact h.elim

/-! ### Placements of the view's memories -/

theorem consistent_update' {m : Mem} {pl : BlockId → Nat} {b : BlockId} {blk blk' : Block} (hc : Consistent m pl)
    (hb : m.blocks b = some blk) (hs : blk'.size = blk.size) (ha : blk'.align = blk.align) (hfit : blk'.Fits)
    (hd : ∀ a, blk'.addr = some a → pl b = a)
    (hbo : blk'.born = blk.born) (hdi : blk'.died = blk.died) : Consistent (m.update b blk') pl := by
  have hov : ∀ x, (lifetimesOverlap blk' x ↔ lifetimesOverlap blk x) ∧ (lifetimesOverlap x blk' ↔ lifetimesOverlap x blk) := by
    intro x; simp [lifetimesOverlap, hbo, hdi]
  refine ⟨fun b₁ blk₁ h => ?_, fun b₁ b₂ blk₁ blk₂ hne h₁ h₂ ho ho' => ?_, hc.2.2⟩
  · simp only [Mem.update] at h
    split at h
    · subst b₁; cases h; obtain ⟨h1, h2, -, -⟩ := hc.1 b blk hb
      exact ⟨by rw [ha]; exact h1, h2, hfit, hd⟩
    · exact hc.1 b₁ blk₁ h
  · simp only [Mem.update] at h₁ h₂
    split at h₁ <;> split at h₂
    · subst_vars; exact absurd rfl hne
    · subst b₁; cases h₁; rw [hs]
      exact hc.2.1 _ _ _ _ hne hb h₂ ((hov _).1.mp ho) ((hov _).2.mp ho')
    · subst b₂; cases h₂; rw [hs]
      exact hc.2.1 _ _ _ _ hne h₁ hb ((hov _).2.mp ho) ((hov _).1.mp ho')
    · exact hc.2.1 _ _ _ _ hne h₁ h₂ ho ho'

theorem consistent_addr {m : Mem} {pl : BlockId → Nat} {b : BlockId} {blk : Block} (hc : Consistent m pl)
    (hb : m.blocks b = some blk) (hab : pl b + blk.size ≤ addrBound) :
    Consistent (m.update b { blk with addr := some (pl b) }) pl := by
  obtain ⟨-, -, hf, -⟩ := hc.1 b blk hb
  refine consistent_update' hc hb rfl rfl ⟨hf.1, hf.2.1, fun a ha => ?_⟩ (fun a ha => ?_) rfl rfl
  · simp only [Option.mem_def, Option.some.injEq] at ha; subst ha; exact hab
  · simp only [Option.some.injEq] at ha; exact ha

theorem consistent_reveal {m m₁ : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m₁ a) (hc : ∃ pl, Consistent m pl) :
    ∃ pl, Consistent m₁ pl := by
  cases h with
  | known => exact hc
  | fresh hb _ _ hv =>
    obtain ⟨-, -, hab, -, pl, hpl, rfl⟩ := hv
    exact ⟨pl, consistent_addr hpl.1 hb hab⟩

theorem consistent_revealDead {m m₁ : Mem} {p : Ptr} (h : RevealDead m p m₁) (hc : ∃ pl, Consistent m pl) :
    ∃ pl, Consistent m₁ pl := by
  cases h with
  | known => exact hc
  | fresh hb _ _ hv =>
    obtain ⟨-, -, hab, pl, hpl, rfl⟩ := hv
    exact ⟨pl, consistent_addr hpl.1 hb hab⟩
  | none => exact hc
  | other => exact hc

theorem consistent_revealMore {m m₁ : Mem} (h : RevealMore m m₁) (hc : ∃ pl, Consistent m pl) :
    ∃ pl, Consistent m₁ pl := by
  induction h with
  | refl => exact hc
  | step hr _ ih => exact ih (consistent_reveal hr hc)
  | dead hr _ ih => exact ih (consistent_revealDead hr hc)

theorem consistent_pickAt {m m₁ : Mem} {b off : Nat} {xs : List (BitVec 8)} (h : PickAt m b off xs m₁)
    (hc : ∃ pl, Consistent m pl) : ∃ pl, Consistent m₁ pl := by
  obtain ⟨pl, hc⟩ := hc
  cases h with
  | mk hb _ _ _ =>
    obtain ⟨-, -, hf, hd⟩ := hc.1 b _ hb
    exact ⟨pl, consistent_update' hc hb rfl rfl hf hd rfl rfl⟩

theorem consistent_viewPick {V V₁ : Mem} (h : ViewPick V V₁) (hc : ∃ pl, Consistent V pl) :
    ∃ pl, Consistent V₁ pl := by
  rcases h with h | ⟨V₀, b, off, xs, h₁, h₂⟩
  · exact consistent_revealMore h hc
  · exact consistent_pickAt h₂ (consistent_revealMore h₁ hc)

/-! ### The dispatcher's premises from `HeldLen` and a consistent placement -/

section
variable {K : KG} {X : Ctx}

theorem heldSize_of {r : RExpr} (hh : HeldLen X r) (hf : rfragOK r = true) : HeldSize X r := by
  intro n ty p f₁ y f₂ bs l c al e h₁ h₂
  subst e; exact HeldLen.compoundHeld hh hf h₁ h₂

theorem sim_at {r M r' M'} (hs : Red X r M r' M') (hf : rfragOK r = true) (hh : HeldLen X r)
    (hc : ∃ pl, Consistent M pl) : RedSim K X r M r' M' :=
  red_sim hs (fun _ => placement_of_consistent hc)
    (fun _ _ _ _ _ _ _ _ _ e h₃ h₄ => by subst e; exact HeldLen.defer hh hf h₃ h₄) (heldSize_of hh hf)

theorem prog_at {rv V rv' V'} (hs : Red X rv V rv' V') (hf : rfragOK rv = true) (hh : HeldLen X rv)
    (hc : ∃ pl, Consistent V pl) (hamb : ∀ p q, PtrRelRedex rv p q → AmbPair K V p q) (hpd : ¬ PendRedex rv) :
    RedProg K X rv V :=
  red_prog hs (fun _ => placement_of_consistent hc) hamb
    (fun _ _ _ _ _ _ _ _ _ e h₃ h₄ => by subst e; exact HeldLen.defer hh hf h₃ h₄) (heldSize_of hh hf)
    (fun h => absurd h hpd)

/-- **What a view's undefined redex of the fragment is**, but a compound
assignment's early read (`PendRedex`): of the slice, a `nullptr_t`
access, or a non-volatile access of an aggregate in a volatile object
(`RedUB.volAgg`). -/
theorem redUB_cls {rv V} (hub : RedUB X rv V) (hf : rfragOK rv = true) (hpd : ¬ PendRedex rv) :
    RedInSlice X.L.target (X.L.enums X.act.unit) rv ∨ NullptrRedex rv ∨
    ∃ p t e c n al b off blk, accessed rv = some (p, t, e) ∧ t.quals.volatile = false ∧
      ¬ VolIn (X.L.comps X.act.unit) t ∧ t.ty = .composite c ∧
      objSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) t.ty = some n ∧
      objAlign X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) t.ty = some al ∧
      V.Resolve (V.norm p) n al b off ∧
      (∀ l q ty kids, rv = .op (.assign l q) ty kids → LaidOut X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) t.ty) ∧
      V.blocks b = some blk ∧ VolTouchAgg X e blk off n := by
  induction hub with
  | placed _ h₂ _ => exact .inl h₂
  | picked _ _ _ h₄ _ => exact .inl h₄
  | nullptrAccess h₁ _ _ => exact .inr (.inl h₁)
  | volObj _ _ _ _ _ _ _ h₈ => rcases h₈ with h | h; exact .inl h; exact .inr (.inl h)
  | volAgg h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ => exact .inr (.inr ⟨_, _, _, _, _, _, _, _, _, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩)
  | earlyRead h₁ _ _ _ h₅ => exact absurd ⟨_, _, _, _, _, _, rfl, h₁, h₅⟩ hpd
  | earlyVolObj h₁ _ _ _ h₅ => exact absurd ⟨_, _, _, _, _, _, rfl, h₁, h₅⟩ hpd
  | @held n ty p f₁ y f₂ bs m l c al b off blk h₁ h₂ _ _ _ ih =>
    have hn : NodeOK' n = true := nodeOK'_of_op hf
    rcases ih (by simp [rfragOK, rfragList, hn]) (fun hp => by
        obtain ⟨_, _, _, _, r₀, _, e, _, hd⟩ := hp; cases e; simp [RExpr.done] at hd) with
      hs | hs | ⟨_, t, _, _, _, _, _, _, _, ha, -, -, ht, -⟩
    · exact .inl ⟨by simp [RExpr.done], hs.2⟩
    · exfalso; cases n <;> simp [compoundLhs] at h₁ <;> simp [NullptrRedex] at hs
    · exfalso
      cases n <;> simp [compoundLhs] at h₁ <;> subst h₁ <;> simp [accessed] at ha <;>
        obtain ⟨-, rfl, -⟩ := ha <;> simp [accessOf, chunkOf, ht] at h₂
  | @fcompoundBack o k l r ct tc fc fe ty p y f₁ f₂ m c al b off m₁ x m₂ a f z _ _ _ _ _ h₆ _ _ =>
    exfalso
    have := nodeOK_of_frag hf
    simp only [NodeOK, Bool.and_eq_true] at this
    cases k <;> simp [IntArith] at this <;> simp [arithFltOf] at h₆
  | _ =>
    exfalso
    first
    | (simp_all [rfragOK, rfragList, NodeOK', NodeOK, ConvOK]; done)
    | (rw [bfRedex_not_frag ‹_›] at hf; cases hf)
    | (rw [vaAccessed_not_frag ‹_›] at hf; cases hf)
end

/-- Close a goal whose step needs a redex outside the fragment. -/
macro "frag_vac " h:term : tactic =>
  `(tactic| (exfalso; first
    | exact plug_builtin ‹_› $h
    | exact plugRet_builtin ‹_› $h
    | exact plug_call ‹_› $h
    | exact callStep_frag ‹_› $h
    | exact plug_stmtExpr ‹_› $h
    | exact plug_volStep ‹_› ‹_› $h
    | exact plug_volRedex ‹_› ‹_› $h
    | exact plugRet_atomicStep ‹_› ‹_› $h
    | exact plugRet_atomicVolStep ‹_› ‹_› $h
    | exact plug_atomicRedex ‹_› ‹_› $h
    | exact plug_atomicUBSome ‹_› ‹_› $h
    | exact plug2_volRMW ‹_› ‹_› $h
    | exact plug_volRMWRedex ‹_› ‹_› $h))

set_option maxHeartbeats 1000000 in
theorem expr_sim {K : KG} {L : Linked} {E : EnvSpec} {log : List Event} {e ev : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk stkv : List Frame} {m mv : Mem} (h : MRel K m mv) (he : ERel K m e ev)
    (hf : rfragOK e = true ∧ ECOK c = true ∧ ContOK k = true)
    (hsc : ScopeOK m k) (hty : ContTy (TyOK L a.unit) k) (hc : ECTy c)
    (hhl : HeldLen ⟨L, a⟩ e) (hmi : MInv m)
    (hamb : ∀ V₁, (V₁ = mv ∨ ViewPick mv V₁) → ∀ rv rv' ev', Plug ev rv rv' ev' → ∀ p q, PtrRelRedex rv p q →
      AmbPair K V₁ p q)
    {l : Option Event} {s' : State} (hs : Step L E log (.expr e c k a stk m) l s')
    (hnub : ∀ l sv', Step L E log (.expr ev c k a stkv mv) l sv' → sv' ≠ .wrong) :
    ∃ K', K.Ext m K' ∧ ∃ sv', Step L E log (.expr ev c k a stkv mv) l sv' ∧ StRel K' s' sv' ∧ SFragS s' := by
  have hcv : ∃ pl, Consistent mv pl := by
    obtain ⟨pl, hpl⟩ := placement_of_consistent hmi.consistent
    exact ⟨pl, ((h.placement_iff pl).mp hpl).1⟩
  cases hs
  all_goals (try (exfalso; simp_all [ECOK]; done))
  all_goals (try (frag_vac hf.1; done))
  case exprStep =>
    have hred := ‹Red _ _ _ _ _›
    have hp := plugRed_plug hf.1 ‹PlugRed _ _ _ _›
    have hnc := ‹¬ ExprConflict _›
    have hfr := (Plug.frag hp hf.1).1
    obtain ⟨rv, hr, hre, hback⟩ := ERel.plugL hp he
    have hhr := hhl.of_plug hp
    have hfrv : rfragOK rv = true := hr.frag ▸ hfr
    obtain ⟨K', rv', V', hx, hrv, hM', hE', hl⟩ := sim_at hred hfr hhr hmi.consistent mv rv h hr hfr
      (fun hub => by obtain ⟨x, hx⟩ := hre rv; exact hnub _ _ (Step.exprUBSome hx hub) rfl)
      (fun hsl => by
        refine Classical.byContradiction fun hno => ?_
        obtain ⟨x, hx⟩ := hre rv
        exact hnub _ _ (Step.exprUB hx hsl hno) rfl)
    obtain ⟨ev', hpv, hev'⟩ := hback hl hE'
    refine ⟨K', hx, _, Step.exprStep (fun hc => hnc (he.exprConflict.mp hc)) (plug_plugRed hfrv hpv) hrv,
      StRel.expr hM' hev', ?_⟩
    exact ⟨(Plug.frag hp hf.1).2 (Red.frag hred hfr), hf.2⟩
  all_goals refine ⟨K, KG.Ext.refl _ _, ?_⟩
  case exprUB =>
    have hp := ‹Plug e _ _ _›
    have hsl := ‹RedInSlice _ _ _›
    have hno := ‹¬ ∃ r'' m', Red _ _ m r'' m'›
    have hfr := (Plug.frag hp hf.1).1
    obtain ⟨rv, hr, hre, -⟩ := ERel.plugL hp he
    have hfrv : rfragOK rv = true := hr.frag ▸ hfr
    have hhrv := hr.heldLen (hhl.of_plug hp)
    obtain ⟨x, hx⟩ := hre rv
    have hslv := hr.redInSlice hsl
    refine ⟨_, Step.exprUB hx hslv ?_, StRel.wrong, trivial⟩
    rintro ⟨rv', V', hst⟩
    obtain ⟨_, _, hst'⟩ := prog_at hst hfrv hhrv hcv (hamb _ (.inl rfl) _ _ _ hx)
      (fun hpd => pendRedex_slice hpd (.inl hslv)) _ _ h hr hfr
    exact hno ⟨_, _, hst'⟩
  case exprUBSome =>
    have hp := ‹Plug e _ _ _›
    have hub := ‹RedUB _ _ m›
    have hfr := (Plug.frag hp hf.1).1
    obtain ⟨rv, hr, hre, -⟩ := ERel.plugL hp he
    have hfrv : rfragOK rv = true := hr.frag ▸ hfr
    have hhr := hhl.of_plug hp
    have hhrv := hr.heldLen hhr
    obtain ⟨x, hx⟩ := hre rv
    refine ⟨_, Step.exprUBSome hx (redUB_sim hub h hr hfr ?_ (heldSize_of hhr hfr)), StRel.wrong, trivial⟩
    intro V₁ rv' V' hvp hs hst
    exact prog_at hst hfrv hhrv (consistent_viewPick hvp hcv) (hamb V₁ (.inr hvp) _ _ _ hx)
      (fun hpd => pendRedex_slice hpd hs)
  case exprConflictUB => exact ⟨_, Step.exprConflictUB (he.exprConflict.mpr ‹_›), StRel.wrong, trivial⟩
  case exprAggUB =>
    exact (nodeOK_aggNodeIn (nodeOK_of_frag (Plug.frag ‹Plug e _ _ _› hf.1).1) ‹_›).elim
  case discardV =>
    obtain ⟨vv, rfl, -⟩ := erel_val_inv he
    exact ⟨_, Step.discardV, StRel.stmt h, by simp_all [SFragS, sfragOK]⟩
  case discardL =>
    cases he
    exact ⟨_, Step.discardL, StRel.stmt h, by simp_all [SFragS, sfragOK]⟩
  case forStepV =>
    obtain ⟨vv, rfl, -⟩ := erel_val_inv he
    exact ⟨_, Step.forStepV, StRel.stmt h, by simp_all [SFragS, sfragOK, ECOK]⟩
  case iteV =>
    obtain ⟨vv, rfl, hr⟩ := erel_val_inv he
    have ht := truth_rv h (erel_val_rv hr)
    refine ⟨_, Step.iteV (ht.trans ‹_›), StRel.stmt h, ?_⟩
    simp only [SFragS, ECOK, Bool.and_eq_true] at hf ⊢; split <;> simp_all [sfragOK]
  case whileV =>
    obtain ⟨vv, rfl, hr⟩ := erel_val_inv he
    have ht := truth_rv h (erel_val_rv hr)
    refine ⟨_, Step.whileV (ht.trans ‹_›), ?_, ?_⟩ <;> split
    all_goals first | exact StRel.stmt h | simp_all [SFragS, ECOK, sfragOK, ContOK]
  case doV =>
    obtain ⟨vv, rfl, hr⟩ := erel_val_inv he
    have ht := truth_rv h (erel_val_rv hr)
    refine ⟨_, Step.doV (ht.trans ‹_›), ?_, ?_⟩ <;> split
    all_goals first | exact StRel.stmt h | simp_all [SFragS, ECOK, ContOK, sfragOK]
  case forV =>
    obtain ⟨vv, rfl, hr⟩ := erel_val_inv he
    have ht := truth_rv h (erel_val_rv hr)
    refine ⟨_, Step.forV (ht.trans ‹_›), ?_, ?_⟩ <;> split
    all_goals first | exact StRel.stmt h | simp_all [SFragS, ECOK, ContOK, sfragOK]
  case condUB =>
    obtain ⟨vv, rfl, hr⟩ := erel_val_inv he
    have ht := truth_rv h (erel_val_rv hr)
    exact absurd rfl (hnub _ _ (Step.condUB ‹_› (ht.trans ‹_›)))
  case retV =>
    obtain ⟨vv, rfl, hr⟩ := erel_val_inv he
    have hv := erel_val_rv hr
    exact ⟨_, Step.retV (fun e => ‹_ → _› (hv.void.mp e)), StRel.ret h hv, by simp_all [SFragS]⟩
  case retMissingUB =>
    obtain ⟨vv, rfl, hr⟩ := erel_val_inv he
    have hv := erel_val_rv hr
    have := hv.void.mpr rfl; subst this
    exact absurd rfl (hnub _ _ (Step.retMissingUB ‹_›))
  case initV =>
    obtain ⟨vv, rfl, hr⟩ := erel_val_inv he
    have hacc := ‹accessOf _ _ _ = some _›
    have hi := ‹m.Initialise _ _ _ _ _ _ _›
    obtain ⟨bs, hen⟩ : ∃ bs, Mem.encode _ _ = some bs := by cases hi with | mk _ _ he' => exact ⟨_, he'⟩
    have hv := (erel_val_rv hr).vrel hen
    obtain ⟨mv', hi', h'⟩ := h.initialise (plIff K) hv hi
    exact ⟨_, Step.initV hacc hc.1 hi', StRel.stmt h', by simp_all [SFragS, sfragOK]⟩
  case initUB =>
    obtain ⟨vv, rfl, hr⟩ := erel_val_inv he
    have hacc := ‹accessOf _ _ _ = some _›
    have hno := ‹¬ ∃ m', m.Initialise _ _ _ _ _ _ m'›
    refine absurd rfl (hnub _ _ (Step.initUB hacc fun ⟨mv', hi'⟩ => hno ?_))
    obtain ⟨bs, hen⟩ : ∃ bs, Mem.encode _ vv = some bs := by cases hi' with | mk _ _ he' => exact ⟨_, he'⟩
    have hv := (erel_val_rv hr).vrel' hen
    exact h.initialise' (plIff K) hv hi'
  case initVol => obtain ⟨h₁, -, -⟩ := hc; simp_all
  case initVolUB => obtain ⟨h₁, -, -⟩ := hc; simp_all
  case initVolCplxUB => obtain ⟨h₁, -, -⟩ := hc; simp_all
  case initAggV => obtain ⟨-, h₁, -⟩ := hc; exact absurd ‹_› (h₁ _)
  case initAggUB => obtain ⟨-, h₁, -⟩ := hc; exact absurd ‹_› (h₁ _)
  case initNullptr => obtain ⟨-, -, h₁⟩ := hc; exact absurd ‹_› h₁
  case initNullptrUB => obtain ⟨-, -, h₁⟩ := hc; exact absurd ‹_› h₁
set_option maxHeartbeats 1000000 in
theorem expr_prog {K : KG} {L : Linked} {E : EnvSpec} {log : List Event} {e ev : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk stkv : List Frame} {m mv : Mem} (h : MRel K m mv) (he : ERel K m e ev)
    (hf : rfragOK e = true ∧ ECOK c = true ∧ ContOK k = true) (hc : ECTy c)
    (hhl : HeldLen ⟨L, a⟩ e) (hmi : MInv m)
    (hamb : ∀ rv rv' ev', Plug ev rv rv' ev' → ∀ p q, PtrRelRedex rv p q → AmbPair K mv p q)
    (hpend : ∀ r rv' e', Plug e r rv' e' → PendRedex r → ∃ l s', Step L E log (.expr e c k a stk m) l s')
    {l : Option Event} {sv' : State} (hs : Step L E log (.expr ev c k a stkv mv) l sv') :
    ∃ l s', Step L E log (.expr e c k a stk m) l s' := by
  have hfv : rfragOK ev = true := he.frag ▸ hf.1
  have hcv : ∃ pl, Consistent mv pl := by
    obtain ⟨pl, hpl⟩ := placement_of_consistent hmi.consistent
    exact ⟨pl, ((h.placement_iff pl).mp hpl).1⟩
  have hreal : ∀ r x e₁, Plug e r x e₁ → (¬ ExprConflict e → ¬ (∃ r'' m', Red ⟨L, a⟩ r m r'' m') → ¬ PendRedex r →
      ∃ l s', Step L E log (.expr e c k a stk m) l s') → ∃ l s', Step L E log (.expr e c k a stk m) l s' := by
    intro r x e₁ hp hk
    by_cases hc : ExprConflict e
    · exact ⟨_, _, Step.exprConflictUB hc⟩
    by_cases hst : ∃ r'' m', Red ⟨L, a⟩ r m r'' m'
    · obtain ⟨r'', m', hred⟩ := hst
      obtain ⟨e₂, hp₂⟩ := Plug.refill hp r''
      exact ⟨_, _, Step.exprStep hc (plug_plugRed (Plug.frag hp hf.1).1 hp₂) hred⟩
    by_cases hpd : PendRedex r
    · exact hpend _ _ _ hp hpd
    exact hk hc hst hpd
  cases hs
  all_goals (try (exfalso; simp_all [ECOK]; done))
  all_goals (try (frag_vac hfv; done))
  case exprStep =>
    have hp := plugRed_plug hfv ‹PlugRed _ _ _ _›
    have hred := ‹Red _ _ _ _ _›
    obtain ⟨r, e', hp', hr⟩ := he.plug_ex' hp
    have hfr := (Plug.frag hp' hf.1).1
    have hfrv := (Plug.frag hp hfv).1
    refine hreal _ _ _ hp' fun _ hst hpd => absurd ?_ hst
    exact prog_at hred hfrv (hr.heldLen (hhl.of_plug hp')) hcv (hamb _ _ _ hp)
      (fun h => hpd (pendRedex_of_erel hr h)) _ _ h hr hfr
  case exprUB =>
    have hp := ‹Plug ev _ _ _›
    have hsl := ‹RedInSlice _ _ _›
    obtain ⟨r, e', hp', hr⟩ := he.plug_ex' hp
    exact hreal _ _ _ hp' fun _ hst _ => ⟨_, _, Step.exprUB hp' (hr.redInSlice' hsl) hst⟩
  case exprUBSome =>
    have hp := ‹Plug ev _ _ _›
    have hub := ‹RedUB _ _ mv›
    obtain ⟨r, e', hp', hr⟩ := he.plug_ex' hp
    have hfr := (Plug.frag hp' hf.1).1
    have hfrv := (Plug.frag hp hfv).1
    refine hreal _ _ _ hp' fun _ hst hpd => ?_
    rcases redUB_cls hub hfrv (fun h => hpd (pendRedex_of_erel hr h)) with
      hs | hn | ⟨q, t, e₀, c₀, n, al, b, off, blk, ha, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩
    · exact ⟨_, _, Step.exprUB hp' (hr.redInSlice' hs) hst⟩
    · exact ⟨_, _, Step.exprUBSome hp' (.nullptrAccess (hr.nullptrRedex' hn) .refl hst)⟩
    · obtain ⟨q', ha', hq⟩ := erel_accessed' hr hfr ha
      obtain ⟨blk', cs, hb', rfl, -⟩ := h.blocks_some' h₉
      refine ⟨_, _, Step.exprUBSome hp' (.volAgg ha' h₂ h₃ h₄ h₅ h₆ (h.resolve' h.placement_iff hq h₇)
        (fun l₀ q₀ ty₀ kids₀ e₂ => ?_) hb' h₁₀)⟩
      subst e₂
      cases hr
      exact h₈ _ _ _ _ rfl
  case exprConflictUB => exact ⟨_, _, Step.exprConflictUB (he.exprConflict.mp ‹_›)⟩
  case exprAggUB =>
    exact (nodeOK_aggNodeIn (nodeOK_of_frag (Plug.frag ‹Plug ev _ _ _› hfv).1) ‹_›).elim
  case discardV =>
    obtain ⟨v, rfl, -⟩ := erel_val_inv' he
    exact ⟨_, _, Step.discardV⟩
  case discardL =>
    cases he
    exact ⟨_, _, Step.discardL⟩
  case forStepV =>
    obtain ⟨v, rfl, -⟩ := erel_val_inv' he
    exact ⟨_, _, Step.forStepV⟩
  case iteV =>
    obtain ⟨v, rfl, hr⟩ := erel_val_inv' he
    exact ⟨_, _, Step.iteV ((truth_rv h (erel_val_rv hr)).symm.trans ‹_›)⟩
  case whileV =>
    obtain ⟨v, rfl, hr⟩ := erel_val_inv' he
    exact ⟨_, _, Step.whileV ((truth_rv h (erel_val_rv hr)).symm.trans ‹_›)⟩
  case doV =>
    obtain ⟨v, rfl, hr⟩ := erel_val_inv' he
    exact ⟨_, _, Step.doV ((truth_rv h (erel_val_rv hr)).symm.trans ‹_›)⟩
  case forV =>
    obtain ⟨v, rfl, hr⟩ := erel_val_inv' he
    exact ⟨_, _, Step.forV ((truth_rv h (erel_val_rv hr)).symm.trans ‹_›)⟩
  case condUB =>
    obtain ⟨v, rfl, hr⟩ := erel_val_inv' he
    exact ⟨_, _, Step.condUB ‹_› ((truth_rv h (erel_val_rv hr)).symm.trans ‹_›)⟩
  case retV =>
    obtain ⟨v, rfl, hr⟩ := erel_val_inv' he
    have hv := erel_val_rv hr
    exact ⟨_, _, Step.retV (fun e => ‹_ → _› (hv.void.mpr e))⟩
  case retMissingUB =>
    obtain ⟨v, rfl, hr⟩ := erel_val_inv' he
    have := (erel_val_rv hr).void.mp rfl; subst this
    exact ⟨_, _, Step.retMissingUB ‹_›⟩
  case initV =>
    obtain ⟨v, rfl, hr⟩ := erel_val_inv' he
    have hi := ‹mv.Initialise _ _ _ _ _ _ _›
    obtain ⟨bs, hen⟩ : ∃ bs, Mem.encode _ _ = some bs := by cases hi with | mk _ _ he' => exact ⟨_, he'⟩
    obtain ⟨m', hm'⟩ := h.initialise' (plIff K) ((erel_val_rv hr).vrel' hen) hi
    exact ⟨_, _, Step.initV ‹_› hc.1 hm'⟩
  case initUB =>
    obtain ⟨v, rfl, hr⟩ := erel_val_inv' he
    have hno := ‹¬ ∃ m', mv.Initialise _ _ _ _ _ _ m'›
    refine ⟨_, _, Step.initUB ‹accessOf _ _ _ = some _› ?_⟩
    rintro ⟨m', hi⟩; apply hno
    obtain ⟨bs, hen⟩ : ∃ bs, Mem.encode _ _ = some bs := by cases hi with | mk _ _ he' => exact ⟨_, he'⟩
    obtain ⟨mv', hi', -⟩ := h.initialise (plIff K) ((erel_val_rv hr).vrel hen) hi
    exact ⟨mv', hi'⟩
  case initVol => obtain ⟨h₁, -, -⟩ := hc; simp_all
  case initVolUB => obtain ⟨h₁, -, -⟩ := hc; simp_all
  case initVolCplxUB => obtain ⟨h₁, -, -⟩ := hc; simp_all
  case initAggV => obtain ⟨-, h₁, -⟩ := hc; exact absurd ‹_› (h₁ _)
  case initAggUB => obtain ⟨-, h₁, -⟩ := hc; exact absurd ‹_› (h₁ _)
  case initNullptr => obtain ⟨-, -, h₁⟩ := hc; exact absurd ‹_› h₁
  case initNullptrUB => obtain ⟨-, -, h₁⟩ := hc; exact absurd ‹_› h₁

end VerifiedCC.Logic.VCG
