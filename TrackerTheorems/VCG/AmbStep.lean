/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbState

/-!
# The statement-level simulation of a real state by its view

Evaluation positions (`Plug`) of related expressions are related, and a
redex's step plugs back into related expressions.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open TrackerTheorems.Run

section
variable {K : KG} {M M' : Mem}

theorem ERels.get {ks ksv : List RExpr} (h : ERels K M ks ksv) :
    ∀ {i : Nat} {k : RExpr}, ks[i]? = some k → ∃ kv, ksv[i]? = some kv ∧ ERel K M k kv := by
  intro i k hk
  induction ks generalizing ksv i with
  | nil => simp at hk
  | cons e es ih =>
    cases h with
    | cons he hs =>
      cases i with
      | zero => simp at hk; subst hk; exact ⟨_, rfl, he⟩
      | succ i => exact ih hs (by simpa using hk)

theorem ERels.length {ks ksv : List RExpr} (h : ERels K M ks ksv) : ksv.length = ks.length := by
  induction ks generalizing ksv with
  | nil => cases h; rfl
  | cons e es ih => cases h with | cons _ hs => simp [ih hs]

theorem ERels.set (hk : PKeep K M M') {ks ksv : List RExpr} (h : ERels K M ks ksv) {k kv : RExpr}
    (he : ERel K M' k kv) : ∀ i, ERels K M' (ks.set i k) (ksv.set i kv) := by
  induction ks generalizing ksv with
  | nil => intro i; cases h; exact .nil
  | cons e es ih =>
    cases h with
    | cons he' hs =>
      intro i
      cases i with
      | zero => exact .cons he (hs.pkeep hk)
      | succ i => exact .cons (he'.pkeep hk) (ih hs i)

/-- **An evaluation position of related expressions** (`Plug`): the view's
redex there is related, and a related step's result plugs back into
related expressions. -/
theorem ERel.plug {e r r' e' : RExpr} (hp : Plug e r r' e') :
    ∀ {ev}, ERel K M e ev → ∃ rv, ERel K M r rv ∧
      ∀ {M' rv'}, PKeep K M M' → ERel K M' r' rv' → ∃ ev', Plug ev rv rv' ev' ∧ ERel K M' e' ev' := by
  induction hp with
  | here => intro ev h; exact ⟨ev, h, fun _ h' => ⟨_, .here, h'⟩⟩
  | @kid n ty kids i k r r' k' hi _ ih =>
    intro ev h
    cases h with
    | op _ _ hs =>
      obtain ⟨kv, hkv, hk⟩ := hs.get hi
      obtain ⟨rv, hr, hback⟩ := ih hk
      refine ⟨rv, hr, fun hM h' => ?_⟩
      obtain ⟨kv', hp', hk'⟩ := hback hM h'
      exact ⟨_, .kid hkv hp', .op n ty (hs.set hM hk' i)⟩
  | @seqd n ty fp e r r' e' _ ih =>
    intro ev h
    cases h with
    | seqd _ _ _ he =>
      obtain ⟨rv, hr, hback⟩ := ih he
      refine ⟨rv, hr, fun hM h' => ?_⟩
      obtain ⟨ev', hp', he'⟩ := hback hM h'
      exact ⟨_, .seqd hp', .seqd n ty fp he'⟩
  | @pend st e r r' e' _ ih =>
    intro ev h
    cases h with
    | pend hs he =>
      obtain ⟨rv, hr, hback⟩ := ih he
      refine ⟨rv, hr, fun hM h' => ?_⟩
      obtain ⟨ev', hp', he'⟩ := hback hM h'
      exact ⟨_, .pend hp', .pend (hs.pkeep hM) he'⟩

end

/-! ### A return with no frames ends the derivation -/

/-- The states a return with no frames goes to: the environment's,
refused, undefined, or the environment's violation. -/
def RetEnd (s : State) : Prop :=
  (∃ m, s = .wait [] m) ∨ s = .refused ∨ s = .wrong ∨ s = .envWrong

theorem retEnd_of_step {L : Linked} {E : EnvSpec} {log : List Event} {v : Val} {k : Cont} {a : Act} {m : Mem}
    {l : Option Event} {s' : State} (h : Step L E log (.ret v k a [] m) l s') : RetEnd s' := by
  cases h <;> first
    | exact .inl ⟨_, rfl⟩
    | exact .inr (.inl rfl)
    | exact .inr (.inr (.inl rfl))
    | exact .inr (.inr (.inr rfl))

/-- No derivation goes on from where a return with no frames goes, when
the derivation waits nowhere and ends only at returns. -/
theorem not_reach_retEnd {L : Linked} {E : EnvSpec} {I Q : State × List Event → Prop}
    (hQ : ∀ c, Q c → ∃ v k a stk m, c.1 = .ret v k a stk m) {c : State × List Event} (he : RetEnd c.1)
    (h : Reach (openLTS L E) I (fun _ => False) Q c) : False := by
  cases h with
  | done hq =>
    obtain ⟨v, k, a, stk, m, hc⟩ := hQ _ hq
    rcases he with ⟨m', he⟩ | he | he | he <;> rw [hc] at he <;> cases he
  | wait hw => exact hw
  | step _ hu hf hb _ hfl =>
    obtain ⟨c₁, c₂⟩ := c
    rcases he with ⟨m', he⟩ | he | he | he <;> simp only at he <;> subst he
    · exact hf trivial
    · exact hfl trivial
    · exact hu trivial
    · exact hb trivial

/-- **A view at a return with no frames has no derivation that steps**:
every successor ends the run. -/
theorem ret_nil_no_step {L : Linked} {E : EnvSpec} {I Q : State × List Event → Prop}
    (hQ : ∀ c, Q c → ∃ v k a stk m, c.1 = .ret v k a stk m) {v : Val} {k : Cont} {a : Act} {m : Mem}
    {log : List Event}
    (hall : ∀ l c', (openLTS L E).step (.ret v k a [] m, log) l c' → Reach (openLTS L E) I (fun _ => False) Q c')
    {l : Option Event} {c' : State × List Event} (hs : (openLTS L E).step (.ret v k a [] m, log) l c') : False :=
  not_reach_retEnd hQ (retEnd_of_step hs.1) (hall l c' hs)

/-! ### Ending the lifetime of blocks the environment's heap does not own -/

section
variable {K : KG} {M V : Mem}

/-- A change of a block kept by `MemKeep`, made alike in the view. -/
theorem MRel.update_keep (h : MRel K M V) {x : BlockId} {blk blk' blkv' : Block} (hx : M.blocks x = some blk)
    (hs : blk'.size = blk.size) (ha : blk'.addr = blk.addr) (he : blk'.exposed = blk.exposed)
    (hl : blk.alive = true → blk.owner = .envHeap → blk'.alive = true ∧ blk'.owner = .envHeap)
    (hr : BlkRel K M blk' blkv') : MRel K (M.update x blk') (V.update x blkv') := by
  have hk : MemKeep M (M.update x blk') :=
    MemKeep.update hx hs (fun _ => ha) (fun h => he.trans h) hl
  obtain ⟨hh, hcb⟩ := h.offKeep hk rfl rfl (Nat.le_refl _)
  refine ⟨fun y => ?_, fun j hj => ?_, fun j hj => ?_, h.cons, fun j hj h' => ?_, ?_, h.bounded_update hx, h.repOff, h.classPair,
    h.repFresh, hh, hcb⟩
  · by_cases e' : y = x
    · subst e'; exact .inr ⟨blk', blkv', by simp [Mem.update], by simp [Mem.update], hr.mono hk⟩
    · simp only [Mem.update, e', ↓reduceIte]
      rcases h.blocks y with hn | ⟨b₁, b₂, h₁, h₂, hr'⟩
      · exact .inl hn
      · exact .inr ⟨b₁, b₂, h₁, h₂, hr'.mono hk⟩
  · exact h.choiceK j ((InK.congr hk.rep).mp hj)
  · exact h.choice j (fun h' => hj ((InK.congr hk.rep).mpr h'))
  · exact h.fresh j hj ((InK.congr hk.rep).mp h')
  · have e₁ := h.rest
    simp only [Mem.update]
    rw [← e₁]

/-- The same clock in both memories. -/
theorem MRel.setClock (h : MRel K M V) (c : Nat) : MRel K { M with clock := c } { V with clock := c } := by
  have hk : MemKeep M { M with clock := c } := ⟨rfl, Nat.le_refl _, fun _ blk hb => ⟨blk, hb, rfl, fun _ => rfl, id, fun a o => ⟨a, o⟩⟩⟩
  refine ⟨fun y => ?_, fun j hj => h.choiceK j ((InK.congr hk.rep).mp hj),
    fun j hj => h.choice j (fun h' => hj ((InK.congr hk.rep).mpr h')), h.cons,
    fun j hj h' => h.fresh j hj ((InK.congr hk.rep).mp h'), ?_, h.bounded, h.repOff, h.classPair, h.repFresh,
    (h.offKeep hk rfl rfl (Nat.le_refl _)).1, (h.offKeep hk rfl rfl (Nat.le_refl _)).2⟩
  · rcases h.blocks y with hn | ⟨b₁, b₂, h₁, h₂, hr'⟩
    · exact .inl hn
    · exact .inr ⟨b₁, b₂, h₁, h₂, hr'.mono hk⟩
  · have e₁ := h.rest
    rw [← e₁]

theorem MRel.free (h : MRel K M V) {b : BlockId} {blk : Block} (hb : M.blocks b = some blk)
    (ho : blk.owner ≠ .envHeap) : ∃ blkv, V.blocks b = some blkv ∧ MRel K (M.free b blk) (V.free b blkv) := by
  rcases h.blocks b with ⟨hn, -⟩ | ⟨blk₁, blkv, h₁, h₂, ⟨cs, rfl, hc, hw⟩⟩
  · rw [hb] at hn; cases hn
  rw [hb] at h₁; cases h₁
  refine ⟨_, h₂, ?_⟩
  have h' := h.update_keep (blk' := { blk with alive := false, died := some M.clock })
    (blkv' := { blk with alive := false, died := some M.clock, contents := cs }) hb rfl rfl rfl
    (fun _ o => absurd o ho)
    ⟨cs, rfl, fun j => (hc j).imp_right fun h => ⟨fun hr => (by cases hr.1), h.2⟩, fun off ho => by cases (ho 0 (by omega)).1⟩
  have h'' := h'.setClock (M.clock + 1)
  rw [Mem.free, Mem.free, h.clock]; exact h''

theorem MRel.freeAll : ∀ {M V : Mem} (bs : List BlockId), MRel K M V →
    (∀ b ∈ bs, ∀ blk, M.blocks b = some blk → blk.owner ≠ .envHeap) → MRel K (M.freeAll bs) (V.freeAll bs)
  | _, _, [], h, _ => h
  | M, V, b :: bs, h, ho => by
    rcases hm : M.blocks b with _ | blk
    · have hv : V.blocks b = none := by
        rcases h.blocks b with ⟨_, hv⟩ | ⟨_, _, h₁, _⟩
        · exact hv
        · rw [hm] at h₁; cases h₁
      simp only [Mem.freeAll, hm]
      simp only [hv]
      exact MRel.freeAll bs h (fun b' hb' => ho b' (List.mem_cons_of_mem _ hb'))
    · obtain ⟨blkv, hv, h'⟩ := h.free hm (ho b (List.mem_cons_self ..) blk hm)
      simp only [Mem.freeAll, hm, hv]
      refine MRel.freeAll bs h' (fun b' hb' blk' hb'' => ?_)
      by_cases e : b' = b
      · rw [e] at hb''; simp [Mem.free, Mem.update] at hb''; subst hb''; exact ho b (List.mem_cons_self ..) blk hm
      · simp [Mem.free, Mem.update, e] at hb''; exact ho b' (List.mem_cons_of_mem _ hb') blk' hb''

/-! ### Allocation -/

/-- A block with no pointer fragment is related to itself. -/
theorem BlkRel.nofrag {blk : Block} (hc : ∀ j p k, blk.contents j ≠ .frag p k) : BlkRel K M blk blk :=
  BlkRel.refl_of fun j _ => .inl ⟨rfl, hc j⟩

theorem MRel.alloc (h : MRel K M V) (n al : Nat) (ty : DeclTy) (kind : BlockKind) (o : Owner) (rl : Bool) :
    MRel K (M.alloc n al ty kind o rl).1 (V.alloc n al ty kind o rl).1 ∧
      (V.alloc n al ty kind o rl).2 = (M.alloc n al ty kind o rl).2 ∧ MemKeep M (M.alloc n al ty kind o rl).1 := by
  have hn := h.next
  have hk : MemKeep M (M.alloc n al ty kind o rl).1 := by
    refine ⟨rfl, Nat.le_refl _, fun x blk hb => ⟨blk, ?_, rfl, fun _ => rfl, id, fun a o => ⟨a, o⟩⟩⟩
    have hne : x ≠ M.next := by rintro rfl; rw [h.bounded _ (Nat.le_refl _)] at hb; cases hb
    simp [Mem.alloc, Mem.update, hne, hb]
  obtain ⟨hh, hcb⟩ := h.offKeep hk (by simp [Mem.alloc, Mem.update]) (by simp [Mem.alloc, Mem.update])
    (by simp [Mem.alloc, Mem.update])
  refine ⟨⟨fun y => ?_, fun j hj => ?_, fun j hj => ?_, ?_, fun j hj h' => ?_, ?_, fun y hy => ?_, h.repOff, h.classPair,
    h.repFresh, hh, hcb⟩, by simp [Mem.alloc, hn], hk⟩
  · by_cases e : y = M.next
    · subst e
      simp only [Mem.alloc, Mem.update, hn, h.clock, ↓reduceIte]
      exact .inr ⟨_, _, rfl, rfl, BlkRel.nofrag (fun _ _ _ e => by cases e)⟩
    · have e' : y ≠ V.next := hn ▸ e
      simp only [Mem.alloc, Mem.update, e, e', ↓reduceIte]
      rcases h.blocks y with hn' | ⟨b₁, b₂, h₁, h₂, hr'⟩
      · exact .inl hn'
      · exact .inr ⟨b₁, b₂, h₁, h₂, hr'.mono hk⟩
  · exact h.choiceK j ((InK.congr hk.rep).mp hj)
  · exact h.choice j (fun h' => hj ((InK.congr hk.rep).mpr h'))
  · exact h.cons
  · exact h.fresh j hj ((InK.congr hk.rep).mp h')
  · have e₁ := h.rest
    simp only [Mem.alloc, Mem.update, hn]
    rw [← e₁]
  · have hy' : M.next + 1 ≤ y := hy
    have hne : y ≠ M.next := fun e => Nat.not_succ_le_self _ (e ▸ hy')
    simp only [Mem.alloc, Mem.update, hne, ↓reduceIte]
    exact h.bounded y (Nat.le_of_succ_le hy')

/-- **The automatic objects of a block, allocated alike** in `M` and its
view. -/
theorem MRel.allocLocals {L : Linked} {a : Act} {xs : List String} {a' : Act} {M' : Mem} {bs : List BlockId}
    (ha : AllocLocals L a M xs a' M' bs) : ∀ {V}, MRel K M V →
      ∃ V', AllocLocals L a V xs a' V' bs ∧ MRel K M' V' ∧ MemKeep M M' := by
  induction ha with
  | nil => intro V h; exact ⟨V, .nil, h, MemKeep.refl _⟩
  | @cons a m x xs lv n a' m' bs hlv hn hpl _ ih =>
    intro V h
    obtain ⟨h₁, e₂, hk₁⟩ := h.alloc n (localAlign L.target (L.comps a.unit) (L.enums a.unit) lv)
      (L.declTy a.unit lv.type) (.object true) .unit (regLikeIn a.body lv)
    obtain ⟨V', hV', h', hk₂⟩ := ih h₁
    obtain ⟨pl, hpl⟩ := hpl
    refine ⟨V', ?_, h', hk₁.trans hk₂⟩
    rw [← e₂] at hV' ⊢
    exact .cons hlv hn ⟨pl, (h₁.consistent_iff pl).mp hpl⟩ hV'

/-- The view's automatic objects allocated: the real ones are too. -/
theorem MRel.allocLocals' {L : Linked} {a : Act} {xs : List String} {a' : Act} {V' : Mem} {bs : List BlockId}
    (ha : AllocLocals L a V xs a' V' bs) : ∀ {M}, MRel K M V → ∃ M', AllocLocals L a M xs a' M' bs := by
  induction ha with
  | nil => intro M _; exact ⟨M, .nil⟩
  | @cons a m x xs lv n a' m' bs hlv hn hpl _ ih =>
    intro M h
    obtain ⟨h₁, e₂, -⟩ := h.alloc n (localAlign L.target (L.comps a.unit) (L.enums a.unit) lv)
      (L.declTy a.unit lv.type) (.object true) .unit (regLikeIn a.body lv)
    rw [e₂] at ih
    obtain ⟨M', hM'⟩ := ih h₁
    obtain ⟨pl, hpl⟩ := hpl
    exact ⟨M', by rw [e₂]; exact .cons hlv hn ⟨pl, (h₁.consistent_iff pl).mpr hpl⟩ hM'⟩

/-- **Bytes with no pointer fragment written alike** into a block of `M`
and the view's. -/
theorem MRel.fill (h : MRel K M V) {b : BlockId} {blk : Block} (hb : M.blocks b = some blk) (off : Nat)
    {bs : List AByte} (hn : ∀ o ∈ bs, ∀ p k, o ≠ .frag p k) :
    ∃ blkv, V.blocks b = some blkv ∧ blkv.alive = blk.alive ∧ blkv.size = blk.size ∧
      MRel K (M.update b (Mem.setBytes blk off bs)) (V.update b (Mem.setBytes blkv off bs)) ∧
      MemKeep M (M.update b (Mem.setBytes blk off bs)) := by
  obtain ⟨cs, hv, hc, hw⟩ := h.blocks_some hb
  refine ⟨_, hv, rfl, rfl, h.update_blk hb rfl rfl rfl rfl rfl (BlkRel.setBytes hc hw (.inl ⟨rfl, hn⟩)),
    MemKeep.update hb rfl (fun _ => rfl) id (fun a o => ⟨a, o⟩)⟩

end

/-! ### States of the fragment -/

/-- A statement continuation of the fragment. -/
def ContOK : Cont → Bool
  | .stop => true
  | .seq rest k => sfragList rest && ContOK k
  | .endBlock _ k => ContOK k
  | .loopWhile c body k => ExprOK c && sfragOK body && ContOK k
  | .loopDo body c k => sfragOK body && ExprOK c && ContOK k
  | .loopFor c st body _ k => OptOK c && OptOK st && sfragOK body && ContOK k
  | .initRest _ _ steps k => decide (steps.length ≤ 1) && steps.all InitOK && ContOK k
  | _ => false

/-- An expression continuation of the fragment. -/
def ECOK : ExprCont → Bool
  | .discard | .ret | .init .. => true
  | .ite t e => sfragOK t && sfragOK e
  | .whileCond c body => ExprOK c && sfragOK body
  | .doCond body c => sfragOK body && ExprOK c
  | .forCond c st body _ | .forStep c st body _ => OptOK c && OptOK st && sfragOK body
  | _ => false

/-- A state of the fragment. -/
def SFragS : State → Prop
  | .stmt s k _ _ _ => sfragOK s = true ∧ ContOK k = true
  | .expr e c k _ _ _ => rfragOK e = true ∧ ECOK c = true ∧ ContOK k = true
  | .ret _ k _ _ _ => ContOK k = true
  | _ => True

/-- The blocks of the scopes not yet left are the units', not the
environment heap's, below `next`. -/
def ScopeOK (m : Mem) (k : Cont) : Prop :=
  ∀ b ∈ k.scopes, b < m.next ∧ ∃ blk, m.blocks b = some blk ∧ blk.owner ≠ .envHeap

/-- The types initialised in the fragment: no bit-field and no volatile
subobject. -/
def TyOK (L : Linked) (u : Nat) (ty : QualType) : Prop :=
  (∀ path, bfSubobject L.target (L.comps u) (L.enums u) ty path = none) ∧
  ∀ path off sty, subobject L.target (L.comps u) (L.enums u) ty path = some (off, sty) →
    hasVolatile sty = false ∧ sty.quals.volatile = false ∧ volAbove (L.comps u) ty path = false ∧
      (∀ c, sty.ty ≠ .composite c) ∧ sty.ty ≠ .nullptr

/-- Every initialisation of a continuation at a type of the fragment. -/
def ContTy (P : QualType → Prop) : Cont → Prop
  | .seq _ k | .endBlock _ k | .loopWhile _ _ k | .loopDo _ _ k | .loopFor _ _ _ _ k => ContTy P k
  | .initRest _ ty _ k => P ty ∧ ContTy P k
  | _ => True

/-- The type an initialisation stores at, of the fragment: a non-volatile
scalar other than `nullptr_t`. -/
def InitTy (ty : QualType) : Prop := ty.quals.volatile = false ∧ (∀ c, ty.ty ≠ .composite c) ∧ ty.ty ≠ .nullptr

/-- An expression continuation's initialisation at a type of the fragment. -/
def ECTy : ExprCont → Prop
  | .init _ _ ty => InitTy ty
  | _ => True

/-- Every local of an activation at a type of the fragment, and not empty
(no zero-length array: `NoEmptyLive`, AmbPairInv.lean). -/
def ActTy (L : Linked) (a : Act) : Prop := ∀ x lv, a.localVar x = some lv → TyOK L a.unit lv.type ∧
  ∀ n, objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty = some n → 0 < n

theorem breakOut_spec : ∀ {k : Cont} {bs : List BlockId} {k' : Cont}, k.breakOut = some (bs, k') → ContOK k = true →
    ContOK k' = true ∧ (∀ b ∈ bs, b ∈ k.scopes) ∧ (∀ b ∈ k'.scopes, b ∈ k.scopes) ∧
      ∀ P, ContTy P k → ContTy P k'
  | .stop, _, _, h, _ => by simp [Cont.breakOut] at h
  | .seq _ k, _, _, h, hk => by
    simp only [Cont.breakOut] at h; simp only [ContOK, Bool.and_eq_true] at hk
    obtain ⟨a, b, c, d⟩ := breakOut_spec h hk.2
    exact ⟨a, by simpa [Cont.scopes] using b, by simpa [Cont.scopes] using c, fun P hp => d P (by simpa [ContTy] using hp)⟩
  | .initRest _ _ _ k, _, _, h, hk => by
    simp only [Cont.breakOut] at h; simp only [ContOK, Bool.and_eq_true] at hk
    obtain ⟨a, b, c, d⟩ := breakOut_spec h hk.2
    exact ⟨a, by simpa [Cont.scopes] using b, by simpa [Cont.scopes] using c, fun P hp => d P hp.2⟩
  | .endBlock bs₀ k, _, _, h, hk => by
    simp only [Cont.breakOut, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    simp only [ContOK] at hk
    obtain ⟨a, b, c, d⟩ := breakOut_spec h' hk
    refine ⟨a, fun x hx => ?_, fun x hx => ?_, fun P hp => d P (by simpa [ContTy] using hp)⟩
    · simp only [List.mem_append, Cont.scopes] at hx ⊢; rcases hx with hx | hx
      · exact .inl hx
      · exact .inr (b x hx)
    · simp only [List.mem_append, Cont.scopes]; exact .inr (c x hx)
  | .loopWhile _ _ k, _, _, h, hk => by
    simp only [Cont.breakOut, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    simp only [ContOK, Bool.and_eq_true] at hk
    exact ⟨hk.2, by simp, by simp [Cont.scopes], fun P hp => by simpa [ContTy] using hp⟩
  | .loopDo _ _ k, _, _, h, hk => by
    simp only [Cont.breakOut, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    simp only [ContOK, Bool.and_eq_true] at hk
    exact ⟨hk.2, by simp, by simp [Cont.scopes], fun P hp => by simpa [ContTy] using hp⟩
  | .loopFor _ _ _ _ k, _, _, h, hk => by
    simp only [Cont.breakOut, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    simp only [ContOK, Bool.and_eq_true] at hk
    exact ⟨hk.2, by simp, by simp [Cont.scopes], fun P hp => by simpa [ContTy] using hp⟩
  | .initSlots .., _, _, _, hk => by simp [ContOK] at hk
  | .endSwitch _, _, _, _, hk => by simp [ContOK] at hk
  | .stmtExpr .., _, _, _, hk => by simp [ContOK] at hk

theorem continueAt_spec : ∀ {k : Cont} {bs : List BlockId} {k' : Cont}, k.continueAt = some (bs, k') → ContOK k = true →
    ContOK k' = true ∧ (∀ b ∈ bs, b ∈ k.scopes) ∧ (∀ b ∈ k'.scopes, b ∈ k.scopes) ∧
      ∀ P, ContTy P k → ContTy P k'
  | .stop, _, _, h, _ => by simp [Cont.continueAt] at h
  | .seq _ k, _, _, h, hk => by
    simp only [Cont.continueAt] at h; simp only [ContOK, Bool.and_eq_true] at hk
    obtain ⟨a, b, c, d⟩ := continueAt_spec h hk.2
    exact ⟨a, by simpa [Cont.scopes] using b, by simpa [Cont.scopes] using c, fun P hp => d P (by simpa [ContTy] using hp)⟩
  | .initRest _ _ _ k, _, _, h, hk => by
    simp only [Cont.continueAt] at h; simp only [ContOK, Bool.and_eq_true] at hk
    obtain ⟨a, b, c, d⟩ := continueAt_spec h hk.2
    exact ⟨a, by simpa [Cont.scopes] using b, by simpa [Cont.scopes] using c, fun P hp => d P hp.2⟩
  | .endBlock bs₀ k, _, _, h, hk => by
    simp only [Cont.continueAt, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    simp only [ContOK] at hk
    obtain ⟨a, b, c, d⟩ := continueAt_spec h' hk
    refine ⟨a, fun x hx => ?_, fun x hx => ?_, fun P hp => d P (by simpa [ContTy] using hp)⟩
    · simp only [List.mem_append, Cont.scopes] at hx ⊢; rcases hx with hx | hx
      · exact .inl hx
      · exact .inr (b x hx)
    · simp only [List.mem_append, Cont.scopes]; exact .inr (c x hx)
  | .loopWhile .., _, _, h, hk => by
    simp only [Cont.continueAt, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hk, by simp, fun _ h => h, fun _ h => h⟩
  | .loopDo .., _, _, h, hk => by
    simp only [Cont.continueAt, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hk, by simp, fun _ h => h, fun _ h => h⟩
  | .loopFor .., _, _, h, hk => by
    simp only [Cont.continueAt, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hk, by simp, fun _ h => h, fun _ h => h⟩
  | .initSlots .., _, _, _, hk => by simp [ContOK] at hk
  | .endSwitch _, _, _, _, hk => by simp [ContOK] at hk
  | .stmtExpr .., _, _, _, hk => by simp [ContOK] at hk

end VerifiedCC.Logic.VCG
