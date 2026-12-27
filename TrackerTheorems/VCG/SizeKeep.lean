/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean.Elab.Tactic
import VerifiedCCSpec.C.CallSpec
import VerifiedCCSpec.C.Closed
import VerifiedCCSpec.C.Tls
import VerifiedCCSpec.C.Args
import VerifiedCC.Proof.CStep.Mem

/-!
# Existing blocks keep their alignment and size (a copy of `OwnKeep` for `Block.size`)

**`SzKeep m m'`**: every block of `m` below `m.next` is a block of
`m'`, with the same alignment (`Block.align`) and size (`Block.size`),
and `m'.next` is not below `m.next`. The runtime memory transitions of
`Step` change no alignment or size of a block below the source's `next`:
they write contents, flags and addresses, free, or allocate at `next`
(`szk_*`, for the memory functions and relations the steps use;
`szk_update` takes the equalities a direct `Mem.update` must keep, which
the uses supply). `szKeep_step` splits over every constructor of `Step`,
so it is the exhaustive statement.

This is the fact the constant blocks' bytes need along a leaf's run: a
byte in range of a block of the caller's memory stays in range
(`simRK_iff`, AmbRestack.lean).

`szk_sat` adds, for every hypothesis one of a fixed list of `szk_*`
relation lemmas applies to, the `SzKeep` fact it gives, skipping a
fact of a memory with itself (up to reducible unfolding); `szk_close`
then chains the facts and the memory functions of the goal
(`SzKeep.trans`), never through such a fact.
-/

namespace VerifiedCC.Logic.VCG.Size

open VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Proof.CStep

/-- Every block of `m` below `m.next` is one of `m'` with its alignment
and size, and `m'.next` is not below `m.next`. -/
def SzKeep (m m' : Mem) : Prop :=
  m.next ≤ m'.next ∧ ∀ b blk, b < m.next → m.blocks b = some blk →
    ∃ blk', m'.blocks b = some blk' ∧ blk'.align = blk.align ∧ blk'.size = blk.size

theorem SzKeep.refl (m : Mem) : SzKeep m m := ⟨Nat.le_refl _, fun _ blk _ h => ⟨blk, h, rfl, rfl⟩⟩

theorem SzKeep.trans {m₁ m₂ m₃ : Mem} (h₁ : SzKeep m₁ m₂) (h₂ : SzKeep m₂ m₃) : SzKeep m₁ m₃ := by
  refine ⟨Nat.le_trans h₁.1 h₂.1, fun b blk hb hblk => ?_⟩
  obtain ⟨blk₂, hb₂, ha₂, hk₂⟩ := h₁.2 b blk hb hblk
  obtain ⟨blk₃, hb₃, ha₃, hk₃⟩ := h₂.2 b blk₂ (Nat.lt_of_lt_of_le hb h₁.1) hb₂
  exact ⟨blk₃, hb₃, ha₃.trans ha₂, hk₃.trans hk₂⟩

theorem SzKeep.of_eq {m m' : Mem} (h : m' = m) : SzKeep m m' := h ▸ SzKeep.refl m

theorem szk_of_blocks {m m' : Mem} (hb : m'.blocks = m.blocks) (hn : m'.next = m.next) : SzKeep m m' :=
  ⟨hn ▸ Nat.le_refl _, fun b blk _ h => ⟨blk, by rw [hb]; exact h, rfl, rfl⟩⟩

/-! ### The memory functions -/

theorem szk_update {m : Mem} {b : BlockId} {blk' : Block}
    (h : ∀ blk, m.blocks b = some blk → blk'.align = blk.align ∧ blk'.size = blk.size) :
    SzKeep m (m.update b blk') := by
  refine ⟨Nat.le_refl _, fun b₀ blk _ hb => ?_⟩
  by_cases e : b₀ = b
  · subst e; exact ⟨blk', update_self .., (h blk hb).1, (h blk hb).2⟩
  · exact ⟨blk, by rw [update_ne _ _ e]; exact hb, rfl, rfl⟩

/-- An update of a block from itself (`update_of`'s premise) that keeps
its alignment and size. -/
theorem szk_update_of {m : Mem} {b : BlockId} {blk blk' : Block} (hb : m.blocks b = some blk)
    (ha : blk'.align = blk.align) (hk : blk'.size = blk.size) : SzKeep m (m.update b blk') :=
  szk_update fun x hx => by rw [hb] at hx; cases hx; exact ⟨ha, hk⟩

/-- A block put at `next` (`alloc`, `allocArg`, `allocTls`). -/
theorem szk_atNext {m m' : Mem} {blk : Block} (hb : m'.blocks = (m.update m.next blk).blocks)
    (hn : m.next ≤ m'.next) : SzKeep m m' := by
  refine ⟨hn, fun b x hlt hx => ⟨x, ?_, rfl, rfl⟩⟩
  rw [hb, update_ne _ _ (Nat.ne_of_lt hlt)]; exact hx

theorem szk_alloc (m : Mem) (n al ty k o rl) : SzKeep m (m.alloc n al ty k o rl).1 :=
  szk_atNext rfl (Nat.le_succ _)

theorem szk_allocEq {m m' : Mem} {n al ty kind owner rl b} (h : m.alloc n al ty kind owner rl = (m', b)) :
    SzKeep m m' := by
  have := szk_alloc m n al ty kind owner rl
  rw [h] at this; exact this

theorem szk_allocArg (m : Mem) (size align c a) : SzKeep m (m.allocArg size align c a).1 :=
  szk_atNext rfl (Nat.le_succ _)

theorem szk_allocTls {L : Linked} {m m' : Mem} {s b} (h : m.allocTls L s = some (m', b)) : SzKeep m m' := by
  unfold Mem.allocTls at h
  cases h' : L.tlsBlockOf s m.clock <;> simp [h'] at h
  obtain ⟨rfl, -⟩ := h
  exact szk_atNext rfl (Nat.le_succ _)

theorem szk_startTls (L : Linked) : ∀ (m : Mem) bs, SzKeep m (Mem.startTls L m bs).1
  | _, [] => SzKeep.refl _
  | m, (b₀, s) :: bs => by
    unfold Mem.startTls; split
    · next m₁ b h => exact (szk_allocTls h).trans (szk_startTls L m₁ bs)
    · exact szk_startTls L m bs

theorem szk_threadStart (L : Linked) (m : Mem) : SzKeep m (m.threadStart L).1 := by
  have h := szk_startTls L m L.tlsSyms
  exact ⟨h.1, h.2⟩

theorem szk_free (m : Mem) (b : BlockId) (blk : Block)
    (h : ∀ x, m.blocks b = some x → blk.align = x.align ∧ blk.size = x.size) : SzKeep m (m.free b blk) :=
  (szk_update (blk' := { blk with alive := false, died := some m.clock }) h).trans
    (szk_of_blocks rfl rfl)

theorem szk_freeAll : ∀ (m : Mem) (bs : List BlockId), SzKeep m (m.freeAll bs)
  | _, [] => SzKeep.refl _
  | m, b :: bs => by
    unfold Mem.freeAll; split
    · next blk hb =>
      exact (szk_free m b blk fun x hx => by rw [hb] at hx; cases hx; exact ⟨rfl, rfl⟩).trans (szk_freeAll _ bs)
    · exact szk_freeAll m bs

theorem szk_commit (m : Mem) (p s) : SzKeep m (m.commit p s) :=
  szk_of_blocks (commit_blocks m p s) (commit_next m p s)
theorem szk_commitAdd (m : Mem) (p k) : SzKeep m (m.commitAdd p k) := by
  unfold Mem.commitAdd; split
  · exact SzKeep.refl m
  · exact szk_commit m p _
theorem szk_link (m : Mem) (i j) : SzKeep m (m.link i j) := szk_of_blocks rfl rfl
theorem szk_bumpAmb (m : Mem) : SzKeep m m.bumpAmb := szk_of_blocks rfl rfl
theorem szk_observe (m : Mem) (p q r) : SzKeep m (m.observe p q r) := szk_of_blocks rfl rfl
theorem szk_recordRet (m : Mem) : SzKeep m m.recordRet := szk_of_blocks rfl rfl
theorem szk_pushView (m : Mem) : SzKeep m m.pushView := szk_of_blocks rfl rfl
theorem szk_popView (m : Mem) : SzKeep m m.popView := szk_of_blocks rfl rfl
theorem szk_recordExt (m : Mem) (sym h c) : SzKeep m (m.recordExt sym h c) := szk_of_blocks rfl rfl
theorem szk_setLive (m : Mem) (b off x) : SzKeep m (m.setLive b off x) := szk_of_blocks rfl rfl
theorem szk_setAt (m : Mem) (b off bs) : SzKeep m (m.setAt b off bs) := by
  unfold Mem.setAt; split
  · next blk hb => exact szk_update_of hb rfl rfl
  · exact SzKeep.refl m
theorem szk_vaInstall : ∀ (m : Mem) (R O : BlockId) (xs : List VaSlot), SzKeep m (m.vaInstall R O xs)
  | _, _, _, [] => SzKeep.refl _
  | m, R, O, x :: r => by
    unfold Mem.vaInstall
    split <;> (refine SzKeep.trans ?_ (szk_vaInstall _ R O r); exact (szk_setAt _ _ _ _).trans (szk_of_blocks rfl rfl))
theorem szk_asmKill (rs) (m : Mem) : SzKeep m (asmKill rs m) := by
  refine ⟨Nat.le_refl _, fun b blk _ hb => ?_⟩
  simp [asmKill, hb]
theorem szk_withAddrs (m : Mem) (f) : SzKeep m (m.withAddrs f) := by
  refine ⟨Nat.le_refl _, fun b blk _ hb => ?_⟩
  simp [Mem.withAddrs, hb]

open Lean Elab Tactic Meta in
/-- For every hypothesis of the goal that one of a fixed list of `szk_*`
relation lemmas (`names`, each from its declaration on) applies to, add
the `SzKeep` fact it gives (not one of a memory with itself, up to
reducible unfolding). A lemma outside the list, `szk_update` say, gives
no fact here. -/
elab "szk_sat" : tactic => withMainContext do
  let names : Array Name := #[
    `VerifiedCC.Logic.VCG.Size.szk_reveal, `VerifiedCC.Logic.VCG.Size.szk_expose, `VerifiedCC.Logic.VCG.Size.szk_share,
    `VerifiedCC.Logic.VCG.Size.szk_ptrToInt, `VerifiedCC.Logic.VCG.Size.szk_sameObj, `VerifiedCC.Logic.VCG.Size.szk_zeroPick,
    `VerifiedCC.Logic.VCG.Size.szk_revealDead, `VerifiedCC.Logic.VCG.Size.szk_exposeFrags, `VerifiedCC.Logic.VCG.Size.szk_revealPtr,
    `VerifiedCC.Logic.VCG.Size.szk_revealFrags, `VerifiedCC.Logic.VCG.Size.szk_decode, `VerifiedCC.Logic.VCG.Size.szk_load,
    `VerifiedCC.Logic.VCG.Size.szk_loadChar, `VerifiedCC.Logic.VCG.Size.szk_pickAt, `VerifiedCC.Logic.VCG.Size.szk_loadV,
    `VerifiedCC.Logic.VCG.Size.szk_store, `VerifiedCC.Logic.VCG.Size.szk_initialise, `VerifiedCC.Logic.VCG.Size.szk_loadAgg,
    `VerifiedCC.Logic.VCG.Size.szk_storeAgg, `VerifiedCC.Logic.VCG.Size.szk_initAgg,
    `VerifiedCC.Logic.VCG.Size.szk_exposeStep, `VerifiedCC.Logic.VCG.Size.szk_exposeClosure,
    `VerifiedCC.Logic.VCG.Size.szk_revealMore, `VerifiedCC.Logic.VCG.Size.szk_revealShared, `VerifiedCC.Logic.VCG.Size.szk_readOK,
    `VerifiedCC.Logic.VCG.Size.szk_envOps, `VerifiedCC.Logic.VCG.Size.szk_vaOvfNext,
    `VerifiedCC.Logic.VCG.Size.szk_aLoad, `VerifiedCC.Logic.VCG.Size.szk_aStore, `VerifiedCC.Logic.VCG.Size.szk_aRmw₁,
    `VerifiedCC.Logic.VCG.Size.szk_aRmw₂, `VerifiedCC.Logic.VCG.Size.szk_aCasFail, `VerifiedCC.Logic.VCG.Size.szk_casWriteBack,
    `VerifiedCC.Logic.VCG.Size.szk_bfRead, `VerifiedCC.Logic.VCG.Size.szk_bfWrite, `VerifiedCC.Logic.VCG.Size.szk_vaPtrField,
    `VerifiedCC.Logic.VCG.Size.szk_vaListGet, `VerifiedCC.Logic.VCG.Size.szk_vaListGetFp,
    `VerifiedCC.Logic.VCG.Size.szk_conv, `VerifiedCC.Logic.VCG.Size.szk_toAbi, `VerifiedCC.Logic.VCG.Size.szk_volAbi,
    `VerifiedCC.Logic.VCG.Size.szk_toAbiList, `VerifiedCC.Logic.VCG.Size.szk_ofAbi, `VerifiedCC.Logic.VCG.Size.szk_ofAbiList,
    `VerifiedCC.Logic.VCG.Size.szk_inArgs, `VerifiedCC.Logic.VCG.Size.szk_allocTls, `VerifiedCC.Logic.VCG.Size.szk_allocEq,
    `VerifiedCC.Logic.VCG.Size.szk_allocLocals, `VerifiedCC.Logic.VCG.Size.szk_enter, `VerifiedCC.Logic.VCG.Size.szk_bindParams,
    `VerifiedCC.Logic.VCG.Size.szk_toAbiRet, `VerifiedCC.Logic.VCG.Size.szk_ofAbiRet, `VerifiedCC.Logic.VCG.Size.szk_extRetVal,
    `VerifiedCC.Logic.VCG.Size.szk_asmShare, `VerifiedCC.Logic.VCG.Size.szk_asmOps, `VerifiedCC.Logic.VCG.Size.szk_asmArgs,
    `VerifiedCC.Logic.VCG.Size.szk_asmStores,
    `VerifiedCC.Logic.VCG.Size.szk_atomicRMWNew, `VerifiedCC.Logic.VCG.Size.szk_atomicSame,
    `VerifiedCC.Logic.VCG.Size.szk_atomicStep, `VerifiedCC.Logic.VCG.Size.szk_red, `VerifiedCC.Logic.VCG.Size.szk_revealPick,
    `VerifiedCC.Logic.VCG.Size.szk_redStar, `VerifiedCC.Logic.VCG.Size.szk_volRMW, `VerifiedCC.Logic.VCG.Size.szk_volStep,
    `VerifiedCC.Logic.VCG.Size.szk_hitEv, `VerifiedCC.Logic.VCG.Size.szk_atomicVolStep]
  let mut facts : Array (Expr × Expr) := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    unless (← isProp d.type) do continue
    for n in names do
      -- A lemma of the list is used from its declaration on (the later
      -- relations' proofs use the earlier lemmas).
      unless (← getEnv).contains n do continue
      try
        let e ← mkAppM n #[d.toExpr]
        let t ← instantiateMVars (← inferType e)
        if t.hasMVar || t.hasExprMVar then continue
        -- Skip a fact of a memory with itself (`szk_close` would loop on it).
        if let some (a, b) := t.app2? ``SzKeep then
          if ← withReducible (isDefEq a b) then continue
        facts := facts.push (t, e)
      catch _ => pure ()
  for (t, e) in facts do
    liftMetaTactic fun g => do
      let g ← g.assert `shk t e
      let (_, g) ← g.intro1P
      pure [g]

/-- An update of a block `b` of `Y`, from a memory `S` it keeps the
shape of: the new block has the alignment and size of `S`'s. -/
theorem szk_update_after {S Y : Mem} {b : BlockId} {blk' : Block} (h : SzKeep S Y)
    (hs : ∀ x, b < S.next → S.blocks b = some x → blk'.align = x.align ∧ blk'.size = x.size) :
    SzKeep S (Y.update b blk') := by
  refine ⟨h.1, fun b₀ x hlt hx => ?_⟩
  by_cases e : b₀ = b
  · subst e; exact ⟨blk', update_self .., (hs x hlt hx).1, (hs x hlt hx).2⟩
  · obtain ⟨y, hy, ha, hk⟩ := h.2 b₀ x hlt hx
    exact ⟨y, by rw [update_ne _ _ e]; exact hy, ha, hk⟩

/-- An update of a block at or above `S.next` (one allocated since `S`):
`S`'s blocks keep their shape. -/
theorem szk_update_fresh {S Y : Mem} {b : BlockId} {blk' : Block} (h : SzKeep S Y) (hb : S.next ≤ b) :
    SzKeep S (Y.update b blk') :=
  szk_update_after h fun _ hlt _ => absurd hb (Nat.not_le.2 hlt)

theorem SzKeep.next_le {m m' : Mem} (h : SzKeep m m') : m.next ≤ m'.next := h.1

theorem szk_alloc_snd {m m' : Mem} {n al ty kind owner rl b} (h : m.alloc n al ty kind owner rl = (m', b)) :
    b = m.next := by
  have : (m.alloc n al ty kind owner rl).2 = m.next := rfl
  rw [h] at this; exact this

theorem szk_free_after {S Y : Mem} {b : BlockId} {blk : Block} (h : SzKeep S Y)
    (hs : ∀ x, b < S.next → S.blocks b = some x → blk.align = x.align ∧ blk.size = x.size) :
    SzKeep S (Y.free b blk) :=
  (szk_update_after (blk' := { blk with alive := false, died := some Y.clock }) h hs).trans (szk_of_blocks rfl rfl)

theorem asmAccess_blocks {mem rs m w a b blk base} (h : AsmAccess mem rs m w a b blk base) : m.blocks b = some blk := by
  rcases h with ⟨_, _, _, _, h, _⟩ | ⟨_, h, _⟩
  · exact h
  · exact h.1

/-- The side condition of `szk_update_after`: the new block is the old one
(of the source, or of an intermediate memory that keeps the source's
shape, `SzKeep S Y`) with other fields changed. -/
macro "szk_side" : tactic =>
  `(tactic| focus
      intro x hlt hx
      (try have := (‹SharedAt _ _ _ _ _›).1)
      (try have := asmAccess_blocks ‹AsmAccess _ _ _ _ _ _ _ _›)
      first
        | exact absurd hlt (Nat.lt_irrefl _)
        | (simp_all only [Option.some.injEq, Mem.setBytes, and_self]; done)
        | (simp_all only [Option.some.injEq, Mem.setBytes, and_self]; (constructor <;> with_unfolding_all rfl); done)
        | (obtain ⟨_, h1, h2, h3⟩ := (‹SzKeep _ _›).2 _ _ hlt hx
           simp_all only [Option.some.injEq, Mem.setBytes, and_self]; done))

open Lean Elab Tactic Meta in
/-- Reduce a goal `SzKeep S T` to `SzKeep S A` by a fact
`SzKeep A T` of the context with `A` not `T`. -/
elab "szk_back" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some (S, T) := tgt.app2? ``SzKeep | throwError "szk_back: not a SzKeep goal"
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some (A, B) := ty.app2? ``SzKeep then
      if ← withReducible (isDefEq A B) then continue
      if ← withReducible (isDefEq B T) then
        let newG ← mkFreshExprMVar (mkApp2 (mkConst ``SzKeep) S A)
        g.assign (mkApp5 (mkConst ``SzKeep.trans) S A T newG d.toExpr)
        replaceMainGoal [newG.mvarId!]
        return
  throwError "szk_back: no fact"


open Lean Elab Tactic Meta in
/-- Fail unless the goal is `SzKeep S T` with `T` (or the memory `T`
projects) an application of `f`. -/
elab "szk_head " f:ident : tactic => withMainContext do
  let c ← realizeGlobalConstNoOverloadWithInfo f
  let tgt ← instantiateMVars (← getMainTarget)
  let some (_, T) := tgt.app2? ``SzKeep | throwError "szk_head: not a SzKeep goal"
  let T := if T.isAppOfArity ``Prod.fst 3 then T.appArg! else
    match T with
    | .proj _ _ x => x
    | _ => T
  unless T.getAppFn.isConstOf c do throwError "szk_head: not {c}"

/-- One step of `szk_close`, committed to: no backtracking. Each memory
function's lemma is tried only on a target that applies it (`szk_head`):
by structure eta, some would unify with any memory. -/
macro "szk_one" : tactic =>
  `(tactic| first
    | with_reducible exact SzKeep.refl _
    | with_reducible assumption
    | (with_reducible exact szk_of_blocks rfl rfl)
    | szk_back
    | (szk_head Mem.commit; with_reducible refine SzKeep.trans ?_ (szk_commit _ _ _))
    | (szk_head Mem.commitAdd; with_reducible refine SzKeep.trans ?_ (szk_commitAdd _ _ _))
    | (szk_head Mem.link; with_reducible refine SzKeep.trans ?_ (szk_link _ _ _))
    | (szk_head Mem.bumpAmb; with_reducible refine SzKeep.trans ?_ (szk_bumpAmb _))
    | (szk_head Mem.observe; with_reducible refine SzKeep.trans ?_ (szk_observe _ _ _ _))
    | (szk_head Mem.recordRet; with_reducible refine SzKeep.trans ?_ (szk_recordRet _))
    | (szk_head Mem.pushView; with_reducible refine SzKeep.trans ?_ (szk_pushView _))
    | (szk_head Mem.popView; with_reducible refine SzKeep.trans ?_ (szk_popView _))
    | (szk_head Mem.recordExt; with_reducible refine SzKeep.trans ?_ (szk_recordExt _ _ _ _))
    | (szk_head Mem.setLive; with_reducible refine SzKeep.trans ?_ (szk_setLive _ _ _ _))
    | (szk_head Mem.setAt; with_reducible refine SzKeep.trans ?_ (szk_setAt _ _ _ _))
    | (szk_head Mem.vaInstall; with_reducible refine SzKeep.trans ?_ (szk_vaInstall _ _ _ _))
    | (szk_head asmKill; with_reducible refine SzKeep.trans ?_ (szk_asmKill _ _))
    | (szk_head Mem.withAddrs; with_reducible refine SzKeep.trans ?_ (szk_withAddrs _ _))
    | (szk_head Mem.freeAll; with_reducible refine SzKeep.trans ?_ (szk_freeAll _ _))
    | (szk_head Mem.alloc; with_reducible refine SzKeep.trans ?_ (szk_alloc _ _ _ _ _ _ _))
    | (szk_head Mem.allocArg; with_reducible refine SzKeep.trans ?_ (szk_allocArg _ _ _ _ _))
    | (szk_head Mem.threadStart; with_reducible refine SzKeep.trans ?_ (szk_threadStart _ _))
    | (szk_head Mem.free; (with_reducible refine szk_free_after ?_ ?_); rotate_left; szk_side)
    | (szk_head Mem.update; (with_reducible refine szk_update_after ?_ ?_); rotate_left; szk_side))

/-- Chain the `SzKeep` facts of the context and the memory functions of
the goal, from its target back to its source (matching up to reducible
unfolding only), without backtracking: each step takes the first
alternative that applies. -/
macro "szk_close" : tactic => `(tactic| focus ((repeat szk_one); done))

/-! ### The memory relations -/

theorem szk_reveal {m m' : Mem} {b a} (h : Reveal m b m' a) : SzKeep m m' := by
  cases h <;> szk_close
theorem szk_vaOvfNext {m m' : Mem} {b o np} (h : VaOvfNext m b o m' np) : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_revealDead {m m' : Mem} {p} (h : RevealDead m p m') : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_revealMore {m m' : Mem} (h : RevealMore m m') : SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_revealShared {m m' : Mem} (h : RevealShared m m') : SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_expose {m m' : Mem} {b a} (h : Expose m b m' a) : SzKeep m m' := by
  cases h; szk_sat; szk_close
theorem szk_share {m m' : Mem} {b a} (h : Share m b m' a) : SzKeep m m' := by
  cases h; szk_sat; szk_close
theorem szk_ptrToInt {m m' : Mem} {p v} (h : PtrToInt m p m' v) : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_sameObj {m m' : Mem} {p q bk o₁ o₂} (h : SameObj m p q m' bk o₁ o₂) : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_zeroPick {m m' : Mem} {ok p b} (h : ZeroPick m ok p b m') : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_exposeFrags {m m' : Mem} {bs} (h : ExposeFrags m bs m') : SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_revealPtr {m m' : Mem} {p} (h : RevealPtr m p m') : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_revealFrags {m m' : Mem} {bs} (h : RevealFrags m bs m') : SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_decode {m m' : Mem} {c bs v} (h : Decode m c bs m' v) : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_load {m m' : Mem} {c al p b off v} (h : Load m c al p b off m' v) : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_loadChar {m m' : Mem} {s al p b off v} (h : LoadChar m s al p b off m' v) : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_pickAt {m m' : Mem} {b off x} (h : PickAt m b off x m') : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_loadV {m m' : Mem} {c al p b off v} (h : LoadV m c al p b off m' v) : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_store {m m' : Mem} {c al p v b off} (h : Store m c al p v b off m') : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_initialise {m m' : Mem} {c al p v b off} (h : Initialise m c al p v b off m') : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_loadAgg {m m' : Mem} {n al p b off bs} (h : LoadAgg m n al p b off m' bs) : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_storeAgg {m m' : Mem} {n al p bs b off} (h : StoreAgg m n al p bs b off m') : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_initAgg {m m' : Mem} {n al p bs b off} (h : InitAgg m n al p bs b off m') : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_exposeStep {m m' : Mem} {roots} (h : ExposeStep roots m m') : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_exposeClosure {m m' : Mem} {roots} (h : ExposeClosure roots m m') : SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_readOK {m m' : Mem} {a v} (h : ReadOK m a v m') : SzKeep m m' := by
  obtain ⟨_, _, _, _, -, h1, -, h2⟩ := h; szk_sat; szk_close
theorem szk_envOps {A} {m m' : Mem} {ops} (h : EnvOps A m ops m') : SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close

theorem szk_aLoad {o} {m m' : Mem} {c al p b off v} (h : Mem.ALoad o m c al p b off m' v) : SzKeep m m' :=
  szk_loadV h
theorem szk_aStore {o} {m m' : Mem} {c al p v b off} (h : Mem.AStore o m c al p v b off m') : SzKeep m m' :=
  szk_store h
theorem szk_aRmw₁ {o} {m m₁ m₂ m₃ : Mem} {c al p b off x z} (h : Mem.ARmw o m c al p b off m₁ x m₂ z m₃) :
    SzKeep m m₁ := szk_loadV h.1
theorem szk_aRmw₂ {o} {m m₁ m₂ m₃ : Mem} {c al p b off x z} (h : Mem.ARmw o m c al p b off m₁ x m₂ z m₃) :
    SzKeep m₂ m₃ := szk_store h.2
theorem szk_aCasFail {o} {m m' : Mem} {c al p b off v} (h : Mem.ACasFail o m c al p b off m' v) : SzKeep m m' :=
  szk_loadV h
theorem szk_casWriteBack {m m' : Mem} {b off size eb eoff} (h : Mem.CasWriteBack m b off size eb eoff m') :
    SzKeep m m' := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h; szk_close
theorem szk_bfRead {m m' : Mem} {bf b o v} (h : Mem.BFRead m bf b o m' v) : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_bfWrite {m m' : Mem} {bf b o x} (h : Mem.BFWrite m bf b o x m') : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_vaPtrField {m m' : Mem} {bs q} (h : VaPtrField m bs m' q) : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_vaListGet {m m' : Mem} {p b off gp ovf reg} (h : VaListGet m p b off m' gp ovf reg) : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_vaListGetFp {m m' : Mem} {p b off fo ovf reg} (h : VaListGetFp m p b off m' fo ovf reg) :
    SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_conv {T P} {m m' : Mem} {k s d v v'} (h : Conv T P m k s d v m' v') : SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_toAbi {T cs es} {m m' : Mem} {t v a} (h : ToAbi T cs es m t v m' a) : SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_volAbi {T es} {m m' : Mem} {t v a} (h : VolAbi T es m t v m' a) : SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_toAbiList {T cs es} {m m' : Mem} {vs as} (h : ToAbiList T cs es m vs m' as) : SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_ofAbi {T cs es} {m m' : Mem} {t a v} (h : OfAbi T cs es m t a m' v) : SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_ofAbiList {T cs es} {m m' : Mem} {ts as vs} (h : OfAbiList T cs es m ts as m' vs) : SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close

theorem szk_inArgs {L : Linked} {m m' : Mem} {u d body args vs dest} (h : InArgs L m u d body args m' vs dest) :
    SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_allocLocals {L : Linked} {a a' : Act} {m m' : Mem} {xs bs} (h : AllocLocals L a m xs a' m' bs) :
    SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_enter {L : Linked} {a a' : Act} {m m' : Mem} {fs k k'} (h : Enter L a m fs k a' m' k') :
    SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_bindParams {L : Linked} {a a' : Act} {m m' : Mem} {ps vs bs} (h : BindParams L a m ps vs a' m' bs) :
    SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_toAbiRet {L : Linked} {cs es} {m m' : Mem} {t v r} (h : ToAbiRet L cs es m t v m' r) :
    SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_ofAbiRet {L : Linked} {cs es} {m m' : Mem} {t r v} (h : OfAbiRet L cs es m t r m' v) :
    SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_extRetVal {L : Linked} {m m' : Mem} {a rt r v} (h : ExtRetVal L m a rt r m' v) :
    SzKeep m m' := by
  unfold ExtRetVal at h
  split at h
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hl, _, rfl, _⟩ := h
    szk_sat; szk_close
  · exact szk_ofAbiRet h
theorem szk_asmShare {mem roots} {m m' : Mem} (h : AsmShare mem roots m m') : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_asmOps {A mem rs} {m m' : Mem} {ops} (h : AsmOps A mem rs m ops m') : SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_asmArgs {T cs es} {m m' : Mem} {items ins vals rs ds fps ts roots}
    (h : AsmArgs T cs es m items m' ins vals rs ds fps ts roots) : SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_asmStores {es : Array LeanCFrontend.Ast.EnumInfo} {T} {m m' : Mem} {ds vs} (h : AsmStores T es m ds vs m') :
    SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close

theorem szk_atomicRMWNew {T P A op} {m m' : Mem} {x y z} (h : AtomicRMWNew T P A op m x y m' z) :
    SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_atomicSame {m m' : Mem} {x y r} (h : AtomicSame m x y m' r) : SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_atomicStep {X r acc r'} {m m' : Mem} (h : AtomicStep X r m acc r' m') : SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_red {X r r'} {m m' : Mem} (h : Red X r m r' m') : SzKeep m m' := by
  induction h with
  | load _ _ hl => exact szk_loadV hl
  | conv hc => exact szk_conv hc
  | ptrEq _ _ he => exact szk_observe _ _ _ _
  | ptrRel _ _ hs => exact szk_sameObj hs
  | ptrAdd => exact szk_commitAdd _ _ _
  | member => exact szk_commitAdd _ _ _
  | complexPartLoc => exact szk_commitAdd _ _ _
  | ptrDiff _ hs => exact szk_sameObj hs
  | assign _ _ _ hs => exact szk_store hs
  | vmPtrAdd => exact szk_commitAdd _ _ _
  | vmPtrDiff _ hs => exact szk_sameObj hs
  | overflow _ _ _ _ hs => exact szk_store hs
  | memcpy _ _ _ _ hb => exact by szk_close
  | compound _ _ _ hl hc₁ _ _ hc₂ hs =>
    exact (szk_loadV hl).trans ((szk_conv hc₁).trans ((szk_conv hc₂).trans (szk_store hs)))
  | ptrCompound _ _ _ hl _ hs => exact (szk_loadV hl).trans ((szk_commitAdd _ _ _).trans (szk_store hs))
  | incDec _ _ _ _ _ hl _ hs => exact (szk_loadV hl).trans (szk_store hs)
  | ptrIncDec _ _ hl _ hs => exact (szk_loadV hl).trans ((szk_commitAdd _ _ _).trans (szk_store hs))
  | vmPtrCompound _ _ _ hl _ hs => exact (szk_loadV hl).trans ((szk_commitAdd _ _ _).trans (szk_store hs))
  | vmPtrIncDec _ _ hl _ hs => exact (szk_loadV hl).trans ((szk_commitAdd _ _ _).trans (szk_store hs))
  | vlaBoundL _ _ _ _ _ _ hi => exact szk_initialise hi
  | litStartAgg _ _ _ _ _ _ hblk => exact szk_update_of hblk rfl rfl
  | litZero _ _ _ _ _ _ _ hblk => exact szk_update_of hblk rfl rfl
  | litZeroAgg _ _ _ _ _ _ _ hblk => exact szk_update_of hblk rfl rfl
  | litString _ _ _ _ _ _ _ _ _ hblk => exact szk_update_of hblk rfl rfl
  | litStore _ _ _ _ _ _ _ hst => exact szk_initialise hst
  | litStoreBF _ _ _ _ _ _ hw => exact szk_bfWrite hw
  | litBFIndet _ _ _ _ _ _ _ hw => exact szk_bfWrite hw
  | litZeroBF _ _ _ _ _ hw => exact szk_bfWrite hw
  | vaStart => exact ((szk_commit _ _ _).trans (szk_setAt _ _ _ _)).trans (szk_setLive _ _ _ _)
  | vaEnd => exact (szk_commit _ _ _).trans (szk_setLive _ _ _ _)
  | vaCopy =>
    exact (szk_commit _ _ _).trans (((szk_commit _ _ _).trans (szk_setAt _ _ _ _)).trans (szk_setLive _ _ _ _))
  | vaArgReg _ _ hg _ _ hl =>
    exact (szk_vaListGet hg).trans ((szk_commitAdd _ _ _).trans ((szk_load hl).trans (szk_setAt _ _ _ _)))
  | vaArgOvf _ _ hg _ _ _ _ _ hl _ _ _ _ _ hn =>
    exact (szk_vaListGet hg).trans ((szk_commit _ _ _).trans ((szk_load hl).trans
      ((szk_vaOvfNext hn).trans (szk_setAt _ _ _ _))))
  | vaArgSse _ _ hg _ _ hl =>
    exact (szk_vaListGetFp hg).trans ((szk_commitAdd _ _ _).trans ((szk_load hl).trans (szk_setAt _ _ _ _)))
  | vaArgSseOvf _ _ hg _ _ hl _ _ _ _ hn =>
    exact (szk_vaListGetFp hg).trans ((szk_commit _ _ _).trans ((szk_load hl).trans
      ((szk_vaOvfNext hn).trans (szk_setAt _ _ _ _))))
  | fcompound _ _ _ hl hc₁ _ _ hc₂ hs =>
    exact (szk_loadV hl).trans ((szk_conv hc₁).trans ((szk_conv hc₂).trans (szk_store hs)))
  | fincDec _ _ _ hl _ hs => exact (szk_loadV hl).trans (szk_store hs)
  | intPtrAdd _ _ _ hl _ hc hs =>
    exact (szk_loadV hl).trans ((szk_commitAdd _ _ _).trans ((szk_conv hc).trans (szk_store hs)))
  | loadNullptr _ _ hl => exact szk_load hl
  | assignNullptr _ _ _ _ hs => exact szk_store hs
  | bfLoad _ _ _ hr => exact (szk_commit _ _ _).trans (szk_bfRead hr)
  | bfAssign _ _ _ _ _ _ hw => exact (szk_commit _ _ _).trans (szk_bfWrite hw)
  | bfAssignIndet _ _ _ _ _ _ _ hw => exact (szk_commit _ _ _).trans (szk_bfWrite hw)
  | bfCompound _ _ _ _ _ hr hc₁ _ _ hc₂ hw =>
    exact (szk_commit _ _ _).trans ((szk_bfRead hr).trans ((szk_conv hc₁).trans ((szk_conv hc₂).trans (szk_bfWrite hw))))
  | bfIncDec _ _ _ _ _ _ _ hr _ hw => exact (szk_commit _ _ _).trans ((szk_bfRead hr).trans (szk_bfWrite hw))
  | bfFCompound _ _ _ _ _ hr hc₁ _ _ hc₂ _ hw =>
    exact (szk_commit _ _ _).trans ((szk_bfRead hr).trans ((szk_conv hc₁).trans ((szk_conv hc₂).trans (szk_bfWrite hw))))
  | loadAgg _ _ _ _ _ hl => exact szk_loadAgg hl
  | assignAgg _ _ _ _ _ _ _ hs _ _ => exact szk_storeAgg hs
  | memberVal _ _ _ _ hd => exact szk_decode hd
  | defer _ _ _ _ _ hb hb₂ _ ih => exact ih.trans (szk_update_of hb₂ rfl rfl)
  | pendFire hb => exact szk_update_of hb rfl rfl
  | @compoundHeld _ _ _ _ _ _ bs _ _ _ _ _ off blk _ _ _ _ _ _ hb _ ih =>
    exact (szk_update_of (blk' := Mem.setBytes blk off bs) hb rfl rfl).trans ih
  | @vmCompoundHeld _ _ _ _ _ _ _ _ _ bs _ _ _ _ _ _ off blk _ _ _ _ _ hb _ ih =>
    exact (szk_update_of (blk' := Mem.setBytes blk off bs) hb rfl rfl).trans ih
  | memcpyZero _ _ hZd hZs => exact (szk_zeroPick hZd).trans (szk_zeroPick hZs)
  | _ => exact SzKeep.refl _
theorem szk_revealPick {es : Array LeanCFrontend.Ast.EnumInfo} {T r} {m m' : Mem} (h : RevealPick T es r m m') :
    SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_redStar {X e e'} {m m' : Mem} (h : RedStar X e m e' m') : SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_volRMW {es : Array LeanCFrontend.Ast.EnumInfo} {T P r evs r'} {m m' : Mem} (h : VolRMW T es P r m evs r' m') :
    SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_volStep {L : Linked} {a : Act} {r ev r'} {m m' : Mem} (h : VolStep L a r m ev r' m') : SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close
theorem szk_hitEv {L : Linked} {a r acc ev} {m m' : Mem} (h : HitEv L a r acc m ev m') : SzKeep m m' := by
  cases h <;> szk_sat <;> szk_close
theorem szk_atomicVolStep {L : Linked} {a r ev r'} {m m' : Mem} (h : AtomicVolStep L a r m ev r' m') :
    SzKeep m m' := by
  induction h <;> szk_sat <;> szk_close


open VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Proof.CStep

/-! ### Steps -/

/-- The memory of a state (`emit`'s inner state's), if it has one. -/
def memOf : State → Option Mem
  | .stmt _ _ _ _ m | .expr _ _ _ _ _ m | .ret _ _ _ _ m | .wait _ m => some m
  | .emit _ s => memOf s
  | .wrong | .envWrong | .halted | .trapped | .refused => none

theorem szk_callStep {L : Linked} {E : EnvSpec} {log e c k a stk m l s}
    (h : CallStep L E log e c k a stk m l s) : ∀ m', memOf s = some m' → SzKeep m m' := by
  intro m' hm'
  cases h
  all_goals simp only [memOf, Option.some.injEq, reduceCtorEq] at hm'
  all_goals (try subst hm')
  all_goals szk_sat
  all_goals first
    | szk_close
    -- `externalMem`: the result object, allocated since `m`, updated.
    | ((repeat szk_one)
       refine szk_update_fresh ?_ ?_
       · szk_close
       · have hb := szk_alloc_snd (by assumption)
         rw [hb]; apply SzKeep.next_le; szk_close)

/-- **Every step keeps the alignment and size of the blocks below the
source's `next`**, when both states have a memory. -/
theorem szKeep_step {L : Linked} {E : EnvSpec} {log s l s'} (h : Step L E log s l s') :
    ∀ m m', memOf s = some m → memOf s' = some m' → SzKeep m m' := by
  intro m m' hm hm'
  cases h
  case call =>
    simp only [memOf, Option.some.injEq] at hm; subst hm
    exact szk_callStep (by assumption) m' hm'
  all_goals simp only [memOf, Option.some.injEq, reduceCtorEq] at hm hm'
  all_goals (try (split at hm' <;> simp only [memOf, Option.some.injEq] at hm'))
  all_goals (try (rw [hm] at hm'; cases hm'; exact SzKeep.refl _))
  all_goals (try subst hm)
  all_goals (try subst hm')
  all_goals szk_sat
  all_goals szk_close

end VerifiedCC.Logic.VCG.Size
