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
# Existing blocks keep their alignment and owner (a copy of `ShapeKeep` for `Block.owner`)

**`OwnKeep m m'`**: every block of `m` below `m.next` is a block of
`m'`, with the same alignment (`Block.align`) and kind (`Block.kind`),
and `m'.next` is not below `m.next`. The runtime memory transitions of
`Step` change no alignment or kind of a block below the source's `next`: they write
contents, flags and addresses, free, or allocate at `next` (`owk_*`, for
the memory functions and relations the steps use; `owk_update` takes the
equalities a direct `Mem.update` must keep, which the uses supply). Not
every memory function is one: the contract projection `Mem.envView`
may change a `const` object's kind, and has no lemma here.
`ownKeep_step` (OwnKeepStep.lean) splits over every constructor of
`Step`, so it is the exhaustive statement.

This is the fact the bound store of a VLA declarator
(`Step.vlaBoundV`, `Mem.Initialise`) needs of the bound's object: it is
still an object (`Block.isObject`) at the alignment of its allocation
(`AllocLocals`), which the locals' shape records for the locals of an
activation (`ActShape`, lifted to states by `StateShape`,
LocalShape.lean).

`owk_sat` adds, for every hypothesis one of a fixed list of `owk_*`
relation lemmas applies to, the `OwnKeep` fact it gives, skipping a
fact of a memory with itself (up to reducible unfolding); `owk_close`
then chains the facts and the memory functions of the goal
(`OwnKeep.trans`), never through such a fact.
-/

namespace VerifiedCC.Logic.VCG.Own

open VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Proof.CStep

/-- Every block of `m` below `m.next` is one of `m'` with its alignment
and kind, and `m'.next` is not below `m.next`. -/
def OwnKeep (m m' : Mem) : Prop :=
  m.next ≤ m'.next ∧ ∀ b blk, b < m.next → m.blocks b = some blk →
    ∃ blk', m'.blocks b = some blk' ∧ blk'.align = blk.align ∧ blk'.owner = blk.owner

theorem OwnKeep.refl (m : Mem) : OwnKeep m m := ⟨Nat.le_refl _, fun _ blk _ h => ⟨blk, h, rfl, rfl⟩⟩

theorem OwnKeep.trans {m₁ m₂ m₃ : Mem} (h₁ : OwnKeep m₁ m₂) (h₂ : OwnKeep m₂ m₃) : OwnKeep m₁ m₃ := by
  refine ⟨Nat.le_trans h₁.1 h₂.1, fun b blk hb hblk => ?_⟩
  obtain ⟨blk₂, hb₂, ha₂, hk₂⟩ := h₁.2 b blk hb hblk
  obtain ⟨blk₃, hb₃, ha₃, hk₃⟩ := h₂.2 b blk₂ (Nat.lt_of_lt_of_le hb h₁.1) hb₂
  exact ⟨blk₃, hb₃, ha₃.trans ha₂, hk₃.trans hk₂⟩

theorem OwnKeep.of_eq {m m' : Mem} (h : m' = m) : OwnKeep m m' := h ▸ OwnKeep.refl m

theorem owk_of_blocks {m m' : Mem} (hb : m'.blocks = m.blocks) (hn : m'.next = m.next) : OwnKeep m m' :=
  ⟨hn ▸ Nat.le_refl _, fun b blk _ h => ⟨blk, by rw [hb]; exact h, rfl, rfl⟩⟩

/-! ### The memory functions -/

theorem owk_update {m : Mem} {b : BlockId} {blk' : Block}
    (h : ∀ blk, m.blocks b = some blk → blk'.align = blk.align ∧ blk'.owner = blk.owner) :
    OwnKeep m (m.update b blk') := by
  refine ⟨Nat.le_refl _, fun b₀ blk _ hb => ?_⟩
  by_cases e : b₀ = b
  · subst e; exact ⟨blk', update_self .., (h blk hb).1, (h blk hb).2⟩
  · exact ⟨blk, by rw [update_ne _ _ e]; exact hb, rfl, rfl⟩

/-- An update of a block from itself (`update_of`'s premise) that keeps
its alignment and kind. -/
theorem owk_update_of {m : Mem} {b : BlockId} {blk blk' : Block} (hb : m.blocks b = some blk)
    (ha : blk'.align = blk.align) (hk : blk'.owner = blk.owner) : OwnKeep m (m.update b blk') :=
  owk_update fun x hx => by rw [hb] at hx; cases hx; exact ⟨ha, hk⟩

/-- A block put at `next` (`alloc`, `allocArg`, `allocTls`). -/
theorem owk_atNext {m m' : Mem} {blk : Block} (hb : m'.blocks = (m.update m.next blk).blocks)
    (hn : m.next ≤ m'.next) : OwnKeep m m' := by
  refine ⟨hn, fun b x hlt hx => ⟨x, ?_, rfl, rfl⟩⟩
  rw [hb, update_ne _ _ (Nat.ne_of_lt hlt)]; exact hx

theorem owk_alloc (m : Mem) (n al ty k o rl) : OwnKeep m (m.alloc n al ty k o rl).1 :=
  owk_atNext rfl (Nat.le_succ _)

theorem owk_allocEq {m m' : Mem} {n al ty kind owner rl b} (h : m.alloc n al ty kind owner rl = (m', b)) :
    OwnKeep m m' := by
  have := owk_alloc m n al ty kind owner rl
  rw [h] at this; exact this

theorem owk_allocArg (m : Mem) (size align c a) : OwnKeep m (m.allocArg size align c a).1 :=
  owk_atNext rfl (Nat.le_succ _)

theorem owk_allocTls {L : Linked} {m m' : Mem} {s b} (h : m.allocTls L s = some (m', b)) : OwnKeep m m' := by
  unfold Mem.allocTls at h
  cases h' : L.tlsBlockOf s m.clock <;> simp [h'] at h
  obtain ⟨rfl, -⟩ := h
  exact owk_atNext rfl (Nat.le_succ _)

theorem owk_startTls (L : Linked) : ∀ (m : Mem) bs, OwnKeep m (Mem.startTls L m bs).1
  | _, [] => OwnKeep.refl _
  | m, (b₀, s) :: bs => by
    unfold Mem.startTls; split
    · next m₁ b h => exact (owk_allocTls h).trans (owk_startTls L m₁ bs)
    · exact owk_startTls L m bs

theorem owk_threadStart (L : Linked) (m : Mem) : OwnKeep m (m.threadStart L).1 := by
  have h := owk_startTls L m L.tlsSyms
  exact ⟨h.1, h.2⟩

theorem owk_free (m : Mem) (b : BlockId) (blk : Block)
    (h : ∀ x, m.blocks b = some x → blk.align = x.align ∧ blk.owner = x.owner) : OwnKeep m (m.free b blk) :=
  (owk_update (blk' := { blk with alive := false, died := some m.clock }) h).trans
    (owk_of_blocks rfl rfl)

theorem owk_freeAll : ∀ (m : Mem) (bs : List BlockId), OwnKeep m (m.freeAll bs)
  | _, [] => OwnKeep.refl _
  | m, b :: bs => by
    unfold Mem.freeAll; split
    · next blk hb =>
      exact (owk_free m b blk fun x hx => by rw [hb] at hx; cases hx; exact ⟨rfl, rfl⟩).trans (owk_freeAll _ bs)
    · exact owk_freeAll m bs

theorem owk_commit (m : Mem) (p s) : OwnKeep m (m.commit p s) :=
  owk_of_blocks (commit_blocks m p s) (commit_next m p s)
theorem owk_commitAdd (m : Mem) (p k) : OwnKeep m (m.commitAdd p k) := by
  unfold Mem.commitAdd; split
  · exact OwnKeep.refl m
  · exact owk_commit m p _
theorem owk_link (m : Mem) (i j) : OwnKeep m (m.link i j) := owk_of_blocks rfl rfl
theorem owk_bumpAmb (m : Mem) : OwnKeep m m.bumpAmb := owk_of_blocks rfl rfl
theorem owk_observe (m : Mem) (p q r) : OwnKeep m (m.observe p q r) := owk_of_blocks rfl rfl
theorem owk_recordRet (m : Mem) : OwnKeep m m.recordRet := owk_of_blocks rfl rfl
theorem owk_pushView (m : Mem) : OwnKeep m m.pushView := owk_of_blocks rfl rfl
theorem owk_popView (m : Mem) : OwnKeep m m.popView := owk_of_blocks rfl rfl
theorem owk_recordExt (m : Mem) (sym h c) : OwnKeep m (m.recordExt sym h c) := owk_of_blocks rfl rfl
theorem owk_setLive (m : Mem) (b off x) : OwnKeep m (m.setLive b off x) := owk_of_blocks rfl rfl
theorem owk_setAt (m : Mem) (b off bs) : OwnKeep m (m.setAt b off bs) := by
  unfold Mem.setAt; split
  · next blk hb => exact owk_update_of hb rfl rfl
  · exact OwnKeep.refl m
theorem owk_vaInstall : ∀ (m : Mem) (R O : BlockId) (xs : List VaSlot), OwnKeep m (m.vaInstall R O xs)
  | _, _, _, [] => OwnKeep.refl _
  | m, R, O, x :: r => by
    unfold Mem.vaInstall
    split <;> (refine OwnKeep.trans ?_ (owk_vaInstall _ R O r); exact (owk_setAt _ _ _ _).trans (owk_of_blocks rfl rfl))
theorem owk_asmKill (rs) (m : Mem) : OwnKeep m (asmKill rs m) := by
  refine ⟨Nat.le_refl _, fun b blk _ hb => ?_⟩
  simp [asmKill, hb]
theorem owk_withAddrs (m : Mem) (f) : OwnKeep m (m.withAddrs f) := by
  refine ⟨Nat.le_refl _, fun b blk _ hb => ?_⟩
  simp [Mem.withAddrs, hb]

open Lean Elab Tactic Meta in
/-- For every hypothesis of the goal that one of a fixed list of `owk_*`
relation lemmas (`names`, each from its declaration on) applies to, add
the `OwnKeep` fact it gives (not one of a memory with itself, up to
reducible unfolding). A lemma outside the list, `owk_update` say, gives
no fact here. -/
elab "owk_sat" : tactic => withMainContext do
  let names : Array Name := #[
    `VerifiedCC.Logic.VCG.Own.owk_reveal, `VerifiedCC.Logic.VCG.Own.owk_expose, `VerifiedCC.Logic.VCG.Own.owk_share,
    `VerifiedCC.Logic.VCG.Own.owk_ptrToInt, `VerifiedCC.Logic.VCG.Own.owk_sameObj, `VerifiedCC.Logic.VCG.Own.owk_zeroPick,
    `VerifiedCC.Logic.VCG.Own.owk_revealDead, `VerifiedCC.Logic.VCG.Own.owk_exposeFrags, `VerifiedCC.Logic.VCG.Own.owk_revealPtr,
    `VerifiedCC.Logic.VCG.Own.owk_revealFrags, `VerifiedCC.Logic.VCG.Own.owk_decode, `VerifiedCC.Logic.VCG.Own.owk_load,
    `VerifiedCC.Logic.VCG.Own.owk_loadChar, `VerifiedCC.Logic.VCG.Own.owk_pickAt, `VerifiedCC.Logic.VCG.Own.owk_loadV,
    `VerifiedCC.Logic.VCG.Own.owk_store, `VerifiedCC.Logic.VCG.Own.owk_initialise, `VerifiedCC.Logic.VCG.Own.owk_loadAgg,
    `VerifiedCC.Logic.VCG.Own.owk_storeAgg, `VerifiedCC.Logic.VCG.Own.owk_initAgg,
    `VerifiedCC.Logic.VCG.Own.owk_exposeStep, `VerifiedCC.Logic.VCG.Own.owk_exposeClosure,
    `VerifiedCC.Logic.VCG.Own.owk_revealMore, `VerifiedCC.Logic.VCG.Own.owk_revealShared, `VerifiedCC.Logic.VCG.Own.owk_readOK,
    `VerifiedCC.Logic.VCG.Own.owk_envOps, `VerifiedCC.Logic.VCG.Own.owk_vaOvfNext,
    `VerifiedCC.Logic.VCG.Own.owk_aLoad, `VerifiedCC.Logic.VCG.Own.owk_aStore, `VerifiedCC.Logic.VCG.Own.owk_aRmw₁,
    `VerifiedCC.Logic.VCG.Own.owk_aRmw₂, `VerifiedCC.Logic.VCG.Own.owk_aCasFail, `VerifiedCC.Logic.VCG.Own.owk_casWriteBack,
    `VerifiedCC.Logic.VCG.Own.owk_bfRead, `VerifiedCC.Logic.VCG.Own.owk_bfWrite, `VerifiedCC.Logic.VCG.Own.owk_vaPtrField,
    `VerifiedCC.Logic.VCG.Own.owk_vaListGet, `VerifiedCC.Logic.VCG.Own.owk_vaListGetFp,
    `VerifiedCC.Logic.VCG.Own.owk_conv, `VerifiedCC.Logic.VCG.Own.owk_toAbi, `VerifiedCC.Logic.VCG.Own.owk_volAbi,
    `VerifiedCC.Logic.VCG.Own.owk_toAbiList, `VerifiedCC.Logic.VCG.Own.owk_ofAbi, `VerifiedCC.Logic.VCG.Own.owk_ofAbiList,
    `VerifiedCC.Logic.VCG.Own.owk_inArgs, `VerifiedCC.Logic.VCG.Own.owk_allocTls, `VerifiedCC.Logic.VCG.Own.owk_allocEq,
    `VerifiedCC.Logic.VCG.Own.owk_allocLocals, `VerifiedCC.Logic.VCG.Own.owk_enter, `VerifiedCC.Logic.VCG.Own.owk_bindParams,
    `VerifiedCC.Logic.VCG.Own.owk_toAbiRet, `VerifiedCC.Logic.VCG.Own.owk_ofAbiRet, `VerifiedCC.Logic.VCG.Own.owk_extRetVal,
    `VerifiedCC.Logic.VCG.Own.owk_asmShare, `VerifiedCC.Logic.VCG.Own.owk_asmOps, `VerifiedCC.Logic.VCG.Own.owk_asmArgs,
    `VerifiedCC.Logic.VCG.Own.owk_asmStores,
    `VerifiedCC.Logic.VCG.Own.owk_atomicRMWNew, `VerifiedCC.Logic.VCG.Own.owk_atomicSame,
    `VerifiedCC.Logic.VCG.Own.owk_atomicStep, `VerifiedCC.Logic.VCG.Own.owk_red, `VerifiedCC.Logic.VCG.Own.owk_revealPick,
    `VerifiedCC.Logic.VCG.Own.owk_redStar, `VerifiedCC.Logic.VCG.Own.owk_volRMW, `VerifiedCC.Logic.VCG.Own.owk_volStep,
    `VerifiedCC.Logic.VCG.Own.owk_hitEv, `VerifiedCC.Logic.VCG.Own.owk_atomicVolStep]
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
        -- Skip a fact of a memory with itself (`owk_close` would loop on it).
        if let some (a, b) := t.app2? ``OwnKeep then
          if ← withReducible (isDefEq a b) then continue
        facts := facts.push (t, e)
      catch _ => pure ()
  for (t, e) in facts do
    liftMetaTactic fun g => do
      let g ← g.assert `shk t e
      let (_, g) ← g.intro1P
      pure [g]

/-- An update of a block `b` of `Y`, from a memory `S` it keeps the
shape of: the new block has the alignment and kind of `S`'s. -/
theorem owk_update_after {S Y : Mem} {b : BlockId} {blk' : Block} (h : OwnKeep S Y)
    (hs : ∀ x, b < S.next → S.blocks b = some x → blk'.align = x.align ∧ blk'.owner = x.owner) :
    OwnKeep S (Y.update b blk') := by
  refine ⟨h.1, fun b₀ x hlt hx => ?_⟩
  by_cases e : b₀ = b
  · subst e; exact ⟨blk', update_self .., (hs x hlt hx).1, (hs x hlt hx).2⟩
  · obtain ⟨y, hy, ha, hk⟩ := h.2 b₀ x hlt hx
    exact ⟨y, by rw [update_ne _ _ e]; exact hy, ha, hk⟩

/-- An update of a block at or above `S.next` (one allocated since `S`):
`S`'s blocks keep their shape. -/
theorem owk_update_fresh {S Y : Mem} {b : BlockId} {blk' : Block} (h : OwnKeep S Y) (hb : S.next ≤ b) :
    OwnKeep S (Y.update b blk') :=
  owk_update_after h fun _ hlt _ => absurd hb (Nat.not_le.2 hlt)

theorem OwnKeep.next_le {m m' : Mem} (h : OwnKeep m m') : m.next ≤ m'.next := h.1

theorem owk_alloc_snd {m m' : Mem} {n al ty kind owner rl b} (h : m.alloc n al ty kind owner rl = (m', b)) :
    b = m.next := by
  have : (m.alloc n al ty kind owner rl).2 = m.next := rfl
  rw [h] at this; exact this

theorem owk_free_after {S Y : Mem} {b : BlockId} {blk : Block} (h : OwnKeep S Y)
    (hs : ∀ x, b < S.next → S.blocks b = some x → blk.align = x.align ∧ blk.owner = x.owner) :
    OwnKeep S (Y.free b blk) :=
  (owk_update_after (blk' := { blk with alive := false, died := some Y.clock }) h hs).trans (owk_of_blocks rfl rfl)

theorem asmAccess_blocks {mem rs m w a b blk base} (h : AsmAccess mem rs m w a b blk base) : m.blocks b = some blk := by
  rcases h with ⟨_, _, _, _, h, _⟩ | ⟨_, h, _⟩
  · exact h
  · exact h.1

/-- The side condition of `owk_update_after`: the new block is the old one
(of the source, or of an intermediate memory that keeps the source's
shape, `OwnKeep S Y`) with other fields changed. -/
macro "owk_side" : tactic =>
  `(tactic| focus
      intro x hlt hx
      (try have := (‹SharedAt _ _ _ _ _›).1)
      (try have := asmAccess_blocks ‹AsmAccess _ _ _ _ _ _ _ _›)
      first
        | exact absurd hlt (Nat.lt_irrefl _)
        | (simp_all only [Option.some.injEq, Mem.setBytes, and_self]; done)
        | (simp_all only [Option.some.injEq, Mem.setBytes, and_self]; (constructor <;> with_unfolding_all rfl); done)
        | (obtain ⟨_, h1, h2, h3⟩ := (‹OwnKeep _ _›).2 _ _ hlt hx
           simp_all only [Option.some.injEq, Mem.setBytes, and_self]; done))

open Lean Elab Tactic Meta in
/-- Reduce a goal `OwnKeep S T` to `OwnKeep S A` by a fact
`OwnKeep A T` of the context with `A` not `T`. -/
elab "owk_back" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some (S, T) := tgt.app2? ``OwnKeep | throwError "owk_back: not a OwnKeep goal"
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some (A, B) := ty.app2? ``OwnKeep then
      if ← withReducible (isDefEq A B) then continue
      if ← withReducible (isDefEq B T) then
        let newG ← mkFreshExprMVar (mkApp2 (mkConst ``OwnKeep) S A)
        g.assign (mkApp5 (mkConst ``OwnKeep.trans) S A T newG d.toExpr)
        replaceMainGoal [newG.mvarId!]
        return
  throwError "owk_back: no fact"


open Lean Elab Tactic Meta in
/-- Fail unless the goal is `OwnKeep S T` with `T` (or the memory `T`
projects) an application of `f`. -/
elab "owk_head " f:ident : tactic => withMainContext do
  let c ← realizeGlobalConstNoOverloadWithInfo f
  let tgt ← instantiateMVars (← getMainTarget)
  let some (_, T) := tgt.app2? ``OwnKeep | throwError "owk_head: not a OwnKeep goal"
  let T := if T.isAppOfArity ``Prod.fst 3 then T.appArg! else
    match T with
    | .proj _ _ x => x
    | _ => T
  unless T.getAppFn.isConstOf c do throwError "owk_head: not {c}"

/-- One step of `owk_close`, committed to: no backtracking. Each memory
function's lemma is tried only on a target that applies it (`owk_head`):
by structure eta, some would unify with any memory. -/
macro "owk_one" : tactic =>
  `(tactic| first
    | with_reducible exact OwnKeep.refl _
    | with_reducible assumption
    | (with_reducible exact owk_of_blocks rfl rfl)
    | owk_back
    | (owk_head Mem.commit; with_reducible refine OwnKeep.trans ?_ (owk_commit _ _ _))
    | (owk_head Mem.commitAdd; with_reducible refine OwnKeep.trans ?_ (owk_commitAdd _ _ _))
    | (owk_head Mem.link; with_reducible refine OwnKeep.trans ?_ (owk_link _ _ _))
    | (owk_head Mem.bumpAmb; with_reducible refine OwnKeep.trans ?_ (owk_bumpAmb _))
    | (owk_head Mem.observe; with_reducible refine OwnKeep.trans ?_ (owk_observe _ _ _ _))
    | (owk_head Mem.recordRet; with_reducible refine OwnKeep.trans ?_ (owk_recordRet _))
    | (owk_head Mem.pushView; with_reducible refine OwnKeep.trans ?_ (owk_pushView _))
    | (owk_head Mem.popView; with_reducible refine OwnKeep.trans ?_ (owk_popView _))
    | (owk_head Mem.recordExt; with_reducible refine OwnKeep.trans ?_ (owk_recordExt _ _ _ _))
    | (owk_head Mem.setLive; with_reducible refine OwnKeep.trans ?_ (owk_setLive _ _ _ _))
    | (owk_head Mem.setAt; with_reducible refine OwnKeep.trans ?_ (owk_setAt _ _ _ _))
    | (owk_head Mem.vaInstall; with_reducible refine OwnKeep.trans ?_ (owk_vaInstall _ _ _ _))
    | (owk_head asmKill; with_reducible refine OwnKeep.trans ?_ (owk_asmKill _ _))
    | (owk_head Mem.withAddrs; with_reducible refine OwnKeep.trans ?_ (owk_withAddrs _ _))
    | (owk_head Mem.freeAll; with_reducible refine OwnKeep.trans ?_ (owk_freeAll _ _))
    | (owk_head Mem.alloc; with_reducible refine OwnKeep.trans ?_ (owk_alloc _ _ _ _ _ _ _))
    | (owk_head Mem.allocArg; with_reducible refine OwnKeep.trans ?_ (owk_allocArg _ _ _ _ _))
    | (owk_head Mem.threadStart; with_reducible refine OwnKeep.trans ?_ (owk_threadStart _ _))
    | (owk_head Mem.free; (with_reducible refine owk_free_after ?_ ?_); rotate_left; owk_side)
    | (owk_head Mem.update; (with_reducible refine owk_update_after ?_ ?_); rotate_left; owk_side))

/-- Chain the `OwnKeep` facts of the context and the memory functions of
the goal, from its target back to its source (matching up to reducible
unfolding only), without backtracking: each step takes the first
alternative that applies. -/
macro "owk_close" : tactic => `(tactic| focus ((repeat owk_one); done))

/-! ### The memory relations -/

theorem owk_reveal {m m' : Mem} {b a} (h : Reveal m b m' a) : OwnKeep m m' := by
  cases h <;> owk_close
theorem owk_vaOvfNext {m m' : Mem} {b o np} (h : VaOvfNext m b o m' np) : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_revealDead {m m' : Mem} {p} (h : RevealDead m p m') : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_revealMore {m m' : Mem} (h : RevealMore m m') : OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_revealShared {m m' : Mem} (h : RevealShared m m') : OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_expose {m m' : Mem} {b a} (h : Expose m b m' a) : OwnKeep m m' := by
  cases h; owk_sat; owk_close
theorem owk_share {m m' : Mem} {b a} (h : Share m b m' a) : OwnKeep m m' := by
  cases h; owk_sat; owk_close
theorem owk_ptrToInt {m m' : Mem} {p v} (h : PtrToInt m p m' v) : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_sameObj {m m' : Mem} {p q bk o₁ o₂} (h : SameObj m p q m' bk o₁ o₂) : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_zeroPick {m m' : Mem} {ok p b} (h : ZeroPick m ok p b m') : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_exposeFrags {m m' : Mem} {bs} (h : ExposeFrags m bs m') : OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_revealPtr {m m' : Mem} {p} (h : RevealPtr m p m') : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_revealFrags {m m' : Mem} {bs} (h : RevealFrags m bs m') : OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_decode {m m' : Mem} {c bs v} (h : Decode m c bs m' v) : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_load {m m' : Mem} {c al p b off v} (h : Load m c al p b off m' v) : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_loadChar {m m' : Mem} {s al p b off v} (h : LoadChar m s al p b off m' v) : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_pickAt {m m' : Mem} {b off x} (h : PickAt m b off x m') : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_loadV {m m' : Mem} {c al p b off v} (h : LoadV m c al p b off m' v) : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_store {m m' : Mem} {c al p v b off} (h : Store m c al p v b off m') : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_initialise {m m' : Mem} {c al p v b off} (h : Initialise m c al p v b off m') : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_loadAgg {m m' : Mem} {n al p b off bs} (h : LoadAgg m n al p b off m' bs) : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_storeAgg {m m' : Mem} {n al p bs b off} (h : StoreAgg m n al p bs b off m') : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_initAgg {m m' : Mem} {n al p bs b off} (h : InitAgg m n al p bs b off m') : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_exposeStep {m m' : Mem} {roots} (h : ExposeStep roots m m') : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_exposeClosure {m m' : Mem} {roots} (h : ExposeClosure roots m m') : OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_readOK {m m' : Mem} {a v} (h : ReadOK m a v m') : OwnKeep m m' := by
  obtain ⟨_, _, _, _, -, h1, -, h2⟩ := h; owk_sat; owk_close
theorem owk_envOps {A} {m m' : Mem} {ops} (h : EnvOps A m ops m') : OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close

theorem owk_aLoad {o} {m m' : Mem} {c al p b off v} (h : Mem.ALoad o m c al p b off m' v) : OwnKeep m m' :=
  owk_loadV h
theorem owk_aStore {o} {m m' : Mem} {c al p v b off} (h : Mem.AStore o m c al p v b off m') : OwnKeep m m' :=
  owk_store h
theorem owk_aRmw₁ {o} {m m₁ m₂ m₃ : Mem} {c al p b off x z} (h : Mem.ARmw o m c al p b off m₁ x m₂ z m₃) :
    OwnKeep m m₁ := owk_loadV h.1
theorem owk_aRmw₂ {o} {m m₁ m₂ m₃ : Mem} {c al p b off x z} (h : Mem.ARmw o m c al p b off m₁ x m₂ z m₃) :
    OwnKeep m₂ m₃ := owk_store h.2
theorem owk_aCasFail {o} {m m' : Mem} {c al p b off v} (h : Mem.ACasFail o m c al p b off m' v) : OwnKeep m m' :=
  owk_loadV h
theorem owk_casWriteBack {m m' : Mem} {b off size eb eoff} (h : Mem.CasWriteBack m b off size eb eoff m') :
    OwnKeep m m' := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h; owk_close
theorem owk_bfRead {m m' : Mem} {bf b o v} (h : Mem.BFRead m bf b o m' v) : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_bfWrite {m m' : Mem} {bf b o x} (h : Mem.BFWrite m bf b o x m') : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_vaPtrField {m m' : Mem} {bs q} (h : VaPtrField m bs m' q) : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_vaListGet {m m' : Mem} {p b off gp ovf reg} (h : VaListGet m p b off m' gp ovf reg) : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_vaListGetFp {m m' : Mem} {p b off fo ovf reg} (h : VaListGetFp m p b off m' fo ovf reg) :
    OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_conv {T P} {m m' : Mem} {k s d v v'} (h : Conv T P m k s d v m' v') : OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_toAbi {T cs es} {m m' : Mem} {t v a} (h : ToAbi T cs es m t v m' a) : OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_volAbi {T es} {m m' : Mem} {t v a} (h : VolAbi T es m t v m' a) : OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_toAbiList {T cs es} {m m' : Mem} {vs as} (h : ToAbiList T cs es m vs m' as) : OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_ofAbi {T cs es} {m m' : Mem} {t a v} (h : OfAbi T cs es m t a m' v) : OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_ofAbiList {T cs es} {m m' : Mem} {ts as vs} (h : OfAbiList T cs es m ts as m' vs) : OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close

theorem owk_inArgs {L : Linked} {m m' : Mem} {u d body args vs dest} (h : InArgs L m u d body args m' vs dest) :
    OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_allocLocals {L : Linked} {a a' : Act} {m m' : Mem} {xs bs} (h : AllocLocals L a m xs a' m' bs) :
    OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_enter {L : Linked} {a a' : Act} {m m' : Mem} {fs k k'} (h : Enter L a m fs k a' m' k') :
    OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_bindParams {L : Linked} {a a' : Act} {m m' : Mem} {ps vs bs} (h : BindParams L a m ps vs a' m' bs) :
    OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_toAbiRet {L : Linked} {cs es} {m m' : Mem} {t v r} (h : ToAbiRet L cs es m t v m' r) :
    OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_ofAbiRet {L : Linked} {cs es} {m m' : Mem} {t r v} (h : OfAbiRet L cs es m t r m' v) :
    OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_extRetVal {L : Linked} {m m' : Mem} {a rt r v} (h : ExtRetVal L m a rt r m' v) :
    OwnKeep m m' := by
  unfold ExtRetVal at h
  split at h
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hl, _, rfl, _⟩ := h
    owk_sat; owk_close
  · exact owk_ofAbiRet h
theorem owk_asmShare {mem roots} {m m' : Mem} (h : AsmShare mem roots m m') : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_asmOps {A mem rs} {m m' : Mem} {ops} (h : AsmOps A mem rs m ops m') : OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_asmArgs {T cs es} {m m' : Mem} {items ins vals rs ds fps ts roots}
    (h : AsmArgs T cs es m items m' ins vals rs ds fps ts roots) : OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_asmStores {es : Array LeanCFrontend.Ast.EnumInfo} {T} {m m' : Mem} {ds vs} (h : AsmStores T es m ds vs m') :
    OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close

theorem owk_atomicRMWNew {T P A op} {m m' : Mem} {x y z} (h : AtomicRMWNew T P A op m x y m' z) :
    OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_atomicSame {m m' : Mem} {x y r} (h : AtomicSame m x y m' r) : OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_atomicStep {X r acc r'} {m m' : Mem} (h : AtomicStep X r m acc r' m') : OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_red {X r r'} {m m' : Mem} (h : Red X r m r' m') : OwnKeep m m' := by
  induction h with
  | load _ _ hl => exact owk_loadV hl
  | conv hc => exact owk_conv hc
  | ptrEq _ _ he => exact owk_observe _ _ _ _
  | ptrRel _ _ hs => exact owk_sameObj hs
  | ptrAdd => exact owk_commitAdd _ _ _
  | member => exact owk_commitAdd _ _ _
  | complexPartLoc => exact owk_commitAdd _ _ _
  | ptrDiff _ hs => exact owk_sameObj hs
  | assign _ _ _ hs => exact owk_store hs
  | vmPtrAdd => exact owk_commitAdd _ _ _
  | vmPtrDiff _ hs => exact owk_sameObj hs
  | overflow _ _ _ _ hs => exact owk_store hs
  | memcpy _ _ _ _ hb => exact by owk_close
  | compound _ _ _ hl hc₁ _ _ hc₂ hs =>
    exact (owk_loadV hl).trans ((owk_conv hc₁).trans ((owk_conv hc₂).trans (owk_store hs)))
  | ptrCompound _ _ _ hl _ hs => exact (owk_loadV hl).trans ((owk_commitAdd _ _ _).trans (owk_store hs))
  | incDec _ _ _ _ _ hl _ hs => exact (owk_loadV hl).trans (owk_store hs)
  | ptrIncDec _ _ hl _ hs => exact (owk_loadV hl).trans ((owk_commitAdd _ _ _).trans (owk_store hs))
  | vmPtrCompound _ _ _ hl _ hs => exact (owk_loadV hl).trans ((owk_commitAdd _ _ _).trans (owk_store hs))
  | vmPtrIncDec _ _ hl _ hs => exact (owk_loadV hl).trans ((owk_commitAdd _ _ _).trans (owk_store hs))
  | vlaBoundL _ _ _ _ _ _ hi => exact owk_initialise hi
  | litStartAgg _ _ _ _ _ _ hblk => exact owk_update_of hblk rfl rfl
  | litZero _ _ _ _ _ _ _ hblk => exact owk_update_of hblk rfl rfl
  | litZeroAgg _ _ _ _ _ _ _ hblk => exact owk_update_of hblk rfl rfl
  | litString _ _ _ _ _ _ _ _ _ hblk => exact owk_update_of hblk rfl rfl
  | litStore _ _ _ _ _ _ _ hst => exact owk_initialise hst
  | litStoreBF _ _ _ _ _ _ hw => exact owk_bfWrite hw
  | litBFIndet _ _ _ _ _ _ _ hw => exact owk_bfWrite hw
  | litZeroBF _ _ _ _ _ hw => exact owk_bfWrite hw
  | vaStart => exact ((owk_commit _ _ _).trans (owk_setAt _ _ _ _)).trans (owk_setLive _ _ _ _)
  | vaEnd => exact (owk_commit _ _ _).trans (owk_setLive _ _ _ _)
  | vaCopy =>
    exact (owk_commit _ _ _).trans (((owk_commit _ _ _).trans (owk_setAt _ _ _ _)).trans (owk_setLive _ _ _ _))
  | vaArgReg _ _ hg _ _ hl =>
    exact (owk_vaListGet hg).trans ((owk_commitAdd _ _ _).trans ((owk_load hl).trans (owk_setAt _ _ _ _)))
  | vaArgOvf _ _ hg _ _ _ _ _ hl _ _ _ _ _ hn =>
    exact (owk_vaListGet hg).trans ((owk_commit _ _ _).trans ((owk_load hl).trans
      ((owk_vaOvfNext hn).trans (owk_setAt _ _ _ _))))
  | vaArgSse _ _ hg _ _ hl =>
    exact (owk_vaListGetFp hg).trans ((owk_commitAdd _ _ _).trans ((owk_load hl).trans (owk_setAt _ _ _ _)))
  | vaArgSseOvf _ _ hg _ _ hl _ _ _ _ hn =>
    exact (owk_vaListGetFp hg).trans ((owk_commit _ _ _).trans ((owk_load hl).trans
      ((owk_vaOvfNext hn).trans (owk_setAt _ _ _ _))))
  | fcompound _ _ _ hl hc₁ _ _ hc₂ hs =>
    exact (owk_loadV hl).trans ((owk_conv hc₁).trans ((owk_conv hc₂).trans (owk_store hs)))
  | fincDec _ _ _ hl _ hs => exact (owk_loadV hl).trans (owk_store hs)
  | intPtrAdd _ _ _ hl _ hc hs =>
    exact (owk_loadV hl).trans ((owk_commitAdd _ _ _).trans ((owk_conv hc).trans (owk_store hs)))
  | loadNullptr _ _ hl => exact owk_load hl
  | assignNullptr _ _ _ _ hs => exact owk_store hs
  | bfLoad _ _ _ hr => exact (owk_commit _ _ _).trans (owk_bfRead hr)
  | bfAssign _ _ _ _ _ _ hw => exact (owk_commit _ _ _).trans (owk_bfWrite hw)
  | bfAssignIndet _ _ _ _ _ _ _ hw => exact (owk_commit _ _ _).trans (owk_bfWrite hw)
  | bfCompound _ _ _ _ _ hr hc₁ _ _ hc₂ hw =>
    exact (owk_commit _ _ _).trans ((owk_bfRead hr).trans ((owk_conv hc₁).trans ((owk_conv hc₂).trans (owk_bfWrite hw))))
  | bfIncDec _ _ _ _ _ _ _ hr _ hw => exact (owk_commit _ _ _).trans ((owk_bfRead hr).trans (owk_bfWrite hw))
  | bfFCompound _ _ _ _ _ hr hc₁ _ _ hc₂ _ hw =>
    exact (owk_commit _ _ _).trans ((owk_bfRead hr).trans ((owk_conv hc₁).trans ((owk_conv hc₂).trans (owk_bfWrite hw))))
  | loadAgg _ _ _ _ _ hl => exact owk_loadAgg hl
  | assignAgg _ _ _ _ _ _ _ hs _ _ => exact owk_storeAgg hs
  | memberVal _ _ _ _ hd => exact owk_decode hd
  | defer _ _ _ _ _ hb hb₂ _ ih => exact ih.trans (owk_update_of hb₂ rfl rfl)
  | pendFire hb => exact owk_update_of hb rfl rfl
  | @compoundHeld _ _ _ _ _ _ bs _ _ _ _ _ off blk _ _ _ _ _ _ hb _ ih =>
    exact (owk_update_of (blk' := Mem.setBytes blk off bs) hb rfl rfl).trans ih
  | @vmCompoundHeld _ _ _ _ _ _ _ _ _ bs _ _ _ _ _ _ off blk _ _ _ _ _ hb _ ih =>
    exact (owk_update_of (blk' := Mem.setBytes blk off bs) hb rfl rfl).trans ih
  | memcpyZero _ _ hZd hZs => exact (owk_zeroPick hZd).trans (owk_zeroPick hZs)
  | _ => exact OwnKeep.refl _
theorem owk_revealPick {es : Array LeanCFrontend.Ast.EnumInfo} {T r} {m m' : Mem} (h : RevealPick T es r m m') :
    OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_redStar {X e e'} {m m' : Mem} (h : RedStar X e m e' m') : OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_volRMW {es : Array LeanCFrontend.Ast.EnumInfo} {T P r evs r'} {m m' : Mem} (h : VolRMW T es P r m evs r' m') :
    OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_volStep {L : Linked} {a : Act} {r ev r'} {m m' : Mem} (h : VolStep L a r m ev r' m') : OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close
theorem owk_hitEv {L : Linked} {a r acc ev} {m m' : Mem} (h : HitEv L a r acc m ev m') : OwnKeep m m' := by
  cases h <;> owk_sat <;> owk_close
theorem owk_atomicVolStep {L : Linked} {a r ev r'} {m m' : Mem} (h : AtomicVolStep L a r m ev r' m') :
    OwnKeep m m' := by
  induction h <;> owk_sat <;> owk_close


open VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Proof.CStep

/-! ### Steps -/

/-- The memory of a state (`emit`'s inner state's), if it has one. -/
def memOf : State → Option Mem
  | .stmt _ _ _ _ m | .expr _ _ _ _ _ m | .ret _ _ _ _ m | .wait _ m => some m
  | .emit _ s => memOf s
  | .wrong | .envWrong | .halted | .trapped | .refused => none

theorem owk_callStep {L : Linked} {E : EnvSpec} {log e c k a stk m l s}
    (h : CallStep L E log e c k a stk m l s) : ∀ m', memOf s = some m' → OwnKeep m m' := by
  intro m' hm'
  cases h
  all_goals simp only [memOf, Option.some.injEq, reduceCtorEq] at hm'
  all_goals (try subst hm')
  all_goals owk_sat
  all_goals first
    | owk_close
    -- `externalMem`: the result object, allocated since `m`, updated.
    | ((repeat owk_one)
       refine owk_update_fresh ?_ ?_
       · owk_close
       · have hb := owk_alloc_snd (by assumption)
         rw [hb]; apply OwnKeep.next_le; owk_close)

/-- **Every step keeps the alignment and kind of the blocks below the
source's `next`**, when both states have a memory. -/
theorem ownKeep_step {L : Linked} {E : EnvSpec} {log s l s'} (h : Step L E log s l s') :
    ∀ m m', memOf s = some m → memOf s' = some m' → OwnKeep m m' := by
  intro m m' hm hm'
  cases h
  case call =>
    simp only [memOf, Option.some.injEq] at hm; subst hm
    exact owk_callStep (by assumption) m' hm'
  all_goals simp only [memOf, Option.some.injEq, reduceCtorEq] at hm hm'
  all_goals (try (split at hm' <;> simp only [memOf, Option.some.injEq] at hm'))
  all_goals (try (rw [hm] at hm'; cases hm'; exact OwnKeep.refl _))
  all_goals (try subst hm)
  all_goals (try subst hm')
  all_goals owk_sat
  all_goals owk_close

end VerifiedCC.Logic.VCG.Own
