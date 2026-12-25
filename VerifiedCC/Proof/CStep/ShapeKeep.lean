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
# Existing blocks keep their alignment, kind, size and declared type

**`ShapeKeep m m'`**: every block of `m` below `m.next` is a block of
`m'`, with the same alignment (`Block.align`), kind (`Block.kind`), size
(`Block.size`) and declared type (`Block.ty`), and `m'.next` is not
below `m.next`. The runtime memory transitions of
`Step` change no alignment, kind, size or declared type of a block below the source's `next`: they write
contents, flags and addresses, free, or allocate at `next` (`shk_*`, for
the memory functions and relations the steps use; `shk_update` takes the
equalities a direct `Mem.update` must keep, which the uses supply). Not
every memory function is one: the contract projection `Mem.envView`
may change a `const` object's kind and type, and has no lemma here.
`shapeKeep_step` (ShapeKeepStep.lean) splits over every constructor of
`Step`, so it is the exhaustive statement.

This is the fact the bound store of a VLA declarator
(`Step.vlaBoundV`, `Mem.Initialise`) needs of the bound's object: it is
still an object (`Block.isObject`) at the alignment of its allocation
(`AllocLocals`), which the locals' shape records for the locals of an
activation (`ActShape`, lifted to states by `StateShape`,
LocalShape.lean); and the store of a result returned in memory into the
caller's result object (`Step.retInternalMem`, `Mem.StoreAgg`) needs of
that object: it is still writable storage with no declared type, of the
result's size and alignment (`RInv`, Progress/ResInv.lean).

`shk_sat` adds, for every hypothesis one of a fixed list of `shk_*`
relation lemmas applies to, the `ShapeKeep` fact it gives, skipping a
fact of a memory with itself (up to reducible unfolding); `shk_close`
then chains the facts and the memory functions of the goal
(`ShapeKeep.trans`), never through such a fact.
-/

namespace VerifiedCC.Proof.CStep

open VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem

/-- The fields of a block `ShapeKeep` keeps: its alignment, kind, size
and declared type. -/
def SameShape (blk blk' : Block) : Prop :=
  blk'.align = blk.align ∧ blk'.kind = blk.kind ∧ blk'.size = blk.size ∧ blk'.ty = blk.ty

/-- Every block of `m` below `m.next` is one of `m'` with its alignment,
kind, size and declared type, and `m'.next` is not below `m.next`. -/
def ShapeKeep (m m' : Mem) : Prop :=
  m.next ≤ m'.next ∧ ∀ b blk, b < m.next → m.blocks b = some blk →
    ∃ blk', m'.blocks b = some blk' ∧ SameShape blk blk'

theorem ShapeKeep.refl (m : Mem) : ShapeKeep m m := ⟨Nat.le_refl _, fun _ blk _ h => ⟨blk, h, rfl, rfl, rfl, rfl⟩⟩

theorem ShapeKeep.trans {m₁ m₂ m₃ : Mem} (h₁ : ShapeKeep m₁ m₂) (h₂ : ShapeKeep m₂ m₃) : ShapeKeep m₁ m₃ := by
  refine ⟨Nat.le_trans h₁.1 h₂.1, fun b blk hb hblk => ?_⟩
  obtain ⟨blk₂, hb₂, ha₂, hk₂, hs₂, ht₂⟩ := h₁.2 b blk hb hblk
  obtain ⟨blk₃, hb₃, ha₃, hk₃, hs₃, ht₃⟩ := h₂.2 b blk₂ (Nat.lt_of_lt_of_le hb h₁.1) hb₂
  exact ⟨blk₃, hb₃, ha₃.trans ha₂, hk₃.trans hk₂, hs₃.trans hs₂, ht₃.trans ht₂⟩

theorem ShapeKeep.of_eq {m m' : Mem} (h : m' = m) : ShapeKeep m m' := h ▸ ShapeKeep.refl m

theorem shk_of_blocks {m m' : Mem} (hb : m'.blocks = m.blocks) (hn : m'.next = m.next) : ShapeKeep m m' :=
  ⟨hn ▸ Nat.le_refl _, fun b blk _ h => ⟨blk, by rw [hb]; exact h, rfl, rfl, rfl, rfl⟩⟩

/-! ### The memory functions -/

theorem shk_update {m : Mem} {b : BlockId} {blk' : Block}
    (h : ∀ blk, m.blocks b = some blk → SameShape blk blk') :
    ShapeKeep m (m.update b blk') := by
  refine ⟨Nat.le_refl _, fun b₀ blk _ hb => ?_⟩
  by_cases e : b₀ = b
  · subst e; exact ⟨blk', update_self .., h blk hb⟩
  · exact ⟨blk, by rw [update_ne _ _ e]; exact hb, rfl, rfl, rfl, rfl⟩

/-- An update of a block from itself (`update_of`'s premise) that keeps
its alignment, kind, size and declared type. -/
theorem shk_update_of {m : Mem} {b : BlockId} {blk blk' : Block} (hb : m.blocks b = some blk)
    (ha : blk'.align = blk.align) (hk : blk'.kind = blk.kind) (hs : blk'.size = blk.size) (ht : blk'.ty = blk.ty) :
    ShapeKeep m (m.update b blk') :=
  shk_update fun x hx => by rw [hb] at hx; cases hx; exact ⟨ha, hk, hs, ht⟩

/-- A block put at `next` (`alloc`, `allocArg`, `allocTls`). -/
theorem shk_atNext {m m' : Mem} {blk : Block} (hb : m'.blocks = (m.update m.next blk).blocks)
    (hn : m.next ≤ m'.next) : ShapeKeep m m' := by
  refine ⟨hn, fun b x hlt hx => ⟨x, ?_, rfl, rfl, rfl, rfl⟩⟩
  rw [hb, update_ne _ _ (Nat.ne_of_lt hlt)]; exact hx

theorem shk_alloc (m : Mem) (n al ty k o rl) : ShapeKeep m (m.alloc n al ty k o rl).1 :=
  shk_atNext rfl (Nat.le_succ _)

theorem shk_allocEq {m m' : Mem} {n al ty kind owner rl b} (h : m.alloc n al ty kind owner rl = (m', b)) :
    ShapeKeep m m' := by
  have := shk_alloc m n al ty kind owner rl
  rw [h] at this; exact this

theorem shk_allocArg (m : Mem) (size align c a) : ShapeKeep m (m.allocArg size align c a).1 :=
  shk_atNext rfl (Nat.le_succ _)

theorem shk_allocTls {L : Linked} {m m' : Mem} {s b} (h : m.allocTls L s = some (m', b)) : ShapeKeep m m' := by
  unfold Mem.allocTls at h
  cases h' : L.tlsBlockOf s m.clock <;> simp [h'] at h
  obtain ⟨rfl, -⟩ := h
  exact shk_atNext rfl (Nat.le_succ _)

theorem shk_startTls (L : Linked) : ∀ (m : Mem) bs, ShapeKeep m (Mem.startTls L m bs).1
  | _, [] => ShapeKeep.refl _
  | m, (b₀, s) :: bs => by
    unfold Mem.startTls; split
    · next m₁ b h => exact (shk_allocTls h).trans (shk_startTls L m₁ bs)
    · exact shk_startTls L m bs

theorem shk_threadStart (L : Linked) (m : Mem) : ShapeKeep m (m.threadStart L).1 := by
  have h := shk_startTls L m L.tlsSyms
  exact ⟨h.1, h.2⟩

theorem shk_free (m : Mem) (b : BlockId) (blk : Block)
    (h : ∀ x, m.blocks b = some x → SameShape x blk) : ShapeKeep m (m.free b blk) :=
  (shk_update (blk' := { blk with alive := false, died := some m.clock }) h).trans
    (shk_of_blocks rfl rfl)

theorem shk_freeAll : ∀ (m : Mem) (bs : List BlockId), ShapeKeep m (m.freeAll bs)
  | _, [] => ShapeKeep.refl _
  | m, b :: bs => by
    unfold Mem.freeAll; split
    · next blk hb =>
      exact (shk_free m b blk fun x hx => by rw [hb] at hx; cases hx; exact ⟨rfl, rfl, rfl, rfl⟩).trans (shk_freeAll _ bs)
    · exact shk_freeAll m bs

theorem shk_commit (m : Mem) (p s) : ShapeKeep m (m.commit p s) :=
  shk_of_blocks (commit_blocks m p s) (commit_next m p s)
theorem shk_commitAdd (m : Mem) (p k) : ShapeKeep m (m.commitAdd p k) := by
  unfold Mem.commitAdd; split
  · exact ShapeKeep.refl m
  · exact shk_commit m p _
theorem shk_link (m : Mem) (i j) : ShapeKeep m (m.link i j) := shk_of_blocks rfl rfl
theorem shk_bumpAmb (m : Mem) : ShapeKeep m m.bumpAmb := shk_of_blocks rfl rfl
theorem shk_observe (m : Mem) (p q r) : ShapeKeep m (m.observe p q r) := shk_of_blocks rfl rfl
theorem shk_recordRet (m : Mem) : ShapeKeep m m.recordRet := shk_of_blocks rfl rfl
theorem shk_pushView (m : Mem) : ShapeKeep m m.pushView := shk_of_blocks rfl rfl
theorem shk_popView (m : Mem) : ShapeKeep m m.popView := shk_of_blocks rfl rfl
theorem shk_recordExt (m : Mem) (sym h c) : ShapeKeep m (m.recordExt sym h c) := shk_of_blocks rfl rfl
theorem shk_setLive (m : Mem) (b off x) : ShapeKeep m (m.setLive b off x) := shk_of_blocks rfl rfl
theorem shk_setAt (m : Mem) (b off bs) : ShapeKeep m (m.setAt b off bs) := by
  unfold Mem.setAt; split
  · next blk hb => exact shk_update_of hb rfl rfl rfl rfl
  · exact ShapeKeep.refl m
theorem shk_vaInstall : ∀ (m : Mem) (R O : BlockId) (xs : List VaSlot), ShapeKeep m (m.vaInstall R O xs)
  | _, _, _, [] => ShapeKeep.refl _
  | m, R, O, x :: r => by
    unfold Mem.vaInstall
    split <;> (refine ShapeKeep.trans ?_ (shk_vaInstall _ R O r); exact (shk_setAt _ _ _ _).trans (shk_of_blocks rfl rfl))
theorem shk_asmKill (rs) (m : Mem) : ShapeKeep m (asmKill rs m) := by
  refine ⟨Nat.le_refl _, fun b blk _ hb => ?_⟩
  simp [asmKill, hb, SameShape]
theorem shk_withAddrs (m : Mem) (f) : ShapeKeep m (m.withAddrs f) := by
  refine ⟨Nat.le_refl _, fun b blk _ hb => ?_⟩
  simp [Mem.withAddrs, hb, SameShape]

open Lean Elab Tactic Meta in
/-- For every hypothesis of the goal that one of a fixed list of `shk_*`
relation lemmas (`names`, each from its declaration on) applies to, add
the `ShapeKeep` fact it gives (not one of a memory with itself, up to
reducible unfolding). A lemma outside the list, `shk_update` say, gives
no fact here. -/
elab "shk_sat" : tactic => withMainContext do
  let names : Array Name := #[
    `VerifiedCC.Proof.CStep.shk_reveal, `VerifiedCC.Proof.CStep.shk_expose, `VerifiedCC.Proof.CStep.shk_share,
    `VerifiedCC.Proof.CStep.shk_ptrToInt, `VerifiedCC.Proof.CStep.shk_sameObj, `VerifiedCC.Proof.CStep.shk_zeroPick,
    `VerifiedCC.Proof.CStep.shk_revealDead, `VerifiedCC.Proof.CStep.shk_exposeFrags, `VerifiedCC.Proof.CStep.shk_revealPtr,
    `VerifiedCC.Proof.CStep.shk_revealFrags, `VerifiedCC.Proof.CStep.shk_decode, `VerifiedCC.Proof.CStep.shk_load,
    `VerifiedCC.Proof.CStep.shk_loadChar, `VerifiedCC.Proof.CStep.shk_pickAt, `VerifiedCC.Proof.CStep.shk_loadV,
    `VerifiedCC.Proof.CStep.shk_store, `VerifiedCC.Proof.CStep.shk_initialise, `VerifiedCC.Proof.CStep.shk_loadAgg,
    `VerifiedCC.Proof.CStep.shk_storeAgg, `VerifiedCC.Proof.CStep.shk_initAgg,
    `VerifiedCC.Proof.CStep.shk_exposeStep, `VerifiedCC.Proof.CStep.shk_exposeClosure,
    `VerifiedCC.Proof.CStep.shk_revealMore, `VerifiedCC.Proof.CStep.shk_revealShared, `VerifiedCC.Proof.CStep.shk_readOK,
    `VerifiedCC.Proof.CStep.shk_envOps, `VerifiedCC.Proof.CStep.shk_vaOvfNext,
    `VerifiedCC.Proof.CStep.shk_aLoad, `VerifiedCC.Proof.CStep.shk_aStore, `VerifiedCC.Proof.CStep.shk_aRmw₁,
    `VerifiedCC.Proof.CStep.shk_aRmw₂, `VerifiedCC.Proof.CStep.shk_aCasFail, `VerifiedCC.Proof.CStep.shk_casWriteBack,
    `VerifiedCC.Proof.CStep.shk_bfRead, `VerifiedCC.Proof.CStep.shk_bfWrite, `VerifiedCC.Proof.CStep.shk_vaPtrField,
    `VerifiedCC.Proof.CStep.shk_vaListGet, `VerifiedCC.Proof.CStep.shk_vaListGetFp,
    `VerifiedCC.Proof.CStep.shk_conv, `VerifiedCC.Proof.CStep.shk_toAbi, `VerifiedCC.Proof.CStep.shk_volAbi,
    `VerifiedCC.Proof.CStep.shk_toAbiList, `VerifiedCC.Proof.CStep.shk_ofAbi, `VerifiedCC.Proof.CStep.shk_ofAbiList,
    `VerifiedCC.Proof.CStep.shk_inArgs, `VerifiedCC.Proof.CStep.shk_allocTls, `VerifiedCC.Proof.CStep.shk_allocEq,
    `VerifiedCC.Proof.CStep.shk_allocLocals, `VerifiedCC.Proof.CStep.shk_enter, `VerifiedCC.Proof.CStep.shk_bindParams,
    `VerifiedCC.Proof.CStep.shk_toAbiRet, `VerifiedCC.Proof.CStep.shk_ofAbiRet, `VerifiedCC.Proof.CStep.shk_extRetVal,
    `VerifiedCC.Proof.CStep.shk_asmShare, `VerifiedCC.Proof.CStep.shk_asmOps, `VerifiedCC.Proof.CStep.shk_asmArgs,
    `VerifiedCC.Proof.CStep.shk_asmStores,
    `VerifiedCC.Proof.CStep.shk_atomicRMWNew, `VerifiedCC.Proof.CStep.shk_atomicSame,
    `VerifiedCC.Proof.CStep.shk_atomicStep, `VerifiedCC.Proof.CStep.shk_red, `VerifiedCC.Proof.CStep.shk_revealPick,
    `VerifiedCC.Proof.CStep.shk_redStar, `VerifiedCC.Proof.CStep.shk_volRMW, `VerifiedCC.Proof.CStep.shk_volStep,
    `VerifiedCC.Proof.CStep.shk_hitEv, `VerifiedCC.Proof.CStep.shk_atomicVolStep]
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
        -- Skip a fact of a memory with itself (`shk_close` would loop on it).
        if let some (a, b) := t.app2? ``ShapeKeep then
          if ← withReducible (isDefEq a b) then continue
        facts := facts.push (t, e)
      catch _ => pure ()
  for (t, e) in facts do
    liftMetaTactic fun g => do
      let g ← g.assert `shk t e
      let (_, g) ← g.intro1P
      pure [g]

/-- An update of a block `b` of `Y`, from a memory `S` it keeps the
shape of: the new block has the alignment, kind, size and declared type
of `S`'s (`SameShape`). -/
theorem shk_update_after {S Y : Mem} {b : BlockId} {blk' : Block} (h : ShapeKeep S Y)
    (hs : ∀ x, b < S.next → S.blocks b = some x → SameShape x blk') :
    ShapeKeep S (Y.update b blk') := by
  refine ⟨h.1, fun b₀ x hlt hx => ?_⟩
  by_cases e : b₀ = b
  · subst e; exact ⟨blk', update_self .., hs x hlt hx⟩
  · obtain ⟨y, hy, hsh⟩ := h.2 b₀ x hlt hx
    exact ⟨y, by rw [update_ne _ _ e]; exact hy, hsh⟩

/-- An update of a block at or above `S.next` (one allocated since `S`):
`S`'s blocks keep their shape. -/
theorem shk_update_fresh {S Y : Mem} {b : BlockId} {blk' : Block} (h : ShapeKeep S Y) (hb : S.next ≤ b) :
    ShapeKeep S (Y.update b blk') :=
  shk_update_after h fun _ hlt _ => absurd hb (Nat.not_le.2 hlt)

theorem ShapeKeep.next_le {m m' : Mem} (h : ShapeKeep m m') : m.next ≤ m'.next := h.1

theorem shk_alloc_snd {m m' : Mem} {n al ty kind owner rl b} (h : m.alloc n al ty kind owner rl = (m', b)) :
    b = m.next := by
  have : (m.alloc n al ty kind owner rl).2 = m.next := rfl
  rw [h] at this; exact this

theorem shk_free_after {S Y : Mem} {b : BlockId} {blk : Block} (h : ShapeKeep S Y)
    (hs : ∀ x, b < S.next → S.blocks b = some x → SameShape x blk) :
    ShapeKeep S (Y.free b blk) :=
  (shk_update_after (blk' := { blk with alive := false, died := some Y.clock }) h hs).trans (shk_of_blocks rfl rfl)

theorem asmAccess_blocks {mem rs m w a b blk base} (h : AsmAccess mem rs m w a b blk base) : m.blocks b = some blk := by
  rcases h with ⟨_, _, _, _, h, _⟩ | ⟨_, h, _⟩
  · exact h
  · exact h.1

/-- The side condition of `shk_update_after`: the new block is the old one
(of the source, or of an intermediate memory that keeps the source's
shape, `ShapeKeep S Y`) with other fields changed. -/
macro "shk_side" : tactic =>
  `(tactic| focus
      intro x hlt hx
      (try have := (‹SharedAt _ _ _ _ _›).1)
      (try have := asmAccess_blocks ‹AsmAccess _ _ _ _ _ _ _ _›)
      first
        | exact absurd hlt (Nat.lt_irrefl _)
        | (simp_all only [SameShape, Option.some.injEq, Mem.setBytes, and_self]; done)
        | (simp_all only [SameShape, Option.some.injEq, Mem.setBytes, and_self]; (refine ⟨?_, ?_, ?_, ?_⟩ <;> with_unfolding_all rfl); done)
        | (obtain ⟨_, h1, h2, h3, h4, h5⟩ := (‹ShapeKeep _ _›).2 _ _ hlt hx
           simp_all only [SameShape, Option.some.injEq, Mem.setBytes, and_self]; done))

open Lean Elab Tactic Meta in
/-- Reduce a goal `ShapeKeep S T` to `ShapeKeep S A` by a fact
`ShapeKeep A T` of the context with `A` not `T`. -/
elab "shk_back" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some (S, T) := tgt.app2? ``ShapeKeep | throwError "shk_back: not a ShapeKeep goal"
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some (A, B) := ty.app2? ``ShapeKeep then
      if ← withReducible (isDefEq A B) then continue
      if ← withReducible (isDefEq B T) then
        let newG ← mkFreshExprMVar (mkApp2 (mkConst ``ShapeKeep) S A)
        g.assign (mkApp5 (mkConst ``ShapeKeep.trans) S A T newG d.toExpr)
        replaceMainGoal [newG.mvarId!]
        return
  throwError "shk_back: no fact"


open Lean Elab Tactic Meta in
/-- Fail unless the goal is `ShapeKeep S T` with `T` (or the memory `T`
projects) an application of `f`. -/
elab "shk_head " f:ident : tactic => withMainContext do
  let c ← realizeGlobalConstNoOverloadWithInfo f
  let tgt ← instantiateMVars (← getMainTarget)
  let some (_, T) := tgt.app2? ``ShapeKeep | throwError "shk_head: not a ShapeKeep goal"
  let T := if T.isAppOfArity ``Prod.fst 3 then T.appArg! else
    match T with
    | .proj _ _ x => x
    | _ => T
  unless T.getAppFn.isConstOf c do throwError "shk_head: not {c}"

/-- One step of `shk_close`, committed to: no backtracking. Each memory
function's lemma is tried only on a target that applies it (`shk_head`):
by structure eta, some would unify with any memory. -/
macro "shk_one" : tactic =>
  `(tactic| first
    | with_reducible exact ShapeKeep.refl _
    | with_reducible assumption
    | (with_reducible exact shk_of_blocks rfl rfl)
    | shk_back
    | (shk_head Mem.commit; with_reducible refine ShapeKeep.trans ?_ (shk_commit _ _ _))
    | (shk_head Mem.commitAdd; with_reducible refine ShapeKeep.trans ?_ (shk_commitAdd _ _ _))
    | (shk_head Mem.link; with_reducible refine ShapeKeep.trans ?_ (shk_link _ _ _))
    | (shk_head Mem.bumpAmb; with_reducible refine ShapeKeep.trans ?_ (shk_bumpAmb _))
    | (shk_head Mem.observe; with_reducible refine ShapeKeep.trans ?_ (shk_observe _ _ _ _))
    | (shk_head Mem.recordRet; with_reducible refine ShapeKeep.trans ?_ (shk_recordRet _))
    | (shk_head Mem.pushView; with_reducible refine ShapeKeep.trans ?_ (shk_pushView _))
    | (shk_head Mem.popView; with_reducible refine ShapeKeep.trans ?_ (shk_popView _))
    | (shk_head Mem.recordExt; with_reducible refine ShapeKeep.trans ?_ (shk_recordExt _ _ _ _))
    | (shk_head Mem.setLive; with_reducible refine ShapeKeep.trans ?_ (shk_setLive _ _ _ _))
    | (shk_head Mem.setAt; with_reducible refine ShapeKeep.trans ?_ (shk_setAt _ _ _ _))
    | (shk_head Mem.vaInstall; with_reducible refine ShapeKeep.trans ?_ (shk_vaInstall _ _ _ _))
    | (shk_head asmKill; with_reducible refine ShapeKeep.trans ?_ (shk_asmKill _ _))
    | (shk_head Mem.withAddrs; with_reducible refine ShapeKeep.trans ?_ (shk_withAddrs _ _))
    | (shk_head Mem.freeAll; with_reducible refine ShapeKeep.trans ?_ (shk_freeAll _ _))
    | (shk_head Mem.alloc; with_reducible refine ShapeKeep.trans ?_ (shk_alloc _ _ _ _ _ _ _))
    | (shk_head Mem.allocArg; with_reducible refine ShapeKeep.trans ?_ (shk_allocArg _ _ _ _ _))
    | (shk_head Mem.threadStart; with_reducible refine ShapeKeep.trans ?_ (shk_threadStart _ _))
    | (shk_head Mem.free; (with_reducible refine shk_free_after ?_ ?_); rotate_left; shk_side)
    | (shk_head Mem.update; (with_reducible refine shk_update_after ?_ ?_); rotate_left; shk_side))

/-- Chain the `ShapeKeep` facts of the context and the memory functions of
the goal, from its target back to its source (matching up to reducible
unfolding only), without backtracking: each step takes the first
alternative that applies. -/
macro "shk_close" : tactic => `(tactic| focus ((repeat shk_one); done))

/-! ### The memory relations -/

theorem shk_reveal {m m' : Mem} {b a} (h : Reveal m b m' a) : ShapeKeep m m' := by
  cases h <;> shk_close
theorem shk_vaOvfNext {m m' : Mem} {b o np} (h : VaOvfNext m b o m' np) : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_revealDead {m m' : Mem} {p} (h : RevealDead m p m') : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_revealMore {m m' : Mem} (h : RevealMore m m') : ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_revealShared {m m' : Mem} (h : RevealShared m m') : ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_expose {m m' : Mem} {b a} (h : Expose m b m' a) : ShapeKeep m m' := by
  cases h; shk_sat; shk_close
theorem shk_share {m m' : Mem} {b a} (h : Share m b m' a) : ShapeKeep m m' := by
  cases h; shk_sat; shk_close
theorem shk_ptrToInt {m m' : Mem} {p v} (h : PtrToInt m p m' v) : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_sameObj {m m' : Mem} {p q bk o₁ o₂} (h : SameObj m p q m' bk o₁ o₂) : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_zeroPick {m m' : Mem} {ok p b} (h : ZeroPick m ok p b m') : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_exposeFrags {m m' : Mem} {bs} (h : ExposeFrags m bs m') : ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_revealPtr {m m' : Mem} {p} (h : RevealPtr m p m') : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_revealFrags {m m' : Mem} {bs} (h : RevealFrags m bs m') : ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_decode {m m' : Mem} {c bs v} (h : Decode m c bs m' v) : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_load {m m' : Mem} {c al p b off v} (h : Load m c al p b off m' v) : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_loadChar {m m' : Mem} {s al p b off v} (h : LoadChar m s al p b off m' v) : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_pickAt {m m' : Mem} {b off x} (h : PickAt m b off x m') : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_loadV {m m' : Mem} {c al p b off v} (h : LoadV m c al p b off m' v) : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_store {m m' : Mem} {c al p v b off} (h : Store m c al p v b off m') : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_initialise {m m' : Mem} {c al p v b off} (h : Initialise m c al p v b off m') : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_loadAgg {m m' : Mem} {n al p b off bs} (h : LoadAgg m n al p b off m' bs) : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_storeAgg {m m' : Mem} {n al p bs b off} (h : StoreAgg m n al p bs b off m') : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_initAgg {m m' : Mem} {n al p bs b off} (h : InitAgg m n al p bs b off m') : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_exposeStep {m m' : Mem} {roots} (h : ExposeStep roots m m') : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_exposeClosure {m m' : Mem} {roots} (h : ExposeClosure roots m m') : ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_readOK {m m' : Mem} {a v} (h : ReadOK m a v m') : ShapeKeep m m' := by
  obtain ⟨_, _, _, _, -, h1, -, h2⟩ := h; shk_sat; shk_close
theorem shk_envOps {A} {m m' : Mem} {ops} (h : EnvOps A m ops m') : ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close

theorem shk_aLoad {o} {m m' : Mem} {c al p b off v} (h : Mem.ALoad o m c al p b off m' v) : ShapeKeep m m' :=
  shk_loadV h
theorem shk_aStore {o} {m m' : Mem} {c al p v b off} (h : Mem.AStore o m c al p v b off m') : ShapeKeep m m' :=
  shk_store h
theorem shk_aRmw₁ {o} {m m₁ m₂ m₃ : Mem} {c al p b off x z} (h : Mem.ARmw o m c al p b off m₁ x m₂ z m₃) :
    ShapeKeep m m₁ := shk_loadV h.1
theorem shk_aRmw₂ {o} {m m₁ m₂ m₃ : Mem} {c al p b off x z} (h : Mem.ARmw o m c al p b off m₁ x m₂ z m₃) :
    ShapeKeep m₂ m₃ := shk_store h.2
theorem shk_aCasFail {o} {m m' : Mem} {c al p b off v} (h : Mem.ACasFail o m c al p b off m' v) : ShapeKeep m m' :=
  shk_loadV h
theorem shk_casWriteBack {m m' : Mem} {b off size eb eoff} (h : Mem.CasWriteBack m b off size eb eoff m') :
    ShapeKeep m m' := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h; shk_close
theorem shk_bfRead {m m' : Mem} {bf b o v} (h : Mem.BFRead m bf b o m' v) : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_bfWrite {m m' : Mem} {bf b o x} (h : Mem.BFWrite m bf b o x m') : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_vaPtrField {m m' : Mem} {bs q} (h : VaPtrField m bs m' q) : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_vaListGet {m m' : Mem} {p b off gp ovf reg} (h : VaListGet m p b off m' gp ovf reg) : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_vaListGetFp {m m' : Mem} {p b off fo ovf reg} (h : VaListGetFp m p b off m' fo ovf reg) :
    ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_conv {T P} {m m' : Mem} {k s d v v'} (h : Conv T P m k s d v m' v') : ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_toAbi {T cs es} {m m' : Mem} {t v a} (h : ToAbi T cs es m t v m' a) : ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_volAbi {T es} {m m' : Mem} {t v a} (h : VolAbi T es m t v m' a) : ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_toAbiList {T cs es} {m m' : Mem} {vs as} (h : ToAbiList T cs es m vs m' as) : ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_ofAbi {T cs es} {m m' : Mem} {t a v} (h : OfAbi T cs es m t a m' v) : ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_ofAbiList {T cs es} {m m' : Mem} {ts as vs} (h : OfAbiList T cs es m ts as m' vs) : ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close

theorem shk_inArgs {L : Linked} {m m' : Mem} {u d body args vs dest} (h : InArgs L m u d body args m' vs dest) :
    ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_allocLocals {L : Linked} {a a' : Act} {m m' : Mem} {xs bs} (h : AllocLocals L a m xs a' m' bs) :
    ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_enter {L : Linked} {a a' : Act} {m m' : Mem} {fs k k'} (h : Enter L a m fs k a' m' k') :
    ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_bindParams {L : Linked} {a a' : Act} {m m' : Mem} {ps vs bs} (h : BindParams L a m ps vs a' m' bs) :
    ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_toAbiRet {L : Linked} {cs es} {m m' : Mem} {t v r} (h : ToAbiRet L cs es m t v m' r) :
    ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_ofAbiRet {L : Linked} {cs es} {m m' : Mem} {t r v} (h : OfAbiRet L cs es m t r m' v) :
    ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_extRetVal {L : Linked} {m m' : Mem} {a rt r v} (h : ExtRetVal L m a rt r m' v) :
    ShapeKeep m m' := by
  unfold ExtRetVal at h
  split at h
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hl, _, rfl, _⟩ := h
    shk_sat; shk_close
  · exact shk_ofAbiRet h
theorem shk_asmShare {mem roots} {m m' : Mem} (h : AsmShare mem roots m m') : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_asmOps {A mem rs} {m m' : Mem} {ops} (h : AsmOps A mem rs m ops m') : ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_asmArgs {T cs es} {m m' : Mem} {items ins vals rs ds fps ts roots}
    (h : AsmArgs T cs es m items m' ins vals rs ds fps ts roots) : ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_asmStores {es : Array LeanCFrontend.Ast.EnumInfo} {T} {m m' : Mem} {ds vs} (h : AsmStores T es m ds vs m') :
    ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close

theorem shk_atomicRMWNew {T P A op} {m m' : Mem} {x y z} (h : AtomicRMWNew T P A op m x y m' z) :
    ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_atomicSame {m m' : Mem} {x y r} (h : AtomicSame m x y m' r) : ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_atomicStep {X r acc r'} {m m' : Mem} (h : AtomicStep X r m acc r' m') : ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_red {X r r'} {m m' : Mem} (h : Red X r m r' m') : ShapeKeep m m' := by
  induction h with
  | load _ _ hl => exact shk_loadV hl
  | conv hc => exact shk_conv hc
  | ptrEq _ _ he => exact shk_observe _ _ _ _
  | ptrRel _ _ hs => exact shk_sameObj hs
  | ptrAdd => exact shk_commitAdd _ _ _
  | member => exact shk_commitAdd _ _ _
  | complexPartLoc => exact shk_commitAdd _ _ _
  | ptrDiff _ hs => exact shk_sameObj hs
  | assign _ _ _ hs => exact shk_store hs
  | vmPtrAdd => exact shk_commitAdd _ _ _
  | vmPtrDiff _ hs => exact shk_sameObj hs
  | overflow _ _ _ _ hs => exact shk_store hs
  | memcpy _ _ _ _ hb => exact by shk_close
  | compound _ _ _ hl hc₁ _ _ hc₂ hs =>
    exact (shk_loadV hl).trans ((shk_conv hc₁).trans ((shk_conv hc₂).trans (shk_store hs)))
  | ptrCompound _ _ _ hl _ hs => exact (shk_loadV hl).trans ((shk_commitAdd _ _ _).trans (shk_store hs))
  | incDec _ _ _ _ _ hl _ hs => exact (shk_loadV hl).trans (shk_store hs)
  | ptrIncDec _ _ hl _ hs => exact (shk_loadV hl).trans ((shk_commitAdd _ _ _).trans (shk_store hs))
  | vmPtrCompound _ _ _ hl _ hs => exact (shk_loadV hl).trans ((shk_commitAdd _ _ _).trans (shk_store hs))
  | vmPtrIncDec _ _ hl _ hs => exact (shk_loadV hl).trans ((shk_commitAdd _ _ _).trans (shk_store hs))
  | vlaBoundL _ _ _ _ _ _ hi => exact shk_initialise hi
  | litStartAgg _ _ _ _ _ _ hblk => exact shk_update_of hblk rfl rfl rfl rfl
  | litZero _ _ _ _ _ _ _ hblk => exact shk_update_of hblk rfl rfl rfl rfl
  | litZeroAgg _ _ _ _ _ _ _ hblk => exact shk_update_of hblk rfl rfl rfl rfl
  | litString _ _ _ _ _ _ _ _ _ hblk => exact shk_update_of hblk rfl rfl rfl rfl
  | litStore _ _ _ _ _ _ _ hst => exact shk_initialise hst
  | litStoreBF _ _ _ _ _ _ hw => exact shk_bfWrite hw
  | litBFIndet _ _ _ _ _ _ _ hw => exact shk_bfWrite hw
  | litZeroBF _ _ _ _ _ hw => exact shk_bfWrite hw
  | vaStart => exact ((shk_commit _ _ _).trans (shk_setAt _ _ _ _)).trans (shk_setLive _ _ _ _)
  | vaEnd => exact (shk_commit _ _ _).trans (shk_setLive _ _ _ _)
  | vaCopy =>
    exact (shk_commit _ _ _).trans (((shk_commit _ _ _).trans (shk_setAt _ _ _ _)).trans (shk_setLive _ _ _ _))
  | vaArgReg _ _ hg _ _ hl =>
    exact (shk_vaListGet hg).trans ((shk_commitAdd _ _ _).trans ((shk_load hl).trans (shk_setAt _ _ _ _)))
  | vaArgOvf _ _ hg _ _ _ _ _ hl _ _ _ _ _ hn =>
    exact (shk_vaListGet hg).trans ((shk_commit _ _ _).trans ((shk_load hl).trans
      ((shk_vaOvfNext hn).trans (shk_setAt _ _ _ _))))
  | vaArgSse _ _ hg _ _ hl =>
    exact (shk_vaListGetFp hg).trans ((shk_commitAdd _ _ _).trans ((shk_load hl).trans (shk_setAt _ _ _ _)))
  | vaArgSseOvf _ _ hg _ _ hl _ _ _ _ hn =>
    exact (shk_vaListGetFp hg).trans ((shk_commit _ _ _).trans ((shk_load hl).trans
      ((shk_vaOvfNext hn).trans (shk_setAt _ _ _ _))))
  | fcompound _ _ _ hl hc₁ _ _ hc₂ hs =>
    exact (shk_loadV hl).trans ((shk_conv hc₁).trans ((shk_conv hc₂).trans (shk_store hs)))
  | fincDec _ _ _ hl _ hs => exact (shk_loadV hl).trans (shk_store hs)
  | intPtrAdd _ _ _ hl _ hc hs =>
    exact (shk_loadV hl).trans ((shk_commitAdd _ _ _).trans ((shk_conv hc).trans (shk_store hs)))
  | loadNullptr _ _ hl => exact shk_load hl
  | assignNullptr _ _ _ _ hs => exact shk_store hs
  | bfLoad _ _ _ hr => exact (shk_commit _ _ _).trans (shk_bfRead hr)
  | bfAssign _ _ _ _ _ _ hw => exact (shk_commit _ _ _).trans (shk_bfWrite hw)
  | bfAssignIndet _ _ _ _ _ _ _ hw => exact (shk_commit _ _ _).trans (shk_bfWrite hw)
  | bfCompound _ _ _ _ _ hr hc₁ _ _ hc₂ hw =>
    exact (shk_commit _ _ _).trans ((shk_bfRead hr).trans ((shk_conv hc₁).trans ((shk_conv hc₂).trans (shk_bfWrite hw))))
  | bfIncDec _ _ _ _ _ _ _ hr _ hw => exact (shk_commit _ _ _).trans ((shk_bfRead hr).trans (shk_bfWrite hw))
  | bfFCompound _ _ _ _ _ hr hc₁ _ _ hc₂ _ hw =>
    exact (shk_commit _ _ _).trans ((shk_bfRead hr).trans ((shk_conv hc₁).trans ((shk_conv hc₂).trans (shk_bfWrite hw))))
  | loadAgg _ _ _ _ _ hl => exact shk_loadAgg hl
  | assignAgg _ _ _ _ _ _ _ hs _ _ => exact shk_storeAgg hs
  | memberVal _ _ _ _ hd => exact shk_decode hd
  | defer _ _ _ _ _ hb hb₂ _ ih => exact ih.trans (shk_update_of hb₂ rfl rfl rfl rfl)
  | pendFire hb => exact shk_update_of hb rfl rfl rfl rfl
  | @compoundHeld _ _ _ _ _ _ bs _ _ _ _ _ off blk _ _ _ _ _ _ hb _ ih =>
    exact (shk_update_of (blk' := Mem.setBytes blk off bs) hb rfl rfl rfl rfl).trans ih
  | @vmCompoundHeld _ _ _ _ _ _ _ _ _ bs _ _ _ _ _ _ off blk _ _ _ _ _ hb _ ih =>
    exact (shk_update_of (blk' := Mem.setBytes blk off bs) hb rfl rfl rfl rfl).trans ih
  | memcpyZero _ _ hZd hZs => exact (shk_zeroPick hZd).trans (shk_zeroPick hZs)
  | _ => exact ShapeKeep.refl _
theorem shk_revealPick {es : Array LeanCFrontend.Ast.EnumInfo} {T r} {m m' : Mem} (h : RevealPick T es r m m') :
    ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_redStar {X e e'} {m m' : Mem} (h : RedStar X e m e' m') : ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_volRMW {es : Array LeanCFrontend.Ast.EnumInfo} {T P r evs r'} {m m' : Mem} (h : VolRMW T es P r m evs r' m') :
    ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_volStep {L : Linked} {a : Act} {r ev r'} {m m' : Mem} (h : VolStep L a r m ev r' m') : ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close
theorem shk_hitEv {L : Linked} {a r acc ev} {m m' : Mem} (h : HitEv L a r acc m ev m') : ShapeKeep m m' := by
  cases h <;> shk_sat <;> shk_close
theorem shk_atomicVolStep {L : Linked} {a r ev r'} {m m' : Mem} (h : AtomicVolStep L a r m ev r' m') :
    ShapeKeep m m' := by
  induction h <;> shk_sat <;> shk_close

end VerifiedCC.Proof.CStep
