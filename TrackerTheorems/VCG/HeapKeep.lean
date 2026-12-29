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
import TrackerTheorems.VCG.Reach

/-!
# The units' own steps make no live block of the environment's heap

**`heapOK_step`**: a step whose event (if it has one) has no operations
of the environment (`Libc.evOps`) keeps the heap invariant (`HeapOK`)
at its trace, when both of its states have a memory (`memOf`). Its
memory change makes no live block of the environment's heap
(`HeapSame`): only the environment's operations allocate there
(`EnvOps.alloc`); the units' allocations (`Mem.alloc`, `Mem.allocTls`)
are the units', and the program's arguments (`Mem.allocArg`) the
environment's static storage; writes keep a block's `alive` flag, owner,
size and address, a reveal gives an address only to a block with none,
and frees kill. The responses whose events carry operations are where
the heap invariant is re-established, by the rules of the calls that
make them (`reach_mallocG`, `reach_freeG`).

A copy of `OwnKeep` (OwnKeep.lean), itself a copy of `ShapeKeep`
(VerifiedCC/Proof/CStep/ShapeKeep.lean), for `HeapSame`: `hk_*` for the
memory functions and relations the steps use, `hk_sat` adds, for every
hypothesis one of a fixed list of `hk_*` relation lemmas applies to,
the `HeapSame` fact it gives, skipping a fact of a memory with itself
(up to reducible unfolding); `hk_close` then chains the facts and the
memory functions of the goal (`HeapSame.trans`), never through such a
fact. `HeapSame` relates a memory's live blocks of the environment's
heap back to the source's, so it needs no bound (`Mem.next`) as
`OwnKeep` does, and an environment's operation list is a relation here
only when it is empty (`hk_envOps`, `hk_asmOps`).
-/

namespace VerifiedCC.Logic.VCG.Heap

open VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Proof.CStep VerifiedCC.Logic.VCG

theorem hk_of_blocks {m m' : Mem} (hb : m'.blocks = m.blocks) : HeapSame m m' := HeapSame.of_blocks hb

/-! ### The memory functions -/

/-- An update of a block from itself (`update_of`'s premise) that keeps
its `alive` flag, owner, size and address. -/
theorem hk_update_of {m : Mem} {b : BlockId} {blk blk' : Block} (hb : m.blocks b = some blk)
    (ha : blk'.alive = blk.alive) (ho : blk'.owner = blk.owner) (hs : blk'.size = blk.size)
    (hd : blk'.addr = blk.addr) : HeapSame m (m.update b blk') :=
  HeapSame.update_same hb ha ho hs hd

/-- A block put at `next` (`alloc`, `allocArg`, `allocTls`) that is not
of the environment's heap. -/
theorem hk_atNext {m m' : Mem} {blk : Block} (hb : m'.blocks = (m.update m.next blk).blocks)
    (ho : blk.owner ≠ .envHeap) : HeapSame m m' := by
  intro b y hy ha ho'
  rw [hb] at hy
  by_cases e : b = m.next
  · subst e; rw [update_self] at hy; cases hy; exact absurd ho' ho
  · rw [update_ne _ _ e] at hy; exact ⟨y, hy, ha, ho', rfl, .inr rfl⟩

theorem hk_alloc (m : Mem) (n al ty k rl) : HeapSame m (m.alloc n al ty k .unit rl).1 :=
  hk_atNext rfl nofun

theorem hk_allocEq {m m' : Mem} {n al ty kind rl b} (h : m.alloc n al ty kind .unit rl = (m', b)) :
    HeapSame m m' := by
  have := hk_alloc m n al ty kind rl
  rw [h] at this; exact this

theorem hk_allocArg (m : Mem) (size align c a) : HeapSame m (m.allocArg size align c a).1 :=
  hk_atNext rfl nofun

theorem hk_tlsBlockOf {L : Linked} {s t blk} (h : L.tlsBlockOf s t = some blk) : blk.owner = .unit := by
  unfold Linked.tlsBlockOf at h
  split at h
  · cases h
  · split at h
    · split at h
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
      · cases h
    · cases h

theorem hk_allocTls {L : Linked} {m m' : Mem} {s b} (h : m.allocTls L s = some (m', b)) : HeapSame m m' := by
  unfold Mem.allocTls at h
  cases h' : L.tlsBlockOf s m.clock <;> simp [h'] at h
  obtain ⟨rfl, -⟩ := h
  exact hk_atNext rfl (by rw [hk_tlsBlockOf h']; nofun)

theorem hk_startTls (L : Linked) : ∀ (m : Mem) bs, HeapSame m (Mem.startTls L m bs).1
  | _, [] => HeapSame.refl _
  | m, (b₀, s) :: bs => by
    unfold Mem.startTls; split
    · next m₁ b h => exact (hk_allocTls h).trans (hk_startTls L m₁ bs)
    · exact hk_startTls L m bs

theorem hk_threadStart (L : Linked) (m : Mem) : HeapSame m (m.threadStart L).1 :=
  hk_startTls L m L.tlsSyms

theorem hk_freeAll (m : Mem) (bs : List BlockId) : HeapSame m (m.freeAll bs) := HeapSame.freeAll m bs

theorem hk_commit (m : Mem) (p s) : HeapSame m (m.commit p s) := hk_of_blocks (commit_blocks m p s)
theorem hk_commitAdd (m : Mem) (p k) : HeapSame m (m.commitAdd p k) := hk_of_blocks (commitAdd_blocks m p k)
theorem hk_link (m : Mem) (i j) : HeapSame m (m.link i j) := hk_of_blocks rfl
theorem hk_bumpAmb (m : Mem) : HeapSame m m.bumpAmb := hk_of_blocks rfl
theorem hk_observe (m : Mem) (p q r) : HeapSame m (m.observe p q r) := hk_of_blocks rfl
theorem hk_recordRet (m : Mem) : HeapSame m m.recordRet := hk_of_blocks rfl
theorem hk_pushView (m : Mem) : HeapSame m m.pushView := hk_of_blocks rfl
theorem hk_popView (m : Mem) : HeapSame m m.popView := hk_of_blocks rfl
theorem hk_recordExt (m : Mem) (sym h c) : HeapSame m (m.recordExt sym h c) := hk_of_blocks rfl
theorem hk_setLive (m : Mem) (b off x) : HeapSame m (m.setLive b off x) := hk_of_blocks rfl
theorem hk_setAt (m : Mem) (b off bs) : HeapSame m (m.setAt b off bs) := by
  unfold Mem.setAt; split
  · next blk hb => exact hk_update_of hb rfl rfl rfl rfl
  · exact HeapSame.refl m
theorem hk_vaInstall : ∀ (m : Mem) (R O : BlockId) (xs : List VaSlot), HeapSame m (m.vaInstall R O xs)
  | _, _, _, [] => HeapSame.refl _
  | m, R, O, x :: r => by
    unfold Mem.vaInstall
    split <;> (refine HeapSame.trans ?_ (hk_vaInstall _ R O r); exact (hk_setAt _ _ _ _).trans (hk_of_blocks rfl))
theorem hk_asmKill (rs) (m : Mem) : HeapSame m (asmKill rs m) := by
  intro b y hy ha ho
  simp only [asmKill, Option.map_eq_some_iff] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, hx, ha, ho, rfl, .inr rfl⟩
theorem hk_withAddrs (m : Mem) (f) : HeapSame m (m.withAddrs f) := by
  intro b y hy ha ho
  simp only [Mem.withAddrs, Option.map_eq_some_iff] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  refine ⟨x, hx, ha, ho, rfl, ?_⟩
  cases e : x.addr
  · exact .inl rfl
  · exact .inr (by simp)

open Lean Elab Tactic Meta in
/-- For every hypothesis of the goal that one of a fixed list of `hk_*`
relation lemmas (`names`, each from its declaration on) applies to, add
the `HeapSame` fact it gives (not one of a memory with itself, up to
reducible unfolding). A lemma outside the list, `hk_update_of` say,
gives no fact here. -/
elab "hk_sat" : tactic => withMainContext do
  let names : Array Name := #[
    `VerifiedCC.Logic.VCG.Heap.hk_reveal, `VerifiedCC.Logic.VCG.Heap.hk_expose, `VerifiedCC.Logic.VCG.Heap.hk_share,
    `VerifiedCC.Logic.VCG.Heap.hk_ptrToInt, `VerifiedCC.Logic.VCG.Heap.hk_sameObj, `VerifiedCC.Logic.VCG.Heap.hk_zeroPick,
    `VerifiedCC.Logic.VCG.Heap.hk_revealDead, `VerifiedCC.Logic.VCG.Heap.hk_exposeFrags, `VerifiedCC.Logic.VCG.Heap.hk_revealPtr,
    `VerifiedCC.Logic.VCG.Heap.hk_revealFrags, `VerifiedCC.Logic.VCG.Heap.hk_decode, `VerifiedCC.Logic.VCG.Heap.hk_load,
    `VerifiedCC.Logic.VCG.Heap.hk_loadChar, `VerifiedCC.Logic.VCG.Heap.hk_pickAt, `VerifiedCC.Logic.VCG.Heap.hk_loadV,
    `VerifiedCC.Logic.VCG.Heap.hk_store, `VerifiedCC.Logic.VCG.Heap.hk_initialise, `VerifiedCC.Logic.VCG.Heap.hk_loadAgg,
    `VerifiedCC.Logic.VCG.Heap.hk_storeAgg, `VerifiedCC.Logic.VCG.Heap.hk_initAgg,
    `VerifiedCC.Logic.VCG.Heap.hk_exposeStep, `VerifiedCC.Logic.VCG.Heap.hk_exposeClosure,
    `VerifiedCC.Logic.VCG.Heap.hk_revealMore, `VerifiedCC.Logic.VCG.Heap.hk_revealShared, `VerifiedCC.Logic.VCG.Heap.hk_readOK,
    `VerifiedCC.Logic.VCG.Heap.hk_envOps, `VerifiedCC.Logic.VCG.Heap.hk_vaOvfNext,
    `VerifiedCC.Logic.VCG.Heap.hk_aLoad, `VerifiedCC.Logic.VCG.Heap.hk_aStore, `VerifiedCC.Logic.VCG.Heap.hk_aRmw₁,
    `VerifiedCC.Logic.VCG.Heap.hk_aRmw₂, `VerifiedCC.Logic.VCG.Heap.hk_aCasFail, `VerifiedCC.Logic.VCG.Heap.hk_casWriteBack,
    `VerifiedCC.Logic.VCG.Heap.hk_bfRead, `VerifiedCC.Logic.VCG.Heap.hk_bfWrite, `VerifiedCC.Logic.VCG.Heap.hk_vaPtrField,
    `VerifiedCC.Logic.VCG.Heap.hk_vaListGet, `VerifiedCC.Logic.VCG.Heap.hk_vaListGetFp,
    `VerifiedCC.Logic.VCG.Heap.hk_conv, `VerifiedCC.Logic.VCG.Heap.hk_toAbi, `VerifiedCC.Logic.VCG.Heap.hk_volAbi,
    `VerifiedCC.Logic.VCG.Heap.hk_toAbiList, `VerifiedCC.Logic.VCG.Heap.hk_ofAbi, `VerifiedCC.Logic.VCG.Heap.hk_ofAbiList,
    `VerifiedCC.Logic.VCG.Heap.hk_inArgs, `VerifiedCC.Logic.VCG.Heap.hk_allocTls, `VerifiedCC.Logic.VCG.Heap.hk_allocEq,
    `VerifiedCC.Logic.VCG.Heap.hk_allocLocals, `VerifiedCC.Logic.VCG.Heap.hk_enter, `VerifiedCC.Logic.VCG.Heap.hk_bindParams,
    `VerifiedCC.Logic.VCG.Heap.hk_toAbiRet, `VerifiedCC.Logic.VCG.Heap.hk_ofAbiRet, `VerifiedCC.Logic.VCG.Heap.hk_extRetVal,
    `VerifiedCC.Logic.VCG.Heap.hk_asmShare, `VerifiedCC.Logic.VCG.Heap.hk_asmOps, `VerifiedCC.Logic.VCG.Heap.hk_asmArgs,
    `VerifiedCC.Logic.VCG.Heap.hk_asmStores,
    `VerifiedCC.Logic.VCG.Heap.hk_atomicRMWNew, `VerifiedCC.Logic.VCG.Heap.hk_atomicSame,
    `VerifiedCC.Logic.VCG.Heap.hk_atomicStep, `VerifiedCC.Logic.VCG.Heap.hk_red, `VerifiedCC.Logic.VCG.Heap.hk_revealPick,
    `VerifiedCC.Logic.VCG.Heap.hk_redStar, `VerifiedCC.Logic.VCG.Heap.hk_volRMW, `VerifiedCC.Logic.VCG.Heap.hk_volStep,
    `VerifiedCC.Logic.VCG.Heap.hk_hitEv, `VerifiedCC.Logic.VCG.Heap.hk_atomicVolStep]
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
        -- Skip a fact of a memory with itself (`hk_close` would loop on it).
        if let some (a, b) := t.app2? ``HeapSame then
          if ← withReducible (isDefEq a b) then continue
        facts := facts.push (t, e)
      catch _ => pure ()
  for (t, e) in facts do
    liftMetaTactic fun g => do
      let g ← g.assert `shk t e
      let (_, g) ← g.intro1P
      pure [g]


/-- An update of a block `b` of `Y`, from a memory `S` it makes no live
block of the environment's heap of: the new block, if it is a live block
of the environment's heap, was one of `S`'s, of its size, at its address
if it had one. -/
theorem hk_update_after {S Y : Mem} {b : BlockId} {blk' : Block} (h : HeapSame S Y)
    (hs : blk'.alive = true → blk'.owner = .envHeap → ∃ x, S.blocks b = some x ∧ x.alive = true ∧
      x.owner = .envHeap ∧ x.size = blk'.size ∧ (x.addr = none ∨ x.addr = blk'.addr)) :
    HeapSame S (Y.update b blk') := by
  intro b₀ y hy ha ho
  by_cases e : b₀ = b
  · subst e; rw [update_self] at hy; cases hy; exact hs ha ho
  · rw [update_ne _ _ e] at hy; exact h b₀ y hy ha ho

/-- An update of a block `b` of `Y`, `S`'s blocks related to `Y`'s: the new
block has the `alive` flag, owner, size and address of `Y`'s. -/
theorem hk_update_from {S Y : Mem} {b : BlockId} {y blk' : Block} (hy : Y.blocks b = some y) (h : HeapSame S Y)
    (ha : blk'.alive = y.alive) (ho : blk'.owner = y.owner) (hs : blk'.size = y.size) (hd : blk'.addr = y.addr) :
    HeapSame S (Y.update b blk') :=
  h.trans (hk_update_of hy ha ho hs hd)

theorem hk_free_after {S Y : Mem} {b : BlockId} {blk : Block} (h : HeapSame S Y) : HeapSame S (Y.free b blk) :=
  h.trans (HeapSame.free _ _ _)

theorem hk_asmAccess_blocks {mem rs m w a b blk base} (h : AsmAccess mem rs m w a b blk base) :
    m.blocks b = some blk := by
  rcases h with ⟨_, _, _, _, h, _⟩ | ⟨_, h, _⟩
  · exact h
  · exact h.1

/-- The side condition of `hk_update_after`: the new block is not a live
block of the environment's heap, or it is the old one of the source with
other fields changed. -/
macro "hk_side" : tactic =>
  `(tactic| focus
      intro ha ho
      (try have := (‹SharedAt _ _ _ _ _›).1)
      (try have := hk_asmAccess_blocks ‹AsmAccess _ _ _ _ _ _ _ _›)
      first
        | (exfalso; simp_all only [Mem.setBytes, reduceCtorEq, Bool.false_eq_true]; done)
        | (refine ⟨_, ‹_›, ?_⟩; simp_all only [Mem.setBytes, true_and, or_true, and_self]; done)
        | (refine ⟨_, ‹_›, ?_⟩; simp_all; done))

/-- A field of an updated block is the old block's. -/
macro "hk_eq" : tactic => `(tactic| first | rfl | (simp only [Mem.setBytes]; done))

open Lean Elab Tactic Meta in
/-- Reduce a goal `HeapSame S (Y.update b blk')` to `HeapSame S Y` by a
block `Y.blocks b = some y` of the context whose `alive` flag, owner, size
and address `blk'` has (`hk_update_from`, `hk_eq`). -/
elab "hk_from" : tactic => withMainContext do
  let g ← getMainGoal
  let rest := (← getGoals).tail
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let st ← saveState
    try
      match ← g.apply (← mkConstWithFreshMVarLevels ``hk_update_from) with
      | hy :: h :: ha :: ho :: hs :: hd :: _ =>
        unless ← withReducible (isDefEq (← hy.getType) d.type) do throwError "hk_from: not the block"
        hy.assign d.toExpr
        for q in [ha, ho, hs, hd] do
          setGoals [q]
          evalTactic (← `(tactic| hk_eq))
          unless (← getGoals).isEmpty do throwError "hk_from: a field differs"
        setGoals (h :: rest)
        return
      | _ => throwError "hk_from: goals"
    catch _ => st.restore
  throwError "hk_from: no block"

open Lean Elab Tactic Meta in
/-- Reduce a goal `HeapSame S T` to `HeapSame S A` by a fact
`HeapSame A T` of the context with `A` not `T`. -/
elab "hk_back" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  let some (S, T) := tgt.app2? ``HeapSame | throwError "hk_back: not a HeapSame goal"
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some (A, B) := ty.app2? ``HeapSame then
      if ← withReducible (isDefEq A B) then continue
      if ← withReducible (isDefEq B T) then
        let newG ← mkFreshExprMVar (mkApp2 (mkConst ``HeapSame) S A)
        g.assign (mkApp5 (mkConst ``HeapSame.trans) S A T newG d.toExpr)
        replaceMainGoal [newG.mvarId!]
        return
  throwError "hk_back: no fact"

open Lean Elab Tactic Meta in
/-- Fail unless the goal is `HeapSame S T` with `T` (or the memory `T`
projects) an application of `f`. -/
elab "hk_head " f:ident : tactic => withMainContext do
  let c ← realizeGlobalConstNoOverloadWithInfo f
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  let some (_, T) := tgt.app2? ``HeapSame | throwError "hk_head: not a HeapSame goal"
  let T := if T.isAppOfArity ``Prod.fst 3 then T.appArg! else
    match T with
    | .proj _ _ x => x
    | _ => T
  unless T.getAppFn.isConstOf c do throwError "hk_head: not {c}"

/-- One step of `hk_close`, committed to: no backtracking. Each memory
function's lemma is tried only on a target that applies it (`hk_head`):
by structure eta, some would unify with any memory. -/
macro "hk_one" : tactic =>
  `(tactic| first
    | with_reducible exact HeapSame.refl _
    | with_reducible assumption
    | (with_reducible exact hk_of_blocks rfl)
    | hk_back
    | (hk_head Mem.commit; with_reducible refine HeapSame.trans ?_ (hk_commit _ _ _))
    | (hk_head Mem.commitAdd; with_reducible refine HeapSame.trans ?_ (hk_commitAdd _ _ _))
    | (hk_head Mem.link; with_reducible refine HeapSame.trans ?_ (hk_link _ _ _))
    | (hk_head Mem.bumpAmb; with_reducible refine HeapSame.trans ?_ (hk_bumpAmb _))
    | (hk_head Mem.observe; with_reducible refine HeapSame.trans ?_ (hk_observe _ _ _ _))
    | (hk_head Mem.recordRet; with_reducible refine HeapSame.trans ?_ (hk_recordRet _))
    | (hk_head Mem.pushView; with_reducible refine HeapSame.trans ?_ (hk_pushView _))
    | (hk_head Mem.popView; with_reducible refine HeapSame.trans ?_ (hk_popView _))
    | (hk_head Mem.recordExt; with_reducible refine HeapSame.trans ?_ (hk_recordExt _ _ _ _))
    | (hk_head Mem.setLive; with_reducible refine HeapSame.trans ?_ (hk_setLive _ _ _ _))
    | (hk_head Mem.setAt; with_reducible refine HeapSame.trans ?_ (hk_setAt _ _ _ _))
    | (hk_head Mem.vaInstall; with_reducible refine HeapSame.trans ?_ (hk_vaInstall _ _ _ _))
    | (hk_head asmKill; with_reducible refine HeapSame.trans ?_ (hk_asmKill _ _))
    | (hk_head Mem.withAddrs; with_reducible refine HeapSame.trans ?_ (hk_withAddrs _ _))
    | (hk_head Mem.freeAll; with_reducible refine HeapSame.trans ?_ (hk_freeAll _ _))
    | (hk_head Mem.alloc; with_reducible refine HeapSame.trans ?_ (hk_alloc _ _ _ _ _ _))
    | (hk_head Mem.allocArg; with_reducible refine HeapSame.trans ?_ (hk_allocArg _ _ _ _ _))
    | (hk_head Mem.threadStart; with_reducible refine HeapSame.trans ?_ (hk_threadStart _ _))
    | (hk_head Mem.free; with_reducible refine hk_free_after ?_)
    | (hk_head Mem.update; hk_from)
    | (hk_head Mem.update; (with_reducible refine hk_update_after ?_ ?_); rotate_left; hk_side))

/-- Chain the `HeapSame` facts of the context and the memory functions of
the goal, from its target back to its source (matching up to reducible
unfolding only), without backtracking: each step takes the first
alternative that applies. -/
macro "hk_close" : tactic => `(tactic| focus ((repeat hk_one); done))

/-! ### The memory relations -/

theorem hk_reveal {m m' : Mem} {b a} (h : Reveal m b m' a) : HeapSame m m' := by
  cases h <;> hk_close
theorem hk_vaOvfNext {m m' : Mem} {b o np} (h : VaOvfNext m b o m' np) : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_revealDead {m m' : Mem} {p} (h : RevealDead m p m') : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_revealMore {m m' : Mem} (h : RevealMore m m') : HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_revealShared {m m' : Mem} (h : RevealShared m m') : HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_expose {m m' : Mem} {b a} (h : Expose m b m' a) : HeapSame m m' := by
  cases h; hk_sat; hk_close
theorem hk_share {m m' : Mem} {b a} (h : Share m b m' a) : HeapSame m m' := by
  cases h; hk_sat; hk_close
theorem hk_ptrToInt {m m' : Mem} {p v} (h : PtrToInt m p m' v) : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_sameObj {m m' : Mem} {p q bk o₁ o₂} (h : SameObj m p q m' bk o₁ o₂) : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_zeroPick {m m' : Mem} {ok p b} (h : ZeroPick m ok p b m') : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_exposeFrags {m m' : Mem} {bs} (h : ExposeFrags m bs m') : HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_revealPtr {m m' : Mem} {p} (h : RevealPtr m p m') : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_revealFrags {m m' : Mem} {bs} (h : RevealFrags m bs m') : HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_decode {m m' : Mem} {c bs v} (h : Decode m c bs m' v) : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_load {m m' : Mem} {c al p b off v} (h : Load m c al p b off m' v) : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_loadChar {m m' : Mem} {s al p b off v} (h : LoadChar m s al p b off m' v) : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_pickAt {m m' : Mem} {b off x} (h : PickAt m b off x m') : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_loadV {m m' : Mem} {c al p b off v} (h : LoadV m c al p b off m' v) : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_store {m m' : Mem} {c al p v b off} (h : Store m c al p v b off m') : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_initialise {m m' : Mem} {c al p v b off} (h : Initialise m c al p v b off m') : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_loadAgg {m m' : Mem} {n al p b off bs} (h : LoadAgg m n al p b off m' bs) : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_storeAgg {m m' : Mem} {n al p bs b off} (h : StoreAgg m n al p bs b off m') : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_initAgg {m m' : Mem} {n al p bs b off} (h : InitAgg m n al p bs b off m') : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_exposeStep {m m' : Mem} {roots} (h : ExposeStep roots m m') : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_exposeClosure {m m' : Mem} {roots} (h : ExposeClosure roots m m') : HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_readOK {m m' : Mem} {a v} (h : VerifiedCC.C.Mem.ReadOK m a v m') : HeapSame m m' := by
  obtain ⟨_, _, _, _, -, h1, -, h2⟩ := h; hk_sat; hk_close
/-- The environment's operations of a response with none: no change. A
response's own operations (which may allocate on the environment's heap,
`EnvOps.alloc`) are not one of these relations: `heapOK_step` is of
steps whose event has no operations. -/
theorem hk_envOps {A} {m m' : Mem} (h : EnvOps A m [] m') : HeapSame m m' := by
  cases h; exact HeapSame.refl _
theorem hk_aLoad {o} {m m' : Mem} {c al p b off v} (h : Mem.ALoad o m c al p b off m' v) : HeapSame m m' :=
  hk_loadV h
theorem hk_aStore {o} {m m' : Mem} {c al p v b off} (h : Mem.AStore o m c al p v b off m') : HeapSame m m' :=
  hk_store h
theorem hk_aRmw₁ {o} {m m₁ m₂ m₃ : Mem} {c al p b off x z} (h : Mem.ARmw o m c al p b off m₁ x m₂ z m₃) :
    HeapSame m m₁ := hk_loadV h.1
theorem hk_aRmw₂ {o} {m m₁ m₂ m₃ : Mem} {c al p b off x z} (h : Mem.ARmw o m c al p b off m₁ x m₂ z m₃) :
    HeapSame m₂ m₃ := hk_store h.2
theorem hk_aCasFail {o} {m m' : Mem} {c al p b off v} (h : Mem.ACasFail o m c al p b off m' v) : HeapSame m m' :=
  hk_loadV h
theorem hk_casWriteBack {m m' : Mem} {b off size eb eoff} (h : Mem.CasWriteBack m b off size eb eoff m') :
    HeapSame m m' := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h; hk_close
theorem hk_bfRead {m m' : Mem} {bf b o v} (h : Mem.BFRead m bf b o m' v) : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_bfWrite {m m' : Mem} {bf b o x} (h : Mem.BFWrite m bf b o x m') : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_vaPtrField {m m' : Mem} {bs q} (h : VaPtrField m bs m' q) : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_vaListGet {m m' : Mem} {p b off gp ovf reg} (h : VaListGet m p b off m' gp ovf reg) : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_vaListGetFp {m m' : Mem} {p b off fo ovf reg} (h : VaListGetFp m p b off m' fo ovf reg) :
    HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_conv {T P} {m m' : Mem} {k s d v v'} (h : Conv T P m k s d v m' v') : HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_toAbi {T cs es} {m m' : Mem} {t v a} (h : ToAbi T cs es m t v m' a) : HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_volAbi {T es} {m m' : Mem} {t v a} (h : VolAbi T es m t v m' a) : HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_toAbiList {T cs es} {m m' : Mem} {vs as} (h : ToAbiList T cs es m vs m' as) : HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_ofAbi {T cs es} {m m' : Mem} {t a v} (h : OfAbi T cs es m t a m' v) : HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_ofAbiList {T cs es} {m m' : Mem} {ts as vs} (h : OfAbiList T cs es m ts as m' vs) : HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close

theorem hk_inArgs {L : Linked} {m m' : Mem} {u d body args vs dest} (h : InArgs L m u d body args m' vs dest) :
    HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_allocLocals {L : Linked} {a a' : Act} {m m' : Mem} {xs bs} (h : AllocLocals L a m xs a' m' bs) :
    HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_enter {L : Linked} {a a' : Act} {m m' : Mem} {fs k k'} (h : Enter L a m fs k a' m' k') :
    HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_bindParams {L : Linked} {a a' : Act} {m m' : Mem} {ps vs bs} (h : BindParams L a m ps vs a' m' bs) :
    HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_toAbiRet {L : Linked} {cs es} {m m' : Mem} {t v r} (h : ToAbiRet L cs es m t v m' r) :
    HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_ofAbiRet {L : Linked} {cs es} {m m' : Mem} {t r v} (h : OfAbiRet L cs es m t r m' v) :
    HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_extRetVal {L : Linked} {m m' : Mem} {a rt r v} (h : ExtRetVal L m a rt r m' v) :
    HeapSame m m' := by
  unfold ExtRetVal at h
  split at h
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hl, _, rfl, _⟩ := h
    hk_sat; hk_close
  · exact hk_ofAbiRet h
theorem hk_asmShare {mem roots} {m m' : Mem} (h : AsmShare mem roots m m') : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_asmOps {A mem rs} {m m' : Mem} (h : AsmOps A mem rs m [] m') : HeapSame m m' := by
  cases h; exact HeapSame.refl _
theorem hk_asmArgs {T cs es} {m m' : Mem} {items ins vals rs ds fps ts roots}
    (h : AsmArgs T cs es m items m' ins vals rs ds fps ts roots) : HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_asmStores {es : Array LeanCFrontend.Ast.EnumInfo} {T} {m m' : Mem} {ds vs} (h : AsmStores T es m ds vs m') :
    HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close

theorem hk_atomicRMWNew {T P A op} {m m' : Mem} {x y z} (h : AtomicRMWNew T P A op m x y m' z) :
    HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_atomicSame {m m' : Mem} {x y r} (h : AtomicSame m x y m' r) : HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_atomicStep {X r acc r'} {m m' : Mem} (h : AtomicStep X r m acc r' m') : HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_red {X r r'} {m m' : Mem} (h : Red X r m r' m') : HeapSame m m' := by
  induction h with
  | load _ _ hl => exact hk_loadV hl
  | conv hc => exact hk_conv hc
  | ptrEq _ _ he => exact hk_observe _ _ _ _
  | ptrRel _ _ hs => exact hk_sameObj hs
  | ptrAdd => exact hk_commitAdd _ _ _
  | member => exact hk_commitAdd _ _ _
  | complexPartLoc => exact hk_commitAdd _ _ _
  | ptrDiff _ hs => exact hk_sameObj hs
  | assign _ _ _ hs => exact hk_store hs
  | vmPtrAdd => exact hk_commitAdd _ _ _
  | vmPtrDiff _ hs => exact hk_sameObj hs
  | overflow _ _ _ _ hs => exact hk_store hs
  | memcpy _ _ _ _ hb => exact by hk_close
  | compound _ _ _ hl hc₁ _ _ hc₂ hs =>
    exact (hk_loadV hl).trans ((hk_conv hc₁).trans ((hk_conv hc₂).trans (hk_store hs)))
  | ptrCompound _ _ _ hl _ hs => exact (hk_loadV hl).trans ((hk_commitAdd _ _ _).trans (hk_store hs))
  | incDec _ _ _ _ _ hl _ hs => exact (hk_loadV hl).trans (hk_store hs)
  | ptrIncDec _ _ hl _ hs => exact (hk_loadV hl).trans ((hk_commitAdd _ _ _).trans (hk_store hs))
  | vmPtrCompound _ _ _ hl _ hs => exact (hk_loadV hl).trans ((hk_commitAdd _ _ _).trans (hk_store hs))
  | vmPtrIncDec _ _ hl _ hs => exact (hk_loadV hl).trans ((hk_commitAdd _ _ _).trans (hk_store hs))
  | vlaBoundL _ _ _ _ _ _ hi => exact hk_initialise hi
  | litStartAgg _ _ _ _ _ _ hblk => exact hk_update_of hblk rfl rfl rfl rfl
  | litZero _ _ _ _ _ _ _ hblk => exact hk_update_of hblk rfl rfl rfl rfl
  | litZeroAgg _ _ _ _ _ _ _ hblk => exact hk_update_of hblk rfl rfl rfl rfl
  | litString _ _ _ _ _ _ _ _ _ hblk => exact hk_update_of hblk rfl rfl rfl rfl
  | litStore _ _ _ _ _ _ _ hst => exact hk_initialise hst
  | litStoreBF _ _ _ _ _ _ hw => exact hk_bfWrite hw
  | litBFIndet _ _ _ _ _ _ _ hw => exact hk_bfWrite hw
  | litZeroBF _ _ _ _ _ hw => exact hk_bfWrite hw
  | vaStart => exact ((hk_commit _ _ _).trans (hk_setAt _ _ _ _)).trans (hk_setLive _ _ _ _)
  | vaEnd => exact (hk_commit _ _ _).trans (hk_setLive _ _ _ _)
  | vaCopy =>
    exact (hk_commit _ _ _).trans (((hk_commit _ _ _).trans (hk_setAt _ _ _ _)).trans (hk_setLive _ _ _ _))
  | vaArgReg _ _ hg _ _ hl =>
    exact (hk_vaListGet hg).trans ((hk_commitAdd _ _ _).trans ((hk_load hl).trans (hk_setAt _ _ _ _)))
  | vaArgOvf _ _ hg _ _ _ _ _ hl _ _ _ _ _ hn =>
    exact (hk_vaListGet hg).trans ((hk_commit _ _ _).trans ((hk_load hl).trans
      ((hk_vaOvfNext hn).trans (hk_setAt _ _ _ _))))
  | vaArgSse _ _ hg _ _ hl =>
    exact (hk_vaListGetFp hg).trans ((hk_commitAdd _ _ _).trans ((hk_load hl).trans (hk_setAt _ _ _ _)))
  | vaArgSseOvf _ _ hg _ _ hl _ _ _ _ hn =>
    exact (hk_vaListGetFp hg).trans ((hk_commit _ _ _).trans ((hk_load hl).trans
      ((hk_vaOvfNext hn).trans (hk_setAt _ _ _ _))))
  | fcompound _ _ _ hl hc₁ _ _ hc₂ hs =>
    exact (hk_loadV hl).trans ((hk_conv hc₁).trans ((hk_conv hc₂).trans (hk_store hs)))
  | fincDec _ _ _ hl _ hs => exact (hk_loadV hl).trans (hk_store hs)
  | intPtrAdd _ _ _ hl _ hc hs =>
    exact (hk_loadV hl).trans ((hk_commitAdd _ _ _).trans ((hk_conv hc).trans (hk_store hs)))
  | loadNullptr _ _ hl => exact hk_load hl
  | assignNullptr _ _ _ _ hs => exact hk_store hs
  | bfLoad _ _ _ hr => exact (hk_commit _ _ _).trans (hk_bfRead hr)
  | bfAssign _ _ _ _ _ _ hw => exact (hk_commit _ _ _).trans (hk_bfWrite hw)
  | bfAssignIndet _ _ _ _ _ _ _ hw => exact (hk_commit _ _ _).trans (hk_bfWrite hw)
  | bfCompound _ _ _ _ _ hr hc₁ _ _ hc₂ hw =>
    exact (hk_commit _ _ _).trans ((hk_bfRead hr).trans ((hk_conv hc₁).trans ((hk_conv hc₂).trans (hk_bfWrite hw))))
  | bfIncDec _ _ _ _ _ _ _ hr _ hw => exact (hk_commit _ _ _).trans ((hk_bfRead hr).trans (hk_bfWrite hw))
  | bfFCompound _ _ _ _ _ hr hc₁ _ _ hc₂ _ hw =>
    exact (hk_commit _ _ _).trans ((hk_bfRead hr).trans ((hk_conv hc₁).trans ((hk_conv hc₂).trans (hk_bfWrite hw))))
  | loadAgg _ _ _ _ _ hl => exact hk_loadAgg hl
  | assignAgg _ _ _ _ _ _ _ hs _ _ => exact hk_storeAgg hs
  | memberVal _ _ _ _ hd => exact hk_decode hd
  | defer _ _ _ _ _ hb hb₂ _ ih => exact ih.trans (hk_update_of hb₂ rfl rfl rfl rfl)
  | pendFire hb => exact hk_update_of hb rfl rfl rfl rfl
  | @compoundHeld _ _ _ _ _ _ bs _ _ _ _ _ off blk _ _ _ _ _ _ hb _ ih =>
    exact (hk_update_of (blk' := Mem.setBytes blk off bs) hb rfl rfl rfl rfl).trans ih
  | @vmCompoundHeld _ _ _ _ _ _ _ _ _ bs _ _ _ _ _ _ off blk _ _ _ _ _ hb _ ih =>
    exact (hk_update_of (blk' := Mem.setBytes blk off bs) hb rfl rfl rfl rfl).trans ih
  | memcpyZero _ _ hZd hZs => exact (hk_zeroPick hZd).trans (hk_zeroPick hZs)
  | _ => exact HeapSame.refl _
theorem hk_revealPick {es : Array LeanCFrontend.Ast.EnumInfo} {T r} {m m' : Mem} (h : RevealPick T es r m m') :
    HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_redStar {X e e'} {m m' : Mem} (h : RedStar X e m e' m') : HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_volRMW {es : Array LeanCFrontend.Ast.EnumInfo} {T P r evs r'} {m m' : Mem} (h : VolRMW T es P r m evs r' m') :
    HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_volStep {L : Linked} {a : Act} {r ev r'} {m m' : Mem} (h : VolStep L a r m ev r' m') : HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close
theorem hk_hitEv {L : Linked} {a r acc ev} {m m' : Mem} (h : HitEv L a r acc m ev m') : HeapSame m m' := by
  cases h <;> hk_sat <;> hk_close
theorem hk_atomicVolStep {L : Linked} {a r ev r'} {m m' : Mem} (h : AtomicVolStep L a r m ev r' m') :
    HeapSame m m' := by
  induction h <;> hk_sat <;> hk_close


/-- The environment's operations with no allocation (`Libc.NoAllocs`; a
call in under `Libc.noEntryAlloc`) make no live block of its heap. -/
theorem hk_envOpsNA {A} {m m' : Mem} {ops} (h : EnvOps A m ops m') (hn : Libc.NoAllocs ops) : HeapSame m m' := by
  have tl : ∀ {op ops}, Libc.NoAllocs (op :: ops) → Libc.NoAllocs ops :=
    fun h op hm => h op (List.mem_cons_of_mem _ hm)
  induction h with
  | nil => exact HeapSame.refl _
  | read hr _ ih => exact (hk_readOK hr).trans (ih (tl hn))
  | write hs _ _ ih => exact (hk_update_of (blk' := setBytes _ _ _) hs.1 rfl rfl rfl rfl).trans (ih (tl hn))
  | alloc => exact absurd rfl (hn _ (List.mem_cons_self ..) _ _)
  | free _ _ _ _ _ ih => exact (HeapSame.free _ _ _).trans (ih (tl hn))
  | output _ ih => exact ih (tl hn)
  | input _ ih => exact ih (tl hn)
  | loaderWrite _ hb _ _ _ _ _ ih => exact (hk_update_of (blk' := setBytes _ _ _) hb rfl rfl rfl rfl).trans (ih (tl hn))
  | handoff _ _ _ ih => exact (hk_of_blocks rfl).trans (ih (tl hn))

end VerifiedCC.Logic.VCG.Heap

namespace VerifiedCC.Logic.VCG

open VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic.VCG.Heap

/-! ### Steps -/


theorem hk_callStep {L : Linked} {E : EnvSpec} {log e c k a stk m l s}
    (h : CallStep L E log e c k a stk m l s) (hl : ∀ ev, l = some ev → Libc.evOps ev = []) :
    ∀ m', memOf s = some m' → HeapSame m m' := by
  intro m' hm'
  cases h
  all_goals simp only [memOf, Option.some.injEq, reduceCtorEq] at hm'
  all_goals (try subst hm')
  all_goals (try (have h0 := hl _ rfl; simp only [Libc.evOps] at h0; subst h0))
  all_goals hk_sat
  all_goals hk_close

/-- **A step whose event has no operations of the environment makes no
live block of the environment's heap**, when both states have a memory. -/
theorem heapSame_step {L : Linked} {E : EnvSpec} {log s l s'} (h : Step L E log s l s')
    (hl : ∀ ev, l = some ev → Libc.evOps ev = []) :
    ∀ m m', memOf s = some m → memOf s' = some m' → HeapSame m m' := by
  intro m m' hm hm'
  cases h
  case call =>
    simp only [memOf, Option.some.injEq] at hm; subst hm
    exact hk_callStep (by assumption) hl m' hm'
  all_goals simp only [memOf, Option.some.injEq, reduceCtorEq] at hm hm'
  all_goals (try (have h0 := hl _ rfl; simp only [Libc.evOps] at h0; subst h0))
  all_goals (try (split at hm' <;> simp only [memOf, Option.some.injEq] at hm'))
  all_goals (try (rw [hm] at hm'; cases hm'; exact HeapSame.refl _))
  all_goals (try subst hm)
  all_goals (try subst hm')
  all_goals hk_sat
  all_goals hk_close

/-- **A step whose event has no operations of the environment keeps the
heap invariant** at its trace, when both states have a memory
(`heapSame_step`). -/
theorem heapOK_step {L : Linked} {E : EnvSpec} {log : List Event} {s : State} {l : Option Event} {s' : State}
    {m m' : Mem} (h : Step L E log s l s') (hl : ∀ ev, l = some ev → Libc.evOps ev = [])
    (hs : memOf s = some m) (hs' : memOf s' = some m') : HeapOK m log → HeapOK m' log :=
  (heapSame_step h hl m m' hs hs').ok

/-! ### At the program's entry -/

/-- **No live block of the environment's heap.** -/
def NoHeap (m : Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → blk.alive = true → blk.owner = .envHeap → False

/-- With no live block of the environment's heap, the heap invariant
holds at every trace. -/
theorem NoHeap.ok {m : Mem} (h : NoHeap m) (log : List Event) : HeapOK m log :=
  ⟨fun b blk hb ha ho => (h b blk hb ha ho).elim, fun b blk hb ha ho => (h b blk hb ha ho).elim⟩

theorem NoHeap.of_same {m m' : Mem} (hs : HeapSame m m') (h : NoHeap m) : NoHeap m' := by
  intro b blk hb ha ho
  obtain ⟨x, hx, hxa, hxo, -⟩ := hs b blk hb ha ho
  exact h b x hx hxa hxo

/-- **A startup memory has no block of the environment's heap**: its
blocks are the symbols' (the units' or the environment's static
storage), the string literals' (the units') and the environment's
static storage. -/
theorem noHeap_initMem {L : Linked} {m : Mem} (hm : InitMem L m) : NoHeap m := by
  intro b blk hb _ ho
  by_cases hs : b < L.syms.length
  · obtain ⟨blk', hb', hib, -⟩ := hm.blocks b L.syms[b] (List.getElem?_eq_getElem hs)
    rw [hb] at hb'; cases hb'
    cases hib <;> simp_all
  · have hle := Nat.le_of_not_lt hs
    by_cases hst : b < L.syms.length + L.strs.length
    · obtain ⟨blk', hb', hsb, -⟩ := hm.strs _ _ (List.getElem?_eq_getElem (Nat.sub_lt_left_of_lt_add hle hst))
      rw [Nat.add_sub_of_le hle, hb] at hb'; cases hb'
      rw [hsb.owner] at ho; cases ho
    · by_cases hn : b < m.next
      · obtain ⟨blk', hb', he⟩ := hm.envStatic b (Nat.le_of_not_lt hst) hn
        rw [hb] at hb'; cases hb'; rw [he.2.1] at ho; cases ho
      · rw [hm.noOther b (Nat.le_of_not_lt hn)] at hb; cases hb

/-- **The heap invariant at the program's entry**: the startup memory
after a call in whose operations allocate nothing (`Libc.NoAllocs`, as
`Libc.noEntryAlloc` asks) has no live block of the environment's heap,
so the heap invariant holds there at every trace. -/
theorem heapOK_entry {L : Linked} {A : Nat → Prop} {m m₁ : Mem} {ops : List EnvOp} (hm : InitMem L m)
    (hops : m.EnvOps A ops m₁) (hna : Libc.NoAllocs ops) (log : List Event) : HeapOK m₁ log :=
  ((noHeap_initMem hm).of_same (hk_envOpsNA hops hna)).ok log

end VerifiedCC.Logic.VCG
