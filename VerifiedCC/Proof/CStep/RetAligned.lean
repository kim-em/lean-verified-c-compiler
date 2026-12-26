/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.EndEnvWrite
import Lean.Elab.Tactic
import VerifiedCCSpec.C.CallSpec
import VerifiedCCSpec.C.Closed
import VerifiedCCSpec.C.Tls
import VerifiedCCSpec.C.Args

/-!
# One snapshot mask per return (#699)

A memory records one snapshot mask per return to the environment
(`Mem.retMasks`, appended by `Step.retOut` through `Mem.recordRet`), and
the contracts and specifications see the trace through those masks
(`Mem.histView`, `invView`): the `i`-th `retOut` of the trace is
restricted to the `i`-th mask. **`RetAligned`** says the two are in step:
the memory of a state has as many masks as its trace has `retOut`s (the
pending events of a `State.emit` counted with the trace).

* every memory operation of the semantics keeps the masks (`rm_*`, one
  per memory function and relation): only `Mem.recordRet` changes them;
* every step of the open semantics keeps the alignment
  (`retAligned_step`): `Step.retOut`, `Step.retOutMem` and
  `Step.retOutMemMissing` each add one mask and one `retOut`; no
  other step adds a mask, and the only other step that adds a `retOut`
  to the trace (`emitCons`) moves one a `State.emit` already counts (a
  volatile access or a volatile read-modify-write emits no `retOut`,
  `ev_volStep`, `ev_volRMW`);
* the open semantics' initial states are aligned (`retAligned_init`,
  from `InitMem.retMasks`), so every state reachable from startup is
  (`retAligned_reachable`);
* the same for the closed semantics (`cRetAligned_reachable`), whose
  `mainRet` replaces main's final `retOut` by the call of `exit` and
  drops its mask with it.

`CallInTotal` and `CImplementsFrom` (`CallSpec.lean`) quantify over any
waiting memory `m` and trace `log`, so they include pairs whose masks and
trace disagree (a `retOut` with no mask is seen with no bytes,
`histViewOf`). Such a pair is not reachable from startup
(`retAligned_reachable`): in every reachable state with a memory, the
masks are as many as the trace's `retOut`s.

`rm_sat` adds, for every hypothesis an `rm_*` or `ev_*` lemma applies to,
the equation it gives, so that each case closes by `simp_all`.
-/

namespace VerifiedCC.Proof.CStep

open VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem

open Lean Elab Tactic Meta in
/-- For every hypothesis of the goal that some `rm_*` lemma applies to, add
the equation it gives. -/
elab "rm_sat" : tactic => withMainContext do
  let names : Array Name := #[
    `VerifiedCC.Proof.CStep.rm_reveal, `VerifiedCC.Proof.CStep.rm_expose, `VerifiedCC.Proof.CStep.rm_share,
    `VerifiedCC.Proof.CStep.rm_ptrToInt, `VerifiedCC.Proof.CStep.rm_sameObj, `VerifiedCC.Proof.CStep.rm_zeroPick,
    `VerifiedCC.Proof.CStep.rm_revealDead, `VerifiedCC.Proof.CStep.rm_exposeFrags, `VerifiedCC.Proof.CStep.rm_revealPtr,
    `VerifiedCC.Proof.CStep.rm_revealFrags, `VerifiedCC.Proof.CStep.rm_decode, `VerifiedCC.Proof.CStep.rm_load,
    `VerifiedCC.Proof.CStep.rm_loadChar, `VerifiedCC.Proof.CStep.rm_pickAt, `VerifiedCC.Proof.CStep.rm_loadV,
    `VerifiedCC.Proof.CStep.rm_store, `VerifiedCC.Proof.CStep.rm_initialise, `VerifiedCC.Proof.CStep.rm_loadAgg,
    `VerifiedCC.Proof.CStep.rm_storeAgg, `VerifiedCC.Proof.CStep.rm_initAgg,
    `VerifiedCC.Proof.CStep.rm_exposeStep, `VerifiedCC.Proof.CStep.rm_exposeClosure,
    `VerifiedCC.Proof.CStep.rm_revealMore, `VerifiedCC.Proof.CStep.rm_revealShared, `VerifiedCC.Proof.CStep.rm_readOK,
    `VerifiedCC.Proof.CStep.rm_envOps,
    `VerifiedCC.Proof.CStep.rm_aLoad, `VerifiedCC.Proof.CStep.rm_aStore, `VerifiedCC.Proof.CStep.rm_aRmw, `VerifiedCC.Proof.CStep.rm_aCasFail, `VerifiedCC.Proof.CStep.rm_casWriteBack, `VerifiedCC.Proof.CStep.rm_bfRead, `VerifiedCC.Proof.CStep.rm_bfWrite, `VerifiedCC.Proof.CStep.rm_vaPtrField, `VerifiedCC.Proof.CStep.rm_vaListGet, `VerifiedCC.Proof.CStep.rm_vaListGetFp, `VerifiedCC.Proof.CStep.rm_vaOvfNext, `VerifiedCC.Proof.CStep.rm_conv, `VerifiedCC.Proof.CStep.rm_toAbi, `VerifiedCC.Proof.CStep.rm_volAbi, `VerifiedCC.Proof.CStep.rm_toAbiList, `VerifiedCC.Proof.CStep.rm_ofAbi, `VerifiedCC.Proof.CStep.rm_ofAbiList, `VerifiedCC.Proof.CStep.rm_inArgs, `VerifiedCC.Proof.CStep.rmf_allocTls,
    `VerifiedCC.Proof.CStep.rm_allocLocals, `VerifiedCC.Proof.CStep.rm_enter, `VerifiedCC.Proof.CStep.rm_bindParams, `VerifiedCC.Proof.CStep.rm_toAbiRet, `VerifiedCC.Proof.CStep.rm_ofAbiRet, `VerifiedCC.Proof.CStep.rm_extRetVal, `VerifiedCC.Proof.CStep.rm_allocEq, `VerifiedCC.Proof.CStep.rm_asmShare, `VerifiedCC.Proof.CStep.rm_asmOps, `VerifiedCC.Proof.CStep.rm_asmArgs, `VerifiedCC.Proof.CStep.rm_asmStores,
    `VerifiedCC.Proof.CStep.rm_atomicRMWNew, `VerifiedCC.Proof.CStep.rm_atomicSame, `VerifiedCC.Proof.CStep.rm_atomicStep, `VerifiedCC.Proof.CStep.rm_red, `VerifiedCC.Proof.CStep.rm_revealPick, `VerifiedCC.Proof.CStep.rm_redStar, `VerifiedCC.Proof.CStep.rm_volRMW, `VerifiedCC.Proof.CStep.rm_volStep, `VerifiedCC.Proof.CStep.rm_hitEv, `VerifiedCC.Proof.CStep.rm_atomicVolStep,
    `VerifiedCC.Proof.CStep.ev_volStep, `VerifiedCC.Proof.CStep.ev_atomicVolStep, `VerifiedCC.Proof.CStep.ev_volRMW,
    `VerifiedCC.Proof.CStep.rm_argStrs, `VerifiedCC.Proof.CStep.rm_argsMem]
  let mut facts : Array (Expr × Expr) := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    unless (← isProp d.type) do continue
    for n in names do
      unless (← getEnv).contains n do continue
      try
        let e ← mkAppM n #[d.toExpr]
        let t ← instantiateMVars (← inferType e)
        unless t.hasMVar || t.hasExprMVar do facts := facts.push (t, e)
      catch _ => pure ()
  for (t, e) in facts do
    liftMetaTactic fun g => do
      let g ← g.assert `rm t e
      let (_, g) ← g.intro1P
      pure [g]

/-! ### The memory functions keep the masks -/

@[simp] theorem rmf_update (m : Mem) (b blk) : (m.update b blk).retMasks = m.retMasks := rfl
@[simp] theorem rmf_alloc (m : Mem) (size align ty kind owner rl) :
    (m.alloc size align ty kind owner rl).1.retMasks = m.retMasks := rfl
@[simp] theorem rmf_free (m : Mem) (b blk) : (m.free b blk).retMasks = m.retMasks := rfl
@[simp] theorem rmf_freeAll : ∀ (m : Mem) (bs : List BlockId), (m.freeAll bs).retMasks = m.retMasks
  | _, [] => rfl
  | m, b :: bs => by
    unfold Mem.freeAll; split
    · rw [rmf_freeAll]; rfl
    · rw [rmf_freeAll]
@[simp] theorem rmf_link (m : Mem) (i j) : (m.link i j).retMasks = m.retMasks := rfl
@[simp] theorem rmf_commit (m : Mem) (p s) : (m.commit p s).retMasks = m.retMasks := by
  unfold Mem.commit; split
  · split <;> rfl
  · rfl
@[simp] theorem rmf_commitAdd (m : Mem) (p k) : (m.commitAdd p k).retMasks = m.retMasks := by
  unfold Mem.commitAdd; split <;> simp
@[simp] theorem rmf_bumpAmb (m : Mem) : m.bumpAmb.retMasks = m.retMasks := rfl
@[simp] theorem rmf_observe (m : Mem) (p q r) : (m.observe p q r).retMasks = m.retMasks := rfl
@[simp] theorem rmf_recordRet (m : Mem) : m.recordRet.retMasks = m.retMasks ++ [m.sharedMask] := rfl

@[simp] theorem rmf_setAt (m : Mem) (b off bs) : (m.setAt b off bs).retMasks = m.retMasks := by
  unfold Mem.setAt; split <;> rfl
@[simp] theorem rmf_setLive (m : Mem) (b off x) : (m.setLive b off x).retMasks = m.retMasks := rfl
@[simp] theorem rmf_vaInstall : ∀ (m : Mem) (R O : BlockId) (xs : List VaSlot), (m.vaInstall R O xs).retMasks = m.retMasks
  | _, _, _, [] => rfl
  | m, R, O, x :: r => by
    unfold Mem.vaInstall; rw [rmf_vaInstall]; split <;> exact rmf_setAt ..
@[simp] theorem rmf_asmKill (rs) (m : Mem) : (asmKill rs m).retMasks = m.retMasks := rfl
@[simp] theorem rmf_recordExt (m : Mem) (sym h c) : (m.recordExt sym h c).retMasks = m.retMasks := rfl
@[simp] theorem rmf_allocArg (m : Mem) (size align c a) : (m.allocArg size align c a).1.retMasks = m.retMasks := rfl
theorem rmf_allocTls {L : Linked} {m m' : Mem} {s b} (h : m.allocTls L s = some (m', b)) : m'.retMasks = m.retMasks := by
  unfold Mem.allocTls at h; cases h' : L.tlsBlockOf s m.clock <;> simp [h'] at h; obtain ⟨rfl, -⟩ := h; rfl
@[simp] theorem rmf_startTls (L : Linked) : ∀ (m : Mem) bs, (Mem.startTls L m bs).1.retMasks = m.retMasks
  | _, [] => rfl
  | m, (b₀, s) :: bs => by
    unfold Mem.startTls; split
    · next m₁ b h => simp only; rw [rmf_startTls]; exact rmf_allocTls h
    · rw [rmf_startTls]
@[simp] theorem rmf_threadStart (L : Linked) (m : Mem) : (m.threadStart L).1.retMasks = m.retMasks := by
  simp [Mem.threadStart]

macro "rm_close" : tactic => `(tactic| first | rfl | (simp_all; done) | omega)

/-! ### The memory relations keep the masks -/

theorem rm_reveal {m m' : Mem} {b a} (h : Reveal m b m' a) : m'.retMasks = m.retMasks := by
  cases h <;> rfl
theorem rm_vaOvfNext {m m' : Mem} {b o np} (h : VaOvfNext m b o m' np) : m'.retMasks = m.retMasks := by
  cases h with
  | inBlock => rfl
  | past _ _ hr => exact rm_reveal hr
theorem rm_revealDead {m m' : Mem} {p} (h : RevealDead m p m') : m'.retMasks = m.retMasks := by
  cases h <;> rfl
theorem rm_revealMore {m m' : Mem} (h : RevealMore m m') : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_revealShared {m m' : Mem} (h : RevealShared m m') : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_expose {m m' : Mem} {b a} (h : Expose m b m' a) : m'.retMasks = m.retMasks := by
  cases h; rm_sat; rm_close
theorem rm_share {m m' : Mem} {b a} (h : Share m b m' a) : m'.retMasks = m.retMasks := by
  cases h; rm_sat; rm_close
theorem rm_ptrToInt {m m' : Mem} {p v} (h : PtrToInt m p m' v) : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_sameObj {m m' : Mem} {p q bk o₁ o₂} (h : SameObj m p q m' bk o₁ o₂) : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_zeroPick {m m' : Mem} {ok p b} (h : ZeroPick m ok p b m') : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_exposeFrags {m m' : Mem} {bs} (h : ExposeFrags m bs m') : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_revealPtr {m m' : Mem} {p} (h : RevealPtr m p m') : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_revealFrags {m m' : Mem} {bs} (h : RevealFrags m bs m') : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_decode {m m' : Mem} {c bs v} (h : Decode m c bs m' v) : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_load {m m' : Mem} {c al p b off v} (h : Load m c al p b off m' v) : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_loadChar {m m' : Mem} {s al p b off v} (h : LoadChar m s al p b off m' v) : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_pickAt {m m' : Mem} {b off x} (h : PickAt m b off x m') : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_loadV {m m' : Mem} {c al p b off v} (h : LoadV m c al p b off m' v) : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_store {m m' : Mem} {c al p v b off} (h : Store m c al p v b off m') : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_initialise {m m' : Mem} {c al p v b off} (h : Initialise m c al p v b off m') : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_loadAgg {m m' : Mem} {n al p b off bs} (h : LoadAgg m n al p b off m' bs) : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_storeAgg {m m' : Mem} {n al p bs b off} (h : StoreAgg m n al p bs b off m') : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_initAgg {m m' : Mem} {n al p bs b off} (h : InitAgg m n al p bs b off m') : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_exposeStep {m m' : Mem} {roots} (h : ExposeStep roots m m') : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_exposeClosure {m m' : Mem} {roots} (h : ExposeClosure roots m m') : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_readOK {m m' : Mem} {a v} (h : ReadOK m a v m') : m'.retMasks = m.retMasks := by
  obtain ⟨_, _, _, _, -, h1, -, h2⟩ := h; rm_sat; rm_close
theorem rm_envOps {A} {m m' : Mem} {ops} (h : EnvOps A m ops m') : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close

theorem rm_aLoad {o} {m m' : Mem} {c al p b off v} (h : Mem.ALoad o m c al p b off m' v) : m'.retMasks = m.retMasks :=
  rm_loadV h
theorem rm_aStore {o} {m m' : Mem} {c al p v b off} (h : Mem.AStore o m c al p v b off m') : m'.retMasks = m.retMasks :=
  rm_store h
theorem rm_aRmw {o} {m m₁ m₂ m₃ : Mem} {c al p b off x z} (h : Mem.ARmw o m c al p b off m₁ x m₂ z m₃) :
    m₁.retMasks = m.retMasks ∧ m₃.retMasks = m₂.retMasks := ⟨rm_loadV h.1, rm_store h.2⟩
theorem rm_aCasFail {o} {m m' : Mem} {c al p b off v} (h : Mem.ACasFail o m c al p b off m' v) : m'.retMasks = m.retMasks :=
  rm_loadV h
theorem rm_casWriteBack {m m' : Mem} {b off size eb eoff} (h : Mem.CasWriteBack m b off size eb eoff m') :
    m'.retMasks = m.retMasks := by
  obtain ⟨_, _, -, -, -, rfl⟩ := h; rfl
theorem rm_bfRead {m m' : Mem} {bf b o v} (h : Mem.BFRead m bf b o m' v) : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_bfWrite {m m' : Mem} {bf b o x} (h : Mem.BFWrite m bf b o x m') : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_vaPtrField {m m' : Mem} {bs q} (h : VaPtrField m bs m' q) : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_vaListGet {m m' : Mem} {p b off gp ovf reg} (h : VaListGet m p b off m' gp ovf reg) : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_vaListGetFp {m m' : Mem} {p b off fo ovf reg} (h : VaListGetFp m p b off m' fo ovf reg) : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_conv {T P} {m m' : Mem} {k s d v v'} (h : Conv T P m k s d v m' v') : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_toAbi {T cs es} {m m' : Mem} {t v a} (h : ToAbi T cs es m t v m' a) : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_volAbi {T es} {m m' : Mem} {t v a} (h : VolAbi T es m t v m' a) : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_toAbiList {T cs es} {m m' : Mem} {vs as} (h : ToAbiList T cs es m vs m' as) : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_ofAbi {T cs es} {m m' : Mem} {t a v} (h : OfAbi T cs es m t a m' v) : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_ofAbiList {T cs es} {m m' : Mem} {ts as vs} (h : OfAbiList T cs es m ts as m' vs) : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close

theorem rm_inArgs {L : Linked} {m m' : Mem} {u d body args vs dest} (h : InArgs L m u d body args m' vs dest) :
    m'.retMasks = m.retMasks := by
  cases h with
  | scalar _ h => exact rm_ofAbiList h
  | mem _ ha _ _ _ _ _ _ h => rw [rm_ofAbiList h, rm_ofAbi ha]
theorem rm_allocEq {m m' : Mem} {n al ty kind owner rl b}
    (h : m.alloc n al ty kind owner rl = (m', b)) : m'.retMasks = m.retMasks := by
  have := congrArg (fun x => x.1.retMasks) h
  simp only [rmf_alloc] at this; exact this.symm
theorem rm_allocLocals {L : Linked} {a a' : Act} {m m' : Mem} {xs bs} (h : AllocLocals L a m xs a' m' bs) :
    m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_enter {L : Linked} {a a' : Act} {m m' : Mem} {fs k k'} (h : Enter L a m fs k a' m' k') :
    m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_bindParams {L : Linked} {a a' : Act} {m m' : Mem} {ps vs bs} (h : BindParams L a m ps vs a' m' bs) :
    m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_toAbiRet {L : Linked} {cs es} {m m' : Mem} {t v r} (h : ToAbiRet L cs es m t v m' r) :
    m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_ofAbiRet {L : Linked} {cs es} {m m' : Mem} {t r v} (h : OfAbiRet L cs es m t r m' v) :
    m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_extRetVal {L : Linked} {m m' : Mem} {a rt r v} (h : ExtRetVal L m a rt r m' v) :
    m'.retMasks = m.retMasks := by
  unfold ExtRetVal at h
  split at h
  · obtain ⟨-, _, _, _, _, _, _, -, -, -, hl, -⟩ := h
    exact rm_loadAgg hl
  · exact rm_ofAbiRet h
theorem rm_asmShare {mem roots} {m m' : Mem} (h : AsmShare mem roots m m') : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_asmOps {A mem rs} {m m' : Mem} {ops} (h : AsmOps A mem rs m ops m') : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_asmArgs {T cs es} {m m' : Mem} {items ins vals rs ds fps ts roots}
    (h : AsmArgs T cs es m items m' ins vals rs ds fps ts roots) : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_asmStores {es : Array LeanCFrontend.Ast.EnumInfo} {T} {m m' : Mem} {ds vs} (h : AsmStores T es m ds vs m') : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close

theorem rm_atomicRMWNew {T P A op} {m m' : Mem} {x y z} (h : AtomicRMWNew T P A op m x y m' z) :
    m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_atomicSame {m m' : Mem} {x y r} (h : AtomicSame m x y m' r) : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_atomicStep {X r acc r'} {m m' : Mem} (h : AtomicStep X r m acc r' m') : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_red {X r r'} {m m' : Mem} (h : Red X r m r' m') : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_revealPick {es : Array LeanCFrontend.Ast.EnumInfo} {T r} {m m' : Mem} (h : RevealPick T es r m m') : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_redStar {X e e'} {m m' : Mem} (h : RedStar X e m e' m') : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_volRMW {es : Array LeanCFrontend.Ast.EnumInfo} {T P r evs r'} {m m' : Mem} (h : VolRMW T es P r m evs r' m') : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_volStep {L : Linked} {a : Act} {r ev r'} {m m' : Mem} (h : VolStep L a r m ev r' m') : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_hitEv {L : Linked} {a r acc ev} {m m' : Mem} (h : HitEv L a r acc m ev m') :
    m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close
theorem rm_atomicVolStep {L : Linked} {a r ev r'} {m m' : Mem} (h : AtomicVolStep L a r m ev r' m') :
    m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close

/-! ### The alignment invariant -/

/-- Whether an event is a return to the environment. -/
def retOutB : Event → Bool
  | .retOut .. => true
  | _ => false

/-- The number of returns to the environment in a trace. -/
def retCount (log : List Event) : Nat := log.countP retOutB

@[simp] theorem retCount_nil : retCount [] = 0 := rfl
@[simp] theorem retCount_append (l₁ l₂ : List Event) : retCount (l₁ ++ l₂) = retCount l₁ + retCount l₂ :=
  List.countP_append ..
@[simp] theorem retCount_cons (e : Event) (l : List Event) :
    retCount (e :: l) = retCount l + if retOutB e then 1 else 0 := by
  simp [retCount, List.countP_cons]

/-- **One snapshot mask per return** (#699): a state's memory has recorded
as many masks (`Mem.retMasks`) as its trace has returns to the
environment (`retOut`). The events of a step not yet in the trace
(`State.emit`) are counted with it. A state with no memory (`wrong`,
`envWrong`, `halted`, `trapped`, `refused`) is aligned. -/
def RetAligned : State → List Event → Prop
  | .stmt _ _ _ _ m, log | .expr _ _ _ _ _ m, log | .ret _ _ _ _ m, log | .wait _ m, log =>
    m.retMasks.length = retCount log
  | .emit evs s, log => RetAligned s (log ++ evs)
  | .wrong, _ | .envWrong, _ | .halted, _ | .trapped, _ | .refused, _ => True

theorem ev_volStep {L : Linked} {a : Act} {r ev r'} {m m' : Mem} (h : VolStep L a r m ev r' m') : retOutB ev = false := by
  cases h <;> rfl
theorem ev_atomicVolStep {L : Linked} {a r ev r'} {m m' : Mem} (h : AtomicVolStep L a r m ev r' m') :
    retOutB ev = false := by
  cases h <;> first | rfl | (cases ‹HitEv _ _ _ _ _ _ _› <;> rfl)
theorem ev_volRMW {es : Array LeanCFrontend.Ast.EnumInfo} {T P r evs r'} {m m' : Mem} (h : VolRMW T es P r m evs r' m') : retCount evs = 0 := by
  cases h <;> rfl

theorem callStep_aligned {L : Linked} {E : EnvSpec} {log e c k a stk m l s}
    (h : CallStep L E log e c k a stk m l s) (ha : m.retMasks.length = retCount log) :
    RetAligned s (log ++ l.toList) := by
  cases h <;> rm_sat <;> simp_all [RetAligned, retOutB]

theorem retAligned_step {L : Linked} {E : EnvSpec} {log s l s'} (h : Step L E log s l s')
    (ha : RetAligned s log) : RetAligned s' (log ++ l.toList) := by
  cases h
  case call => exact callStep_aligned ‹CallStep _ _ _ _ _ _ _ _ _ _ _› ha
  all_goals rm_sat
  all_goals first
    | (simp_all [RetAligned, retOutB]; done)
    | (split <;> simp_all [RetAligned])

/-- Every state of an execution of the open semantics from an aligned one
is aligned. -/
theorem retAligned_star {L : Linked} {E : EnvSpec} {c c' : State × List Event} {t : List Event}
    (h : Star (openLTS L E) c t c') (ha : RetAligned c.1 c.2) : RetAligned c'.1 c'.2 := by
  induction h with
  | refl => exact ha
  | step hs _ ih => obtain ⟨hs, he⟩ := hs; exact ih (he ▸ retAligned_step hs ha)

/-- The initial states of the open semantics are aligned: a startup
memory has no mask (`InitMem.retMasks`), and the trace is empty. -/
theorem retAligned_init {L : Linked} {c : State × List Event} (h : openInit L c) : RetAligned c.1 c.2 := by
  obtain ⟨-, h2, m, hm, (⟨-, h1⟩ | ⟨-, h1⟩)⟩ := h <;> rw [h1, h2]
  · simp [RetAligned, hm.retMasks]
  · trivial

/-- **Every state reachable from startup in the open semantics is aligned**:
one mask per return in its trace. -/
theorem retAligned_reachable {L : Linked} {E : EnvSpec} {c₀ c : State × List Event} {t : List Event}
    (h₀ : openInit L c₀) (h : Star (openLTS L E) c₀ t c) : RetAligned c.1 c.2 :=
  retAligned_star h (retAligned_init h₀)

/-! ### The closed semantics -/

theorem rm_argStrs {m m' : Mem} {args bs} (h : ArgStrs m args m' bs) : m'.retMasks = m.retMasks := by
  induction h <;> rm_sat <;> rm_close
theorem rm_argsMem {m m' : Mem} {args argv} (h : ArgsMem m args m' argv) : m'.retMasks = m.retMasks := by
  cases h <;> rm_sat <;> rm_close

/-- The alignment of a state of the closed semantics: no mask before
startup. -/
def CRetAligned : CState → Prop
  | .start m _ => m.retMasks = []
  | .run s log => RetAligned s log

theorem cRetAligned_step {L : Linked} {E : EnvSpec} {c l c'} (h : CStep L E c l c') (ha : CRetAligned c) :
    CRetAligned c' := by
  cases h with
  | boot hA _ _ hB =>
    simp only [CRetAligned] at ha ⊢
    simp [RetAligned, rm_bindParams hB, rm_argsMem hA, ha]
  | bootParamsUB | bootUB => trivial
  | step hs => exact retAligned_step hs ha
  | mainRet hs _ =>
    have := retAligned_step hs ha
    simp_all [CRetAligned, RetAligned, retOutB]
  | mainRetUB | mainRetCompUB => trivial

theorem cRetAligned_star {L : Linked} {E : EnvSpec} {c c' : CState} {t : List Event}
    (h : Star (closedLTS L E) c t c') (ha : CRetAligned c) : CRetAligned c' := by
  induction h with
  | refl => exact ha
  | step hs _ ih => exact ih (cRetAligned_step hs ha)

/-- **Every state reachable from startup in the closed semantics is
aligned.** -/
theorem cRetAligned_reachable {L : Linked} {E : EnvSpec} {c₀ c : CState} {t : List Event}
    (h₀ : closedInit L c₀) (h : Star (closedLTS L E) c₀ t c) : CRetAligned c := by
  obtain ⟨-, m, args, hm, -, -, rfl⟩ := h₀
  exact cRetAligned_star h hm.retMasks

end VerifiedCC.Proof.CStep
