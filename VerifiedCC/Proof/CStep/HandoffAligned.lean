/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean.Elab.Tactic
import VerifiedCCSpec.C.CallSpec
import VerifiedCCSpec.C.Closed
import VerifiedCCSpec.C.Tls
import VerifiedCCSpec.C.Args

/-!
# One view per waiting context (#699, the second view)

A memory keeps, for each context that waits for the environment, the
shared view taken when control last passed to the environment in it
(`Mem.handoffViews`, innermost first): a call out (`CallStep.external`)
and an `asm` block (`Step.asmEnter`, `Step.asmS0`) push one
(`Mem.pushView`), the response that ends them (`Step.extRet`,
`Step.asmRet`) pops it (`Mem.popView`), and a return to the environment
(`Step.retOut`) replaces the innermost (`Mem.recordRet`). The contracts
receive the innermost (`Mem.lastView`). **`HandoffAligned`** says the
stack of views is in step with the stack of waiting contexts: a state's
memory has one view per pending external call or `asm` block in its
stack (`waitDepth`), plus one for the top-level caller.

* every memory operation of the semantics keeps the views (`hv_*`, one
  per memory function and relation): only `Mem.pushView`, `Mem.popView`
  and `Mem.recordRet` change them;
* every step of the open semantics keeps the alignment
  (`handoffAligned_step`): the steps that push a pending or `asm` frame
  push a view, those that pop one pop it, a return replaces the
  innermost, and no other step changes the frames' kinds
  (`waitDepth_recordEv`);
* the open semantics' initial states are aligned
  (`handoffAligned_init`, from `InitMem.handoffViews`: the one view is
  the startup memory's), so every state reachable from startup is
  (`handoffAligned_reachable`);
* the same for the closed semantics (`cHandoffAligned_reachable`).

So in every reachable state the views are never empty
(`handoffViews_ne_nil`), and the view a contract receives is the
innermost one recorded (`lastView_eq_head`), not the empty view
`Mem.lastView` falls back to.

`CallInTotal` and `CImplementsFrom` (`CallSpec.lean`) quantify over any
waiting memory `m`, so they include memories whose views are not aligned
with their stack (none, or too many). Such a memory is not reachable
from startup (`handoffAligned_reachable`).

`hv_sat` adds, for every hypothesis an `hv_*` lemma applies to, the
equation it gives, so that each case closes by `simp_all`.
-/

namespace VerifiedCC.Proof.CStep

open VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem

open Lean Elab Tactic Meta in
/-- For every hypothesis of the goal that some `hv_*` lemma applies to, add
the equation it gives. -/
elab "hv_sat" : tactic => withMainContext do
  let names : Array Name := #[
    `VerifiedCC.Proof.CStep.hv_reveal, `VerifiedCC.Proof.CStep.hv_expose, `VerifiedCC.Proof.CStep.hv_share,
    `VerifiedCC.Proof.CStep.hv_ptrToInt, `VerifiedCC.Proof.CStep.hv_sameObj, `VerifiedCC.Proof.CStep.hv_zeroPick,
    `VerifiedCC.Proof.CStep.hv_exposeFrags, `VerifiedCC.Proof.CStep.hv_revealPtr,
    `VerifiedCC.Proof.CStep.hv_revealFrags, `VerifiedCC.Proof.CStep.hv_decode, `VerifiedCC.Proof.CStep.hv_load,
    `VerifiedCC.Proof.CStep.hv_loadChar, `VerifiedCC.Proof.CStep.hv_pickAt, `VerifiedCC.Proof.CStep.hv_loadV,
    `VerifiedCC.Proof.CStep.hv_store, `VerifiedCC.Proof.CStep.hv_initialise, `VerifiedCC.Proof.CStep.hv_loadAgg,
    `VerifiedCC.Proof.CStep.hv_storeAgg, `VerifiedCC.Proof.CStep.hv_initAgg,
    `VerifiedCC.Proof.CStep.hv_exposeStep, `VerifiedCC.Proof.CStep.hv_exposeClosure,
    `VerifiedCC.Proof.CStep.hv_revealMore, `VerifiedCC.Proof.CStep.hv_readOK,
    `VerifiedCC.Proof.CStep.hv_envOps,
    `VerifiedCC.Proof.CStep.hv_aLoad, `VerifiedCC.Proof.CStep.hv_aStore, `VerifiedCC.Proof.CStep.hv_aRmw, `VerifiedCC.Proof.CStep.hv_aCasFail, `VerifiedCC.Proof.CStep.hv_casWriteBack, `VerifiedCC.Proof.CStep.hv_bfRead, `VerifiedCC.Proof.CStep.hv_bfWrite, `VerifiedCC.Proof.CStep.hv_vaPtrField, `VerifiedCC.Proof.CStep.hv_vaListGet, `VerifiedCC.Proof.CStep.hv_conv, `VerifiedCC.Proof.CStep.hv_toAbi, `VerifiedCC.Proof.CStep.hv_volAbi, `VerifiedCC.Proof.CStep.hv_toAbiList, `VerifiedCC.Proof.CStep.hv_ofAbi, `VerifiedCC.Proof.CStep.hv_ofAbiList, `VerifiedCC.Proof.CStep.hvf_allocTls,
    `VerifiedCC.Proof.CStep.hv_allocLocals, `VerifiedCC.Proof.CStep.hv_enter, `VerifiedCC.Proof.CStep.hv_bindParams, `VerifiedCC.Proof.CStep.hv_toAbiRet, `VerifiedCC.Proof.CStep.hv_ofAbiRet, `VerifiedCC.Proof.CStep.hv_asmShare, `VerifiedCC.Proof.CStep.hv_asmOps, `VerifiedCC.Proof.CStep.hv_asmArgs, `VerifiedCC.Proof.CStep.hv_asmStores,
    `VerifiedCC.Proof.CStep.hv_atomicRMWNew, `VerifiedCC.Proof.CStep.hv_atomicSame, `VerifiedCC.Proof.CStep.hv_atomicStep, `VerifiedCC.Proof.CStep.hv_red, `VerifiedCC.Proof.CStep.hv_revealPick, `VerifiedCC.Proof.CStep.hv_redStar, `VerifiedCC.Proof.CStep.hv_volRMW, `VerifiedCC.Proof.CStep.hv_volStep, `VerifiedCC.Proof.CStep.hv_atomicVolStep,
    `VerifiedCC.Proof.CStep.hv_argStrs, `VerifiedCC.Proof.CStep.hv_argsMem]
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
      let g ← g.assert `hv t e
      let (_, g) ← g.intro1P
      pure [g]

/-! ### The memory functions keep the views -/

@[simp] theorem hvf_update (m : Mem) (b blk) : (m.update b blk).handoffViews = m.handoffViews := rfl
@[simp] theorem hvf_alloc (m : Mem) (size align vol kind owner rl) :
    (m.alloc size align vol kind owner rl).1.handoffViews = m.handoffViews := rfl
@[simp] theorem hvf_free (m : Mem) (b blk) : (m.free b blk).handoffViews = m.handoffViews := rfl
@[simp] theorem hvf_freeAll : ∀ (m : Mem) (bs : List BlockId), (m.freeAll bs).handoffViews = m.handoffViews
  | _, [] => rfl
  | m, b :: bs => by
    unfold Mem.freeAll; split
    · rw [hvf_freeAll]; rfl
    · rw [hvf_freeAll]
@[simp] theorem hvf_link (m : Mem) (i j) : (m.link i j).handoffViews = m.handoffViews := rfl
@[simp] theorem hvf_commit (m : Mem) (p s) : (m.commit p s).handoffViews = m.handoffViews := by
  unfold Mem.commit; split
  · split <;> rfl
  · rfl
@[simp] theorem hvf_commitAdd (m : Mem) (p k) : (m.commitAdd p k).handoffViews = m.handoffViews := by
  unfold Mem.commitAdd; split <;> simp
@[simp] theorem hvf_bumpAmb (m : Mem) : m.bumpAmb.handoffViews = m.handoffViews := rfl
@[simp] theorem hvf_observe (m : Mem) (p q r) : (m.observe p q r).handoffViews = m.handoffViews := rfl
@[simp] theorem hvf_recordRet (m : Mem) : m.recordRet.handoffViews = m.sharedView :: m.handoffViews.tail := rfl
@[simp] theorem hvf_pushView (m : Mem) : m.pushView.handoffViews = m.sharedView :: m.handoffViews := rfl
@[simp] theorem hvf_popView (m : Mem) : m.popView.handoffViews = m.handoffViews.tail := rfl

@[simp] theorem hvf_setAt (m : Mem) (b off bs) : (m.setAt b off bs).handoffViews = m.handoffViews := by
  unfold Mem.setAt; split <;> rfl
@[simp] theorem hvf_setLive (m : Mem) (b off x) : (m.setLive b off x).handoffViews = m.handoffViews := rfl
@[simp] theorem hvf_vaInstall : ∀ (m : Mem) (R O : BlockId) (xs : List VaSlot), (m.vaInstall R O xs).handoffViews = m.handoffViews
  | _, _, _, [] => rfl
  | m, R, O, x :: r => by
    unfold Mem.vaInstall; rw [hvf_vaInstall]; split <;> exact hvf_setAt ..
@[simp] theorem hvf_asmKill (rs) (m : Mem) : (asmKill rs m).handoffViews = m.handoffViews := rfl
@[simp] theorem hvf_bindExt (m : Mem) (sym h t knr) : (m.bindExt sym h t knr).handoffViews = m.handoffViews := rfl
@[simp] theorem hvf_envView (m : Mem) : m.envView.handoffViews = m.handoffViews := rfl
@[simp] theorem hvf_allocArg (m : Mem) (size align c a) : (m.allocArg size align c a).1.handoffViews = m.handoffViews := rfl
theorem hvf_allocTls {L : Linked} {m m' : Mem} {s b} (h : m.allocTls L s = some (m', b)) : m'.handoffViews = m.handoffViews := by
  unfold Mem.allocTls at h; cases h' : L.tlsBlockOf s m.clock <;> simp [h'] at h; obtain ⟨rfl, -⟩ := h; rfl
@[simp] theorem hvf_startTls (L : Linked) : ∀ (m : Mem) bs, (Mem.startTls L m bs).1.handoffViews = m.handoffViews
  | _, [] => rfl
  | m, (b₀, s) :: bs => by
    unfold Mem.startTls; split
    · next m₁ b h => simp only; rw [hvf_startTls]; exact hvf_allocTls h
    · rw [hvf_startTls]
@[simp] theorem hvf_threadStart (L : Linked) (m : Mem) : (m.threadStart L).1.handoffViews = m.handoffViews := by
  simp [Mem.threadStart]

macro "hv_close" : tactic => `(tactic| first | rfl | (simp_all; done) | omega)

/-! ### The memory relations keep the views -/

theorem hv_reveal {m m' : Mem} {b a} (h : Reveal m b m' a) : m'.handoffViews = m.handoffViews := by
  cases h <;> rfl
theorem hv_revealMore {m m' : Mem} (h : RevealMore m m') : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_expose {m m' : Mem} {b a} (h : Expose m b m' a) : m'.handoffViews = m.handoffViews := by
  cases h; hv_sat; hv_close
theorem hv_share {m m' : Mem} {b a} (h : Share m b m' a) : m'.handoffViews = m.handoffViews := by
  cases h; hv_sat; hv_close
theorem hv_ptrToInt {m m' : Mem} {p v} (h : PtrToInt m p m' v) : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_sameObj {m m' : Mem} {p q bk o₁ o₂} (h : SameObj m p q m' bk o₁ o₂) : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_zeroPick {m m' : Mem} {ok p b} (h : ZeroPick m ok p b m') : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_exposeFrags {m m' : Mem} {bs} (h : ExposeFrags m bs m') : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_revealPtr {m m' : Mem} {p} (h : RevealPtr m p m') : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_revealFrags {m m' : Mem} {bs} (h : RevealFrags m bs m') : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_decode {m m' : Mem} {c bs v} (h : Decode m c bs m' v) : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_load {m m' : Mem} {c al p b off v} (h : Load m c al p b off m' v) : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_loadChar {m m' : Mem} {s al p b off v} (h : LoadChar m s al p b off m' v) : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_pickAt {m m' : Mem} {b off x} (h : PickAt m b off x m') : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_loadV {m m' : Mem} {c al p b off v} (h : LoadV m c al p b off m' v) : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_store {m m' : Mem} {c al p v b off} (h : Store m c al p v b off m') : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_initialise {m m' : Mem} {c al p v b off} (h : Initialise m c al p v b off m') : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_loadAgg {m m' : Mem} {n al p b off bs} (h : LoadAgg m n al p b off m' bs) : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_storeAgg {m m' : Mem} {n al p bs b off} (h : StoreAgg m n al p bs b off m') : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_initAgg {m m' : Mem} {n al p bs b off} (h : InitAgg m n al p bs b off m') : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_exposeStep {m m' : Mem} {roots} (h : ExposeStep roots m m') : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_exposeClosure {m m' : Mem} {roots} (h : ExposeClosure roots m m') : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_readOK {m m' : Mem} {a v} (h : ReadOK m a v m') : m'.handoffViews = m.handoffViews := by
  obtain ⟨_, _, _, _, -, h1, -, h2⟩ := h; hv_sat; hv_close
theorem hv_envOps {A} {m m' : Mem} {ops} (h : EnvOps A m ops m') : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close

theorem hv_aLoad {o} {m m' : Mem} {c al p b off v} (h : Mem.ALoad o m c al p b off m' v) : m'.handoffViews = m.handoffViews :=
  hv_load h
theorem hv_aStore {o} {m m' : Mem} {c al p v b off} (h : Mem.AStore o m c al p v b off m') : m'.handoffViews = m.handoffViews :=
  hv_store h
theorem hv_aRmw {o} {m m₁ m₂ m₃ : Mem} {c al p b off x z} (h : Mem.ARmw o m c al p b off m₁ x m₂ z m₃) :
    m₁.handoffViews = m.handoffViews ∧ m₃.handoffViews = m₂.handoffViews := ⟨hv_load h.1, hv_store h.2⟩
theorem hv_aCasFail {o} {m m' : Mem} {c al p b off v} (h : Mem.ACasFail o m c al p b off m' v) : m'.handoffViews = m.handoffViews :=
  hv_load h
theorem hv_casWriteBack {m m' : Mem} {b off size eb eoff} (h : Mem.CasWriteBack m b off size eb eoff m') :
    m'.handoffViews = m.handoffViews := by
  obtain ⟨_, _, -, -, -, rfl⟩ := h; rfl
theorem hv_bfRead {m m' : Mem} {bf b o v} (h : Mem.BFRead m bf b o m' v) : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_bfWrite {m m' : Mem} {bf b o x} (h : Mem.BFWrite m bf b o x m') : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_vaPtrField {m m' : Mem} {bs q} (h : VaPtrField m bs m' q) : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_vaListGet {m m' : Mem} {p b off gp ovf reg} (h : VaListGet m p b off m' gp ovf reg) : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_conv {T P} {m m' : Mem} {k s d v v'} (h : Conv T P m k s d v m' v') : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_toAbi {T cs es} {m m' : Mem} {t v a} (h : ToAbi T cs es m t v m' a) : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_volAbi {T} {m m' : Mem} {t v a} (h : VolAbi T m t v m' a) : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_toAbiList {T cs es} {m m' : Mem} {vs as} (h : ToAbiList T cs es m vs m' as) : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_ofAbi {T cs es} {m m' : Mem} {t a v} (h : OfAbi T cs es m t a m' v) : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_ofAbiList {T cs es} {m m' : Mem} {ts as vs} (h : OfAbiList T cs es m ts as m' vs) : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close

theorem hv_allocLocals {L : Linked} {a a' : Act} {m m' : Mem} {xs bs} (h : AllocLocals L a m xs a' m' bs) :
    m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_enter {L : Linked} {a a' : Act} {m m' : Mem} {fs k k'} (h : Enter L a m fs k a' m' k') :
    m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_bindParams {L : Linked} {a a' : Act} {m m' : Mem} {ps vs bs} (h : BindParams L a m ps vs a' m' bs) :
    m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_toAbiRet {L : Linked} {cs es} {m m' : Mem} {t v r} (h : ToAbiRet L cs es m t v m' r) :
    m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_ofAbiRet {L : Linked} {cs es} {m m' : Mem} {t r v} (h : OfAbiRet L cs es m t r m' v) :
    m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_asmShare {mem roots} {m m' : Mem} (h : AsmShare mem roots m m') : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_asmOps {A mem rs} {m m' : Mem} {ops} (h : AsmOps A mem rs m ops m') : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_asmArgs {T cs es} {m m' : Mem} {items ins vals rs ds fps ts roots}
    (h : AsmArgs T cs es m items m' ins vals rs ds fps ts roots) : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_asmStores {T} {m m' : Mem} {ds vs} (h : AsmStores T m ds vs m') : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close

theorem hv_atomicRMWNew {T P A op} {m m' : Mem} {x y z} (h : AtomicRMWNew T P A op m x y m' z) :
    m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_atomicSame {m m' : Mem} {x y r} (h : AtomicSame m x y m' r) : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_atomicStep {X r acc r'} {m m' : Mem} (h : AtomicStep X r m acc r' m') : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_red {X r r'} {m m' : Mem} (h : Red X r m r' m') : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_revealPick {T r} {m m' : Mem} (h : RevealPick T r m m') : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_redStar {X e e'} {m m' : Mem} (h : RedStar X e m e' m') : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_volRMW {T P r evs r'} {m m' : Mem} (h : VolRMW T P r m evs r' m') : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_volStep {L : Linked} {r ev r'} {m m' : Mem} (h : VolStep L r m ev r' m') : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_atomicVolStep {L : Linked} {a r ev r'} {m m' : Mem} (h : AtomicVolStep L a r m ev r' m') :
    m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close

/-! ### The alignment invariant -/

/-- The number of contexts in a stack that wait for the environment: its
pending external calls and `asm` blocks. -/
def waitDepth : List Frame → Nat
  | [] => 0
  | .internal .. :: stk => waitDepth stk
  | .pending .. :: stk => waitDepth stk + 1
  | .asm .. :: stk => waitDepth stk + 1

@[simp] theorem waitDepth_nil : waitDepth [] = 0 := rfl
@[simp] theorem waitDepth_internal (e c k a) (stk : List Frame) :
    waitDepth (.internal e c k a :: stk) = waitDepth stk := rfl
@[simp] theorem waitDepth_pending (f args hist rt e c k a) (stk : List Frame) :
    waitDepth (.pending f args hist rt e c k a :: stk) = waitDepth stk + 1 := rfl
@[simp] theorem waitDepth_asm (info ins hist rs ds k a) (stk : List Frame) :
    waitDepth (.asm info ins hist rs ds k a :: stk) = waitDepth stk + 1 := rfl

/-- Recording an event keeps the kinds of the frames. -/
@[simp] theorem waitDepth_recordEv : ∀ (stk : List Frame) (ev : Event), waitDepth (recordEv stk ev) = waitDepth stk
  | [], _ => rfl
  | .internal e c k a :: stk, ev => by simp [recordEv, waitDepth_recordEv stk ev]
  | .pending .. :: _, _ => rfl
  | .asm .. :: _, _ => rfl

/-- Recording a list of events keeps the kinds of the frames. -/
@[simp] theorem waitDepth_foldl_recordEv : ∀ (evs : List Event) (stk : List Frame),
    waitDepth (evs.foldl recordEv stk) = waitDepth stk
  | [], _ => rfl
  | ev :: evs, stk => by simp [List.foldl, waitDepth_foldl_recordEv evs]

/-- **One view per waiting context** (#699): a state's memory has as many
views at the last handoffs (`Mem.handoffViews`) as its stack has
pending external calls and `asm` blocks (`waitDepth`), plus the
top-level caller's. The state inside a `State.emit` is the one judged. A
state with no memory (`wrong`, `envWrong`, `halted`, `trapped`) is
aligned. -/
def HandoffAligned : State → Prop
  | .stmt _ _ _ stk m | .expr _ _ _ _ stk m | .ret _ _ _ stk m | .wait stk m =>
    m.handoffViews.length = waitDepth stk + 1
  | .emit _ s => HandoffAligned s
  | .wrong | .envWrong | .halted | .trapped => True

theorem callStep_handoffAligned {L : Linked} {E : EnvSpec} {log e c k a stk m l s}
    (h : CallStep L E log e c k a stk m l s) (ha : m.handoffViews.length = waitDepth stk + 1) :
    HandoffAligned s := by
  cases h <;> hv_sat <;> simp_all [HandoffAligned]

theorem handoffAligned_step {L : Linked} {E : EnvSpec} {log s l s'} (h : Step L E log s l s')
    (ha : HandoffAligned s) : HandoffAligned s' := by
  cases h
  case call => exact callStep_handoffAligned ‹CallStep _ _ _ _ _ _ _ _ _ _ _› ha
  all_goals hv_sat
  all_goals first
    | (simp_all [HandoffAligned]; done)
    | (simp_all [HandoffAligned]; omega)
    | (split <;> simp_all [HandoffAligned])

/-- Every state of an execution of the open semantics from an aligned one
is aligned. -/
theorem handoffAligned_star {L : Linked} {E : EnvSpec} {c c' : State × List Event} {t : List Event}
    (h : Star (openLTS L E) c t c') (ha : HandoffAligned c.1) : HandoffAligned c'.1 := by
  induction h with
  | refl => exact ha
  | step hs _ ih => obtain ⟨hs, -⟩ := hs; exact ih (handoffAligned_step hs ha)

/-- The initial states of the open semantics are aligned: a startup
memory has one view, the top-level caller's (`InitMem.handoffViews`),
and nothing is pending. -/
theorem handoffAligned_init {L : Linked} {c : State × List Event} (h : openInit L c) : HandoffAligned c.1 := by
  obtain ⟨-, -, m, hm, (⟨-, h1⟩ | ⟨-, h1⟩)⟩ := h <;> rw [h1]
  · simp [HandoffAligned, hm.handoffViews]
  · trivial

/-- **Every state reachable from startup in the open semantics is
aligned**: one view per waiting context. -/
theorem handoffAligned_reachable {L : Linked} {E : EnvSpec} {c₀ c : State × List Event} {t : List Event}
    (h₀ : openInit L c₀) (h : Star (openLTS L E) c₀ t c) : HandoffAligned c.1 :=
  handoffAligned_star h (handoffAligned_init h₀)

/-- In an aligned state the views are never empty. -/
theorem handoffViews_ne_nil {m : Mem} {stk : List Frame} (h : m.handoffViews.length = waitDepth stk + 1) :
    m.handoffViews ≠ [] := by
  intro he; rw [he] at h; simp at h

/-- **The view a contract receives is the innermost recorded** in an
aligned state, not `Mem.lastView`'s fallback. -/
theorem lastView_eq_head {m : Mem} {stk : List Frame} (h : m.handoffViews.length = waitDepth stk + 1) :
    ∃ vs, m.handoffViews = m.lastView :: vs := by
  unfold Mem.lastView
  cases hv : m.handoffViews with
  | nil => exact absurd hv (handoffViews_ne_nil h)
  | cons v vs => exact ⟨vs, rfl⟩

/-! ### The closed semantics -/

theorem hv_argStrs {m m' : Mem} {args bs} (h : ArgStrs m args m' bs) : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_argsMem {m m' : Mem} {args argv} (h : ArgsMem m args m' argv) : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close

/-- The alignment of a state of the closed semantics: before startup,
the top-level caller's view only. -/
def CHandoffAligned : CState → Prop
  | .start m _ => m.handoffViews.length = 1
  | .run s _ => HandoffAligned s

theorem cHandoffAligned_step {L : Linked} {E : EnvSpec} {c l c'} (h : CStep L E c l c') (ha : CHandoffAligned c) :
    CHandoffAligned c' := by
  cases h with
  | boot hA _ _ hB =>
    simp only [CHandoffAligned] at ha ⊢
    simp [HandoffAligned, hv_bindParams hB, hv_argsMem hA, ha]
  | bootParamsUB | bootUB => trivial
  | step hs => exact handoffAligned_step hs ha
  | mainRet hs _ =>
    have := handoffAligned_step hs ha
    simp only [CHandoffAligned, HandoffAligned, exitFrame, waitDepth_pending, waitDepth_nil, hvf_recordRet,
      List.length_cons, List.length_tail] at this ⊢
    omega
  | mainRetUB => trivial

theorem cHandoffAligned_star {L : Linked} {E : EnvSpec} {c c' : CState} {t : List Event}
    (h : Star (closedLTS L E) c t c') (ha : CHandoffAligned c) : CHandoffAligned c' := by
  induction h with
  | refl => exact ha
  | step hs _ ih => exact ih (cHandoffAligned_step hs ha)

/-- **Every state reachable from startup in the closed semantics is
aligned.** -/
theorem cHandoffAligned_reachable {L : Linked} {E : EnvSpec} {c₀ c : CState} {t : List Event}
    (h₀ : closedInit L c₀) (h : Star (closedLTS L E) c₀ t c) : CHandoffAligned c := by
  obtain ⟨-, m, args, hm, -, -, rfl⟩ := h₀
  exact cHandoffAligned_star h (by simp [CHandoffAligned, hm.handoffViews])

end VerifiedCC.Proof.CStep
