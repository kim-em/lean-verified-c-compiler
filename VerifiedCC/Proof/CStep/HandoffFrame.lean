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
# The memory operations keep the views at the last handoffs (#699)

A memory keeps, for each context that waits for the environment, the
shared view taken when control last passed to the environment in it
(`Mem.handoffViews`, innermost first). Among the memory transformations
by which execution continues, only `Mem.pushView`, `Mem.popView` and
`Mem.recordRet` change it: every other memory function and relation of
the semantics keeps it (`Mem.envView`, the projection an `asm`
precondition receives, erases it; it is not a transformation execution
continues with) (`hvf_*` for the functions,
`hv_*` for the relations). The step rules' use of them is
`HandoffAligned.lean`'s.

These lemmas mention no step rule, so a test that needs them (as
`C/SemTestsHandoff.lean`'s inversions do) does not depend on the
alignment proofs, which a mutation of a rule breaks first.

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
    `VerifiedCC.Proof.CStep.hv_revealDead, `VerifiedCC.Proof.CStep.hv_exposeFrags, `VerifiedCC.Proof.CStep.hv_revealPtr,
    `VerifiedCC.Proof.CStep.hv_revealFrags, `VerifiedCC.Proof.CStep.hv_revealShared, `VerifiedCC.Proof.CStep.hv_decode, `VerifiedCC.Proof.CStep.hv_load,
    `VerifiedCC.Proof.CStep.hv_loadChar, `VerifiedCC.Proof.CStep.hv_pickAt, `VerifiedCC.Proof.CStep.hv_loadV,
    `VerifiedCC.Proof.CStep.hv_store, `VerifiedCC.Proof.CStep.hv_initialise, `VerifiedCC.Proof.CStep.hv_loadAgg,
    `VerifiedCC.Proof.CStep.hv_storeAgg, `VerifiedCC.Proof.CStep.hv_initAgg,
    `VerifiedCC.Proof.CStep.hv_exposeStep, `VerifiedCC.Proof.CStep.hv_exposeClosure,
    `VerifiedCC.Proof.CStep.hv_revealMore, `VerifiedCC.Proof.CStep.hv_readOK,
    `VerifiedCC.Proof.CStep.hv_envOps,
    `VerifiedCC.Proof.CStep.hv_aLoad, `VerifiedCC.Proof.CStep.hv_aStore, `VerifiedCC.Proof.CStep.hv_aRmw, `VerifiedCC.Proof.CStep.hv_aCasFail, `VerifiedCC.Proof.CStep.hv_casWriteBack, `VerifiedCC.Proof.CStep.hv_bfRead, `VerifiedCC.Proof.CStep.hv_bfWrite, `VerifiedCC.Proof.CStep.hv_vaPtrField, `VerifiedCC.Proof.CStep.hv_vaListGet, `VerifiedCC.Proof.CStep.hv_vaListGetFp, `VerifiedCC.Proof.CStep.hv_vaOvfNext, `VerifiedCC.Proof.CStep.hv_conv, `VerifiedCC.Proof.CStep.hv_toAbi, `VerifiedCC.Proof.CStep.hv_volAbi, `VerifiedCC.Proof.CStep.hv_toAbiList, `VerifiedCC.Proof.CStep.hv_ofAbi, `VerifiedCC.Proof.CStep.hv_ofAbiList, `VerifiedCC.Proof.CStep.hvf_allocTls,
    `VerifiedCC.Proof.CStep.hv_allocLocals, `VerifiedCC.Proof.CStep.hv_enter, `VerifiedCC.Proof.CStep.hv_inArgs, `VerifiedCC.Proof.CStep.hv_bindParams, `VerifiedCC.Proof.CStep.hv_toAbiRet, `VerifiedCC.Proof.CStep.hv_ofAbiRet, `VerifiedCC.Proof.CStep.hv_extRetVal, `VerifiedCC.Proof.CStep.hv_allocEq, `VerifiedCC.Proof.CStep.hv_asmShare, `VerifiedCC.Proof.CStep.hv_asmOps, `VerifiedCC.Proof.CStep.hv_asmArgs, `VerifiedCC.Proof.CStep.hv_asmStores,
    `VerifiedCC.Proof.CStep.hv_atomicRMWNew, `VerifiedCC.Proof.CStep.hv_atomicSame, `VerifiedCC.Proof.CStep.hv_atomicStep, `VerifiedCC.Proof.CStep.hv_red, `VerifiedCC.Proof.CStep.hv_revealPick, `VerifiedCC.Proof.CStep.hv_redStar, `VerifiedCC.Proof.CStep.hv_volRMW, `VerifiedCC.Proof.CStep.hv_volStep, `VerifiedCC.Proof.CStep.hv_hitEv, `VerifiedCC.Proof.CStep.hv_atomicVolStep,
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
@[simp] theorem hvf_alloc (m : Mem) (size align ty kind owner rl) :
    (m.alloc size align ty kind owner rl).1.handoffViews = m.handoffViews := rfl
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
@[simp] theorem hvf_recordExt (m : Mem) (sym h c) : (m.recordExt sym h c).handoffViews = m.handoffViews := rfl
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
theorem hv_vaOvfNext {m m' : Mem} {b o np} (h : VaOvfNext m b o m' np) : m'.handoffViews = m.handoffViews := by
  cases h with
  | inBlock => rfl
  | past _ _ hr => exact hv_reveal hr
theorem hv_revealDead {m m' : Mem} {p} (h : RevealDead m p m') : m'.handoffViews = m.handoffViews := by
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
theorem hv_revealShared {m m' : Mem} (h : RevealShared m m') : m'.handoffViews = m.handoffViews := by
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
  hv_loadV h
theorem hv_aStore {o} {m m' : Mem} {c al p v b off} (h : Mem.AStore o m c al p v b off m') : m'.handoffViews = m.handoffViews :=
  hv_store h
theorem hv_aRmw {o} {m m₁ m₂ m₃ : Mem} {c al p b off x z} (h : Mem.ARmw o m c al p b off m₁ x m₂ z m₃) :
    m₁.handoffViews = m.handoffViews ∧ m₃.handoffViews = m₂.handoffViews := ⟨hv_loadV h.1, hv_store h.2⟩
theorem hv_aCasFail {o} {m m' : Mem} {c al p b off v} (h : Mem.ACasFail o m c al p b off m' v) : m'.handoffViews = m.handoffViews :=
  hv_loadV h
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
theorem hv_vaListGetFp {m m' : Mem} {p b off fo ovf reg} (h : VaListGetFp m p b off m' fo ovf reg) : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_conv {T P} {m m' : Mem} {k s d v v'} (h : Conv T P m k s d v m' v') : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_toAbi {T cs es} {m m' : Mem} {t v a} (h : ToAbi T cs es m t v m' a) : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_volAbi {T es} {m m' : Mem} {t v a} (h : VolAbi T es m t v m' a) : m'.handoffViews = m.handoffViews := by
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
theorem hv_inArgs {L : Linked} {m m' : Mem} {u d body args vs dest} (h : InArgs L m u d body args m' vs dest) :
    m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_bindParams {L : Linked} {a a' : Act} {m m' : Mem} {ps vs bs} (h : BindParams L a m ps vs a' m' bs) :
    m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_toAbiRet {L : Linked} {cs es} {m m' : Mem} {t v r} (h : ToAbiRet L cs es m t v m' r) :
    m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_ofAbiRet {L : Linked} {cs es} {m m' : Mem} {t r v} (h : OfAbiRet L cs es m t r m' v) :
    m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_allocEq {m m' : Mem} {n al ty kind owner rl b}
    (h : m.alloc n al ty kind owner rl = (m', b)) : m'.handoffViews = m.handoffViews := by
  have := congrArg (fun x => x.1.handoffViews) h
  simp only [hvf_alloc] at this; exact this.symm
theorem hv_extRetVal {L : Linked} {m m' : Mem} {a rt r v} (h : ExtRetVal L m a rt r m' v) :
    m'.handoffViews = m.handoffViews := by
  unfold ExtRetVal at h
  split at h
  · obtain ⟨-, _, _, _, _, _, _, -, -, -, hl, -⟩ := h
    exact hv_loadAgg hl
  · exact hv_ofAbiRet h
theorem hv_asmShare {mem roots} {m m' : Mem} (h : AsmShare mem roots m m') : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_asmOps {A mem rs} {m m' : Mem} {ops} (h : AsmOps A mem rs m ops m') : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_asmArgs {T cs es} {m m' : Mem} {items ins vals rs ds fps ts roots}
    (h : AsmArgs T cs es m items m' ins vals rs ds fps ts roots) : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_asmStores {es : Array LeanCFrontend.Ast.EnumInfo} {T} {m m' : Mem} {ds vs} (h : AsmStores T es m ds vs m') : m'.handoffViews = m.handoffViews := by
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
theorem hv_revealPick {es : Array LeanCFrontend.Ast.EnumInfo} {T r} {m m' : Mem} (h : RevealPick T es r m m') : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_redStar {X e e'} {m m' : Mem} (h : RedStar X e m e' m') : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_volRMW {es : Array LeanCFrontend.Ast.EnumInfo} {T P r evs r'} {m m' : Mem} (h : VolRMW T es P r m evs r' m') : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_volStep {L : Linked} {a : Act} {r ev r'} {m m' : Mem} (h : VolStep L a r m ev r' m') : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_hitEv {L : Linked} {a r acc ev} {m m' : Mem} (h : HitEv L a r acc m ev m') :
    m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close
theorem hv_atomicVolStep {L : Linked} {a r ev r'} {m m' : Mem} (h : AtomicVolStep L a r m ev r' m') :
    m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close

end VerifiedCC.Proof.CStep
