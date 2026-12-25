import Lean.Elab.Tactic
import VerifiedCCSpec.C.Step
import TrackerTheorems.Logic.NoCall

/-!
# The variadic slots stay put without calls (#913)

`Mem.vaSlots` changes only in `Mem.vaInstall`, which only a call to a
variadic definition reaches (`CallStep.internalVa`). Each memory
operation the expression and statement semantics use outside a call
leaves it as it was. The call-in bridge's link monotonicity
(`VerifiedCC.Logic.Link`) reads it to know that each `va_arg` slot names
a unit of the smaller link.
-/

namespace VerifiedCC.Logic.VaSlots

open VerifiedCC.C VerifiedCC.C.Mem

@[simp] theorem update_va (m : Mem) (b blk) : (m.update b blk).vaSlots = m.vaSlots := rfl
@[simp] theorem alloc_va (m : Mem) (n al t k o r) : (m.alloc n al t k o r).1.vaSlots = m.vaSlots := rfl
@[simp] theorem free_va (m : Mem) (b blk) : (m.free b blk).vaSlots = m.vaSlots := rfl
@[simp] theorem link_va (m : Mem) (i j) : (m.link i j).vaSlots = m.vaSlots := rfl
@[simp] theorem bumpAmb_va (m : Mem) : m.bumpAmb.vaSlots = m.vaSlots := rfl
@[simp] theorem observe_va (m : Mem) (p q r) : (m.observe p q r).vaSlots = m.vaSlots := rfl
@[simp] theorem commit_va (m : Mem) (p s) : (m.commit p s).vaSlots = m.vaSlots := by
  unfold Mem.commit; split <;> (try split) <;> rfl
@[simp] theorem commitAdd_va (m : Mem) (p k) : (m.commitAdd p k).vaSlots = m.vaSlots := by
  unfold Mem.commitAdd; split <;> simp
@[simp] theorem freeAll_va : ∀ (m : Mem) (bs : List BlockId), (m.freeAll bs).vaSlots = m.vaSlots
  | _, [] => rfl
  | m, b :: bs => by
    unfold Mem.freeAll
    split <;> simp [freeAll_va]
@[simp] theorem setAt_va (m : Mem) (b off bs) : (m.setAt b off bs).vaSlots = m.vaSlots := by
  unfold Mem.setAt; split <;> rfl
@[simp] theorem setLive_va (m : Mem) (b off x) : (m.setLive b off x).vaSlots = m.vaSlots := rfl
@[simp] theorem asmKill_va (rs) (m : Mem) : (asmKill rs m).vaSlots = m.vaSlots := rfl
@[simp] theorem recordExt_va (m : Mem) (s h c) : (m.recordExt s h c).vaSlots = m.vaSlots := rfl
@[simp] theorem recordRet_va (m : Mem) : m.recordRet.vaSlots = m.vaSlots := rfl

end VerifiedCC.Logic.VaSlots

namespace VerifiedCC.C

open VerifiedCC.Logic.VaSlots Mem

theorem Mem.Reveal.va {m m' : Mem} {b a} (h : Reveal m b m' a) : m'.vaSlots = m.vaSlots := by
  cases h <;> simp
theorem Mem.RevealDead.va {m m' : Mem} {p} (h : RevealDead m p m') : m'.vaSlots = m.vaSlots := by
  cases h <;> simp
theorem Mem.RevealMore.va {m m' : Mem} (h : RevealMore m m') : m'.vaSlots = m.vaSlots := by
  induction h with
  | refl => rfl
  | step h₁ _ ih => rw [ih, h₁.va]
  | dead h₁ _ ih => rw [ih, h₁.va]
theorem Mem.Expose.va {m m' : Mem} {b a} (h : Expose m b m' a) : m'.vaSlots = m.vaSlots := by
  cases h with | mk h₁ _ => simp [h₁.va]
theorem Mem.Share.va {m m' : Mem} {b a} (h : Share m b m' a) : m'.vaSlots = m.vaSlots := by
  cases h with | mk h₁ _ => simp [h₁.va]
theorem Mem.PtrToInt.va {m m' : Mem} {p v} (h : PtrToInt m p m' v) : m'.vaSlots = m.vaSlots := by
  cases h with
  | blk _ _ h₁ => exact h₁.va
  | addr => rfl
  | amb h₁ => exact h₁.va
theorem Mem.SameObj.va {m m' : Mem} {p q bk o₁ o₂} (h : SameObj m p q m' bk o₁ o₂) : m'.vaSlots = m.vaSlots := by
  cases h <;> simp
theorem Mem.ZeroPick.va {m m' : Mem} {ok p b} (h : ZeroPick m ok p b m') : m'.vaSlots = m.vaSlots := by
  cases h <;> simp
theorem Mem.ExposeFrags.va {m m' : Mem} {bs} (h : ExposeFrags m bs m') : m'.vaSlots = m.vaSlots := by
  induction h with
  | nil => rfl
  | fragLive _ h₁ _ ih => rw [ih, h₁.va]
  | fragDead _ h₁ _ ih => rw [ih, h₁.va]
  | _ => simp_all
theorem Mem.RevealPtr.va {m m' : Mem} {p} (h : RevealPtr m p m') : m'.vaSlots = m.vaSlots := by
  cases h with
  | blk h₁ => exact h₁.va
  | addr => rfl
  | amb h₁ => exact h₁.va
theorem Mem.RevealFrags.va {m m' : Mem} {bs} (h : RevealFrags m bs m') : m'.vaSlots = m.vaSlots := by
  induction h with
  | nil => rfl
  | fragLive _ h₁ _ ih => rw [ih, h₁.va]
  | fragDead _ h₁ _ ih => rw [ih, h₁.va]
  | _ => simp_all
theorem Mem.Decode.va {m m' : Mem} {c bs v} (h : Decode m c bs m' v) : m'.vaSlots = m.vaSlots := by
  cases h <;> first
    | rfl
    | simp [RevealFrags.va ‹_›]
    | simp [ExposeFrags.va ‹_›]
theorem Mem.Load.va {m m' : Mem} {c al p b off v} (h : Load m c al p b off m' v) : m'.vaSlots = m.vaSlots := by
  cases h with | mk _ _ h₁ => simp [h₁.va]
theorem Mem.LoadChar.va {m m' : Mem} {s al p b off v} (h : LoadChar m s al p b off m' v) : m'.vaSlots = m.vaSlots := by
  cases h with
  | load h₁ _ => exact h₁.va
  | regLike h₁ _ _ => exact h₁.va
  | undef h₁ _ _ => exact h₁.va
  | pick h₁ _ _ _ => simp [h₁.va]
theorem Mem.PickAt.va {m m' : Mem} {b off xs} (h : PickAt m b off xs m') : m'.vaSlots = m.vaSlots := by
  cases h; simp
theorem Mem.LoadV.va {m m' : Mem} {c al p b off v} (h : LoadV m c al p b off m' v) : m'.vaSlots = m.vaSlots := by
  cases h with
  | char h₁ => exact h₁.va
  | wide _ _ _ hp h₁ => rw [h₁.va, hp.va]
  | other _ h₁ => exact h₁.va
theorem Mem.Store.va {m m' : Mem} {c al p v b off} (h : Store m c al p v b off m') : m'.vaSlots = m.vaSlots := by
  cases h; simp
theorem Mem.Initialise.va {m m' : Mem} {c al p v b off} (h : Initialise m c al p v b off m') :
    m'.vaSlots = m.vaSlots := by
  cases h; simp
theorem Mem.LoadAgg.va {m m' : Mem} {n al p b off bs} (h : LoadAgg m n al p b off m' bs) : m'.vaSlots = m.vaSlots := by
  cases h; simp
theorem Mem.StoreAgg.va {m m' : Mem} {n al p bs b off} (h : StoreAgg m n al p bs b off m') : m'.vaSlots = m.vaSlots := by
  cases h; simp
theorem Mem.InitAgg.va {m m' : Mem} {n al p bs b off} (h : InitAgg m n al p bs b off m') : m'.vaSlots = m.vaSlots := by
  cases h; simp
theorem Mem.ExposeStep.va {roots} {m m' : Mem} (h : ExposeStep roots m m') : m'.vaSlots = m.vaSlots := by
  cases h with | mk _ _ _ h₁ => exact h₁.va
theorem Mem.ExposeClosure.va {roots} {m m' : Mem} (h : ExposeClosure roots m m') : m'.vaSlots = m.vaSlots := by
  induction h with
  | done => rfl
  | step h₁ _ ih => rw [ih, h₁.va]
theorem Mem.RevealShared.va {m m' : Mem} (h : RevealShared m m') : m'.vaSlots = m.vaSlots := by
  induction h with
  | done => rfl
  | step _ h₁ _ ih => rw [ih, h₁.va]
  | live _ _ h₁ _ ih => rw [ih, h₁.va]
theorem VaPtrField.va {m m' : Mem} {bs q} (h : VaPtrField m bs m' q) : m'.vaSlots = m.vaSlots := by
  cases h with
  | dec h₁ => exact h₁.va
  | none => rfl
theorem VaListGet.va {m m' : Mem} {p b off gp ovf reg} (h : VaListGet m p b off m' gp ovf reg) :
    m'.vaSlots = m.vaSlots := by
  cases h with
  | mk _ _ h₁ h₂ h₃ => rw [h₃.va, h₂.va, h₁.va]; simp

theorem VaListGetFp.va {m m' : Mem} {p b off fo ovf reg} (h : VaListGetFp m p b off m' fo ovf reg) :
    m'.vaSlots = m.vaSlots := by
  cases h with
  | mk _ _ h₁ h₂ h₃ => rw [h₃.va, h₂.va, h₁.va]; simp


theorem Conv.va {T P} {m m' : Mem} {k src dst v w} (h : Conv T P m k src dst v m' w) : m'.vaSlots = m.vaSlots := by
  cases h <;> first | rfl | exact Mem.PtrToInt.va ‹_›
theorem Mem.BFRead.va {m m' : Mem} {bf b o v} (h : BFRead m bf b o m' v) : m'.vaSlots = m.vaSlots := by
  cases h with | mk _ h₁ => exact h₁.va
theorem Mem.BFWrite.va {m m' : Mem} {bf b o x} (h : BFWrite m bf b o x m') : m'.vaSlots = m.vaSlots := by
  cases h with | mk _ h₁ _ _ => simp [h₁.va]


theorem Mem.ALoad.va {o m c al p b off m' v} (h : Mem.ALoad o m c al p b off m' v) : m'.vaSlots = m.vaSlots :=
  Mem.LoadV.va h
theorem Mem.AStore.va {o m c al p v b off m'} (h : Mem.AStore o m c al p v b off m') : m'.vaSlots = m.vaSlots :=
  Mem.Store.va h
theorem Mem.ARmw.va₁ {o m c al p b off m₁ x m₂ z m₃} (h : Mem.ARmw o m c al p b off m₁ x m₂ z m₃) :
    m₁.vaSlots = m.vaSlots := Mem.LoadV.va h.1
theorem Mem.ARmw.va₂ {o m c al p b off m₁ x m₂ z m₃} (h : Mem.ARmw o m c al p b off m₁ x m₂ z m₃) :
    m₃.vaSlots = m₂.vaSlots := Mem.Store.va h.2
theorem Mem.ACasFail.va {o m c al p b off m' v} (h : Mem.ACasFail o m c al p b off m' v) :
    m'.vaSlots = m.vaSlots := Mem.LoadV.va h
theorem VaOvfNext.va {m b o m' np} (h : VaOvfNext m b o m' np) : m'.vaSlots = m.vaSlots := by
  cases h with
  | inBlock => rfl
  | past _ _ hr => exact Mem.Reveal.va hr
theorem Mem.CasWriteBack.va {m b off size eb eoff m'} (h : Mem.CasWriteBack m b off size eb eoff m') :
    m'.vaSlots = m.vaSlots := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h; simp

open Lean Elab Tactic Meta in
/-- Add, for each hypothesis that is a memory relation with a `.va`
lemma in the built-in list below (or among the lemmas named in
`va_close [l₁, …]`), its `vaSlots` equation, together with every
`vaSlots` equation already in context, oriented as written; then close
the goal by `simp` with them. Fails unless the goal closes. Equations
are used as rewrite rules, so two equations from a shared predecessor
(`k.vaSlots = m.vaSlots`, `k.vaSlots = n.vaSlots`) are not combined. -/
elab "va_close" " [" extra:ident,* "]" : tactic => withMainContext do
  let lemmas := #[``Mem.Reveal.va, ``Mem.RevealMore.va, ``Mem.Expose.va, ``Mem.Share.va, ``Mem.PtrToInt.va,
    ``Mem.SameObj.va, ``Mem.ZeroPick.va, ``Mem.ExposeFrags.va, ``Mem.RevealPtr.va, ``Mem.RevealFrags.va,
    ``Mem.Decode.va, ``Mem.Load.va, ``Mem.LoadChar.va, ``Mem.PickAt.va, ``Mem.LoadV.va, ``Mem.Store.va,
    ``Mem.Initialise.va, ``Mem.LoadAgg.va, ``Mem.StoreAgg.va, ``Mem.InitAgg.va, ``Mem.ExposeStep.va,
    ``Mem.ExposeClosure.va, ``Mem.RevealShared.va, ``VaPtrField.va, ``VaListGet.va, ``VaListGetFp.va, ``Conv.va, ``Mem.BFRead.va, ``Mem.BFWrite.va,
    ``Mem.ALoad.va, ``Mem.AStore.va, ``Mem.ARmw.va₁, ``Mem.ARmw.va₂, ``Mem.ACasFail.va, ``Mem.CasWriteBack.va, ``VaOvfNext.va]
  let extra : Array Name ← extra.getElems.mapM fun x => realizeGlobalConstNoOverloadWithInfo x
  let lemmas := lemmas ++ extra
  -- Each lemma, keyed by the head of the relation it reads.
  let mut keyed : Array (Name × Name) := #[]
  for l in lemmas do
    let info ← getConstInfo l
    let key ← forallTelescopeReducing info.type fun xs _ => do
      let some x := xs.back? | pure Name.anonymous
      pure ((← inferType x).getAppFn.constName?.getD Name.anonymous)
    keyed := keyed.push (key, l)
  let mut ids : Array Ident := #[]
  let mut i := 0
  for h in (← getLCtx) do
    if h.isImplementationDetail then continue
    let ty ← instantiateMVars h.type
    if ty.isAppOfArity ``Eq 3 then
      if (ty.getArg! 1).isAppOf ``Mem.vaSlots then
        let n := Name.mkSimple s!"hva_{i}"
        i := i + 1
        let e := h.toExpr
        liftMetaTactic1 fun g => do
          let (_, g) ← (← g.assert n (← inferType e) e).intro1P
          pure g
        ids := ids.push (mkIdent n)
        continue
    let some hd := ty.getAppFn.constName? | continue
    for (key, l) in keyed do
      if key != hd then continue
      try
        let e ← instantiateMVars (← mkAppM l #[h.toExpr])
        if e.hasMVar then continue
        let n := Name.mkSimple s!"hva_{i}"
        i := i + 1
        liftMetaTactic1 fun g => do
          let (_, g) ← (← g.assert n (← inferType e) e).intro1P
          pure g
        ids := ids.push (mkIdent n)
      catch _ => pure ()
  withMainContext do
    let args : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ← ids.mapM fun i =>
      `(Lean.Parser.Tactic.simpLemma| $i:term)
    evalTactic (← `(tactic| (simp [$args,*]; done)))

end VerifiedCC.C

namespace VerifiedCC.C

macro "va_close" : tactic => `(tactic| va_close [])

set_option maxHeartbeats 4000000 in
theorem Red.va {X : Ctx} {r : RExpr} {m : Mem} {r' : RExpr} {m' : Mem} (h : Red X r m r' m') :
    m'.vaSlots = m.vaSlots := by
  induction h
  all_goals (try va_close)

theorem RedStar.va {X r m r' m'} (h : RedStar X r m r' m') : m'.vaSlots = m.vaSlots := by
  induction h <;> va_close [Red.va]

theorem ToAbi.va {T cs es m t v m' a} (h : ToAbi T cs es m t v m' a) : m'.vaSlots = m.vaSlots := by
  induction h <;> va_close
theorem VolAbi.va {T es m t v m' a} (h : VolAbi T es m t v m' a) : m'.vaSlots = m.vaSlots := by
  induction h <;> va_close [ToAbi.va]
theorem ToAbiList.va {T cs es m vs m' as} (h : ToAbiList T cs es m vs m' as) : m'.vaSlots = m.vaSlots := by
  induction h <;> va_close [ToAbi.va]
theorem OfAbi.va {T cs es m t a m' v} (h : OfAbi T cs es m t a m' v) : m'.vaSlots = m.vaSlots := by
  induction h <;> va_close
theorem OfAbiList.va {T cs es m ts as m' vs} (h : OfAbiList T cs es m ts as m' vs) : m'.vaSlots = m.vaSlots := by
  induction h <;> va_close [OfAbi.va]
theorem AtomicRMWNew.va {T P A op m x y m' z} (h : AtomicRMWNew T P A op m x y m' z) : m'.vaSlots = m.vaSlots := by
  induction h <;> va_close
theorem AtomicSame.va {m a b m' r} (h : AtomicSame m a b m' r) : m'.vaSlots = m.vaSlots := by
  induction h <;> va_close

set_option maxHeartbeats 4000000 in
theorem AtomicStep.va {X r m acc r' m'} (h : AtomicStep X r m acc r' m') : m'.vaSlots = m.vaSlots := by
  cases h <;> va_close [Red.va, AtomicRMWNew.va, AtomicSame.va]

theorem VolRMW.va {es : Array LeanCFrontend.Ast.EnumInfo} {T P r m evs r' m'} (h : VolRMW T es P r m evs r' m') : m'.vaSlots = m.vaSlots := by
  cases h <;> va_close [VolAbi.va]
theorem AllocLocals.va {L a m xs a' m' bs} (h : AllocLocals L a m xs a' m' bs) : m'.vaSlots = m.vaSlots := by
  induction h <;> va_close
theorem Enter.va {L a m fs k a' m' k'} (h : Enter L a m fs k a' m' k') : m'.vaSlots = m.vaSlots := by
  induction h <;> va_close [AllocLocals.va]
theorem BindParams.va {L a m ps vs a' m' bs} (h : BindParams L a m ps vs a' m' bs) : m'.vaSlots = m.vaSlots := by
  induction h <;> va_close
theorem ToAbiRet.va {L cs es m t v m' a} (h : ToAbiRet L cs es m t v m' a) : m'.vaSlots = m.vaSlots := by
  cases h <;> va_close [ToAbi.va]
theorem OfAbiRet.va {L cs es m t a m' v} (h : OfAbiRet L cs es m t a m' v) : m'.vaSlots = m.vaSlots := by
  cases h <;> va_close [OfAbi.va]
theorem VolStep.va {L a r m ev r' m'} (h : VolStep L a r m ev r' m') : m'.vaSlots = m.vaSlots := by
  cases h <;> va_close [VolAbi.va]
theorem HitEv.va {L a r acc m ev m'} (h : HitEv L a r acc m ev m') : m'.vaSlots = m.vaSlots := by
  cases h <;> va_close [VolAbi.va]
theorem AtomicVolStep.va {L a r m ev r' m'} (h : AtomicVolStep L a r m ev r' m') : m'.vaSlots = m.vaSlots := by
  cases h <;> va_close [VolAbi.va, AtomicStep.va, HitEv.va]

end VerifiedCC.C

namespace VerifiedCC.Logic.VaSlots

open VerifiedCC.C VerifiedCC.Logic.NoCall

/-- The memory of a state that has one (an `emit`'s, its state's). -/
def memOf : State → Option Mem
  | .stmt _ _ _ _ m | .expr _ _ _ _ _ m | .ret _ _ _ _ m | .wait _ m => some m
  | .emit _ s => memOf s
  | _ => none

set_option maxHeartbeats 8000000 in
/-- **A silent step of a state without calls keeps the variadic slots.** -/
theorem step_va {L : Linked} {E : EnvSpec} {log : List Event} {s s' : State} (h : Step L E log s none s')
    (hs : stNC s = true) {m m' : Mem} (h₁ : memOf s = some m) (h₂ : memOf s' = some m') :
    m'.vaSlots = m.vaSlots := by
  cases h
  case call =>
    exfalso
    obtain ⟨_, _, _, _, _, _, _, _, hp⟩ := callStep_plug ‹CallStep _ _ _ _ _ _ _ _ _ _ _›
    simp only [stNC, Bool.and_eq_true] at hs
    exact not_plug_call hs.1.1.1.1 hp
  all_goals (simp only [memOf, Option.some.injEq, reduceCtorEq] at h₁ h₂)
  all_goals (try subst h₁)
  all_goals (try subst h₂)
  all_goals (try va_close [Red.va, AtomicStep.va, VolRMW.va, AllocLocals.va, Enter.va, ToAbiRet.va, OfAbiRet.va,
    VolStep.va, AtomicVolStep.va])
  case emitNil => rw [h₁] at h₂; cases h₂; rfl
  all_goals (split at h₂ <;> simp only [memOf, Option.some.injEq] at h₂ <;> subst h₂ <;> rfl)

end VerifiedCC.Logic.VaSlots
