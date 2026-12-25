/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Forms

/-!
# The comma operator

`A, B` (C11 6.5.17p2): `A` is evaluated as a void expression, a sequence
point follows, then `B` is evaluated and its value is the result. In the
model, `Red.commaL` waits for `A` to be done, so any store `A` left
pending is made first (a pending store is not lifted out of the comma's
first operand, `liftThrough`); `B` then runs under `.seqd`, out of which a
pending store of `B` may be lifted (`Red.pendLiftSeqd`), and `Red.valR`
gives `B`'s value, with the mark of a temporary for a type with an array
part (`TmpFp`).

`commaForms`: from the `Forms` of `A` and of `B`, `B`'s starting at the
memory where `A` is done (`hAB`), the `Forms` of `A, B` (`CmF`), when the
done forms of each are values and a pending store of `B`'s is over a value
(the forms of `p += n`, `++i`, `x = e` are such). `CmF.done_inv`: the done
forms of `A, B` are `B`'s values.
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

section
variable {L : Linked} {a : Act}

/-- The steps of a pending store at the root are its firing, which does
not look at the expression under it. -/
theorem red_pend_swap {X : Ctx} {st : PendStore} {e r : RExpr} {M M' : Mem} (h : Red X (.pend st e) M r M')
    (e' : RExpr) : r = e ∧ Red X (.pend st e') M e' M' := by
  cases h with
  | pendFire hb ha => exact ⟨rfl, .pendFire hb ha⟩

/-- A pending store at the root is inert whatever the expression under it. -/
theorem Inert.pend_swap {M : Mem} {st : PendStore} {e : RExpr} (h : Inert L a M (.pend st e)) (e' : RExpr) :
    Inert L a M (.pend st e') := by
  have hex : ∀ m₁, (∃ r' m', Red ⟨L, a⟩ (.pend st e) m₁ r' m') → ∃ r' m', Red ⟨L, a⟩ (.pend st e') m₁ r' m' :=
    fun _ ⟨_, _, hr⟩ => ⟨_, _, (red_pend_swap hr e').2⟩
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ h; cases h
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intros; simp_all
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm hs hn =>
        exact h.notUB (.placed hrm trivial fun hr => hn (hex _ hr))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hex _ (h.slice trivial) }

/-- **The comma node over its first operand is inert**: it steps only
when the operand is done (`Red.commaL`). -/
theorem inert_commaOp {M : Mem} {A B : Ast.Expr} {ty : QualType} {k : RExpr} :
    Inert L a M (.op (.comma A B) ty [k]) := by
  have hex : ∀ m₁, k.done.isSome → ∃ r' m', Red ⟨L, a⟩ (.op (.comma A B) ty [k]) m₁ r' m' := by
    intro m₁ hd
    obtain ⟨fp, hfp⟩ := Option.isSome_iff_exists.mp hd
    exact ⟨_, _, .commaL hfp⟩
  have hsl : RedInSlice L.target (L.enums a.unit) (.op (.comma A B) ty [k]) → k.done.isSome :=
    fun hs => hs.1 _ (by simp)
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu
      all_goals first
        | exact ‹¬ ∃ _ _, _› (hex _ (hsl ‹_›))
        | (cases ‹BFRedex _ _ _›; done)
        | simp_all [RedReadsPick, readTarget, accessed, NullptrRedex, vaAccessed, compoundLhs, bfAccessed]
    slice := fun hs => hex _ (hsl hs) }

/-- **The comma's second operand under its sequence point is inert** when
it is not done or is a value (`Red.valR`). -/
theorem inert_commaSeqd {M : Mem} {A B : Ast.Expr} {ty : QualType} {fp : Footprint} {k : RExpr}
    (hk : k.done.isSome → ∃ v fp', k = .val v fp') : Inert L a M (.seqd (.comma A B) ty fp k) := by
  have hex : ∀ m₁, k.done.isSome → ∃ r' m', Red ⟨L, a⟩ (.seqd (.comma A B) ty fp k) m₁ r' m' := by
    intro m₁ hd
    obtain ⟨v, fp', rfl⟩ := hk hd
    by_cases harr : ArrIn (L.comps a.unit) ty.ty
    · exact ⟨_, _, .valR (.inr ⟨_, _, rfl⟩) (g := [tmpMark]) (.inl ⟨harr, rfl⟩)⟩
    · exact ⟨_, _, .valR (.inr ⟨_, _, rfl⟩) (g := []) (.inr ⟨harr, rfl⟩)⟩
  have hsl : RedInSlice L.target (L.enums a.unit) (.seqd (.comma A B) ty fp k) → k.done.isSome := id
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intros; simp_all
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu
      all_goals first
        | exact ‹¬ ∃ _ _, _› (hex _ (hsl ‹_›))
        | (cases ‹BFRedex _ _ _›; done)
        | simp_all [RedReadsPick, readTarget, accessed, NullptrRedex, vaAccessed, compoundLhs, bfAccessed]
    slice := fun hs => hex _ (hsl hs) }

end

/-- The forms of the evaluation of `A, B`, over the forms `FA` of `A` and
`FB` of `B`. -/
inductive CmF (A B : Ast.Expr) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (FA FB : RExpr → Mem → Prop) :
    RExpr → Mem → Prop
  | src {M} : FA (.src A) M → CmF A B ty cat loc FA FB (.src (.mk (.comma A B) ty cat loc)) M
  | left {kA M} : FA kA M → CmF A B ty cat loc FA FB (.op (.comma A B) ty [kA]) M
  | right {fp kB M} : FB kB M → CmF A B ty cat loc FA FB (.seqd (.comma A B) ty fp kB) M
  | lift {fp st v fp' M} : FB (.pend st (.val v fp')) M →
      CmF A B ty cat loc FA FB (.pend st (.seqd (.comma A B) ty fp (.val v fp'))) M
  | pval {fp st v fp' g M} : FB (.pend st (.val v fp')) M →
      CmF A B ty cat loc FA FB (.pend st (.val v (fp ++ fp' ++ g))) M
  | done {fp v fp' g M} : FB (.val v fp') M → CmF A B ty cat loc FA FB (.val v (fp ++ fp' ++ g)) M

/-- The work left. -/
def cmW (μA μB : RExpr → Nat) (A B : Ast.Expr) : RExpr → Nat
  | .src _ => μA (.src A) + μB (.src B) + 6
  | .op _ _ [kA] => μA kA + μB (.src B) + 5
  | .seqd _ _ _ kB => if kB.done.isSome then 1 else μB kB + 4
  | .pend _ (.seqd ..) => 2
  | .pend _ _ => 1
  | _ => 0

section
variable {L : Linked} {a : Act} {A B : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
  {FA FB : RExpr → Mem → Prop} {μA μB : RExpr → Nat}

/-- **The forms of `A, B`** (module documentation). -/
theorem commaForms (hA : Forms L a FA μA) (hB : Forms L a FB μB)
    (hAd : ∀ {r M}, FA r M → r.done.isSome → ∃ v fp, r = .val v fp)
    (hAB : ∀ {r M}, FA r M → r.done.isSome → FB (.src B) M)
    (hBd : ∀ {r M}, FB r M → r.done.isSome → ∃ v fp, r = .val v fp)
    (hBp : ∀ {st e M}, FB (.pend st e) M → ∃ v fp, e = .val v fp) :
    Forms L a (CmF A B ty cat loc FA FB) (cmW μA μB A B) where
  nc := by
    intro e M h hd
    rintro ⟨n', ty', kids, r', e', hp, hc⟩
    cases h with
    | src => cases hp
    | @left kA _ hF =>
      rcases plug_single hp with ⟨he, -⟩ | ⟨kA', hp', -⟩
      · cases he
        obtain ⟨i, j, ki, kj, hij, hi, hj, -⟩ := hc.of_unseq
        match i, j, hi, hj with
        | 0, 0, _, _ => exact hij rfl
      · cases hdA : kA.done with
        | none => exact hA.nc hF hdA ⟨n', ty', kids, _, _, hp', hc⟩
        | some _ =>
          obtain ⟨v, fp, rfl⟩ := hAd hF (by simp [hdA])
          cases (plug_val hp').1
    | @right fp kB _ hF =>
      cases hp with
      | seqd hp' =>
        cases hdB : kB.done with
        | none => exact hB.nc hF hdB ⟨n', ty', kids, _, _, hp', hc⟩
        | some _ =>
          obtain ⟨v, fp, rfl⟩ := hBd hF (by simp [hdB])
          cases (plug_val hp').1
    | lift => cases hp with | pend hp' => cases hp' with | seqd hp'' => cases (plug_val hp'').1
    | pval => cases hp with | pend hp' => cases (plug_val hp').1
    | done => simp [RExpr.done] at hd
  inert := by
    intro e M h hd r₀ x r' hp
    cases h with
    | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
    | @left kA _ hF =>
      rcases plug_single hp with ⟨rfl, -⟩ | ⟨kA', hp', -⟩
      · exact inert_commaOp
      · cases hdA : kA.done with
        | none => exact hA.inert hF hdA hp'
        | some _ =>
          obtain ⟨v, fp, rfl⟩ := hAd hF (by simp [hdA])
          obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    | @right fp kB _ hF =>
      cases hp with
      | here => exact inert_commaSeqd (hBd hF)
      | seqd hp' =>
        cases hdB : kB.done with
        | none => exact hB.inert hF hdB hp'
        | some _ =>
          obtain ⟨v, fp, rfl⟩ := hBd hF (by simp [hdB])
          obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    | lift hF =>
      cases hp with
      | here => exact (hB.inert hF rfl (Plug.here (r' := .val .void []))).pend_swap _
      | pend hp' =>
        cases hp' with
        | here => exact inert_commaSeqd (fun _ => ⟨_, _, rfl⟩)
        | seqd hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; exact inert_val
    | pval hF =>
      cases hp with
      | here => exact (hB.inert hF rfl (Plug.here (r' := .val .void []))).pend_swap _
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    | done => simp [RExpr.done] at hd
  inertRet := by
    intro e M h hd r₀ x r' hp
    cases h with
    | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
    | @left kA _ hF =>
      rcases plugRet_single hp with rfl | ⟨kA', hp'⟩
      · exact inert_commaOp
      · cases hdA : kA.done with
        | none => exact hA.inertRet hF hdA hp'
        | some _ =>
          obtain ⟨v, fp, rfl⟩ := hAd hF (by simp [hdA])
          obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    | @right fp kB _ hF =>
      cases hp with
      | here => exact inert_commaSeqd (hBd hF)
      | seqd hp' =>
        cases hdB : kB.done with
        | none => exact hB.inertRet hF hdB hp'
        | some _ =>
          obtain ⟨v, fp, rfl⟩ := hBd hF (by simp [hdB])
          obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    | lift hF =>
      cases hp with
      | here => exact (hB.inert hF rfl (Plug.here (r' := .val .void []))).pend_swap _
      | pend hp' =>
        cases hp' with
        | here => exact inert_commaSeqd (fun _ => ⟨_, _, rfl⟩)
        | seqd hp'' => obtain ⟨rfl, -⟩ := plugRet_val hp''; exact inert_val
    | pval hF =>
      cases hp with
      | here => exact (hB.inert hF rfl (Plug.here (r' := .val .void []))).pend_swap _
      | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    | done => simp [RExpr.done] at hd
  step := by
    intro e M h hd r₀ x r' M' hp hred
    cases h with
    | src hF =>
      obtain ⟨rfl, rfl⟩ := plug_src hp
      cases hred with
      | unfold hk =>
        simp [kidsOf] at hk; subst hk
        exact ⟨.left hF, by simp [cmW]⟩
      | vmUnfold hk => simp [vmKids] at hk
    | @left kA _ hF =>
      rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩
      · cases hred with
        | commaL hk =>
          have hB0 := hAB hF (by simp [hk])
          exact ⟨.right hB0, by simp [cmW, RExpr.done]; omega⟩
        | pendLift hl => simp [liftThrough] at hl
        | _ => simp_all [compoundLhs, vmStride, storeLhs]
      · cases hdA : kA.done with
        | none =>
          obtain ⟨hF', hlt⟩ := hA.step hF hdA hp' hred
          exact ⟨.left hF', by simp [cmW]; omega⟩
        | some _ =>
          obtain ⟨v, fp, rfl⟩ := hAd hF (by simp [hdA])
          obtain ⟨rfl, rfl⟩ := plug_val hp'; cases hred
    | @right fp kB _ hF =>
      cases hp with
      | here =>
        cases hred with
        | logR hn => rcases hn with ⟨_, _, hn⟩ | ⟨_, _, hn⟩ <;> cases hn
        | valR _ hg => exact ⟨.done hF, by simp [cmW, RExpr.done]⟩
        | pendLiftSeqd _ =>
          obtain ⟨v, fp', rfl⟩ := hBp hF
          exact ⟨.lift hF, by simp [cmW, RExpr.done]⟩
        | _ => simp_all
      | seqd hp' =>
        cases hdB : kB.done with
        | none =>
          obtain ⟨hF', hlt⟩ := hB.step hF hdB hp' hred
          refine ⟨.right hF', ?_⟩
          simp only [cmW, hdB]
          split <;> simp <;> omega
        | some _ =>
          obtain ⟨v, fp, rfl⟩ := hBd hF (by simp [hdB])
          obtain ⟨rfl, rfl⟩ := plug_val hp'; cases hred
    | lift hF =>
      cases hp with
      | here =>
        obtain ⟨rfl, hr'⟩ := red_pend_swap hred (.val _ _)
        exact ⟨.right (hB.step hF rfl .here hr').1, by simp [cmW, RExpr.done]⟩
      | pend hp' =>
        cases hp' with
        | here =>
          cases hred with
          | logR hn => rcases hn with ⟨_, _, hn⟩ | ⟨_, _, hn⟩ <;> cases hn
          | valR _ hg => exact ⟨.pval hF, by simp [cmW]⟩
          | _ => simp_all
        | seqd hp'' => obtain ⟨rfl, rfl⟩ := plug_val hp''; cases hred
    | pval hF =>
      cases hp with
      | here =>
        obtain ⟨rfl, hr'⟩ := red_pend_swap hred (.val _ _)
        exact ⟨.done (hB.step hF rfl .here hr').1, by simp [cmW]⟩
      | pend hp' => obtain ⟨rfl, rfl⟩ := plug_val hp'; cases hred
    | done => simp [RExpr.done] at hd
  ex := by
    intro e M h hd
    cases h with
    | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
    | @left kA _ hF =>
      cases hdA : kA.done with
      | none =>
        obtain ⟨r₀, x, r', M', hp, hred, hb⟩ := hA.ex hF hdA
        exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
      | some fp => exact ⟨_, _, _, _, .here, .commaL hdA, rfl⟩
    | @right fp kB _ hF =>
      cases hdB : kB.done with
      | none =>
        obtain ⟨r₀, x, r', M', hp, hred, hb⟩ := hB.ex hF hdB
        exact ⟨_, _, _, _, .seqd hp, hred, hb⟩
      | some _ =>
        obtain ⟨_, _, hred⟩ := (inert_commaSeqd (L := L) (a := a) (M := M) (A := A) (B := B) (ty := ty) (fp := fp)
          (hBd hF)).slice (show kB.done.isSome by simp [hdB])
        exact ⟨_, _, _, _, .here, hred, rfl⟩
    | lift hF =>
      obtain ⟨r₀, x, r', M', hp, hred, hb⟩ := hB.ex hF rfl
      cases hp with
      | here => exact ⟨_, _, _, _, .here, (red_pend_swap hred _).2, rfl⟩
      | pend hp' => obtain ⟨rfl, rfl⟩ := plug_val hp'; cases hred
    | pval hF =>
      obtain ⟨r₀, x, r', M', hp, hred, hb⟩ := hB.ex hF rfl
      cases hp with
      | here => exact ⟨_, _, _, _, .here, (red_pend_swap hred _).2, rfl⟩
      | pend hp' => obtain ⟨rfl, rfl⟩ := plug_val hp'; cases hred
    | done => simp [RExpr.done] at hd

/-- The done forms of `A, B`: a value of `B`'s done form. -/
theorem CmF.done_inv {e : RExpr} {M : Mem} (h : CmF A B ty cat loc FA FB e M) (hd : e.done.isSome) :
    ∃ v fp fp' g, e = .val v (fp ++ fp' ++ g) ∧ FB (.val v fp') M := by
  cases h with
  | done hF => exact ⟨_, _, _, _, rfl, hF⟩
  | _ => simp [RExpr.done] at hd

end

end VerifiedCC.Logic
