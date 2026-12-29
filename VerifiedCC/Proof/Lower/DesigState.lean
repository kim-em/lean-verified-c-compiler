/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.DesigRed
import VerifiedCC.Proof.Progress.Inv

/-!
# D2 along every C step

`StateDesig` (the full expression being evaluated and the suspended ones
of the call stack keep `DesigOK`) holds along every C step
(`stateDesig_step`): a redex step by `desig_red` in its context; a call
replaces its node by a hole and a return fills the hole, at a position
with no root; a volatile, atomic or read-modify-write access gives a
value. No typing is used (c-2a-ii settled item 20); the progress
invariant gives only the forms of a statement expression's enclosing
expression (`SEHole`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {L : C.Linked} {a : C.Act}
variable {bf : Bool}

theorem not_rootAt_hole {lv b fp} : ¬ RootAt L a lv b (.hole fp) := fun h => h

/-- A node with no root variable (a call, a builtin, an atomic, a
compound assignment, ...): no operand is at a root through it. -/
theorem not_rootAt_op {lv b n ty kids} (hl : ∀ ty c l, rootL ⟨n, ty, c, l⟩ = none)
    (hp : ∀ ty c l, rootP ⟨n, ty, c, l⟩ = none) : ¬ RootAt L a lv b (.op n ty kids) := by
  rintro ⟨c, l, r, hr, -⟩; cases lv <;> simp [hl, hp] at hr

/-- A redex replaced by one it does not root, at a position with no root. -/
theorem desig_unrooted {r r'} (hr : ∀ lv b, ¬ RootAt L a lv b r) (hd' : DesigOK L a r') :
    DesigOK L a r → DesigOK L a r' ∧ ∀ lv b, RootAt L a lv b r → RootAt L a lv b r' :=
  fun _ => ⟨hd', fun lv b h => absurd h (hr lv b)⟩

theorem desig_volStep {r m ev r' m'} (h : VolStep L a r m ev r' m') (hd : DesigOK L a r) :
    DesigOK L a r' ∧ ∀ lv b, RootAt L a lv b r → RootAt L a lv b r' := by
  cases h with
  | load =>
    refine ⟨trivial, fun lv b hb => ?_⟩
    obtain ⟨c, l, r, hr, hv⟩ := hb
    have hk := hd.kid (i := 0) rfl rfl rfl
    cases lv <;> simp only [rootL, rootP, Bool.false_eq_true, ↓reduceIte] at hr
    · split at hr
      · exact absurd (hk false b ⟨r, by simpa using hr, hv⟩) not_rootAt_loc
      · cases hr
    · cases hr
  | store => exact desig_unrooted (fun _ _ => not_rootAt_op (by simp [rootL]) (by simp [rootP])) trivial hd

theorem desig_atomicStep {r m acc r' m'} (h : AtomicStep ⟨L, a⟩ r m acc r' m') (hd : DesigOK L a r) :
    DesigOK L a r' ∧ ∀ lv b, RootAt L a lv b r → RootAt L a lv b r' := by
  cases h <;> exact desig_unrooted (fun _ _ => not_rootAt_op (by simp [rootL]) (by simp [rootP]))
    (by first | trivial | (split <;> trivial)) hd

theorem desig_atomicVolStep {r m ev r' m'} (h : AtomicVolStep L a r m ev r' m') (hd : DesigOK L a r) :
    DesigOK L a r' ∧ ∀ lv b, RootAt L a lv b r → RootAt L a lv b r' := by
  cases h <;> exact desig_atomicStep ‹_› hd

theorem desig_volRMW {T es P r m evs r' m'} (h : VolRMW T es P r m evs r' m') (hd : DesigOK L a r) :
    DesigOK L a r' ∧ ∀ lv b, RootAt L a lv b r → RootAt L a lv b r' := by
  cases h <;> exact desig_unrooted (fun _ _ => not_rootAt_op (by simp [rootL]) (by simp [rootP]))
    (by first | trivial | (split <;> trivial)) hd

theorem frameDesig_recordEv {stk : List C.Frame} (h : ∀ f ∈ stk, FrameDesig L f) (ev) :
    ∀ f ∈ recordEv stk ev, FrameDesig L f := by
  induction stk with
  | nil => simp [recordEv]
  | cons f stk ih =>
    rcases f with ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
      simp only [recordEv, List.mem_cons, forall_eq_or_imp] at h ⊢
    · exact ⟨h.1, ih h.2⟩
    · exact ⟨h.1, h.2⟩
    · exact ⟨trivial, h.2⟩

theorem frameDesig_foldl {stk : List C.Frame} (h : ∀ f ∈ stk, FrameDesig L f) (evs : List C.Event) :
    ∀ f ∈ evs.foldl recordEv stk, FrameDesig L f := by
  induction evs generalizing stk with
  | nil => exact h
  | cons ev evs ih => exact ih (frameDesig_recordEv h ev)

/-- The enclosing expression of a statement expression at statement
position, filled with `void`, keeps `DesigOK`. -/
theorem desig_seHole {e e'} (h : Progress.SEHole e) (hp : Plug e (.hole []) (.val .void []) e') : DesigOK L a e' := by
  cases h with
  | bare => cases hp; trivial
  | conv =>
    cases hp with
    | kid hi hk =>
      rename_i i k k'
      rcases i with _ | i
      · cases hi; cases hk with
        | here =>
          refine ⟨fun es hes j e k hj hk' => ?_, ⟨trivial, trivial⟩⟩
          rcases j with _ | j
          · cases hk'; exact fun _ _ _ => trivial
          · simp at hk'
      · simp at hi
  | comma =>
    cases hp with
    | seqd hk => cases hk; trivial

theorem not_rootAt_call {lv b fn args fty gen ty kids} : ¬ RootAt L a lv b (.op (.call fn args fty gen) ty kids) :=
  not_rootAt_op (by simp [rootL]) (by simp [rootP])

/-- **No statement expression gives a value in the slice**: the progress
invariant excludes an expression state evaluating one's value
(`Progress.GoodCAt` of `.stmtVal` is `False`), so the enclosing
expression a statement expression's continuation holds is filled only
with `void` (`Step.stmtExprVoid`), and `StateDesig` need not track it
(c-2a-ii settled item 23). Admitting statement expressions with a value
breaks this lemma, and with it `stateDesig_step`. -/
theorem stmtVal_excluded {am mem : Bool} {fl vo : Bool} {e k a stk m} : ¬ Progress.SInvAt ⟨fl, vo, false, am, mem⟩ L (.expr e .stmtVal k a stk m) bf := by
  simp [Progress.SInvAt, Progress.GoodCAt, Progress.RetMemAt]

/-! ### `DesigOK` reads an activation's locals and unit only

So it holds in an activation with the same ones, such as the caller's
with its pending result temporary set or cleared (`Act.outDest`,
`CallStep.externalMem`, `Step.extRet`). -/

theorem varBlock_congr {a a' : C.Act} (hl : a'.locals = a.locals) (hu : a'.unit = a.unit) :
    varBlock L a' = varBlock L a := by
  funext r; rcases r with x | ⟨s, _ | _⟩ <;> simp [varBlock, hl, hu]

theorem rootAt_congr {a a' : C.Act} (h : varBlock L a' = varBlock L a) {lv : Bool} :
    ∀ {b : Option C.BlockId} (r : C.RExpr), RootAt L a' lv b r ↔ RootAt L a lv b r
  | _, .pend _ e => by simp only [RootAt]; exact rootAt_congr h e
  | _, .src e => by simp only [RootAt, RootOf, h]
  | _, .loc p _ => by rcases p with ⟨_, _⟩ | _ | _ <;> simp [RootAt]
  | _, .val v _ => by rcases v with _ | _ | ⟨⟨_, _⟩ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp [RootAt]
  | _, .op .. => by simp only [RootAt, RootOf, h]
  | _, .seqd _ _ _ rest => by simp only [RootAt, RootOf, h, rootAt_congr h rest]
  | _, .hole _ => by simp [RootAt]

mutual
theorem desigOK_congr {a a' : C.Act} (h : varBlock L a' = varBlock L a) :
    ∀ (r : C.RExpr), DesigOK L a' r ↔ DesigOK L a r
  | .op n ty kids => by
    simp only [DesigOK]
    exact and_congr (by simp only [KidOK, RootOf, h, rootAt_congr h]) (desigOKs_congr h kids)
  | .seqd _ _ _ rest => by simp only [DesigOK]; exact desigOK_congr h rest
  | .pend _ e => by simp only [DesigOK]; exact desigOK_congr h e
  | .src _ | .val .. | .loc .. | .hole _ => by simp [DesigOK]
theorem desigOKs_congr {a a' : C.Act} (h : varBlock L a' = varBlock L a) :
    ∀ (ks : List C.RExpr), DesigOK.DesigOKs L a' ks ↔ DesigOK.DesigOKs L a ks
  | [] => by simp [DesigOK.DesigOKs]
  | k :: ks => by simp only [DesigOK.DesigOKs]; exact and_congr (desigOK_congr h k) (desigOKs_congr h ks)
end

theorem DesigOK.withOutDest {r : C.RExpr} (x : Option C.Ptr) (h : DesigOK L a r) :
    DesigOK L { a with outDest := x } r :=
  (desigOK_congr (a := a) (a' := { a with outDest := x }) (varBlock_congr rfl rfl) r).2 h

/-- A call suspends its caller with a hole at the call's position, which
has no root. -/
theorem desig_call {E log e c k stk m l s} (h : CallStep L E log e c k a stk m l s) (hd : DesigOK L a e)
    (hf : ∀ f ∈ stk, FrameDesig L f) : StateDesig L s := by
  cases h with
  | placeRefused | placeMemRefused => simp [StateDesig]
  | externalMem hp =>
    simp only [StateDesig, FrameDesig, List.mem_cons, forall_eq_or_imp]
    refine ⟨DesigOK.withOutDest _
      (desig_plug hp (desig_unrooted (fun _ _ => not_rootAt_call) ?_) hd).1, hf⟩
    trivial
  | _ =>
    (simp only [StateDesig, FrameDesig, List.mem_cons, forall_eq_or_imp]
     refine ⟨(desig_plug ‹Plug _ _ _ _› (desig_unrooted (fun _ _ => not_rootAt_call) ?_) hd).1, hf⟩
     trivial)

/-- **`StateDesig` along every C step.** -/
theorem stateDesig_step {am mem : Bool} {fl vo : Bool} {E log s l s'} (h : C.Step L E log s l s') (hs : StateDesig L s)
    (hinv : Progress.SInvAt ⟨fl, vo, false, am, mem⟩ L s bf) : StateDesig L s' := by
  cases h
  case exprStep =>
    rename_i hp hr; simp only [StateDesig] at hs ⊢
    exact ⟨(desig_plugRed hp (desig_red hr) hs.1).1, hs.2⟩
  case alloca =>
    simp only [StateDesig] at hs ⊢
    refine ⟨(desig_plugRet ‹PlugRet _ _ _ _› (desig_unrooted (fun _ _ => not_rootAt_op ?_ ?_) ?_) hs.1).1, hs.2⟩
    · simp [rootL]
    · simp [rootP]
    · trivial
  case call =>
    simp only [StateDesig] at hs
    exact desig_call ‹CallStep _ _ _ _ _ _ _ _ _ _ _› hs.1 hs.2
  case vol =>
    simp only [StateDesig] at hs ⊢
    exact ⟨(desig_plug ‹Plug _ _ _ _› (desig_volStep ‹VolStep _ _ _ _ _ _ _›) hs.1).1, frameDesig_recordEv hs.2 _⟩
  case atomic =>
    simp only [StateDesig] at hs ⊢
    exact ⟨(desig_plugRet ‹PlugRet _ _ _ _› (desig_atomicStep ‹AtomicStep _ _ _ _ _ _›) hs.1).1, hs.2⟩
  case atomicVol =>
    simp only [StateDesig] at hs ⊢
    exact ⟨(desig_plugRet ‹PlugRet _ _ _ _› (desig_atomicVolStep ‹AtomicVolStep _ _ _ _ _ _ _›) hs.1).1,
      frameDesig_recordEv hs.2 _⟩
  case volRMW =>
    simp only [StateDesig] at hs ⊢
    exact ⟨(desig_plug (Plug2.plug ‹Plug2 _ _ _ _ _ _›) (desig_volRMW ‹VolRMW _ _ _ _ _ _ _ _›) hs.1).1,
      frameDesig_foldl hs.2 _⟩
  case retInternal | retInternalMem | retInternalMemMissing =>
    simp only [StateDesig, FrameDesig, List.mem_cons, forall_eq_or_imp] at hs ⊢
    refine ⟨(desig_plugRet ‹PlugRet _ _ _ _› (desig_unrooted (fun _ _ => not_rootAt_hole) ?_) hs.1).1, hs.2⟩
    trivial
  case extRet =>
    simp only [StateDesig, FrameDesig, List.mem_cons, forall_eq_or_imp] at hs ⊢
    refine ⟨DesigOK.withOutDest _
      (desig_plugRet ‹PlugRet _ _ _ _› (desig_unrooted (fun _ _ => not_rootAt_hole) ?_) hs.1).1, hs.2⟩
    trivial
  case stmtExprVal | stmtExprLoc => exact absurd hinv stmtVal_excluded
  case stmtExprVoid =>
    simp only [StateDesig] at hs ⊢
    obtain ⟨-, -, P, B, -, -, hk⟩ := hinv
    rcases hk with hk | ⟨hk, -⟩
    · simp only [Progress.GoodKAt] at hk
      exact ⟨desig_seHole hk.2.2.2.1 ‹Plug _ _ _ _›, hs⟩
    · cases hk
  all_goals first
    | trivial
    | (simp only [StateDesig] at hs ⊢
       first
         | exact hs
         | exact hs.2
         | exact ⟨trivial, hs⟩
         | exact ⟨trivial, hs.2⟩
         | exact frameDesig_recordEv hs _
         | exact frameDesig_recordEv hs.2 _
         | (split <;> simp only [StateDesig] <;> exact hs.2))
    | (simp only [StateDesig, FrameDesig, List.mem_cons, forall_eq_or_imp] at hs ⊢
       first
         | exact ⟨hs.1, hs.2⟩
         | exact ⟨trivial, frameDesig_recordEv hs.2 _⟩
         | exact ⟨trivial, frameDesig_recordEv hs _⟩
         | exact frameDesig_recordEv hs.2 _)

end VerifiedCC.Proof.Lower
