/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Inv
import VerifiedCC.Proof.CStep.Alloc
import VerifiedCC.Proof.CStep.LoadV
import VerifiedCC.Proof.CStep.EvalOrder
import VerifiedCC.Proof.CStep.SimPlug

/-!
# Progress and preservation for expressions

* `Red` keeps the expression invariant (`red_GR`, `red_holes`,
  `red_notLv`) and the memory invariant (`red_pres`);
* `Red` keeps the shape of a volatile access's operands (`red_isLv`,
  `VolKids.set`), and a volatile access with its operands evaluated is a
  `VolRedex` (`VolOK.volRedex`);
* `Plug` composes them (`plug_GR`, `plug_notLv`, `plug_isLv`);
* a full expression that is not yet a value has a redex with a `Red`
  step, a redex of the slice (undefined if it has no step), or a call
  with its operands evaluated (`decomp`), so its state has a step
  (`expr_step`).

Owner: lane A.
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep

variable {L : Linked} {a : Act}

/-! ### `Red` keeps the invariant -/

theorem holesL_map_src : ∀ es : List Ast.Expr, holesL (es.map RExpr.src) = 0
  | [] => rfl
  | e :: es => by simp only [List.map_cons, holesL, RExpr.holes, holesL_map_src es]

theorem notLv_op_of_src {n : ExprNode} {ty : QualType} {c : ValueCat} {l : SrcPos} {ks : List RExpr}
    (h : NotLv (.src (.mk n ty c l))) : NotLv (.op n ty ks) := by
  cases n <;> simp_all [NotLv]

/-- The nodes of variably modified types are not `kidsOf`'s (`Red.vmUnfold`). -/
theorem kidsOf_of_vmKids {n : ExprNode} {es : List Ast.Expr} (h : vmKids n = some es) : kidsOf n = none := by
  cases n <;> simp [vmKids, kidsOf] at h ⊢

/-- `NotLv` of a node does not depend on its operands. -/
theorem notLv_op_set {n : ExprNode} {ty : QualType} {ks ks' : List RExpr} (h : NotLv (.op n ty ks)) :
    NotLv (.op n ty ks') := by
  cases n <;> simp_all [NotLv]

theorem red_GR {r r' : RExpr} {m m' : Mem} (h : Red ⟨L, a⟩ r m r' m') (hr : GR L a r) : GR L a r' := by
  induction h with
  | unfold hk =>
    cases hr with
    | src he =>
      cases he with
      | localVar => simp [kidsOf] at hk
      | globalVar => simp [kidsOf] at hk
      | stringLit => simp [kidsOf] at hk
      | intConst => simp [kidsOf] at hk
      | floatConst => simp [kidsOf] at hk
      | sizeofType => simp [kidsOf] at hk
      | alignofType => simp [kidsOf] at hk
      | node hk' hn hes hseq hvk =>
        rw [hk] at hk'; cases hk'
        refine .op hn hseq (fun k hk => ?_) (fun _ _ h => ?_) hvk
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
          exact .src (hes e he)
        · subst h; simp [kidsOf, builtinKids] at hk; subst hk; rfl
      | vm hk' => rw [kidsOf_of_vmKids hk'] at hk; cases hk
  | vmUnfold hk =>
    cases hr with
    | src he =>
      cases he with
      | node hk' => rw [kidsOf_of_vmKids hk] at hk'; cases hk'
      | vm hk' hn hes hseq =>
        rw [hk] at hk'; cases hk'
        refine .op hn hseq (fun k hk' => ?_) (fun _ _ h => by subst h; simp [vmKids] at hk)
          (fun hv => by rcases volOK_cases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [vmKids] at hk)
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk'
        exact .src (hes e he)
      | _ => simp [vmKids] at hk
  | allocaUnfold hb =>
    cases hb
    cases hr with
    | src he => cases he with | node hk' => simp [kidsOf, builtinKids, bitWidthOk] at hk' | vm hk' => simp [vmKids] at hk'
  | @vmStride n _ sz _ _ _ _ _ hk =>
    cases hr with
    | op hn hseq hks htr =>
      have hsz : sz ∈ seqRest n := by cases n <;> simp [vmStride] at hk <;> simp [seqRest, hk]
      refine .op hn hseq (fun k hk' => ?_) (fun _ _ h => by subst h; simp [vmStride] at hk)
        (fun hv => by rcases volOK_cases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [vmStride] at hk)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
      rcases hk' with rfl | rfl | rfl
      · exact hks _ (by simp)
      · exact hks _ (by simp)
      · exact .src (hseq _ hsz)
  | vmCompoundStride =>
    cases hr with
    | op hn hseq hks htr =>
      refine .op hn hseq (fun k hk' => ?_) (fun _ _ h => by cases h) (fun hv => by simp [VolOK] at hv)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
      rcases hk' with rfl | rfl | rfl
      · exact hks _ (by simp)
      · exact hks _ (by simp)
      · exact .src (hseq _ (by simp [seqRest]))
  | vmCompoundStrideHeld =>
    cases hr with
    | op hn hseq hks htr =>
      refine .op hn hseq (fun k hk' => ?_) (fun _ _ h => by cases h) (fun hv => by simp [VolOK] at hv)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
      rcases hk' with rfl | rfl | rfl | rfl
      · exact .loc
      · exact .val
      · exact .val
      · exact .src (hseq _ (by simp [seqRest]))
  | vmCompoundDrop =>
    cases hr with
    | op hn hseq hkids _ =>
      refine .op hn hseq (fun x hx => hkids x ?_) (fun _ _ h => by cases h) (fun hv => by simp [VolOK] at hv)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h | h <;> simp [h]
  | vmCompoundHeld _ _ _ _ ih =>
    cases hr with
    | op hn hseq _ _ =>
      exact ih (.op hn hseq (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> first | exact .loc | exact .val) (fun _ _ h => by cases h) (fun hv => by simp [VolOK] at hv))
  | vmIncDecStride =>
    cases hr with
    | op hn hseq hks htr =>
      refine .op hn hseq (fun k hk' => ?_) (fun _ _ h => by cases h) (fun hv => by simp [VolOK] at hv)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
      rcases hk' with rfl | rfl
      · exact hks _ (by simp)
      · exact .src (hseq _ (by simp [seqRest]))
  | vlaBoundL =>
    cases hr with
    | op _ hseq _ => exact .seqd (fun _ _ h => by cases h) (.src (hseq _ (by simp [seqRest])))
  | vlaBoundR | vmPtrCompound | vmPtrIncDec => exact .val
  | logAndL =>
    cases hr with
    | op _ hseq _ =>
      split
      · exact .seqd (fun _ _ h => by cases h) (.src (hseq _ (by simp [seqRest])))
      · exact .val
  | logOrL =>
    cases hr with
    | op _ hseq _ =>
      split
      · exact .val
      · exact .seqd (fun _ _ h => by cases h) (.src (hseq _ (by simp [seqRest])))
  | @condL c t e _ _ _ _ b _ =>
    cases hr with
    | op _ hseq _ => exact .seqd (fun _ _ h => by cases h) (.src (hseq _ (by cases b <;> simp [seqRest])))
  | commaL =>
    cases hr with
    | op _ hseq _ => exact .seqd (fun _ _ h => by cases h) (.src (hseq _ (by simp [seqRest])))
  | localVar => exact .loc
  | globalVar => exact .loc
  | stringLit => exact .loc
  | deref => exact .loc
  | member => exact .loc
  | complexPartLoc => exact .loc
  | complexConst | complexPartVal | builtinComplex | carith | cneg | cmpCplx => exact .val
  | intConst | sizeofType | alignofType | floatConst | load | arrayDecay | funDecay | conv | unary | fneg | logNot | arith | farith
  | cmpInt | cmpFlt | ptrEq | ptrRel | ptrAdd | ptrDiff | logR | valR | addrOf | assign | compound | ptrCompound | incDec
  | ptrIncDec | builtin | overflow | memcpy | memcpyZero | fcompound | fincDec => exact .val
  | litStart | litStartAgg => cases hr with | src he => cases he with | node hk => simp [kidsOf] at hk | vm hk => simp [vmKids] at hk
  | litPick | litZero | litDone | litHold | litStore => cases hr with | op hn => simp [NodeOK, NodeInSlice, AggOK, VolOK] at hn
  | litEval => cases hr with | seqd hn => exact absurd rfl (hn _ _)
  | litZeroAgg | litString => cases hr with | op hn => simp [NodeOK, NodeInSlice, AggOK, VolOK] at hn
  | litPickBF | litZeroBF | litStoreBF | litBFIndet => cases hr with | op hn => simp [NodeOK, NodeInSlice, AggOK, VolOK] at hn
  | vaStart | vaEnd | vaCopy | vaArgReg | vaArgOvf | vaArgSse | vaArgSseOvf => exact .val
  | intPtrAdd | loadNullptr | assignNullptr | cmpNullptr | loadAgg | assignAgg | memberVal | memberValAgg | castAgg => exact .val
  | bfLoad | bfAssign | bfAssignIndet | bfCompound | bfFCompound | bfIncDec => exact .val
  | vlaSizeof | vmPtrAdd | vmPtrDiff => exact .val
  | defer => exact .pend .val
  | pendFire => cases hr with | pend h => exact h
  | pendLift _ hi =>
    cases hr with
    | op hn hseq hkids htk hvk =>
      have hk := hkids _ (List.mem_of_getElem? hi)
      cases hk with
      | pend hk =>
        refine .pend (.op hn hseq (fun x hx => ?_) (fun _ _ h => ?_)
          fun hv => VolKids.set (hvk hv) hi IsLv.of_pend id)
        · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
          · exact hkids x hx
          · exact hk
        · have := htk _ _ h; subst this; cases hi
  | pendLiftSeqd => cases hr with | seqd hn h => cases h with | pend h => exact .pend (.seqd hn h)
  | compoundRead hl =>
    cases hr with
    | op hn hseq hkids _ =>
      refine .op hn hseq (fun x hx => ?_) (fun _ _ h => by subst h; simp [compoundLhs] at hl) (fun hv => by rcases volOK_cases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [compoundLhs] at hl)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact .loc
      · exact hkids _ (by simp)
      · exact .val
  | compoundDrop hl =>
    cases hr with
    | op hn hseq hkids _ =>
      refine .op hn hseq (fun x hx => hkids x ?_) (fun _ _ h => by subst h; simp [compoundLhs] at hl) (fun hv => by rcases volOK_cases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [compoundLhs] at hl)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h <;> simp [h]
  | compoundHeld hl _ _ _ _ ih =>
    cases hr with
    | op hn hseq _ _ =>
      exact ih (.op hn hseq (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> first | exact .loc | exact .val) (fun _ _ h => by subst h; simp [compoundLhs] at hl)
        (fun hv => by rcases volOK_cases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [compoundLhs] at hl))
  | convQualImplicit => exact .val
  | objectSize | overflowP | fltBuiltin => exact .val

theorem holesL_append : ∀ (ks ks' : List RExpr), holesL (ks ++ ks') = holesL ks + holesL ks'
  | [], _ => by simp [holesL]
  | k :: ks, ks' => by simp only [List.cons_append, holesL, holesL_append ks ks']; omega

theorem holesL_litSlots (x : String) (ty : QualType) : ∀ sts : List InitStep, holesL (litSlots x ty sts) = 0
  | [] => rfl
  | _ :: sts => by
    have := holesL_litSlots x ty sts
    simp only [litSlots, List.map_cons, holesL] at *; rw [this]; rfl

theorem holesL_slots {x : String} {ty : QualType} : ∀ {hs : List RExpr}, LitSlots x ty hs → holesL hs = 0
  | [], _ => rfl
  | h :: hs, hh => by
    simp only [holesL]
    rcases hh h (List.mem_cons_self ..) with rfl | ⟨v, rfl⟩
    · rw [holesL_slots fun k hk => hh k (List.mem_cons_of_mem _ hk)]; rfl
    · rw [holesL_slots fun k hk => hh k (List.mem_cons_of_mem _ hk)]; rfl

theorem holesL_litHold {x : String} {ty : QualType} {v : Val} {e : Ast.Expr} :
    ∀ {sts : List InitStep} {hs : List RExpr}, LitSlots x ty hs → holesL (litHold v e sts hs) = 0
  | [], hs, hh => by simp only [litHold]; exact holesL_slots hh
  | .store _ e' :: sts, h :: hs, hh => by
    have ht : LitSlots x ty hs := fun k hk => hh k (List.mem_cons_of_mem _ hk)
    simp only [litHold, holesL]
    rw [holesL_litHold ht]
    split
    · rfl
    · rcases hh h (List.mem_cons_self ..) with rfl | ⟨w, rfl⟩ <;> rfl
  | .zero _ :: sts, h :: hs, hh | .string _ _ _ :: sts, h :: hs, hh => by
    have ht : LitSlots x ty hs := fun k hk => hh k (List.mem_cons_of_mem _ hk)
    simp only [litHold, holesL]
    rw [holesL_litHold ht]
    rcases hh h (List.mem_cons_self ..) with rfl | ⟨w, rfl⟩ <;> rfl
  | _ :: _, [], _ => by simp only [litHold]; rfl

theorem red_holes {X : Ctx} {r r' : RExpr} {m m' : Mem} (h : Red X r m r' m') (hr : r.holes = 0) :
    r'.holes = 0 := by
  induction h with
  | unfold => simp only [RExpr.holes, holesL_map_src]
  | vmUnfold | allocaUnfold => simp only [RExpr.holes, holesL_map_src]
  | litStart | litStartAgg => simp only [RExpr.holes, holesL, holesL_litSlots]
  | litPick | litPickBF | litStore | litZero | litZeroAgg | litString | litStoreBF | litBFIndet | litZeroBF =>
    simp only [RExpr.holes, holesL]; rw [holesL_slots (by assumption)]
  | litHold => simp only [RExpr.holes, holesL]; rw [holesL_litHold (by assumption)]
  | logAndL => split <;> rfl
  | logOrL => split <;> rfl
  | pendFire => exact hr
  | @pendLift n ty kids i st k m _ hi =>
    simp only [RExpr.holes] at hr ⊢
    have := holesL_set kids i (.pend st k) k hi
    simp only [RExpr.holes] at this; omega
  | pendLiftSeqd => exact hr
  | compoundRead => simpa [RExpr.holes, holesL] using hr
  | compoundDrop => simp only [RExpr.holes, holesL] at hr ⊢; omega
  | compoundHeld _ _ _ _ _ ih => exact ih (by simp [RExpr.holes, holesL])
  | vmCompoundStride | vmIncDecStride => simpa [RExpr.holes, holesL] using hr
  | vmCompoundStrideHeld => simp [RExpr.holes, holesL]
  | vmCompoundDrop => simp only [RExpr.holes, holesL] at hr ⊢; omega
  | vmCompoundHeld _ _ _ _ ih => exact ih (by simp [RExpr.holes, holesL])
  | _ => rfl

theorem red_notLv {X : Ctx} {r r' : RExpr} {m m' : Mem} (h : Red X r m r' m') (hr : NotLv r) : NotLv r' := by
  induction h with
  | localVar => simp [NotLv] at hr
  | globalVar => simp [NotLv] at hr
  | stringLit => simp [NotLv] at hr
  | deref => simp [NotLv] at hr
  | member => simp [NotLv] at hr
  | complexPartLoc => simp [NotLv] at hr
  | litStart | litStartAgg | litDone => simp [NotLv] at hr
  | litEval => simp [NotLv] at hr
  | vlaBoundL => simp [NotLv] at hr
  | unfold => exact notLv_op_of_src hr
  | vmUnfold => exact notLv_op_of_src hr
  | @vmStride n _ _ _ _ _ _ _ hk => cases n <;> simp [vmStride] at hk <;> trivial
  | logAndL => split <;> trivial
  | logOrL => split <;> trivial
  | pendFire => exact hr
  | @pendLift n => simpa [NotLv] using notLv_op_set (n := n) hr
  | compoundRead => simpa [NotLv] using notLv_op_set hr
  | compoundDrop => simpa [NotLv] using notLv_op_set hr
  | compoundHeld _ _ _ _ _ ih => exact ih (notLv_op_set hr)
  | vmCompoundStrideHeld | vmCompoundDrop => simp [NotLv]
  | vmCompoundHeld _ _ _ _ ih => exact ih (notLv_op_set hr)
  | @pendLiftSeqd n _ _ _ _ _ hn => cases n <;> simp_all [NotLv, liftSeqd]
  | _ => trivial

theorem red_pres {X : Ctx} {r r' : RExpr} {m m' : Mem} (h : Red X r m r' m') : Pres m m' := by
  induction h with
  | load _ _ hl => exact loadV_pres hl
  | conv hc => exact conv_pres hc
  | ptrEq _ _ he => exact observe_pres he
  | ptrRel _ _ hs => exact sameObj_pres hs
  | ptrAdd => exact commitAdd_pres _ _ _
  | member => exact commitAdd_pres _ _ _
  | complexPartLoc => exact commitAdd_pres _ _ _
  | ptrDiff _ hs => exact sameObj_pres hs
  | assign _ _ _ hs => exact store_pres hs
  | vmPtrAdd => exact commitAdd_pres _ _ _
  | vmPtrDiff _ hs => exact sameObj_pres hs
  | overflow _ _ _ _ hs => exact store_pres hs
  | memcpy _ _ _ _ hb => exact copy_pres _ _ _ hb _ _
  | compound _ _ _ hl hc₁ _ _ hc₂ hs =>
    exact (loadV_pres hl).trans ((conv_pres hc₁).trans ((conv_pres hc₂).trans (store_pres hs)))
  | ptrCompound _ _ _ hl _ hs => exact (loadV_pres hl).trans ((commitAdd_pres _ _ _).trans (store_pres hs))
  | incDec _ _ _ _ _ hl _ hs => exact (loadV_pres hl).trans (store_pres hs)
  | ptrIncDec _ _ hl _ hs => exact (loadV_pres hl).trans ((commitAdd_pres _ _ _).trans (store_pres hs))
  | vmPtrCompound _ _ _ hl _ hs => exact (loadV_pres hl).trans ((commitAdd_pres _ _ _).trans (store_pres hs))
  | vmPtrIncDec _ _ hl _ hs => exact (loadV_pres hl).trans ((commitAdd_pres _ _ _).trans (store_pres hs))
  | vlaBoundL _ _ _ _ _ _ hi => exact initialise_pres hi
  | litStartAgg _ _ _ _ _ _ hblk => exact pres_update hblk ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
  | litZero _ _ _ _ _ _ _ hblk => exact pres_update hblk ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
  | litZeroAgg _ _ _ _ _ _ _ hblk => exact pres_update hblk ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
  | litString _ _ _ _ _ _ _ _ _ hblk => exact pres_update hblk ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
  | litStore _ _ _ _ _ _ _ hst => exact initialise_pres hst
  | litStoreBF _ _ _ _ _ _ hw => exact bfWrite_pres hw
  | litBFIndet _ _ _ _ _ _ _ hw => exact bfWrite_pres hw
  | litZeroBF _ _ _ _ _ hw => exact bfWrite_pres hw
  | vaStart => exact ((commit_pres _ _ _).trans (setAt_pres _ _ _ _)).trans (setLive_pres _ _ _ _)
  | vaEnd => exact (commit_pres _ _ _).trans (setLive_pres _ _ _ _)
  | vaCopy =>
    exact (commit_pres _ _ _).trans (((commit_pres _ _ _).trans (setAt_pres _ _ _ _)).trans (setLive_pres _ _ _ _))
  | vaArgReg _ _ hg _ _ hl =>
    exact (vaListGet_pres hg).trans ((commitAdd_pres _ _ _).trans ((load_pres hl).trans (setAt_pres _ _ _ _)))
  | vaArgOvf _ _ hg _ _ _ _ _ hl _ _ _ _ _ hn =>
    exact (vaListGet_pres hg).trans ((commit_pres _ _ _).trans ((load_pres hl).trans
      ((vaOvfNext_pres hn).trans (setAt_pres _ _ _ _))))
  | vaArgSse _ _ hg _ _ hl =>
    exact (vaListGetFp_pres hg).trans ((commitAdd_pres _ _ _).trans ((load_pres hl).trans (setAt_pres _ _ _ _)))
  | vaArgSseOvf _ _ hg _ _ hl _ _ _ _ hn =>
    exact (vaListGetFp_pres hg).trans ((commit_pres _ _ _).trans ((load_pres hl).trans
      ((vaOvfNext_pres hn).trans (setAt_pres _ _ _ _))))
  | fcompound _ _ _ hl hc₁ _ _ hc₂ hs =>
    exact (loadV_pres hl).trans ((conv_pres hc₁).trans ((conv_pres hc₂).trans (store_pres hs)))
  | fincDec _ _ _ hl _ hs => exact (loadV_pres hl).trans (store_pres hs)
  | intPtrAdd _ _ _ hl _ hc hs =>
    exact (loadV_pres hl).trans ((commitAdd_pres _ _ _).trans ((conv_pres hc).trans (store_pres hs)))
  | loadNullptr _ _ hl => exact load_pres hl
  | assignNullptr _ _ _ _ hs => exact store_pres hs
  | bfLoad _ _ _ hr => exact (commit_pres _ _ _).trans (bfRead_pres hr)
  | bfAssign _ _ _ _ _ _ hw => exact (commit_pres _ _ _).trans (bfWrite_pres hw)
  | bfAssignIndet _ _ _ _ _ _ _ hw => exact (commit_pres _ _ _).trans (bfWrite_pres hw)
  | bfCompound _ _ _ _ _ hr hc₁ _ _ hc₂ hw =>
    exact (commit_pres _ _ _).trans ((bfRead_pres hr).trans ((conv_pres hc₁).trans ((conv_pres hc₂).trans (bfWrite_pres hw))))
  | bfIncDec _ _ _ _ _ _ _ hr _ hw => exact (commit_pres _ _ _).trans ((bfRead_pres hr).trans (bfWrite_pres hw))
  | bfFCompound _ _ _ _ _ hr hc₁ _ _ hc₂ _ hw =>
    exact (commit_pres _ _ _).trans ((bfRead_pres hr).trans ((conv_pres hc₁).trans ((conv_pres hc₂).trans (bfWrite_pres hw))))
  | loadAgg _ _ _ _ _ hl => exact loadAgg_pres hl
  | assignAgg _ _ _ _ _ _ _ hs _ _ => exact storeAgg_pres hs
  | memberVal _ _ _ _ hd => exact decode_pres hd
  | defer _ _ _ _ _ hb hb₂ _ ih => exact ih.trans (pres_update hb₂ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)
  | pendFire hb => exact pres_update hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
  | @compoundHeld _ _ _ _ _ _ bs _ _ _ _ _ off blk _ _ _ _ _ _ hb _ ih =>
    exact (pres_update (blk' := Mem.setBytes blk off bs) hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl).trans ih
  | @vmCompoundHeld _ _ _ _ _ _ _ _ _ bs _ _ _ _ _ _ off blk _ _ _ _ _ hb _ ih =>
    exact (pres_update (blk' := Mem.setBytes blk off bs) hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl).trans ih
  | memcpyZero _ _ hZd hZs => exact (zeroPick_pres hZd).trans (zeroPick_pres hZs)
  | _ => exact Pres.refl _

/-! ### Volatile accesses

A volatile load or assignment (`VolStep`) keeps the memory's invariant
(`MInv`) and its blocks (`Keep`), and evaluates its redex to a value. -/

theorem volAbi_pres {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {m m' : Mem} {t : CType} {v : Val} {av : AbiVal} (h : VolAbi T es m t v m' av) :
    Pres m m' := by
  induction h with
  | ptr _ hr _ => exact revealPtr_pres hr
  | enum _ _ ih => exact ih
  | _ => exact Pres.refl m

theorem volStep_pres {r r' : RExpr} {m m' : Mem} {ev : Event} (h : VolStep L a r m ev r' m') : Pres m m' := by
  cases h with
  | load _ _ hl _ hr ha => exact (loadV_pres hl).trans ((reveal_pres hr).trans (volAbi_pres ha))
  | store _ _ _ hs _ hr ha => exact (store_pres hs).trans ((reveal_pres hr).trans (volAbi_pres ha))

theorem volStep_not_isLv {r r' : RExpr} {m m' : Mem} {ev : Event} (h : VolStep L a r m ev r' m') : ¬ IsLv r := by
  intro hl; cases h <;> cases hl

theorem volStep_val {r r' : RExpr} {m m' : Mem} {ev : Event} (h : VolStep L a r m ev r' m') :
    ∃ v fp, r' = .val v fp := by
  cases h <;> exact ⟨_, _, rfl⟩

/-- A volatile read-modify-write (`VolRMW`) keeps the memory's invariant
and its blocks: its read, the address revealed, the computation and the
write, as `VolStep` and the ordinary forms make them. -/
theorem volRMW_pres {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {P : LeanCFrontend.Ast.Program} {r r' : RExpr}
    {m m' : Mem} {evs : List Event} (h : VolRMW T es P r m evs r' m') : Pres m m' := by
  cases h with
  | compound _ _ _ hl hr ha hc₁ _ _ hc₂ hs _ hb =>
    exact (loadV_pres hl).trans ((reveal_pres hr).trans ((volAbi_pres ha).trans ((conv_pres hc₁).trans
      ((conv_pres hc₂).trans ((store_pres hs).trans (volAbi_pres hb))))))
  | ptrCompound _ _ _ hl hr ha _ hs _ hb | ptrIncDec _ _ hl hr ha _ hs _ hb
  | vmPtrCompound _ _ _ hl hr ha _ hs _ hb | vmPtrIncDec _ _ hl hr ha _ hs _ hb =>
    exact (loadV_pres hl).trans ((reveal_pres hr).trans ((volAbi_pres ha).trans
      ((commitAdd_pres _ _ _).trans ((store_pres hs).trans (volAbi_pres hb)))))
  | incDec _ _ _ _ _ hl hr ha _ hs _ hb =>
    exact (loadV_pres hl).trans ((reveal_pres hr).trans ((volAbi_pres ha).trans
      ((store_pres hs).trans (volAbi_pres hb))))

/-- A volatile read-modify-write's redex is no designator. -/
theorem volRMW_not_isLv {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {P : LeanCFrontend.Ast.Program} {r r' : RExpr}
    {m m' : Mem} {evs : List Event} (h : VolRMW T es P r m evs r' m') : ¬ IsLv r := by
  intro hl; cases h <;> cases hl

/-- A volatile read-modify-write evaluates its redex to a value. -/
theorem volRMW_val {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {P : LeanCFrontend.Ast.Program} {r r' : RExpr}
    {m m' : Mem} {evs : List Event} (h : VolRMW T es P r m evs r' m') : ∃ v fp, r' = .val v fp := by
  cases h <;> exact ⟨_, _, rfl⟩

/-! ### Volatile read-modify-writes

`GR` admits volatile scalar loads and assignments (`NodeOK`'s `VolOK`),
whose steps are `Step.vol` and `Step.volUB`, but no volatile
read-modify-write yet (iii-3). -/

/-- Nor a volatile read-modify-write: `NodeInSlice` asks the lvalue of
a compound assignment or `++`/`--` to be non-volatile. -/
theorem GR.not_volRMW {P : LeanCFrontend.Ast.Program} {r r' : RExpr} {m m' : Mem} {evs : List Event} (h : GR L a r)
    (hv : VolRMW L.target (L.enums a.unit) P r m evs r' m') : False := by
  cases hv with
  | compound hv | ptrCompound hv | incDec hv | ptrIncDec hv | vmPtrCompound hv | vmPtrIncDec hv =>
    cases h with
    | op hn =>
      rcases hn with hn | ⟨_, _, _, _, hn, -⟩ | ⟨_, _, hn⟩ | hn | hn
      · simp only [NodeInSlice] at hn; rw [hv] at hn; exact Bool.noConfusion hn.1
      · cases hn
      · cases hn
      · simp [AggOK] at hn
      · simp [VolOK] at hn

/-! ### Atomics

An expression of the slice has no atomic operation: `NodeInSlice` has no
atomic node, so no `AtomicStep` and no `Step.atomicUB` applies to its
redexes. -/

theorem GR.not_atomicOp {n : ExprNode} {ty : QualType} {kids : List RExpr}
    (h : GR L a (.op n ty kids)) (hn : AtomicNodeIn L.target (L.enums a.unit) n) : False := by
  cases h with
  | op hok =>
    rcases hok with hok | ⟨_, _, _, _, rfl, -⟩ | ⟨_, _, rfl⟩ | hok | hok
    · cases n <;> simp_all [NodeInSlice, AtomicNodeIn]
    · exact hn
    · exact hn
    · cases n <;> simp_all [AggOK, AtomicNodeIn]
    · cases n <;> simp_all [VolOK, AtomicNodeIn]

theorem GR.not_atomicStep {X : Ctx} {r r' : RExpr} {m m' : Mem} {acc : AtomicAcc} (h : GR L a r)
    (hv : AtomicStep X r m acc r' m') : False := by
  cases hv <;>
    (cases h with
     | op hok => rcases hok with hok | ⟨_, _, _, _, hok, -⟩ | ⟨_, _, hok⟩ | hok | hok <;> simp_all [NodeInSlice, AggOK, VolOK])

theorem GR.not_atomicVolStep {a' : Act} {r r' : RExpr} {m m' : Mem} {ev : Event} (h : GR L a r)
    (hv : AtomicVolStep L a' r m ev r' m') : False := by
  cases hv with
  | load _ ha => exact h.not_atomicStep ha
  | store _ ha => exact h.not_atomicStep ha
  | exchange _ ha => exact h.not_atomicStep ha
  | hitLoad ha | hitStore ha | hitExchange ha | hitRMW ha | hitCas ha => exact h.not_atomicStep ha

theorem GR.not_atomicRedex {r : RExpr} (h : GR L a r) (hv : AtomicRedex L.target (L.enums a.unit) r) : False := by
  unfold AtomicRedex at hv
  split at hv
  · exact h.not_atomicOp hv.2
  · exact hv

/-! ### `Plug` -/

/-- `__builtin_alloca` (`IsAlloca`, `Step.alloca`) is not a node of the
semantics' slice (`NodeInSlice`). -/
theorem not_GR_alloca {b args nm fe ty kids} (hb : IsAlloca b) : ¬ GR L a (.op (.builtin b args nm fe) ty kids) := by
  cases hb
  intro h
  cases h with
  | op hn => rcases hn with hn | ⟨_, _, _, hn⟩ | ⟨_, _, hn⟩ | hn | hn <;> simp [NodeInSlice, bitWidthOk, AggOK, VolOK] at hn

/-- A call of the progress invariant (`GR`) returns no structure or union
(`NodeOK`'s call clause). -/
theorem GR.call_retNotComp {f args fty gen ty kids} (h : GR L a (.op (.call f args fty gen) ty kids)) :
    ∀ c, fty.ret.ty ≠ .composite c := by
  cases h with
  | op hn =>
    rcases hn with hn | ⟨_, _, _, _, he, -, -, -, hc, -⟩ | ⟨_, _, hn⟩ | hn | hn
    · simp [NodeInSlice] at hn
    · cases he; exact hc
    · cases hn
    · simp [AggOK] at hn
    · simp [VolOK] at hn

/-! ### The operands of a volatile access (`VolKids`)

A runtime expression that evaluates only to a designator (`IsLv`)
keeps that through its steps (`red_isLv`) and the steps inside it
(`plug_isLv`, `plugRet_isLv`), and is one once evaluated (`IsLv.done`):
so the operands of a volatile access, once evaluated, are of the shape
`VolStep` and `Step.volUB` ask (`VolRedex`). -/

theorem plug_isLv {e r r' e' : RExpr} (h : Plug e r r' e') (he : IsLv e) (hr : IsLv r → IsLv r') : IsLv e' := by
  induction h with
  | here => exact hr he
  | @kid n ty kids i k r r' k' hk _ ih =>
    cases he with
    | deref => exact .deref
    | member hk₀ =>
      cases i with
      | zero => simp at hk; subst hk; simpa using IsLv.member (ih hk₀ hr)
      | succ i => simp at hk
    | complexPart hk₀ =>
      cases i with
      | zero => simp at hk; subst hk; simpa using IsLv.complexPart (ih hk₀ hr)
      | succ i => simp at hk
  | seqd _ _ => cases he
  | pend _ ih => exact .pend (ih he.of_pend hr)

theorem plugRet_isLv {e r r' e' : RExpr} (h : PlugRet e r r' e') (he : IsLv e) (hr : IsLv r → IsLv r') :
    IsLv e' := by
  induction h with
  | here => exact hr he
  | @kid n ty kids i k r r' k' hk _ ih =>
    cases he with
    | deref => exact .deref
    | member hk₀ =>
      cases i with
      | zero => simp at hk; subst hk; simpa using IsLv.member (ih hk₀ hr)
      | succ i => simp at hk
    | complexPart hk₀ =>
      cases i with
      | zero => simp at hk; subst hk; simpa using IsLv.complexPart (ih hk₀ hr)
      | succ i => simp at hk
  | seqd _ _ => cases he
  | pend _ ih => exact .pend (ih he.of_pend hr)

theorem plugRed_isLv {e r r' e' : RExpr} (h : PlugRed e r r' e') (he : IsLv e) (hr : IsLv r → IsLv r') :
    IsLv e' := by
  unfold PlugRed at h
  split at h
  · exact plugRet_isLv h he hr
  · exact plug_isLv h he hr

/-- **A designator's evaluation keeps it one** (`IsLv`): a variable, a
string literal, an indirection, a member or a complex part steps to a
designator, its node unfolded, or a pending store over it. -/
theorem red_isLv {X : Ctx} {r r' : RExpr} {m m' : Mem} (h : Red X r m r' m') (hr : IsLv r) : IsLv r' := by
  induction h with
  | unfold hk =>
    cases hr with
    | src hs =>
      cases hs with
      | var => simp [kidsOf] at hk
      | stringLit => simp [kidsOf] at hk
      | deref => exact .deref
      | member hs => simp [kidsOf] at hk; subst hk; exact .member (.src hs)
      | complexPart hs => simp [kidsOf] at hk; subst hk; exact .complexPart (.src hs)
  | @pendLift n ty kids i st k m _ hi =>
    cases hr with
    | deref => exact .pend .deref
    | member hk =>
      cases i with
      | zero => simp at hi; subst hi; exact .pend (.member hk.of_pend)
      | succ i => simp at hi
    | complexPart hk =>
      cases i with
      | zero => simp at hi; subst hi; exact .pend (.complexPart hk.of_pend)
      | succ i => simp at hi
  | pendFire => exact hr.of_pend
  | vmUnfold hk => cases hr with | src hs => cases hs <;> simp [vmKids] at hk
  | _ =>
    first
      | exact .loc
      | (rcases hr with _ | hs | _ | hk | hk | _ <;> (try cases hs) <;> (try cases hk) <;> done)
      | (cases hr <;> simp_all [storeLhs, compoundLhs, vmStride]; done)
      | skip

theorem plugRet_notLv {e r r' e' : RExpr} (h : PlugRet e r r' e') (he : NotLv e) (hr : NotLv r → NotLv r') :
    NotLv e' := by
  induction h with
  | here => exact hr he
  | @kid n => cases n <;> simp_all [NotLv]
  | @seqd n => cases n <;> simp_all [NotLv]
  | pend _ ih => exact ih he hr

theorem plug_notLv {e r r' e' : RExpr} (h : Plug e r r' e') (he : NotLv e) (hr : NotLv r → NotLv r') :
    NotLv e' := by
  induction h with
  | here => exact hr he
  | @kid n => cases n <;> simp_all [NotLv]
  | @seqd n => cases n <;> simp_all [NotLv]
  | pend _ ih => exact ih he hr

/-- **A volatile access with its operands evaluated is a `VolRedex`**:
its operands, of the shape `VolKids` keeps, are then a designator and,
for an assignment, a value. -/
theorem VolOK.volRedex {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {n : ExprNode} {ty : QualType} {kids : List RExpr} (hv : VolOK T es n ty)
    (hk : VolKids n kids) (hd : ∀ k ∈ kids, k.done.isSome) : VolRedex T es (.op n ty kids) := by
  rcases volOK_cases hv with ⟨e, cf, fe, rp, rfl⟩ | ⟨l, r, rfl⟩
  · rcases kids with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp only [VolKids] at hk
    obtain ⟨p, fp, rfl⟩ := hk.done (hd _ (by simp))
    exact ⟨hv.1, hv.2.2⟩
  · rcases kids with _ | ⟨k, _ | ⟨k', _ | ⟨_, _⟩⟩⟩ <;> simp only [VolKids] at hk
    obtain ⟨p, fp, rfl⟩ := hk.1.done (hd _ (by simp))
    have hd' := hd k' (by simp)
    cases k' <;> simp_all [RExpr.done, NotLv]
    exact ⟨hv.1, hv.2.2⟩

theorem plug_GR {e r r' e' : RExpr} (h : Plug e r r' e') (he : GR L a e) :
    GR L a r ∧ (GR L a r' → (IsLv r → IsLv r') → (NotLv r → NotLv r') → GR L a e') := by
  induction h with
  | here => exact ⟨he, fun h _ _ => h⟩
  | kid hk hp ih =>
    cases he with
    | op hn hseq hkids htk hvk =>
      obtain ⟨h₁, h₂⟩ := ih (hkids _ (List.mem_of_getElem? hk))
      refine ⟨h₁, fun h' hl hn' => .op hn hseq (fun x hx => ?_) (fun _ _ h => by simp [htk _ _ h])
        fun hv => VolKids.set (hvk hv) hk (fun h => plug_isLv hp h hl) (fun h => plug_notLv hp h hn')⟩
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hkids x hx
      · exact h₂ h' hl hn'
  | seqd _ ih =>
    cases he with
    | seqd hn hr =>
      obtain ⟨h₁, h₂⟩ := ih hr
      exact ⟨h₁, fun h' hl hn' => .seqd hn (h₂ h' hl hn')⟩
  | pend _ ih =>
    cases he with
    | pend hr =>
      obtain ⟨h₁, h₂⟩ := ih hr
      exact ⟨h₁, fun h' hl hn' => .pend (h₂ h' hl hn')⟩

/-- `plug_GR` for the value of a returning call (`PlugRet`). -/
theorem plugRet_GR {e r r' e' : RExpr} (h : PlugRet e r r' e') (he : GR L a e) :
    GR L a r ∧ (GR L a r' → (IsLv r → IsLv r') → (NotLv r → NotLv r') → GR L a e') := by
  induction h with
  | here => exact ⟨he, fun h _ _ => h⟩
  | kid hk hp ih =>
    cases he with
    | op hn hseq hkids htk hvk =>
      obtain ⟨h₁, h₂⟩ := ih (hkids _ (List.mem_of_getElem? hk))
      refine ⟨h₁, fun h' hl hn' => .op hn hseq (fun x hx => ?_) (fun _ _ h => by simp [htk _ _ h])
        fun hv => VolKids.set (hvk hv) hk (fun h => plugRet_isLv hp h hl) (fun h => plugRet_notLv hp h hn')⟩
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hkids x hx
      · exact h₂ h' hl hn'
  | seqd _ ih =>
    cases he with
    | seqd hn hr =>
      obtain ⟨h₁, h₂⟩ := ih hr
      exact ⟨h₁, fun h' hl hn' => .seqd hn (h₂ h' hl hn')⟩
  | pend _ ih =>
    cases he with
    | pend hr =>
      obtain ⟨h₁, h₂⟩ := ih hr
      exact ⟨h₁, fun h' hl hn' => .pend (h₂ h' hl hn')⟩

theorem plugRed_GR {e r r' e' : RExpr} (h : PlugRed e r r' e') (he : GR L a e) :
    GR L a r ∧ (GR L a r' → (IsLv r → IsLv r') → (NotLv r → NotLv r') → GR L a e') := by
  unfold PlugRed at h
  split at h
  · exact plugRet_GR h he
  · exact plug_GR h he

theorem plugRed_notLv {e r r' e' : RExpr} (h : PlugRed e r r' e') (he : NotLv e) (hr : NotLv r → NotLv r') :
    NotLv e' := by
  unfold PlugRed at h
  split at h
  · exact plugRet_notLv h he hr
  · exact plug_notLv h he hr

/-! ### Progress -/

/-- No definition of the units has a parameter of structure or union
type. -/
def ParamsNotComp (L : Linked) : Prop :=
  ∀ u sym d body, L.funDefIn u sym = some (d, body) → ∀ q ∈ body.params.toList, ∀ c, q.var.type.ty ≠ .composite c

/-- Nor a call into a function with a structure parameter (`IntVolAgg`). -/
theorem intVolAgg_none {L : Linked} (hP : ParamsNotComp L) {m : Mem} {kids : List RExpr} : ¬ IntVolAgg L m kids :=
  fun ⟨_, _, _, _, _, _, u, sym, d, body, _, _, _, _, hd, q, hq, ⟨c, hc⟩, _⟩ => hP u sym d body hd q hq c hc

/-- No definition of the units has a parameter of atomic complex
type. -/
def ParamsNotAtomicCplx (L : Linked) : Prop :=
  ∀ u sym d body, L.funDefIn u sym = some (d, body) → ∀ q ∈ body.params.toList, ∀ fk sz al,
    q.var.type.ty ≠ .atomic (.complex fk) sz al

/-- Nor a call into a function with an atomic complex parameter
(`IntAtomicCplx`). -/
theorem intAtomicCplx_none {L : Linked} (hP : ParamsNotAtomicCplx L) {m : Mem} {kids : List RExpr} :
    ¬ IntAtomicCplx L m kids :=
  fun ⟨_, _, _, _, _, _, u, sym, d, body, _, _, _, _, hd, q, hq, fk, sz, al, he⟩ => hP u sym d body hd q hq fk sz al he

/-- No definition of the units has a parameter of enumerated type (or
of an atomic one) that no rule binds (`C.EnumParams`: one with no
chunk, an atomic, one-byte, bit-precise or incomplete one). Since
docs/design/ENUMS.md E3-ii a parameter of a multi-byte enumerated type
of the slice is bound at its compatible integer type's chunk. -/
def ParamsNotEnum (L : Linked) : Prop :=
  ∀ u sym d body, L.funDefIn u sym = some (d, body) → ∀ q ∈ body.params.toList, ∀ e,
    q.var.type.ty.nonAtomic = .enum e → chunkOf L.target (L.enums u) q.var.type.ty ≠ none

/-- Nor a call into a function with an enumerated parameter no rule
binds (`IntEnumCall`). -/
theorem intEnumCall_none {L : Linked} (hP : ParamsNotEnum L) {u₀ : Nat} {m : Mem} {args : Array Expr}
    {fty : FunType} {kids : List RExpr} : ¬ IntEnumCall L u₀ m args fty kids :=
  fun ⟨_, _, _, _, _, _, u, sym, d, body, _, _, _, _, _, _, _, hd, ⟨q, hq, e, he, hc⟩, _⟩ => hP u sym d body hd q hq e he hc

/-- A call with no argument or result of a type without an ABI value
(`noAbiTy`) is not outside the domain. -/
theorem not_fltCallOut {L : Linked} {E : EnvSpec} {log : List Event} {u₀ : Nat} {m : Mem}
    {args : Array Ast.Expr} {fty : FunType} {kids : List RExpr} (ha : ∀ x ∈ args.toList, noAbiTy L.target x.ty.ty = false)
    (hr : noAbiTy L.target fty.ret.ty = false) : ¬ FltCallOut L E log u₀ m args fty kids := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨x, hx, h⟩ | h⟩
  · rw [ha x hx] at h; cases h
  · rw [hr] at h; cases h

-- Varargs.
theorem paramsCompatIn_length {R : Nat → Nat → Bool} {E : C.EnumCmp} :
    ∀ {ps ps' : List QualType}, C.paramsCompatIn R E ps ps' = true → ps.length = ps'.length
  | [], [], _ => rfl
  | .mk _ _ _ :: _, .mk _ _ _ :: _, h => by
    simp only [C.paramsCompatIn, Bool.and_eq_true] at h
    simp [paramsCompatIn_length h.2]
  | [], _ :: _, h => by simp [C.paramsCompatIn] at h
  | _ :: _, [], h => by simp [C.paramsCompatIn] at h

/-- **A function type compatible with a prototyped variadic one** is
prototyped and variadic, with as many parameters (`C.funCompatIn`; C17
6.7.6.3p15 for a declarator that is not a definition). -/
theorem compatTy_fun_variadic {L : C.Linked} {u₁ u₂ : Nat} {f g : FunType}
    (h : L.CompatTy u₁ u₂ (.function f) (.function g)) (hf : f.variadic = true) (hp : f.prototyped = true) :
    g.prototyped = true ∧ g.variadic = true ∧ g.params.length = f.params.length := by
  obtain ⟨R, -, -, h⟩ := h
  simp only [C.tyCompatIn] at h
  obtain ⟨r, ps, v, p⟩ := f
  obtain ⟨r', ps', v', p'⟩ := g
  simp only [FunType.prototyped, FunType.variadic, FunType.params] at hf hp ⊢
  subst hf hp
  cases p' <;> simp only [C.funCompatIn, Bool.and_eq_true, Bool.true_and, Bool.and_true, ite_true,
    Bool.false_eq_true, ite_false, Bool.not_true, beq_iff_eq] at h
  · exact absurd h.2 (by simp)
  · exact ⟨rfl, h.2.1.symm, (paramsCompatIn_length h.2.2).symm⟩

/-- Nor a call to a variadic definition (`VaCallOut`) whose result is
no structure or union, whose named parameters have a layout (`vaFixed`),
and whose arguments past the call type's parameters have classes and
chunks, on System V's `va_list`: the clause names types only. A
variadic definition has a prototype listing its parameters (`hN`), so a
type compatible with it lists as many (`compatTy_fun_variadic`): the
arguments past them are the trailing ones. -/
theorem not_vaCallOut {L : Linked}
    (hR : ∀ {u sym d body}, L.funDefIn u sym = some (d, body) → d.type.variadic = true →
      ∀ c, d.type.ret.ty.nonAtomic ≠ .composite c)
    (hF : ∀ {u sym d body}, L.funDefIn u sym = some (d, body) → d.type.variadic = true →
      (vaFixed L.target 0 vaGpEnd 0 (body.params.toList.map (vaTy (L.enums u) ·.incoming.ty.nonAtomic))).isSome = true)
    (hN : ∀ {u sym d body}, L.funDefIn u sym = some (d, body) → d.type.variadic = true →
      d.type.prototyped = true ∧ body.params.size = d.type.params.length)
    (hT : L.target.vaList = .sysvX86_64) {u₀ : Nat} {m : Mem}
    {args : Array Ast.Expr} {fty : FunType} {kids : List RExpr}
    (hA : ∀ x ∈ args.toList.drop fty.params.length,
      (vaClass L.target x.ty.ty).isSome = true ∧ (chunkOf L.target #[] x.ty.ty).isSome = true) :
    ¬ VaCallOut L u₀ m args fty kids := by
  rintro ⟨-, -, -, -, -, -, u, sym, d, body, -, -, -, -, -, -, -, hd, hvar, hc, -, -, hor⟩
  rcases hor with ⟨c, hc⟩ | hf | ⟨t, ht, hn⟩ | hv
  · exact hR hd hvar c hc
  · have := hF hd hvar; rw [hf] at this; cases this
  · obtain ⟨hp, hl⟩ := hN hd hvar
    obtain ⟨-, -, hfl⟩ := compatTy_fun_variadic hc hvar hp
    rw [← List.map_drop, hl, ← hfl] at ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
    obtain ⟨h₁, h₂⟩ := hA x hx
    rcases hn with hn | hn
    · rw [hn] at h₁; cases h₁
    · rw [hn] at h₂; cases h₂
  · exact hv hT

/-- **`vaLayout` fails only on a type or an encoding** (the premise of
`VaCallOut`'s type-only clause, decision 72, #1170): its only `none`s are
an argument type with no class (`vaClass`) or no chunk (`chunkOf`), and a
value that does not encode at its chunk (`Mem.encode`). The placement
(`vaNext`) and `vaArgsOf` are total, with no bound on the offsets or the
overflow area's size. So with every argument classed, chunked and
encoded, it lays them out from any offsets. -/
theorem vaLayout_isSome {T : Target} :
    ∀ {gp fp o : Nat} {xs : List VaArg}, (∀ x ∈ xs, ∃ k c bs, vaClass T x.ty = some k ∧ chunkOf T #[] x.ty = some c ∧
      Mem.encode c x.val = some bs) → ∃ r, vaLayout T gp fp o xs = some r
  | _, _, o, [], _ => ⟨([], o), rfl⟩
  | gp, fp, o, x :: xs, h => by
    obtain ⟨k, c, bs, hk, hc, he⟩ := h x (List.mem_cons_self ..)
    rcases hn : vaNext gp fp o k with ⟨pl, gp', fp', o'⟩
    obtain ⟨r, hr⟩ := vaLayout_isSome (gp := gp') (fp := fp') (o := o') (xs := xs)
      fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨_, by simp [vaLayout, hk, hc, he, hn, hr]; rfl⟩

/-- **C's snapshot of a type keeps its class** (`snapLens` replaces
variable lengths only, below the top constructor): `VaCallOut`'s
type-only clause reads the argument types, `internalVa` lays out their
snapshots, and the two agree on `vaClass`. -/
theorem vaClass_snapLens (T : Target) (a : Act) (m : Mem) (t : CType) : vaClass T (snapLens a m t) = vaClass T t := by
  cases t with
  | pointer q => obtain ⟨t', q', w⟩ := q; rfl
  | array e l => obtain ⟨t', q', w⟩ := e; rfl
  | atomic b sz al => rfl
  | function f => obtain ⟨⟨r, q, w⟩, ps, v, pr⟩ := f; rfl
  | _ => rfl

/-- And its chunk (`chunkOf`). -/
theorem chunkOf_snapLens (T : Target) (es : Array LeanCFrontend.Ast.EnumInfo) (a : Act) (m : Mem) (t : CType) : chunkOf T es (snapLens a m t) = chunkOf T es t := by
  have hp : ∀ (t' : CType) q' w, chunkOf T es (.pointer (.mk (snapLens a m t') q' w)) = chunkOf T es (.pointer (.mk t' q' w)) := by
    intro t' q' w
    cases t' with
    | function f => obtain ⟨⟨r, q, w⟩, ps, v, pr⟩ := f; rfl
    | pointer q₂ => obtain ⟨_, _, _⟩ := q₂; rfl
    | array e l => obtain ⟨_, _, _⟩ := e; rfl
    | atomic _ _ _ => rfl
    | _ => rfl
  have hap : ∀ (t' : CType) q' w sz al, chunkOf T es (.atomic (.pointer (.mk (snapLens a m t') q' w)) sz al) =
      chunkOf T es (.atomic (.pointer (.mk t' q' w)) sz al) := by
    intro t' q' w sz al
    cases t' with
    | function f => obtain ⟨⟨r, q, w⟩, ps, v, pr⟩ := f; rfl
    | pointer q₂ => obtain ⟨_, _, _⟩ := q₂; rfl
    | array e l => obtain ⟨_, _, _⟩ := e; rfl
    | atomic _ _ _ => rfl
    | _ => rfl
  cases t with
  | pointer q => obtain ⟨t', q', w⟩ := q; exact hp t' q' w
  | array e l => obtain ⟨_, _, _⟩ := e; rfl
  | atomic b sz al =>
    cases b with
    | pointer q => obtain ⟨t', q', w⟩ := q; exact hap t' q' w sz al
    | array e l => obtain ⟨_, _, _⟩ := e; rfl
    | atomic _ _ _ => rfl
    | function f => obtain ⟨⟨r, q, w⟩, ps, v, pr⟩ := f; rfl
    | _ => rfl
  | function f => obtain ⟨⟨r, q, w⟩, ps, v, pr⟩ := f; rfl
  | _ => rfl

/-- Arguments of no structure or union type have no padding layout to
check (`AggsLaidOut`). -/
theorem varAggs_args {n : Nat} {args : Array Ast.Expr}
    (h : ∀ x ∈ args.toList, ∀ c, x.ty.ty ≠ .composite c) : ¬ VarAggs n (args.toList.map (·.ty.ty)) := by
  rintro ⟨t, ht, c, rfl⟩
  obtain ⟨x, hx, hxt⟩ := List.mem_map.1 (List.mem_of_mem_drop ht)
  exact h x hx c hxt

theorem extVarAggs_args {L : Linked} {E : EnvSpec} {u₀ : Nat} {m : Mem} {args : Array Ast.Expr} {fty : FunType}
    {kids : List RExpr} (h : ∀ x ∈ args.toList, ∀ c, x.ty.ty ≠ .composite c) : ¬ ExtVarAggs L E u₀ m args fty kids :=
  fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv⟩ => varAggs_args h hv

theorem aggsLaidOut_args {T : Target} {cs : Array Composite} {es : Array LeanCFrontend.Ast.EnumInfo} {args : Array Ast.Expr}
    (h : ∀ x ∈ args.toList, ∀ c, x.ty.ty ≠ .composite c) : AggsLaidOut T cs es (args.toList.map (·.ty.ty)) := by
  intro t ht c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
  exact absurd hc (h x hx c)

/-- What a full expression that is not a value can do next. -/
def Next (L : Linked) (a : Act) (m : Mem) (r : RExpr) : Prop :=
  (∃ r'' m', Red ⟨L, a⟩ r m r'' m') ∨ RedInSlice L.target (L.enums a.unit) r ∨
    (∃ fn args fty gen ty kids, r = .op (.call fn args fty gen) ty kids ∧ (∀ x ∈ args.toList, noAbiTy L.target x.ty.ty = false) ∧
      (∀ x ∈ args.toList, ∀ c, x.ty.ty ≠ .composite c) ∧ noAbiTy L.target fty.ret.ty = false ∧
      (∀ x ∈ args.toList.drop fty.params.length, (vaClass L.target x.ty.ty).isSome ∧ (chunkOf L.target #[] x.ty.ty).isSome) ∧
      ∀ k ∈ kids, k.done.isSome) ∨
    (∃ ty nm fe, r = .op (.builtin .trap ⟨[]⟩ nm fe) ty []) ∨
    (∃ n ty kids, r = .op n ty kids ∧ (∀ k ∈ kids, k.done.isSome) ∧ AggNodeIn L.target (L.comps a.unit) (L.enums a.unit) n ty kids) ∨
    VolRedex L.target (L.enums a.unit) r

theorem holesL_zero : ∀ {ks : List RExpr}, holesL ks = 0 → ∀ k ∈ ks, k.holes = 0
  | [], _, _, hk => by cases hk
  | k :: ks, h, x, hx => by
    simp only [holesL] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact holesL_zero (by omega) x hx

theorem ge_red {m : Mem} {e : Ast.Expr} (h : GE L a e) : ∃ r'' m', Red ⟨L, a⟩ (.src e) m r'' m' := by
  cases h with
  | localVar hx => obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hx; exact ⟨_, _, .localVar hb⟩
  | globalVar hs => obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs; exact ⟨_, _, .globalVar hb⟩
  | stringLit hs => obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs; exact ⟨_, _, .stringLit hb⟩
  | intConst => exact ⟨_, _, .intConst⟩
  | floatConst ht hf hv => exact ⟨_, _, .floatConst ht hf hv⟩
  | sizeofType => exact ⟨_, _, .sizeofType⟩
  | alignofType => exact ⟨_, _, .alignofType⟩
  | node hk => exact ⟨_, _, .unfold hk⟩
  | vm hk => exact ⟨_, _, .vmUnfold hk⟩

/-- **Decomposition**: a full expression that is not a value has a
position (`Plug`) with a redex that can step, is of the slice, or is a
call with its operands evaluated. -/
theorem decomp (m : Mem) {e : RExpr} (he : GR L a e) (hh : e.holes = 0) (hd : e.done = none) :
    ∃ r, (∀ r', ∃ e', Plug e r r' e') ∧ Next L a m r := by
  induction he with
  | src h => exact ⟨_, fun _ => ⟨_, .here⟩, .inl (ge_red h)⟩
  | val => cases hd
  | loc => cases hd
  | hole => simp [RExpr.holes] at hh
  | @op n ty kids hn _ _ htk hvk ih =>
    have hz := holesL_zero (by simpa [RExpr.holes] using hh)
    by_cases hall : ∀ k ∈ kids, k.done.isSome
    · refine ⟨_, fun _ => ⟨_, .here⟩, ?_⟩
      rcases hn with hn | ⟨f, args, fty, g, rfl, ha, hac, hty, -, hva⟩ | ⟨nm, fe, rfl⟩ | hn | hn
      · exact .inr (.inl ⟨hall, hn⟩)
      · exact .inr (.inr (.inl ⟨f, args, fty, g, ty, kids, rfl, ha, hac, hty, hva, hall⟩))
      · exact .inr (.inr (.inr (.inl ⟨ty, nm, fe, by rw [htk _ _ rfl]⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨n, ty, kids, rfl, hall, aggOK_in hn kids⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (hn.volRedex (hvk hn) hall)))))
    · have : ∃ (i : Nat) (k : RExpr), kids[i]? = some k ∧ k.done = none := by
        apply Classical.byContradiction; intro hne; apply hall; intro k hk
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hk
        cases hkd : k.done with
        | none => exact absurd ⟨i, k, hi, hkd⟩ hne
        | some _ => rfl
      obtain ⟨i, k, hi, hkd⟩ := this
      have hmem := List.mem_of_getElem? hi
      obtain ⟨r, hr, hn'⟩ := ih k hmem (hz k hmem) hkd
      exact ⟨r, fun r' => by obtain ⟨k', hk'⟩ := hr r'; exact ⟨_, .kid hi hk'⟩, hn'⟩
  | @seqd n ty fp r _ _ ih =>
    cases hrd : r.done with
    | none =>
      obtain ⟨r₀, hr, hn'⟩ := ih (by simpa [RExpr.holes] using hh) hrd
      exact ⟨r₀, fun r' => by obtain ⟨e', h'⟩ := hr r'; exact ⟨_, .seqd h'⟩, hn'⟩
    | some _ => exact ⟨_, fun _ => ⟨_, .here⟩, .inr (.inl (by simp [RedInSlice, hrd]))⟩
  | pend _ _ => exact ⟨_, fun _ => ⟨_, .here⟩, .inr (.inl trivial)⟩

/-- **A read-modify-write in progress can go on**: at a pending store, a
redex of the slice; at a compound with its read held, a position in its
right operand (`decomp`) or, for `+=` or `-=` on a pointer to a VLA with
its index ready, in its element size, or the compound itself, which
gives the read up when a call is ready there (`Red.compoundDrop`,
`Red.vmCompoundDrop`), or has all its operands evaluated. -/
theorem rmw_next (m : Mem) {e N : RExpr} (he : GR L a e) (hh : e.holes = 0)
    (hN : ∀ r', ∃ e', Plug e N r' e') (hr : N.rmwHere = true) :
    ∃ r₀, (∀ r', ∃ e', Plug e r₀ r' e') ∧
      ((∃ r'' m', Red ⟨L, a⟩ r₀ m r'' m') ∨ RedInSlice L.target (L.enums a.unit) r₀ ∨
        (∃ ty nm fe, r₀ = .op (.builtin .trap ⟨[]⟩ nm fe) ty []) ∨
        (∃ n ty kids, r₀ = .op n ty kids ∧ (∀ k ∈ kids, k.done.isSome) ∧ AggNodeIn L.target (L.comps a.unit) (L.enums a.unit) n ty kids) ∨
        VolRedex L.target (L.enums a.unit) r₀) := by
  obtain ⟨e₀, hp₀⟩ := hN N
  have hgN := (plug_GR hp₀ he).1
  have hhN : N.holes = 0 := by have := hp₀.holes_le; omega
  cases N with
  | pend st r => exact ⟨_, hN, .inr (.inl trivial)⟩
  | op n ty kids =>
    simp only [RExpr.rmwHere, heldRead] at hr
    split at hr
    · rename_i p f₁ r bs
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hr
      cases hgN with
      | op hn _ hkids _ =>
      cases hrd : r.done with
      | none =>
        have hgr := hkids r (by simp)
        have hhr : r.holes = 0 := by simp [RExpr.holes, holesL] at hhN; omega
        obtain ⟨r₁, hr₁, hn₁⟩ := decomp m hgr hhr hrd
        have hlift : ∀ r', ∃ e', Plug e r₁ r' e' := fun r' => by
          obtain ⟨k', hk'⟩ := hr₁ r'
          obtain ⟨e', he'⟩ := hN (.op n ty [.loc p f₁, k', .val (.agg bs) []])
          exact ⟨e', CStep.Plug.trans he' (.kid (i := 1) rfl hk')⟩
        rcases hn₁ with hs | hin | ⟨fn, args, fty, g, ty₁, kids₁, rfl, -, -, -, -, hall⟩ | ht
        · exact ⟨r₁, hlift, .inl hs⟩
        · exact ⟨r₁, hlift, .inr (.inl hin)⟩
        · obtain ⟨k', hk'⟩ := hr₁ (.hole [])
          exact ⟨_, hN, .inl ⟨_, _, .compoundDrop hl (.inl ⟨fn, args, fty, g, ty₁, kids₁, _, _, hk', hall⟩)⟩⟩
        · exact ⟨r₁, hlift, .inr (.inr ht)⟩
      | some v =>
        refine ⟨_, hN, .inr (.inl ⟨?_, ?_⟩)⟩
        · intro k hk
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl <;> first | simp [hrd] | simp [RExpr.done]
        · rcases hn with hn | ⟨f, args, fty, _, rfl, -⟩ | ⟨nm, fe, rfl⟩ | hn | hn
          · exact hn
          · simp [compoundLhs] at hl
          · simp [compoundLhs] at hl
          · cases n <;> simp [compoundLhs] at hl <;> simp [AggOK] at hn
          · cases n <;> simp [compoundLhs] at hl <;> simp [VolOK] at hn
    · rename_i p f₁ y f₂ bs s
      cases n <;> simp at hr
      cases hgN with
      | op hn _ hkids _ =>
      cases hsd : s.done with
      | none =>
        have hgs := hkids s (by simp)
        have hhs : s.holes = 0 := by simp [RExpr.holes, holesL] at hhN; omega
        obtain ⟨r₁, hr₁, hn₁⟩ := decomp m hgs hhs hsd
        have hlift : ∀ r', ∃ e', Plug e r₁ r' e' := fun r' => by
          obtain ⟨k', hk'⟩ := hr₁ r'
          obtain ⟨e', he'⟩ := hN (.op _ ty [.loc p f₁, .val y f₂, .val (.agg bs) [], k'])
          exact ⟨e', CStep.Plug.trans he' (.kid (i := 3) rfl hk')⟩
        rcases hn₁ with hs | hin | ⟨fn, args, fty, g, ty₁, kids₁, rfl, -, -, -, -, hall⟩ | ht
        · exact ⟨r₁, hlift, .inl hs⟩
        · exact ⟨r₁, hlift, .inr (.inl hin)⟩
        · obtain ⟨k', hk'⟩ := hr₁ (.hole [])
          exact ⟨_, hN, .inl ⟨_, _, .vmCompoundDrop (.inl ⟨fn, args, fty, g, ty₁, kids₁, _, _, hk', hall⟩)⟩⟩
        · exact ⟨r₁, hlift, .inr (.inr ht)⟩
      | some v =>
        refine ⟨_, hN, .inr (.inl ⟨?_, ?_⟩)⟩
        · intro k hk
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl <;> first | simp [hsd] | simp [RExpr.done]
        · rcases hn with hn | ⟨f, args, fty, _, h, -⟩ | ⟨nm, fe, h⟩ | hn | hn
          · exact hn
          · cases h
          · cases h
          · simp [AggOK] at hn
          · simp [VolOK] at hn
    · cases hr
  | _ => simp [RExpr.rmwHere] at hr

/-- A structure or union node with its operands evaluated (`AggNodeIn`)
steps, or is undefined (`Step.exprAggUB`). -/
theorem agg_step {E : EnvSpec} {log : List Event} {e : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame}
    {m : Mem} {n : ExprNode} {ty : QualType} {kids : List RExpr} (hx : ¬ ExprConflict e)
    (hr : ∀ r', ∃ e', Plug e (.op n ty kids) r' e') (hall : ∀ k ∈ kids, k.done.isSome)
    (hin : AggNodeIn L.target (L.comps a.unit) (L.enums a.unit) n ty kids) :
    ∃ l s', Step L E log (.expr e c k a stk m) l s' := by
  by_cases hred : ∃ r'' m', Red ⟨L, a⟩ (.op n ty kids) m r'' m'
  · obtain ⟨r'', m', hred⟩ := hred
    obtain ⟨e', hp⟩ := hr r''
    obtain ⟨_, hp⟩ := hp.plugRed
    exact ⟨_, _, .exprStep hx hp hred⟩
  · obtain ⟨e', hp⟩ := hr (.op n ty kids)
    exact ⟨_, _, .exprAggUB hp hall hin .refl hred⟩

/-- **A volatile access with its operands evaluated** (`VolRedex`)
steps (`Step.vol`), or is undefined (`Step.volUB`, with no further
address revealed). -/
theorem vol_step {E : EnvSpec} {log : List Event} {e r : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame}
    {m : Mem} (hx : ¬ ExprConflict e) (hr : ∀ r', ∃ e', Plug e r r' e') (hv : VolRedex L.target (L.enums a.unit) r) :
    ∃ l s', Step L E log (.expr e c k a stk m) l s' := by
  by_cases hs : ∃ ev r'' m', VolStep L a r m ev r'' m'
  · obtain ⟨ev, r'', m', hs⟩ := hs
    obtain ⟨e', hp⟩ := hr r''
    exact ⟨_, _, .vol hx hp hs⟩
  · obtain ⟨e', hp⟩ := hr r
    exact ⟨_, _, .volUB hp hv (.reveal .refl) hs⟩

/-- A position of `Plug` is one of `Plug2`: the redex replaced at it by
`a`, and at the same position by any `b`. -/
theorem _root_.VerifiedCC.C.Plug.plug2 {e r a ea : RExpr} (h : Plug e r a ea) (b : RExpr) : ∃ eb, Plug2 e r a ea b eb := by
  induction h with
  | here => exact ⟨_, .here⟩
  | kid hk _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .kid hk h⟩
  | seqd _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .seqd h⟩
  | pend _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .pend h⟩

/-- **A volatile read-modify-write with its operands evaluated**
(`VolRMWRedex`) steps (`Step.volRMW`); or its read conflicts, within the
expression (`Step.volRMWReadConflictUB`) or with an `asm` operand
evaluated before (`Step.asmVolRMWConflictUB`,
`Step.asmVolRMWConflictTmpsUB`); or it has no step and is undefined
(`Step.volRMWUB`, with no further address revealed, after the read's
event if the read can be made). -/
theorem volRMW_step {E : EnvSpec} {log : List Event} {e r : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame}
    {m : Mem} (hx : ¬ ExprConflict e) (hr : ∀ r', ∃ e', Plug e r r' e') (hv : VolRMWRedex L.target (L.enums a.unit) r) :
    ∃ l s', Step L E log (.expr e c k a stk m) l s' := by
  by_cases hs : ∃ evs r'' m', VolRMW L.target (L.enums a.unit) (L.prog a.unit) r m evs r'' m'
  · obtain ⟨evs, r'', m', hs⟩ := hs
    obtain ⟨e', hp⟩ := hr r''
    obtain ⟨eR, hp₂⟩ := hp.plug2 (rmwAfterRead r'')
    by_cases hc : ExprConflict eR
    · exact ⟨_, _, .volRMWReadConflictUB hx hp₂ hs hc⟩
    · by_cases ha : c.asmConflict eR.touched
      · cases c with
        | asmOp info outs ins res i => exact ⟨_, _, .asmVolRMWConflictUB hx hp₂ hs ha⟩
        | tmps bs c => exact ⟨_, _, .asmVolRMWConflictTmpsUB hx hp₂ hs ha⟩
        | _ => simp [ExprCont.asmConflict] at ha
      · exact ⟨_, _, .volRMW hx hp₂ hs hc ha⟩
  · obtain ⟨e', hp⟩ := hr r
    have hevs : ∃ evs, VolRMWReadEvs L.target (L.enums a.unit) r m evs := by
      by_cases hrd : ∃ ev, VolRMWRead L.target (L.enums a.unit) r m ev
      · obtain ⟨ev, hrd'⟩ := hrd; exact ⟨_, .inl ⟨ev, hrd', rfl⟩⟩
      · exact ⟨_, .inr ⟨hrd, rfl⟩⟩
    obtain ⟨evs, hevs⟩ := hevs
    exact ⟨_, _, .volRMWUB hx hp hv (.reveal .refl) hevs hs⟩

/-- **Progress of a full expression**: one that is not a value steps. -/
theorem expr_step (E : EnvSpec) {log : List Event} {e : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame}
    {m : Mem} (hR : ∀ {u sym d body}, L.funDefIn u sym = some (d, body) → d.type.variadic = true →
      ∀ c, d.type.ret.ty.nonAtomic ≠ .composite c)
    (hF : ∀ {u sym d body}, L.funDefIn u sym = some (d, body) → d.type.variadic = true →
      (vaFixed L.target 0 vaGpEnd 0 (body.params.toList.map (vaTy (L.enums u) ·.incoming.ty.nonAtomic))).isSome = true)
    (hN : ∀ {u sym d body}, L.funDefIn u sym = some (d, body) → d.type.variadic = true →
      d.type.prototyped = true ∧ body.params.size = d.type.params.length)
    (hT : L.target.vaList = .sysvX86_64)
    (hP : ParamsNotComp L) (hPE : ParamsNotEnum L) (hPA : ParamsNotAtomicCplx L) (he : GR L a e) (hh : e.holes = 0) (hd : e.done = none) :
    ∃ l s', Step L E log (.expr e c k a stk m) l s' := by
  by_cases hx : ExprConflict e
  · exact ⟨_, _, .exprConflictUB hx⟩
  obtain ⟨r, hr, hn⟩ := decomp m he hh hd
  rcases hn with ⟨r'', m', hred⟩ | hin | ⟨fn, args, fty, _, ty, kids, rfl, ha, hac, hty, hva, hall⟩ | ⟨ty, nm, fe, rfl⟩ |
    ⟨n, ty, kids, rfl, hall, hin⟩ | hv
  · obtain ⟨e', hp⟩ := hr r''
    obtain ⟨_, hp⟩ := hp.plugRed
    exact ⟨_, _, .exprStep hx hp hred⟩
  · by_cases hred : ∃ r'' m', Red ⟨L, a⟩ r m r'' m'
    · obtain ⟨r'', m', hred⟩ := hred
      obtain ⟨e', hp⟩ := hr r''
      obtain ⟨_, hp⟩ := hp.plugRed
      exact ⟨_, _, .exprStep hx hp hred⟩
    · obtain ⟨e', hp⟩ := hr r
      exact ⟨_, _, .exprUB hp hin hred⟩
  · by_cases hrmw : e.rmwOpen = true
    · obtain ⟨N, hN, hrh⟩ := CStep.rmwOpen_pos hrmw
      obtain ⟨r₀, hr₀, hn₀⟩ := rmw_next m he hh hN hrh
      rcases hn₀ with ⟨r'', m', hred⟩ | hin | ⟨ty, nm, fe, rfl⟩ | ⟨n, ty, kids, rfl, hall, hin⟩ | hv
      · obtain ⟨e', hp⟩ := hr₀ r''
        obtain ⟨_, hp⟩ := hp.plugRed
        exact ⟨_, _, .exprStep hx hp hred⟩
      · by_cases hred : ∃ r'' m', Red ⟨L, a⟩ r₀ m r'' m'
        · obtain ⟨r'', m', hred⟩ := hred
          obtain ⟨e', hp⟩ := hr₀ r''
          obtain ⟨_, hp⟩ := hp.plugRed
          exact ⟨_, _, .exprStep hx hp hred⟩
        · obtain ⟨e', hp⟩ := hr₀ r₀
          exact ⟨_, _, .exprUB hp hin hred⟩
      · obtain ⟨e', hp⟩ := hr₀ (.hole [])
        exact ⟨_, _, .trap hx hp⟩
      · exact agg_step hx hr₀ hall hin
      · exact vol_step hx hr₀ hv
    by_cases hc : ∃ l s, CallStep L E log e c k a stk m l s
    · obtain ⟨l, s, hc⟩ := hc
      exact ⟨_, _, .call hx hc (by simpa using hrmw)⟩
    · obtain ⟨e', hp⟩ := hr (.hole [])
      exact ⟨_, _, .callUB hp (not_fltCallOut ha hty) (not_vaCallOut hR hF hN hT hva)
        ⟨Or.inl ⟨aggsLaidOut_args hac, extVarAggs_args hac, intVolAgg_none hP, intAtomicCplx_none hPA⟩, intEnumCall_none hPE⟩ hall hc (by simpa using hrmw)⟩
  · obtain ⟨e', hp⟩ := hr (.hole [])
    exact ⟨_, _, .trap hx hp⟩
  · exact agg_step hx hr hall hin
  · exact vol_step hx hr hv

end VerifiedCC.Proof.Progress
