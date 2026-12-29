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
  (`expr_step`);
* at `bf := true` (`GRAt`, BF-4b-ii-b), the same with bit-field
  designators, which as operands are only those of their accesses: an
  unevaluated designator unfolds, and an access of a bit-field with its
  designator settled and its other operands evaluated is a `BFRedex`
  (`bfRedex_of`), which steps or is undefined (`bf_step`); a full
  expression that is itself a designator is excluded by `expr_step`'s
  premise.

Owner: lane A.
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep

variable {L : Linked} {a : Act} {bf : Bool}

/-! ### `Red` keeps the invariant -/

/-! #### The premises on atomic operands and held reads (A5-3) -/

theorem atomOK_not_compound {T : Target} {es : Array EnumInfo} {n : ExprNode} (hl : (compoundLhs n).isSome)
    (h : AtomOK T es n) : False := by
  cases n <;> simp_all [compoundLhs, AtomOK]

theorem atomOK_not_vmStride {T : Target} {es : Array EnumInfo} {n : ExprNode} {sz} (hl : vmStride n = some sz)
    (h : AtomOK T es n) : False := by
  cases n <;> simp_all [vmStride, AtomOK]

/-- An evaluated expression has nothing left that `earlyOk` refuses. -/
theorem earlyOk_of_done {k : RExpr} (h : k.done.isSome) (c : Bool) : k.earlyOk c = true := by
  cases k <;> simp_all [RExpr.done, RExpr.earlyOk]

/-- A node's operands as `kidsOf` gives them: a compound assignment has two. -/
theorem heldOK_kidsOf {n : ExprNode} {es : List Ast.Expr} (hk : kidsOf n = some es) : HeldOK n (es.map .src) := by
  intro hl
  left
  cases n <;> simp [compoundLhs] at hl <;> simp [kidsOf] at hk <;> subst hk <;> simp

/-- A node's operands as `vmKids` gives them: `+=` on a pointer to a
variable length array has two. -/
theorem heldOK_vmKids {n : ExprNode} {es : List Ast.Expr} (hk : vmKids n = some es) : HeldOK n (es.map .src) := by
  intro hl
  left
  cases n <;> simp [compoundLhs] at hl <;> simp [vmKids] at hk <;> subst hk <;> simp

/-- No node of `vmKids` is an atomic operation. -/
theorem atomOK_not_vmKids {T : Target} {es : Array EnumInfo} {n : ExprNode} {ks} (hk : vmKids n = some ks)
    (h : AtomOK T es n) : False := by
  cases n <;> simp_all [vmKids, AtomOK]

/-- `HeldOK` when one operand steps: an operand that is not evaluated,
whose `earlyOk` the step keeps. -/
theorem HeldOK.set {n : ExprNode} {kids : List RExpr} {i : Nat} {k k' : RExpr} (h : HeldOK n kids)
    (hi : kids[i]? = some k) (hd : k.done = none) (he : k.earlyOk true = true → k'.earlyOk true = true) :
    HeldOK n (kids.set i k') := by
  intro hl
  rcases h hl with h | ⟨p, f, r, bs, rfl, hr⟩ | ⟨hv, k₁, k₂, s, rfl, h₁, h₂⟩ | ⟨hv, p, f, y, f₂, bs, s, rfl, hs⟩
  · left; simpa using h
  · right; left
    match i, hi with
    | 0, hi => simp at hi; subst hi; simp [RExpr.done] at hd
    | 1, hi => simp at hi; subst hi; exact ⟨p, f, k', bs, rfl, he hr⟩
    | 2, hi => simp at hi; subst hi; simp [RExpr.done] at hd
    | _ + 3, hi => simp at hi
  · right; right; left
    match i, hi with
    | 0, hi => simp at hi; subst hi; simp [hd] at h₁
    | 1, hi => simp at hi; subst hi; simp [hd] at h₂
    | 2, hi => exact ⟨hv, k₁, k₂, k', rfl, h₁, h₂⟩
    | _ + 3, hi => simp at hi
  · right; right; right
    match i, hi with
    | 0, hi | 1, hi | 2, hi => simp at hi; subst hi; simp [RExpr.done] at hd
    | 3, hi => simp at hi; subst hi; exact ⟨hv, p, f, y, f₂, bs, k', rfl, he hs⟩
    | _ + 4, hi => simp at hi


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

/-! #### `earlyOk` along the steps (A5-3) -/

theorem earlyOkList_set {c : Bool} : ∀ {ks : List RExpr} {i : Nat} {k k' : RExpr}, earlyOkList c ks = true → ks[i]? = some k →
    (k.earlyOk c = true → k'.earlyOk c = true) → earlyOkList c (ks.set i k') = true
  | [], _, _, _, _, hi, _ => by simp at hi
  | x :: ks, 0, k, k', h, hi, hk => by
    simp at hi; subst hi; simp only [earlyOkList, Bool.and_eq_true, List.set_cons_zero] at h ⊢; exact ⟨hk h.1, h.2⟩
  | x :: ks, i+1, k, k', h, hi, hk => by
    simp at hi; simp only [earlyOkList, Bool.and_eq_true, List.set_cons_succ] at h ⊢; exact ⟨h.1, earlyOkList_set h.2 hi hk⟩

theorem earlyOkList_mem {c : Bool} : ∀ {ks : List RExpr}, earlyOkList c ks = true → ∀ k ∈ ks, k.earlyOk c = true
  | [], _, _, hk => by simp at hk
  | x :: ks, h, k, hk => by
    simp only [earlyOkList, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hk with rfl | hk
    · exact h.1
    · exact earlyOkList_mem h.2 k hk

theorem heldRead_of_none {n : ExprNode} (h : compoundLhs n = none) (kids : List RExpr) : heldRead n kids = false := by
  unfold heldRead; split
  · simp [h]
  · split
    · simp [compoundLhs] at h
    · rfl
  · rfl

theorem earlyOk_op_set {n : ExprNode} {ty : QualType} {kids : List RExpr} {i : Nat} {k k' : RExpr}
    (hn : ∀ x st, n ≠ .compoundLit x st) (hvm : VmSzOK n)
    (h : (RExpr.op n ty kids).earlyOk true = true) (hi : kids[i]? = some k)
    (hk : k.earlyOk true = true → k'.earlyOk true = true) : (RExpr.op n ty (kids.set i k')).earlyOk true = true := by
  cases n
  case vmPtrCompoundAssign =>
    simp only [RExpr.earlyOk, Bool.and_eq_true, vmStride, Option.all_some, Bool.or_eq_true, List.length_set] at h ⊢
    exact ⟨⟨h.1.1, earlyOkList_set h.1.2 hi hk⟩, .inr (hvm _ rfl)⟩
  case builtin b args nm fe =>
    cases b
    case alloca o₁ o₂ =>
      cases o₁ <;> cases o₂ <;> simp only [RExpr.earlyOk, Bool.and_eq_true, Bool.true_and] at h ⊢
      all_goals first | exact earlyOkList_set h hi hk | exact ⟨⟨h.1.1, earlyOkList_set h.1.2 hi hk⟩, by simp [vmStride]⟩ | simp_all [liftThrough, liftSeqd, vmKids]
    all_goals (simp only [RExpr.earlyOk, Bool.and_eq_true, Bool.true_and] at h ⊢
               exact ⟨⟨h.1.1, earlyOkList_set h.1.2 hi hk⟩, by simp [vmStride]⟩)
  all_goals first
    | (exact absurd rfl (hn _ _))
    | (simp only [RExpr.earlyOk, Bool.and_eq_true, Bool.true_and] at h ⊢
       first
       | exact earlyOkList_set h hi hk
       | exact ⟨⟨h.1.1, earlyOkList_set h.1.2 hi hk⟩, by simp only [vmStride, Option.all_some, heldRead_of_none (n := .vmPtrAdd ..) rfl, heldRead_of_none (n := .vmPtrDiff ..) rfl, heldRead_of_none (n := .vmPtrIncDec ..) rfl, List.length_set] at h ⊢; first | exact h.2 | exact Or.inr (hvm _ rfl)⟩
       | skip)

theorem earlyOkList_map_src {c : Bool} : ∀ es : List Ast.Expr, earlyOkList c (es.map RExpr.src) = exprListEarlyOk c es
  | [] => rfl
  | e :: es => by simp only [List.map_cons, earlyOkList, RExpr.earlyOk, exprListEarlyOk, earlyOkList_map_src es]

theorem earlyOk_unfold {n : ExprNode} {ty : QualType} {es : List Ast.Expr} (hk : kidsOf n = some es)
    (h : nodeEarlyOk true n = true) : (RExpr.op n ty (es.map .src)).earlyOk true = true := by
  cases n <;> simp [kidsOf] at hk
  case builtin b args nm fe =>
    cases b
    case alloca o₁ o₂ =>
      cases o₁ <;> cases o₂ <;> simp [nodeEarlyOk] at h
      simp [builtinKids] at hk; obtain ⟨-, rfl⟩ := hk
      simp_all [RExpr.earlyOk, earlyOkList_map_src]
    all_goals simp [nodeEarlyOk] at h
  all_goals first
    | (simp [nodeEarlyOk] at h; done)
    | (subst hk; simp_all [RExpr.earlyOk, earlyOkList, nodeEarlyOk, exprEarlyOk, liftThrough, liftSeqd, seqRestEarlyOk,
        vmKids, vmStride, earlyOkList_map_src, exprListEarlyOk]; done)
    | skip

theorem red_earlyOk {L : Linked} {a : Act} {X : Ctx} {r r' : RExpr} {m m' : Mem} (h : Red X r m r' m') (hg : GRAt L a bf r)
    (hr : r.earlyOk true = true) : r'.earlyOk true = true := by
  induction h with
  | unfold hk =>
    cases hg with
    | src he => cases he with
      | node _ => exact earlyOk_unfold hk hr
      | bitField => exact earlyOk_unfold hk hr
      | vm hk' => rw [kidsOf_of_vmKids hk'] at hk; cases hk
      | _ => simp [kidsOf] at hk
  | litStart | litStartAgg => cases hg with | src he => cases he with | node hk => simp [kidsOf] at hk | vm hk => simp [vmKids] at hk
  | litPick | litZero | litHold | litStore | litZeroAgg | litString | litPickBF | litZeroBF | litStoreBF | litBFIndet =>
    cases hg with | op hn => simp [NodeOK, NodeInSlice, AggOK, VolOK, AtomOK] at hn
  | allocaUnfold hb =>
    cases hb
    cases hg with
    | src he => cases he with | node hk' => simp [kidsOf, builtinKids, bitWidthOk] at hk' | vm hk' => simp [vmKids] at hk'
  | pendLift _ hi =>
    cases hg with
    | op hn _ _ _ _ _ hvm =>
      simp only [RExpr.earlyOk]
      refine earlyOk_op_set (fun x st h => ?_) hvm hr hi (fun h => h)
      subst h; simp [NodeOK, NodeInSlice, AggOK, VolOK, AtomOK] at hn
    | bfd =>
      simp only [RExpr.earlyOk]
      exact earlyOk_op_set (fun x st h => by cases h) (fun _ h => by simp [vmStride] at h) hr hi (fun h => h)
  | @compoundRead n _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl _ _ _ hre =>
    cases hg with
    | op _ _ _ _ _ _ hvm =>
      cases n <;> simp [compoundLhs] at hl
      all_goals first
        | (simp_all [RExpr.earlyOk, earlyOkList, liftThrough]; done)
        | (simp only [RExpr.earlyOk, earlyOkList, Bool.and_eq_true, vmStride, Option.all_some, Option.all_none,
             Bool.or_eq_true] at hr ⊢
           refine ⟨⟨hr.1.1, by simp_all [RExpr.earlyOk]⟩, ?_⟩
           first | trivial | rfl | exact .inr (hvm _ rfl))
  | @compoundDrop n _ _ _ _ _ _ hl =>
    cases hg with
    | op _ _ _ _ _ _ hvm =>
      cases n <;> simp [compoundLhs] at hl
      all_goals first
        | (simp_all [RExpr.earlyOk, earlyOkList, liftThrough]; done)
        | (simp only [RExpr.earlyOk, earlyOkList, Bool.and_eq_true, vmStride, Option.all_some, Option.all_none,
             Bool.or_eq_true] at hr ⊢
           refine ⟨⟨hr.1.1, by simp_all [RExpr.earlyOk]⟩, ?_⟩
           first | trivial | rfl | exact .inr (hvm _ rfl))
  | @vmUnfold n _ _ _ _ _ hk =>
    cases n <;> simp [vmKids] at hk <;> subst hk <;>
      simp_all [RExpr.earlyOk, earlyOkList, exprEarlyOk, nodeEarlyOk, vmKids, vmStride, liftThrough, heldRead]
  | @vmStride n _ _ _ _ _ _ _ hk =>
    cases hg with
    | op _ _ _ _ _ _ hvm =>
    have := hvm _ hk
    cases n <;> simp [vmStride] at hk <;> subst hk <;>
      simp_all [RExpr.earlyOk, earlyOkList, vmStride, vmKids, liftThrough, heldRead, exprEarlyOk]
  | vmCompoundStrideHeld | vmCompoundStride | vmIncDecStride =>
    simp_all [RExpr.earlyOk, earlyOkList, vmStride, vmKids, liftThrough, heldRead, compoundLhs, earlyOk_of_done]
  | vmCompoundDrop =>
    cases hg with
    | op _ _ _ _ _ _ hvm =>
      simp only [RExpr.earlyOk, earlyOkList, Bool.and_eq_true, vmStride, Option.all_some, Bool.or_eq_true] at hr ⊢
      exact ⟨⟨hr.1.1, by simp_all [RExpr.earlyOk]⟩, .inr (hvm _ rfl)⟩
  | _ =>
    first
    | rfl
    | (simp_all [RExpr.earlyOk, earlyOkList]; done)
    | (simp_all [RExpr.earlyOk, earlyOkList, liftSeqd, seqRestEarlyOk, liftThrough, vmKids, vmStride] <;>
        (try split) <;> simp_all [RExpr.earlyOk]; done)
    | skip

theorem earlyOk_op_kid {n : ExprNode} {ty : QualType} {kids : List RExpr} {k : RExpr}
    (hn : ∀ x st, n ≠ .compoundLit x st) (h : (RExpr.op n ty kids).earlyOk true = true) (hk : k ∈ kids) :
    k.earlyOk true = true := by
  have hl : earlyOkList true kids = true := by
    cases n
    case compoundLit => exact absurd rfl (hn _ _)
    case builtin b args nm fe =>
      cases b
      case alloca o₁ o₂ =>
        cases o₁ <;> cases o₂ <;> simp only [RExpr.earlyOk, Bool.and_eq_true, Bool.true_and] at h
        all_goals first | exact h | exact h.1.2
      all_goals (simp only [RExpr.earlyOk, Bool.and_eq_true] at h; exact h.1.2)
    all_goals (simp only [RExpr.earlyOk, Bool.and_eq_true, Bool.true_and] at h; first | exact h | exact h.1.2)
  exact earlyOkList_mem hl k hk

theorem AtomOK.not_earlyOk {T : Target} {es : Array EnumInfo} {n : ExprNode} {ty : QualType} {kids : List RExpr}
    (h : AtomOK T es n) (c : Bool) : (RExpr.op n ty kids).earlyOk c = false := by
  cases n <;> simp_all [AtomOK, RExpr.earlyOk, liftThrough, vmKids, liftSeqd]

theorem GRAt.not_compoundLit {L : Linked} {a : Act} {n : ExprNode} {ty : QualType} {kids : List RExpr} (h : GRAt L a bf (.op n ty kids)) :
    ∀ x st, n ≠ .compoundLit x st := by
  intro x st he; subst he
  cases h with | op hn => simp [NodeOK, NodeInSlice, AggOK, VolOK, AtomOK] at hn

/-- What remains of an expression with an atomic operation ready in it
has an atomic operation (`earlyOk` refuses it). -/
theorem plug_atomic_earlyOk {L : Linked} {a : Act} {e r' e' : RExpr} {n : ExprNode} {ty : QualType} {kids : List RExpr}
    (h : Plug e (.op n ty kids) r' e') (he : GRAt L a bf e) (hn : AtomOK L.target (L.enums a.unit) n) :
    e.earlyOk true = false := by
  generalize hr : RExpr.op n ty kids = r at h
  induction h with
  | here => subst hr; exact hn.not_earlyOk _
  | kid hi _ ih =>
    cases he with
    | op hn hseq hkids htk hvk hat hvm hho hbk =>
      have hk := List.mem_of_getElem? hi
      cases hv : RExpr.earlyOk true (.op _ _ _)
      · rfl
      · have := earlyOk_op_kid (GRAt.not_compoundLit (.op hn hseq hkids htk hvk hat hvm hho hbk)) hv hk
        rw [ih (hkids _ hk) hr] at this; cases this
    | bfd _ _ _ hk₀ =>
      have hk := List.mem_of_getElem? hi
      cases hv : RExpr.earlyOk true (.op _ _ _)
      · rfl
      · have := earlyOk_op_kid (fun x st h => by cases h) hv hk
        simp only [List.mem_singleton] at hk; subst hk
        rw [ih hk₀ hr] at this; cases this
  | seqd _ ih => cases he with | seqd _ h => simpa [RExpr.earlyOk] using ih h hr
  | pend _ ih => cases he with | pend h => simpa [RExpr.earlyOk] using ih h hr

theorem plug_earlyOk {L : Linked} {a : Act} {e r r' e' : RExpr} (h : Plug e r r' e') (he : GRAt L a bf e)
    (hr : r.earlyOk true = true → r'.earlyOk true = true) (h₀ : e.earlyOk true = true) : e'.earlyOk true = true := by
  induction h with
  | here => exact hr h₀
  | kid hi _ ih =>
    cases he with
    | op hn hseq hkids htk hvk hat hvm hho hbk =>
      have hg : GRAt L a bf (.op _ _ _) := .op hn hseq hkids htk hvk hat hvm hho hbk
      exact earlyOk_op_set hg.not_compoundLit hvm h₀ hi
        (ih (hkids _ (List.mem_of_getElem? hi)) hr)
    | bfd _ _ _ hk₀ =>
      have hk := List.mem_of_getElem? hi
      simp only [List.mem_singleton] at hk; subst hk
      exact earlyOk_op_set (fun x st h => by cases h) (fun _ h => by simp [vmStride] at h) h₀ hi (ih hk₀ hr)
  | seqd _ ih => cases he with | seqd _ h => simpa [RExpr.earlyOk] using ih h hr (by simpa [RExpr.earlyOk] using h₀)
  | pend _ ih => cases he with | pend h => simpa [RExpr.earlyOk] using ih h hr (by simpa [RExpr.earlyOk] using h₀)

theorem Plug.done_none {e r r' e' : RExpr} (h : Plug e r r' e') (hr : r.done = none) : e.done = none := by
  cases h <;> simp_all [RExpr.done]

theorem red_GR {r r' : RExpr} {m m' : Mem} (h : Red ⟨L, a⟩ r m r' m') (hr : GRAt L a bf r) : GRAt L a bf r' := by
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
      | node hk' hn hes hseq hvk hat hvm hbk =>
        rw [hk] at hk'; cases hk'
        refine .op hn hseq (fun k hk => ?_) (fun _ _ h => ?_) hvk hat hvm (heldOK_kidsOf hk) hbk
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
          exact .src (hes e he)
        · subst h; simp [kidsOf, builtinKids] at hk; subst hk; rfl
      | vm hk' => rw [kidsOf_of_vmKids hk'] at hk; cases hk
      | bitField hb hd hlv hx => simp [kidsOf] at hk; subst hk; exact .bfd hb hd (.src hlv) (.src hx)
  | vmUnfold hk =>
    cases hr with
    | src he =>
      cases he with
      | node hk' => rw [kidsOf_of_vmKids hk] at hk'; cases hk'
      | vm hk' hn hes hseq hvm hbk =>
        rw [hk] at hk'; cases hk'
        refine .op hn hseq (fun k hk' => ?_) (fun _ _ h => by subst h; simp [vmKids] at hk)
          (fun hv => by rcases volOK_cases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [vmKids] at hk)
          (fun hv => (atomOK_not_vmKids hk hv).elim) hvm (heldOK_vmKids hk)
          (fun h => ⟨BfKids.of_none (nob_map_src (hbk h).1), (hbk h).2⟩)
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk'
        exact .src (hes e he)
      | _ => simp [vmKids] at hk
  | allocaUnfold hb =>
    cases hb
    cases hr with
    | src he => cases he with | node hk' => simp [kidsOf, builtinKids, bitWidthOk] at hk' | vm hk' => simp [vmKids] at hk'
  | @vmStride n _ sz _ _ _ _ _ hk =>
    cases hr with
    | op hn hseq hks htr _ _ hvm _ hbk =>
      have hsz : sz ∈ seqRest n := by cases n <;> simp [vmStride] at hk <;> simp [seqRest, hk]
      refine .op hn hseq (fun k hk' => ?_) (fun _ _ h => by subst h; simp [vmStride] at hk)
        (fun hv => by rcases volOK_cases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [vmStride] at hk)
        (fun hv => (atomOK_not_vmStride hk hv).elim) hvm
        (fun hl => by
          cases n <;> simp [vmStride] at hk <;> simp [compoundLhs] at hl
          exact .inr (.inr (.inl ⟨⟨_, _, _, _, rfl⟩, _, _, _, rfl, rfl, rfl⟩)))
        (fun h => ⟨BfKids.of_none (nob_cons not_bfd_val (nob_cons not_bfd_val (nob_cons ((hbk h).2 _ hsz) nob_nil))), (hbk h).2⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
      rcases hk' with rfl | rfl | rfl
      · exact hks _ (by simp)
      · exact hks _ (by simp)
      · exact .src (hseq _ hsz)
  | vmCompoundStride hk₁ hk₂ =>
    cases hr with
    | op hn hseq hks htr _ _ hvm _ hbk =>
      refine .op hn hseq (fun k hk' => ?_) (fun _ _ h => by cases h) (fun hv => by simp [VolOK] at hv)
        (hho := fun _ => .inr (.inr (.inl ⟨⟨_, _, _, _, rfl⟩, _, _, _, rfl, hk₁, hk₂⟩)))
        (hbk := fun h => ⟨BfKids.of_none (nob_cons (not_bfd_of_done hk₁) (nob_cons (not_bfd_of_done hk₂)
          (nob_cons ((hbk h).2 _ (by simp [seqRest])) nob_nil))), (hbk h).2⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
      rcases hk' with rfl | rfl | rfl
      · exact hks _ (by simp)
      · exact hks _ (by simp)
      · exact .src (hseq _ (by simp [seqRest]))
  | vmCompoundStrideHeld =>
    cases hr with
    | op hn hseq hks htr _ _ hvm _ hbk =>
      refine .op hn hseq (fun k hk' => ?_) (fun _ _ h => by cases h) (fun hv => by simp [VolOK] at hv)
        (hho := fun _ => .inr (.inr (.inr ⟨⟨_, _, _, _, rfl⟩, _, _, _, _, _, _, rfl, hvm _ rfl⟩)))
        (hbk := fun h => ⟨BfKids.of_none (nob_cons not_bfd_loc (nob_cons not_bfd_val (nob_cons not_bfd_val
          (nob_cons ((hbk h).2 _ (by simp [seqRest])) nob_nil)))), (hbk h).2⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
      rcases hk' with rfl | rfl | rfl | rfl
      · exact .loc
      · exact .val
      · exact .val
      · exact .src (hseq _ (by simp [seqRest]))
  | vmCompoundDrop =>
    cases hr with
    | op hn hseq hkids _ _ _ hvm hho hbk =>
      refine .op hn hseq (fun x hx => hkids x ?_) (fun _ _ h => by cases h) (fun hv => by simp [VolOK] at hv)
        (hho := fun hl => by
          rcases hho hl with h | ⟨_, _, _, _, h, -⟩ | ⟨-, _, _, _, h, -⟩ | ⟨-, _, _, _, _, _, _, h, -⟩
          · simp at h
          · simp at h
          · simp at h
          · cases h; exact .inr (.inr (.inl ⟨⟨_, _, _, _, rfl⟩, _, _, _, rfl, rfl, rfl⟩)))
        (hbk := fun h => ⟨BfKids.of_none (fun x hx => (hbk h).1.all_of_notAcc (by simp [BfAcc]) x (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with h | h | h <;> simp [h])), (hbk h).2⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h | h <;> simp [h]
  | vmCompoundHeld _ _ _ _ ih =>
    cases hr with
    | op hn hseq _ _ _ _ _ _ hbk =>
      exact ih (.op hn hseq (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> first | exact .loc | exact .val) (fun _ _ h => by cases h) (fun hv => by simp [VolOK] at hv)
        (hho := fun _ => .inr (.inr (.inl ⟨⟨_, _, _, _, rfl⟩, _, _, _, rfl, rfl, rfl⟩)))
        (hbk := fun h => ⟨BfKids.of_none (nob_cons not_bfd_loc (nob_cons not_bfd_val (nob_cons not_bfd_val nob_nil))), (hbk h).2⟩))
  | vmIncDecStride =>
    cases hr with
    | op hn hseq hks htr _ _ _ _ hbk =>
      refine .op hn hseq (fun k hk' => ?_) (fun _ _ h => by cases h) (fun hv => by simp [VolOK] at hv)
        (hbk := fun h => ⟨BfKids.of_none (nob_cons (not_bfd_of_done ‹_›) (nob_cons ((hbk h).2 _ (by simp [seqRest])) nob_nil)), (hbk h).2⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
      rcases hk' with rfl | rfl
      · exact hks _ (by simp)
      · exact .src (hseq _ (by simp [seqRest]))
  | vlaBoundL =>
    cases hr with
    | op _ hseq _ _ _ _ _ _ hbk =>
      exact .seqd (fun _ _ h => by cases h) (.src (hseq _ (by simp [seqRest])))
        (fun h => (hbk h).2 _ (by simp [seqRest]))
  | vlaBoundR | vmPtrCompound | vmPtrIncDec => exact .val
  | logAndL =>
    cases hr with
    | op _ hseq _ _ _ _ _ _ hbk =>
      split
      · exact .seqd (fun _ _ h => by cases h) (.src (hseq _ (by simp [seqRest]))) (fun h => (hbk h).2 _ (by simp [seqRest]))
      · exact .val
  | logOrL =>
    cases hr with
    | op _ hseq _ _ _ _ _ _ hbk =>
      split
      · exact .val
      · exact .seqd (fun _ _ h => by cases h) (.src (hseq _ (by simp [seqRest]))) (fun h => (hbk h).2 _ (by simp [seqRest]))
  | @condL c t e _ _ _ _ b _ =>
    cases hr with
    | op _ hseq _ _ _ _ _ _ hbk =>
      exact .seqd (fun _ _ h => by cases h) (.src (hseq _ (by cases b <;> simp [seqRest])))
        (fun h => (hbk h).2 _ (by cases b <;> simp [seqRest]))
  | commaL =>
    cases hr with
    | op _ hseq _ _ _ _ _ _ hbk =>
      exact .seqd (fun _ _ h => by cases h) (.src (hseq _ (by simp [seqRest])))
        (fun h => (hbk h).2 _ (by simp [seqRest]))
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
  | litPick | litZero | litDone | litHold | litStore => cases hr with | op hn => simp [NodeOK, NodeInSlice, AggOK, VolOK, AtomOK] at hn
  | litEval => cases hr with | seqd hn => exact absurd rfl (hn _ _)
  | litZeroAgg | litString => cases hr with | op hn => simp [NodeOK, NodeInSlice, AggOK, VolOK, AtomOK] at hn
  | litPickBF | litZeroBF | litStoreBF | litBFIndet => cases hr with | op hn => simp [NodeOK, NodeInSlice, AggOK, VolOK, AtomOK] at hn
  | vaStart | vaEnd | vaCopy | vaArgReg | vaArgOvf | vaArgSse | vaArgSseOvf => exact .val
  | intPtrAdd | loadNullptr | assignNullptr | cmpNullptr | loadAgg | assignAgg | memberVal | memberValAgg | castAgg => exact .val
  | bfLoad | bfAssign | bfAssignIndet | bfCompound | bfFCompound | bfIncDec => exact .val
  | vlaSizeof | vmPtrAdd | vmPtrDiff => exact .val
  | defer => exact .pend .val
  | pendFire => cases hr with | pend h => exact h
  | @pendLift _ _ _ i _ _ _ _ hi =>
    cases hr with
    | op hn hseq hkids htk hvk hat hvm hho hbk =>
      have hk := hkids _ (List.mem_of_getElem? hi)
      cases hk with
      | pend hk =>
        refine .pend (.op hn hseq (fun x hx => ?_) (fun _ _ h => ?_)
          (fun hv => VolKids.set (hvk hv) hi IsLv.of_pend id) (fun hv => AtomKids.set (hat hv) hi IsLv.of_pend id) hvm
          (hho.set hi rfl id) (fun h => ⟨(hbk h).1.set hi id id, (hbk h).2⟩))
        · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
          · exact hkids x hx
          · exact hk
        · have := htk _ _ h; subst this; cases hi
    | bfd hb hd hlv hk =>
      rcases i with _ | i
      · simp at hi; subst hi
        cases hk with
        | pend hk => exact .pend (.bfd hb hd hlv.of_pend hk)
      · simp at hi
  | pendLiftSeqd => cases hr with | seqd hn h hbs => cases h with | pend h => exact .pend (.seqd hn h hbs)
  | compoundRead hl _ _ _ hre =>
    cases hr with
    | op hn hseq hkids _ _ _ hvm _ hbk =>
      refine .op hn hseq (fun x hx => ?_) (fun _ _ h => by subst h; simp [compoundLhs] at hl) (fun hv => by rcases volOK_cases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [compoundLhs] at hl)
        (fun hv => (atomOK_not_compound (by simp [hl]) hv).elim) hvm (fun _ => .inr (.inl ⟨_, _, _, _, rfl, hre⟩))
        (fun h => ⟨BfKids.of_none (nob_cons not_bfd_loc (nob_cons ((hbk h).1.tail _ (by simp)) (nob_cons not_bfd_val nob_nil))), (hbk h).2⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact .loc
      · exact hkids _ (by simp)
      · exact .val
  | compoundDrop hl =>
    cases hr with
    | op hn hseq hkids _ _ _ hvm _ hbk =>
      refine .op hn hseq (fun x hx => hkids x ?_) (fun _ _ h => by subst h; simp [compoundLhs] at hl) (fun hv => by rcases volOK_cases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [compoundLhs] at hl)
        (fun hv => (atomOK_not_compound (by simp [hl]) hv).elim) hvm
        (hbk := fun h => ⟨BfKids.of_none (fun x hx => (hbk h).1.all_of_long (by simp) x (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with h | h <;> simp [h])), (hbk h).2⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h <;> simp [h]
  | compoundHeld hl _ _ _ _ ih =>
    cases hr with
    | op hn hseq _ _ _ _ hvm _ hbk =>
      exact ih (.op hn hseq (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> first | exact .loc | exact .val) (fun _ _ h => by subst h; simp [compoundLhs] at hl)
        (fun hv => by rcases volOK_cases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [compoundLhs] at hl)
        (fun hv => (atomOK_not_compound (by simp [hl]) hv).elim) hvm
        (hbk := fun h => ⟨BfKids.of_none (nob_cons not_bfd_loc (nob_cons not_bfd_val nob_nil)), (hbk h).2⟩))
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

/-- A redex is not evaluated. -/
theorem red_done {X : Ctx} {r r' : RExpr} {m m' : Mem} (h : Red X r m r' m') : r.done = none := by
  cases h <;> rfl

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

/-! ### Atomics (A5-3)

`GR` admits the atomic operations of `AtomOK`: no
compare-exchange. With their operands of the shape `AtomKids` keeps,
evaluated, they are `AtomicRedex`es (`AtomOK.atomicRedex`). -/

theorem GRAt.not_cas {obj ex des weak so fo bfl wb ty kids} (h : GRAt L a bf (.op (.atomicCompareExchange obj ex des weak so fo bfl wb) ty kids)) :
    False := by
  cases h with
  | op hok => rcases hok with hok | ⟨_, _, _, _, hok, -⟩ | ⟨_, _, hok⟩ | hok | hok | hok <;> simp_all [NodeInSlice, AggOK, VolOK, AtomOK]

/-- Computing a read-modify-write's new value keeps the memory
invariants (`Pres`): conversions and pointer arithmetic. -/
theorem atomicRMWNew_pres {T : Target} {P : LeanCFrontend.Ast.Program} {A : CType} {op : AtomicRMWOp} {m m' : Mem}
    {x y z : Val} (h : AtomicRMWNew T P A op m x y m' z) : Pres m m' := by
  cases h with
  | arith h₁ _ _ h₂ => exact (conv_pres h₁).trans (conv_pres h₂)
  | nand h₁ _ _ _ h₂ => exact (conv_pres h₁).trans (conv_pres h₂)
  | farith _ h₁ _ h₂ => exact (conv_pres h₁).trans (conv_pres h₂)
  | ptrAdd _ => exact commitAdd_pres _ _ _
  | ptrAddr h₁ h₂ => exact (conv_pres h₁).trans (conv_pres h₂)

/-- An atomic step of `GR` (no compare-exchange, `GRAt.not_cas`) keeps the
memory invariants, as the ordinary accesses it is made of do. -/
theorem atomicStep_pres {r r' : RExpr} {m m' : Mem} {acc : AtomicAcc} (h : AtomicStep ⟨L, a⟩ r m acc r' m')
    (hg : GRAt L a bf r) : Pres m m' := by
  cases h with
  | load _ _ hl => exact loadV_pres hl
  | store _ _ _ hs => exact store_pres hs
  | exchange _ _ hr => exact (loadV_pres hr.1).trans (store_pres hr.2)
  | rmw _ _ hn hr => exact (loadV_pres hr.1).trans ((atomicRMWNew_pres hn).trans (store_pres hr.2))
  | casOk | casOkWB | casFail => exact hg.not_cas.elim
  | fence | signalFence => exact Pres.refl _

theorem atomicStep_val {X : Ctx} {r r' : RExpr} {m m' : Mem} {acc : AtomicAcc} (h : AtomicStep X r m acc r' m') :
    ∃ v fp, r' = .val v fp := by
  cases h <;> exact ⟨_, _, rfl⟩

theorem atomicStep_done {X : Ctx} {r r' : RExpr} {m m' : Mem} {acc : AtomicAcc} (h : AtomicStep X r m acc r' m') :
    r.done = none := by
  cases h <;> rfl

theorem atomicStep_not_isLv {X : Ctx} {r r' : RExpr} {m m' : Mem} {acc : AtomicAcc} (h : AtomicStep X r m acc r' m') :
    ¬ IsLv r := by
  intro hl; cases h <;> cases hl

theorem hitEv_pres {r : RExpr} {acc : AtomicAcc} {m m' : Mem} {ev : Event} (h : HitEv L a r acc m ev m') : Pres m m' := by
  cases h with
  | load _ hr hv | store _ hr hv | casFail hr hv => exact (reveal_pres hr).trans (volAbi_pres hv)
  | exchange _ hr h₁ h₂ | rmw hr h₁ h₂ | casOk hr h₁ h₂ =>
    exact (reveal_pres hr).trans ((volAbi_pres h₁).trans (volAbi_pres h₂))

theorem atomicVolStep_pres {r r' : RExpr} {m m' : Mem} {ev : Event} (h : AtomicVolStep L a r m ev r' m')
    (hg : GRAt L a bf r) : Pres m m' := by
  cases h with
  | load _ hs hr hv | store _ hs hr hv => exact (atomicStep_pres hs hg).trans ((reveal_pres hr).trans (volAbi_pres hv))
  | exchange _ hs hr h₁ h₂ =>
    exact (atomicStep_pres hs hg).trans ((reveal_pres hr).trans ((volAbi_pres h₁).trans (volAbi_pres h₂)))
  | hitLoad hs _ he | hitStore hs _ he | hitExchange hs _ he | hitRMW hs _ he =>
    exact (atomicStep_pres hs hg).trans (hitEv_pres he)
  | hitCas => exact hg.not_cas.elim

theorem atomicVolStep_val {r r' : RExpr} {m m' : Mem} {ev : Event} (h : AtomicVolStep L a r m ev r' m') :
    ∃ v fp, r' = .val v fp := by
  cases h with
  | load _ hs | store _ hs | exchange _ hs => exact atomicStep_val hs
  | hitLoad hs | hitStore hs | hitExchange hs | hitRMW hs | hitCas hs => exact atomicStep_val hs

theorem atomicVolStep_done {r r' : RExpr} {m m' : Mem} {ev : Event} (h : AtomicVolStep L a r m ev r' m') :
    r.done = none := by
  cases h <;> rfl

theorem atomicVolStep_not_isLv {r r' : RExpr} {m m' : Mem} {ev : Event} (h : AtomicVolStep L a r m ev r' m') :
    ¬ IsLv r := by
  intro hl; cases h <;> cases hl

/-- An atomic operation of `GR` with its operands evaluated: its object
operand a designator, its value operand a value, and an `AtomicRedex`. -/
theorem AtomOK.atomicRedex {T : Target} {es : Array EnumInfo} {n : ExprNode} {ty : QualType} {kids : List RExpr}
    (h : AtomOK T es n) (hk : AtomKids n kids) (hall : ∀ k ∈ kids, k.done.isSome) :
    AtomicRedex T es (.op n ty kids) ∧
      (kids = [] ∨ (∃ p fp, kids = [.loc p fp]) ∨ ∃ p f₁ v f₂, kids = [.loc p f₁, .val v f₂]) := by
  refine ⟨⟨hall, h.nodeIn⟩, ?_⟩
  rcases kids with _ | ⟨k₁, _ | ⟨k₂, _ | ⟨k₃, rest⟩⟩⟩
  · exact .inl rfl
  · have hl : IsLv k₁ := by cases n <;> simp [AtomKids] at hk ⊢ <;> exact hk
    obtain ⟨p, fp, rfl⟩ := hl.done (hall _ (by simp))
    exact .inr (.inl ⟨p, fp, rfl⟩)
  · have hl : IsLv k₁ ∧ NotLv k₂ := by cases n <;> simp [AtomKids] at hk ⊢ <;> exact hk
    obtain ⟨p, f₁, rfl⟩ := hl.1.done (hall _ (by simp))
    have h₂ := hall k₂ (by simp)
    cases k₂ <;> simp [RExpr.done] at h₂ <;> simp [NotLv] at hl
    exact .inr (.inr ⟨_, _, _, _, rfl⟩)
  · cases n <;> simp [AtomKids] at hk

/-! ### `Plug` -/

/-- `__builtin_alloca` (`IsAlloca`, `Step.alloca`) is not a node of the
semantics' slice (`NodeInSlice`). -/
theorem not_GR_alloca {b args nm fe ty kids} (hb : IsAlloca b) : ¬ GRAt L a bf (.op (.builtin b args nm fe) ty kids) := by
  cases hb
  intro h
  cases h with
  | op hn => rcases hn with hn | ⟨_, _, _, hn⟩ | ⟨_, _, hn⟩ | hn | hn | hn <;> simp [NodeInSlice, bitWidthOk, AggOK, VolOK, AtomOK] at hn

/-- A call of the progress invariant (`GR`) returns no structure or union,
or one returned in memory (`NodeOK`'s call clause). -/
theorem GRAt.call_retNotComp {f args fty gen ty kids} (h : GRAt L a bf (.op (.call f args fty gen) ty kids)) :
    (∀ c, fty.ret.ty ≠ .composite c) ∨ retInMem L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = true := by
  cases h with
  | op hn =>
    rcases hn with hn | ⟨_, _, _, _, he, -, -, -, hc, -⟩ | ⟨_, _, hn⟩ | hn | hn | hn
    · simp [NodeInSlice] at hn
    · cases he; exact hc
    · cases hn
    · simp [AggOK] at hn
    · simp [VolOK] at hn
    · simp [AtomOK] at hn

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

/-- A position's expression is a bit-field designator after a step only
if it was, when the redex's is (`IsBfD` of a node is its operator's,
through pending stores). -/
theorem plug_isBfD {e r r' e' : RExpr} (h : Plug e r r' e') (hr : IsBfD r' → IsBfD r) : IsBfD e' → IsBfD e := by
  induction h with
  | here => exact hr
  | @kid n => intro h; cases n <;> simp_all [IsBfD]
  | seqd => exact fun h => (not_bfd_seqd h).elim
  | pend _ ih => exact ih hr

theorem isBfD_op_src {n : ExprNode} {ty ty' : QualType} {ks : List RExpr} {c l} (h : IsBfD (.op n ty ks)) :
    IsBfD (.src (.mk n ty' c l)) := by
  cases n <;> simp_all [IsBfD]

theorem isBfD_op_op {n : ExprNode} {ty ty' : QualType} {ks ks' : List RExpr} (h : IsBfD (.op n ty ks)) :
    IsBfD (.op n ty' ks') := by
  cases n <;> simp_all [IsBfD]

/-- A step's reduct is a bit-field designator only if its redex is one
(`Red.unfold` of a designator, `Red.pendLift` through one, `Red.pendFire`
of a pending store that encloses one, `.pend st e → e`, which exposes
it): no rule makes one of another node. -/
theorem red_isBfD {X : Ctx} {r r' : RExpr} {m m' : Mem} (h : Red X r m r' m') : IsBfD r' → IsBfD r := by
  intro h'
  cases h <;> first
    | exact h'
    | exact isBfD_op_src h'
    | exact isBfD_op_op h'
    | (simp_all [IsBfD]; done)
    | (split at h' <;> simp_all [IsBfD]; done)

theorem plugRet_isBfD {e r r' e' : RExpr} (h : PlugRet e r r' e') (hr : IsBfD r' → IsBfD r) : IsBfD e' → IsBfD e := by
  induction h with
  | here => exact hr
  | @kid n => intro h; cases n <;> simp_all [IsBfD]
  | seqd => exact fun h => (not_bfd_seqd h).elim
  | pend _ ih => exact ih hr

theorem plugRed_isBfD {e r r' e' : RExpr} (h : PlugRed e r r' e') (hr : IsBfD r' → IsBfD r) : IsBfD e' → IsBfD e := by
  unfold PlugRed at h
  split at h
  · exact plugRet_isBfD h hr
  · exact plug_isBfD h hr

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

theorem rmwOpenList_false {ks : List RExpr} (h : rmwOpenList ks = false) : ∀ k ∈ ks, k.rmwOpen = false := by
  induction ks with
  | nil => simp
  | cons x ks ih =>
    simp only [rmwOpenList, Bool.or_eq_false_iff] at h
    intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · exact h.1
    · exact ih h.2 k hk

theorem rmwOpen_op_false {n : ExprNode} {ty : QualType} {kids : List RExpr} (h : (RExpr.op n ty kids).rmwOpen = false) :
    heldRead n kids = false ∧ ∀ k ∈ kids, k.rmwOpen = false := by
  simp only [RExpr.rmwOpen, Bool.or_eq_false_iff] at h
  exact ⟨h.1, rmwOpenList_false h.2⟩

/-- `HeldOK` when an operand steps with no read held at the node. -/
theorem HeldOK.set_noHeld {n : ExprNode} {kids : List RExpr} {i : Nat} {k k' : RExpr} (h : HeldOK n kids)
    (hn : heldRead n kids = false) (hi : kids[i]? = some k) (hd : k.done = none) : HeldOK n (kids.set i k') := by
  intro hl
  rcases h hl with h | ⟨p, f, r, bs, rfl, -⟩ | ⟨hv, k₁, k₂, s, rfl, h₁, h₂⟩ | ⟨hv, p, f, y, f₂, bs, s, rfl, -⟩
  · left; simpa using h
  · simp [heldRead, hl] at hn
  · right; right; left
    match i, hi with
    | 0, hi => simp at hi; subst hi; simp [hd] at h₁
    | 1, hi => simp at hi; subst hi; simp [hd] at h₂
    | 2, hi => exact ⟨hv, k₁, k₂, k', rfl, h₁, h₂⟩
    | _ + 3, hi => simp at hi
  · obtain ⟨_, _, _, _, rfl⟩ := hv; simp [heldRead] at hn

theorem plugRet_earlyOk {e r r' e' : RExpr} (h : PlugRet e r r' e') (he : GRAt L a bf e)
    (hr : r.earlyOk true = true → r'.earlyOk true = true) (h₀ : e.earlyOk true = true) : e'.earlyOk true = true := by
  induction h with
  | here => exact hr h₀
  | kid hi _ ih =>
    cases he with
    | op hn hseq hkids htk hvk hat hvm hho hbk =>
      have hg : GRAt L a bf (.op _ _ _) := .op hn hseq hkids htk hvk hat hvm hho hbk
      exact earlyOk_op_set hg.not_compoundLit hvm h₀ hi
        (ih (hkids _ (List.mem_of_getElem? hi)) hr)
    | bfd _ _ _ hk₀ =>
      have hk := List.mem_of_getElem? hi
      simp only [List.mem_singleton] at hk; subst hk
      exact earlyOk_op_set (fun x st h => by cases h) (fun _ h => by simp [vmStride] at h) h₀ hi (ih hk₀ hr)
  | seqd _ ih => cases he with | seqd _ h => simpa [RExpr.earlyOk] using ih h hr (by simpa [RExpr.earlyOk] using h₀)
  | pend _ ih => cases he with | pend h => simpa [RExpr.earlyOk] using ih h hr (by simpa [RExpr.earlyOk] using h₀)

theorem PlugRet.done_none {e r r' e' : RExpr} (h : PlugRet e r r' e') (hr : r.done = none) : e.done = none := by
  cases h <;> simp_all [RExpr.done]

theorem plug_GR {e r r' e' : RExpr} (h : Plug e r r' e') (he : GRAt L a bf e) :
    GRAt L a bf r ∧ (GRAt L a bf r' → (IsLv r → IsLv r') → (NotLv r → NotLv r') → r.done = none →
      (e.rmwOpen = false ∨ (r.earlyOk true = true → r'.earlyOk true = true)) →
      (hb : bf = true → IsBfD r' → IsBfD r := by bf_kids_tac) → GRAt L a bf e') := by
  induction h with
  | here => exact ⟨he, fun h _ _ _ _ _ => h⟩
  | @kid n ty kids i k r r' k' hk hp ih =>
    cases he with
    | op hn hseq hkids htk hvk hat hvm hho hbk =>
      obtain ⟨h₁, h₂⟩ := ih (hkids _ (List.mem_of_getElem? hk))
      refine ⟨h₁, fun h' hl hn' hd hw hb => ?_⟩
      have hd' := Plug.done_none hp hd
      have hw' : _ ∨ _ := hw.imp_left fun h => (rmwOpen_op_false h).2 _ (List.mem_of_getElem? hk)
      refine .op hn hseq (fun x hx => ?_) (fun _ _ h => by simp [htk _ _ h])
        (fun hv => VolKids.set (hvk hv) hk (fun h => plug_isLv hp h hl) (fun h => plug_notLv hp h hn'))
        (fun hv => AtomKids.set (hat hv) hk (fun h => plug_isLv hp h hl) (fun h => plug_notLv hp h hn')) hvm ?_
        (fun h => ⟨(hbk h).1.set hk (plug_isBfD hp (hb h)) (fun h => plug_notLv hp h hn'), (hbk h).2⟩)
      · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact hkids x hx
        · exact h₂ h' hl hn' hd hw' hb
      · rcases hw with hw | hw
        · exact hho.set_noHeld (rmwOpen_op_false hw).1 hk hd'
        · exact hho.set hk hd' (plug_earlyOk hp (hkids _ (List.mem_of_getElem? hk)) hw)
    | bfd hbf hd hlv hk₀ =>
      cases i with
      | zero =>
        simp at hk; subst hk
        obtain ⟨h₁, h₂⟩ := ih hk₀
        refine ⟨h₁, fun h' hl hn' hd' hw hb => ?_⟩
        exact .bfd hbf hd (plug_isLv hp hlv hl) (h₂ h' hl hn' hd' (hw.imp_left fun h => (rmwOpen_op_false h).2 _ (by simp)) hb)
      | succ i => simp at hk
  | seqd hp ih =>
    cases he with
    | seqd hn hr hbs =>
      obtain ⟨h₁, h₂⟩ := ih hr
      exact ⟨h₁, fun h' hl hn' hd hw hb => .seqd hn (h₂ h' hl hn' hd (by simpa [RExpr.rmwOpen, RExpr.earlyOk] using hw) hb)
        (fun h hb' => hbs h (plug_isBfD hp (hb h) hb'))⟩
  | pend _ ih =>
    cases he with
    | pend hr =>
      obtain ⟨h₁, h₂⟩ := ih hr
      exact ⟨h₁, fun h' hl hn' hd hw hb => .pend (h₂ h' hl hn' hd (hw.imp_left fun h => by simp [RExpr.rmwOpen] at h; exact h.2) hb)⟩

/-- `plug_GR` for the value of a returning call (`PlugRet`). -/
theorem plugRet_GR {e r r' e' : RExpr} (h : PlugRet e r r' e') (he : GRAt L a bf e) :
    GRAt L a bf r ∧ (GRAt L a bf r' → (IsLv r → IsLv r') → (NotLv r → NotLv r') → r.done = none →
      (e.rmwOpen = false ∨ (r.earlyOk true = true → r'.earlyOk true = true)) →
      (hb : bf = true → IsBfD r' → IsBfD r := by bf_kids_tac) → GRAt L a bf e') := by
  induction h with
  | here => exact ⟨he, fun h _ _ _ _ _ => h⟩
  | @kid n ty kids i k r r' k' hk hp ih =>
    cases he with
    | op hn hseq hkids htk hvk hat hvm hho hbk =>
      obtain ⟨h₁, h₂⟩ := ih (hkids _ (List.mem_of_getElem? hk))
      refine ⟨h₁, fun h' hl hn' hd hw hb => ?_⟩
      have hd' := PlugRet.done_none hp hd
      have hw' : _ ∨ _ := hw.imp_left fun h => (rmwOpen_op_false h).2 _ (List.mem_of_getElem? hk)
      refine .op hn hseq (fun x hx => ?_) (fun _ _ h => by simp [htk _ _ h])
        (fun hv => VolKids.set (hvk hv) hk (fun h => plugRet_isLv hp h hl) (fun h => plugRet_notLv hp h hn'))
        (fun hv => AtomKids.set (hat hv) hk (fun h => plugRet_isLv hp h hl) (fun h => plugRet_notLv hp h hn')) hvm ?_
        (fun h => ⟨(hbk h).1.set hk (plugRet_isBfD hp (hb h)) (fun h => plugRet_notLv hp h hn'), (hbk h).2⟩)
      · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact hkids x hx
        · exact h₂ h' hl hn' hd hw' hb
      · rcases hw with hw | hw
        · exact hho.set_noHeld (rmwOpen_op_false hw).1 hk hd'
        · exact hho.set hk hd' (plugRet_earlyOk hp (hkids _ (List.mem_of_getElem? hk)) hw)
    | bfd hbf hd hlv hk₀ =>
      cases i with
      | zero =>
        simp at hk; subst hk
        obtain ⟨h₁, h₂⟩ := ih hk₀
        refine ⟨h₁, fun h' hl hn' hd' hw hb => ?_⟩
        exact .bfd hbf hd (plugRet_isLv hp hlv hl) (h₂ h' hl hn' hd' (hw.imp_left fun h => (rmwOpen_op_false h).2 _ (by simp)) hb)
      | succ i => simp at hk
  | seqd hp ih =>
    cases he with
    | seqd hn hr hbs =>
      obtain ⟨h₁, h₂⟩ := ih hr
      exact ⟨h₁, fun h' hl hn' hd hw hb => .seqd hn (h₂ h' hl hn' hd (by simpa [RExpr.rmwOpen, RExpr.earlyOk] using hw) hb)
        (fun h hb' => hbs h (plugRet_isBfD hp (hb h) hb'))⟩
  | pend _ ih =>
    cases he with
    | pend hr =>
      obtain ⟨h₁, h₂⟩ := ih hr
      exact ⟨h₁, fun h' hl hn' hd hw hb => .pend (h₂ h' hl hn' hd (hw.imp_left fun h => by simp [RExpr.rmwOpen] at h; exact h.2) hb)⟩

theorem plugRed_GR {e r r' e' : RExpr} (h : PlugRed e r r' e') (he : GRAt L a bf e) :
    GRAt L a bf r ∧ (GRAt L a bf r' → (IsLv r → IsLv r') → (NotLv r → NotLv r') → r.done = none →
      (e.rmwOpen = false ∨ (r.earlyOk true = true → r'.earlyOk true = true)) →
      (hb : bf = true → IsBfD r' → IsBfD r := by bf_kids_tac) → GRAt L a bf e') := by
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
    VolRedex L.target (L.enums a.unit) r ∨
    (∃ n ty kids, r = .op n ty kids ∧ AtomOK L.target (L.enums a.unit) n ∧ AtomKids n kids ∧ ∀ k ∈ kids, k.done.isSome) ∨
    BFRedex L.target (L.enums a.unit) r

/-! #### Bit-field accesses (BF-4b-ii-b) -/

/-- An evaluated operand that never evaluates to a designator is a value. -/
theorem val_of_done_notLv {k : RExpr} (hd : k.done.isSome) (hn : NotLv k) : ∃ v fp, k = .val v fp := by
  cases k <;> simp_all [RExpr.done, NotLv]

/-- An expression that evaluates only to a designator cannot be a settled
bit-field designator. -/
theorem IsLv.not_settled {k : RExpr} (h : IsLv k) : ¬ BfSettled k := by
  rintro ⟨x, c, i, bty, p, fp, rfl⟩; cases h

/-- A bit-field designator node is no node of `NodeOK`'s. -/
theorem not_nodeOK_bitField {T : Target} {cs : Array Composite} {es : Array EnumInfo} {x c i bty} :
    ¬ NodeOK T cs es (.bitField x c i) bty := by
  simp [NodeOK, NodeInSlice, AggOK, VolOK, AtomOK]

/-- An expression of `GRAt` that is not a bit-field designator at
`bf := true` is not a settled one; at `bf := false` none is. -/
theorem GRAt.not_settled_of {e : RExpr} (he : GRAt L a bf e) (hb : bf = true → ¬ IsBfD e) : ¬ BfSettled e := by
  rintro ⟨x, c, i, bty, p, fp, rfl⟩
  cases he with
  | op hn => exact not_nodeOK_bitField hn
  | bfd hbt => exact hb hbt trivial

/-- An access of a bit-field with its designator settled and its other
operands evaluated is a `BFRedex`. -/
theorem bfRedex_of {T : Target} {es : Array EnumInfo} {n : ExprNode} {ty : QualType} {x c i bty p fp}
    {ks : List RExpr} (ha : BfAcc T es n) (hs : BfShape n (.op (.bitField x c i) bty [.loc p fp] :: ks))
    (hd : BfDOK bty) (hall : ∀ k ∈ ks, k.done.isSome) :
    BFRedex T es (.op n ty (.op (.bitField x c i) bty [.loc p fp] :: ks)) := by
  obtain ⟨hv, k, hk⟩ := hd
  cases n with
  | conv ck e cst fe rp =>
    cases ck <;> simp [BfAcc] at ha
    match ks, hs with
    | [], _ => exact .load hv hk
    | _ :: _, hs => simp [BfShape] at hs
  | assign l r =>
    match ks, hs with
    | [r'], hs =>
      obtain ⟨v, f, rfl⟩ := val_of_done_notLv (hall _ (by simp)) hs
      exact .assign hv hk
    | [], hs | _ :: _ :: _, hs => simp [BfShape] at hs
  | compoundAssign op k' l r ct tc fc fe =>
    match ks, hs with
    | [r'], hs =>
      obtain ⟨v, f, rfl⟩ := val_of_done_notLv (hall _ (by simp)) hs
      rcases ha with ⟨h₁, h₂, h₃⟩ | h
      · exact .compound hv hk h₁ h₂ h₃
      · exact .fcompound hv hk h
    | [], hs | _ :: _ :: _, hs => simp [BfShape] at hs
  | incDec pre inc l k' ct fe =>
    match ks, hs with
    | [], _ => exact .incDec hv hk ha.1 ha.2.1 ha.2.2
    | _ :: _, hs => simp [BfShape] at hs
  | _ => simp [BfAcc] at ha

theorem holesL_zero : ∀ {ks : List RExpr}, holesL ks = 0 → ∀ k ∈ ks, k.holes = 0
  | [], _, _, hk => by cases hk
  | k :: ks, h, x, hx => by
    simp only [holesL] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact holesL_zero (by omega) x hx

theorem ge_red {m : Mem} {e : Ast.Expr} (h : GEAt L a bf e) : ∃ r'' m', Red ⟨L, a⟩ (.src e) m r'' m' := by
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
  | bitField => exact ⟨_, _, .unfold rfl⟩

/-- **Decomposition**: a full expression that is not a value has a
position (`Plug`) with a redex that can step, is of the slice, or is a
call with its operands evaluated. At `bf := true`, a settled bit-field
designator (`BfSettled`) has none of its own: its access is the redex
once that access's other operands are evaluated (`BFRedex`), so `e` is
not one. -/
theorem decomp (m : Mem) {e : RExpr} (he : GRAt L a bf e) (hh : e.holes = 0) (hd : e.done = none)
    (hs : ¬ BfSettled e) :
    ∃ r, (∀ r', ∃ e', Plug e r r' e') ∧ Next L a m r := by
  induction he with
  | src h => exact ⟨_, fun _ => ⟨_, .here⟩, .inl (ge_red h)⟩
  | val => cases hd
  | loc => cases hd
  | hole => simp [RExpr.holes] at hh
  | @op n ty kids hn _ hkids htk hvk hat _ _ hbk ih =>
    have hz := holesL_zero (by simpa [RExpr.holes] using hh)
    by_cases hall : ∀ k ∈ kids, k.done.isSome
    · refine ⟨_, fun _ => ⟨_, .here⟩, ?_⟩
      rcases hn with hn | ⟨f, args, fty, g, rfl, ha, hac, hty, -, hva⟩ | ⟨nm, fe, rfl⟩ | hn | hn | hn
      · exact .inr (.inl ⟨hall, hn⟩)
      · exact .inr (.inr (.inl ⟨f, args, fty, g, ty, kids, rfl, ha, hac, hty, hva, hall⟩))
      · exact .inr (.inr (.inr (.inl ⟨ty, nm, fe, by rw [htk _ _ rfl]⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨n, ty, kids, rfl, hall, aggOK_in hn kids⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl (hn.volRedex (hvk hn) hall))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨n, ty, kids, rfl, hn, hat hn, hall⟩))))))
    · by_cases hex : ∃ (i : Nat) (k : RExpr), kids[i]? = some k ∧ k.done = none ∧ ¬ BfSettled k
      · obtain ⟨i, k, hi, hkd, hks⟩ := hex
        have hmem := List.mem_of_getElem? hi
        obtain ⟨r, hr, hn'⟩ := ih k hmem (hz k hmem) hkd hks
        exact ⟨r, fun r' => by obtain ⟨k', hk'⟩ := hr r'; exact ⟨_, .kid hi hk'⟩, hn'⟩
      · -- Every operand not evaluated is a settled bit-field designator:
        -- the first, of an access (`BfKids`), the others evaluated.
        have hset : ∀ (i : Nat) (k : RExpr), kids[i]? = some k → k.done = none → BfSettled k := by
          intro i k hi hkd; apply Classical.byContradiction; intro hks; exact hex ⟨i, k, hi, hkd, hks⟩
        have : ∃ (i : Nat) (k : RExpr), kids[i]? = some k ∧ k.done = none := by
          apply Classical.byContradiction; intro hne; apply hall; intro k hk
          obtain ⟨i, hi⟩ := List.getElem?_of_mem hk
          cases hkd : k.done with
          | none => exact absurd ⟨i, k, hi, hkd⟩ hne
          | some _ => rfl
        obtain ⟨i, k, hi, hkd⟩ := this
        have hks := hset i k hi hkd
        have hbt : bf = true := by
          cases bf
          · exact absurd hks ((hkids k (List.mem_of_getElem? hi)).not_settled_of nofun)
          · rfl
        obtain ⟨hk0, hacc, hshape⟩ := (hbk hbt).1.mem hi hks.isBfD
        subst hk0
        match kids, hi, hkids, hall, hset, hshape with
        | k₀ :: ks, hi, hkids, hall, hset, hshape =>
          simp at hi; subst hi
          obtain ⟨x, c, i, bty, p, fp, rfl⟩ := hks
          have hdk : BfDOK bty := by
            cases hkids _ (List.mem_cons_self ..) with
            | op hn => exact (not_nodeOK_bitField hn).elim
            | bfd _ hd => exact hd
          have hrest : ∀ k ∈ ks, k.done.isSome := by
            intro k hk
            obtain ⟨j, hj⟩ := List.getElem?_of_mem hk
            cases hkd : k.done with
            | some _ => rfl
            | none =>
              have := (hbk hbt).1.mem (i := j + 1) (by simpa using hj) (hset (j + 1) k (by simpa using hj) hkd).isBfD
              omega
          exact ⟨_, fun _ => ⟨_, .here⟩, .inr (.inr (.inr (.inr (.inr (.inr (.inr (bfRedex_of hacc hshape hdk hrest)))))))⟩
  | @bfd x c i bty k hbt hdk hlv hk ih =>
    cases hkd : k.done with
    | none =>
      obtain ⟨r, hr, hn'⟩ := ih (by simpa [RExpr.holes, holesL] using hh) hkd hlv.not_settled
      exact ⟨r, fun r' => by obtain ⟨k', hk'⟩ := hr r'; exact ⟨_, .kid (i := 0) rfl hk'⟩, hn'⟩
    | some _ =>
      obtain ⟨p, fp, rfl⟩ := hlv.done (by simp [hkd])
      exact absurd ⟨x, c, i, bty, p, fp, rfl⟩ hs
  | @seqd n ty fp r _ hgr hbs ih =>
    cases hrd : r.done with
    | none =>
      obtain ⟨r₀, hr, hn'⟩ := ih (by simpa [RExpr.holes] using hh) hrd (hgr.not_settled_of hbs)
      exact ⟨r₀, fun r' => by obtain ⟨e', h'⟩ := hr r'; exact ⟨_, .seqd h'⟩, hn'⟩
    | some _ => exact ⟨_, fun _ => ⟨_, .here⟩, .inr (.inl (by simp [RedInSlice, hrd]))⟩
  | pend _ _ => exact ⟨_, fun _ => ⟨_, .here⟩, .inr (.inl trivial)⟩

/-- **A read-modify-write in progress can go on**: at a pending store, a
redex of the slice; at a compound with its read held, a position in its
right operand (`decomp`) or, for `+=` or `-=` on a pointer to a VLA with
its index ready, in its element size, or the compound itself, which
gives the read up when a call is ready there (`Red.compoundDrop`,
`Red.vmCompoundDrop`), or has all its operands evaluated. -/
theorem rmw_next (m : Mem) {e N : RExpr} (he : GRAt L a bf e) (hh : e.holes = 0)
    (hN : ∀ r', ∃ e', Plug e N r' e') (hr : N.rmwHere = true) :
    ∃ r₀, (∀ r', ∃ e', Plug e r₀ r' e') ∧
      ((∃ r'' m', Red ⟨L, a⟩ r₀ m r'' m') ∨ RedInSlice L.target (L.enums a.unit) r₀ ∨
        (∃ ty nm fe, r₀ = .op (.builtin .trap ⟨[]⟩ nm fe) ty []) ∨
        (∃ n ty kids, r₀ = .op n ty kids ∧ (∀ k ∈ kids, k.done.isSome) ∧ AggNodeIn L.target (L.comps a.unit) (L.enums a.unit) n ty kids) ∨
        VolRedex L.target (L.enums a.unit) r₀ ∨ BFRedex L.target (L.enums a.unit) r₀) := by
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
      | op hn _ hkids _ _ _ _ hho hbk =>
      cases hrd : r.done with
      | none =>
        have hgr := hkids r (by simp)
        have hhr : r.holes = 0 := by simp [RExpr.holes, holesL] at hhN; omega
        obtain ⟨r₁, hr₁, hn₁⟩ := decomp m hgr hhr hrd (hgr.not_settled_of fun h => (hbk h).1.tail r (by simp))
        have hlift : ∀ r', ∃ e', Plug e r₁ r' e' := fun r' => by
          obtain ⟨k', hk'⟩ := hr₁ r'
          obtain ⟨e', he'⟩ := hN (.op n ty [.loc p f₁, k', .val (.agg bs) []])
          exact ⟨e', CStep.Plug.trans he' (.kid (i := 1) rfl hk')⟩
        rcases hn₁ with hs | hin | ⟨fn, args, fty, g, ty₁, kids₁, rfl, -, -, -, -, hall⟩ | ht
        · exact ⟨r₁, hlift, .inl hs⟩
        · exact ⟨r₁, hlift, .inr (.inl hin)⟩
        · obtain ⟨k', hk'⟩ := hr₁ (.hole [])
          exact ⟨_, hN, .inl ⟨_, _, .compoundDrop hl (.inl ⟨fn, args, fty, g, ty₁, kids₁, _, _, hk', hall⟩)⟩⟩
        · rcases ht with ht | ht | ht | ht | ht
          · exact ⟨r₁, hlift, .inr (.inr (.inl ht))⟩
          · exact ⟨r₁, hlift, .inr (.inr (.inr (.inl ht)))⟩
          · exact ⟨r₁, hlift, .inr (.inr (.inr (.inr (.inl ht))))⟩
          · -- No atomic operation is ready in a held read's right operand
            -- (`HeldOK`: it has `earlyOk`, which refuses one).
            obtain ⟨n₁, ty₁, kids₁, rfl, han, -, -⟩ := ht
            have hre : r.earlyOk true = true := by
              rcases hho (by simp [hl]) with h | ⟨_, _, _, _, h, hre⟩ | ⟨-, _, _, _, h, -, h₂⟩ | ⟨-, _, _, _, _, _, _, h, -⟩
              · simp at h
              · simp only [List.cons.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact hre
              · simp at h; obtain ⟨-, rfl, -⟩ := h; simp [hrd] at h₂
              · simp at h
            obtain ⟨k', hk'⟩ := hr₁ (.hole [])
            rw [plug_atomic_earlyOk hk' hgr han] at hre; cases hre
          · exact ⟨r₁, hlift, .inr (.inr (.inr (.inr (.inr ht))))⟩
      | some v =>
        refine ⟨_, hN, .inr (.inl ⟨?_, ?_⟩)⟩
        · intro k hk
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl <;> first | simp [hrd] | simp [RExpr.done]
        · rcases hn with hn | ⟨f, args, fty, _, rfl, -⟩ | ⟨nm, fe, rfl⟩ | hn | hn | hn
          · exact hn
          · simp [compoundLhs] at hl
          · simp [compoundLhs] at hl
          · cases n <;> simp [compoundLhs] at hl <;> simp [AggOK] at hn
          · cases n <;> simp [compoundLhs] at hl <;> simp [VolOK] at hn
          · exact (atomOK_not_compound (by simp [hl]) hn).elim
    · rename_i p f₁ y f₂ bs s
      cases n <;> simp at hr
      cases hgN with
      | op hn _ hkids _ _ _ _ hho hbk =>
      cases hsd : s.done with
      | none =>
        have hgs := hkids s (by simp)
        have hhs : s.holes = 0 := by simp [RExpr.holes, holesL] at hhN; omega
        obtain ⟨r₁, hr₁, hn₁⟩ := decomp m hgs hhs hsd (hgs.not_settled_of fun h => (hbk h).1.tail s (by simp))
        have hlift : ∀ r', ∃ e', Plug e r₁ r' e' := fun r' => by
          obtain ⟨k', hk'⟩ := hr₁ r'
          obtain ⟨e', he'⟩ := hN (.op _ ty [.loc p f₁, .val y f₂, .val (.agg bs) [], k'])
          exact ⟨e', CStep.Plug.trans he' (.kid (i := 3) rfl hk')⟩
        rcases hn₁ with hs | hin | ⟨fn, args, fty, g, ty₁, kids₁, rfl, -, -, -, -, hall⟩ | ht
        · exact ⟨r₁, hlift, .inl hs⟩
        · exact ⟨r₁, hlift, .inr (.inl hin)⟩
        · obtain ⟨k', hk'⟩ := hr₁ (.hole [])
          exact ⟨_, hN, .inl ⟨_, _, .vmCompoundDrop (.inl ⟨fn, args, fty, g, ty₁, kids₁, _, _, hk', hall⟩)⟩⟩
        · rcases ht with ht | ht | ht | ht | ht
          · exact ⟨r₁, hlift, .inr (.inr (.inl ht))⟩
          · exact ⟨r₁, hlift, .inr (.inr (.inr (.inl ht)))⟩
          · exact ⟨r₁, hlift, .inr (.inr (.inr (.inr (.inl ht))))⟩
          · obtain ⟨n₁, ty₁, kids₁, rfl, han, -, -⟩ := ht
            have hse : s.earlyOk true = true := by
              rcases hho (by simp [compoundLhs]) with h | ⟨_, _, _, _, h, -⟩ | ⟨-, _, _, _, h, -⟩ | ⟨-, _, _, _, _, _, _, h, hse⟩
              · simp at h
              · simp at h
              · simp at h
              · simp only [List.cons.injEq] at h; obtain ⟨-, -, -, rfl, -⟩ := h; exact hse
            obtain ⟨k', hk'⟩ := hr₁ (.hole [])
            rw [plug_atomic_earlyOk hk' hgs han] at hse; cases hse
          · exact ⟨r₁, hlift, .inr (.inr (.inr (.inr (.inr ht))))⟩
      | some v =>
        refine ⟨_, hN, .inr (.inl ⟨?_, ?_⟩)⟩
        · intro k hk
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl <;> first | simp [hsd] | simp [RExpr.done]
        · rcases hn with hn | ⟨f, args, fty, _, h, -⟩ | ⟨nm, fe, h⟩ | hn | hn | hn
          · exact hn
          · cases h
          · cases h
          · simp [AggOK] at hn
          · simp [VolOK] at hn
          · simp [AtomOK] at hn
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

/-- **An atomic operation with its operands evaluated** (A5-3), with no
read-modify-write in progress, steps: silently (`Step.atomic`), with its
volatile event (`Step.atomicVol`: through a volatile lvalue, or a hit,
`AtomicVolStep.hitLoad` and the others), or is undefined: with no
outcome (`Step.atomicUB`, `Step.atomicVolUB`), or a hit with no event
(`Step.atomicHitUB`, one case). The three undefined branches reveal no
further address (`Mem.RevealMore.refl`). -/
theorem atomic_step {E : EnvSpec} {log : List Event} {e : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame}
    {m : Mem} {n : ExprNode} {ty : QualType} {kids : List RExpr} (hx : ¬ ExprConflict e)
    (hr : ∀ r', ∃ e', Plug e (.op n ty kids) r' e') (hrmw : e.rmwOpen = false)
    (hat : AtomOK L.target (L.enums a.unit) n) (hk : AtomKids n kids) (hall : ∀ k ∈ kids, k.done.isSome) :
    ∃ l s', Step L E log (.expr e c k a stk m) l s' := by
  have hred := (hat.atomicRedex (ty := ty) hk hall).1
  obtain ⟨e₀, hp₀⟩ := hr (.op n ty kids)
  by_cases hv : AtomicVolRedex (.op n ty kids)
  · by_cases hs : ∃ ev r'' m', AtomicVolStep L a (.op n ty kids) m ev r'' m'
    · obtain ⟨ev, r'', m', hs⟩ := hs
      obtain ⟨e', hp⟩ := (hr r'').choose_spec.plugRet
      exact ⟨_, _, .atomicVol hx hp hs hrmw⟩
    · exact ⟨_, _, .atomicVolUB hp₀ hred hv .refl hs hrmw⟩
  · by_cases hs : ∃ acc r'' m', AtomicStep ⟨L, a⟩ (.op n ty kids) m acc r'' m'
    · obtain ⟨acc, r'', m', hs⟩ := hs
      obtain ⟨e', hp⟩ := (hr r'').choose_spec.plugRet
      by_cases hh : acc.VolHit m
      · by_cases hev : ∃ ev m'', HitEv L a (.op n ty kids) acc m' ev m''
        · obtain ⟨ev, m'', hev⟩ := hev
          refine ⟨_, _, .atomicVol (ev := ev) (m' := m'') hx hp ?_ hrmw⟩
          have hs' := hs
          cases hs with
          | load => exact .hitLoad hs' hh hev
          | store => exact .hitStore hs' hh hev
          | exchange => exact .hitExchange hs' hh hev
          | rmw => exact .hitRMW hs' hh hev
          | casOk | casOkWB | casFail => simp [AtomOK] at hat
          | fence | signalFence => cases hev
        · -- A hit with no event: undefined (`Step.atomicHitUB`).
          exact ⟨_, _, .atomicHitUB hp₀ hred hv .refl hs hh hev hrmw⟩
      · exact ⟨_, _, .atomic hx hp hv hs hrmw hh⟩
    · exact ⟨_, _, .atomicUB hp₀ hred hv .refl hs hrmw⟩

/-- **An access of a bit-field with its operands evaluated** (`BFRedex`,
BF-4b-ii-b) steps (`Red.bfLoad` and the others), or is undefined
(`Step.exprUBSome`, `RedUB.bitField`, with no further address revealed). -/
theorem bf_step {E : EnvSpec} {log : List Event} {e r : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame}
    {m : Mem} (hx : ¬ ExprConflict e) (hr : ∀ r', ∃ e', Plug e r r' e') (hb : BFRedex L.target (L.enums a.unit) r) :
    ∃ l s', Step L E log (.expr e c k a stk m) l s' := by
  by_cases hred : ∃ r'' m', Red ⟨L, a⟩ r m r'' m'
  · obtain ⟨r'', m', hred⟩ := hred
    obtain ⟨e', hp⟩ := hr r''
    obtain ⟨_, hp⟩ := hp.plugRed
    exact ⟨_, _, .exprStep hx hp hred⟩
  · obtain ⟨e', hp⟩ := hr r
    exact ⟨_, _, .exprUBSome hp (.bitField .refl hb hred)⟩

/-- **A step with a read-modify-write in progress** (`rmw_next`). -/
theorem rmw_step {E : EnvSpec} {log : List Event} {e : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame}
    {m : Mem} (hx : ¬ ExprConflict e) (he : GRAt L a bf e) (hh : e.holes = 0) (hrmw : e.rmwOpen = true) :
    ∃ l s', Step L E log (.expr e c k a stk m) l s' := by
  obtain ⟨N, hN, hrh⟩ := CStep.rmwOpen_pos hrmw
  obtain ⟨r₀, hr₀, hn₀⟩ := rmw_next m he hh hN hrh
  rcases hn₀ with ⟨r'', m', hred⟩ | hin | ⟨ty, nm, fe, rfl⟩ | ⟨n, ty, kids, rfl, hall, hin⟩ | hv | hbf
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
  · exact bf_step hx hr₀ hbf

/-- A position of `Plug` is one of `Plug2`: the redex replaced at it by
`a`, and at the same position by any `b`. -/
theorem _root_.VerifiedCC.C.Plug.plug2 {e r a ea : RExpr} (h : Plug e r a ea) (b : RExpr) : ∃ eb, Plug2 e r a ea b eb := by
  induction h with
  | here => exact ⟨_, .here⟩
  | kid hk _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .kid hk h⟩
  | seqd _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .seqd h⟩
  | pend _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .pend h⟩

/-- **A volatile read-modify-write with its operands evaluated**
(`VolRMWRedex`), at an evaluable position (`Plug`) of an expression with
no conflict, has a step. If it has a `VolRMW` step, the expression after
the read alone (`rmwAfterRead`, at the same position, `Plug2`) is
checked: a conflict there gives `Step.volRMWReadConflictUB`; else, if
its accesses (`eR.touched`) conflict with an `asm` operand evaluated
before (`ExprCont.asmConflict`), `Step.asmVolRMWConflictUB` or
`Step.asmVolRMWConflictTmpsUB`; else `Step.volRMW`. If it has none, it is
undefined (`Step.volRMWUB`), judged at the original memory
(`RevealPick.reveal .refl`), with the read's event if the read can be
made (`VolRMWReadEvs`, whose `VolRMWRead` may itself reveal the
object's address). -/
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

/-- **Progress of a full expression**: one that is not a value steps; at
`bf := true`, one that is not a bit-field designator (`hb`). -/
theorem expr_step (E : EnvSpec) {log : List Event} {e : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame}
    {m : Mem} (hR : ∀ {u sym d body}, L.funDefIn u sym = some (d, body) → d.type.variadic = true →
      ∀ c, d.type.ret.ty.nonAtomic ≠ .composite c)
    (hF : ∀ {u sym d body}, L.funDefIn u sym = some (d, body) → d.type.variadic = true →
      (vaFixed L.target 0 vaGpEnd 0 (body.params.toList.map (vaTy (L.enums u) ·.incoming.ty.nonAtomic))).isSome = true)
    (hN : ∀ {u sym d body}, L.funDefIn u sym = some (d, body) → d.type.variadic = true →
      d.type.prototyped = true ∧ body.params.size = d.type.params.length)
    (hT : L.target.vaList = .sysvX86_64)
    (hP : ParamsNotComp L) (hPE : ParamsNotEnum L) (hPA : ParamsNotAtomicCplx L) (he : GRAt L a bf e) (hh : e.holes = 0) (hd : e.done = none)
    (hb : bf = true → ¬ IsBfD e := by bf_kids_tac) :
    ∃ l s', Step L E log (.expr e c k a stk m) l s' := by
  by_cases hx : ExprConflict e
  · exact ⟨_, _, .exprConflictUB hx⟩
  obtain ⟨r, hr, hn⟩ := decomp m he hh hd (he.not_settled_of hb)
  rcases hn with ⟨r'', m', hred⟩ | hin | ⟨fn, args, fty, _, ty, kids, rfl, ha, hac, hty, hva, hall⟩ | ⟨ty, nm, fe, rfl⟩ |
    ⟨n, ty, kids, rfl, hall, hin⟩ | hv | ⟨n, ty, kids, rfl, hat, hk, hall⟩ | hbf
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
    · exact rmw_step hx he hh hrmw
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
  · by_cases hrmw : e.rmwOpen = true
    · exact rmw_step hx he hh hrmw
    · exact atomic_step hx hr (by simpa using hrmw) hat hk hall
  · exact bf_step hx hr hbf

end VerifiedCC.Proof.Progress
