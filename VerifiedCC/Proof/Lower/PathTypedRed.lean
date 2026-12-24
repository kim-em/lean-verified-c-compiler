/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.PathTypedState
import VerifiedCC.Proof.Lower.DesigRed

/-!
# `PathTyped` along the redex steps

Every redex step keeps `RPT` (`pt_red`): the sources of its result are
subterms of the sources before. So does every step in a context
(`pt_plug`, `pt_plugRet`), every evaluation (`pt_rstar`, `pt_rstarB`),
and the volatile, atomic and read-modify-write steps, whose results are
values. `MemberTyped` is never unfolded: the proof is about lists of
subterms.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {L : C.Linked} {u : Nat} {B : FunctionBody}

/-! ### `SrcPT` of lists -/

theorem SrcPT.append_iff {a b : List Ast.Expr} {c d : List String} {e f : List Ast.Expr} :
    SrcPT L u B (a ++ b) (c ++ d) (e ++ f) ↔ SrcPT L u B a c e ∧ SrcPT L u B b d f := by
  simp only [SrcPT, List.mem_append]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun e he => h1 e (.inl he), fun s hs => h2 s (.inl hs), fun e he => h3 e (.inl he)⟩,
      ⟨fun e he => h1 e (.inr he), fun s hs => h2 s (.inr hs), fun e he => h3 e (.inr he)⟩⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    exact ⟨fun e he => he.elim (h1 e) (h4 e), fun s hs => hs.elim (h2 s) (h5 s), fun e he => he.elim (h3 e) (h6 e)⟩

theorem SrcPT.append {a b : List Ast.Expr} {c d : List String} {e f : List Ast.Expr} (h₁ : SrcPT L u B a c e)
    (h₂ : SrcPT L u B b d f) : SrcPT L u B (a ++ b) (c ++ d) (e ++ f) := SrcPT.append_iff.2 ⟨h₁, h₂⟩

theorem SrcPT.mono {ms ms' : List Ast.Expr} {rs rs' : List String} {cs cs' : List Ast.Expr} (h : SrcPT L u B ms rs cs)
    (hm : ms' ⊆ ms) (hr : rs' ⊆ rs) (hc : cs' ⊆ cs) : SrcPT L u B ms' rs' cs' :=
  ⟨fun e he => h.1 e (hm he), fun s hs => h.2.1 s (hr hs), fun e he => h.2.2 e (hc he)⟩

theorem SrcPT.nil : SrcPT L u B [] [] [] := ⟨by simp, by simp, by simp⟩

/-- `e`'s member operands, globals and lvalue-conversion operands are
among those of the node `n`. -/
def Sub (e : Ast.Expr) (n : ExprNode) : Prop :=
  exprMems e ⊆ nodeMems n ∧ exprRefs e ⊆ nodeRefs n ∧ exprReads e ⊆ nodeReads n

theorem exprPT_mk {n ty c l} : ExprPT L u B ⟨n, ty, c, l⟩ ↔ SrcPT L u B (nodeMems n) (nodeRefs n) (nodeReads n) := by
  simp [ExprPT, exprMems, exprRefs, exprReads]

/-- A subterm of a node has `ExprPT` when the node's `SrcPT` holds. -/
theorem SrcPT.sub {n e} (h : SrcPT L u B (nodeMems n) (nodeRefs n) (nodeReads n)) (hs : Sub e n) : ExprPT L u B e :=
  h.mono hs.1 hs.2.1 hs.2.2

theorem exprList_sub {e : Ast.Expr} : ∀ {es : List Ast.Expr}, e ∈ es →
    exprMems e ⊆ exprListMems es ∧ exprRefs e ⊆ exprListRefs es ∧ exprReads e ⊆ exprListReads es
  | [], h => by simp at h
  | e' :: es, h => by
    simp only [exprListMems, exprListRefs, exprListReads]
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨List.subset_append_left _ _, List.subset_append_left _ _, List.subset_append_left _ _⟩
    · have := exprList_sub h
      exact ⟨this.1.trans (List.subset_append_right _ _), this.2.1.trans (List.subset_append_right _ _),
        this.2.2.trans (List.subset_append_right _ _)⟩

theorem exprArr_sub {e : Ast.Expr} {args : Array Ast.Expr} (h : e ∈ args.toList) :
    exprMems e ⊆ exprArrMems args ∧ exprRefs e ⊆ exprArrRefs args ∧ exprReads e ⊆ exprArrReads args := by
  rcases args with ⟨es⟩
  simpa [exprArrMems, exprArrRefs, exprArrReads] using exprList_sub (es := es) (by simpa using h)

theorem stepList_sub {p} {e : Ast.Expr} : ∀ {sts : List InitStep}, InitStep.store p e ∈ sts →
    exprMems e ⊆ stepListMems sts ∧ exprRefs e ⊆ stepListRefs sts ∧ exprReads e ⊆ stepListReads sts
  | [], h => by simp at h
  | st :: sts, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp only [stepListMems, stepListRefs, stepListReads]
      exact ⟨List.subset_append_left _ _, List.subset_append_left _ _, List.subset_append_left _ _⟩
    · have := stepList_sub h
      rcases st with ⟨_, e'⟩ | _ | _ <;> simp only [stepListMems, stepListRefs, stepListReads]
      all_goals first
        | exact ⟨this.1.trans (List.subset_append_right _ _), this.2.1.trans (List.subset_append_right _ _),
            this.2.2.trans (List.subset_append_right _ _)⟩
        | exact this

theorem stepList_tail_sub {st : InitStep} {sts : List InitStep} :
    stepListMems sts ⊆ stepListMems (st :: sts) ∧ stepListRefs sts ⊆ stepListRefs (st :: sts) ∧
      stepListReads sts ⊆ stepListReads (st :: sts) := by
  rcases st with ⟨_, e'⟩ | _ | _ <;> simp only [stepListMems, stepListRefs, stepListReads]
  all_goals first
    | exact ⟨List.subset_append_right _ _, List.subset_append_right _ _, List.subset_append_right _ _⟩
    | exact ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩

/-- The literal's steps' sources, after its first step is taken. -/
theorem SrcPT.steps_tail {steps : Array InitStep} {st rest}
    (h : SrcPT L u B (stepArrMems steps) (stepArrRefs steps) (stepArrReads steps)) (hs : steps.toList = st :: rest) :
    SrcPT L u B (stepArrMems ⟨rest⟩) (stepArrRefs ⟨rest⟩) (stepArrReads ⟨rest⟩) := by
  rcases steps with ⟨sts⟩
  simp only at hs; subst hs
  simp only [stepArrMems, stepArrRefs, stepArrReads] at h ⊢
  exact h.mono stepList_tail_sub.1 stepList_tail_sub.2.1 stepList_tail_sub.2.2

theorem SrcPT.step_store {steps : Array InitStep} {p e}
    (h : SrcPT L u B (stepArrMems steps) (stepArrRefs steps) (stepArrReads steps)) (hs : InitStep.store p e ∈ steps.toList) :
    ExprPT L u B e := by
  rcases steps with ⟨sts⟩
  simp only [stepArrMems, stepArrRefs, stepArrReads] at h
  have := stepList_sub (sts := sts) (by simpa using hs)
  exact h.mono this.1 this.2.1 this.2.2

/-- `SrcPT` of a literal node with the single store of `e`. -/
theorem srcPT_lit1 {x p e} (h : ExprPT L u B e) :
    SrcPT L u B (nodeMems (.compoundLit x ⟨[.store p e]⟩)) (nodeRefs (.compoundLit x ⟨[.store p e]⟩)) (nodeReads (.compoundLit x ⟨[.store p e]⟩)) := by
  simpa [ExprPT, nodeMems, nodeRefs, nodeReads, stepArrMems, stepArrRefs, stepArrReads, stepListMems, stepListRefs,
    stepListReads] using h

theorem srcPT_lit0 {x} :
    SrcPT L u B (nodeMems (.compoundLit x #[])) (nodeRefs (.compoundLit x #[])) (nodeReads (.compoundLit x #[])) := by
  simp [nodeMems, nodeRefs, nodeReads, stepArrMems, stepArrRefs, stepArrReads, stepListMems, stepListRefs,
    stepListReads, SrcPT]

/-! ### Subterms of a node -/

macro "sub_tac" : tactic => `(tactic|
  (refine ⟨?_, ?_, ?_⟩ <;> intro x hx <;>
    simp_all [nodeMems, nodeRefs, nodeReads, exprMems, exprRefs, exprReads, exprArrMems, exprArrRefs,
      exprArrReads]))

macro "kid_fin" : tactic => `(tactic|
  ((try simp only [Option.some.injEq] at *) <;> subst_vars <;>
   (try simp only [List.mem_cons, List.not_mem_nil, or_false] at *) <;>
   rcases ‹_› with rfl | rfl | rfl <;> sub_tac))

theorem builtinKids_mem {b : Builtin} {args : Array Ast.Expr} {es e} (h : builtinKids b args = some es)
    (he : e ∈ es) : e ∈ args.toList := by
  cases b
  case overflowP =>
    simp only [builtinKids] at h
    split at h
    · rename_i a b' c hl
      split at h
      · simp only [Option.some.injEq] at h; subst h; rw [hl]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
        rcases he with rfl | rfl <;> simp
      · cases h
    · cases h
  all_goals
    simp only [builtinKids] at h
    first
      | (simp only [Option.some.injEq] at h; subst h; exact he)
      | (split at h
         · simp only [Option.some.injEq] at h; subst h; exact he
         · cases h)

theorem kidsOf_sub {n : ExprNode} {es e} (h : kidsOf n = some es) (he : e ∈ es) : Sub e n := by
  cases n
  case call f args _ _ =>
    simp only [kidsOf, Option.some.injEq] at h; subst h
    rcases List.mem_cons.1 he with rfl | he
    · sub_tac
    · have := exprArr_sub he
      exact ⟨this.1.trans (by simp [nodeMems]), this.2.1.trans (by simp [nodeRefs]),
        this.2.2.trans (by simp [nodeReads])⟩
  case builtin b args _ _ =>
    have := exprArr_sub (builtinKids_mem h he)
    exact ⟨by simpa [nodeMems] using this.1, by simpa [nodeRefs] using this.2.1, by simpa [nodeReads] using this.2.2⟩
  case atomicLoad _ _ b | atomicStore _ _ _ b | atomicExchange _ _ _ b =>
    cases b <;> simp only [kidsOf, reduceCtorEq] at h <;> kid_fin
  case atomicCompareExchange _ _ _ _ _ _ b _ =>
    cases b <;> simp only [kidsOf, reduceCtorEq] at h <;> kid_fin
  all_goals simp only [kidsOf, reduceCtorEq] at h <;> kid_fin

theorem vmKids_sub {n : ExprNode} {es e} (h : vmKids n = some es) (he : e ∈ es) : Sub e n := by
  cases n <;> simp only [vmKids, Option.some.injEq, reduceCtorEq] at h
  all_goals
    subst h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    first
      | (subst he; sub_tac)
      | (rcases he with rfl | rfl <;> sub_tac)

theorem vmStride_sub {n : ExprNode} {e} (h : vmStride n = some e) : Sub e n := by
  cases n <;> simp only [vmStride, Option.some.injEq, reduceCtorEq] at h
  all_goals (subst h; sub_tac)

/-! ### `RPT` -/

theorem rpts_iff {ks : List C.RExpr} : RPTs L u B ks ↔ ∀ k ∈ ks, RPT L u B k := by
  induction ks with
  | nil => simp [RPTs]
  | cons k ks ih => simp [RPTs, ih]

theorem rpt_op {n ty kids} : RPT L u B (.op n ty kids) ↔
    SrcPT L u B (nodeMems n) (nodeRefs n) (nodeReads n) ∧ ∀ k ∈ kids, RPT L u B k := by
  simp only [RPT, rpts_iff]

theorem rpt_seqd {n ty fp rest} : RPT L u B (.seqd n ty fp rest) ↔
    SrcPT L u B (nodeMems n) (nodeRefs n) (nodeReads n) ∧ RPT L u B rest := by
  simp only [RPT]

theorem rpt_src {e} : RPT L u B (.src e) ↔ ExprPT L u B e := by simp only [RPT]
theorem rpt_pend {st e} : RPT L u B (.pend st e) ↔ RPT L u B e := by simp only [RPT]
theorem rpt_val {v fp} : RPT L u B (.val v fp) := by simp only [RPT]
theorem rpt_loc {p fp} : RPT L u B (.loc p fp) := by simp only [RPT]
theorem rpt_hole {fp} : RPT L u B (.hole fp) := by simp only [RPT]

theorem rpt_set {kids : List C.RExpr} {i k'} (h : ∀ k ∈ kids, RPT L u B k) (hk : RPT L u B k') :
    ∀ k ∈ kids.set i k', RPT L u B k := by
  intro k hk'
  rcases List.mem_or_eq_of_mem_set hk' with hk' | rfl
  · exact h k hk'
  · exact hk

theorem rpt_litSlots {x ty} {sts : List InitStep} : ∀ k ∈ litSlots x ty sts, RPT L u B k := by
  intro k hk
  simp only [litSlots, List.mem_map] at hk
  obtain ⟨_, -, rfl⟩ := hk
  exact rpt_op.2 ⟨srcPT_lit0, by simp⟩

theorem rpt_lit {x steps ty kids} (h : SrcPT L u B (stepArrMems steps) (stepArrRefs steps) (stepArrReads steps))
    (hk : ∀ k ∈ kids, RPT L u B k) : RPT L u B (.op (.compoundLit x steps) ty kids) :=
  rpt_op.2 ⟨by simpa [nodeMems, nodeRefs, nodeReads] using h, hk⟩

theorem rpt_lit_inv {x steps ty kids} (h : RPT L u B (.op (.compoundLit x steps) ty kids)) :
    SrcPT L u B (stepArrMems steps) (stepArrRefs steps) (stepArrReads steps) ∧ ∀ k ∈ kids, RPT L u B k := by
  have := rpt_op.1 h
  exact ⟨by simpa [nodeMems, nodeRefs, nodeReads] using this.1, this.2⟩

/-- The kids `ks'`, each among `ks`, keep `RPT`. -/
theorem rpt_sublist {n ty ks ks'} (h : RPT L u B (.op n ty ks)) (hs : ∀ k ∈ ks', k ∈ ks ∨ RPT L u B k) :
    RPT L u B (.op n ty ks') := by
  have := rpt_op.1 h
  refine rpt_op.2 ⟨this.1, fun k hk => ?_⟩
  rcases hs k hk with hk | hk
  · exact this.2 k hk
  · exact hk

/-- **Every redex step keeps `RPT`.** -/
theorem pt_red {a : C.Act} {r r' : C.RExpr} {m m' : C.Mem} (h : Red ⟨L, a⟩ r m r' m') (hd : RPT L u B r) :
    RPT L u B r' := by
  induction h
  case unfold hk =>
    have h0 := exprPT_mk.1 (rpt_src.1 hd)
    refine rpt_op.2 ⟨h0, fun k hk' => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk'
    exact rpt_src.2 (h0.sub (kidsOf_sub hk he))
  case vmUnfold hk =>
    have h0 := exprPT_mk.1 (rpt_src.1 hd)
    refine rpt_op.2 ⟨h0, fun k hk' => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk'
    exact rpt_src.2 (h0.sub (vmKids_sub hk he))
  case allocaUnfold =>
    have h0 := exprPT_mk.1 (rpt_src.1 hd)
    refine rpt_op.2 ⟨h0, fun k hk' => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk'
    have := exprArr_sub he
    exact rpt_src.2 (h0.sub ⟨by simpa [nodeMems] using this.1, by simpa [nodeRefs] using this.2.1,
      by simpa [nodeReads] using this.2.2⟩)
  case logAndL | logOrL =>
    have h0 := (rpt_op.1 hd).1
    split
    all_goals first
      | exact rpt_val
      | exact rpt_seqd.2 ⟨h0, rpt_src.2 (h0.sub (by sub_tac))⟩
  case condL =>
    have h0 := (rpt_op.1 hd).1
    refine rpt_seqd.2 ⟨h0, rpt_src.2 (h0.sub ?_)⟩
    split <;> sub_tac
  case commaL | vlaBoundL =>
    have h0 := (rpt_op.1 hd).1
    exact rpt_seqd.2 ⟨h0, rpt_src.2 (h0.sub (by sub_tac))⟩
  case litStart | litStartAgg =>
    have h0 := exprPT_mk.1 (rpt_src.1 hd)
    refine rpt_op.2 ⟨h0, fun k hk => ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · exact rpt_val
    · exact rpt_litSlots k hk
  case litPick | litPickBF =>
    obtain ⟨h0, hk⟩ := rpt_lit_inv hd
    have he := h0.step_store (List.mem_of_getElem? (by assumption))
    refine rpt_lit h0 fun k hk' => ?_
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact rpt_seqd.2 ⟨srcPT_lit1 he, rpt_src.2 he⟩
    · exact hk k (List.mem_cons_of_mem _ hk')
  case litEval =>
    exact rpt_op.2 ⟨(rpt_seqd.1 hd).1, by simp [rpt_val]⟩
  case litHold =>
    obtain ⟨h0, hk⟩ := rpt_lit_inv hd
    refine rpt_lit h0 fun k hk' => ?_
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact rpt_val
    · rcases mem_litHold hk' with hk' | rfl
      · exact hk k (List.mem_cons_of_mem _ hk')
      · exact rpt_val
  case litStore | litZero | litZeroAgg | litString | litStoreBF | litBFIndet | litZeroBF =>
    rename_i hst
    obtain ⟨h0, hk⟩ := rpt_lit_inv hd
    refine rpt_lit (h0.steps_tail ‹_›) fun k hk' => ?_
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact rpt_val
    · first
        | exact hk k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk'))
        | exact hk k (List.mem_cons_of_mem _ hk')
  case defer => rename_i ih; exact rpt_pend.2 rpt_val
  case pendFire => exact rpt_pend.1 hd
  case pendLift hi =>
    obtain ⟨h0, hk⟩ := rpt_op.1 hd
    exact rpt_pend.2 (rpt_op.2 ⟨h0, rpt_set hk (rpt_pend.1 (hk _ (List.mem_of_getElem? hi)))⟩)
  case pendLiftSeqd =>
    obtain ⟨h0, hk⟩ := rpt_seqd.1 hd
    exact rpt_pend.2 (rpt_seqd.2 ⟨h0, rpt_pend.1 hk⟩)
  case compoundRead =>
    exact rpt_sublist hd fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> simp [rpt_val]
  case compoundDrop | vmCompoundDrop =>
    exact rpt_sublist hd fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> simp
  case vmStride hs =>
    have h0 := (rpt_op.1 hd).1
    exact rpt_sublist hd fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · simp
      · simp
      · exact .inr (rpt_src.2 (h0.sub (vmStride_sub hs)))
  case vmCompoundStride | vmIncDecStride | vmCompoundStrideHeld =>
    have h0 := (rpt_op.1 hd).1
    exact rpt_sublist hd fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl
      all_goals first
        | exact .inr (rpt_src.2 (h0.sub (by sub_tac)))
        | exact .inr rpt_val
        | exact .inl (by simp)
  all_goals first
    | exact rpt_val
    | exact rpt_loc
    | (split <;> first | exact rpt_val | exact rpt_loc)
    | (simp_all [RPT]; done)

/-- `RPT`, kept by a step in a context (`Plug`). -/
theorem pt_plug {e r r' e' : C.RExpr} (hp : Plug e r r' e') (hr : RPT L u B r → RPT L u B r')
    (hd : RPT L u B e) : RPT L u B e' := by
  induction hp with
  | here => exact hr hd
  | kid hi _ ih =>
    obtain ⟨h0, hk⟩ := rpt_op.1 hd
    exact rpt_op.2 ⟨h0, rpt_set hk (ih hr (hk _ (List.mem_of_getElem? hi)))⟩
  | seqd _ ih =>
    obtain ⟨h0, hk⟩ := rpt_seqd.1 hd
    exact rpt_seqd.2 ⟨h0, ih hr hk⟩
  | pend _ ih => exact rpt_pend.2 (ih hr (rpt_pend.1 hd))

/-- `pt_plug` for a returning call's or a builtin's position (`PlugRet`). -/
theorem pt_plugRet {e r r' e' : C.RExpr} (hp : PlugRet e r r' e') (hr : RPT L u B r → RPT L u B r')
    (hd : RPT L u B e) : RPT L u B e' := by
  induction hp with
  | here => exact hr hd
  | kid hi _ ih =>
    obtain ⟨h0, hk⟩ := rpt_op.1 hd
    exact rpt_op.2 ⟨h0, rpt_set hk (ih hr (hk _ (List.mem_of_getElem? hi)))⟩
  | seqd _ ih =>
    obtain ⟨h0, hk⟩ := rpt_seqd.1 hd
    exact rpt_seqd.2 ⟨h0, ih hr hk⟩
  | pend _ ih => exact rpt_pend.2 (ih hr (rpt_pend.1 hd))

theorem pt_plugRed {e r r' e' : C.RExpr} (hp : PlugRed e r r' e') (hr : RPT L u B r → RPT L u B r')
    (hd : RPT L u B e) : RPT L u B e' := by
  unfold PlugRed at hp; split at hp
  · exact pt_plugRet hp hr hd
  · exact pt_plug hp hr hd

/-- The redex in a context has `RPT` when the context does. -/
theorem RPT.of_plug {e r r' e' : C.RExpr} (hp : Plug e r r' e') (hd : RPT L u B e) : RPT L u B r := by
  induction hp with
  | here => exact hd
  | kid hi _ ih => exact ih ((rpt_op.1 hd).2 _ (List.mem_of_getElem? hi))
  | seqd _ ih => exact ih (rpt_seqd.1 hd).2
  | pend _ ih => exact ih (rpt_pend.1 hd)

theorem RPT.of_plugRet {e r r' e' : C.RExpr} (hp : PlugRet e r r' e') (hd : RPT L u B e) : RPT L u B r := by
  induction hp with
  | here => exact hd
  | kid hi _ ih => exact ih ((rpt_op.1 hd).2 _ (List.mem_of_getElem? hi))
  | seqd _ ih => exact ih (rpt_seqd.1 hd).2
  | pend _ ih => exact ih (rpt_pend.1 hd)

/-- `RPT`, kept by a redex step in a context (`RStepA`). -/
theorem pt_rstepA {a : C.Act} {x x' : C.RExpr} {m m' : C.Mem} (h : RStepA L a x m x' m')
    (hd : RPT L u B x) : RPT L u B x' := by
  obtain ⟨r, r', hp, hr⟩ := h
  exact pt_plugRed hp (pt_red hr) hd

/-- `RPT`, kept by redex steps (`RStar`). -/
theorem pt_rstar {a : C.Act} {x x' : C.RExpr} {m m' : C.Mem} (h : RStar L a x m x' m')
    (hd : RPT L u B x) : RPT L u B x' := by
  induction h with
  | refl => exact hd
  | step hs _ ih => exact ih (pt_rstepA hs.toA hd)

/-- `RPT`, kept by the C steps of one step of the lowered code (`RStarB`). -/
theorem pt_rstarB {a : C.Act} {x x' : C.RExpr} {m m' : C.Mem} (h : RStarB L a x m x' m')
    (hd : RPT L u B x) : RPT L u B x' := by
  obtain ⟨x₁, m₁, hs, ⟨rfl, rfl⟩ | ht⟩ := h
  · exact pt_rstar hs hd
  · exact pt_rstepA ht (pt_rstar hs hd)

/-! ### The other expression steps: their results are values -/

theorem pt_volStep {a : C.Act} {r m ev r' m'} (h : VolStep L a r m ev r' m') : RPT L u B r' := by
  cases h <;> exact rpt_val

theorem pt_atomicStep {a : C.Act} {r m acc r' m'} (h : AtomicStep ⟨L, a⟩ r m acc r' m') : RPT L u B r' := by
  cases h <;> first | exact rpt_val | (split <;> exact rpt_val) | (simp_all [RPT]; done)

theorem pt_atomicVolStep {a : C.Act} {r m ev r' m'} (h : AtomicVolStep L a r m ev r' m') : RPT L u B r' := by
  cases h <;> exact pt_atomicStep ‹_›

theorem pt_volRMW {T es P r m evs r' m'} (h : VolRMW T es P r m evs r' m') : RPT L u B r' := by
  cases h <;> first | exact rpt_val | (split <;> exact rpt_val) | (simp_all [RPT]; done)

/-- The enclosing expression of a statement expression at statement
position, filled with `void`, keeps `RPT`. -/
theorem pt_seHole {e e'} (hp : Plug e (.hole []) (.val .void []) e')
    (hd : RPT L u B e) : RPT L u B e' :=
  pt_plug hp (fun _ => rpt_val) hd

end VerifiedCC.Proof.Lower
