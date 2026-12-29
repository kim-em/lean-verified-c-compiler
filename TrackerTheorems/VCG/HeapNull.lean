/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AllocNull
import TrackerTheorems.VCG.HeapPtr
import TrackerTheorems.VCG.PtrEq
import TrackerTheorems.VCG.AmbRedB

/-!
# `if (q == NULL)` for a heap pointer whose lower candidate may be dead

`q == NULL` and `q != NULL` (C17 6.5.9p6), `q` a pointer `HeapPtr`
admits: any pointer whose normal form (`Mem.norm`) is the start
`.blk b 0` of a live block `b` (a literal block start, or an ambiguity
committed to `b`), or an ambiguity `.amb b₁ b i` with no choice made
(`Mem.IntToPtr.two`'s result). Pointer equality with `NULL` is false
whatever `b₁` is, so `q == NULL` is `0` and `q != NULL` is `1`:
`Red.ptrEq` compares `Mem.norm`, which is the ambiguity itself with both
blocks alive and `.blk b 0` with `b₁` dead (`Mem.norm` picks the live
candidate, the repository's TS 6010 model; C17 6.2.4p2 ends `b₁`'s
lifetime). `condVal` (through `ptrEqVal`, on the raw pointers) has no
value for the second: `ambNonNullB` asks both blocks alive. The rules
here run the comparison on the normal forms instead (`EqFacts`), the
operands pure (`PE`).

* `EqFacts`: what the comparison needs, in the memory it is made in.
  `EqFacts.ofNorm` from `ptrEqVal` of the normal forms;
  `EqFacts.heapNullR`, `EqFacts.heapNullL` from `HeapPtr`.
* `reach_ptrEqF`; `reach_vcg_iteEqF`, `reach_vcg_iteHeapNullR`,
  `reach_vcg_iteHeapNullL`.
-/

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

namespace VerifiedCC.Logic.VCG

/-! ### The comparison's facts -/

/-- **What the comparison of `p` with `q` needs, in the memory `M` it is
made in**, as `NullFacts`: `Red.ptrEq` has an outcome in every memory
with more addresses revealed, and every outcome in `M` is `r₀`, an
observation that holds in every consistent placement (`ObsCon`). -/
def EqFacts (M : Mem) (p q : Ptr) (r₀ : Bool) : Prop :=
  (∀ m₁, Mem.RevealMore M m₁ → ∃ r, m₁.PtrEq (m₁.norm p) (m₁.norm q) r) ∧
  ∀ r, M.PtrEq (M.norm p) (M.norm q) r → r = r₀ ∧ ObsCon M ⟨(M.norm p).loc, (M.norm q).loc, r₀⟩

/-- **`EqFacts` from `ptrEqVal` of the normal forms.** -/
theorem EqFacts.ofNorm {M : Mem} {p q : Ptr} {r₀ : Bool} (hv : ptrEqVal M (M.norm p) (M.norm q) = some r₀) :
    EqFacts M p q r₀ := by
  refine ⟨fun m₁ hrm => ?_, fun r hr => ⟨ptrEqVal_det hv hr, ptrEqVal_obsCon hv⟩⟩
  obtain ⟨hl₁, hl₂⟩ := ptrEqVal_live hv
  rw [revealMore_norm hrm, revealMore_norm hrm]
  exact ptrEq_exists (livePtr_cellsLE (cellsLE_revealMore hrm) hl₁) (livePtr_cellsLE (cellsLE_revealMore hrm) hl₂)

/-- **A pointer `HeapPtr` admits, its block alive, is not null in the
memory's reading**, every block not at address 0 (`nonNullB`, as
`MemOK.nonNullB` gives): its normal form is `.blk b 0`, or the
uncommitted ambiguity itself with both candidates alive
(`ambNonNullB`). -/
theorem ptrEqVal_heapNull {M : Mem} {q : Ptr} {b : BlockId} (hq : HeapPtr M q b) (hb : M.isAlive b)
    (hn : ∀ b o, nonNullB M b o = true) : ptrEqVal M (M.norm q) (.addr 0) = some false := by
  have hab := aliveB_iff.mpr hb
  rcases hq with h | ⟨-, b₁, i, -, rfl, hc⟩
  · rw [h]; simp [ptrEqVal, hab, hn]
  · by_cases ha₁ : M.aliveB b₁ = true
    · simp [Mem.norm, hc, hab, ha₁, ptrEqVal, ambNonNullB, hn]
    · simp [Mem.norm, hc, hab, ha₁, ptrEqVal, hn]

theorem EqFacts.heapNullR {M : Mem} {q : Ptr} {b : BlockId} (hq : HeapPtr M q b) (hb : M.isAlive b)
    (hn : ∀ b o, nonNullB M b o = true) : EqFacts M q (.addr 0) false :=
  .ofNorm (by simpa [Mem.norm] using ptrEqVal_heapNull hq hb hn)

theorem EqFacts.heapNullL {M : Mem} {q : Ptr} {b : BlockId} (hq : HeapPtr M q b) (hb : M.isAlive b)
    (hn : ∀ b o, nonNullB M b o = true) : EqFacts M (.addr 0) q false := by
  refine .ofNorm ?_
  have h := ptrEqVal_heapNull hq hb hn
  generalize M.norm q = q' at h
  simp only [Mem.norm]
  cases q' <;> simp_all [ptrEqVal]
  exact Ne.symm ‹_›

/-! ### The engine -/

section
variable (L : Linked) (ac : Act) (M : Mem) (o : CmpOp) (a b : Ast.Expr) (fe : Bool) (ty : QualType)
  (cat : ValueCat) (loc : SrcPos) (p q : Ptr) (r₀ : Bool)

/-- The comparison's value. -/
abbrev eqx (o : CmpOp) (r₀ : Bool) : Int := if r₀ = (o == .eq) then 1 else 0

/-- **The forms of `a == b`** (or `!=`): the operands pure in `M`, the
done form in the memory with the comparison's observation. -/
inductive EF : RExpr → Mem → Prop
  | src : EF (.src (.mk (.cmp o .pointer a b fe) ty cat loc)) M
  | node {ka kb} : PE ⟨L, ac⟩ M a ka → PE ⟨L, ac⟩ M b kb → EF (.op (.cmp o .pointer a b fe) ty [ka, kb]) M
  | done {fp} : Reads fp → EF (.val (.int (eqx o r₀)) fp) (M.observe (M.norm p) (M.norm q) r₀)

end

/-- The work left. -/
def efW (a b : Ast.Expr) : RExpr → Nat
  | .src _ => ew a + ew b + 2
  | .op _ _ kids => Wl kids + 1
  | _ => 0

/-- **The premises of `a == b`** (or `!=`): the operands' pointer values
in `M`, and the comparison's facts there. -/
structure EqH (X : Ctx) (M : Mem) (o : CmpOp) (a b : Ast.Expr) (p q : Ptr) (r₀ : Bool) : Prop where
  ho : o = .eq ∨ o = .ne
  va : ptrVal X M a = some p
  vb : ptrVal X M b = some q
  facts : EqFacts M p q r₀

section
variable {L : Linked} {ac : Act} {M : Mem} {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType}
  {cat : ValueCat} {loc : SrcPos} {p q : Ptr} {r₀ : Bool} (h : EqH ⟨L, ac⟩ M o a b p q r₀)
include h

theorem EqH.done_a {ka : RExpr} (hpa : PE ⟨L, ac⟩ M a ka) (hd : ka.done.isSome) :
    ∃ f, ka = .val (.ptr p) f ∧ Reads f := by
  obtain ⟨p', f, hp, hf, rfl⟩ := hpa.done_ptr hd (by simp [h.va])
  rw [h.va] at hp; cases hp
  exact ⟨f, rfl, hf⟩

theorem EqH.done_b {kb : RExpr} (hpb : PE ⟨L, ac⟩ M b kb) (hd : kb.done.isSome) :
    ∃ f, kb = .val (.ptr q) f ∧ Reads f := by
  obtain ⟨q', f, hq, hf, rfl⟩ := hpb.done_ptr hd (by simp [h.vb])
  rw [h.vb] at hq; cases hq
  exact ⟨f, rfl, hf⟩

theorem EqH.red_exists {ka kb : RExpr} (hpa : PE ⟨L, ac⟩ M a ka) (hpb : PE ⟨L, ac⟩ M b kb)
    (hda : ka.done.isSome) (hdb : kb.done.isSome) {m₁ : Mem} (hrm : Mem.RevealMore M m₁) :
    ∃ r' m', Red ⟨L, ac⟩ (.op (.cmp o .pointer a b fe) ty [ka, kb]) m₁ r' m' := by
  obtain ⟨f₁, rfl, hf₁⟩ := h.done_a hpa hda
  obtain ⟨f₂, rfl, hf₂⟩ := h.done_b hpb hdb
  obtain ⟨r, hr⟩ := h.facts.1 m₁ hrm
  refine ⟨_, _, .ptrEq h.ho (noConflict_reads fun f hf => ?_) hr⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact hf₁
  · exact hf₂

theorem EqH.red_node {ka kb : RExpr} (hpa : PE ⟨L, ac⟩ M a ka) (hpb : PE ⟨L, ac⟩ M b kb) {r' : RExpr} {m' : Mem}
    (hr : Red ⟨L, ac⟩ (.op (.cmp o .pointer a b fe) ty [ka, kb]) M r' m') :
    ∃ fp, r' = .val (.int (eqx o r₀)) fp ∧ Reads fp ∧ m' = M.observe (M.norm p) (M.norm q) r₀ := by
  have hho := h.ho
  cases hr
  case ptrEq hpq =>
    obtain ⟨f₁, e₁, hf₁⟩ := h.done_a hpa (by simp [RExpr.done])
    obtain ⟨f₂, e₂, hf₂⟩ := h.done_b hpb (by simp [RExpr.done])
    cases e₁; cases e₂
    obtain ⟨rfl, -⟩ := h.facts.2 _ hpq
    exact ⟨_, rfl, reads_append hf₁ hf₂, rfl⟩
  case ptrRel => rcases hho with rfl | rfl <;> simp_all
  case cmpNullptr =>
    obtain rfl | rfl := ‹_ = Val.int 0 ∨ _ = Val.int 0›
    · exact (pureVal_ptrVal hpa.int_inv.1 h.va).elim
    · exact (pureVal_ptrVal hpb.int_inv.1 h.vb).elim
  case pendLift => exact (getElem_pair_pend hpa hpb ‹_›).elim
  all_goals rcases hho with rfl | rfl <;>
    simp_all [cmpIsInt, cmpFltOf, cmpCplxOf, storeLhs, compoundLhs, vmStride, Ast.Expr.ty]

theorem EqH.inert_node {ka kb : RExpr} (hpa : PE ⟨L, ac⟩ M a ka) (hpb : PE ⟨L, ac⟩ M b kb) :
    Inert L ac M (.op (.cmp o .pointer a b fe) ty [ka, kb]) :=
  inert_cmp fun _ hrm hk => h.red_exists hpa hpb (hk _ (by simp)) (hk _ (by simp)) hrm

omit h in
theorem EF.nc {k : RExpr} {m : Mem} (hf : EF L ac M o a b fe ty cat loc p q r₀ k m) : ¬ ExprConflict k := by
  cases hf with
  | src => exact not_exprConflict_src
  | node hpa hpb =>
    exact not_exprConflict_two hpa.not_exprConflict hpb.not_exprConflict
      (not_kidsConflict_pair (conflict_reads hpa.reads hpb.reads) (conflict_reads hpb.reads hpa.reads))
  | done => rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1


theorem EF.inert {k r₁ x' k' : RExpr} {m : Mem} (hf : EF L ac M o a b fe ty cat loc p q r₀ k m)
    (hp : Plug k r₁ x' k') : Inert L ac m r₁ := by
  cases hf with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hpa hpb =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact h.inert_node hpa hpb
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' hpa; exact he₀.inert
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' hpb; exact he₀.inert
  | done => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem EF.inertRet {k r₁ x' k' : RExpr} {m : Mem} (hf : EF L ac M o a b fe ty cat loc p q r₀ k m)
    (hp : PlugRet k r₁ x' k') : Inert L ac m r₁ := by
  cases hf with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hpa hpb =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact h.inert_node hpa hpb
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' hpa; exact he₀.inert
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' hpb; exact he₀.inert
  | done => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

theorem EF.step {k r₁ x' k' : RExpr} {m m' : Mem} (hf : EF L ac M o a b fe ty cat loc p q r₀ k m)
    (hp : Plug k r₁ x' k') (hred : Red ⟨L, ac⟩ r₁ m x' m') :
    EF L ac M o a b fe ty cat loc p q r₀ k' m' ∧ efW a b k' < efW a b k := by
  cases hf with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.node (.src (.inr (.inr (.inl (by simp [h.va]))))) (.src (.inr (.inr (.inl (by simp [h.vb]))))),
        by simp [efW, Wl, W]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node ka kb hpa hpb =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨ka', hp', rfl⟩ | ⟨kb', hp', rfl⟩
    · obtain ⟨fp, rfl, hfp, rfl⟩ := h.red_node hpa hpb hred
      exact ⟨.done hfp, by simp [efW]⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hpa
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨.node (back hx) hpb, by simp [efW, Wl]; omega⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hpb
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨.node hpa (back hx), by simp [efW, Wl]; omega⟩
  | done => obtain ⟨rfl, -⟩ := plug_val hp; cases hred

theorem EF.exists {k : RExpr} {m : Mem} (hf : EF L ac M o a b fe ty cat loc p q r₀ k m) (hd : k.done = none) :
    ∃ r₁ x' k' m', Plug k r₁ x' k' ∧ Red ⟨L, ac⟩ r₁ m x' m' ∧ r₁.isBuiltin = false := by
  cases hf with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node ka kb hpa hpb =>
    cases hda : ka.done with
    | none =>
      obtain ⟨r₁, x', r', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red hpa hda
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hr, he₀.not_builtin⟩
    | some _ =>
      cases hdb : kb.done with
      | none =>
        obtain ⟨r₁, x', r', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red hpb hdb
        exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hr, he₀.not_builtin⟩
      | some _ =>
        obtain ⟨r', m', hred⟩ := h.red_exists (fe := fe) (ty := ty) hpa hpb (by simp [hda]) (by simp [hdb]) .refl
        exact ⟨_, _, _, _, .here, hred, rfl⟩
  | done => simp [RExpr.done] at hd

end

/-! ### Reach rules -/

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {ac : Act} {M : Mem} {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
  {p q : Ptr} {r₀ : Bool}

/-- **`a == b` (or `!=`) evaluates silently** to the comparison's value,
the exit memory `M` with its observation. -/
theorem reach_ptrEqF (hIK : IKeep I K) (h : EqH ⟨L, ac⟩ M o a b p q r₀) {ec : ExprCont} {k : Cont}
    {stk : List Frame} (hc : NotAsm ec)
    (hI : I (.expr (.src (.mk (.cmp o .pointer a b fe) ty cat loc)) ec k ac stk M, log))
    (hk : ∀ fp, I (.expr (.val (.int (eqx o r₀)) fp) ec k ac stk (M.observe (M.norm p) (M.norm q) r₀), log) →
      Reach (openLTS L E') I W Q (.expr (.val (.int (eqx o r₀)) fp) ec k ac stk
        (M.observe (M.norm p) (M.norm q) r₀), log)) :
    Reach (openLTS L E') I W Q (.expr (.src (.mk (.cmp o .pointer a b fe) ty cat loc)) ec k ac stk M, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (.mk (.cmp o .pointer a b fe) ty cat loc)) ec k ac stk M) rfl
    (EF L ac M o a b fe ty cat loc p q r₀) (efW a b) ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m hf
    cases hf with
    | src => exact Kept.refl _
    | node => exact Kept.refl _
    | done => exact Kept.of_blocks rfl (Nat.le_refl _)
  · intro r m hf hd
    obtain ⟨r₁, x, k', m', hp, hred, hb⟩ := hf.exists h hd
    exact step_of_red hf.nc hb hp hred
  · intro r m hf hd l st hs
    obtain ⟨rfl, r₁, x, r', m', hp, hred, rfl⟩ := step_inert (fun _ _ _ hp => hf.inert h hp)
      (fun _ _ _ hp => hf.inertRet h hp) hf.nc hd hc hs
    obtain ⟨h', hw'⟩ := hf.step h hp hred
    exact ⟨rfl, r', m', rfl, h', hw'⟩
  · intro r m hf hd hI'
    cases hf with
    | done => exact hk _ hI'
    | _ => simp [RExpr.done] at hd

end

/-! ### Statement rules -/

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {p q : Ptr}
  {r₀ : Bool}

/-- **`if (a == b) t else e`** (or `!=`) from the comparison's facts on
the normal forms (`EqH`), as `reach_vcg_iteC`: the branch the outcome
`r₀` picks, at a memory `M` observed. -/
theorem reach_vcg_iteEqF (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {t e : Stmt}
    (h : EqH ⟨L, A⟩ M o a b p q r₀) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (.mk (.cmp o .pointer a b fe) ty cat loc) t e) k A stk M, log))
    (ht : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      eqx o r₀ ≠ 0 → I (.stmt t k A stk M', log) → Reach (openLTS L E) I W Q (.stmt t k A stk M', log))
    (hf : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      eqx o r₀ = 0 → I (.stmt e k A stk M', log) → Reach (openLTS L E) I W Q (.stmt e k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (.mk (.cmp o .pointer a b fe) ty cat loc) t e) k A stk M, log) := by
  have ho : Observed M (M.observe (M.norm p) (M.norm q) r₀) := by
    obtain ⟨r, hr⟩ := h.facts.1 M .refl
    exact Observed.observe_obsCon (h.facts.2 r hr).2
  obtain ⟨cs, hF'⟩ := hF.observed ho
  refine Only.reachSame hIK ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl rfl hI fun hI₀ =>
    reach_ptrEqF hIK h notAsm_ite hI₀ fun fp hI₁ => ?_
  by_cases hx : eqx o r₀ = 0
  · refine Only.reachSame hIK ?_ rfl rfl hI₁ (hf cs _ hF' ho (by simpa using hK) hx)
    simpa [hx] using (only_iteV (L := L) (E := E) (log := log) (x := eqx o r₀) (fp := fp) (t := t) (e := e)
      (k := k) (a := A) (stk := stk) (m := M.observe (M.norm p) (M.norm q) r₀))
  · refine Only.reachSame hIK ?_ rfl rfl hI₁ (ht cs _ hF' ho (by simpa using hK) hx)
    simpa [hx] using (only_iteV (L := L) (E := E) (log := log) (x := eqx o r₀) (fp := fp) (t := t) (e := e)
      (k := k) (a := A) (stk := stk) (m := M.observe (M.norm p) (M.norm q) r₀))

/-- **`if (a == NULL) t else e`** (or `!=`), `a` a heap pointer `q`
(`HeapPtr`: any pointer whose normal form is the start of `bh`, or an
uncommitted ambiguity whose lower candidate may be dead) of a live block
`bh`: pointer equality is false, so `==` gives `0` and `!=` gives `1`. nauty's
`if (canong_arg == NULL)`. -/
theorem reach_vcg_iteHeapNullR (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {t e : Stmt}
    (ho : o = .eq ∨ o = .ne) (hva : ptrVal ⟨L, A⟩ M a = some q) (hvb : ptrVal ⟨L, A⟩ M b = some (.addr 0))
    {bh : BlockId} (hq : HeapPtr M q bh) (hb : M.isAlive bh) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (.mk (.cmp o .pointer a b fe) ty cat loc) t e) k A stk M, log))
    (ht : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      eqx o false ≠ 0 → I (.stmt t k A stk M', log) → Reach (openLTS L E) I W Q (.stmt t k A stk M', log))
    (hf : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      eqx o false = 0 → I (.stmt e k A stk M', log) → Reach (openLTS L E) I W Q (.stmt e k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (.mk (.cmp o .pointer a b fe) ty cat loc) t e) k A stk M, log) :=
  reach_vcg_iteEqF hIK hF ⟨ho, hva, hvb, .heapNullR hq hb fun _ _ => hF.base.ok.nonNullB _ _⟩ hK hI ht hf

/-- **`if (NULL == a) t else e`** (or `!=`), as `reach_vcg_iteHeapNullR`. -/
theorem reach_vcg_iteHeapNullL (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {t e : Stmt}
    (ho : o = .eq ∨ o = .ne) (hva : ptrVal ⟨L, A⟩ M a = some (.addr 0)) (hvb : ptrVal ⟨L, A⟩ M b = some q)
    {bh : BlockId} (hq : HeapPtr M q bh) (hb : M.isAlive bh) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (.mk (.cmp o .pointer a b fe) ty cat loc) t e) k A stk M, log))
    (ht : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      eqx o false ≠ 0 → I (.stmt t k A stk M', log) → Reach (openLTS L E) I W Q (.stmt t k A stk M', log))
    (hf : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      eqx o false = 0 → I (.stmt e k A stk M', log) → Reach (openLTS L E) I W Q (.stmt e k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (.mk (.cmp o .pointer a b fe) ty cat loc) t e) k A stk M, log) :=
  reach_vcg_iteEqF hIK hF ⟨ho, hva, hvb, .heapNullL hq hb fun _ _ => hF.base.ok.nonNullB _ _⟩ hK hI ht hf

end

end VerifiedCC.Logic.VCG
