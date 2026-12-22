/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.CallCond
import TrackerTheorems.Logic.Call1

/-!
# The conditional operator of pointer type

`c ? t : e` whose branches are pure pointers (`ptrVal`), such as
`a ? a : b` (C17 6.5.15p4): the condition is evaluated, then only the
branch it picks, and the result is that branch's value. The condition is
a pure integer or a pure pointer, whose truth is its comparison with
null (C17 6.5.15p4, 6.5.9p6: a null pointer is false, a pointer to a
live object true; `ptrTruthVal`). `CondFP` is the conditional as it is
evaluated, the pointer counterpart of the integer `CondF`; every execution from its
source reaches the picked branch's pointer, the memory unchanged
(`exec_condP`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

variable {X : Ctx} {m m' : Mem} {c t e : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {bc : Bool}
  {q : Ptr}

/-- The condition's node, its operand once a value one whose truth every
memory with `m`'s cells gives (an integer, or a null pointer or a pointer
into a live block). -/
theorem inert_cond_opT {L : Linked} {a : Act} {k : RExpr} (hk : ∀ st r, k ≠ .pend st r)
    (hv : ∀ v fp, k = .val v fp → ∀ m₁, CellsEq m₁ m → ∃ b, truth m₁ v = some b) (hl : ∀ p fp, k ≠ .loc p fp) :
    Inert L a m (.op (.cond c t e) ty [k]) where
  notBuiltin := rfl
  notCall := by intros; simp
  notVol := by intro _ _ _ _ h; cases h
  notVolRedex := by simp [VolRedex]
  notAtomic := by intro _ _ _ _ _ h; cases h
  notAtomicVol := by intro _ _ _ _ _ h; cases h
  notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
  notAtomicUBSome := by intro _ _ h; cases h
  notAgg := by intro _ _ _ h; cases h; simp [AggNodeIn]
  notStmtExpr := by intros; simp
  notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
  notVolRMWRedex := by simp [VolRMWRedex]
  notUB := by
    have hred : ∀ m₁, CellsEq m₁ m → RedInSlice L.target (L.enums a.unit) (.op (.cond c t e) ty [k]) →
        ∃ r' m', Red ⟨L, a⟩ (.op (.cond c t e) ty [k]) m₁ r' m' := by
      intro m₁ hc hs
      simp only [RedInSlice, List.mem_singleton, forall_eq] at hs
      obtain ⟨hd, -⟩ := hs
      cases k with
      | val v fp => obtain ⟨b, hb⟩ := hv v fp rfl m₁ hc; exact ⟨_, _, .condL hb⟩
      | loc p fp => exact (hl p fp rfl).elim
      | _ => simp [RExpr.done] at hd
    intro h
    cases h
    all_goals first
      | exact ‹¬ ∃ _ _, _› (hred _ (cellsEq_revealMore ‹_›) ‹_›)
      | (cases ‹BFRedex _ _ _›; done)
      | simp_all [RedReadsChar, readTarget, accessed, NullptrRedex, vaAccessed]
  slice hs := by
    simp only [RedInSlice, List.mem_singleton, forall_eq] at hs
    obtain ⟨hd, -⟩ := hs
    cases k with
    | val v fp => obtain ⟨b, hb⟩ := hv v fp rfl m (cellsEq_refl m); exact ⟨_, _, .condL hb⟩
    | loc p fp => exact (hl p fp rfl).elim
    | _ => simp [RExpr.done] at hd

theorem PE.not_loc_ptr {p : Ptr} {fp : Footprint} (h : PE X m e (.loc p fp)) (hv : (ptrVal X m e).isSome) : False := by
  cases h <;> simp [ptrVal] at hv

section
variable (X : Ctx) (m : Mem) (c t e : Ast.Expr) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (bc : Bool) (q : Ptr)

/-- The truth `bc` of a pure condition `c`: an integer's comparison with
0, or a pointer's with null (`ptrTruthVal`). -/
def CondTruth : Prop :=
  (∃ x, pureVal X m c = some x ∧ bc = (x != 0)) ∨
    (pureVal X m c = none ∧ ∃ p x, ptrVal X m c = some p ∧ ptrTruthVal m p = some x ∧ bc = (x != 0))

/-- The operands of `c ? t : e` of pointer type `ty`: the condition has
truth `bc`, and the picked branch is the pure pointer `q`. -/
structure CondOKP : Prop where
  cv : CondTruth X m c bc
  bv : ptrVal X m (if bc then t else e) = some q
  ptr : ∃ p, ty.ty = .pointer p

/-- **`c ? t : e` of pointer type as it is evaluated in `m`** (`CondF`,
its value the pointer `q`). -/
inductive CondFP : RExpr → Prop
  | src : CondFP (.src (.mk (.cond c t e) ty cat loc))
  | cnd {k} : PE X m c k → CondFP (.op (.cond c t e) ty [k])
  | br {fp k} : Reads fp → PE X m (if bc then t else e) k → CondFP (.seqd (.cond c t e) ty fp k)
  | val {fp} : Reads fp → CondFP (.val (.ptr q) fp)
end

theorem CondTruth.good (h : CondTruth X m c bc) : Good X m c := by
  rcases h with ⟨x, hx, -⟩ | ⟨-, p, -, hp, -, -⟩
  · exact good_of_pureVal hx
  · exact good_of_ptrVal hp

/-- A done condition is a value with truth `bc`, in every memory with
`m`'s cells. -/
theorem CondTruth.done {k : RExpr} (h : CondTruth X m c bc) (hk : PE X m c k) (hd : k.done.isSome) :
    ∃ v fp, k = .val v fp ∧ Reads fp ∧ ∀ m₁, CellsEq m₁ m → truth m₁ v = some bc := by
  rcases h with ⟨x, hx, rfl⟩ | ⟨hn, p, x, hp, ht, rfl⟩
  · obtain ⟨y, f, hy, hf, rfl⟩ := hk.done_val hd (by simp [hx])
    rw [hx] at hy; cases hy
    exact ⟨_, _, rfl, hf, fun _ _ => rfl⟩
  · obtain ⟨q', f, hq, hf, rfl⟩ := hk.done_ptr hd (by simp [hp])
    rw [hp] at hq; cases hq
    exact ⟨_, _, rfl, hf, fun m₁ hc => truth_ptr (by rw [ptrTruthVal_cellsEq hc]; exact ht)⟩

theorem CondTruth.not_loc {k : RExpr} (h : CondTruth X m c bc) (hk : PE X m c k) : ∀ p fp, k ≠ .loc p fp := by
  intro p fp he; subst he
  rcases h with ⟨x, hx, -⟩ | ⟨-, p', -, hp, -, -⟩
  · exact hk.not_loc (by simp [hx])
  · exact hk.not_loc_ptr (by simp [hp])

section
variable {X : Ctx} {m m' : Mem}

theorem CondFP.step {r₀ x k k' : RExpr} (h : CondFP X m c t e ty cat loc bc q k) (hok : CondOKP X m c t e ty bc q)
    (hp : Plug k r₀ x k') (hr : Red X r₀ m x m') : m' = m ∧ CondFP X m c t e ty cat loc bc q k' ∧ μ k' < μ k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_cond_src hr
    exact ⟨rfl, .cnd (.src hok.cv.good), by simp [μ, μl, esz]⟩
  | cnd hk =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · obtain ⟨v, fp, bb, rfl, hb, rfl, rfl⟩ := red_cond_op (fun st r he => by subst he; exact hk.not_pend) hr
      obtain ⟨v', f, he, hf, ht⟩ := hok.cv.done hk (by simp [RExpr.done])
      cases he
      rw [ht _ (cellsEq_refl _)] at hb; cases hb
      refine ⟨rfl, .br (reads_settle hf) (.src (good_of_ptrVal hok.bv)), ?_⟩
      cases bc <;> simp [μ, μl] <;> omega
    · obtain ⟨rfl, hk', hlt⟩ := pe_plug_red hk hp₁ hr
      exact ⟨rfl, .cnd hk', by simp only [μ, μl]; omega⟩
  | br hf hk =>
    rcases plug_seqd_inv hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · obtain ⟨v, fp', g, rfl, hg, rfl, rfl⟩ := red_cond_seqd (fun st r he => by subst he; exact hk.not_pend) hr
      obtain ⟨y, f, hy, hf', he⟩ := hk.done_ptr (by simp [RExpr.done]) (by rw [hok.bv]; rfl)
      cases he; rw [hok.bv] at hy; cases hy
      obtain ⟨pt, hpt⟩ := hok.ptr
      rw [hpt] at hg
      rcases hg with ⟨ha, -⟩ | ⟨-, rfl⟩
      · exact absurd ha nofun
      · exact ⟨rfl, .val (by simpa using reads_append hf hf'), by simp [μ]⟩
    · obtain ⟨rfl, hk', hlt⟩ := pe_plug_red hk hp₁ hr
      exact ⟨rfl, .br hf hk', by simp only [μ]; omega⟩
  | val => obtain ⟨rfl, rfl⟩ := plug_val hp; cases hr

theorem CondFP.redexes {L : Linked} {a : Act} {k : RExpr} (h : CondFP ⟨L, a⟩ m c t e ty cat loc bc q k)
    (hok : CondOKP ⟨L, a⟩ m c t e ty bc q) : Redexes L a m k := by
  cases h with
  | src => exact .src (by intros; simp)
  | cnd hk =>
    refine .op (.inl (inert_cond_opT (fun st r he => by subst he; exact hk.not_pend) (fun v fp he => ?_)
      (hok.cv.not_loc hk))) (fun k hk' => ?_)
    · subst he
      obtain ⟨v', f, he, -, ht⟩ := hok.cv.done hk (by simp [RExpr.done])
      cases he
      exact fun m₁ hc => ⟨_, ht m₁ hc⟩
    · simp at hk'; subst hk'; exact .pe hk
  | br _ hk =>
    exact .seqd (.inl (inert_cond_seqd (fun st r he => by subst he; exact hk.not_pend)
      (fun p fp he => by subst he; exact hk.not_loc_ptr (by rw [hok.bv]; rfl)))) (.pe hk)
  | val => exact .val

theorem CondFP.reads {k : RExpr} (h : CondFP X m c t e ty cat loc bc q k) : Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | cnd hk => simpa [RExpr.touched, touchedList] using hk.reads
  | br hf hk => simpa [RExpr.touched] using reads_append hf hk.reads
  | val hf => exact hf

theorem CondFP.done {k : RExpr} {fp : Footprint} (h : CondFP X m c t e ty cat loc bc q k) (hd : k.done = some fp) :
    k = .val (.ptr q) fp ∧ Reads fp := by
  cases h with
  | val hf => simp [RExpr.done] at hd; subst hd; exact ⟨rfl, hf⟩
  | _ => simp [RExpr.done] at hd

theorem CondFP.not_plug_call {k x k' : RExpr} {fn : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {gen : Bool}
    {ty' : QualType} {kids : List RExpr} (h : CondFP X m c t e ty cat loc bc q k)
    (hp : Plug k (.op (.call fn args fty gen) ty' kids) x k') : False := by
  cases h with
  | src => cases (plug_src hp).1
  | cnd hk =>
    rcases plug_single hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hk; cases he₀
  | br _ hk =>
    rcases plug_seqd_inv hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hk; cases he₀
  | val => cases (plug_val hp).1

theorem CondFP.progress {k : RExpr} (h : CondFP X m c t e ty cat loc bc q k) (hok : CondOKP X m c t e ty bc q)
    (hd : k.done = none) : ∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x m := by
  cases h with
  | src => exact ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | @cnd k hk =>
    cases hdk : k.done with
    | none =>
      obtain ⟨r₀, x, k', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red hk hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀.not_builtin, hr⟩
    | some _ =>
      obtain ⟨v, fp, rfl, -, ht⟩ := hok.cv.done hk (by simp [hdk])
      exact ⟨_, _, _, .here, rfl, .condL (ht m (cellsEq_refl m))⟩
  | @br fp k _ hk =>
    cases hdk : k.done with
    | none =>
      obtain ⟨r₀, x, k', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red hk hdk
      exact ⟨r₀, x, _, .seqd hp, he₀.not_builtin, hr⟩
    | some _ =>
      obtain ⟨y, fp', -, -, rfl⟩ := hk.done_ptr (by simp [hdk]) (by rw [hok.bv]; rfl)
      obtain ⟨pt, hpt⟩ := hok.ptr
      exact ⟨_, _, _, .here, rfl, .valR (.inl ⟨c, t, e, rfl⟩) (.inr ⟨(fun ha => by rw [hpt] at ha; cases ha), rfl⟩)⟩
  | val => simp [RExpr.done] at hd
end

theorem CondFP.not_plugRet_call {k x k' : RExpr} {fn : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {gen : Bool}
    {ty' : QualType} {kids : List RExpr} (h : CondFP X m c t e ty cat loc bc q k)
    (hp : PlugRet k (.op (.call fn args fty gen) ty' kids) x k') : False := by
  cases h with
  | src => cases (plugRet_src hp).1
  | cnd hk =>
    rcases plugRet_single hp with he | ⟨k₁, hp₁⟩
    · cases he
    · obtain ⟨e₀, he₀⟩ := plugRet_PE hp₁ hk; cases he₀
  | br _ hk =>
    rcases plugRet_seqd_inv hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · obtain ⟨e₀, he₀⟩ := plugRet_PE hp₁ hk; cases he₀
  | val => cases (plugRet_val hp).1

/-- **`c ? t : e` of pointer type reaches the picked branch's pointer**
(module documentation): every execution from its source evaluates the
condition, then only the branch its truth `bc` picks, reaching that
branch's value `q`, the memory unchanged. It makes no call, so it asks
nothing of the environment. -/
theorem exec_condP {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {cc : ExprCont} {kk : Cont}
    {stk : List Frame} (hc : NotAsm cc) (hok : CondOKP ⟨L, a⟩ m c t e ty bc q) :
    Exec L E log (fun s => ∃ fp, s = .expr (.val (.ptr q) fp) cc kk a stk m)
      (.expr (.src (.mk (.cond c t e) ty cat loc)) cc kk a stk m) := by
  suffices h : ∀ n k, μ k = n → CondFP ⟨L, a⟩ m c t e ty cat loc bc q k →
      Exec L E log (fun s => ∃ fp, s = .expr (.val (.ptr q) fp) cc kk a stk m) (.expr k cc kk a stk m) from
    h _ _ rfl .src
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro k hμ h
    cases hd : k.done with
    | some fp =>
      obtain ⟨rfl, -⟩ := h.done hd
      exact .done ⟨fp, rfl⟩
    | none =>
      have hrd := h.redexes hok
      have hin : ∀ r₀ x r', Plug k r₀ x r' → Inert L a m r₀ := fun r₀ x r' hp =>
        (hrd.plug _ _ _ hp).resolve_right fun ⟨_, _, _, _, _, _, he, _⟩ => by subst he; exact h.not_plug_call hp
      have hinR : ∀ r₀ x r', PlugRet k r₀ x r' → Inert L a m r₀ := fun r₀ x r' hp =>
        (hrd.plugRet _ _ _ hp).resolve_right fun ⟨_, _, _, _, _, _, he, _⟩ => by
          subst he; exact h.not_plugRet_call hp
      have hnc := not_exprConflict_of_reads h.reads
      obtain ⟨r₀, y, r', hp, hb, hred⟩ := h.progress hok hd
      refine .step (step_of_red hnc hb hp hred) (fun l s hs => (step_inert hin hinR hnc hd hc hs).1) fun s hs => ?_
      obtain ⟨-, r₀, x, r', m', hp, hr, rfl⟩ := step_inert hin hinR hnc hd hc hs
      obtain ⟨rfl, h', hlt⟩ := h.step hok hp hr
      exact ih _ (hμ ▸ hlt) _ rfl h'

end VerifiedCC.Logic
