/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Call

/-!
# The redexes of an expression, by its parts

`Redexes L a m r`: every redex of `r` (at a `Plug` or `PlugRet` position)
is inert or a call. It follows from the parts of `r` (`Redexes.op`,
`Redexes.seqd`), with the leaves: partly evaluated pure expressions
(`Redexes.pe`), values (`Redexes.val`) and calls in progress
(`Redexes.hole`). An
expression whose accesses are all reads has no conflict
(`not_exprConflict_of_reads`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- Every redex of `r` is inert or a call. -/
structure Redexes (L : Linked) (a : Act) (m : Mem) (r : RExpr) : Prop where
  plug : ∀ r₀ x r', Plug r r₀ x r' → InertOrCall L a m r₀
  plugRet : ∀ r₀ x r', PlugRet r r₀ x r' → InertOrCall L a m r₀

namespace Redexes

variable {L : Linked} {a : Act} {m : Mem}

theorem val {v : Val} {fp : Footprint} : Redexes L a m (.val v fp) where
  plug r₀ x r' h := by cases h; exact .inl inert_val
  plugRet r₀ x r' h := by cases h; exact .inl inert_val

/-- A call in progress has no redex but itself, which has no step. -/
theorem hole {fp : Footprint} (hi : Inert L a m (.hole fp)) : Redexes L a m (.hole fp) where
  plug r₀ x r' h := by cases h; exact .inl hi
  plugRet r₀ x r' h := by cases h; exact .inl hi

theorem pe {e : Ast.Expr} {r : RExpr} (h : PE ⟨L, a⟩ m e r) : Redexes L a m r where
  plug r₀ x r' hp := by obtain ⟨e₀, he₀, -⟩ := plug_PE hp h; exact .inl he₀.inert
  plugRet r₀ x r' hp := by obtain ⟨e₀, he₀⟩ := plugRet_PE hp h; exact .inl he₀.inert

theorem op {n : ExprNode} {ty : QualType} {kids : List RExpr} (hr : InertOrCall L a m (.op n ty kids))
    (hk : ∀ k ∈ kids, Redexes L a m k) : Redexes L a m (.op n ty kids) where
  plug r₀ x r' hp := by
    cases hp with
    | here => exact hr
    | kid hi hp' => exact (hk _ (List.mem_of_getElem? hi)).plug _ _ _ hp'
  plugRet r₀ x r' hp := by
    cases hp with
    | here => exact hr
    | kid hi hp' => exact (hk _ (List.mem_of_getElem? hi)).plugRet _ _ _ hp'

theorem seqd {n : ExprNode} {ty : QualType} {fp : Footprint} {r : RExpr} (hr : InertOrCall L a m (.seqd n ty fp r))
    (hk : Redexes L a m r) : Redexes L a m (.seqd n ty fp r) where
  plug r₀ x r' hp := by
    cases hp with
    | here => exact hr
    | seqd hp' => exact hk.plug _ _ _ hp'
  plugRet r₀ x r' hp := by
    cases hp with
    | here => exact hr
    | seqd hp' => exact hk.plugRet _ _ _ hp'

end Redexes

/-! ### Conflicts -/

theorem touchedList_mem {kids : List RExpr} {k : RExpr} (hk : k ∈ kids) {t : Touch} (ht : t ∈ k.touched) :
    t ∈ touchedList kids := by
  induction kids with
  | nil => cases hk
  | cons k' ks ih =>
    simp only [touchedList, List.mem_append]
    rcases List.mem_cons.mp hk with rfl | hk
    · exact .inl ht
    · exact .inr (ih hk)

theorem reads_touched_plug {r r₀ x r' : RExpr} (hp : Plug r r₀ x r') (h : Reads r.touched) : Reads r₀.touched := by
  induction hp with
  | here => exact h
  | kid hi _ ih =>
    refine ih fun t ht => h t ?_
    simp only [RExpr.touched] at ⊢
    exact touchedList_mem (List.mem_of_getElem? hi) ht
  | seqd _ ih => exact ih fun t ht => h t (by simp [RExpr.touched, ht])
  | pend _ ih => exact ih fun t ht => h t (by simpa [RExpr.touched] using ht)

/-- **No conflict among reads**: an expression whose accesses so far are
all reads has no conflicting operands. -/
theorem not_exprConflict_of_reads {r : RExpr} (h : Reads r.touched) : ¬ ExprConflict r := by
  rintro ⟨n, ty, kids, r', e', hp, hc⟩
  have hr := reads_touched_plug hp h
  obtain ⟨i, j, ki, kj, -, hi, hj, hcf⟩ := hc.of_unseq
  have hk : ∀ k ∈ kids, Reads k.touched := fun k hk t ht => hr t (by simpa [RExpr.touched] using touchedList_mem hk ht)
  exact conflict_reads (hk _ (List.mem_of_getElem? hi)) (hk _ (List.mem_of_getElem? hj)) hcf


/-! ### Positions in a node -/

theorem plugRet_single_eq {nd : ExprNode} {ty : QualType} {k r₀ x r' : RExpr} (h : PlugRet (.op nd ty [k]) r₀ x r') :
    (r₀ = .op nd ty [k] ∧ r' = x) ∨ ∃ k', PlugRet k r₀ x k' ∧ r' = .op nd ty [k'] := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | kid hk hp =>
    rename_i i _ _
    match i, hk with
    | 0, hk => simp at hk; subst hk; exact .inr ⟨_, hp, rfl⟩

theorem plug_seqd_inv {nd : ExprNode} {ty : QualType} {fp : Footprint} {k r₀ x r' : RExpr}
    (h : Plug (.seqd nd ty fp k) r₀ x r') :
    (r₀ = .seqd nd ty fp k ∧ r' = x) ∨ ∃ k', Plug k r₀ x k' ∧ r' = .seqd nd ty fp k' := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | seqd hp => exact .inr ⟨_, hp, rfl⟩

theorem plugRet_seqd_inv {nd : ExprNode} {ty : QualType} {fp : Footprint} {k r₀ x r' : RExpr}
    (h : PlugRet (.seqd nd ty fp k) r₀ x r') :
    (r₀ = .seqd nd ty fp k ∧ r' = x) ∨ ∃ k', PlugRet k r₀ x k' ∧ r' = .seqd nd ty fp.settleCall k' := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | seqd hp => exact .inr ⟨_, hp, rfl⟩

end VerifiedCC.Logic
