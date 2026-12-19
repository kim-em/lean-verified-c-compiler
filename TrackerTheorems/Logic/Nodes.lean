/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Cond

/-!
# Binary arithmetic over call results, and call sources

The redexes of `a + b` whose operands are not pure (calls): its node
once both are values (`inert_arith_vals`, `red_arith_vals`); the first
steps of an arithmetic and a call source (`red_arith_src`,
`red_call_src`); positions in a node with two operands.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

section
variable {X : Ctx} {m m' : Mem} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {x : RExpr}

theorem red_arith_src {o : ArithOp} {k : ArithKind} {a b : Ast.Expr} {fe : Bool}
    (h : Red X (.src (.mk (.arith o k a b fe) ty cat loc)) m x m') :
    x = .op (.arith o k a b fe) ty [.src a, .src b] ∧ m' = m := by
  cases h with
  | unfold hk => simp [kidsOf] at hk; subst hk; exact ⟨rfl, rfl⟩
  | _ => simp_all [vmKids]

theorem red_call_src {f : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {gen : Bool}
    (h : Red X (.src (.mk (.call f args fty gen) ty cat loc)) m x m') :
    x = .op (.call f args fty gen) ty ((f :: args.toList).map .src) ∧ m' = m := by
  cases h <;> simp_all [kidsOf, vmKids]

theorem red_arith_vals {o : ArithOp} {w : Nat} {a b : Ast.Expr} {fe : Bool} {x₁ y₁ : Int} {f₁ f₂ : Footprint}
    (h : Red X (.op (.arith o (.signed w) a b fe) ty [.val (.int x₁) f₁, .val (.int y₁) f₂]) m x m') :
    ∃ z, intArith o true w x₁ y₁ = some z ∧ x = .val (.int z) (f₁ ++ f₂) ∧ m' = m := by
  cases h with
  | arith hk _ hz => simp [arithIntOf] at hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨_, hz, rfl, rfl⟩
  | farith => cases ‹FltArith _ _ _ _ _›
  | carith => simp_all [cplxArithOf]
  | @pendLift _ _ _ i _ _ _ _ hi =>
    match i, hi with
    | 0, hi => simp at hi
    | 1, hi => simp at hi
  | _ => simp_all [vmStride]

end

/-- The node of `a + b` (any signed arithmetic) over operands that are
values once done: integers whose result exists. -/
theorem inert_arith_vals {L : Linked} {a₀ : Act} {m : Mem} {o : ArithOp} {w : Nat} {a b : Ast.Expr} {fe : Bool}
    {ty : QualType} {k₁ k₂ : RExpr} (h₁ : ∀ st r, k₁ ≠ .pend st r) (h₂ : ∀ st r, k₂ ≠ .pend st r)
    (hv : ∀ f₁ f₂, k₁.done = some f₁ → k₂.done = some f₂ → ∃ x y z, k₁ = .val (.int x) f₁ ∧ k₂ = .val (.int y) f₂ ∧
      NoConflict [f₁, f₂] ∧ intArith o true w x y = some z) :
    Inert L a₀ m (.op (.arith o (.signed w) a b fe) ty [k₁, k₂]) where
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
  notVolRMW := by intro _ _ _ _ _ _ h; cases h
  notVolRMWRedex := by simp [VolRMWRedex]
  notUB := by
    have hred : ∀ m₁, RedInSlice L.target (.op (.arith o (.signed w) a b fe) ty [k₁, k₂]) →
        ∃ r' m', Red ⟨L, a₀⟩ (.op (.arith o (.signed w) a b fe) ty [k₁, k₂]) m₁ r' m' := by
      intro m₁ hs
      simp only [RedInSlice, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hs
      obtain ⟨⟨hd₁, hd₂⟩, -⟩ := hs
      obtain ⟨f₁, hf₁⟩ := Option.isSome_iff_exists.mp hd₁
      obtain ⟨f₂, hf₂⟩ := Option.isSome_iff_exists.mp hd₂
      obtain ⟨x, y, z, rfl, rfl, hnc, hz⟩ := hv f₁ f₂ hf₁ hf₂
      exact ⟨_, _, .arith rfl hnc hz⟩
    intro h
    cases h with
    | placed _ hs hn => exact hn (hred _ hs)
    | picked _ _ _ hs hn => exact hn (hred _ hs)
    | bitField _ hbf => cases hbf
    | _ => simp_all [NullptrRedex, accessed, bfAccessed, vaAccessed, compoundLhs]
  slice hs := by
    simp only [RedInSlice, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hs
    obtain ⟨⟨hd₁, hd₂⟩, -⟩ := hs
    obtain ⟨f₁, hf₁⟩ := Option.isSome_iff_exists.mp hd₁
    obtain ⟨f₂, hf₂⟩ := Option.isSome_iff_exists.mp hd₂
    obtain ⟨x, y, z, rfl, rfl, hnc, hz⟩ := hv f₁ f₂ hf₁ hf₂
    exact ⟨_, _, .arith rfl hnc hz⟩

/-! ### Positions -/

theorem plugRet_pair_eq {nd : ExprNode} {ty : QualType} {k₁ k₂ r₀ x r' : RExpr}
    (h : PlugRet (.op nd ty [k₁, k₂]) r₀ x r') :
    (r₀ = .op nd ty [k₁, k₂] ∧ r' = x) ∨ (∃ k', PlugRet k₁ r₀ x k' ∧ r' = .op nd ty [k', k₂]) ∨
      (∃ k', PlugRet k₂ r₀ x k' ∧ r' = .op nd ty [k₁, k']) := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | @kid _ _ _ i _ _ _ _ hk hp =>
    match i, hk with
    | 0, hk => simp at hk; subst hk; exact .inr (.inl ⟨_, hp, rfl⟩)
    | 1, hk => simp at hk; subst hk; exact .inr (.inr ⟨_, hp, rfl⟩)

theorem plugRet_hole {fp : Footprint} {r₀ x r' : RExpr} (h : PlugRet (.hole fp) r₀ x r') : r₀ = .hole fp ∧ r' = x := by
  cases h; exact ⟨rfl, rfl⟩

theorem plug_hole {fp : Footprint} {r₀ x r' : RExpr} (h : Plug (.hole fp) r₀ x r') : r₀ = .hole fp ∧ r' = x := by
  cases h; exact ⟨rfl, rfl⟩

/-- A position takes any result. -/
theorem Plug.any {r r₀ x r' : RExpr} (h : Plug r r₀ x r') (y : RExpr) : ∃ r'', Plug r r₀ y r'' := by
  induction h with
  | here => exact ⟨_, .here⟩
  | kid hk _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .kid hk h⟩
  | seqd _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .seqd h⟩
  | pend _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .pend h⟩

theorem reads_settle {fp : Footprint} (h : Reads fp) : Reads fp.settle := by
  intro t ht; simp only [Footprint.settle, List.mem_map] at ht; obtain ⟨t', ht', rfl⟩ := ht; exact h t' ht'

theorem reads_settleCall {fp : Footprint} (h : Reads fp) : Reads fp.settleCall := by
  intro t ht; simp only [Footprint.settleCall, List.mem_map] at ht; obtain ⟨t', ht', rfl⟩ := ht; exact h t' ht'

theorem PE.rmwOpen {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) : r.rmwOpen = false := by
  induction h <;> simp_all [RExpr.rmwOpen, heldRead, rmwOpenList]

/-- The steps of a signed arithmetic node whose operands are integers
once they are values. -/
theorem red_arith_op {X : Ctx} {m m' : Mem} {o : ArithOp} {w : Nat} {a b : Ast.Expr} {fe : Bool} {ty : QualType}
    {k₁ k₂ x : RExpr} (h₁ : ∀ st r, k₁ ≠ .pend st r) (h₂ : ∀ st r, k₂ ≠ .pend st r)
    (hv₁ : ∀ v f, k₁ = .val v f → ∃ x, v = .int x) (hv₂ : ∀ v f, k₂ = .val v f → ∃ x, v = .int x)
    (h : Red X (.op (.arith o (.signed w) a b fe) ty [k₁, k₂]) m x m') :
    ∃ x₁ f₁ y₁ f₂ z, k₁ = .val (.int x₁) f₁ ∧ k₂ = .val (.int y₁) f₂ ∧ intArith o true w x₁ y₁ = some z ∧
      x = .val (.int z) (f₁ ++ f₂) ∧ m' = m := by
  cases h with
  | arith hk _ hz => simp [arithIntOf] at hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨_, _, _, _, _, rfl, rfl, hz, rfl, rfl⟩
  | farith =>
    obtain ⟨_, rfl⟩ := hv₁ _ _ rfl
    cases ‹FltArith _ _ _ _ _›
  | carith => simp_all [cplxArithOf]
  | @pendLift _ _ _ i _ _ _ _ hi =>
    match i, hi with
    | 0, hi => simp at hi; exact (h₁ _ _ hi).elim
    | 1, hi => simp at hi; exact (h₂ _ _ hi).elim
  | _ => simp_all [vmStride, storeLhs, compoundLhs]

end VerifiedCC.Logic
