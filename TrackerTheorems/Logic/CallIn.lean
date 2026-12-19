/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.CallN
import TrackerTheorems.Logic.Nodes

/-!
# A call with pure arguments inside a larger expression

The call `g(e₁, …, eₙ)` of a function of the units, its arguments pure
(`CallN`), as an operand of a larger expression: as it is evaluated, or,
once it has returned, its value `w` (`CallV`). The larger expressions:

* `f(g(e₁, …, eₙ))`, a direct call whose one argument is the call
  (`Call1C`): every execution from its source makes the call of `g` and
  reaches the call of `f` ready to be made, its argument `w`
  (`exec_call1Call`);
* `x = p ∘ g(e₁, …, eₙ)`, an assignment to an integer variable of an
  integer operation whose left operand `p` is pure (`AsgC`): every
  execution makes the call and stores the result (`exec_asgCall`).

What they assume of `g` (`CalleeSpec`): its block, a definition of the
units with no volatile parameter and not variadic, a call step from
every ready call of it, and, from the state that step enters, every
execution returns `w` into the caller's expression, in a memory with the
caller's invariant `I` that reads the caller's variables alike
(`ReadsAlike`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-! ### Arithmetic of any integer kind over operands that are values once done -/

/-- The node of `a ∘ b` (any integer arithmetic) over operands that are
values once done: integers whose result exists. -/
theorem inert_arith_int {L : Linked} {a₀ : Act} {m : Mem} {o : ArithOp} {kd : ArithKind} {a b : Ast.Expr}
    {fe : Bool} {ty : QualType} {k₁ k₂ : RExpr} {sg : Bool} {w : Nat} (hk : arithIntOf kd = some (sg, w))
    (h₁ : ∀ st r, k₁ ≠ .pend st r) (h₂ : ∀ st r, k₂ ≠ .pend st r)
    (hv : ∀ f₁ f₂, k₁.done = some f₁ → k₂.done = some f₂ → ∃ x y z, k₁ = .val (.int x) f₁ ∧ k₂ = .val (.int y) f₂ ∧
      NoConflict [f₁, f₂] ∧ intArith o sg w x y = some z) :
    Inert L a₀ m (.op (.arith o kd a b fe) ty [k₁, k₂]) where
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
    have hred : ∀ m₁, RedInSlice L.target (.op (.arith o kd a b fe) ty [k₁, k₂]) →
        ∃ r' m', Red ⟨L, a₀⟩ (.op (.arith o kd a b fe) ty [k₁, k₂]) m₁ r' m' := by
      intro m₁ hs
      simp only [RedInSlice, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hs
      obtain ⟨⟨hd₁, hd₂⟩, -⟩ := hs
      obtain ⟨f₁, hf₁⟩ := Option.isSome_iff_exists.mp hd₁
      obtain ⟨f₂, hf₂⟩ := Option.isSome_iff_exists.mp hd₂
      obtain ⟨x, y, z, rfl, rfl, hnc, hz⟩ := hv f₁ f₂ hf₁ hf₂
      exact ⟨_, _, .arith hk hnc hz⟩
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
    exact ⟨_, _, .arith hk hnc hz⟩

/-- The steps of an integer arithmetic node whose operands are integers
once they are values. -/
theorem red_arith_int {X : Ctx} {m m' : Mem} {o : ArithOp} {kd : ArithKind} {a b : Ast.Expr} {fe : Bool}
    {ty : QualType} {k₁ k₂ x : RExpr} {sg : Bool} {w : Nat} (hk : arithIntOf kd = some (sg, w))
    (h₁ : ∀ st r, k₁ ≠ .pend st r) (h₂ : ∀ st r, k₂ ≠ .pend st r)
    (hv₁ : ∀ v f, k₁ = .val v f → ∃ x, v = .int x) (hv₂ : ∀ v f, k₂ = .val v f → ∃ x, v = .int x)
    (h : Red X (.op (.arith o kd a b fe) ty [k₁, k₂]) m x m') :
    ∃ x₁ f₁ y₁ f₂ z, k₁ = .val (.int x₁) f₁ ∧ k₂ = .val (.int y₁) f₂ ∧ intArith o sg w x₁ y₁ = some z ∧
      x = .val (.int z) (f₁ ++ f₂) ∧ m' = m := by
  cases h with
  | arith hk' _ hz => rw [hk] at hk'; cases hk'; exact ⟨_, _, _, _, _, rfl, rfl, hz, rfl, rfl⟩
  | farith =>
    obtain ⟨_, rfl⟩ := hv₁ _ _ rfl
    cases ‹FltArith _ _ _ _ _›
  | carith => exfalso; cases kd <;> simp_all [arithIntOf, cplxArithOf]
  | @pendLift _ _ _ i _ _ _ _ hi =>
    match i, hi with
    | 0, hi => simp at hi; exact (h₁ _ _ hi).elim
    | 1, hi => simp at hi; exact (h₂ _ _ hi).elim
  | _ => simp_all [vmStride, storeLhs, compoundLhs]

/-! ### The call, or its value -/

section
variable (X : Ctx) (m : Mem) (r : VarRef) (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos)
  (es : Array Ast.Expr) (fty : FunType) (gen : Bool) (ty : QualType) (cat : ValueCat) (l : SrcPos) (bf : BlockId)
  (w : Int)

/-- **The call `g(e₁, …, eₙ)` as an operand**: as it is evaluated, before
the call (`CallN`), or, once it has returned, its value `w`. -/
inductive CallV : RExpr → Prop
  | call {k} : CallN X m r t lv pT lf es fty gen ty cat l bf k → CallV k
  | val {fp} : Reads fp → CallV (.val (.int w) fp)
end

section
variable {X : Ctx} {m m' : Mem} {r : VarRef} {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos}
  {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {bf : BlockId}
  {w : Int} {vs : List Int}

theorem CallV.step {L : Linked} {a : Act} {k r₀ x k' : RExpr}
    (h : CallV ⟨L, a⟩ m r t lv pT lf es fty gen ty cat l bf w k)
    (hb : refBlock ⟨L, a⟩ r = some bf) (hv : pureVals ⟨L, a⟩ m es.toList = some vs)
    (hp : Plug k r₀ x k') (hi : Inert L a m r₀) (hr : Red ⟨L, a⟩ r₀ m x m') :
    m' = m ∧ CallV ⟨L, a⟩ m r t lv pT lf es fty gen ty cat l bf w k' ∧ μ k' < μ k := by
  cases h with
  | call hc =>
    obtain ⟨rfl, hc', hlt⟩ := hc.step hb hv hp hi hr
    exact ⟨rfl, .call hc', hlt⟩
  | val => obtain ⟨rfl, rfl⟩ := plug_val hp; cases hr

theorem CallV.redexes {L : Linked} {a : Act} {k : RExpr} (h : CallV ⟨L, a⟩ m r t lv pT lf es fty gen ty cat l bf w k) :
    Redexes L a m k := by
  cases h with
  | call hc => exact hc.redexes
  | val => exact .val

theorem CallV.reads {k : RExpr} (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k) : Reads k.touched := by
  cases h with
  | call hc => exact hc.reads
  | val hf => exact hf

theorem CallV.rmwOpen {k : RExpr} (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k) : k.rmwOpen = false := by
  cases h with
  | call hc => exact hc.rmwOpen
  | val => rfl

theorem CallV.alike {k : RExpr} (hm : ReadsAlike X m' m) (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k) :
    CallV X m' r t lv pT lf es fty gen ty cat l bf w k := by
  cases h with
  | call hc => exact .call (hc.alike hm)
  | val hf => exact .val hf

theorem CallV.not_pend {k : RExpr} (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k) : ∀ st r, k ≠ .pend st r := by
  cases h with
  | call hc => cases hc <;> simp
  | val => simp

theorem CallV.not_loc {k : RExpr} (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k) : ∀ p fp, k ≠ .loc p fp := by
  cases h with
  | call hc => cases hc <;> simp
  | val => simp

theorem CallV.int {k : RExpr} (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k) :
    ∀ v f, k = .val v f → ∃ x, v = .int x := by
  intro v f he
  cases h with
  | call hc => cases hc <;> cases he
  | val => cases he; exact ⟨_, rfl⟩

theorem CallV.done {k : RExpr} {fp : Footprint} (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k)
    (hd : k.done = some fp) : k = .val (.int w) fp ∧ Reads fp := by
  cases h with
  | call hc => rw [hc.done] at hd; cases hd
  | val hf => simp [RExpr.done] at hd; subst hd; exact ⟨rfl, hf⟩

theorem CallV.not_plugRet_hole {k y k' : RExpr} {fp : Footprint} (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k)
    (hp : PlugRet k (.hole fp) y k') : False := by
  cases h with
  | call hc => exact hc.not_plugRet_hole hp
  | val => cases (plugRet_val hp).1

/-- A call node with its operands done in the operand is the call of `g`,
ready. -/
theorem CallV.call_pos {k x k' : RExpr} {fn args fty' gen' ty' kids}
    (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k) (hv : pureVals X m es.toList = some vs)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) x k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    k' = x ∧ ∃ kas, ArgVals kas vs ∧ k = readyN r t lv pT lf es fty gen ty bf kas := by
  cases h with
  | call hc => exact hc.call_pos hv hp hd
  | val => cases (plug_val hp).1

/-- The operand not yet a value has a step, or is the call ready. -/
theorem CallV.progress {k : RExpr} (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k)
    (hv : pureVals X m es.toList = some vs) (hd : k.done = none) :
    (∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x m) ∨
      ∃ kas, ArgVals kas vs ∧ k = readyN r t lv pT lf es fty gen ty bf kas := by
  cases h with
  | call hc => exact hc.progress hv
  | val => simp [RExpr.done] at hd

end

end VerifiedCC.Logic
