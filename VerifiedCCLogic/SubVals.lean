/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.PEAvoid
import VerifiedCCLogic.Arrays

/-!
# Facts of every subexpression, built node by node

`IAS.OK` (`VerifiedCCLogic/IncAsg.lean`) asks two facts of every
subexpression of an operand evaluated beside an increment's store
(`Sub`): its values the same in the memory before the store and after it
(`ValsAgree`), and its reads avoiding the block stored to
(`LoadsAvoid`). Both are of the form "`P` of every subexpression"
(`AllSub`), proved node by node: `P` of the node, and `AllSub P` of each
operand the evaluation descends into (`allSub_node`; `allSub_conv`,
`allSub_arith`, `allSub_ptrAdd`, `allSub_deref`, `allSub_leaf` for the
shapes).

The values of a node agree in two memories whose blocks the node reads
are the same (`va_var`, `va_const`, `va_rdVar`, `va_arith`, `va_cmp`,
`va_decay`, `va_ptrAdd`, `va_deref`, `va_loadDeref`): `pureVal`,
`ptrVal` and `locVal` read the memory only through its blocks. A read
avoids a block when the lvalue it converts designates another
(`la_other`, `la_rdVar`, `la_loadDeref`; `loadsAvoid_of`).
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- `P` holds of every subexpression of `e` (`Sub`). -/
def AllSub (P : Ast.Expr → Prop) (e : Ast.Expr) : Prop := ∀ e₀, Sub e₀ e → P e₀

section
variable {P : Ast.Expr → Prop}

/-- **`P` of every subexpression**, from `P` of the node and of every
subexpression of its operands. -/
theorem allSub_node {e : Ast.Expr} (h : P e) (hk : ∀ k, Kid k e → AllSub P k) : AllSub P e := by
  intro e₀ hs
  cases hs with
  | refl => exact h
  | kid hs' hk' => exact hk _ hk' _ hs'

/-- A node with no operand the evaluation descends into. -/
theorem allSub_leaf {e : Ast.Expr} (h : P e) (hn : ∀ k, ¬ Kid k e) : AllSub P e :=
  allSub_node h fun k hk => absurd hk (hn k)

theorem allSub_var {r : VarRef} {t : QualType} {c : ValueCat} {l : SrcPos} (h : P (.mk (.var r) t c l)) :
    AllSub P (.mk (.var r) t c l) := allSub_leaf h fun _ hk => by cases hk

theorem allSub_const {v : Int} {t : QualType} {c : ValueCat} {l : SrcPos} (h : P (.mk (.intConst v) t c l)) :
    AllSub P (.mk (.intConst v) t c l) := allSub_leaf h fun _ hk => by cases hk

theorem allSub_conv {k : ConvKind} {e : Ast.Expr} {f₁ f₂ : Bool} {t : QualType} {c : ValueCat} {l : SrcPos}
    (h : P (.mk (.conv k e f₁ f₂ []) t c l)) (he : AllSub P e) : AllSub P (.mk (.conv k e f₁ f₂ []) t c l) :=
  allSub_node h fun _ hk => by cases hk; exact he

theorem allSub_arith {o : ArithOp} {k : ArithKind} {a b : Ast.Expr} {fe : Bool} {t : QualType} {c : ValueCat}
    {l : SrcPos} (h : P (.mk (.arith o k a b fe) t c l)) (ha : AllSub P a) (hb : AllSub P b) :
    AllSub P (.mk (.arith o k a b fe) t c l) :=
  allSub_node h fun _ hk => by cases hk <;> assumption

theorem allSub_cmp {o : CmpOp} {k : CmpKind} {a b : Ast.Expr} {fe : Bool} {t : QualType} {c : ValueCat}
    {l : SrcPos} (h : P (.mk (.cmp o k a b fe) t c l)) (ha : AllSub P a) (hb : AllSub P b) :
    AllSub P (.mk (.cmp o k a b fe) t c l) :=
  allSub_node h fun _ hk => by cases hk <;> assumption

theorem allSub_ptrAdd {a i : Ast.Expr} {sz : Nat} {sub : Bool} {t : QualType} {c : ValueCat} {l : SrcPos}
    (h : P (.mk (.ptrAdd a i sz sub) t c l)) (ha : AllSub P a) (hi : AllSub P i) :
    AllSub P (.mk (.ptrAdd a i sz sub) t c l) :=
  allSub_node h fun _ hk => by cases hk <;> assumption

theorem allSub_deref {p : Ast.Expr} {sb : Bool} {t : QualType} {c : ValueCat} {l : SrcPos}
    (h : P (.mk (.deref p sb) t c l)) (hp : AllSub P p) : AllSub P (.mk (.deref p sb) t c l) :=
  allSub_node h fun _ hk => by cases hk; exact hp
end

/-! ### Values -/

section
variable {X : Ctx} {m' m : Mem}

theorem va_var {r : VarRef} {t : QualType} {c : ValueCat} {l : SrcPos} : ValsAgree X m' m (.mk (.var r) t c l) := by
  cases c <;> simp [ValsAgree, pureVal, ptrVal, locVal]

theorem va_const {v : Int} {t : QualType} {c : ValueCat} {l : SrcPos} :
    ValsAgree X m' m (.mk (.intConst v) t c l) := by
  simp [ValsAgree, pureVal, ptrVal, locVal]

/-- The read of a variable whose block is the same in both memories. -/
theorem va_rdVar {r : VarRef} {t ty : QualType} {l l' : SrcPos} {f₁ f₂ : Bool} {cat : ValueCat} {b : BlockId}
    (hb : refBlock X r = some b) (he : m'.blocks b = m.blocks b) :
    ValsAgree X m' m (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) f₁ f₂ []) ty cat l') := by
  refine ⟨?_, ?_, by simp [locVal]⟩
  · simp only [pureVal, readVal, hb]
    split
    · generalize accessOf X.L.target (X.L.enums X.act.unit) t = o
      rcases o with _ | ⟨_ | _, al⟩ <;> simp [cellVal, he]
    · rfl
  · simp only [ptrVal, readPtr, hb]
    split
    · generalize accessOf X.L.target (X.L.enums X.act.unit) t = o
      rcases o with _ | ⟨_ | _, al⟩ <;> simp [ptrCellAt, he]
    · rfl

theorem va_arith {o : ArithOp} {k : ArithKind} {a b : Ast.Expr} {fe : Bool} {t : QualType} {c : ValueCat}
    {l : SrcPos} (ha : ValsAgree X m' m a) (hb : ValsAgree X m' m b) :
    ValsAgree X m' m (.mk (.arith o k a b fe) t c l) := by
  refine ⟨?_, by simp [ptrVal], by simp [locVal]⟩
  simp only [pureVal, ha.1, hb.1]

theorem va_cmp {o : CmpOp} {k : CmpKind} {a b : Ast.Expr} {fe : Bool} {t : QualType} {c : ValueCat}
    {l : SrcPos} (ha : ValsAgree X m' m a) (hb : ValsAgree X m' m b) :
    ValsAgree X m' m (.mk (.cmp o k a b fe) t c l) := by
  refine ⟨?_, by simp [ptrVal], by simp [locVal]⟩
  simp only [pureVal, ha.1, hb.1]

/-- The decay of a named array of a size known at compile time whose
block is the same in both memories. -/
theorem va_decay {r : VarRef} {t pt : QualType} {l l' : SrcPos} {f₁ f₂ : Bool} {cat : ValueCat} {b : BlockId}
    (hrt : runtimeArray t.ty = false) (hb : refBlock X r = some b) (he : m'.blocks b = m.blocks b) :
    ValsAgree X m' m (.mk (.conv .arrayDecay (.mk (.var r) t .lvalue l) f₁ f₂ []) pt cat l') := by
  refine ⟨by simp [pureVal, intConvKind], ?_, by simp [locVal]⟩
  simp only [ptrVal, decayPtr, hrt, hb, decayExtent_arrayVar hrt, he]

/-- Pointer arithmetic from a pointer into a block that is the same in
both memories. -/
theorem va_ptrAdd {a i : Ast.Expr} {sz : Nat} {sub : Bool} {t : QualType} {c : ValueCat} {l : SrcPos}
    {b : BlockId} {off : Nat} (ha : ValsAgree X m' m a) (hi : ValsAgree X m' m i)
    (hp : ptrVal X m a = some (.blk b off .whole)) (he : m'.blocks b = m.blocks b) :
    ValsAgree X m' m (.mk (.ptrAdd a i sz sub) t c l) := by
  refine ⟨by simp [pureVal], ?_, by simp [locVal]⟩
  simp only [ptrVal, ha.2.1, hi.1, hp]
  split
  · rename_i heq _; cases heq; simp [addPtr, he]
  · rfl

theorem va_deref {p : Ast.Expr} {sb : Bool} {t : QualType} {l : SrcPos} (hp : ValsAgree X m' m p) :
    ValsAgree X m' m (.mk (.deref p sb) t .lvalue l) := by
  refine ⟨by simp [pureVal], by simp [ptrVal], ?_⟩
  simp only [locVal, hp.2.1]

/-- The read through `*p`, `p` pointing into a block that is the same in
both memories. -/
theorem va_loadDeref {p : Ast.Expr} {sb : Bool} {t ty : QualType} {l l' : SrcPos} {f₁ f₂ : Bool}
    {cat : ValueCat} {b : BlockId} {off : Nat} (hp : ValsAgree X m' m p) (hv : ptrVal X m p = some (.blk b off .whole))
    (he : m'.blocks b = m.blocks b) :
    ValsAgree X m' m (.mk (.conv .lvalue (.mk (.deref p sb) t .lvalue l) f₁ f₂ []) ty cat l') := by
  refine ⟨?_, by simp [ptrVal], by simp [locVal]⟩
  simp only [pureVal, hp.2.1, hv]
  split
  · split
    · rename_i heq _; cases heq; simp [cellValAt, he]
    · rfl
  · rfl
end

/-! ### Reads -/

/-- No read at the node `e₀` may designate an object of block `bx`. -/
def LA (X : Ctx) (m : Mem) (bx : BlockId) (e₀ : Ast.Expr) : Prop :=
  ∀ s cst fe rp ty cat loc, e₀ = .mk (.conv .lvalue s cst fe rp) ty cat loc → ∀ p, locVal X m s = some p → ¬ PtrIn p bx

section
variable {X : Ctx} {m : Mem} {bx : BlockId}

theorem loadsAvoid_of {e : Ast.Expr} (h : AllSub (LA X m bx) e) : LoadsAvoid X m bx e :=
  fun s cst fe rp ty cat loc hs p hp => h _ hs s cst fe rp ty cat loc rfl p hp

/-- A node that is no lvalue conversion reads nothing itself. -/
theorem la_other {e : Ast.Expr} (h : ∀ s cst fe rp ty cat loc, e ≠ .mk (.conv .lvalue s cst fe rp) ty cat loc) :
    LA X m bx e := fun s cst fe rp ty cat loc he => absurd he (h s cst fe rp ty cat loc)

/-- The read of a variable of another block. -/
theorem la_rdVar {r : VarRef} {t ty : QualType} {l l' : SrcPos} {f₁ f₂ : Bool} {cat : ValueCat} {b : BlockId}
    (hb : refBlock X r = some b) (hne : b ≠ bx) :
    LA X m bx (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) f₁ f₂ []) ty cat l') := by
  intro s cst fe rp ty' cat' loc he p hp
  cases he
  simp only [locVal, hb, Option.map_some, Option.some.injEq] at hp
  subst hp
  exact hne

/-- The read through `*p`, `p` pointing into another block. -/
theorem la_loadDeref {p : Ast.Expr} {sb : Bool} {t ty : QualType} {l l' : SrcPos} {f₁ f₂ : Bool} {cat : ValueCat}
    {b : BlockId} {off : Nat} (hv : ptrVal X m p = some (.blk b off .whole)) (hne : b ≠ bx) :
    LA X m bx (.mk (.conv .lvalue (.mk (.deref p sb) t .lvalue l) f₁ f₂ []) ty cat l') := by
  intro s cst fe rp ty' cat' loc he q hq
  cases he
  simp only [locVal, hv, Option.some.injEq] at hq
  subst hq
  exact hne
end

end VerifiedCC.Logic
