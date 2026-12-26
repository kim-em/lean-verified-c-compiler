/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.PtrEq

/-!
# Pointer `==`/`!=` in conditions, by `c_vcg`

Regressions for `VCG/PtrEq.lean`, the expressions as the frontend gives
them (`NULL` is `(T *)(void *)0`, two `nullToPointer` conversions):

* `if (p != NULL)`, `p` a pointer slot holding a pointer into a live block
  `b` (a caller's block, or another slot's): `c_vcg` applies
  `reach_vcg_iteC`, `c_side` discharging `nonNullB` from the frame
  (`Fr.nonNullB`); the branch not taken (`1 = 0`) is closed, the `then`
  branch left on the frame after the observation.
* `if (p == NULL)`, `p` into another slot's block: the `else` branch.
* the same on `Exec` (`vcg_iteC`), and `while (p != NULL)` entered by
  `c_enter` (`reach_vcg_whileC`).
* `if (p == q)`, both into one live block (offsets compared).
* by `c_val`: `NULL == NULL`, `!p`, `p != NULL && x == 1` (nauty's
  `dispatch.refine1 && m_arg == 1` shape) and `p && p != NULL`.

Function pointer members of a static struct (`dispatch.refine == NULL`)
are not here: `ptrVal` of a member read of a global needs a frame lemma
for the global's cell, which the frame does not have yet; the comparison
itself is the same `cv_ptrEq`.
-/

namespace VerifiedCC.Logic.VCG.Examples.PtrEqEx

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run

abbrev intT : QualType := .mk (.int .int) {} none
abbrev vpT : QualType := .mk (.pointer (.mk .void {} none)) {} none
abbrev ipT : QualType := .mk (.pointer intT) {} none

/-- `NULL` at type `t`, as the frontend gives it. -/
abbrev nullE (t : QualType) : Ast.Expr :=
  .mk (.conv .nullToPointer (.mk (.conv .nullToPointer (.mk (.intConst 0) intT .rvalue default) false false [])
    vpT .rvalue default) false false []) t .rvalue default

/-- A read of the pointer variable `x`. -/
abbrev rd (x : String) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) ipT .lvalue default) false false []) ipT .rvalue default

abbrev cmpE (o : CmpOp) (a b : Ast.Expr) : Ast.Expr := .mk (.cmp o .pointer a b false) intT .rvalue default

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {t e : Stmt}

/-- **`if (p != NULL) t else e`**, `p` into a live block `b` (nauty's
`if (proc != NULL)`, `while (tcp != NULL)`): the `then` branch, on the
frame after the observation. -/
example (hIK : IKeep I K) (hF : Fr L m₀ A S M) {s : Slot} (hl : look S "p" = some s) (hlay : s.lay = .ptr)
    {b : BlockId} {o : Nat} {sb : PtrSub} (hv : s.v = .ptr (.blk b o sb)) (hlo : LayOK L A ipT .ptr)
    (hb : M.isAlive b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (cmpE .ne (rd "p") (nullE ipT)) t e) k A stk M, log))
    (ht : ∀ cs M', Fr L (addCons m₀ cs) A S M' → I (.stmt t k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt t k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (cmpE .ne (rd "p") (nullE ipT)) t e) k A stk M, log) := by
  c_vcg
  exact ht _ _ ‹_› ‹_›

/-- `p` into another slot's block, `p == NULL`: the `else` branch. -/
example (hIK : IKeep I K) (hF : Fr L m₀ A S M) {s s' : Slot} (hl : look S "p" = some s) (hlay : s.lay = .ptr)
    (hl' : look S "x" = some s') {sb : PtrSub} (hv : s.v = .ptr (.blk s'.b 0 sb)) (hlo : LayOK L A ipT .ptr)
    (hb : M.isAlive s'.b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (cmpE .eq (rd "p") (nullE ipT)) t e) k A stk M, log))
    (hf : ∀ cs M', Fr L (addCons m₀ cs) A S M' → I (.stmt e k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt e k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (cmpE .eq (rd "p") (nullE ipT)) t e) k A stk M, log) := by
  c_vcg
  exact hf _ _ ‹_› ‹_›

/-- The same on `Exec`. -/
example {Q : State → Prop} (hF : Fr L m₀ A S M) {s : Slot} (hl : look S "p" = some s) (hlay : s.lay = .ptr)
    {b : BlockId} {o : Nat} {sb : PtrSub} (hv : s.v = .ptr (.blk b o sb)) (hlo : LayOK L A ipT .ptr)
    (hb : M.isAlive b)
    (ht : ∀ cs M', Fr L (addCons m₀ cs) A S M' → Exec L E log Q (.stmt t k A stk M')) :
    Exec L E log Q (.stmt (.ite (cmpE .ne (rd "p") (nullE ipT)) t e) k A stk M) := by
  c_vcg
  exact ht _ _ ‹_›

/-- **`p == q`**, both into one live block. -/
example (hIK : IKeep I K) (hF : Fr L m₀ A S M) {s s' : Slot} (hl : look S "p" = some s) (hlay : s.lay = .ptr)
    (hl' : look S "q" = some s') (hlay' : s'.lay = .ptr) {b : BlockId} {sb sb' : PtrSub}
    (hv : s.v = .ptr (.blk b 4 sb)) (hv' : s'.v = .ptr (.blk b 4 sb')) (hlo : LayOK L A ipT .ptr)
    (hb : M.isAlive b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (cmpE .eq (rd "p") (rd "q")) t e) k A stk M, log))
    (ht : ∀ cs M', Fr L (addCons m₀ cs) A S M' → I (.stmt t k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt t k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (cmpE .eq (rd "p") (rd "q")) t e) k A stk M, log) := by
  c_vcg
  exact ht _ _ ‹_› ‹_›

/-- `NULL == NULL` by `c_val`. -/
example {X : Ctx} {m : Mem} : condVal X m (cmpE .eq (nullE ipT) (nullE ipT)) = some 1 := by
  rw [show condVal X m (cmpE .eq (nullE ipT) (nullE ipT)) = some _ by c_val]; rfl

/-- `!p`, `p` into a live block. -/
example (hF : Fr L m₀ A S M) {s : Slot} (hl : look S "p" = some s) (hlay : s.lay = .ptr)
    {b : BlockId} {o : Nat} {sb : PtrSub} (hv : s.v = .ptr (.blk b o sb)) (hlo : LayOK L A ipT .ptr)
    (hb : M.isAlive b) :
    condVal ⟨L, A⟩ M (.mk (.logNot (rd "p")) intT .rvalue default) = some 0 := by
  rw [show condVal ⟨L, A⟩ M (.mk (.logNot (rd "p")) intT .rvalue default) = some _ by c_val]; rfl

/-- **`while (p != NULL) body`**, entered by `c_enter` (`reach_vcg_whileC`). -/
example (hIK : IKeep I K) (hF : Fr L m₀ A S M) {s : Slot} (hl : look S "p" = some s) (hlay : s.lay = .ptr)
    {b : BlockId} {o : Nat} {sb : PtrSub} (hv : s.v = .ptr (.blk b o sb)) (hlo : LayOK L A ipT .ptr)
    (hb : M.isAlive b) (hK : ∀ b, K b → b < m₀.next) {body : Stmt}
    (hI : I (.stmt (.while (cmpE .ne (rd "p") (nullE ipT)) body) k A stk M, log))
    (ht : ∀ cs M', Fr L (addCons m₀ cs) A S M' →
      I (.stmt body (.loopWhile (cmpE .ne (rd "p") (nullE ipT)) body k) A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopWhile (cmpE .ne (rd "p") (nullE ipT)) body k) A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.while (cmpE .ne (rd "p") (nullE ipT)) body) k A stk M, log) := by
  c_enter
  exact ht _ _ ‹_› ‹_›

/-- A read of the `int` variable `x`. -/
abbrev rdI (x : String) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) intT .lvalue default) false false []) intT .rvalue default

/-- **`p != NULL && x == 1`** (nauty's `dispatch.refine1 && m_arg == 1`
shape) by `c_val`: `&&` over a pointer comparison and an integer one. -/
example (hF : Fr L m₀ A S M) {s s' : Slot} (hl : look S "p" = some s) (hlay : s.lay = .ptr)
    {b : BlockId} {o : Nat} {sb : PtrSub} (hv : s.v = .ptr (.blk b o sb)) (hlo : LayOK L A ipT .ptr)
    (hb : M.isAlive b) (hl' : look S "x" = some s') (hlay' : s'.lay = .int 4 true 4) (hv' : s'.v = .int 1)
    (hlo' : LayOK L A intT (.int 4 true 4)) :
    condVal ⟨L, A⟩ M (.mk (.logAnd (cmpE .ne (rd "p") (nullE ipT))
      (.mk (.cmp .eq (.signed 32) (rdI "x") (.mk (.intConst 1) intT .rvalue default) false) intT .rvalue default))
      intT .rvalue default) = some 1 := by
  rw [show condVal ⟨L, A⟩ M (.mk (.logAnd (cmpE .ne (rd "p") (nullE ipT))
      (.mk (.cmp .eq (.signed 32) (rdI "x") (.mk (.intConst 1) intT .rvalue default) false) intT .rvalue default))
      intT .rvalue default) = some _ by c_val]
  rfl

/-- `p` itself as an operand of `&&` (`p && ..`, `ptrTruthVal`). -/
example (hF : Fr L m₀ A S M) {s : Slot} (hl : look S "p" = some s) (hlay : s.lay = .ptr)
    {b : BlockId} {o : Nat} {sb : PtrSub} (hv : s.v = .ptr (.blk b o sb)) (hlo : LayOK L A ipT .ptr)
    (hb : M.isAlive b) :
    condVal ⟨L, A⟩ M (.mk (.logAnd (rd "p") (cmpE .ne (rd "p") (nullE ipT))) intT .rvalue default) = some 1 := by
  rw [show condVal ⟨L, A⟩ M (.mk (.logAnd (rd "p") (cmpE .ne (rd "p") (nullE ipT))) intT .rvalue default) = some _
    by c_val]
  rfl


/-! The short-circuit rules first (`ar_zero`, `or_nz`): the inferred value
is the constant, also when the other operand has a value; the left operand
computed once (a 12-deep chain at the default heartbeats); and a match that
would leave a refuted goal is not taken over the full evaluation's. -/

/-- `a || b`, `a` symbolic and nonzero, `b` with a value: 1. -/
example {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {x y : Int}
    (ha : opVal X m a = some x) (hx : x ≠ 0) (hb : opVal X m b = some y) :
    condVal X m (.mk (.logOr a b) ty cat loc) = some 1 := by
  rw [show condVal X m (.mk (.logOr a b) ty cat loc) = some _ by c_val]

/-- `a && b`, `a` symbolic and 0, `b` with a value: 0. -/
example {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {x y : Int}
    (ha : opVal X m a = some x) (hx : x = 0) (hb : opVal X m b = some y) :
    condVal X m (.mk (.logAnd a b) ty cat loc) = some 0 := by
  rw [show condVal X m (.mk (.logAnd a b) ty cat loc) = some _ by c_val]

/-- `b` with no value: only the short-circuit rules apply. -/
example {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (ha : opVal X m a = some 0) :
    condVal X m (.mk (.logAnd a b) ty cat loc) = some 0 := by
  rw [show condVal X m (.mk (.logAnd a b) ty cat loc) = some _ by c_val]

example {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (ha : opVal X m a = some 1) :
    condVal X m (.mk (.logOr a b) ty cat loc) = some 1 := by
  rw [show condVal X m (.mk (.logOr a b) ty cat loc) = some _ by c_val]

/-- `p[i]` for an `int *p` (abstract `p`, `i`). -/
abbrev idxE (p i : Ast.Expr) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd p i 4 false) ipT .rvalue default) false) intT .lvalue default)
    false false []) intT .rvalue default

/-- `a` 1 (resp. 0 for `||`) and `b` the element `p[i]`, `i` of a value
`k` with no bounds known: the full evaluation's obligations (`0 ≤ k`,
`k < 3`) are left for the caller, not the short-circuit rule's `1 = 0`
(resp. `0 ≠ 0`). -/
example {L : Linked} {A : Act} {m : Mem} {a p i : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {b : BlockId} {f : Nat → Int} {k : Int} {Pk : Int → Prop} (hPk : ∀ k, Pk k → 0 ≤ k ∧ k < 3) (hk : Pk k)
    (hT : L.target = .x86_64_linux) (ha : opVal ⟨L, A⟩ m a = some 1)
    (hp : ptrVal ⟨L, A⟩ m p = some (.blk b 0 .whole)) (hA : IntsAt m b 0 4 true 3 f)
    (hi : pureVal ⟨L, A⟩ m i = some k) (hv : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd p i 4 false) ipT .rvalue default) false) intT .lvalue default) = true) :
    ∃ r, condVal ⟨L, A⟩ m (.mk (.logAnd a (idxE p i)) ty cat loc) = some r := by
  exact ⟨_, by c_val <;> first | exact (hPk k hk).1 | exact (hPk k hk).2⟩

example {L : Linked} {A : Act} {m : Mem} {a p i : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {b : BlockId} {f : Nat → Int} {k : Int} {Pk : Int → Prop} (hPk : ∀ k, Pk k → 0 ≤ k ∧ k < 3) (hk : Pk k)
    (hT : L.target = .x86_64_linux) (ha : opVal ⟨L, A⟩ m a = some 0)
    (hp : ptrVal ⟨L, A⟩ m p = some (.blk b 0 .whole)) (hA : IntsAt m b 0 4 true 3 f)
    (hi : pureVal ⟨L, A⟩ m i = some k) (hv : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd p i 4 false) ipT .rvalue default) false) intT .lvalue default) = true) :
    ∃ r, condVal ⟨L, A⟩ m (.mk (.logOr a (idxE p i)) ty cat loc) = some r := by
  exact ⟨_, by c_val <;> first | exact (hPk k hk).1 | exact (hPk k hk).2⟩

/-- The same with `a`'s value symbolic and its truth known only from a
hypothesis (`x ≠ 0` for `&&`, `x = 0` for `||`): the short-circuit rule's
side condition is not shown, so the full evaluation's obligations are left. -/
example {L : Linked} {A : Act} {m : Mem} {a p i : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {b : BlockId} {f : Nat → Int} {k x : Int} {Pk : Int → Prop} (hPk : ∀ k, Pk k → 0 ≤ k ∧ k < 3) (hk : Pk k)
    (hT : L.target = .x86_64_linux) (ha : opVal ⟨L, A⟩ m a = some x) (hx : x ≠ 0)
    (hp : ptrVal ⟨L, A⟩ m p = some (.blk b 0 .whole)) (hA : IntsAt m b 0 4 true 3 f)
    (hi : pureVal ⟨L, A⟩ m i = some k) (hv : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd p i 4 false) ipT .rvalue default) false) intT .lvalue default) = true) :
    ∃ r, condVal ⟨L, A⟩ m (.mk (.logAnd a (idxE p i)) ty cat loc) = some r := by
  exact ⟨_, by c_val <;> first | exact (hPk k hk).1 | exact (hPk k hk).2⟩

example {L : Linked} {A : Act} {m : Mem} {a p i : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {b : BlockId} {f : Nat → Int} {k x : Int} {Pk : Int → Prop} (hPk : ∀ k, Pk k → 0 ≤ k ∧ k < 3) (hk : Pk k)
    (hT : L.target = .x86_64_linux) (ha : opVal ⟨L, A⟩ m a = some x) (hx : x = 0)
    (hp : ptrVal ⟨L, A⟩ m p = some (.blk b 0 .whole)) (hA : IntsAt m b 0 4 true 3 f)
    (hi : pureVal ⟨L, A⟩ m i = some k) (hv : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd p i 4 false) ipT .rvalue default) false) intT .lvalue default) = true) :
    ∃ r, condVal ⟨L, A⟩ m (.mk (.logOr a (idxE p i)) ty cat loc) = some r := by
  exact ⟨_, by c_val <;> first | exact (hPk k hk).1 | exact (hPk k hk).2⟩

/-- A 12-deep left-nested `&&` of operands of value 1, and the same `||`
of operands of value 0, at the default heartbeats. -/
abbrev andN (ty : QualType) (a : Ast.Expr) : Nat → Ast.Expr
  | 0 => a
  | n + 1 => .mk (.logAnd (andN ty a n) a) ty .rvalue default
abbrev orN (ty : QualType) (a : Ast.Expr) : Nat → Ast.Expr
  | 0 => a
  | n + 1 => .mk (.logOr (orN ty a n) a) ty .rvalue default

example {X : Ctx} {m : Mem} {a : Ast.Expr} {ty : QualType} (ha : opVal X m a = some 1) :
    condVal X m (andN ty a 12) = some 1 := by
  simp only [andN]
  rw [show condVal X m _ = some _ by c_val]
  rfl

example {X : Ctx} {m : Mem} {a : Ast.Expr} {ty : QualType} (ha : opVal X m a = some 0) :
    condVal X m (orN ty a 12) = some 0 := by
  simp only [orN]
  rw [show condVal X m _ = some _ by c_val]
  rfl


/-- A 12-deep chain whose right operands have no value: `c_val` fails
(no lemma gives the value) within the default heartbeats, the left
subtree not recomputed at each level. -/
abbrev andB (ty : QualType) (a b : Ast.Expr) : Nat → Ast.Expr
  | 0 => a
  | n + 1 => .mk (.logAnd (andB ty a b n) b) ty .rvalue default
abbrev orB (ty : QualType) (a b : Ast.Expr) : Nat → Ast.Expr
  | 0 => a
  | n + 1 => .mk (.logOr (orB ty a b n) b) ty .rvalue default

example {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} (ha : opVal X m a = some 1) : True := by
  fail_if_success (have : condVal X m (andB ty a b 12) = some 1 := by simp only [andB]; c_val)
  trivial

example {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} (ha : opVal X m a = some 0) : True := by
  fail_if_success (have : condVal X m (orB ty a b 12) = some 0 := by simp only [orB]; c_val)
  trivial
end

end VerifiedCC.Logic.VCG.Examples.PtrEqEx
