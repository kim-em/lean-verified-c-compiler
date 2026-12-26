/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Rules

/-!
# Conditions: pointer equality and the logical operators

A condition is what a `while`, `for` or `if` tests: a pure integer
expression (`pureVal`), or one built from such expressions and from
pointer comparisons with `!`, `&&` and `||`. Its value is `condVal`.
An operand of `!`, `&&` or `||` may also be a pure pointer (`ptrVal`),
as in `!p || !p->next` or `p && p->next`: its truth is its comparison
with null (C17 6.5.3.3p5, 6.5.13p3, 6.5.14p3), 0 for a null pointer and
1 for a pointer into a live block or a nonzero address (`ptrTruthVal`,
`opTruth`); a pointer
into a dead block, or a bare pointer as the whole condition (#1154), is
outside `condVal`.

`p == q` and `p != q` (`Red.ptrEq`) are covered for two pointers into
one live block (`Mem.PtrEq.sameBlock`): the outcome is the comparison of
the offsets. So are `<`, `>`, `<=` and `>=` (`Red.ptrRel`, C17 6.5.8p5)
for two pointers into one live object (`Mem.SameObj.blk`), which record
nothing. The rule records it as a placement constraint
(`Mem.observe`), so evaluating a condition may change the memory, but
only so: the memory it ends in is `Observed` from the one it started in.
An observed memory has the same blocks with the same contents
(`Observed.cellsLE`), so the same evaluator results
(`Observed.condVal_eq` and the like), and the same consistent
placements (`Observed.consistent_iff`): every constraint it adds holds
in every placement. Only its list of constraints differs, which what
reads it (an environment's view of the memory) can see.

`a && b` and `a || b` evaluate `a`, then `b` only if `a` does not decide
(`Red.logAndL`, `Red.logOrL`, the `seqd` continuation and `Red.logR`).

`CE X m e r` says that `r` is the condition `e` partly evaluated; its
pure parts are `PE`. Every step of such a state is silent and keeps the
invariant in the observed memory (`step_CE`), and there is one, so a
condition evaluates silently to its value (`exec_cond`). The statement
rules `exec_whileC`, `exec_iteC`, `exec_forC` and `exec_retC` use it.
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-! ### Observed memories -/

/-- A constraint that records the comparison of two pointers into one
live block of `m`, as `Red.ptrEq` does for them: it holds in every
placement. -/
def SameBlockCon (m : Mem) (c : PlaceCon) : Prop :=
  ∃ b o₁ o₂, m.isAlive b ∧ c = ⟨.blk b o₁, .blk b o₂, o₁ == o₂⟩

/-- `m'` is `m` with more constraints recorded by comparisons of
pointers into one live block. -/
def Observed (m m' : Mem) : Prop :=
  ∃ cs : List PlaceCon, m' = { m with constraints := cs ++ m.constraints } ∧ ∀ c ∈ cs, SameBlockCon m c

namespace Observed

theorem refl (m : Mem) : Observed m m := ⟨[], by simp, by simp⟩

theorem blocks {m m' : Mem} (h : Observed m m') : m'.blocks = m.blocks := by
  obtain ⟨cs, rfl, -⟩ := h; rfl

theorem trans {m₁ m₂ m₃ : Mem} (h₁ : Observed m₁ m₂) (h₂ : Observed m₂ m₃) : Observed m₁ m₃ := by
  obtain ⟨cs₁, rfl, hc₁⟩ := h₁
  obtain ⟨cs₂, rfl, hc₂⟩ := h₂
  refine ⟨cs₂ ++ cs₁, by simp, ?_⟩
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hc₂ c hc
  · exact hc₁ c hc

theorem next {m m' : Mem} (h : Observed m m') : m'.next = m.next := by
  obtain ⟨cs, rfl, -⟩ := h; rfl

theorem clock {m m' : Mem} (h : Observed m m') : m'.clock = m.clock := by
  obtain ⟨cs, rfl, -⟩ := h; rfl

theorem ambChoice {m m' : Mem} (h : Observed m m') : m'.ambChoice = m.ambChoice := by
  obtain ⟨cs, rfl, -⟩ := h; rfl

theorem ambRep {m m' : Mem} (h : Observed m m') : m'.ambRep = m.ambRep := by
  obtain ⟨cs, rfl, -⟩ := h; rfl

theorem ambNext {m m' : Mem} (h : Observed m m') : m'.ambNext = m.ambNext := by
  obtain ⟨cs, rfl, -⟩ := h; rfl

theorem extCalls {m m' : Mem} (h : Observed m m') : m'.extCalls = m.extCalls := by
  obtain ⟨cs, rfl, -⟩ := h; rfl

/-- Everything but the constraints is as it was. -/
theorem rest {m m' : Mem} (h : Observed m m') : { m' with constraints := m.constraints } = m := by
  obtain ⟨cs, rfl, -⟩ := h; rfl

/-- The constraints added, each of pointers into one live block. -/
theorem constraints {m m' : Mem} (h : Observed m m') :
    ∃ cs, m'.constraints = cs ++ m.constraints ∧ ∀ c ∈ cs, SameBlockCon m c := by
  obtain ⟨cs, rfl, hc⟩ := h; exact ⟨cs, rfl, hc⟩

theorem cellsEq {m m' : Mem} (h : Observed m m') : CellsEq m' m := by
  intro b; simp [shapeOf, h.blocks]

theorem cellsLE {m m' : Mem} (h : Observed m m') : CellsLE m' m := h.cellsEq.le

theorem pureVal_eq {X : Ctx} {m m' : Mem} (h : Observed m m') (e : Ast.Expr) : pureVal X m' e = pureVal X m e :=
  pureVal_cellsEq h.cellsEq e

theorem ptrVal_eq {X : Ctx} {m m' : Mem} (h : Observed m m') (e : Ast.Expr) : ptrVal X m' e = ptrVal X m e :=
  ptrVal_cellsEq h.cellsEq e

theorem isAlive_iff {m m' : Mem} (h : Observed m m') (b : BlockId) : m'.isAlive b ↔ m.isAlive b := by
  simp [Mem.isAlive, h.blocks]

/-- The comparison `Red.ptrEq` makes of two pointers into one live block. -/
theorem observe {m : Mem} {b : BlockId} {s₁ s₂ : PtrSub} (hb : m.isAlive b) (o₁ o₂ : Nat) :
    Observed m (m.observe (.blk b o₁ s₁) (.blk b o₂ s₂) (o₁ == o₂)) :=
  ⟨[⟨.blk b o₁, .blk b o₂, o₁ == o₂⟩], rfl, by simpa using ⟨b, o₁, o₂, hb, rfl⟩⟩

/-- **An observation holds in every placement.** -/
theorem sameBlockCon_holds {m : Mem} {c : PlaceCon} (h : SameBlockCon m c) (pl : BlockId → Nat) :
    decide (Mem.locOf pl c.p = Mem.locOf pl c.q) = c.eq := by
  obtain ⟨b, o₁, o₂, -, rfl⟩ := h
  by_cases ho : o₁ = o₂ <;> simp [Mem.locOf, ho]

/-- **An observed memory has the placements its origin has.** -/
theorem consistent_iff {m m' : Mem} (h : Observed m m') (pl : BlockId → Nat) :
    Mem.Consistent m' pl ↔ Mem.Consistent m pl := by
  obtain ⟨cs, rfl, hc⟩ := h
  simp only [Mem.Consistent, List.mem_append]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩; exact ⟨h₁, h₂, fun c hc' => h₃ c (.inr hc')⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨h₁, h₂, fun c hc' => ?_⟩
    rcases hc' with hc' | hc'
    · exact sameBlockCon_holds (hc c hc') pl
    · exact h₃ c hc'

theorem placement_iff {m m' : Mem} (h : Observed m m') (pl : BlockId → Nat) :
    Mem.Placement m' pl ↔ Mem.Placement m pl := by
  have hb : ∀ pl, Mem.Bounded m' pl ↔ Mem.Bounded m pl := fun pl => by simp [Mem.Bounded, h.blocks]
  simp only [Mem.Placement, h.consistent_iff, hb]

end Observed

/-! ### The value of a condition -/

/-- The value of a relational comparison `<`, `>`, `<=` or `>=` of two
pointers into one live object (`Red.ptrRel`, `Mem.SameObj.blk`, C17
6.5.8p5): the comparison of their offsets. Any other operator (`==` and
`!=`, which `Red.ptrEq` takes, C17 6.5.9p6) has no value here. -/
def ptrRelVal (m : Mem) (o : CmpOp) : Option Ptr → Option Ptr → Option Int
  | some (.blk b₁ o₁ _), some (.blk b₂ o₂ _) =>
    if (o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge) ∧ b₁ = b₂ ∧ liveObjB m b₁ = true then
      some (if cmpNum o (o₁ : Int) (o₂ : Int) then 1 else 0)
    else none
  | _, _ => none

theorem ptrRelVal_cellsLE {m₁ m : Mem} (h : CellsLE m₁ m) (o : CmpOp) (p q : Option Ptr) :
    ptrRelVal m₁ o p q = ptrRelVal m o p q := by
  unfold ptrRelVal
  split <;> simp [liveObjB_liveLE h.liveLE]

/-- **The truth of a pointer** (`Mem.ptrTruth`, as `truth` takes it: C17
6.5.3.3p5, 6.5.13p3, 6.5.14p3 and 6.5.15p4 compare the operand with 0):
0 for the null pointer (`.addr 0`), 1 for a pointer into a live block or
another integer address; none for an ambiguous pointer (`.amb`, whose
truth depends on the provenance chosen) or one into a block that is not
live (`ptrTruth` gives that none, the model's undefined use). -/
def ptrTruthVal (m : Mem) : Ptr → Option Int
  | .addr a => some (if a = 0 then 0 else 1)
  | .blk b _ _ => if m.aliveB b then some 1 else none
  | .amb .. => none

/-- **The truth of an operand of `!`, `&&` or `||`** of type `t`, given its
value as a condition `c` (`condVal`) and as a pointer `p` (`ptrVal`): `c`
if it has one, else, for an operand of pointer type, the pointer's
(`ptrTruthVal`). An expression has at most one of the two
(`condVal_ptrVal`). -/
def opTruth (m : Mem) (t : QualType) (c : Option Int) (p : Option Ptr) : Option Int :=
  match c with
  | some x => some x
  | none => match t.ty with
    | .pointer _ => p.bind (ptrTruthVal m)
    | _ => none

@[simp] theorem opTruth_some (m : Mem) (t : QualType) (x : Int) (p : Option Ptr) : opTruth m t (some x) p = some x :=
  rfl

theorem opTruth_none {m : Mem} {t : QualType} {p : Option Ptr} {x : Int} (h : opTruth m t none p = some x) :
    ∃ q r, t.ty = .pointer q ∧ p = some r ∧ ptrTruthVal m r = some x := by
  simp only [opTruth] at h
  split at h
  · obtain ⟨r, hr, hx⟩ := Option.bind_eq_some_iff.mp h; exact ⟨_, r, ‹_›, hr, hx⟩
  · cases h

/-- **The value of a condition**: a pointer comparison `==` or `!=` of
two pointers into one live block, a relational one of two pointers into
one live object (`ptrRelVal`), `!`, `&&` and `||` of conditions or of
pointers (`opTruth`: `!p`, `p && p->next`, C17 6.5.3.3p5, 6.5.13p3,
6.5.14p3), or a pure integer expression (`pureVal`). The value of `&&`
and `||` is 0 or 1, and the second operand is not looked at when the
first decides (6.5.13p4, 6.5.14p4). A pointer alone is no condition
here: its evaluation ends in a pointer value, not an integer (`while
(p)` is not covered, #1154). -/
def condVal (X : Ctx) (m : Mem) : Ast.Expr → Option Int
  | .mk (.cmp o .pointer a b _) _ _ _ =>
    if o = .eq ∨ o = .ne then
      match ptrVal X m a, ptrVal X m b with
      | some (.blk b₁ o₁ _), some (.blk b₂ o₂ _) =>
        if b₁ = b₂ ∧ m.aliveB b₁ = true then some (if (o₁ == o₂) = (o == .eq) then 1 else 0) else none
      | _, _ => none
    else ptrRelVal m o (ptrVal X m a) (ptrVal X m b)
  | .mk (.logNot a) _ _ _ => (opTruth m a.ty (condVal X m a) (ptrVal X m a)).map fun x => if x = 0 then 1 else 0
  | .mk (.logAnd a b) _ _ _ =>
    match opTruth m a.ty (condVal X m a) (ptrVal X m a) with
    | some x => if x = 0 then some 0 else (opTruth m b.ty (condVal X m b) (ptrVal X m b)).map fun y => if y = 0 then 0 else 1
    | none => none
  | .mk (.logOr a b) _ _ _ =>
    match opTruth m a.ty (condVal X m a) (ptrVal X m a) with
    | some x => if x = 0 then (opTruth m b.ty (condVal X m b) (ptrVal X m b)).map fun y => if y = 0 then 0 else 1 else some 1
    | none => none
  | e => pureVal X m e

/-- The truth of an operand of `!`, `&&` or `||` (`opTruth`). -/
abbrev opVal (X : Ctx) (m : Mem) (e : Ast.Expr) : Option Int := opTruth m e.ty (condVal X m e) (ptrVal X m e)

theorem aliveB_iff {m : Mem} {b : BlockId} : m.aliveB b = true ↔ m.isAlive b := by
  unfold Mem.aliveB Mem.isAlive
  cases h : m.blocks b <;> simp

theorem aliveB_cellsLE {m₁ m : Mem} (h : CellsLE m₁ m) (b : BlockId) : m₁.aliveB b = m.aliveB b := by
  rcases (h b).core with ⟨h₁, h₂⟩ | ⟨blk₁, blk, h₁, h₂, -, -, ha, -⟩ <;> simp [Mem.aliveB, *]

theorem ptrTruthVal_cellsLE {m₁ m : Mem} (h : CellsLE m₁ m) (p : Ptr) : ptrTruthVal m₁ p = ptrTruthVal m p := by
  cases p <;> simp [ptrTruthVal, aliveB_cellsLE h]

theorem opTruth_cellsLE {m₁ m : Mem} (h : CellsLE m₁ m) (t : QualType) (c : Option Int) (p : Option Ptr) :
    opTruth m₁ t c p = opTruth m t c p := by
  unfold opTruth; split
  · rfl
  · split <;> cases p <;> simp [ptrTruthVal_cellsLE h]

theorem opTruth_int {m : Mem} {t : QualType} (h : intTy t = true) (c : Option Int) (p : Option Ptr) :
    opTruth m t c p = c := by
  obtain ⟨k, hk, -⟩ := intTy_ty h
  cases c <;> simp [opTruth, hk]

theorem condVal_cellsEq {X : Ctx} {m₁ m : Mem} (h : CellsEq m₁ m) (e : Ast.Expr) :
    condVal X m₁ e = condVal X m e := by
  induction e using condVal.induct (X := X) (m := m) with
  | case12 e h₁ h₂ h₃ h₄ =>
    rw [condVal.eq_5 X m₁ e h₁ h₂ h₃ h₄, condVal.eq_5 X m e h₁ h₂ h₃ h₄]
    exact pureVal_cellsEq h e
  | _ => simp_all [condVal, ptrVal_cellsEq h, aliveB_cellsLE h.le, ptrRelVal_cellsLE h.le, opTruth_cellsLE h.le]

theorem opVal_cellsEq {X : Ctx} {m₁ m : Mem} (h : CellsEq m₁ m) (e : Ast.Expr) : opVal X m₁ e = opVal X m e := by
  simp only [opVal, condVal_cellsEq h, ptrVal_cellsEq h, opTruth_cellsLE h.le]

/-- An observation keeps every condition's value (`c_exec`'s normal form
rewrites with it, `CExec.observedLemmas`). -/
theorem Observed.condVal_eq {X : Ctx} {m m' : Mem} (h : Observed m m') (e : Ast.Expr) :
    condVal X m' e = condVal X m e :=
  condVal_cellsEq h.cellsEq e

theorem condVal_of_pureVal {X : Ctx} {m : Mem} {e : Ast.Expr} {v : Int} (h : pureVal X m e = some v) :
    condVal X m e = some v := by
  induction e using condVal.induct (X := X) (m := m) generalizing v with
  | case5 a ty cat loc ih =>
    obtain ⟨hi, x, hx, rfl⟩ := pureVal_logNot_inv h
    simp [condVal, ih hx, opTruth_int hi]
  | case12 e h₁ h₂ h₃ h₄ => rw [condVal.eq_5 X m e h₁ h₂ h₃ h₄]; exact h
  | _ => simp [pureVal, cmpIsInt] at h

/-- **Whether `e`'s condition value is its pure value**
(`condVal_eq_pureVal`): `e` is no pointer comparison, `&&` or `||`, nor
`!` of one or of an operand `intTy` refuses. Otherwise its pure value is
`none` (`pureVal_eq_none_of_condPure`). A function of `e`'s nodes down
to its first that is not `!`, which `c_exec` tries to decide (`decide`). -/
def condPure : Ast.Expr → Bool
  | .mk (.cmp _ .pointer _ _ _) _ _ _ => false
  | .mk (.logNot a) _ _ _ => intTy a.ty && condPure a
  | .mk (.logAnd _ _) _ _ _ => false
  | .mk (.logOr _ _) _ _ _ => false
  | _ => true

theorem condVal_eq_pureVal {X : Ctx} {m : Mem} {e : Ast.Expr} (h : condPure e = true) :
    condVal X m e = pureVal X m e := by
  induction e using condVal.induct (X := X) (m := m) with
  | case5 a ty cat loc ih =>
    simp only [condPure, Bool.and_eq_true] at h
    simp [condVal, pureVal, h.1, ih h.2, opTruth_int h.1]
  | case12 e h₁ h₂ h₃ h₄ => rw [condVal.eq_5 X m e h₁ h₂ h₃ h₄]
  | _ => simp [condPure] at h

theorem pureVal_eq_none_of_condPure {X : Ctx} {m : Mem} {e : Ast.Expr} (h : condPure e = false) :
    pureVal X m e = none := by
  induction e using condVal.induct (X := X) (m := m) with
  | case5 a ty cat loc ih =>
    simp only [condPure, Bool.and_eq_false_iff] at h
    rcases h with h | h <;> simp [pureVal, h, ih]
  | case12 e h₁ h₂ h₃ h₄ =>
    exfalso
    obtain ⟨node, ty, cat, loc⟩ := e
    cases node <;> simp [condPure] at h
    all_goals first
      | exact h₂ _ _ _ _ rfl | exact h₃ _ _ _ _ _ rfl | exact h₄ _ _ _ _ _ rfl
      | (rename_i k _ _ fe; cases k <;> simp [condPure] at h; exact h₁ _ _ _ fe _ _ _ rfl)
  | _ => simp [pureVal, cmpIsInt]

theorem condVal_ptrVal {X : Ctx} {m : Mem} {e : Ast.Expr} {v : Int} {p : Ptr} (h : condVal X m e = some v)
    (hp : ptrVal X m e = some p) : False := by
  induction e using condVal.induct (X := X) (m := m) generalizing v with
  | case12 e h₁ h₂ h₃ h₄ => rw [condVal.eq_5 X m e h₁ h₂ h₃ h₄] at h; exact pureVal_ptrVal h hp
  | _ => simp [ptrVal] at hp

theorem ptrRelVal_le {X : Ctx} {m₁ m : Mem} (h : CellsLE m₁ m) {o : CmpOp} {a b : Ast.Expr} {v : Int}
    (hv : ptrRelVal m o (ptrVal X m a) (ptrVal X m b) = some v) :
    ptrRelVal m₁ o (ptrVal X m₁ a) (ptrVal X m₁ b) = some v := by
  rw [ptrRelVal_cellsLE h]
  cases ha : ptrVal X m a with
  | none => rw [ha] at hv; simp [ptrRelVal] at hv
  | some p =>
    cases hb : ptrVal X m b with
    | none => rw [hb] at hv; cases p <;> simp [ptrRelVal] at hv
    | some q => rw [ha, hb] at hv; rw [ptrVal_cellsLE h ha, ptrVal_cellsLE h hb]; exact hv

theorem cmpPtr_le {X : Ctx} {m₁ m : Mem} (h : CellsLE m₁ m) {o : CmpOp} {a b : Ast.Expr} {v : Int}
    (hv : (if o = .eq ∨ o = .ne then
      match ptrVal X m a, ptrVal X m b with
      | some (.blk b₁ o₁ _), some (.blk b₂ o₂ _) =>
        if b₁ = b₂ ∧ m.aliveB b₁ = true then some (if (o₁ == o₂) = (o == .eq) then 1 else 0) else none
      | _, _ => none
    else ptrRelVal m o (ptrVal X m a) (ptrVal X m b)) = some v) :
    (if o = .eq ∨ o = .ne then
      match ptrVal X m₁ a, ptrVal X m₁ b with
      | some (.blk b₁ o₁ _), some (.blk b₂ o₂ _) =>
        if b₁ = b₂ ∧ m₁.aliveB b₁ = true then some (if (o₁ == o₂) = (o == .eq) then 1 else 0) else none
      | _, _ => none
    else ptrRelVal m₁ o (ptrVal X m₁ a) (ptrVal X m₁ b)) = some v := by
  by_cases ho : o = .eq ∨ o = .ne
  · simp only [ho, ite_true] at hv ⊢
    cases ha : ptrVal X m a with
    | none => simp [ha] at hv
    | some p =>
      cases hb : ptrVal X m b with
      | none => rw [ha, hb] at hv; cases p <;> simp at hv
      | some q =>
        rw [ptrVal_cellsLE h ha, ptrVal_cellsLE h hb]; rw [ha, hb] at hv
        simpa only [aliveB_cellsLE h] using hv
  · simp only [ho, ite_false] at hv ⊢
    exact ptrRelVal_le h hv

/-- **The truth of an operand in `m` is its truth in a memory `m₁` that
reads at least as `m` does**, given its value as a condition is kept. -/
theorem opTruth_le {X : Ctx} {m₁ m : Mem} (h : CellsLE m₁ m) {e : Ast.Expr}
    (hc : ∀ v, condVal X m e = some v → condVal X m₁ e = some v) {x : Int}
    (hx : opTruth m e.ty (condVal X m e) (ptrVal X m e) = some x) :
    opTruth m₁ e.ty (condVal X m₁ e) (ptrVal X m₁ e) = some x := by
  cases hce : condVal X m e with
  | some v => rw [hce] at hx; simp only [opTruth_some, Option.some.injEq] at hx; subst hx; rw [hc _ hce]; rfl
  | none =>
    rw [hce] at hx
    obtain ⟨q, r, ht, hp, hr⟩ := opTruth_none hx
    have hp' := ptrVal_cellsLE h hp
    have hc' : condVal X m₁ e = none := by
      cases h' : condVal X m₁ e with
      | none => rfl
      | some w => exact (condVal_ptrVal h' hp').elim
    rw [hc', hp']; simp [opTruth, ht, ptrTruthVal_cellsLE h, hr]

/-- **A condition's value in `m` is its value in a memory `m₁` that reads
at least as `m` does** (`CellsLE`). -/
theorem condVal_cellsLE {X : Ctx} {m₁ m : Mem} (h : CellsLE m₁ m) (e : Ast.Expr) :
    ∀ v, condVal X m e = some v → condVal X m₁ e = some v := by
  induction e using condVal.induct (X := X) (m := m) with
  | case12 e h₁ h₂ h₃ h₄ =>
    intro v hv
    rw [condVal.eq_5 X m e h₁ h₂ h₃ h₄] at hv
    rw [condVal.eq_5 X m₁ e h₁ h₂ h₃ h₄]
    exact pureVal_cellsLE h hv
  | _ =>
    intro v hv
    simp only [condVal] at hv ⊢
    first
      | (simp at hv; done)
      | exact cmpPtr_le h hv
      | (obtain ⟨_, hx, rfl⟩ := Option.map_eq_some_iff.mp hv
         mono_facts [opTruth_le h]
         simp only [*, Option.map_some])
      | (split at hv
         · rename_i x hx
           first
             | (simp_all; done)
             | (mono_facts [opTruth_le h]
                rw [hm]; dsimp only
                split at hv <;> rename_i h0 <;> simp only [h0, ite_true, ite_false] <;>
                  first
                    | exact hv
                    | (obtain ⟨_, hy, rfl⟩ := Option.map_eq_some_iff.mp hv
                       mono_facts [opTruth_le h]
                       rw [hm]; rfl)
                    | (simp_all; done))
         · cases hv)

theorem opVal_cellsLE {X : Ctx} {m₁ m : Mem} (h : CellsLE m₁ m) {e : Ast.Expr} {x : Int}
    (hx : opVal X m e = some x) : opVal X m₁ e = some x :=
  opTruth_le h (condVal_cellsLE h e) hx

/-- A pointer comparison of two pointers into one live block: `==` or
`!=`, or a relational one (`<`, `>`, `<=`, `>=`, C17 6.5.8p5) of two
pointers into one live object. -/
theorem condVal_ptrCmp_inv {X : Ctx} {m : Mem} {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {v : Int} (h : condVal X m (.mk (.cmp o .pointer a b fe) ty cat loc) = some v) :
    ∃ bk o₁ o₂ s₁ s₂, ptrVal X m a = some (.blk bk o₁ s₁) ∧ ptrVal X m b = some (.blk bk o₂ s₂) ∧ m.isAlive bk ∧
      (((o = .eq ∨ o = .ne) ∧ v = if (o₁ == o₂) = (o == .eq) then 1 else 0) ∨
        (¬ (o = .eq ∨ o = .ne) ∧ m.isLiveObject bk ∧ v = if cmpNum o (o₁ : Int) (o₂ : Int) then 1 else 0)) := by
  simp only [condVal] at h
  split at h
  · rename_i ho
    split at h
    · rename_i b₁ o₁ s₁ b₂ o₂ s₂ ha hb
      split at h
      · rename_i hc
        obtain ⟨rfl, hl⟩ := hc
        cases h
        exact ⟨b₁, o₁, o₂, s₁, s₂, ha, hb, aliveB_iff.mp hl, .inl ⟨ho, rfl⟩⟩
      · cases h
    · cases h
  · rename_i ho
    unfold ptrRelVal at h
    split at h
    · rename_i b₁ o₁ s₁ b₂ o₂ s₂ ha hb
      split at h
      · rename_i hc
        obtain ⟨-, rfl, hl⟩ := hc
        cases h
        have hlo := liveObjB_iff.mp hl
        obtain ⟨blk, hb', hal, -⟩ := hlo
        exact ⟨b₁, o₁, o₂, s₁, s₂, ha, hb, ⟨blk, hb', hal⟩, .inr ⟨ho, liveObjB_iff.mp hl, rfl⟩⟩
      · cases h
    · cases h

/-- `==` or `!=` of two pointers into one live block. -/
theorem condVal_ptrEq_inv {X : Ctx} {m : Mem} {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {v : Int} (h : condVal X m (.mk (.cmp o .pointer a b fe) ty cat loc) = some v)
    (ho : o = .eq ∨ o = .ne) :
    ∃ bk o₁ o₂ s₁ s₂, ptrVal X m a = some (.blk bk o₁ s₁) ∧ ptrVal X m b = some (.blk bk o₂ s₂) ∧
      m.isAlive bk ∧ v = if (o₁ == o₂) = (o == .eq) then 1 else 0 := by
  obtain ⟨bk, o₁, o₂, s₁, s₂, ha, hb, hal, h | h⟩ := condVal_ptrCmp_inv h
  · exact ⟨bk, o₁, o₂, s₁, s₂, ha, hb, hal, h.2⟩
  · exact absurd ho h.1

/-- **A relational comparison of two pointers into one live object**
(`<`, `>`, `<=`, `>=`, `Red.ptrRel`, C17 6.5.8p5): the comparison of
their offsets. -/
theorem condVal_ptrRel {X : Ctx} {m : Mem} {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {bk o₁ o₂ : Nat} (ho : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge)
    (ha : ptrVal X m a = some (.blk bk o₁ .whole)) (hb : ptrVal X m b = some (.blk bk o₂ .whole)) (hl : m.isLiveObject bk) :
    condVal X m (.mk (.cmp o .pointer a b fe) ty cat loc) = some (if cmpNum o (o₁ : Int) (o₂ : Int) then 1 else 0) := by
  have hne : ¬ (o = .eq ∨ o = .ne) := by rcases ho with rfl | rfl | rfl | rfl <;> simp
  simp [condVal, hne, ha, hb, ptrRelVal, liveObjB_iff.mpr hl, ho]

theorem condVal_logNot_inv {X : Ctx} {m : Mem} {a : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {v : Int} (h : condVal X m (.mk (.logNot a) ty cat loc) = some v) :
    ∃ x, opVal X m a = some x ∧ v = if x = 0 then 1 else 0 := by
  simp only [condVal, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, hx, rfl⟩

theorem condVal_logAnd_inv {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {v : Int} (h : condVal X m (.mk (.logAnd a b) ty cat loc) = some v) :
    ∃ x, opVal X m a = some x ∧ (x = 0 → v = 0) ∧ (x ≠ 0 → ∃ y, opVal X m b = some y ∧ v = if y = 0 then 0 else 1) := by
  simp only [condVal] at h
  split at h
  · rename_i x hx
    refine ⟨x, hx, fun h0 => by simpa [h0] using h.symm, fun h0 => ?_⟩
    simp only [h0, ↓reduceIte, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨y, hy, rfl⟩
  · cases h

theorem condVal_logOr_inv {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {v : Int} (h : condVal X m (.mk (.logOr a b) ty cat loc) = some v) :
    ∃ x, opVal X m a = some x ∧ (x ≠ 0 → v = 1) ∧ (x = 0 → ∃ y, opVal X m b = some y ∧ v = if y = 0 then 0 else 1) := by
  simp only [condVal] at h
  split at h
  · rename_i x hx
    refine ⟨x, hx, fun h0 => by simpa [h0] using h.symm, fun h0 => ?_⟩
    simp only [h0, ↓reduceIte, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨y, hy, rfl⟩
  · cases h

/-! ### Partly evaluated conditions -/

/-- **`r` is the condition `e` partly evaluated**: a pure expression
partly evaluated (`PE`), a pointer comparison whose operands are, or `!`,
`&&` and `||` of conditions or of pointer operands (`ptr`: a pure pointer
expression partly evaluated, whose truth `opVal` gives); for `&&` and
`||`, also with the first operand done and not deciding (`seqd`), the
second running. -/
inductive CE (X : Ctx) (m : Mem) : Ast.Expr → RExpr → Prop
  | pure {e r} : (pureVal X m e).isSome → PE X m e r → CE X m e r
  | src {e} : (condVal X m e).isSome → CE X m e (.src e)
  | val {e v fp} : condVal X m e = some v → Reads fp → CE X m e (.val (.int v) fp)
  /-- A pointer operand of `!`, `&&` or `||`, with a truth. -/
  | ptr {e r} : (opVal X m e).isSome → (ptrVal X m e).isSome → PE X m e r → CE X m e r
  | ptrEq {o a b fe ty cat loc ka kb} : (condVal X m (.mk (.cmp o .pointer a b fe) ty cat loc)).isSome →
      PE X m a ka → PE X m b kb →
      CE X m (.mk (.cmp o .pointer a b fe) ty cat loc) (.op (.cmp o .pointer a b fe) ty [ka, kb])
  | logNot {a ty cat loc ka} : (condVal X m (.mk (.logNot a) ty cat loc)).isSome → CE X m a ka →
      CE X m (.mk (.logNot a) ty cat loc) (.op (.logNot a) ty [ka])
  | logAnd {a b ty cat loc ka} : (condVal X m (.mk (.logAnd a b) ty cat loc)).isSome → CE X m a ka →
      CE X m (.mk (.logAnd a b) ty cat loc) (.op (.logAnd a b) ty [ka])
  | logOr {a b ty cat loc ka} : (condVal X m (.mk (.logOr a b) ty cat loc)).isSome → CE X m a ka →
      CE X m (.mk (.logOr a b) ty cat loc) (.op (.logOr a b) ty [ka])
  /-- `a && b` with `a` done and not 0: `b` runs. -/
  | andR {a b ty cat loc fp kb} {x : Int} : (condVal X m (.mk (.logAnd a b) ty cat loc)).isSome →
      opVal X m a = some x → x ≠ 0 → Reads fp → CE X m b kb →
      CE X m (.mk (.logAnd a b) ty cat loc) (.seqd (.logAnd a b) ty fp kb)
  /-- `a || b` with `a` done and 0: `b` runs. -/
  | orR {a b ty cat loc fp kb} : (condVal X m (.mk (.logOr a b) ty cat loc)).isSome →
      opVal X m a = some 0 → Reads fp → CE X m b kb →
      CE X m (.mk (.logOr a b) ty cat loc) (.seqd (.logOr a b) ty fp kb)

/-- A partly evaluated condition has a value as a condition, or is a
pointer operand with a truth. -/
theorem CE.isSome {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : CE X m e r) :
    (condVal X m e).isSome ∨ (opVal X m e).isSome ∧ (ptrVal X m e).isSome := by
  cases h with
  | pure hv => obtain ⟨v, hv⟩ := isSome_iff.mp hv; simp [condVal_of_pureVal hv]
  | val hv => simp [hv]
  | ptr ho hp => exact .inr ⟨ho, hp⟩
  | _ => exact .inl ‹_›

/-- The source of an operand of `!`, `&&` or `||` with a truth: a
condition, or a pointer. -/
theorem CE.src_op {X : Ctx} {m : Mem} {a : Ast.Expr} {x : Int} (h : opVal X m a = some x) : CE X m a (.src a) := by
  cases hc : condVal X m a with
  | some v => exact .src (by simp [hc])
  | none =>
    have h' := h
    simp only [opVal, hc] at h'
    obtain ⟨q, p, -, hp, -⟩ := opTruth_none h'
    exact .ptr (by simp [h]) (by simp [hp]) (.src (good_of_ptrVal hp))

/-- A condition stays one in a memory with the same cells. -/
theorem CE.cellsLE {X : Ctx} {m' m : Mem} (hc : CellsLE m' m) {e : Ast.Expr} {r : RExpr} (h : CE X m e r) :
    CE X m' e r := by
  have hv : ∀ e v, condVal X m e = some v → condVal X m' e = some v := condVal_cellsLE hc
  have ho : ∀ e x, opVal X m e = some x → opVal X m' e = some x := fun _ _ hx => opVal_cellsLE hc hx
  have hvS : ∀ e, (condVal X m e).isSome → (condVal X m' e).isSome := fun e he => by
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp he; simp [hv _ _ hv']
  have hoS : ∀ e, (opVal X m e).isSome → (opVal X m' e).isSome := fun e he => by
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp he; simp [ho _ _ hv']
  induction h with
  | pure hp he => exact .pure (by first | exact pureVal_cellsLE hc hp | exact (vals_liveLE hc.liveLE).1 _ _ hp | (obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hp; simp [pureVal_cellsLE hc hv'])) (he.liveLE hc.liveLE)
  | src hs => exact .src (by first | exact hv _ _ hs | exact hvS _ hs)
  | val hs hf => exact .val (by first | exact hv _ _ hs | exact hvS _ hs) hf
  | ptr hs hp he => exact .ptr (by first | exact ho _ _ hs | exact hoS _ hs) (by first | exact ptrVal_cellsLE hc hp | (obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hp; simp [ptrVal_cellsLE hc hv'])) (he.liveLE hc.liveLE)
  | ptrEq hs ha hb => exact .ptrEq (by first | exact hv _ _ hs | exact hvS _ hs) (ha.liveLE hc.liveLE) (hb.liveLE hc.liveLE)
  | logNot hs _ ih => exact .logNot (by first | exact hv _ _ hs | exact hvS _ hs) ih
  | logAnd hs _ ih => exact .logAnd (by first | exact hv _ _ hs | exact hvS _ hs) ih
  | logOr hs _ ih => exact .logOr (by first | exact hv _ _ hs | exact hvS _ hs) ih
  | andR hs hx h0 hf _ ih => exact .andR (by first | exact hv _ _ hs | exact hvS _ hs) (by first | exact ho _ _ hx | exact hoS _ hx) h0 hf ih
  | orR hs hx hf _ ih => exact .orR (by first | exact hv _ _ hs | exact hvS _ hs) (by first | exact ho _ _ hx | exact hoS _ hx) hf ih

theorem CE.observed {X : Ctx} {m m' : Mem} (ho : Observed m m') {e : Ast.Expr} {r : RExpr} (h : CE X m e r) :
    CE X m' e r := h.cellsLE ho.cellsLE

/-! ### The work left in a condition -/

/-- The work left in a condition not yet started. -/
def cw : Ast.Expr → Nat
  | .mk (.logAnd a b) _ _ _ => cw a + cw b + 3
  | .mk (.logOr a b) _ _ _ => cw a + cw b + 3
  | .mk (.logNot a) _ _ _ => cw a + 2
  | e => ew e

mutual
/-- The work left in a partly evaluated condition: `W`, with the work
of the second operand of `&&` and `||` counted before it starts. -/
def Wc : RExpr → Nat
  | .src e => cw e
  | .op (.logAnd _ b) _ kids => Wcl kids + cw b + 2
  | .op (.logOr _ b) _ kids => Wcl kids + cw b + 2
  | .op _ _ kids => Wcl kids + 1
  | .seqd _ _ _ e => Wc e + 1
  | .pend _ e => Wc e + 1
  | _ => 0

def Wcl : List RExpr → Nat
  | [] => 0
  | k :: ks => Wc k + Wcl ks
end

theorem cw_eq_ew {X : Ctx} {m : Mem} {e : Ast.Expr} (hg : Good X m e) : cw e = ew e := by
  induction e using cw.induct with
  | case3 a ty cat loc ih =>
    rcases hg with hv | ⟨_, _, _, h, _⟩ | hv | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩
    · obtain ⟨v, hv⟩ := isSome_iff.mp hv
      obtain ⟨-, x, hx, -⟩ := pureVal_logNot_inv hv
      simp [cw, ew, ih (.inl (by simp [hx]))]
    · cases h
    · simp [ptrVal] at hv
    · cases h
    · cases h
    · cases h
  | case4 e h₁ h₂ h₃ => rw [cw.eq_4 e h₁ h₂ h₃]
  | _ =>
    rcases hg with hv | ⟨_, _, _, h, _⟩ | hv | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩
    · simp [pureVal] at hv
    · cases h
    · simp [ptrVal] at hv
    · cases h
    · cases h
    · cases h

theorem PE.wc {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) : Wc r = W r := by
  induction h with
  | src hg => simp [Wc, W, cw_eq_ew hg]
  | val | loc | ptr | dloc => simp [Wc, W]
  | arith _ _ _ iha ihb => simp [Wc, Wcl, W, Wl, iha, ihb]
  | cmp _ _ _ iha ihb => simp [Wc, Wcl, W, Wl, iha, ihb]
  | ptrAdd _ _ _ iha ihb => simp [Wc, Wcl, W, Wl, iha, ihb]
  | _ => simp [Wc, Wcl, W, Wl, *]

theorem Wcl_set {kids : List RExpr} {i : Nat} {k k' : RExpr} (hk : kids[i]? = some k) (h : Wc k' < Wc k) :
    Wcl (kids.set i k') < Wcl kids := by
  induction kids generalizing i with
  | nil => simp at hk
  | cons x xs ih =>
    cases i with
    | zero => simp at hk; subst hk; simp [Wcl]; omega
    | succ i => simp at hk; have := ih hk; simp [Wcl]; omega

/-- A step at a position decreases the work of the whole. -/
theorem plug_Wc {r r₀ x r' : RExpr} (hp : Plug r r₀ x r') (h : Wc x < Wc r₀) : Wc r' < Wc r := by
  induction hp with
  | here => exact h
  | @kid n _ _ _ _ _ _ _ hk _ ih =>
    have := Wcl_set hk (ih h)
    cases n <;> simp only [Wc] <;> omega
  | seqd _ ih => simp only [Wc]; have := ih h; omega
  | pend _ ih => simp only [Wc]; have := ih h; omega

/-! ### Shapes -/

/-- A condition with a value is a pure expression or one of the forms
`condVal` looks into. -/
theorem condVal_cases {X : Ctx} {m : Mem} {e : Ast.Expr} {v : Int} (h : condVal X m e = some v) :
    pureVal X m e = some v ∨ (∃ o a b fe ty cat loc, e = .mk (.cmp o .pointer a b fe) ty cat loc) ∨
      (∃ a ty cat loc, e = .mk (.logNot a) ty cat loc) ∨ (∃ a b ty cat loc, e = .mk (.logAnd a b) ty cat loc) ∨
      ∃ a b ty cat loc, e = .mk (.logOr a b) ty cat loc := by
  induction e using condVal.induct (X := X) (m := m) generalizing v with
  | case12 e h₁ h₂ h₃ h₄ => rw [condVal.eq_5 X m e h₁ h₂ h₃ h₄] at h; exact .inl h
  | case5 => exact .inr (.inr (.inl ⟨_, _, _, _, rfl⟩))
  | case6 | case7 | case8 => exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩)))
  | case9 | case10 | case11 => exact .inr (.inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩)))
  | _ => exact .inr (.inl ⟨_, _, _, _, _, _, _, rfl⟩)

theorem reads_settle {fp : Footprint} (h : Reads fp) : Reads fp.settle := by
  intro t ht
  simp only [Footprint.settle, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  exact h t' ht'

theorem CE.not_pend {X : Ctx} {m : Mem} {e : Ast.Expr} {st : PendStore} {r : RExpr} (h : CE X m e (.pend st r)) :
    False := by
  cases h with
  | pure _ hp => exact hp.not_pend
  | ptr _ _ hp => exact hp.not_pend

theorem CE.not_pend' {X : Ctx} {m : Mem} {e : Ast.Expr} {k r : RExpr} {i : Nat} {st : PendStore} (h : CE X m e k)
    (hi : [k][i]? = some (.pend st r)) : False := by
  have := getElem_singleton_pend hi; subst this; exact h.not_pend

/-- A done condition is its value, for an expression with a value as a
condition (so not a pointer operand, `condVal_ptrVal`). -/
theorem CE.done_val {X : Ctx} {m : Mem} {e : Ast.Expr} {k : RExpr} (h : CE X m e k) (hd : k.done.isSome)
    (hc : (condVal X m e).isSome) : ∃ v fp, condVal X m e = some v ∧ Reads fp ∧ k = .val (.int v) fp := by
  cases h with
  | pure hv hp =>
    obtain ⟨v, fp, hv', hf, rfl⟩ := hp.done_val hd hv
    exact ⟨v, fp, condVal_of_pureVal hv', hf, rfl⟩
  | val hv hf => exact ⟨_, _, hv, hf, rfl⟩
  | ptr _ hp hpe =>
    obtain ⟨q, -, hq, -, -⟩ := hpe.done_ptr hd hp
    obtain ⟨v, hv⟩ := isSome_iff.mp hc
    exact (condVal_ptrVal hv hq).elim
  | _ => simp [RExpr.done] at hd

theorem CE.val_inv {X : Ctx} {m : Mem} {e : Ast.Expr} {v : Val} {fp : Footprint} (h : CE X m e (.val v fp))
    (hc : (condVal X m e).isSome) : ∃ x, v = .int x ∧ condVal X m e = some x ∧ Reads fp := by
  obtain ⟨x, fp', hx, hf, he⟩ := h.done_val (by simp [RExpr.done]) hc
  cases he
  exact ⟨x, rfl, hx, hf⟩

/-- An operand's truth is its value as a condition, when it has one. -/
theorem opVal_of_condVal {X : Ctx} {m : Mem} {e : Ast.Expr} {v x : Int} (hc : condVal X m e = some v)
    (ho : opVal X m e = some x) : x = v := by
  simp only [opVal, hc, opTruth_some, Option.some.injEq] at ho; exact ho.symm

/-- An operand's truth is its pointer's, when it has one. -/
theorem opVal_of_ptrVal {X : Ctx} {m : Mem} {e : Ast.Expr} {p : Ptr} {x : Int} (hp : ptrVal X m e = some p)
    (ho : opVal X m e = some x) : ptrTruthVal m p = some x := by
  cases hc : condVal X m e with
  | some v => exact (condVal_ptrVal hc hp).elim
  | none =>
    simp only [opVal, hc] at ho
    obtain ⟨q, r, -, hr, hx⟩ := opTruth_none ho
    rw [hp] at hr; cases hr; exact hx

/-- **The truth of a pointer operand** is its pointer's (`ptrTruthVal`). -/
theorem opVal_ptr {X : Ctx} {m : Mem} {e : Ast.Expr} {p : Ptr} {q : QualType} (hp : ptrVal X m e = some p)
    (ht : e.ty.ty = .pointer q) : opVal X m e = ptrTruthVal m p := by
  cases hc : condVal X m e with
  | some v => exact (condVal_ptrVal hc hp).elim
  | none => simp [opVal, opTruth, hc, ht, hp]

/-- The truth of an operand of integer type is its value as a condition. -/
theorem opVal_int {X : Ctx} {m : Mem} {e : Ast.Expr} {k : IntKind} (ht : e.ty.ty = .int k) :
    opVal X m e = condVal X m e := by
  cases hc : condVal X m e <;> simp [opVal, opTruth, hc, ht]

/-- **The truth `truth` gives a pointer** is its `ptrTruthVal`, compared
with 0. -/
theorem truth_ptr {m : Mem} {p : Ptr} {x : Int} (h : ptrTruthVal m p = some x) : truth m (.ptr p) = some (x != 0) := by
  cases p with
  | addr a => simp only [ptrTruthVal, Option.some.injEq] at h; subst h; by_cases ha : a = 0#64 <;> simp [truth, Mem.norm, Mem.ptrTruth, ha]
  | blk b o =>
    simp only [ptrTruthVal] at h
    split at h
    · cases h; simp_all [truth, Mem.norm, Mem.ptrTruth]
    · cases h
  | amb => simp [ptrTruthVal] at h

/-- **A done operand of `!`, `&&` or `||`** is a value whose truth is
the operand's (`opVal`): an integer, or a pointer. -/
theorem CE.done_truth {X : Ctx} {m : Mem} {e : Ast.Expr} {k : RExpr} (h : CE X m e k) (hd : k.done.isSome) {x : Int}
    (hx : opVal X m e = some x) : ∃ w fp, k = .val w fp ∧ Reads fp ∧ truth m w = some (x != 0) := by
  cases h with
  | pure hv hp =>
    obtain ⟨v, fp, hv', hf, rfl⟩ := hp.done_val hd hv
    obtain rfl := opVal_of_condVal (condVal_of_pureVal hv') hx
    exact ⟨_, _, rfl, hf, rfl⟩
  | val hv hf =>
    obtain rfl := opVal_of_condVal hv hx
    exact ⟨_, _, rfl, hf, rfl⟩
  | ptr _ hp hpe =>
    obtain ⟨q, fp, hq, hf, rfl⟩ := hpe.done_ptr hd hp
    exact ⟨_, _, rfl, hf, truth_ptr (opVal_of_ptrVal hq hx)⟩
  | _ => simp [RExpr.done] at hd

theorem CE.val_truth {X : Ctx} {m : Mem} {e : Ast.Expr} {v : Val} {fp : Footprint} (h : CE X m e (.val v fp)) {x : Int}
    (hx : opVal X m e = some x) : Reads fp ∧ truth m v = some (x != 0) := by
  obtain ⟨w, fp', he, hf, ht⟩ := h.done_truth (by simp [RExpr.done]) hx
  cases he
  exact ⟨hf, ht⟩

/-- **A position of a partly evaluated condition** is a partly evaluated
pure subexpression, or a condition; putting one back gives a partly
evaluated condition, for a condition also in an observed memory. -/
theorem plug_CE {X : Ctx} {m : Mem} {r r₀ x r' : RExpr} (hp : Plug r r₀ x r') :
    ∀ {e}, CE X m e r → ∃ e₀, (PE X m e₀ r₀ ∧ (PE X m e₀ x → CE X m e r')) ∨
      (CE X m e₀ r₀ ∧ ∀ m', Observed m m' → CE X m' e₀ x → CE X m' e r') := by
  induction hp with
  | here => intro e he; exact ⟨e, .inr ⟨he, fun _ _ hx => hx⟩⟩
  | @kid n ty kids i k r₀ x k' hk hp' ih =>
    intro e he
    cases he with
    | pure hv hpe =>
      obtain ⟨e₀, h1, h2⟩ := plug_PE (.kid hk hp') hpe
      exact ⟨e₀, .inl ⟨h1, fun hx => .pure hv (h2 hx)⟩⟩
    | ptr ho hv hpe =>
      obtain ⟨e₀, h1, h2⟩ := plug_PE (.kid hk hp') hpe
      exact ⟨e₀, .inl ⟨h1, fun hx => .ptr ho hv (h2 hx)⟩⟩
    | ptrEq hs ha hb =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := plug_PE hp' ha
        exact ⟨e₀, .inl ⟨h1, fun hx => by simpa using CE.ptrEq hs (h2 hx) hb⟩⟩
      | 1, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := plug_PE hp' hb
        exact ⟨e₀, .inl ⟨h1, fun hx => by simpa using CE.ptrEq hs ha (h2 hx)⟩⟩
    | logNot hs hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := ih hk₀
        · exact ⟨e₀, .inl ⟨h1, fun hx => by simpa using CE.logNot hs (h2 hx)⟩⟩
        · refine ⟨e₀, .inr ⟨h1, fun m' ho hx => ?_⟩⟩
          simpa using CE.logNot (by rw [condVal_cellsEq ho.cellsEq]; exact hs) (h2 m' ho hx)
    | logAnd hs hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := ih hk₀
        · exact ⟨e₀, .inl ⟨h1, fun hx => by simpa using CE.logAnd hs (h2 hx)⟩⟩
        · refine ⟨e₀, .inr ⟨h1, fun m' ho hx => ?_⟩⟩
          simpa using CE.logAnd (by rw [condVal_cellsEq ho.cellsEq]; exact hs) (h2 m' ho hx)
    | logOr hs hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := ih hk₀
        · exact ⟨e₀, .inl ⟨h1, fun hx => by simpa using CE.logOr hs (h2 hx)⟩⟩
        · refine ⟨e₀, .inr ⟨h1, fun m' ho hx => ?_⟩⟩
          simpa using CE.logOr (by rw [condVal_cellsEq ho.cellsEq]; exact hs) (h2 m' ho hx)
  | @seqd n ty fp k r₀ x k' hp' ih =>
    intro e he
    cases he with
    | pure hv hpe =>
      obtain ⟨e₀, h1, h2⟩ := plug_PE (.seqd hp') hpe
      exact ⟨e₀, .inl ⟨h1, fun hx => .pure hv (h2 hx)⟩⟩
    | ptr ho hv hpe =>
      obtain ⟨e₀, h1, h2⟩ := plug_PE (.seqd hp') hpe
      exact ⟨e₀, .inl ⟨h1, fun hx => .ptr ho hv (h2 hx)⟩⟩
    | andR hs hx h0 hf hk₀ =>
      obtain ⟨e₀, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := ih hk₀
      · exact ⟨e₀, .inl ⟨h1, fun hx' => .andR hs hx h0 hf (h2 hx')⟩⟩
      · refine ⟨e₀, .inr ⟨h1, fun m' ho hx' => ?_⟩⟩
        have hc := condVal_cellsEq (X := X) ho.cellsEq
        exact .andR (by rw [hc]; exact hs) (by rw [opVal_cellsEq ho.cellsEq]; exact hx) h0 hf (h2 m' ho hx')
    | orR hs hx hf hk₀ =>
      obtain ⟨e₀, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := ih hk₀
      · exact ⟨e₀, .inl ⟨h1, fun hx' => .orR hs hx hf (h2 hx')⟩⟩
      · refine ⟨e₀, .inr ⟨h1, fun m' ho hx' => ?_⟩⟩
        have hc := condVal_cellsEq (X := X) ho.cellsEq
        exact .orR (by rw [hc]; exact hs) (by rw [opVal_cellsEq ho.cellsEq]; exact hx) hf (h2 m' ho hx')
  | pend hp' =>
    intro e he
    cases he with
    | pure hv hpe =>
      obtain ⟨e₀, h1, h2⟩ := plug_PE (.pend hp') hpe
      exact ⟨e₀, .inl ⟨h1, fun hx => .pure hv (h2 hx)⟩⟩
    | ptr ho hv hpe =>
      obtain ⟨e₀, h1, h2⟩ := plug_PE (.pend hp') hpe
      exact ⟨e₀, .inl ⟨h1, fun hx => .ptr ho hv (h2 hx)⟩⟩

theorem plugRet_CE {X : Ctx} {m : Mem} {r r₀ x r' : RExpr} (hp : PlugRet r r₀ x r') :
    ∀ {e}, CE X m e r → ∃ e₀, PE X m e₀ r₀ ∨ CE X m e₀ r₀ := by
  induction hp with
  | here => intro e he; exact ⟨e, .inr he⟩
  | @kid n ty kids i k r₀ x k' hk hp' ih =>
    intro e he
    cases he with
    | pure hv hpe => obtain ⟨e₀, h⟩ := plugRet_PE (.kid hk hp') hpe; exact ⟨e₀, .inl h⟩
    | ptr _ _ hpe => obtain ⟨e₀, h⟩ := plugRet_PE (.kid hk hp') hpe; exact ⟨e₀, .inl h⟩
    | ptrEq hs ha hb =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; obtain ⟨e₀, h⟩ := plugRet_PE hp' ha; exact ⟨e₀, .inl h⟩
      | 1, hk => simp at hk; subst hk; obtain ⟨e₀, h⟩ := plugRet_PE hp' hb; exact ⟨e₀, .inl h⟩
    | logNot _ hk₀ => match i, hk with | 0, hk => simp at hk; subst hk; exact ih hk₀
    | logAnd _ hk₀ => match i, hk with | 0, hk => simp at hk; subst hk; exact ih hk₀
    | logOr _ hk₀ => match i, hk with | 0, hk => simp at hk; subst hk; exact ih hk₀
  | seqd hp' ih =>
    intro e he
    cases he with
    | pure hv hpe => obtain ⟨e₀, h⟩ := plugRet_PE (.seqd hp') hpe; exact ⟨e₀, .inl h⟩
    | ptr _ _ hpe => obtain ⟨e₀, h⟩ := plugRet_PE (.seqd hp') hpe; exact ⟨e₀, .inl h⟩
    | andR _ _ _ _ hk₀ => exact ih hk₀
    | orR _ _ _ hk₀ => exact ih hk₀
  | pend hp' =>
    intro e he
    cases he with
    | pure hv hpe => obtain ⟨e₀, h⟩ := plugRet_PE (.pend hp') hpe; exact ⟨e₀, .inl h⟩
    | ptr _ _ hpe => obtain ⟨e₀, h⟩ := plugRet_PE (.pend hp') hpe; exact ⟨e₀, .inl h⟩

/-! ### Steps of the redexes -/

theorem ptrEq_sameBlock_inv {m : Mem} {b : BlockId} {o₁ o₂ : Nat} {s₁ s₂ : PtrSub} {r : Bool}
    (h : m.PtrEq (.blk b o₁ s₁) (.blk b o₂ s₂) r) : r = (o₁ == o₂) := by
  cases h with
  | sameBlock => rfl
  | known _ _ hn => exact absurd ⟨rfl, rfl⟩ (hn b o₁ o₂ _ _)
  | unknownNe _ _ hn => exact absurd ⟨rfl, rfl⟩ (hn b o₁ o₂ _ _)
  | unknownMay _ _ hn => exact absurd ⟨rfl, rfl⟩ (hn b o₁ o₂ _ _)

/-- The step of a condition not yet started. -/
theorem red_srcC {X : Ctx} {m : Mem} {e : Ast.Expr} (hs : (condVal X m e).isSome) {r' : RExpr} {m' : Mem}
    (hr : Red X (.src e) m r' m') : Observed m m' ∧ CE X m' e r' ∧ Wc r' < Wc (.src e) := by
  by_cases hp : (pureVal X m e).isSome
  · obtain ⟨rfl, hx, hw⟩ := red_src (.inl hp) hr
    refine ⟨.refl _, .pure hp hx, ?_⟩
    rw [hx.wc]; simpa [Wc, cw_eq_ew (.inl hp)] using hw
  obtain ⟨v, hv⟩ := isSome_iff.mp hs
  rcases condVal_cases hv with hv' | ⟨o, a, b, fe, ty, cat, loc, rfl⟩ | ⟨a, ty, cat, loc, rfl⟩ |
    ⟨a, b, ty, cat, loc, rfl⟩ | ⟨a, b, ty, cat, loc, rfl⟩
  · simp [hv'] at hp
  · obtain ⟨bk, o₁, o₂, s₁, s₂, ha, hb, -⟩ := condVal_ptrCmp_inv hv
    cases hr with
    | unfold hk =>
      simp only [kidsOf, Option.some.injEq] at hk; subst hk
      refine ⟨.refl _, .ptrEq hs (.src (good_of_ptrVal ha)) (.src (good_of_ptrVal hb)), ?_⟩
      simp [Wc, Wcl, cw, ew, cw_eq_ew (good_of_ptrVal ha), cw_eq_ew (good_of_ptrVal hb)]
    | _ => simp_all [vmKids]
  · obtain ⟨x, hx, -⟩ := condVal_logNot_inv hv
    cases hr with
    | unfold hk =>
      simp only [kidsOf, Option.some.injEq] at hk; subst hk
      exact ⟨.refl _, .logNot hs (CE.src_op hx), by simp [Wc, Wcl, cw]⟩
    | _ => simp_all [vmKids]
  · obtain ⟨x, hx, -⟩ := condVal_logAnd_inv hv
    cases hr with
    | unfold hk =>
      simp only [kidsOf, Option.some.injEq] at hk; subst hk
      exact ⟨.refl _, .logAnd hs (CE.src_op hx), by simp [Wc, Wcl, cw]⟩
    | _ => simp_all [vmKids]
  · obtain ⟨x, hx, -⟩ := condVal_logOr_inv hv
    cases hr with
    | unfold hk =>
      simp only [kidsOf, Option.some.injEq] at hk; subst hk
      exact ⟨.refl _, .logOr hs (CE.src_op hx), by simp [Wc, Wcl, cw]⟩
    | _ => simp_all [vmKids]

/-- The step of a pointer comparison: `Red.ptrEq`, which observes, or
`Red.ptrRel` of two pointers into one live object, which leaves the
memory as it is (`Mem.SameObj.blk`). -/
theorem red_ptrEqC {X : Ctx} {m : Mem} {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {ka kb : RExpr} (hs : (condVal X m (.mk (.cmp o .pointer a b fe) ty cat loc)).isSome)
    (ha : PE X m a ka) (hb : PE X m b kb) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.cmp o .pointer a b fe) ty [ka, kb]) m r' m') :
    Observed m m' ∧ CE X m' (.mk (.cmp o .pointer a b fe) ty cat loc) r' ∧
      Wc r' < Wc (.op (.cmp o .pointer a b fe) ty [ka, kb]) := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hs
  obtain ⟨bk, o₁, o₂, s₁, s₂, hpa, hpb, hal, ⟨ho, rfl⟩ | ⟨ho, hlo, rfl⟩⟩ := condVal_ptrCmp_inv hv
  rotate_left
  · cases hr
    case ptrRel hso =>
      obtain ⟨hpa', hfa⟩ := ha.ptr_inv
      obtain ⟨hpb', hfb⟩ := hb.ptr_inv
      rw [hpa] at hpa'; cases hpa'
      rw [hpb] at hpb'; cases hpb'
      simp only [Mem.norm] at hso
      cases hso
      exact ⟨.refl _, .val hv (reads_append hfa hfb), by simp [Wc, Wcl]⟩
    case ptrEq => simp_all
    case cmpNullptr =>
      cases ha with
      | val hv' => exact (pureVal_ptrVal hv' hpa).elim
      | ptr hp' => rw [hpa] at hp'; cases hp'; simp_all
    case pendLift => exact (getElem_pair_pend ha hb ‹_›).elim
    all_goals simp_all [cmpIsInt, cmpFltOf, storeLhs, compoundLhs, vmStride, Ast.Expr.ty]
  cases hr
  case ptrEq hpq =>
    obtain ⟨hpa', hfa⟩ := ha.ptr_inv
    obtain ⟨hpb', hfb⟩ := hb.ptr_inv
    rw [hpa] at hpa'; cases hpa'
    rw [hpb] at hpb'; cases hpb'
    have hr₀ := ptrEq_sameBlock_inv (by simpa [Mem.norm] using hpq)
    subst hr₀
    have ho' : Observed m (m.observe (m.norm (.blk bk o₁ s₁)) (m.norm (.blk bk o₂ s₂)) (o₁ == o₂)) :=
      Observed.observe hal o₁ o₂
    exact ⟨ho', .val ((condVal_cellsEq ho'.cellsEq _).trans hv) (reads_append hfa hfb), by simp [Wc, Wcl]⟩
  case ptrRel => rcases ho with rfl | rfl <;> simp_all
  case cmpNullptr =>
    cases ha with
    | val hv' => exact (pureVal_ptrVal hv' hpa).elim
    | ptr hp' => rw [hpa] at hp'; cases hp'; simp_all [NullVal]
  case pendLift => exact (getElem_pair_pend ha hb ‹_›).elim
  all_goals simp_all [cmpIsInt, cmpFltOf, cmpCplxOf, storeLhs, compoundLhs, vmStride, Ast.Expr.ty]

/-- **A relational pointer comparison records nothing**: the step of `<`,
`>`, `<=` or `>=` of two pointers into one live object (`Red.ptrRel`,
`Mem.SameObj.blk`, C17 6.5.8p5) leaves the memory as it is, where
`red_ptrEqC`'s `==` and `!=` may record an observation. -/
theorem red_ptrRelC_mem {X : Ctx} {m : Mem} {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {ka kb : RExpr} (ho : ¬ (o = .eq ∨ o = .ne))
    (hs : (condVal X m (.mk (.cmp o .pointer a b fe) ty cat loc)).isSome)
    (ha : PE X m a ka) (hb : PE X m b kb) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.cmp o .pointer a b fe) ty [ka, kb]) m r' m') : m' = m := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hs
  obtain ⟨bk, o₁, o₂, s₁, s₂, hpa, hpb, -, ⟨ho', -⟩ | ⟨-, -, rfl⟩⟩ := condVal_ptrCmp_inv hv
  · exact absurd ho' ho
  cases hr
  case ptrRel hso =>
    obtain ⟨hpa', -⟩ := ha.ptr_inv
    obtain ⟨hpb', -⟩ := hb.ptr_inv
    rw [hpa] at hpa'; cases hpa'
    rw [hpb] at hpb'; cases hpb'
    simp only [Mem.norm] at hso
    cases hso
    rfl
  case ptrEq => simp_all
  case cmpNullptr =>
    cases ha with
    | val hv' => exact (pureVal_ptrVal hv' hpa).elim
    | ptr hp' => rw [hpa] at hp'
  case pendLift => exact (getElem_pair_pend ha hb ‹_›).elim
  all_goals simp_all [cmpIsInt, cmpFltOf, storeLhs, compoundLhs, vmStride, Ast.Expr.ty]

theorem red_logNotC {X : Ctx} {m : Mem} {a : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {ka : RExpr}
    (hs : (condVal X m (.mk (.logNot a) ty cat loc)).isSome) (hk : CE X m a ka) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.logNot a) ty [ka]) m r' m') :
    Observed m m' ∧ CE X m' (.mk (.logNot a) ty cat loc) r' ∧ Wc r' < Wc (.op (.logNot a) ty [ka]) := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hs
  obtain ⟨x, hx, rfl⟩ := condVal_logNot_inv hv
  cases hr
  case logNot ht =>
    obtain ⟨hf, ht'⟩ := hk.val_truth hx
    rw [ht'] at ht; cases ht
    refine ⟨.refl _, .val (by rw [hv]; by_cases h0 : x = 0 <;> simp [h0]) hf, by simp [Wc]⟩
  case pendLift => exact (hk.not_pend' ‹_›).elim
  all_goals simp_all [storeLhs, Ast.Expr.ty]

theorem red_logAndC {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {ka : RExpr}
    (hs : (condVal X m (.mk (.logAnd a b) ty cat loc)).isSome) (hk : CE X m a ka) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.logAnd a b) ty [ka]) m r' m') :
    Observed m m' ∧ CE X m' (.mk (.logAnd a b) ty cat loc) r' ∧ Wc r' < Wc (.op (.logAnd a b) ty [ka]) := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hs
  obtain ⟨x, hx, h0, h1⟩ := condVal_logAnd_inv hv
  cases hr
  case logAndL ht =>
    obtain ⟨hf, ht'⟩ := hk.val_truth hx
    rw [ht'] at ht; cases ht
    by_cases hx0 : x = 0
    · subst hx0
      exact ⟨.refl _, .val (by rw [hv, h0 rfl]) (reads_settle hf), by simp [Wc, Wcl]⟩
    · obtain ⟨y, hy, -⟩ := h1 hx0
      simp only [hx0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      exact ⟨.refl _, .andR hs hx hx0 (reads_settle hf) (CE.src_op hy), by simp [Wc, Wcl]⟩
  all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]

theorem red_logOrC {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {ka : RExpr}
    (hs : (condVal X m (.mk (.logOr a b) ty cat loc)).isSome) (hk : CE X m a ka) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.logOr a b) ty [ka]) m r' m') :
    Observed m m' ∧ CE X m' (.mk (.logOr a b) ty cat loc) r' ∧ Wc r' < Wc (.op (.logOr a b) ty [ka]) := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hs
  obtain ⟨x, hx, h0, h1⟩ := condVal_logOr_inv hv
  cases hr
  case logOrL ht =>
    obtain ⟨hf, ht'⟩ := hk.val_truth hx
    rw [ht'] at ht; cases ht
    by_cases hx0 : x = 0
    · subst hx0
      obtain ⟨y, hy, -⟩ := h1 rfl
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨.refl _, .orR hs hx (reads_settle hf) (CE.src_op hy), by simp [Wc, Wcl]⟩
    · simp only [hx0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      exact ⟨.refl _, .val (by rw [hv, h0 hx0]) (reads_settle hf), by simp [Wc, Wcl]⟩
  all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]

theorem red_andRC {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {fp : Footprint} {kb : RExpr} {x : Int} (hs : (condVal X m (.mk (.logAnd a b) ty cat loc)).isSome)
    (hx : opVal X m a = some x) (hx0 : x ≠ 0) (hf : Reads fp) (hk : CE X m b kb) {r' : RExpr} {m' : Mem}
    (hr : Red X (.seqd (.logAnd a b) ty fp kb) m r' m') :
    Observed m m' ∧ CE X m' (.mk (.logAnd a b) ty cat loc) r' ∧ Wc r' < Wc (.seqd (.logAnd a b) ty fp kb) := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hs
  obtain ⟨x', hx', -, h1⟩ := condVal_logAnd_inv hv
  rw [hx] at hx'; cases hx'
  obtain ⟨y, hy, rfl⟩ := h1 hx0
  cases hr
  case logR ht =>
    obtain ⟨hf', ht'⟩ := hk.val_truth hy
    rw [ht'] at ht; cases ht
    refine ⟨.refl _, .val (by rw [hv]; by_cases h0 : y = 0 <;> simp [h0]) (reads_append hf hf'), by simp [Wc]⟩
  case pendLiftSeqd => exact hk.not_pend.elim
  all_goals simp_all

theorem red_orRC {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {fp : Footprint} {kb : RExpr} (hs : (condVal X m (.mk (.logOr a b) ty cat loc)).isSome)
    (hx : opVal X m a = some 0) (hf : Reads fp) (hk : CE X m b kb) {r' : RExpr} {m' : Mem}
    (hr : Red X (.seqd (.logOr a b) ty fp kb) m r' m') :
    Observed m m' ∧ CE X m' (.mk (.logOr a b) ty cat loc) r' ∧ Wc r' < Wc (.seqd (.logOr a b) ty fp kb) := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hs
  obtain ⟨x', hx', -, h1⟩ := condVal_logOr_inv hv
  rw [hx] at hx'; cases hx'
  obtain ⟨y, hy, rfl⟩ := h1 rfl
  cases hr
  case logR ht =>
    obtain ⟨hf', ht'⟩ := hk.val_truth hy
    rw [ht'] at ht; cases ht
    refine ⟨.refl _, .val (by rw [hv]; by_cases h0 : y = 0 <;> simp [h0]) (reads_append hf hf'), by simp [Wc]⟩
  case pendLiftSeqd => exact hk.not_pend.elim
  all_goals simp_all

/-- **The steps of a partly evaluated condition**: each ends in an
observed memory, keeps the invariant and decreases the work. -/
theorem red_CE {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : CE X m e r) {r' : RExpr} {m' : Mem}
    (hr : Red X r m r' m') : Observed m m' ∧ CE X m' e r' ∧ Wc r' < Wc r := by
  cases h with
  | pure hv hpe =>
    obtain ⟨rfl, hx, hw⟩ := red_PE hpe hr
    exact ⟨.refl _, .pure hv hx, by rw [hx.wc, hpe.wc]; exact hw⟩
  | ptr ho hv hpe =>
    obtain ⟨rfl, hx, hw⟩ := red_PE hpe hr
    exact ⟨.refl _, .ptr ho hv hx, by rw [hx.wc, hpe.wc]; exact hw⟩
  | src hs => exact red_srcC hs hr
  | val => cases hr
  | ptrEq hs ha hb => exact red_ptrEqC hs ha hb hr
  | logNot hs hk => exact red_logNotC hs hk hr
  | logAnd hs hk => exact red_logAndC hs hk hr
  | logOr hs hk => exact red_logOrC hs hk hr
  | andR hs hx hx0 hf hk => exact red_andRC hs hx hx0 hf hk hr
  | orR hs hx hf hk => exact red_orRC hs hx hf hk hr

/-- A step at a position of a partly evaluated condition. -/
theorem plug_red_CE {X : Ctx} {m m' : Mem} {e : Ast.Expr} {r r₀ x r' : RExpr} (h : CE X m e r)
    (hp : Plug r r₀ x r') (hr : Red X r₀ m x m') : Observed m m' ∧ CE X m' e r' ∧ Wc r' < Wc r := by
  obtain ⟨e₀, ⟨he₀, back⟩ | ⟨he₀, back⟩⟩ := plug_CE hp h
  · obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hr
    exact ⟨.refl _, back hx, plug_Wc hp (by rw [hx.wc, he₀.wc]; exact hw)⟩
  · obtain ⟨ho, hx, hw⟩ := red_CE he₀ hr
    exact ⟨ho, back _ ho hx, plug_Wc hp hw⟩

/-! ### Progress -/

/-- **A redex of the slice in a partly evaluated condition has a step**,
also in a memory with the same cells. -/
theorem progress_CE {X : Ctx} {m₁ m : Mem} (hce : CellsLE m₁ m) {e : Ast.Expr} {r : RExpr} (h : CE X m e r)
    (hs : RedInSlice X.L.target (X.L.enums X.act.unit) r) : ∃ r' m', Red X r m₁ r' m' := by
  cases h with
  | pure _ hp => exact progress_slice hce hp hs
  | src => simp [RedInSlice] at hs
  | val => simp [RedInSlice] at hs
  | @ptrEq o _ _ _ _ _ _ _ _ hv ha hb =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨bk, o₁, o₂, s₁, s₂, hpa, hpb, hal, ⟨ho, -⟩ | ⟨ho, hlo, -⟩⟩ := condVal_ptrCmp_inv hv
    all_goals
      obtain ⟨pa, fa, hpa', hfa, rfl⟩ := ha.done_ptr (hs.1 _ (by simp)) (by simp [hpa])
      obtain ⟨pb, fb, hpb', hfb, rfl⟩ := hb.done_ptr (hs.1 _ (by simp)) (by simp [hpb])
      rw [hpa] at hpa'; cases hpa'
      rw [hpb] at hpb'; cases hpb'
    · have hal₁ : m₁.isAlive bk := aliveB_iff.mp (by rw [aliveB_cellsLE hce]; exact aliveB_iff.mpr hal)
      exact ⟨_, _, .ptrEq ho (noConflict_reads (by simp [hfa, hfb])) (Mem.PtrEq.sameBlock hal₁)⟩
    · have hlo₁ : m₁.isLiveObject bk := liveObjB_iff.mp (by rw [liveObjB_liveLE hce.liveLE]; exact liveObjB_iff.mpr hlo)
      have ho' : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge := by cases o <;> simp_all
      exact ⟨_, _, .ptrRel ho' (noConflict_reads (by simp [hfa, hfb])) (Mem.SameObj.blk hlo₁)⟩
  | ptr _ _ hp => exact progress_slice hce hp hs
  | logNot hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨x, hx, -⟩ := condVal_logNot_inv hv
    obtain ⟨w, fp, rfl, -, ht⟩ := (hk.cellsLE hce).done_truth (hs.1 _ (by simp)) (opVal_cellsLE hce hx)
    exact ⟨_, _, .logNot ht⟩
  | logAnd hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨x, hx, -⟩ := condVal_logAnd_inv hv
    obtain ⟨w, fp, rfl, -, ht⟩ := (hk.cellsLE hce).done_truth (hs.1 _ (by simp)) (opVal_cellsLE hce hx)
    exact ⟨_, _, .logAndL ht⟩
  | logOr hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨x, hx, -⟩ := condVal_logOr_inv hv
    obtain ⟨w, fp, rfl, -, ht⟩ := (hk.cellsLE hce).done_truth (hs.1 _ (by simp)) (opVal_cellsLE hce hx)
    exact ⟨_, _, .logOrL ht⟩
  | andR hv hx hx0 _ hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨x', hx', -, h1⟩ := condVal_logAnd_inv hv
    rw [hx] at hx'; cases hx'
    obtain ⟨y, hy, -⟩ := h1 hx0
    obtain ⟨w, fp, rfl, -, ht⟩ := (hk.cellsLE hce).done_truth hs (opVal_cellsLE hce hy)
    exact ⟨_, _, .logR (.inl ⟨_, _, rfl⟩) ht⟩
  | orR hv hx _ hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨x', hx', -, h1⟩ := condVal_logOr_inv hv
    rw [hx] at hx'; cases hx'
    obtain ⟨y, hy, -⟩ := h1 rfl
    obtain ⟨w, fp, rfl, -, ht⟩ := (hk.cellsLE hce).done_truth hs (opVal_cellsLE hce hy)
    exact ⟨_, _, .logR (.inr ⟨_, _, rfl⟩) ht⟩

/-- **A partly evaluated condition that is not done has a redex with a
step.** -/
theorem exists_red_CE {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : CE X m e r) (hd : r.done = none) :
    ∃ r₀ x r' m', Plug r r₀ x r' ∧ Red X r₀ m x m' := by
  induction h with
  | pure _ hp =>
    obtain ⟨r₀, x, r', hpl, -, hr⟩ := exists_red hp hd
    exact ⟨r₀, x, r', m, hpl, hr⟩
  | ptr _ _ hp =>
    obtain ⟨r₀, x, r', hpl, -, hr⟩ := exists_red hp hd
    exact ⟨r₀, x, r', m, hpl, hr⟩
  | @src e hs =>
    by_cases hp : (pureVal X m e).isSome
    · obtain ⟨r', hr⟩ := src_red (.inl hp)
      exact ⟨_, _, _, _, .here, hr⟩
    obtain ⟨v, hv⟩ := isSome_iff.mp hs
    rcases condVal_cases hv with hv' | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, rfl⟩
    · simp [hv'] at hp
    all_goals exact ⟨_, _, _, _, .here, .unfold rfl⟩
  | val => simp [RExpr.done] at hd
  | @ptrEq o a b fe ty cat loc ka kb hv ha hb =>
    cases hda : ka.done with
    | none =>
      obtain ⟨r₀, x, r', hpl, -, hr⟩ := exists_red ha hda
      exact ⟨r₀, x, _, _, .kid (i := 0) rfl hpl, hr⟩
    | some fa =>
      cases hdb : kb.done with
      | none =>
        obtain ⟨r₀, x, r', hpl, -, hr⟩ := exists_red hb hdb
        exact ⟨r₀, x, _, _, .kid (i := 1) rfl hpl, hr⟩
      | some fb =>
        obtain ⟨r', m', hr⟩ := progress_CE (cellsLE_refl m) (.ptrEq hv ha hb)
          ⟨by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp [hda, hdb], .inr (.inl rfl)⟩
        exact ⟨_, _, _, _, .here, hr⟩
  | @logNot a ty cat loc ka hv hk ih =>
    cases hdk : ka.done with
    | none =>
      obtain ⟨r₀, x, r', m', hpl, hr⟩ := ih hdk
      exact ⟨r₀, x, _, _, .kid (i := 0) rfl hpl, hr⟩
    | some fp =>
      obtain ⟨r', m', hr⟩ := progress_CE (cellsLE_refl m) (.logNot hv hk)
        ⟨by intro k hk; simp at hk; subst hk; simp [hdk], by simp [NodeInSlice]⟩
      exact ⟨_, _, _, _, .here, hr⟩
  | @logAnd a b ty cat loc ka hv hk ih =>
    cases hdk : ka.done with
    | none =>
      obtain ⟨r₀, x, r', m', hpl, hr⟩ := ih hdk
      exact ⟨r₀, x, _, _, .kid (i := 0) rfl hpl, hr⟩
    | some fp =>
      obtain ⟨r', m', hr⟩ := progress_CE (cellsLE_refl m) (.logAnd hv hk)
        ⟨by intro k hk; simp at hk; subst hk; simp [hdk], by simp [NodeInSlice]⟩
      exact ⟨_, _, _, _, .here, hr⟩
  | @logOr a b ty cat loc ka hv hk ih =>
    cases hdk : ka.done with
    | none =>
      obtain ⟨r₀, x, r', m', hpl, hr⟩ := ih hdk
      exact ⟨r₀, x, _, _, .kid (i := 0) rfl hpl, hr⟩
    | some fp =>
      obtain ⟨r', m', hr⟩ := progress_CE (cellsLE_refl m) (.logOr hv hk)
        ⟨by intro k hk; simp at hk; subst hk; simp [hdk], by simp [NodeInSlice]⟩
      exact ⟨_, _, _, _, .here, hr⟩
  | andR hv hx hx0 hf hk ih =>
    cases hdk : RExpr.done _ with
    | none =>
      obtain ⟨r₀, x, r', m', hpl, hr⟩ := ih hdk
      exact ⟨r₀, x, _, _, .seqd hpl, hr⟩
    | some fp =>
      obtain ⟨r', m', hr⟩ := progress_CE (cellsLE_refl m) (.andR hv hx hx0 hf hk) (by simp [RedInSlice, hdk])
      exact ⟨_, _, _, _, .here, hr⟩
  | orR hv hx hf hk ih =>
    cases hdk : RExpr.done _ with
    | none =>
      obtain ⟨r₀, x, r', m', hpl, hr⟩ := ih hdk
      exact ⟨r₀, x, _, _, .seqd hpl, hr⟩
    | some fp =>
      obtain ⟨r', m', hr⟩ := progress_CE (cellsLE_refl m) (.orR hv hx hf hk) (by simp [RedInSlice, hdk])
      exact ⟨_, _, _, _, .here, hr⟩

/-! ### No conflicts, no undefined behaviour -/

theorem CE.reads {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : CE X m e r) : Reads r.touched := by
  induction h with
  | pure _ hp => exact hp.reads
  | ptr _ _ hp => exact hp.reads
  | src => exact reads_nil
  | val _ hf => exact hf
  | ptrEq _ ha hb => simpa [RExpr.touched, touchedList] using reads_append ha.reads hb.reads
  | logNot _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | logAnd _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | logOr _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | andR _ _ _ hf _ ih => simpa [RExpr.touched] using reads_append hf ih
  | orR _ _ hf _ ih => simpa [RExpr.touched] using reads_append hf ih

theorem CE.kids_reads {X : Ctx} {m : Mem} {e : Ast.Expr} {n : ExprNode} {ty : QualType} {kids : List RExpr}
    (h : CE X m e (.op n ty kids)) : ∀ k ∈ kids, Reads k.touched := by
  cases h with
  | pure _ hp => exact hp.kids_reads
  | ptr _ _ hp => exact hp.kids_reads
  | ptrEq _ ha hb =>
    intro k h; simp at h; rcases h with rfl | rfl
    · exact ha.reads
    · exact hb.reads
  | logNot _ hk => intro k h; simp at h; subst h; exact hk.reads
  | logAnd _ hk => intro k h; simp at h; subst h; exact hk.reads
  | logOr _ hk => intro k h; simp at h; subst h; exact hk.reads

theorem CE.not_exprConflict {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : CE X m e r) : ¬ ExprConflict r := by
  rintro ⟨n, ty, kids, r', e', hp, hc⟩
  obtain ⟨i, j, ki, kj, -, hi, hj, hcf⟩ := hc.of_unseq
  obtain ⟨e₀, ⟨he₀, -⟩ | ⟨he₀, -⟩⟩ := plug_CE hp h
  · exact conflict_reads (he₀.kids_reads _ (List.mem_of_getElem? hi)) (he₀.kids_reads _ (List.mem_of_getElem? hj)) hcf
  · exact conflict_reads (he₀.kids_reads _ (List.mem_of_getElem? hi)) (he₀.kids_reads _ (List.mem_of_getElem? hj)) hcf

theorem CE.not_redUB {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : CE X m e r) : ¬ RedUB X r m := by
  have hpr : ∀ m₁, CellsLE m₁ m → RedInSlice X.L.target (X.L.enums X.act.unit) r → ∃ r' m', Red X r m₁ r' m' :=
    fun m₁ hc hs => progress_CE hc h hs
  intro hu
  cases h with
  | pure _ hp => exact hp.not_redUB hu
  | ptr _ _ hp => exact hp.not_redUB hu
  | _ =>
    cases hu
    all_goals first
      | exact ‹¬ ∃ _ _, _› (hpr _ (cellsLE_revealMore ‹_›) ‹_›)
      | (cases ‹BFRedex _ _ _›; done)
      | simp_all [RedReadsPick, readTarget, accessed, NullptrRedex, vaAccessed, compoundLhs]

theorem CE.inert {L : Linked} {a : Act} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : CE ⟨L, a⟩ m e r) :
    Inert L a m r := by
  have hub := h.not_redUB
  have hsl := progress_CE (cellsLE_refl m) h
  cases h with
  | pure _ hp => exact hp.inert
  | ptr _ _ hp => exact hp.inert
  | _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hub, hsl⟩
    all_goals first
      | rfl
      | (intro _ _ _ _ _ _ he; cases he; done)
      | (intro _ _ _ _ _ _ he; cases he; simp [condVal, pureVal] at *; done)
      | (intro _ _ _ _ hv; cases hv; done)
      | (intro _ _ _ _ _ hv; cases hv; done)
      | (intro _ _ _ _ _ _ hv; cases hv; done)
      | (intro _ _ _ _ _ _ _ hv; cases hv; done)
      | (intro _ _ hv; cases hv; done)
      | (intro _ _ _ he; cases he; simp [AggNodeIn]; done)
      | (intro _ _ _ he; cases he; done)
      | simp [VolRedex, AtomicRedex, AtomicNodeIn, VolRMWRedex]

/-- Every redex position of a partly evaluated condition is inert. -/
theorem CE.inert_at {L : Linked} {a : Act} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : CE ⟨L, a⟩ m e r)
    {r₀ x r' : RExpr} (hp : Plug r r₀ x r') : Inert L a m r₀ := by
  obtain ⟨e₀, ⟨he₀, -⟩ | ⟨he₀, -⟩⟩ := plug_CE hp h
  · exact he₀.inert
  · exact he₀.inert

theorem CE.inert_ret {L : Linked} {a : Act} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : CE ⟨L, a⟩ m e r)
    {r₀ x r' : RExpr} (hp : PlugRet r r₀ x r') : Inert L a m r₀ := by
  obtain ⟨e₀, he₀ | he₀⟩ := plugRet_CE hp h
  · exact he₀.inert
  · exact he₀.inert

/-! ### Evaluating a condition -/

/-- **The steps of a partly evaluated condition**: silent, ending in an
observed memory, with a partly evaluated condition of less work. -/
theorem step_CE {L : Linked} {E : EnvSpec} {log : List Event} {e : Ast.Expr} {r : RExpr} {c : ExprCont}
    {k : Cont} {a : Act} {stk : List Frame} {m : Mem} (h : CE ⟨L, a⟩ m e r) (hd : r.done = none)
    (hc : NotAsm c) {l : Option Event} {s : State} (hs : Step L E log (.expr r c k a stk m) l s) :
    l = none ∧ ∃ r' m', s = .expr r' c k a stk m' ∧ Observed m m' ∧ CE ⟨L, a⟩ m' e r' ∧ Wc r' < Wc r := by
  obtain ⟨rfl, r₀, x, r', m', hp, hr, rfl⟩ :=
    step_inert (fun _ _ _ hp => h.inert_at hp) (fun _ _ _ hp => h.inert_ret hp) h.not_exprConflict hd hc hs
  obtain ⟨ho, hx, hw⟩ := plug_red_CE h hp hr
  exact ⟨rfl, r', m', rfl, ho, hx, hw⟩

/-- **A partly evaluated condition has a step.** -/
theorem step_CE_exists {L : Linked} {E : EnvSpec} {log : List Event} {e : Ast.Expr} {r : RExpr} {c : ExprCont}
    {k : Cont} {a : Act} {stk : List Frame} {m : Mem} (h : CE ⟨L, a⟩ m e r) (hd : r.done = none) :
    ∃ s, Step L E log (.expr r c k a stk m) none s := by
  obtain ⟨r₀, x, r', m', hp, hr⟩ := exists_red_CE h hd
  refine ⟨.expr r' c k a stk m', .exprStep (e' := r') h.not_exprConflict ?_ hr⟩
  unfold PlugRed; simp only [(h.inert_at hp).notBuiltin, Bool.false_eq_true, ↓reduceIte]; exact hp

/-- The value a condition evaluates to, in the observed memory it ends
in. -/
def CondOut (L : Linked) (a : Act) (m : Mem) (e : Ast.Expr) (c : ExprCont) (k : Cont) (stk : List Frame)
    (s : State) : Prop :=
  ∃ m' v fp, Observed m m' ∧ condVal ⟨L, a⟩ m e = some v ∧ Reads fp ∧ s = .expr (.val (.int v) fp) c k a stk m'

/-- **A condition evaluates silently to its value** (`condVal`), in an
observed memory. -/
theorem exec_CE {L : Linked} {E : EnvSpec} {log : List Event} {e : Ast.Expr} {c : ExprCont}
    {k : Cont} {a : Act} {stk : List Frame} {m : Mem} (hc : NotAsm c) (hv : (condVal ⟨L, a⟩ m e).isSome) :
    ∀ r m', Observed m m' → CE ⟨L, a⟩ m' e r → Exec L E log (CondOut L a m e c k stk) (.expr r c k a stk m') := by
  intro r
  induction hw : Wc r using Nat.strongRecOn generalizing r with
  | ind n ih =>
    intro m' ho h
    cases hd : r.done with
    | some fp =>
      obtain ⟨v, fp', hv', hf, rfl⟩ := h.done_val (by simp [hd]) (by rw [ho.condVal_eq]; exact hv)
      exact .done ⟨m', v, fp', ho, by rw [← condVal_cellsEq ho.cellsEq]; exact hv', hf, rfl⟩
    | none =>
      refine .step (step_CE_exists h hd) (fun l s hs => (step_CE h hd hc hs).1) ?_
      intro s hs
      obtain ⟨-, r', m'', rfl, ho', h', hw'⟩ := step_CE h hd hc hs
      exact ih _ (hw ▸ hw') r' rfl m'' (ho.trans ho') h'

/-- From the source condition. -/
theorem exec_cond {L : Linked} {E : EnvSpec} {log : List Event} {e : Ast.Expr} {c : ExprCont}
    {k : Cont} {a : Act} {stk : List Frame} {m : Mem} (hc : NotAsm c) (hv : (condVal ⟨L, a⟩ m e).isSome) :
    Exec L E log (CondOut L a m e c k stk) (.expr (.src e) c k a stk m) :=
  exec_CE hc hv _ m (.refl m) (.src hv)

/-! ### Statement rules -/

section Rules

variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop}

/-- **A `while` loop's test** of a condition, split on its value; the
loop goes on in an observed memory. -/
theorem exec_whileC {c : Ast.Expr} {body k a stk m} {x : Int} (hv : condVal ⟨L, a⟩ m c = some x)
    (ht : ∀ m', Observed m m' → x ≠ 0 → Exec L E log Q (.stmt body (.loopWhile c body k) a stk m'))
    (hf : ∀ m', Observed m m' → x = 0 → Exec L E log Q (.stmt .null k a stk m')) :
    Exec L E log Q (.stmt (.while c body) k a stk m) := by
  refine only_whileS.exec <| (exec_cond notAsm_whileCond (by simp [hv])).bind ?_
  rintro _ ⟨m', v, fp, ho, hv', -, rfl⟩
  rw [hv] at hv'; cases hv'
  refine only_whileV.exec ?_
  by_cases hx : x = 0
  · simpa [hx] using hf m' ho hx
  · simpa [hx] using ht m' ho hx

/-- **An `if` statement** on a condition, split on its value. -/
theorem exec_iteC {c : Ast.Expr} {t e : Stmt} {k a stk m} {x : Int} (hv : condVal ⟨L, a⟩ m c = some x)
    (ht : ∀ m', Observed m m' → x ≠ 0 → Exec L E log Q (.stmt t k a stk m'))
    (hf : ∀ m', Observed m m' → x = 0 → Exec L E log Q (.stmt e k a stk m')) :
    Exec L E log Q (.stmt (.ite c t e) k a stk m) := by
  refine Exec.det .iteS (by intro l s hs; cases hs <;> simp_all) ?_
  refine (exec_cond notAsm_ite (by simp [hv])).bind ?_
  rintro _ ⟨m', v, fp, ho, hv', -, rfl⟩
  rw [hv] at hv'; cases hv'
  refine only_iteV.exec ?_
  by_cases hx : x = 0
  · simpa [hx] using hf m' ho hx
  · simpa [hx] using ht m' ho hx

/-- **A `for` loop's test** of a condition, split on its value. -/
theorem exec_forC {c : Ast.Expr} {st : Option Ast.Expr} {body : Stmt} {i : ForInit} {k a stk m} {x : Int}
    (hv : condVal ⟨L, a⟩ m c = some x)
    (ht : ∀ m', Observed m m' → x ≠ 0 → Exec L E log Q (.stmt body (.loopFor (some c) st body i k) a stk m'))
    (hf : ∀ m', Observed m m' → x = 0 → Exec L E log Q (.stmt .null k a stk m')) :
    Exec L E log Q (.stmt (.for (some c) st body i) k a stk m) := by
  refine only_forS.exec <| (exec_cond notAsm_forCond (by simp [hv])).bind ?_
  rintro _ ⟨m', v, fp, ho, hv', -, rfl⟩
  rw [hv] at hv'; cases hv'
  refine only_forV.exec ?_
  by_cases hx : x = 0
  · simpa [hx] using hf m' ho hx
  · simpa [hx] using ht m' ho hx

/-- **`return e`** of a condition. -/
theorem exec_retC {e : Ast.Expr} {k a stk m} {x : Int} (hv : condVal ⟨L, a⟩ m e = some x)
    (h : ∀ m', Observed m m' → Exec L E log Q (.ret (.int x) k a stk m')) :
    Exec L E log Q (.stmt (.ret (some e)) k a stk m) := by
  refine only_retSome.exec <| (exec_cond notAsm_ret (by simp [hv])).bind ?_
  rintro _ ⟨m', v, fp, ho, hv', -, rfl⟩
  rw [hv] at hv'; cases hv'
  exact only_retV.exec (h m' ho)

/-! The forms `c_exec` applies, with the value written `cvalOf`. -/

/-- `condVal` as `c_exec` writes it. -/
abbrev cvalOf (L : Linked) (a : Act) (m : Mem) (e : Ast.Expr) : Int := (condVal ⟨L, a⟩ m e).getD 0

theorem condVal_cvalOf {L : Linked} {a : Act} {m : Mem} {e : Ast.Expr} (h : (condVal ⟨L, a⟩ m e).isSome) :
    condVal ⟨L, a⟩ m e = some (cvalOf L a m e) := by
  obtain ⟨v, hv⟩ := isSome_iff.mp h; simp [cvalOf, hv]

theorem cvalOf_eq {L : Linked} {a : Act} {m : Mem} {e : Ast.Expr} {v : Int} (h : condVal ⟨L, a⟩ m e = some v) :
    cvalOf L a m e = v := by simp [cvalOf, h]

theorem cvalOf_eq_valOf {L : Linked} {a : Act} {m : Mem} {e : Ast.Expr} (h : condPure e = true) :
    cvalOf L a m e = valOf L a m e := by
  simp [cvalOf, valOf, condVal_eq_pureVal h]

theorem valOf_eq_zero_of_condPure {L : Linked} {a : Act} {m : Mem} {e : Ast.Expr} (h : condPure e = false) :
    valOf L a m e = 0 := by
  simp [valOf, pureVal_eq_none_of_condPure h]

theorem Observed.cvalOf_eq {m m' : Mem} (h : Observed m m') (L : Linked) (a : Act) (e : Ast.Expr) :
    cvalOf L a m' e = cvalOf L a m e := by
  simp [cvalOf, h.condVal_eq]

theorem Observed.valOf_eq {m m' : Mem} (h : Observed m m') (L : Linked) (a : Act) (e : Ast.Expr) :
    valOf L a m' e = valOf L a m e := by
  simp [valOf, h.pureVal_eq]

theorem exec_whileC_auto {c : Ast.Expr} {body k a stk m} (hv : (condVal ⟨L, a⟩ m c).isSome)
    (ht : ∀ m', Observed m m' → cvalOf L a m c ≠ 0 → Exec L E log Q (.stmt body (.loopWhile c body k) a stk m'))
    (hf : ∀ m', Observed m m' → cvalOf L a m c = 0 → Exec L E log Q (.stmt .null k a stk m')) :
    Exec L E log Q (.stmt (.while c body) k a stk m) :=
  exec_whileC (condVal_cvalOf hv) ht hf

theorem exec_iteC_auto {c : Ast.Expr} {t e : Stmt} {k a stk m} (hv : (condVal ⟨L, a⟩ m c).isSome)
    (ht : ∀ m', Observed m m' → cvalOf L a m c ≠ 0 → Exec L E log Q (.stmt t k a stk m'))
    (hf : ∀ m', Observed m m' → cvalOf L a m c = 0 → Exec L E log Q (.stmt e k a stk m')) :
    Exec L E log Q (.stmt (.ite c t e) k a stk m) :=
  exec_iteC (condVal_cvalOf hv) ht hf

theorem exec_forC_auto {c : Ast.Expr} {st : Option Ast.Expr} {body : Stmt} {i : ForInit} {k a stk m}
    (hv : (condVal ⟨L, a⟩ m c).isSome)
    (ht : ∀ m', Observed m m' → cvalOf L a m c ≠ 0 →
      Exec L E log Q (.stmt body (.loopFor (some c) st body i k) a stk m'))
    (hf : ∀ m', Observed m m' → cvalOf L a m c = 0 → Exec L E log Q (.stmt .null k a stk m')) :
    Exec L E log Q (.stmt (.for (some c) st body i) k a stk m) :=
  exec_forC (condVal_cvalOf hv) ht hf

theorem exec_retC_auto {e : Ast.Expr} {k a stk m} (hv : (condVal ⟨L, a⟩ m e).isSome)
    (h : ∀ m', Observed m m' → Exec L E log Q (.ret (.int (cvalOf L a m e)) k a stk m')) :
    Exec L E log Q (.stmt (.ret (some e)) k a stk m) :=
  exec_retC (condVal_cvalOf hv) h

end Rules

end VerifiedCC.Logic
