/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# Evaluation contexts of the C semantics

Lemmas about `C.Plug` and `C.Step` for the lowering's simulation
(`Lower.correct`): evaluation contexts (`IsCtx`, functions `K` such that
`K x` has `x` at an evaluable position), their composition, the contexts
of a node's operands, and the lifting of redex steps, of sequences of
them, and of undefined redexes through a context into steps of the
state.

Owner: lane A (`Lower.correct`). Shared with lane A2 (`C.progress`) by
convention: lane A3's files here are prefixed `Sim`.
-/

namespace VerifiedCC.Proof.CStep

open VerifiedCC.C VerifiedCC.Sem CFrontend CFrontend.Ast

/-! ### `Plug` -/

/-- Plugging is transitive: a position inside the subexpression at a
position. -/
theorem Plug.trans {e x y e' r r' : RExpr} (h₁ : Plug e x y e') (h₂ : Plug x r r' y) : Plug e r r' e' := by
  induction h₁ with
  | here => exact h₂
  | kid hk _ ih => exact .kid hk (ih h₂)
  | seqd _ ih => exact .seqd (ih h₂)

/-! ### Contexts -/

/-- `K` is an evaluation context: `K x` has `x` at an evaluable position,
and replacing it gives `K y`. -/
def IsCtx (K : RExpr → RExpr) : Prop := ∀ x y, Plug (K x) x y (K y)

theorem IsCtx.id : IsCtx (fun x => x) := fun _ _ => .here

theorem IsCtx.comp {K K' : RExpr → RExpr} (h : IsCtx K) (h' : IsCtx K') : IsCtx (fun x => K (K' x)) :=
  fun x y => Plug.trans (h (K' x) (K' y)) (h' x y)

/-- The `i`-th operand of a node. -/
theorem IsCtx.kid (n : ExprNode) (ty : QualType) {kids : List RExpr} {i : Nat} (hi : i < kids.length) :
    IsCtx (fun x => .op n ty (kids.set i x)) := by
  intro x y
  have h := Plug.kid (n := n) (ty := ty) (kids := kids.set i x) (i := i) (k := x) (r := x) (r' := y) (k' := y)
    (by simp [hi]) .here
  simpa [List.set_set] using h

/-- The operand being evaluated by a sequenced operator. -/
theorem IsCtx.seqd (n : ExprNode) (ty : QualType) (fp : Footprint) : IsCtx (fun x => .seqd n ty fp x) :=
  fun _ _ => .seqd .here

/-! ### Redex steps in a context -/

section Steps

variable {L : Linked} {E : EnvSpec}

/-- One redex step somewhere in `x`, in activation `a`. -/
def RStep (L : Linked) (a : Act) (x : RExpr) (m : Mem) (x' : RExpr) (m' : Mem) : Prop :=
  ∃ r r', Plug x r r' x' ∧ Red ⟨L, a⟩ r m r' m'

/-- Redex steps, in sequence. -/
inductive RStar (L : Linked) (a : Act) : RExpr → Mem → RExpr → Mem → Prop
  | refl {x m} : RStar L a x m x m
  | step {x m x₁ m₁ x₂ m₂} : RStep L a x m x₁ m₁ → RStar L a x₁ m₁ x₂ m₂ → RStar L a x m x₂ m₂

theorem RStep.red {a : Act} {r r' : RExpr} {m m' : Mem} (h : Red ⟨L, a⟩ r m r' m') : RStep L a r m r' m' :=
  ⟨r, r', .here, h⟩

theorem RStep.ctx {a : Act} {K : RExpr → RExpr} (hK : IsCtx K) {x x' : RExpr} {m m' : Mem}
    (h : RStep L a x m x' m') : RStep L a (K x) m (K x') m' := by
  obtain ⟨r, r', hp, hr⟩ := h
  exact ⟨r, r', Plug.trans (hK x x') hp, hr⟩

theorem RStar.single {a : Act} {x x' : RExpr} {m m' : Mem} (h : RStep L a x m x' m') : RStar L a x m x' m' :=
  .step h .refl

theorem RStar.trans {a : Act} {x x₁ x₂ : RExpr} {m m₁ m₂ : Mem} (h₁ : RStar L a x m x₁ m₁)
    (h₂ : RStar L a x₁ m₁ x₂ m₂) : RStar L a x m x₂ m₂ := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact .step h (ih h₂)

theorem RStar.ctx {a : Act} {K : RExpr → RExpr} (hK : IsCtx K) {x x' : RExpr} {m m' : Mem}
    (h : RStar L a x m x' m') : RStar L a (K x) m (K x') m' := by
  induction h with
  | refl => exact .refl
  | step h _ ih => exact .step (h.ctx hK) ih

/-- An expression state with conflicting accesses goes wrong
(`Step.exprConflictUB`). -/
theorem silentBad_of_conflict {a : Act} {x : RExpr} {m : Mem} {c : ExprCont} {k : Cont} {stk : List Frame}
    {log : List Event} (h : ExprConflict x) : SilentBad (openLTS L E) (.expr x c k a stk m, log) := by
  obtain ⟨n, ty, kids, r', e', hp, hk⟩ := h
  exact ⟨(.wrong, log), Star.single (l := none) ⟨Step.exprConflictUB hp hk, by simp⟩, .inl trivial⟩

/-- A silent step before a state that silently goes bad. -/
theorem silentBad_prepend {s s' : State × List Event} (h : (openLTS L E).step s none s')
    (hb : SilentBad (openLTS L E) s') : SilentBad (openLTS L E) s := by
  obtain ⟨v, hv, hu⟩ := hb
  exact ⟨v, Star.step h hv, hu⟩

/-- Redex steps are silent steps of an expression state, unless a state
on the way has conflicting accesses, from which the state goes wrong
(`Step.exprStep` needs `¬ ExprConflict`). -/
theorem RStar.star {a : Act} {x x' : RExpr} {m m' : Mem} {c : ExprCont} {k : Cont} {stk : List Frame}
    {log : List Event} (h : RStar L a x m x' m') :
    Star (openLTS L E) (.expr x c k a stk m, log) [] (.expr x' c k a stk m', log) ∨
      SilentBad (openLTS L E) (.expr x c k a stk m, log) := by
  induction h with
  | refl => exact .inl (.refl _)
  | @step x m x₁ m₁ x₂ m₂ h _ ih =>
    by_cases hc : ExprConflict x
    · exact .inr (silentBad_of_conflict hc)
    obtain ⟨r, r', hp, hr⟩ := h
    have hs : (openLTS L E).step (.expr x c k a stk m, log) none (.expr x₁ c k a stk m₁, log) :=
      ⟨Step.exprStep hc hp hr, by simp⟩
    rcases ih with ih | ih
    · exact .inl (Star.step (l := none) hs ih)
    · exact .inr (silentBad_prepend hs ih)

theorem RStep.plus {a : Act} {x x' : RExpr} {m m' : Mem} {c : ExprCont} {k : Cont} {stk : List Frame}
    {log : List Event} (h : RStep L a x m x' m') :
    Plus (openLTS L E) (.expr x c k a stk m, log) [] (.expr x' c k a stk m', log) ∨
      SilentBad (openLTS L E) (.expr x c k a stk m, log) := by
  by_cases hc : ExprConflict x
  · exact .inr (silentBad_of_conflict hc)
  obtain ⟨r, r', hp, hr⟩ := h
  exact .inl (Plus.step (l := none) ⟨Step.exprStep hc hp hr, by simp⟩ (.refl _))

/-- A silent execution before a state that silently goes bad. -/
theorem silentBad_of_star {s s' : State × List Event} (h : Star (openLTS L E) s [] s')
    (hb : SilentBad (openLTS L E) s') : SilentBad (openLTS L E) s := by
  obtain ⟨v, hv, hu⟩ := hb
  exact ⟨v, h.trans hv, hu⟩

/-- A sequence of redex steps followed by one more is `Plus`, unless a
state on the way has conflicting accesses. -/
theorem RStar.plus_of_step {a : Act} {x x₁ x' : RExpr} {m m₁ m' : Mem} {c : ExprCont} {k : Cont}
    {stk : List Frame} {log : List Event} (h : RStar L a x m x₁ m₁) (h' : RStep L a x₁ m₁ x' m') :
    Plus (openLTS L E) (.expr x c k a stk m, log) [] (.expr x' c k a stk m', log) ∨
      SilentBad (openLTS L E) (.expr x c k a stk m, log) := by
  rcases h.star (E := E) (c := c) (k := k) (stk := stk) (log := log) with h | h
  · rcases h'.plus (E := E) (c := c) (k := k) (stk := stk) (log := log) with h' | h'
    · exact .inl (by simpa using Star.trans_plus h h')
    · exact .inr (silentBad_of_star h h')
  · exact .inr h

/-- `__builtin_trap()` reached by redex steps at an evaluable position:
C traps (`Step.trap`), unless a state on the way, or the one with the
trap, has conflicting accesses. -/
theorem RStar.trap {a : Act} {x : RExpr} {K : RExpr → RExpr} (hK : IsCtx K) {ty : QualType} {nm : String} {fe : Bool} {m m₁ : Mem}
    {c : ExprCont} {k : Cont} {stk : List Frame} {log : List Event}
    (h : RStar L a x m (K (.op (.builtin .trap ⟨[]⟩ nm fe) ty [])) m₁) :
    Plus (openLTS L E) (.expr x c k a stk m, log) [] (.trapped, log) ∨
      SilentBad (openLTS L E) (.expr x c k a stk m, log) := by
  rcases h.star (E := E) (c := c) (k := k) (stk := stk) (log := log) with h | h
  · by_cases hc : ExprConflict (K (.op (.builtin .trap ⟨[]⟩ nm fe) ty []))
    · exact .inr (silentBad_of_star h (silentBad_of_conflict hc))
    · have hs : (openLTS L E).step (.expr (K (.op (.builtin .trap ⟨[]⟩ nm fe) ty [])) c k a stk m₁, log) none
          (.trapped, log) := ⟨Step.trap hc (hK _ (.op (.builtin .trap ⟨[]⟩ nm fe) ty [])), by simp⟩
      exact .inl (by simpa using Star.trans_plus h (Plus.step hs (.refl _)))
  · exact .inr h

/-- An undefined redex of the slice at an evaluable position: the state
goes wrong. -/
theorem wrong_of_redWrong {a : Act} {K : RExpr → RExpr} (hK : IsCtx K) {r : RExpr} {m : Mem} {c : ExprCont}
    {k : Cont} {stk : List Frame} {log : List Event} (hs : RedInSlice L.target r)
    (hn : ¬ ∃ r' m', Red ⟨L, a⟩ r m r' m') : Step L E log (.expr (K r) c k a stk m) none .wrong :=
  Step.exprUB (r' := r) (hK r r) hs hn

/-- A redex that may be undefined (`RedWrong`) at an evaluable position:
the state goes wrong. -/
theorem wrong_of_redWrong' {a : Act} {K : RExpr → RExpr} (hK : IsCtx K) {r : RExpr} {m : Mem} {c : ExprCont}
    {k : Cont} {stk : List Frame} {log : List Event} (h : RedWrong ⟨L, a⟩ r m) :
    Step L E log (.expr (K r) c k a stk m) none .wrong := by
  rcases h with ⟨hs, hn⟩ | hu
  · exact wrong_of_redWrong hK hs hn
  · exact Step.exprUBSome (r' := r) (hK r r) hu

/-- The source silently reaches undefined behaviour after redex steps and
an undefined redex. -/
theorem silentBad_of_rstar {a : Act} {K : RExpr → RExpr} (hK : IsCtx K) {x : RExpr} {r : RExpr} {m m₁ : Mem}
    {c : ExprCont} {k : Cont} {stk : List Frame} {log : List Event} (h : RStar L a x m (K r) m₁)
    (hs : RedInSlice L.target r) (hn : ¬ ∃ r' m', Red ⟨L, a⟩ r m₁ r' m') :
    SilentBad (openLTS L E) (.expr x c k a stk m, log) := by
  rcases h.star (E := E) (c := c) (k := k) (stk := stk) (log := log) with h | h
  · exact ⟨(.wrong, log), h.trans (Star.single (l := none) ⟨wrong_of_redWrong hK hs hn, by simp⟩), .inl trivial⟩
  · exact h

/-- The source silently reaches undefined behaviour after redex steps and
a redex that may be undefined. -/
theorem silentBad_of_redWrong {a : Act} {K : RExpr → RExpr} (hK : IsCtx K) {x : RExpr} {r : RExpr} {m m₁ : Mem}
    {c : ExprCont} {k : Cont} {stk : List Frame} {log : List Event} (h : RStar L a x m (K r) m₁)
    (hw : RedWrong ⟨L, a⟩ r m₁) : SilentBad (openLTS L E) (.expr x c k a stk m, log) := by
  rcases h.star (E := E) (c := c) (k := k) (stk := stk) (log := log) with h | h
  · exact ⟨(.wrong, log), h.trans (Star.single (l := none) ⟨wrong_of_redWrong' hK hw, by simp⟩), .inl trivial⟩
  · exact h

end Steps

end VerifiedCC.Proof.CStep
