/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprInstr
import VerifiedCC.Proof.Lower.Syms

/-!
# The typing invariant of C's states

The simulation's C states have the typing facts of `Typed` (`TInv`):
the code a C state still runs (its statement, or its expression's source
parts, `TR`, and what is done with the expression's value, `TypedC`), its
statement continuation (`TypedK`), and each suspended caller's
(`TypedF`), in the typing context of their function (`actY`: the
function's unit, parameters and locals) at its result type. C's catch-up
on operands with no lowered code needs them (`CatchUp.lean`: the range of
an integer constant; `Combined.lean`: a compound assignment's
conversions; `SimVoid.lean`: a `void` operand has no result).

* `tinv_entry`: entering a definition of the units (whose `Typed` check
  holds, `Progress.Units.typed`), the body and the continuation
  `endBlock bs stop` are typed.
* `TInv.rstep`, `TInv.rstar`: C's redex steps keep it (`RStepA.tr`).

The statements' half of its preservation is with the statement steps;
a `switch`'s jump to its `case` or `default` label is typed along the
path to it (`TPath`, `enter_typed`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend VerifiedCC.Proof.CStep

/-- The typing context of the function of activation `a`, of unit `P`
(as `Typed.func` has it). -/
def actY (P : Program) (a : C.Act) : Typed.Ctx :=
  { T := Target.x86_64_linux, P, vars := a.body.params.toList.map (·.var) ++ a.body.locals.toList }

/-- A statement continuation with the typing facts of `Typed`, in
context `Y`, of a function of result type `ret`. -/
def TypedK (Y : Typed.Ctx) (ret : QualType) : C.Cont → Prop
  | .stop => True
  | .seq rest k => Typed.stmtList Y ret rest = true ∧ TypedK Y ret k
  | .endBlock _ k => TypedK Y ret k
  | .loopWhile c body k =>
      Typed.expr Y c = true ∧ Typed.isScalar c = true ∧ Typed.stmt Y ret body = true ∧ TypedK Y ret k
  | .loopDo body c k => Typed.stmt Y ret (.doWhile body c) = true ∧ TypedK Y ret k
  | .loopFor cond step body i k => Typed.stmt Y ret (.for cond step body i) = true ∧ TypedK Y ret k
  | .endSwitch k => TypedK Y ret k
  | .initRest _ ty steps k => (∀ st ∈ steps, Typed.initStep Y ty st = true) ∧ TypedK Y ret k
  | .stmtExpr .. => False

/-- What is done with the value of the full expression `e`, with the
typing facts of `Typed`. For `return e`, `Typed`'s check of the
`return` statement (a value of the function's result type) while `e` is
still unevaluated (`.src`): what ties the lowered result to the
function's lowered result type when the expression starts (`RetR`). -/
def TypedC (Y : Typed.Ctx) (ret : QualType) (e : C.RExpr) : C.ExprCont → Prop
  | .discard | .init .. | .initBF .. => True
  | .ret => ∀ e₀, e = .src e₀ → Typed.stmt Y ret (.ret (some e₀)) = true
  | .ite t e => Typed.stmt Y ret t = true ∧ Typed.stmt Y ret e = true
  | .whileCond c body => Typed.expr Y c = true ∧ Typed.isScalar c = true ∧ Typed.stmt Y ret body = true
  | .doCond body c => Typed.stmt Y ret (.doWhile body c) = true
  | .forCond cond step body i | .forStep cond step body i => Typed.stmt Y ret (.for cond step body i) = true
  | .switchCond body => Typed.stmt Y ret body = true
  | .stmtVal => False
  | .asmOp .. => False

/-- A property of the typing context of activation `a`, in its unit. -/
def ActT (ps : List Program) (a : C.Act) (f : Typed.Ctx → QualType → Prop) : Prop :=
  ∃ P, ps[a.unit]? = some P ∧ f (actY P a) a.fn.type.ret

/-- A full expression in mid-evaluation, its use and its continuation,
typed. -/
def ExprT (ps : List Program) (e : C.RExpr) (c : C.ExprCont) (k : C.Cont) (a : C.Act) : Prop :=
  ActT ps a fun Y ret => TR Y e ∧ TypedC Y ret e c ∧ TypedK Y ret k

/-- A suspended caller, typed. -/
def TypedF (ps : List Program) : C.Frame → Prop
  | .internal e c k a | .pending _ _ _ _ e c k a => ExprT ps e c k a
  | .asm .. => False

/-- **The typing invariant** of a C state. -/
def TInv (ps : List Program) : C.State → Prop
  | .stmt s k a stk _ => ActT ps a (fun Y ret => Typed.stmt Y ret s = true ∧ TypedK Y ret k) ∧ ∀ f ∈ stk, TypedF ps f
  | .expr e c k a stk _ => ExprT ps e c k a ∧ ∀ f ∈ stk, TypedF ps f
  | .ret _ _ _ stk _ | .wait stk _ => ∀ f ∈ stk, TypedF ps f
  | .wrong | .envWrong | .halted | .trapped => True
  | .emit _ s => TInv ps s

/-- The source part of a full expression C starts is typed. -/
theorem TInv.srcT {ps : List Program} {e : Ast.Expr} {c k a stk m} (h : TInv ps (.expr (.src e) c k a stk m)) :
    ∃ P, ps[a.unit]? = some P ∧ SrcT (actY P a) e := by
  obtain ⟨⟨P, hP, hr, -⟩, -⟩ := h
  cases hr with
  | src h => exact ⟨P, hP, h⟩

/-! ### Entering a function -/

theorem find?_mem {α : Type} {p : α → Bool} : ∀ {l : List α} {x : α}, l.find? p = some x → x ∈ l
  | [], _, h => by simp at h
  | y :: l, x, h => by
    simp only [List.find?_cons] at h
    split at h
    · cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (find?_mem h)

/-- A definition of a unit with `Typed` has its typing facts. -/
theorem typed_func {P : Program} (hP : Typed P) {sym : String} {f : FunctionDecl} {b : FunctionBody}
    (hf : P.functions.toList.find? (·.symbol == sym) = some f) (hb : f.body = some b) :
    Typed.func Target.x86_64_linux P f b = true := by
  have := hP.funcs f (find?_mem hf)
  rw [hb] at this; exact this

/-- **Entering a definition**: its body, and the end of the function's
block (`endBlock bs stop`), are typed. -/
theorem tinv_entry {ps : List Program} (hT : ∀ P ∈ ps, Typed P) {u : Nat} {sym : String} {d : FunctionDecl}
    {body : FunctionBody} (hd : (srcL ps).funDefIn u sym = some (d, body)) {a : C.Act} (hu : a.unit = u)
    (hfn : a.fn = d) (hb : a.body = body) (bs : List C.BlockId) :
    ActT ps a fun Y ret => Typed.stmt Y ret body.body = true ∧ TypedK Y ret (.endBlock bs .stop) := by
  unfold C.Linked.funDefIn at hd
  cases hP : ps[u]? with
  | none => simp [hP] at hd
  | some P =>
    simp only [hP] at hd
    cases hf : P.functions.toList.find? (·.symbol == sym) with
    | none => simp [hf] at hd
    | some f =>
      simp only [hf, Option.map_eq_some_iff, Prod.mk.injEq] at hd
      obtain ⟨b, hfb, rfl, rfl⟩ := hd
      have hPm : P ∈ ps := List.mem_of_getElem? hP
      have h := typed_func (hT P hPm) hf hfb
      simp only [Typed.func, Bool.and_eq_true] at h
      refine ⟨P, by rw [hu]; exact hP, ?_, trivial⟩
      subst hu hfn hb
      exact h.1.1.1.2

/-- A function of units with `Typed` has no volatile parameter. -/
theorem tinv_noVolParam {ps : List Program} (hT : ∀ P ∈ ps, Typed P) {u : Nat} {sym : String} {d : FunctionDecl}
    {body : FunctionBody} (hd : (srcL ps).funDefIn u sym = some (d, body)) : C.hasVolParam body = false := by
  unfold C.Linked.funDefIn at hd
  cases hP : ps[u]? with
  | none => simp [hP] at hd
  | some P =>
    simp only [hP] at hd
    cases hf : P.functions.toList.find? (·.symbol == sym) with
    | none => simp [hf] at hd
    | some f =>
      simp only [hf, Option.map_eq_some_iff, Prod.mk.injEq] at hd
      obtain ⟨b, hfb, rfl, rfl⟩ := hd
      exact Typed.func_noVolParam (typed_func (hT P (List.mem_of_getElem? hP)) hf hfb)

/-- A definition of typed units is not variadic. -/
theorem tinv_noVariadic {ps : List Program} (hT : ∀ P ∈ ps, Typed P) {u : Nat} {sym : String} {d : FunctionDecl}
    {body : FunctionBody} (hd : (srcL ps).funDefIn u sym = some (d, body)) : d.type.variadic = false := by
  unfold C.Linked.funDefIn at hd
  cases hP : ps[u]? with
  | none => simp [hP] at hd
  | some P =>
    simp only [hP] at hd
    cases hf : P.functions.toList.find? (·.symbol == sym) with
    | none => simp [hf] at hd
    | some f =>
      simp only [hf, Option.map_eq_some_iff, Prod.mk.injEq] at hd
      obtain ⟨b, hfb, rfl, rfl⟩ := hd
      exact Typed.func_noVariadic (typed_func (hT P (List.mem_of_getElem? hP)) hf hfb)

/-! ### C's redex steps -/

/-- An expression no longer unevaluated at its root. -/
def NotSrc (e : C.RExpr) : Prop := ∀ e₀, e ≠ .src e₀

/-- A redex step never leaves an unevaluated expression. -/
theorem red_notSrc {Y : Typed.Ctx} {X : C.Ctx} {r r' : C.RExpr} {m m' : C.Mem} (h : C.Red X r m r' m')
    (hr : TR Y r) : NotSrc r' :=
  red_ne_src h hr

theorem plug_notSrc {e r r' e' : C.RExpr} (h : C.Plug e r r' e') (hr : NotSrc r') : NotSrc e' := by
  cases h with
  | here => exact hr
  | kid => intro _ h; cases h
  | seqd => intro _ h; cases h
  | pend => intro _ h; cases h

theorem plugRet_notSrc {e r r' e' : C.RExpr} (h : C.PlugRet e r r' e') (hr : NotSrc r') : NotSrc e' := by
  cases h with
  | here => exact hr
  | kid => intro _ h; cases h
  | seqd => intro _ h; cases h
  | pend => intro _ h; cases h

theorem RStepA.notSrc {Y : Typed.Ctx} {L : C.Linked} {a : C.Act} {e e' : C.RExpr} {m m' : C.Mem}
    (h : RStepA L a e m e' m') (ht : TR Y e) : NotSrc e' := by
  obtain ⟨_, _, hp, hr⟩ := h
  unfold C.PlugRed at hp
  split at hp
  · exact plugRet_notSrc hp (red_notSrc hr (plugRet_TR hp ht).1)
  · exact plug_notSrc hp (red_notSrc hr (plug_TR hp ht).1)

/-- What is done with an expression's value stays typed once the
expression is no longer unevaluated. -/
theorem TypedC.notSrc {Y : Typed.Ctx} {ret : QualType} {e e' : C.RExpr} {c : C.ExprCont} (h : TypedC Y ret e c)
    (he : NotSrc e') : TypedC Y ret e' c := by
  cases c <;> first | exact h | exact fun e₀ h₀ => absurd h₀ (he e₀)

theorem TInv.rstep {ps : List Program} {L : C.Linked} {e e' : C.RExpr} {c k a stk m m'}
    (h : TInv ps (.expr e c k a stk m)) (hs : RStepA L a e m e' m') : TInv ps (.expr e' c k a stk m') := by
  obtain ⟨⟨P, hP, hr, hc, hk⟩, hf⟩ := h
  exact ⟨⟨P, hP, RStepA.tr hs hr, hc.notSrc (RStepA.notSrc hs hr), hk⟩, hf⟩

theorem TInv.rstar {ps : List Program} {L : C.Linked} {e e' : C.RExpr} {c k a stk m m'}
    (h : TInv ps (.expr e c k a stk m)) (hs : RStar L a e m e' m') : TInv ps (.expr e' c k a stk m') := by
  induction hs with
  | refl => exact h
  | step h₁ _ ih => exact ih (h.rstep (RStep.toA h₁))

end VerifiedCC.Proof.Lower
