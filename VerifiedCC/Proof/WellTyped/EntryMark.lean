/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Typed
import LeanCFrontend.Check.WellTyped

/-!
# A well-typed body carries no entry-only marker

The entry-only marker (`Typed.entryMark`: an lvalue conversion marked
`fromCast`) is on the read `C.volEntry` makes of a volatile parameter
(`C.paramRead`, `C.EntryRead`) and on nothing the frontend elaborates: a
well-typed conversion marked `fromCast` has a kind a cast performs
(`CastFlagOK`, `ConvKind.castable`), never `lvalue`. So every
expression, initialisation step and statement of a well-typed body is
marker-free (`stmt_noMark`), the fact `Typed.func` asks.

Owner: lane T (totality).
-/

namespace VerifiedCC.Proof.WellTyped

open LeanCFrontend LeanCFrontend.Ast LeanCFrontend.Check VerifiedCC.Frontend

theorem anyList_eq_false {f : ExprNode → Bool} :
    ∀ {es : List Expr}, Slice.Expr.anyList f es = false ↔ ∀ e ∈ es, Slice.Expr.anyNode f e = false
  | [] => by simp [Slice.Expr.anyList]
  | e :: es => by simp [Slice.Expr.anyList, anyList_eq_false (es := es)]

theorem anyArgs_eq_false {f : ExprNode → Bool} {es : Array Expr} :
    Slice.Expr.anyArgs f es = false ↔ ∀ e ∈ es.toList, Slice.Expr.anyNode f e = false := by
  cases es; simp only [Slice.Expr.anyArgs, anyList_eq_false]

theorem anyStepList_eq_false {f : ExprNode → Bool} :
    ∀ {st : List InitStep}, Slice.Expr.anyStepList f st = false ↔ ∀ s ∈ st, Slice.Expr.anyStepList f [s] = false
  | [] => by simp [Slice.Expr.anyStepList]
  | .store _ e :: st => by
    rw [List.forall_mem_cons, ← anyStepList_eq_false]; simp [Slice.Expr.anyStepList]
  | .zero _ :: st | .string .. :: st => by
    rw [List.forall_mem_cons, ← anyStepList_eq_false]; simp [Slice.Expr.anyStepList]

theorem anyOpt_eq_false {f : ExprNode → Bool} {o : Option Expr} :
    Slice.Expr.anyOpt f o = false ↔ ∀ e, o = some e → Slice.Expr.anyNode f e = false := by
  cases o <;> simp [Slice.Expr.anyOpt]

theorem anySteps_eq_false {f : ExprNode → Bool} {st : Array InitStep} :
    Slice.Expr.anySteps f st = false ↔ ∀ s ∈ st.toList, Slice.Expr.anyStepList f [s] = false := by
  cases st; exact anyStepList_eq_false

theorem anyArr_eq {f : ExprNode → Bool} {ss : Array Stmt} : Slice.Stmt.anyArr f ss = Slice.Stmt.anyList f ss.toList := by
  cases ss; rfl

/-- A well-typed conversion is not marked (`CastFlagOK`: a conversion
marked `fromCast` has a kind a cast performs, never `lvalue`). -/
theorem entryMark_conv {Γ : Env} {k : ConvKind} {fc fe : Bool} {x : Expr} {T : QualType} {rp : List ConvKind}
    (h : CastFlagOK Γ k fc x T) : Typed.entryMark (.conv k x fc fe rp) = false := by
  cases k <;> cases fc <;> simp_all [Typed.entryMark, CastFlagOK, ConvKind.castable]

/-- A call argument's marker-freeness is its operand's (`Expr.argOperand`:
the operand of a conversion into a transparent union, which is not
marked). -/
theorem anyNode_argOperand (a : Expr) :
    Slice.Expr.anyNode Typed.entryMark a = Slice.Expr.anyNode Typed.entryMark a.argOperand := by
  unfold Expr.argOperand; split
  · simp [Slice.Expr.anyNode, Slice.ExprNode.anyKid, Typed.entryMark]
  · rfl

/-- The arguments of a well-typed call are marker-free, given their
operands are (`ExprWT.call`): the operand of a conversion into a
transparent union stands for it (`anyNode_argOperand`), and a last
`__builtin_va_arg_pack()`, whose operand the judgement does not type,
has no operands (`CallOK`, `VaArgPackOK`). -/
theorem call_args_noMark {Γ : Env} {fn : Expr} {args : Array Expr} {ft : FunType} {T : QualType} {cat : ValueCat}
    (hc : CallOK Γ fn args ft T cat)
    (ih : ∀ a ∈ args.toList, a.isVaArgPack = false → Slice.Expr.anyNode Typed.entryMark a.argOperand = false) :
    Slice.Expr.anyArgs Typed.entryMark args = false := by
  rw [anyArgs_eq_false]
  intro a ha
  cases hp : a.isVaArgPack
  · rw [anyNode_argOperand]; exact ih a ha hp
  · -- `a` is the last argument, `__builtin_va_arg_pack()` with no operands.
    obtain ⟨hpass, hsz, -⟩ := hc
    have hne : Expr.passedArgs args ≠ args := fun h => by
      have := hpass a (by rw [h]; exact ha); rw [hp] at this; cases this
    have hback : (args.back?.map Expr.isVaArgPack).getD false = true := by
      cases hb : (args.back?.map Expr.isVaArgPack).getD false
      · exact absurd (by simp [Expr.passedArgs, hb]) hne
      · rfl
    have hpop : Expr.passedArgs args = args.pop := by simp [Expr.passedArgs, hback]
    have hpos : args.size ≠ 0 := fun h0 => by
      rw [Array.eq_empty_of_size_eq_zero h0] at ha; cases ha
    have hlast : a = args.back! := by
      have hmem : a ∈ args.pop.push args.back! := by
        rw [← Array.eq_push_pop_back!_of_size_ne_zero hpos]; exact Array.mem_toList_iff.1 ha
      rcases Array.mem_push.1 hmem with h | h
      · have := hpass a (by rw [hpop]; exact Array.mem_toList_iff.2 h); rw [hp] at this; cases this
      · exact h
    rcases hsz with h | h
    · rw [hpop, Array.size_pop] at h; omega
    · obtain ⟨-, -, -, -, -, -, -, hpk⟩ := h
      rw [← hlast] at hpk
      match a, hpk with
      | .mk (.builtin .vaArgPack bargs _ _) _ _ _, hz =>
        have : bargs = #[] := Array.eq_empty_of_size_eq_zero hz
        subst this; rfl

/-- **A well-typed body is marker-free**: no expression of a well-typed
expression, initialisation step, statement or statement list carries the
entry-only marker (`Typed.entryMark`). -/
theorem stmt_noMark {Γ : Env} {s : Stmt} (h : StmtWT Γ s) : Slice.Stmt.anyNode Typed.entryMark s = false := by
  apply StmtWT.rec (motive_1 := fun _ e _ => Slice.Expr.anyNode Typed.entryMark e = false)
    (motive_2 := fun _ _ st _ => Slice.Expr.anyStepList Typed.entryMark [st] = false)
    (motive_3 := fun _ s _ => Slice.Stmt.anyNode Typed.entryMark s = false)
    (motive_4 := fun _ ss _ => Slice.Stmt.anyList Typed.entryMark ss = false)
  case conv =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hf _ _ ih
    simp only [Slice.Expr.anyNode, Slice.ExprNode.anyKid, entryMark_conv hf, ih, Bool.or_false]
  case call =>
    intro _ _ _ _ _ _ _ _ _ hc _ _ _ ihf ih
    simp only [Slice.Expr.anyNode, Slice.ExprNode.anyKid, Typed.entryMark, ihf, call_args_noMark hc ih,
      Bool.or_false]
  all_goals first
    | exact h
    | intros
      simp_all [Slice.Expr.anyNode, Slice.ExprNode.anyKid, Typed.entryMark, anyOpt_eq_false,
        Slice.Stmt.anyNode, Slice.Stmt.anyList, Slice.Expr.anyStepList, anyArgs_eq_false, anySteps_eq_false,
        anyArr_eq]

end VerifiedCC.Proof.WellTyped
