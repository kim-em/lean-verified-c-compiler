/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprDone

/-!
# Full-expression steps: `return e`

The step of the target from `return e` once the expression's lowered
code has run (`FullRAt.ret` with no code left for the operand match), for
`StepPartsAt.done`. C catches up on what has no lowered code
(`MRAt.catchUp`) and returns the value (`C.Step.retV`), or goes wrong. The
lowered `ret` returns the same value (`Lc.Step.retSome`, `retNone`), and
the returns match (`MSAt.ret`): both return states hold the same
runtime value, which satisfies `RetVal` for the function's lowered
result type (`RetR`, which `FullRAt.ret` keeps): `.void` for no result,
and `TyOK` of the type otherwise, a representation check: for a
floating type it excludes integers, pointers, complex values and a
floating value of the other format, and admits `.undef`, `.mixed` (as
from `double d; return d;`) and `.void`. The value's delivery to the
caller is a separate, later transition, with its own checks.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {ps : List Program} {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {fl : Bool}

/-- A value of the lowered result, of the result type `rt` (`RetR`), is
a value of `rt`. -/
theorem retVal_of {G : Cfg.Ctx} {ρ : Cfg.Temps} {v : C.Val} {r : Option AExpr} {rt : Option Sty}
    (hr : RetR r rt) (hv : ValR G ρ v r) : RetVal rt v := by
  cases r with
  | none => cases hr; exact hv
  | some r => cases hr; exact hv.2

/-- **`return e`, its code done**: the lowered `ret` returns the value C
returns, with `RetVal` (of the function's lowered result type; possibly
an indeterminate representation, which the later return transition
checks); or C goes wrong. -/
theorem fullRet_step {i S K a' stk' m' e k a stk m l t' P X n r n'} (hS : SettingAt fl ps us)
    (hx : ExprAtAt fl ps us i S K a' stk' m' a stk m P X) (hinv : InvAt fl ps (.expr e .ret k a stk m))
    (hns : NoStutter S K) (hm : MRAt X.E (a'.ctx us) a'.temps m fl e n [] r n')
    (hf : FullRAt fl (a'.ctx us) a'.fn.sig.ret X .ret k r n' (cfg S K).1 (cfg S K).2)
    (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (exprMatchAt fl us) ps us E i (.expr e .ret k a stk m, log) l t' := by
  have hcu : CU (srcL ps) a (a'.ctx us) a'.temps e m r := by
    obtain ⟨_, _, _, _, _, hg, _⟩ := hinv.sinv
    obtain ⟨⟨_, _, ht, _⟩, _⟩ := hinv.typed
    have hA := hx.act.atomR hS.lower
    rw [← hx.ctx] at hA
    exact MRAt.catchUp hA hm rfl hg ht
  generalize hT : (cfg S K).1 = tl at hf
  generalize hB : (cfg S K).2 = B at hf
  cases hf with
  | ret hrr hk =>
    obtain ⟨rfl, -⟩ := cfg_consD hT hns
    have hsc : k.scopes = K.scopes := by rw [lowK_scopes hk, scopes_kflat K]; exact congrArg _ hB.symm
    rcases hcu with ⟨v, fp, hs, hv⟩ | hw
    · have hcu : CU (srcL ps) a (a'.ctx us) a'.temps e m r := .inl ⟨v, fp, hs, hv⟩
      have hms : ∀ {w}, ValR (a'.ctx us) a'.temps w r →
          MSAt (exprMatchAt fl us) ps us fl i (.ret w K a' stk' m') (.ret w k a stk m) := fun hw =>
        .ret hx.act hsc (retVal_of hrr hw) hx.stk hx.dst hx.mem
      cases hst with
      | retSome he =>
        have h₁ := hv.1
        rw [he] at h₁; cases h₁
        rcases full_ret (E := E) (stk := stk) (log := log) (k := k) hcu he with hp | hb
        · exact .inr ⟨i, _, .inl hp, .inl (hms hv)⟩
        · exact .inl hb
      | retSomeUB he =>
        have h₁ := hv.1
        rw [he] at h₁; cases h₁
      | retNone =>
        rcases full_ret_none (E := E) (stk := stk) (log := log) (k := k) hcu with hp | hb
        · exact .inr ⟨i, _, .inl hp, .inl (hms rfl)⟩
        · exact .inl hb
    · obtain ⟨K', _, _, hK', hs, hw⟩ := hw
      exact .inl (silentBad_of_redWrong (E := E) (c := .ret) (k := k) (stk := stk) (log := log) hK' hs hw)

end VerifiedCC.Proof.Lower
