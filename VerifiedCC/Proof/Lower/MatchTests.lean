/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.MatchExpr

/-!
# Tests of the match with the flag on

Regressions for `MRAt`'s floating constructors and `ArgsTy`, which the
executable tests of the lowering (`LowerTests.lean`) do not reach:

- a floating compound assignment's match has the result the lowering
  stores back, the temporary of the conversion to the object's type, not
  the value it loaded (C17 6.5.16p3: the value of the left operand after
  the assignment);
- with the flag, an argument of a `double` expression must be a binary64
  value (`FltOk`; `ValOk` says nothing of a floating type), so a binary32
  value that the prototype's conversion should have widened (C17
  6.5.2.2p7) does not match.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower.MatchTests

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.Lower

/-- A floating compound assignment matches with the stored temporary
`n₂ + 3` as its result. -/
example {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}
    {op ak lv rv ct tc fc ty kl kr n cl a n₁ cr f er n₂ tl al o y z fe}
    (hl : MLAt X G ρ m true kl n cl a n₁) (hr : MRAt X G ρ m true kr n₁ cr (some ⟨.flt f, er⟩) n₂)
    (hs : Seq2 cl kr) (h₁ : styOf? X.T lv.ty.ty true = some tl) (h₂ : styOf? X.T ct.ty true = some (.flt f))
    (h₃ : lv.ty.ty ≠ .int .bool) (h₄ : C.alignOf X.T lv.ty.ty = some al) (h₅ : C.arithFltOf X.T ak = some f)
    (h₆ : fbinOf op = some o) (hy : FltConvR ⟨tl, .temp ⟨n₂⟩⟩ (.flt f) (n₂ + 1) y)
    (hz : FltConvR ⟨.flt f, .temp ⟨n₂ + 2⟩⟩ tl (n₂ + 3) z) :
    MRAt X G ρ m true (.op (.compoundAssign op ak lv rv ct tc fc fe) ty [kl, kr]) n
      (cl ++ cr ++ [.instr (.load (⟨n₂⟩ : Temp tl) a al), y,
        .instr (.farith ⟨n₂ + 2⟩ o (.temp (⟨n₂ + 1⟩ : Temp (.flt f))) er), z,
        .instr (.store a (.temp (⟨n₂ + 3⟩ : Temp tl)) al)])
      (some ⟨tl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4) :=
  .fcompound hl hr hs h₁ h₂ h₃ h₄ h₅ h₆ hy hz

/-- An unqualified `double`. -/
def dblQ : QualType := .mk (.float .double) {} none

/-- An expression of type `double`. -/
def dblE : Ast.Expr := .mk (.floatConst (.binary64 0)) dblQ default default

/-- With the flag, a binary64 argument of a `double` expression has its type. -/
example : ArgsTy true [dblE] [⟨.flt .f64, .temp ⟨0⟩⟩] := by
  show Pw (fun (e : Ast.Expr) (v : AExpr) => ValOk e.ty (some v) ∧ FltOk e.ty (some v)) _ _
  have hs : Frontend.Slice.QualType.slice? dblQ = none := by decide
  exact .cons ⟨(fun τ hτ => by rw [show dblE.ty = dblQ from rfl, hs] at hτ; cases hτ),
    fltOk_styOf (ty := dblQ) (by decide) _⟩ .nil

/-- A binary32 argument of a `double` expression does not. -/
example : ¬ ArgsTy true [dblE] [⟨.flt .f32, .temp ⟨0⟩⟩] := by
  intro h
  cases h with
  | cons h _ =>
    obtain ⟨v, hv, hs⟩ := h.2 .double (by decide)
    cases hv
    revert hs
    decide

end VerifiedCC.Proof.Lower.MatchTests
