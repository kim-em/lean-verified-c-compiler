/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprMidEnter
import VerifiedCC.Proof.Lower.StepAtTests

/-!
# Tests of the expression step at the flag

Regressions for floats PR 3b-2h4, the expression step with the floats
slice (`fl = true`):

- the parts of the expression step (`stepPartsAt`) and its seams
  (`midStep_holds`, `midEnter_holds`) hold at `true`, so the
  expression-step theorem (`exprMatch_step_all`) takes no hypothesis at
  `true` but the setting, the match and the invariant;
- a floating condition is related at `true` only (`CondRAt.flt`), and its
  truth value is ready from the value's (`ready_ftruth`), the case
  `done_cond` adds;
- a floating subobject is one an initialiser's step matches at `true`
  only (`initTy`), with its format's chunk as its access
  (`accessOf_initTy`);
- sources with a floating condition and a floating initialiser lower at
  the flag, and the intake refuses them without it.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower.ExprStepAtTests

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower VerifiedCC.Proof.Lower
open VerifiedCC.IR.Lc.LowerTests VerifiedCC.Proof.Lower.StepAtTests

/-! ### The parts and the seams at the flag -/

example : StepPartsAt true := stepPartsAt true
example : MidStepAt true := midStep_holds true
example : MidEnterAt true := midEnter_holds true

/-- **The expression-step theorem at the flag**, with every part and
seam proved at `true`. -/
example {ps : List Program} {us : List Lc.Unit} (hS : SettingAt true ps us) {E : C.EnvSpec} {log : List C.Event}
    {i S K a' stk' m' e c k a stk m l t'}
    (hms : MSAt (exprMatchAt true us) ps us true i (.stmt S K a' stk' m') (.expr e c k a stk m))
    (hinv : InvAt true ps (.expr e c k a stk m)) (hnc : NotCall S) (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt true (exprMatchAt true us) ps us E i (.expr e c k a stk m, log) l t' ∨
      HandoffAt true (exprMatchAt true us) ps us E i (.expr e c k a stk m, log) (.stmt S K a' stk' m') :=
  exprMatch_step_all hS hms hinv hnc hst

/-! ### A floating condition -/

/-- **A floating condition is related at the flag**, with no code
(`CondRAt.flt`), and its truth value is ready when the value's truth is
(`ready_ftruth`). -/
example {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {f : C.FFmt} {x : Expr (.flt f)} {w : C.Val} {b : Bool} {n : Nat}
    (hv : ValR G ρ w (some ⟨.flt f, x⟩)) (ht : C.truth m w = some b) :
    CondRAt true ⟨.flt f, x⟩ n [] ⟨.b32, true, .ftruth x⟩ n ∧ Ready G ρ m w ⟨.b32, true, .ftruth x⟩ :=
  ⟨.flt, ready_ftruth hv ht⟩

/-- Without the flag a floating value is no condition (`CondR`). -/
example {f : C.FFmt} {x : Expr (.flt f)} {n : Nat} {cc : List St} {cv n'} : ¬ CondR ⟨.flt f, x⟩ n cc cv n' := by
  intro h; cases h

/-! ### A floating initialiser -/

/-- **A `double` subobject is matched by an initialiser's step at the
flag only.** -/
example : initTy true dblTy = true ∧ initTy false dblTy = false := by decide

/-- Its access is not volatile, and is its format's chunk. -/
example {t : Sty} {al : Nat} (ht : styOf? Target.x86_64_linux dblTy.ty true = some t)
    (ha : C.alignOf Target.x86_64_linux dblTy.ty = some al) :
    dblTy.quals.volatile = false ∧ ∃ c, C.accessOf Target.x86_64_linux dblTy = some (c, al) ∧ ChunkR c t :=
  accessOf_initTy rfl ht ha

/-! ### Sources with these cases -/

/- A floating condition, and a floating initialiser, lower at the flag;
the intake refuses them without it. -/
#guard lowersAt "int f(void) { double d = 1; if (d) return 1; return 0; }" = some (true, false)
#guard lowersAt "int f(void) { double d = 1; while (d) d = 0; return 0; }" = some (true, false)
#guard lowersAt "int f(void) { double d = 1.0; return 0; }" = some (true, false)
#guard lowersAt "struct s { double x; int y; }; int f(void) { struct s v = { 1.0, 2 }; return v.y; }" =
  some (true, false)

end VerifiedCC.Proof.Lower.ExprStepAtTests
