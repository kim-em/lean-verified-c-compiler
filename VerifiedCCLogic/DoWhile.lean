/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Rules

/-!
# `do body while (c);`

The steps of a `do` statement (C17 6.8.5.2): `Step.doS` runs the body
with the continuation `loopDo body c`, whose end (`Step.nullDo`)
evaluates the controlling expression `c` with the continuation
`doCond body c`. Its value (`Step.doV`) starts the statement again when
it is not zero, and ends it otherwise.

* `exec_doWhile`: the statement runs its body first.
* `exec_nullDo`: at the body's end, for a pure `c` with value `x`, the
  statement runs again if `x ≠ 0`, and ends if `x = 0`.

A loop proof uses both: an invariant at the start of the statement,
which `exec_doWhile` reduces to the body, and at the body's end
`exec_nullDo` with the value of the test.
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop}

theorem notAsm_doCond {body c} : NotAsm (.doCond body c) := by intro _ _ _ _ _ h; cases h

theorem only_doS {body c k a stk m} :
    Only L E log (.stmt (.doWhile body c) k a stk m) (.stmt body (.loopDo body c k) a stk m) :=
  ⟨.doS, by intro l s'' hs; cases hs <;> simp_all⟩

theorem only_nullDo {body c k a stk m} :
    Only L E log (.stmt .null (.loopDo body c k) a stk m) (.expr (.src c) (.doCond body c) k a stk m) :=
  ⟨.nullDo, by intro l s'' hs; cases hs <;> simp_all⟩

theorem only_doV {x : Int} {fp body c k a stk m} :
    Only L E log (.expr (.val (.int x) fp) (.doCond body c) k a stk m)
      (if x ≠ 0 then .stmt (.doWhile body c) k a stk m else .stmt .null k a stk m) := by
  refine ⟨?_, ?_⟩
  · have := Step.doV (L := L) (E := E) (log := log) (fp := fp) (body := body) (c := c) (k := k) (a := a)
      (stk := stk) (m := m) (v := .int x) (b := x != 0) rfl
    by_cases hx : x = 0 <;> simp_all
  · intro l s hs
    cases hs
    all_goals first | (exfalso; val_generic) | skip
    rename_i b hb
    simp [truth] at hb; subst hb
    by_cases hx : x = 0 <;> simp_all

/-- **A `do` statement runs its body first.** -/
theorem exec_doWhile {body : Stmt} {c : Ast.Expr} {k a stk m}
    (h : Exec L E log Q (.stmt body (.loopDo body c k) a stk m)) :
    Exec L E log Q (.stmt (.doWhile body c) k a stk m) := only_doS.exec h

/-- **The end of a `do` statement's body**: the test, split on its
value. -/
theorem exec_nullDo {body : Stmt} {c : Ast.Expr} {k a stk m} {x : Int} (hv : pureVal ⟨L, a⟩ m c = some x)
    (ht : x ≠ 0 → Exec L E log Q (.stmt (.doWhile body c) k a stk m))
    (hf : x = 0 → Exec L E log Q (.stmt .null k a stk m)) :
    Exec L E log Q (.stmt .null (.loopDo body c k) a stk m) := by
  refine only_nullDo.exec <| (exec_pure notAsm_doCond (by simp [hv])).bind ?_
  rintro _ ⟨v, fp, hv', -, rfl⟩
  rw [hv] at hv'; cases hv'
  refine only_doV.exec ?_
  by_cases hx : x = 0
  · simpa [hx] using hf hx
  · simpa [hx] using ht hx

end VerifiedCC.Logic
