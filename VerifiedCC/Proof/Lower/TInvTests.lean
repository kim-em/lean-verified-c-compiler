/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.TInvStep
import VerifiedCC.IR.Lc.LowerTests

/-!
# Tests of the typing invariant at the flag

Regressions for `TInvAt` with the floats slice (`fl = true`):

- a floating controlling expression has `condTy true` but not
  `condTy false` (C17 6.8.4.1p1, 6.8.5p2: a scalar type);
- `while (1.0) ;`'s continuation is typed at `true` and not at `false`,
  and the `while` step hands the condition its typing (`stmt_while`);
- `return 1.0;` of a `double` function is typed at `true`
  (`TypedCAt … .ret`), not at `false`;
- entering `double f(void) { return 1.0; }`, whose unit has
  `TypedAt true` but not `Typed` (`LowerTests.typed_check_pin`), gives
  its body the typing at `true` (`tinv_entry`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower.TInvTests

open CFrontend CFrontend.Ast VerifiedCC.Frontend VerifiedCC.Proof.Lower
open VerifiedCC.IR.Lc.LowerTests

/-- A floating condition is a controlling expression only with the flag. -/
example : condTy true oneD = true ∧ condTy false oneD = false := by decide

/-- `while (1.0) ;` as a continuation: typed at `true`, not at `false`. -/
example : TypedKAt ctxPv voidTy true (.loopWhile oneD .null .stop) :=
  ⟨by decide, by decide, by decide, trivial⟩

example : ¬ TypedK ctxPv voidTy (.loopWhile oneD .null .stop) := fun h => by
  have h₁ : Typed.expr ctxPv oneD = true := h.1
  revert h₁; decide

/-- The `while` step at the flag: the condition and body of a typed
`while (1.0) ;` are typed (`stmt_while`), its condition floating. -/
example : TypedCAt ctxPv voidTy true (.src oneD) (.whileCond oneD .null) :=
  stmt_while (fl := true) (by decide)

/-- `return 1.0;` in a `double` function: what is done with the value is
typed at `true`, and the `return` is refused at `false`. -/
example : TypedCAt ctxPv dblTy true (.src oneD) .ret := by
  intro e₀ h; cases h; decide

example : Typed.stmt ctxPv dblTy (.ret (some oneD)) = false := by decide

/-- Entering `double f(void) { return 1.0; }`: its unit has the typing
facts at `true` only, and its body is typed at `true`. -/
example {a : C.Act} (hu : a.unit = 0) (hf : a.fn = dblFn) (hb : a.body = jumpBody (.block #[] #[.ret (some oneD)])) :
    ActT [dblUnit] a fun Y ret => Typed.stmt Y ret (.block #[] #[.ret (some oneD)]) true = true ∧
      TypedKAt Y ret true (.endBlock [] .stop) := by
  have hT : ∀ P ∈ [dblUnit], TypedAt true P := by
    intro P hP
    simp only [List.mem_singleton] at hP; subst hP
    exact congrArg Prod.snd typed_check_pin
  have hd : (srcL [dblUnit]).funDefIn 0 dblFn.symbol = some (dblFn, jumpBody (.block #[] #[.ret (some oneD)])) := by
    simp [C.Linked.funDefIn, dblUnit, dblFn]
  exact tinv_entry hT hd hu hf hb []

/-- The same unit has no `Typed` (`Typed.check` is `checkAt false`). -/
example : ¬ Typed dblUnit := fun h => by
  have := congrArg Prod.fst typed_check_pin
  simp only at this; rw [show Typed.check dblUnit = true from h] at this; cases this

end VerifiedCC.Proof.Lower.TInvTests
