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
  its body the typing at `true` (`tinv_entry`);
- a state of the full expression `-1.0` has `TInvAt true` but not
  `TInv`, and its unfolding (`Red.unfold`) keeps `TInvAt true`
  (`TInvAt.rstep`), with the operand `1.0` typed at the flag.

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

/-- The condition and body of a typed `while (1.0) ;` are typed at the
flag (`stmt_while`, which `TInvAt.cstep`'s `while` step uses), its
condition floating. -/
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

/-! ### A redex step of a state typed only at `true` -/

/-- `-1.0`, a `double`. -/
def negOne : Ast.Expr := .mk (.unary .neg .double oneD) dblTy .rvalue pos0

/-- An activation of `double f(void) { return 1.0; }`. -/
def dblAct : C.Act :=
  { unit := 0, fn := dblFn, body := jumpBody (.block #[] #[.ret (some oneD)]), locals := fun _ => none, va := none }

/-- The full expression `-1.0`, unevaluated, of `dblAct`, discarded:
typed at `true`, not at `false`. -/
theorem negOne_tinv (m : C.Mem) : TInvAt [dblUnit] true (.expr (.src negOne) .discard .stop dblAct [] m) :=
  ⟨⟨dblUnit, rfl, .src (.inl (by decide)), trivial, trivial⟩, fun _ h => nomatch h⟩

example (m : C.Mem) : ¬ TInv [dblUnit] (.expr (.src negOne) .discard .stop dblAct [] m) := by
  rintro ⟨⟨P, hP, ht, -⟩, -⟩
  cases hP
  cases ht with
  | src h => rcases h with h | h | h <;> revert h <;> decide

/-- Unfolding `-1.0` (`Red.unfold`) keeps the invariant at `true`
(`TInvAt.rstep`): the floating operand `1.0`, still unevaluated, keeps
its typing at the flag. -/
example {L : C.Linked} (m : C.Mem) :
    TInvAt [dblUnit] true (.expr (.op (.unary .neg .double oneD) dblTy [.src oneD]) .discard .stop dblAct [] m) := by
  have hr : C.Red ⟨L, dblAct⟩ (.src negOne) m (.op (.unary .neg .double oneD) dblTy ([oneD].map .src)) m :=
    .unfold rfl
  refine TInvAt.rstep (negOne_tinv m) (L := L) ⟨_, _, ?_, hr⟩
  unfold C.PlugRed; split <;> exact .here

end VerifiedCC.Proof.Lower.TInvTests
