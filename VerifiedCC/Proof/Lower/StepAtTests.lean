/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprStepOf
import VerifiedCC.Proof.Lower.MatchAtTests

/-!
# Tests of the relations of the step at the flag

Regressions for floats PR 3b-2h2's relations with the floats slice
(`fl = true`):

- the intake's decision and the lowering at `false` are `sourceCheck`
  and `lower` (`sourceCheckAt_false`, `lowerAt_false`);
- `double f(void) { return 1.0; }` is refused by `lower` and accepted by
  `lowerAt true` (the intake's decision at the flag, `sourceCheckAt`);
- the start of its body is matched at the flag (`MSAt … true`, through
  `StRAt.run` of `LowSAt true` and `ActRAt true`), which `MS` cannot
  relate: no function of it lowers without the flag.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower.StepAtTests

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower VerifiedCC.Proof.Lower
open VerifiedCC.IR.Lc.LowerTests VerifiedCC.Proof.Lower.TInvTests VerifiedCC.Proof.Lower.MatchAtTests

example : sourceCheckAt false = sourceCheck := sourceCheckAt_false
example : lowerAt false = lower := lowerAt_false

/-- Whether a source lowers at the flag (`lowerAt`), and without it
(`lower`). -/
def lowersAt (src : String) : Option (Bool × Bool) :=
  match parse src with
  | .ok p => some ((lowerAt true p).isOk, (lower p).isOk)
  | .error _ => none

/- `double f(void) { return 1.0; }` lowers at the flag, and the intake
refuses it without the flag (`Typed.check` refuses a floating result);
an `int` function lowers at both. -/
#guard lowersAt "double f(void) { return 1.0; }" = some (true, false)
#guard lowersAt "int f(void) { double d = 1; return !d; }" = some (true, false)
#guard lowersAt "int f(int x) { return x + 1; }" = some (true, true)

/-- **The start of `f`'s body is matched at the flag**: the lowered body,
in an activation of `f` lowered at `true` (`dbl_fn`), against C at the
body statement. -/
example {EM : EMatch} {us : List Lc.Unit} {fn : Lc.Func}
    (h : Lower.func Target.x86_64_linux dblUnit dblFn dblAct.body true = .ok fn) {ρ : Cfg.Temps} {σ : Slots}
    {m : C.Mem} :
    MSAt EM [dblUnit] us true (meas fn.body .stop) (.stmt fn.body .stop { unit := 0, fn, slots := σ, temps := ρ } [] m)
      (.stmt dblAct.body.body .stop dblAct [] m) := by
  obtain ⟨n, hb⟩ := (func_inv h).2.2.2.2
  exact .stmt (dbl_actR h us ρ σ) rfl rfl (.run hb (.stop rfl rfl) rfl (C.Mem.MemEq.refl m)) (Nat.le_refl _) .nil trivial

/-- Without the flag no function of `dblUnit` lowers, so `MS` relates no
activation of it (`ActR`). -/
example {us : List Lc.Unit} {a' : Lc.Act} : ¬ ActR [dblUnit] us dblUnit dblAct a' := fun h => by
  have hf : Lower.func Target.x86_64_linux dblUnit dblFn dblAct.body = .ok a'.fn := h.fn
  have hl : (match Lower.func Target.x86_64_linux dblUnit dblFn dblAct.body with
    | .ok _ => true | .error _ => false) = false := congrArg Prod.snd dbl_lowers
  rw [hf] at hl
  cases hl

end VerifiedCC.Proof.Lower.StepAtTests
