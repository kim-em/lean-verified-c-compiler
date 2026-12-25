/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprVla
import VerifiedCC.Proof.Lower.TInvVlaTests

/-!
# Tests of the expression simulation's VLA parts

VLA PR 2c-i (docs/design/VLA.md, section 10, row 2), on the fixtures of
the progress invariant's tests (`Progress.VlaGETests`):

- `sizeof(int[b])` (`vlaSz`), whose size operand is the constant `4`
  and which lowers to no code of its own (`LowRAt.vlaSizeof`), is caught
  up on at `vla := true` (`LowRAt.catchUp`, through `Red.vmUnfold` and
  `Red.vlaSizeof`), with the lowered constant's value; at `vla := false`
  it is not typed (`vlaSz_srcT`), so the catch-up does not apply;
- C's steps to the value of `sizeof(int[b])` exist concretely: its
  unfolding, the constant and `Red.vlaSizeof`.

Owner: the VLA lane (2c-i).
-/

namespace VerifiedCC.Proof.Lower.ExprVlaTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress.VlaGETests

/-- The context of `VlaGETests`' expressions. -/
private def Yw : Typed.Ctx := Progress.ctxOf wUnit aW

private def ulQ : QualType := .mk (.int .ulong) {} none

/-- `sizeof(int[b])` lowers to its size operand's constant. -/
theorem vlaSz_low {X : Lower.ECtx} (hs : styOf? X.P.enums X.T ulQ.ty false = some (.int .b64 false)) :
    LowRAt X false vlaSz 0 [] (some ⟨.int .b64 false, constOf .b64 false 4⟩) 0 :=
  .vlaSizeof (.intConst hs)

/-- **C catches up on `sizeof(int[b])` at `vla := true`.** -/
theorem vlaSz_cu {X : Lower.ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} (hA : AtomR X G LW aW)
    (hE : X.P.enums = Yw.P.enums) (hs : styOf? X.P.enums X.T ulQ.ty false = some (.int .b64 false)) :
    CU LW aW G ρ (.src vlaSz) m (some ⟨.int .b64 false, constOf .b64 false 4⟩) :=
  LowRAt.catchUp (F := ⟨false, false, true, false⟩) hA hE (vlaSz_low hs) rfl ge_vlaSz
    (TInvVlaTests.vlaSz_srcT.1 : SrcTAt Yw ⟨false, false, true, false⟩ vlaSz)

/-- Not at `vla := false`: `sizeof(int[b])` is not typed there. -/
example : ¬ SrcTAt Yw ⟨false, false, false, false⟩ vlaSz := TInvVlaTests.vlaSz_srcT.2

/-- C's steps from `sizeof(int[b])` to `4`: the unfolding, the constant,
and `Red.vlaSizeof`. -/
example {m : C.Mem} : RStar LW aW (.src vlaSz) m (.val (.int 4) []) m :=
  .step (.red (C.Red.vmUnfold rfl)) <|
    ((RStar.step (.red C.Red.intConst) .refl).ctx (isCtx_one _ _)).trans
      (.step (.red C.Red.vlaSizeof) .refl)

end VerifiedCC.Proof.Lower.ExprVlaTests
