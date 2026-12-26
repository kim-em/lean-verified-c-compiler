/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Tactic

/-! Regression: unsigned wraparound through `c_val`, in the split
premises of `vcg_iteInc`/`vcg_incStmt` (operand conversion, the
arithmetic, the result conversion, the slot's wrap), each value left to
`c_val`. The wrapping rules `ia_add_uw`/`ia_sub_uw` must win over the
bounded `ia_add_u`/`ia_sub_u`, whose side goals are false
(`4294967295 + 1 < 2 ^ 32` for the increment, `0 ≤ 0 - 1` for the
decrement). -/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend

/-- `x++` at `UINT_MAX`: the value computed for the store is 0. -/
theorem uint_inc_wraps : ∃ z' r r' v : Int, convInt .x86_64_linux .uint 4294967295 = z' ∧
    intArith .add false 32 z' 1 = some r ∧ convInt .x86_64_linux .uint r = r' ∧ wrapInt false 4 r' = v ∧ v = 0 :=
  ⟨_, _, _, _, by c_val, by c_val, by c_val, by c_val, by decide⟩

/-- `x--` at 0: the value computed for the store is `UINT_MAX`. -/
theorem uint_dec_wraps : ∃ z' r r' v : Int, convInt .x86_64_linux .uint 0 = z' ∧
    intArith .sub false 32 z' 1 = some r ∧ convInt .x86_64_linux .uint r = r' ∧ wrapInt false 4 r' = v ∧
    v = 4294967295 :=
  ⟨_, _, _, _, by c_val, by c_val, by c_val, by c_val, by decide⟩

end VerifiedCC.Logic.VCG.Examples
