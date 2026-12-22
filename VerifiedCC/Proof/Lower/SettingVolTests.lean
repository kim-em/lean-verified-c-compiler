/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ClosedAtTests
import VerifiedCC.Proof.Lower.TotalVolTests

/-!
# The setting and the refinement at `vol := true` (c-2a-iii-2f)

`lowerAt fl · vo` runs the intake's decision at the flag `vo` of volatile
lvalues (`sourceCheckAt fl · vo`). Its setting is `SettingAt fl vo`, whose
`units` are the progress invariant's facts at `vo` (`UnitsAt fl vo`), and
`settingAt` and `correctAt` hold at every `vo`.

- The closed unit of `ClosedAtTests` lowers at `vol := true` as at
  `vol := false`. Its setting at `true` and its refinement are closed
  there too (`cUnit_settingV`, `cUnit_refinesV`).
- `total` and `lower_succeeds` hold at `vol := true` for that unit
  (`cUnit_totalV`).
- The intake rejects a unit with a volatile global at either flag, and
  the slice's rejection of the global itself (`slice.type`) is among the reasons
  (`sUnit_refused`). The typing at `vol := true` accepts the unit's
  function (`TotalVolTests.sF_typed`). So these statements at
  `vol := true` cover no volatile access until c-2c admits volatile
  objects.
-/

namespace VerifiedCC.Proof.Lower.SettingVolTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Sem
open VerifiedCC.Proof.Lower.ClosedAtTests

theorem cUnit_src (vo : Bool) : sourceCheckAt true cUnit vo = .ok () := by
  have h : (sourceCheckAt true cUnit vo).isOk = true := by cases vo <;> decide +kernel
  revert h
  cases sourceCheckAt true cUnit vo with
  | ok u => intro _; rfl
  | error e => intro h; cases h

/-- The unit lowers at `vol := true` to the units it lowers to at `vol := false`. -/
theorem cUnit_lowersV : [cUnit].mapM (lowerAt true · true) = .ok cLcs := by
  have h : lowerAt true cUnit true = lowerAt true cUnit false := by
    simp only [lowerAt, cUnit_src]
  have h0 := cUnit_lowers
  simp only [List.mapM_cons, List.mapM_nil] at h0 ⊢
  rw [h]; exact h0

/-- **The setting at `true` and `vol := true`, closed** (`settingAt` at
`vo := true`). -/
theorem cUnit_settingV : SettingAt true true [cUnit] cLcs := settingAt cUnit_lowersV cUnit_wf

/-- **The closed refinement at `vol := true`** (`correctAt` at `vo := true`). -/
theorem cUnit_refinesV (E : C.EnvSpec) (m₀ : C.Mem) (hm : C.InitMem (srcL [cUnit]) m₀) :
    Refines (Lc.lts cLcs E) (.wait [] m₀, []) (C.openLTS (srcL [cUnit]) E) (.wait [] m₀, []) :=
  correctAt cUnit_lowersV cUnit_wf (.of_initMem hm)

/-- The unit is typed at `vol := true`. -/
theorem cUnit_typedV : Frontend.Typed.checkAt true cUnit false true = true := by decide +kernel

/-- **`Lower.total` at `vol := true`** for the unit (`total` at
`vo := true`). -/
theorem cUnit_totalV : ∃ q, lowerAt true cUnit true = .ok q ∧ Lc.Ok q :=
  total cUnit_inSlice cUnit_bounds cUnit_names cUnit_typedV cUnit_scoped

/-- `lower_succeeds` at `vo := true`. -/
example : ∃ q, lowerAt true cUnit true = .ok q :=
  lower_succeeds cUnit_inSlice cUnit_bounds cUnit_names cUnit_typedV cUnit_scoped

/-- The intake rejects the unit `volatile int v; void f(void) { v = 3; }`
at either flag `vo`, among its rejections the slice's of the volatile
global itself (`slice.type`, on the global `v`, not on the lvalue of
`v = 3`). -/
theorem sUnit_refused (vo : Bool) :
    (match sourceCheckAt true TotalVolTests.sUnit vo with
      | .error (.rejected rs) => rs.any (fun r => r.id == "slice.type" && r.message.startsWith "the global 'v'")
      | _ => false) = true := by
  cases vo <;> decide +kernel

end VerifiedCC.Proof.Lower.SettingVolTests
