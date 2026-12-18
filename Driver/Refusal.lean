/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-! # The driver's own refusals

Each refusal of the driver's own checks (`Driver/Frontend.lean`,
`Driver/CUnit.lean`) says that the unit is outside the verified subset,
and ends in its code, `[driver.CODE]`, which the software tracker
(`scripts/tracker/collect.py`, `DRIVER_REFUSAL_CODES`) reads to classify
the refusal. `subsetRefusal` builds every one of them, so none can be
printed without its code (`tests/tracker_test.py` checks that the phrase
appears in `Driver/` only here). -/

namespace Driver

/-- The codes of the driver's own refusals. -/
inductive RefusalCode where
  /-- A constant expression the frontend folded overflows (C11 6.6p4). -/
  | overflow
  /-- The check for overflowing constant expressions could not be completed. -/
  | overflowCheck
  /-- A `%` the frontend folded, which the program does not evaluate at run time. -/
  | foldedRem
  /-- A static initialiser that could convert a pointer to `_Bool`. -/
  | boolInit
  /-- A visibility attribute `Driver.VisAttr` does not admit. -/
  | visibility
  /-- A hidden name of the C library. -/
  | hiddenLibrary
  /-- An unused system-header definition `Slice.prune` leaves out. -/
  | hiddenSysdef
  deriving DecidableEq, Repr

/-- The code as printed, `driver.NAME`. -/
def RefusalCode.name : RefusalCode → String
  | .overflow => "overflow"
  | .overflowCheck => "overflow-check"
  | .foldedRem => "folded-rem"
  | .boolInit => "bool-init"
  | .visibility => "visibility"
  | .hiddenLibrary => "hidden-library"
  | .hiddenSysdef => "hidden-sysdef"

/-- The refusal `lean-cc: LOC: BEFOREoutside the verified subsetAFTER
[driver.CODE]`, for the file or position `loc`. -/
def subsetRefusal (code : RefusalCode) (loc before after : String) : String :=
  s!"lean-cc: {loc}: {before}outside the verified subset{after} [driver.{code.name}]"

end Driver
