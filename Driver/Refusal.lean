/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-! # The driver's own refusals

Each refusal of the driver's own checks (`Driver/Frontend.lean`,
`Driver/CUnit.lean`) that says the unit is outside the verified subset
ends in its code, `[driver.CODE]`, which the software tracker
(`scripts/tracker/collect.py`, `DRIVER_REFUSAL_CODES`) reads to classify
the refusal (the driver's other refusals, of an option or of a C99
unit's `<threads.h>`, are not these). `subsetRefusal` builds every one of them, so none can be
printed without its code (`tests/tracker_test.py` checks that the phrase
appears in `Driver/` only here). -/

namespace Driver

/-- The codes of the driver's own refusals. -/
inductive RefusalCode where
  /-- A constant expression the frontend folded overflows (C11 6.6p4). -/
  | overflow
  /-- The check for overflowing constant expressions could not be completed. -/
  | overflowCheck
  /-- A `%` or `%=` the program does not evaluate at run time: one the frontend
  folds in a constant expression, or one in an operand that is never evaluated
  (C17 6.5.3.4p2). -/
  | foldedRem
  /-- A static initialiser that could form a pointer, convert a pointer to
  `_Bool` or name an identifier `Driver.BoolInit` does not admit (in a
  unit with a scope hazard, any identifier). -/
  | boolInit
  /-- A visibility attribute `Driver.VisAttr` does not admit. -/
  | visibility
  /-- A hidden name the C library or the toolchain may define
  (`ImageCheck.libraryName`: reserved names, startup and linker symbols). -/
  | hiddenLibrary
  /-- An unused system-header definition `Slice.prune` leaves out that refers to
  a name this unit declares hidden and does not define, or that GCC at -O0 may
  emit with assembly or a reference to a name with external linkage. -/
  | hiddenSysdef
  /-- A tag declaration whose scope the pinned frontend can roll back,
  reorder or bind out of source order (`Driver.FrontendDefect`, issues
  #837 and #844): a temporary refusal until the frontend pin that fixes it. -/
  | tagScope
  /-- A name in the initialiser of the array of unknown size it declares,
  which the pinned frontend can bind to an outer declaration
  (`Driver.FrontendDefect`, issue #844): temporary, as `tagScope`. -/
  | selfInit
  /-- A compound literal whose type may be volatile, whose volatile
  accesses the pinned frontend can erase (`Driver.FrontendDefect`, issue
  #829): temporary, as `tagScope`. -/
  | volatileLiteral
  /-- GNU `__alignof__` of an expression, which the pinned frontend can fold
  to the alignment of its type rather than of the designated object
  (`Driver.FrontendDefect`, issue #899): temporary, as `tagScope`. -/
  | alignofExpr
  /-- A GNU `mode` attribute on a type name, which the pinned frontend
  ignores there (`Driver.FrontendDefect`, issue #844): temporary, as
  `tagScope`. -/
  | modeType
  /-- A unit that has a `__builtin_constant_p` token and in which `__asm__`
  labels give one symbol several C names (`Program.sharedGlobals`,
  `Program.sharedFunctions`): the pinned frontend
  can fold `__builtin_constant_p` of an expression comparing their
  addresses to 1
  (lean-c-frontend#382). A temporary guard, broader than the defect, until
  the frontend fix lands. -/
  | asmSharedFold
  deriving DecidableEq, Repr

/-- The code's name, printed after `driver.` (`[driver.NAME]`). -/
def RefusalCode.name : RefusalCode → String
  | .overflow => "overflow"
  | .overflowCheck => "overflow-check"
  | .foldedRem => "folded-rem"
  | .boolInit => "bool-init"
  | .visibility => "visibility"
  | .hiddenLibrary => "hidden-library"
  | .hiddenSysdef => "hidden-sysdef"
  | .tagScope => "tag-scope"
  | .selfInit => "self-init"
  | .volatileLiteral => "volatile-literal"
  | .alignofExpr => "alignof-expr"
  | .modeType => "mode-type"
  | .asmSharedFold => "asm-shared-fold"

/-- The refusal `lean-cc: LOC: BEFOREoutside the verified subsetAFTER
[driver.CODE]`, for the file or position `loc`. -/
def subsetRefusal (code : RefusalCode) (loc before after : String) : String :=
  s!"lean-cc: {loc}: {before}outside the verified subset{after} [driver.{code.name}]"

end Driver
