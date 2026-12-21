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
  /-- The address of a function with external linkage in a PIC compile,
  or, at `--check-image` of a shared object, taken by one of its C units
  (`FnAddr.sharedRefusal`; a driver `-shared` link takes PIC units only,
  whose compiles refused it already) (`Driver.FnAddr`;
  docs/design/CODE-MODELS.md §10). -/
  | fnAddrPic
  /-- The address of a function the unit only declares, with external
  linkage, in a non-PIE compile, or, in a dynamically linked non-PIE
  executable, of a function no kept lean-cc C unit of the link defines,
  at its checked link (not one outside the check's scope,
  `Build.uncheckedReason`) or `--check-image` (`Driver.FnAddr`;
  docs/design/CODE-MODELS.md §2). -/
  | fnAddrNoPie
  /-- GNU `__alignof__` of an expression that may designate a function
  declared `aligned` above 1, which the pinned frontend folds to 1 when it
  does (`Driver.GnuFold`, issue #980). Lifted with the frontend's fix. -/
  | alignofFunction
  /-- GNU `__alignof__` of an indirection through a cast of an assignment's
  result, which the pinned frontend may fold to a value other than GCC's
  (`Driver.GnuFold`, issue #980). Lifted with the frontend's fix. -/
  | alignofAssign
  /-- A statement expression whose last block item may be a declaration
  GCC skips, in an operand whose type is observed (`sizeof`, an alignof,
  `typeof`, `_Generic`), which the pinned frontend types `void`
  (`Driver.GnuFold`, issue #980). Lifted with the frontend's fix. -/
  | stmtExprDecl
  /-- A statement expression that ends in an attribute statement after an
  expression statement, in an operand whose type is observed, which the
  pinned frontend types as the expression, where GCC gives `void`
  (`Driver.GnuFold`, issue #997). Lifted with the frontend's fix. -/
  | stmtExprAttr
  /-- A GNU `__alignof__` or `__alignof` whose operand has a comma
  (`Driver.AlignofComma`): the pinned frontend folds the alignment of a
  comma expression from its right operand only, where GCC gives another
  value. A temporary guard, broader than the defect, until the frontend
  fix lands. -/
  | alignofComma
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
  | .fnAddrPic => "fn-addr-pic"
  | .fnAddrNoPie => "fn-addr-nopie"
  | .alignofFunction => "alignof-function"
  | .alignofAssign => "alignof-assign"
  | .stmtExprDecl => "stmt-expr-decl"
  | .stmtExprAttr => "stmt-expr-attr"
  | .alignofComma => "alignof-comma"

/-- The refusal `lean-cc: LOC: BEFOREoutside the verified subsetAFTER
[driver.CODE]`, for the file or position `loc`. -/
def subsetRefusal (code : RefusalCode) (loc before after : String) : String :=
  s!"lean-cc: {loc}: {before}outside the verified subset{after} [driver.{code.name}]"

end Driver
