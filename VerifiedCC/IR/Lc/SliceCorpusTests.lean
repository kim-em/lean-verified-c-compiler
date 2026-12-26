/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.LowerTests

/-!
# The intake corpus through the lowering

Every program of `tests/intake/accept` satisfies `Typed` and lowers to a
well-formed unit (`Lc.Ok`) whose symbols are the C semantics'
(`C.unitSyms`), and every program of `tests/intake/reject` is rejected,
but for the exclusions `checkSlice` lists (directives, driver-only
markers, `profileOnly`). Read while this module
elaborates: it is the root of lakefile.toml's `IntakeFixtureTests`, whose
inputs are those files (issue #1109). No module of the `VerifiedCC`
library imports it.
-/

namespace VerifiedCC.IR.Lc.SliceCorpusTests

open LeanCFrontend VerifiedCC.IR VerifiedCC.Compile VerifiedCC.IR.Lc.LowerTests

/-- The fixtures the driver's frontend profile refuses whose tree, elaborated
without it, is in the slice. -/
def profileOnly : List String := ["atomic-lock-free.c", "atomic-struct.c", "nested-tag-va-start-body.c",
  "nested-tag-va-start.c"]

/-- Whether `checkSlice` leaves `src` to the driver's harness: it has a
line `hasDirective` takes for a preprocessing directive; or it has the
marker `expect: slice.member-align` (in either directory); or, in
tests/intake/reject, `expect: slice.case-range` or
`expect: slice.placement-attribute`. tests/run.sh's driver loops read
only the top-level `*.c` of each directory, so a file of this kind
nested deeper is tested by neither (issue #1130). The verdict depends on
the file's contents only, not its path, as the `input_dir` trace does
(lakefile.toml). -/
def driverOnly (src : String) (accept : Bool) : Bool :=
  let has (m : String) := (src.splitOn m).length > 1
  hasDirective src || has "expect: slice.member-align" ||
    (!accept && (has "expect: slice.case-range" || has "expect: slice.placement-attribute" ||
      has "expect: slice.volatile-designator"))

/-- Over the C files under tests/intake/accept and tests/intake/reject,
at any depth: every accepted program is `Typed` and lowers to a unit
that is `Lc.Ok` with the C symbols; every rejected one fails to parse or
elaborate, or the lowering refuses it (`.rejected`). Skipped: the files
`driverOnly` leaves to the driver, and `profileOnly`'s four files. An
exception fails the build. -/
def checkSlice : IO PUnit := do
  let dir : System.FilePath := "tests/intake"
  for (sub, accept) in [("accept", true), ("reject", false)] do
    let cs ← cFilesUnder (dir / sub)
    if cs.isEmpty then throw (IO.userError s!"no C files in {dir / sub}")
    for f in cs do
      let src ← IO.FS.readFile f
      -- The driver's tests (`driverOnly`): `parse` reads the text without
      -- a preprocessor, so a program with a preprocessing directive
      -- (`#include`, `#define`, `#if`, ...) is the driver's, which
      -- preprocesses it. So is a program the driver refuses on the
      -- syntax tree, before the intake (`Driver.alignedMemberAt`); a
      -- rejection the driver makes before elaboration
      -- (`Driver/CaseRange.lean`: the frontend drops the label, so the
      -- elaborated program is in the slice); and one it makes from the
      -- source tokens, of an attribute the frontend discards
      -- (`Driver/PlacementAttr.lean`); and the designator guard of an
      -- automatic volatile object's initialiser (`Driver.VolInit`), a
      -- source-path guard on an object the intake admits since the third
      -- volatile flip. tests/run.sh's loops read only the
      -- top level of tests/intake/{accept,reject}, so such a file nested
      -- deeper is tested by neither (issue #1130).
      if driverOnly src accept then continue
      -- Nor one the driver's frontend profile refuses during elaboration,
      -- before the slice check, whose unprofiled tree is in the slice
      -- (`Driver/Frontend.lean`, `frontendProfile`: a folded
      -- `__atomic_is_lock_free` is in the slice once elaborated, and so
      -- is atomic-struct.c's tree, whose one `_Atomic` is an unused
      -- external declaration that the slice check does not see, and
      -- nested-tag-va-start-body.c's and nested-tag-va-start.c's, whose
      -- tag in `va_start`'s dropped second operand the elaborated tree
      -- no longer has). The
      -- other profile fixtures that reach `parse` (no `#include`) and
      -- elaborate are still checked to be rejected.
      -- Only the four files of that name directly in tests/intake/reject, which
      -- lakefile.toml's `input_file`s name (a rename fails their build).
      if !accept && profileOnly.any (f == dir / sub / ·) then continue
      match parse src with
      | .error e =>
        -- A program the frontend rejects is not a test of the lowering.
        if accept then throw (IO.userError s!"{f}: {e}")
      | .ok p₀ =>
        -- Pruned with no system header (see `Slice.prune`).
        let p := Frontend.Slice.prune (fun _ => false) p₀
        match lower p, accept with
        | .ok u, true =>
          unless Frontend.Typed p do throw (IO.userError s!"{f}: not Typed")
          unless Lc.Ok u do throw (IO.userError s!"{f}: lowered to a unit that is not Lc.Ok")
          unless u.syms.map (fun r => (r.name, r.internal)) == cSyms p do
            throw (IO.userError s!"{f}: the lowered symbols are not the C semantics' symbols")
        | .error e, true => throw (IO.userError s!"{f}: not lowered: {reprStr e}")
        | .ok _, false => throw (IO.userError s!"{f}: a reject fixture lowered (the lowering accepted it)")
        | .error (.rejected _), false => pure ()
        | .error e, false => throw (IO.userError s!"{f}: not rejected: {reprStr e}")

#eval checkSlice

end VerifiedCC.IR.Lc.SliceCorpusTests
