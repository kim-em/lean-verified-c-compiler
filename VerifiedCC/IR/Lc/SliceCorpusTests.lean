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
def profileOnly : List String := ["atomic-lock-free.c", "atomic-struct.c"]

/-- Lower every accepted program (well formed, with the C symbols) and
reject every rejected one (a frontend error or the intake's refusal),
of the C files under tests/intake/accept and tests/intake/reject at any
depth; an exception fails the build. Skipped: a file with a
preprocessing directive or a driver-only `expect:` marker (left to
tests/run.sh's driver loops, which read the top level of each directory
only), and `profileOnly`'s two files. -/
def checkSlice : IO PUnit := do
  let dir : System.FilePath := "tests/intake"
  for (sub, accept) in [("accept", true), ("reject", false)] do
    let cs ← cFilesUnder (dir / sub)
    if cs.isEmpty then throw (IO.userError s!"no C files in {dir / sub}")
    for f in cs do
      let src ← IO.FS.readFile f
      -- `parse` reads the text without a preprocessor: a program with a
      -- preprocessing directive (`#include`, `#define`, `#if`, ...) is
      -- the driver's test (`tests/run.sh`, at the top level of each
      -- directory), which preprocesses it.
      if hasDirective src then continue
      -- So is a program the driver refuses on the syntax tree, before the
      -- intake (`Driver.alignedMemberAt`).
      if (src.splitOn "expect: slice.member-align").length > 1 then continue
      -- A rejection the driver makes before elaboration is not the
      -- intake's (`Driver/CaseRange.lean`: the frontend drops the label,
      -- so the elaborated program is in the slice).
      if !accept && (src.splitOn "expect: slice.case-range").length > 1 then continue
      -- Nor one the driver makes from the source tokens, of an attribute
      -- that the frontend discards (`Driver/PlacementAttr.lean`): the
      -- elaborated program no longer shows it, so lowering cannot check
      -- the expected diagnostic, which the driver's harness does.
      if !accept && (src.splitOn "expect: slice.placement-attribute").length > 1 then continue
      -- Nor one the driver's frontend profile refuses during elaboration,
      -- before the slice check, whose unprofiled tree is in the slice
      -- (`Driver/Frontend.lean`, `frontendProfile`: a folded
      -- `__atomic_is_lock_free` is in the slice once elaborated, and so
      -- is atomic-struct.c's tree, whose one `_Atomic` is an unused
      -- external declaration that the slice check does not see). The
      -- other profile fixtures that reach `parse` (no `#include`) and
      -- elaborate are still checked to be rejected.
      -- Only the two files of that name directly in tests/intake/reject, which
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
        | .ok _, false => throw (IO.userError s!"{f}: lowered, but outside the slice")
        | .error (.rejected _), false => pure ()
        | .error e, false => throw (IO.userError s!"{f}: not rejected: {reprStr e}")

#eval checkSlice

end VerifiedCC.IR.Lc.SliceCorpusTests
