/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Frontend
import LeanCFrontend.Pinned
import VerifiedCCSpec.Frontend.SystemFiles

/-!
# The intake of a frozen AST (docs/LVCC-COMPILE.md, *Frozen units*)

A frozen unit is a program the frontend elaborated in a pinned
environment (`include_c`'s `Embed.Included`: the program and its
`Pinned.Record`), compiled without its source (docs/design/IMAGE-CHECK.md,
section 5). Its intake is the source path's (`Driver.frontendSliceFull`)
as far as the AST suffices: the frontend's `WellTyped` checker, the
pruning of unused system-header definitions (`Slice.prune`, which also
drops the other names of the symbols it removes and the string literal
objects no kept definition designates, whatever the classification), the
checks of the definitions it removed (`prunedRefs`: `prunedHiddenRef`,
`prunedEmittedRef`), the checker again on the pruned unit, and the
intake's decision (`Compile.sourceCheck`).
The checks that need source text, tokens or the preprocessor are not run
(IMAGE-CHECK.md section 5, *Checks*), and neither is the elaboration:
that the program is the pinned elaboration's, under the manifest's
profile, is the inputs' account.

`Slice.prune` takes a classification of locations' files. A frozen unit's
is the **interim classification** (docs/design/IMAGE-CHECK.md, section 5), a
function of the manifest and the record alone, so it replays exactly:
the trusted definition `VerifiedCC.Frontend.SystemFiles.systemFiles`
(`VerifiedCCSpec/Frontend/SystemFiles.lean`, whose module docstring
states its rules), which this path runs as it is, so that a consumer
reducing the specification's intake of a frozen unit (`SystemFiles.intake`)
and this compile prune by the same files.
-/

namespace Driver.FrozenIntake

open LeanCFrontend

/-- The canonical text of a manifest (`Manifest.toJson.render`), whose
SHA-256 is the digest a record names (`Manifest.digest`). -/
def manifestText (m : Pinned.Manifest) : String := m.toJson.render

/-- The interim classification (`SystemFiles.systemFiles`), sorted: a view
for tests (tests/lean/FrozenTests.lean). A frozen unit's AST record keeps
the manifest and the pinned record, not this list, and its replay
computes the classification again (`pruned`). -/
def systemFiles (m : Pinned.Manifest) (r : Pinned.Record) : Array String :=
  (VerifiedCC.Frontend.SystemFiles.systemFiles m r).toArray.qsort (· < ·)

/-- A checker error with its location, where the checker gives one. -/
def checkMessage (e : Check.CheckError) : String :=
  match e.loc with
  | some l => s!"{l}: {e.msg}"
  | none => e.msg

/-- The frozen program `p` pruned (`intake`'s first part: the target, the
checker on `p`, and the pruning by the interim classification), without
the checks of the pruned unit. -/
def pruned (what : String) (m : Pinned.Manifest) (r : Pinned.Record) (p : Ast.Program) :
    Except String Ast.Program := do
  unless p.target == Target.x86_64_linux.name && Target.sameFacts m.target Target.x86_64_linux do
    throw s!"{what}: the program and the manifest must be for the target {Target.x86_64_linux.name} (the target the compiler and its theorems fix)"
  if let .error e := Check.checkWellTyped Target.x86_64_linux p then
    throw s!"{what}: the frontend's checker rejects the program ({checkMessage e})"
  -- `SystemFiles.isSystem m r`, with the list computed once.
  let sys := VerifiedCC.Frontend.SystemFiles.systemFiles m r
  return VerifiedCC.Frontend.Slice.prune sys.contains p

/-- The checks of a pruned unit `q` (`intake`'s last part): the checker
again, and the intake's decision. -/
def checkPruned (what : String) (q : Ast.Program) : Except String Unit := do
  if let .error e := Check.checkWellTyped Target.x86_64_linux q then
    throw s!"{what}: the frontend's checker rejects the unit after pruning its system-header definitions the reference scan found unused ({checkMessage e}); this is a bug in lean-cc's intake"
  if let .error e := VerifiedCC.Compile.sourceCheck q then throw (intakeMessage what e)

/-- The checks of the definitions the pruning removed from `p`, `q` the
pruned unit (`Driver.prunedRefRefusal?`: `prunedHiddenRef` and
`prunedEmittedRef`, with the source path's diagnostics; issue #1133):
they read the AST only. -/
def prunedRefs (what : String) (p q : Ast.Program) : Except String Unit :=
  match prunedRefRefusal? what p q with
  | some e => throw e
  | none => pure ()

/-- The post-intake unit of the frozen program `p` with the intake inputs
`m` and `r` (the module docstring), checked as the source path checks its
intake, or why it is not one. `what` names the program in diagnostics. -/
def intake (what : String) (m : Pinned.Manifest) (r : Pinned.Record) (p : Ast.Program) :
    Except String Ast.Program := do
  let q ← pruned what m r p
  prunedRefs what p q
  checkPruned what q
  return q

end Driver.FrozenIntake
