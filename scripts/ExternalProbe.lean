/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean

/-!
The probe of an external proof of one of this repository's statements
(docs/design/EXTERNAL-PROOFS.md). scripts/tracker/external-check.py runs
it in the external repository's Lake environment, after building that
repository, as

  lake env lean --run scripts/ExternalProbe.lean THEOREM_MODULE THEOREM
    STATEMENT STATEMENT_MODULE PACKAGE_DIR

and it checks, in the environment `THEOREM_MODULE` imports, that:
* `THEOREM` is a theorem of `THEOREM_MODULE`, with no universe parameters,
  whose type is exactly the constant `STATEMENT` (`Expr.const STATEMENT
  []`: not its unfolding, not an application), the test
  scripts/CheckStatementType.lean applies to a `Prop` statement;
* `STATEMENT` is a definition of type `Prop` of the module
  `STATEMENT_MODULE`, and the `.olean` that module was imported from lies
  in `PACKAGE_DIR`, this repository as the external one's Lake dependency,
  not in a module of the same name elsewhere on the search path;
* the theorem depends on no axioms beyond `propext`, `Classical.choice`
  and `Quot.sound`, the test scripts/CheckAxioms.lean applies.

On success it prints one line, `axioms: A,B,...` (sorted), which the
checker records, and exits 0; otherwise each failure on stderr, prefixed
`external-probe:`, and exits 1 (2 on a usage error).

That the statement is this repository's statement *as it is now* is not
checked here: the checker compares the statement's dependency listing
(scripts/StatementDeps.lean) with the committed golden file.
-/

open Lean

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `p`, made absolute and with `.`/`..` and symlinks resolved. -/
def canonical (p : System.FilePath) : IO System.FilePath :=
  IO.FS.realPath p

/-- Whether `p` lies strictly inside the directory `dir` (both canonical). -/
def inside (dir p : System.FilePath) : Bool :=
  let d := dir.toString
  let d := if d.endsWith "/" then d else d ++ "/"
  p.toString.startsWith d

unsafe def main (args : List String) : IO UInt32 := do
  let [thmMod, thm, stmt, stmtMod, pkg] := args
    | IO.eprintln "usage: ExternalProbe THEOREM_MODULE THEOREM STATEMENT STATEMENT_MODULE PACKAGE_DIR"; return 2
  let thmMod := thmMod.toName; let thmN := thm.toName
  let stmtN := stmt.toName; let stmtMod := stmtMod.toName
  if thmMod.isAnonymous || thmN.isAnonymous || stmtN.isAnonymous || stmtMod.isAnonymous then
    IO.eprintln "external-probe: an empty name"; return 2
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := thmMod }] {} (loadExts := true)
  let modOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)
  let mut ok := true
  -- The theorem: of its module, exactly the statement constant.
  match env.find? thmN with
  | some (.thmInfo t) =>
    unless modOf thmN == some thmMod do
      IO.eprintln s!"external-probe: {thmN} is declared in {modOf thmN}, not {thmMod}"; ok := false
    unless t.levelParams.isEmpty do
      IO.eprintln s!"external-probe: {thmN} has universe parameters {t.levelParams}"; ok := false
    unless t.type == .const stmtN [] do
      IO.eprintln s!"external-probe: the type of {thmN} is not exactly the constant {stmtN}"; ok := false
  | some _ => IO.eprintln s!"external-probe: {thmN} is not a theorem"; ok := false
  | none => IO.eprintln s!"external-probe: {thmN} not found in {thmMod}"; ok := false
  -- The statement: a definition of a Prop, of this repository's module.
  match env.find? stmtN with
  | some (.defnInfo d) =>
    unless d.levelParams.isEmpty && d.type == .sort .zero do
      IO.eprintln s!"external-probe: {stmtN} is not a definition of a Prop"; ok := false
  | some _ => IO.eprintln s!"external-probe: {stmtN} is not a definition"; ok := false
  | none => IO.eprintln s!"external-probe: {stmtN} not found"; ok := false
  unless modOf stmtN == some stmtMod do
    IO.eprintln s!"external-probe: {stmtN} is declared in {modOf stmtN}, not {stmtMod}"; ok := false
  -- The module's .olean, as the import found it, is the dependency's.
  let pkgDir ← try canonical pkg catch _ => pure (System.FilePath.mk "")
  if pkgDir.toString.isEmpty then
    IO.eprintln s!"external-probe: no package directory {pkg}"; ok := false
  else
    let olean ← try canonical (← findOLean stmtMod) catch e =>
      IO.eprintln s!"external-probe: no .olean of {stmtMod}: {e}"; pure (System.FilePath.mk "")
    unless olean.toString.isEmpty || inside pkgDir olean do
      IO.eprintln s!"external-probe: {stmtMod} was imported from {olean}, outside the package {pkgDir}"; ok := false
    if olean.toString.isEmpty then ok := false
  -- The axioms.
  if env.contains thmN then
    let (axs, _) ← (collectAxioms thmN : CoreM (Array Name)).toIO
      { fileName := "<external-probe>", fileMap := default } { env }
    for a in axs do
      unless standardAxioms.contains a do
        IO.eprintln s!"external-probe: {thmN} depends on non-standard axiom {a}"; ok := false
    if ok then
      let names := (axs.map toString).qsort (· < ·)
      IO.println s!"axioms: {",".intercalate names.toList}"
  return if ok then 0 else 1
