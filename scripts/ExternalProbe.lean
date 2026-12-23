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
    STATEMENT STATEMENT_MODULE PACKAGE_DIR BUILD_DIR OUT

and it checks, in the environment it imports from `THEOREM_MODULE` through
the search path Lake gives (`LEAN_PATH`), that:
* no module of that environment has two `.olean` files on the search path
  (so the environment imported here is the one the build resolved; Lake
  itself refuses to build a repository with a module of the same name as
  one of lvcc's, and this guards the import here as well);
* `THEOREM_MODULE`'s `.olean` lies in `BUILD_DIR` (the external
  repository's own build), and `THEOREM` is a theorem of it, with no
  universe parameters,
  whose type is exactly the constant `STATEMENT` (`Expr.const STATEMENT
  []`: not its unfolding, not an application), the test
  scripts/CheckStatementType.lean applies to a `Prop` statement;
* `STATEMENT` is a definition of type `Prop` of the module
  `STATEMENT_MODULE`, and the `.olean` that module was imported from lies
  in `PACKAGE_DIR`, this repository as the external one's Lake dependency,
  not in a module of the same name elsewhere on the search path;
* the theorem depends on no axioms beyond `propext`, `Classical.choice`
  and `Quot.sound`, the test scripts/CheckAxioms.lean applies.

On success it writes one line, `axioms: A,B,...` (sorted), to the file
`OUT`, which the checker records (not to stdout, where an imported
initializer may print), and exits 0; otherwise each failure on stderr,
prefixed `external-probe:`, and exits 1 (2 on a usage error).

With `--statement MODULES NAME...` (scripts/check-axioms.sh, for each
statement registered in scripts/main-external.txt) it checks only that each
NAME, in the environment of the comma-separated MODULES, is a definition of
type `Prop` with no universe parameters: the closed statement the external
check can compare (exit 1 otherwise).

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

/-- The `--statement` mode: each name a definition of a closed `Prop`. -/
unsafe def statementMode (mods : String) (names : List String) : IO UInt32 := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let imports := (mods.splitOn ",").toArray.map fun m => { module := m.toName }
  let env ← importModules imports {} (loadExts := true)
  let mut ok := true
  for s in names do
    match env.find? s.toName with
    | some (.defnInfo d) =>
      unless d.levelParams.isEmpty && d.type == .sort .zero do
        IO.eprintln s!"external-probe: {s} is not a definition of a closed Prop (its type is not Prop)"; ok := false
    | some _ => IO.eprintln s!"external-probe: {s} is not a definition"; ok := false
    | none => IO.eprintln s!"external-probe: {s} not found in {mods}"; ok := false
  return if ok then 0 else 1

unsafe def main (args : List String) : IO UInt32 := do
  if let "--statement" :: mods :: names@(_ :: _) := args then
    return ← statementMode mods names
  let [thmMod, thm, stmt, stmtMod, pkg, buildDir, outFile] := args
    | IO.eprintln "usage: ExternalProbe THEOREM_MODULE THEOREM STATEMENT STATEMENT_MODULE PACKAGE_DIR BUILD_DIR OUT"
      return 2
  let thmMod := thmMod.toName; let thmN := thm.toName
  let stmtN := stmt.toName; let stmtMod := stmtMod.toName
  if thmMod.isAnonymous || thmN.isAnonymous || stmtN.isAnonymous || stmtMod.isAnonymous then
    IO.eprintln "external-probe: an empty name"; return 2
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := thmMod }] {} (loadExts := true)
  let modOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)
  let modStr (n : Name) : String := ((modOf n).map toString).getD "no module"
  let mut ok := true
  -- One .olean per imported module on the search path.
  let sp ← searchPathRef.get
  for m in env.header.moduleNames do
    let mut found : Array System.FilePath := #[]
    for d in sp do
      let f := modToFilePath d m "olean"
      if ← f.pathExists then
        -- A directory on the search path twice is one file.
        let c ← canonical f
        unless found.contains c do found := found.push c
    if found.size > 1 then
      IO.eprintln s!"external-probe: module {m} has {found.size} .olean files on the search path: {found}"; ok := false
  -- The theorem's module is the repository's own build's.
  let bDir ← try canonical buildDir catch _ => pure (System.FilePath.mk "")
  let tOlean ← try canonical (← findOLean thmMod) catch _ => pure (System.FilePath.mk "")
  unless !bDir.toString.isEmpty && !tOlean.toString.isEmpty && inside bDir tOlean do
    IO.eprintln s!"external-probe: {thmMod} was imported from {tOlean}, not from the repository's build {buildDir}"
    ok := false
  -- The theorem: of its module, exactly the statement constant.
  match env.find? thmN with
  | some (.thmInfo t) =>
    unless modOf thmN == some thmMod do
      IO.eprintln s!"external-probe: {thmN} is declared in {modStr thmN}, not {thmMod}"; ok := false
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
    IO.eprintln s!"external-probe: {stmtN} is declared in {modStr stmtN}, not {stmtMod}"; ok := false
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
      IO.FS.writeFile outFile s!"axioms: {",".intercalate names.toList}\n"
  return if ok then 0 else 1
