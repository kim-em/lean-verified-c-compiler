/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean

/-!
The probe of an external proof of one of this repository's statements
(docs/design/EXTERNAL-PROOFS.md). scripts/tracker/external-check.py runs
it with the external repository's toolchain, after building that
repository, as

  lean --run scripts/ExternalProbe.lean THEOREM_MODULE THEOREM STATEMENT
    STATEMENT_MODULE PACKAGE_DIR BUILD_DIR ARTS OUT DEP_DIRS

where `ARTS` is a JSON object, module name to artifacts, of the
artifacts the build resolved for `THEOREM_MODULE` and each module it
imports, transitively, private imports included (`lake query +M:setup`'s
import artifacts, and `+M:importAllArts` for the module itself). The
probe imports
`THEOREM_MODULE` from exactly those artifacts, and the toolchain's own
modules from the toolchain (no other search path), constants only (no
environment extension is loaded, no initializer runs), so it sees the
declarations the build made, and checks there that:
* `THEOREM_MODULE`'s `.olean` lies in `BUILD_DIR` (the external
  repository's own build), and `THEOREM` is a theorem of it, with no
  universe parameters, whose type is exactly the constant `STATEMENT`
  (`Expr.const STATEMENT []`: not its unfolding, not an application), the
  test scripts/CheckStatementType.lean applies to a `Prop` statement;
* `STATEMENT` is a definition of type `Prop`, with no universe parameters,
  of the module `STATEMENT_MODULE`, whose `.olean` lies in `PACKAGE_DIR`
  (this repository as the external one's Lake dependency);
* the kernel accepts, again, every declaration the theorem depends on
  that is not this repository's or the toolchain's: those of the modules
  outside the imports of the modules in `PACKAGE_DIR` and of the
  toolchain's (`Lean.Kernel.Environment.replay`, onto an environment of
  those imports only). A build can skip the kernel's check
  (`debug.skipKernelTC`, in the source or the Lake configuration, or an
  artifact restored from a build that did); this repository's own
  modules, at the pinned commit, are built with its own configuration;
  each module those imports, if not the toolchain's, must come from
  `PACKAGE_DIR` or one of `DEP_DIRS` (`:`-separated: the checkouts of this
  repository's pinned dependencies), not from another package that
  supplies a module of the same name;
* the theorem depends on no axioms beyond `propext`, `Classical.choice`
  and `Quot.sound`, the test scripts/CheckAxioms.lean applies.

On success it writes one line, `axioms: A,B,...` (sorted), to the file
`OUT`, which the checker records (not to stdout, where an imported
initializer may print), and exits 0. A failed check prints its reason on
stderr, prefixed `external-probe:`, and exits 1; a usage error exits 2.
Anything else (a module that does not import, an unreadable file) ends
in an uncaught exception, which the checker counts as its own trouble.

With `--statement MODULE NAME [MODULE NAME...]` (scripts/check-axioms.sh,
for each statement registered in scripts/main-external.txt) it checks
only that each NAME, in the environment of the MODULEs (on the search
path Lean is given), is a definition of type `Prop` with no universe
parameters, declared in its MODULE: the closed statement of that module
the external check can compare (exit 1 otherwise).

That the statement is this repository's statement *as it is now* is not
checked here: the checker records the statement's dependency listing
(scripts/StatementDeps.lean), and the tracker's page compares it with the
committed golden file of the page's revision.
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

/-- Why the definition `d` is not a closed `Prop` (none if it is). -/
def notClosedProp (d : DefinitionVal) : Option String :=
  if d.type != .sort .zero then some "its type is not Prop"
  else if !d.levelParams.isEmpty then some s!"it has universe parameters {d.levelParams}"
  else none

/-- The `--statement` mode: each name a definition of a closed `Prop` of
its module. -/
unsafe def statementMode (pairs : List String) : IO UInt32 := do
  let rec split : List String → Option (List (Name × Name))
    | m :: n :: rest => ((m.toName, n.toName) :: ·) <$> split rest
    | [] => some []
    | _ => none
  let some pairs := split pairs
    | IO.eprintln "usage: ExternalProbe --statement MODULE NAME [MODULE NAME...]"; return 2
  if pairs.any (fun (m, n) => m.isAnonymous || n.isAnonymous) then
    IO.eprintln "external-probe: an empty name"; return 2
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let imports := (pairs.map (·.1)).eraseDups.toArray.map fun m => { module := m }
  let env ← importModules imports {} (loadExts := true)
  let modOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)
  let mut ok := true
  for (m, s) in pairs do
    match env.find? s with
    | some (.defnInfo d) =>
      if let some why := notClosedProp d then
        IO.eprintln s!"external-probe: {s} is not a definition of a closed Prop ({why})"; ok := false
      unless modOf s == some m do
        IO.eprintln s!"external-probe: {s} is declared in {((modOf s).map toString).getD "no module"}, not {m}"
        ok := false
    | some _ => IO.eprintln s!"external-probe: {s} is not a definition"; ok := false
    | none => IO.eprintln s!"external-probe: {s} not found in {m}"; ok := false
  return if ok then 0 else 1

/-- The constants the constant `root` depends on, transitively, that are
declared in a module `mine` marks, with the constructors and type
formers of each inductive type among them (the kernel's replay of an
inductive type needs them). -/
def ownClosure (env : Environment) (mine : ModuleIdx → Bool) (root : Name) :
    Except String (Std.HashMap Name ConstantInfo) := Id.run do
  let mut todo : Array Name := #[root]
  let mut seen : NameSet := {}
  let mut out : Std.HashMap Name ConstantInfo := {}
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some i := env.getModuleIdxFor? n | continue
    unless mine i do continue
    let some ci := env.find? n | return .error s!"{n} is not in the environment"
    out := out.insert n ci
    for c in ci.getUsedConstantsAsSet do todo := todo.push c
    match ci with
    | .inductInfo v => todo := todo ++ v.all.toArray ++ v.ctors.toArray
    | .ctorInfo v => todo := todo.push v.induct
    | .recInfo v => todo := todo ++ v.all.toArray
    | _ => pure ()
  return .ok out

unsafe def main (args : List String) : IO UInt32 := do
  if let "--statement" :: pairs@(_ :: _) := args then
    return ← statementMode pairs
  let [thmMod, thm, stmt, stmtMod, pkg, buildDir, artsFile, outFile, depDirs] := args
    | IO.eprintln "usage: ExternalProbe THEOREM_MODULE THEOREM STATEMENT STATEMENT_MODULE PACKAGE_DIR BUILD_DIR ARTS OUT DEP_DIRS"
      return 2
  let thmMod := thmMod.toName; let thmN := thm.toName
  let stmtN := stmt.toName; let stmtMod := stmtMod.toName
  if thmMod.isAnonymous || thmN.isAnonymous || stmtN.isAnonymous || stmtMod.isAnonymous then
    IO.eprintln "external-probe: an empty name"; return 2
  let arts ← IO.ofExcept <| (Json.parse (← IO.FS.readFile artsFile)) >>= fromJson? (α := NameMap ImportArtifacts)
  -- The toolchain's modules from the toolchain; every other from Lake's.
  -- The constants only: no environment extension is loaded and no
  -- initializer runs (the checks read declarations, and a module's
  -- initializer may need native libraries the probe does not load).
  searchPathRef.set (← getBuiltinSearchPath (← getBuildDir))
  let env ← importModules #[{ module := thmMod }] {} (arts := arts)
  let modOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)
  let modStr (n : Name) : String := ((modOf n).map toString).getD "no module"
  -- The .olean a module was imported from, canonical (none: the toolchain's).
  let oleanOf (m : Name) : IO (Option System.FilePath) := do
    match (arts.find? m).bind (·.olean?) with
    | some f => return some (← canonical f)
    | none => return none
  let mut ok := true
  -- The theorem's module is the repository's own build's.
  let bDir ← canonical buildDir
  let tOlean ← oleanOf thmMod
  unless !bDir.toString.isEmpty && tOlean.any (inside bDir ·) do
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
  -- The statement: a definition of a closed Prop, of this repository's module.
  match env.find? stmtN with
  | some (.defnInfo d) =>
    if let some why := notClosedProp d then
      IO.eprintln s!"external-probe: {stmtN} is not a definition of a closed Prop ({why})"; ok := false
  | some _ => IO.eprintln s!"external-probe: {stmtN} is not a definition"; ok := false
  | none => IO.eprintln s!"external-probe: {stmtN} not found"; ok := false
  unless modOf stmtN == some stmtMod do
    IO.eprintln s!"external-probe: {stmtN} is declared in {modStr stmtN}, not {stmtMod}"; ok := false
  -- The module's .olean, as the build resolved it, is the dependency's.
  let pkgDir ← canonical pkg
  if pkgDir.toString.isEmpty then
    IO.eprintln s!"external-probe: no package directory {pkg}"; ok := false
  else
    let sOlean ← oleanOf stmtMod
    unless sOlean.any (inside pkgDir ·) do
      IO.eprintln s!"external-probe: {stmtMod} was imported from {sOlean}, not from the package {pkgDir}"; ok := false
  unless ok do return 1
  -- The kernel's check, again, of what the theorem depends on outside
  -- this repository and the toolchain: the trusted modules are the
  -- package's and the toolchain's, with all they import.
  let names := env.header.moduleNames
  let idx : Std.HashMap Name Nat := names.foldl (init := {}) fun m n => m.insert n m.size
  let mut trusted : Array Bool := Array.replicate names.size false
  let mut todo : Array Nat := #[]
  for i in [0:names.size] do
    let o ← oleanOf names[i]!
    if o.all (inside pkgDir ·) then todo := todo.push i
  while h : todo.size > 0 do
    let i := todo[todo.size - 1]
    todo := todo.pop
    if trusted[i]! then continue
    trusted := trusted.set! i true
    for imp in env.header.moduleData[i]!.imports do
      if let some j := idx[imp.module]? then todo := todo.push j
  let tLib ← canonical (← getLibDir (← getBuildDir))
  let mut allowed := #[pkgDir, tLib]
  for d in depDirs.splitOn ":" do
    unless d.isEmpty do allowed := allowed.push (← canonical d)
  for i in [0:names.size] do
    if trusted[i]! then
      if let some o ← oleanOf names[i]! then
        if inside bDir o then
          IO.eprintln s!"external-probe: {names[i]!}, which this repository's modules import, is the repository's build's"
          return 1
        -- A root the toolchain has is the toolchain's alone: the listing
        -- reads those modules from the toolchain.
        let root := names[i]!.getRoot.toString
        if (← (tLib / root).pathExists) || (← (tLib / (root ++ ".olean")).pathExists) then
          unless inside tLib o do
            IO.eprintln (s!"external-probe: {names[i]!}, which this repository's modules import, is from {o}, " ++
              s!"not from the toolchain, whose root {root} it is under")
            return 1
        unless allowed.any (inside · o) do
          IO.eprintln (s!"external-probe: {names[i]!}, which this repository's modules import, is from {o}, " ++
            "not from this repository, its pinned dependencies or the toolchain")
          return 1
  if trusted[idx[thmMod]?.getD 0]! then
    IO.eprintln s!"external-probe: {thmMod} is imported by this repository's modules"; return 1
  let own ← match ownClosure env (fun i => !trusted[i.toNat]!) thmN with
    | .ok m => pure m
    | .error e => IO.eprintln s!"external-probe: {e}"; return 1
  let base ← importModules ((List.range names.size).filter (trusted[·]!) |>.toArray.map fun i =>
    { module := names[i]! }) {} (arts := arts)
  if let some n := (own.toList.map (·.1)).find? (base.contains ·) then
    IO.eprintln s!"external-probe: {n} is both the repository's and this repository's"; return 1
  try
    discard <| base.toKernelEnv.replay own
  catch e =>
    IO.eprintln s!"external-probe: the kernel rejects a declaration {thmN} depends on: {" ".intercalate (e.toString.splitOn "\n")}"; return 1
  -- The axioms.
  let (axs, _) ← (collectAxioms thmN : CoreM (Array Name)).toIO
    { fileName := "<external-probe>", fileMap := default } { env }
  for a in axs do
    unless standardAxioms.contains a do
      IO.eprintln s!"external-probe: {thmN} depends on non-standard axiom {a}"; ok := false
  if ok then
    let names := (axs.map toString).qsort (· < ·)
    IO.FS.writeFile outFile s!"axioms: {",".intercalate names.toList}\n"
  return if ok then 0 else 1
