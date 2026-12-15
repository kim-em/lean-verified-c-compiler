/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean

/-!
The specification imports nothing from the compiler (PLAN.md,
*Components*; docs/TRUST.md). Every module in the import closure of the
modules named on the command line (`scripts/spec-imports.sh` names the
library's root and every module of `VerifiedCCSpec/`) is owned by the
specification or by a declared dependency, judged by where its `.olean`
was found (PR #96's first review: an allowlist of owners, not a denylist
of the other libraries, so a library added to this repository later is
refused too):
* the toolchain's library (`Init`, `Std`, `Lean`);
* a directory given by `--dep=DIR` (`spec-imports.sh`: the package
  directory of each package of `lake-manifest.json`);
* a build directory given by `--own=DIR:ROOT,...`, for a module whose
  root is one of the `ROOT`s (`spec-imports.sh`: this repository's
  build, root `VerifiedCCSpec`).
Any other module (another root of this repository's build, or a file
from nowhere declared) fails the check. The closure is the elaborated
environment's, so the check is transitive and independent of how the
import lines are spelled.

With `--root=R`, every module named is also in the import closure of `R`
alone (the library's root imports all of the specification, so building
it builds all of it).

Usage: `lake env lean --run scripts/SpecImports.lean [--dep=DIR]...
[--own=DIR:ROOT,...]... [--root=R] MODULE...`
-/

open Lean

/-- `p` with a trailing `/`, so that a prefix test is a directory test. -/
def asDir (p : String) : String := if p.endsWith "/" then p else p ++ "/"

unsafe def main (args : List String) : IO UInt32 := do
  let (opts, mods) := args.partition (·.startsWith "--")
  if mods.isEmpty then IO.eprintln "usage: SpecImports [--dep=DIR]... [--own=DIR:ROOT,...]... [--root=R] MODULE..."; return 2
  let mut deps : Array String := #[]
  let mut owns : Array (String × List Name) := #[]
  let mut root : Option Name := none
  for o in opts do
    if let some d := o.dropPrefix? "--dep=" then
      deps := deps.push (asDir (← IO.FS.realPath d.toString).toString)
    else if let some v := o.dropPrefix? "--own=" then
      let [d, rs] := v.toString.splitOn ":" | IO.eprintln s!"spec-imports: malformed {o}"; return 2
      let roots := (rs.splitOn ",").filter (· ≠ "") |>.map (·.toName)
      if roots.isEmpty then IO.eprintln s!"spec-imports: malformed {o}"; return 2
      owns := owns.push (asDir (← IO.FS.realPath d).toString, roots)
    else if let some r := o.dropPrefix? "--root=" then
      root := some r.toString.toName
    else IO.eprintln s!"spec-imports: unknown option {o}"; return 2
  let sysroot ← findSysroot
  initSearchPath sysroot
  let toolchain := asDir (← IO.FS.realPath (sysroot / "lib" / "lean")).toString
  let imports := mods.toArray.map fun m => { module := m.toName }
  let env ← importModules imports {}
  let mut ok := true
  for m in env.header.moduleNames do
    let path ← try pure (some (← IO.FS.realPath (← findOLean m)).toString) catch _ => pure none
    let some path := path
      | IO.eprintln s!"FAIL spec-imports: the .olean of {m}, in the specification's import closure, is not found"; ok := false; continue
    if path.startsWith toolchain || deps.any (path.startsWith ·) then continue
    match owns.find? (path.startsWith ·.1) with
    | some (_, roots) =>
      unless roots.contains m.getRoot do
        IO.eprintln s!"FAIL spec-imports: the specification's import closure contains {m}, which is not the specification's (roots {roots})"; ok := false
    | none =>
      IO.eprintln s!"FAIL spec-imports: the specification's import closure contains {m} ({path}), from no declared dependency"; ok := false
  if let some r := root then
    let renv ← importModules #[{ module := r }] {}
    for m in mods do
      unless renv.header.moduleNames.contains m.toName do
        IO.eprintln s!"FAIL spec-imports: {r} does not import {m}"; ok := false
  if ok then
    IO.println s!"spec-imports: the specification ({mods.length} modules) imports only itself and its declared dependencies{if root.isSome then ", and its root imports all of it" else ""}"
    return 0
  return 1
