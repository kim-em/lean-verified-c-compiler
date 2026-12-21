/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Frozen

/-!
# `vcc-frozen-fixture`: frozen-AST inputs for tests/driver/frozen-ast.sh and image-ast.sh, and system files for scripts/intake-lean-h.py

`vcc-frozen-fixture MANIFEST FILE OUT` elaborates the primary file `FILE`
(a path in the manifest's source root) in the pinned environment of
`MANIFEST` with `LeanCFrontend.Pinned.run`, the elaboration `include_c`
runs, and writes the same kinds of inputs `include_c` gives (`include_c`
also compares the result with the package's expected record and a
second elaboration, `Pinned.checked`, which this tool does not: it
writes documents for an absent or stale expected record too), that is,
what `lean-cc --compile-frozen` takes: the program's canonical encoding
(`OUT.ast.json`, `Driver.Frozen.roundTrip`: refused unless it decodes to
the program itself, so a fixture never stands for another program) and the pinned record
(`OUT.record.json`, `Pinned.Record.render`). A test tool only: it stands in
for a Lean package's `include_c`, whose `Embed.Included` is the same
program and record. It serves the test fixtures' manifests, which have no
`toolchain` root: it binds the roots with `Pinned.load` and no toolchain
directory, which `include_c` supplies (the Lean sysroot) and this tool
does not.

`vcc-frozen-fixture --tag NAMESPACE ROOT PATH` prints `Driver.Frozen.tagOf`
of the three, for tests that build a record the compile refuses to
write (a C23 manifest's).

`vcc-frozen-fixture --system-files MANIFEST RECORD` prints the system
files of the pinned record `RECORD` under `MANIFEST` (refused unless the
record names that manifest), one per line
(`Driver.FrozenIntake.systemFiles`, the classification the frozen
intake prunes by), for scripts/intake-lean-h.py.
-/

open LeanCFrontend

def main (args : List String) : IO UInt32 := do
  if let ["--tag", ns, root, path] := args then
    IO.println (Driver.Frozen.tagOf ns root path); return 0
  if let ["--system-files", manifest, record] := args then
    let m ← match Pinned.Manifest.parse (← IO.FS.readFile manifest) with
      | .ok m => pure m
      | .error e => IO.eprintln s!"{manifest}: {e}"; return 1
    let r ← match Pinned.Record.parse (← IO.FS.readFile record) with
      | .ok r => pure r
      | .error e => IO.eprintln s!"{record}: {e}"; return 1
    unless r.manifest == m.digest do
      IO.eprintln s!"{record}: the pinned record names the manifest {r.manifest}, not {manifest} ({m.digest})"; return 1
    for f in Driver.FrozenIntake.systemFiles m r do IO.println f
    return 0
  let [manifest, file, out] := args
    | IO.eprintln "usage: vcc-frozen-fixture MANIFEST FILE OUT, vcc-frozen-fixture --tag NAMESPACE ROOT PATH, or vcc-frozen-fixture --system-files MANIFEST RECORD"; return 2
  let l ← match ← Pinned.load manifest none with
    | .ok l => pure l
    | .error e => IO.eprintln e; return 1
  let r ← match ← Pinned.run l file with
    | .ok r => pure r
    | .error e => IO.eprintln e; return 1
  for e in r.errors do IO.eprintln s!"{r.file}: {e}"
  unless r.errors.isEmpty do return 1
  match r.result with
  | .error ds =>
    for d in ds do IO.eprintln d.render
    return 1
  | .ok e =>
    match Driver.Frozen.roundTrip "the program" e.program with
    | .error m => IO.eprintln s!"{r.file}: {m}"; return 1
    | .ok doc =>
      -- Flushed before the close, so a delayed write failure reaches
      -- the exit status (`CUnit.writeFileChecked`).
      Driver.CUnit.writeFileChecked (out ++ ".ast.json") doc.toUTF8
      Driver.CUnit.writeFileChecked (out ++ ".record.json") r.record.render.toUTF8
      return 0
