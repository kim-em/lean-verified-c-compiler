# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/theorem-proofs.py: the proofs of the tracker's sample
theorems (docs/TRACKER.md, Theorems; issue #698).

For each row of scripts/tracker/theorems.toml that names its proofs
(`proofs`, one per statement, in the row's `namespace`), this script
checks with Lean, in a tree where `lake build TrackerTheorems` has run,
that each statement is a definition of a proposition (of type `Prop`)
declared in the row's `file`, about the row's program alone (the only
constant of type `Ast.Program` its definition reaches through the
library's definitions is `NAMESPACE.program`, declared in the row's
`ast` module), that each proof is a theorem whose own
declared type is exactly its statement (the constant itself, not a term
that elaborates against it), and that the proof depends on the standard
axioms only (`propext`, `Classical.choice`, `Quot.sound`; `#print
axioms`). The result is one line per statement: PASS, FAIL (the reason
is printed), or SKIP for a row whose proofs are not named yet (the page
says no proof is named yet).

  theorem-proofs.py [--toml PATH]

Exit status 1 if any statement fails, 2 on a usage or input error.
"""
import argparse
import os
import re
import subprocess
import sys
import tempfile

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(REPO, "scripts", "tracker"))
import tomlsubset  # noqa: E402

THEOREMS = os.path.join(REPO, "scripts", "tracker", "theorems.toml")
LEAN_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*")
LEAN_FILE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(/[A-Za-z_][A-Za-z0-9_]*)*\.lean")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


class InputError(Exception):
    """A malformed table or row: exit status 2."""


def load_rows(path):
    try:
        with open(path, encoding="utf-8") as f:
            doc = tomlsubset.loads(f.read())
    except (OSError, UnicodeDecodeError, ValueError) as e:
        raise InputError(f"{path}: {e}") from e
    if set(doc) != {"theorem"}:
        raise InputError(f"{path}: the table must hold [[theorem]] rows and nothing else, not {sorted(doc)}")
    rows = doc["theorem"]
    if not isinstance(rows, list):
        raise InputError(f"{path}: `theorem` is not an array of tables")
    for r in rows:
        ns, names, proofs = r.get("namespace"), r.get("statements"), r.get("proofs", [])
        file, ast = r.get("file"), r.get("ast")
        ok = (isinstance(ns, str) and LEAN_NAME.fullmatch(ns) and isinstance(names, list) and names
              and isinstance(proofs, list) and len(proofs) in (0, len(names))
              and all(isinstance(n, str) and LEAN_NAME.fullmatch(n) for n in names + proofs)
              and all(isinstance(f, str) and LEAN_FILE.fullmatch(f) for f in (file, ast)))
        if not ok:
            raise InputError(f"{path}: {r.get('program')!r}: bad namespace, file, ast, statements or proofs")
    return rows


def module_of(file):
    """The Lean module a repository-relative `.lean` path is."""
    return file[: -len(".lean")].replace("/", ".")


def probe_text(ns, stmt, proof, module, ast_module):
    s, p = f"{ns}.{stmt}", f"{ns}.{proof}"
    return f"""import TrackerTheorems
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let s := "{s}".toName
  let p := "{p}".toName
  let some (.defnInfo d) := env.find? s | throwError "PROBE-FAIL the statement is not a definition"
  unless d.type == .sort .zero do throwError "PROBE-FAIL the statement is not a proposition"
  let some (.thmInfo t) := env.find? p | throwError "PROBE-FAIL the proof is not a theorem"
  unless t.type == .const s [] do throwError "PROBE-FAIL the proof's declared type is not the statement"
  let some idx := env.getModuleIdxFor? s | throwError "PROBE-FAIL the statement has no module"
  let mod := env.header.moduleNames[idx.toNat]!
  unless mod == "{module}".toName do throwError m!"PROBE-FAIL the statement is declared in {{mod}}, not {module}"
  -- The programs (constants of type `Ast.Program`) the statement is
  -- about, through the library's definitions: exactly the `ast` module's.
  let prog := "{ns}.program".toName
  let some pidx := env.getModuleIdxFor? prog | throwError "PROBE-FAIL there is no {ns}.program"
  unless env.header.moduleNames[pidx.toNat]! == "{ast_module}".toName do
    throwError "PROBE-FAIL {ns}.program is not declared in {ast_module}"
  let progTy := Expr.const `LeanCFrontend.Ast.Program []
  let mut seen : NameSet := {{}}
  let mut todo : Array Name := #[s]
  let mut progs : Array Name := #[]
  while 0 < todo.size do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    if ci.type == progTy then progs := progs.push n
    let some idx := env.getModuleIdxFor? n | continue
    unless (`TrackerTheorems).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    if let some v := ci.value? then
      for c in v.getUsedConstants do todo := todo.push c
    for c in ci.type.getUsedConstants do todo := todo.push c
  unless progs == #[prog] do throwError m!"PROBE-FAIL the statement is about the programs {{progs}}, not {ns}.program alone"
  logInfo "PROBE-OK"
#print axioms {p}
"""


def check(ns, stmt, proof, file, ast):
    """None if `ns.proof` is a theorem of type `ns.stmt`, a proposition
    defined in `file`, with the standard axioms only, else the reason it
    is not."""
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR") or "/var/tmp") as d:
        probe = os.path.join(d, "Probe.lean")
        with open(probe, "w", encoding="utf-8") as f:
            f.write(probe_text(ns, stmt, proof, module_of(file), module_of(ast)))
        # `lake lean` finds the imports' build outputs in Lake's artifact
        # cache too; its scratch files go to the private TMPDIR, removed here.
        p = subprocess.run(["lake", "lean", probe], cwd=REPO, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True, env=dict(os.environ, TMPDIR=d))
    out = " ".join(p.stdout.split())
    m = re.search(r"PROBE-FAIL ([^\n]*)", p.stdout)
    if m:
        return m.group(1).strip()
    if p.returncode != 0 or not re.search(r"^PROBE-OK$", p.stdout, re.M):
        return "Lean does not accept it: " + out[:400]
    name = re.escape(f"{ns}.{proof}")
    m = re.search(rf"^'{name}' depends on axioms: \[([^\]]*)\]$", p.stdout, re.M)
    if m:
        extra = {a.strip() for a in m.group(1).split(",")} - STANDARD
        if extra:
            return f"it depends on axioms beyond the standard ones: {', '.join(sorted(extra))}"
    elif not re.search(rf"^'{name}' does not depend on any axioms$", p.stdout, re.M):
        return "no axiom report: " + out[:400]
    return None


def main(argv):
    ap = argparse.ArgumentParser(prog="theorem-proofs.py")
    ap.add_argument("--toml", default=THEOREMS)
    a = ap.parse_args(argv)
    try:
        rows = load_rows(a.toml)
    except InputError as e:
        print(f"theorem-proofs: {e}", file=sys.stderr)
        return 2
    status = 0
    for r in rows:
        prog, ns = r.get("program"), r["namespace"]
        if not r.get("proofs"):
            print(f"SKIP {prog}: no proofs named yet")
            continue
        for stmt, proof in zip(r["statements"], r["proofs"]):
            why = check(ns, stmt, proof, r["file"], r["ast"])
            if why is None:
                print(f"PASS {prog}: {ns}.{proof} proves {ns}.{stmt}, with the standard axioms only")
            else:
                print(f"FAIL {prog}: {ns}.{proof} as a proof of {ns}.{stmt}: {why}")
                status = 1
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
