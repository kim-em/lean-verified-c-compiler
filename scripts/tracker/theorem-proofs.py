# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/theorem-proofs.py: the proofs of the tracker's sample
theorems (docs/TRACKER.md, Theorems; issue #698).

For each row of scripts/tracker/theorems.toml that names its proofs
(`proofs`, one per statement, in the row's `namespace`), this script
checks with Lean, in a tree where `lake build TrackerTheorems` has run,
that each statement is a definition of a proposition (of type `Prop`)
declared in the row's `file`, definitionally the row's instance of the generic statement
(`Common.CSpecOf NAMESPACE.program NAMESPACE.output`, then
`Common.MachineSpecOf ...`, TrackerTheorems/Statements.lean), with
`NAMESPACE.program` declared in the row's `ast` module (checked for a
row with no proofs named too), that each proof is a theorem whose own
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
        if not ok or len(names) != len(TEMPLATES):
            raise InputError(f"{path}: {r.get('program')!r}: bad namespace, file, ast, statements or proofs"
                             f" (the statements are {len(TEMPLATES)}: the C theorem's, then the corollary's)")
    for k in ("program", "namespace", "ast", "file"):
        vals = [r.get(k) for r in rows]
        if len(set(vals)) != len(vals):
            raise InputError(f"{path}: two rows share a {k}")
    if any(r["ast"] == q["file"] for r in rows for q in rows):
        raise InputError(f"{path}: a row's ast is a statements file")
    return rows


def module_of(file):
    """The Lean module a repository-relative `.lean` path is."""
    return file[: -len(".lean")].replace("/", ".")


# Each row's statements, in order, are these, applied to the row's
# `program` and `output` (TrackerTheorems/Statements.lean).
TEMPLATES = ["TrackerTheorems.Common.CSpecOf", "TrackerTheorems.Common.MachineSpecOf"]


def probe_text(ns, stmt, proof, module, ast_module, template):
    """A Lean file that checks the statement `ns.stmt` (and, if `proof` is
    given, the proof `ns.proof`), printing PROBE-OK, or PROBE-FAIL and
    the reason."""
    s, p = f"{ns}.{stmt}", f"{ns}.{proof}" if proof else None
    proof_part = ""
    if p:
        proof_part = f"""  let some (.thmInfo t) := env.find? "{p}".toName | throwError "PROBE-FAIL the proof is not a theorem"
  unless t.type == .const s [] do throwError "PROBE-FAIL the proof's declared type is not the statement"
"""
    axioms = f"#print axioms {p}\n" if p else ""
    return f"""import TrackerTheorems
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let s := "{s}".toName
  let some (.defnInfo d) := env.find? s | throwError "PROBE-FAIL the statement is not a definition"
  unless d.type == .sort .zero do throwError "PROBE-FAIL the statement is not a proposition"
  let some idx := env.getModuleIdxFor? s | throwError "PROBE-FAIL the statement has no module"
  let mod := env.header.moduleNames[idx.toNat]!
  unless mod == "{module}".toName do throwError m!"PROBE-FAIL the statement is declared in {{mod}}, not {module}"
  let prog := "{ns}.program".toName
  let some pidx := env.getModuleIdxFor? prog | throwError "PROBE-FAIL there is no {ns}.program"
  unless env.header.moduleNames[pidx.toNat]! == "{ast_module}".toName do
    throwError "PROBE-FAIL {ns}.program is not declared in {ast_module}"
  unless (env.find? "{ns}.output".toName).isSome do throwError "PROBE-FAIL there is no {ns}.output"
  -- The statement is the template applied to the row's program and output.
  let want := mkApp2 (.const "{template}".toName []) (.const prog []) (.const "{ns}.output".toName [])
  let ok ← liftTermElabM (isDefEq (.const s []) want)
  unless ok do throwError "PROBE-FAIL the statement is not {template} {ns}.program {ns}.output"
{proof_part}  logInfo "PROBE-OK"
{axioms}"""


def check(ns, stmt, proof, file, ast, template):
    """None if the statement `ns.stmt` is a proposition defined in `file`
    that is `template ns.program ns.output`, with `ns.program` declared in
    `ast`, and (given `proof`) `ns.proof` is a theorem of exactly that
    type with the standard axioms only; else the reason it is not."""
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR") or "/var/tmp") as d:
        probe = os.path.join(d, "Probe.lean")
        with open(probe, "w", encoding="utf-8") as f:
            f.write(probe_text(ns, stmt, proof, module_of(file), module_of(ast), template))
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
    if not proof:
        return None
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
        proofs = r.get("proofs") or [None] * len(r["statements"])
        for stmt, proof, tmpl in zip(r["statements"], proofs, TEMPLATES):
            why = check(ns, stmt, proof, r["file"], r["ast"], tmpl)
            if why is not None:
                what = f"{ns}.{proof} as a proof of {ns}.{stmt}" if proof else f"the statement {ns}.{stmt}"
                print(f"FAIL {prog}: {what}: {why}")
                status = 1
            elif proof:
                print(f"PASS {prog}: {ns}.{proof} proves {ns}.{stmt}, with the standard axioms only")
            else:
                print(f"SKIP {prog}: the statement {ns}.{stmt} checks; no proof named yet")
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
