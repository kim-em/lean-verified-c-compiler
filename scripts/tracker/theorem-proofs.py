# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/theorem-proofs.py: the proofs of the tracker's sample
theorems (docs/TRACKER.md, Theorems; issue #698).

For each row of scripts/tracker/theorems.toml that names its proofs
(`proofs`, one per statement, in the row's `namespace`), this script
checks with Lean, in a tree where `lake build TrackerTheorems` has run,
that each proof proves its statement (`example : NS.STATEMENT :=
NS.PROOF`) and that it depends on the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`; `#print axioms`). The result is one line
per statement: PASS, FAIL (the reason is printed), or SKIP for a row
whose proofs are not named yet (the page marks it not yet proved).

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
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def load_rows(path):
    with open(path, encoding="utf-8") as f:
        rows = tomlsubset.loads(f.read()).get("theorem", [])
    for r in rows:
        ns, names, proofs = r.get("namespace"), r.get("statements"), r.get("proofs", [])
        ok = (isinstance(ns, str) and LEAN_NAME.fullmatch(ns) and isinstance(names, list) and names
              and isinstance(proofs, list) and len(proofs) in (0, len(names))
              and all(isinstance(n, str) and LEAN_NAME.fullmatch(n) for n in names + proofs))
        if not ok:
            raise SystemExit(f"theorem-proofs: {path}: {r.get('program')!r}: bad namespace, statements or proofs")
    return rows


def check(ns, stmt, proof):
    """None if `ns.proof` proves `ns.stmt` with the standard axioms only,
    else the reason it does not."""
    text = f"import TrackerTheorems\nexample : {ns}.{stmt} := {ns}.{proof}\n#print axioms {ns}.{proof}\n"
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR") or "/var/tmp") as d:
        probe = os.path.join(d, "Probe.lean")
        with open(probe, "w", encoding="utf-8") as f:
            f.write(text)
        # `lake lean` finds the imports' build outputs in Lake's artifact
        # cache too; its scratch files go to the private TMPDIR, removed here.
        p = subprocess.run(["lake", "lean", probe], cwd=REPO, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True, env=dict(os.environ, TMPDIR=d))
    if p.returncode != 0 or "error" in p.stdout:
        return "Lean does not accept it: " + " ".join(p.stdout.split())[:400]
    m = re.search(rf"'{re.escape(ns)}\.{re.escape(proof)}' depends on axioms: \[([^\]]*)\]", p.stdout)
    if m:
        extra = {a.strip() for a in m.group(1).split(",")} - STANDARD
        if extra:
            return f"it depends on axioms beyond the standard ones: {', '.join(sorted(extra))}"
    elif f"'{ns}.{proof}' does not depend on any axioms" not in p.stdout:
        return "no axiom report: " + " ".join(p.stdout.split())[:400]
    return None


def main(argv):
    ap = argparse.ArgumentParser(prog="theorem-proofs.py")
    ap.add_argument("--toml", default=THEOREMS)
    a = ap.parse_args(argv)
    status = 0
    for r in load_rows(a.toml):
        prog, ns = r.get("program"), r["namespace"]
        if not r.get("proofs"):
            print(f"SKIP {prog}: no proofs named yet")
            continue
        for stmt, proof in zip(r["statements"], r["proofs"]):
            why = check(ns, stmt, proof)
            if why is None:
                print(f"PASS {prog}: {ns}.{proof} proves {ns}.{stmt}, with the standard axioms only")
            else:
                print(f"FAIL {prog}: {ns}.{proof} as a proof of {ns}.{stmt}: {why}")
                status = 1
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
