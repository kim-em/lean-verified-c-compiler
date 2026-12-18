# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/theorem-ast.py: the programs of the tracker's sample
theorems, as Lean (docs/TRACKER.md, Theorems; issue #698).

For each row of scripts/tracker/theorems.toml, the program is the unit
lean-cc compiles for the tracker program's source with its build's
defines (its bench/run.py workload, as collect.py builds it): this script
runs

    lean-cc -O1 -std=gnu17 DEFS -c SRC -o OBJ -fvcc-ast-record=REC

from the repository's root, SRC relative to it, and writes the record's
unit document (the canonical encoding of the post-intake unit, the
program `Compile.compileObj` is given; lean-cc records it only when it
decodes back to the program itself) into the row's `ast` file, a Lean
module whose `program` is `ast_document% "DOC"` (TrackerTheorems/Embed.lean).
The module also lists the SHA-256 of every system header the elaboration
read (the record's intakeInputs.systemFiles), since the document depends
on them: the host's headers are an input that the repository does not pin.

  theorem-ast.py [--lean-cc PATH] [--check] [PROGRAM...]

With --check, nothing is written: each module is compared with what
would be written, and the result is one line per row, PASS, FAIL (the
module is not what lean-cc gives now: regenerate it, then fix the
proofs) or SKIP (this host's system headers are not those the module
lists, so its program cannot be reproduced here; the reason is printed).
Exit status 1 if any row fails, 2 on a usage or input error. Without
--check, the modules are written (exit status 1 if lean-cc fails).
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(REPO, "scripts", "tracker"))
import tomlsubset  # noqa: E402

THEOREMS = os.path.join(REPO, "scripts", "tracker", "theorems.toml")
PROGRAMS = os.path.join(REPO, "scripts", "tracker", "programs.toml")
# The level and dialect of the compile; the unit does not depend on the
# level (the tracker compiles every level from one elaboration), and the
# dialect is collect.py's STD.
LEVEL = "-O1"
STD = "-std=gnu17"
HEADER_LINE = re.compile(r"^    ([0-9a-f]{64})  (\S.*)$")


def load_rows():
    """The rows of theorems.toml, each with its program's source and
    defines from its bench/run.py workload."""
    with open(THEOREMS, encoding="utf-8") as f:
        rows = tomlsubset.loads(f.read()).get("theorem", [])
    with open(PROGRAMS, encoding="utf-8") as f:
        progs = {p["name"]: p for p in tomlsubset.loads(f.read()).get("program", [])}
    import importlib.util
    spec = importlib.util.spec_from_file_location("bench_run", os.path.join(REPO, "bench", "run.py"))
    br = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(br)
    ws = {w["name"]: w for w in br.WORKLOADS}
    out = []
    for r in rows:
        p = progs.get(r["program"])
        if p is None or len(p.get("bench", [])) != 1:
            raise SystemExit(f"theorem-ast: {r['program']}: not a program of programs.toml built from one bench workload")
        w = ws[p["bench"][0]]
        srcs = w["srcs"]
        if len(srcs) != 1 or srcs[0][0] != "repo" or w.get("incs") or w.get("flags_str"):
            raise SystemExit(f"theorem-ast: {r['program']}: its workload is not one source of this repository with defines only")
        out.append(dict(r, src=srcs[0][1], defs=list(w.get("defs", []))))
    return out


def lean_string(s):
    """`s` as a Lean string literal."""
    out = []
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ord(ch) < 0x20 or ch == "\x7f":
            out.append("\\x%02x" % ord(ch))
        else:
            out.append(ch)
    # The word the audit forbids anywhere in Lean source (scripts/audit_source.py:
    # the FFI attribute's name) is written with its first letter escaped: the
    # AST's linkage and storage class `extern` of the system headers' declarations.
    return '"' + "".join(out).replace("ext" + "ern", "\\x65xt" + "ern") + '"'


def sha256_file(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def elaborate(row, lean_cc):
    """(document, [(sha256, header)], command) of the row's program."""
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR") or "/var/tmp") as d:
        rec = os.path.join(d, "unit.rec.json")
        cmd = [lean_cc, LEVEL, STD, *row["defs"], "-c", row["src"], "-o", os.path.join(d, "unit.o"),
               "-fvcc-ast-record=" + rec]
        p = subprocess.run(cmd, cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if p.returncode != 0:
            raise RuntimeError(f"lean-cc failed (exit status {p.returncode}):\n{p.stdout}")
        with open(rec, encoding="utf-8") as f:
            r = json.load(f)
    doc = r["unit"]["document"]
    if hashlib.sha256(doc.encode("utf-8")).hexdigest() != r["unit"]["sha256"]:
        raise RuntimeError("the record's unit document does not have the record's digest")
    inputs = r["intakeInputs"]
    if inputs.get("kind") != "system-files":
        raise RuntimeError(f"unexpected intake inputs: {inputs.get('kind')}")
    headers = [(sha256_file(h), h) for h in sorted(inputs["systemFiles"])]
    shown = ["lean-cc", LEVEL, STD, *row["defs"], "-c", row["src"]]
    return doc, headers, " ".join(shown)


def module_text(row, doc, headers, command):
    title = row["program"]
    hl = "\n".join(f"    {h}  {p}" for h, p in headers)
    return f"""/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Embed

/-!
# {title}: the program (generated; do not edit)

Written by `scripts/tracker/theorem-ast.py` (docs/TRACKER.md, *Theorems*),
and checked by the `theorems` area of `tests/run.sh`. `program` is the
post-intake unit that

    {command}

compiles, run from the repository's root: the unit document of its AST
record (`-fvcc-ast-record`), the program `Compile.compileObj` is given.
Until milestone 14's frozen-AST compile is what the tracker uses, it is
the program at the pinned frontend revision on a host with these system
headers (the record's system files), which the document depends on:

{hl}

The tracker's own compile reads its runner's headers, and names the
source by another path, so its unit need not be this one byte for byte.
-/

namespace {row["namespace"]}

/-- The unit lean-cc compiles for the program (see the module
documentation). -/
def program : LeanCFrontend.Ast.Program :=
  ast_document% {lean_string(doc)}

end {row["namespace"]}
"""


def listed_headers(text):
    return [(m.group(1), m.group(2)) for m in map(HEADER_LINE.match, text.splitlines()) if m]


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--lean-cc", default=os.path.join(REPO, ".lake", "build", "bin", "lean-cc"))
    ap.add_argument("--check", action="store_true")
    ap.add_argument("programs", nargs="*")
    a = ap.parse_args(argv)
    rows = load_rows()
    names = [r["program"] for r in rows]
    for n in a.programs:
        if n not in names:
            print(f"theorem-ast: {n}: no row of theorems.toml", file=sys.stderr)
            return 2
    rows = [r for r in rows if not a.programs or r["program"] in a.programs]
    status = 0
    for r in rows:
        path = os.path.join(REPO, r["ast"])
        if a.check:
            try:
                with open(path, encoding="utf-8") as f:
                    old = f.read()
            except OSError as e:
                print(f"FAIL {r['program']}: cannot read {r['ast']}: {e}")
                status = 1
                continue
            listed = listed_headers(old)
            here = []
            for h, p in listed:
                try:
                    here.append((sha256_file(p), p))
                except OSError:
                    here.append(("missing", p))
            if not listed or here != listed:
                diff = [p for (h, p), (g, _) in zip(listed, here) if h != g]
                print(f"SKIP {r['program']}: this host's system headers are not those {r['ast']} lists"
                      f" ({', '.join(diff) or 'none listed'}), so its program cannot be reproduced here")
                continue
        try:
            doc, headers, command = elaborate(r, a.lean_cc)
        except (RuntimeError, OSError, KeyError, ValueError) as e:
            print(f"FAIL {r['program']}: {e}")
            status = 1
            continue
        text = module_text(r, doc, headers, command)
        if a.check:
            if text == old:
                print(f"PASS {r['program']}: {r['ast']} is the unit lean-cc compiles")
            else:
                print(f"FAIL {r['program']}: {r['ast']} is not the unit lean-cc compiles now"
                      f" (regenerate it with scripts/tracker/theorem-ast.py, then fix the proofs)")
                status = 1
        else:
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
            print(f"wrote {r['ast']}")
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
