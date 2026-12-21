# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/libc/headers.py: the header units of the contract libraries,
as Lean (VerifiedCCSpec/C/Libc/Library.lean; #238).

For each library below, the header unit is the post-intake unit that

    lean-cc -O1 -std=gnu17 -c -x c SRC

records (`-fvcc-ast-record`) for the library's header-only source SRC, run
from the repository's root, as scripts/tracker/theorem-ast.py records a
sample theorem's program (its elaboration, digest and header checks are
reused). The module lists the SHA-256 of the system headers the record
names, the host's glibc headers (decision 64), since the unit depends on
them.

  headers.py [--lean-cc PATH] [--check]

With --check, nothing is written. Each module is compared with what would
be written. The result is one line per library: PASS, FAIL (regenerate the
module, then fix the contracts whose types changed), or SKIP (this host's
system headers are not the ones the module lists, so the unit cannot be
reproduced here). The exit status is 1 if any library fails, 2 on a usage
error.
"""
import argparse
import importlib.util
import os
import sys

sys.dont_write_bytecode = True
REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

spec = importlib.util.spec_from_file_location("theorem_ast", os.path.join(REPO, "scripts", "tracker", "theorem-ast.py"))
ta = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ta)

# Each library: its name, header-only source, generated module and namespace.
LIBRARIES = [
    {"program": "glibc", "src": "scripts/libc/glibc.c", "defs": [],
     "ast": "VerifiedCCSpec/C/Libc/Glibc/Headers.lean", "namespace": "VerifiedCC.C.Libc.Glibc"},
]


def module_text(row, doc, headers, command, src_sha):
    hl = "\n".join(f"    {h}  {p}" for h, p in headers)
    sha = ta.hashlib.sha256(doc.encode("utf-8")).hexdigest()
    return f"""/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Embed

/-!
# {row["program"]}: the library's header unit (generated; do not edit)

Written by `scripts/libc/headers.py`, and checked by the `libc` area of
`tests/run.sh`. `header` is the post-intake unit that

    {command}

compiles, run from the repository's root, from the source

Source: {src_sha}  {row["src"]}
Document: {sha}

the unit document of its AST record (`-fvcc-ast-record`). Its tables are the
library's type table, and its function declarations are what the library's
contracts are checked against (`Libc.Library.check`). It is the unit at the
pinned frontend revision on a host with these system headers (decision 64:
the host's glibc headers, hashed):

System headers: {len(headers)}
{hl}

-/

namespace {row["namespace"]}

/-- The library's header unit (see the module documentation). -/
def header : LeanCFrontend.Ast.Program :=
  ast_document% {ta.lean_string(doc)}

end {row["namespace"]}
"""


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--lean-cc", default=os.path.join(REPO, ".lake", "build", "bin", "lean-cc"))
    ap.add_argument("--check", action="store_true")
    a = ap.parse_args(argv)
    if os.sep in a.lean_cc:
        a.lean_cc = os.path.abspath(a.lean_cc)
    status = 0
    for r in LIBRARIES:
        path = os.path.join(REPO, r["ast"])
        old = None
        if a.check:
            try:
                with open(path, encoding="utf-8") as f:
                    old = f.read()
            except (OSError, UnicodeDecodeError) as e:
                print(f"FAIL {r['program']}: cannot read {r['ast']}: {e}")
                status = 1
                continue
            listed = ta.listed_headers(old)
            if listed is None:
                print(f"FAIL {r['program']}: {r['ast']} has no well-formed list of system headers")
                status = 1
                continue
            why = ta.document_ok(old)
            if why is not None:
                print(f"FAIL {r['program']}: {r['ast']} {why}")
                status = 1
                continue
            try:
                src_now = ta.sha256_file(os.path.join(REPO, r["src"]))
            except OSError as e:
                print(f"FAIL {r['program']}: cannot read {r['src']}: {e}")
                status = 1
                continue
            if ta.skeleton(old) != ta.skeleton(module_text(r, "", listed, ta.command_of(r), src_now)):
                print(f"FAIL {r['program']}: {r['ast']} is not the module of this library's source and command")
                status = 1
                continue
            here = []
            for _, p in listed:
                try:
                    here.append((ta.sha256_file(p), p))
                except OSError:
                    here.append(("missing", p))
            if here != listed:
                diff = [p for (h, p), (g, _) in zip(listed, here) if h != g]
                print(f"SKIP {r['program']}: this host's system headers are not those {r['ast']} lists"
                      f" ({', '.join(diff)})")
                continue
        try:
            doc, headers, command, src_sha = ta.elaborate(r, a.lean_cc)
        except (RuntimeError, OSError, KeyError, ValueError) as e:
            print(f"FAIL {r['program']}: {e}")
            status = 1
            continue
        text = module_text(r, doc, headers, command, src_sha)
        if a.check:
            if text == old:
                print(f"PASS {r['program']}: {r['ast']} is the unit lean-cc records")
            else:
                print(f"FAIL {r['program']}: {r['ast']} is not the unit lean-cc records now (regenerate it with"
                      f" scripts/libc/headers.py, then fix the contracts whose types changed)")
                status = 1
        else:
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
            print(f"wrote {r['ast']}")
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
