#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""doc_anchors.py: check the HTML anchors of the Markdown documents.

Usage: python3 -I scripts/doc_anchors.py [--root DIR]     (Python 3.7 or later)
       python3 -I scripts/doc_anchors.py --selftest

docs/C-SEMANTICS.md tags its entries with HTML anchors
(`<a id="c17-N"></a>`), and other text links to them (`[...](#c17-N)`).
Two pull requests can take the same next free number in parallel (issue
#721: #671 and #691 both added `c17-148`). For every Markdown file under
DIR/docs and at the top of DIR (DIR defaults to .), this reports:
1. an `id="..."` value that appears more than once in the file;
2. a link `(#c17-N)`, or `(FILE.md#c17-N)` to another Markdown file,
   whose target file has no such anchor (or does not exist).

Threat model: accidental collisions and typos only. Anchors are taken
from the literal text `id="..."` anywhere in a file, code spans
included; links are the Markdown form `](target)`. A prose mention of a
number (`c17-148` in backticks) is not a link and is not checked.

It prints one line per problem and exits 1 if there is any, 0 if none,
and 2 if it cannot run.
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile

ID_RE = re.compile(r'\bid="([^"]+)"')
LINK_RE = re.compile(r'\]\(([^()\s#]*)#(c17-[0-9]+)\)')


def md_files(root):
    out = []
    for name in sorted(os.listdir(root)):
        p = os.path.join(root, name)
        if name.endswith(".md") and os.path.isfile(p):
            out.append(p)
    docs = os.path.join(root, "docs")
    for d, ds, fs in os.walk(docs):
        ds.sort()
        for name in sorted(fs):
            if name.endswith(".md"):
                out.append(os.path.join(d, name))
    return out


def anchors(path, cache):
    if path not in cache:
        with open(path, encoding="utf-8") as f:
            text = f.read()
        ids = {}
        for n, line in enumerate(text.splitlines(), 1):
            for m in ID_RE.finditer(line):
                ids.setdefault(m.group(1), []).append(n)
        cache[path] = (text, ids)
    return cache[path]


def check(root):
    problems = []
    cache = {}
    files = md_files(root)
    if not any(os.path.basename(p) == "C-SEMANTICS.md" for p in files):
        raise FileNotFoundError(os.path.join(root, "docs", "C-SEMANTICS.md"))
    for path in files:
        rel = os.path.relpath(path, root)
        text, ids = anchors(path, cache)
        for i, lines in sorted(ids.items()):
            if len(lines) > 1:
                problems.append(f"{rel}: anchor id=\"{i}\" appears {len(lines)} times (lines {', '.join(map(str, lines))})")
        for n, line in enumerate(text.splitlines(), 1):
            for m in LINK_RE.finditer(line):
                target, name = m.group(1), m.group(2)
                tpath = os.path.normpath(os.path.join(os.path.dirname(path), target)) if target else path
                if not os.path.isfile(tpath):
                    problems.append(f"{rel}:{n}: link to {target}#{name}: no such file")
                elif name not in anchors(tpath, cache)[1]:
                    where = os.path.relpath(tpath, root)
                    problems.append(f"{rel}:{n}: link to #{name}: {where} has no anchor id=\"{name}\"")
    return problems


def main(argv):
    if argv == ["--selftest"]:
        return selftest()
    root = "."
    if len(argv) == 2 and argv[0] == "--root":
        root = argv[1]
    elif argv:
        print("usage: doc_anchors.py [--root DIR] | doc_anchors.py --selftest", file=sys.stderr)
        return 2
    try:
        problems = check(root)
    except (OSError, UnicodeDecodeError) as e:
        print(f"doc_anchors: cannot read the documents: {e}", file=sys.stderr)
        return 2
    for p in problems:
        print(p)
    return 1 if problems else 0


def selftest():
    """Planted cases on scratch trees, then the real tree's check run as a
    subprocess, so that the exit codes are the command's."""
    here = os.path.dirname(os.path.abspath(__file__))
    repo = os.path.dirname(here)
    tmp = tempfile.mkdtemp(prefix="doc-anchors-")
    fails = 0
    try:
        def tree(name, sem, other=None):
            d = os.path.join(tmp, name)
            os.makedirs(os.path.join(d, "docs", "design"))
            with open(os.path.join(d, "docs", "C-SEMANTICS.md"), "w", encoding="utf-8") as f:
                f.write(sem)
            if other is not None:
                with open(os.path.join(d, "docs", "design", "OTHER.md"), "w", encoding="utf-8") as f:
                    f.write(other)
            return d

        def run(d):
            return subprocess.run([sys.executable, "-I", os.path.abspath(__file__), "--root", d],
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True)

        good = '<a id="c17-1"></a>x\n<a id="c17-2"></a>y [see](#c17-1)\n'
        cases = [
            ("a clean tree passes", tree("clean", good, "[a](../C-SEMANTICS.md#c17-2)\n"), 0, ""),
            ("a duplicated anchor fails", tree("dup", good + '<a id="c17-2"></a>z\n'), 1, 'id="c17-2" appears 2 times'),
            ("a dangling same-file link fails", tree("dangle", good + "[gone](#c17-3)\n"), 1, "no anchor id=\"c17-3\""),
            ("a dangling cross-file link fails",
             tree("xdangle", good, "[a](../C-SEMANTICS.md#c17-9)\n"), 1, "docs/C-SEMANTICS.md has no anchor id=\"c17-9\""),
            ("a link to a missing file fails",
             tree("nofile", good, "[a](../NOPE.md#c17-1)\n"), 1, "no such file"),
            ("a duplicate in another document fails",
             tree("dupother", good, '<a id="va"></a><a id="va"></a>\n'), 1, 'OTHER.md: anchor id="va" appears 2 times'),
        ]
        # A scratch copy of the real document with its first anchor planted
        # again at the end.
        with open(os.path.join(repo, "docs", "C-SEMANTICS.md"), encoding="utf-8") as f:
            real = f.read()
        first = ID_RE.search(real)
        if first is None:
            print("FAIL doc-anchors selftest: docs/C-SEMANTICS.md has no anchor to plant")
            fails += 1
        else:
            planted = real + f'\n<a id="{first.group(1)}"></a>planted\n'
            cases.append(("a copy of docs/C-SEMANTICS.md with an anchor planted twice fails",
                          tree("realdup", planted), 1, f'id="{first.group(1)}" appears 2 times'))
        for desc, d, want_rc, want_out in cases:
            r = run(d)
            ok = r.returncode == want_rc and want_out in r.stdout and (want_rc != 0 or r.stdout == "")
            print(f"{'PASS' if ok else 'FAIL'} doc-anchors selftest: {desc}" + ("" if ok else f" (exit {r.returncode}: {r.stdout.strip()} {r.stderr.strip()})"))
            fails += not ok
        missing = os.path.join(tmp, "missing")
        os.makedirs(missing)
        r = run(missing)
        ok = r.returncode == 2
        print(f"{'PASS' if ok else 'FAIL'} doc-anchors selftest: a tree with no docs/C-SEMANTICS.md cannot run (exit {r.returncode})")
        fails += not ok
        r = run(repo)
        ok = r.returncode == 0
        print(f"{'PASS' if ok else 'FAIL'} doc-anchors: this repository's documents" + ("" if ok else f" (exit {r.returncode}):\n{r.stdout}{r.stderr}"))
        fails += not ok
    finally:
        shutil.rmtree(tmp)
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
