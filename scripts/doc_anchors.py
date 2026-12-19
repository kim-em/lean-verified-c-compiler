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
2. a link `(#c17-N)`, or `(FILE.md#c17-N)` to another Markdown file of
   the tree (relative to the linking file, or to DIR when it starts with
   `/`), whose target file has no such anchor (or does not exist). A
   link with a URL scheme (`https://...`) or to a file that is not
   Markdown is not checked; nor is a scheme-relative one (`//host/...`).
   A link that resolves outside DIR is reported.

Threat model: accidental collisions and typos only. Anchors are taken
from the literal text `id="..."` (a nonempty value; an empty one is not
an anchor of the convention) anywhere in a file, code spans
included; links are the Markdown form `](target)`. A prose mention of a
number (`c17-148` in backticks) is not a link and is not checked.

It prints one line per problem and exits 1 if there is any, 0 if none,
and 2 if it cannot run (DIR/docs/C-SEMANTICS.md missing, or a document
or directory unreadable). `--selftest` exits 1 when a case fails and 2
when it cannot set up its scratch trees.
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile

ID_RE = re.compile(r'(?<![\w-])id="([^"]+)"')
LINK_RE = re.compile(r'\]\(\s*([^()\s#]*)#(c17-[0-9]+)\s*\)')
SCHEME_RE = re.compile(r'^[A-Za-z][A-Za-z0-9+.-]*:')


def raise_err(e):
    raise e


def md_files(root):
    out = []
    for name in sorted(os.listdir(root)):
        p = os.path.join(root, name)
        if name.endswith(".md") and os.path.isfile(p):
            out.append(p)
    docs = os.path.join(root, "docs")
    for d, ds, fs in os.walk(docs, onerror=raise_err):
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
    sem = os.path.join(root, "docs", "C-SEMANTICS.md")
    if not os.path.isfile(sem):
        raise FileNotFoundError(sem)
    for path in files:
        rel = os.path.relpath(path, root)
        text, ids = anchors(path, cache)
        for i, lines in sorted(ids.items()):
            if len(lines) > 1:
                problems.append(f"{rel}: anchor id=\"{i}\" appears {len(lines)} times (lines {', '.join(map(str, lines))})")
        for n, line in enumerate(text.splitlines(), 1):
            for m in LINK_RE.finditer(line):
                target, name = m.group(1), m.group(2)
                if SCHEME_RE.match(target) or target.startswith("//") or (target and not target.endswith(".md")):
                    continue
                if not target:
                    tpath = path
                elif target.startswith("/"):
                    tpath = os.path.normpath(os.path.join(root, target.lstrip("/")))
                else:
                    tpath = os.path.normpath(os.path.join(os.path.dirname(path), target))
                rroot = os.path.realpath(root)
                if os.path.commonpath([rroot, os.path.realpath(tpath)]) != rroot:
                    problems.append(f"{rel}:{n}: link to {target}#{name}: outside the tree")
                elif not os.path.isfile(tpath):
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
    try:
        tmp = tempfile.mkdtemp(prefix="doc-anchors-")
    except OSError as e:
        print(f"doc_anchors: --selftest cannot create its scratch directory: {e}", file=sys.stderr)
        return 2
    try:
        return selftest_cases(repo, tmp)
    except OSError as e:
        print(f"doc_anchors: --selftest cannot set up or run a case: {e}", file=sys.stderr)
        return 2
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def selftest_cases(repo, tmp):
    fails = 0

    def tree(name, sem, other=None, top=None, readme=None):
        d = os.path.join(tmp, name)
        os.makedirs(os.path.join(d, "docs", "design"))
        if sem is not None:
            with open(os.path.join(d, "docs", "C-SEMANTICS.md"), "w", encoding="utf-8") as f:
                f.write(sem)
        if other is not None:
            with open(os.path.join(d, "docs", "design", "OTHER.md"), "w", encoding="utf-8") as f:
                f.write(other)
        if top is not None:
            with open(os.path.join(d, "C-SEMANTICS.md"), "w", encoding="utf-8") as f:
                f.write(top)
        if readme is not None:
            with open(os.path.join(d, "README.md"), "w", encoding="utf-8") as f:
                f.write(readme)
        return d

    def run(d):
        return subprocess.run([sys.executable, "-I", os.path.abspath(__file__), "--root", d],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True)

    good = '<a id="c17-1"></a>x\n<a id="c17-2"></a>y [see](#c17-1)\n'
    cases = [
        ("a clean tree passes", tree("clean", good, "[a](../C-SEMANTICS.md#c17-2) [b](/docs/C-SEMANTICS.md#c17-1)\n"), 0, ""),
        ("external URLs and non-Markdown targets are not checked",
         tree("urls", good, "[a](https://example.org/docs/C-SEMANTICS.md#c17-9) [b](page.html#c17-9)\n"), 0, ""),
        ("data-id is not an anchor", tree("dataid", good + '<span data-id="c17-1"></span>\n'), 0, ""),
        ("a duplicated anchor fails", tree("dup", good + '<a id="c17-2"></a>z\n'), 1, 'id="c17-2" appears 2 times'),
        ("a dangling same-file link fails", tree("dangle", good + "[gone](#c17-3)\n"), 1, "no anchor id=\"c17-3\""),
        ("a dangling cross-file link fails",
         tree("xdangle", good, "[a](../C-SEMANTICS.md#c17-9)\n"), 1, "docs/C-SEMANTICS.md has no anchor id=\"c17-9\""),
        ("a dangling repository-root link fails",
         tree("rootdangle", good, "[a](/docs/C-SEMANTICS.md#c17-9)\n"), 1, "docs/C-SEMANTICS.md has no anchor id=\"c17-9\""),
        ("a link to a missing file fails",
         tree("nofile", good, "[a](../NOPE.md#c17-1)\n"), 1, "no such file"),
        ("a duplicate in another document fails",
         tree("dupother", good, '<a id="va"></a><a id="va"></a>\n'), 1, 'OTHER.md: anchor id="va" appears 2 times'),
    ]
    cases += [
        ("a duplicate in a top-level document fails",
         tree("topdup", good, None, None, '<a id="t"></a><a id="t"></a>\n'), 1, 'README.md: anchor id="t" appears 2 times'),
        ("a link with spaces inside the parentheses is checked", tree("spaced", good + "[x]( #c17-7 )\n"), 1, 'no anchor id="c17-7"'),
        ("a scheme-relative link is not checked", tree("schemerel", good + "[x](//example.org/a.md#c17-9)\n"), 0, ""),
        ("a link resolving outside the tree fails", tree("escape", good + "[x](../../../elsewhere.md#c17-1)\n"), 1, "outside the tree"),
    ]
    # A copy of the real documents (docs/ and the top-level Markdown
    # files, every target the check resolves), with one numeric anchor of
    # docs/C-SEMANTICS.md planted again at its end.
    real = os.path.join(tmp, "realdup")
    shutil.copytree(os.path.join(repo, "docs"), os.path.join(real, "docs"))
    for name in sorted(os.listdir(repo)):
        if name.endswith(".md") and os.path.isfile(os.path.join(repo, name)):
            shutil.copy2(os.path.join(repo, name), os.path.join(real, name))
    sem = os.path.join(real, "docs", "C-SEMANTICS.md")
    with open(sem, encoding="utf-8") as f:
        text = f.read()
    first = re.search(r'<a id="(c17-[0-9]+)"></a>', text)
    if first is None:
        print("FAIL doc-anchors selftest: docs/C-SEMANTICS.md has no numeric anchor to plant")
        fails += 1
    else:
        with open(sem, "a", encoding="utf-8") as f:
            f.write(f'\n<a id="{first.group(1)}"></a>planted\n')
        cases.append(("a copy of the documents with an anchor of docs/C-SEMANTICS.md planted twice fails",
                      real, 1, f'id="{first.group(1)}" appears 2 times'))
    for desc, d, want_rc, want_out in cases:
        r = run(d)
        if want_rc == 0:
            ok = r.returncode == 0 and r.stdout == ""
        else:
            ok = r.returncode == want_rc and want_out in r.stdout
        if desc.startswith("a copy of the documents"):
            # Only the planted problem.
            ok = ok and r.stdout.strip().count("\n") == 0
        print(f"{'PASS' if ok else 'FAIL'} doc-anchors selftest: {desc}" + ("" if ok else f" (exit {r.returncode}: {r.stdout.strip()} {r.stderr.strip()})"))
        fails += not ok
    for desc, d in [("a tree with no docs/C-SEMANTICS.md cannot run", tree("missing", None)),
                    ("a namesake C-SEMANTICS.md elsewhere does not stand in for docs/C-SEMANTICS.md",
                     tree("namesake", None, None, good))]:
        r = run(d)
        ok = r.returncode == 2
        print(f"{'PASS' if ok else 'FAIL'} doc-anchors selftest: {desc} (exit {r.returncode})")
        fails += not ok
    r = run(repo)
    ok = r.returncode == 0
    print(f"{'PASS' if ok else 'FAIL'} doc-anchors: this repository's documents" + ("" if ok else f" (exit {r.returncode}):\n{r.stdout}{r.stderr}"))
    fails += not ok
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
