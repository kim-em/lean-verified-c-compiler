#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""doc_anchors.py: check the HTML anchors of the Markdown documents.

Usage: python3 -I scripts/doc_anchors.py [--root DIR]     (Python 3.7 or later)
       python3 -I scripts/doc_anchors.py --selftest

docs/C-SEMANTICS.md tags its entries with HTML anchors
(`<a id="c17-N"></a>`, or `c17-N-K` for the pull-request-scoped form: N
the pull request's number, K the entry's number within it), and other
text links to them (`[...](#c17-N)`, `[...](#c17-N-K)`). Two pull
requests could take the same next free number in parallel (issue #721:
#671 and #691 both added `c17-148`); the scoped form cannot collide, but
both forms are checked. For every Markdown file under
DIR/docs and at the top of DIR (DIR defaults to .), this reports:
1. an `id="..."` value that appears more than once in the file;
2. a link `(#c17-N)` or `(#c17-N-K)`, or `(FILE.md#c17-N)` or
   `(FILE.md#c17-N-K)` to another Markdown file of
   the tree (relative to the linking file, or to DIR when it starts with
   `/`), whose target file has no such anchor (or does not exist). A
   link with a URL scheme (`https://...`) or to a file that is not
   Markdown is not checked; nor is a scheme-relative one (`//host/...`).
   A link that resolves outside DIR is reported. The link's target is
   percent-decoded (`Pointer%20Notes.md`), and the link may wrap across
   lines. Only the untitled inline form `](target)` or `](<target>)` is
   recognised (not `](target "title")` or a reference-style link), and
   it is recognised anywhere, examples in code spans included; a
   destination with a query (`?`) is not checked.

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
import urllib.parse
import shutil
import subprocess
import sys
import tempfile

ID_RE = re.compile(r'(?<![\w-])id="([^"]+)"')
# A bare destination, or one in angle brackets (`](<Pointer Notes.md#c17-N>)`).
# The anchor names: `c17-N`, the numbered ones, and `c17-N-K`, the
# pull-request-scoped ones (N the pull request's number, K the entry's
# number within it; docs/C-SEMANTICS.md, *Conventions*).
C17_NAME = r'c17-[0-9]+(?:-[0-9]+)?'
LINK_RE = re.compile(r'\]\(\s*(?:<([^<>\n#]*)#(' + C17_NAME + r')>|([^()\s#<]*)#(' + C17_NAME + r'))\s*\)')
SCHEME_RE = re.compile(r'^[A-Za-z][A-Za-z0-9+.-]*:')


def raise_err(e):
    raise e


def md_files(root):
    out = []
    for name in sorted(os.listdir(root)):
        p = os.path.join(root, name)
        # As os.walk lists them below: a file, or a symlink that is not
        # to a directory (a dangling one included, which then fails to
        # open: exit 2).
        if name.endswith(".md") and not os.path.isdir(p):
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


def check(root, targets=None):
    """The problems of the tree at root; with a set `targets`, also
    collect into it the files outside the scanned documents that the
    links resolve to."""
    problems = []
    cache = {}
    # Resolved once, so that `..` after a symlink in the root's spelling
    # means what it means to the file system.
    root = os.path.realpath(root)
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
        # The whole text, so that a link wrapped across lines is seen.
        for m in LINK_RE.finditer(text):
            n = text.count("\n", 0, m.start()) + 1
            if m.group(2) is not None:
                target, name = m.group(1), m.group(2)
            else:
                target, name = m.group(3), m.group(4)
            # A URL (scheme or authority) or a destination with a query is
            # not checked; the extension is tested after percent-decoding.
            if SCHEME_RE.match(target) or target.startswith("//") or "?" in target:
                continue
            local = urllib.parse.unquote(target)
            if local and not local.endswith(".md"):
                continue
            # A NUL (from `%00`) is no path; report it at the link.
            if "\0" in local:
                problems.append(f"{rel}:{n}: link to {target}#{name}: invalid destination")
                continue
            if not local:
                tpath = path
            elif local.startswith("/"):
                tpath = os.path.normpath(os.path.join(root, local.lstrip("/")))
            else:
                tpath = os.path.normpath(os.path.join(os.path.dirname(path), local))
            rroot = os.path.realpath(root)
            if os.path.commonpath([rroot, os.path.realpath(tpath)]) != rroot:
                problems.append(f"{rel}:{n}: link to {target}#{name}: outside the tree")
                continue
            try:
                os.stat(tpath)
                exists = True
            except (FileNotFoundError, NotADirectoryError):
                exists = False
            # Any other OSError (an unreadable directory) propagates: exit 2.
            if not exists or not os.path.isfile(tpath):
                problems.append(f"{rel}:{n}: link to {target}#{name}: no such file")
                continue
            if targets is not None and tpath not in files:
                targets.add(tpath)
            if name not in anchors(tpath, cache)[1]:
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


def copy_docs(src, dst):
    """Copy the documents the check of `src` reads into `dst`: the
    scanned files and the link targets, at the same relative paths, with
    every symlink on such a path recreated (a relative one verbatim),
    so that the copy scans the same documents (a directory symlink under
    docs/ is not followed) and resolves the same links."""
    src = os.path.realpath(src)
    targets = set()
    check(src, targets)

    def place(rel, depth=0):
        # Walk the components in file-system order: `cur` never holds a
        # symlink, so `..` there is the parent directory.
        if depth > 40:
            raise OSError(f"symlink loop at {rel}")
        parts = [x for x in rel.split(os.sep) if x not in ("", ".")]
        cur = []
        i = 0
        while i < len(parts):
            part = parts[i]
            i += 1
            if part == "..":
                if not cur:
                    raise OSError(f"{rel} leaves the tree")
                cur.pop()
                continue
            cur.append(part)
            at = os.path.join(src, *cur)
            if os.path.islink(at):
                to = os.readlink(at)
                out = os.path.join(dst, *cur)
                if os.path.isabs(to):
                    inside = os.path.relpath(os.path.realpath(at), src)
                    link = os.path.relpath(os.path.join(dst, inside), os.path.dirname(out))
                    nxt = inside.split(os.sep) + parts[i:]
                else:
                    link = to
                    nxt = cur[:-1] + to.split(os.sep) + parts[i:]
                if not os.path.lexists(out):
                    os.makedirs(os.path.dirname(out), exist_ok=True)
                    os.symlink(link, out)
                place(os.path.join(*nxt) if nxt else ".", depth + 1)
                return
            if i < len(parts):
                # A directory passed through, which a later `..` or a
                # symlink into it needs in the copy.
                os.makedirs(os.path.join(dst, *cur), exist_ok=True)
        out = os.path.join(dst, *cur)
        os.makedirs(os.path.dirname(out), exist_ok=True)
        if not os.path.isdir(os.path.join(src, *cur)):
            shutil.copy2(os.path.join(src, *cur), out)

    for t in sorted(set(md_files(src)) | targets):
        place(os.path.relpath(t, src))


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
    except (OSError, UnicodeDecodeError) as e:
        print(f"doc_anchors: --selftest cannot set up or run a case: {e}", file=sys.stderr)
        return 2
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def selftest_cases(repo, tmp):
    fails = 0

    def tree(name, sem, other=None, top=None, readme=None, extra=None):
        d = os.path.join(tmp, name)
        os.makedirs(os.path.join(d, "docs", "design"))
        for relp, body in (extra or {}).items():
            os.makedirs(os.path.dirname(os.path.join(d, relp)), exist_ok=True)
            if isinstance(body, bytes):
                with open(os.path.join(d, relp), "wb") as f:
                    f.write(body)
            else:
                with open(os.path.join(d, relp), "w", encoding="utf-8") as f:
                    f.write(body)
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
        ("a clean tree passes, with an id reused in another document",
         tree("clean", good, '<a id="c17-1"></a>[a](../C-SEMANTICS.md#c17-2) [b](/docs/C-SEMANTICS.md#c17-1)\n'), 0, ""),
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
        ("a link wrapped across lines is checked", tree("wrapped", good + "[see](\n#c17-99)\n"), 1, ':3: link to #c17-99'),
        ("a valid angle-bracket cross-file link passes",
         tree("angleok", good + "[x](<#c17-1>)\n", "[y](<Pointer Notes.md#c17-5>)\n", None, None,
              {"docs/design/Pointer Notes.md": '<a id="c17-5"></a>\n'}), 0, ""),
        ("a dangling angle-bracket same-file link fails", tree("angle", good + "[x](<#c17-71>)\n"), 1, 'no anchor id="c17-71"'),
        ("a dangling angle-bracket cross-file link fails",
         tree("anglex", good, "[y](<Pointer Notes.md#c17-73>)\n", None, None,
              {"docs/design/Pointer Notes.md": '<a id="c17-5"></a>\n'}), 1, 'Pointer Notes.md has no anchor id="c17-73"'),
        ("a percent-escaped extension is decoded before the extension test",
         tree("pctext", good, "[a](../C-SEMANTICS%2Emd#c17-72)\n"), 1, 'docs/C-SEMANTICS.md has no anchor id="c17-72"'),
        ("a percent-escaped target with a missing anchor fails",
         tree("pctdangle", good, "[a](Pointer%20Notes.md#c17-8)\n", None, None, {"docs/design/Pointer Notes.md": '<a id="c17-5"></a>\n'}),
         1, 'Pointer Notes.md has no anchor id="c17-8"'),
        ("a document that is not UTF-8 cannot be checked",
         tree("enc", good, None, None, None, {"docs/latin.md": b"caf\xe9\n"}), 2, ""),
        ("a percent-escaped target is decoded",
         tree("pct", good, "[a](Pointer%20Notes.md#c17-5)\n", None, None, {"docs/design/Pointer Notes.md": '<a id="c17-5"></a>\n'}), 0, ""),
        ("a target outside docs/ and the top level is checked",
         tree("deep", good + "[w](../tests/witness.md#c17-6)\n", None, None, None, {"tests/witness.md": "no anchor\n"}),
         1, 'tests/witness.md has no anchor id="c17-6"'),
        ("a percent-escaped NUL is reported at the link, and the scan goes on",
         tree("nul", good, "[a](Pointer%00Notes.md#c17-9)\n[b](#c17-98)\n"), 1,
         ["OTHER.md:1: link to Pointer%00Notes.md#c17-9: invalid destination", 'OTHER.md:2: link to #c17-98: docs/design/OTHER.md has no anchor id="c17-98"']),
    ]
    # The pull-request-scoped form, c17-N-K (docs/C-SEMANTICS.md,
    # *Conventions*): checked as the numbered one is, and never read as its
    # prefix c17-N.
    scoped = good + '<a id="c17-991-1"></a>z [s](#c17-991-1)\n'
    cases += [
        ("a defined scoped link passes, same-file, cross-file and in angle brackets",
         tree("scoped", scoped, "[a](../C-SEMANTICS.md#c17-991-1) [b](</docs/C-SEMANTICS.md#c17-991-1>)\n"), 0, ""),
        ("a dangling scoped same-file link fails", tree("scdangle", scoped + "[g](#c17-991-2)\n"), 1, 'no anchor id="c17-991-2"'),
        ("a scoped link whose numbered prefix exists still fails",
         tree("scprefix", good + "[g](#c17-1-1)\n"), 1, 'no anchor id="c17-1-1"'),
        ("a dangling scoped cross-file link fails",
         tree("scxdangle", scoped, "[a](../C-SEMANTICS.md#c17-992-1)\n"), 1, 'docs/C-SEMANTICS.md has no anchor id="c17-992-1"'),
        ("a dangling scoped angle-bracket link fails",
         tree("scangle", scoped, "[a](<../C-SEMANTICS.md#c17-992-3>)\n"), 1, 'docs/C-SEMANTICS.md has no anchor id="c17-992-3"'),
        ("a scoped link wrapped across lines is checked", tree("scwrap", scoped + "[w](\n#c17-991-9)\n"), 1, ':4: link to #c17-991-9'),
        ("a multi-digit entry number is read whole",
         tree("scmulti", good + '<a id="c17-1001-10"></a>t\n[m](#c17-1001-11)\n'), 1, 'no anchor id="c17-1001-11"'),
        ("a duplicated scoped anchor fails", tree("scdup", scoped + '<a id="c17-991-1"></a>w\n'), 1, 'id="c17-991-1" appears 2 times'),
    ]
    # A copy of the real documents (docs/, the top-level Markdown files,
    # and every other file the real tree's links resolve to, at the same
    # relative paths, with the symlinks on their paths), with one numeric
    # anchor of docs/C-SEMANTICS.md planted again at its end.
    def plant(src, name, desc, want=None):
        # The copy's diagnostics: one per scanned name of the planted file.
        real = os.path.join(tmp, name)
        copy_docs(src, real)
        sem = os.path.join(real, "docs", "C-SEMANTICS.md")
        with open(sem, encoding="utf-8") as f:
            text = f.read()
        first = re.search(r'<a id="(c17-[0-9]+)"></a>', text)
        if first is None:
            return None
        with open(sem, "a", encoding="utf-8") as f:
            f.write(f'\n<a id="{first.group(1)}"></a>planted\n')
        if want is not None:
            return (desc, real, 1, [f'{w}: anchor id="{first.group(1)}" appears 2 times' for w in want])
        return (desc, real, 1, [f'id="{first.group(1)}" appears 2 times'])

    c = plant(repo, "realdup", "a copy of the documents with an anchor of docs/C-SEMANTICS.md planted twice fails")
    if c is None:
        print("FAIL doc-anchors selftest: docs/C-SEMANTICS.md has no numeric anchor to plant")
        fails += 1
    else:
        cases.append(c)
    d = tree("alias", good)
    os.symlink("C-SEMANTICS.md", os.path.join(d, "docs", "Semantics.md"))
    cases.append(plant(d, "aliasdup", "a planted duplicate is reported once per scanned name of its file",
                       [os.path.join("docs", "C-SEMANTICS.md"), os.path.join("docs", "Semantics.md")]))
    for desc, d, want_rc, want_out in cases:
        r = run(d)
        if want_rc == 0:
            ok = r.returncode == 0 and r.stdout == ""
        elif want_rc == 2:
            ok = r.returncode == 2 and "cannot read" in r.stderr
        elif isinstance(want_out, list):
            # Exactly these problems, in order.
            lines = r.stdout.splitlines()
            ok = (r.returncode == want_rc and len(lines) == len(want_out)
                  and all(w in l for l, w in zip(lines, want_out)))
        else:
            ok = r.returncode == want_rc and want_out in r.stdout
        if want_rc == 1 and not isinstance(want_out, list):
            # Only the planted problem.
            ok = ok and r.stdout.strip().count("\n") == 0
        print(f"{'PASS' if ok else 'FAIL'} doc-anchors selftest: {desc}" + ("" if ok else f" (exit {r.returncode}: {r.stdout.strip()} {r.stderr.strip()})"))
        fails += not ok
    # The copier on symlink layouts: the copy of a clean tree is clean.
    layouts = []
    d = tree("ln-dir", good + "[w](refs/Witness.md#c17-1)\n", None, None, None,
             {"tests/Witness.md": '<a id="c17-1"></a>\n[d](#c17-77)\n'})
    os.symlink(os.path.join("..", "tests"), os.path.join(d, "docs", "refs"))
    layouts.append(("a directory symlink to unscanned files", d))
    d = tree("ln-chain", good + "[g](../manual/api/guide.md#c17-1)\n", None, None, None,
             {"reference/guide.md": '<a id="c17-1"></a>\n', "current/keep": ""})
    os.symlink("current", os.path.join(d, "manual"))
    os.symlink(os.path.join("..", "reference"), os.path.join(d, "current", "api"))
    layouts.append(("two directory symlinks in a row", d))
    d = tree("ln-file", good + "[g](../manual/guide.md#c17-1)\n", None, None, None,
             {"reference/v1.md": '<a id="c17-1"></a>\n', "current/keep": ""})
    os.symlink("current", os.path.join(d, "manual"))
    os.symlink(os.path.join("..", "reference", "v1.md"), os.path.join(d, "current", "guide.md"))
    layouts.append(("a directory symlink, then a file symlink", d))
    d = tree("rootln", good + "[r](/docs/C-SEMANTICS.md#c17-1) [s](C-SEMANTICS.md#c17-2)\n")
    os.makedirs(os.path.join(tmp, "deep", "x"))
    os.symlink(os.path.join("deep", "x"), os.path.join(tmp, "lnx"))
    r = run(os.path.join(tmp, "lnx", "..", "..", "rootln"))
    ok = r.returncode == 0 and r.stdout == ""
    print(f"{'PASS' if ok else 'FAIL'} doc-anchors selftest: a root spelled through a symlink and `..` resolves as the file system does" +
          ("" if ok else f" (exit {r.returncode}: {r.stdout.strip()})"))
    fails += not ok
    d = tree("ln-dotdot", good + "[g](Guide.md#c17-1)\n", None, None, None,
             {"reference/versions/v2/keep": "", "reference/versions/Guide.md": '<a id="c17-1"></a>\n'})
    os.symlink(os.path.join("versions", "v2"), os.path.join(d, "reference", "current"))
    os.symlink(os.path.join("..", "reference", "current", "..", "Guide.md"), os.path.join(d, "docs", "Guide.md"))
    layouts.append(("a symlink whose target has `..` after a symlink", d))
    for desc, d in layouts:
        c = d + "-copy"
        copy_docs(d, c)
        r1, r2 = run(d), run(c)
        ok = r1.returncode == 0 and r2.returncode == 0 and r2.stdout == ""
        print(f"{'PASS' if ok else 'FAIL'} doc-anchors selftest: the documents' copy, {desc}" +
              ("" if ok else f" (exit {r1.returncode}, {r2.returncode}: {r1.stdout.strip()} {r2.stdout.strip()})"))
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
