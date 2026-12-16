"""Removes the mutations of untrusted code from scripts/mutation_check.py
and their rows and sections from docs/design/MUTATIONS.md.

A mutation is kept when its file is under one of
mutation_check.trusted (the specification and the trusted
linked-image check; docs/design/MUTATIONS.md, *Scope*); every other one is
deleted from the source text: its `dict(...)` entry, a comment heading a
group of entries all deleted, a `MUTATIONS += [...]` block left empty (with
the comment above it), and a path constant no longer used. In the
document, a table row whose first cell is a deleted mutation goes, and so
does a section (a heading after *Mutations and results*) that names a
deleted mutation and no kept one in backquotes. Sections that still name
a deleted mutation beside kept ones are listed, for a hand edit.

Rerun after a rebase that brings new mutations; it is idempotent.
Usage: python3 -I scripts/mutation_trim.py [--dry-run]
"""
import ast
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRIPT = os.path.join(ROOT, "scripts", "mutation_check.py")
DOC = os.path.join(ROOT, "docs", "design", "MUTATIONS.md")



def load_trusted(src):
    """mutation_check.trusted, from SRC's own definition (TRUSTED_DIRS,
    TRUSTED_FILES and `trusted` alone): the script is not imported, since
    after a rebase it may not run (a new mutation naming a path alias this
    trim removed)."""
    tree = ast.parse(src)
    want = {"TRUSTED_DIRS", "TRUSTED_FILES", "trusted"}
    nodes = [n for n in tree.body
             if (isinstance(n, ast.Assign) and any(getattr(t, "id", None) in want for t in n.targets))
             or (isinstance(n, ast.FunctionDef) and n.name in want)]
    ns = {}
    exec("import os", ns)
    exec(compile(ast.Module(nodes, []), SCRIPT, "exec"), ns)
    return ns["trusted"]


with open(SCRIPT, encoding="utf-8") as _f:
    trusted = load_trusted(_f.read())


def mutation_lists(tree):
    for s in tree.body:
        if (isinstance(s, ast.Assign) and len(s.targets) == 1
                and getattr(s.targets[0], "id", None) == "MUTATIONS"):
            yield s, False
        elif isinstance(s, ast.AugAssign) and getattr(s.target, "id", None) == "MUTATIONS":
            yield s, True


def comment_block_above(lines, i):
    """The first line (0-based) of the comments directly above line i."""
    j = i
    while j > 0 and lines[j - 1].lstrip().startswith("#"):
        j -= 1
    return j


def standalone_comments(lines):
    """The (start, end) ranges of the top-level comment blocks after the
    first mutation list with a blank line before and after them."""
    first = next(i for i, ln in enumerate(lines) if ln.startswith("MUTATIONS = ["))
    i = first
    while i < len(lines):
        if lines[i].startswith("#") and not lines[i - 1].strip():
            j = i
            while j < len(lines) and lines[j].startswith("#"):
                j += 1
            if j < len(lines) and not lines[j].strip():
                yield i, j
            i = j
        else:
            i += 1


class TrimError(Exception):
    pass


def owns_lines(node, lines, after_ok):
    """Whether NODE has its lines to itself: only indentation before it on
    its first line, and after it on its last only text in AFTER_OK. AST
    column offsets count UTF-8 bytes."""
    before = lines[node.lineno - 1].encode()[:node.col_offset].decode()
    after = lines[node.end_lineno - 1].encode()[node.end_col_offset:].decode().strip()
    return not before.strip() and after in after_ok


def collapse_blank_runs(text):
    """At most two blank lines in a row, outside string literals."""
    import io
    import tokenize
    inside = set()
    for tok in tokenize.generate_tokens(io.StringIO(text).readline):
        if tok.type == tokenize.STRING or tok.type == getattr(tokenize, "FSTRING_MIDDLE", -1):
            inside.update(range(tok.start[0], tok.end[0] + 1))
    out, run = [], 0
    for n, ln in enumerate(text.split("\n"), 1):
        run = run + 1 if not ln.strip() and n not in inside else 0
        if run <= 2:
            out.append(ln)
    return "\n".join(out)


def mutations_of(src):
    """The MUTATIONS list SRC defines (its module code run, not main)."""
    ns = {"__name__": "mutation_check_trimmed", "__file__": SCRIPT}
    exec(compile(src, SCRIPT, "exec"), ns)
    return ns["MUTATIONS"]


def trim_script(src):
    tree = ast.parse(src)
    lines = src.split("\n")
    # Entries are deleted by whole lines, so each must have its lines to
    # itself (nothing but indentation before it, its comma after it).
    for stmt, _ in mutation_lists(tree):
        for e in stmt.value.elts:
            if not owns_lines(e, lines, (",", "")):
                raise TrimError(f"line {e.lineno}: a mutation shares its lines with other code; "
                                "put each dict(...) entry on lines of its own")
    consts = {s.targets[0].id: s.value.value for s in tree.body
              if isinstance(s, ast.Assign) and len(s.targets) == 1
              and isinstance(s.targets[0], ast.Name)
              and isinstance(s.value, ast.Constant) and isinstance(s.value.value, str)}
    drop = set()  # 0-based line numbers
    dropped = []
    kept_nodes = []
    for stmt, aug in mutation_lists(tree):
        elts = stmt.value.elts
        keep = []
        for e in elts:
            kw = {k.arg: k.value for k in e.keywords}
            f = kw["file"]
            # A path alias no longer defined is one an earlier trim removed:
            # all its users were untrusted, so this one is too.
            path = f.value if isinstance(f, ast.Constant) else consts.get(f.id)
            ok = path is not None and trusted(path)
            keep.append(ok)
            if ok:
                kept_nodes.append(ast.dump(e))
            else:
                dropped.append(kw["id"].value)
                drop.update(range(e.lineno - 1, e.end_lineno))
        # A comment heading a group of entries goes when the group does.
        for k, e in enumerate(elts):
            c = comment_block_above(lines, e.lineno - 1)
            if c == e.lineno - 1 or c < stmt.lineno:
                continue
            end = next((m for m in range(k + 1, len(elts))
                        if comment_block_above(lines, elts[m].lineno - 1) < elts[m].lineno - 1),
                       len(elts))
            if not any(keep[k:end]):
                drop.update(range(c, e.lineno - 1))
        if aug and not any(keep):
            if stmt.col_offset != 0 or not owns_lines(stmt, lines, ("",)):
                raise TrimError(f"line {stmt.lineno}: an emptied MUTATIONS block shares its lines "
                                "with other code; put it on lines of its own")
            drop.update(range(comment_block_above(lines, stmt.lineno - 1), stmt.end_lineno))
    out = [ln for i, ln in enumerate(lines) if i not in drop]
    # Path constants no longer used (and the comments right above them,
    # when nothing else is left under those comments).
    while True:
        text = "\n".join(out)
        tree = ast.parse(text)
        unused = [s for s in tree.body
                  if isinstance(s, ast.Assign) and len(s.targets) == 1
                  and s.col_offset == 0 and owns_lines(s, out, ("",))
                  and isinstance(s.targets[0], ast.Name)
                  and isinstance(s.value, ast.Constant) and isinstance(s.value.value, str)
                  and s.value.value.endswith(".lean")
                  and len(re.findall(r"\b%s\b" % re.escape(s.targets[0].id), text)) == 1]
        if not unused:
            break
        rm = set()
        for s in unused:
            rm.update(range(s.lineno - 1, s.end_lineno))
            nxt = s.end_lineno
            if nxt >= len(out) or not out[nxt].strip():
                rm.update(range(comment_block_above(out, s.lineno - 1), s.lineno - 1))
        out = [ln for i, ln in enumerate(out) if i not in rm]
    # A top-level comment left standing alone (blank lines around it) by
    # this run's deletions heads nothing left; one that stood alone before
    # them is kept.
    before = {tuple(lines[i:j]) for i, j in standalone_comments(lines)}
    rm = set()
    for i, j in standalone_comments(out):
        if tuple(out[i:j]) not in before:
            rm.update(range(i, j))
    out = [ln for i, ln in enumerate(out) if i not in rm]
    text = collapse_blank_runs("\n".join(out))
    # The result must run, and hold exactly the kept entries, unchanged.
    try:
        new_tree = ast.parse(text)
        mutations_of(text)
    except Exception as e:  # noqa: BLE001 (any failure to run the result)
        raise TrimError(f"the trimmed script does not run ({type(e).__name__}: {e}); trim it by hand")
    ok = [ast.dump(e) for stmt, _ in mutation_lists(new_tree) for e in stmt.value.elts] == kept_nodes
    if not ok:
        raise TrimError("the trimmed script's mutations are not the kept ones, unchanged; trim it by hand")
    return text, dropped


HEADING = re.compile(r"^#{2,} ")
ROW = re.compile(r"^\|\s*`([^`]+)`\s*\|")
TICKED = re.compile(r"`([A-Za-z0-9][A-Za-z0-9_.-]*)`")


FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})")


def fenced_lines(lines):
    """The indices of the lines inside fenced code blocks, fences included:
    no heading, table row or mutation name there counts. As CommonMark: a
    fence closes at a line of the same character, at least as long, with
    nothing but spaces after it."""
    fence, out = None, set()
    for i, ln in enumerate(lines):
        m = FENCE.match(ln)
        if fence is None:
            if m:
                fence = m.group(1)
                out.add(i)
        else:
            out.add(i)
            if (m and m.group(1)[0] == fence[0] and len(m.group(1)) >= len(fence)
                    and not ln[m.end():].strip()):
                fence = None
    return out


def trim_doc(doc, gone, kept):
    lines = doc.split("\n")
    fenced = fenced_lines(lines)
    start = next(i for i, ln in enumerate(lines) if ln.startswith("## Mutations and results"))
    bounds = [i for i, ln in enumerate(lines)
              if HEADING.match(ln) and i > start and i not in fenced] + [len(lines)]
    def rows_kept(sec, a):
        return [ln for k, ln in enumerate(sec)
                if not (a + k not in fenced and ROW.match(ln) and ROW.match(ln).group(1) in gone)]
    out = rows_kept(lines[:bounds[0]], 0)
    mixed = []
    stale = set(TICKED.findall("\n".join(out))) & gone
    if stale:
        mixed.append(("## Mutations and results", sorted(stale)))
    secs = list(zip(bounds, bounds[1:]))
    level = [len(lines[a]) - len(lines[a].lstrip("#")) for a, _ in secs]
    drop = []
    def names_in(a, b):
        return set(TICKED.findall("\n".join(ln for k, ln in enumerate(lines[a:b], a) if k not in fenced)))
    for a, b in secs:
        names = names_in(a, b)
        drop.append(bool(names & gone) and not names & kept)
    for k, (a, b) in enumerate(secs):
        sec = lines[a:b]
        if drop[k]:
            # A dropped section's heading stays if a subsection of it stays.
            m = k + 1
            while m < len(secs) and level[m] > level[k]:
                if not drop[m]:
                    out += [sec[0], ""]
                    stale = set(TICKED.findall(sec[0])) & gone
                    if stale:
                        mixed.append((sec[0], sorted(stale)))
                    break
                m += 1
            continue
        sec = rows_kept(sec, a)
        names = set(TICKED.findall("\n".join(sec)))
        if names & gone:
            mixed.append((sec[0], sorted(names & gone)))
        out += sec
    # A table left with its header alone goes, with the paragraph that
    # introduced it if that paragraph names a deleted mutation and no kept
    # one (else the table is reported).
    res = []
    i = 0
    fenced_out = fenced_lines(out)
    while i < len(out):
        if (i not in fenced_out and out[i].startswith("|") and i + 1 < len(out) and re.match(r"^\|[-| ]+\|$", out[i + 1])
                and (i + 2 >= len(out) or not out[i + 2].startswith("|"))):
            e = len(res)
            while e > 0 and not res[e - 1].strip():
                e -= 1
            j = e
            while j > 0 and res[j - 1].strip():
                j -= 1
            para = "\n".join(res[j:e])
            pnames = set(TICKED.findall(para))
            if j < e and pnames & gone and not pnames & kept and not HEADING.match(res[j]):
                del res[j:]
            else:
                mixed.append((f"a table emptied after: {res[e - 1][:60] if e else ''}", []))
            i += 2
            continue
        res.append(out[i])
        i += 1
    text = re.sub(r"\n{3,}", "\n\n", "\n".join(res))
    return text, mixed


def main(argv):
    if argv not in ([], ["--dry-run"]):
        print(__doc__.strip().splitlines()[-1], file=sys.stderr)
        return 0 if argv in (["-h"], ["--help"]) else 2
    dry = argv == ["--dry-run"]
    with open(SCRIPT, encoding="utf-8") as f:
        src = f.read()
    every = {e.keywords[[k.arg for k in e.keywords].index("id")].value.value
             for stmt, _ in mutation_lists(ast.parse(src)) for e in stmt.value.elts}
    try:
        new_src, dropped = trim_script(src)
    except TrimError as e:
        print(f"mutation-trim: {e}", file=sys.stderr)
        return 2
    gone = set(dropped)
    kept = every - gone
    with open(DOC, encoding="utf-8") as f:
        doc = f.read()
    new_doc, mixed = trim_doc(doc, gone, kept)
    print(f"mutation-trim: {len(kept)} kept, {len(gone)} deleted")
    for h, ids in mixed:
        if ids:
            print(f"mutation-trim: still names deleted mutations: {h}: {', '.join(ids)}")
        else:
            print(f"mutation-trim: check by hand: {h}")
    if not dry:
        with open(SCRIPT, "w", encoding="utf-8") as f:
            f.write(new_src)
        with open(DOC, "w", encoding="utf-8") as f:
            f.write(new_doc)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
