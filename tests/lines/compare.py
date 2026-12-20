"""The decoded line tables of tests/lines/run.sh (M11 D1b2).

compare.py rows OBJ: print the decoded rows of OBJ, one per line, as
"file line address" (readelf --debug-dump=decodedline; the end of a
sequence has line "-").

compare.py gcc FIXTURE LEVEL LEAN.o GCC.o: compare lean-cc's rows (from
vcc-line-rows) with GCC's for a multi-line fixture (FIXTURES below):

* each function's first row is its definition's line (the declarator's:
  GCC gives the prologue the opening brace's line instead);
* each call has the row of GCC's call, matched by callee in address order;
* at -O0, every line lean-cc has a row for is one GCC has a row for, or
  a definition's line; every line GCC has a row for that lean-cc has none
  for is a line FIXTURES lists (an opening or closing brace, or a
  statement with no expression, which has its enclosing statement's
  line until D1b4).

Exit status 0 when every check holds, 1 otherwise (with the reasons).
"""
import re
import subprocess
import sys

# For each fixture: the functions with their definitions' lines, and the
# lines only GCC has a row for at -O0.
FIXTURES = {
    "two": {"funcs": {"f": 3, "h": 12}, "gcc_only": {4, 10}},
    "multi": {"funcs": {"sum": 5, "twice": 26, "use": 32},
              "gcc_only": {6, 18, 23, 27, 29, 33, 38}},
}


def run(args):
    return subprocess.run(args, capture_output=True, text=True, check=True,
                          env={"LC_ALL": "C", "PATH": "/usr/bin:/bin"}).stdout


def rows(obj):
    """The decoded rows: (address, line or None, file)."""
    out = []
    for l in run(["readelf", "--debug-dump=decodedline", obj]).splitlines():
        m = re.match(r"^(\S+)\s+(\d+|-)\s+(0x[0-9a-f]+|0)(\s|$)", l)
        if m:
            out.append((int(m.group(3), 16), None if m.group(2) == "-" else int(m.group(2)), m.group(1)))
    return out


def line_at(rs, addr):
    """The line of the row whose range holds addr."""
    best = None
    for a, line, _ in sorted(rs, key=lambda r: r[0]):
        if a <= addr:
            best = line
    return best


def symbols(obj):
    """Function symbols defined in .text: name -> address."""
    out = {}
    for l in run(["nm", obj]).splitlines():
        p = l.split()
        if len(p) == 3 and p[1] in "tT":
            out[p[2]] = int(p[0], 16)
    return out


def calls(obj):
    """(address, callee) of each call, in address order: by its relocation,
    or its resolved target."""
    out, pending = [], None
    for l in run(["objdump", "-dr", "--no-show-raw-insn", obj]).splitlines():
        m = re.match(r"^\s+([0-9a-f]+):\s+call\s+([0-9a-f]+)?\s*(<([\w.]+)(\+0x0)?>)?", l)
        if m:
            if pending is not None:
                out.append(pending)
            pending = (int(m.group(1), 16), m.group(4))
            continue
        m = re.match(r"^\s+[0-9a-f]+: R_X86_64_\w+\s+([\w.]+)", l)
        if m and pending is not None:
            out.append((pending[0], m.group(1)))
            pending = None
    if pending is not None:
        out.append(pending)
    return out


def main(argv):
    if argv[1:2] == ["rows"]:
        for a, line, f in rows(argv[2]):
            print(f, "-" if line is None else line, hex(a))
        return 0
    _, _, fixture, level, lean, gcc = argv
    fx = FIXTURES[fixture]
    bad = []
    lr, gr = rows(lean), rows(gcc)
    if not lr:
        bad.append("lean-cc's object has no rows")
    # An internal function's label is qualified by the unit's tag (`tag.name`).
    syms = {n.rsplit(".", 1)[-1]: a for n, a in symbols(lean).items()}
    for fn, line in fx["funcs"].items():
        if fn not in syms:
            bad.append(f"no function {fn}")
        elif line_at(lr, syms[fn]) != line:
            bad.append(f"{fn}'s first row is line {line_at(lr, syms[fn])}, not its definition's {line}")
    def call_lines(obj, rs):
        out = {}
        for a, callee in calls(obj):
            out.setdefault(callee, []).append(line_at(rs, a))
        return out
    lc, gc = call_lines(lean, lr), call_lines(gcc, gr)
    # A static callee GCC inlined at -O1 has no call in GCC's object.
    for callee in sorted(set(lc) & set(gc)):
        if sorted(lc[callee]) != sorted(gc[callee]):
            bad.append(f"the calls of {callee}: lines {lc[callee]}, GCC's {gc[callee]}")
    if not set(lc) & set(gc):
        bad.append("no call compared")
    if level == "-O0":
        ll = {l for _, l, _ in lr if l is not None}
        gl = {l for _, l, _ in gr if l is not None}
        decl = set(fx["funcs"].values())
        if not ll <= gl | decl:
            bad.append(f"lines only lean-cc has: {sorted(ll - gl - decl)}")
        if gl - ll != fx["gcc_only"]:
            bad.append(f"lines only GCC has: {sorted(gl - ll)}, expected {sorted(fx['gcc_only'])}")
    for b in bad:
        print(b)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
