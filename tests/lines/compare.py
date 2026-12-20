"""The decoded line tables of tests/lines/run.sh (M11 D1b2).

compare.py rows OBJ: print the decoded rows of OBJ, one per line, as
"file line address" (readelf --debug-dump=decodedline; the end of a
sequence has line "-").

compare.py calls OBJ: print the row of each call of OBJ, in address
order, as "callee file line".

compare.py gcc FIXTURE LEVEL LEAN.o GCC.o: compare lean-cc's rows (from
vcc-line-rows) with GCC's for a multi-line fixture (FIXTURES below).
A row is its file and line:

* each function's first row is its definition's (the declarator's line:
  GCC gives the prologue the opening brace's line instead);
* lean-cc's calls are FIXTURES' (each callee, its calls' count and their
  rows), GCC calls the same callees but those FIXTURES says it inlines
  at -O1, and each has GCC's rows;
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

# For each fixture: its file, the functions with their definitions' lines,
# each callee with its calls' lines (in address order, as lean-cc lays
# them out), the lines only GCC has a row for at -O0, and the callees GCC
# inlines at -O1 (it calls every other one).
FIXTURES = {
    "two": {"file": "two.c", "funcs": {"f": 3, "h": 12}, "calls": {"g": [5]},
            "gcc_only": {4, 10}},
    "multi": {"file": "multi.c", "funcs": {"sum": 5, "twice": 26, "use": 32},
              "calls": {"g": [11], "h": [13], "k": [17], "twice": [35]},
              "gcc_only": {6, 18, 23, 27, 29, 33, 38}, "gcc_inlined_O1": {"twice"}},
}


def run(args):
    return subprocess.run(args, capture_output=True, text=True, check=True,
                          env={"LC_ALL": "C", "PATH": "/usr/bin:/bin"}).stdout


def rows(obj):
    """The decoded rows: (address, line or None, file)."""
    out = []
    for l in run(["readelf", "--debug-dump=decodedline", obj]).splitlines():
        # The name may hold spaces: the line and address are read from
        # the right of it.
        m = re.match(r"^(.*?\S)\s+(\d+|-)\s+(0x[0-9a-f]+|0)(\s+\d+)?(\s+x)?\s*$", l)
        if m:
            out.append((int(m.group(3), 16), None if m.group(2) == "-" else int(m.group(2)), m.group(1)))
    return out


def row_at(rs, addr):
    """The row (file, line) whose range holds addr: the last row at or
    before it, in table order; None past the end of its sequence."""
    best = None
    for a, line, f in rs:
        if a <= addr:
            best = None if line is None else (f, line)
    return best


def base(name):
    """A symbol's name without the unit's tag (an internal function's
    label is `tag.name`)."""
    return name.rsplit(".", 1)[-1]


def symbols(obj):
    """Symbols defined in .text (functions, and the section's start
    label): name (without a tag) -> address. Callers look up the fixture's
    functions."""
    out = {}
    for l in run(["nm", obj]).splitlines():
        p = l.split()
        if len(p) == 3 and p[1] in "tT":
            out[base(p[2])] = int(p[0], 16)
    return out


def calls(obj):
    """(address, callee) of each call, in address order: by the relocation
    on the line after it, or else its resolved target (without a tag)."""
    out, pending = [], None
    for l in run(["objdump", "-dr", "--no-show-raw-insn", obj]).splitlines():
        m = re.match(r"^\s+[0-9a-f]+: R_X86_64_\w+\s+([\w.]+)", l)
        if m:
            if pending is not None:
                out.append((pending[0], base(m.group(1))))
                pending = None
            continue
        if pending is not None:
            out.append(pending)
            pending = None
        m = re.match(r"^\s+([0-9a-f]+):\s+call\s+([0-9a-f]+)?\s*(<([\w.]+)(\+0x0)?>)?", l)
        if m:
            pending = (int(m.group(1), 16), base(m.group(4)) if m.group(4) else None)
    if pending is not None:
        out.append(pending)
    return out


def main(argv):
    if argv[1:2] == ["rows"]:
        for a, line, f in rows(argv[2]):
            print(f, "-" if line is None else line, hex(a))
        return 0
    if argv[1:2] == ["calls"]:
        rs = rows(argv[2])
        for a, callee in calls(argv[2]):
            r = row_at(rs, a)
            print(callee, *(r if r else ("-", "-")))
        return 0
    _, _, fixture, level, lean, gcc = argv
    fx = FIXTURES[fixture]
    bad = []
    lr, gr = rows(lean), rows(gcc)
    if not lr:
        bad.append("lean-cc's object has no rows")
    syms = symbols(lean)
    for fn, line in fx["funcs"].items():
        if fn not in syms:
            bad.append(f"no function {fn}")
        elif row_at(lr, syms[fn]) != (fx["file"], line):
            bad.append(f"{fn}'s first row is {row_at(lr, syms[fn])}, not its definition's {line}")
    def call_rows(obj, rs):
        out = {}
        for a, callee in calls(obj):
            out.setdefault(callee, []).append(row_at(rs, a))
        return out
    lc, gc = call_rows(lean, lr), call_rows(gcc, gr)
    want = {c: [(fx["file"], l) for l in ls] for c, ls in fx["calls"].items()}
    if lc != want:
        bad.append(f"lean-cc's calls {lc}, expected {want}")
    inlined = fx.get("gcc_inlined_O1", set()) if level == "-O1" else set()
    if set(gc) != set(want) - inlined:
        bad.append(f"GCC's callees {sorted(gc)}, expected {sorted(set(want) - inlined)}")
    for callee in sorted(gc):
        if callee not in want:
            bad.append(f"GCC calls {callee}, which the fixture does not list")
        elif sorted(gc[callee]) != sorted(want[callee]):
            bad.append(f"the calls of {callee}: GCC's rows {gc[callee]}, lean-cc's {want[callee]}")
    if not gc:
        bad.append("GCC has no call to compare")
    files = {f for _, _, f in lr + gr}
    if files != {fx["file"]}:
        bad.append(f"rows in files {sorted(files)}, not just {fx['file']}")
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
