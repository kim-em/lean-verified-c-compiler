# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""Test-case reduction for the differential harness (docs/TESTING.md,
*Reproducers*).

reduce_case(CASE_DIR) minimises CASE_DIR/prog.c while
`difftest.py check --meta CASE_DIR/meta.json` still accepts it (the same
failure class, and the program still a valid, in-slice, sanitizer-clean,
terminating program), and writes CASE_DIR/reduced.c and CASE_DIR/reduce.log.

The reducer is C-Reduce's successor cvise or C-Reduce itself when one is
on PATH (--reducer auto), else the built-in line-based reducer below:
  1. delete whole brace-balanced blocks (functions, if/else, while);
  2. unwrap an if/while/block, keeping its body; drop else branches;
  3. delete runs of lines, halving the run length down to single lines
     (delta debugging);
repeated until nothing changes. Lines that keep the generated program
terminating and well defined (loop-counter decrements, the budget checks,
the guards inside the dt_* helpers) are only ever deleted together with
their whole enclosing block, so most candidates that would loop or reach
undefined behaviour are never built.
"""

import hashlib
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
DIFFTEST = os.path.join(HERE, "difftest.py")

PROTECT = [
    re.compile(r"^\s*lc\d+ = lc\d+ - 1;$"),
    re.compile(r"^\s*dt_budget = dt_budget - 1;$"),
    re.compile(r"^\s*if \(dt_budget <= 0\)"),
]


def opens(line):
    return line.count("{") - line.count("}")


def block_end(lines, i):
    """For line i opening a block (it ends with "{"), return (j, e): j is
    the index of the line closing the statement (for an if with an else,
    the end of the else), and e the index of its "} else {" line or None.
    Braces are counted; the generator never puts them in literals."""
    d = 1
    e = None
    for j in range(i + 1, len(lines)):
        if d == 1 and lines[j].strip() == "} else {":
            e = j
        d += opens(lines[j])
        if d == 0:
            return j, e
    return None, None


def helper_region(lines):
    """Indices of lines inside the generated dt_* helper definitions."""
    prot = set()
    i = 0
    while i < len(lines):
        if re.match(r"^static int dt_\w+\(.*\) \{$", lines[i]):
            j, _ = block_end(lines, i)
            if j is None:
                break
            prot.update(range(i + 1, j + 1))
            i = j + 1
        else:
            i += 1
    return prot


def protected(lines):
    prot = helper_region(lines)
    for k, l in enumerate(lines):
        if any(p.match(l) for p in PROTECT):
            prot.add(k)
    return prot


class Reducer:
    def __init__(self, test, log):
        self.test = test
        self.log = log
        self.cache = {}
        self.tests = 0

    def ok(self, lines):
        key = hashlib.sha256("\n".join(lines).encode()).hexdigest()
        if key not in self.cache:
            self.tests += 1
            self.cache[key] = self.test(lines)
        return self.cache[key]

    def pass_blocks(self, lines):
        """Delete whole block statements, outermost first."""
        changed = False
        i = 0
        while i < len(lines):
            if lines[i].rstrip().endswith("{") and lines[i].strip() != "} else {" and i not in protected(lines):
                j, _ = block_end(lines, i)
                if j is not None:
                    cand = lines[:i] + lines[j + 1:]
                    if self.ok(cand):
                        lines[:] = cand
                        changed = True
                        continue
            i += 1
        return changed

    def pass_unwrap(self, lines):
        """Replace a block statement by its body; drop else branches."""
        changed = False
        i = 0
        while i < len(lines):
            s = lines[i].strip()
            prot = protected(lines)
            if s == "} else {" and i not in prot:
                j, _ = block_end(lines, i)
                if j is not None:
                    cand = lines[:i] + [lines[i].replace("} else {", "}")] + lines[j + 1:]
                    if self.ok(cand):
                        lines[:] = cand
                        changed = True
                        continue
            if s.endswith("{") and s != "} else {" and i not in prot and not re.match(r"^\S", lines[i]):
                j, e = block_end(lines, i)
                if j is not None and e is None and lines[j].strip() == "}":
                    body = lines[i + 1:j]
                    if re.match(r"^\s*while \(", lines[i]) and body:
                        body = body[1:]      # its counter decrement
                    cand = lines[:i] + body + lines[j + 1:]
                    if self.ok(cand):
                        lines[:] = cand
                        changed = True
                        continue
            i += 1
        return changed

    def pass_lines(self, lines):
        """Delta debugging over runs of deletable lines."""
        changed = False
        n = max(1, len(lines) // 2)
        while n >= 1:
            i = 0
            while i < len(lines):
                prot = protected(lines)
                idx = [k for k in range(i, min(i + n, len(lines)))]
                if any(k in prot for k in idx) or any(lines[k].strip() == "} else {" for k in idx):
                    i += 1 if n == 1 else n
                    continue
                cand = lines[:i] + lines[i + n:]
                if self.ok(cand):
                    lines[:] = cand
                    changed = True
                else:
                    i += n
            n //= 2
        return changed

    def run(self, lines):
        lines = list(lines)
        rounds = 0
        while True:
            rounds += 1
            before = len(lines)
            c1 = self.pass_blocks(lines)
            c2 = self.pass_unwrap(lines)
            c3 = self.pass_lines(lines)
            self.log(f"reduce: round {rounds}: {before} -> {len(lines)} lines ({self.tests} tests)")
            if not (c1 or c2 or c3):
                return lines


def interestingness_script(meta):
    """The shell script cvise / C-Reduce run as their interestingness test,
    in their work directory. Every path is shell-quoted, so a checkout or
    case directory whose path contains spaces or shell metacharacters
    still passes the right arguments."""
    argv = [sys.executable, "-I", DIFFTEST, "check", "--meta", meta, "prog.c"]
    return ("#!/bin/sh\n# Copyright (c) 2026 Lean FRO, LLC.\n"
            "exec " + " ".join(shlex.quote(a) for a in argv) + "\n")


def reduce_case(case, tool="auto", log=print, checker=None):
    """Minimise case/prog.c; return the path of case/reduced.c, or None
    if the original does not reproduce. `checker`, if given, is an
    in-process equivalent of `difftest.py check --meta case/meta.json`
    (a function from a path to bool), used by the built-in reducer."""
    src = os.path.join(case, "prog.c")
    meta = os.path.join(case, "meta.json")
    out = os.path.join(case, "reduced.c")
    logf = open(os.path.join(case, "reduce.log"), "w")

    def say(m):
        logf.write(m + "\n")
        logf.flush()
        log(m)

    def check(path):
        if checker is not None:
            return checker(path)
        p = subprocess.run([sys.executable, "-I", DIFFTEST, "check", "--meta", meta, path],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        return p.returncode == 0

    if not check(src):
        say(f"reduce: {src} does not reproduce its recorded failure; not reduced")
        logf.close()
        return None
    if tool == "auto":
        tool = next((t for t in ("cvise", "creduce") if shutil.which(t)), "builtin")
    say(f"reduce: {case} with {tool}")
    if tool in ("cvise", "creduce"):
        d = tempfile.mkdtemp(prefix="difftest-reduce-", dir=os.environ.get("TMPDIR"))
        try:
            shutil.copy(src, os.path.join(d, "prog.c"))
            script = os.path.join(d, "interesting.sh")
            with open(script, "w") as f:
                f.write(interestingness_script(meta))
            os.chmod(script, 0o755)
            p = subprocess.run([tool, script, "prog.c"], cwd=d, stdout=logf, stderr=logf)
            if p.returncode != 0:
                say(f"reduce: {tool} exited {p.returncode}")
                return None
            shutil.copy(os.path.join(d, "prog.c"), out)
        finally:
            shutil.rmtree(d, ignore_errors=True)
    else:
        d = tempfile.mkdtemp(prefix="difftest-reduce-", dir=os.environ.get("TMPDIR"))
        try:
            cand = os.path.join(d, "cand.c")

            def test(lines):
                with open(cand, "w") as f:
                    f.write("\n".join(lines) + "\n")
                return check(cand)

            with open(src) as f:
                lines = f.read().splitlines()
            r = Reducer(test, say)
            lines = r.run(lines)
            with open(out, "w") as f:
                f.write("\n".join(lines) + "\n")
        finally:
            shutil.rmtree(d, ignore_errors=True)
    if not check(out):
        say("reduce: internal error: the reduced program does not reproduce")
        logf.close()
        return None
    n0 = sum(1 for _ in open(src))
    n1 = sum(1 for _ in open(out))
    say(f"reduce: {n0} -> {n1} lines; reproducer {out}")
    logf.close()
    return out
