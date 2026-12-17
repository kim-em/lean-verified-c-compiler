#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC.
"""Check GitHub workflow files for expressions in contexts GitHub rejects.

GitHub refuses a workflow, starting none of its jobs, if workflow-level or
job-level `env:` uses a context that is not available there (for example
`runner`, which exists only once a job is on a runner). This is a
dependency-free check of that rule, with each scope's own allowlist;
`actionlint` ($ACTIONLINT, else on PATH) is run as well, with
.github/actionlint.yaml. With --require-actionlint (or
REQUIRE_ACTIONLINT=1, which CI sets, with the release pinned in
tests/MANIFEST [actionlint]) a missing actionlint is an error.

actionlint checks each `run:` script with shellcheck when it can find one,
so its verdict used to depend on whether the host had shellcheck: the
hosted runner has it, a dev host may not, and the same workflow passed
locally and failed in CI. Shellcheck is therefore passed explicitly
($SHELLCHECK, else on PATH): when it is found it is used, when it is not,
the integration is turned off and that is said on stderr, and in the
required mode a missing shellcheck is an error like a missing actionlint.
actionlint's pyflakes integration (for `shell: python` steps, which no
workflow here has) is always off, so nothing else depends on the host.

Usage: workflow_check.py [--no-actionlint | --require-actionlint] FILE.yml..."""
import os, re, shutil, subprocess, sys

# The contexts available in each scope's env (GitHub's context-availability
# table): workflow-level env sees no job, so no matrix, needs or strategy.
ENV_OK = {
    "workflow-level": {"github", "inputs", "secrets", "vars"},
    "job-level": {"github", "inputs", "matrix", "needs", "secrets", "strategy", "vars"},
}
EXPR = re.compile(r"\$\{\{(.*?)\}\}")
CTX = re.compile(r"(?<![\w.'\"])([A-Za-z_][\w-]*)\s*(?:\.|\[)")


def env_problems(path):
    out = []
    with open(path) as f:
        lines = f.read().split("\n")
    in_jobs = False
    i = 0
    while i < len(lines):
        line = lines[i]
        if re.match(r"^jobs:\s*$", line):
            in_jobs = True
        # env: at top level (indent 0) or job level (indent 4 under jobs:).
        m = re.match(r"^( *)env:\s*(.*)$", line)
        if m and (len(m.group(1)) == 0 or (in_jobs and len(m.group(1)) == 4)):
            ind = len(m.group(1))
            scope = "job-level" if ind else "workflow-level"
            block = [(i, m.group(2))]
            j = i + 1
            while j < len(lines) and (not lines[j].strip() or
                                      len(lines[j]) - len(lines[j].lstrip()) > ind):
                block.append((j, lines[j]))
                j += 1
            for k, text in block:
                for e in EXPR.findall(text):
                    for c in CTX.findall(e):
                        if c not in ENV_OK[scope]:
                            out.append(f"{path}:{k + 1}: context \"{c}\" is not "
                                       f"available in {scope} env")
            i = j
            continue
        i += 1
    return out


def main(argv):
    mode = "auto"
    if argv and argv[0] in ("--no-actionlint", "--require-actionlint"):
        mode, argv = argv[0][2:], argv[1:]
    if mode == "auto" and os.environ.get("REQUIRE_ACTIONLINT") == "1":
        mode = "require-actionlint"
    probs = []
    for p in argv:
        probs += env_problems(p)
    for p in probs:
        print(p)
    rc = 1 if probs else 0
    if mode == "no-actionlint":
        return rc
    al = os.environ.get("ACTIONLINT") or shutil.which("actionlint")
    if al and not os.access(al, os.X_OK):
        print(f"workflow_check: ACTIONLINT={al} is not executable", file=sys.stderr)
        return 1
    if al:
        sc = os.environ.get("SHELLCHECK") or shutil.which("shellcheck")
        # A bare name is looked up on PATH, as actionlint would; whatever
        # is found is passed as an absolute path, so actionlint runs
        # exactly the file checked here.
        if sc and os.sep not in sc:
            sc = shutil.which(sc) or sc
        if sc:
            sc = os.path.abspath(sc)
        if sc and not (os.path.isfile(sc) and os.access(sc, os.X_OK)):
            print(f"workflow_check: SHELLCHECK={sc} is not an executable file", file=sys.stderr)
            return 1
        if not sc:
            if mode == "require-actionlint":
                print("workflow_check: shellcheck is required with actionlint (REQUIRE_ACTIONLINT=1) but not found: "
                      "install it or set SHELLCHECK", file=sys.stderr)
                return 1
            print("workflow_check: shellcheck not found; actionlint runs without it", file=sys.stderr)
        root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        cfg = os.path.join(root, ".github", "actionlint.yaml")
        cmd = ([al] + (["-config-file", cfg] if os.path.exists(cfg) else [])
               + ["-shellcheck=" + (sc or ""), "-pyflakes="] + argv)
        try:
            if subprocess.run(cmd).returncode != 0:
                rc = 1
        except OSError as e:
            print(f"workflow_check: cannot run actionlint: {e}", file=sys.stderr)
            rc = 1
    elif mode == "require-actionlint":
        print("workflow_check: actionlint is required (REQUIRE_ACTIONLINT=1) but not found: "
              "run bench/fetch.sh actionlint and set ACTIONLINT", file=sys.stderr)
        return 1
    else:
        print("workflow_check: actionlint not found; context check only",
              file=sys.stderr)
    return rc


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
