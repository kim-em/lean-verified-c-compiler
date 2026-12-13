#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC.
"""Check GitHub workflow files for expressions in contexts GitHub rejects.

GitHub refuses a workflow, starting none of its jobs, if workflow-level or
job-level `env:` uses a context that is not available there (for example
`runner`, which exists only once a job is on a runner). This is a
dependency-free check of that rule; `actionlint` (if found as $ACTIONLINT
or on PATH) is run as well, with .github/actionlint.yaml.

Usage: workflow_check.py [--no-actionlint] FILE.yml..."""
import os, re, shutil, subprocess, sys

# Contexts available in workflow- and job-level env (GitHub's
# context-availability table).
ENV_OK = {"github", "inputs", "matrix", "needs", "secrets", "strategy", "vars"}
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
            block = [(i, m.group(2))]
            j = i + 1
            while j < len(lines) and (not lines[j].strip() or
                                      len(lines[j]) - len(lines[j].lstrip()) > ind):
                block.append((j, lines[j]))
                j += 1
            for k, text in block:
                for e in EXPR.findall(text):
                    for c in CTX.findall(e):
                        if c not in ENV_OK:
                            where = "job-level" if ind else "workflow-level"
                            out.append(f"{path}:{k + 1}: context \"{c}\" is not "
                                       f"available in {where} env")
            i = j
            continue
        i += 1
    return out


def main(argv):
    use_al = True
    if argv and argv[0] == "--no-actionlint":
        use_al, argv = False, argv[1:]
    probs = []
    for p in argv:
        probs += env_problems(p)
    for p in probs:
        print(p)
    rc = 1 if probs else 0
    al = os.environ.get("ACTIONLINT") or shutil.which("actionlint")
    if use_al and al:
        root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        cfg = os.path.join(root, ".github", "actionlint.yaml")
        cmd = [al] + (["-config-file", cfg] if os.path.exists(cfg) else []) + argv
        if subprocess.run(cmd).returncode != 0:
            rc = 1
    elif use_al:
        print("workflow_check: actionlint not found; context check only",
              file=sys.stderr)
    return rc


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
