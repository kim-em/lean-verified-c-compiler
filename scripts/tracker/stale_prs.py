#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""Flag `prs` entries of scripts/tracker/unblockers.toml that are no longer
open pull requests (merged or closed): `prs` lists the open PRs that carry
an unblocker's work, and the tracker page links them as such.

Usage: python3 -I scripts/tracker/stale_prs.py [--unblockers PATH] [--repo OWNER/REPO]

Reads each listed PR's state once with `gh pr view` (GH_TOKEN or gh's own
login; the token needs pull-request read access). Prints one GitHub
Actions warning per `prs` entry whose PR is not open, or whose state
cannot be read (a PR listed by two unblockers gives two), then a summary
line. Exit status: 0 every listed PR is open, 1 some are not (or could not
be read), 2 a usage or data error. The tracker workflow runs it in a job
of its own, as a warning only: a stale entry does not stop the page from
publishing."""
import argparse
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import generate  # noqa: E402

REPO = "kim-em/lean-verified-c-compiler"


def gh_state(repo, n):
    """The PR's state (OPEN, MERGED, CLOSED), or None if gh cannot read it."""
    try:
        # (Bytes: an answer that is not UTF-8 is a state not read, decoded
        # below, not an exception that stops the other checks.)
        r = subprocess.run(["gh", "pr", "view", str(n), "-R", repo, "--json", "state"],
                           capture_output=True, timeout=120)
    except (OSError, subprocess.TimeoutExpired):
        return None
    if r.returncode != 0:
        return None
    try:
        st = json.loads(r.stdout.decode("utf-8")).get("state")
    except (ValueError, AttributeError):
        return None
    # Any other answer is no state read.
    return st if st in ("OPEN", "MERGED", "CLOSED") else None


def stale(ubs, state_of):
    """(unblocker id, PR number, state or None), yielded as each is found,
    for every `prs` entry whose PR is not OPEN, in the file's order; each
    PR's state is read once. A state other than MERGED or CLOSED is None
    (not read)."""
    seen = {}
    for uid, u in ubs.items():
        for n in u.get("prs", []):
            if n not in seen:
                st = state_of(n)
                seen[n] = st if st in ("OPEN", "MERGED", "CLOSED") else None
            if seen[n] != "OPEN":
                yield uid, n, seen[n]


def main(argv=None, state_of=None):
    """STATE_OF (number -> state or None) defaults to gh_state on --repo."""
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--unblockers", default=os.path.join(HERE, "unblockers.toml"))
    ap.add_argument("--repo", default=REPO)
    a = ap.parse_args(argv)
    try:
        ubs, _ = generate.load_unblockers(a.unblockers)
    except (OSError, generate.DataError, ValueError) as e:
        print(f"stale_prs: {e}", file=sys.stderr)
        return 2
    # Each warning as soon as it is known (flushed): a run cut short still
    # shows those found.
    bad = []
    for uid, n, st in stale(ubs, state_of or (lambda n: gh_state(a.repo, n))):
        bad.append((uid, n, st))
        what = f"is {st.lower()}" if st else "could not be read (gh pr view failed)"
        print(f"::warning::{os.path.relpath(a.unblockers)}: unblocker {uid} lists PR #{n}, which {what}; "
              "`prs` lists open PRs only", flush=True)
    total = sum(len(u.get("prs", [])) for u in ubs.values())
    unread = sum(1 for _, _, st in bad if st is None)
    print(f"stale_prs: of {total} `prs` entries, {len(bad) - unread} name a PR that is not open "
          f"and {unread} one whose state could not be read")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
