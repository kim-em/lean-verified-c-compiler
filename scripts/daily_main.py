#!/usr/bin/env python3
"""The report step of scripts/daily-main.sh (ledger 57:b; docs/TESTING.md,
*Daily local run of main*).

    daily_main.py report --state DIR --run DIR --slug OWNER/REPO [--no-issue]
    daily_main.py date

`report` reads one run directory written by scripts/daily-main.sh, works out
its failures, compares them with the earlier runs under DIR/runs (those whose
names sort before it), and files one GitHub issue for the new ones, unless an
open issue of this script's already lists all of them. It writes
RUN/report.json, which marks the run reported: only reported runs are
baselines. `date` prints the date and time in Sydney (AEDT, or AEST in
winter), as titles give it.

A run directory holds:
  meta.json       {"rev", "subject", "date", "wt", "state"}
  setup.txt       one line per setup error (missing if none)
  plan.txt        the checks the suite was to run, one name per line
                  (missing if the suite never started)
  checks.tsv      NAME<TAB>STATUS<TAB>COMMAND per check run so far; STATUS is
                  the exit status, or "skip" when it was not run
  logs/NAME.log   each check's output; logs/tests.log is tests/run.sh's

A failure is identified by its key, one line of text: "setup: MESSAGE";
"build: MODULE failed" for each target Lake reports failing; "NAME: LINE"
for each FAIL line of a check (tests/run.sh is the check "tests"); and
otherwise "NAME: COMMAND failed". Lines are normalised: the worktree's, the
run's and the state directory's paths, the suffixes of mktemp names in
temporary directories and user-space addresses are replaced. The same key
twice in one run is numbered (" [2]").

The baseline of each source (setup and each check) is the newest earlier
reported run that observed that source completely (the check ran to its
end: no timeout or kill, and for the tests their summary), so a run whose
build failed, and so skipped the rest, or that was cut short, does not make
the next day's old failures new. A failure is new if its key is not in its
source's baseline. New failures that could not be filed (gh failing,
--no-issue, or more than one issue body holds) are carried forward in each
report's "unfiled" until a run files them, whether or not they still fail.
"""
import argparse
import collections
import datetime
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

TITLE_PREFIX = "Daily main run "
KEYS_MARK = "<!-- daily-main keys: "
KEYS_END = " -->"
MAX_BODY = 60000
DETAIL_LINES = 15
LINE_CHARS = 400
TAIL_LINES = 15
INCOMPLETE = {"124", "137", "143"}  # timeout, SIGKILL, SIGTERM: cut short


def zone():
    try:
        from zoneinfo import ZoneInfo
        return ZoneInfo("Australia/Sydney")
    except Exception:  # no tz database: fixed AEDT
        return datetime.timezone(datetime.timedelta(hours=11), "AEDT")


def clip(s, n=LINE_CHARS):
    return s if len(s) <= n else s[: n - 3] + "..."


class Log:
    """One pass over a log, keeping bounded parts of it: its FAIL lines, its
    first error lines, the targets Lake reports failing, its last lines, and
    its summary (tests/run.sh's last line, "N passed, M failed...")."""

    def __init__(self, path, max_fail=5000):
        self.fails, self.errors, self.failed_targets = [], [], []
        self.tail = collections.deque(maxlen=TAIL_LINES)
        self.summary = None
        try:
            f = open(path, errors="replace")
        except OSError:
            return
        with f:
            for raw in f:
                l = raw[:4 * LINE_CHARS].rstrip("\n")
                if l.startswith("FAIL ") and len(self.fails) < max_fail:
                    self.fails.append(l)
                if len(self.errors) < DETAIL_LINES and re.search(r"error|fail|FAIL|Error|sorry", l):
                    self.errors.append(clip(l))
                m = re.match(r"✖ \[\d+/\d+\] \S+ (\S+)", l)
                if m and len(self.failed_targets) < 1000:
                    self.failed_targets.append(m.group(1))
                if l.strip():
                    self.tail.append(clip(l))
        if self.tail and re.fullmatch(r"\d+ passed, \d+ failed.*", self.tail[-1]):
            self.summary = self.tail[-1]

    def detail(self):
        return list(self.errors) if self.errors else (list(self.tail) or ["(no output)"])


class Normaliser:
    def __init__(self, meta, run):
        self.paths = []
        for name, p in (("<run>", run), ("<wt>", meta.get("wt")), ("<state>", meta.get("state"))):
            if p:
                for q in {str(p).rstrip("/"), os.path.realpath(str(p))}:
                    self.paths.append((q, name))
        # Longest first: the run directory (inside the state directory) is
        # replaced before the state directory.
        self.paths.sort(key=lambda x: -len(x[0]))

    def __call__(self, s):
        for p, name in self.paths:
            s = s.replace(p, name)
        # mktemp names (PREFIX.XXXXXX, PREFIX-XXXXXX, tmpXXXXXXXX) in a
        # temporary directory: the run's TMPDIR, /var/tmp or /tmp.
        s = re.sub(r"((?:<run>/tmp|/var/tmp|/tmp)/(?:[^/\s:'\"),]*?[.-])?)[A-Za-z0-9_]{6,12}(?=[/\s:'\"),]|$)",
                   r"\1XXXXXX", s)
        s = re.sub(r"\btmp\.[A-Za-z0-9]{6,}", "tmp.XXXXXX", s)
        # User-space addresses (ASLR): twelve hexadecimal digits from 0x55,
        # 0x56 or 0x7f. Other hexadecimal values are data and are kept.
        s = re.sub(r"\b0x(?:55|56|7f)[0-9a-f]{10}\b", "0xADDR", s)
        return s.rstrip()


def collect(run):
    """The failures of one run: ({key: {"source", "detail"}}, complete
    sources, sources it observed at all)."""
    run = Path(run)
    meta = json.loads((run / "meta.json").read_text())
    norm = Normaliser(meta, run)
    fails = []  # (source, key, detail)
    complete, seen_sources = {"setup"}, {"setup"}
    for l in read_small(run / "setup.txt"):
        if l.strip():
            fails.append(("setup", "setup: " + norm(l.strip()), [clip(l)]))
    plan = [l.strip() for l in read_small(run / "plan.txt") if l.strip()]
    rows = {}
    for l in read_small(run / "checks.tsv"):
        if not l.strip():
            continue
        parts = l.split("\t")
        if len(parts) != 3 or parts[0] in rows:
            fails.append(("setup", "setup: a malformed line in checks.tsv", [clip(l)]))
            continue
        rows[parts[0]] = (parts[1], parts[2])
    for name in plan + [n for n in rows if n not in plan]:
        status, cmd = rows.get(name, (None, None))
        if status == "skip":
            continue
        seen_sources.add(name)
        log = Log(run / "logs" / f"{name}.log")
        cut = status is None or status in INCOMPLETE
        fails += check_failures(name, status, cmd, log, norm)
        if cut:
            fails.append((name, f"{name}: did not run to the end"
                          + (" (the suite stopped before it finished)" if status is None else f" (exit status {status})"),
                          list(log.tail) or ["(no output)"]))
        elif name != "tests" or log.summary:
            complete.add(name)
    out = {}
    for source, key, detail in fails:
        k, i = key, 1
        while k in out:
            i += 1
            k = f"{key} [{i}]"
        out[k] = {"source": source, "detail": detail}
    return out, complete, seen_sources


def read_small(p, limit=1 << 20):
    try:
        with open(p, errors="replace") as f:
            return f.read(limit).splitlines()
    except OSError:
        return []


def check_failures(name, status, cmd, log, norm):
    if name == "tests":
        return tests_failures(log, status, norm)
    out = [(name, f"{name}: " + norm(l[5:].strip()), [clip(l)]) for l in log.fails]
    if name == "build":
        out += [(name, f"build: {t} failed", log.detail()) for t in dict.fromkeys(log.failed_targets)]
    if status not in (None, "0") and not out:
        out.append((name, f"{name}: {cmd} failed", [f"exit status {status}"] + log.detail()))
    return out


def tests_failures(log, status, norm):
    out = [("tests", "tests: " + norm(l[5:].strip()), [clip(l)]) for l in log.fails]
    tail = list(log.tail) or ["(no output)"]
    last = list(log.tail)[-1] if log.tail else "(no output)"
    if not log.summary:
        # Stopped before its summary: the key keeps its last line, so that
        # another reason to stop is another failure.
        if status is not None and status not in INCOMPLETE:
            out.append(("tests", "tests: tests/run.sh stopped before its summary: " + norm(last), [f"exit status {status}"] + tail))
        return out
    summary = log.summary
    m = re.match(r"(\d+) passed, (\d+) failed", summary)
    passed, failed = int(m.group(1)), int(m.group(2))
    if status not in (None, "0", "1") and status not in INCOMPLETE:
        out.append(("tests", f"tests: tests/run.sh exited {status} after its summary", tail))
    if failed > len(log.fails):
        out.append(("tests", "tests: the summary counts more failures than there are FAIL lines", [summary] + tail))
    if status == "0" and failed:
        out.append(("tests", "tests: tests/run.sh exited 0 with failures counted", [summary]))
    if status not in (None, "0") and not log.fails and not failed:
        out.append(("tests", "tests: tests/run.sh failed without a FAIL line: " + norm(last), [f"exit status {status}"] + tail))
    if passed == 0:
        out.append(("tests", "tests: tests/run.sh passed no test", [summary]))
    return out


def reported_runs(state, current):
    """The reported runs before CURRENT, oldest first."""
    runs = []
    d = Path(state) / "runs"
    if d.is_dir():
        for r in sorted(d.iterdir()):
            if r.name >= Path(current).name or not (r / "report.json").is_file():
                continue
            try:
                runs.append((r, json.loads((r / "report.json").read_text())))
            except (OSError, ValueError):
                continue
    return runs


def compare(failures, seen_sources, earlier):
    """The keys new against each source's baseline, and each baseline's run."""
    base = {}
    for source in sorted(seen_sources):
        base[source] = None
        for r, rep in reversed(earlier):
            if source in rep.get("complete", []):
                base[source] = (r.name, {k for k, v in rep["failures"].items() if v["source"] == source})
                break
    new = [k for k, v in failures.items() if base.get(v["source"]) is None or k not in base[v["source"]][1]]
    return new, {s: (b[0] if b else None) for s, b in base.items()}


def key_hash(k):
    return hashlib.sha256(k.encode()).hexdigest()[:12]


def fence(lines):
    longest = max([len(m) for l in lines for m in re.findall(r"`+", l)] + [2])
    f = "`" * (longest + 1)
    return [f + "text"] + lines + [f]


def issue_body(meta, run, items, totals, base):
    """The body for ITEMS ({key: entry}, in order) and the keys it holds
    (all of them, or as many as fit)."""
    n = len(items)
    head = [
        f"The daily full local run of main (`scripts/daily-main.sh`, docs/TESTING.md, *Daily local run of main*) "
        f"found {n} failure{'s' if n != 1 else ''} that the runs before had not, or had not filed.",
        "",
        f"- Main revision: `{meta['rev']}` ({meta.get('subject', '')})",
        f"- Run: {meta['date']}; logs in `{run}` on the dev host",
        "- Compared with: " + (", ".join(f"{s}: {b or 'no earlier run'}" for s, b in sorted(base.items()))),
        f"- Totals: {totals}",
        "",
        "## New failures",
        "",
    ]
    keys = list(items)
    # The key hashes of this issue's failures always go in whole; if they
    # do not fit, the issue holds fewer failures and the rest are left.
    while len("\n".join(head)) + 13 * len(keys) + 400 > MAX_BODY and len(keys) > 1:
        keys = keys[: len(keys) * 3 // 4]
    more = n - len(keys)
    marker = KEYS_MARK + " ".join(key_hash(k) for k in keys) + KEYS_END
    end = ([f"{more} more are left for the next run's issue.", ""] if more else []) + [marker]
    budget = MAX_BODY - len("\n".join(head + end)) - 200
    # Then the names, as many as fit, and the details, whole blocks only, so
    # that no fence is left open.
    names = []
    for k in keys:
        if sum(len(x) + 1 for x in names) + 320 > budget // 2:
            names.append(f"(and {len(keys) - len(names)} more: see the logs)")
            break
        names.append(clip(k, 300))
    tail = ["## All failures in this issue", ""] + fence(names) + [""] + end
    budget = MAX_BODY - len("\n".join(head + tail)) - 100
    detail, used = [], 0
    for k in keys:
        e = items[k]
        origin = "" if e.get("run") in (None, run.name) else \
            f"First seen in run {e['run']} ({e.get('date')}, `{e.get('rev', '?')[:12]}`), not filed then; " + \
            ("still failing." if e.get("today") else "not failing in this run.")
        b = [f"### {clip(k, 200)}", ""] + ([origin, ""] if origin else []) + fence(e["detail"]) + [""]
        size = len("\n".join(b)) + 1
        if used + size > budget:
            detail.append("(further details left out: see the logs)")
            detail.append("")
            break
        detail += b
        used += size
    return "\n".join(head + detail + tail), keys


def gh(*args):
    exe = os.environ.get("DAILY_MAIN_GH", "gh")
    return subprocess.run([exe, *args], capture_output=True, text=True, timeout=300)


def open_issue_hashes(slug):
    """[(number, set of key hashes)] of the open issues titled TITLE_PREFIX..."""
    r = gh("-R", slug, "issue", "list", "--state", "open", "--limit", "5000", "--json", "number,title,body")
    if r.returncode != 0:
        raise RuntimeError(f"gh issue list failed: {r.stderr.strip()[:500]}")
    out = []
    for i in json.loads(r.stdout):
        if not i["title"].startswith(TITLE_PREFIX):
            continue
        hs = set()
        for m in re.finditer(re.escape(KEYS_MARK) + r"([0-9a-f ]*)" + re.escape(KEYS_END), i.get("body") or ""):
            hs |= set(m.group(1).split())
        out.append((i["number"], hs))
    return out


def report(args):
    run = Path(args.run).resolve()
    meta = json.loads((run / "meta.json").read_text())
    failures, complete, seen_sources = collect(run)
    earlier = reported_runs(args.state, run)
    new, base = compare(failures, seen_sources, earlier)
    tl = Log(run / "logs" / "tests.log", max_fail=0)
    totals = (f"tests/run.sh: {tl.summary}" if tl.summary else "tests/run.sh: no summary") + \
        f"; {len(failures)} failure{'s' if len(failures) != 1 else ''} in all"
    # What to file: today's new failures, then those earlier runs could not file.
    items = {}
    for k in new:
        items[k] = dict(failures[k], run=run.name, date=meta["date"], rev=meta["rev"], today=True)
    if earlier:
        for k, e in earlier[-1][1].get("unfiled", {}).items():
            if k not in items:
                items[k] = dict(e, today=k in failures)
    rep = {"rev": meta["rev"], "date": meta["date"], "complete": sorted(complete), "seen": sorted(seen_sources),
           "failures": failures, "new": new, "baseline": base, "unfiled": {}, "issue": None}
    msg = []
    if items:
        try:
            if args.no_issue:
                raise RuntimeError("--no-issue")
            hashes = {key_hash(k) for k in items}
            covered = [num for num, hs in open_issue_hashes(args.slug) if hashes <= hs]
            if covered:
                rep["issue"] = f"#{covered[0]} (open, already lists them)"
                msg.append(f"{len(items)} new failures, all listed in open issue #{covered[0]}: no issue filed")
            else:
                body, keys = issue_body(meta, run, items, totals, base)
                n = len(keys)
                title = f"{TITLE_PREFIX}{meta['date']}: {n} new failure{'s' if n != 1 else ''}"
                (run / "issue.md").write_text(body)
                r = gh("-R", args.slug, "issue", "create", "--title", title, "--body-file", str(run / "issue.md"))
                if r.returncode != 0:
                    raise RuntimeError(f"gh issue create failed: {r.stderr.strip()[:500]}")
                rep["issue"] = r.stdout.strip()
                rep["unfiled"] = {k: {x: e[x] for x in ("source", "detail", "run", "date", "rev")}
                                  for k, e in items.items() if k not in keys}
                msg.append(f"filed {rep['issue']}: {title}")
        except (RuntimeError, OSError, ValueError, subprocess.TimeoutExpired) as e:
            rep["unfiled"] = {k: {x: v[x] for x in ("source", "detail", "run", "date", "rev")} for k, v in items.items()}
            msg.append(f"{len(items)} new failures, not filed ({e}); the next run files them")
    else:
        msg.append("no new failures")
    (run / "report.tmp").write_text(json.dumps(rep, indent=1))
    os.replace(run / "report.tmp", run / "report.json")
    print(f"daily-main: {run.name}: {totals}")
    for k in sorted(failures):
        print(("NEW  " if k in new else "OLD  ") + k)
    for m in msg:
        print("daily-main: " + m)
    return 1 if failures else 0


def main(argv):
    p = argparse.ArgumentParser(prog="daily_main.py")
    sub = p.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("report")
    r.add_argument("--state", required=True)
    r.add_argument("--run", required=True)
    r.add_argument("--slug", required=True)
    r.add_argument("--no-issue", action="store_true")
    sub.add_parser("date")
    args = p.parse_args(argv)
    if args.cmd == "date":
        print(datetime.datetime.now(zone()).strftime("%Y-%m-%d %H:%M %Z"))
        return 0
    return report(args)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
