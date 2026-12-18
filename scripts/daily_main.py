#!/usr/bin/env python3
"""The report step of scripts/daily-main.sh (ledger 57:b; docs/TESTING.md,
*Daily local run of main*).

    daily_main.py report --state DIR --run DIR --slug OWNER/REPO [--no-issue]

reads one run directory written by scripts/daily-main.sh, works out its
failures, compares them with the earlier runs under DIR/runs, and files one
GitHub issue for the new ones, unless an open issue of this script's already
lists all of them. It writes RUN/report.json, which marks the run complete:
only complete runs are baselines.

A run directory holds:
  meta.json       {"rev", "subject", "date", "wt", "state"}
  setup.txt       one line per setup error (missing if none)
  plan.txt        the checks the suite was to run, one name per line
                  (missing if the suite never started)
  checks.tsv      NAME<TAB>STATUS<TAB>COMMAND per check run so far; STATUS is
                  the exit status, or "skip" when it was not run
  logs/NAME.log   each check's output; logs/tests.log is tests/run.sh's

A failure is identified by its key, one line of text: "setup: MESSAGE",
"NAME: COMMAND failed" for a check other than the tests, and "tests: LINE"
for each FAIL line of tests/run.sh (normalised: the worktree's, the run's
and the state directory's paths, mktemp suffixes and long hexadecimal
addresses replaced). The same key twice in one run is numbered (" [2]").

The baseline of each source (setup, each check, the tests) is the newest
earlier complete run in which that source ran, so a run whose build failed,
and so skipped the rest, does not make the next day's old test failures
new. A failure is new if its key is not in its source's baseline, or if an
earlier run found it new and could not file it (its "unfiled" keys, carried
forward while they still fail).
"""
import argparse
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


def zone():
    try:
        from zoneinfo import ZoneInfo
        return ZoneInfo("Australia/Sydney")
    except Exception:  # no tz database: fixed AEDT
        return datetime.timezone(datetime.timedelta(hours=11), "AEDT")


def aedt_now():
    return datetime.datetime.now(zone())


def read_lines(p):
    try:
        return Path(p).read_text(errors="replace").splitlines()
    except FileNotFoundError:
        return []


class Normaliser:
    def __init__(self, meta, run):
        self.paths = []
        for name, p in (("<run>", run), ("<wt>", meta.get("wt")), ("<state>", meta.get("state"))):
            if p:
                self.paths.append((str(p).rstrip("/"), name))
                rp = os.path.realpath(str(p))
                if rp != str(p).rstrip("/"):
                    self.paths.append((rp, name))
        # Longest first, so the run directory (inside the state directory)
        # is replaced before the state directory.
        self.paths.sort(key=lambda x: -len(x[0]))

    def __call__(self, s):
        for p, name in self.paths:
            s = s.replace(p, name)
        s = re.sub(r"\btmp\.[A-Za-z0-9]{6,}", "tmp.XXXXXX", s)
        s = re.sub(r"\b0x[0-9a-fA-F]{8,}\b", "0xADDR", s)
        return s.rstrip()


def clip(s, n=LINE_CHARS):
    return s if len(s) <= n else s[: n - 3] + "..."


def check_detail(log):
    lines = read_lines(log)
    hits = [l for l in lines if re.search(r"error|fail|FAIL|Error|sorry", l)]
    pick = hits[:DETAIL_LINES] if hits else lines[-DETAIL_LINES:]
    return [clip(l) for l in pick] or ["(no output)"]


def collect(run):
    """The failures of one run: ({key: (source, [detail lines])}, ran sources)."""
    run = Path(run)
    meta = json.loads((run / "meta.json").read_text())
    norm = Normaliser(meta, run)
    fails = []  # (source, key, detail)
    ran = {"setup"}
    for l in read_lines(run / "setup.txt"):
        if l.strip():
            fails.append(("setup", "setup: " + norm(l.strip()), [clip(l)]))
    plan = [l.strip() for l in read_lines(run / "plan.txt") if l.strip()]
    seen = set()
    for l in read_lines(run / "checks.tsv"):
        if not l.strip():
            continue
        parts = l.split("\t")
        if len(parts) != 3:
            fails.append(("setup", "setup: a malformed line in checks.tsv", [clip(l)]))
            continue
        name, status, cmd = parts
        seen.add(name)
        if status == "skip":
            continue
        ran.add(name)
        log = run / "logs" / f"{name}.log"
        if name == "tests":
            fails += tests_failures(log, status, norm)
        elif status != "0":
            fails.append((name, f"{name}: {cmd} failed", [f"exit status {status}"] + check_detail(log)))
    for name in plan:
        if name not in seen:
            ran.add(name)
            fails.append((name, f"{name}: did not run to the end (the suite stopped before it finished)",
                          check_detail(run / "logs" / f"{name}.log")))
    out = {}
    for source, key, detail in fails:
        k, i = key, 1
        while k in out:
            i += 1
            k = f"{key} [{i}]"
        out[k] = (source, detail)
    return out, ran


def tests_failures(log, status, norm):
    lines = read_lines(log)
    fails = [l for l in lines if l.startswith("FAIL ")]
    out = [("tests", "tests: " + norm(l[5:].strip()), [clip(l)]) for l in fails]
    summary = [l for l in lines if re.fullmatch(r"\d+ passed, \d+ failed.*", l)]
    tail = [clip(l) for l in lines[-DETAIL_LINES:]] or ["(no output)"]
    if not summary:
        out.append(("tests", "tests: tests/run.sh did not finish (no summary line)", [f"exit status {status}"] + tail))
    elif status != "0" and not fails:
        out.append(("tests", "tests: tests/run.sh failed without a FAIL line", [f"exit status {status}"] + tail))
    elif status == "0" and re.match(r"0 passed", summary[-1]):
        out.append(("tests", "tests: tests/run.sh passed no test", tail))
    return out


def complete_runs(state, current):
    runs = []
    d = Path(state) / "runs"
    if d.is_dir():
        for r in sorted(d.iterdir()):
            if r.resolve() == Path(current).resolve() or not (r / "report.json").is_file():
                continue
            try:
                runs.append((r, json.loads((r / "report.json").read_text())))
            except (OSError, ValueError):
                continue
    return runs  # oldest first


def compare(failures, ran, earlier):
    """New keys, and for each source the baseline run's name (or None)."""
    base = {}
    for source in ran:
        base[source] = None
        for r, rep in reversed(earlier):
            if source in rep.get("ran", []):
                base[source] = (r.name, {k for k, v in rep["failures"].items() if v["source"] == source})
                break
    pending = set(earlier[-1][1].get("unfiled", [])) if earlier else set()
    new = []
    for k, (source, _) in failures.items():
        b = base.get(source)
        if b is None or k not in b[1] or k in pending:
            new.append(k)
    return new, {s: (b[0] if b else None) for s, b in base.items()}


def key_hash(k):
    return hashlib.sha256(k.encode()).hexdigest()[:16]


def fence(lines):
    longest = max([len(m) for l in lines for m in re.findall(r"`+", l)] + [2])
    f = "`" * (longest + 1)
    return [f + "text"] + lines + [f]


def issue_body(meta, run, new, failures, totals, base):
    head = [
        f"The daily full local run of main (`scripts/daily-main.sh`, docs/TESTING.md, *Daily local run of main*) "
        f"found {len(new)} failure{'s' if len(new) != 1 else ''} that the earlier runs did not have.",
        "",
        f"- Main revision: `{meta['rev']}` ({meta.get('subject', '')})",
        f"- Run: {meta['date']}; logs in `{run}` on the bench host",
        f"- Compared with: " + (", ".join(f"{s}: {b or 'no earlier run'}" for s, b in sorted(base.items()))),
        f"- Totals: {totals}",
        "",
        "## New failures",
        "",
    ]
    detail, names = [], []
    for k in new:
        names.append(clip(k, 300))
        detail += [f"### {clip(k, 200)}", ""] + fence(failures[k][1]) + [""]
    marker = KEYS_MARK + " ".join(key_hash(k) for k in new) + KEYS_END
    tail = ["## All new failures", ""] + fence(names) + ["", marker]
    body = "\n".join(head + detail + tail)
    if len(body) > MAX_BODY:
        keep = []
        for line in detail:
            keep.append(line)
            if len("\n".join(head + keep + tail)) > MAX_BODY - 200:
                keep.pop()
                break
        body = "\n".join(head + keep + ["(details truncated; see the logs)", ""] + tail)
    if len(body) > MAX_BODY:
        body = "\n".join(head + ["(too many failures to list; see the logs)", "", marker])
    return body


def gh(*args, input=None):
    exe = os.environ.get("DAILY_MAIN_GH", "gh")
    return subprocess.run([exe, *args], input=input, capture_output=True, text=True, timeout=300)


def open_issue_keys(slug):
    """[(number, set of key hashes)] of the open issues titled TITLE_PREFIX..."""
    r = gh("-R", slug, "issue", "list", "--state", "open", "--limit", "1000", "--json", "number,title,body")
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
    failures, ran = collect(run)
    earlier = complete_runs(args.state, run)
    new, base = compare(failures, ran, earlier)
    tl = read_lines(run / "logs" / "tests.log")
    summ = [l for l in tl if re.fullmatch(r"\d+ passed, \d+ failed.*", l)]
    totals = (f"tests/run.sh: {summ[-1]}" if summ else "tests/run.sh: no summary") + \
        f"; {len(failures)} failure{'s' if len(failures) != 1 else ''} in all"
    rep = {"rev": meta["rev"], "date": meta["date"], "ran": sorted(ran),
           "failures": {k: {"source": s, "detail": d} for k, (s, d) in failures.items()},
           "new": new, "baseline": base, "unfiled": [], "issue": None}
    msg = []
    if new:
        n = len(new)
        title = f"{TITLE_PREFIX}{meta['date']}: {n} new failure{'s' if n != 1 else ''}"
        hashes = {key_hash(k) for k in new}
        try:
            if args.no_issue:
                raise RuntimeError("--no-issue")
            covered = [num for num, hs in open_issue_keys(args.slug) if hashes <= hs]
            if covered:
                rep["issue"] = f"#{covered[0]} (open, already lists them)"
                msg.append(f"{n} new failures, all listed in open issue #{covered[0]}: no issue filed")
            else:
                body = issue_body(meta, run, new, failures, totals, base)
                (run / "issue.md").write_text(body)
                r = gh("-R", args.slug, "issue", "create", "--title", title, "--body-file", str(run / "issue.md"))
                if r.returncode != 0:
                    raise RuntimeError(f"gh issue create failed: {r.stderr.strip()[:500]}")
                rep["issue"] = r.stdout.strip()
                msg.append(f"filed {rep['issue']}: {title}")
        except (RuntimeError, OSError, ValueError, subprocess.TimeoutExpired) as e:
            rep["unfiled"] = new
            msg.append(f"{n} new failures, not filed ({e}); the next run files them if they still fail")
    else:
        msg.append("no new failures")
    (run / "report.tmp").write_text(json.dumps(rep, indent=1))
    os.replace(run / "report.tmp", run / "report.json")
    print(f"daily-main: {meta['rev'][:12]}: {totals}")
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
    d = sub.add_parser("date")  # the run's date, as titles give it
    args = p.parse_args(argv)
    if args.cmd == "date":
        print(aedt_now().strftime("%Y-%m-%d %H:%M %Z"))
        return 0
    return report(args)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
