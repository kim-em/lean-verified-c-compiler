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
  state.txt       "setup", then "suite" while the suite runs, then "done"
  setup.txt       one line per setup error (missing if none)
  plan.txt        the checks the suite was to run, one name per line
                  (missing if the suite never started)
  checks.tsv      NAME<TAB>STATUS<TAB>COMMAND per check run so far; STATUS is
                  the exit status, or "skip" when it was not run
  logs/NAME.log   each check's output; logs/tests.log is tests/run.sh's

A failure is identified by its key, one line of text (ledger ack 108):
"setup: MESSAGE"; for a check other than the tests (the gate checks), its
name only, "NAME failed", with its log's last lines attached; and for
tests/run.sh (the check "tests"), "tests: NAME" for each FAIL line, NAME as
run.sh prints it, normalised: the worktree's, the run's and the state
directory's paths, the suffixes of mktemp names in temporary directories
and user-space addresses are replaced. The same key twice in one run is
numbered (" [2]"). Past MAX_FAILS FAIL lines the tests are saturated: one
key says so.

The baseline of each source (setup and each check) is the newest earlier
reported run that observed it. A gate check is observed whenever it ran;
the tests only when tests/run.sh ran to its end with a summary that agrees
with its exit status and its FAIL lines, unsaturated, so a run whose build
failed, and so skipped the rest, or that was cut short, does not make the
next day's old test failures new. A failure is new if its key is not in its
source's baseline. New failures that could not be filed (gh failing,
--no-issue, or more than one issue body holds) are kept in
STATE/pending.json until a run files them, whether or not they still fail;
they go first in the next issue. Before filing, the open issues are
checked for one that already lists the batch, and RUN/filed.json records
what this run filed, so a run that filed and then stopped before its
report does not file again.

A run whose state.txt does not say "done" was interrupted; that is a setup
failure. A tests/run.sh exit status from 124 up (timeouts, signals, launch
failures) means it was cut short: its FAIL lines count, but it is no
baseline.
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
KEY_CHARS = 1500
MAX_FAILS = 5000


def cut_short(status):
    """A status that means the check did not run to its end: none recorded,
    a timeout (124), a launch failure (126, 127) or a signal (128 + N)."""
    return status is None or not status.isdigit() or int(status) >= 124


def sydney(t):
    """The aware instant T as Sydney time, as issue titles give it."""
    return t.astimezone(zone()).strftime("%Y-%m-%d %H:%M %Z")


def zone():
    from zoneinfo import ZoneInfo  # no tz database: fails, and the caller falls back to date(1)
    return ZoneInfo("Australia/Sydney")


def clip(s, n=LINE_CHARS):
    return s if len(s) <= n else s[: n - 3] + "..."


def lines_of(f, norm, limit=1 << 20):
    """The normalised lines of F. A line longer than KEY_CHARS is cut there
    and given a digest of the whole normalised line (of its first LIMIT
    characters, and of the raw rest beyond them)."""
    while True:
        part = f.readline(limit)
        if not part:
            return
        rest = None
        if not part.endswith("\n") and len(part) == limit:
            rest = hashlib.sha256()
            while True:
                more = f.readline(limit)
                rest.update(more.encode(errors="replace"))
                if not more or more.endswith("\n") or len(more) < limit:
                    break
        l = norm(part.rstrip("\n"))
        if len(l) > KEY_CHARS or rest:
            h = hashlib.sha256(l.encode(errors="replace"))
            if rest:
                h.update(rest.digest())
            l = l[:KEY_CHARS] + " ...#" + h.hexdigest()[:12]
        yield l


class Log:
    """One pass over a log, keeping bounded parts of it: its FAIL lines (up
    to a bound; past it the log is saturated), its last lines and its
    summary (tests/run.sh's last line)."""

    def __init__(self, path, norm=lambda s: s):
        self.fails, self.nfails = [], 0
        self.tail = collections.deque(maxlen=TAIL_LINES)
        self.summary = None
        try:
            # Lines end at LF only, as for run.sh's grep: a CR is kept.
            f = open(path, errors="replace", newline="\n")
        except OSError:
            return
        with f:
            for l in lines_of(f, norm):
                if not l.strip():
                    continue
                if l.startswith("FAIL "):
                    self.nfails += 1
                    if len(self.fails) <= MAX_FAILS:
                        self.fails.append(l)
                self.tail.append(l)
        if self.tail and re.fullmatch(r"\d+ passed, \d+ failed( \(areas: [a-z,-]+\))?", self.tail[-1]):
            self.summary = self.tail[-1]

    def saturated(self):
        return len(self.fails) > MAX_FAILS

    def fail_keys(self):
        if self.saturated():
            return [("tests", f"tests: more than {MAX_FAILS} FAIL lines", [f"{self.nfails} FAIL lines; see the logs"])]
        return [("tests", "tests: " + l[5:].strip(), [clip(l)]) for l in self.fails]

    def detail(self):
        return [clip(l) for l in self.tail] or ["(no output)"]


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
        # Temporary names: the first component under the run's TMPDIR
        # (every name there is made by a test), and under /var/tmp and /tmp a
        # component ending in a mktemp suffix (.XXXXXX or -XXXXXX, six to
        # twelve letters and digits, not all digits) or tmpXXXXXXXX
        # (Python's); gcc's ccXXXXXX names keep their LTRANS suffixes.
        s = re.sub(r"(/cc)[A-Za-z0-9]{6}(?=\.)", r"\1XXXXXX", s)
        s = re.sub(r"(<run>/tmp/)(?!ccXXXXXX\.)[^/\s:'\"),]+", r"\1XXXXXX", s)
        # Below it, a component with a mktemp suffix (NAME.XXXXXX or
        # NAME-XXXXXX, six letters and digits, some not lower case).
        s = re.sub(r"<run>/tmp/XXXXXX(?:/[^\s:'\"),]*)?",
                   lambda m: re.sub(r"(?<=/)([\w-]+[.-])(?=[a-z0-9]{0,5}[A-Z0-9])[A-Za-z0-9]{6}(?=/|$)", r"\1XXXXXX", m.group(0)), s)
        s = re.sub(r"((?:^|[\s'\"(=:])(?:/var)?/tmp/(?:[^/\s:'\"),]*?[.-]|tmp))(?![0-9]+(?:[/\s:'\"),]|$))[A-Za-z0-9_]{6,12}(?=[/\s:'\"),]|$)",
                   r"\1XXXXXX", s)
        # The suite's own scratch templates, as bare names or anywhere in
        # a path (lean-cc's lean-cc.XXXXXX and .lean-cc-XXXXXX, the tests'
        # mktemp and tempfile prefixes).
        s = re.sub(r"(?<![A-Za-z0-9_.-])((?:lean-cc-test-|\.lean-cc-|vcc-tracker-classic-|(?:lean-cc|codegen-baseline|complex-gcc|emit-smoke"
                   r"|regalloc-corpus|vcc-lake|inv|logs|work)\.))(?![0-9]+(?![A-Za-z0-9_]))[A-Za-z0-9_]{6,12}(?![A-Za-z0-9_])",
                   r"\1XXXXXX", s)
        # mktemp's default template (tmp.XXXXXX, and bench/fetch.sh's
        # .tmp.XXXXXX), a whole path component anywhere.
        s = re.sub(r"(/\.?tmp\.)[A-Za-z0-9]{6,12}(?=[/\s:'\"),]|$)", r"\1XXXXXX", s)
        # User-space addresses (ASLR): twelve hexadecimal digits from 0x55,
        # 0x56 or 0x7f, and, in a sanitizer's diagnostic, any value it
        # labels as an address or register. Other hexadecimal values (link
        # addresses, offsets, the ELF reader's) are data and are kept.
        s = re.sub(r"\b0x(?:55|56|7f)[0-9a-f]{10}\b", "0xADDR", s)
        if re.search(r"Sanitizer|runtime error:", s):
            s = re.sub(r"\b((?:address|addr|pc|bp|sp) )0x[0-9a-f]{6,16}\b", r"\g<1>0xADDR", s)
        # The daily run's corpus cache (named by tests/MANIFEST's hash, also
        # in paths relative to the worktree) and CMake's probe directories.
        s = re.sub(r"\bbench-cache-[0-9a-f]{16}\b", "bench-cache-MANIFEST", s)
        s = re.sub(r"\bcmTC_[0-9a-f]{5}\b", "cmTC_XXXXX", s)
        return s.rstrip()


def collect(run):
    """The failures of one run: ({key: {"source", "detail"}}, complete
    sources, sources it observed at all)."""
    run = Path(run)
    meta = json.loads((run / "meta.json").read_text())
    norm = Normaliser(meta, run)
    collect.summary = None
    fails = []  # (source, key, detail)
    complete, seen_sources = {"setup"}, {"setup"}
    for l in read_small(run / "setup.txt"):
        if l.strip():
            fails.append(("setup", "setup: " + norm(l.strip()), [clip(l)]))
    stage = "".join(read_small(run / "state.txt")).strip()
    if stage != "done":
        fails.append(("setup", f"setup: the run was interrupted ({stage or 'before its state was recorded'})",
                      ["state.txt: " + (stage or "missing")]))
    plan, problems, rows = read_plan_rows(run)
    for key, line in problems:
        fails.append(("setup", key, [clip(line)]))
    unrun = []
    # A run that ran no suite says why (a setup line); one that did not, or
    # skipped checks with no failed build, is itself a failure.
    if stage == "done" and not plan and not any(k for s_, k, _ in fails if s_ == "setup"):
        fails.append(("setup", "setup: the suite did not run, and no reason was recorded", ["no plan.txt, no setup.txt"]))
    build_failed = rows.get("build", ("0",))[0] not in ("0", "skip")
    skipped = [n for n, (st, _) in rows.items() if st == "skip"]
    if skipped and not build_failed:
        fails.append(("setup", "setup: checks were skipped though the build did not fail", ["skipped: " + ", ".join(skipped)]))
    for name in plan + [n for n in rows if n not in plan]:
        status, cmd = rows.get(name, (None, None))
        if status == "skip":
            continue
        if status is None and name != "tests":
            # A gate check with no result (the suite stopped before it
            # started or finished it) is not observed: no failure of its
            # own, and no baseline. The run's interruption is reported.
            unrun.append(name)
            continue
        seen_sources.add(name)
        log = Log(run / "logs" / f"{name}.log", norm)
        if name == "tests":
            collect.summary = log.summary
        fails += check_failures(name, status, cmd, log, norm)
        if name == "tests" and cut_short(status):
            fails.append((name, "tests: did not run to the end"
                          + (" (the suite stopped before it finished)" if status is None else f" (exit status {status})"),
                          log.detail()))
        if observed_whole(name, status, log):
            complete.add(name)
    if unrun and stage == "done":
        fails.append(("setup", "setup: the suite stopped before it ran every check",
                      ["no result for: " + ", ".join(unrun)]))
    out = {}
    for source, key, detail in fails:
        k, i = key, 1
        while k in out:
            i += 1
            k = f"{key} [{i}]"
        out[k] = {"source": source, "detail": detail}
    return out, complete, seen_sources


def read_plan_rows(run):
    """(plan, problems, rows): RUN's plan (each name once), the problems
    found ([(key, line)]) and its checks.tsv rows {name: (status, command)}. A row has three
    fields: a name, a status (an exit status, made canonical, or skip) and
    a non-empty command. A malformed row is dropped; a name with two rows
    has neither (its result is unknown)."""
    run = Path(run)
    plan, problems = [], []
    for l in read_small(run / "plan.txt"):
        n = l.strip()
        if not n:
            continue
        if n in plan:
            problems.append(("setup: a check planned twice in plan.txt", l))
        else:
            plan.append(n)
    rows, twice = {}, set()
    lines = [l for l in read_small(run / "checks.tsv") if l.strip()]
    # A name on two lines (well formed or not) has no result.
    names = collections.Counter(l.split("\t", 1)[0] for l in lines)
    for l in lines:
        parts = l.split("\t")
        if names[parts[0]] > 1:
            if parts[0] not in twice:
                problems.append(("setup: a check with two results in checks.tsv", l))
                twice.add(parts[0])
            continue
        if len(parts) != 3 or not parts[0] or not parts[2].strip() \
                or not re.fullmatch(r"[0-9]{1,3}|skip", parts[1]):
            problems.append(("setup: a malformed line in checks.tsv", l))
            continue
        rows[parts[0]] = (parts[1] if parts[1] == "skip" else str(int(parts[1])), parts[2])
    return plan, problems, rows


def ran_suite(run):
    """Whether RUN's suite got as far as the tests: one well-formed tests
    row, a result, or a skip after a build that failed."""
    _, _, rows = read_plan_rows(run)
    if "tests" not in rows:
        return False
    if rows["tests"][0] != "skip":
        return True
    return rows.get("build", ("skip",))[0] not in ("0", "skip")


def read_small(p, limit=1 << 20):
    try:
        with open(p, errors="replace") as f:
            return f.read(limit).splitlines()
    except OSError:
        return []


def observed_whole(name, status, log):
    """Whether a check's run can be a baseline: a gate check, whenever it
    ran; the tests, when tests/run.sh ran to its end, unsaturated, with a
    summary that counts some test, agrees with the exit status (0, or 1
    with failures) and has a FAIL line for every failure it counts."""
    if name != "tests":
        return True
    if cut_short(status) or log.saturated() or not log.summary or "(areas:" in log.summary:
        return False
    passed, failed = map(int, re.match(r"(\d+) passed, (\d+) failed", log.summary).groups())
    return passed > 0 and failed <= log.nfails and status == ("1" if failed else "0")


def check_failures(name, status, cmd, log, norm):
    if name == "tests":
        return tests_failures(log, status, norm)
    if status == "0":
        return []
    # A gate check: its name is the key (ledger ack 108); the detail is
    # its exit status and the last lines of its log.
    return [(name, f"{name} failed", [f"{cmd or name}: exit status {status}"] + log.detail())]


def tests_failures(log, status, norm):
    out = log.fail_keys()
    tail = [clip(l) for l in log.tail] or ["(no output)"]
    if cut_short(status):
        return out
    if not log.summary:
        out.append(("tests", "tests: tests/run.sh stopped before its summary", [f"exit status {status}"] + tail))
        return out
    m = re.match(r"(\d+) passed, (\d+) failed", log.summary)
    passed, failed = int(m.group(1)), int(m.group(2))
    if status not in ("0", "1"):
        out.append(("tests", f"tests: tests/run.sh exited {status} after its summary", tail))
    nfail = log.nfails
    if failed > nfail:
        out.append(("tests", "tests: the summary counts more failures than there are FAIL lines", [log.summary] + tail))
    if status == "0" and failed:
        out.append(("tests", "tests: tests/run.sh exited 0 with failures counted", [log.summary]))
    if status == "1" and not failed:
        out.append(("tests", "tests: tests/run.sh exited 1 with no failure counted", [log.summary] + tail))
    if status != "0" and not nfail and not failed:
        out.append(("tests", "tests: tests/run.sh failed without a FAIL line", [f"exit status {status}"] + tail))
    if passed == 0:
        out.append(("tests", "tests: tests/run.sh passed no test", [log.summary]))
    if "(areas:" in log.summary:
        out.append(("tests", "tests: tests/run.sh ran only some areas", [log.summary]))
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
        f"- Main revision: `{meta['rev']}` ({clip(meta.get('subject', ''), 200)})",
        f"- Run: {meta['date']}; logs in `{run}` on the dev host",
        "- Compared with: " + (", ".join(f"{s}: {b or 'no earlier run'}" for s, b in sorted(base.items()))),
        f"- Totals: {totals}",
        "",
        "## New failures",
        "",
    ]
    keys = list(items)
    # Every failure in the issue is named (at most 200 characters) and its
    # key hash is in the marker; failures that do not fit are left for the
    # next issue.
    def size(ks):
        return sum(len(clip(k, 200)) + 14 for k in ks) + len("\n".join(head)) + 600
    while size(keys) > MAX_BODY - 2000 and len(keys) > 1:
        keys = keys[: len(keys) * 3 // 4]
    more = n - len(keys)
    marker = KEYS_MARK + " ".join(key_hash(k) for k in keys) + KEYS_END
    end = ([f"{more} more are left for the next run's issue.", ""] if more else []) + [marker]
    names = [clip(k, 200) for k in keys]
    tail = ["## The failures in this issue", ""] + fence(names) + [""] + end
    budget = MAX_BODY - len("\n".join(head + tail)) - 100
    detail, used = [], 0
    for k in keys:
        e = items[k]
        today = {True: "still failing.", False: "not failing in this run.", None: "not observed in this run."}
        origin = "" if e.get("run") in (None, run.name) else \
            f"First seen in run {e['run']} ({e.get('date')}, `{e.get('rev', '?')[:12]}`), not filed then; " + \
            today[e.get("today")]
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
    """[(number, set of key hashes)] of the open issues titled TITLE_PREFIX...,
    from the marker that ends each body."""
    r = gh("-R", slug, "issue", "list", "--state", "open", "--limit", "5000", "--json", "number,title,body")
    if r.returncode != 0:
        raise RuntimeError(f"gh issue list failed: {r.stderr.strip()[:500]}")
    out = []
    for i in json.loads(r.stdout):
        if not i["title"].startswith(TITLE_PREFIX):
            continue
        m = re.search(re.escape(KEYS_MARK) + r"([0-9a-f ]*)" + re.escape(KEYS_END) + r"\s*\Z", i.get("body") or "")
        out.append((i["number"], set(m.group(1).split()) if m else set()))
    return out


def load_json(path, default):
    """PATH's JSON, DEFAULT if it is missing, and None if it is unreadable
    (a host that lost power part way, say)."""
    try:
        return json.loads(path.read_text())
    except FileNotFoundError:
        return default
    except (OSError, ValueError) as e:
        print(f"daily-main: {path} is unreadable ({e})", file=sys.stderr)
        return None


def save(path, data):
    """Write PATH whole and durably: a host that stops leaves the old file
    or the new one."""
    tmp = path.with_name(path.name + ".tmp")
    with open(tmp, "w") as f:
        f.write(json.dumps(data, indent=1))
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)
    d = os.open(path.parent, os.O_RDONLY)
    try:
        os.fsync(d)
    finally:
        os.close(d)


def report(args):
    run = Path(args.run).resolve()
    state = Path(args.state).resolve()
    meta = json.loads((run / "meta.json").read_text())
    failures, complete, seen_sources = collect(run)
    pending = load_json(state / "pending.json", {})
    if not isinstance(pending, dict):
        # Kept aside, and said: the failures it held may be unfiled.
        bad = state / f"pending.json.bad-{run.name}"
        try:
            os.replace(state / "pending.json", bad)
            where = f"kept as {bad.name} in the state directory"
        except OSError as e:
            where = f"left as pending.json (it could not be moved aside: {e})"
        failures["setup: pending.json was unreadable; failures it held may not be filed"] = {
            "source": "setup", "detail": [where]}
        pending = {}
    earlier = reported_runs(state, run)
    new, base = compare(failures, seen_sources, earlier)
    summary = collect.summary
    totals = (f"tests/run.sh: {summary}" if summary else "tests/run.sh: no summary") + \
        f"; {len(failures)} failure{'s' if len(failures) != 1 else ''} in all"
    # What to file: the failures earlier runs could not file first, then
    # this run's new ones.
    # Keys this run filed before it stopped short of its report (replayed).
    # Unreadable: as if none, and the open issue's marker covers the batch
    # it filed (batches are made the same way from the same items).
    journal = run / "filed.json"
    done = set(load_json(journal, None) or ())
    items = {}
    for k, e in pending.items():
        if k in done and e.get("run", "") <= run.name:
            continue  # filed by this run (a later run's occurrence stays)
        src = e.get("source")
        items[k] = dict(e, today=(k in failures) if src in complete or k in failures else None)
    for k in new:
        if k not in items and k not in done:
            items[k] = dict(failures[k], run=run.name, date=meta["date"], rev=meta["rev"], today=True)
    rep = {"rev": meta["rev"], "date": meta["date"], "complete": sorted(complete), "seen": sorted(seen_sources),
           "failures": failures, "new": new, "baseline": base, "issue": None, "filed": []}
    msg, filed = [], []
    if items:
        try:
            if args.no_issue:
                raise RuntimeError("--no-issue")
            if done:
                raise RuntimeError("this run filed its issue before it stopped; the rest wait for the next run")
            body, keys = issue_body(meta, run, items, totals, base)
            hashes = {key_hash(k) for k in keys}
            covered = [num for num, hs in open_issue_hashes(args.slug) if hashes <= hs]
            if covered:
                rep["issue"] = f"#{covered[0]} (open, already lists them)"
                # Journaled as a filing is: a replay files none of them.
                save(journal, sorted(done | set(keys)))
                msg.append(f"{len(keys)} new failures, all listed in open issue #{covered[0]}: no issue filed")
            else:
                n = len(keys)
                title = f"{TITLE_PREFIX}{meta['date']}: {n} new failure{'s' if n != 1 else ''}"
                (run / "issue.md").write_text(body)
                r = gh("-R", args.slug, "issue", "create", "--title", title, "--body-file", str(run / "issue.md"))
                if r.returncode != 0:
                    raise RuntimeError(f"gh issue create failed: {r.stderr.strip()[:500]}")
                rep["issue"] = r.stdout.strip()
                save(journal, sorted(done | set(keys)))
                msg.append(f"filed {rep['issue']}: {title}")
            filed = keys
        except (RuntimeError, OSError, ValueError, subprocess.TimeoutExpired) as e:
            msg.append(f"{len(items)} new failures, not filed ({e}); the next run files them")
    else:
        msg.append("no new failures")
    left = {k: {x: e[x] for x in ("source", "run", "date", "rev")} | {"detail": e["detail"][:1] + e["detail"][1:][-4:]}
            for k, e in items.items() if k not in filed}
    rep["filed"], rep["unfiled"] = filed, sorted(left)
    save(state / "pending.json", left)
    save(run / "report.json", rep)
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
    rs = sub.add_parser("ran-suite")
    rs.add_argument("--run", required=True)
    args = p.parse_args(argv)
    if args.cmd == "ran-suite":
        return 0 if ran_suite(args.run) else 1
    if args.cmd == "date":
        print(sydney(datetime.datetime.now(datetime.timezone.utc)))
        return 0
    return report(args)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
