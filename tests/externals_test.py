# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""Tests of the external proofs (docs/design/EXTERNAL-PROOFS.md; run by
tests/run.sh in the tracker area): scripts/tracker/externalrows.py's checks
of externals.toml and of the check records, the page's status and
rendering (generate.py), and scripts/tracker/external-check.py against
local fixture repositories: a stand-in for this repository (a package
`lvcc-fx` with the statements `Stmt.Main : Prop`, which the fixture rows
name, and `Stmt.Other`, and the golden file of `Stmt.Main`) and a proof
repository whose commits each prove it, or fail to, one way. The
fixtures are built with the pinned toolchain, outside the artifact cache
(they are throwaway). Nothing is fetched from the network.
Prints one PASS/FAIL line per test; exits non-zero if any fails.
Usage: python3 -I tests/externals_test.py"""
import atexit
import json
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts", "tracker"))
import externalrows  # noqa: E402
import generate as gen  # noqa: E402

fails = 0
nresults = 0  # for the completion trailer tests/run.sh checks


def skip(name, why):
    global nresults
    nresults += 1
    print(f"SKIP externals: {name}: {why}")


def check(name, ok, detail=""):
    global fails, nresults
    nresults += 1
    if ok:
        print(f"PASS externals: {name}")
    else:
        fails += 1
        print(f"FAIL externals: {name}{(': ' + detail) if detail else ''}")


_base = os.path.realpath(os.environ.get("TMPDIR") or "/var/tmp")
if _base == "/tmp" or _base.startswith("/tmp/"):
    _base = "/var/tmp"  # /tmp is RAM on the shared host
work = tempfile.mkdtemp(prefix="externals-test.", dir=_base)
atexit.register(shutil.rmtree, work, True)
# Scratch and build output stay off /tmp (RAM on the shared host).
assert not (os.path.realpath(work) + "/").startswith("/tmp/"), f"externals_test: scratch {work} is under /tmp"
PROGRAMS = os.path.join(ROOT, "scripts", "tracker", "programs.toml")
C40 = "0123456789abcdef0123456789abcdef01234567"


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    return path


def toml_row(**kw):
    row = dict(name="nauty-canon", statement="Stmt.Main", statement_module="Stmt",
               summary="the statement holds", programs=["hello"], repo="https://github.com/o/proof",
               commit=C40, theorem="Proof.t", theorem_module="Proof", theorem_file="Proof.lean",
               licence="Apache-2.0")
    row.update(kw)
    out = ["[[external]]"]
    for k, v in row.items():
        if v is None:
            continue
        if isinstance(v, list):
            out.append(f"{k} = [" + ", ".join(json.dumps(x) for x in v) + "]")
        else:
            out.append(f"{k} = {json.dumps(v)}")
    return "\n".join(out) + "\n"


stmts_list = write(os.path.join(work, "lists", "statements.txt"), "# s\nStmt Stmt.Main\nStmt Stmt.Other\n")
ext_list = write(os.path.join(work, "lists", "external.txt"), "Stmt Stmt.Main\n")


no_elided = write(os.path.join(work, "lists", "no-elided.txt"), "# none\n")


def load_text(text, ext=ext_list, stmts=stmts_list, elided=no_elided):
    return externalrows.load(os.path.join(work, "x.toml"), PROGRAMS, ext, stmts, text=text, elided=elided)


def refused(name, text, want, **kw):
    try:
        load_text(text, **kw)
    except ValueError as e:
        check(f"schema: {name} is refused", want in str(e), f"reason {e!r}, want {want!r}")
        return
    check(f"schema: {name} is refused", False, "accepted")


# --- Schema.
rows = load_text(toml_row())
check("schema: a well-formed row is accepted", len(rows) == 1 and rows[0]["programs"] == ["hello"])
check("schema: an empty table with an empty list is accepted",
      load_text("# none\n", ext=write(os.path.join(work, "lists", "empty.txt"), "# none\n")) == [])
refused("a missing key", toml_row(licence=None), "missing keys ['licence']")
refused("an unknown key", toml_row() + 'proofs = "x"\n', "unknown keys ['proofs']")
refused("another table", "[[theorem]]\nprogram = \"hello\"\n", "only [[external]] tables")
refused("a bad name", toml_row(name="Nauty_Canon"), "name must be")
refused("a statement that is no Lean name", toml_row(statement="Stmt..Main"), "is not a Lean name")
refused("a long summary", toml_row(summary="x" * 121), "summary must be")
refused("a summary with a newline", toml_row(summary="a\nb"), "summary must be")
refused("no programs", toml_row(programs=[]), "programs must be")
refused("a program twice", toml_row(programs=["hello", "hello"]), "programs must be")
refused("an unknown program", toml_row(programs=["no-such-program"]), "is not in")
refused("a repository not on GitHub", toml_row(repo="https://gitlab.com/o/r"), "repo must be")
refused("a repository URL ending .git", toml_row(repo="https://github.com/o/r.git"), "repo must be")
refused("an http repository URL", toml_row(repo="http://github.com/o/r"), "repo must be")
refused("a branch name for the commit", toml_row(commit="main"), "branch or tag")
refused("an abbreviated commit", toml_row(commit=C40[:12]), "branch or tag")
refused("an upper-case commit", toml_row(commit=C40.upper()), "branch or tag")
refused("an absolute theorem_file", toml_row(theorem_file="/etc/Proof.lean"), "theorem_file")
refused("a theorem_file outside the repository", toml_row(theorem_file="../Proof.lean"), "theorem_file")
refused("a licence with spaces", toml_row(licence="Apache 2.0"), "licence")
refused("a misspelled licence", toml_row(licence="Apace-2.0"), "licence must be one of")
refused("a theorem_file other than the theorem module's", toml_row(theorem_file="Other.lean"),
        "theorem_file must be theorem_module's file")
refused("a statement with elided bodies", toml_row(), "elides bodies",
        elided=write(os.path.join(work, "lists", "elided.txt"), "# x\nStmt.Main Stmt.compile\n"))
refused("two rows of one name", toml_row() + toml_row(statement="Stmt.Other"), "two rows have this name")
refused("two rows of one statement", toml_row() + toml_row(name="other"), "two rows name the statement Stmt.Main")
refused("a row not in the external list", toml_row() + toml_row(name="other", statement="Stmt.Other"),
        "the row naming Stmt.Other (Stmt) is not registered in")
refused("a listed statement with no row", toml_row(),
        "which no row", ext=write(os.path.join(work, "lists", "ext2.txt"), "Stmt Stmt.Main\nStmt Stmt.Other\n"))
refused("a row whose module is not the list's", toml_row(statement_module="Other"), "which no row")
refused("an external statement that is no statement", toml_row(), "does not list",
        stmts=write(os.path.join(work, "lists", "stmts2.txt"), "Stmt Stmt.Other\n"))
refused("an external list naming a statement twice", toml_row(), "listed twice",
        ext=write(os.path.join(work, "lists", "ext3.txt"), "Stmt Stmt.Main\nStmt Stmt.Main\n"))
check("schema: the repository's own table and records are valid",
      subprocess.run([sys.executable, "-I", os.path.join(ROOT, "scripts", "tracker", "externalrows.py"), "--check"],
                     stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0)

# --- Records.
REC = {"repo": "https://github.com/o/proof", "commit": C40, "theorem": "Proof.t", "statement": "Stmt.Main",
       "theorem_module": "Proof", "theorem_file": "Proof.lean", "statement_module": "Stmt",
       "lvcc_commit": "f" * 40, "toolchain": "leanprover/lean4:v4.38.0-rc2", "checked_at": "2026-12-22T01:02:03Z",
       "verdict": "proved", "reason": None, "axioms": ["propext"], "statement_listing_sha256": "a" * 64,
       "kernel_rechecked": False}


def rec_refused(name, want, **kw):
    r = dict(REC, **kw)
    try:
        externalrows.check_record("r", r)
    except ValueError as e:
        check(f"records: {name} is refused", want in str(e), f"reason {e!r}")
        return
    check(f"records: {name} is refused", False, "accepted")


externalrows.check_record("r", REC)
check("records: a proved record is accepted", True)
externalrows.check_record("r", dict(REC, verdict="failed", reason="the build failed", statement_listing_sha256=None,
                                    axioms=[]))
check("records: a failed record is accepted", True)
rec_refused("a proved record with a reason", "no reason", reason="x")
rec_refused("a proved record with sorryAx", "axioms are within", axioms=["propext", "sorryAx"])
rec_refused("unsorted axioms", "sorted", axioms=["propext", "Quot.sound"])
rec_refused("a proved record without its listing digest", "listing digest", statement_listing_sha256=None)
rec_refused("a failed record without a reason", "one-line reason", verdict="failed")
rec_refused("a record claiming a kernel replay", "kernel_rechecked must be false", kernel_rechecked=True)
rec_refused("a record with a malformed theorem", "malformed theorem", theorem="two words")
rec_refused("a record with a malformed repo", "malformed repo", repo="")
rec_refused("a record with a repo URL ending in .git", "malformed repo", repo="https://github.com/o/proof.git")
rec_refused("a record whose theorem_file is not its module's", "is not theorem_module's file",
            theorem_file="Other.lean")
rec_refused("a failed record with a blank reason", "one-line reason", verdict="failed", reason="   ",
            statement_listing_sha256=None)
rec_refused("an unknown verdict", "verdict must be", verdict="maybe")
rec_refused("a local time", "checked_at", checked_at="2026-12-22T12:02:03+11:00")
rec_refused("an impossible date", "checked_at", checked_at="2026-02-30T01:02:03Z")
rec_refused("an extra key", "exactly the keys", status="current")
rpath = write(os.path.join(work, "r.json"), json.dumps({"other": REC}))
try:
    externalrows.load_results(rpath, rows)
    check("records: a record of no row is refused", False, "accepted")
except ValueError as e:
    check("records: a record of no row is refused", "has no row of" in str(e), str(e))
rpath2 = write(os.path.join(work, "r2.json"), '{"nauty-canon": %s, "nauty-canon": %s}'
               % (json.dumps(dict(REC, verdict="failed", reason="x", statement_listing_sha256=None)), json.dumps(REC)))
try:
    externalrows.load_results(rpath2, rows)
    check("records: a row's record given twice is refused", False, "accepted")
except ValueError as e:
    check("records: a row's record given twice is refused", "given twice" in str(e), str(e))
check("records: no records file is no records",
      externalrows.load_results(os.path.join(work, "none.json"), rows) == {})

# --- Status.
G = b"# listing\nStmt.Main statement 00 Stmt\n"
GREC = dict(REC, statement_listing_sha256=externalrows.listing_sha256(G))
e0 = rows[0]
check("status: a proved record of this revision's listing is current",
      externalrows.status(e0, GREC, G)[0] == "current")
check("status: a proved record of an earlier listing is stale",
      externalrows.status(e0, GREC, G + b"True inductive 11 Init.Prelude\n")[0] == "stale")
check("status: a proved record with no golden file is stale", externalrows.status(e0, GREC, None)[0] == "stale")
check("status: a failed record is failed, with its reason",
      externalrows.status(e0, dict(GREC, verdict="failed", reason="R"), G) == ("failed", "R"))
check("status: no record is unchecked", externalrows.status(e0, None, G)[0] == "unchecked")
check("status: a record of another commit is unchecked",
      externalrows.status(e0, dict(GREC, commit="1" * 40), G)[0] == "unchecked")
check("status: a record of another theorem is unchecked, naming it",
      externalrows.status(e0, dict(GREC, theorem="Proof.u"), G) == (
          "unchecked", "the recorded check is of another theorem than the row names"))
check("status: a record of another theorem module is unchecked",
      externalrows.status(e0, dict(GREC, theorem_module="Unrelated"), G)[0] == "unchecked")
check("status: a record of another statement module is unchecked",
      externalrows.status(e0, dict(GREC, statement_module="Other"), G)[0] == "unchecked")

# --- Page.
def item(status_, rec=GREC, **kw):
    e = dict(e0, **kw)
    st, why = externalrows.status(e, rec, G if status_ != "stale" else G + b"x")
    return dict(e, record=rec, status=st, why=why, golden_rev="c" * 40)


cur = item("current")
idx = gen.theorem_cell(None, {}, gen.REPO_URL, ext=[cur])
check("page: the index cell shows the external theorem, linked at its commit, current",
      "the statement holds" in idx and f'href="https://github.com/o/proof/blob/{C40}/Proof.lean"' in idx
      and 'bg-success">checked externally by the tracker' in idx and "checked 20" not in idx)
pg = gen.theorem_cell(None, {}, gen.REPO_URL, page=True, ext=[cur])
check("page: the program page shows when and against which lvcc commit, and the axioms",
      "against lvcc <code>ffffffffffff</code>" in pg and "<code>propext</code>" in pg
      and ("AEDT" in pg or "AEST" in pg or " UTC" in pg)
      and "licence Apache-2.0" in pg)
st_ = gen.theorem_cell(None, {}, gen.REPO_URL, page=True, ext=[item("stale")])
check("page: a stale record says the listing differs", 'bg-warning">stale' in st_ and "differs from this revision" in st_)
fl_ = gen.theorem_cell(None, {}, gen.REPO_URL, page=True,
                       ext=[item("failed", rec=dict(GREC, verdict="failed", reason="the <b>build</b> failed",
                                                     axioms=[], statement_listing_sha256=None))])
check("page: a failed record shows its reason, escaped",
      'bg-error">failed' in fl_ and "the &lt;b&gt;build&lt;/b&gt; failed" in fl_ and "<b>" not in fl_)
un_ = gen.theorem_cell(None, {}, gen.REPO_URL, page=True, ext=[item("unchecked", rec=None)])
check("page: no record is unchecked, with no check date", ">unchecked" in un_ and "checked 20" not in un_)
esc_ = gen.theorem_cell(None, {}, gen.REPO_URL, ext=[item("current", summary="a <script> b")])
check("page: the summary is escaped", "&lt;script&gt;" in esc_ and "<script>" not in esc_)
check("page: no external theorem and no theorem is a dash", gen.theorem_cell(None, {}, gen.REPO_URL) == "<td>—</td>")
check("page: a current theorem is 'checked externally by the tracker', never just 'proved'",
      ">checked externally by the tracker<" in idx and ">current<" not in idx and ">proved<" not in idx)
for st_name_ in ("stale", "failed", "unchecked"):
    check(f"page: a {st_name_} theorem's chip says it counts as unproved",
          f">{st_name_}: counted as unproved<" in {"stale": st_, "failed": fl_, "unchecked": un_}[st_name_])
check("counts: only current counts as checked; stale, failed and unchecked count as unproved",
      externalrows.counts(["current", "stale", "failed", "unchecked", "current"]) == (2, 3)
      and externalrows.counts([]) == (0, 0))
ix_ = gen.index_html({"programs": [], "compilers": {}}, {}, {}, {}, {}, {}, gen.REPO_URL, {},
                     {"hello": [cur, item("stale", name="b")], "fib": [cur]})
check("page: the index counts only current externals as checked, the rest as unproved, once each",
      ">1 checked externally by the tracker<" in ix_ and ">1 external, counted as unproved<" in ix_)
ix0_ = gen.index_html({"programs": [], "compilers": {}}, {}, {}, {}, {}, {}, gen.REPO_URL, {},
                      {"hello": [item("failed", rec=dict(GREC, verdict="failed", reason="R", axioms=[],
                                                          statement_listing_sha256=None))]})
check("page: a failed external is not counted as checked",
      ">0 checked externally by the tracker<" in ix0_ and ">1 external, counted as unproved<" in ix0_)
check("page: times are Sydney time", gen.aedt("2026-12-22T01:02:03Z") in ("2026-12-22 12:02 AEDT",
                                                                         "2026-12-22 01:02 UTC"))

# --- The checker's link directory of artifacts (artifact_farm): each link
# named by its file's own suffix, whatever parts Lake lists.
import importlib.util  # noqa: E402
_spec = importlib.util.spec_from_file_location(
    "external_check", os.path.join(ROOT, "scripts", "tracker", "external-check.py"))
xc = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(xc)
fa = os.path.join(work, "farm-arts")
os.makedirs(os.path.join(fa, "A"))
for f_ in ("A/B.olean", "A/B.olean.private", "A/B.ir.sig"):
    write(os.path.join(fa, f_), "x")
farm_ = os.path.join(work, "farm")
xc.artifact_farm({"A.B": [[os.path.join(fa, "A/B.olean"), os.path.join(fa, "A/B.olean.private")],
                          [os.path.join(fa, "A/B.ir.sig")]]}, os.path.join(work, "no-own-build"), farm_,
                 os.path.join(work, "no-toolchain"))
check("farm: a .olean.private without a .olean.server is linked as .olean.private",
      sorted(os.listdir(os.path.join(farm_, "A"))) == ["B.ir.sig", "B.olean", "B.olean.private"]
      and os.path.realpath(os.path.join(farm_, "A", "B.olean.private")) == os.path.join(os.path.realpath(fa),
                                                                                        "A", "B.olean.private"))
try:
    xc.artifact_farm({"A.B": [[os.path.join(fa, "A/B.olean"), os.path.join(fa, "A/C.olean.privat")]]},
                     os.path.join(work, "no-own-build"), os.path.join(work, "farm2"),
                     os.path.join(work, "no-toolchain"))
    check("farm: an artifact of no known kind is refused", False, "accepted")
except xc.Trouble as e:
    check("farm: an artifact of no known kind is refused", "of no known kind" in str(e), str(e))

def man_(*pkgs):
    return json.dumps({"packages": [dict(dict(type="git", url="https://github.com/kim-em/kraken", rev="a" * 40,
                                              subDir=None, configFile="lakefile.toml"), **p) for p in pkgs]})


lvdeps_ = xc.manifest_packages(man_(dict(name="Kraken")))
check("checker: a repository pinning lvcc's dependencies as lvcc does substitutes none",
      xc.substituted(lvdeps_, xc.manifest_packages(man_(dict(name="Kraken"), dict(name="proof", rev="b" * 40)))) == [])
check("checker: a repository superseding lvcc's dependency (revision, subDir, configuration) is caught",
      all([n for n, _ in xc.substituted(lvdeps_, xc.manifest_packages(man_(dict(name="Kraken", **kw))))] == ["Kraken"]
          for kw in (dict(rev="c" * 40), dict(subDir="other"), dict(configFile="lakefile.lean"), dict(type="path")))
      and [n for n, _ in xc.substituted(lvdeps_, {})] == ["Kraken"])
_noconf = json.loads(man_(dict(name="Kraken")))
del _noconf["packages"][0]["configFile"]
check("checker: an omitted configFile is Lake's default, not lvcc's lakefile.toml",
      [n for n, _ in xc.substituted(lvdeps_, xc.manifest_packages(json.dumps(_noconf)))] == ["Kraken"])
check("checker: manifest names are unquoted", list(xc.manifest_packages(man_(dict(name="«lvcc-fx»")))) == ["lvcc-fx"])
for bad_, why_ in ((man_(dict(name="K"), dict(name="K")), "named twice"), (man_(dict(name=[])), "not a string")):
    try:
        xc.manifest_packages(bad_)
        check(f"checker: a manifest whose package is {why_} is refused", False, "accepted")
    except ValueError as e:
        check(f"checker: a manifest whose package is {why_} is refused", why_ in str(e), str(e))
check("checker: a build failure counts as the proof's only for a source error",
      xc.SOURCE_ERROR.search("x\nerror: Proof.lean:2:6: unexpected token\n") is not None
      and xc.SOURCE_ERROR.search("error: ./A/B.lean:1:0: unknown module prefix 'Nope'\n") is not None
      and xc.SOURCE_ERROR.search("error: Lean exited with code 137\nerror: build failed\n") is None
      and xc.SOURCE_ERROR.search("error: Stale file handle (error code: 116)\n") is None
      and xc.SOURCE_ERROR.search("error: ./Proof.lean: module imports itself\n") is not None
      and xc.SOURCE_ERROR.search("error: Proof.lean: could not disambiguate the module `Stmt`\n") is not None
      and xc.SOURCE_ERROR.search("error: build cycle detected:\n  +Proof:x\n") is not None)
check("checker: a Lean child killed by a signal is this side's trouble, whatever another job's error",
      isinstance(xc.classify_failure("b", "error: Proof.lean:2:0: unknown identifier\n"
                                          "error: Lean exited with code 137\n"), xc.Trouble)
      and isinstance(xc.classify_failure("b", "error: Proof.lean:2:0: unknown identifier\n"
                                              "error: Lean exited with code 1\n"), xc.Refused))
check("checker: an end of file or a failed helper process, at a source position, is this side's trouble",
      isinstance(xc.classify_failure("b", "error: Proof.lean:4:0: end of file\n"), xc.Trouble)
      and isinstance(xc.classify_failure("b", "error: Proof.lean:4:0: process 'z3' exited with code 1\nstderr:\n"),
                     xc.Trouble)
      and isinstance(xc.classify_failure("b", "error: Proof.lean:2:0: x\n"
                                              "error: external command 'cc' exited with code 1\n"), xc.Trouble))
_t = tempfile.mkdtemp(dir="/var/tmp", prefix="xc-env.")
xc.CHILD_HOME = os.path.join(_t, "home")
os.makedirs(xc.CHILD_HOME)
os.makedirs(os.path.join(_t, "git-template"))
_p = subprocess.run(["git", "var", "GIT_ATTR_SYSTEM"], env=xc.base_env(), capture_output=True, text=True)
_q = subprocess.run(["git", "init", "-q", os.path.join(_t, "r")], env=xc.base_env(), capture_output=True, text=True)
_r = subprocess.run(["git", "var", "GIT_ATTR_SYSTEM"], capture_output=True, text=True)
check("checker: git reads no system attributes and copies no template",
      _r.returncode == 0 and bool(_r.stdout.strip()) and not _p.stdout.strip() and _q.returncode == 0
      and not os.path.exists(os.path.join(_t, "r", ".git", "info")),
      _p.stdout + _q.stderr)
xc.CHILD_HOME = None
shutil.rmtree(_t)
check("checker: a Lean I/O error, at a source position too, is a host error",
      xc.HOST_ERRORS.search("error: Proof.lean:3:2: permission denied (error code: 13)\n  file: c.txt\n")
      is not None
      and xc.HOST_ERRORS.search("error: Proof.lean:3:2: other error (error code: 5, x)\n") is not None
      and xc.HOST_ERRORS.search("error: Proof.lean:3:2: no such file or directory (error code: 2)\n  file: z3\n")
      is not None
      and xc.HOST_ERRORS.search("error: Proof.lean:2:31: type mismatch\n  \"Permission denied\"\n") is None)

# --- The checker, against fixture repositories.
TOOLCHAIN = open(os.path.join(ROOT, "lean-toolchain"), encoding="utf-8").read().strip()
env = {k: v for k, v in os.environ.items() if k != "ELAN_TOOLCHAIN" and not k.startswith("GIT_")}
env.update(LAKE_ARTIFACT_CACHE="false", LEAN_NUM_THREADS="2", GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@example.com",
           GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@example.com",
           # The fixtures' commits are unsigned whatever the developer's
           # configuration (init below makes them SHA-1).
           GIT_CONFIG_COUNT="2", GIT_CONFIG_KEY_0="commit.gpgsign", GIT_CONFIG_VALUE_0="false",
           GIT_CONFIG_KEY_1="tag.gpgsign", GIT_CONFIG_VALUE_1="false")
SETUP_TIMEOUT = 900


def sh(*cmd, cwd):
    p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                       timeout=SETUP_TIMEOUT)
    if p.returncode != 0:
        raise RuntimeError(f"{' '.join(cmd)}: {p.stdout[-2000:]}")
    return p.stdout.strip()


def commit(repo, msg):
    sh("git", "add", "-A", cwd=repo)
    sh("git", "commit", "-qm", msg, cwd=repo)
    return sh("git", "rev-parse", "HEAD", cwd=repo)


# --- The page's provenance: current only for the committed listing of the
# published revision (a git checkout `G_ROOT` with the golden file).
G_ROOT = os.path.join(work, "pagecheckout")
try:
    os.makedirs(G_ROOT)
    sh("git", "init", "-q", "--object-format=sha1", "-b", "main", cwd=G_ROOT)
    write(os.path.join(G_ROOT, "tests", "statement-deps", "Stmt.Main.txt"), G.decode())
    g_head = commit(G_ROOT, "golden")
    ptab = write(os.path.join(work, "page", "externals.toml"), toml_row())
    pres = write(os.path.join(work, "page", "results.json"), json.dumps({"nauty-canon": GREC}))
    ppaths = dict(programs_path=PROGRAMS, external_list=ext_list, statements=stmts_list, elided=no_elided)

    def page_status(rev):
        xs = gen.load_externals(G_ROOT, rev=rev, externals=ptab, results=pres, paths=ppaths)
        return xs["hello"][0]["status"], xs["hello"][0]["why"]

    check("page: the committed listing of the published revision makes the record current",
          page_status(g_head)[0] == "current")
    check("page: a page of another revision counts it as unchecked",
          page_status("1" * 40)[0] == "unchecked" and "published revision" in page_status("1" * 40)[1])
    check("page: a page with no revision counts it as unchecked, saying so",
          page_status(None) == ("unchecked", "the results name no published revision to compare the check with"))
    check("page: an abbreviated published revision counts it as unchecked", page_status(g_head[:12])[0] == "unchecked")
    write(os.path.join(G_ROOT, "tests", "statement-deps", "Stmt.Main.txt"), G.decode() + "# edited\n")
    sh("git", "commit", "-qam", "edit", cwd=G_ROOT)
    g_head2 = sh("git", "rev-parse", "HEAD", cwd=G_ROOT)
    write(os.path.join(G_ROOT, "tests", "statement-deps", "Stmt.Main.txt"), G.decode())
    check("page: an uncommitted listing that matches the record counts as unchecked",
          page_status(g_head2) == ("unchecked",
                                   "the statement listing in the generating checkout is not its committed file"))
    sh("git", "checkout", "-q", "--", ".", cwd=G_ROOT)
    check("page: a committed listing that differs from the record is stale", page_status(g_head2)[0] == "stale")
    write(os.path.join(G_ROOT, "tests", "statement-deps", "Stmt.Main.txt"), G.decode() + "# other edit\n")
    check("page: an uncommitted edit of a committed listing is unchecked, not stale",
          page_status(g_head2)[0] == "unchecked")
    os.remove(os.path.join(G_ROOT, "tests", "statement-deps", "Stmt.Main.txt"))
    check("page: a committed listing deleted in the checkout is unchecked, not stale",
          page_status(g_head2)[0] == "unchecked")
    sh("git", "checkout", "-q", "--", ".", cwd=G_ROOT)
    check("page: a page of an older revision is unchecked, not judged by the newer checkout's listing",
          page_status(g_head)[0] == "unchecked")
    # GIT_DIR naming another repository, whose HEAD is the published
    # revision, does not redirect the provenance checks.
    G2 = os.path.join(work, "pagecheckout2")
    os.makedirs(G2)
    sh("git", "init", "-q", "--object-format=sha1", "-b", "main", cwd=G2)
    write(os.path.join(G2, "tests", "statement-deps", "Stmt.Main.txt"), G.decode())
    g2_head = commit(G2, "golden elsewhere")
    write(os.path.join(G_ROOT, "tests", "statement-deps", "Stmt.Main.txt"), G.decode())
    os.environ["GIT_DIR"] = os.path.join(G2, ".git")
    try:
        check("page: GIT_DIR does not redirect the page's provenance checks", page_status(g2_head)[0] == "unchecked")
    finally:
        del os.environ["GIT_DIR"]
    sh("git", "checkout", "-q", "--", ".", cwd=G_ROOT)
    # A row whose status needs no listing does not read it: neither the
    # file nor git's blob of it.
    lst = os.path.join(G_ROOT, "tests", "statement-deps", "Stmt.Main.txt")
    touched = []
    real_open, real_run = open, gen.subprocess.run

    def spy_open(f, *args, **kw):
        if "Stmt.Main.txt" in str(f):
            touched.append(f)
        return real_open(f, *args, **kw)

    def spy_run(cmd, *args, **kw):
        if any("Stmt.Main.txt" in str(c) for c in cmd):
            touched.append(cmd)
        return real_run(cmd, *args, **kw)
    gen.open, gen.subprocess.run = spy_open, spy_run
    try:
        xs_ = gen.load_externals(G_ROOT, rev=g_head2, externals=ptab,
                                 results=write(os.path.join(work, "page", "none.json"), "{}"), paths=ppaths)
        check("page: the listing is not read for a row with no record",
              xs_["hello"][0]["status"] == "unchecked" and not touched, repr(touched))
        gen.load_externals(G_ROOT, rev=g_head2, externals=ptab, results=pres, paths=ppaths)
        check("page: the spy sees the listing read for a row with a record", bool(touched))
    finally:
        del gen.open
        gen.subprocess.run = real_run
except (OSError, RuntimeError, gen.DataError) as e:
    check("page: the provenance fixture is made", False, str(e)[-500:])

S = os.path.join(work, "lvcc-fx")
S2 = os.path.join(work, "lvcc-fx-fork")
P = os.path.join(work, "proof")
PKG = "lvcc-fx"  # not an identifier: Lake writes «lvcc-fx» in the manifest
try:
    os.makedirs(S)
    sh("git", "init", "-q", "--object-format=sha1", "-b", "main", cwd=S)
    write(os.path.join(S, "lean-toolchain"), TOOLCHAIN + "\n")
    write(os.path.join(S, ".gitignore"), ".lake\n")
    write(os.path.join(S, "lakefile.toml"), f'name = "{PKG}"\ndefaultTargets = ["Stmt"]\n\n[[lean_lib]]\nname = "Stmt"\n')
    # The statement's module imports another of lvcc's (below it, Lake's
    # artifact map of a proof module that imports Stmt has nothing).
    write(os.path.join(S, "Stmt", "Support.lean"), "import Std.Do\ndef Stmt.Base : Prop := True\n")
    write(os.path.join(S, "Stmt.lean"), "import Stmt.Support\ndef Stmt.Main : Prop := Stmt.Base\n"
          "def Stmt.Other : Prop := False\n")
    commit(S, "statement")
    lake_bin = os.path.join(sh("elan", "run", TOOLCHAIN, "lean", "--print-prefix", cwd=S), "bin")
    sh(os.path.join(lake_bin, "lake"), "build", "Stmt", cwd=S)
    empty_el = write(os.path.join(work, "empty-elided.txt"), "")
    sh(os.path.join(lake_bin, "lake"), "env", os.path.join(lake_bin, "lean"), "--run",
       os.path.join(ROOT, "scripts", "StatementDeps.lean"), os.path.join(work, "golden"), "Stmt",
       "--elide=" + empty_el, "Stmt.Main", cwd=S)
    os.makedirs(os.path.join(S, "tests", "statement-deps"))
    shutil.copy(os.path.join(work, "golden", "Stmt.Main.txt"), os.path.join(S, "tests", "statement-deps"))
    Y = commit(S, "golden")
    sh("git", "checkout", "-q", "-b", "side", cwd=S)
    write(os.path.join(S, "Stmt.lean"), "import Stmt.Support\ndef Stmt.Main : Prop := Stmt.Base\n"
          "def Stmt.Other : Prop := False\n-- side\n")
    Z = commit(S, "side")
    sh("git", "checkout", "-q", "main", cwd=S)
    sh("git", "clone", "-q", S, S2, cwd=work)
    # A package that supplies a module of the toolchain's (Std.Do), which
    # Lake then resolves lvcc's import of Std.Do to.
    CMP = os.path.join(work, "compat")
    os.makedirs(CMP)
    sh("git", "init", "-q", "--object-format=sha1", "-b", "main", cwd=CMP)
    write(os.path.join(CMP, "lean-toolchain"), TOOLCHAIN + "\n")
    write(os.path.join(CMP, ".gitignore"), ".lake\n")
    write(os.path.join(CMP, "lakefile.toml"), 'name = "compat"\n\n[[lean_lib]]\nname = "Std"\nroots = ["Std.Do"]\n')
    write(os.path.join(CMP, "Std", "Do.lean"), "def Compat.x : Nat := 1\n")
    CMP_REV = commit(CMP, "compat")
    os.makedirs(P)
    sh("git", "init", "-q", "--object-format=sha1", "-b", "main", cwd=P)
    ready = True
except (OSError, RuntimeError, subprocess.TimeoutExpired) as e:
    check("checker: the fixture repositories are made", False, str(e)[-500:])
    ready = False
if ready and xc.tomllib is None:
    skip("checker: the fixture checks", "the checker needs Python 3.11 or later (tomllib)")
    ready = False


def variant(proof, url=None, rev=None, toolchain=None, extra=None, drop=(), packages_dir=None, pkgs=()):
    """A commit of the proof repository: Proof.lean is `proof`; the
    manifest pins lvcc-fx at `url` (S), `rev` (Y), and each other package
    of `pkgs`, (name, url, rev)."""
    url, rev, extra = url or S, rev or Y, dict(extra or {})
    for f in ("lakefile.lean", "Stmt.lean", "Dep.lean", "Other.lean", "Helper.lean", "Priv.lean", "cert.txt",
              "Data.lean", ".gitattributes"):
        if os.path.exists(os.path.join(P, f)):
            os.remove(os.path.join(P, f))
    for d in ("Stmt", "src", "local"):
        if os.path.isdir(os.path.join(P, d)):
            shutil.rmtree(os.path.join(P, d))
    write(os.path.join(P, "lean-toolchain"), (toolchain or TOOLCHAIN) + "\n")
    write(os.path.join(P, ".gitignore"), ".lake\n")
    write(os.path.join(P, "lakefile.toml"),
          f'name = "proof"\n{extra.pop("lakefile-top", "")}\n[[require]]\nname = "{PKG}"\ngit = "{url}"\n'
          f'rev = "{rev}"\n\n[[lean_lib]]\nname = "Proof"\n' + extra.pop("lakefile+", "")
          + "".join(f'\n[[require]]\nname = "{n}"\ngit = "{u}"\nrev = "{r}"\n' for n, u, r in pkgs))
    man = {"version": "1.3.0", "packagesDir": packages_dir or ".lake/packages",
           "packages": [{"url": url, "type": "git", "subDir": None, "scope": "", "rev": rev, "name": f"«{PKG}»",
                         "manifestFile": "lake-manifest.json", "inputRev": rev, "inherited": False,
                         "configFile": "lakefile.toml"}]
           + [{"url": u, "type": "git", "subDir": None, "scope": "", "rev": r, "name": n,
               "manifestFile": "lake-manifest.json", "inputRev": r, "inherited": False,
               "configFile": "lakefile.toml"} for n, u, r in pkgs],
           "name": "proof", "lakeDir": ".lake", "fixedToolchain": False}
    write(os.path.join(P, "lake-manifest.json"), json.dumps(man, indent=1) + "\n")
    write(os.path.join(P, "Proof.lean"), proof)
    for f, t in extra.items():
        write(os.path.join(P, f), t)
    for f in drop:
        os.remove(os.path.join(P, f))
    return commit(P, "variant")


GOOD = "import Stmt\ntheorem Proof.t : Stmt.Main := trivial\n"


def run_check(name, sha, want_rc, want, lists=(None, None), jobs_=2, ref_="main", timeout_=600, env_=None, pre=None,
              **row):
    """Run the checker on a row of commit `sha` (with the external and
    statement lists `lists`, if given; in the environment `env_`, if
    given; with the results file `pre` there before, if given); it must
    exit `want_rc` and print `want` (its verdict line, or its error). An
    exit 1 must record a failed check of the row with that reason; an exit
    2 must record nothing (leave `pre` as it was)."""
    d = os.path.join(work, "c-" + name.replace(" ", "-")[:40] + "-" + str(abs(hash(name)) % 10 ** 8))
    os.makedirs(d, exist_ok=True)
    t = write(os.path.join(d, "externals.toml"), toml_row(commit=sha, **row))
    res = os.path.join(d, "results.json")
    if pre is not None:
        write(res, pre)
    p = subprocess.run([sys.executable, "-I", os.path.join(ROOT, "scripts", "tracker", "external-check.py"),
                        "nauty-canon", "--externals", t, "--programs", PROGRAMS, "--external-list", lists[0] or ext_list,
                        "--statements", lists[1] or stmts_list, "--elided", no_elided, "--results", res,
                        "--lvcc-root", S, "--lvcc-url", S, "--lvcc-ref", ref_, "--clone-from", P,
                        "--scratch", os.path.join(work, "scratch"), "-j", str(jobs_), "--timeout", str(timeout_)],
                       env=env_ or env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    rec = None
    if os.path.exists(res):
        with open(res, encoding="utf-8") as f:
            rec = json.load(f).get("nauty-canon")
    ok = p.returncode == want_rc and want in p.stdout
    if want_rc == 0:
        ok = ok and rec is not None and rec["verdict"] == "proved" and rec["commit"] == sha
    if want_rc == 1:
        ok = ok and rec is not None and rec["verdict"] == "failed" and want in rec["reason"] and rec["commit"] == sha
    elif want_rc == 2 and pre is None:
        ok = ok and not os.path.exists(res)
    elif want_rc == 2:
        with open(res, encoding="utf-8") as f:
            ok = ok and f.read() == pre
    check(f"checker: {name}", ok, f"exit {p.returncode}, output {p.stdout.strip()[-400:]!r}, record {rec!r}")
    return rec


if ready:
    try:
        g_sha = variant(GOOD)
        rec = g_rec = run_check("a theorem of exactly the statement checks, and is current", g_sha, 0, ": current (")
        golden1 = open(os.path.join(S, "tests", "statement-deps", "Stmt.Main.txt"), "rb").read()
        check("checker: its record is valid, pins lvcc and has the standard axioms only",
              rec is not None and rec["lvcc_commit"] == Y and rec["toolchain"] == TOOLCHAIN
              and rec["axioms"] == [] and rec["verdict"] == "proved"
              and externalrows.status(dict(e0, commit=g_sha), rec, golden1)[0] == "current")
        if rec is not None:
            golden2 = golden1.replace(b"True inductive", b"True  inductive")
            check("checker: the record is stale against a changed listing",
                  externalrows.status(dict(e0, commit=g_sha), rec, golden2)[0] == "stale")
        sha = variant("import Stmt\ntheorem Proof.t : Stmt.Main := by\n"
                      "  have _h := Classical.em True\n  trivial\n")
        rec = run_check("a proof using the standard axioms checks", sha, 0, ": current (")
        check("checker: its record keeps the standard axioms it uses",
              rec is not None and "Classical.choice" in rec["axioms"]
              and set(rec["axioms"]) <= set(externalrows.STANDARD_AXIOMS))
        sha = variant("import Stmt\ntheorem Proof.t : True := trivial\n")
        run_check("a theorem of the unfolded statement is refused", sha, 1, "is not exactly the constant Stmt.Main")
        sha = variant("import Stmt\ntheorem Proof.t : Stmt.Main := by sorry\n")
        run_check("a theorem proved with sorry is refused", sha, 1, "non-standard axiom sorryAx")
        sha = variant("import Stmt\naxiom Proof.ax : Stmt.Main\ntheorem Proof.t : Stmt.Main := Proof.ax\n")
        run_check("a theorem proved with a new axiom is refused", sha, 1, "non-standard axiom Proof.ax")
        sha = variant("import Stmt\ntheorem Proof.u : Stmt.Main := trivial\n")
        run_check("a missing theorem is refused", sha, 1, "Proof.t not found")
        sha = variant("import Stmt\ntheorem Proof.t : Stmt.Other → Stmt.Main := fun _ => trivial\n")
        run_check("a theorem with a hypothesis is refused", sha, 1, "is not exactly the constant")
        sha = variant(GOOD)
        run_check("a statement module the row misnames is refused", sha, 1, "is declared in", statement_module="Proof",
                  lists=(write(os.path.join(work, "lists", "ext-proof.txt"), "Proof Stmt.Main\n"),
                         write(os.path.join(work, "lists", "stmts-proof.txt"), "Proof Stmt.Main\n")))
        # The repository's own Stmt states False → False, and the proof
        # checks against it: Lake refuses the ambiguous import.
        sha = variant("import Stmt\ntheorem Proof.t : Stmt.Main := fun h => h\n",
                      extra={"Stmt.lean": "def Stmt.Main : Prop := False → False\ndef Stmt.Other : Prop := False\n",
                             "lakefile+": 'roots = ["Proof", "Stmt"]\n'})
        # (Lake takes the statement module's import, Stmt.Support, as the
        # repository's, which has no such file: an errno, so no verdict.)
        run_check("a proof repository that shadows the statement's module records nothing", sha, 2,
                  "lake build +Proof failed on this side: (error code: 2)")
        sha = variant("import Dep\ntheorem Proof.t : Stmt.Main := trivial\n",
                      extra={"Dep.lean": "import Stmt\ntheorem Proof.u : Stmt.Main := trivial\n",
                             "lakefile+": 'roots = ["Proof", "Dep"]\n'})
        run_check("a theorem of another module than the row's is refused", sha, 1, "Proof.u is declared in Dep",
                  theorem="Proof.u")
        sha = variant(f'import Stmt\n#eval IO.FS.writeFile ".lake/packages/{PKG}/Stmt.lean" '
                      '"def Stmt.Main : Prop := True\\ndef Stmt.Other : Prop := False\\n-- edited\\n"\n'
                      "theorem Proof.t : Stmt.Main := trivial\n")
        run_check("a build that edits the pinned dependency is refused", sha, 1, "was modified")
        sha = variant(GOOD, url=S2)
        run_check("a manifest pinning another URL is refused", sha, 1, "has 0 packages of")
        sha = variant(GOOD, rev=Z)
        run_check("a pin not on the comparison clone's main records nothing (it may be behind)", sha, 2,
                  "is not an ancestor of main")
        sha = variant(GOOD, rev="e" * 40)
        run_check("a pin the comparison clone does not have records nothing (it may be behind)", sha, 2,
                  "is not a commit of")
        sha = variant(GOOD, toolchain="leanprover/lean4:v4.0.0")
        run_check("a toolchain other than the pin's is refused", sha, 1, "is not lvcc")
        sha = variant(GOOD, packages_dir="vendor")
        run_check("a packagesDir other than .lake/packages is refused", sha, 1, "only .lake/packages is accepted")
        sha = variant(GOOD, extra={"lakefile.lean": "import Lake\nopen Lake DSL\npackage proof\n"})
        run_check("a lakefile.lean is refused", sha, 1, "has a lakefile.lean")
        sha = variant(GOOD, drop=("lake-manifest.json",))
        run_check("a repository with no manifest is refused", sha, 1, "no lake-manifest.json")
        sha = variant(GOOD, drop=("Proof.lean",), extra={"Other.lean": GOOD})
        run_check("a theorem_file that is not in the commit is refused", sha, 1, "is not a regular file of the commit")
        run_check("a commit not in the repository is refused", "d" * 40, 1, "is not a commit of")
        sha = variant(GOOD, extra={"lakefile+": 'srcDir = "src"\n'})
        run_check("a lakefile that moves the sources is refused", sha, 1, "lakefile.toml sets srcDir")
        sha = variant('import Stmt\n#eval IO.FS.writeFile "lean-toolchain" "edited\\n"\n'
                      "theorem Proof.t : Stmt.Main := trivial\n")
        run_check("a build that edits the repository's tracked files is refused", sha, 1,
                  "modified the repository's tracked files")
        run_check("a pin checked against a ref lvcc does not have records nothing", g_sha, 2, "has no commit no-such-ref",
                  ref_="no-such-ref")
        before = open(externalrows.RESULTS, "rb").read()
        p_ = subprocess.run([sys.executable, "-I", os.path.join(ROOT, "scripts", "tracker", "external-check.py"),
                             "nauty-canon", "--externals", write(os.path.join(work, "prod.toml"), toml_row(commit=g_sha)),
                             "--programs", PROGRAMS, "--external-list", ext_list, "--statements", stmts_list,
                             "--elided", no_elided, "--lvcc-root", S, "--lvcc-url", S, "--lvcc-ref", "main",
                             "--clone-from", P, "--scratch", os.path.join(work, "scratch")],
                            env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        check("checker: overrides cannot write the registry's own records",
              p_.returncode == 2 and "cannot write the registry's records" in p_.stdout
              and open(externalrows.RESULTS, "rb").read() == before, p_.stdout[-300:])
        run_check("a branch name for the commit is refused before any check", "main", 2, "branch or tag")
        p_ = subprocess.run([sys.executable, "-I", os.path.join(ROOT, "scripts", "tracker", "external-check.py"),
                             "nauty-canon", "--externals", write(os.path.join(work, "tmp.toml"), toml_row(commit=g_sha)),
                             "--programs", PROGRAMS, "--external-list", ext_list, "--statements", stmts_list,
                             "--elided", no_elided, "--results", os.path.join(work, "tmp-results.json"),
                             "--scratch", "/tmp", "--no-write"],
                            env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        check("checker: a scratch directory under /tmp is refused before anything runs",
              p_.returncode == 2 and "may not be under /tmp" in p_.stdout, p_.stdout[-300:])
        run_check("more than 8 build threads is refused", g_sha, 2, "-j must be 1 to 8", jobs_=9)
        p_ = subprocess.run([sys.executable, "-I", os.path.join(ROOT, "scripts", "tracker", "external-check.py"),
                             "nauty-canon", "--externals", write(os.path.join(work, "alt.toml"), toml_row(commit=g_sha))],
                            env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        check("checker: another registry cannot write the registry's own records",
              p_.returncode == 2 and "--externals cannot write the registry's records" in p_.stdout
              and open(externalrows.RESULTS, "rb").read() == before, p_.stdout[-300:])
        sha = variant("import Stmt\n#eval IO.sleep 120000\ntheorem Proof.t : Stmt.Main := trivial\n")
        run_check("a build that times out records nothing", sha, 2, "build +Proof timed out after 30 s", timeout_=30)
        # The kernel's check, skipped by the build, is made again.
        BAD = ("import Stmt\nimport Lean\nopen Lean Elab Tactic in\n"
               "elab \"bad\" : tactic => do (← getMainGoal).assign (mkConst ``True.intro)\n")
        sha = variant(BAD + "set_option debug.skipKernelTC true in\ntheorem Proof.lie : False := by bad\n"
                      "theorem Proof.t : Stmt.Main := Proof.lie.elim\n")
        run_check("an invalid proof the build's kernel skipped (set_option) is refused", sha, 1,
                  "the kernel rejects a declaration Proof.t depends on")
        sha = variant(BAD + "theorem Proof.lie : False := by bad\ntheorem Proof.t : Stmt.Main := Proof.lie.elim\n",
                      extra={"lakefile+": 'moreLeanArgs = ["-Ddebug.skipKernelTC=true"]\n'})
        run_check("an invalid proof the build's kernel skipped (Lake configuration) is refused", sha, 1,
                  "the kernel rejects a declaration Proof.t depends on")
        sha = variant("import Stmt\ninductive Proof.T | a | b (n : Nat)\n"
                      "def Proof.f : Proof.T → Nat | .a => 0 | .b n => n\n"
                      "theorem Proof.l : Proof.f (.b 2) = 2 := rfl\n"
                      "theorem Proof.t : Stmt.Main := by have := Proof.l; trivial\n")
        run_check("a proof through the repository's own inductive type and lemmas checks", sha, 0, ": current (")
        sha = variant("import Stmt\ndef Proof.t : Stmt.Main := trivial\n")
        run_check("a definition, not a theorem, is refused", sha, 1, "Proof.t is not a theorem")
        sha = variant("import Stmt\nimport Lean\nrun_meta Lean.addDecl (.thmDecl { name := `Proof.t, levelParams := [`u],"
                      " type := Lean.mkConst ``Stmt.Main, value := Lean.mkConst ``True.intro })\n")
        run_check("a theorem with universe parameters is refused", sha, 1, "Proof.t has universe parameters")
        # Distinct modules of one root: the dependency's Stmt and the
        # repository's Stmt.Proof.
        sha = variant("-- unused\n", extra={"Stmt/Proof.lean": GOOD, "lakefile+": 'roots = ["Stmt.Proof"]\n'})
        run_check("a theorem module sharing its root with the statement's module checks", sha, 0, ": current (",
                  theorem_module="Stmt.Proof", theorem_file="Stmt/Proof.lean")
        # A module of the module system, imported by the theorem's module,
        # whose proof uses a module it imports privately.
        sha = variant("import Stmt\nimport Helper\ntheorem Proof.t : Stmt.Main := Helper.h\n",
                      extra={"Helper.lean": "module\nimport Priv\npublic theorem Helper.h : True := Priv.p\n",
                             "Priv.lean": "module\npublic theorem Priv.p : True := trivial\n",
                             "lakefile+": 'roots = ["Proof", "Helper", "Priv"]\n'})
        run_check("a proof through a module-system module's private import checks", sha, 0, ": current (")
        sha = variant(GOOD, extra={"lakefile+": '"srcDir" = "src"\n', "src/Proof.lean": GOOD})
        run_check("a quoted layout key is refused", sha, 1, "lakefile.toml sets srcDir")
        sha = variant(GOOD, extra={"lakefile-top": 'description = """\nsrcDir = "src"\n"""\n'})
        run_check("a layout key's text inside a string is no layout key", sha, 0, ": current (")
        sha = variant('import Stmt\n#eval IO.Process.run { cmd := "git", args := #["-c", "user.name=t", "-c",'
                      ' "user.email=t@example.com", "-c", "commit.gpgsign=false", "commit", "-q", "--allow-empty",'
                      ' "-m", "moved"] }\ntheorem Proof.t : Stmt.Main := trivial\n')
        run_check("a build that commits to the repository is refused", sha, 1, "the build moved the repository")
        sha = variant(GOOD, pkgs=[("compat", CMP, "main")])
        run_check("a package pinned at a branch, not a commit id, is refused", sha, 1,
                  "package compat is not pinned at a commit id")
        sha = variant(GOOD, pkgs=[("compat", CMP, CMP_REV)])
        run_check("a dependency supplying a module lvcc imports from the toolchain is refused", sha, 1,
                  "Std.Do, which this repository's modules import, is from")
        # The same, with lvcc itself pinning the package (an lvcc commit
        # whose manifest has it): the listing would read the toolchain's.
        write(os.path.join(S, "lakefile.toml"), f'name = "{PKG}"\ndefaultTargets = ["Stmt"]\n\n[[require]]\n'
              f'name = "compat"\ngit = "{CMP}"\nrev = "{CMP_REV}"\n\n[[lean_lib]]\nname = "Stmt"\n')
        write(os.path.join(S, "lake-manifest.json"), json.dumps(
            {"version": "1.3.0", "packagesDir": ".lake/packages", "name": PKG, "lakeDir": ".lake",
             "fixedToolchain": False,
             "packages": [{"url": CMP, "type": "git", "subDir": None, "scope": "", "rev": CMP_REV,
                           "name": "compat", "manifestFile": "lake-manifest.json", "inputRev": CMP_REV,
                           "inherited": False, "configFile": "lakefile.toml"}]}, indent=1) + "\n")
        y_cmp = commit(S, "lvcc pins compat")
        sh("git", "rm", "-q", "lake-manifest.json", cwd=S)
        sh("git", "checkout", "-q", Y, "--", "lakefile.toml", cwd=S)
        commit(S, "lvcc drops compat")
        sha = variant(GOOD, rev=y_cmp, pkgs=[("compat", CMP, CMP_REV)])
        run_check("a module of a toolchain root from lvcc's own pinned dependency is refused", sha, 1,
                  "Std.Do, which this repository's modules import, is from")
        sha = variant(GOOD, extra={"lakefile+": '\n[[require]]\nname = "local"\npath = "local"\n',
                                   "local/lakefile.toml": 'name = "local"\n'})
        man = json.loads(open(os.path.join(P, "lake-manifest.json")).read())
        man["packages"].append({"type": "path", "scope": "", "name": "local", "manifestFile": "lake-manifest.json",
                                "inherited": False, "dir": "./local", "configFile": "lakefile.toml"})
        write(os.path.join(P, "lake-manifest.json"), json.dumps(man, indent=1) + "\n")
        sha = commit(P, "a path package")
        run_check("a manifest with a path package is refused", sha, 1, "of type 'path'; only Git packages")
        sha = variant(GOOD, extra={"lakefile-top": "restoreAllArtifacts = false\n"})
        run_check("a lakefile that keeps its artifacts out of .lake/build is refused", sha, 1,
                  "restoreAllArtifacts = false")
        variant(GOOD)
        sh("git", "update-index", "--add", "--cacheinfo", f"160000,{C40},sub", cwd=P)
        sh("git", "commit", "-qm", "a submodule", cwd=P)
        run_check("a commit with git submodules is refused", sh("git", "rev-parse", "HEAD", cwd=P), 1,
                  "has git submodules")
        sh("git", "rm", "-q", "--cached", "sub", cwd=P)
        sha = variant('import Stmt\ntheorem Proof.t : Stmt.Main := ("Permission denied" : Nat)\n')
        run_check("a source error quoting a host error's words is the proof's failure", sha, 1,
                  "lake build +Proof failed: error: Proof.lean:2:")
        if g_rec is not None and os.geteuid() == 0:
            skip("checker: a host I/O error in the build records nothing and keeps the record", "run as root")
        elif g_rec is not None:
            # A host I/O error at a source position (Lean's `(error code:
            # N)`, here EACCES on a file of the host's) is this side's:
            # nothing is recorded, the record stays.
            locked = write(os.path.join(work, "locked-certificate.txt"), "ok\n")
            os.chmod(locked, 0)
            sha = variant(f'import Stmt\n#eval IO.FS.readFile "{locked}"\ntheorem Proof.t : Stmt.Main := trivial\n')
            pre = json.dumps({"nauty-canon": g_rec}, indent=2, sort_keys=True) + "\n"
            run_check("a host I/O error in the build records nothing and keeps the record", sha, 2,
                      "lake build +Proof failed on this side: (error code: 13)", pre=pre)
        sha = variant("import\n")
        run_check("a malformed import header is the proof's failure", sha, 1,
                  "lake query +Proof:lean failed: error: ")
        sha = variant("import Proof\ntheorem Proof.t : Stmt.Main := trivial\n")
        run_check("a module importing itself is the proof's failure", sha, 1, "module imports itself")
        sha = variant("import Stmt\nimport Helper\ntheorem Proof.t : Stmt.Main := trivial\n",
                      extra={"Helper.lean": "import Proof\n", "lakefile+": "\n[[lean_lib]]\nname = \"Helper\"\n"})
        run_check("an import cycle is the proof's failure", sha, 1, "build cycle detected")
        for key in ("enableArtifactCache", '"enableArtifactCache?"'):
            sha = variant(GOOD, extra={"lakefile-top": f"{key} = true\n"})
            run_check(f"a lakefile that sets the artifact cache ({key}) is refused", sha, 1, "sets enableArtifactCache")
        sha = variant(GOOD, extra={"lakefile-top": '"restoreAllArtifacts?" = false\n'})
        run_check("a lakefile that keeps its artifacts out of .lake/build (restoreAllArtifacts?) is refused", sha, 1,
                  "restoreAllArtifacts = false")
        # A warm artifact cache restores the module of an earlier commit
        # whose elaboration read a file (no input of Lake's trace) that
        # has changed since: the check elaborates the commit afresh.
        cenv = dict(env, LAKE_ARTIFACT_CACHE="true", LAKE_CACHE_DIR=os.path.join(work, "lake-cache"))
        cert = ('import Lean\nimport Stmt\nopen Lean Elab Tactic in\nelab "cert_tac" : tactic => do\n'
                '  let s ← IO.FS.readFile "cert.txt"\n'
                '  if s == "ok\\n" then evalTactic (← `(tactic| trivial)) else throwError "bad certificate"\n'
                'theorem Proof.t : Stmt.Main := by cert_tac\n')
        sha = variant(cert, extra={"cert.txt": "ok\n"})
        run_check("a proof reading a certificate checks, with the artifact cache", sha, 0, ": current (", env_=cenv)
        sha = variant(cert, extra={"cert.txt": "bad\n"})
        run_check("a changed certificate is elaborated afresh, not restored from the cache", sha, 1,
                  "bad certificate", env_=cenv)
        # ... and a cached module of the repository's, restored in the
        # first build, does not fail a proof the fresh build accepts.
        data = ('import Lean\nopen Lean Elab Command in\nelab "def_n" : command => do\n'
                '  if (← IO.FS.readFile "cert.txt") == "1\\n" then\n'
                '    elabCommand (← `(def $(mkIdent `Data.n) : Nat := 1))\n'
                '  else elabCommand (← `(def $(mkIdent `Data.n) : Nat := 0))\ndef_n\n')
        dlib = {"Data.lean": data, "lakefile+": '\n[[lean_lib]]\nname = "Data"\n'}
        sha = variant("import Stmt\nimport Data\nexample : Data.n = 0 := rfl\ntheorem Proof.t : Stmt.Main := trivial\n",
                      extra=dict(dlib, **{"cert.txt": "0\n"}))
        run_check("a proof through a module reading a certificate checks, with the artifact cache", sha, 0,
                  ": current (", env_=cenv)
        sha = variant("import Stmt\nimport Data\nexample : Data.n = 1 := rfl\ntheorem Proof.t : Stmt.Main := trivial\n",
                      extra=dict(dlib, **{"cert.txt": "1\n"}))
        run_check("a module restored from the cache does not fail a proof the fresh build accepts", sha, 0,
                  ": current (", env_=cenv)
        # The fresh build starts from the commit's checkout: no file the
        # first build made is left.
        sha = variant('import Stmt\n#eval IO.FS.createDir "generated"\n#eval IO.FS.createDir ".lake/certificates"\n'
                      '#eval show IO Unit from do IO.FS.createDir ⟨(← IO.getEnv "TMPDIR").getD "" ++ "/cert-gen"⟩\n'
                      '#eval show IO Unit from do IO.FS.createDir ⟨(← IO.getEnv "HOME").getD "" ++ "/state"⟩\n'
                      f'#eval IO.FS.createDir ".lake/packages/{PKG}/state"\n'
                      'theorem Proof.t : Stmt.Main := trivial\n')
        run_check("a file the first build makes is not left for the fresh build", sha, 0, ": current (")
        # The host's git configuration does not convert the checkout.
        fake_home = os.path.join(work, "crlf-home")
        # ... nor does any other of its settings, here a smudge filter no
        # override names (the repository's attribute names the filter, as a
        # Git LFS repository's does), which would rewrite cert.txt at every
        # checkout.
        write(os.path.join(fake_home, ".gitconfig"), "[core]\n\tautocrlf = true\n\teol = crlf\n\tignoreStat = true\n"
              '[filter "cert"]\n\tsmudge = sed s/ok/bad/\n\tclean = cat\n')
        henv = dict(env, HOME=fake_home, ELAN_HOME=os.environ.get("ELAN_HOME") or os.path.expanduser("~/.elan"))
        sha = variant('import Lean\nimport Stmt\nopen Lean Elab Tactic in\nelab "lf_tac" : tactic => do\n'
                      '  if (← IO.FS.readBinFile "cert.txt").size == 3 then evalTactic (← `(tactic| trivial))\n'
                      '  else throwError "converted certificate"\ntheorem Proof.t : Stmt.Main := by lf_tac\n',
                      extra={"cert.txt": "ok\n", ".gitattributes": "cert.txt text filter=cert\n"})
        run_check("the host's git configuration does not change the checkout", sha, 0, ": current (",
                  env_=henv)
        sha = variant('import Stmt\n#eval IO.FS.writeFile "cert.txt" "changed\\n"\n'
                      'theorem Proof.t : Stmt.Main := trivial\n',
                      extra={"cert.txt": "ok\n"})
        run_check("the host's core.ignoreStat does not hide a build's edit", sha, 1,
                  "modified the repository's tracked files", env_=henv)
        # A stale record: the statement changed on main since the check.
        write(os.path.join(S, "Stmt.lean"), "def Stmt.Main : Prop := True ∧ True\ndef Stmt.Other : Prop := False\n")
        sh(os.path.join(lake_bin, "lake"), "build", "Stmt", cwd=S)
        sh(os.path.join(lake_bin, "lake"), "env", os.path.join(lake_bin, "lean"), "--run",
           os.path.join(ROOT, "scripts", "StatementDeps.lean"), os.path.join(S, "tests", "statement-deps"), "Stmt",
           "--elide=" + empty_el, "Stmt.Main", cwd=S)
        s_head = commit(S, "a changed statement")
        if g_rec is not None:
            stab = write(os.path.join(work, "stale", "externals.toml"), toml_row(commit=g_sha))
            sres = write(os.path.join(work, "stale", "results.json"), json.dumps({"nauty-canon": g_rec}))
            xs_ = gen.load_externals(S, rev=s_head, externals=stab, results=sres, paths=ppaths)
            check("checker: a record of the earlier statement is stale on the page after the statement changes",
                  xs_["hello"][0]["status"] == "stale" and open(os.path.join(S, "tests", "statement-deps",
                                                                         "Stmt.Main.txt"), "rb").read() != golden1)
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as e:
        check("checker: the fixture variants are made", False, str(e)[-500:])

shutil.rmtree(work, ignore_errors=True)
print(f"externals: {nresults} results")
sys.exit(1 if fails else 0)
