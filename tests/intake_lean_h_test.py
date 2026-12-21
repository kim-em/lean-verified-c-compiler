"""Unit tests of scripts/intake-lean-h.py --check's verdicts (issue #933;
run by tests/run.sh, area scripts), with controlled inputs: the module's
header, the inputs, the machine headers and the regenerated module are
stand-ins, so the tests need no Lean build, no frontend checkout and no
particular host headers. Checked: PASS when the regenerated module is the
committed one; FAIL when it differs; a stale input (source, manifest,
frontend, toolchain), a malformed opening or a header list other than
`systemFiles` FAILs although a header is missing (no SKIP hides it); a
header that is not a regular file FAILs although an earlier one is
missing; SKIP builds nothing; a change during the check FAILs, on the
PASS and the SKIP paths; the script's own toolchain and checkout checks,
on stand-in command results, FAIL another release and a dirty frontend
checkout although a header is missing, and keep a prefix ending in a
space; `header_path_ok` refuses the names the module cannot hold; and
`system_digests` gives a lookup with no read of its own its identity's
digest, and refuses a file with neither. Prints one PASS/FAIL line per test, then
"intake-lean-h-test: N results"; exits 1 if any fails. Scratch goes to
$TMPDIR, else /var/tmp.
Usage: python3 -I tests/intake_lean_h_test.py"""
import hashlib
import importlib.util
import os
import shutil
import sys
import tempfile

# No bytecode of the generator (or theorem-ast.py) in the checkout.
sys.dont_write_bytecode = True

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

fails = 0
count = 0


def check(name, ok, why=""):
    global fails, count
    count += 1
    print(("PASS " if ok else "FAIL ") + "intake-lean-h-test: " + name + ("" if ok else f" ({str(why)[:2000]})"))
    if not ok:
        fails += 1


spec = importlib.util.spec_from_file_location("intake_lean_h", os.path.join(ROOT, "scripts", "intake-lean-h.py"))
ilh = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ilh)
ast = ilh.theorem_ast()

work = tempfile.mkdtemp(prefix="vcc-intake-lean-h-test-", dir=os.environ.get("TMPDIR") or "/var/tmp")
prefix = os.path.join(work, "prefix")
os.makedirs(os.path.join(prefix, "include", "lean"))
SRC, MAN, REV, TC = "a" * 64, "b" * 64, "c" * 40, "leanprover/lean4:v0.0.0"


def header(rel, data):
    """A machine header of the stand-in Lean installation, and its digest."""
    path = os.path.join(prefix, "include", rel)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "wb") as f:
        f.write(data)
    return hashlib.sha256(data).hexdigest()


def module(heads, src=SRC):
    """A committed module naming the inputs and the headers [(path, digest)]."""
    return (ilh.preamble(src, MAN, REV, TC, heads) + "namespace IntakeLeanH\n\nset_option maxRecDepth 100000 in\n"
            "/-- The elaborated unit, before the intake. -/\ndef program : LeanCFrontend.Ast.Program :=\n  ast_document% \"\"\n\n"
            "/-- The unit's system files, the files of `Slice.prune`'s `sys`. -/\ndef systemFiles : List String :=\n  ["
            + ",\n   ".join(ast.lean_string(p) for p, _ in heads) + "]\n\nend IntakeLeanH\n")


def run_check(committed, regenerated, now=None, change=False, cmds=None, pre=None):
    """`check` with the stand-ins: its verdict or its Failure, and whether
    it built the tool. `now` overrides inputs of the checkout; `change`
    makes the second reading's source another. With `cmds` (the release
    `bin/lean --version` reports, and the frontend checkout's `git status`
    output), the script's own toolchain and checkout checks run, on
    stand-in command results, with `pre` the prefix `lean` reports."""
    built = []
    calls = [0]

    def snapshot():
        calls[0] += 1
        got = {"Source": SRC, "Manifest": MAN, "Frontend": REV, "Toolchain": TC}
        got.update(now or {})
        if change and calls[0] > 1:
            got["Source"] = "d" * 64
        return committed, got

    def build_tool(rev, pre):
        built.append(rev)
        return "tool"

    def fake_run(cmd, env=None):
        version, status = cmds
        if cmd == ["lean", "--print-prefix"]:
            return (pre or prefix) + "\n"
        if cmd == [os.path.join(pre or prefix, "bin", "lean"), "--version"]:
            return f"Lean (version {version}, x86_64-unknown-linux-gnu, Release)\n"
        if cmd[:2] == ["git", "-C"] and cmd[3:5] == ["rev-parse", "HEAD"]:
            return REV + "\n"
        if cmd[:2] == ["git", "-C"] and cmd[3] == "status":
            return status
        raise AssertionError(f"unexpected command {cmd}")

    saved = (ilh.snapshot, ilh.selected_prefix, ilh.frontend_checkout, ilh.build_tool, ilh.generate, ilh.run)
    ilh.snapshot = snapshot
    if cmds is None:
        ilh.selected_prefix = lambda tc: prefix
        ilh.frontend_checkout = lambda rev: None
    else:
        ilh.run = fake_run
    ilh.build_tool = build_tool
    ilh.generate = lambda tool, dirs, inputs, ls: (regenerated, 0)
    try:
        return ilh.check(ast), bool(built)
    except ilh.Failure as e:
        return f"FAIL {e}", bool(built)
    finally:
        ilh.snapshot, ilh.selected_prefix, ilh.frontend_checkout, ilh.build_tool, ilh.generate, ilh.run = saved


try:
    d1 = header("lean/a.h", b"int a;\n")
    d2 = header("lean/b.h", b"int b;\n")
    heads = [("lean/lean/a.h", d1), ("lean/lean/b.h", d2)]
    good = module(heads)
    v, built = run_check(good, good)
    check("the regenerated module is the committed one: PASS", v.startswith("PASS intake-lean-h: ") and built, v)
    v, built = run_check(good, good + "-- another\n")
    check("the regenerated module differs: FAIL", v.startswith("FAIL ") and "is not what the fixture gives now" in v
          and built, v)
    missing = module([("lean/lean/gone.h", "f" * 64), ("lean/lean/a.h", d1)])
    # A stale input fails before any header is looked at: with a missing
    # header, which would otherwise SKIP.
    for k, v0 in (("Source", "e" * 64), ("Manifest", "e" * 64), ("Frontend", "e" * 40),
                  ("Toolchain", "leanprover/lean4:v9.9.9")):
        v, built = run_check(missing, missing, now={k: v0})
        check(f"a changed {k.lower()}, with a missing header: FAIL, not SKIP, and nothing built",
              v.startswith("FAIL ") and "regenerate it" in v and not built, v)
    v, built = run_check(missing, missing)
    check("a missing header: SKIP, and nothing built", v.startswith("SKIP intake-lean-h: lean/lean/gone.h ")
          and not built, v)
    other = module([("lean/lean/a.h", "0" * 64)])
    v, built = run_check(other, other)
    check("a header with other bytes: SKIP, and nothing built",
          v.startswith("SKIP intake-lean-h: lean/lean/a.h ") and "other bytes" in v and not built, v)
    os.makedirs(os.path.join(prefix, "include", "lean", "dir.h"))
    later = module([("lean/lean/gone.h", "f" * 64), ("lean/lean/dir.h", "f" * 64)])
    v, built = run_check(later, later)
    check("a header that is not a regular file, after a missing one: FAIL, not SKIP",
          v.startswith("FAIL ") and "is not a regular file" in v and not built, v)
    v, built = run_check(good, good, change=True)
    check("an input changed during the check: FAIL", v.startswith("FAIL ") and "changed during the check" in v, v)
    v, built = run_check(missing, missing, change=True)
    check("an input changed during a check that would SKIP: FAIL", v.startswith("FAIL ")
          and "changed during the check" in v and not built, v)
    bad = missing.replace("# The lean.h unit (generated; do not edit)", "# The lean.h unit")
    v, built = run_check(bad, bad)
    check("a malformed opening, with a missing header: FAIL, not SKIP", v.startswith("FAIL ")
          and "layout" in v and not built, v)
    unlisted = missing.replace(ast.lean_string("lean/lean/a.h") + "]", ast.lean_string("lean/lean/b.h") + "]")
    v, built = run_check(unlisted, unlisted)
    check("a header list other than systemFiles, with a missing header: FAIL, not SKIP",
          v.startswith("FAIL ") and "systemFiles" in v and not built, v)
    # The script's own toolchain and checkout checks, on stand-in command
    # results, each with a missing header (which would otherwise SKIP).
    v, built = run_check(missing, missing, cmds=("0.0.0", ""))
    check("the real toolchain and checkout checks, passing, with a missing header: SKIP",
          v.startswith("SKIP intake-lean-h: lean/lean/gone.h ") and not built, v)
    v, built = run_check(missing, missing, cmds=("9.9.9", ""))
    check("another release than lean-toolchain's, with a missing header: FAIL, not SKIP",
          v.startswith("FAIL ") and "another toolchain" in v and not built, v)
    v, built = run_check(missing, missing, cmds=("0.0.0", " M LeanCFrontend/X.lean\n"))
    check("a dirty frontend checkout, with a missing header: FAIL, not SKIP",
          v.startswith("FAIL ") and "local changes" in v and not built, v)
    # A prefix ending in a space keeps it: its headers are the ones read.
    spaced = os.path.join(work, "pre ")
    os.makedirs(os.path.join(spaced, "include", "lean"))
    with open(os.path.join(spaced, "include", "lean", "s.h"), "wb") as f:
        f.write(b"int s;\n")
    sp = module([("lean/lean/s.h", hashlib.sha256(b"int s;\n").hexdigest())])
    v, built = run_check(sp, sp, cmds=("0.0.0", ""), pre=spaced)
    check("a toolchain prefix ending in a space: its header is found, PASS",
          v.startswith("PASS intake-lean-h: ") and built, v)
    # The rule for the module's system-file names, the generator's and
    # the check's alike.
    for q, ok in (("lean/lean/a.h", True), ("lean/lean/./lean.h", True), ("lean/../lean/lean.h", False),
                  ("lean//lean.h", False), ("lean", False), ("usr/detail-/h.h", False), ("usr/x/-detail/h.h", False),
                  ("usr/a b.h", False), ("usr/a,b.h", False)):
        check(f"header_path_ok({q!r}) is {ok}", ilh.header_path_ok(q) == ok)
    bad_dots = module([("lean/../lean/a.h", d1)])
    v, built = run_check(bad_dots, bad_dots)
    check("a committed header line with a '..' component: FAIL", v.startswith("FAIL ") and "malformed line" in v
          and not built, v)
    # The digests of the system files, from the record.
    rec = {"events": [{"read": f"src/{ilh.SRC}", "sha256": SRC}, {"identity": "lean/lean/a.h", "canonical": "/p/a.h"},
                      {"read": "lean/lean/a.h", "sha256": d1}, {"identity": "lean/lean/./a.h", "canonical": "/p/a.h"}]}
    got = ilh.system_digests(["lean/lean/a.h", "lean/lean/./a.h"], rec)
    check("a second spelling with no read of its own has its identity's digest",
          got == (SRC, [("lean/lean/a.h", d1), ("lean/lean/./a.h", d1)]), got)
    for files, why in ((["lean/lean/b.h"], "no read of it"), (["lean/../lean/a.h"], "cannot hold"),
                       (["sys/x.h"], "no machine root")):
        try:
            got = ilh.system_digests(files, rec)
        except ilh.Failure as e:
            got = f"FAIL {e}"
        check(f"system_digests({files}): refused ({why})", str(got).startswith("FAIL ") and why in str(got), got)
finally:
    shutil.rmtree(work, ignore_errors=True)

print(f"intake-lean-h-test: {count} results")
sys.exit(1 if fails else 0)
