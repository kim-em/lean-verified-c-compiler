#!/usr/bin/env python3
"""dep_pins.py: check that the dependency checkouts are the pinned ones.

Threat model: accidental staleness only, meaning a checkout left at an old
revision, an uncommitted edit, or a wrong remote. Nobody is crafting a
hostile .lake/packages or git config.

Usage: python3 -I scripts/dep_pins.py [--root DIR]
       python3 -I scripts/dep_pins.py --selftest

Run it after `lake build`: Lake moves each checkout of the dependency
graph to its pin when it loads the workspace (a manifest entry no package
requires any more is not checked out: run lake update). For each package
of DIR/lake-manifest.json (DIR defaults to .), in the manifest's
packagesDir (default .lake/packages):
1. the package directory exists;
2. `git rev-parse --verify HEAD` there is the manifest's rev;
3. origin's configured URL is the manifest's url;
4. `git status --porcelain` is empty, ignoring .lake/build;
5. each requirement of the package's own configuration (the manifest's
   configFile, under its subDir) is a package of the manifest. Skipped,
   with a note, when that configuration is Lean or Python is older than
   3.11 (tomllib).

It reports one line per problem. It does not decide whether a build used
stale outputs: only a clean build settles that (README).

Exit status: 0 when every check that applies passes (skips are noted), 1
when one fails, 2 for a usage error or a lake-manifest.json that cannot
be read.
"""
import json
import os
import subprocess
import sys
import tempfile

try:
    import tomllib
except ImportError:  # Python < 3.11: check 5 is skipped
    tomllib = None

# Inherited variables that would make git read another repository (from a
# git hook, say) or read pathspecs another way.
DROPPED = ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY", "GIT_COMMON_DIR",
           "GIT_LITERAL_PATHSPECS", "GIT_GLOB_PATHSPECS", "GIT_NOGLOB_PATHSPECS", "GIT_ICASE_PATHSPECS")


def git(path, *args):
    """(status, stdout, stderr) of git run in the checkout at path, with
    only the record terminator removed from stdout (paths keep their
    bytes, as surrogate escapes)."""
    env = {k: v for k, v in os.environ.items() if k not in DROPPED}
    r = subprocess.run(["git", "-C", path, *args], capture_output=True, env=env)
    out = os.fsdecode(r.stdout)
    return r.returncode, out[:-1] if out.endswith("\n") else out, os.fsdecode(r.stderr).strip()


def plain(name):
    """A Lean name as Lake spells its directory: without «» quotes."""
    return name.replace("«", "").replace("»", "")


class Unreadable(Exception):
    pass


def load(root):
    """The manifest's packages and packages directory."""
    try:
        with open(os.path.join(root, "lake-manifest.json"), encoding="utf-8") as f:
            m = json.load(f)
        pkgs = m["packages"]
        if not isinstance(pkgs, list) or not all(isinstance(p, dict) and isinstance(p.get("name"), str) for p in pkgs):
            raise ValueError("packages is not a list of entries with names")
        pkgs_dir = m.get("packagesDir")
        if pkgs_dir is None:
            pkgs_dir = ".lake/packages"
        if not isinstance(pkgs_dir, str) or pkgs_dir == "":
            raise ValueError(f"packagesDir {pkgs_dir!r} is not a directory name")
        for p in pkgs:
            for k in ("configFile", "subDir"):
                if p.get(k) is not None and not isinstance(p[k], str):
                    raise ValueError(f"{p['name']}: {k} is not a string")
    except (OSError, ValueError, KeyError, TypeError) as e:
        raise Unreadable(f"cannot read lake-manifest.json: {e}")
    return pkgs, pkgs_dir


def requirements(d, cfg):
    """The names the configuration CFG of the package at D requires:
    (names, None) when read, (None, note) when skipped, and (None, problem)
    with a problem string starting "!" when it cannot be read."""
    # Lake's choice: CFG as named when it has an extension, else CFG.lean
    # if it exists, else CFG.toml.
    if os.path.splitext(cfg)[1] == "":
        cfg = cfg + ".lean" if os.path.exists(os.path.join(d, cfg + ".lean")) else cfg + ".toml"
    if cfg.endswith(".lean"):
        return None, f"its configuration {cfg} is Lean"
    if tomllib is None:
        return None, "reading its lakefile.toml needs Python 3.11 (tomllib)"
    try:
        with open(os.path.join(d, cfg), "rb") as f:
            conf = tomllib.load(f)
    except (OSError, ValueError) as e:
        return None, f"!its configuration {cfg} cannot be read ({e})"
    reqs = conf.get("require", [])
    if not isinstance(reqs, list) or not all(isinstance(r, dict) and isinstance(r.get("name"), str) for r in reqs):
        return None, f"!its configuration {cfg} gives require as something other than tables with string names"
    return [r["name"] for r in reqs], None


def check(root):
    """(problems, notes) for the workspace ROOT."""
    pkgs, pkgs_dir = load(root)
    known = {plain(p["name"]) for p in pkgs}
    problems, notes = [], []
    rebuild = "(save any local work first: lake build checks the pin out and runs git clean -xf there)"
    for p in pkgs:
        name = plain(p["name"])
        rel = os.path.join(pkgs_dir, name)
        d = os.path.join(root, rel)
        if not os.path.lexists(d):
            problems.append(f"{name}: {rel} does not exist (run lake build; if it stays absent, lake update)")
            continue
        if not os.path.isdir(d):
            problems.append(f"{name}: {rel} is not a directory")
            continue
        rc, top, err = git(d, "rev-parse", "--show-toplevel")
        if rc != 0:
            problems.append(f"{name}: git cannot read {rel}: {err}")
            continue
        if os.path.realpath(top) != os.path.realpath(d):
            problems.append(f"{name}: {rel} is not a git checkout of its own (git finds {top!r})")
            continue
        rc, head, err = git(d, "rev-parse", "--verify", "--end-of-options", "HEAD")
        if rc != 0:
            problems.append(f"{name}: the checkout has no HEAD commit ({err})")
        elif head != p.get("rev"):
            problems.append(f"{name}: the checkout is at {head}, lake-manifest.json pins {p.get('rev')} {rebuild}")
        rc, url, err = git(d, "remote", "get-url", "origin")
        if rc != 0:
            problems.append(f"{name}: the checkout has no origin remote ({err})")
        elif url != p.get("url"):
            problems.append(f"{name}: the checkout's origin is configured as {url}, lake-manifest.json's url is {p.get('url')}")
        rc, status, err = git(d, "status", "--porcelain", "--untracked-files=all", "--", ".", ":(exclude).lake/build")
        if rc != 0:
            problems.append(f"{name}: git status failed in the checkout ({err})")
        elif status:
            problems.append(f"{name}: the checkout has local changes or untracked files (first: {status.splitlines()[0]!r}); "
                            "save any work, then remove the directory and run lake build")
        reqs, why = requirements(os.path.join(d, p.get("subDir") or ""), p.get("configFile") or "lakefile")
        if why and why.startswith("!"):
            problems.append(f"{name}: {why[1:]}")
        elif reqs is None:
            notes.append(f"{name}: its requirements were not checked: {why}")
        else:
            for r in reqs:
                if plain(r) not in known:
                    problems.append(f"{name}: it requires {r!r}, which lake-manifest.json does not lock (run lake update)")
    return problems, notes


def main(argv):
    if argv == ["--selftest"]:
        return selftest()
    if argv and not (len(argv) == 2 and argv[0] == "--root"):
        print("usage: dep_pins.py [--root DIR] | dep_pins.py --selftest", file=sys.stderr)
        return 2
    root = argv[1] if argv else "."
    try:
        problems, notes = check(root)
    except Unreadable as e:
        print(f"dep-pins: {e}", file=sys.stderr)
        return 2
    for n in notes:
        print(f"dep-pins: note: {n}")
    for p in problems:
        print(f"FAIL dep-pins: {p}")
    if problems:
        return 1
    print("dep-pins: every dependency checkout is at its pinned revision and clean, with its origin configured as the manifest's URL")
    return 0


def selftest():
    """One passing and one failing case for each check, problems reported
    together, and the exit statuses, on a scratch workspace (under a path
    that is not UTF-8) with one package. The fixtures and the checks run
    with the same git environment: no global or system configuration."""
    iso = {"GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}
    saved = {k: os.environ.get(k) for k in iso}
    os.environ.update(iso)
    try:
        return selftest_cases()
    finally:
        for k, v in saved.items():
            if v is None:
                del os.environ[k]
            else:
                os.environ[k] = v


def selftest_cases():
    fails = 0
    env = {**{k: v for k, v in os.environ.items() if not k.startswith("GIT_")},
           "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@t", "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@t",
           "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}

    def report(desc, ok, got):
        nonlocal fails
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: {desc}" + ("" if ok else f" (got {got})"))
        fails += not ok

    def expect(desc, root, *want):
        """WANT: a substring of each problem reported, in order (none: no
        problem)."""
        try:
            got, _ = check(root)
        except Unreadable as e:
            got = [f"unreadable: {e}"]
        report(desc, len(got) == len(want) and all(w in x for w, x in zip(want, got)), got)

    with tempfile.TemporaryDirectory() as tmp:
        root = os.path.join(tmp, os.fsdecode(b"w\xff"))
        pkg = os.path.join(root, ".lake", "packages", "Dep")
        os.makedirs(pkg)

        def g(*a, cwd=None):
            r = subprocess.run(["git", "-C", cwd or pkg, *a], capture_output=True, env=env)
            if r.returncode != 0:
                raise RuntimeError(f"fixture command git {' '.join(a)} failed: {os.fsdecode(r.stderr).strip()}")
            return os.fsdecode(r.stdout).strip()

        def put(d, files):
            for f, text in files.items():
                os.makedirs(os.path.dirname(os.path.join(d, f)), exist_ok=True)
                with open(os.path.join(d, f), "w") as fh:
                    fh.write(text)

        def commit(files, msg, cwd=None):
            put(cwd or pkg, files)
            g("add", "-A", cwd=cwd)
            g("commit", "-qm", msg, cwd=cwd)
            return g("rev-parse", "HEAD", cwd=cwd)

        url = "https://github.com/t/dep"
        g("init", "-q")
        g("remote", "add", "origin", url)
        # Not .lake in .gitignore: the check itself ignores .lake/build.
        old = commit({".gitignore": "*.tmp\n", "A.lean": "def a := 1\n", "lakefile.toml": 'name = "Dep"\n'}, "one")
        new = commit({"A.lean": "def a := 2\n"}, "two")

        def write(rev=new, u=url, extra=(), **fields):
            with open(os.path.join(root, "lake-manifest.json"), "w") as f:
                json.dump({"version": "1.1.0", "packagesDir": ".lake/packages",
                           "packages": [{"name": "Dep", "rev": rev, "url": u, "type": "git", "inherited": False, **fields}, *extra]}, f)

        write()
        expect("the pinned, clean checkout passes (under a path that is not UTF-8)", root)
        # 1. The package directory exists, and is a checkout of its own.
        gone = {"name": "Gone", "rev": new, "url": url, "type": "git", "inherited": True}
        write(extra=[gone])
        expect("a manifest package with no directory fails", root, "Gone: .lake/packages/Gone does not exist")
        plain_dir = os.path.join(root, ".lake", "packages", "Gone")
        os.makedirs(plain_dir)
        g("init", "-q", cwd=root)
        expect("a plain directory inside the workspace's repository fails", root, "Gone: .lake/packages/Gone is not a git checkout of its own")
        subprocess.run(["rm", "-rf", os.path.join(root, ".git"), plain_dir], check=True)
        g("init", "-q", plain_dir)
        expect("a checkout with no commit fails (and has no origin or configuration)", root,
               "Gone: the checkout has no HEAD commit", "Gone: the checkout has no origin remote",
               *(["Gone: its configuration lakefile.toml cannot be read"] if tomllib else []))
        subprocess.run(["rm", "-rf", plain_dir], check=True)
        write()
        # 2. HEAD is the pin.
        write(rev=old)
        expect("a checkout at another revision fails, with the warning to save local work", root,
               f"is at {new}, lake-manifest.json pins {old} (save any local work first")
        write()
        expect("the checkout at the pin passes again", root)
        # 3. origin is the manifest's URL, exactly.
        write(u="https://github.com/t/other")
        expect("a checkout from another remote fails", root, "origin is configured as https://github.com/t/dep, lake-manifest.json's url is https://github.com/t/other")
        g("remote", "set-url", "origin", url + " ")
        write()
        expect("an origin with a trailing space fails", root, f"origin is configured as {url} ,")
        g("remote", "set-url", "origin", url)
        # 4. Clean, ignoring .lake/build only.
        put(pkg, {"A.lean": "def a := 3\n"})
        expect("an uncommitted edit fails", root, "(first: ' M A.lean')")
        g("add", "A.lean")
        expect("a staged edit fails", root, "(first: 'M  A.lean')")
        g("reset", "-q", "--hard", new)
        put(pkg, {".lake/build/A.olean": "x", "x.tmp": "ignored"})
        expect("build output under .lake/build, and an ignored file, pass", root)
        os.environ["GIT_LITERAL_PATHSPECS"] = "1"
        try:
            expect("build output passes under an inherited GIT_LITERAL_PATHSPECS", root)
        finally:
            del os.environ["GIT_LITERAL_PATHSPECS"]
        put(pkg, {".lake/other/B.lean": "x"})
        expect("an untracked file elsewhere under .lake fails", root, "(first: '?? .lake/other/B.lean')")
        subprocess.run(["rm", "-rf", os.path.join(pkg, ".lake", "other"), os.path.join(pkg, "x.tmp")], check=True)
        put(pkg, {"B.lean": "def b := 1\n"})
        expect("an untracked file fails", root, "(first: '?? B.lean')")
        os.remove(os.path.join(pkg, "B.lean"))
        # Problems are reported together.
        write(rev=old)
        put(pkg, {"A.lean": "def a := 4\n"})
        expect("a wrong revision and an edit are both reported", root, "lake-manifest.json pins", "has local changes")
        g("checkout", "-q", "--", "A.lean")
        write()
        # 5. The package's requirements are locked.
        if tomllib is None:
            print("SKIP dep-pins selftest: requirement checks (Python 3.11 tomllib)")
        else:
            req = '[[require]]\nname = "Other"\ngit = "https://github.com/t/other"\nrev = "main"\n'
            reqd = commit({"lakefile.toml": 'name = "Dep"\n' + req}, "requires Other")
            write(rev=reqd)
            expect("a requirement the manifest does not lock fails", root, "Dep: it requires 'Other', which lake-manifest.json does not lock")
            other = os.path.join(root, ".lake", "packages", "Other")
            g("clone", "-q", pkg, other)
            g("remote", "set-url", "origin", "https://github.com/t/other", cwd=other)
            g("checkout", "-q", old, cwd=other)
            write(rev=reqd, extra=[{"name": "Other", "rev": old, "url": "https://github.com/t/other", "type": "git", "inherited": True}])
            got, notes = check(root)
            report("a requirement the manifest locks passes", got == [] and notes == [], (got, notes))
            subprocess.run(["rm", "-rf", other], check=True)
            # The configuration the manifest selects.
            g("checkout", "-q", "-f", reqd)
            commit({"pkg.toml": 'name = "Dep"\n' + req, "lakefile.toml": 'name = "Dep"\n'}, "pkg.toml requires Other")
            write(rev=g("rev-parse", "HEAD"), configFile="pkg.toml")
            expect("the manifest's configFile is the one read", root, "it requires 'Other'")
            lean = commit({"lakefile.lean": "-- Lean\n", "lakefile.toml": 'name = "Dep"\n' + req}, "a lakefile.lean too")
            write(rev=lean, configFile="lakefile.toml")
            expect("an explicit lakefile.toml is read even beside a lakefile.lean", root, "it requires 'Other'")
            write(rev=lean)
            got, notes = check(root)
            report("an extensionless configFile selects the lakefile.lean, and notes the skip",
                   got == [] and len(notes) == 1 and "is Lean" in notes[0], (got, notes))
            sub = commit({"lean/lakefile.toml": 'name = "Dep"\n' + req}, "a subDir")
            write(rev=sub, subDir="lean")
            expect("the configuration under the manifest's subDir is read", root, "it requires 'Other'")
            for bad, want in (("name = [", "cannot be read"), ("require = 42\n", "gives require as something other than tables"),
                              ('require = ["Other"]\n', "gives require as something other than tables")):
                bc = commit({"lean/lakefile.toml": bad}, "a bad config")
                write(rev=bc, subDir="lean")
                expect(f"a configuration {bad!r} fails", root, want)
            g("checkout", "-q", "-f", new)
            write()
        # The exit statuses, of the script run as its callers run it.
        def status(*argv):
            return subprocess.run([sys.executable, "-I", os.path.abspath(__file__), *argv], capture_output=True).returncode
        statuses = [status("--root", root)]
        write(rev=old)
        statuses.append(status("--root", root))
        statuses.append(status("--bogus"))
        with open(os.path.join(root, "lake-manifest.json"), "w") as fh:
            json.dump({"packagesDir": 42, "packages": []}, fh)
        statuses.append(status("--root", root))
        with open(os.path.join(root, "lake-manifest.json"), "w") as fh:
            fh.write("{")
        statuses.append(status("--root", root))
        report("exit 0 when clean, 1 on a problem, 2 on a usage error, a bad packagesDir or an unreadable manifest",
               statuses == [0, 1, 2, 2, 2], statuses)
    if fails:
        return 1
    print("dep-pins selftest: clean")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
