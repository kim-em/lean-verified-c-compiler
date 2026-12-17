#!/usr/bin/env python3
"""dep_pins.py: check that the dependency checkouts are the pinned ones.

Threat model: accidental staleness only, meaning a checkout left at an old
revision, an uncommitted edit, or a wrong remote. Nobody is crafting a
hostile .lake/packages or git config.

Usage: python3 -I scripts/dep_pins.py [--root DIR]
       python3 -I scripts/dep_pins.py --selftest

Run it after `lake build` (Lake moves each checkout to its pin when it
loads the workspace). For each package of DIR/lake-manifest.json (DIR
defaults to .), in the manifest's packagesDir (default .lake/packages):
1. the package directory exists;
2. `git rev-parse HEAD` there is the manifest's rev;
3. origin's URL is the manifest's url;
4. `git status --porcelain` is empty, ignoring .lake/build;
5. each requirement of the package's own lakefile.toml is a package of
   the manifest (read with tomllib, Python 3.11; on an older Python, or
   for a lakefile.lean, this check is skipped with a note).

It reports one line per problem. It does not decide whether a build used
stale outputs: only a clean build settles that (README).

Exit status: 0 when every check passes, 1 when one fails, 2 for a usage
error or a lake-manifest.json that cannot be read.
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


def git(path, *args):
    """(status, stripped stdout) of git in PATH. Inherited variables that
    pick a repository (from a git hook, say) are dropped, so that git reads
    the checkout in PATH."""
    env = {k: v for k, v in os.environ.items()
           if k not in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY", "GIT_COMMON_DIR")}
    r = subprocess.run(["git", "-C", path, *args], capture_output=True, text=True, env=env)
    return r.returncode, r.stdout.strip()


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
    except (OSError, ValueError, KeyError, TypeError) as e:
        raise Unreadable(f"cannot read lake-manifest.json: {e}")
    return pkgs, m.get("packagesDir") or ".lake/packages"


def requirements(d):
    """The names the checkout D's lakefile.toml requires, or None (with a
    reason) when they cannot be read."""
    path = os.path.join(d, "lakefile.toml")
    if os.path.exists(os.path.join(d, "lakefile.lean")):
        return None, "it has a lakefile.lean"
    if tomllib is None:
        return None, "reading lakefile.toml needs Python 3.11"
    try:
        with open(path, "rb") as f:
            conf = tomllib.load(f)
    except (OSError, ValueError) as e:
        return None, f"its lakefile.toml cannot be read ({e})"
    reqs = conf.get("require", [])
    return [r.get("name") for r in reqs if isinstance(r, dict)], None


def check(root):
    """(problems, notes) for the workspace ROOT."""
    pkgs, pkgs_dir = load(root)
    known = {plain(p["name"]) for p in pkgs}
    problems, notes = [], []
    for p in pkgs:
        name = plain(p["name"])
        rel = os.path.join(pkgs_dir, name)
        d = os.path.join(root, rel)
        if not os.path.isdir(d):
            problems.append(f"{name}: {rel} does not exist (run lake build)")
            continue
        rc, top = git(d, "rev-parse", "--show-toplevel")
        if rc != 0 or os.path.realpath(top) != os.path.realpath(d):
            problems.append(f"{name}: {rel} is not a git checkout (remove it and run lake build)")
            continue
        rc, head = git(d, "rev-parse", "HEAD")
        if head != p.get("rev"):
            problems.append(f"{name}: the checkout is at {head or 'no commit'}, lake-manifest.json pins {p.get('rev')} (run lake build)")
        rc, url = git(d, "remote", "get-url", "origin")
        if rc != 0 or url != p.get("url"):
            problems.append(f"{name}: the checkout's origin is {url or 'missing'}, lake-manifest.json's url is {p.get('url')}")
        rc, status = git(d, "status", "--porcelain", "--untracked-files=all", "--", ".", ":(exclude).lake/build")
        if rc != 0 or status:
            first = status.splitlines()[0] if status else "git status failed"
            problems.append(f"{name}: the checkout has local changes or untracked files (first: {first!r}); "
                            "save any work, then remove the directory and run lake build")
        reqs, why = requirements(d)
        if reqs is None:
            notes.append(f"{name}: its requirements were not checked: {why}")
        else:
            for r in reqs:
                if not isinstance(r, str) or plain(r) not in known:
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
    print("dep-pins: every dependency checkout is at its pinned revision, clean, from its manifest URL")
    return 0


def selftest():
    """One passing and one failing case for each check, and the exit
    statuses, on a scratch workspace with one package."""
    fails = 0
    env = {**{k: v for k, v in os.environ.items() if not k.startswith("GIT_")},
           "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@t", "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@t",
           "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}

    def expect(desc, root, want):
        """WANT: a substring of the one problem reported, or None for none."""
        nonlocal fails
        try:
            got, _ = check(root)
        except Unreadable as e:
            got = [f"unreadable: {e}"]
        ok = got == [] if want is None else (len(got) == 1 and want in got[0])
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: {desc}" + ("" if ok else f" (got {got})"))
        fails += not ok

    with tempfile.TemporaryDirectory() as root:
        pkg = os.path.join(root, ".lake", "packages", "Dep")
        os.makedirs(pkg)

        def g(*a):
            r = subprocess.run(["git", "-C", pkg, *a], capture_output=True, text=True, env=env)
            if r.returncode != 0:
                raise RuntimeError(f"fixture command git {' '.join(a)} failed: {r.stderr.strip()}")
            return r.stdout.strip()

        def commit(files, msg):
            for f, text in files.items():
                with open(os.path.join(pkg, f), "w") as fh:
                    fh.write(text)
            g("add", "-A")
            g("commit", "-qm", msg)
            return g("rev-parse", "HEAD")

        url = "https://github.com/t/dep"
        g("init", "-q")
        g("remote", "add", "origin", url)
        old = commit({".gitignore": "*.tmp\n",  # not .lake: the check itself ignores .lake/build
                       "A.lean": "def a := 1\n", "lakefile.toml": 'name = "Dep"\n'}, "one")
        new = commit({"A.lean": "def a := 2\n"}, "two")

        def write(rev=new, u=url, extra=()):
            with open(os.path.join(root, "lake-manifest.json"), "w") as f:
                json.dump({"version": "1.1.0", "packagesDir": ".lake/packages",
                           "packages": [{"name": "Dep", "rev": rev, "url": u, "type": "git", "inherited": False}, *extra]}, f)

        write()
        expect("the pinned, clean checkout passes", root, None)
        # 1. The package directory exists.
        write(extra=[{"name": "Gone", "rev": new, "url": url, "type": "git", "inherited": True}])
        expect("a manifest package with no directory fails", root, "Gone: .lake/packages/Gone does not exist")
        write()
        # 2. HEAD is the pin.
        write(rev=old)
        expect("a checkout at another revision fails", root, f"is at {new}, lake-manifest.json pins {old}")
        write()
        expect("the checkout at the pin passes again", root, None)
        # 3. origin is the manifest's URL.
        write(u="https://github.com/t/other")
        expect("a checkout from another remote fails", root, "origin is https://github.com/t/dep, lake-manifest.json's url is https://github.com/t/other")
        write()
        # 4. Clean, ignoring .lake/build.
        with open(os.path.join(pkg, "A.lean"), "w") as fh:
            fh.write("def a := 3\n")
        expect("an uncommitted edit fails", root, "has local changes or untracked files (first: 'M A.lean')")
        g("checkout", "-q", "--", "A.lean")
        os.makedirs(os.path.join(pkg, ".lake", "build"))
        with open(os.path.join(pkg, ".lake", "build", "A.olean"), "w") as fh:
            fh.write("x")
        expect("build output under .lake/build passes", root, None)
        with open(os.path.join(pkg, "B.lean"), "w") as fh:
            fh.write("def b := 1\n")
        expect("an untracked file fails", root, "(first: '?? B.lean')")
        os.remove(os.path.join(pkg, "B.lean"))
        # 5. The package's requirements are locked.
        req = '[[require]]\nname = "Other"\ngit = "https://github.com/t/other"\nrev = "main"\n'
        reqd = commit({"lakefile.toml": 'name = "Dep"\n' + req}, "requires Other")
        write(rev=reqd)
        if tomllib is None:
            print("SKIP dep-pins selftest: requirement checks (Python 3.11 tomllib)")
        else:
            expect("a requirement the manifest does not lock fails", root, "it requires 'Other', which lake-manifest.json does not lock")
            write(rev=reqd, extra=[{"name": "Other", "rev": new, "url": url, "type": "git", "inherited": True}])
            os.makedirs(os.path.join(root, ".lake", "packages", "Other"))
            got, _ = check(root)
            ok = not any("does not lock" in x for x in got)
            print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: a requirement the manifest locks passes" + ("" if ok else f" (got {got})"))
            fails += not ok
            os.rmdir(os.path.join(root, ".lake", "packages", "Other"))
        write()
        g("checkout", "-q", new)
        # The exit statuses.
        with open(os.devnull, "w") as dn:
            so, sys.stdout = sys.stdout, dn
            se, sys.stderr = sys.stderr, dn
            try:
                statuses = [main(["--root", root])]
                write(rev=old)
                statuses.append(main(["--root", root]))
                statuses.append(main(["--bogus"]))
                with open(os.path.join(root, "lake-manifest.json"), "w") as fh:
                    fh.write("{")
                statuses.append(main(["--root", root]))
            finally:
                sys.stdout, sys.stderr = so, se
        ok = statuses == [0, 1, 2, 2]
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: exit 0 when clean, 1 on a problem, 2 on a usage error or an unreadable manifest"
              + ("" if ok else f" (got {statuses})"))
        fails += not ok
    if fails:
        return 1
    print("dep-pins selftest: clean")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
