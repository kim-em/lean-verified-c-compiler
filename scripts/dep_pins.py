#!/usr/bin/env python3
"""dep_pins.py: check that the dependency checkouts are the pinned ones.

Usage: python3 -I scripts/dep_pins.py [--root DIR]
       python3 -I scripts/dep_pins.py --selftest

For every package of lake-manifest.json, the checkout under the
manifest's packagesDir (.lake/packages/NAME) must exist, be a git
checkout whose HEAD is the manifest's `rev`, and have no change to a
tracked file and no untracked file that its .gitignore does not cover.
Each `[[require]]` of lakefile.toml that gives a `rev` must also be the
manifest's `inputRev` for that package, so an edited pin with no
`lake update` is caught.

Run it after `lake build`: Lake moves a checkout to the manifest's
revision when it loads the workspace, so before the first build a
worktree whose .lake was copied from another tree can still hold the
other tree's revisions. A mismatch after a build means the build used
sources other than the pinned ones.

It runs no Lake command, reads no build output and writes nothing (git
reads only). Exit status: 0 when every check passes, 1 when one fails,
2 when the manifest or lakefile cannot be read.
"""
import json
import os
import subprocess
import sys
import tempfile
import tomllib


def git(path, *args):
    """Run git in PATH. Returns (status, stdout)."""
    r = subprocess.run(["git", "-C", path, *args], capture_output=True, text=True)
    return r.returncode, r.stdout.strip()


def strip_name(n):
    # Lake writes names that are not plain identifiers in French quotes.
    return n.strip("«»")


class Unreadable(Exception):
    pass


def load(root):
    try:
        with open(os.path.join(root, "lake-manifest.json"), encoding="utf-8") as f:
            manifest = json.load(f)
        pkgs = manifest["packages"]
        pkgs_dir = manifest.get("packagesDir") or ".lake/packages"
    except (OSError, ValueError, KeyError, TypeError) as e:
        raise Unreadable(f"cannot read lake-manifest.json: {e}")
    try:
        with open(os.path.join(root, "lakefile.toml"), "rb") as f:
            requires = tomllib.load(f).get("require", [])
    except (OSError, tomllib.TOMLDecodeError) as e:
        raise Unreadable(f"cannot read lakefile.toml: {e}")
    return pkgs, pkgs_dir, requires


def check(root):
    """The list of problems (empty when every check passes)."""
    pkgs, pkgs_dir, requires = load(root)
    problems = []
    by_name = {}
    for p in pkgs:
        try:
            name, rev = strip_name(p["name"]), p["rev"]
        except (KeyError, TypeError, AttributeError):
            raise Unreadable(f"a package of lake-manifest.json has no name or rev: {p!r}")
        by_name[name] = p
        d = os.path.join(root, pkgs_dir, name)
        if not os.path.isdir(d):
            problems.append(f"{name}: {os.path.join(pkgs_dir, name)} is absent (run lake build)")
            continue
        # The checkout's own top level, so that a directory that is not a
        # git checkout is not taken for part of the enclosing repository.
        rc, top = git(d, "rev-parse", "--show-toplevel")
        if rc != 0 or os.path.realpath(top) != os.path.realpath(d):
            problems.append(f"{name}: {os.path.join(pkgs_dir, name)} is not a git checkout")
            continue
        rc, head = git(d, "rev-parse", "--verify", "HEAD^{commit}")
        if rc != 0:
            problems.append(f"{name}: the checkout has no HEAD commit")
            continue
        if head != rev:
            problems.append(f"{name}: the checkout is at {head}, lake-manifest.json pins {rev}")
        rc, status = git(d, "status", "--porcelain")
        if rc != 0:
            problems.append(f"{name}: git status failed in the checkout")
        elif status:
            first = status.splitlines()[0]
            problems.append(f"{name}: the checkout has local changes ({len(status.splitlines())}, first: {first!r})")
    for req in requires:
        name, rev = req.get("name"), req.get("rev")
        if name is None or rev is None:
            continue
        p = by_name.get(name)
        if p is None:
            problems.append(f"{name}: lakefile.toml requires it, but lake-manifest.json has no such package (run lake update {name})")
        elif p.get("inputRev") != rev:
            problems.append(f"{name}: lakefile.toml pins {rev}, lake-manifest.json was resolved from {p.get('inputRev')} (run lake update {name})")
    return problems


def main(argv):
    root = "."
    args = list(argv)
    if args == ["--selftest"]:
        return selftest()
    if len(args) == 2 and args[0] == "--root":
        root = args[1]
    elif args:
        print("usage: dep_pins.py [--root DIR] | dep_pins.py --selftest", file=sys.stderr)
        return 2
    try:
        problems = check(root)
    except Unreadable as e:
        print(f"dep-pins: {e}", file=sys.stderr)
        return 2
    for p in problems:
        print(f"FAIL dep-pins: {p}")
    if problems:
        return 1
    print("dep-pins: every dependency checkout is at its pinned revision")
    return 0


def selftest():
    """Each check, on a scratch root with one git package."""
    fails = 0

    def expect(desc, root, want):
        nonlocal fails
        try:
            got = check(root)
        except Unreadable as e:
            got = [f"unreadable: {e}"]
        ok = (not got) if want is None else any(want in g for g in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: {desc}" + ("" if ok else f" (got {got})"))
        fails += not ok

    with tempfile.TemporaryDirectory() as root:
        pkg = os.path.join(root, ".lake", "packages", "Dep")
        os.makedirs(pkg)
        env = {**os.environ, "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@t", "GIT_COMMITTER_NAME": "t",
               "GIT_COMMITTER_EMAIL": "t@t", "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}

        def g(*a):
            subprocess.run(["git", "-C", pkg, *a], check=True, capture_output=True, env=env)

        g("init", "-q")
        with open(os.path.join(pkg, ".gitignore"), "w") as f:
            f.write("/.lake\n")
        with open(os.path.join(pkg, "A.lean"), "w") as f:
            f.write("def a := 1\n")
        g("add", "-A")
        g("commit", "-qm", "one")
        old = git(pkg, "rev-parse", "HEAD")[1]
        with open(os.path.join(pkg, "A.lean"), "w") as f:
            f.write("def a := 2\n")
        g("commit", "-qam", "two")
        new = git(pkg, "rev-parse", "HEAD")[1]

        def write(rev, input_rev=None, lake_rev=None, name="Dep"):
            with open(os.path.join(root, "lake-manifest.json"), "w") as f:
                json.dump({"version": "1.3.0", "packagesDir": ".lake/packages",
                           "packages": [{"name": f"«{name}»" if name != "Dep" else name, "rev": rev,
                                         "inputRev": input_rev or rev, "type": "git"}]}, f)
            with open(os.path.join(root, "lakefile.toml"), "w") as f:
                f.write(f'name = "t"\n\n[[require]]\nname = "Dep"\ngit = "x"\nrev = "{lake_rev or rev}"\n')

        write(new)
        expect("the pinned checkout passes", root, None)
        write(old)
        expect("a checkout at another revision than the manifest's fails", root, f"is at {new}, lake-manifest.json pins {old}")
        write(new, lake_rev=old, input_rev=new)
        expect("a lakefile pin the manifest was not resolved from fails", root, f"lakefile.toml pins {old}")
        write(new)
        os.makedirs(os.path.join(pkg, ".lake", "build"))
        with open(os.path.join(pkg, ".lake", "build", "x.olean"), "w") as f:
            f.write("x")
        expect("ignored build outputs in the checkout pass", root, None)
        with open(os.path.join(pkg, "A.lean"), "w") as f:
            f.write("def a := 3\n")
        expect("a modified tracked file in the checkout fails", root, "has local changes")
        g("checkout", "-q", "--", "A.lean")
        with open(os.path.join(pkg, "B.lean"), "w") as f:
            f.write("def b := 1\n")
        expect("an untracked source in the checkout fails", root, "has local changes")
        os.remove(os.path.join(pkg, "B.lean"))
        write(new, name="Other")
        expect("a manifest package with no checkout fails", root, "Other: .lake/packages/Other is absent")
        os.makedirs(os.path.join(root, ".lake", "packages", "Other"))
        subprocess.run(["git", "-C", root, "init", "-q"], check=True, capture_output=True, env=env)
        expect("a package directory that is not its own git checkout fails", root, "Other: .lake/packages/Other is not a git checkout")
        write(new)
        expect("the pinned checkout still passes", root, None)
        with open(os.path.join(root, "lake-manifest.json"), "w") as f:
            f.write("{")
        expect("an unreadable manifest is reported", root, "unreadable: cannot read lake-manifest.json")
    if fails:
        return 1
    print("dep-pins selftest: clean")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
