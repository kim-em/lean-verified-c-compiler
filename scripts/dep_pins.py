#!/usr/bin/env python3
"""dep_pins.py: check that the dependency checkouts are the pinned ones.

Usage: python3 -I scripts/dep_pins.py [--root DIR]
       python3 -I scripts/dep_pins.py --selftest

The checks, against lake-manifest.json and lakefile.toml:
- Source. Every package of the manifest is a git package from
  https://github.com/ (PLAN.md: dependencies come from their public
  GitHub repositories, never through local paths). Every `[[require]]`
  of lakefile.toml is a `git` requirement whose URL is the manifest's
  `url` for that package. A `.lake/package-overrides.json` fails,
  because Lake would build the overriding directories.
- Pin. Each `[[require]]` rev is the manifest's `inputRev`, so an
  edited pin with no `lake update` is caught. When the rev is a full
  commit SHA, the manifest's `rev` must be that SHA too.
- Checkout. The checkout under the manifest's packagesDir
  (.lake/packages/NAME) exists and is its own git repository. Its HEAD
  is the manifest's `rev`. No tracked file differs from that commit,
  and no index entry is marked assume-unchanged or skip-worktree, since
  git status would not look at it. No untracked file is left that the
  checkout's own .gitignore files do not cover: local excludes
  (.git/info/exclude, core.excludesFile) do not count.

Run it after `lake build`. Lake moves a checkout to the manifest's
revision when it loads the workspace, so before the first build a
worktree whose .lake was copied from another tree can still hold the
other tree's revisions. A mismatch after a build means the build used
sources other than the pinned ones.

It runs no Lake command, reads no build output and writes nothing. Git
runs read-only: the caller's GIT_* variables are dropped, optional
locks are off (status does not refresh the index), lazy fetching of a
partial clone is off (a missing object is reported, not fetched), and
replacement refs are ignored. It needs Python 3.9 or later. lakefile.toml
is read with tomllib where it exists (3.11). Otherwise a small reader
takes only plain `key = "string"` lines inside plain `[[require]]`
headers, and refuses any other form that could hold a requirement.
Exit status: 0 when every check passes, 1 when one fails, 2 when the
manifest or lakefile cannot be read.
"""
import json
import os
import re
import subprocess
import sys
import tempfile

try:
    import tomllib
except ImportError:  # Python < 3.11
    tomllib = None


def git(path, *args):
    """Run git in PATH, read-only. Returns (status, stdout)."""
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update({"GIT_OPTIONAL_LOCKS": "0", "GIT_NO_LAZY_FETCH": "1", "GIT_NO_REPLACE_OBJECTS": "1"})
    r = subprocess.run(["git", "-C", path, *args], capture_output=True, text=True, env=env)
    return r.returncode, r.stdout.strip()


def strip_name(n):
    # Lake writes names that are not plain identifiers in French quotes.
    return n.strip("«»")


def norm_url(u):
    u = u.rstrip("/")
    return u[:-4] if u.endswith(".git") else u


SHA = re.compile(r"[0-9a-f]{40}")


class Unreadable(Exception):
    pass


def requires_of(text, use_tomllib=True):
    """The `[[require]]` tables of a lakefile.toml, as dicts of their
    string values. With tomllib, the whole file is parsed. Without it,
    a line is read only if it is a plain `[[require]]` header or, inside
    one, a plain `key = "string"` (a basic string without escapes).
    Any other header or top-level key that mentions `require`, and any
    other line inside a requirement, is refused, so that no pin is
    silently missed."""
    if tomllib is not None and use_tomllib:
        reqs = tomllib.loads(text).get("require", [])
        if not isinstance(reqs, list) or not all(isinstance(r, dict) for r in reqs):
            raise ValueError("require is not an array of tables")
        return reqs
    reqs, cur = [], None
    for n, line in enumerate(text.splitlines(), 1):
        t = line.strip()
        if not t or t.startswith("#"):
            continue
        if t.startswith("["):
            if re.fullmatch(r"\[\[require\]\](\s*#.*)?", t):
                cur = {}
                reqs.append(cur)
            elif "require" in t:
                raise ValueError(f"line {n}: a require header this reader cannot read (needs Python 3.11 tomllib): {t}")
            else:
                cur = None
            continue
        if cur is None:
            if "require" in t.split("=", 1)[0]:
                raise ValueError(f"line {n}: a require key this reader cannot read (needs Python 3.11 tomllib): {t}")
            continue
        m = re.fullmatch(r'([A-Za-z0-9_-]+)\s*=\s*"([^"\\]*)"\s*(#.*)?', t)
        if not m:
            raise ValueError(f"line {n}: a requirement line this reader cannot read (needs Python 3.11 tomllib): {t}")
        cur[m.group(1)] = m.group(2)
    return reqs


def load(root):
    try:
        with open(os.path.join(root, "lake-manifest.json"), encoding="utf-8") as f:
            manifest = json.load(f)
        if not isinstance(manifest, dict):
            raise ValueError("not a JSON object")
        pkgs = manifest["packages"]
        pkgs_dir = manifest.get("packagesDir") or ".lake/packages"
        if not isinstance(pkgs, list) or not isinstance(pkgs_dir, str):
            raise ValueError("packages is not a list, or packagesDir is not a string")
        for p in pkgs:
            if not isinstance(p, dict) or not all(isinstance(p.get(k), str) for k in ("name", "rev")):
                raise ValueError(f"a package has no string name and rev: {p!r}")
    except (OSError, ValueError, KeyError) as e:
        raise Unreadable(f"cannot read lake-manifest.json: {e}")
    try:
        with open(os.path.join(root, "lakefile.toml"), "rb") as f:
            requires = requires_of(f.read().decode("utf-8"))
    except (OSError, ValueError) as e:  # TOMLDecodeError and UnicodeDecodeError are ValueErrors
        raise Unreadable(f"cannot read lakefile.toml: {e}")
    return pkgs, pkgs_dir, requires


def check_checkout(name, d, rev):
    """The problems of the checkout D of package NAME, pinned at REV."""
    # The checkout's own top level, so that a directory that is not a
    # git checkout is not taken for part of the enclosing repository.
    rc, top = git(d, "rev-parse", "--show-toplevel")
    if rc != 0 or os.path.realpath(top) != os.path.realpath(d):
        return [f"{name}: the package directory is not a git checkout"]
    rc, head = git(d, "rev-parse", "--verify", "HEAD^{commit}")
    if rc != 0:
        return [f"{name}: the checkout has no HEAD commit"]
    problems = []
    if head != rev:
        problems.append(f"{name}: the checkout is at {head}, lake-manifest.json pins {rev}")
    rc, status = git(d, "status", "--porcelain", "--untracked-files=no", "--ignore-submodules=none")
    if rc != 0:
        problems.append(f"{name}: git status failed in the checkout (a missing object?)")
    elif status:
        first = status.splitlines()[0]
        problems.append(f"{name}: the checkout has local changes ({len(status.splitlines())}, first: {first!r})")
    # Untracked files, filtered by the checkout's .gitignore files only.
    rc, others = git(d, "ls-files", "--others", "--exclude-per-directory=.gitignore")
    if rc != 0:
        problems.append(f"{name}: git ls-files --others failed in the checkout")
    elif others:
        problems.append(f"{name}: the checkout has untracked files ({len(others.splitlines())}, first: {others.splitlines()[0]!r})")
    # git status does not compare files marked assume-unchanged (a
    # lower-case tag in `ls-files -v`) or skip-worktree (`S`).
    rc, listing = git(d, "ls-files", "-v")
    if rc != 0:
        problems.append(f"{name}: git ls-files failed in the checkout")
    else:
        hidden = [l[2:] for l in listing.splitlines() if l[:1].islower() or l[:1] == "S"]
        if hidden:
            problems.append(f"{name}: the checkout's index hides {len(hidden)} file(s) from git status "
                            f"(assume-unchanged or skip-worktree, first: {hidden[0]!r})")
    return problems


def check(root):
    """The list of problems (empty when every check passes)."""
    pkgs, pkgs_dir, requires = load(root)
    problems = []
    by_name = {}
    if os.path.lexists(os.path.join(root, ".lake", "package-overrides.json")):
        problems.append(".lake/package-overrides.json exists: Lake builds the overriding directories, not the pinned checkouts")
    for p in pkgs:
        name, rev = strip_name(p["name"]), p["rev"]
        by_name[name] = p
        url = p.get("url")
        if p.get("type") != "git" or not isinstance(url, str) or not url.startswith("https://github.com/"):
            problems.append(f"{name}: lake-manifest.json takes it from {p.get('type')} {url!r}, not a public GitHub repository")
        d = os.path.join(root, pkgs_dir, name)
        if not os.path.isdir(d):
            problems.append(f"{name}: {os.path.join(pkgs_dir, name)} is absent (run lake build)")
            continue
        problems += check_checkout(name, d, rev)
    for req in requires:
        name = req.get("name")
        if not isinstance(name, str):
            problems.append(f"lakefile.toml has a requirement with no name: {req!r}")
            continue
        p = by_name.get(name)
        if p is None:
            problems.append(f"{name}: lakefile.toml requires it, but lake-manifest.json has no such package (run lake update {name})")
            continue
        url, rev = req.get("git"), req.get("rev")
        if not isinstance(url, str):
            problems.append(f"{name}: lakefile.toml does not require it from a git URL")
        elif norm_url(url) != norm_url(str(p.get("url"))):
            problems.append(f"{name}: lakefile.toml takes it from {url}, lake-manifest.json from {p.get('url')} (run lake update {name})")
        if not isinstance(rev, str):
            problems.append(f"{name}: lakefile.toml gives it no rev (PLAN.md: pinned by commit)")
        elif p.get("inputRev") != rev:
            problems.append(f"{name}: lakefile.toml pins {rev}, lake-manifest.json was resolved from {p.get('inputRev')} (run lake update {name})")
        elif SHA.fullmatch(rev) and p["rev"] != rev:
            problems.append(f"{name}: lakefile.toml pins the commit {rev}, lake-manifest.json locks {p['rev']} (run lake update {name})")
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

        gh = "https://github.com/t/dep"

        def write(rev, input_rev=None, lake_rev=None, name="Dep", url=gh, lake_url=gh):
            with open(os.path.join(root, "lake-manifest.json"), "w") as f:
                json.dump({"version": "1.3.0", "packagesDir": ".lake/packages",
                           "packages": [{"name": f"«{name}»" if name != "Dep" else name, "rev": rev, "url": url,
                                         "inputRev": input_rev or rev, "type": "git"}]}, f)
            with open(os.path.join(root, "lakefile.toml"), "w") as f:
                f.write(f'name = "t"\n\n[[require]]\nname = "Dep"\ngit = "{lake_url}"\nrev = "{lake_rev or rev}"\n')

        write(new)
        expect("the pinned checkout passes", root, None)
        write(old)
        expect("a checkout at another revision than the manifest's fails", root, f"is at {new}, lake-manifest.json pins {old}")
        write(new, lake_rev=old, input_rev=new)
        expect("a lakefile pin the manifest was not resolved from fails", root, f"lakefile.toml pins {old}")
        write(old, lake_rev=new, input_rev=new)
        expect("a commit pin the manifest locks to another commit fails", root, f"pins the commit {new}, lake-manifest.json locks {old}")
        write(new, lake_rev="v1", input_rev="v1")
        expect("a tag pin resolved to a commit passes", root, None)
        write(new, url="/var/tmp/dep", lake_url="/var/tmp/dep")
        expect("a dependency from a local path fails", root, "not a public GitHub repository")
        write(new, lake_url="https://github.com/t/other")
        expect("a lakefile URL the manifest was not resolved from fails", root, "lakefile.toml takes it from https://github.com/t/other")
        write(new, lake_url=gh + ".git")
        expect("a lakefile URL differing only by .git passes", root, None)
        write(new)
        os.environ["GIT_INDEX_FILE"] = os.path.join(root, "no-such-index")
        try:
            expect("an inherited GIT_INDEX_FILE is not used", root, None)
        finally:
            del os.environ["GIT_INDEX_FILE"]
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
        expect("an untracked source in the checkout fails", root, "has untracked files")
        g("config", "status.showUntrackedFiles", "no")
        expect("an untracked source fails under status.showUntrackedFiles=no", root, "has untracked files")
        g("config", "--unset", "status.showUntrackedFiles")
        with open(os.path.join(pkg, ".git", "info", "exclude"), "a") as f:
            f.write("B.lean\n")
        expect("an untracked source fails when only .git/info/exclude covers it", root, "has untracked files")
        with open(os.path.join(pkg, ".git", "info", "exclude"), "w") as f:
            f.write("")
        os.remove(os.path.join(pkg, "B.lean"))
        for flag in ("--assume-unchanged", "--skip-worktree"):
            g("update-index", flag, "A.lean")
            with open(os.path.join(pkg, "A.lean"), "w") as f:
                f.write("def a := 4\n")
            expect(f"an edit hidden by update-index {flag} fails", root, "index hides 1 file(s)")
            g("update-index", flag.replace("--", "--no-"), "A.lean")
            g("checkout", "-q", "--", "A.lean")
        index = os.path.join(pkg, ".git", "index")
        before = os.stat(index).st_mtime_ns
        os.utime(os.path.join(pkg, "A.lean"), (0, 0))
        expect("a touched but unchanged file passes", root, None)
        ok = os.stat(index).st_mtime_ns == before
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: the check does not rewrite the checkout's index")
        fails += not ok
        # A replacement ref that makes the pinned commit read as the old one,
        # with the old commit's files checked out: clean only to a git that
        # honours replacements.
        g("replace", new, old)
        g("checkout", "-q", "-f", "HEAD", "--", ".")
        expect("a checkout matching a replacement of the pinned commit fails", root, "has local changes")
        g("replace", "-d", new)
        g("checkout", "-q", "-f", "HEAD", "--", ".")
        expect("the pinned checkout passes once the replacement is gone", root, None)
        with open(os.path.join(root, ".lake", "package-overrides.json"), "w") as f:
            f.write('{"packages": []}')
        expect("a package-overrides.json fails", root, "package-overrides.json exists")
        os.remove(os.path.join(root, ".lake", "package-overrides.json"))
        with open(os.path.join(root, "lakefile.toml"), "wb") as f:
            f.write(b'name = "t\xff"\n')
        expect("a lakefile.toml that is not UTF-8 is reported", root, "unreadable: cannot read lakefile.toml")
        # The reader for Python < 3.11: the same pins as tomllib on this
        # repository's lakefile.toml, and a refusal of a form it cannot read.
        here = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lakefile.toml")
        with open(here, encoding="utf-8") as f:
            text = f.read()
        pins = lambda rs: [(r.get("name"), r.get("rev")) for r in rs]
        small = pins(requires_of(text, use_tomllib=False))
        ok = bool(small) and all(n and r for n, r in small) and (tomllib is None or small == pins(requires_of(text)))
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: the small lakefile reader finds the repository's pins" + ("" if ok else f" (got {small})"))
        fails += not ok
        for desc, text in [("a literal-string rev", '[[require]]\nname = "Dep"\nrev = \'abc\'\n'),
                           ("a quoted rev key", '[[require]]\nname = "Dep"\n\'rev\' = "abc"\n'),
                           ("a quoted require header", '[[ "require" ]]\nname = "Dep"\nrev = "abc"\n'),
                           ("an inline require array", 'require = [{name = "Dep", rev = "abc"}]\n')]:
            try:
                requires_of(text, use_tomllib=False)
                ok = False
            except ValueError:
                ok = True
            print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: the small lakefile reader refuses {desc}")
            fails += not ok
        write(new, name="Other")
        expect("a manifest package with no checkout fails", root, "Other: .lake/packages/Other is absent")
        os.makedirs(os.path.join(root, ".lake", "packages", "Other"))
        subprocess.run(["git", "-C", root, "init", "-q"], check=True, capture_output=True, env=env)
        expect("a package directory that is not its own git checkout fails", root, "Other: the package directory is not a git checkout")
        write(new)
        expect("the pinned checkout still passes", root, None)
        with open(os.path.join(root, "lake-manifest.json"), "w") as f:
            f.write("{")
        expect("an unreadable manifest is reported", root, "unreadable: cannot read lake-manifest.json")
        for desc, m in [("a null package list", {"packages": None}), ("a non-string packagesDir", {"packages": [], "packagesDir": 3}),
                        ("a package with no rev", {"packages": [{"name": "Dep"}]})]:
            with open(os.path.join(root, "lake-manifest.json"), "w") as f:
                json.dump(m, f)
            expect(f"a manifest with {desc} is reported", root, "unreadable: cannot read lake-manifest.json")
    if fails:
        return 1
    print("dep-pins selftest: clean")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
