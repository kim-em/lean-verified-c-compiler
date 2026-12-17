#!/usr/bin/env python3
"""dep_pins.py: check that the dependency checkouts are the pinned ones.

Usage: python3 -I scripts/dep_pins.py [--root DIR]
       python3 -I scripts/dep_pins.py --selftest

The checks, against lake-manifest.json and lakefile.toml:
- Source. Every package of the manifest is a git package from
  https://github.com/ (PLAN.md: dependencies come from their public
  GitHub repositories, never through local paths). Every `[[require]]`
  of lakefile.toml sets only `name`, `git` and `rev` (no `path`, which
  Lake would prefer, and no `subDir`), and its URL is the manifest's `url` for that package. The
  checkout's origin, after git's insteadOf rewrites, is that URL too.
  A manifest entry has no subDir, and its configFile stays inside the
  checkout (Lake's candidates for an extensionless name included). A
  `.lake/package-overrides.json`, a non-empty LAKE_PKG_URL_MAP or a
  lakefile.lean (which Lake prefers to lakefile.toml) fails, because
  Lake would build or fetch something else.
- Pin. Each `[[require]]` rev is the manifest's `inputRev`, so an
  edited pin with no `lake update` is caught. When the rev is a full
  commit SHA, the manifest's `rev` must be that SHA too.
- Checkout. The checkout under the packages directory (the manifest's
  packagesDir, else lakefile.toml's, else .lake/packages, as Lake
  chooses) exists and is its own git repository. Its HEAD
  is the manifest's `rev`. Every file of that commit's tree has its
  content in the checkout, compared by hash (git hash-object
  --no-filters: no stat cache, no index flags, no clean filters), and
  the index lists exactly the tree's files. The configuration file
  Lake loads is one of the tree's files. No untracked file is left that the
  checkout's own .gitignore files do not cover: local excludes
  (.git/info/exclude, core.excludesFile) do not count.

Run it after `lake build`. Lake moves a checkout to the manifest's
revision when it loads the workspace, so before the first build a
worktree whose .lake was copied from another tree can still hold the
other tree's revisions. A mismatch after a build means the build used
sources other than the pinned ones.

It runs no Lake command, reads no build output and writes nothing. Git
runs read-only: the caller's GIT_* variables are dropped (except the
GIT_CONFIG_* ones, which Lake's git would honour too), the filesystem
monitor and untracked cache are off, optional
locks are off (status does not refresh the index), lazy fetching of a
partial clone is off (GIT_NO_LAZY_FETCH, and an empty
GIT_ALLOW_PROTOCOL for a git before 2.45: a missing object is
reported, not fetched), and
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
import shlex
import subprocess
import sys
import tempfile

try:
    import tomllib
except ImportError:  # Python < 3.11
    tomllib = None


def git(path, *args, input=None, raw=False):
    """Run git in PATH, read-only. Returns (status, stdout); stdout is
    stripped text, or bytes when RAW."""
    # The caller's GIT_* variables are dropped, except those that carry
    # configuration (GIT_CONFIG_*), which Lake's own git runs would see too
    # (for example a url.*.insteadOf rewrite).
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_") or k.startswith("GIT_CONFIG")}
    # An empty GIT_ALLOW_PROTOCOL allows no transport, whatever the
    # configuration says, so a partial clone's lazy fetch fails on a git
    # older than 2.45 too (GIT_NO_LAZY_FETCH).
    env.update({"GIT_OPTIONAL_LOCKS": "0", "GIT_NO_LAZY_FETCH": "1", "GIT_NO_REPLACE_OBJECTS": "1",
                "GIT_ALLOW_PROTOCOL": ""})
    # No filesystem monitor (status would trust its change list, and could
    # start a daemon) and no untracked cache.
    r = subprocess.run(["git", "-c", "core.fsmonitor=false", "-c", "core.untrackedCache=false", "-C", path, *args],
                       capture_output=True, input=input, env=env)
    return r.returncode, (r.stdout if raw else r.stdout.decode("utf-8", "replace").strip())


def strip_name(n):
    # Lake writes names that are not plain identifiers in French quotes.
    return n.strip("«»")


def norm_url(u):
    u = u.rstrip("/")
    return u[:-4] if u.endswith(".git") else u


SHA = re.compile(r"[0-9a-fA-F]{40}")


def inside(base, rel):
    """Whether the relative path REL stays inside BASE."""
    if not isinstance(rel, str) or os.path.isabs(rel):
        return False
    b = os.path.realpath(base)
    return os.path.commonpath([b, os.path.realpath(os.path.join(base, rel))]) == b


class Unreadable(Exception):
    pass


def requires_of(text, use_tomllib=True):
    """The `[[require]]` tables of a lakefile.toml, as dicts of their
    string values, and its top-level `packagesDir` (or None). With
    tomllib, the whole file is parsed. Without it, the reader fails
    closed: a header must be a plain `[[require]]` or a bracketed bare
    key; a top-level line that sets a key must set a bare key that is not
    `require`; and inside a requirement every line must be a plain
    `key = "string"` (a basic string without escapes). Anything else
    is refused, so that no pin is silently missed."""
    if tomllib is not None and use_tomllib:
        data = tomllib.loads(text)
        reqs = data.get("require", [])
        if not isinstance(reqs, list) or not all(isinstance(r, dict) for r in reqs):
            raise ValueError("require is not an array of tables")
        pd = data.get("packagesDir")
        if pd is not None and not isinstance(pd, str):
            raise ValueError("packagesDir is not a string")
        return reqs, pd
    reqs, cur, top, pd = [], None, True, None
    cannot = "a line this reader cannot read (needs Python 3.11 tomllib)"
    for n, line in enumerate(text.splitlines(), 1):
        t = line.strip()
        if not t or t.startswith("#"):
            continue
        if '"""' in t or "'''" in t:
            # A multi-line string could hold lines that look like headers.
            raise ValueError(f"line {n}: {cannot}: {t}")
        if t.startswith("["):
            if re.fullmatch(r"\[\[require\]\](\s*#.*)?", t):
                cur, top = {}, False
                reqs.append(cur)
                continue
            if re.fullmatch(r"\[\[?[A-Za-z0-9_-]+(\.[A-Za-z0-9_-]+)*\]\]?(\s*#.*)?", t):
                if t.lstrip("[").split("]")[0].split(".")[0] == "require":
                    raise ValueError(f"line {n}: {cannot}: {t}")
                cur, top = None, False
                continue
            # Any other line starting with a bracket: a header this reader
            # cannot classify, or an array continuation; refuse both.
            raise ValueError(f"line {n}: {cannot}: {t}")
        # Every other line must be a whole `key = value` statement: a value
        # whose brackets or braces do not close on its line, or a line with
        # no `=`, could be the continuation of a multi-line value.
        bare = re.sub(r'"[^"\\]*"|\'[^\']*\'', '""', t).split("#", 1)[0]
        if "=" not in t or bare.count("[") != bare.count("]") or bare.count("{") != bare.count("}"):
            raise ValueError(f"line {n}: {cannot}: {t}")
        if top:
            m = re.match(r"([A-Za-z0-9_-]+)\s*=", t)
            if not m:
                raise ValueError(f"line {n}: {cannot}: {t}")
            if m and m.group(1) == "require":
                raise ValueError(f"line {n}: {cannot}: {t}")
            if m and m.group(1) == "packagesDir":
                v = re.fullmatch(r'packagesDir\s*=\s*"([^"\\]*)"\s*(#.*)?', t)
                if not v:
                    raise ValueError(f"line {n}: {cannot}: {t}")
                pd = v.group(1)
            continue
        if cur is None:
            continue
        m = re.fullmatch(r'([A-Za-z0-9_-]+)\s*=\s*"([^"\\]*)"\s*(#.*)?', t)
        if not m:
            raise ValueError(f"line {n}: a requirement line this reader cannot read (needs Python 3.11 tomllib): {t}")
        cur[m.group(1)] = m.group(2)
    return reqs, pd


def load(root):
    try:
        with open(os.path.join(root, "lake-manifest.json"), encoding="utf-8") as f:
            manifest = json.load(f)
        if not isinstance(manifest, dict):
            raise ValueError("not a JSON object")
        pkgs = manifest["packages"]
        pkgs_dir = manifest.get("packagesDir")
        if not isinstance(pkgs, list) or not (pkgs_dir is None or isinstance(pkgs_dir, str)):
            raise ValueError("packages is not a list, or packagesDir is not a string")
        for p in pkgs:
            if not isinstance(p, dict) or not isinstance(p.get("name"), str):
                raise ValueError(f"a package has no string name: {p!r}")
    except (OSError, ValueError, KeyError) as e:
        raise Unreadable(f"cannot read lake-manifest.json: {e}")
    try:
        with open(os.path.join(root, "lakefile.toml"), "rb") as f:
            requires, lake_pkgs_dir = requires_of(f.read().decode("utf-8"))
    except (OSError, ValueError) as e:  # TOMLDecodeError and UnicodeDecodeError are ValueErrors
        raise Unreadable(f"cannot read lakefile.toml: {e}")
    # Lake's order: the manifest's packagesDir when present, else the
    # lakefile's, else .lake/packages. An empty one is refused rather than
    # replaced by another directory.
    chosen = pkgs_dir if pkgs_dir is not None else lake_pkgs_dir if lake_pkgs_dir is not None else ".lake/packages"
    if chosen == "":
        raise Unreadable("the packages directory (packagesDir) is empty")
    return pkgs, chosen, requires


def tree_entries(d):
    """HEAD's tree in checkout D, as {path: (mode, oid)}, or None."""
    rc, out = git(d, "ls-tree", "-r", "-z", "--full-tree", "HEAD", raw=True)
    if rc != 0:
        return None
    entries = {}
    for rec in out.split(b"\0"):
        if rec:
            meta, path = rec.split(b"\t", 1)
            mode, _, oid = meta.decode().split(" ")
            entries[path] = (mode, oid)
    return entries


def compare_tree(name, d):
    """The problems of comparing checkout D's files with HEAD's tree, by
    content (git hash-object --no-filters: no stat cache, no index flags,
    no clean filters), and its index's paths with the tree's."""
    entries = tree_entries(d)
    if entries is None:
        return [f"{name}: git ls-tree HEAD failed in the checkout (a missing object?)"]
    problems, changed = [], []
    blobs = []
    for path, (mode, oid) in sorted(entries.items()):
        f = os.path.join(d.encode(), path)
        if mode == "160000":
            problems.append(f"{name}: the checkout has a submodule, {path.decode(errors='replace')!r}")
        elif mode == "120000":
            # What a link resolves to is not pinned by its text; none of
            # this repository's dependencies has one, so refuse them.
            problems.append(f"{name}: the checkout has a tracked symlink, {path.decode(errors='replace')!r}")
        elif os.path.islink(f) or not os.path.isfile(f):
            changed.append(path)
        elif bool(os.stat(f).st_mode & 0o100) != (mode == "100755"):
            changed.append(path)
        else:
            blobs.append((path, oid))
    # Paths go to hash-object as literal arguments (no quoting, any byte
    # but NUL), in batches.
    for i in range(0, len(blobs), 500):
        batch = blobs[i:i + 500]
        rc, out = git(d, "hash-object", "--no-filters", "--", *[os.fsdecode(p) for p, _ in batch], raw=True)
        got = out.decode().split()
        if rc != 0 or len(got) != len(batch):
            problems.append(f"{name}: git hash-object failed in the checkout")
            break
        changed += [p for (p, oid), h in zip(batch, got) if h != oid]
    if changed:
        problems.append(f"{name}: the checkout has local changes ({len(changed)} file(s) differ from HEAD, "
                        f"first: {changed[0].decode(errors='replace')!r})")
    rc, out = git(d, "ls-files", "-z", raw=True)
    if rc != 0:
        problems.append(f"{name}: git ls-files failed in the checkout")
    elif set(p for p in out.split(b"\0") if p) != set(entries):
        problems.append(f"{name}: the checkout's index does not list HEAD's files")
    return problems


def check_checkout(name, d, rev, url):
    """The problems of the checkout D of package NAME, pinned at REV from URL."""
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
    # The URL git would fetch from, after any url.*.insteadOf rewrite.
    rc, origin = git(d, "remote", "get-url", "origin")
    if rc != 0:
        problems.append(f"{name}: the checkout has no origin remote")
    elif norm_url(origin) != norm_url(url):
        problems.append(f"{name}: the checkout fetches from {origin}, lake-manifest.json from {url}")
    problems += compare_tree(name, d)
    # An untracked .gitignore could hide itself and new sources; the
    # tracked ones were compared with the tree above.
    rc, ignores = git(d, "ls-files", "--others", "-z", "--", ":(glob)**/.gitignore", raw=True)
    ignores = [x for x in ignores.split(b"\0") if x]
    if rc != 0 or ignores:
        problems.append(f"{name}: the checkout has an untracked .gitignore"
                        + (f" ({ignores[0].decode(errors='replace')!r})" if ignores else " (or git ls-files failed)"))
    # Untracked files, filtered by the checkout's .gitignore files only.
    rc, others = git(d, "ls-files", "--others", "--exclude-per-directory=.gitignore")
    if rc != 0:
        problems.append(f"{name}: git ls-files --others failed in the checkout")
    elif others:
        problems.append(f"{name}: the checkout has untracked files ({len(others.splitlines())}, first: {others.splitlines()[0]!r})")
    return problems


def check(root):
    """The list of problems (empty when every check passes)."""
    pkgs, pkgs_dir, requires = load(root)
    problems = []
    by_name = {}
    if os.path.lexists(os.path.join(root, ".lake", "package-overrides.json")):
        problems.append(".lake/package-overrides.json exists: Lake builds the overriding directories, not the pinned checkouts")
    url_map = os.environ.get("LAKE_PKG_URL_MAP")
    if url_map:  # `lake env` exports an empty map, {}
        try:
            mapped = json.loads(url_map)
        except ValueError:
            mapped = url_map
        if mapped != {}:
            problems.append("LAKE_PKG_URL_MAP maps packages to other URLs: Lake would fetch them from there")
    if os.path.lexists(os.path.join(root, "lakefile.lean")):
        problems.append("lakefile.lean exists: Lake would load it instead of lakefile.toml")
    for p in pkgs:
        name, rev = strip_name(p["name"]), p.get("rev")
        by_name[name] = p
        url = p.get("url")
        if p.get("type") != "git" or not isinstance(url, str) or not url.startswith("https://github.com/"):
            problems.append(f"{name}: lake-manifest.json takes it from {p.get('type')} {url!r}, not a public GitHub repository")
            continue
        if not isinstance(rev, str):
            problems.append(f"{name}: lake-manifest.json locks no rev")
            continue
        if p.get("subDir") is not None:
            problems.append(f"{name}: lake-manifest.json gives a subDir ({p.get('subDir')!r}); this repository's dependencies have none")
        d = os.path.join(root, pkgs_dir, name)
        if not os.path.isdir(d):
            problems.append(f"{name}: {os.path.join(pkgs_dir, name)} is absent (run lake build)")
            continue
        # The configuration file Lake would load: the name as given, or
        # with no extension, NAME.lean and NAME.toml.
        cfg = p.get("configFile", "lakefile")
        # Lake loads the name as given when it has an extension, and
        # otherwise NAME.lean or NAME.toml.
        cands = [cfg] if isinstance(cfg, str) and os.path.splitext(cfg)[1] else \
            ([cfg + ".lean", cfg + ".toml"] if isinstance(cfg, str) else [cfg])
        if not all(inside(d, c) for c in cands):
            problems.append(f"{name}: lake-manifest.json's configFile {cfg!r} is not inside the checkout")
        else:
            # The one Lake loads must come from the pinned commit, not be
            # an ignored local file.
            tracked = tree_entries(d) or {}
            present = [c for c in cands if os.path.lexists(os.path.join(d, c))]
            if not present or any(os.path.normpath(c).encode() not in tracked for c in present):
                problems.append(f"{name}: lake-manifest.json's configFile {cfg!r} is not a file of the pinned commit")
        problems += check_checkout(name, d, rev, url)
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
        if "path" in req:
            problems.append(f"{name}: lakefile.toml requires it from a local path (PLAN.md: never through local paths)")
        other = sorted(set(req) - {"name", "git", "rev", "path"})
        if other:
            problems.append(f"{name}: lakefile.toml's requirement sets {', '.join(other)}; this check knows only name, git and rev")
        if not isinstance(url, str):
            problems.append(f"{name}: lakefile.toml does not require it from a git URL")
        elif norm_url(url) != norm_url(str(p.get("url"))):
            problems.append(f"{name}: lakefile.toml takes it from {url}, lake-manifest.json from {p.get('url')} (run lake update {name})")
        if not isinstance(rev, str):
            problems.append(f"{name}: lakefile.toml gives it no rev (PLAN.md: pinned by commit)")
        elif p.get("inputRev") != rev:
            problems.append(f"{name}: lakefile.toml pins {rev}, lake-manifest.json was resolved from {p.get('inputRev')} (run lake update {name})")
        elif SHA.fullmatch(rev) and str(p.get("rev")).lower() != rev.lower():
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
    """Each check, on a scratch root with one git package. The checks run
    without the host's global and system git configuration."""
    saved = {k: v for k, v in os.environ.items() if k.startswith("GIT_CONFIG")}
    for k in saved:
        del os.environ[k]
    os.environ.update({"GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"})
    try:
        return selftest_cases()
    finally:
        for k in [k for k in os.environ if k.startswith("GIT_CONFIG")]:
            del os.environ[k]
        os.environ.update(saved)


def selftest_cases():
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
        env = {**{k: v for k, v in os.environ.items() if not k.startswith("GIT_")}, "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@t", "GIT_COMMITTER_NAME": "t",
               "GIT_COMMITTER_EMAIL": "t@t", "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}

        def g(*a):
            subprocess.run(["git", "-C", pkg, *a], check=True, capture_output=True, env=env)

        g("init", "-q")
        with open(os.path.join(pkg, ".gitignore"), "w") as f:
            f.write("/.lake\n")
        with open(os.path.join(pkg, "A.lean"), "w") as f:
            f.write("def a := 1\n")
        with open(os.path.join(pkg, "lakefile.toml"), "w") as f:
            f.write('name = "Dep"\n')
        g("add", "-A")
        g("commit", "-qm", "one")
        old = git(pkg, "rev-parse", "HEAD")[1]
        with open(os.path.join(pkg, "A.lean"), "w") as f:
            f.write("def a := 2\n")
        g("commit", "-qam", "two")
        new = git(pkg, "rev-parse", "HEAD")[1]

        gh = "https://github.com/t/dep"
        g("remote", "add", "origin", gh)

        def write(rev, input_rev=None, lake_rev=None, name="Dep", url=gh, lake_url=gh, extra=None,
                  pkgs_dir=".lake/packages", lake_head="", lake_extra=""):
            entry = {"name": f"«{name}»" if name != "Dep" else name, "rev": rev, "url": url,
                     "inputRev": input_rev or rev, "type": "git", "subDir": None, "configFile": "lakefile.toml"}
            entry.update(extra or {})
            with open(os.path.join(root, "lake-manifest.json"), "w") as f:
                json.dump({"version": "1.3.0", "packagesDir": pkgs_dir, "packages": [entry]}, f)
            with open(os.path.join(root, "lakefile.toml"), "w") as f:
                f.write(f'name = "t"\n{lake_head}\n[[require]]\nname = "Dep"\ngit = "{lake_url}"\nrev = "{lake_rev or rev}"\n{lake_extra}')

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
        write(new, lake_rev=new.upper(), input_rev=new.upper(), extra={"rev": old})
        expect("an upper-case commit pin locked to another commit fails", root, f"lake-manifest.json locks {old}")
        write(new, lake_rev=new.upper(), input_rev=new.upper())
        expect("an upper-case commit pin locked to that commit passes", root, None)
        write(new, extra={"subDir": "sub"})
        expect("a manifest subDir fails", root, "gives a subDir")
        write(new, extra={"configFile": "../../../lakefile.toml"})
        expect("a configFile outside the checkout fails", root, "configFile '../../../lakefile.toml' is not inside the checkout")
        write(new, extra={"configFile": "/etc/lakefile.toml"})
        expect("an absolute configFile fails", root, "is not inside the checkout")
        write(new, lake_extra='path = "../dep"\n')
        expect("a requirement with a local path as well as git fails", root, "requires it from a local path")
        write(new, extra={"type": "path", "dir": "../dep", "rev": None})
        expect("a path entry in the manifest is a policy failure", root, "not a public GitHub repository")
        os.makedirs(os.path.join(root, "deps"))
        os.rename(os.path.join(root, ".lake", "packages", "Dep"), os.path.join(root, "deps", "Dep"))
        write(new, pkgs_dir=None, lake_head='packagesDir = "deps"\n')
        expect("the lakefile's packagesDir is used when the manifest has none", root, None)
        with open(os.path.join(root, "deps", "Dep", "A.lean"), "w") as f:
            f.write("def a := 9\n")
        expect("a change in the lakefile's packagesDir checkout fails", root, "has local changes")
        os.rename(os.path.join(root, "deps", "Dep"), os.path.join(root, ".lake", "packages", "Dep"))
        g("checkout", "-q", "--", "A.lean")
        write(new)
        os.environ["LAKE_PKG_URL_MAP"] = json.dumps({"Dep": "/var/tmp/dep"})
        try:
            expect("a LAKE_PKG_URL_MAP fails", root, "LAKE_PKG_URL_MAP maps packages")
            os.environ["LAKE_PKG_URL_MAP"] = "{}"
            expect("the empty LAKE_PKG_URL_MAP of lake env passes", root, None)
        finally:
            del os.environ["LAKE_PKG_URL_MAP"]
        with open(os.path.join(root, "lakefile.lean"), "w") as f:
            f.write("")
        expect("a lakefile.lean beside lakefile.toml fails", root, "lakefile.lean exists")
        os.remove(os.path.join(root, "lakefile.lean"))
        write(new, pkgs_dir="")
        expect("an empty packagesDir is reported", root, "unreadable: the packages directory (packagesDir) is empty")
        os.makedirs(os.path.join(pkg, ".lake"), exist_ok=True)
        with open(os.path.join(pkg, ".lake", "local.toml"), "w") as fh:
            fh.write('name = "x"\n')
        write(new, extra={"configFile": ".lake/local.toml"})
        expect("a configFile that is an ignored local file fails", root, "is not a file of the pinned commit")
        write(new, extra={"configFile": "lakefile"})
        expect("an extensionless configFile with a tracked NAME.toml passes", root, None)
        write(new, extra={"configFile": "A"})
        os.remove(os.path.join(pkg, "A.lean"))
        with open(os.path.join(pkg, "A"), "w") as fh:
            fh.write("x")
        expect("an extensionless configFile with neither NAME.lean nor NAME.toml fails", root, "is not a file of the pinned commit")
        os.remove(os.path.join(pkg, "A"))
        g("checkout", "-q", "-f", "--", "A.lean")
        write(new)
        os.symlink(".lake/local.toml", os.path.join(pkg, "L.toml"))
        g("add", "L.toml")
        g("commit", "-qm", "link")
        write(git(pkg, "rev-parse", "HEAD")[1])
        expect("a tracked symlink fails", root, "has a tracked symlink, 'L.toml'")
        g("reset", "-q", "--hard", new)
        for odd in ('"q".lean', 'n\nl.lean'):
            with open(os.path.join(pkg, odd), "w") as fh:
                fh.write("def q := 1\n")
            g("add", "--", odd)
            g("commit", "-qm", "odd name")
            write(git(pkg, "rev-parse", "HEAD")[1])
            expect(f"a clean checkout with a tracked file named {odd!r} passes", root, None)
            g("reset", "-q", "--hard", new)
        write(new)
        expect("the pinned checkout passes after the symlink case", root, None)
        os.chmod(os.path.join(pkg, "A.lean"), 0o755)
        expect("a changed executable bit fails", root, "has local changes")
        os.chmod(os.path.join(pkg, "A.lean"), 0o644)
        os.makedirs(os.path.join(pkg, "Sub"))
        with open(os.path.join(pkg, "Sub", ".gitignore"), "w") as fh:
            fh.write("*\n")
        with open(os.path.join(pkg, "Sub", "New.lean"), "w") as fh:
            fh.write("def n := 1\n")
        expect("an untracked .gitignore that hides itself and a new source fails", root, "has an untracked .gitignore ('Sub/.gitignore')")
        subprocess.run(["rm", "-rf", os.path.join(pkg, "Sub")], check=True)
        expect("the pinned checkout passes after the .gitignore case", root, None)
        write(new, lake_extra='subDir = "sub"\n')
        expect("a requirement with a subDir fails", root, "requirement sets subDir")
        os.symlink("/etc/hostname", os.path.join(pkg, "cfg.toml"))
        write(new, extra={"configFile": "cfg"})
        expect("an extensionless configFile whose .toml leaves the checkout fails", root, "configFile 'cfg' is not inside the checkout")
        os.remove(os.path.join(pkg, "cfg.toml"))
        write(new)
        os.environ["GIT_CONFIG_COUNT"] = "1"
        os.environ["GIT_CONFIG_KEY_0"] = "url./var/tmp/mirror/.insteadOf"
        os.environ["GIT_CONFIG_VALUE_0"] = "https://github.com/t/"
        try:
            expect("an insteadOf rewrite from the build's GIT_CONFIG_* fails", root, "the checkout fetches from /var/tmp/mirror/dep")
        finally:
            for k in ("GIT_CONFIG_COUNT", "GIT_CONFIG_KEY_0", "GIT_CONFIG_VALUE_0"):
                del os.environ[k]
        g("config", "url./var/tmp/local/.insteadOf", "https://github.com/t/")
        expect("an insteadOf rewrite of the checkout's origin fails", root, "the checkout fetches from /var/tmp/local/dep")
        g("config", "--remove-section", "url./var/tmp/local/")
        expect("the checkout passes once the rewrite is gone", root, None)
        write(new, extra={"rev": None})
        expect("a git package with no rev fails", root, "Dep: lake-manifest.json locks no rev")
        # A partial clone missing its trees: git status would fetch them
        # from the promisor remote; the check must fail instead.
        g("config", "uploadpack.allowFilter", "true")
        lz = os.path.join(root, ".lake", "packages", "Lz")
        subprocess.run(["git", "clone", "-q", "--filter=tree:0", "--no-checkout", "file://" + pkg, lz],
                       check=True, capture_output=True, env=env)
        count = lambda: sorted(os.listdir(os.path.join(lz, ".git", "objects", "pack")))
        before_packs = count()
        write(new, name="Lz", url="https://github.com/t/lz")
        expect("a partial clone with missing objects fails", root, "Lz: git ls-tree HEAD failed")
        subprocess.run(["git", "-C", lz, "config", "protocol.file.allow", "always"], check=True, env=env)
        expect("a partial clone with missing objects fails under protocol.file.allow=always", root, "Lz: git ls-tree HEAD failed")
        ok = count() == before_packs
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: the check fetches nothing into a partial clone")
        fails += not ok
        subprocess.run(["rm", "-rf", lz], check=True)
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
            expect(f"an edit hidden by update-index {flag} fails", root, "has local changes")
            g("update-index", flag.replace("--", "--no-"), "A.lean")
            g("checkout", "-q", "--", "A.lean")
        # A same-size edit keeping the mtime, with core.trustctime=false:
        # git status trusts its stat cache and calls the file clean.
        g("config", "core.trustctime", "false")
        f = os.path.join(pkg, "A.lean")
        st = os.stat(f)
        with open(f, "w") as fh:
            fh.write("def a := 7\n")
        os.utime(f, ns=(st.st_atime_ns, st.st_mtime_ns))
        expect("a same-size edit that keeps the mtime fails", root, "has local changes")
        g("checkout", "-q", "-f", "--", "A.lean")
        g("config", "--unset", "core.trustctime")
        # A clean filter (as Git LFS has) is never run.
        mark = os.path.join(root, "filter-ran")
        g("config", "filter.mark.clean", f"touch {shlex.quote(mark)}; cat")
        with open(os.path.join(pkg, ".git", "info", "attributes"), "w") as fh:
            fh.write("*.lean filter=mark\n")
        with open(f, "w") as fh:
            fh.write("def a := 8\n")
        expect("an edit under a clean filter fails", root, "has local changes")
        ok = not os.path.exists(mark)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: the check runs no clean filter")
        fails += not ok
        os.remove(os.path.join(pkg, ".git", "info", "attributes"))
        g("config", "--remove-section", "filter.mark")
        g("checkout", "-q", "-f", "--", "A.lean")
        expect("the pinned checkout passes after the filter case", root, None)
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
        small = pins(requires_of(text, use_tomllib=False)[0])
        ok = bool(small) and all(n and r for n, r in small) and (tomllib is None or small == pins(requires_of(text)[0]))
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: the small lakefile reader finds the repository's pins" + ("" if ok else f" (got {small})"))
        fails += not ok
        for desc, text in [("a literal-string rev", '[[require]]\nname = "Dep"\nrev = \'abc\'\n'),
                           ("a quoted rev key", '[[require]]\nname = "Dep"\n\'rev\' = "abc"\n'),
                           ("a quoted require header", '[[ "require" ]]\nname = "Dep"\nrev = "abc"\n'),
                           ("an inline require array", 'require = [{name = "Dep", rev = "abc"}]\n'),
                           ("an escaped require header", '[[ "\\u0072equire" ]]\nname = "Dep"\nrev = "abc"\n'),
                           ("a quoted packagesDir", "packagesDir = 'deps'\n"),
                           ("a comment closing a bracket", 'x = [ # ]\n  [[true]]\n]\nrequire = [{name = "Dep", path = "x"}]\n'),
                           ("a nested-array continuation", 'x = [\n  [1],\n]\nrequire = [{name = "Dep", path = "x"}]\n'),
                           ("a multi-line string", 'description = """\n[example]\n"""\nrequire = [{name = "Dep", path = "x"}]\n')]:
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
                        ("a package with no name", {"packages": [{"rev": "x"}]})]:
            with open(os.path.join(root, "lake-manifest.json"), "w") as f:
                json.dump(m, f)
            expect(f"a manifest with {desc} is reported", root, "unreadable: cannot read lake-manifest.json")
    if fails:
        return 1
    print("dep-pins selftest: clean")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
