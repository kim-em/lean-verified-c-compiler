#!/usr/bin/env python3
"""dep_pins.py: check that the dependency checkouts are the pinned ones.

Threat model: accidental staleness only, meaning a checkout left at an old
revision, an uncommitted edit, or a wrong remote. Nobody is crafting a
hostile .lake/packages or git config.

Usage: python3 -I scripts/dep_pins.py [--root DIR]      (Python 3.7 or later)
       python3 -I scripts/dep_pins.py --selftest

Run it after `lake build`: Lake moves each checkout of the dependency
graph to its pin when it loads the workspace (a manifest entry no package
requires any more is not checked out: run lake update). For each package
of DIR/lake-manifest.json (DIR defaults to .), in the manifest's
packagesDir (which Lake writes there; this check needs it):
1. the package directory exists;
2. `git rev-parse --verify HEAD` there is the manifest's rev;
3. origin's configured URL (before any insteadOf rewrite) is the
   manifest's url;
4. `git status --porcelain` is empty, ignoring the package's .lake/build;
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
import contextlib
import io
import json
import os
import re
import subprocess
import sys
import tempfile

try:
    import tomllib
except ImportError:  # Python < 3.11: check 5 is skipped
    tomllib = None

# Inherited variables that would make git read another repository (from a
# git hook, say), another configuration file, or pathspecs another way.
# Settings a parent git passes on (GIT_CONFIG_PARAMETERS, GIT_CONFIG_COUNT
# and GIT_CONFIG_KEY_n/VALUE_n) are dropped too.
DROPPED = ("GIT_CONFIG", "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY", "GIT_COMMON_DIR",
           "GIT_LITERAL_PATHSPECS", "GIT_GLOB_PATHSPECS", "GIT_NOGLOB_PATHSPECS", "GIT_ICASE_PATHSPECS")


def git(path, *args):
    """(status, stdout, stderr) of git run in the checkout at path, with
    only the record terminator removed from stdout (paths keep their
    bytes, as surrogate escapes)."""
    env = {k: v for k, v in os.environ.items() if k not in DROPPED and not k.startswith("GIT_CONFIG_")}
    try:
        r = subprocess.run(["git", "-C", path, *args], capture_output=True, env=env)
    except (OSError, ValueError) as e:  # no git to run, or a path git cannot take (a NUL)
        return 127, "", str(e)
    out = os.fsdecode(r.stdout)
    return r.returncode, out[:-1] if out.endswith("\n") else out, os.fsdecode(r.stderr).strip()


def redact(url):
    """URL with any user information (where a token could be) hidden."""
    return re.sub(r"^([A-Za-z][A-Za-z0-9+.-]*://)[^/@]*@", r"\1***@", url)


def one_line(text):
    """TEXT on one line (a problem or note may quote git's messages)."""
    return text.replace("\r", "\\r").replace("\n", "\\n")


def plain(name):
    """A Lean name as Lake spells its directory: without «» quotes."""
    return name.replace("«", "").replace("»", "")


class Unreadable(Exception):
    pass


def no_constant(c):
    """NaN and Infinity are not JSON (Python's decoder would take them)."""
    raise ValueError(f"{c} is not JSON")


def load(root):
    """The manifest's packages and packages directory."""
    try:
        with open(os.path.join(root, "lake-manifest.json"), encoding="utf-8") as f:
            m = json.load(f, parse_constant=no_constant)
        pkgs = m["packages"]
        if not isinstance(pkgs, list) or not all(isinstance(p, dict) and isinstance(p.get("name"), str) for p in pkgs):
            raise ValueError("packages is not a list of entries with names")
        # Lake writes it; without it Lake would take lakefile.toml's.
        pkgs_dir = m.get("packagesDir")
        if not isinstance(pkgs_dir, str) or pkgs_dir == "":
            raise ValueError(f"packagesDir {pkgs_dir!r} is not a directory name (this check needs the one Lake writes)")
        for p in pkgs:
            for k in ("rev", "url"):
                if not isinstance(p.get(k), str):
                    raise ValueError(f"{p['name']}: {k} is missing or not a string")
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
    if not os.path.isfile(os.path.join(d, cfg)):
        return None, f"!its configuration {cfg} does not exist"
    if cfg.endswith(".lean"):
        return None, f"its configuration {cfg} is Lean"
    if tomllib is None:
        return None, f"reading its configuration {cfg} needs Python 3.11 (tomllib)"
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
    rebuild = ("(save any local work first, then run lake build: moving the checkout to the pin, it stops at a conflicting "
               "tracked edit, and its git clean -xf can delete untracked and ignored files)")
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
        # As configured, before any url.*.insteadOf rewrite: the first of
        # several, which git fetches from.
        rc, urls, err = git(d, "config", "--null", "--get-all", "remote.origin.url")
        urls = urls.split("\0")[:-1]
        if rc != 0 or not urls:
            problems.append(f"{name}: the checkout has no origin remote" + (f" ({err})" if err else ""))
        elif urls[0] != p["url"]:
            problems.append(f"{name}: the checkout's origin is configured as {redact(urls[0])}, lake-manifest.json's url is {redact(p['url'])}")
        # Lake's build output, under the package directory (its subDir).
        build = os.path.join(p.get("subDir") or "", ".lake", "build")
        rc, status, err = git(d, "status", "--porcelain", "--untracked-files=all", "--", ".", f":(exclude,literal){build}")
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
    if argv and not (len(argv) == 2 and argv[0] == "--root" and argv[1]):
        print("usage: dep_pins.py [--root DIR] | dep_pins.py --selftest", file=sys.stderr)
        return 2
    root = argv[1] if argv else "."
    # Characters the output's encoding lacks are escaped, not fatal.
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(errors="backslashreplace")
    try:
        problems, notes = check(root)
    except Unreadable as e:
        print(f"dep-pins: {one_line(str(e))}", file=sys.stderr)
        return 2
    for n in notes:
        print(f"dep-pins: note: {one_line(n)}")
    for p in problems:
        print("FAIL dep-pins: " + one_line(p))
    if problems:
        return 1
    print("dep-pins: every dependency checkout is at its pinned revision and clean, with its origin configured as the manifest's URL")
    return 0


def selftest():
    """One passing and one failing case for each check, problems reported
    together, and the exit statuses, on a scratch workspace (under a path
    that is not UTF-8) with one package. The fixtures and the checks run
    with the same git environment: no global or system configuration."""
    saved = {k: v for k, v in os.environ.items() if k.startswith("GIT_")}
    try:
        for k in saved:
            del os.environ[k]
        saved.update({k: os.environ[k] for k in ("HOME", "XDG_CONFIG_HOME") if k in os.environ})
        with tempfile.TemporaryDirectory() as home:
            # No user or system configuration, ignore or attributes files.
            os.makedirs(os.path.join(home, "templates"))
            os.environ.update({"GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1", "GIT_ATTR_NOSYSTEM": "1",
                               "HOME": home, "XDG_CONFIG_HOME": home, "GIT_TEMPLATE_DIR": os.path.join(home, "templates")})
            return selftest_cases()
    finally:
        for k in [k for k in os.environ if k.startswith("GIT_") or k in ("HOME", "XDG_CONFIG_HOME")]:
            del os.environ[k]
        os.environ.update(saved)


def selftest_cases():
    fails = 0
    env = {**os.environ, "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@t", "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@t"}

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

        def write(rev=new, u=url, extra=(), pkgs_dir=".lake/packages", **fields):
            with open(os.path.join(root, "lake-manifest.json"), "w") as f:
                json.dump({"version": "1.1.0", "packagesDir": pkgs_dir,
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
               "Gone: its configuration lakefile.toml does not exist")
        subprocess.run(["rm", "-rf", plain_dir], check=True)
        write()
        # The manifest's packagesDir, not a stale decoy at the usual place.
        deps = os.path.join(root, "deps")
        os.makedirs(deps)
        os.rename(pkg, os.path.join(deps, "Dep"))
        g("clone", "-q", os.path.join(deps, "Dep"), pkg, cwd=root)
        g("checkout", "-q", old)
        g("remote", "set-url", "origin", url)
        write(pkgs_dir="deps")
        expect("the manifest's packagesDir is the one checked (with a stale decoy in .lake/packages)", root)
        write(rev=old, pkgs_dir="deps")
        expect("a stale checkout in the manifest's packagesDir fails (with one at the pin in .lake/packages)", root,
               f"is at {new}, lake-manifest.json pins {old}")
        subprocess.run(["rm", "-rf", pkg], check=True)
        os.rename(os.path.join(deps, "Dep"), pkg)
        os.rmdir(deps)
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
        write()
        g("config", f"url.{url}.insteadOf", "https://github.com/t/mirror")
        g("remote", "set-url", "origin", "https://github.com/t/mirror")
        expect("an origin configured otherwise fails, even when a rewrite gives the manifest's URL", root,
               "origin is configured as https://github.com/t/mirror,")
        g("remote", "set-url", "origin", url)
        g("config", "--remove-section", f"url.{url}")
        g("config", "url.https://example.com/mirror.insteadOf", url)
        expect("an origin configured as the manifest's URL passes, whatever a rewrite makes of it", root)
        g("config", "--remove-section", "url.https://example.com/mirror")
        os.environ["GIT_CONFIG"] = os.devnull
        try:
            expect("origin is read from the checkout's own configuration under an inherited GIT_CONFIG", root)
        finally:
            del os.environ["GIT_CONFIG"]
        for first, second, want in ((url, "https://github.com/t/old", None), (url, url, None),
                                    ("https://github.com/t/old", url, "origin is configured as https://github.com/t/old,")):
            g("config", "remote.origin.url", first)
            g("config", "--add", "remote.origin.url", second)
            expect(f"an origin with URLs {first.rsplit('/', 1)[1]} then {second.rsplit('/', 1)[1]} "
                   f"{'passes (git fetches from the first)' if want is None else 'fails'}", root, *([want] if want else []))
            g("config", "--unset-all", "remote.origin.url")
        g("config", "remote.origin.url", url)
        path = os.environ.get("PATH")
        os.makedirs(os.path.join(tmp, "nogit"))
        os.environ["PATH"] = os.path.join(tmp, "nogit")
        try:
            expect("with no git to run, each package reports it", root, "Dep: git cannot read .lake/packages/Dep")
        finally:
            if path is None:
                del os.environ["PATH"]
            else:
                os.environ["PATH"] = path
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
        os.chmod(os.path.join(pkg, "A.lean"), 0o755)
        for k, v in (("GIT_CONFIG_PARAMETERS", "'core.filemode'='false'"), ("GIT_CONFIG_COUNT", "1")):
            os.environ[k] = v
            if k == "GIT_CONFIG_COUNT":
                os.environ.update({"GIT_CONFIG_KEY_0": "core.fileMode", "GIT_CONFIG_VALUE_0": "false"})
            try:
                expect(f"a mode-only edit fails under an inherited {k} that would hide it", root, "(first: ' M A.lean')")
            finally:
                for x in (k, "GIT_CONFIG_KEY_0", "GIT_CONFIG_VALUE_0"):
                    os.environ.pop(x, None)
        os.chmod(os.path.join(pkg, "A.lean"), 0o644)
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
        # The subDir's own build output, its name read literally (git would
        # take lean[1] as a pattern matching lean1).
        sb = commit({"lean[1]/lakefile.toml": 'name = "Dep"\n'}, "a subDir")
        write(rev=sb, subDir="lean[1]")
        put(pkg, {"lean[1]/.lake/build/A.olean": "x"})
        expect("build output under the subDir's .lake/build passes", root)
        put(pkg, {"lean1/.lake/build": "x"})  # the very path the pattern lean[1]/.lake/build would match
        expect("a file at another path, which the subDir's name would match as a pattern, fails", root,
               "(first: '?? lean1/.lake/build')")
        subprocess.run(["rm", "-rf", os.path.join(pkg, "lean[1]", ".lake"), os.path.join(pkg, "lean1")], check=True)
        g("checkout", "-q", new)
        write()
        # Origin values: one URL holding a line break is one URL, and
        # credentials in a URL are not printed.
        with open(os.path.join(pkg, ".git", "config"), "a") as fh:
            fh.write('[remote "origin"]\n')
        g("config", "--replace-all", "remote.origin.url", url + "\nx")
        expect("an origin URL holding a line break is one URL, and fails", root, "origin is configured as")
        g("config", "--replace-all", "remote.origin.url", "https://u:s3cret@github.com/t/dep")
        got, _ = check(root)
        report("credentials in a wrong origin are not printed", len(got) == 1 and "https://***@github.com/t/dep" in got[0]
               and "s3cret" not in got[0], got)
        g("config", "--replace-all", "remote.origin.url", url)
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
            sbuild = commit({"lean/lakefile.toml": 'name = "Dep"\n'}, "a subDir with no requirement")
            write(rev=sbuild, configFile="missing.lean")
            expect("an explicit configFile that does not exist fails", root, "its configuration missing.lean does not exist")
            real_tomllib = globals()["tomllib"]
            globals()["tomllib"] = None
            try:
                write(rev=sbuild, configFile="lean/lakefile.toml")
                got, notes = check(root)
            finally:
                globals()["tomllib"] = real_tomllib
            report("without tomllib, the requirements are skipped with a note naming the configuration",
                   got == [] and notes == ["Dep: its requirements were not checked: reading its configuration lean/lakefile.toml needs Python 3.11 (tomllib)"],
                   (got, notes))
            for bad, want in (("name = [", "cannot be read"), ("require = 42\n", "gives require as something other than tables"),
                              ('require = ["Other"]\n', "gives require as something other than tables"),
                              ('[[require]]\ngit = "x"\n', "gives require as something other than tables with string names"),
                              ('[[require]]\nname = 3\n', "gives require as something other than tables with string names")):
                bc = commit({"lean/lakefile.toml": bad}, "a bad config")
                write(rev=bc, subDir="lean")
                expect(f"a configuration {bad!r} fails", root, want)
            g("checkout", "-q", "-f", new)
            write()
        # The exit statuses, of the script run as its callers run it.
        def status(*argv, cwd=root):
            return subprocess.run([sys.executable, "-I", os.path.abspath(__file__), *argv], capture_output=True, cwd=cwd).returncode
        statuses = [status(), status("--root", root, cwd=tmp)]
        write(rev=old)
        statuses += [status(), status("--root", root, cwd=tmp), status("--bogus"), status("--root", "")]
        for k in ("rev", "url"):
            for absent in (True, False):
                entry = {"name": "Dep", "rev": new, "url": url}
                if absent:
                    del entry[k]
                else:
                    entry[k] = None
                with open(os.path.join(root, "lake-manifest.json"), "w") as fh:
                    json.dump({"packagesDir": ".lake/packages", "packages": [entry]}, fh)
                statuses.append(status())
        with open(os.path.join(root, "lake-manifest.json"), "w") as fh:
            fh.write('{"packagesDir": ".lake/packages", "packages": [{"name": "Dep", "rev": "%s", "url": "%s", "inputRev": NaN}]}' % (new, url))
        statuses.append(status())
        with open(os.path.join(root, "lake-manifest.json"), "w") as fh:
            json.dump({"packages": [{"name": "Dep", "rev": new, "url": url}]}, fh)
        statuses.append(status())
        with open(os.path.join(root, "lake-manifest.json"), "w") as fh:
            json.dump({"packagesDir": 42, "packages": []}, fh)
        statuses.append(status("--root", root))
        with open(os.path.join(root, "lake-manifest.json"), "w") as fh:
            fh.write("{")
        statuses.append(status("--root", root))
        report("exit 0 when clean and 1 on a problem (as the callers run it, and with --root), 2 on a usage error "
               "(an empty --root too), a missing or null rev or url, NaN, no packagesDir, a bad one, or an unreadable manifest",
               statuses == [0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], statuses)
        # Every message on one line, and in an output encoding without the
        # package's name.
        with open(os.path.join(root, "lake-manifest.json"), "w") as fh:
            json.dump({"packagesDir": ".lake/packages", "packages": [{"name": "A\nB", "url": url}]}, fh)
        r = subprocess.run([sys.executable, "-I", os.path.abspath(__file__)], capture_output=True, cwd=root)
        report("an unreadable manifest's message is one line", r.returncode == 2 and r.stderr.count(b"\n") == 1, r.stderr)
        with open(os.path.join(root, "lake-manifest.json"), "w") as fh:
            json.dump({"packagesDir": ".lake/packages", "packages": [{"name": "漢", "rev": new, "url": url}]}, fh)
        # (Without -I, which would ignore PYTHONIOENCODING; the scratch
        # workspace holds no Python files to import.)
        r = subprocess.run([sys.executable, os.path.abspath(__file__)], capture_output=True, cwd=root,
                           env={**os.environ, "PYTHONIOENCODING": "latin-1"})
        report("a name the output encoding lacks is escaped, not fatal", r.returncode == 1 and b"\\u6f22" in r.stdout, (r.returncode, r.stdout, r.stderr))
        # One line per problem, whatever git's messages hold.
        real_check = globals()["check"]
        globals()["check"] = lambda r: (["P: git says:\nline two"], [])
        out = io.StringIO()
        try:
            with contextlib.redirect_stdout(out):
                rc = main([])
        finally:
            globals()["check"] = real_check
        report("a problem with a line break is printed on one line", rc == 1 and out.getvalue() == "FAIL dep-pins: P: git says:\\nline two\n",
               out.getvalue())
    if fails:
        return 1
    print("dep-pins selftest: clean")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
