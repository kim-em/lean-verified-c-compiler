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
locks are off (git does not refresh the index; with a split index,
core.splitIndex, it may still touch the shared index file's mtime, never
its content), lazy fetching of a
partial clone is off (GIT_NO_LAZY_FETCH, and an empty
GIT_ALLOW_PROTOCOL for a git before 2.45: a missing object is
reported, not fetched), and
replacement refs are ignored. It needs Python 3.9 or later. lakefile.toml
is read with tomllib (Python 3.11). Below 3.11 the lakefile checks are
skipped, which the output says, and the rest still run; the gate's host
and CI have 3.12.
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
import uuid

try:
    import tomllib
except ImportError:  # Python < 3.11
    tomllib = None


def git(path, *args, input=None, raw=False):
    """Run git in PATH, read-only. Returns (status, stdout); stdout is
    stripped text, or bytes when RAW."""
    # The caller's GIT_* variables are dropped, except those that carry
    # configuration (GIT_CONFIG_*), which Lake's own git runs would see too
    # (for example a url.*.insteadOf rewrite). Not the legacy GIT_CONFIG:
    # git config reads only that file, where Lake's fetches ignore it.
    # GIT_TEMPLATE_DIR too: it gives a new checkout's configuration.
    env = {k: v for k, v in os.environ.items()
           if not k.startswith("GIT_") or k.startswith("GIT_CONFIG") and k != "GIT_CONFIG" or k == "GIT_TEMPLATE_DIR"}
    # An empty GIT_ALLOW_PROTOCOL allows no transport, whatever the
    # configuration says, so a partial clone's lazy fetch fails on a git
    # older than 2.45 too (GIT_NO_LAZY_FETCH).
    env.update({"GIT_OPTIONAL_LOCKS": "0", "GIT_NO_LAZY_FETCH": "1", "GIT_NO_REPLACE_OBJECTS": "1",
                "GIT_ALLOW_PROTOCOL": ""})
    # No filesystem monitor (status would trust its change list, and could
    # start a daemon) and no untracked cache.
    # core.ignoreCase=false: on a case-sensitive filesystem a file that
    # differs from a tracked one only in case is a different file.
    r = subprocess.run(["git", "-c", "core.fsmonitor=false", "-c", "core.untrackedCache=false",
                        "-c", "core.ignoreCase=false", "-C", path, *args],
                       capture_output=True, input=input, env=env)
    # Only the record terminator is removed: a path may end in spaces or
    # a newline of its own.
    out = r.stdout if raw else os.fsdecode(r.stdout)  # paths keep their bytes
    if not raw and out.endswith("\n"):
        out = out[:-1]  # exactly the record terminator
    return r.returncode, out


def _letter_like(o):
    # Lean's isLetterLike.
    return ((0x3b1 <= o <= 0x3c9 and o != 0x3bb) or (0x391 <= o <= 0x3a9 and o not in (0x3a0, 0x3a3))
            or 0x3ca <= o <= 0x3fb or 0x1f00 <= o <= 0x1ffe or 0x2100 <= o <= 0x214f or 0x1d49c <= o <= 0x1d59f)


def _id_begin(c):
    # Lean's isIdFirst: an ASCII letter, `_`, or a letter-like character.
    o = ord(c)
    # ASCII letters, `_`, Latin-1 and Latin Extended-A letters (not × ÷),
    # and Lean's letter-like characters.
    return (("a" <= c <= "z") or ("A" <= c <= "Z") or c == "_" or (0xc0 <= o <= 0x17f and o not in (0xd7, 0xf7))
            or _letter_like(o))


def _id_rest(c):
    # Lean's isIdRest: also digits, `'`, `!`, `?` and subscripts.
    o = ord(c)
    return (_id_begin(c) or "0" <= c <= "9" or c in "'!?"
            or 0x2080 <= o <= 0x2089 or 0x2090 <= o <= 0x209c or 0x1d62 <= o <= 0x1d6a or o == 0x2c7c)


def is_ident(t):
    return bool(t) and _id_begin(t[0]) and all(_id_rest(c) for c in t[1:])


def lean_name(s):
    """The components of S read as Lean's String.toName reads it
    (`«…»` quotes a component, `.` separates them), or None where that
    gives the anonymous name (a component that is not an identifier)."""
    comps, i = [], 0
    while True:
        if s.startswith("«", i):
            j = s.find("»", i + 1)
            if j < 0:
                return None
            comps.append(s[i + 1:j])
            i = j + 1
        else:
            j = s.find(".", i)
            j = len(s) if j < 0 else j
            if re.fullmatch(r"[0-9]+", s[i:j]):
                comps.append(int(s[i:j]))  # a numeric component
            elif is_ident(s[i:j]):
                comps.append(s[i:j])
            else:
                return None
            i = j
        if i == len(s):
            return tuple(comps)
        if s[i] != ".":
            return None
        i += 1


def require_name(s):
    # Lake's stringToLegalOrSimpleName: the parsed name, or else S itself
    # as one component.
    return lean_name(s) or (s,)


def dir_name(comps):
    # Lake's directory for a package: its name printed without escapes,
    # the components joined by dots.
    return ".".join(str(c) for c in comps)


def redact(u):
    """U with any user information, query and fragment (where a token or
    password could be) hidden."""
    # Anywhere in it: git also takes HELPER::URL.
    u = re.sub(r"([A-Za-z][A-Za-z0-9+.-]*://)[^/@]*@", r"\1***@", str(u))
    return re.sub(r"[?#].*", "?***", u, flags=re.S)


def lean_ext(path):
    """The extension as Lean's FilePath.extension finds it: after the
    file name's last dot, unless that dot is its first character."""
    name = os.path.basename(path)
    i = name.rfind(".")
    return name[i:] if i > 0 else ""


SHA = re.compile(r"[0-9a-fA-F]{40}")


def inside(base, rel):
    """Whether the relative path REL stays inside BASE."""
    if not isinstance(rel, str) or os.path.isabs(rel):
        return False
    b = os.path.realpath(base)
    return os.path.commonpath([b, os.path.realpath(os.path.join(base, rel))]) == b


class Unreadable(Exception):
    pass


def requires_of(text):
    """The `[[require]]` tables of a lakefile.toml and its top-level
    `packagesDir` (or None)."""
    data = tomllib.loads(text)
    reqs = data.get("require", [])
    if not isinstance(reqs, list) or not all(isinstance(r, dict) for r in reqs):
        raise ValueError("require is not an array of tables")
    pd = data.get("packagesDir")
    if pd is not None and not isinstance(pd, str):
        raise ValueError("packagesDir is not a string")
    return reqs, pd


def no_duplicate_keys(pairs):
    """Lean's JSON parser refuses an object with a key twice; Python's
    would keep the last."""
    keys = [k for k, _ in pairs]
    dup = next((k for k in keys if keys.count(k) > 1), None)
    if dup is not None:
        raise ValueError(f"the key {dup!r} appears twice in an object")
    return dict(pairs)


def no_constant(c):
    """NaN and Infinity are not JSON; Lean's parser refuses them."""
    raise ValueError(f"{c} is not JSON")


def load(root):
    try:
        with open(os.path.join(root, "lake-manifest.json"), encoding="utf-8") as f:
            manifest = json.load(f, object_pairs_hook=no_duplicate_keys, parse_constant=no_constant)
        if not isinstance(manifest, dict):
            raise ValueError("not a JSON object")
        ver = manifest.get("version")
        # Lake reads any 1.x.y, with an optional non-empty -suffix.
        if not (isinstance(ver, str) and re.fullmatch(r"1\.[0-9]+\.[0-9]+(-\S+)?", ver)):
            raise ValueError(f"version {ver!r} is not a 1.x.y manifest version")
        for k, t in (("fixedToolchain", bool), ("name", str), ("lakeDir", str)):
            if k in manifest and manifest[k] is not None and not isinstance(manifest[k], t):
                raise ValueError(f"{k} is not a {t.__name__}")
        nm = manifest.get("name")
        if isinstance(nm, str) and nm != "[anonymous]" and lean_name(nm) is None:
            raise ValueError("name is not a Lean name (Lake writes one with «…» quotes where needed)")
        pkgs = manifest["packages"]
        pkgs_dir = manifest.get("packagesDir")
        if not isinstance(pkgs, list) or not (pkgs_dir is None or isinstance(pkgs_dir, str)):
            raise ValueError("packages is not a list, or packagesDir is not a string")
        for i, p in enumerate(pkgs):
            if not isinstance(p, dict) or not isinstance(p.get("name"), str):
                # (The entry's index only: the record could hold a URL with
                # credentials.)
                raise ValueError(f"package entry {i} has no string name")
            if not isinstance(p.get("inherited"), bool):
                raise ValueError(f"a package has no boolean inherited field, which Lake requires: {p.get('name')!r}")
            # The other fields Lake decodes, with the types it requires.
            for k in ("type", "url"):
                if k in p and not isinstance(p[k], str):
                    raise ValueError(f"package {p.get('name')!r}: {k} is not a string")
            for k in ("scope", "manifestFile", "configFile", "subDir", "inputRev", "rev"):
                if p.get(k) is not None and not isinstance(p[k], str):
                    raise ValueError(f"package {p.get('name')!r}: {k} is neither a string nor null")
    except (OSError, ValueError, KeyError) as e:
        raise Unreadable(f"cannot read lake-manifest.json: {e}")
    requires, lake_pkgs_dir = None, None
    if tomllib is not None:
        try:
            with open(os.path.join(root, "lakefile.toml"), "rb") as f:
                requires, lake_pkgs_dir = requires_of(f.read().decode("utf-8"))
        except (OSError, ValueError) as e:  # TOMLDecodeError and UnicodeDecodeError are ValueErrors
            raise Unreadable(f"cannot read lakefile.toml: {e}")
    elif pkgs_dir is None:
        raise Unreadable("lake-manifest.json gives no packagesDir, and lakefile.toml's needs Python 3.11 (tomllib)")
    # Lake's order: the manifest's packagesDir when present, else the
    # lakefile's, else .lake/packages. An empty one is refused rather than
    # replaced by another directory.
    chosen = pkgs_dir if pkgs_dir is not None else lake_pkgs_dir if lake_pkgs_dir is not None else ".lake/packages"
    if chosen == "":
        raise Unreadable("the packages directory (packagesDir) is empty")
    return pkgs, chosen, requires


def tree_entries(d, rev="HEAD"):
    """REV's tree (HEAD's) in checkout D, as {path: (mode, oid)}, or None."""
    rc, out = git(d, "ls-tree", "-r", "-z", "--full-tree", rev, raw=True)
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
    real_d = os.path.realpath(d)
    blobs = []
    for path, (mode, oid) in sorted(entries.items()):
        f = os.path.join(os.fsencode(d), path)
        if mode == "160000":
            problems.append(f"{name}: the checkout has a submodule, {path.decode(errors='replace')!r}")
        elif mode == "120000":
            # What a link resolves to is not pinned by its text; none of
            # this repository's dependencies has one, so refuse them.
            problems.append(f"{name}: the checkout has a tracked symlink, {path.decode(errors='replace')!r}")
        elif os.path.islink(f) or not os.path.isfile(f) or \
                os.path.relpath(os.fsdecode(os.path.realpath(f)), real_d) != os.fsdecode(path):
            # A link anywhere on the path (a parent directory replaced by
            # one) reads files from outside the pinned tree.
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
    # The index: the tree's paths, modes and objects, all at stage 0.
    rc, out = git(d, "ls-files", "-s", "-z", raw=True)
    index = {}
    for rec in out.split(b"\0"):
        if rec:
            meta, path = rec.split(b"\t", 1)
            mode, oid, stage = meta.decode().split(" ")
            index[path] = (mode, oid) if stage == "0" else None
    if rc != 0:
        problems.append(f"{name}: git ls-files failed in the checkout")
    elif index != entries:
        problems.append(f"{name}: the checkout's index differs from HEAD (staged or unmerged changes)")
    else:
        # Also what ls-files -s does not show, such as intent-to-add entries.
        rc, _ = git(d, "diff-index", "--cached", "--quiet", "--ita-invisible-in-index", "--no-ext-diff",
                    "--no-textconv", "HEAD", "--")
        if rc != 0:
            problems.append(f"{name}: the checkout's index differs from HEAD (git diff-index --cached)")
    return problems


def rewrite_problems(name, d, url):
    """URL as git would fetch it from D (a checkout, or the workspace root
    before there is one): the manifest's own spelling after insteadOf
    rewrites, since Lake sets the origin to it. (Through a probe remote
    defined on the command line, with a name no configuration has: given
    the URL itself, `ls-remote --get-url` would also look it up as a
    remote name.)"""
    probe = "dep-pins-probe-" + uuid.uuid4().hex
    rc, eff = git(d, "-c", f"remote.{probe}.url={url}", "ls-remote", "--get-url", probe)
    if rc != 0 or eff != url:
        return [f"{name}: git rewrites lake-manifest.json's URL {redact(url)} to {redact(eff)}"]
    return []


def promisor_problems(name, d):
    """A partial clone fetches missing objects from its promisor remotes
    whenever git needs them. Lake's clones are partial, from origin (whose
    URL is checked); any other promisor would fetch past that check."""
    # The flags as git reads booleans (no, off, 0 ...); status 1 is none set.
    rc, out = git(d, "config", "--type=bool", "--get-regexp", r"^remote\..*\.promisor$")
    if rc not in (0, 1):
        return [f"{name}: git cannot read the checkout's remote.*.promisor settings"]
    for line in out.splitlines() if rc == 0 else []:
        key, _, val = line.partition(" ")
        if key != "remote.origin.promisor" and val != "false":
            return [f"{name}: the checkout fetches missing objects from a promisor remote other than origin ({key})"]
    rc, out = git(d, "config", "--get-all", "extensions.partialclone")
    if rc == 0 and any(v != "origin" for v in out.splitlines()) or rc not in (0, 1):
        return [f"{name}: the checkout fetches missing objects from a promisor remote other than origin (extensions.partialclone)"]
    return []


def replace_problems(name, d):
    """Lake's git honours replacement refs and grafts (this check's own
    commands do not), so checking out the pin could give another tree."""
    rc, out = git(d, "for-each-ref", "--format=%(refname)", "refs/replace/")
    if rc != 0 or out:
        return [f"{name}: the checkout has replacement refs ({out.splitlines()[0] if out else 'or git for-each-ref failed'}), which would change the commit Lake checks out"]
    rc, grafts = git(d, "rev-parse", "--git-path", "info/grafts")
    if rc != 0 or os.path.lexists(os.path.join(d, grafts)):
        return [f"{name}: the checkout has an info/grafts file, which would change the commit Lake checks out"]
    return []


def vcs_problems(name, d):
    """A remote helper (remote.origin.vcs) fetches by its own means,
    whatever origin's URL says."""
    rc, out = git(d, "config", "--get-all", "remote.origin.vcs")
    if rc != 1:
        return [f"{name}: git configuration sets remote.origin.vcs, a remote helper in place of git's own transport"]
    return []


def gitdir_problems(name, d):
    """The checkout's own repository: not a linked worktree, or a .git file
    pointing elsewhere, whose objects and refs are another checkout's; in
    SHA-1, the locks' format."""
    if os.path.islink(os.path.join(d, ".git")):
        return [f"{name}: the checkout's .git is a link, to another repository"]
    rc, fmt = git(d, "rev-parse", "--show-object-format")
    if rc != 0 or fmt != "sha1":
        return [f"{name}: the checkout's repository uses the object format {fmt!r}, where the lock is a SHA-1 commit"]
    own = os.path.realpath(os.path.join(d, ".git"))
    for what in ("--git-dir", "--git-common-dir"):
        rc, path = git(d, "rev-parse", what)
        if rc != 0 or os.path.realpath(os.path.join(d, path)) != own or not os.path.isdir(own):
            return [f"{name}: the checkout's repository is not its own .git directory ({what} is {path!r})"]
    rc, objs = git(d, "rev-parse", "--git-path", "objects")
    if rc != 0 or os.path.realpath(os.path.join(d, objs)) != os.path.join(own, "objects"):
        return [f"{name}: the checkout's objects are not in its own .git directory"]
    return []


def alternates_problems(name, d):
    """Objects borrowed from another repository: Lake would find the pin
    there and fetch nothing from origin."""
    for f in ("objects/info/alternates", "objects/info/http-alternates"):
        rc, path = git(d, "rev-parse", "--git-path", f)
        full = os.path.join(d, path)
        if rc != 0 or (os.path.lexists(full) and (not os.path.isfile(full) or os.path.getsize(full) > 0)):
            return [f"{name}: the checkout borrows objects from another repository ({f})"]
    return []


LAKE_HOOKS = ("post-checkout", "reference-transaction", "pre-auto-gc", "post-index-change")


def inside_dir(base, path):
    """Whether PATH is BASE or below it (both resolved)."""
    return path == base or path.startswith(base.rstrip("/") + "/")


def checkout_config_problems(name, d):
    """What git's checkout of the pin would run or leave out in D: hooks
    (a post-checkout hook can rewrite sources) and sparse checkout."""
    # The hooks directory git uses: core.hooksPath (git-path resolves it),
    # or .git/hooks. Not in the work tree, where the pin could bring one.
    rc, hp = git(d, "config", "--path", "--get", "core.hooksPath")
    if rc == 0 and hp and (not os.path.isabs(hp) or inside_dir(os.path.realpath(d), os.path.realpath(hp))):
        return [f"{name}: core.hooksPath {hp!r} is in the work tree, where checking out the pin could bring a hook"]
    rc, hooks = git(d, "rev-parse", "--git-path", "hooks")
    hd = os.path.join(d, hooks)
    if rc == 0 and os.path.isdir(hd):
        # The hooks git runs for Lake's init, fetch, checkout, clean and gc.
        live = sorted(f for f in LAKE_HOOKS if os.path.isfile(os.path.join(hd, f)) and os.access(os.path.join(hd, f), os.X_OK))
        if live:
            return [f"{name}: the repository has an active hook, {live[0]!r}, which git would run while checking out the pin"]
    # As git reads it: a boolean (a bare key is true), else a command,
    # which --type=bool refuses. (The last value is this check's own -c
    # core.fsmonitor=false.)
    rc, fsm = git(d, "config", "--type=bool", "--get-all", "core.fsmonitor")
    fsm = fsm.splitlines()[:-1][-1:] if rc == 0 else ["a command"]
    if fsm and fsm[0] != "false":
        return [f"{name}: core.fsmonitor is set, so git would run a monitor while checking out the pin"]
    rc, sparse = git(d, "config", "--type=bool", "--get", "core.sparseCheckout")
    rc2, sf = git(d, "rev-parse", "--git-path", "info/sparse-checkout")
    if rc == 0 and sparse == "true" or rc2 == 0 and os.path.lexists(os.path.join(d, sf)):
        return [f"{name}: the repository is a sparse checkout, which would leave out files of the pin"]
    return []


def cached_problems(name, d, url):
    """Before the build, an existing checkout (a restored cache): Lake
    fetches into it with its own git configuration."""
    return rewrite_problems(name, d, url) + promisor_problems(name, d) + replace_problems(name, d) + vcs_problems(name, d) \
        + alternates_problems(name, d) + gitdir_problems(name, d) + checkout_config_problems(name, d)


def check_checkout(name, d, rev, url, at_pin=True):
    """The problems of the checkout D of package NAME, pinned at REV from URL.
    Without AT_PIN (before the build: Lake checks out the pin), HEAD may
    be another commit, but the checkout must still be clean."""
    # The checkout's own top level, so that a directory that is not a
    # git checkout is not taken for part of the enclosing repository.
    rc, top = git(d, "rev-parse", "--show-toplevel")
    if rc != 0 or os.path.realpath(top) != os.path.realpath(d):
        return [f"{name}: the package directory is not a git checkout"]
    rc, head = git(d, "rev-parse", "--verify", "HEAD^{commit}")
    if rc != 0:
        return [f"{name}: the checkout has no HEAD commit"]
    problems = []
    # Exactly HEAD as git prints it: Lake compares the strings, and fetches
    # for any other spelling (upper-case hex included).
    if at_pin and head != rev:
        problems.append(f"{name}: the checkout is at {head}, lake-manifest.json pins {rev}")
    # The URL git would fetch from, after any url.*.insteadOf rewrite.
    rc, origin = git(d, "remote", "get-url", "origin")
    if rc != 0:
        problems.append(f"{name}: the checkout has no origin remote")
    elif origin != url:
        # Exactly: Lake sets any other spelling to the manifest's before it
        # fetches, and that could bring other configuration into effect
        # (an includeIf.hasconfig:remote.*.url).
        problems.append(f"{name}: the checkout fetches from {redact(origin)}, lake-manifest.json from {redact(url)}")
    else:
        # One origin URL, so that Lake's set-url could not leave another
        # one, from a configuration file read earlier, the effective one.
        rc, urls = git(d, "config", "--get-all", "remote.origin.url")
        if rc != 0 or len(urls.splitlines()) != 1:
            problems.append(f"{name}: git configuration gives the checkout's origin more than one URL")
    problems += cached_problems(name, d, url)
    problems += compare_tree(name, d)
    # An untracked .gitignore could hide itself and new sources; the
    # tracked ones were compared with the tree above.
    rc, ignores = git(d, "ls-files", "--others", "-z", "--", ":(glob)**/.gitignore", raw=True)
    ignores = [x for x in ignores.split(b"\0") if x]
    if rc != 0 or ignores:
        problems.append(f"{name}: the checkout has an untracked .gitignore"
                        + (f" ({ignores[0].decode(errors='replace')!r})" if ignores else " (or git ls-files failed)"))
    # Ignored Lean files outside .lake/build (Lake's build output): Lake's
    # module globs do not read .gitignore, so it could compile them.
    rc, out = git(d, "ls-files", "--others", "--ignored", "-z", "--exclude-per-directory=.gitignore",
                  "--", ":(glob)**/*.lean", raw=True)
    lean = []
    for x in out.split(b"\0"):
        if not x or x.startswith(b".lake/build/"):
            continue
        if x.endswith(b"/"):
            # An ignored nested repository, listed as a directory: what Lean
            # files it holds.
            lean += [os.path.relpath(os.path.join(t, f), os.fsencode(d)) for t, _, fs in os.walk(os.path.join(os.fsencode(d), x))
                     for f in fs if f.endswith(b".lean")]
        else:
            lean.append(x)
    if rc != 0:
        problems.append(f"{name}: git ls-files --ignored failed in the checkout")
    elif lean:
        problems.append(f"{name}: the checkout has ignored Lean files outside .lake ({len(lean)}, first: {lean[0].decode(errors='replace')!r})")
    # Links outside .git and .lake: tracked ones are refused above and
    # untracked ones below, but git does not list what an ignored
    # directory holds, and Lake's module globs follow links.
    link = None
    for top, dirs, files in os.walk(d):
        if top == d:
            dirs[:] = [x for x in dirs if x != ".git"]
        elif top == os.path.join(d, ".lake"):
            dirs[:] = [x for x in dirs if x != "build"]
        link = next((os.path.join(top, x) for x in dirs + files if os.path.islink(os.path.join(top, x))), None)
        if link:
            break
    if link:
        problems.append(f"{name}: the checkout has a symlink, {os.path.relpath(link, d)!r}, whose target git does not pin")
    # Untracked files, filtered by the checkout's .gitignore files only.
    rc, out = git(d, "ls-files", "--others", "-z", "--exclude-per-directory=.gitignore", raw=True)
    others = [x for x in out.split(b"\0") if x]
    if rc != 0:
        problems.append(f"{name}: git ls-files --others failed in the checkout")
    elif others:
        problems.append(f"{name}: the checkout has untracked files ({len(others)}, first: {others[0].decode(errors='replace')!r})")
    return problems


def check(root, checkouts=True, tests_dir=False):
    """The list of problems (empty when every check passes). Without
    CHECKOUTS, only the manifest and lakefile are checked (the source
    policy and pins), as before the first build, when there are none.
    With TESTS_DIR, the packages must be in .lake/packages, where the
    tests read the dependencies' sources (the frontend corpus)."""
    pkgs, pkgs_dir, requires = load(root)
    problems = []
    # As spelled: no other spelling, which a link could send elsewhere.
    if tests_dir and (pkgs_dir.startswith("/") or [c for c in pkgs_dir.split("/") if c not in ("", ".")] != [".lake", "packages"]):
        problems.append(f"the packagesDir is {pkgs_dir!r}: the tests read the dependencies from .lake/packages")
    by_name = {}
    dirs_seen, real_seen = set(), set()
    known = {lean_name(p["name"]) for p in pkgs}  # the lockfile's packages, for the dependencies' requirements
    graph = new_graph()  # the pinned sources and imports (full check)
    # Settings git reads from where it runs, or that change which commit a
    # hash names: this check's probes could not reproduce them.
    # This check drops the variables that select a repository; Lake's git
    # would not.
    for k in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_COMMON_DIR", "GIT_NAMESPACE"):
        if k in os.environ:
            problems.append(f"{k} is set: Lake's git would use it, where this check reads each checkout's own repository")
    if os.environ.get("GIT_DEFAULT_HASH", "sha1") != "sha1":
        problems.append("GIT_DEFAULT_HASH is set: a new checkout would not be a SHA-1 repository, as the locks are")
    if os.environ.get("GIT_REPLACE_REF_BASE", "refs/replace/") != "refs/replace/":
        problems.append("GIT_REPLACE_REF_BASE is set: git would take replacement commits from another namespace")
    for k in ("GIT_CONFIG_GLOBAL", "GIT_CONFIG_SYSTEM"):
        v = os.environ.get(k)
        if v and not os.path.isabs(v) and v != os.devnull:
            problems.append(f"{k} is relative ({v!r}): git reads it from the directory it runs in")
    # In a git checkout, the lockfile must be the committed one: a build
    # could otherwise have resolved a fresh manifest.
    rc, top = git(root, "rev-parse", "--show-toplevel")
    if rc != 0 and os.path.lexists(os.path.join(root, ".git")):
        problems.append("git cannot read this checkout (dubious ownership?), so lake-manifest.json cannot be "
                        "checked against the commit")
    elif rc == 0 and os.path.realpath(top) != os.path.realpath(root) and os.path.lexists(os.path.join(root, ".git")):
        problems.append(f"git takes this checkout's top level to be {top!r} (core.worktree?), so lake-manifest.json "
                        "cannot be checked against the commit")
    elif rc == 0 and os.path.realpath(top) == os.path.realpath(root):
        entries = tree_entries(root) or {}
        ent = entries.get(b"lake-manifest.json")
        rc, h = git(root, "hash-object", "--no-filters", "--", "lake-manifest.json")
        if ent is None:
            problems.append("lake-manifest.json is not committed: the pins must be the commit's")
        elif rc != 0 or h != ent[1]:
            problems.append("lake-manifest.json differs from the committed one: commit it, or restore it")
    if os.path.lexists(os.path.join(root, ".lake", "package-overrides.json")):
        problems.append(".lake/package-overrides.json exists: Lake builds the overriding directories, not the pinned checkouts")
    url_map = os.environ.get("LAKE_PKG_URL_MAP")
    if url_map is not None:  # `lake env` exports an empty map, {}; Lake parses any set value
        try:
            mapped = json.loads(url_map)
        except ValueError:
            mapped = url_map
        if mapped != {}:
            problems.append("LAKE_PKG_URL_MAP maps packages to other URLs: Lake would fetch them from there")
    if os.path.exists(os.path.join(root, "lakefile.lean")):  # Lake skips a dangling one
        problems.append("lakefile.lean exists: Lake would load it instead of lakefile.toml")
    for p in pkgs:
        key = lean_name(p["name"])
        if key is None:
            problems.append(f"{p['name']!r}: lake-manifest.json gives a package name that is not a Lean name")
            continue
        by_name[key] = p
        name, rev = dir_name(key), p.get("rev")
        if not name or "/" in name or "\\" in name or name in (".", ".."):
            problems.append(f"{p['name']!r}: a package name this check cannot map to a directory")
            continue
        if name in dirs_seen:
            problems.append(f"{p['name']!r}: lake-manifest.json gives another package the same directory, {name}")
            continue
        dirs_seen.add(name)
        # One checkout per package, as spelled: not a link to another
        # package's (Lake would move it to the other pin).
        dd = os.path.join(root, pkgs_dir, name)
        parts = [x for x in os.path.join(pkgs_dir, name).split("/") if x not in ("", ".")]
        if any(os.path.islink(os.path.join(root, *parts[:i + 1])) for i in range(len(parts))) or (os.path.lexists(dd) and os.path.realpath(dd) in real_seen):
            problems.append(f"{name}: {os.path.join(pkgs_dir, name)} is a link, or the checkout of another package too")
            continue
        if os.path.lexists(dd):
            real_seen.add(os.path.realpath(dd))
        url = p.get("url")
        if p.get("type") != "git" or not isinstance(url, str) \
                or not re.fullmatch(r"https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+?(\.git)?/?", url):
            problems.append(f"{name}: lake-manifest.json takes it from {p.get('type')} {redact(url)!r}, not a public GitHub repository")
            continue
        if not isinstance(rev, str):
            problems.append(f"{name}: lake-manifest.json locks no rev")
            continue
        if not re.fullmatch(r"[0-9a-f]{40}", rev):
            problems.append(f"{name}: lake-manifest.json locks {rev!r}, not a commit (PLAN.md: pinned by commit)")
            continue
        # Lake takes a URL that names an existing path as a local source,
        # before git sees it.
        if os.path.exists(os.path.join(root, url)):  # Lake's pathExists follows links
            problems.append(f"{name}: lake-manifest.json's URL {url} also names a local path, which Lake would use")
            continue
        if p.get("subDir") is not None:
            problems.append(f"{name}: lake-manifest.json gives a subDir ({p.get('subDir')!r}); this repository's dependencies have none")
        cfg = p.get("configFile")
        cfg = "lakefile" if cfg is None else cfg  # Lake's default for a missing or null one
        if isinstance(cfg, str) and (os.path.isabs(cfg) or ".." in cfg.split("/")):
            problems.append(f"{name}: lake-manifest.json's configFile {cfg!r} leaves the checkout")
            continue
        # Lake loads only NAME.lean or NAME.toml (checked before any fetch).
        ext = lean_ext(cfg) if isinstance(cfg, str) else None
        if not isinstance(cfg, str) or cfg.endswith("/") or os.path.basename(cfg) in ("", ".", "..") \
                or ext not in ("", ".lean", ".toml"):
            problems.append(f"{name}: lake-manifest.json's configFile {cfg!r} is not a NAME.lean or NAME.toml inside the checkout")
            continue
        d = os.path.join(root, pkgs_dir, name)
        if not checkouts:
            # Lake reuses a checkout when it has a .git (a restored cache),
            # and otherwise initializes one.
            if os.path.lexists(os.path.join(d, ".git")):
                problems += check_checkout(name, d, rev, url, at_pin=False)
                # The configuration Lake would load from it: the path itself,
                # with no link on the way.
                sel = cfg if ext else (cfg + ".lean" if os.path.exists(os.path.join(d, cfg + ".lean")) else cfg + ".toml")
                f = os.path.join(d, sel)
                if os.path.lexists(f) and os.path.relpath(os.path.realpath(f), os.path.realpath(d)) != os.path.normpath(sel):
                    problems.append(f"{name}: the checkout's configuration {sel!r} goes through a link")
                else:
                    # At the pin, Lake loads the selected file as it is;
                    # otherwise it checks out the pin and runs git clean
                    # -xf, which leaves untracked directories, so any
                    # candidate present must be HEAD's (a tracked one the
                    # pin lacks is removed).
                    tracked = tree_entries(d) or {}
                    at_pin = git(d, "rev-parse", "--verify", "HEAD^{commit}")[1] == rev
                    # The pin's tree, when the checkout has it (without a
                    # fetch; otherwise Lake fetches it, as for a fresh
                    # clone): what Lake will load after checking it out.
                    rc, kind = git(d, "cat-file", "-t", rev)
                    if rc == 0 and kind != "commit":
                        problems.append(f"{name}: the locked {rev} is not a commit (a {kind})")
                    pin_tree = tracked if at_pin else (tree_entries(d, rev) if kind == "commit" else None)
                    if pin_tree is not None:
                        # (At another HEAD, a blob the partial clone lacks is
                        # not read: Lake fetches it, and --public checks it.)
                        read = blob_reader(d)
                        # At the pin the checkout's bytes are compared with the
                        # blobs; before Lake's checkout, attributes could change them.
                        problems += pin_tree_problems(name, pin_tree, cfg, read if at_pin else
                                                      lambda oid: read(oid) or b"", before_checkout=not at_pin, known=known,
                                                      batch=batch_reader(d), complete=at_pin)
                    if not at_pin:
                        problems += attribute_source_problems(name, d)
                        # Any .gitattributes in the working tree, ignored ones
                        # included: git applies it while checking out the pin.
                        local = local_attributes(d)
                        if local:
                            problems.append(f"{name}: the checkout has a {local!r}, which git would apply while checking out the pin")
                    for cand in [sel] if ext or at_pin else [cfg + ".lean", cfg + ".toml"]:
                        if os.path.lexists(os.path.join(d, cand)) and os.fsencode(os.path.normpath(cand)) not in tracked:
                            problems.append(f"{name}: lake-manifest.json's configFile {cfg!r}: the checkout has a local "
                                            f"{cand!r}, not a file of its commit, which Lake could load")
                            break
            elif os.path.lexists(d) and not os.path.isdir(d):
                problems.append(f"{name}: {os.path.join(pkgs_dir, name)} is not a directory: remove it")
            elif os.path.isdir(d) and os.listdir(d):
                # Lake would initialize it in place, and git clean -xf
                # leaves untracked directories: their files would be built.
                problems.append(f"{name}: {os.path.join(pkgs_dir, name)} has files but no .git: remove it, so Lake clones afresh")
            else:
                # Lake initializes the checkout (git init), adds origin and
                # fetches: the configuration is a new repository's (global,
                # system and the init template's), as in a scratch one,
                # except what conditional includes add.
                with tempfile.TemporaryDirectory(prefix="dep-pins-") as fresh:
                    rc, _ = git(fresh, "init", "-q")
                    if rc != 0:
                        problems.append(f"{name}: git init failed, so the URL a fresh checkout fetches from is unknown")
                        continue
                    # Where git would write the checkout: the repository's own
                    # directory, not a template's core.worktree.
                    rc, top = git(fresh, "rev-parse", "--show-toplevel")
                    if rc != 0 or os.path.realpath(top) != os.path.realpath(fresh):
                        problems.append(f"{name}: a new repository's work tree would be {top!r} (core.worktree in the init template?), not the package directory")
                    # Lake's repository takes the format git defaults to; the
                    # locks are SHA-1 commits.
                    rc, fmt = git(fresh, "rev-parse", "--show-object-format")
                    if rc != 0 or fmt != "sha1":
                        problems.append(f"{name}: a new repository would use the object format {fmt!r}, where the lock is a SHA-1 commit")
                    rc, _ = git(fresh, "remote", "add", "origin", url)
                    if rc != 0:
                        problems.append(f"{name}: git remote add origin fails in a new repository (does the init template define origin?)")
                    else:
                        rc, eff = git(fresh, "remote", "get-url", "origin")
                        if rc != 0 or eff != url:
                            problems.append(f"{name}: a new checkout's origin fetches from {redact(eff)}, not lake-manifest.json's {redact(url)}")
                    problems += rewrite_problems(name, fresh, url) + promisor_problems(name, fresh) + replace_problems(name, fresh) \
                        + vcs_problems(name, fresh) + alternates_problems(name, fresh) + attribute_source_problems(name, fresh) \
                        + checkout_config_problems(name, fresh)
                    # The template's config file, copied into the new
                    # repository: an include in it resolves from there.
                    rc, local_inc = git(fresh, "config", "--local", "--name-only", "--get-regexp", r"^include\.")
                    if rc == 0 and local_inc:
                        problems.append(f"{name}: git's init template config has an include, which resolves from the new checkout")
                    # Git resolves a relative template directory from where
                    # it runs init: the package directory, for Lake.
                    rc, tdir = git(fresh, "config", "--path", "--get", "init.templateDir")
                    for t in [os.environ.get("GIT_TEMPLATE_DIR"), tdir if rc == 0 else None]:
                        if t and not os.path.isabs(t):
                            problems.append(f"{name}: git's init template directory {t!r} is relative, so a fresh checkout's "
                                            "configuration cannot be checked")
                    rc, inc = git(fresh, "config", "--name-only", "--get-regexp", r"^includeif\.")
                    if rc == 0 and inc:
                        # Only its kind: a hasconfig:remote.*.url condition can hold a credential.
                        kind = inc.splitlines()[0][len("includeif."):].split(":", 1)[0]
                        problems.append(f"{name}: git configuration has a conditional include (includeIf.{kind}:...), "
                                        "which could change the URL a fresh checkout fetches from")
            continue
        if not os.path.isdir(d):
            problems.append(f"{name}: {os.path.join(pkgs_dir, name)} is absent (run lake build)")
            continue
        # The configuration file Lake loads: the name as given when it has
        # an extension; otherwise NAME.lean if it exists, else NAME.toml.
        if ext:
            sel = cfg
        else:
            # Lake falls back to NAME.toml when NAME.lean does not resolve
            # (a dangling link included).
            sel = cfg + ".lean" if os.path.exists(os.path.join(d, cfg + ".lean")) else cfg + ".toml"
        if sel is None or not inside(d, sel):
            problems.append(f"{name}: lake-manifest.json's configFile {cfg!r} is not a NAME.lean or NAME.toml inside the checkout")
        else:
            # It must be a file of the pinned commit, not an ignored local one.
            # The path itself, with no symlink on the way (tracked links are
            # refused, so a link here is a local one).
            tracked = tree_entries(d) or {}
            rel = os.path.normpath(sel)
            real = os.path.relpath(os.path.realpath(os.path.join(d, sel)), os.path.realpath(d))
            if not os.path.isfile(os.path.join(d, sel)) or real != rel or os.fsencode(rel) not in tracked:
                problems.append(f"{name}: lake-manifest.json's configFile {cfg!r} is not a file of the pinned commit")
            else:
                problems += inputs_problems(name, sel, blob_reader(d)(tracked[os.fsencode(rel)][1]), tracked, known, graph)
                problems += imports_problems(name, tracked, batch_reader(d), graph=graph)
        problems += check_checkout(name, d, rev, url)
    if checkouts and tomllib is not None:
        problems += graph_problems(graph, len(pkgs) + workspace_into_graph(root, graph, problems), root)
    if requires is not None:
        # A direct entry of the manifest with no requirement left: Lake
        # would keep its lock rather than the one a fresh update inherits.
        wanted = {require_name(r["name"]) for r in requires if isinstance(r.get("name"), str)}
        for key, p in by_name.items():
            if not p.get("inherited") and key not in wanted:
                problems.append(f"{dir_name(key)}: lake-manifest.json has it as a direct dependency, but lakefile.toml "
                                f"no longer requires it (run lake update)")
    for req in requires or []:
        name = req.get("name")
        if not isinstance(name, str):
            problems.append(f"lakefile.toml has a requirement with no string name (requirement {requires.index(req)})")
            continue
        p = by_name.get(require_name(name))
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
        elif url != p.get("url"):
            # Lake records the lakefile's URL as written, so the two must be
            # the same string (and the manifest's is checked above).
            problems.append(f"{name}: lakefile.toml takes it from {redact(url)}, lake-manifest.json from {redact(p.get('url'))} (run lake update {name})")
        if not isinstance(rev, str):
            problems.append(f"{name}: lakefile.toml gives it no rev (PLAN.md: pinned by commit)")
        elif p.get("inputRev") != rev:
            problems.append(f"{name}: lakefile.toml pins {rev}, lake-manifest.json was resolved from {p.get('inputRev')} (run lake update {name})")
        elif SHA.fullmatch(rev) and str(p.get("rev")).lower() != rev.lower():
            problems.append(f"{name}: lakefile.toml pins the commit {rev}, lake-manifest.json locks {p.get('rev')} (run lake update {name})")
        if p.get("inherited"):
            # A selective lake update would not keep this lock.
            problems.append(f"{name}: lakefile.toml requires it, but lake-manifest.json marks it inherited (run lake update {name})")
    return problems


def inputs_problems(name, sel, text, tree, known=None, graph=None):
    """The inputs the configuration SEL (its bytes TEXT, from the pinned
    commit, whose TREE is {path: (mode, oid)}) gives Lake: its module
    files (srcDir of the package and of each target, joined with each
    root's and glob's name components, as Lean's modToFilePath does)
    inside the checkout and not under .lake, whose files are not pinned;
    an input_file a file of the tree, named by an explicit path; no
    input_dir (its files cannot be pinned); and each requirement a
    package of the lockfile (KNOWN: its packages' names). Only TOML is
    read: a Lean configuration can read anything."""
    if text is None:
        return [f"{name}: the pinned configuration {sel!r} cannot be read"]
    if lean_ext(sel) != ".toml":
        return [f"{name}: the pinned configuration {sel!r} is Lean, whose inputs this check cannot read (it reads TOML only)"]
    if tomllib is None:
        return []  # main notes that lakefile checks were skipped
    try:
        conf = tomllib.loads(text.decode("utf-8"))
    except (UnicodeDecodeError, tomllib.TOMLDecodeError) as e:
        return [f"{name}: the pinned configuration {sel!r} is not readable TOML ({e})"]
    where = f"{name}: the pinned configuration {sel!r}"

    def parts(x, file=False):
        """X's components, as Lake joins them on Linux (a backslash is a
        file name character, refused here), or None when X leaves the
        pinned files."""
        if not isinstance(x, str) or x.startswith("/") or "\\" in x:
            return None
        if file and (x.endswith("/") or x.endswith("/.") or x in ("", ".")):
            return None  # Lake opens it as written
        ps = [c for c in x.split("/") if c not in ("", ".")]
        return None if ".." in ps or ".git" in ps or (ps and ps[0] == ".lake") else ps

    def mod_parts(m):
        """A module name's path components, or None for one that is not a
        plain relative path."""
        # As Lake decodes a name in TOML: parsed, or else one component.
        n = require_name(m) if isinstance(m, str) else None
        if n is None:
            return None
        comps = [str(c) for c in n]
        return None if any(c in ("", ".", "..") or "/" in c or "\\" in c for c in comps) else comps
    # Only the keys this repository's dependencies use (and metadata):
    # others (moreLeanArgs, plugins, dynlibs, buildDir ...) can add inputs
    # this check cannot see.
    allowed = {"name", "version", "versionTags", "description", "keywords", "homepage", "license", "licenseFiles",
               "readmeFile", "reservoir", "defaultTargets", "testDriver", "lintDriver", "leanOptions", "srcDir",
               "requiresModuleSystem", "require", "lean_lib", "lean_exe", "input_file", "input_dir"}
    target_keys = {"lean_lib": {"name", "srcDir", "roots", "globs", "leanOptions"},
                   "lean_exe": {"name", "srcDir", "root", "supportInterpreter", "exeName", "leanOptions"},
                   "input_file": {"name", "path", "text"}, "require": {"name", "git", "rev"}}
    for key in ("require", "lean_lib", "lean_exe", "input_file", "input_dir"):
        if key in conf and not (isinstance(conf[key], list) and all(isinstance(t, dict) for t in conf[key])):
            return [f"{where} gives {key} as {conf[key]!r}, not an array of tables"]
    extra = sorted(set(conf) - allowed)
    if extra:
        return [f"{where} sets {extra[0]!r}, a key this check does not know (it could add inputs)"]
    for key, keys in target_keys.items():
        for t in conf.get(key) or []:
            extra = sorted(set(t) - keys) if isinstance(t, dict) else ["(not a table)"]
            if extra:
                return [f"{where} gives a {key} the key {extra[0]!r}, which this check does not know (it could add inputs)"]
    opts = [conf.get("leanOptions")] + [t.get("leanOptions") for k in ("lean_lib", "lean_exe") for t in conf.get(k) or []]
    for o in [o for o in opts if o is not None]:
        if not isinstance(o, dict) or not all(isinstance(v, (bool, int, str)) for v in o.values()):
            return [f"{where} gives leanOptions this check cannot read"]
    pkg_src = parts(conf.get("srcDir", "."))
    if pkg_src is None:
        return [f"{where} gives the input path {conf.get('srcDir')!r}, outside the pinned files"]
    if graph is not None:
        # Where this package's modules are: its srcDir, and each target's under it.
        graph["dirs"][name] = [pkg_src] + [pkg_src + (parts(t.get("srcDir", ".")) or [])
                                          for k in ("lean_lib", "lean_exe") for t in conf.get(k) or [] if isinstance(t, dict)]
        graph["trees"][name] = tree
        graph["libs"][name], graph["exes"][name] = [], []
    for key in ("lean_lib", "lean_exe"):
        tables = conf.get(key)
        for t in tables if isinstance(tables, list) else []:
            if not isinstance(t, dict):
                continue
            src = parts(t.get("srcDir", "."))
            if src is None:
                return [f"{where} gives the input path {t.get('srcDir')!r}, outside the pinned files"]
            if key == "lean_lib":
                mods = t.get("roots", [t.get("name")])
                globs = t.get("globs", [])
                globs = [globs] if isinstance(globs, str) else globs  # Lake takes one glob as a string too
                if not isinstance(mods, list) or not isinstance(globs, list) or not all(isinstance(g, str) for g in globs):
                    return [f"{where} gives a lean_lib's roots or globs this check cannot read"]
                # Lake's Glob.ofString?: NAME, NAME.* or NAME.+, the marker
                # last; anything else with * or + is refused.
                kinds = []
                for g in globs:
                    kind, base = ("and", g[:-2]) if g.endswith(".*") else ("sub", g[:-2]) if g.endswith(".+") else ("one", g)
                    if "*" in base or "+" in base:
                        return [f"{where} gives the lean_lib glob {g!r}, which this check does not read"]
                    kinds.append((kind, base))
                lib = {"src": pkg_src + src, "roots": [], "globs": []}
                if graph is not None:
                    graph["libs"][name].append(lib)
                mods = [("root", m) for m in mods] + kinds
            else:
                mods = [("exe", t.get("root", t.get("name")))]
            for kind, m in mods:
                mp = mod_parts(m)
                if mp is None:
                    return [f"{where} names the module {m!r}, which is not a plain path"]
                if graph is not None:
                    if kind == "exe":
                        graph["exes"][name].append((pkg_src + src, mp))
                    elif kind == "root":
                        lib["roots"].append(mp)
                    else:
                        lib["globs"].append((kind, mp))
                full = pkg_src + src + mp
                if full and full[0] == ".lake" or ".git" in full:
                    return [f"{where} takes the module {m!r} from under .lake or .git, whose files are not pinned"]
    if conf.get("input_dir"):
        return [f"{where} has an input_dir, whose files this check cannot pin"]
    for t in conf.get("input_file") or []:
        ps = parts(t.get("path"), file=True) if isinstance(t, dict) and "path" in t else None
        if ps is None:
            return [f"{where} gives the input path {t.get('path') if isinstance(t, dict) else t!r}, outside the pinned files "
                    "(an input_file needs an explicit relative path)"]
        if tree.get("/".join(ps).encode(), ("",))[0] not in ("100644", "100755"):
            return [f"{name}: the pinned configuration's input file {t.get('path')!r} is not a file of the pinned commit"]
    if known is not None:
        for r in conf.get("require") or []:
            rn = r.get("name") if isinstance(r, dict) else None
            if not isinstance(rn, str) or require_name(rn) not in known:
                return [f"{where} requires {rn!r}, which lake-manifest.json does not lock (run lake update)"]
    return []


def attributes_problems(name, tree):
    """Before Lake checks the pin out: no tracked .gitattributes, which
    could have a smudge filter, ident or eol conversion write other bytes
    than the blobs (a filter such as git-lfs is commonly configured)."""
    attrs = sorted(k for k in tree if k == b".gitattributes" or k.endswith(b"/.gitattributes"))
    if attrs:
        return [f"{name}: the pinned commit has a .gitattributes ({attrs[0].decode(errors='replace')!r}), which could change the bytes its checkout writes"]
    return []


def git_true(v):
    """V as git reads a boolean environment variable (unset or empty: false)."""
    if not v:
        return False
    if v.lower() in ("true", "yes", "on"):
        return True
    if v.lower() in ("false", "no", "off"):
        return False
    try:
        return int(v) != 0
    except ValueError:
        return False  # git refuses the value; read the system file all the same


def local_attributes(d):
    """The first .gitattributes in checkout D's working tree (outside .git
    and .lake/build), tracked or not, or None."""
    for top, dirs, files in os.walk(d):
        if top == d:
            dirs[:] = [x for x in dirs if x != ".git"]
        elif top == os.path.join(d, ".lake"):
            dirs[:] = [x for x in dirs if x != "build"]
        if ".gitattributes" in files:
            return os.path.relpath(os.path.join(top, ".gitattributes"), d)
    return None


def attribute_source_problems(name, d):
    """Attribute sources outside the tree, and conversion without any, in
    the git configuration Lake checks out with (in D)."""
    rc, af = git(d, "config", "--path", "--get", "core.attributesFile")
    xdg = os.environ.get("XDG_CONFIG_HOME") or os.path.join(os.path.expanduser("~"), ".config")
    rc2, info = git(d, "rev-parse", "--git-path", "info/attributes")
    # The system file, where git has one (git var knows it from 2.42).
    rc3, system = git(d, "var", "GIT_ATTR_SYSTEM")
    system = system if rc3 == 0 and system else "/etc/gitattributes"
    if rc == 0 and af or os.path.lexists(os.path.join(xdg, "git", "attributes")) \
            or rc2 == 0 and os.path.lexists(os.path.join(d, info)) \
            or not git_true(os.environ.get("GIT_ATTR_NOSYSTEM")) and os.path.lexists(system):
        return [f"{name}: git has an attributes file outside the tree (core.attributesFile, git/attributes, info/attributes "
                "or the system gitattributes), which could change the bytes a checkout writes"]
    rc, at = git(d, "config", "--get", "attr.tree")
    if rc == 0 and at or os.environ.get("GIT_ATTR_SOURCE"):
        return [f"{name}: attr.tree or GIT_ATTR_SOURCE takes attributes from another tree, which could change the bytes a checkout writes"]
    rc, crlf = git(d, "config", "--type=bool", "--get", "core.autocrlf")
    if rc == 0 and crlf == "true":
        return [f"{name}: core.autocrlf is true, so a checkout would convert line endings"]
    return []


def pin_tree_problems(name, tree, cfg, read=None, before_checkout=True, known=None, batch=None, complete=True, graph=None):
    """The pinned commit's TREE ({path: (mode, oid)}), as Lake will load
    it: no symlink or submodule, and the configuration it selects for CFG
    a regular file, whose source directories are pinned (READ: an
    object's bytes, or None; without READ that is not checked)."""
    problems = []
    odd = sorted(x for x, (mode, _) in tree.items() if mode in ("120000", "160000"))
    if odd:
        problems.append(f"{name}: the pinned commit has a symlink or submodule, {odd[0].decode(errors='replace')!r}")
    lean = os.fsencode(os.path.normpath(cfg + ".lean"))
    # A directory there exists too (ls-tree -r lists only its files), and
    # Lake would select it.
    sel = cfg if lean_ext(cfg) else (cfg + ".lean" if lean in tree or any(k.startswith(lean + b"/") for k in tree) else cfg + ".toml")
    mode, oid = tree.get(os.fsencode(os.path.normpath(sel)), ("", ""))
    if mode not in ("100644", "100755"):
        problems.append(f"{name}: lake-manifest.json's configFile {cfg!r} is not a file of the pinned commit")
    elif read is not None:
        problems += inputs_problems(name, sel, read(oid), tree, known, graph)
    if batch is not None:
        problems += imports_problems(name, tree, batch, complete, graph)
    if before_checkout:
        problems += attributes_problems(name, tree)
    return problems


IMPORT_NAME = re.compile(r"(?:«[^»]*»|[^\s.«»]+)(?:\.(?:«[^»]*»|[^\s.«»]+))*")


def strip_comments(text):
    """Lean source TEXT with its comments (nested /- -/, and -- to the end
    of the line) blanked, outside «» names."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth, i = depth + 1, i + 2
            elif text.startswith("-/", i):
                depth, i = depth - 1, i + 2
            else:
                i += 1
            out.append(" ")
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            out.append(" ")
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        elif text[i] == "«":
            j = text.find("»", i)
            j = len(text) if j < 0 else j + 1
            out.append(text[i:j])
            i = j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def lean_tokens(text):
    """Lean's tokens, as far as a header needs them: names (identifier
    and «» components joined by dots) and other single characters."""
    toks, i, n = [], 0, len(text)

    def ident_char(c):
        return c.isalnum() or c in "_'!?" or c in "₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜ"
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
        elif c == "«" or (ident_char(c) and not c.isdigit()):
            j = i
            while True:
                if j < n and text[j] == "«":
                    k = text.find("»", j)
                    j = n if k < 0 else k + 1
                elif j < n and ident_char(text[j]) and not text[j].isdigit():
                    while j < n and ident_char(text[j]):
                        j += 1
                else:
                    break
                if j + 1 < n and text[j] == "." and (text[j + 1] == "«" or ident_char(text[j + 1]) and not text[j + 1].isdigit()):
                    j += 1
                    continue
                break
            toks.append(text[i:j])
            i = j
        else:
            toks.append(c)
            i += 1
    return toks


def header_imports(text):
    """The modules a Lean file's header imports, as Lean parses it:
    [module] [prelude], then [public|private|meta]* import [all] NAME, one
    name per import, until the first other token."""
    toks = lean_tokens(strip_comments(text))
    i, mods = 0, []
    for kw in ("module", "prelude"):
        if i < len(toks) and toks[i] == kw:
            i += 1
    while i < len(toks):
        j = i
        while j < len(toks) and toks[j] in ("public", "private", "meta"):
            j += 1
        if j >= len(toks) or toks[j] != "import":
            break
        j += 1
        if j < len(toks) and toks[j] == "all":
            j += 1
        if j >= len(toks):
            break
        mods.append(toks[j])
        i = j + 1
    return mods


def imports_problems(name, tree, batch, complete=True, graph=None):
    """Lake makes a path of each imported module's name components: an
    import in a pinned Lean file whose quoted component holds a path
    separator, or is empty, . or .., or which starts at .lake or .git,
    would read a file outside the pinned ones. BATCH: {oid: bytes} for
    oids; with COMPLETE, an unreadable one is a problem (else not read:
    the caller checks it later)."""
    lean = {p: oid for p, (mode, oid) in tree.items() if p.endswith(b".lean") and mode in ("100644", "100755")}
    texts = batch(sorted(set(lean.values())))
    for path, oid in sorted(lean.items()):
        text = texts.get(oid)
        if text is None:
            if complete:
                return [f"{name}: the pinned {path.decode(errors='replace')!r} cannot be read to check its imports"]
            continue
        for mod in header_imports(text.decode("utf-8", "replace")):
            comps = [c[1:-1] if c.startswith("«") else c for c in re.findall(r"«[^»]*»|[^.«»]+", mod)]
            if not comps or any(c in ("", ".", "..") or "/" in c or "\\" in c for c in comps) or comps[0] in (".lake", ".git") \
                    or not re.fullmatch(r"(?:«[^»]*»|[^.«»]+)(?:\.(?:«[^»]*»|[^.«»]+))*", mod):
                return [f"{name}: {path.decode(errors='replace')!r} imports {mod!r}, whose path leaves the pinned files"]
            if graph is not None:
                graph["imports"].append((name, path, mod, comps))
    return []


TOOLCHAIN_ROOTS = ("Init", "Std", "Lean", "Lake")


def workspace_into_graph(root, graph, problems):
    """The workspace's own package (its commit, as "."), when ROOT is a git
    checkout: its targets import the dependencies too. Returns 1 when
    added, else 0. Its configuration's problems go to PROBLEMS."""
    rc, top = git(root, "rev-parse", "--show-toplevel")
    tree = tree_entries(root) if rc == 0 and os.path.realpath(top) == os.path.realpath(root) else None
    ent = (tree or {}).get(b"lakefile.toml")
    if ent is None:
        return 0
    problems += inputs_problems(".", "lakefile.toml", blob_reader(root)(ent[1]), tree, None, graph)
    problems += imports_problems(".", tree, batch_reader(root), True, graph)
    return 1


def new_graph():
    return {"dirs": {}, "trees": {}, "libs": {}, "exes": {}, "imports": []}


_toolchain = {}


def toolchain_modules(root):
    """The modules of the toolchain ROOT's lean-toolchain selects (its
    .olean files), or None when lean cannot say where they are."""
    if root not in _toolchain:
        mods = None
        try:
            r = subprocess.run(["lean", "--print-libdir"], cwd=root, capture_output=True, timeout=600, stdin=subprocess.DEVNULL)
            lib = r.stdout.decode().strip() if r.returncode == 0 else ""
        except (OSError, subprocess.TimeoutExpired):
            lib = ""
        if lib and os.path.isdir(lib):
            mods = set()
            for top, _, files in os.walk(lib):
                for f in files:
                    if f.endswith(".olean"):
                        rel = os.path.relpath(os.path.join(top, f[:-6]), lib)
                        mods.add(tuple(rel.split(os.sep)))
        _toolchain[root] = mods
    return _toolchain[root]


def graph_problems(graph, count, root):
    """With all COUNT packages' pinned trees in GRAPH (and the workspace's
    own, as "."): each module their targets reach (library roots and
    globs, executable roots, then imports, transitively) a module of the
    toolchain, or a module some library of the workspace builds (Lake's
    isLocalModule: under one of its roots, or matched by one of its
    globs) with its source file there. Lean would otherwise take it from
    whatever .olean the search path holds (a stale build), which a clean
    build does not have."""
    if len(graph["trees"]) != count:
        return []
    tool = toolchain_modules(root)
    if tool is None:
        return ["lean --print-libdir failed, so the toolchain's modules are unknown and imports cannot be checked"]
    have = {p: set(t) for p, t in graph["trees"].items()}

    def file(p, src, comps):
        return "/".join(src + comps).encode() + b".lean"

    def matches(kind, base, comps):
        n = len(base)
        return comps[:n] == base and (kind == "and" or kind == "one" and len(comps) == n or kind == "sub" and len(comps) > n)
    imports = {}
    for name, path, mod, comps in graph["imports"]:
        imports.setdefault((name, path), []).append((mod, comps))
    todo = []
    for p in have:
        for src, comps in graph["exes"].get(p, []):
            todo.append((p, file(p, src, comps)))
        for lib in graph["libs"].get(p, []):
            todo += [(p, file(p, lib["src"], r)) for r in lib["roots"]]
            for kind, base in lib["globs"]:
                pre = "/".join(lib["src"] + base).encode()
                todo += [(p, k) for k in have[p] if k.endswith(b".lean") and matches(kind, base, k[:-5].decode(errors="replace")
                         .split("/")[len(lib["src"]):]) and k.startswith(pre)]
    seen = set()
    while todo:
        p, path = todo.pop()
        if (p, path) in seen or path not in have[p]:
            continue
        seen.add((p, path))
        for mod, comps in imports.get((p, path), []):
            if tuple(comps) in tool:
                continue
            hits = [(q, file(q, lib["src"], comps)) for q in have for lib in graph["libs"].get(q, [])
                    if any(comps[:len(r)] == r for r in lib["roots"]) or any(matches(k, b, comps) for k, b in lib["globs"])]
            hits = [(q, f) for q, f in hits if f in have[q]]
            if not hits:
                return [f"{p}: {path.decode(errors='replace')!r} imports {mod!r}, which neither the toolchain nor a library of "
                        "the workspace provides (a stale .olean could)"]
            todo += hits
    return []


def batch_reader(cwd, env=None):
    """{oid: bytes} for OIDS, read with one git cat-file --batch in CWD."""
    def batch(oids):
        if not oids:
            return {}
        stdin = b"".join(o.encode() + b"\n" for o in oids)
        if env is None:
            # This check's read-only git: no lazy fetch, no transport at all.
            rc, out = git(cwd, "cat-file", "--batch", input=stdin, raw=True)
        else:
            r = subprocess.run(["git", "cat-file", "--batch"], cwd=cwd, capture_output=True, input=stdin,
                               env={**env, "GIT_NO_LAZY_FETCH": "1", "GIT_ALLOW_PROTOCOL": ""})
            rc, out = r.returncode, r.stdout
        if rc != 0:
            return {}
        res, i = {}, 0
        while i < len(out):
            nl = out.index(b"\n", i)
            head = out[i:nl].split(b" ")
            if len(head) == 2 and head[1] == b"missing":
                i = nl + 1
                continue
            size = int(head[2])
            res[head[0].decode()] = out[nl + 1:nl + 1 + size]
            i = nl + 1 + size + 1
        return res
    return batch


def blob_reader(d):
    """Objects' bytes from checkout D, without a lazy fetch (None if absent)."""
    def read(oid):
        rc, out = git(d, "cat-file", "blob", oid, raw=True)
        return out if rc == 0 else None
    return read


def public_problems(root, protocols="https"):
    """Each package's locked commit, fetched from its manifest URL with no
    credentials and no configuration (an empty home, no parent repository
    to discover), and its tree as Lake will load it (CI, before the build:
    the policy is public repositories at the pinned commits). PROTOCOLS:
    the transports allowed (the self-test uses file)."""
    pkgs, _, _ = load(root)
    problems = []
    graph = new_graph()
    for p in pkgs:
        url, rev, name = p.get("url"), p.get("rev"), p.get("name")
        cfg = "lakefile" if p.get("configFile") is None else p.get("configFile")
        if not isinstance(url, str) or not isinstance(rev, str) or not isinstance(cfg, str):
            continue
        with tempfile.TemporaryDirectory(prefix="dep-pins-") as home:
            gd = os.path.join(home, "probe.git")
            env = {k: v for k, v in os.environ.items() if not k.startswith(("GIT_", "XDG_", "CURL_")) and k not in ("HOME", "NETRC")}
            env.update({"HOME": home, "XDG_CONFIG_HOME": home, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1",
                        "GIT_TERMINAL_PROMPT": "0", "GIT_ASKPASS": "/bin/false", "SSH_ASKPASS": "/bin/false",
                        "GIT_ALLOW_PROTOCOL": protocols, "GIT_DIR": gd, "GIT_CEILING_DIRECTORIES": home,
                        "GIT_TEMPLATE_DIR": ""})

            def run(*args):
                try:
                    return subprocess.run(["git", *args], cwd=home, env=env, stdin=subprocess.DEVNULL,
                                          capture_output=True, timeout=300).returncode == 0
                except (OSError, subprocess.TimeoutExpired):
                    return False
            if not (run("init", "-q", "--bare", gd) and run("fetch", "-q", "--no-tags", "--depth=1", url, rev)):
                problems.append(f"{name}: the locked commit {rev} cannot be fetched from {redact(url)} without credentials "
                                "(PLAN.md: public repositories)")
                continue
            # A commit, not a tree or a tag (ls-tree takes either).
            t = subprocess.run(["git", "cat-file", "-t", rev], cwd=home, env=env, capture_output=True)
            if t.stdout.strip() != b"commit":
                problems.append(f"{name}: the locked {rev} is not a commit (a {t.stdout.strip().decode(errors='replace') or 'missing object'})")
                continue
            r = subprocess.run(["git", "ls-tree", "-r", "-z", "--full-tree", rev], cwd=home, env=env, capture_output=True)
            tree = {}
            for rec in r.stdout.split(b"\0") if r.returncode == 0 else []:
                if rec:
                    meta, path = rec.split(b"\t", 1)
                    mode, _, oid = meta.decode().split(" ")
                    tree[path] = (mode, oid)
            if r.returncode != 0:
                problems.append(f"{name}: the fetched commit {rev} has no readable tree")
                continue
            def read(oid):
                b = subprocess.run(["git", "cat-file", "blob", oid], cwd=home, env={**env, "GIT_NO_LAZY_FETCH": "1"},
                                   capture_output=True)
                return b.stdout if b.returncode == 0 else None
            problems += pin_tree_problems(name, tree, cfg, read, known={lean_name(q.get("name")) for q in pkgs if isinstance(q.get("name"), str)},
                                          batch=batch_reader(home, env), graph=graph)
    if tomllib is not None:
        problems += graph_problems(graph, len(pkgs) + workspace_into_graph(root, graph, problems), root)
    return problems


def main(argv):
    root = "."
    args = list(argv)
    if args == ["--selftest"]:
        return selftest()
    source_only = public = False
    while args and args[0] in ("--source-only", "--public"):
        source_only |= args[0] == "--source-only"
        public |= args[0] == "--public"
        args = args[1:]
    if len(args) == 2 and args[0] == "--root":
        root = args[1]
    elif args:
        print("usage: dep_pins.py [--source-only] [--public] [--root DIR] | dep_pins.py --selftest", file=sys.stderr)
        return 2
    try:
        problems = check(root, checkouts=not source_only, tests_dir=True)
        if public and not problems:
            problems = public_problems(root)
    except Unreadable as e:
        print(f"dep-pins: {e}", file=sys.stderr)
        return 2
    for p in problems:
        print(f"FAIL dep-pins: {p}")
    if problems:
        return 1
    if tomllib is None:
        print("dep-pins: note: lakefile.toml was not compared with the manifest, nor the dependencies' srcDir read "
              "(needs Python 3.11 tomllib)")
    print("dep-pins: the manifest's sources and pins pass, and the existing checkouts are clean (revisions not checked)" if source_only
          else "dep-pins: every dependency checkout is at its pinned revision")
    return 0


def selftest():
    """Each check, on a scratch root with one git package. The checks run
    without the host's global and system git configuration."""
    isolated = ("LAKE_PKG_URL_MAP", "GIT_TEMPLATE_DIR", "GIT_REPLACE_REF_BASE", "GIT_DEFAULT_HASH", "GIT_ATTR_NOSYSTEM",
                "GIT_ATTR_SOURCE") + ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_COMMON_DIR", "GIT_NAMESPACE")
    saved = {k: v for k, v in os.environ.items() if k.startswith("GIT_CONFIG") or k in isolated}
    for k in saved:
        del os.environ[k]
    # No system attributes either (the dedicated case turns them back on).
    os.environ.update({"GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1", "GIT_ATTR_NOSYSTEM": "1"})
    # No user attributes file (XDG_CONFIG_HOME/git/attributes).
    saved_xdg = os.environ.get("XDG_CONFIG_HOME")
    xdg = tempfile.mkdtemp(prefix="dep-pins-xdg-")
    os.environ["XDG_CONFIG_HOME"] = xdg
    try:
        return selftest_cases()
    finally:
        os.rmdir(xdg)
        if saved_xdg is None:
            del os.environ["XDG_CONFIG_HOME"]
        else:
            os.environ["XDG_CONFIG_HOME"] = saved_xdg
        for k in [k for k in os.environ if k.startswith("GIT_CONFIG") or k in isolated]:
            del os.environ[k]
        os.environ.update(saved)


def selftest_cases():
    fails = 0

    def expect(desc, root, want, toml=False):
        """TOML: the case needs lakefile.toml to be read (Python 3.11)."""
        nonlocal fails
        if toml and tomllib is None:
            print(f"SKIP dep-pins selftest: {desc} (needs Python 3.11 tomllib)")
            return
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
               "GIT_COMMITTER_EMAIL": "t@t", "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1",
               # No system or user attributes (eol conversion would change
               # the fixture's checkouts): HOME and XDG_CONFIG_HOME point
               # at an empty directory.
               "GIT_ATTR_NOSYSTEM": "1", "HOME": os.path.join(root, "home"), "XDG_CONFIG_HOME": os.path.join(root, "home")}
        os.makedirs(os.path.join(root, "home"))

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
                     "inputRev": input_rev or rev, "type": "git", "subDir": None, "configFile": "lakefile.toml",
                     "inherited": False}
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
        expect("a lakefile pin the manifest was not resolved from fails", root, f"lakefile.toml pins {old}", toml=True)
        write(old, lake_rev=new, input_rev=new)
        expect("a commit pin the manifest locks to another commit fails", root, f"pins the commit {new}, lake-manifest.json locks {old}", toml=True)
        write(new, lake_rev="v1", input_rev="v1")
        expect("a tag pin resolved to a commit passes", root, None, toml=True)
        write(new, url="/var/tmp/dep", lake_url="/var/tmp/dep")
        expect("a dependency from a local path fails", root, "not a public GitHub repository")
        write(new, lake_url="https://github.com/t/other")
        expect("a lakefile URL the manifest was not resolved from fails", root, "lakefile.toml takes it from https://github.com/t/other", toml=True)
        write(new, lake_url=gh + ".git")
        expect("a lakefile URL differing only by .git fails (Lake would update from that spelling)", root, "lakefile.toml takes it from", toml=True)
        write(new, lake_rev=new.upper(), input_rev=new.upper(), extra={"rev": old})
        expect("an upper-case commit pin locked to another commit fails", root, f"lake-manifest.json locks {old}", toml=True)
        write(new, lake_rev=new.upper(), input_rev=new.upper())
        expect("an upper-case commit pin locked to that commit passes", root, None, toml=True)
        write(new, extra={"subDir": "sub"})
        expect("a manifest subDir fails", root, "gives a subDir")
        write(new, extra={"configFile": "../../../lakefile.toml"})
        expect("a configFile outside the checkout fails", root, "configFile '../../../lakefile.toml' leaves the checkout")
        write(new, extra={"configFile": "/etc/lakefile.toml"})
        expect("an absolute configFile fails", root, "configFile '/etc/lakefile.toml' leaves the checkout")
        write(new, lake_extra='path = "../dep"\n')
        expect("a requirement with a local path as well as git fails", root, "requires it from a local path", toml=True)
        write(new, extra={"type": "path", "dir": "../dep", "rev": None})
        expect("a path entry in the manifest is a policy failure", root, "not a public GitHub repository")
        os.makedirs(os.path.join(root, "deps"))
        os.rename(os.path.join(root, ".lake", "packages", "Dep"), os.path.join(root, "deps", "Dep"))
        write(new, pkgs_dir=None, lake_head='packagesDir = "deps"\n')
        expect("the lakefile's packagesDir is used when the manifest has none", root, None, toml=True)
        if tomllib is not None:
            got = check(root, tests_dir=True)
            ok = any("the tests read the dependencies from .lake/packages" in x for x in got)
            print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: the gate refuses a packagesDir the tests do not read" + ("" if ok else f" (got {got})"))
            fails += not ok
        for pd, want in ((".lake/anchor/../packages", False), ("/.lake/packages", False), ("./.lake/packages/", True)):
            write(new, pkgs_dir=pd)
            got = check(root, checkouts=False, tests_dir=True)
            ok = (not any("the tests read" in x for x in got)) == want
            print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: the gate {'accepts' if want else 'refuses'} the packagesDir {pd!r}" + ("" if ok else f" (got {got})"))
            fails += not ok
        write(new, pkgs_dir=None, lake_head='packagesDir = "deps"\n')
        with open(os.path.join(root, "deps", "Dep", "A.lean"), "w") as f:
            f.write("def a := 9\n")
        expect("a change in the lakefile's packagesDir checkout fails", root, "has local changes", toml=True)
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
        with open(os.path.join(pkg, "Z"), "w") as fh:
            fh.write("x")
        g("add", "Z")
        g("commit", "-qm", "Z")
        write(git(pkg, "rev-parse", "HEAD")[1], extra={"configFile": "Z"})
        expect("an extensionless configFile with only a tracked NAME fails", root, "is not a file of the pinned commit")
        g("reset", "-q", "--hard", new)
        with open(os.path.join(pkg, "lakefile.lean"), "w") as fh:
            fh.write("-- x\n")
        g("add", "lakefile.lean")
        g("rm", "-q", "--cached", "lakefile.toml")
        with open(os.path.join(pkg, ".gitignore"), "a") as fh:
            fh.write("/lakefile.toml\n")
        g("add", ".gitignore")
        g("commit", "-qm", "lean config")
        # lakefile.toml is now an ignored local file next to the tracked
        # lakefile.lean: selecting it would fail the check.
        write(git(pkg, "rev-parse", "HEAD")[1], extra={"configFile": "lakefile"})
        expect("an extensionless configFile selects a tracked NAME.lean over an ignored NAME.toml (refused as Lean)", root, "'lakefile.lean' is Lean")
        got = check(root, checkouts=False)
        ok = any("'lakefile.lean' is Lean" in x for x in got) and not any("local 'lakefile.toml'" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only, at the pin, also takes only the selected NAME.lean" + ("" if ok else f" (got {got})"))
        fails += not ok
        g("reset", "-q", "--hard", new)
        with open(os.path.join(pkg, ".gitignore"), "a") as fh:
            fh.write("/lakefile.lean\n/local.toml\n")
        g("commit", "-qam", "ignore a local lakefile.lean")
        pinned = git(pkg, "rev-parse", "HEAD")[1]
        os.symlink("no-such-file", os.path.join(pkg, "lakefile.lean"))
        write(pinned, extra={"configFile": "lakefile"})
        got = check(root)  # the ignored link itself is refused, as an ignored Lean file
        ok = got != [] and not any("configFile" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: a dangling ignored NAME.lean falls back to the tracked NAME.toml" + ("" if ok else f" (got {got})"))
        fails += not ok
        os.remove(os.path.join(pkg, "lakefile.lean"))
        with open(os.path.join(pkg, "lakefile.lean"), "w") as fh:
            fh.write("-- local\n")
        g("checkout", "-q", pinned)
        got = check(root, checkouts=False)
        ok = any("configFile 'lakefile': the checkout has a local 'lakefile.lean'" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses an ignored NAME.lean that a cached checkout at its pin would load" + ("" if ok else f" (got {got})"))
        fails += not ok
        os.remove(os.path.join(pkg, "lakefile.lean"))
        g("checkout", "-q", new)
        os.symlink("lakefile.toml", os.path.join(pkg, "local.toml"))
        write(pinned, extra={"configFile": "local.toml"})
        expect("a configFile that is an ignored link to a tracked file fails", root, "configFile 'local.toml' is not a file of the pinned commit")
        os.remove(os.path.join(pkg, "local.toml"))
        os.makedirs(os.path.join(pkg, ".lake", "x"), exist_ok=True)
        with open(os.path.join(pkg, ".lake", "lakefile.toml"), "w") as fh:
            fh.write('name = "local"\n')
        os.symlink(".lake", os.path.join(pkg, "local"))
        write(pinned, extra={"configFile": "local/lakefile.toml"})
        expect("a configFile whose path goes through a local link fails", root, "is not a file of the pinned commit")
        os.remove(os.path.join(pkg, "local"))
        write(pinned.upper())
        expect("an upper-case locked rev of the checked-out commit fails (Lake would fetch)", root, "not a commit")
        g("config", "core.ignoreCase", "true")
        with open(os.path.join(pkg, "a.lean"), "w") as fh:
            fh.write("def b := 1\n")
        write(pinned)
        expect("an untracked a.lean beside a tracked A.lean fails under core.ignoreCase", root, "untracked files (1, first: 'a.lean')")
        os.remove(os.path.join(pkg, "a.lean"))
        g("config", "--unset", "core.ignoreCase")
        g("reset", "-q", "--hard", new)
        write(new)
        with open(os.path.join(pkg, "B C .lean"), "w") as fh:
            fh.write("x")
        expect("an untracked file whose name has spaces fails", root, "untracked files (1, first: 'B C .lean')")
        os.remove(os.path.join(pkg, "B C .lean"))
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
        expect("a requirement with a subDir fails", root, "requirement sets subDir", toml=True)
        os.symlink("/etc/hostname", os.path.join(pkg, "cfg.toml"))
        write(new, extra={"configFile": "cfg"})
        expect("an extensionless configFile whose .toml leaves the checkout fails", root, "configFile 'cfg' is not a NAME.lean or NAME.toml inside the checkout")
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
        write(new, url=gh + ".git", lake_url=gh + ".git")
        g("config", "url./var/tmp/mirror.git.insteadOf", gh + ".git")
        expect("a rewrite of only the manifest's .git spelling fails", root, "git rewrites lake-manifest.json's URL")
        g("config", "--remove-section", "url./var/tmp/mirror.git")
        expect("an origin spelled differently from the manifest (Lake would reset it) fails", root, "the checkout fetches from https://github.com/t/dep, lake-manifest.json from https://github.com/t/dep.git")
        g("remote", "set-url", "origin", gh + ".git")
        expect("the .git spelling passes once that rewrite is gone and origin matches", root, None)
        g("remote", "set-url", "origin", gh)
        g("config", "url.https://user:s3cret@example.com/.insteadOf", gh)
        got = check(root)
        ok = any("***@" in x for x in got) and not any("s3cret" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: a rewrite to a URL with credentials is reported, redacted" + ("" if ok else f" (got {got})"))
        fails += not ok
        g("config", "--remove-section", "url.https://user:s3cret@example.com/")
        write(new, url="https://u:s3cret@github.com/t/dep", lake_url="https://u:s3cret@github.com/t/dep")
        got = check(root)
        ok = bool(got) and not any("s3cret" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: a rejected manifest URL with credentials is redacted" + ("" if ok else f" (got {got})"))
        fails += not ok
        write(new)
        g("config", f"remote.{gh}.url", "/var/tmp/elsewhere")
        expect("a remote named like the manifest URL is not taken for a rewrite", root, None)
        g("config", "--remove-section", f"remote.{gh}")
        g("config", "remote.dep-pins-probe.url", "/var/tmp/elsewhere")
        expect("an existing remote named dep-pins-probe does not disturb the probe", root, None)
        g("config", "--remove-section", "remote.dep-pins-probe")
        os.makedirs(os.path.join(root, "https:", "github.com", "t"))
        os.symlink("/no/such/target", os.path.join(root, "https:", "github.com", "t", "dep"))
        expect("a dangling link at the URL's local spelling is not a local source", root, None)
        subprocess.run(["rm", "-rf", os.path.join(root, "https:")], check=True)
        open(os.path.join(pkg, "E"), "w").close()
        g("add", "E")
        g("commit", "-qm", "empty file")
        withe = git(pkg, "rev-parse", "HEAD")[1]
        g("rm", "-q", "--cached", "E")
        g("add", "-N", "E")
        write(withe)
        expect("an intent-to-add entry masking a staged deletion fails", root, "index differs from HEAD")
        g("reset", "-q", "--hard", new)
        if os.path.exists(os.path.join(pkg, "E")):
            os.remove(os.path.join(pkg, "E"))
        for c in ("", "sub/."):
            write(new, extra={"configFile": c})
            expect(f"a configFile {c!r} with no file name fails", root, "is not a NAME.lean or NAME.toml")
        for c in ("lakefile.md", "cfgdir/"):
            write(new, extra={"configFile": c})
            got = check(root, checkouts=False)
            ok = any("is not a NAME.lean or NAME.toml" in x for x in got)
            print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses the configFile {c!r}" + ("" if ok else f" (got {got})"))
            fails += not ok
        write(new, extra={"configFile": "sub/.."})
        expect("a configFile 'sub/..' fails", root, "configFile 'sub/..' leaves the checkout")
        write(new, extra={"scope": None})
        expect("a null scope (Lake's default) passes", root, None)
        write(new, extra={"inherited": True})
        expect("a direct requirement whose manifest entry is inherited fails", root, "marks it inherited", toml=True)
        ok = "s3cret" not in redact("foo::https://u:s3cret@example.com/x") and redact("https://github.com/t/dep") == "https://github.com/t/dep"
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: credentials in a HELPER::URL are redacted")
        fails += not ok
        write(new, url=pkg, lake_url=pkg)
        got = public_problems(root)
        ok = any("cannot be fetched from" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --public refuses a source that is not public HTTPS (a local repository)" + ("" if ok else f" (got {got})"))
        fails += not ok
        os.environ["LAKE_PKG_URL_MAP"] = ""
        try:
            expect("a set but empty LAKE_PKG_URL_MAP fails", root, "LAKE_PKG_URL_MAP")
        finally:
            del os.environ["LAKE_PKG_URL_MAP"]
        write(new, url="https://github.com/t/dep?token=s3cret", lake_url="https://github.com/t/dep?token=s3cret")
        got = check(root)
        ok = bool(got) and not any("s3cret" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: a token in a rejected URL's query is redacted" + ("" if ok else f" (got {got})"))
        fails += not ok
        write(new, extra={"subDir": None})
        subprocess.run(["mv", pkg, pkg + ".away"], check=True)
        ok = check(root, checkouts=False) == [] and any("is absent" in x for x in check(root))
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only passes with no checkouts, the full check does not")
        fails += not ok
        write(new, url="/var/tmp/dep", lake_url="/var/tmp/dep")
        ok = any("not a public GitHub repository" in x for x in check(root, checkouts=False))
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses a local-path source")
        fails += not ok

        def expect_source_only(desc, want):
            nonlocal fails
            got = check(root, checkouts=False)
            ok = any(want in x for x in got)
            print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only {desc}" + ("" if ok else f" (got {got})"))
            fails += not ok
        write(new)
        os.symlink(pkg + ".away", pkg)
        expect_source_only("refuses a package directory that is a link", "is a link")
        os.remove(pkg)
        pkgs = os.path.join(root, ".lake", "packages")
        os.rename(pkgs, pkgs + ".real")
        os.symlink(pkgs + ".real", pkgs)
        os.rename(pkgs + ".real/Dep.away", pkgs + ".real/Dep")
        expect_source_only("refuses a packages directory that is a link", "is a link")
        os.rename(pkgs + ".real/Dep", pkgs + ".real/Dep.away")
        os.remove(pkgs)
        os.rename(pkgs + ".real", pkgs)
        for k, v, want in (("GIT_DEFAULT_HASH", "sha256", "GIT_DEFAULT_HASH is set"),):
            os.environ[k] = v
            try:
                expect_source_only(f"refuses {k}={v}", want)
            finally:
                del os.environ[k]
        os.environ["GIT_CONFIG_COUNT"] = "1"
        os.environ["GIT_CONFIG_KEY_0"] = "init.defaultObjectFormat"
        os.environ["GIT_CONFIG_VALUE_0"] = "sha256"
        try:
            # Only where git honours the setting (2.43, CI's, does not).
            with tempfile.TemporaryDirectory() as probe:
                honoured = git(probe, "init", "-q")[0] == 0 and git(probe, "rev-parse", "--show-object-format")[1] == "sha256"
            if honoured:
                expect_source_only("refuses a SHA-256 default for a fresh checkout", "object format 'sha256'")
            else:
                print("SKIP dep-pins selftest: --source-only refuses a SHA-256 default for a fresh checkout (this git ignores init.defaultObjectFormat)")
        finally:
            for k in ("GIT_CONFIG_COUNT", "GIT_CONFIG_KEY_0", "GIT_CONFIG_VALUE_0"):
                del os.environ[k]
        with open(pkg, "w") as fh:
            fh.write("x")
        expect_source_only("refuses a file where the package directory goes", "is not a directory")
        os.remove(pkg)
        os.makedirs(os.path.join(pkg, "left"))
        with open(os.path.join(pkg, "left", "lakefile.toml"), "w") as fh:
            fh.write('name = "left"\n')
        expect_source_only("refuses a package directory with files but no .git", "has files but no .git")
        subprocess.run(["rm", "-rf", pkg], check=True)
        for k in ("GIT_DIR", "GIT_WORK_TREE"):
            os.environ[k] = os.path.join(root, "elsewhere")
            try:
                expect_source_only(f"refuses an inherited {k}", f"{k} is set")
            finally:
                del os.environ[k]
        os.environ["GIT_CONFIG_COUNT"] = "1"
        os.environ["GIT_CONFIG_KEY_0"] = "remote.origin.vcs"
        os.environ["GIT_CONFIG_VALUE_0"] = "helper"
        try:
            expect_source_only("refuses a remote helper a fresh checkout's origin would use", "remote.origin.vcs")
        finally:
            for k in ("GIT_CONFIG_COUNT", "GIT_CONFIG_KEY_0", "GIT_CONFIG_VALUE_0"):
                del os.environ[k]
        for k, v, want in (("GIT_REPLACE_REF_BASE", "refs/other/", "GIT_REPLACE_REF_BASE is set"),
                           ("GIT_CONFIG_GLOBAL", "gitconfig", "GIT_CONFIG_GLOBAL is relative"),
                           ("GIT_CONFIG_SYSTEM", "sysconfig", "GIT_CONFIG_SYSTEM is relative")):
            saved_v = os.environ.get(k)
            os.environ[k] = v
            try:
                expect_source_only(f"refuses {k}={v}", want)
            finally:
                if saved_v is None:
                    del os.environ[k]
                else:
                    os.environ[k] = saved_v
        for r in ("main", new[:12], new.upper()):
            write(r)
            expect_source_only(f"refuses the locked rev {r!r}", "not a commit")
        write(new, extra={"configFile": "../x/lakefile.toml"})
        expect_source_only("refuses a configFile outside the checkout", "leaves the checkout")
        write(new)
        os.environ["GIT_CONFIG_COUNT"] = "1"
        os.environ["GIT_CONFIG_KEY_0"] = "url./var/tmp/mirror/.insteadOf"
        os.environ["GIT_CONFIG_VALUE_0"] = "https://github.com/t/"
        try:
            expect_source_only("refuses an insteadOf rewrite of the manifest URL", "git rewrites lake-manifest.json's URL")
        finally:
            for k in ("GIT_CONFIG_COUNT", "GIT_CONFIG_KEY_0", "GIT_CONFIG_VALUE_0"):
                del os.environ[k]
        os.environ["GIT_CONFIG_COUNT"] = "1"
        os.environ["GIT_CONFIG_KEY_0"] = "includeIf.gitdir:**/.lake/packages/**.path"
        os.environ["GIT_CONFIG_VALUE_0"] = "/var/tmp/no-such-config"
        try:
            expect_source_only("refuses a conditional include with no checkout", "conditional include")
            os.makedirs(pkg)  # an interrupted initialization: no .git, so Lake initializes it
            expect_source_only("refuses a conditional include with an empty package directory", "conditional include")
            os.rmdir(pkg)
            os.environ["GIT_CONFIG_KEY_0"] = "includeIf.hasconfig:remote.*.url:https://u:s3cret@example.com/**.path"
            got = check(root, checkouts=False)
            ok = any("includeIf.hasconfig:..." in x for x in got) and not any("s3cret" in x for x in got)
            print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only reports a conditional include by its kind only" + ("" if ok else f" (got {got})"))
            fails += not ok
        finally:
            for k in ("GIT_CONFIG_COUNT", "GIT_CONFIG_KEY_0", "GIT_CONFIG_VALUE_0"):
                del os.environ[k]
        tmpl = os.path.join(root, "template")
        os.makedirs(tmpl)
        with open(os.path.join(tmpl, "config"), "w") as fh:
            fh.write('[url "/var/tmp/mirror/"]\n\tinsteadOf = https://github.com/t/\n')
        os.environ["GIT_TEMPLATE_DIR"] = tmpl
        try:
            expect_source_only("refuses a rewrite a fresh checkout gets from GIT_TEMPLATE_DIR", "git rewrites lake-manifest.json's URL")
        finally:
            del os.environ["GIT_TEMPLATE_DIR"]
        os.environ["GIT_CONFIG_COUNT"] = "1"
        os.environ["GIT_CONFIG_KEY_0"] = "init.templateDir"
        os.environ["GIT_CONFIG_VALUE_0"] = tmpl
        try:
            expect_source_only("refuses a rewrite a fresh checkout gets from init.templateDir", "git rewrites lake-manifest.json's URL")
        finally:
            for k in ("GIT_CONFIG_COUNT", "GIT_CONFIG_KEY_0", "GIT_CONFIG_VALUE_0"):
                del os.environ[k]
        os.makedirs(os.path.join(tmpl, "info"))
        with open(os.path.join(tmpl, "info", "grafts"), "w") as fh:
            fh.write(new + "\n")
        os.remove(os.path.join(tmpl, "config"))
        os.environ["GIT_TEMPLATE_DIR"] = tmpl
        try:
            expect_source_only("refuses grafts a fresh checkout gets from its template", "info/grafts")
        finally:
            del os.environ["GIT_TEMPLATE_DIR"]
        os.remove(os.path.join(tmpl, "info", "grafts"))
        os.makedirs(os.path.join(tmpl, "objects", "info"))
        with open(os.path.join(tmpl, "objects", "info", "alternates"), "w") as fh:
            fh.write("/var/tmp/elsewhere/objects\n")
        os.environ["GIT_TEMPLATE_DIR"] = tmpl
        try:
            expect_source_only("refuses alternates a fresh checkout gets from its template", "borrows objects")
        finally:
            del os.environ["GIT_TEMPLATE_DIR"]
        subprocess.run(["rm", "-rf", os.path.join(tmpl, "objects")], check=True)
        with open(os.path.join(tmpl, "config"), "w") as fh:
            fh.write(f"[core]\n\tworktree = {os.path.join(root, 'elsewhere')}\n")
        os.makedirs(os.path.join(root, "elsewhere"), exist_ok=True)
        os.environ["GIT_TEMPLATE_DIR"] = tmpl
        try:
            expect_source_only("refuses a core.worktree a fresh checkout gets from its template", "work tree would be")
        finally:
            del os.environ["GIT_TEMPLATE_DIR"]
        os.remove(os.path.join(tmpl, "config"))
        os.makedirs(os.path.join(tmpl, "hooks"))
        with open(os.path.join(tmpl, "hooks", "post-checkout"), "w") as fh:
            fh.write("#!/bin/sh\n")
        os.chmod(os.path.join(tmpl, "hooks", "post-checkout"), 0o755)
        os.environ["GIT_TEMPLATE_DIR"] = tmpl
        try:
            expect_source_only("refuses a hook a fresh checkout gets from its template", "active hook")
        finally:
            del os.environ["GIT_TEMPLATE_DIR"]
        subprocess.run(["rm", "-rf", os.path.join(tmpl, "hooks")], check=True)
        with open(os.path.join(tmpl, "config"), "w") as fh:
            fh.write('[remote "origin"]\n\turl = /var/tmp/mirror\n')
        os.environ["GIT_TEMPLATE_DIR"] = tmpl
        try:
            expect_source_only("refuses a template that defines origin", "git remote add origin fails")
        finally:
            del os.environ["GIT_TEMPLATE_DIR"]
        with open(os.path.join(tmpl, "config"), "w") as fh:
            fh.write("[include]\n\tpath = rewrites\n")
        os.environ["GIT_TEMPLATE_DIR"] = tmpl
        try:
            expect_source_only("refuses an include in the template's config", "template config has an include")
        finally:
            del os.environ["GIT_TEMPLATE_DIR"]
        os.environ["GIT_TEMPLATE_DIR"] = "template"
        try:
            expect_source_only("refuses a relative GIT_TEMPLATE_DIR", "is relative")
        finally:
            del os.environ["GIT_TEMPLATE_DIR"]
        os.environ["GIT_CONFIG_COUNT"] = "2"
        os.environ["GIT_CONFIG_KEY_0"] = "init.templateDir"
        os.environ["GIT_CONFIG_VALUE_0"] = "template"
        os.environ["GIT_CONFIG_KEY_1"] = "remote.mirror.promisor"
        os.environ["GIT_CONFIG_VALUE_1"] = "true"
        try:
            expect_source_only("refuses a relative init.templateDir", "is relative")
            expect_source_only("refuses a promisor a fresh checkout would inherit", "promisor remote other than origin")
        finally:
            for k in ("GIT_CONFIG_COUNT", "GIT_CONFIG_KEY_0", "GIT_CONFIG_VALUE_0", "GIT_CONFIG_KEY_1", "GIT_CONFIG_VALUE_1"):
                del os.environ[k]
        subprocess.run(["rm", "-rf", tmpl], check=True)
        # The workspace's own configuration is not a new checkout's.
        subprocess.run(["git", "-C", root, "init", "-q"], check=True, env=env)
        subprocess.run(["git", "-C", root, "config", "url./var/tmp/mirror/.insteadOf", "https://github.com/t/"], check=True, env=env)
        write(new)
        subprocess.run(["git", "-C", root, "add", "lake-manifest.json"], check=True, env=env)
        subprocess.run(["git", "-C", root, "commit", "-qm", "lock"], check=True, env=env)
        got = check(root, checkouts=False)
        ok = got == []
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only ignores the workspace's local rewrite for a fresh checkout" + ("" if ok else f" (got {got})"))
        fails += not ok
        subprocess.run(["rm", "-rf", os.path.join(root, ".git")], check=True)
        write(new)
        ok = check(root, checkouts=False) == []
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only passes again once those are gone")
        fails += not ok
        subprocess.run(["mv", pkg + ".away", pkg], check=True)
        write(new, extra={"scope": 3})
        expect("a manifest with a numeric scope is reported", root, "unreadable: cannot read lake-manifest.json")
        write(new, extra={"manifestFile": 1})
        expect("a manifest with a numeric manifestFile is reported", root, "unreadable: cannot read lake-manifest.json")
        write(new)
        with open(os.path.join(root, "lake-manifest.json")) as fh:
            m = json.load(fh)
        m["version"] = "1.4.0"
        with open(os.path.join(root, "lake-manifest.json"), "w") as fh:
            json.dump(m, fh)
        expect("a manifest of a later minor version 1.4.0 is read", root, None)
        write(new)
        with open(os.path.join(root, "lakefile.toml"), "w") as fh:
            fh.write('name = "t"\n')
        expect("a direct manifest entry the lakefile no longer requires fails", root, "lakefile.toml no longer requires it", toml=True)
        write(new, extra={"inherited": True})
        with open(os.path.join(root, "lakefile.toml"), "w") as fh:
            fh.write('name = "t"\n')
        expect("an inherited manifest entry needs no requirement", root, None, toml=True)
        write(new, url="https://github.com/", lake_url="https://github.com/")
        expect("a GitHub URL with no repository fails", root, "not a public GitHub repository")
        os.makedirs(os.path.join(pkg, "cfgdir"))
        with open(os.path.join(pkg, "cfgdir", ".toml"), "w") as fh:
            fh.write("x")
        g("add", "cfgdir/.toml")
        g("commit", "-qm", "odd config")
        odd = git(pkg, "rev-parse", "HEAD")[1]
        for c in ("cfgdir/", "cfgdir/.toml", "lakefile.md"):
            write(odd, extra={"configFile": c})
            expect(f"a configFile {c!r} Lake would not load fails", root, f"configFile {c!r} is not a")
        with open(os.path.join(pkg, "..toml"), "w") as fh:
            fh.write('name = "Dep"\n')
        g("add", "..toml")
        g("commit", "-qm", "dotdot config")
        write(git(pkg, "rev-parse", "HEAD")[1], extra={"configFile": "..toml"})
        expect("a tracked ..toml config (explicit, as Lake reads it) passes", root, None)
        write(git(pkg, "rev-parse", "HEAD")[1], extra={"configFile": None})
        expect("a null configFile is Lake's default lakefile", root, None)
        with open(os.path.join(pkg, ".dep.toml"), "w") as fh:
            fh.write('name = "Dep"\n')
        g("add", ".dep.toml")
        g("commit", "-qm", "dot config")
        write(git(pkg, "rev-parse", "HEAD")[1], extra={"configFile": ".dep.toml"})
        expect("a tracked dot-prefixed .dep.toml config passes", root, None)
        # A tracked directory replaced by an ignored link to a copy that
        # holds an extra module.
        os.makedirs(os.path.join(pkg, "Src"))
        with open(os.path.join(pkg, "Src", "M.lean"), "w") as fh:
            fh.write("def m := 1\n")
        with open(os.path.join(pkg, ".gitignore"), "a") as fh:
            fh.write("/Src\n")
        g("add", "-f", "Src/M.lean", ".gitignore")
        g("commit", "-qm", "Src")
        withsrc = git(pkg, "rev-parse", "HEAD")[1]
        os.makedirs(os.path.join(pkg, ".lake", "build", "copy"))
        with open(os.path.join(pkg, ".lake", "build", "copy", "M.lean"), "w") as fh:
            fh.write("def m := 1\n")
        with open(os.path.join(pkg, ".lake", "build", "copy", "Extra.lean"), "w") as fh:
            fh.write("def e := 1\n")
        subprocess.run(["rm", "-rf", os.path.join(pkg, "Src")], check=True)
        os.symlink(".lake/build/copy", os.path.join(pkg, "Src"))
        write(withsrc)
        expect("a tracked directory replaced by a link fails", root, "has local changes")
        os.remove(os.path.join(pkg, "Src"))
        g("reset", "-q", "--hard", new)
        write(new)
        os.makedirs(os.path.join(root, "https:", "github.com", "t", "dep"))
        expect("a manifest URL that is also a local path fails", root, "also names a local path")
        subprocess.run(["rm", "-rf", os.path.join(root, "https:")], check=True)
        g("reset", "-q", "--hard", new)
        write(new)
        g("config", "url./var/tmp/local/.insteadOf", "https://github.com/t/")
        expect("an insteadOf rewrite of the checkout's origin fails", root, "the checkout fetches from /var/tmp/local/dep")
        got = check(root, checkouts=False)
        ok = any("git rewrites lake-manifest.json's URL" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses a rewrite in an existing checkout's configuration" + ("" if ok else f" (got {got})"))
        fails += not ok
        g("config", "--remove-section", "url./var/tmp/local/")
        alt = os.path.join(pkg, git(pkg, "rev-parse", "--git-path", "objects/info/alternates")[1])
        with open(alt, "w") as fh:
            fh.write("/var/tmp/elsewhere/objects\n")
        expect("a checkout borrowing objects (alternates) fails", root, "borrows objects")
        got = check(root, checkouts=False)
        ok = any("borrows objects" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses a cached checkout's alternates" + ("" if ok else f" (got {got})"))
        fails += not ok
        os.remove(alt)
        # A linked worktree of another checkout in the package's place.
        os.rename(pkg, pkg + ".main")
        subprocess.run(["git", "-C", pkg + ".main", "worktree", "add", "-q", "--detach", pkg, new], check=True, env=env,
                       capture_output=True)
        expect("a linked worktree in the package's place fails", root, "is not its own .git directory")
        got = check(root, checkouts=False)
        ok = any("is not its own .git directory" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses a cached linked worktree" + ("" if ok else f" (got {got})"))
        fails += not ok
        subprocess.run(["git", "-C", pkg + ".main", "worktree", "remove", "--force", pkg], check=True, env=env)
        subprocess.run(["git", "-C", pkg + ".main", "worktree", "prune"], check=True, env=env)
        os.rename(pkg + ".main", pkg)
        expect("the checkout passes once the worktree is gone", root, None)
        os.rename(os.path.join(pkg, ".git"), os.path.join(root, "dep.git"))
        os.symlink(os.path.join(root, "dep.git"), os.path.join(pkg, ".git"))
        expect("a checkout whose .git is a link fails", root, ".git is a link")
        os.remove(os.path.join(pkg, ".git"))
        os.rename(os.path.join(root, "dep.git"), os.path.join(pkg, ".git"))
        with tempfile.TemporaryDirectory() as s256:
            if subprocess.run(["git", "init", "-q", "--object-format=sha256", s256], env=env, capture_output=True).returncode == 0:
                got = gitdir_problems("S", s256)
                ok = any("object format 'sha256'" in x for x in got)
                print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: a SHA-256 checkout is refused" + ("" if ok else f" (got {got})"))
                fails += not ok
            else:
                print("SKIP dep-pins selftest: a SHA-256 checkout is refused (this git has no SHA-256)")
        with open(os.path.join(pkg, "lakefile.toml"), "a") as fh:
            fh.write('srcDir = ".lake/generated"\n')
        g("commit", "-qam", "srcDir under .lake")
        sd = git(pkg, "rev-parse", "HEAD")[1]
        write(sd)
        expect("a configuration with a srcDir under .lake fails", root, "gives the input path '.lake/generated'", toml=True)
        for desc, extra_toml in (("an absolute srcDir", "srcDir = '/var/tmp/src'\n"),
                                 ("a target's srcDir outside the checkout", "[[lean_lib]]\nname = \"L\"\nsrcDir = \"../x\"\n"),
                                 ("a literal-string srcDir under .lake/build", "srcDir = './.lake/build/x'\n")):
            g("reset", "-q", "--hard", new)
            with open(os.path.join(pkg, "lakefile.toml"), "a") as fh:
                fh.write(extra_toml)
            g("commit", "-qam", desc)
            write(git(pkg, "rev-parse", "HEAD")[1])
            expect(f"{desc} fails", root, "gives the input path", toml=True)
        for desc, extra_toml, want in (
                ("an absolute input_file path", "[[input_file]]\nname = \"i\"\npath = \"/etc/hosts\"\n", "gives the input path '/etc/hosts'"),
                ("an input_file the pinned commit lacks", "[[input_file]]\nname = \"i\"\npath = \"data/missing.txt\"\n", "input file 'data/missing.txt' is not a file"),
                ("an input_file with no explicit path", "[[input_file]]\nname = \"gen.txt\"\n", "needs an explicit relative path"),
                ("an input_file path with a backslash", "[[input_file]]\nname = \"i\"\npath = 'data\\\\A.lean'\n", "outside the pinned files"),
                ("an input_dir", "[[input_dir]]\nname = \"d\"\npath = \".\"\n", "has an input_dir"),
                ("a lean_lib root under .lake through a quoted module name", "[[lean_lib]]\nname = \"L\"\nroots = [\"«.lake».build.X\"]\n", "takes the module '«.lake».build.X' from under .lake"),
                ("a lean_lib glob with a path in a component", "[[lean_lib]]\nname = \"L\"\nglobs = [\"«a/b».+\"]\n", "which is not a plain path"),
                ("a lean_exe root under .lake", "[[lean_exe]]\nname = \"E\"\nroot = \"«.lake».Main\"\n", "from under .lake"),
                ("an input_file path with a trailing slash", "[[input_file]]\nname = \"i\"\npath = \"A.lean/\"\n", "outside the pinned files"),
                ("a require that is not an array of tables", "require = 1\n", "gives require as 1, not an array of tables"),
                ("a lean_lib that is false", "lean_lib = false\n", "gives lean_lib as False"),
                ("a glob with a marker before its end", "[[lean_lib]]\nname = \"L\"\nglobs = [\"A.+.«.lake»\"]\n", "which this check does not read"),
                ("a glob that is not canonical", "[[lean_lib]]\nname = \"L\"\nglobs = [\"A.*x\"]\n", "which this check does not read"),
                ("a moreLeanArgs", "moreLeanArgs = [\"--plugin=/var/tmp/p.so\"]\n", "sets 'moreLeanArgs', a key this check does not know"),
                ("a lean_lib with plugins", "[[lean_lib]]\nname = \"L\"\nplugins = [\"x\"]\n", "gives a lean_lib the key 'plugins'"),
                ("a requirement from a local path", "[[require]]\nname = \"Dep\"\npath = \"../x\"\n", "gives a require the key 'path'"),
                ("a srcDir under .git", "srcDir = \".git/src\"\n", "gives the input path '.git/src'"),
                ("a lean_exe root under .git", "[[lean_exe]]\nname = \"E\"\nroot = \"«.git».Main\"\n", "from under .lake or .git"),
                ("a leanOptions table that is not options", "leanOptions = {x = [1]}\n", "leanOptions this check cannot read"),
                ("a requirement the lockfile lacks", "[[require]]\nname = \"Missing\"\ngit = \"https://github.com/t/missing\"\nrev = \"main\"\n", "requires 'Missing', which lake-manifest.json does not lock")):
            g("reset", "-q", "--hard", new)
            with open(os.path.join(pkg, "lakefile.toml"), "a") as fh:
                fh.write(extra_toml)
            g("commit", "-qam", desc)
            write(git(pkg, "rev-parse", "HEAD")[1])
            expect(f"{desc} fails", root, want, toml=True)
        g("reset", "-q", "--hard", new)
        with open(os.path.join(pkg, "lakefile.toml"), "a") as fh:
            fh.write('[[input_file]]\nname = "i"\npath = "A.lean"\n[[lean_lib]]\nname = "L"\nroots = ["A"]\nglobs = ["A.+"]\n'
                     '[[lean_lib]]\nname = "M"\nglobs = "A.*"\n[[lean_exe]]\nname = "my-tool"\nsupportInterpreter = true\n'
                     'leanOptions = {autoImplicit = false}\n'
                     '[[require]]\nname = "Dep"\ngit = "https://github.com/t/dep"\nrev = "main"\n')
        g("commit", "-qam", "inputs inside")
        write(git(pkg, "rev-parse", "HEAD")[1])
        expect("an input_file, module roots and a locked requirement of the pinned commit pass", root, None, toml=True)
        g("reset", "-q", "--hard", new)
        with open(os.path.join(pkg, "lakefile.toml"), "a") as fh:
            fh.write('srcDir = "Src"\n[[lean_lib]]\nname = "L"\nsrcDir = "."\n')
        g("commit", "-qam", "srcDir inside")
        write(git(pkg, "rev-parse", "HEAD")[1])
        expect("srcDirs inside the checkout pass", root, None, toml=True)
        g("reset", "-q", "--hard", new)
        write(new)
        os.rename(os.path.join(pkg, "lakefile.toml"), os.path.join(root, "lakefile.toml.saved"))
        os.mkfifo(os.path.join(pkg, "lakefile.toml"))
        expect("a FIFO in place of the tracked config is reported, without blocking", root, "is not a file of the pinned commit")
        got = check(root, checkouts=False)
        ok = bool(got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only reports the FIFO config too, without blocking" + ("" if ok else f" (got {got})"))
        fails += not ok
        os.remove(os.path.join(pkg, "lakefile.toml"))
        os.rename(os.path.join(root, "lakefile.toml.saved"), os.path.join(pkg, "lakefile.toml"))
        expect("the checkout passes once the config is back", root, None)
        g("reset", "-q", "--hard", new)
        write(new)
        g("tag", "-a", "-m", "t", "annot2", pinned)
        write(git(pkg, "rev-parse", "annot2")[1])
        got = check(root, checkouts=False)
        ok = any("is not a commit (a tag)" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses a lock that is a tag in the cached checkout" + ("" if ok else f" (got {got})"))
        fails += not ok
        g("tag", "-d", "annot2")
        write(new)
        g("config", "remote.origin.vcs", "helper")
        expect("a remote helper for origin fails", root, "remote.origin.vcs")
        got = check(root, checkouts=False)
        ok = any("remote.origin.vcs" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses a cached checkout's remote helper" + ("" if ok else f" (got {got})"))
        fails += not ok
        g("config", "--unset", "remote.origin.vcs")
        g("config", "remote.mirror.url", "/var/tmp/mirror")
        g("config", "remote.mirror.promisor", "true")
        expect("a promisor remote other than origin fails", root, "promisor remote other than origin")
        got = check(root, checkouts=False)
        ok = any("promisor remote other than origin" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses a cached checkout's other promisor" + ("" if ok else f" (got {got})"))
        fails += not ok
        g("config", "remote.mirror.promisor", "no")
        expect("a promisor flag set to no (a git boolean) passes", root, None)
        g("config", "remote.mirror.promisor", "true")
        with open(os.path.join(root, "legacy.cfg"), "w") as fh:
            fh.write("")
        os.environ["GIT_CONFIG"] = os.path.join(root, "legacy.cfg")
        try:
            expect("a legacy GIT_CONFIG file does not hide the checkout's promisor", root, "promisor remote other than origin")
        finally:
            del os.environ["GIT_CONFIG"]
        os.remove(os.path.join(root, "legacy.cfg"))
        g("config", "--remove-section", "remote.mirror")
        g("update-ref", "refs/replace/" + new, pinned)
        expect("a replacement ref fails", root, "replacement refs")
        got = check(root, checkouts=False)
        ok = any("replacement refs" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses a cached checkout's replacement ref" + ("" if ok else f" (got {got})"))
        fails += not ok
        g("update-ref", "-d", "refs/replace/" + new)
        grafts = os.path.join(pkg, git(pkg, "rev-parse", "--git-path", "info/grafts")[1])
        os.makedirs(os.path.dirname(grafts), exist_ok=True)
        with open(grafts, "w") as fh:
            fh.write(new + "\n")
        expect("an info/grafts file fails", root, "info/grafts")
        os.remove(grafts)
        os.makedirs(os.path.join(pkg, "Deep", "__pycache__"))
        with open(os.path.join(pkg, "Deep", ".gitignore"), "w") as fh:
            fh.write("__pycache__/\n")
        g("add", "Deep/.gitignore")
        g("commit", "-qm", "ignore pycache")
        ignored = git(pkg, "rev-parse", "HEAD")[1]
        write(ignored)
        expect("a tracked .gitignore with nothing ignored passes", root, None)
        with open(os.path.join(pkg, "Deep", "__pycache__", "Extra.lean"), "w") as fh:
            fh.write("def extra := 1\n")
        expect("an ignored Lean file outside .lake fails", root, "ignored Lean files outside .lake (1, first: 'Deep/__pycache__/Extra.lean')")
        os.remove(os.path.join(pkg, "Deep", "__pycache__", "Extra.lean"))
        with open(os.path.join(pkg, "Deep", "__pycache__", "lakefile.toml"), "w") as fh:
            fh.write('name = "local"\n')
        write(new, extra={"configFile": "Deep/__pycache__/lakefile.toml"})  # HEAD is not the pin: Lake checks it out
        got = check(root, checkouts=False)
        ok = any("the checkout has a local 'Deep/__pycache__/lakefile.toml'" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses an ignored config a checkout to the pin would leave" + ("" if ok else f" (got {got})"))
        fails += not ok
        os.remove(os.path.join(pkg, "Deep", "__pycache__", "lakefile.toml"))
        write(ignored)
        tool = os.path.join(pkg, "Deep", "__pycache__", "tool")
        os.makedirs(tool)
        subprocess.run(["git", "-C", tool, "init", "-q"], check=True, env=env)
        with open(os.path.join(tool, "README"), "w") as fh:
            fh.write("x\n")
        expect("an ignored nested repository with no Lean files passes", root, None)
        with open(os.path.join(tool, "T.lean"), "w") as fh:
            fh.write("def t := 1\n")
        expect("an ignored nested repository with a Lean file fails", root, "ignored Lean files outside .lake (1, first: 'Deep/__pycache__/tool/T.lean')")
        subprocess.run(["rm", "-rf", tool], check=True)
        os.makedirs(os.path.join(pkg, ".lake", "build", "out"))
        with open(os.path.join(pkg, ".lake", "build", "out", "Out.lean"), "w") as fh:
            fh.write("-- build output\n")
        expect("an ignored Lean file under .lake/build passes", root, None)
        os.makedirs(os.path.join(pkg, ".lake", "generated"))
        with open(os.path.join(pkg, ".lake", "generated", "Gen.lean"), "w") as fh:
            fh.write("def gen := 1\n")
        expect("an ignored Lean file elsewhere under .lake fails (a srcDir could name it)", root, "first: '.lake/generated/Gen.lean'")
        subprocess.run(["rm", "-rf", os.path.join(pkg, ".lake", "generated")], check=True)
        os.makedirs(os.path.join(root, "extra"))
        with open(os.path.join(root, "extra", "Extra.lean"), "w") as fh:
            fh.write("def extra := 1\n")
        os.symlink(os.path.join(root, "extra"), os.path.join(pkg, "Deep", "__pycache__", "more"))
        expect("a link in an ignored directory fails", root, "the checkout has a symlink, 'Deep/__pycache__/more'")
        got = check(root, checkouts=False)
        ok = any("has a symlink" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses a cached checkout's link in an ignored directory" + ("" if ok else f" (got {got})"))
        fails += not ok
        os.remove(os.path.join(pkg, "Deep", "__pycache__", "more"))
        os.symlink(os.path.join(root, "extra"), os.path.join(pkg, ".lake", "build", "out", "more"))
        expect("a link under .lake/build passes", root, None)
        subprocess.run(["rm", "-rf", os.path.join(root, "extra")], check=True)
        subprocess.run(["rm", "-rf", os.path.join(pkg, ".lake", "build", "out")], check=True)
        g("reset", "-q", "--hard", new)
        subprocess.run(["rm", "-rf", os.path.join(pkg, "Deep")], check=True)
        write(new)
        g("config", "--add", "remote.origin.url", gh)
        expect("an origin with two URLs fails", root, "more than one URL")
        g("config", "--unset-all", "remote.origin.url")
        g("config", "remote.origin.url", gh)
        with open(os.path.join(pkg, "lakefile.toml"), "a") as fh:
            fh.write("# edited\n")
        got = check(root, checkouts=False)
        ok = any("has local changes" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses a tracked edit in a cached checkout" + ("" if ok else f" (got {got})"))
        fails += not ok
        g("checkout", "-q", "--", "lakefile.toml")
        write(pinned)
        ok = check(root, checkouts=False) == [] and any("pins" in x for x in check(root))
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only passes a clean cached checkout at another commit, the full check does not")
        fails += not ok
        write(new)
        g("config", "remote.origin.promisor", "true")
        g("config", "remote.origin.partialclonefilter", "tree:0")
        expect("a partial clone from origin (as Lake clones) passes", root, None)
        g("config", "extensions.partialClone", "mirror")
        expect("extensions.partialClone naming another remote fails", root, "promisor remote other than origin")
        g("config", "--unset", "extensions.partialClone")
        g("config", "--unset", "remote.origin.promisor")
        g("config", "--unset", "remote.origin.partialclonefilter")
        os.makedirs(os.path.join(root, "outside"), exist_ok=True)
        with open(os.path.join(root, "outside", "lakefile.toml"), "w") as fh:
            fh.write('name = "Dep"\n')
        os.rename(os.path.join(pkg, "lakefile.toml"), os.path.join(root, "lakefile.toml.away"))
        os.symlink(os.path.join(root, "outside", "lakefile.toml"), os.path.join(pkg, "lakefile.toml"))
        got = check(root, checkouts=False)
        ok = any("goes through a link" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses a cached checkout's configuration that is a link out" + ("" if ok else f" (got {got})"))
        fails += not ok
        os.remove(os.path.join(pkg, "lakefile.toml"))
        os.rename(os.path.join(root, "lakefile.toml.away"), os.path.join(pkg, "lakefile.toml"))
        ok = check(root, checkouts=False) == []
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only passes the cached checkout once those are gone" + ("" if ok else f" (got {check(root, checkouts=False)})"))
        fails += not ok
        # A pin the cached checkout has, whose configuration is a link:
        # Lake would load it after checking the pin out.
        os.rename(os.path.join(pkg, "lakefile.toml"), os.path.join(pkg, "real.toml"))
        os.symlink("real.toml", os.path.join(pkg, "lakefile.toml"))
        g("add", "-A")
        g("commit", "-qm", "linked config")
        linked = git(pkg, "rev-parse", "HEAD")[1]
        g("reset", "-q", "--hard", new)
        write(linked, url=pkg, lake_url=pkg)
        got = public_problems(root, protocols="file")
        ok = any("symlink or submodule, 'lakefile.toml'" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --public fetches the pin and refuses its linked config (a cold cache)" + ("" if ok else f" (got {got})"))
        fails += not ok
        write(new, url=pkg, lake_url=pkg)
        got = public_problems(root, protocols="file")
        ok = got == []
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --public fetches a good pin and passes it" + ("" if ok else f" (got {got})"))
        fails += not ok
        write("0" * 40, url=pkg, lake_url=pkg)
        got = public_problems(root, protocols="file")
        ok = any("cannot be fetched from" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --public refuses a locked commit the source does not serve" + ("" if ok else f" (got {got})"))
        fails += not ok
        if tomllib is not None:
            with open(os.path.join(pkg, "lakefile.toml"), "a") as fh:
                fh.write('srcDir = ".lake/gen"\n')
            g("commit", "-qam", "srcDir under .lake")
            g("tag", "srcdir")
            sdc = git(pkg, "rev-parse", "HEAD")[1]
            g("reset", "-q", "--hard", new)
            write(sdc, url=pkg, lake_url=pkg)
            got = public_problems(root, protocols="file")
            ok = any("gives the input path '.lake/gen'" in x for x in got)
            print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --public reads the fetched config's srcDir" + ("" if ok else f" (got {got})"))
            fails += not ok
            write(sdc)
            g("checkout", "-q", sdc)
            got = check(root, checkouts=False)
            ok = any("gives the input path '.lake/gen'" in x for x in got)
            print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only reads a cached checkout's srcDir at its pin" + ("" if ok else f" (got {got})"))
            fails += not ok
            g("checkout", "-q", new)
            g("tag", "-d", "srcdir")
        # A .gitattributes in a pin Lake has yet to check out.
        with open(os.path.join(pkg, ".gitattributes"), "w") as fh:
            fh.write("*.lean filter=lfs\n")
        g("add", ".gitattributes")
        g("commit", "-qm", "attributes")
        g("tag", "attrs")
        atc = git(pkg, "rev-parse", "HEAD")[1]
        g("reset", "-q", "--hard", new)
        write(atc, url=pkg, lake_url=pkg)
        got = public_problems(root, protocols="file")
        ok = any("has a .gitattributes ('.gitattributes')" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --public refuses a pin with a .gitattributes" + ("" if ok else f" (got {got})"))
        fails += not ok
        write(atc)
        got = check(root, checkouts=False)
        ok = any("has a .gitattributes" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses a pin with a .gitattributes that the cached checkout has yet to check out" + ("" if ok else f" (got {got})"))
        fails += not ok
        g("tag", "-d", "attrs")
        write(pinned)
        info = os.path.join(pkg, git(pkg, "rev-parse", "--git-path", "info/attributes")[1])
        os.makedirs(os.path.dirname(info), exist_ok=True)
        with open(info, "w") as fh:
            fh.write("* filter=lfs\n")
        got = check(root, checkouts=False)
        ok = any("attributes file outside the tree" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses info/attributes in a cached checkout Lake will move" + ("" if ok else f" (got {got})"))
        fails += not ok
        os.remove(info)
        os.makedirs(os.path.join(os.environ["XDG_CONFIG_HOME"], "git"))
        with open(os.path.join(os.environ["XDG_CONFIG_HOME"], "git", "attributes"), "w") as fh:
            fh.write("* filter=lfs\n")
        got = check(root, checkouts=False)
        ok = any("attributes file outside the tree" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses a user attributes file" + ("" if ok else f" (got {got})"))
        fails += not ok
        subprocess.run(["rm", "-rf", os.path.join(os.environ["XDG_CONFIG_HOME"], "git")], check=True)
        with open(os.path.join(pkg, ".lake", "build", ".gitattributes"), "w") as fh:
            fh.write("* eol=crlf\n")
        ok = check(root, checkouts=False) == []
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only ignores a .gitattributes under .lake/build")
        fails += not ok
        os.remove(os.path.join(pkg, ".lake", "build", ".gitattributes"))
        os.makedirs(os.path.join(pkg, "Deep2"))
        with open(os.path.join(pkg, "Deep2", ".gitattributes"), "w") as fh:
            fh.write("* eol=crlf\n")
        got = check(root, checkouts=False)
        ok = any("has a 'Deep2/.gitattributes'" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses a local .gitattributes in a cached checkout Lake will move" + ("" if ok else f" (got {got})"))
        fails += not ok
        subprocess.run(["rm", "-rf", os.path.join(pkg, "Deep2")], check=True)
        # The system attributes file, where git var says it is (a stand-in
        # here: the real one is fixed when git is built).
        sysattr = os.path.join(root, "system-gitattributes")
        with open(sysattr, "w") as fh:
            fh.write("* eol=crlf\n")
        real_git = globals()["git"]
        globals()["git"] = lambda path, *a, **k: (0, sysattr) if a == ("var", "GIT_ATTR_SYSTEM") else real_git(path, *a, **k)
        try:
            del os.environ["GIT_ATTR_NOSYSTEM"]
            got = check(root, checkouts=False)
            ok = any("system gitattributes" in x for x in got)
            for v in ("0", "false", "no", ""):
                os.environ["GIT_ATTR_NOSYSTEM"] = v
                ok = ok and any("system gitattributes" in x for x in check(root, checkouts=False))
            os.environ["GIT_ATTR_NOSYSTEM"] = "1"
            ok = ok and check(root, checkouts=False) == []
        finally:
            globals()["git"] = real_git
            os.environ["GIT_ATTR_NOSYSTEM"] = "1"
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses a system attributes file, unless GIT_ATTR_NOSYSTEM" + ("" if ok else f" (got {got})"))
        fails += not ok
        os.remove(sysattr)
        hook = os.path.join(pkg, ".git", "hooks", "post-checkout")
        os.makedirs(os.path.dirname(hook), exist_ok=True)
        with open(hook, "w") as fh:
            fh.write("#!/bin/sh\necho x >> A.lean\n")
        os.chmod(hook, 0o755)
        expect("an active post-checkout hook fails", root, "active hook, 'post-checkout'")
        got = check(root, checkouts=False)
        ok = any("active hook" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses a cached checkout's active hook" + ("" if ok else f" (got {got})"))
        fails += not ok
        os.chmod(hook, 0o644)
        ok = check(root, checkouts=False) == []
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: a hook file that is not executable passes")
        fails += not ok
        os.remove(hook)
        hp = os.path.join(root, "hookdir")
        os.makedirs(hp)
        with open(os.path.join(hp, "post-checkout"), "w") as fh:
            fh.write("#!/bin/sh\n")
        os.chmod(os.path.join(hp, "post-checkout"), 0o755)
        g("config", "core.hooksPath", hp)
        expect("an active hook in core.hooksPath fails", root, "active hook")
        g("config", "--unset", "core.hooksPath")
        subprocess.run(["rm", "-rf", hp], check=True)
        hooks_dir = os.path.dirname(hook)
        for hookname in ("pre-commit", "pre-push"):
            with open(os.path.join(hooks_dir, hookname), "w") as fh:
                fh.write("#!/bin/sh\n")
            os.chmod(os.path.join(hooks_dir, hookname), 0o755)
        ok = not any("active hook" in x for x in check(root, checkouts=False))
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: hooks Lake's git never runs (pre-commit, pre-push) pass")
        fails += not ok
        for hookname in ("pre-commit", "pre-push"):
            os.remove(os.path.join(hooks_dir, hookname))
        g("config", "core.hooksPath", "hooks-in-tree")
        expect("a relative core.hooksPath (in the work tree) fails", root, "is in the work tree")
        g("config", "core.hooksPath", os.path.join(pkg, "sub"))
        expect("a core.hooksPath under the checkout fails", root, "is in the work tree")
        g("config", "--unset", "core.hooksPath")
        g("config", "core.fsmonitor", "true")
        expect("core.fsmonitor set fails", root, "core.fsmonitor is set")
        g("config", "--unset", "core.fsmonitor")
        with open(os.path.join(pkg, ".git", "config"), "a") as fh:
            fh.write("[core]\n\tfsmonitor\n")
        expect("a bare core.fsmonitor key (true) fails", root, "core.fsmonitor is set")
        g("config", "--unset", "core.fsmonitor")
        with open(os.path.join(pkg, ".git", "config"), "a") as fh:
            fh.write("[core]\n\tfsmonitor =\n")
        got = check(root, checkouts=False)
        ok = not any("core.fsmonitor" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: an empty core.fsmonitor (false) passes" + ("" if ok else f" (got {got})"))
        fails += not ok
        g("config", "--unset", "core.fsmonitor")
        g("config", "core.fsmonitor", "/var/tmp/monitor-hook")
        expect("a core.fsmonitor command fails", root, "core.fsmonitor is set")
        g("config", "--unset", "core.fsmonitor")
        g("config", "attr.tree", "HEAD")
        got = check(root, checkouts=False)
        ok = any("attr.tree or GIT_ATTR_SOURCE" in x for x in got)
        g("config", "--unset", "attr.tree")
        os.environ["GIT_ATTR_SOURCE"] = "HEAD"
        try:
            ok = ok and any("attr.tree or GIT_ATTR_SOURCE" in x for x in check(root, checkouts=False))
        finally:
            del os.environ["GIT_ATTR_SOURCE"]
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses attr.tree and GIT_ATTR_SOURCE before Lake's checkout" + ("" if ok else f" (got {got})"))
        fails += not ok
        g("config", "core.sparseCheckout", "true")
        expect("a sparse checkout fails", root, "sparse checkout")
        g("config", "--unset", "core.sparseCheckout")
        g("config", "core.autocrlf", "true")
        got = check(root, checkouts=False)
        ok = any("core.autocrlf is true" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses core.autocrlf=true before Lake's checkout" + ("" if ok else f" (got {got})"))
        fails += not ok
        g("config", "--unset", "core.autocrlf")
        got = check(root, checkouts=False)
        ok = got == []
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only passes the cached checkout at another commit once those are gone" + ("" if ok else f" (got {got})"))
        fails += not ok
        with open(os.path.join(pkg, "B.lean"), "w") as fh:
            fh.write("module\npublic import «.lake».build.Gen -- local\nimport A\n")
        g("add", "B.lean")
        g("commit", "-qm", "bad import")
        g("tag", "badimport")
        bic = git(pkg, "rev-parse", "HEAD")[1]
        g("reset", "-q", "--hard", new)
        write(bic, url=pkg, lake_url=pkg)
        got = public_problems(root, protocols="file")
        ok = any("'B.lean' imports '«.lake».build.Gen'" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --public refuses an import whose path leaves the pinned files" + ("" if ok else f" (got {got})"))
        fails += not ok
        write(bic)
        got = check(root, checkouts=False)
        ok = any("imports '«.lake».build.Gen'" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses it in a cached checkout's pin" + ("" if ok else f" (got {got})"))
        fails += not ok
        g("checkout", "-q", bic)
        expect("the full check refuses it at the pin", root, "imports '«.lake».build.Gen'")
        for imp in ("import «a/b».C", "import A.«..».B", "import «.git».X", "import\n  /- split -/ «.lake».X",
                    "/- a header comment -/\nimport «.lake».X"):
            with open(os.path.join(pkg, "B.lean"), "w") as fh:
                fh.write(imp + "\n")
            g("commit", "-qam", imp)
            write(git(pkg, "rev-parse", "HEAD")[1])
            expect(f"{imp!r} is refused", root, "whose path leaves the pinned files")
        with open(os.path.join(pkg, "B.lean"), "w") as fh:
            fh.write("/- a header comment\nimport «a/b» in a block comment /- nested -/ is not an import -/\nmodule\n"
                     "public import A\nmeta import «A».«B c»\nimport all Std.Data\n-- import «a/b» in a comment line is not one either\n"
                     "def x := 1\n-- import «a/b» after the header is not one\n")
        g("commit", "-qam", "fine imports")
        write(git(pkg, "rev-parse", "HEAD")[1])
        expect("ordinary and quoted imports pass", root, None)
        with open(os.path.join(pkg, "lakefile.toml"), "a") as fh:
            fh.write('[[lean_lib]]\nname = "L"\nroots = ["A", "B"]\n')
        with open(os.path.join(pkg, "B.lean"), "w") as fh:
            fh.write("import A\nimport Std.Data\nimport Gone\n")
        g("commit", "-qam", "a library importing a module no package has")
        gone = git(pkg, "rev-parse", "HEAD")[1]
        write(gone)
        expect("a reachable import that no pinned source provides fails (a stale .olean could)", root,
               "'B.lean' imports 'Gone', which neither the toolchain nor a library", toml=True)
        g("tag", "gone")
        write(gone, url=pkg, lake_url=pkg)
        if tomllib is None:
            print("SKIP dep-pins selftest: --public refuses it too (needs tomllib, Python 3.11+)")
        else:
            got = public_problems(root, protocols="file")
            ok = any("imports 'Gone', which neither the toolchain nor a library" in x for x in got)
            print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --public refuses it too" + ("" if ok else f" (got {got})"))
            fails += not ok
        g("tag", "-d", "gone")
        with open(os.path.join(pkg, "B.lean"), "w") as fh:
            fh.write("import A\nimport Std.Data\n")
        g("commit", "-qam", "imports provided")
        write(git(pkg, "rev-parse", "HEAD")[1])
        expect("reachable imports of pinned sources and the toolchain pass", root, None, toml=True)
        for text, want in (("import«Std»", ["«Std»"]), ("import «Std»import Lean", ["«Std»", "Lean"]),
                           ("import Std.Data def x := 1", ["Std.Data"]), ("import A.«b c».D\nimport E", ["A.«b c».D", "E"])):
            got = header_imports(text)
            ok = got == want
            print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: the header {text!r} imports {want}" + ("" if ok else f" (got {got})"))
            fails += not ok

        def graph_case(desc, toml_text, files, want):
            g("reset", "-q", "--hard", new)
            with open(os.path.join(pkg, "lakefile.toml"), "a") as fh:
                fh.write(toml_text)
            for f, text in files.items():
                os.makedirs(os.path.dirname(os.path.join(pkg, f)), exist_ok=True)
                with open(os.path.join(pkg, f), "w") as fh:
                    fh.write(text)
            g("add", "-A")
            g("commit", "-qm", desc)
            write(git(pkg, "rev-parse", "HEAD")[1])
            expect(desc, root, want, toml=True)
        lib_ab = '[[lean_lib]]\nname = "L"\nroots = ["A", "B"]\n'
        graph_case("an import of a toolchain module that does not exist fails", lib_ab, {"B.lean": "import Std.NoSuchModule\n"},
                   "imports 'Std.NoSuchModule', which neither the toolchain nor a library")
        graph_case("an import of a source file outside every library fails", '[[lean_lib]]\nname = "L"\nroots = ["B"]\n',
                   {"B.lean": "import Helper\n", "Helper.lean": "def h := 1\n"}, "imports 'Helper', which neither the toolchain nor a library")
        graph_case("a module under a library's exact glob only is not provided", '[[lean_lib]]\nname = "L"\nroots = ["B"]\nglobs = ["A"]\n',
                   {"B.lean": "import A.Sub\n", "A/Sub.lean": "def s := 1\n"}, "imports 'A.Sub', which neither the toolchain nor a library")
        graph_case("a module under a library's recursive glob is provided", '[[lean_lib]]\nname = "L"\nroots = ["B"]\nglobs = ["A.*"]\n',
                   {"B.lean": "import A.Sub\n", "A/Sub.lean": "def s := 1\n"}, None)
        graph_case("a library's submodule glob reaches its modules' imports", '[[lean_lib]]\nname = "L"\nglobs = ["A.+"]\n',
                   {"A/Sub.lean": "import Gone\n"}, "imports 'Gone', which neither the toolchain nor a library")
        g("reset", "-q", "--hard", new)
        write(new)
        if tomllib is not None:
            # The workspace's own targets import the dependencies too.
            for f, text in (("lakefile.toml", 'name = "W"\n[[lean_exe]]\nname = "main"\nroot = "Main"\n'),
                            ("Main.lean", "import Gone\n"), (".gitignore", ".lake/\nhome/\n")):
                with open(os.path.join(root, f), "w") as fh:
                    fh.write(text)
            wenv = {**env, "GIT_CEILING_DIRECTORIES": os.path.dirname(root)}
            for a in (["init", "-q"], ["add", "lakefile.toml", "Main.lean", ".gitignore", "lake-manifest.json"], ["commit", "-qm", "w"]):
                subprocess.run(["git", *a], cwd=root, env=wenv, check=True, capture_output=True)
            expect("the workspace's own target importing a module nothing provides fails", root,
                   ".: 'Main.lean' imports 'Gone', which neither the toolchain nor a library")
            subprocess.run(["rm", "-rf", os.path.join(root, ".git")], check=True)
            for f in ("lakefile.toml", "Main.lean", ".gitignore"):
                os.remove(os.path.join(root, f))
        else:
            print("SKIP dep-pins selftest: the workspace's own target importing a module nothing provides fails (needs Python 3.11 tomllib)")
        g("reset", "-q", "--hard", new)
        t = tree_entries(pkg)
        got = imports_problems("Dep", t, lambda oids: {})
        ok = any("cannot be read to check its imports" in x for x in got) and imports_problems("Dep", t, lambda oids: {}, complete=False) == []
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: an import scan that cannot read a pinned file fails, unless deferred" + ("" if ok else f" (got {got})"))
        fails += not ok
        g("checkout", "-q", new)
        g("tag", "-d", "badimport")
        write(new)
        g("tag", "-a", "-m", "t", "annotated", new)
        tag = git(pkg, "rev-parse", "annotated")[1]
        write(tag, url=pkg, lake_url=pkg)
        got = public_problems(root, protocols="file")
        ok = any("is not a commit (a tag)" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --public refuses an annotated tag's id as the lock" + ("" if ok else f" (got {got})"))
        fails += not ok
        g("tag", "-d", "annotated")
        os.makedirs(os.path.join(pkg, "lakefile.lean"))
        with open(os.path.join(pkg, "lakefile.lean", "x"), "w") as fh:
            fh.write("x\n")
        g("add", "-f", "lakefile.lean/x")
        g("commit", "-qm", "a lakefile.lean directory")
        dircfg = git(pkg, "rev-parse", "HEAD")[1]
        g("reset", "-q", "--hard", new)
        subprocess.run(["rm", "-rf", os.path.join(pkg, "lakefile.lean")], check=True)
        write(dircfg, url=pkg, lake_url=pkg, extra={"configFile": "lakefile"})
        got = public_problems(root, protocols="file")
        ok = any("configFile 'lakefile' is not a file of the pinned commit" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --public selects a lakefile.lean directory over lakefile.toml, and refuses it" + ("" if ok else f" (got {got})"))
        fails += not ok
        write(new, extra={"configFile": "missing.toml"})
        got = check(root, checkouts=False)
        ok = any("configFile 'missing.toml' is not a file of the pinned commit" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses a missing config in a cached checkout at its pin" + ("" if ok else f" (got {got})"))
        fails += not ok
        write(linked)
        got = check(root, checkouts=False)
        ok = any("is not a file of the pinned commit" in x for x in got) and any("symlink or submodule, 'lakefile.toml'" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses a pin (present in the cached checkout) whose config is a link" + ("" if ok else f" (got {got})"))
        fails += not ok
        write(new)
        g("config", "url./var/tmp/local/.insteadOf", "https://github.com/t/")
        g("config", "--remove-section", "url./var/tmp/local/")
        expect("the checkout passes once the rewrite is gone", root, None)
        write(new, extra={"rev": None})
        expect("a git package with no rev fails", root, "Dep: lake-manifest.json locks no rev")
        with open(os.path.join(root, "lake-manifest.json")) as fh:
            m = json.load(fh)
        del m["packages"][0]["rev"]
        with open(os.path.join(root, "lake-manifest.json"), "w") as fh:
            json.dump(m, fh)
        expect("a git package with no rev key, under a commit pin, is reported", root, "Dep: lake-manifest.json locks no rev")
        # A staged edit with the working file restored to HEAD's content.
        with open(os.path.join(pkg, "A.lean"), "w") as fh:
            fh.write("def a := 5\n")
        g("add", "A.lean")
        with open(os.path.join(pkg, "A.lean"), "w") as fh:
            fh.write("def a := 2\n")
        write(new)
        expect("a staged change with the file restored fails", root, "index differs from HEAD")
        g("reset", "-q", "--", "A.lean")
        expect("the pinned checkout passes once the index is reset", root, None)
        # A quoted name component: Lake's directory is the name without the quotes.
        qd = os.path.join(root, ".lake", "packages", "A-B.Dep")
        os.rename(pkg, qd)
        write(new, name="A-B».Dep")
        with open(os.path.join(root, "lake-manifest.json")) as fh:
            m = json.load(fh)
        m["packages"][0]["name"] = "«A-B».Dep"
        with open(os.path.join(root, "lake-manifest.json"), "w") as fh:
            json.dump(m, fh)
        with open(os.path.join(root, "lakefile.toml"), "w") as fh:
            fh.write(f'name = "t"\n\n[[require]]\nname = "«A-B».Dep"\ngit = "{gh}"\nrev = "{new}"\n')
        expect("a quoted name component maps to Lake's directory", root, None)
        two = dict(m, packages=[dict(m["packages"][0], name="«A.B»"),
                                dict(m["packages"][0], name="A.B", rev=old, inputRev=old, inherited=True)])
        with open(os.path.join(root, "lake-manifest.json"), "w") as fh:
            json.dump(two, fh)
        got = check(root, checkouts=False)
        ok = any("the same directory, A.B" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: --source-only refuses two packages with one directory («A.B», A.B)" + ("" if ok else f" (got {got})"))
        fails += not ok
        with open(os.path.join(root, "lake-manifest.json"), "w") as fh:
            json.dump(m, fh)
        with open(os.path.join(root, "lakefile.toml"), "w") as fh:
            fh.write(f'name = "t"\n\n[[require]]\nname = "A-B.Dep"\ngit = "{gh}"\nrev = "{new}"\n')
        expect("a requirement A-B.Dep (one component) does not match «A-B».Dep", root,
               "A-B.Dep: lakefile.toml requires it, but lake-manifest.json has no such package", toml=True)
        ok = (lean_name("«A«B»") == ("A«B",) and dir_name(lean_name("«A«B»")) == "A«B"
              and lean_name("A.1") == ("A", 1) and require_name("A.1") != lean_name("«A.1»")
              and lean_name("A.℘") == ("A", "℘") and require_name("A.中") == ("A.中",)
              and lean_name("A.café") == ("A", "café") and lean_name("A.mⱼ") == ("A", "mⱼ"))
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: Lean names: a literal « in a quoted component, numeric components")
        fails += not ok
        with open(os.path.join(qd, "A.lean"), "w") as fh:
            fh.write("def a := 6\n")
        expect("an edit in the quoted-name checkout fails", root, "A-B.Dep: the checkout has local changes")
        os.rename(qd, pkg)
        g("checkout", "-q", "-f", "--", "A.lean")
        write(new)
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
            # Refused, and not used by the check's own git (no other problem).
            got = check(root)
            ok = len(got) == 1 and got[0].startswith("GIT_INDEX_FILE is set")
            print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: an inherited GIT_INDEX_FILE is refused, and not used" + ("" if ok else f" (got {got})"))
            fails += not ok
        finally:
            del os.environ["GIT_INDEX_FILE"]
        os.makedirs(os.path.join(pkg, ".lake", "build"), exist_ok=True)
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
        # Backdate the file and refresh the index, so that its entry is not
        # racily clean and git status trusts the stat data.
        os.utime(f, (1000000000, 1000000000))
        g("update-index", "--refresh")
        st = os.stat(f)
        with open(f, "w") as fh:
            fh.write("def a := 7\n")
        os.utime(f, ns=(st.st_atime_ns, st.st_mtime_ns))
        r = subprocess.run(["git", "-C", pkg, "status", "--porcelain", "--untracked-files=no"], capture_output=True, env=env)
        ok = r.returncode == 0 and r.stdout == b""
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: git status calls the same-size, same-mtime edit clean (the fixture's premise)")
        fails += not ok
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
        expect("a lakefile.toml that is not UTF-8 is reported", root, "unreadable: cannot read lakefile.toml", toml=True)
        write(new, name="Other")
        expect("a manifest package with no checkout fails", root, "Other: .lake/packages/Other is absent")
        os.makedirs(os.path.join(root, ".lake", "packages", "Other"))
        subprocess.run(["git", "-C", root, "init", "-q"], check=True, capture_output=True, env=env)
        expect("a package directory that is not its own git checkout fails", root, "Other: the package directory is not a git checkout")
        expect("in a git root, an uncommitted lake-manifest.json fails", root, "lake-manifest.json is not committed")
        subprocess.run(["git", "-C", root, "add", "lake-manifest.json"], check=True, env=env)
        subprocess.run(["git", "-C", root, "commit", "-qm", "m"], check=True, env=env)
        write(new)
        subprocess.run(["rm", "-rf", os.path.join(root, ".lake", "packages", "Other")], check=True)
        subprocess.run(["git", "-C", root, "add", "lake-manifest.json"], check=True, env=env)
        subprocess.run(["git", "-C", root, "commit", "-qm", "valid"], check=True, env=env)
        expect("in a git root, a valid committed lake-manifest.json passes", root, None)
        with open(os.path.join(root, "lake-manifest.json"), "a") as fh:
            fh.write(" ")
        expect("in a git root, a lake-manifest.json differing from the commit fails", root, "differs from the committed one")
        subprocess.run(["git", "-C", root, "config", "core.worktree", os.path.join(root, ".lake")], check=True, env=env)
        expect("a git root whose core.worktree points elsewhere fails", root, "(core.worktree?)")
        subprocess.run(["git", "-C", root, "config", "--unset", "core.worktree"], check=True, env=env)
        subprocess.run(["rm", "-rf", os.path.join(root, ".git")], check=True)
        write(new)
        expect("the pinned checkout still passes", root, None)
        # A git root whose path is not UTF-8: git's answer for the top level
        # must still be recognized as the root.
        odd = os.path.join(root, os.fsdecode(b"r\xff"))
        os.makedirs(odd)
        with open(os.path.join(odd, "lake-manifest.json"), "w") as fh:
            json.dump({"version": "1.3.0", "packages": [], "packagesDir": ".lake/packages"}, fh)
        with open(os.path.join(odd, "lakefile.toml"), "w") as fh:
            fh.write('name = "r"\n')
        subprocess.run(["git", "-C", odd, "init", "-q"], check=True, env=env)
        got = check(odd, checkouts=False)
        ok = any("lake-manifest.json is not committed" in x for x in got)
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: in a git root whose path is not UTF-8, an uncommitted lake-manifest.json fails" + ("" if ok else f" (got {got})"))
        fails += not ok
        # A clean checkout under that path compares clean.
        oddpkg = os.path.join(odd, "p")
        os.makedirs(oddpkg)
        with open(os.path.join(oddpkg, "A.lean"), "w") as fh:
            fh.write("def a := 1\n")
        subprocess.run(["git", "-C", oddpkg, "init", "-q"], check=True, env=env)
        subprocess.run(["git", "-C", oddpkg, "add", "A.lean"], check=True, env=env)
        subprocess.run(["git", "-C", oddpkg, "commit", "-qm", "a"], check=True, env=env)
        try:
            got = compare_tree("p", oddpkg)
        except UnicodeError as e:
            got = [f"crash: {e}"]
        ok = got == []
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: a clean checkout under a path that is not UTF-8 compares clean" + ("" if ok else f" (got {got})"))
        fails += not ok
        subprocess.run(["rm", "-rf", odd], check=True)
        with open(os.path.join(root, "lake-manifest.json"), "w") as f:
            f.write("{")
        expect("an unreadable manifest is reported", root, "unreadable: cannot read lake-manifest.json")
        with open(os.path.join(root, "lake-manifest.json"), "w") as f:
            f.write('{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [], "packages": []}')
        expect("a manifest with a duplicate key is reported", root, "appears twice")
        with open(os.path.join(root, "lake-manifest.json"), "w") as f:
            f.write('{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [], "unused": NaN}')
        expect("a manifest with NaN in a field nothing reads is reported", root, "NaN is not JSON")
        for desc, m in [("no version", {"packages": []}), ("version 2.0.0", {"version": "2.0.0", "packages": []}),
                        ("an empty version suffix", {"version": "1.3.0-", "packages": []}),
                        ("a version suffix with a space", {"version": "1.3.0-release candidate", "packages": []}),
                        ("a root name that is not a Lean name", {"version": "1.3.0", "packages": [], "name": "verified-c-compiler"}),
                        ("a string fixedToolchain", {"version": "1.3.0", "packages": [], "fixedToolchain": "false"}),
                        ("a null package list", {"version": "1.3.0", "packages": None}), ("a non-string packagesDir", {"version": "1.3.0", "packages": [], "packagesDir": 3}),
                        ("a package with no name", {"version": "1.3.0", "packages": [{"rev": "x", "inherited": False}]}),
                        ("a package with no inherited field", {"version": "1.3.0", "packages": [{"name": "Dep", "rev": "x"}]})]:
            with open(os.path.join(root, "lake-manifest.json"), "w") as f:
                json.dump(m, f)
            expect(f"a manifest with {desc} is reported", root, "unreadable: cannot read lake-manifest.json")
    if fails:
        return 1
    print("dep-pins selftest: clean")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
