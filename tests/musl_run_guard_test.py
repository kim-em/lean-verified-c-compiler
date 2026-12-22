"""Unit tests of scripts/musl_run_guard.py (docs/TRUST.md, *musl's dynamic
loader*, *Identity*; docs/design/MUSL-SHARED.md, I11; run by tests/run.sh,
area scripts). They need no musl build. The host's `as` and `ld` build:
- a stand-in interpreter, a static program whose entry exits with status 42
  (the kernel runs a program's interpreter at its entry, so a run that
  exits 42 ran the file the overlay placed at the interpreter path);
- a stand-in `libc.so`, an empty shared object with that soname;
- PIEs that name `/lib/ld-musl-x86_64.so.1`, or another interpreter, with
  various `DT_NEEDED` lists.

Checked:
- an admitted executable runs by the overlaid interpreter (status 42),
  its record says interp mode, evidence, the three hashes and the pins;
- the host's `/lib` is unchanged and the guard's scratch directory is gone;
- a wrong hash, another interpreter, no `DT_NEEDED`, a `DT_NEEDED` list
  without `libc.so`, and a name musl would open as a file are each refused
  before the run (status 2, nothing run);
- musl's reserved-name rule (`load_library`): a prefix match on `lib` +
  `c.` and the others, an exact match on the interpreter path;
- the environment pins: `LD_PRELOAD` removed, `LD_LIBRARY_PATH` removed or
  set to the given directories;
- a command-mode run is recorded as no evidence.

The end-to-end cases are skipped, and said so, where `unshare -rm` is not
available.
"""

import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tempfile

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
guard = os.path.join(root, "scripts", "musl_run_guard.py")
spec = importlib.util.spec_from_file_location("musl_run_guard", guard)
g = importlib.util.module_from_spec(spec)
spec.loader.exec_module(g)

count = 0
fails = 0


def check(name, ok, why=""):
    global count, fails
    count += 1
    fails += 0 if ok else 1
    print(("PASS " if ok else "FAIL ") + "musl-run-guard-test: " + name + ("" if ok else f" ({str(why)[:2000]})"))


def skip(name, why):
    global count
    count += 1
    print(f"SKIP musl-run-guard-test: {name} ({why})")


C_ENV = dict(os.environ, LC_ALL="C")
work = tempfile.mkdtemp(prefix="musl-run-guard-test.", dir=os.environ.get("TMPDIR") or "/var/tmp")


def sh(*cmd):
    subprocess.run(list(cmd), check=True, env=C_ENV, cwd=work, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)


def path(n):
    return os.path.join(work, n)


def build():
    with open(path("ld.s"), "w") as f:
        f.write("\t.globl _start\n_start:\tmov $60, %eax\n\tmov $42, %edi\n\tsyscall\n"
                "\t.section .note.GNU-stack,\"\",@progbits\n")
    with open(path("start.s"), "w") as f:
        f.write("\t.globl _start\n_start:\tmov $60, %eax\n\tmov $7, %edi\n\tsyscall\n"
                "\t.section .note.GNU-stack,\"\",@progbits\n")
    with open(path("empty.s"), "w") as f:
        f.write("\t.section .note.GNU-stack,\"\",@progbits\n")
    sh("as", "ld.s", "-o", "ld.o")
    sh("ld", "-static", "ld.o", "-o", "fake-ld")
    sh("as", "start.s", "-o", "start.o")
    sh("as", "empty.s", "-o", "empty.o")
    os.mkdir(path("lib"))
    sh("ld", "-shared", "-soname", "libc.so", "empty.o", "-o", "lib/libc.so")
    sh("ld", "-shared", "-soname", "libfoo.so", "empty.o", "-o", "lib/libfoo.so")
    sh("ld", "-shared", "-soname", "libm.so.6", "empty.o", "-o", "lib/libm.so.6")
    pie = ["ld", "-pie", "-z", "now", "--no-as-needed", "start.o", "-Llib"]
    sh(*pie, "--dynamic-linker=" + g.INTERP, "-lc", "-o", "ok")
    sh(*pie, "--dynamic-linker=" + g.INTERP, "-lc", "-l:libm.so.6", "-o", "ok-libm")
    sh(*pie, "--dynamic-linker=/lib64/ld-linux-x86-64.so.2", "-lc", "-o", "glibc-interp")
    sh(*pie, "--dynamic-linker=" + g.INTERP, "-o", "no-needed")
    sh(*pie, "--dynamic-linker=" + g.INTERP, "-lfoo", "-o", "no-libc")
    sh(*pie, "--dynamic-linker=" + g.INTERP, "-lc", "-lfoo", "-o", "extra")


def run_guard(*args, env=None):
    tmp = path("tmp")
    os.makedirs(tmp, exist_ok=True)
    e = dict(env if env is not None else os.environ, TMPDIR=tmp)
    r = subprocess.run([sys.executable, "-I", guard] + list(args), env=e, capture_output=True, text=True)
    return r, sorted(os.listdir(tmp))


def host_lib_state():
    """Whether the host has the interpreter path, and what /lib lists."""
    return os.path.lexists(g.INTERP), sorted(os.listdir(os.path.realpath("/lib")))


try:
    build()
    h = g.sha256(path("fake-ld"))

    # The reserved-name rule and the ELF reader, without running anything.
    check("reserved: libc.so, libc.so.6, libm.so.6, libpthread.so.0 and the exact interpreter path resolve to musl itself",
          all(g.resolves_to_self(n) for n in ["libc.so", "libc.so.6", "libm.so.6", "libpthread.so.0", "libxnet.so", g.INTERP]))
    check("reserved: libcrypt.so, libfoo.so, ld-musl-x86_64.so.1 and libc (no dot) do not",
          not any(g.resolves_to_self(n) for n in ["libcrypt.so", "libfoo.so", "ld-musl-x86_64.so.1", "libc", "/lib/ld-musl-x86_64.so.2"]))
    interp, needed, _ = g.check_exe(path("ok"))
    check("an admitted PIE: its interpreter and DT_NEEDED are read", (interp, needed) == (g.INTERP, ["libc.so"]), (interp, needed))
    _, needed, _ = g.check_exe(path("ok-libm"))
    check("libm.so.6 beside libc.so is admitted (musl resolves both to itself)", needed == ["libc.so", "libm.so.6"], needed)
    os.environ["LD_PRELOAD"] = "/x.so"
    os.environ["LD_LIBRARY_PATH"] = "/y"
    env = g.pinned_env(None)
    check("the pins: LD_PRELOAD and LD_LIBRARY_PATH removed", "LD_PRELOAD" not in env and "LD_LIBRARY_PATH" not in env, env.keys())
    env = g.pinned_env("/profile/lib")
    check("the pins: LD_LIBRARY_PATH set to the given directories only", env.get("LD_LIBRARY_PATH") == "/profile/lib" and "LD_PRELOAD" not in env)
    del os.environ["LD_PRELOAD"], os.environ["LD_LIBRARY_PATH"]

    # Refusals before the run: status 2, the reason, nothing left behind.
    for name, exe, want in [
            ("another interpreter", "glibc-interp", "not /lib/ld-musl-x86_64.so.1"),
            ("no DT_NEEDED", "no-needed", "DT_NEEDED names no library"),
            ("DT_NEEDED without libc.so", "no-libc", "does not name libc.so"),
            ("a DT_NEEDED name musl would open as a file", "extra", "which musl would open as files"),
            ("not an ELF file", "start.s", "not an ELF file")]:
        r, left = run_guard(f"--libc={path('fake-ld')}", f"--sha256={h}", "--", path(exe))
        check(f"refused before the run: {name}", r.returncode == 2 and want in r.stderr and left == [], (r.returncode, r.stderr, left))
    r, left = run_guard(f"--libc={path('fake-ld')}", "--sha256=" + "0" * 64, "--", path("ok"))
    check("refused before the run: the libc's hash is not the checked one", r.returncode == 2 and "has SHA-256" in r.stderr and left == [], (r.returncode, r.stderr))
    r, _ = run_guard(f"--libc={path('fake-ld')}", f"--sha256={h}", "--loader-arg=--preload=x", "--", path("ok"))
    check("refused: a loader argument in the ordinary launch", r.returncode == 2 and "--mode=command only" in r.stderr, r.stderr)

    probe = subprocess.run(["unshare", "-rm", "true"], capture_output=True)
    if probe.returncode != 0:
        for n in ["the ordinary launch", "the host's /lib", "command mode"]:
            skip(n, "unshare -rm is not available here")
    else:
        before = host_lib_state()
        rec = path("rec.json")
        r, left = run_guard(f"--libc={path('fake-ld')}", f"--sha256={h}", f"--record={rec}", "--", path("ok"),
                            env=dict(os.environ, LD_PRELOAD="/nonexistent.so"))
        data = json.load(open(rec)) if os.path.exists(rec) else {}
        check("the ordinary launch runs the overlaid interpreter (status 42, not the program's 7)", r.returncode == 42, (r.returncode, r.stderr))
        check("the record: interp mode, evidence, the three hashes, the pins and the uid",
              data.get("mode") == "interp" and data.get("evidence") is True and data.get("status") == 42
              and data.get("libc_sha256") == h and data.get("copy_sha256") == h and data.get("interp_sha256_in_namespace") == h
              and data.get("ld_preload") == "unset" and data.get("ld_library_path") == "unset"
              and data.get("needed") == ["libc.so"] and data.get("uid_in_run") == 0, data)
        check("the guard's scratch directory is removed", left == [], left)
        check("the host's /lib is unchanged", host_lib_state() == before, (before, host_lib_state()))
        r, left = run_guard("--mode=command", f"--libc={path('fake-ld')}", f"--sha256={h}", f"--record={rec}", "--", path("ok"))
        data = json.load(open(rec))
        check("command mode: run and recorded as no evidence", r.returncode == 42 and data.get("mode") == "command"
              and data.get("evidence") is False and "not evidence" in data.get("note", "") and left == [], (r.returncode, data))
finally:
    shutil.rmtree(work)

print(f"musl-run-guard-test: {count} results")
sys.exit(1 if fails else 0)
