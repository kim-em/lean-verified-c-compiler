"""Unit tests of scripts/musl_run_guard.py (docs/TRUST.md, *musl's dynamic
loader*, *Identity*; docs/design/MUSL-SHARED.md, I11; run by tests/run.sh,
area scripts). They need no musl build. The host's `gcc`, `as` and `ld`
build:
- a stand-in interpreter, a static program whose entry exits with status
  42 when its environment and signal dispositions are the guard's pins
  (the kernel runs a program's interpreter at its entry, so a run that
  exits 42 ran the file the overlay placed at the interpreter path), and
  with another status otherwise: 43 with `LD_LIBRARY_PATH=/profile/lib`,
  44 with `SIGPIPE` ignored, 46 with an `LC_CTYPE` the caller did not
  set, 50 with `LD_PRELOAD`, 51 with another `LD_LIBRARY_PATH`;
- a stand-in `libc.so`, an empty shared object with that soname, and
  others named `libfoo.so`, `libm.so.6` and `libc.so.6`;
- PIEs that name `/lib/ld-musl-x86_64.so.1`, or another interpreter, with
  various `DT_NEEDED` lists.

Checked:
- an admitted executable runs by the overlaid interpreter (status 42),
  its record says interp mode, launched, evidence, the hashes and the
  pins; `--library-path` reaches the program (43);
- the host's `/lib` is unchanged (its listing, and the identity and
  contents of an existing interpreter file), and the guard's scratch
  directory is gone;
- a wrong hash, another interpreter, no `DT_NEEDED`, a `DT_NEEDED` list
  without `libc.so` (`libc.so.6` alone included), a name musl would open
  as a file, a truncated ELF file, a file without its executable bit, a
  missing libc and an unwritable record are each refused before the run
  (status 2, nothing run);
- a failed `chdir` or `execve` in the namespace is recorded as not
  launched and no evidence; a failed attempt replaces an earlier record;
- the executable is resolved as the kernel resolves it
  (`link/../prog` through a symbolic link), and the record's path and
  hash are that file's;
- musl's reserved-name rule (`load_library`): a prefix match on `lib` +
  `c.` and the others, an exact match on the interpreter path;
- the environment pins: `LD_PRELOAD` removed, `LD_LIBRARY_PATH` removed or
  set to the given directories;
- a command-mode run is recorded as no evidence, with `--cwd` running the
  file the guard hashed (this needs no namespace).

The namespace cases are skipped, and said so, where `unshare -rm` or an
overlay mount in it is not available.
"""

import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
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
work = os.path.realpath(tempfile.mkdtemp(prefix="musl-run-guard-test.", dir=os.environ.get("TMPDIR") or "/var/tmp"))

FAKE_LD = r"""
static long sys4(long n, long a, long b, long c, long d) {
  long r; register long r10 __asm__("r10") = d;
  __asm__ volatile ("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10) : "rcx", "r11", "memory");
  return r;
}
static int pre(const char *s, const char *p) { while (*p) if (*s++ != *p++) return 0; return 1; }
static int eq(const char *s, const char *p) { while (*p) if (*s++ != *p++) return 0; return *s == 0; }
void cmain(long *sp) {
  long argc = sp[0];
  char **envp = (char **)(sp + 1 + argc + 1);
  int code = 42, lp = 0;
  for (char **e = envp; *e; e++) {
    if (pre(*e, "LD_PRELOAD=")) code = 50;
    if (pre(*e, "LD_LIBRARY_PATH=")) lp = eq(*e, "LD_LIBRARY_PATH=/profile/lib") ? 1 : 2;
    if (pre(*e, "LC_CTYPE=") && code == 42) code = 46;
  }
  struct { unsigned long h, flags, restorer, mask; } old;
  sys4(13, 13, 0, (long)&old, 8);
  if (old.h == 1 && code == 42) code = 44;
  if (code == 42 && lp == 1) code = 43;
  if (code == 42 && lp == 2) code = 51;
  sys4(60, code, 0, 0, 0);
}
__asm__(".globl _start\n_start:\n\tmov %rsp, %rdi\n\tand $-16, %rsp\n\tcall cmain\n\thlt\n");
"""


def sh(*cmd):
    subprocess.run(list(cmd), check=True, env=C_ENV, cwd=work, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)


def path(n):
    return os.path.join(work, n)


def build():
    with open(path("fake-ld.c"), "w") as f:
        f.write(FAKE_LD)
    with open(path("start.s"), "w") as f:
        f.write("\t.globl _start\n_start:\tmov $60, %eax\n\tmov $7, %edi\n\tsyscall\n"
                "\t.section .note.GNU-stack,\"\",@progbits\n")
    with open(path("empty.s"), "w") as f:
        f.write("\t.section .note.GNU-stack,\"\",@progbits\n")
    sh("gcc", "-static", "-nostdlib", "-fno-stack-protector", "-fno-pie", "-no-pie", "-O1", "fake-ld.c", "-o", "fake-ld")
    sh("as", "start.s", "-o", "start.o")
    sh("as", "empty.s", "-o", "empty.o")
    os.mkdir(path("lib"))
    sh("ld", "-shared", "-soname", "libc.so", "empty.o", "-o", "lib/libc.so")
    sh("ld", "-shared", "-soname", "libfoo.so", "empty.o", "-o", "lib/libfoo.so")
    sh("ld", "-shared", "-soname", "libm.so.6", "empty.o", "-o", "lib/libm.so.6")
    sh("ld", "-shared", "-soname", "libc.so.6", "empty.o", "-o", "lib/libc.so.6")
    pie = ["ld", "-pie", "-z", "now", "--no-as-needed", "start.o", "-Llib"]
    sh(*pie, "--dynamic-linker=" + g.INTERP, "-lc", "-o", "ok")
    sh(*pie, "--dynamic-linker=" + g.INTERP, "-lc", "-l:libm.so.6", "-o", "ok-libm")
    sh(*pie, "--dynamic-linker=/lib64/ld-linux-x86-64.so.2", "-lc", "-o", "glibc-interp")
    sh(*pie, "--dynamic-linker=" + g.INTERP, "-o", "no-needed")
    sh(*pie, "--dynamic-linker=" + g.INTERP, "-lfoo", "-o", "no-libc")
    sh(*pie, "--dynamic-linker=" + g.INTERP, "-l:libc.so.6", "-o", "libc6-only")
    sh(*pie, "--dynamic-linker=" + g.INTERP, "-lc", "-lfoo", "-o", "extra")
    with open(path("ok"), "rb") as f:
        ok = f.read()
    with open(path("elf-magic"), "wb") as f:
        f.write(ok[:4])
    with open(path("elf-partial"), "wb") as f:
        f.write(ok[:40])
    # ET_REL (1) in e_type: the guard's checks pass, the kernel's execve
    # refuses it (ENOEXEC).
    with open(path("bad-type"), "wb") as f:
        f.write(ok[:0x10] + b"\x01\x00" + ok[0x12:])
    os.chmod(path("bad-type"), 0o755)
    for n in ("start.s", "elf-magic", "elf-partial"):
        os.chmod(path(n), 0o755)
    shutil.copyfile(path("ok"), path("noexec"))
    os.chmod(path("noexec"), 0o644)


def run_guard(*args, env=None, cwd=None):
    tmp = path("tmp")
    os.makedirs(tmp, exist_ok=True)
    e = dict(env if env is not None else os.environ, TMPDIR=tmp)
    r = subprocess.run([sys.executable, "-I", guard] + list(args), env=e, capture_output=True, text=True, cwd=cwd)
    return r, sorted(os.listdir(tmp))


def host_lib_state():
    """The host's /lib listing, and the identity and contents of the
    interpreter path when it exists."""
    st = None
    if os.path.lexists(g.INTERP):
        s = os.lstat(g.INTERP)
        st = (s.st_dev, s.st_ino, s.st_mode, s.st_size, s.st_mtime_ns,
              g.sha256(g.INTERP) if os.path.isfile(g.INTERP) else None)
    return st, sorted(os.listdir(os.path.realpath("/lib")))


def record(p):
    try:
        with open(p) as f:
            return json.load(f)
    except (OSError, ValueError):
        return {}


try:
    build()
    h = g.sha256(path("fake-ld"))
    libc = f"--libc={path('fake-ld')}"
    hh = f"--sha256={h}"

    # The reserved-name rule and the ELF reader, without running anything.
    check("reserved: libc.so, libc.so.6, libm.so.6, libpthread.so.0 and the exact interpreter path resolve to musl itself",
          all(g.resolves_to_self(n) for n in ["libc.so", "libc.so.6", "libm.so.6", "libpthread.so.0", "libxnet.so", g.INTERP]))
    check("reserved: libcrypt.so, libfoo.so, ld-musl-x86_64.so.1 and libc (no dot) do not",
          not any(g.resolves_to_self(n) for n in ["libcrypt.so", "libfoo.so", "ld-musl-x86_64.so.1", "libc", "/lib/ld-musl-x86_64.so.2"]))
    interp, needed = g.check_exe(open(path("ok"), "rb").read())
    check("an admitted PIE: its interpreter and DT_NEEDED are read", (interp, needed) == (g.INTERP, ["libc.so"]), (interp, needed))
    _, needed = g.check_exe(open(path("ok-libm"), "rb").read())
    check("libm.so.6 beside libc.so is admitted (musl resolves both to itself)", needed == ["libc.so", "libm.so.6"], needed)
    base = {"PATH": "/usr/bin", "LD_PRELOAD": "/x.so", "LD_LIBRARY_PATH": "/y"}
    env = g.pinned_env(None, base)
    check("the pins: LD_PRELOAD and LD_LIBRARY_PATH removed", env == {"PATH": "/usr/bin"}, env)
    env = g.pinned_env("/profile/lib", base)
    check("the pins: LD_LIBRARY_PATH set to the given directories only", env == {"PATH": "/usr/bin", "LD_LIBRARY_PATH": "/profile/lib"}, env)

    # Refusals before the run: status 2, the reason, nothing left behind.
    for name, exe, want in [
            ("another interpreter", "glibc-interp", "not /lib/ld-musl-x86_64.so.1"),
            ("no DT_NEEDED", "no-needed", "DT_NEEDED names no library"),
            ("DT_NEEDED without libc.so", "no-libc", "does not name libc.so"),
            ("DT_NEEDED with libc.so.6 alone (not libc.so)", "libc6-only", "does not name libc.so"),
            ("a DT_NEEDED name musl would open as a file", "extra", "which musl would open as files"),
            ("not an ELF file", "start.s", "not an ELF file"),
            ("ELF magic alone", "elf-magic", "a truncated ELF header"),
            ("a partial ELF header", "elf-partial", "a truncated ELF header"),
            ("no executable bit", "noexec", "is not an executable regular file"),
            ("a missing executable", "absent", "cannot be read")]:
        r, left = run_guard(libc, hh, "--", path(exe))
        check(f"refused before the run: {name}", r.returncode == 2 and want in r.stderr and "Traceback" not in r.stderr and left == [],
              (r.returncode, r.stderr, left))
    r, left = run_guard(libc, "--sha256=" + "0" * 64, "--", path("ok"))
    check("refused before the run: the libc's hash is not the checked one", r.returncode == 2 and "has SHA-256" in r.stderr and left == [], (r.returncode, r.stderr))
    r, left = run_guard(f"--libc={path('absent')}", hh, "--", path("ok"))
    check("refused before the run: a missing libc", r.returncode == 2 and "the libc" in r.stderr and "Traceback" not in r.stderr and left == [], (r.returncode, r.stderr))
    r, left = run_guard(libc, hh, f"--record={path('no-such-dir/rec.json')}", "--", path("ok"))
    check("refused before the run: a record that cannot be written", r.returncode == 2 and "cannot be written" in r.stderr
          and "Traceback" not in r.stderr and left == [], (r.returncode, r.stderr))
    r, _ = run_guard(libc, hh, "--loader-arg=--preload=x", "--", path("ok"))
    check("refused: a loader argument in the ordinary launch", r.returncode == 2 and "--mode=command only" in r.stderr, r.stderr)

    # Command mode needs no namespace. With --cwd, the file run is the one
    # the guard hashed (the caller's ./t, not the working directory's).
    os.mkdir(path("cwd"))
    shutil.copyfile(path("ok"), path("t"))
    os.chmod(path("t"), 0o755)
    shutil.copyfile(path("ok-libm"), path("cwd/t"))
    os.chmod(path("cwd/t"), 0o755)
    rec = path("rec.json")
    r, left = run_guard("--mode=command", libc, hh, f"--record={rec}", f"--cwd={path('cwd')}", "--", "./t", cwd=work)
    data = record(rec)
    check("command mode: run and recorded as no evidence, the hashed file run under --cwd",
          r.returncode == 42 and data.get("mode") == "command" and data.get("launched") is True
          and data.get("evidence") is False and "not evidence" in data.get("note", "") and left == []
          and data.get("exe") == path("t") and data.get("exe_sha256") == g.sha256(path("t")), (r.returncode, r.stderr, data))

    probe = subprocess.run(["unshare", "-rm", "true"], capture_output=True)
    ov = path("ovprobe")
    for d in ("lower", "upper", "work", "merged"):
        os.makedirs(os.path.join(ov, d))
    ovprobe = probe.returncode == 0 and subprocess.run(
        ["unshare", "-rm", "mount", "-t", "overlay", "overlay", "-o",
         f"lowerdir={ov}/lower,upperdir={ov}/upper,workdir={ov}/work", f"{ov}/merged"], capture_output=True).returncode == 0
    ns_cases = ["the ordinary launch", "the record", "--library-path", "the host's /lib", "a failed chdir", "a failed execve",
                "a failed attempt replaces the record", "the executable resolved by the kernel's rules"]
    if not ovprobe:
        why = "unshare -rm is not available here" if probe.returncode != 0 else "an overlay mount in unshare -rm is not available here"
        for n in ns_cases:
            skip(n, why)
    else:
        before = host_lib_state()
        # The caller's environment has no locale variable: the guard's
        # Python adds LC_CTYPE to its own, which the program must not see.
        quiet = {k: v for k, v in os.environ.items() if k not in ("LC_ALL", "LC_CTYPE", "LANG")}
        r, left = run_guard(libc, hh, f"--record={rec}", "--", path("ok"), env=dict(quiet, LD_PRELOAD="/nonexistent.so"))
        data = record(rec)
        check("the ordinary launch runs the overlaid interpreter (status 42: not the program's 7, the pins and default SIGPIPE seen)",
              r.returncode == 42, (r.returncode, r.stderr))
        check("the record: interp mode, launched, evidence, the hashes, the pins and the uid",
              data.get("mode") == "interp" and data.get("launched") is True and data.get("evidence") is True and data.get("status") == 42
              and data.get("libc_sha256") == h and data.get("copy_sha256") == h and data.get("interp_sha256_in_namespace") == h
              and data.get("exe_sha256") == g.sha256(path("ok")) and data.get("ld_preload") == "unset"
              and data.get("ld_library_path") == "unset" and data.get("needed") == ["libc.so"] and data.get("uid_in_run") == 0
              and "error" not in data and left == [], data)
        r, left = run_guard(libc, hh, "--library-path=/profile/lib", "--", path("ok"), env=quiet)
        check("--library-path: the program sees LD_LIBRARY_PATH=/profile/lib (status 43)", r.returncode == 43 and left == [], (r.returncode, r.stderr))
        check("the host's /lib is unchanged", host_lib_state() == before, (before, host_lib_state()))
        r, left = run_guard(libc, hh, f"--record={rec}", f"--cwd={path('absent-dir')}", "--", path("ok"))
        data = record(rec)
        check("a failed chdir: not launched, no evidence", r.returncode == 2 and "did not run" in r.stderr and data.get("launched") is False
              and data.get("evidence") is False and "setup" in data.get("error", "") and left == [], (r.returncode, r.stderr, data))
        r, left = run_guard(libc, hh, f"--record={rec}", "--", path("bad-type"))
        data = record(rec)
        check("a failed execve: not launched, no evidence", r.returncode == 2 and data.get("launched") is False
              and data.get("evidence") is False and "execve" in data.get("error", "") and left == [], (r.returncode, r.stderr, data))
        r, _ = run_guard(libc, hh, f"--record={rec}", "--", path("ok"))
        first = record(rec).get("evidence")
        r, _ = run_guard(libc, "--sha256=" + "0" * 64, f"--record={rec}", "--", path("ok"))
        data = record(rec)
        check("a failed attempt replaces an earlier positive record", first is True and r.returncode == 2
              and data.get("evidence") is False and data.get("launched") is False and "has SHA-256" in data.get("error", ""), data)
        # link -> d/sub: the kernel resolves link/../prog to d/prog; a
        # lexical normalization would give ./prog, another program.
        os.makedirs(path("d/sub"))
        os.symlink(path("d/sub"), path("link"))
        shutil.copyfile(path("ok"), path("d/prog"))
        shutil.copyfile(path("ok-libm"), path("prog"))
        os.chmod(path("d/prog"), 0o755)
        os.chmod(path("prog"), 0o755)
        r, _ = run_guard(libc, hh, f"--record={rec}", "--", path("link") + "/../prog")
        data = record(rec)
        check("the executable resolved by the kernel's rules (link/../prog through a symbolic link)",
              r.returncode == 42 and data.get("exe") == path("d/prog") and data.get("exe_sha256") == g.sha256(path("d/prog"))
              and data.get("needed") == ["libc.so"], (r.returncode, r.stderr, data))
finally:
    # The overlay probe's work directory is left without permissions:
    # directories only are made traversable again.
    for top, dirs, _files in os.walk(work):
        for d in dirs:
            os.chmod(os.path.join(top, d), 0o700)
    shutil.rmtree(work)

print(f"musl-run-guard-test: {count} results")
sys.exit(1 if fails else 0)
