"""Unit tests of scripts/musl_run_guard.py (docs/TRUST.md, *musl's dynamic
loader*, *Identity*; docs/design/MUSL-SHARED.md, I11; run by tests/run.sh,
area scripts). They need no musl build. The host's `gcc`, `as` and `ld`
build:
- a stand-in interpreter, a static program the kernel runs at its entry
  (so a run that reaches it ran the file the overlay placed at the
  interpreter path). Run as the interpreter (one argument), it exits
  with status 42 when it sees the guard's pins: the environment, default
  `SIGPIPE` and `SIGXFSZ`, the caller's `argv[0]` (`EXPECT_ARGV0`) and a
  snapshot under the guard's scratch directory as `AT_EXECFN`; else 43
  with `LD_LIBRARY_PATH=/profile/lib`, 44 or 45 with `SIGPIPE` or
  `SIGXFSZ` ignored, 46 with an `LC_CTYPE` the caller did not set, 47 or
  48 for another `argv[0]` or `AT_EXECFN`, 50 with `LD_PRELOAD`, 51 with
  another `LD_LIBRARY_PATH`; `EXIT_WITH=2` or `EXIT_WITH=127` makes it
  exit with that status (a program's own 2, a loader's 127 before the
  entry). `FORK_CHILD=1` leaves a sleeping child,
  `SELF_KILL=1` ends it by `SIGTERM`, `SLEEP=1` makes it wait. Run as a
  command (two arguments), it exits with 100 plus its operand's size
  modulo 100, so a command-mode run tells which file it was given;
- a stand-in `libc.so`, an empty shared object with that soname, and
  others named `libfoo.so`, `libm.so.6`, `libc.so.6` and the interpreter
  path itself;
- PIEs that name `/lib/ld-musl-x86_64.so.1`, or another interpreter, with
  various `DT_NEEDED` lists, and copies with a program header patched.

Checked:
- the reserved-name rule (`load_library`): a prefix match on `lib` +
  `c.` and the others, an exact match on musl's own name;
- the ELF reading: `PT_DYNAMIC` read at its `p_vaddr`, refusals of a
  missing `DT_NULL`, a mapped `PT_INTERP` name other than the file's,
  and truncated headers;
- refusals before the run (status 2, nothing run, no traceback): a wrong
  hash, another interpreter, no `DT_NEEDED`, a list without `libc.so`
  (`libc.so.6` alone included), a name that does not resolve to musl
  itself, a file without its executable bit, a FIFO (executable or libc),
  an executable or libc hash other than the one given, a malformed hash,
  a trailing
  `/` or a missing directory before `..` (as `execve` resolves the
  pathname), a missing input, a record whose directory is missing (as
  spelled: `missing/..`), a record naming an input (the executable or
  the libc, left intact), an empty `--record=` or `--cwd=`, a loader
  argument in the ordinary launch; an argument error replaces an earlier
  record;
- the environment pins (`pinned_env`), and an environment entry with an
  empty name refused (`caller_env`); a host machine other than `x86_64`
  refused (`check_host`, with the machine given);
- command mode: the loader's operand is the snapshot of the file hashed,
  not a decoy of the same name in the `--cwd` directory (the stand-in
  loader's status gives its operand's size), with
  `TMPDIR` absolute or relative, recorded as no evidence (no namespace
  needed);
- in the namespace: the ordinary launch and its record, the same with
  `SIGCHLD` ignored by the caller, with a process of a non-UTF-8 name on
  the host, and with the program's own status 2 or 127, `--library-path`
  setting the program's `LD_LIBRARY_PATH`, the caller's `LD_DEBUG` and
  `LD_DEBUG_OUTPUT` making no log from the namespace tools, the pending
  record seen during a run, the host's `/lib` unchanged (its listing,
  and the identity and contents of an existing interpreter file), a
  failed `chdir` or `execve` recorded as not launched, a failed attempt
  replacing an earlier record, the executable resolved by the kernel's
  rules (`link/../prog`), a relative `TMPDIR` with `--cwd`, a descendant
  killed and reaped (no evidence), a run ended by a signal (launch not
  confirmed), and cancellation by `SIGTERM` to the guard.

The namespace cases are skipped, and said so, where `unshare -rm` or an
overlay mount in it is not available (a missing tool included).
"""

import sys

sys.dont_write_bytecode = True  # before the other imports

import importlib.util
import json
import os
import shutil
import signal
import subprocess
import tempfile
import time

# This runner's own waits need SIGCHLD's default disposition.
signal.signal(signal.SIGCHLD, signal.SIG_DFL)
root = os.path.dirname(os.path.dirname(os.path.realpath(__file__)))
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


# The stand-in's control variables come only from the cases that set them.
for v in ("EXPECT_ARGV0", "FORK_CHILD", "SELF_KILL", "SLEEP", "EXIT_WITH", "LD_PRELOAD", "LD_LIBRARY_PATH"):
    os.environ.pop(v, None)
C_ENV = dict(os.environ, LC_ALL="C")
_tmp = os.environ.get("TMPDIR") or "/var/tmp"
if not os.path.isdir(_tmp):  # as the kernel resolves it: `missing/..` fails
    sys.exit(f"musl-run-guard-test: TMPDIR {_tmp} is not a directory")
work = os.path.realpath(tempfile.mkdtemp(prefix="musl-run-guard-test.", dir=os.path.realpath(_tmp)))

FAKE_LD = r"""
static long sys(long n, long a, long b, long c, long d) {
  long r; register long r10 __asm__("r10") = d;
  __asm__ volatile ("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10) : "rcx", "r11", "memory");
  return r;
}
static int pre(const char *s, const char *p) { while (*p) if (*s++ != *p++) return 0; return 1; }
static int eq(const char *s, const char *p) { while (*p) if (*s++ != *p++) return 0; return *s == 0; }
static int has(const char *s, const char *p) { for (; *s; s++) if (pre(s, p)) return 1; return 0; }
static void quit(long code) { sys(60, code, 0, 0, 0); }
static int ignored(int sig) {
  struct { unsigned long h, flags, restorer, mask; } old;
  sys(13, sig, 0, (long)&old, 8);
  return old.h == 1;
}
void cmain(long *sp) {
  long argc = sp[0];
  char **argv = (char **)(sp + 1);
  char **envp = argv + argc + 1;
  char **e = envp;
  while (*e) e++;
  unsigned long *auxv = (unsigned long *)(e + 1);
  /* Command mode: the loader's operand; the status tells the files apart. */
  if (argc == 2) {
    long fd = sys(2, (long)argv[1], 0, 0, 0);
    if (fd < 0) quit(99);
    quit(100 + sys(8, fd, 0, 2, 0) % 100);
  }
  int code = 42, lp = 0;
  const char *want0 = 0;
  for (e = envp; *e; e++) {
    if (pre(*e, "LD_PRELOAD=")) code = 50;
    if (pre(*e, "LD_LIBRARY_PATH=")) lp = eq(*e, "LD_LIBRARY_PATH=/profile/lib") ? 1 : 2;
    if (pre(*e, "LC_CTYPE=") && code == 42) code = 46;
    if (pre(*e, "EXPECT_ARGV0=")) want0 = *e + 13;
    if (eq(*e, "FORK_CHILD=1") && sys(57, 0, 0, 0, 0) == 0) for (;;) sys(34, 0, 0, 0, 0);
    if (eq(*e, "SELF_KILL=1")) sys(62, sys(39, 0, 0, 0, 0), 15, 0, 0);
    if (eq(*e, "SLEEP=1")) for (;;) sys(34, 0, 0, 0, 0);
    if (eq(*e, "EXIT_WITH=2")) quit(2);
    if (eq(*e, "EXIT_WITH=127")) quit(127);
  }
  const char *execfn = 0;
  for (unsigned long *a = auxv; a[0]; a += 2) if (a[0] == 31) execfn = (const char *)a[1];
  if (code == 42 && ignored(13)) code = 44;
  if (code == 42 && ignored(25)) code = 45;
  if (code == 42 && want0 && !eq(argv[0], want0)) code = 47;
  if (code == 42 && !(execfn && has(execfn, "/musl-run-guard."))) code = 48;
  if (code == 42 && lp == 1) code = 43;
  if (code == 42 && lp == 2) code = 51;
  quit(code);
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
    sh("ld", "-shared", "-soname", g.INTERP, "empty.o", "-o", "lib/interpname.so")
    pie = ["ld", "-pie", "-z", "now", "--no-as-needed", "start.o", "-Llib"]
    sh(*pie, "--dynamic-linker=" + g.INTERP, "-lc", "-o", "ok")
    sh(*pie, "--dynamic-linker=" + g.INTERP, "-lc", "-l:libm.so.6", "-o", "ok-libm")
    sh(*pie, "--dynamic-linker=" + g.INTERP, "-lc", "lib/interpname.so", "-o", "ok-self")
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
    # Program-header patches (p_offset at +8, p_vaddr at +16, p_filesz at +32).
    import struct
    phoff, = struct.unpack_from("<Q", ok, 0x20)
    phnum, = struct.unpack_from("<H", ok, 0x38)
    hdr = {}
    for i in range(phnum):
        t, = struct.unpack_from("<I", ok, phoff + 56 * i)
        hdr.setdefault(t, phoff + 56 * i)

    def patched(name, t, field, value):
        b = bytearray(ok)
        struct.pack_into("<Q", b, hdr[t] + field, value)
        with open(path(name), "wb") as f:
            f.write(bytes(b))
        os.chmod(path(name), 0o755)

    # PT_DYNAMIC's p_offset past the end of the file: musl reads it at
    # p_vaddr, and so does the guard.
    patched("dyn-moved", g.PT_DYNAMIC, 8, len(ok) + 0x1000)
    # A loadable segment with no file contents (only BSS) whose p_offset
    # is past the end of the file: PT_GNU_STACK's header made into one.
    b = bytearray(ok)
    struct.pack_into("<I", b, hdr[0x6474e551], g.PT_LOAD)
    struct.pack_into("<QQQQQ", b, hdr[0x6474e551] + 8, len(ok) + 0x1000, 0x800000, 0x800000, 0, 0x100)
    with open(path("bss-load"), "wb") as f:
        f.write(bytes(b))
    dyn_off, = struct.unpack_from("<Q", ok, hdr[g.PT_DYNAMIC] + 8)
    k = 0
    while struct.unpack_from("<q", ok, dyn_off + 16 * k)[0] != g.DT_NULL:
        k += 1
    patched("dyn-nonull", g.PT_DYNAMIC, 32, 16 * k)
    patched("interp-moved", g.PT_INTERP, 16, 0x10)
    # ET_REL (1) in e_type: the guard's checks pass, the kernel's execve
    # refuses it (ENOEXEC).
    with open(path("bad-type"), "wb") as f:
        f.write(ok[:0x10] + b"\x01\x00" + ok[0x12:])
    os.chmod(path("bad-type"), 0o755)
    for n in ("start.s", "elf-magic", "elf-partial"):
        os.chmod(path(n), 0o755)
    shutil.copyfile(path("ok"), path("noexec"))
    os.chmod(path("noexec"), 0o644)


def exe_hash(args, cwd=None):
    """--exe-sha256 of the executable after `--` (as the image check's
    recorded hash), or of no file (64 zeros) when it is not a regular
    file."""
    exe = os.path.join(cwd or os.getcwd(), args[args.index("--") + 1])
    return "--exe-sha256=" + (g.sha256(exe) if os.path.isfile(exe) else "0" * 64)


def run_guard(*args, env=None, cwd=None, tmpdir=None, timeout=60, exe_sha=True, sigchld_ignored=False):
    """The guard's run on ARGS, given the executable's own hash first
    unless EXE_SHA is false, started with SIGCHLD ignored if
    SIGCHLD_IGNORED."""
    tmp = path("tmp")
    os.makedirs(tmp, exist_ok=True)
    e = dict(env if env is not None else os.environ, TMPDIR=tmpdir or tmp)
    args = ([exe_hash(args, cwd)] if exe_sha else []) + list(args)
    pre = (lambda: signal.signal(signal.SIGCHLD, signal.SIG_IGN)) if sigchld_ignored else None
    r = subprocess.run([sys.executable, "-I", "-B", guard] + args, env=e, capture_output=True, text=True, cwd=cwd,
                       timeout=timeout, preexec_fn=pre)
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


def runs(cmd):
    """CMD exits 0; a missing tool is a failure to run, not an error."""
    try:
        return subprocess.run(cmd, capture_output=True).returncode == 0
    except OSError:
        return False


try:
    build()
    h = g.sha256(path("fake-ld"))
    libc = f"--libc={path('fake-ld')}"
    hh = f"--sha256={h}"
    rec = path("rec.json")

    # The reserved-name rule and the ELF reader, without running anything.
    check("reserved: libc.so, libc.so.6, libm.so.6, libpthread.so.0 and the exact interpreter path resolve to musl itself",
          all(g.resolves_to_self(n) for n in ["libc.so", "libc.so.6", "libm.so.6", "libpthread.so.0", "libxnet.so", g.INTERP]))
    check("reserved: libcrypt.so, libfoo.so, ld-musl-x86_64.so.1 and libc (no dot) do not",
          not any(g.resolves_to_self(n) for n in ["libcrypt.so", "libfoo.so", "ld-musl-x86_64.so.1", "libc", "/lib/ld-musl-x86_64.so.2"]))
    check("reserved: the interpreter path is not musl's name when PT_INTERP is not mapped (musl's name is then libc.so)",
          not g.resolves_to_self(g.INTERP, "libc.so"))
    interp, needed = g.check_exe(open(path("ok"), "rb").read())
    check("an admitted PIE: its interpreter and DT_NEEDED are read", (interp, needed) == (g.INTERP, ["libc.so"]), (interp, needed))
    _, needed = g.check_exe(open(path("bss-load"), "rb").read())
    check("a loadable segment with no file contents (only BSS), its p_offset past the end of the file, is no refusal", needed == ["libc.so"], needed)
    _, needed = g.check_exe(open(path("dyn-moved"), "rb").read())
    check("PT_DYNAMIC is read where it is loaded (p_vaddr), as musl reads it, not at a stale p_offset (past the file's end)", needed == ["libc.so"], needed)
    _, needed = g.check_exe(open(path("ok-libm"), "rb").read())
    check("libm.so.6 beside libc.so is admitted (musl resolves both to itself)", needed == ["libc.so", "libm.so.6"], needed)
    _, needed = g.check_exe(open(path("ok-self"), "rb").read())
    check("the exact interpreter path beside libc.so is admitted (musl's own name, PT_INTERP mapped)",
          needed == ["libc.so", g.INTERP], needed)
    try:
        g.caller_env(b"PATH=/usr/bin\0=x\0")
        refused = False
    except g.GuardError as e:
        refused = "empty name" in str(e)
    check("an environment entry with an empty name is refused by the guard before the launch (Python's mapping cannot hold it)", refused)
    try:
        g.check_host("aarch64")
        refused = False
    except g.GuardError as e:
        refused = "the guard requires x86_64" in str(e)
    check("a host whose machine (uname) is not x86_64 is refused", refused)
    try:
        g.check_host("x86_64")
        host_ok = True
    except g.GuardError:
        host_ok = False
    check("an x86_64 host is admitted", host_ok)
    base = {"PATH": "/usr/bin", "LD_PRELOAD": "/x.so", "LD_LIBRARY_PATH": "/y"}
    env = g.pinned_env(None, base)
    check("the pins: LD_PRELOAD and LD_LIBRARY_PATH removed", env == {"PATH": "/usr/bin"}, env)
    env = g.pinned_env("/profile/lib", base)
    check("the pins: LD_LIBRARY_PATH set to the given directories only", env == {"PATH": "/usr/bin", "LD_LIBRARY_PATH": "/profile/lib"}, env)

    # Refusals before the run: status 2, the reason, nothing left behind.
    os.mkfifo(path("fifo"))
    for name, exe, want in [
            ("another interpreter", "glibc-interp", "not /lib/ld-musl-x86_64.so.1"),
            ("no DT_NEEDED", "no-needed", "DT_NEEDED names no library"),
            ("DT_NEEDED without libc.so", "no-libc", "does not name libc.so"),
            ("DT_NEEDED with libc.so.6 alone (not libc.so)", "libc6-only", "does not name libc.so"),
            ("a DT_NEEDED name that does not resolve to musl itself", "extra", "which do not resolve to musl itself"),
            ("not an ELF file", "start.s", "not an ELF file"),
            ("ELF magic alone", "elf-magic", "a truncated ELF header"),
            ("a partial ELF header", "elf-partial", "a truncated ELF header"),
            ("PT_DYNAMIC without DT_NULL inside it", "dyn-nonull", "no DT_NULL entry inside it"),
            ("PT_INTERP's mapped name not its name in the file", "interp-moved", "PT_INTERP's mapped name"),
            ("no executable bit", "noexec", "is not executable by the caller"),
            ("a FIFO (opened without blocking, refused before reading)", "fifo", "is not a regular file"),
            ("a trailing / after a file (as execve refuses it)", "ok/", "cannot be opened"),
            ("a missing directory before .. (as execve refuses it)", "missing/../ok", "cannot be opened"),
            ("a missing executable", "absent", "cannot be opened")]:
        r, left = run_guard(libc, hh, "--", path(exe), timeout=20)
        check(f"refused before the run: {name}", r.returncode == 2 and want in r.stderr and "Traceback" not in r.stderr and left == [],
              (r.returncode, r.stderr, left))
    r, left = run_guard(libc, "--sha256=" + "0" * 64, "--", path("ok"))
    check("refused before the run: the libc's hash is not the checked one", r.returncode == 2 and "has SHA-256" in r.stderr and left == [], (r.returncode, r.stderr))
    r, left = run_guard(libc, hh, "--", path("ok"), exe_sha=False)
    check("refused before the run: no --exe-sha256", r.returncode == 2 and "--exe-sha256 are required" in r.stderr and left == [], (r.returncode, r.stderr))
    r, left = run_guard(libc, hh, "--exe-sha256=" + "0" * 64, "--", path("ok"), exe_sha=False)
    check("refused before the run: the executable's hash is not the checked image's", r.returncode == 2
          and "not the checked image's" in r.stderr and left == [], (r.returncode, r.stderr))
    r, left = run_guard(libc, hh, "--exe-sha256=" + "g" * 64, "--", path("ok"), exe_sha=False)
    check("refused before the run: an --exe-sha256 that is not 64 hexadecimal digits", r.returncode == 2
          and "is not 64 hexadecimal digits" in r.stderr and left == [], (r.returncode, r.stderr))
    r, left = run_guard(f"--libc={path('absent')}", hh, "--", path("ok"))
    check("refused before the run: a missing libc", r.returncode == 2 and "the libc" in r.stderr and "Traceback" not in r.stderr and left == [], (r.returncode, r.stderr))
    r, left = run_guard(f"--libc={path('fifo')}", hh, "--", path("ok"), timeout=20)
    check("refused before the run: a FIFO as the libc", r.returncode == 2 and "is not a regular file" in r.stderr and left == [], (r.returncode, r.stderr))
    r, left = run_guard(libc, hh, f"--record={path('no-such-dir/rec.json')}", "--", path("ok"))
    check("refused before the run: a record whose directory does not exist", r.returncode == 2 and "its directory does not exist" in r.stderr
          and "Traceback" not in r.stderr and left == [], (r.returncode, r.stderr))
    shutil.copyfile(path("ok"), path("victim"))
    os.chmod(path("victim"), 0o755)
    hv = g.sha256(path("victim"))
    r, left = run_guard(libc, hh, f"--record={path('victim')}", "--", path("victim"))
    check("refused before the run: a record naming the executable, which is left intact",
          r.returncode == 2 and "is the run's input" in r.stderr and g.sha256(path("victim")) == hv and left == [], (r.returncode, r.stderr))
    r, left = run_guard(libc, hh, f"--record={path('missing')}/../victim", "--", path("victim"))
    check("refused before the run: a record spelled through a missing directory (missing/..), the executable left intact",
          r.returncode == 2 and "its directory does not exist" in r.stderr and g.sha256(path("victim")) == hv and left == [], (r.returncode, r.stderr))
    shutil.copyfile(path("fake-ld"), path("libc-victim"))
    r, left = run_guard(f"--libc={path('libc-victim')}", hh, f"--record={path('libc-victim')}", "--", path("ok"))
    check("refused before the run: a record naming the libc, which is left intact",
          r.returncode == 2 and "is the run's input" in r.stderr and g.sha256(path("libc-victim")) == h and left == [], (r.returncode, r.stderr))
    r, left = run_guard(libc, hh, f"--record={path('absent-exe')}", "--", path("absent-exe"))
    check("refused before the run: a record naming the executable's path while it is absent", r.returncode == 2
          and "is the run's input" in r.stderr and not os.path.exists(path("absent-exe")), (r.returncode, r.stderr))
    os.makedirs(path("build"))
    os.symlink(path("build/app"), path("app-link"))
    r, left = run_guard(libc, hh, f"--record={path('build')}/app", "--", path("app-link"))
    check("refused before the run: a record at the absent file a symbolic link input leads to", r.returncode == 2
          and "is the run's input" in r.stderr and not os.path.exists(path("build/app")), (r.returncode, r.stderr))
    r, left = run_guard(libc, hh, "--record=/lib", "--", path("ok"))
    check("refused before the run: a record named /lib itself", r.returncode == 2 and "which the guard never writes" in r.stderr
          and os.path.isdir("/lib"), (r.returncode, r.stderr))
    r, left = run_guard(libc, hh, "--record=/lib/musl-run-guard-test.json", "--", path("ok"))
    check("refused before the run: a record in the host's /lib", r.returncode == 2 and "which the guard never writes" in r.stderr
          and not os.path.exists("/lib/musl-run-guard-test.json"), (r.returncode, r.stderr))
    r, left = run_guard(libc, hh, "--", path("ok"), tmpdir=path("missing") + "/..")
    check("refused before the run: a TMPDIR spelled through a missing directory (missing/..)", r.returncode == 2
          and "is not a directory" in r.stderr, (r.returncode, r.stderr))
    # Standard error a full device: the failure record is still written,
    # and the status is still 2.
    with open(rec, "w") as f:
        json.dump({"launched": True, "evidence": True, "status": 0}, f)
    with open("/dev/full", "w") as full:
        r = subprocess.run([sys.executable, "-I", "-B", guard, libc, "--sha256=" + "0" * 64, exe_hash(["--", path("ok")]),
                            f"--record={rec}", "--", path("ok")], env=dict(os.environ, TMPDIR=path("tmp")),
                           stdout=subprocess.DEVNULL, stderr=full)
    data = record(rec)
    r2 = subprocess.run([sys.executable, "-I", "-B", guard, libc, "--sha256=" + "0" * 64, exe_hash(["--", path("ok")]),
                         f"--record={rec}2", "--", path("ok")], env=dict(os.environ, TMPDIR=path("tmp")),
                        stdout=subprocess.DEVNULL, preexec_fn=lambda: os.close(2))
    data2 = record(rec + "2")
    check("standard error closed at the start: the failure record is written and the status is 2", r2.returncode == 2
          and data2.get("evidence") is False and "has SHA-256" in data2.get("error", ""), (r2.returncode, data2))
    check("standard error unwritable: the failure record is written and the status is 2", r.returncode == 2
          and data.get("evidence") is False and "has SHA-256" in data.get("error", ""), (r.returncode, data))
    for opt, want in [("--record=", "--record= names no file"), ("--cwd=", "--cwd= names no directory")]:
        r, left = run_guard(libc, hh, opt, "--", path("ok"))
        check(f"refused before the run: an empty {opt}", r.returncode == 2 and want in r.stderr and left == [], (r.returncode, r.stderr))
    r, _ = run_guard(libc, hh, "--loader-arg=--preload=x", "--", path("ok"))
    check("refused: a loader argument in the ordinary launch", r.returncode == 2 and "--mode=command only" in r.stderr, r.stderr)
    with open(rec, "w") as f:
        json.dump({"launched": True, "evidence": True, "status": 2}, f)
    r, _ = run_guard(libc, hh, f"--record={rec}", "--loader-arg=--preload=x", "--", path("ok"))
    data = record(rec)
    check("an argument error replaces an earlier positive record", r.returncode == 2 and data.get("evidence") is False
          and data.get("launched") is False and "--mode=command only" in data.get("error", ""), data)

    # Command mode needs no namespace. With --cwd, the loader's operand is
    # the snapshot of the file the guard hashed (the caller's ./t, not the
    # working directory's decoy): the stand-in's status is 100 + its
    # operand's size modulo 100.
    os.mkdir(path("cwd"))
    shutil.copyfile(path("ok"), path("t"))
    os.chmod(path("t"), 0o755)
    # The decoy's size is chosen to differ from ./t's modulo 100.
    with open(path("cwd/t"), "wb") as f:
        f.write(b"\0" * (100 + (os.path.getsize(path("t")) + 50) % 100))
    os.chmod(path("cwd/t"), 0o755)
    size_t, size_cwd = os.path.getsize(path("t")) % 100, os.path.getsize(path("cwd/t")) % 100
    check("fixture: the two ./t files' sizes differ modulo 100", size_t != size_cwd, (size_t, size_cwd))
    for tmpdir, what in [(None, ""), ("tmp", ", TMPDIR relative")]:
        r, left = run_guard("--mode=command", libc, hh, f"--record={rec}", f"--cwd={path('cwd')}", "--", "./t", cwd=work, tmpdir=tmpdir)
        data = record(rec)
        check(f"command mode: run and recorded as no evidence, the loader given the hashed file's snapshot, not the --cwd decoy{what}",
              r.returncode == 100 + size_t and data.get("mode") == "command" and data.get("launched") is True
              and data.get("evidence") is False and "not evidence" in data.get("note", "") and left == []
              and data.get("exe") == path("t") and data.get("exe_sha256") == g.sha256(path("t")), (r.returncode, r.stderr, data))

    ov = path("ovprobe")
    for d in ("lower", "upper", "work", "merged"):
        os.makedirs(os.path.join(ov, d))
    have_unshare = runs(["unshare", "-rm", "true"])
    ovprobe = have_unshare and runs(["unshare", "-rm", "mount", "--no-mtab", "-t", "overlay", "overlay", "-o",
                                     f"lowerdir={ov}/lower,upperdir={ov}/upper,workdir={ov}/work", f"{ov}/merged"])
    ns_cases = ["the ordinary launch", "the record", "--library-path", "LD_DEBUG and LD_DEBUG_OUTPUT from the caller", "the host's /lib", "a failed chdir", "a failed execve",
                "a failed attempt replaces the record", "the executable resolved by the kernel's rules",
                "a relative TMPDIR with --cwd", "a descendant left behind", "a signal ends the run", "the pending record", "cancellation",
                "SIGCHLD ignored by the caller", "the program's own status 2", "the program's own status 127",
                "a host process with a non-UTF-8 name"]
    if not ovprobe:
        why = "unshare -rm is not available here" if not have_unshare else "an overlay mount in unshare -rm is not available here"
        for n in ns_cases:
            skip(n, why)
    else:
        before = host_lib_state()
        # The caller's environment has no locale variable: the guard's
        # Python may add LC_CTYPE to its own (PEP 538, where the build and
        # its locales coerce), which the program must not see.
        quiet = {k: v for k, v in os.environ.items() if k not in ("LC_ALL", "LC_CTYPE", "LANG")}
        r, left = run_guard(libc, hh, f"--record={rec}", "--", path("ok"),
                            env=dict(quiet, LD_PRELOAD="/nonexistent.so", EXPECT_ARGV0=path("ok")))
        data = record(rec)
        check("the ordinary launch runs the overlaid interpreter (status 42: not the program's 7; the pins, default SIGPIPE "
              "and SIGXFSZ, the caller's argv[0] and the snapshot as AT_EXECFN seen)", r.returncode == 42, (r.returncode, r.stderr))
        check("the record: interp mode, launched, evidence, the hashes, the pins and the uid",
              data.get("mode") == "interp" and data.get("launched") is True and data.get("evidence") is True and data.get("status") == 42
              and data.get("libc_sha256") == h and data.get("copy_sha256") == h and data.get("interp_sha256_in_namespace") == h
              and data.get("exe_sha256") == g.sha256(path("ok")) == data.get("exe_sha256_expected") and data.get("ld_preload") == "unset"
              and "ld_library_path" in data and data["ld_library_path"] is None and data.get("needed") == ["libc.so"] and data.get("uid_in_run") == 0
              and "error" not in data and left == [], data)
        r, left = run_guard(libc, hh, "--library-path=/profile/lib", "--", path("ok"), env=quiet)
        check("--library-path: the program sees LD_LIBRARY_PATH=/profile/lib (status 43)", r.returncode == 43 and left == [], (r.returncode, r.stderr))
        # The glibc loader's diagnostics in the caller's environment: only
        # the guard's own Python (the caller's process) writes a log; the
        # namespace tools (unshare, the helper's Python, mount) do not.
        dbg = path("lddbg")
        os.makedirs(dbg, exist_ok=True)
        p = subprocess.Popen([sys.executable, "-I", "-B", guard, libc, hh, "--exe-sha256=" + g.sha256(path("ok")), "--", path("ok")],
                             env=dict(quiet, TMPDIR=path("tmp"), LD_DEBUG="libs", LD_DEBUG_OUTPUT=os.path.join(dbg, "log")),
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        p.wait(timeout=60)
        logs = sorted(os.listdir(dbg))
        check("LD_DEBUG and LD_DEBUG_OUTPUT from the caller: no log from the namespace tools (status 42)",
              p.returncode == 42 and set(logs) <= {f"log.{p.pid}"}, (p.returncode, logs))
        # The caller ignores SIGCHLD: the guard's children's statuses are
        # not lost (the mount's, the program's).
        r, left = run_guard(libc, hh, f"--record={rec}", "--", path("ok"), env=quiet, sigchld_ignored=True)
        data = record(rec)
        check("SIGCHLD ignored by the caller: the program's status 42, launched, evidence", r.returncode == 42
              and data.get("status") == 42 and data.get("evidence") is True and left == [], (r.returncode, r.stderr, data))
        for code in (2, 127):
            r, left = run_guard(libc, hh, f"--record={rec}", "--", path("ok"), env=dict(quiet, EXIT_WITH=str(code)))
            data = record(rec)
            check(f"the program's own status {code}: launched, its status recorded, no error", r.returncode == code
                  and data.get("status") == code and data.get("launched") is True and data.get("evidence") is True
                  and "error" not in data and left == [],
                  (r.returncode, r.stderr, data))
        # A process on the host whose name is not UTF-8 (the /proc scan
        # reads bytes).
        odd = subprocess.Popen([sys.executable, "-I", "-B", "-c",
                                "import ctypes, time; ctypes.CDLL(None).prctl(15, b'\\xff\\xfeodd', 0, 0, 0); time.sleep(30)"])
        try:
            time.sleep(0.3)
            r, left = run_guard(libc, hh, f"--record={rec}", "--", path("ok"), env=quiet)
            data = record(rec)
            check("a host process with a non-UTF-8 name: the run is unaffected", r.returncode == 42 and data.get("evidence") is True
                  and "Traceback" not in r.stderr and left == [], (r.returncode, r.stderr, data))
        finally:
            odd.kill()
            odd.wait()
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
        r, left = run_guard(libc, hh, f"--record={rec}", f"--cwd={path('cwd')}", "--", path("ok"), cwd=work, tmpdir="tmp")
        check("a relative TMPDIR with --cwd: the run uses absolute scratch paths", r.returncode == 42 and left == [], (r.returncode, r.stderr))
        r, left = run_guard(libc, hh, f"--record={rec}", "--", path("ok"), env=dict(os.environ, FORK_CHILD="1"))
        data = record(rec)
        check("a descendant left behind: killed and reaped, no evidence", r.returncode == 42 and data.get("descendants_killed") == 1
              and data.get("evidence") is False and left == [], (r.returncode, r.stderr, data))
        r, left = run_guard(libc, hh, f"--record={rec}", "--", path("ok"), env=dict(os.environ, SELF_KILL="1"))
        data = record(rec)
        check("a signal ends the run: launch not confirmed, no evidence", r.returncode == 128 + 15 and data.get("launched") is None
              and data.get("evidence") is False and left == [], (r.returncode, r.stderr, data))
        tmp = path("tmp")
        p = subprocess.Popen([sys.executable, "-I", "-B", guard, libc, hh, "--exe-sha256=" + g.sha256(path("ok")), f"--record={rec}", "--", path("ok")],
                             env=dict(os.environ, TMPDIR=tmp, SLEEP="1"), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        pending = None
        for _ in range(100):
            if os.listdir(tmp) and record(rec).get("error") == "the guard's final record was not written":
                pending = record(rec)
                break
            time.sleep(0.05)
        time.sleep(0.5)
        p.send_signal(signal.SIGTERM)
        out, err = p.communicate(timeout=30)
        data = record(rec)
        check("the pending record, seen during the run: launch null, the final record not yet written, no evidence",
              pending is not None and "launched" in pending and pending["launched"] is None and pending.get("evidence") is False
              and pending.get("error") == "the guard's final record was not written", pending)
        check("cancellation: SIGTERM to the guard reaches the program, the tree is reaped, no evidence",
              p.returncode == 128 + 15 and data.get("cancelled") == "SIGTERM" and data.get("evidence") is False
              and os.listdir(tmp) == [], (p.returncode, err, data))
finally:
    # The overlay probe's work directory is left without permissions:
    # directories only are made traversable again.
    for top, dirs, _files in os.walk(work):
        for d in dirs:
            os.chmod(os.path.join(top, d), 0o700)
    shutil.rmtree(work)

print(f"musl-run-guard-test: {count} results")
sys.exit(1 if fails else 0)
