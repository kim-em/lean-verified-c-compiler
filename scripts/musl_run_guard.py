#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""musl_run_guard.py: run a musl-linked executable by its interpreter, with
the interpreter's identity checked (docs/TRUST.md, *musl's dynamic loader*,
*Identity*; docs/design/MUSL-SHARED.md, I11). Trusted tooling. Linux
only: it needs procfs, `unshare` and overlay mounts in a user namespace.

Usage:
  python3 -I -B scripts/musl_run_guard.py --libc=LIBC_SO --sha256=HEX
      --exe-sha256=EXEHEX [--record=FILE] [--library-path=DIRS]
      [--cwd=DIR] -- EXE [ARG...]
  python3 -I -B scripts/musl_run_guard.py --mode=command --libc=LIBC_SO
      --sha256=HEX --exe-sha256=EXEHEX [--record=FILE]
      [--library-path=DIRS] [--cwd=DIR] [--loader-arg=ARG]... -- EXE [ARG...]

HEX and EXEHEX (each 64 hexadecimal digits) are digests the caller
supplies: HEX that of the `libc.so` the profile checked, EXEHEX that of
the executable `lean-cc --check-image=FILE --loader=musl` accepted (the
caller hashes the files it checked, for example with `sha256sum`). That
they are those files' digests is the caller's premise: the guard does
not check images, and compares the files it reads with the digests
given. It admits only the executable whose bytes have SHA-256 EXEHEX, so
under that premise the file it runs is the checked image; its reading of
the ELF file below is a consistency check of that image, not a check of
an arbitrary file.

The guard refuses on a host whose machine (`uname -m`) is not `x86_64`,
a record or scratch directory whose resolved path is inside the
directory `/lib` resolves to (a bind alias of that tree it cannot see:
that is a premise, below), and a `TMPDIR` that is not a directory as the
kernel resolves it. The scratch filesystem must also permit executing
the snapshot: on a `noexec` mount the `execve` fails, and the run is
recorded as not launched.

The launch contract. The guard's record is evidence only under six
premises, which it does not establish (docs/TRUST.md, *musl's dynamic
loader*, *Identity*): a procfs of the guard's own PID namespace is
mounted at `/proc`; the run is not cancelled; the program leaves no
descendant running when its own process ends; the host's resolution of
`/lib` does not change during the run, and no other mount (a bind mount,
say) exposes the `/lib` tree under the record or scratch paths; the
caller makes one attempt at a time per record destination, whose
directory's resolution does not change during the run; and no
`binfmt_misc` handler intercepts x86-64 ELF files on the (x86-64) host.
What the guard does when one of the first three fails is described below
(it refuses without procfs, and records a cancelled run, or one in whose
tree it found another process, as no evidence), but that handling is not
part of the contract.

The ordinary launch (the default, `--mode=interp`), before the run (the
libc, item 2, is read and hashed before the executable):
1. EXE is opened by its pathname as given (the kernel's resolution: a
   trailing `/` or a missing directory fails as `execve` would), must be
   a regular file the caller may execute, and is read once through that
   open file. Its bytes must have SHA-256 EXEHEX and must be a 64-bit
   little-endian x86-64 ELF file, read as the kernel and musl read it:
   the program headers inside a
   loadable segment's file contents; one `PT_INTERP` naming exactly
   `/lib/ld-musl-x86_64.so.1` (`Elf.Loader.musl`'s path) at its file
   offset (the kernel's read) and, when its `p_vaddr` is nonzero, the
   same string at that address (musl's read); `PT_DYNAMIC`'s
   entries read at its `p_vaddr` through the loadable segments, ending
   with `DT_NULL` inside it; the whole `DT_STRTAB` table mapped from the
   file. Its `DT_NEEDED` list must name exactly `libc.so`, beside which it
   may name only other names musl resolves to itself (`lib` + one of
   `c.`, `pthread.`, `rt.`, `m.`, `dl.`, `util.`, `xnet.` + any suffix,
   or exactly the name musl gives itself, the mapped `PT_INTERP` string:
   `ldso/dynlink.c`, `load_library`, `:1072–1105` for the reserved
   names, `:1855` for musl's own name);
2. LIBC_SO, opened, a regular file and read once, has SHA-256 HEX;
3. a scratch directory of this run's own (under `$TMPDIR`, else
   `/var/tmp`, as an absolute path) receives a read-only copy of LIBC_SO
   and a read-only snapshot of EXE, each hashed again: the run uses these
   copies, written by nothing else, so a relink or rewrite of either
   input during the run does not change what runs;
4. in an unprivileged user and mount namespace (`unshare -rm`, private
   propagation), an overlay of the directory `/lib` resolves to places
   the copy at `/lib/ld-musl-x86_64.so.1`; the file visible there is
   hashed a third time inside the namespace;
5. the snapshot is executed there (with EXE's `argv[0]` as given), its
   interpreter the overlaid file. The program's environment is the
   caller's, read from `/proc/self/environ` (the guard's environment as
   it was started, before Python's locale coercion; without procfs the
   guard refuses) as a mapping: an entry without `=` is dropped, a name
   given twice keeps its last value, and an entry with an empty name is
   refused; with `LD_PRELOAD` removed and `LD_LIBRARY_PATH`
   removed, or set to DIRS (`--library-path`, the profile's directories),
   which only the program sees. `SIGPIPE` and `SIGXFSZ` are restored to
   their default disposition, which Python had set to ignored, and so is
   `SIGCHLD` (the guard resets it at its start, so that its children's
   statuses are not lost to an inherited `SIG_IGN`).
Within the namespace the program runs as uid 0 of the user namespace
(`-r`: the overlay mount needs the namespace's capabilities, which an
exec under another uid drops), which the record says once the helper
has confirmed its checks (`namespace`, `uid_in_run`; a failed setup
records neither). The program sees
its snapshot's path as its executable's (`/proc/self/exe`), not EXE's.

The helper inside the namespace reports to the guard through a
close-on-exec pipe: that its checks passed, then either nothing (the pipe
closes) or why the `execve` failed (any exception from it). A setup,
`chdir` or `execve` failure
is recorded as not launched. A run whose process ends by a signal is
recorded as `launched: null`: the signal may have come between the report
and the `execve`, so the launch is not confirmed and the run is no
evidence.

The guard is the process tree's subreaper (`PR_SET_CHILD_SUBREAPER`).
When the program's process ends, every process left in its tree is
killed (a running one) or reaped (one that has already exited, a
zombie, too) before the scratch directory is removed, so the namespace
and its mounts end with the run, never visible outside it; the guard
writes nothing in the host's `/lib` (under the premise that no other
mount exposes that tree under the record or scratch paths). A run in whose tree any process was left,
running or exited, is no evidence (`descendants_killed`): a conservative
count, since an exited child left unreaped breaks no premise. `SIGTERM`,
`SIGINT`, `SIGHUP` and `SIGQUIT` sent to the guard are passed to the
program; the guard then waits for the process tree as above, and the run
is recorded as cancelled, no evidence.

`--mode=command` runs the copy as a command (`ld-musl-x86_64.so.1
[LOADER-ARG...] SNAPSHOT [ARG...]`), with no namespace and no `PT_INTERP`
or `DT_NEEDED` check. Such a run is outside the section above and is no
evidence for Theorem 2D; its record says so, with the loader arguments and
the hash of the file invoked.

The record (`--record`, JSON) gives the mode, the executable's path (the
file opened) and SHA-256 (with the one given), its interpreter and `DT_NEEDED` names, the
hashes, the environment pins (`ld_library_path` null when it is
removed), the loader arguments, the uid the program
ran as, whether the program was launched, its exit status (in
`--mode=command`, both are the loader process's: the loader may print
its usage or list dependencies and exit without entering the
executable), and whether
the run is evidence (`evidence`: an ordinary launch of these bytes by
this interpreter happened, the process tree ended with the program, and
the run was not cancelled; the run's other premises, docs/TRUST.md, need
their own evidence, and musl can still exit with 127 before the
executable's entry). Its destination is read from the arguments before
any other check, and it must not be an input of the run (by name, by
the file a symbolic link input leads to, or by identity) nor inside the
host's `/lib`; a pending record (`launched: null`, `error`: the guard's
final record was not written, `evidence: false`) is written there before anything else
(an argument error included), and replaced atomically by the final one,
or, if that final write fails, left as it is, with the guard exiting 2
even after the program has run: so a record of an earlier run does not
survive an attempt whose first write succeeds (if that first write
fails, the guard exits 2 and says so, and the earlier record may
remain). When the first write succeeds, with one attempt at a time per
destination whose directory's resolution does not change (premises),
the record there after the guard exits is that attempt's. An empty
`--record=` or `--cwd=` is refused. The exit status of
the guard is the program's (128 + N for signal N), or 2 when an argument,
a check, the setup or the launch fails, with the reason on standard error
and in the record (`launched: false`, `error`); the record tells that
apart from a program's own status 2. A failure to remove the scratch
directory is reported (`cleanup_error`) and changes neither, unless the
final record cannot then be written (status 2, above). Diagnostics on
standard error are best-effort: a failed write, or no stream at all (fd
2 closed when the guard starts), changes neither the record nor the
status.
"""

import sys

sys.dont_write_bytecode = True  # before the other imports: no `.pyc` written outside scratch

import ctypes
import hashlib
import json
import os
import signal
import shutil
import stat
import struct
import subprocess
import tempfile

INTERP = "/lib/ld-musl-x86_64.so.1"
RESERVED = ("c.", "pthread.", "rt.", "m.", "dl.", "util.", "xnet.")
PT_DYNAMIC, PT_INTERP, PT_LOAD = 2, 3, 1
DT_NULL, DT_NEEDED, DT_STRTAB, DT_STRSZ = 0, 1, 5, 10
EM_X86_64 = 62
PR_SET_CHILD_SUBREAPER = 36
FORWARDED = (signal.SIGTERM, signal.SIGINT, signal.SIGHUP, signal.SIGQUIT)


class GuardError(Exception):
    pass


def say(msg):
    """A diagnostic on standard error, best-effort: a failed write (a full
    or closed stream) or no stream at all (`sys.stderr` is None when fd 2
    was closed at start) changes neither the record nor the status."""
    try:
        sys.stderr.write(f"musl_run_guard: {msg}\n")
        sys.stderr.flush()
    except (OSError, ValueError, AttributeError):
        pass


def outside_lib(path, what):
    """Refuse PATH (resolved) inside the directory /lib resolves to, which
    the guard never writes. A bind alias of that tree elsewhere is not
    seen here: that no such mount exists is a premise (module docstring)."""
    lib = os.path.realpath("/lib")
    if os.path.commonpath([lib, path]) == lib:
        raise GuardError(f"{what} {path} is inside {lib}, which the guard never writes")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def read_input(path, what, executable=False):
    """Open PATH as the kernel resolves it, require a regular file (and,
    with EXECUTABLE, one the caller may execute), and read it once through
    that open file. Returns its bytes and the path of the file opened."""
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_CLOEXEC)
    except OSError as e:
        raise GuardError(f"{what} {path} cannot be opened: {e.strerror}")
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise GuardError(f"{what} {path} is not a regular file")
        proc = f"/proc/self/fd/{fd}"
        if executable and not os.access(proc, os.X_OK, effective_ids=os.access in os.supports_effective_ids):
            raise GuardError(f"{what} {path} is not executable by the caller")
        opened = os.readlink(proc)
        chunks = []
        while True:
            b = os.read(fd, 1 << 20)
            if not b:
                break
            chunks.append(b)
        return b"".join(chunks), opened
    except OSError as e:
        raise GuardError(f"{what} {path} cannot be read: {e.strerror}")
    finally:
        os.close(fd)


def elf_dynamic(data):
    """The `PT_INTERP` names and the `DT_NEEDED` names of ELF bytes, read
    as musl reads the loaded image: through the loadable segments' file
    contents at their virtual addresses."""
    if data[:4] != b"\x7fELF":
        raise GuardError("not an ELF file")
    if len(data) < 64:
        raise GuardError("a truncated ELF header")
    if data[4] != 2 or data[5] != 1:
        raise GuardError("not a 64-bit little-endian ELF file")
    machine, = struct.unpack_from("<H", data, 0x12)
    if machine != EM_X86_64:
        raise GuardError(f"not an x86-64 ELF file (e_machine {machine})")
    phoff, = struct.unpack_from("<Q", data, 0x20)
    phentsize, phnum = struct.unpack_from("<HH", data, 0x36)
    if phentsize != 56:
        raise GuardError("unexpected program-header size")
    if phoff + 56 * phnum > len(data):
        raise GuardError("program headers outside the file")
    phdrs = []
    for i in range(phnum):
        p_type, _flags, off, vaddr, _paddr, filesz, memsz, _align = struct.unpack_from("<IIQQQQQQ", data, phoff + 56 * i)
        # The file contents the kernel maps or reads (a loadable segment's,
        # `PT_INTERP`'s); a segment with none (only BSS) has no file range,
        # and `PT_DYNAMIC` is read where it is loaded (`vread`), as musl
        # reads it, whatever its `p_offset`.
        if p_type in (PT_LOAD, PT_INTERP) and filesz and off + filesz > len(data):
            raise GuardError(f"a program header's contents outside the file (type {p_type})")
        phdrs.append((p_type, off, vaddr, filesz))
    loads = [(off, vaddr, filesz) for p_type, off, vaddr, filesz in phdrs if p_type == PT_LOAD]
    # The kernel gives the loader the program headers where a loadable
    # segment maps them (AT_PHDR); there they are the file's bytes.
    if not any(off <= phoff and phoff + 56 * phnum <= off + filesz for off, _v, filesz in loads):
        raise GuardError("the program headers are not inside a loadable segment's file contents")

    def vread(addr, n, what):
        for off, vaddr, filesz in loads:
            if vaddr <= addr and addr + n <= vaddr + filesz:
                return data[off + (addr - vaddr):off + (addr - vaddr) + n]
        raise GuardError(f"{what} at {addr:#x} ({n} bytes) is not mapped from the file by one loadable segment")

    interps = []
    for p_type, off, vaddr, filesz in phdrs:
        if p_type == PT_INTERP:
            raw = data[off:off + filesz]
            if not raw.endswith(b"\0") or b"\0" in raw[:-1]:
                raise GuardError("PT_INTERP is not one NUL-terminated name")
            # musl takes its own name from the mapped string (`:1844–1855`).
            if vaddr != 0 and vread(vaddr, filesz, "PT_INTERP's name") != raw:
                raise GuardError("PT_INTERP's mapped name is not its name in the file")
            interps.append((raw[:-1].decode("utf-8", "surrogateescape"), vaddr != 0))
    dyns = [(vaddr, filesz) for p_type, _off, vaddr, filesz in phdrs if p_type == PT_DYNAMIC]
    if len(dyns) > 1:
        raise GuardError("more than one PT_DYNAMIC")
    needed_offs, strtab, strsz = [], None, None
    if dyns:
        vaddr, filesz = dyns[0]
        dyn = vread(vaddr, filesz, "PT_DYNAMIC")
        for k in range(filesz // 16):
            tag, val = struct.unpack_from("<qQ", dyn, 16 * k)
            if tag == DT_NULL:
                break
            if tag == DT_NEEDED:
                needed_offs.append(val)
            elif tag == DT_STRTAB:
                strtab = val
            elif tag == DT_STRSZ:
                strsz = val
        else:
            raise GuardError("PT_DYNAMIC has no DT_NULL entry inside it")
    needed = []
    if needed_offs:
        if strtab is None or strsz is None:
            raise GuardError("DT_NEEDED without DT_STRTAB and DT_STRSZ")
        strs = vread(strtab, strsz, "DT_STRTAB's table")
        for n in needed_offs:
            end = strs.find(b"\0", n) if n < strsz else -1
            if end < 0:
                raise GuardError("a DT_NEEDED name not NUL-terminated inside DT_STRTAB's table")
            needed.append(strs[n:end].decode("utf-8", "surrogateescape"))
    return interps, needed


def resolves_to_self(name, self_name=INTERP):
    """musl's `load_library` resolves NAME to the loader itself, whose own
    name is SELF_NAME (the mapped `PT_INTERP` string, else `libc.so`)."""
    return (name.startswith("lib") and name[3:].startswith(RESERVED)) or name == self_name


def check_exe(data):
    interps, needed = elf_dynamic(data)
    if [n for n, _ in interps] != [INTERP]:
        raise GuardError(f"the program interpreter is {[n for n, _ in interps] or 'absent'}, not {INTERP}")
    self_name = INTERP if interps[0][1] else "libc.so"
    if not needed:
        raise GuardError("DT_NEEDED names no library: libc.so is needed")
    if "libc.so" not in needed:
        raise GuardError(f"DT_NEEDED {needed} does not name libc.so")
    others = [n for n in needed if not resolves_to_self(n, self_name)]
    if others:
        raise GuardError(f"DT_NEEDED names {others}, which do not resolve to musl itself (only libc.so and the names musl reserves for itself are admitted)")
    return INTERP, needed


def caller_env(raw=None):
    """The environment the guard was started with (or the block RAW).
    CPython's locale coercion (PEP 538) may have added `LC_CTYPE` to
    `os.environ`; the process's initial environment block does not have
    it."""
    if raw is None:
        try:
            with open("/proc/self/environ", "rb") as f:
                raw = f.read()
        except OSError as e:
            raise GuardError(f"/proc/self/environ cannot be read ({e.strerror}): the caller's environment is not known")
    env = {}
    for item in raw.split(b"\0"):
        k, eq, v = item.partition(b"=")
        if eq:
            if not k:
                raise GuardError("the caller's environment has an entry with an empty name, which the guard refuses (Python's environment mapping, through which it runs the program, cannot hold one)")
            env[os.fsdecode(k)] = os.fsdecode(v)
    return env


def pinned_env(library_path, base=None):
    """The program's environment: BASE (the caller's) with `LD_PRELOAD`
    removed and `LD_LIBRARY_PATH` removed or set to LIBRARY_PATH."""
    base = caller_env() if base is None else base
    env = {k: v for k, v in base.items() if k not in ("LD_PRELOAD", "LD_LIBRARY_PATH")}
    if library_path is not None:
        env["LD_LIBRARY_PATH"] = library_path
    return env


def status_of(rc):
    return 128 - rc if rc < 0 else rc


def default_signals():
    for s in (signal.SIGPIPE, signal.SIGXFSZ):
        signal.signal(s, signal.SIG_DFL)


def inside(argv):
    """Run in the new namespace: mount the overlay, hash, exec. Reports
    on the pipe FD: `ok HASH` once every check passed, then `error WHY`
    if the `execve` (or anything before it) failed."""
    fd = int(argv[0])
    os.set_inheritable(fd, False)
    upper, work, want, cwd, snapshot, envfile = argv[1:7]
    exe = argv[8:]

    def report(line):
        os.write(fd, (line + "\n").encode("utf-8", "surrogateescape"))

    try:
        libdir = os.path.realpath("/lib")
        # --no-mtab: no write to a shared /etc/mtab.
        for m in (["mount", "--no-mtab", "--make-rprivate", "/"],
                  ["mount", "--no-mtab", "-t", "overlay", "overlay", "-o", f"lowerdir={libdir},upperdir={upper},workdir={work}", libdir]):
            r = subprocess.run(m, capture_output=True, text=True)
            if r.returncode != 0:
                raise GuardError(f"{' '.join(m[:2])} failed: {r.stderr.strip()}")
        got = sha256(INTERP)
        if got != want:
            raise GuardError(f"{INTERP} in the namespace has SHA-256 {got}, not {want}")
        with open(envfile) as f:
            env = json.load(f)
        if cwd:
            os.chdir(cwd)
        default_signals()
    except (GuardError, OSError, ValueError) as e:
        report(f"error setup: {e}")
        os._exit(2)
    report(f"ok {got}")
    try:
        os.execve(snapshot, exe, env)
    except BaseException as e:  # every failure of the exec, not only OSError
        report(f"error execve: {e!r}")
        os._exit(2)


def prescan(args):
    """The record destination, the libc and the executable named by the
    arguments, read before they are validated, so that an argument error
    can still replace an earlier record. The record must not be an
    input."""
    record = libc = exe = None
    for i, a in enumerate(args):
        if a == "--":
            exe = args[i + 1] if i + 1 < len(args) else None
            break
        if a.startswith("--record="):
            record = a[len("--record="):]
        elif a.startswith("--libc="):
            libc = a[len("--libc="):]
    if record is None:
        return None
    if not record:
        raise GuardError("--record= names no file")
    target = record_target(record)
    outside_lib(os.path.dirname(target), f"the record {record}: its directory")
    # The entry itself too: a record named /lib (a symbolic link to
    # usr/lib on a merged-/usr host) resolves into the tree.
    outside_lib(os.path.realpath(target), f"the record {record}")
    for p in (libc, exe):
        if not p:
            continue
        # By name too, for an input absent now that a build could install
        # before the record is written.
        q = os.path.join(os.path.realpath(os.path.dirname(p) or "."), os.path.basename(p))
        try:
            # The entry's name, the file a symbolic link leads to (absent or
            # not), and the file itself.
            same = target in (q, os.path.realpath(p)) or os.path.realpath(target) == os.path.realpath(p) \
                or (os.path.exists(target) and os.path.samefile(target, p))
        except OSError:
            same = False
        if same:
            raise GuardError(f"the record {record} is the run's input {p}")
    return target


def parse(args):
    opts = {"mode": "interp", "libc": None, "sha256": None, "exe_sha256": None, "record": None,
            "library_path": None, "cwd": None, "loader_args": []}
    while args and args[0] != "--":
        a = args.pop(0)
        key, eq, val = a.partition("=")
        if not eq:
            raise GuardError(f"unknown option {a}")
        if key == "--mode" and val in ("interp", "command"):
            opts["mode"] = val
        elif key in ("--libc", "--sha256", "--exe-sha256", "--record", "--library-path", "--cwd"):
            opts[key[2:].replace("-", "_")] = val
        elif key == "--loader-arg":
            opts["loader_args"].append(val)
        else:
            raise GuardError(f"unknown option {a}")
    if not args or len(args) < 2:
        raise GuardError("usage: musl_run_guard.py --libc=LIBC_SO --sha256=HEX --exe-sha256=EXEHEX [options] -- EXE [ARG...]")
    if opts["libc"] is None or opts["sha256"] is None or opts["exe_sha256"] is None:
        raise GuardError("--libc, --sha256 and --exe-sha256 are required")
    for key in ("sha256", "exe_sha256"):
        opts[key] = opts[key].lower()
        if len(opts[key]) != 64 or any(c not in "0123456789abcdef" for c in opts[key]):
            raise GuardError(f"--{key.replace('_', '-')}={opts[key]} is not 64 hexadecimal digits")
    if opts["cwd"] == "":
        raise GuardError("--cwd= names no directory")
    if opts["mode"] == "interp" and opts["loader_args"]:
        raise GuardError("--loader-arg is for --mode=command only")
    return opts, args[1:]


def record_target(path):
    """PATH with its directory resolved once, so that the temporary file
    and the rename use the same directory."""
    parent, name = os.path.split(path)
    if not name:
        raise GuardError(f"the record {path} names a directory")
    # As the kernel resolves the spelling given (`missing/..` fails), then
    # once more to an absolute path for the temporary file and the rename.
    if not os.path.isdir(parent or "."):
        raise GuardError(f"the record {path}: its directory does not exist")
    return os.path.join(os.path.realpath(parent or "."), name)


def publish(target, rec):
    """Write REC to TARGET (`record_target`) atomically."""
    fd, tmp = tempfile.mkstemp(prefix=".musl-run-guard.", dir=os.path.dirname(target))
    try:
        with os.fdopen(fd, "w") as f:
            json.dump(rec, f, indent=1, sort_keys=True)
            f.write("\n")
        os.replace(tmp, target)
    except BaseException:
        os.unlink(tmp)
        raise


def write_ro(path, data):
    with open(path, "wb") as f:
        f.write(data)
    os.chmod(path, stat.S_IRUSR | stat.S_IXUSR | stat.S_IRGRP | stat.S_IXGRP | stat.S_IROTH | stat.S_IXOTH)


def children(pid):
    """The processes whose parent is PID."""
    out = []
    for d in os.listdir("/proc"):
        if d.isdigit():
            try:
                with open(f"/proc/{d}/stat", "rb") as f:
                    fields = f.read().rsplit(b")", 1)[1].split()
            except OSError:
                continue
            if int(fields[1]) == pid:
                out.append(int(d))
    return out


def reap_descendants():
    """Kill and reap every process left in the guard's tree (it is their
    subreaper). Returns how many were left."""
    left = set()
    while True:
        for k in children(os.getpid()):
            left.add(k)
            try:
                os.kill(k, signal.SIGKILL)
            except ProcessLookupError:
                pass
        try:
            os.waitpid(-1, 0)
        except ChildProcessError:
            return len(left)


def supervise(cmd, rec, **kw):
    """Run CMD with the forwarded signals passed to it; the exit code and
    the signal that cancelled the run, if any."""
    cancelled = []
    p = subprocess.Popen(cmd, **kw)

    def forward(sig, _frame):
        cancelled.append(sig)
        try:
            p.send_signal(sig)
        except ProcessLookupError:
            pass

    old = {s: signal.signal(s, forward) for s in FORWARDED}
    return p, cancelled, old


def finish(p, cancelled, old, rec):
    rc = p.wait()
    left = reap_descendants()
    for s, h in old.items():
        signal.signal(s, h)
    if left:
        rec["descendants_killed"] = left
    if cancelled:
        rec["cancelled"] = signal.Signals(cancelled[0]).name
    return rc, left


def check_host(machine=None):
    """The machine the host reports (`uname`) is `x86_64`, as the guard
    requires: on another an emulator (binfmt_misc, QEMU's user mode) may
    run the image and resolve its interpreter elsewhere. The report is
    not proof of native execution (a `linux32` personality reports
    `i686` on an x86-64 host, and is refused too)."""
    machine = os.uname().machine if machine is None else machine
    if machine != "x86_64":
        raise GuardError(f"the host's machine (uname) is {machine}: the guard requires x86_64")


def run(opts, exe, rec):
    check_host()
    want = opts["sha256"]
    rec.update({"mode": opts["mode"], "args": exe[1:], "libc_sha256_expected": want,
                "exe_sha256_expected": opts["exe_sha256"],
                "ld_preload": "unset", "ld_library_path": opts["library_path"],
                "loader_args": opts["loader_args"]})
    libc, rec["libc"] = read_input(opts["libc"], "the libc")
    rec["libc_sha256"] = digest(libc)
    if rec["libc_sha256"] != want:
        raise GuardError(f"{opts['libc']} has SHA-256 {rec['libc_sha256']}, not {want}")
    data, rec["exe"] = read_input(exe[0], "the executable", executable=True)
    rec["exe_sha256"] = digest(data)
    if rec["exe_sha256"] != opts["exe_sha256"]:
        raise GuardError(f"{exe[0]} has SHA-256 {rec['exe_sha256']}, not the checked image's {opts['exe_sha256']}")
    if opts["mode"] == "interp":
        rec["interp"], rec["needed"] = check_exe(data)
    env = pinned_env(opts["library_path"])
    # The namespace tools' own environment (unshare, Python, mount): the
    # caller's without the glibc loader's `LD_*` variables or
    # `GLIBC_TUNABLES` (`LD_DEBUG_OUTPUT` would make them write files);
    # the program's (`env`) is untouched.
    helper_env = {k: v for k, v in pinned_env(None).items()
                  if not k.startswith("LD_") and k != "GLIBC_TUNABLES"}
    # Resolved in the filesystem's order before mkdtemp, which would
    # normalize `link/..` lexically.
    spelled = os.environ.get("TMPDIR") or "/var/tmp"
    if not os.path.isdir(spelled):  # as the kernel resolves it: `missing/..` fails
        raise GuardError(f"the scratch parent {spelled} (TMPDIR) is not a directory")
    base = os.path.realpath(spelled)
    outside_lib(base, "the scratch parent")
    try:
        scratch = os.path.realpath(tempfile.mkdtemp(prefix="musl-run-guard.", dir=base))
    except OSError as e:
        raise GuardError(f"no scratch directory under {base}: {e.strerror}")
    try:
        upper = os.path.join(scratch, "upper")
        work = os.path.join(scratch, "work")
        bindir = os.path.join(scratch, "exe")
        for d in (upper, work, bindir):
            os.mkdir(d)
        copy = os.path.join(upper, os.path.basename(INTERP))
        write_ro(copy, libc)
        rec["copy_sha256"] = sha256(copy)
        if rec["copy_sha256"] != want:
            raise GuardError(f"the private copy has SHA-256 {rec['copy_sha256']}, not {want}")
        snapshot = os.path.join(bindir, os.path.basename(rec["exe"]) or "exe")
        write_ro(snapshot, data)
        if sha256(snapshot) != rec["exe_sha256"]:
            raise GuardError("the executable's snapshot is not the bytes checked")
        if ctypes.CDLL(None, use_errno=True).prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0) != 0:
            raise GuardError("the guard cannot be its process tree's subreaper (PR_SET_CHILD_SUBREAPER)")
        if opts["mode"] == "interp":
            libdir = os.path.realpath("/lib")
            if any(c in p for p in (libdir, upper, work) for c in ",:\\\""):
                raise GuardError(f"an overlay path with ',', ':', '\\' or '\"' (the mount option syntax): {libdir}, {scratch}")
            envfile = os.path.join(scratch, "env.json")
            with open(envfile, "w") as f:
                json.dump(env, f)
            # The helper's own environment (`helper_env`) has neither pin's
            # variable: the profile's library path is the program's alone.
            r_fd, w_fd = os.pipe()
            cmd = ["unshare", "-rm", "--propagation", "private", sys.executable, "-I", "-B", os.path.realpath(__file__),
                   "--_inside", str(w_fd), upper, work, want, opts["cwd"] or "", snapshot, envfile, "--", exe[0]] + exe[1:]
            try:
                p, cancelled, old = supervise(cmd, rec, env=helper_env, pass_fds=(w_fd,))
            except OSError as e:
                os.close(r_fd)
                raise GuardError(f"unshare cannot be run: {e.strerror}")
            finally:
                os.close(w_fd)
            with os.fdopen(r_fd, "rb") as f:
                lines = f.read().decode("utf-8", "surrogateescape").splitlines()
            rc, left = finish(p, cancelled, old, rec)
            ok = [l[3:] for l in lines if l.startswith("ok ")]
            errs = [l[6:] for l in lines if l.startswith("error ")]
            if errs:
                raise GuardError(f"the program did not run: {errs[0]}")
            if ok != [want]:
                raise GuardError(f"the namespace's helper did not report its checks (exit {status_of(rc)}); the program did not run")
            rec["interp_sha256_in_namespace"] = ok[0]
            # Recorded once the helper confirmed the namespace and its checks.
            rec["namespace"] = "unshare -rm (user and mount), overlay at /lib"
            rec["uid_in_run"] = 0
        else:
            rec["note"] = "the loader run as a command: outside docs/TRUST.md, *musl's dynamic loader*; not evidence for Theorem 2D"
            try:
                p, cancelled, old = supervise([copy] + opts["loader_args"] + [snapshot] + exe[1:], rec, env=env, cwd=opts["cwd"])
            except OSError as e:
                raise GuardError(f"the loader cannot be run as a command: {e.strerror}")
            rc, left = finish(p, cancelled, old, rec)
            rec["uid_in_run"] = os.getuid()
        # A signal may have ended the helper between its report and the
        # execve: the launch is then not confirmed.
        rec["launched"] = None if rc < 0 else True
        rec["status"] = status_of(rc)
        rec["evidence"] = opts["mode"] == "interp" and rc >= 0 and not left and not cancelled
        rec.pop("error", None)
        return rec
    finally:
        try:
            # Only the scratch tree's own directories: a symbolic link the
            # program left there is not followed (os.walk lists it among
            # `dirs` when it names a directory).
            for root, dirs, _files in os.walk(scratch):
                for d in dirs:
                    q = os.path.join(root, d)
                    if not os.path.islink(q):
                        os.chmod(q, stat.S_IRWXU)
            shutil.rmtree(scratch)
        except OSError as e:
            rec["cleanup_error"] = f"{scratch}: {e.strerror}"
            say(f"the scratch directory {scratch} cannot be removed: {e.strerror}")


def main(argv):
    # An inherited SIGCHLD=SIG_IGN would let the kernel reap the guard's
    # children, losing their exit status (a failed mount would read as 0).
    signal.signal(signal.SIGCHLD, signal.SIG_DFL)
    if argv[:1] == ["--_inside"]:
        inside(argv[1:])
        return 2
    # Pending: whether the program is launched is not yet known (null).
    rec = {"launched": None, "evidence": False, "status": None, "error": "the guard's final record was not written"}
    target = None
    try:
        record = prescan(argv)
        if record:
            try:
                publish(record, rec)
            except OSError as e:
                raise GuardError(f"the record {record} cannot be written: {e.strerror}")
            target = record
        opts, exe = parse(list(argv))
        rec = run(opts, exe, rec)
    except (GuardError, OSError) as e:
        msg = str(e) if isinstance(e, GuardError) else f"{e.filename or ''}: {e.strerror}"
        # The record first, then the diagnostic.
        if target:
            rec.update({"launched": False, "evidence": False, "status": None, "error": msg})
            try:
                publish(target, rec)
            except OSError as e2:
                say(msg)
                say(f"the record {target} cannot be written: {e2.strerror}")
                return 2
        say(msg)
        return 2
    if target:
        try:
            publish(target, rec)
        except OSError as e:
            say(f"the record {target} cannot be written ({e.strerror}); the program's status was {rec['status']}")
            return 2
    return rec["status"]


if __name__ == "__main__":
    rc = main(sys.argv[1:])
    # The exit status is the guard's, even when a stream's last flush
    # fails (Python would exit 120): the diagnostics are best-effort.
    for stream in (sys.stdout, sys.stderr):
        try:
            stream.flush()
        except (OSError, ValueError, AttributeError):
            pass
    os._exit(rc)
