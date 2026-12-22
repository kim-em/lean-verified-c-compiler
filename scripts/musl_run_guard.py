#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""musl_run_guard.py: run a musl-linked executable by its interpreter, with
the interpreter's identity checked (docs/TRUST.md, *musl's dynamic loader*,
*Identity*; docs/design/MUSL-SHARED.md, I11). Trusted tooling.

Usage:
  python3 -I scripts/musl_run_guard.py --libc=LIBC_SO --sha256=HEX
      [--record=FILE] [--library-path=DIRS] [--cwd=DIR] -- EXE [ARG...]
  python3 -I scripts/musl_run_guard.py --mode=command --libc=LIBC_SO
      --sha256=HEX [--record=FILE] [--library-path=DIRS] [--cwd=DIR]
      [--loader-arg=ARG]... -- EXE [ARG...]

HEX is the SHA-256 of the `libc.so` the image check passed (the caller
hashes the file it checked, for example with `sha256sum`). The guard
does not check images: `lean-cc --check-image=FILE --loader=musl` does.

The ordinary launch (the default, `--mode=interp`), before the run:
1. EXE is resolved as the kernel resolves it (symbolic links followed,
   `realpath`), read once, and must be an executable 64-bit
   little-endian x86-64 ELF file whose one `PT_INTERP` names exactly
   `/lib/ld-musl-x86_64.so.1` (`Elf.Loader.musl`'s path) and whose
   `DT_NEEDED` list names exactly `libc.so`, beside which it may name
   only other names musl resolves to itself (`lib` + one of `c.`,
   `pthread.`, `rt.`, `m.`, `dl.`, `util.`, `xnet.` + any suffix, or
   exactly the interpreter path: `ldso/dynlink.c`, `load_library`);
2. LIBC_SO, read once, has SHA-256 HEX;
3. a scratch directory of this run's own (under `$TMPDIR`, else
   `/var/tmp`) receives a read-only copy of LIBC_SO and a read-only
   snapshot of EXE, each hashed again: the run uses these copies, written
   by nothing else, so a relink or rewrite of either input during the run
   does not change what runs;
4. in an unprivileged user and mount namespace (`unshare -rm`, private
   propagation), an overlay of the directory `/lib` resolves to places
   the copy at `/lib/ld-musl-x86_64.so.1`; the file visible there is
   hashed a third time inside the namespace;
5. the snapshot is executed there (with EXE's `argv[0]` as given), its
   interpreter the overlaid file. The program's environment is the
   caller's (as the guard was started with it, before Python's locale
   coercion) with `LD_PRELOAD` removed and `LD_LIBRARY_PATH` removed, or
   set to DIRS (`--library-path`, the profile's directories), which only
   the program sees. `SIGPIPE` and `SIGXFSZ` are restored to their
   default disposition, which Python had set to ignored.
The namespace ends with the run. Its mounts are never visible outside
it, so the host's `/lib` is never modified; the guard then removes its
scratch directory. Within the namespace the program runs as uid 0 of the
user namespace (`-r`: the overlay mount needs the namespace's
capabilities, which an exec under another uid drops), which the record
says. The program sees its snapshot's path as its executable's
(`/proc/self/exe`), not EXE's.

The helper inside the namespace reports to the guard through a
close-on-exec pipe: that its checks passed, then either nothing (the
`execve` succeeded and closed the pipe) or why the `execve` failed. A run
counts as launched only on that report, so a failed setup, `chdir` or
`execve` is never recorded as the program's status.

`--mode=command` runs the copy as a command (`ld-musl-x86_64.so.1
[LOADER-ARG...] SNAPSHOT [ARG...]`), with no namespace and no `PT_INTERP`
or `DT_NEEDED` check. Such a run is outside the section above and is no
evidence for Theorem 2D; its record says so, with the loader arguments and
the hash of the file invoked.

The record (`--record`, JSON) gives the mode, the executable's resolved
path and SHA-256, its interpreter and `DT_NEEDED` names, the hashes, the
environment pins, the loader arguments, the uid the program ran as,
whether the program was launched, its exit status and whether the run is
evidence (`evidence`: the ordinary launch of these bytes by this
interpreter happened; the run's other premises, docs/TRUST.md, need their
own evidence, and musl can still exit with 127 before the executable's
entry). It is written before the run as a failure record, so a stale
record of an earlier run never survives a new attempt, and replaced
atomically by the final one. The exit status of the guard is the
program's (128 + N for signal N), or 2 when a check, the setup or the
launch fails, with the reason on standard error and in the record
(`launched: false`, `error`); the record tells that apart from a
program's own status 2.
"""

import hashlib
import json
import os
import signal
import shutil
import stat
import struct
import subprocess
import sys
import tempfile

INTERP = "/lib/ld-musl-x86_64.so.1"
RESERVED = ("c.", "pthread.", "rt.", "m.", "dl.", "util.", "xnet.")
PT_DYNAMIC, PT_INTERP, PT_LOAD = 2, 3, 1
DT_NULL, DT_NEEDED, DT_STRTAB, DT_STRSZ = 0, 1, 5, 10
EM_X86_64 = 62


class GuardError(Exception):
    pass


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def read_input(path, what):
    try:
        with open(path, "rb") as f:
            return f.read()
    except OSError as e:
        raise GuardError(f"{what} {path} cannot be read: {e.strerror}")


def elf_dynamic(data):
    """The `PT_INTERP` strings and the `DT_NEEDED` names of ELF bytes."""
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
    phdrs = []
    for i in range(phnum):
        o = phoff + i * phentsize
        if o + 56 > len(data):
            raise GuardError("program headers outside the file")
        p_type, _flags, off, vaddr, _paddr, filesz, memsz, _align = struct.unpack_from("<IIQQQQQQ", data, o)
        phdrs.append((p_type, off, vaddr, filesz, memsz))
    interps = []
    for p_type, off, _vaddr, filesz, _memsz in phdrs:
        if p_type == PT_INTERP:
            raw = data[off:off + filesz]
            if len(raw) != filesz or not raw.endswith(b"\0") or b"\0" in raw[:-1]:
                raise GuardError("PT_INTERP is not one NUL-terminated name")
            interps.append(raw[:-1].decode("utf-8", "surrogateescape"))
    loads = [(off, vaddr, filesz) for p_type, off, vaddr, filesz, _ in phdrs if p_type == PT_LOAD]

    def file_off(addr):
        for off, vaddr, filesz in loads:
            if vaddr <= addr < vaddr + filesz:
                return off + (addr - vaddr)
        raise GuardError(f"address {addr:#x} is not loaded from the file")

    dyns = [(off, filesz) for p_type, off, _v, filesz, _m in phdrs if p_type == PT_DYNAMIC]
    if len(dyns) > 1:
        raise GuardError("more than one PT_DYNAMIC")
    needed_offs, strtab, strsz = [], None, None
    if dyns:
        off, filesz = dyns[0]
        if off + filesz > len(data):
            raise GuardError("PT_DYNAMIC outside the file")
        for k in range(filesz // 16):
            tag, val = struct.unpack_from("<qQ", data, off + 16 * k)
            if tag == DT_NULL:
                break
            if tag == DT_NEEDED:
                needed_offs.append(val)
            elif tag == DT_STRTAB:
                strtab = val
            elif tag == DT_STRSZ:
                strsz = val
    needed = []
    if needed_offs:
        if strtab is None or strsz is None:
            raise GuardError("DT_NEEDED without DT_STRTAB and DT_STRSZ")
        base = file_off(strtab)
        for n in needed_offs:
            if n >= strsz:
                raise GuardError("a DT_NEEDED offset outside the string table")
            end = data.find(b"\0", base + n, base + strsz)
            if end < 0:
                raise GuardError("a DT_NEEDED name without its NUL")
            needed.append(data[base + n:end].decode("utf-8", "surrogateescape"))
    return interps, needed


def resolves_to_self(name):
    """musl's `load_library` resolves NAME to the loader itself."""
    return (name.startswith("lib") and name[3:].startswith(RESERVED)) or name == INTERP


def check_exe(data):
    interps, needed = elf_dynamic(data)
    if interps != [INTERP]:
        raise GuardError(f"the program interpreter is {interps or 'absent'}, not {INTERP}")
    if not needed:
        raise GuardError("DT_NEEDED names no library: libc.so is needed")
    if "libc.so" not in needed:
        raise GuardError(f"DT_NEEDED {needed} does not name libc.so")
    others = [n for n in needed if not resolves_to_self(n)]
    if others:
        raise GuardError(f"DT_NEEDED names {others}, which musl would open as files")
    return interps[0], needed


def caller_env():
    """The environment the guard was started with. CPython's locale
    coercion (PEP 538) may have added `LC_CTYPE` to `os.environ`; the
    process's initial environment block does not have it."""
    try:
        with open("/proc/self/environ", "rb") as f:
            raw = f.read()
    except OSError:
        return dict(os.environ)
    env = {}
    for item in raw.split(b"\0"):
        k, eq, v = item.partition(b"=")
        if eq:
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
        for m in (["mount", "--make-rprivate", "/"],
                  ["mount", "-t", "overlay", "overlay", "-o", f"lowerdir={libdir},upperdir={upper},workdir={work}", libdir]):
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
    except OSError as e:
        report(f"error execve: {e}")
        os._exit(2)


def parse(args):
    opts = {"mode": "interp", "libc": None, "sha256": None, "record": None,
            "library_path": None, "cwd": None, "loader_args": []}
    while args and args[0] != "--":
        a = args.pop(0)
        key, eq, val = a.partition("=")
        if not eq:
            raise GuardError(f"unknown option {a}")
        if key == "--mode" and val in ("interp", "command"):
            opts["mode"] = val
        elif key in ("--libc", "--sha256", "--record", "--library-path", "--cwd"):
            opts[key[2:].replace("-", "_")] = val
        elif key == "--loader-arg":
            opts["loader_args"].append(val)
        else:
            raise GuardError(f"unknown option {a}")
    if not args or len(args) < 2:
        raise GuardError("usage: musl_run_guard.py --libc=LIBC_SO --sha256=HEX [options] -- EXE [ARG...]")
    if opts["libc"] is None or opts["sha256"] is None:
        raise GuardError("--libc and --sha256 are required")
    if opts["mode"] == "interp" and opts["loader_args"]:
        raise GuardError("--loader-arg is for --mode=command only")
    return opts, args[1:]


def publish(path, rec):
    """Write REC to PATH atomically (a file beside it, then a rename)."""
    d = os.path.dirname(os.path.abspath(path))
    fd, tmp = tempfile.mkstemp(prefix=".musl-run-guard.", dir=d)
    try:
        with os.fdopen(fd, "w") as f:
            json.dump(rec, f, indent=1, sort_keys=True)
            f.write("\n")
        os.replace(tmp, path)
    except BaseException:
        os.unlink(tmp)
        raise


def write_ro(path, data):
    with open(path, "wb") as f:
        f.write(data)
    os.chmod(path, stat.S_IRUSR | stat.S_IXUSR | stat.S_IRGRP | stat.S_IXGRP | stat.S_IROTH | stat.S_IXOTH)


def run(opts, exe, rec):
    want = opts["sha256"].lower()
    exe_path = os.path.realpath(exe[0])
    rec.update({"mode": opts["mode"], "exe": exe_path, "args": exe[1:],
                "libc": os.path.realpath(opts["libc"]), "libc_sha256_expected": want,
                "ld_preload": "unset", "ld_library_path": opts["library_path"] if opts["library_path"] is not None else "unset",
                "loader_args": opts["loader_args"]})
    libc = read_input(opts["libc"], "the libc")
    rec["libc_sha256"] = digest(libc)
    if rec["libc_sha256"] != want:
        raise GuardError(f"{opts['libc']} has SHA-256 {rec['libc_sha256']}, not {want}")
    st = os.stat(exe_path) if os.path.exists(exe_path) else None
    data = read_input(exe_path, "the executable")
    if st is None or not stat.S_ISREG(st.st_mode) or not os.access(exe_path, os.X_OK):
        raise GuardError(f"{exe_path} is not an executable regular file")
    rec["exe_sha256"] = digest(data)
    if opts["mode"] == "interp":
        rec["interp"], rec["needed"] = check_exe(data)
    base = os.environ.get("TMPDIR") or "/var/tmp"
    scratch = tempfile.mkdtemp(prefix="musl-run-guard.", dir=base)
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
        snapshot = os.path.join(bindir, os.path.basename(exe_path))
        write_ro(snapshot, data)
        if sha256(snapshot) != rec["exe_sha256"]:
            raise GuardError("the executable's snapshot is not the bytes checked")
        env = pinned_env(opts["library_path"])
        if opts["mode"] == "interp":
            libdir = os.path.realpath("/lib")
            if any(c in p for p in (libdir, upper, work) for c in ",:\\"):
                raise GuardError(f"an overlay path with ',', ':' or '\\' (the mount option syntax): {libdir}, {scratch}")
            rec["namespace"] = "unshare -rm (user and mount), overlay at /lib"
            rec["uid_in_run"] = 0
            envfile = os.path.join(scratch, "env.json")
            with open(envfile, "w") as f:
                json.dump(env, f)
            # The helper's own environment has neither pin's variable: the
            # profile's library path is the program's alone.
            helper_env = pinned_env(None)
            r_fd, w_fd = os.pipe()
            cmd = ["unshare", "-rm", "--propagation", "private", sys.executable, "-I", os.path.abspath(__file__),
                   "--_inside", str(w_fd), upper, work, want, opts["cwd"] or "", snapshot, envfile, "--", exe[0]] + exe[1:]
            try:
                p = subprocess.Popen(cmd, env=helper_env, pass_fds=(w_fd,))
            except OSError as e:
                os.close(r_fd)
                raise GuardError(f"unshare cannot be run: {e.strerror}")
            finally:
                os.close(w_fd)
            with os.fdopen(r_fd, "rb") as f:
                lines = f.read().decode("utf-8", "surrogateescape").splitlines()
            rc = p.wait()
            ok = [l[3:] for l in lines if l.startswith("ok ")]
            errs = [l[6:] for l in lines if l.startswith("error ")]
            if errs:
                raise GuardError(f"the program did not run: {errs[0]}")
            if ok != [want]:
                raise GuardError(f"the namespace's helper did not report its checks (exit {status_of(rc)}); the program did not run")
            rec["interp_sha256_in_namespace"] = ok[0]
        else:
            rec["uid_in_run"] = os.getuid()
            rec["note"] = "the loader run as a command: outside docs/TRUST.md, *musl's dynamic loader*; not evidence for Theorem 2D"
            try:
                rc = subprocess.run([copy] + opts["loader_args"] + [snapshot] + exe[1:], env=env, cwd=opts["cwd"]).returncode
            except OSError as e:
                raise GuardError(f"the loader cannot be run as a command: {e}")
        rec["launched"] = True
        rec["status"] = status_of(rc)
        rec["evidence"] = opts["mode"] == "interp"
        rec.pop("error", None)
        return rec
    finally:
        for root, dirs, _files in os.walk(scratch):
            for d in dirs:
                os.chmod(os.path.join(root, d), stat.S_IRWXU)
        shutil.rmtree(scratch)


def main(argv):
    if argv[:1] == ["--_inside"]:
        inside(argv[1:])
        return 2
    rec = {"launched": False, "evidence": False, "status": None, "error": "the run has not finished"}
    record = None
    try:
        opts, exe = parse(list(argv))
        record = opts["record"]
        if record:
            try:
                publish(record, rec)
            except OSError as e:
                record = None
                raise GuardError(f"the record {opts['record']} cannot be written: {e.strerror}")
        rec = run(opts, exe, rec)
    except (GuardError, OSError) as e:
        msg = str(e) if isinstance(e, GuardError) else f"{e.filename or ''}: {e.strerror}"
        sys.stderr.write(f"musl_run_guard: {msg}\n")
        if record:
            rec.update({"launched": False, "evidence": False, "status": None, "error": msg})
            try:
                publish(record, rec)
            except OSError as e2:
                sys.stderr.write(f"musl_run_guard: the record {record} cannot be written: {e2.strerror}\n")
        return 2
    if record:
        try:
            publish(record, rec)
        except OSError as e:
            sys.stderr.write(f"musl_run_guard: the record {record} cannot be written ({e.strerror}); "
                             f"the program's status was {rec['status']}; the record left is the failure record\n")
            return 2
    return rec["status"]


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
