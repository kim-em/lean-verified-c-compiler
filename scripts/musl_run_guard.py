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
      --sha256=HEX [--record=FILE] [--cwd=DIR] [--loader-arg=ARG]... -- EXE [ARG...]

The ordinary launch (the default, `--mode=interp`), before the run:
1. EXE is a 64-bit little-endian ELF file whose one `PT_INTERP` names
   exactly `/lib/ld-musl-x86_64.so.1` (`Elf.Loader.musl`'s path), whose
   `DT_NEEDED` list names `libc.so` or another name musl resolves to
   itself (`lib` + one of `c.`, `pthread.`, `rt.`, `m.`, `dl.`, `util.`,
   `xnet.` + any suffix, or exactly the interpreter path:
   `ldso/dynlink.c`, `load_library`), and nothing else;
2. LIBC_SO's SHA-256 is HEX (the checked `libc.so`, by the image check's
   record);
3. LIBC_SO is copied to a scratch directory of this run's own (under
   `$TMPDIR`, else `/var/tmp`), read-only, and the copy is hashed again:
   that copy is the run's private backing file, written by nothing else;
4. in an unprivileged user and mount namespace (`unshare -rm`, private
   propagation), an overlay of the directory `/lib` resolves to places
   the copy at `/lib/ld-musl-x86_64.so.1`; the file visible there is
   hashed a third time inside the namespace;
5. EXE is executed there, its interpreter the overlaid file, with
   `LD_PRELOAD` removed from the environment and `LD_LIBRARY_PATH`
   removed, or set to DIRS (`--library-path`, the profile's directories).
The namespace ends with the run. Its mounts are never visible outside
it, so the host's `/lib` is never modified; the guard then removes its
scratch directory. Within the namespace the program runs as uid 0 of the
user namespace (`-r`: the overlay mount needs the namespace's
capabilities, which an exec under another uid drops), which the record
says.

`--mode=command` runs the copy as a command (`ld-musl-x86_64.so.1
[LOADER-ARG...] EXE [ARG...]`), with no namespace and no `PT_INTERP`
check. Such a run is outside the section above and is no evidence for
Theorem 2D; its record says so, with the loader arguments and the hash of
the file invoked.

The record (`--record`, JSON) gives the mode, the executable's path and
SHA-256, its interpreter and `DT_NEEDED` names, the three hashes, the
environment pins, the loader arguments, the uid the program ran as, the
exit status and whether the run is evidence. The exit status of the guard
is the program's (128 + N for signal N), or 2 when a check fails before
the run, with the reason on standard error.
"""

import hashlib
import json
import os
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


class GuardError(Exception):
    pass


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def elf_dynamic(data):
    """The `PT_INTERP` strings and the `DT_NEEDED` names of ELF bytes."""
    if data[:4] != b"\x7fELF":
        raise GuardError("not an ELF file")
    if data[4] != 2 or data[5] != 1:
        raise GuardError("not a 64-bit little-endian ELF file")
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


def check_exe(path):
    with open(path, "rb") as f:
        data = f.read()
    interps, needed = elf_dynamic(data)
    if interps != [INTERP]:
        raise GuardError(f"the program interpreter is {interps or 'absent'}, not {INTERP}")
    if not needed:
        raise GuardError("DT_NEEDED names no library: libc.so is needed")
    if not any(n.startswith("libc.") for n in needed):
        raise GuardError(f"DT_NEEDED {needed} does not name libc.so")
    others = [n for n in needed if not resolves_to_self(n)]
    if others:
        raise GuardError(f"DT_NEEDED names {others}, which musl would open as files")
    return interps[0], needed, hashlib.sha256(data).hexdigest()


def pinned_env(library_path):
    env = {k: v for k, v in os.environ.items() if k not in ("LD_PRELOAD", "LD_LIBRARY_PATH")}
    if library_path is not None:
        env["LD_LIBRARY_PATH"] = library_path
    return env


def status_of(rc):
    return 128 - rc if rc < 0 else rc


def inside(argv):
    """Run in the new namespace: mount the overlay, hash, exec."""
    upper, work, want, cwd, marker = argv[:5]
    exe = argv[6:]
    libdir = os.path.realpath("/lib")
    subprocess.run(["mount", "--make-rprivate", "/"], check=True)
    subprocess.run(["mount", "-t", "overlay", "overlay", "-o",
                    f"lowerdir={libdir},upperdir={upper},workdir={work}", libdir], check=True)
    got = sha256(INTERP)
    if got != want:
        sys.stderr.write(f"musl_run_guard: {INTERP} in the namespace has SHA-256 {got}, not {want}\n")
        os._exit(2)
    # The outer guard reads this marker: without it the run is refused, so
    # a failure here is never mistaken for the program's own status.
    with open(marker, "w") as f:
        f.write(got + "\n")
    if cwd:
        os.chdir(cwd)
    os.execve(exe[0], exe, os.environ)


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


def run(opts, exe):
    want = opts["sha256"].lower()
    rec = {"mode": opts["mode"], "exe": os.path.abspath(exe[0]), "args": exe[1:],
           "libc": os.path.abspath(opts["libc"]), "libc_sha256_expected": want,
           "ld_preload": "unset", "ld_library_path": opts["library_path"] if opts["library_path"] is not None else "unset",
           "loader_args": opts["loader_args"], "evidence": False}
    got = sha256(opts["libc"])
    rec["libc_sha256"] = got
    if got != want:
        raise GuardError(f"{opts['libc']} has SHA-256 {got}, not {want}")
    if opts["mode"] == "interp":
        rec["interp"], rec["needed"], rec["exe_sha256"] = check_exe(exe[0])
    else:
        rec["exe_sha256"] = sha256(exe[0])
    base = os.environ.get("TMPDIR") or "/var/tmp"
    scratch = tempfile.mkdtemp(prefix="musl-run-guard.", dir=base)
    try:
        upper = os.path.join(scratch, "upper")
        work = os.path.join(scratch, "work")
        os.mkdir(upper)
        os.mkdir(work)
        copy = os.path.join(upper, os.path.basename(INTERP))
        shutil.copyfile(opts["libc"], copy)
        os.chmod(copy, stat.S_IRUSR | stat.S_IXUSR | stat.S_IRGRP | stat.S_IXGRP | stat.S_IROTH | stat.S_IXOTH)
        rec["copy_sha256"] = sha256(copy)
        if rec["copy_sha256"] != want:
            raise GuardError(f"the private copy has SHA-256 {rec['copy_sha256']}, not {want}")
        env = pinned_env(opts["library_path"])
        if opts["mode"] == "interp":
            rec["namespace"] = "unshare -rm (user and mount), overlay at /lib"
            rec["uid_in_run"] = 0
            marker = os.path.join(scratch, "verified")
            cmd = ["unshare", "-rm", "--propagation", "private", sys.executable, "-I", os.path.abspath(__file__),
                   "--_inside", upper, work, want, opts["cwd"] or "", marker, "--", os.path.abspath(exe[0])] + exe[1:]
            r = subprocess.run(cmd, env=env)
            try:
                with open(marker) as f:
                    seen = f.read().strip()
            except OSError:
                raise GuardError("the namespace's overlay or its hash check failed; the program did not run")
            if seen != want:
                raise GuardError(f"the namespace saw SHA-256 {seen}, not {want}")
        else:
            rec["uid_in_run"] = os.getuid()
            rec["note"] = "the loader run as a command: outside docs/TRUST.md, *musl's dynamic loader*; not evidence for Theorem 2D"
            r = subprocess.run([copy] + opts["loader_args"] + exe, env=env, cwd=opts["cwd"])
        rec["status"] = status_of(r.returncode)
        if opts["mode"] == "interp":
            rec["interp_sha256_in_namespace"] = want
            rec["evidence"] = True
        return rec
    finally:
        for root, dirs, _files in os.walk(scratch):
            for d in dirs:
                os.chmod(os.path.join(root, d), stat.S_IRWXU)
        shutil.rmtree(scratch)


def main(argv):
    if argv[:1] == ["--_inside"]:
        inside(argv[1:])
        return 0
    try:
        opts, exe = parse(list(argv))
        rec = run(opts, exe)
    except GuardError as e:
        sys.stderr.write(f"musl_run_guard: {e}\n")
        return 2
    if opts["record"]:
        with open(opts["record"], "w") as f:
            json.dump(rec, f, indent=1, sort_keys=True)
            f.write("\n")
    return rec["status"]


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
