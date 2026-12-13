# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""A stand-in for the frontend's reference interpreter, for the
self-tests of the interpreter hook (docs/TESTING.md, *Interpreter hook*).
It is not an interpreter: it compiles the program with gcc -O0 (and, for
the `set` modes, with tests/difftest/fault_cc.py), runs it, and replies as
the mode says.

Usage: python3 -I fake_interp.py --mode=MODE prog.c [rt.c]
Modes:
  unique          {"status": "unique"} with gcc's observation
  set-fault=F     {"status": "set"} with gcc's observation and that of the
                  program built by fault_cc.py --fault=F (so a compiler
                  with fault F produces a permitted, different member)
  wrong-unique    a unique verdict that no compiler produces
  bad-exit        the `unique` reply, then exit status 1
  malformed       {"status": "set"} without outcomes
  unsupported     {"status": "unsupported"}
"""

import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))


def observe(cc, srcs, d, name):
    exe = os.path.join(d, name)
    objs = []
    for k, s in enumerate(srcs):
        o = os.path.join(d, f"{name}-{k}.o")
        # Only the program is built by the faulty compiler, never rt.c.
        argv = (cc if k == 0 else ["gcc", "-O0"]) + ["-c", s, "-o", o]
        if subprocess.run(argv, stderr=subprocess.DEVNULL).returncode:
            sys.exit(5)
        objs.append(o)
    subprocess.run(["gcc"] + objs + ["-o", exe], check=True)
    p = subprocess.run([exe], stdout=subprocess.PIPE, timeout=60)
    return {"exit": p.returncode, "stdout": p.stdout.decode(errors="replace")}


def main(argv):
    mode = argv[0].split("=", 1)[1] if argv and argv[0].startswith("--mode=") else None
    srcs = argv[1:]
    with tempfile.TemporaryDirectory(prefix="fake-interp-", dir=os.environ.get("TMPDIR")) as d:
        if mode == "malformed":
            print(json.dumps({"status": "set"}))
            return 0
        if mode == "unsupported":
            print(json.dumps({"status": "unsupported"}))
            return 0
        o = observe(["gcc", "-O0"], srcs, d, "gcc")
        if mode in ("unique", "bad-exit"):
            print(json.dumps({"status": "unique", **o}))
            return 1 if mode == "bad-exit" else 0
        if mode == "wrong-unique":
            print(json.dumps({"status": "unique", "exit": o["exit"], "stdout": o["stdout"] + "extra\n"}))
            return 0
        if mode and mode.startswith("set-fault="):
            f = observe([sys.executable, "-I", os.path.join(HERE, "fault_cc.py"), "--fault=" + mode.split("=", 1)[1]],
                        srcs, d, "fault")
            print(json.dumps({"status": "set", "outcomes": [o, f]}))
            return 0
    print(f"fake_interp: unknown mode {mode!r}", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
