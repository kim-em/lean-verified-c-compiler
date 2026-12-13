# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""A deliberately wrong compiler, for the harnesses' self-tests
(docs/TESTING.md, *Self-tests*): a gcc wrapper that miscompiles in one
chosen way, so that the self-tests can check each harness notices.

Usage: python3 -I fault_cc.py --fault=MODE -c FILE.c -o FILE.o [gcc flags]
       python3 -I fault_cc.py --fault=MODE FILE.c... [OBJ...] -o EXE
The second form is the driver's link mode, as the delivery path uses it
(docs/TESTING.md): every .c input is compiled as in the first form, then
gcc links the objects with the other inputs.

It runs `gcc -O0 -S`, rewrites the assembly, then assembles it. Modes:
  none            no change (the wrapper itself must not be the fault)
  sub-as-add      register/memory `subl` becomes `addl` (not `subl $imm`)
  xor-as-or       `xorl` between distinct operands becomes `orl`
  sar-as-shr      arithmetic right shifts become logical ones
  lt-as-le        `setl` becomes `setle`, `jge` becomes `jg`
  stack-arg-shift a function reads its first stack argument from the
                  second one's slot (16(%rbp) becomes 24(%rbp))
  clobber-rbx     every function overwrites the callee-saved %rbx on entry
  misalign-stack  every function with a frame moves %rsp down 8 bytes, so
                  the calls it makes see a misaligned stack
  stub-abi_run    abi_run (the ABI tests' caller) returns 0 at once, so it
                  makes none of its calls and none of its checks
  skip-abi_clobber  the call of abi_clobber (the ABI tests' hand-written
                  helper) becomes a copy of its argument into %eax, so the
                  result is right but the helper never runs
  misalign-abi_clobber  the call of abi_clobber is made with %rsp 8 bytes
                  off (restored afterwards), so only the helper's own
                  alignment check can see it
  refuse          compilation fails (exit 1)
--fault-in=compile|link|both (default both) applies the fault only to
`-c`, only to the link mode, or to both: `--fault-in=link` is a compiler
whose separately compiled objects are right but whose own delivery path is
wrong, which only the delivery-path checks can catch.
The number of rewritten lines is printed on stderr.
"""

import os
import re
import subprocess
import sys
import tempfile

SUBST = {
    "sub-as-add": [(re.compile(r"^(\t)subl(\t(?!\$)\S+, %e\w+)$"), r"\1addl\2")],
    "xor-as-or": [(re.compile(r"^(\t)xorl(\t(\S+), (\S+))$"), None)],
    "sar-as-shr": [(re.compile(r"^(\t)sarl(\t.*)$"), r"\1shrl\2")],
    "lt-as-le": [(re.compile(r"^(\t)setl(\t.*)$"), r"\1setle\2"),
                 (re.compile(r"^(\t)jge(\t.*)$"), r"\1jg\2")],
    "stack-arg-shift": [(re.compile(r"^(\t\w+\t)16\(%rbp\)(.*)$"), r"\g<1>24(%rbp)\2"),
                        (re.compile(r"^(\t\w+\t.*, )16\(%rbp\)$"), r"\g<1>24(%rbp)")],
}


def rewrite(mode, text):
    n = 0
    out = []
    for line in text.splitlines():
        new = line
        if mode in SUBST:
            for pat, rep in SUBST[mode]:
                m = pat.match(line)
                if not m:
                    continue
                if mode == "xor-as-or":
                    if m.group(3) != m.group(4):
                        new = "\torl" + m.group(2)
                else:
                    new = pat.sub(rep, line)
                break
        out.append(new)
        if new != line:
            n += 1
        if mode == "clobber-rbx" and line.strip() == ".cfi_startproc":
            out.append("\tmovabsq\t$0x5a5a5a5a5a5a5a5a, %rbx")
            n += 1
        if mode == "stub-abi_run" and line == "abi_run:":
            out += ["\txorl\t%eax, %eax", "\tret"]
            n += 1
        if mode == "skip-abi_clobber" and re.match(r"^\tcall\tabi_clobber(@PLT)?$", line):
            out[-1] = "\tmovl\t%edi, %eax"
            n += 1
        if mode == "misalign-abi_clobber" and re.match(r"^\tcall\tabi_clobber(@PLT)?$", line):
            out[-1:] = ["\tsubq\t$8, %rsp", line, "\taddq\t$8, %rsp"]
            n += 1
        if mode == "misalign-stack" and line.strip() == "movq\t%rsp, %rbp":
            out.append("\tsubq\t$8, %rsp")
            n += 1
    return "\n".join(out) + "\n", n


def main(argv):
    mode = None
    where = "both"
    rest = []
    for a in argv:
        if a.startswith("--fault="):
            mode = a.split("=", 1)[1]
        elif a.startswith("--fault-in="):
            where = a.split("=", 1)[1]
        else:
            rest.append(a)
    if where not in ("compile", "link", "both"):
        print("fault_cc: --fault-in must be compile, link or both", file=sys.stderr)
        return 2
    modes = ["none", "clobber-rbx", "misalign-stack", "stub-abi_run", "skip-abi_clobber", "misalign-abi_clobber", "refuse"] + list(SUBST)
    if mode not in modes:
        print(f"fault_cc: --fault=MODE required, one of {', '.join(modes)}", file=sys.stderr)
        return 2
    if "-o" not in rest:
        print("fault_cc: only `-c FILE.c -o FILE.o` and `FILE.c... -o EXE` are supported", file=sys.stderr)
        return 2
    out = rest[rest.index("-o") + 1]
    args = [a for k, a in enumerate(rest) if a != "-c" and a != "-o" and (k == 0 or rest[k - 1] != "-o")]
    with tempfile.TemporaryDirectory(prefix="fault-cc-", dir=os.environ.get("TMPDIR")) as d:
        if "-c" in rest:
            return compile_one(mode if where != "link" else "none", args, out, d)
        if where == "compile":
            mode = "none"
        # Link mode: compile each C input, then link everything with gcc.
        flags = [a for a in args if a.startswith("-")]
        link = []
        for k, a in enumerate(args):
            if a.endswith(".c"):
                o = os.path.join(d, f"{k}.o")
                if compile_one(mode, flags + [a], o, d):
                    return 1
                link.append(o)
            elif not a.startswith("-"):
                link.append(a)
        # The link flags that select the code model are kept.
        model = [a for a in flags if a in ("-no-pie", "-pie", "-static")]
        return subprocess.run(["gcc"] + model + link + ["-o", out]).returncode


def compile_one(mode, args, out, d):
    if mode == "refuse":
        print("fault_cc: refuse: compilation refused", file=sys.stderr)
        return 1
    s = os.path.join(d, "x.s")
    if subprocess.run(["gcc", "-O0", "-S", "-w", "-o", s] + args).returncode:
        return 1
    with open(s) as f:
        text, n = rewrite(mode, f.read())
    with open(s, "w") as f:
        f.write(text)
    print(f"fault_cc: {mode}: {n} lines rewritten", file=sys.stderr)
    return subprocess.run(["gcc", "-c", s, "-o", out]).returncode


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
