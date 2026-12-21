# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""Seed-reproducible generator of ABI interoperability tests for the
first slice (PLAN.md, *Testing* item 2; docs/TESTING.md, *ABI interop*).

For a seed it writes three C files:
  caller.c  first-slice C: abi_run() calls every function of callee.c
            with known arguments and checks the results, the writes
            through pointer arguments, and that its own live values
            (obtained at run time from abi_val, so no compiler can fold
            them) survive each call; it also defines the callbacks;
  callee.c  first-slice C: each function checks every argument at the
            boundary (values, pointer identities, values behind
            pointers), writes through its value pointers, calls its
            callbacks (named functions of caller.c: calls back into the
            other unit, by name, not through function pointers, the
            generator's choice) with known arguments and checks their
            results;
  probe.c   gcc-only C: calls abi_run, and every callee and callback
            again, through abi_probe_call (tests/abi/abi_asm.S), which
            puts sentinels in every callee-saved register, garbage in the
            upper halves of int arguments, and checks the registers and
            %rsp afterwards.
caller.c and callee.c are each compiled by the compiler under test or by
gcc, in all four combinations (tests/abi/abi.py).

Signatures: up to 14 parameters (so some are always on the stack), each
`int`, `int *` (to a value the callee checks and overwrites) or `int *`
(to a global whose address the callee checks); results `int`, `void` or
`int *`. Callbacks take up to 9 `int` parameters. Every check has a
numbered site, described in the returned metadata.

Usage: python3 -I gen_abi.py --seed N --out DIR
"""

import argparse
import json
import os
import random
import sys

GENERATOR_VERSION = 4

INT_MAX = 2147483647


def lit(v):
    if v == -INT_MAX - 1:
        return "(-2147483647 - 1)"
    return f"({v})" if v < 0 else str(v)


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.seed = seed
        self.sites = []

    def site(self, desc):
        self.sites.append(desc)
        return len(self.sites) - 1

    def value(self):
        r = self.r
        c = r.randrange(8)
        if c == 0:
            return r.choice([0, 1, -1, INT_MAX, -INT_MAX - 1, 255, 256, 65535, -65536])
        if c < 3:
            return r.randrange(-100, 100)
        return r.randrange(-INT_MAX - 1, INT_MAX + 1)

    def nparams(self, hi):
        r = self.r
        c = r.randrange(4)
        if c == 0:
            return r.randrange(0, 7)
        return r.randrange(5, hi + 1)

    def generate(self):
        r = self.r
        funcs = []
        for k in range(r.randrange(3, 8)):
            params = []
            # callee_0 always has stack arguments, among them a value
            # pointer, and calls back a callback that itself takes stack
            # arguments.
            n = r.randrange(8, 15) if k == 0 else self.nparams(14)
            for j in range(n):
                t = r.choice(["int", "int", "int", "ptr", "gptr"])
                if k == 0 and j == 7:
                    t = "ptr"
                p = {"type": t}
                if t == "int":
                    p["v"] = self.value()
                    p["via_var"] = r.random() < 0.5
                elif t == "ptr":
                    p["v"], p["w"] = self.value(), self.value()
                params.append(p)
            cbs = []
            ncb = r.randrange(1, 3) if k == 0 else r.randrange(0, 3)
            for i in range(ncb):
                nargs = r.randrange(7, 10) if k == 0 and i == 0 else self.nparams(9)
                cbs.append({"args": [self.value() for _ in range(nargs)], "ret": self.value()})
            ret = r.choice(["int", "int", "void", "gptr"])
            funcs.append({"name": f"callee_{k}", "params": params, "ret": ret, "callbacks": cbs,
                          "rv": self.value(), "keep": r.randrange(1, 4)})
        self.funcs = funcs
        self.clobber_v = self.value()
        self.plan_events()
        return {
            "caller.c": self.caller(),
            "callee.c": self.callee(),
            "probe.c": self.probe(),
        }

    # -- the expected call sequence --
    def plan_events(self):
        """Number the events abi_run must produce, in the order it must
        produce them: every callee entered with its arguments, every
        callback entered (from the callee) with its arguments, and the
        caller's view after each call (result, writes through pointers,
        live values), then abi_clobber's. The callee and caller units
        report each event to the trusted runtime (abi_ev / abi_evp in
        abi_rt.c), which compares the recorded sequence with this plan
        (probe.c's tables) after abi_run returns: a caller that makes no
        calls, or skips any, cannot pass."""
        self.events = []        # (kind, C expression, description)

        def ev(kind, expr, desc):
            self.events.append((kind, expr, desc))
            return len(self.events) - 1
        nval = 0
        for k, f in enumerate(self.funcs):
            n = f["name"]
            f["ev_enter"] = ev("int", str(k), f"{n} entered (from abi_run)")
            evp = []
            for j, p in enumerate(f["params"]):
                if p["type"] == "int":
                    evp.append(ev("int", lit(p["v"]), f"{n}: parameter {j} int value, as received"))
                elif p["type"] == "ptr":
                    evp.append(ev("int", lit(p["v"]), f"{n}: parameter {j} value behind pointer, as received"))
                else:
                    evp.append(ev("ptr", f"&abi_g_{k}_{j}", f"{n}: parameter {j} pointer identity, as received"))
            f["ev_params"] = evp
            for i, cb in enumerate(f["callbacks"]):
                nm = self.cb_name(k, i)
                cb["ev_enter"] = ev("int", str(1000 * (k + 1) + i), f"{nm} entered (from {n})")
                cb["ev_args"] = [ev("int", lit(a), f"{nm}: parameter {a_i}, as received")
                                 for a_i, a in enumerate(cb["args"])]
            if f["ret"] == "int":
                f["ev_result"] = ev("int", lit(f["rv"]), f"{n}: int result, as seen by abi_run")
            elif f["ret"] == "gptr":
                f["ev_result"] = ev("ptr", f"&abi_r_{k}", f"{n}: pointer result, as seen by abi_run")
            f["ev_writes"] = {j: ev("int", lit(p["w"]), f"{n}: write through parameter {j}, as seen by abi_run")
                              for j, p in enumerate(f["params"]) if p["type"] == "ptr"}
            f["keep_idx"] = []
            f["ev_keeps"] = []
            for i in range(f["keep"]):
                f["keep_idx"].append(nval)
                f["ev_keeps"].append(ev("val", str(nval), f"{n}: caller value {i} after the call, as seen by abi_run"))
                nval += 1
        self.clobber_idx = list(range(nval, nval + 4))
        # Reported by the trusted helper itself (abi_asm.S calls abi_rt.c's
        # abi_clobber_entered), so a caller that replaces the call by its
        # result cannot pass.
        self.ev_clobber_enter = ev("int", lit(self.clobber_v),
                                   "abi_clobber entered (reported by the trusted helper), with its argument")
        self.ev_clobber = ev("int", lit(self.clobber_v), "abi_clobber: int result, as seen by abi_run")
        self.ev_clobber_keeps = [ev("val", str(v), "caller value after abi_clobber, as seen by abi_run")
                                 for v in self.clobber_idx]

    # -- shared pieces --
    def proto(self, f):
        ps = []
        for j, p in enumerate(f["params"]):
            ps.append(f"int x{j}" if p["type"] == "int" else f"int *x{j}")
        rt = {"int": "int ", "void": "void ", "gptr": "int *"}[f["ret"]]
        return f"{rt}{f['name']}({', '.join(ps) or 'void'})"

    def cb_name(self, k, i):
        return f"cb_{k}_{i}"

    def cb_proto(self, k, i, cb):
        ps = ", ".join(f"int y{a}" for a in range(len(cb["args"]))) or "void"
        return f"int {self.cb_name(k, i)}({ps})"

    def header(self, what):
        return [f"/* Generated by tests/abi/gen_abi.py (original work, Apache-2.0): {what},",
                f"   generator version {GENERATOR_VERSION}, seed {self.seed}. */"]

    # -- files --
    def callee(self):
        out = self.header("callee unit")
        out += ["void abi_fail(int site);", "void abi_align(int site);",
                "void abi_ev(int tag, int v);", "void abi_evp(int tag, int *p);"]
        for k, f in enumerate(self.funcs):
            for j, p in enumerate(f["params"]):
                if p["type"] == "gptr":
                    out.append(f"extern int abi_g_{k}_{j};")
            if f["ret"] == "gptr":
                out.append(f"int abi_r_{k};")
            # The callbacks are named functions of the caller unit.
            for i, cb in enumerate(f["callbacks"]):
                out.append(self.cb_proto(k, i, cb) + ";")
        for k, f in enumerate(self.funcs):
            n = f["name"]
            out.append(self.proto(f) + " {")
            out.append(f"  abi_align({self.site(f'{n}: stack alignment on entry (callee side)')});")
            out.append(f"  abi_ev({f['ev_enter']}, {k});")
            for j, p in enumerate(f["params"]):
                t = f["ev_params"][j]
                out.append(f"  abi_ev({t}, x{j});" if p["type"] == "int" else
                           f"  abi_ev({t}, *x{j});" if p["type"] == "ptr" else f"  abi_evp({t}, x{j});")
            writes, calls = [], []
            for j, p in enumerate(f["params"]):
                t = p["type"]
                where = f"{n}: parameter {j} ({'register' if j < 6 else 'stack'})"
                if t == "int":
                    out.append(f"  if (x{j} != {lit(p['v'])}) {{ abi_fail({self.site(where + ' int value')}); }}")
                elif t == "ptr":
                    out.append(f"  if (*x{j} != {lit(p['v'])}) {{ abi_fail({self.site(where + ' value behind pointer')}); }}")
                    writes.append(f"  *x{j} = {lit(p['w'])};")
                else:
                    out.append(f"  if (x{j} != &abi_g_{k}_{j}) {{ abi_fail({self.site(where + ' pointer identity')}); }}")
            for i, cb in enumerate(f["callbacks"]):
                args = ", ".join(lit(a) for a in cb["args"])
                calls.append(f"  if ({self.cb_name(k, i)}({args}) != {lit(cb['ret'])}) "
                             f"{{ abi_fail({self.site(f'{n}: result of callback {self.cb_name(k, i)}')}); }}")
            out += writes + calls
            if f["ret"] == "int":
                out.append(f"  return {lit(f['rv'])};")
            elif f["ret"] == "gptr":
                out.append(f"  return &abi_r_{k};")
            out.append("}")
        return "\n".join(out) + "\n"

    def caller(self):
        out = self.header("caller unit")
        out += ["void abi_fail(int site);", "void abi_align(int site);", "int abi_clobber(int v);",
                "void abi_ev(int tag, int v);", "void abi_evp(int tag, int *p);",
                # Values known only at run time (abi_rt.c), so that the
                # checks of live values cannot be folded away.
                "int abi_val(int i);"]
        for k, f in enumerate(self.funcs):
            out.append(self.proto(f) + ";")
            for j, p in enumerate(f["params"]):
                if p["type"] == "gptr":
                    out.append(f"int abi_g_{k}_{j};")
            if f["ret"] == "gptr":
                out.append(f"extern int abi_r_{k};")
        # Callbacks: each checks its own alignment and arguments.
        for k, f in enumerate(self.funcs):
            for i, cb in enumerate(f["callbacks"]):
                nm = self.cb_name(k, i)
                out.append(self.cb_proto(k, i, cb) + " {")
                out.append(f"  abi_align({self.site(f'{nm}: stack alignment on entry')});")
                out.append(f"  abi_ev({cb['ev_enter']}, {1000 * (k + 1) + i});")
                for a in range(len(cb["args"])):
                    out.append(f"  abi_ev({cb['ev_args'][a]}, y{a});")
                for a, v in enumerate(cb["args"]):
                    where = f"{nm}: parameter {a} ({'register' if a < 6 else 'stack'})"
                    out.append(f"  if (y{a} != {lit(v)}) {{ abi_fail({self.site(where)}); }}")
                out.append(f"  return {lit(cb['ret'])};")
                out.append("}")
        out.append("int abi_run(void) {")
        for k, f in enumerate(self.funcs):
            n = f["name"]
            out.append(f"  /* {n} */")
            keeps = f["keep_idx"]
            for i, v in enumerate(keeps):
                out.append(f"  int keep_{k}_{i} = abi_val({v});")
            args = []
            for j, p in enumerate(f["params"]):
                t = p["type"]
                if t == "int":
                    if p["via_var"]:
                        out.append(f"  int a_{k}_{j} = {lit(p['v'])};")
                        args.append(f"a_{k}_{j}")
                    else:
                        args.append(lit(p["v"]))
                elif t == "ptr":
                    out.append(f"  int s_{k}_{j} = {lit(p['v'])};")
                    args.append(f"&s_{k}_{j}")
                else:
                    args.append(f"&abi_g_{k}_{j}")
            call = f"{n}({', '.join(args)})"
            if f["ret"] == "int":
                out.append(f"  int r_{k} = {call};")
                out.append(f"  abi_ev({f['ev_result']}, r_{k});")
                out.append(f"  if (r_{k} != {lit(f['rv'])}) {{ abi_fail({self.site(f'{n}: int result (caller side)')}); }}")
            elif f["ret"] == "gptr":
                out.append(f"  int *q_{k} = {call};")
                out.append(f"  abi_evp({f['ev_result']}, q_{k});")
                out.append(f"  if (q_{k} != &abi_r_{k}) {{ abi_fail({self.site(f'{n}: pointer result (caller side)')}); }}")
            else:
                out.append(f"  {call};")
            for j, t in f["ev_writes"].items():
                out.append(f"  abi_ev({t}, s_{k}_{j});")
            for i, t in enumerate(f["ev_keeps"]):
                out.append(f"  abi_ev({t}, keep_{k}_{i});")
            for j, p in enumerate(f["params"]):
                if p["type"] == "ptr":
                    out.append(f"  if (s_{k}_{j} != {lit(p['w'])}) "
                               f"{{ abi_fail({self.site(f'{n}: write through parameter {j} (caller side)')}); }}")
            for i, v in enumerate(keeps):
                out.append(f"  if (keep_{k}_{i} != abi_val({v})) "
                           f"{{ abi_fail({self.site(f'{n}: caller value live across the call')}); }}")
        # Caller-saved registers and the upper half of an int result are
        # garbage after abi_clobber.
        cs = self.clobber_idx
        for i, v in enumerate(cs):
            out.append(f"  int c_{i} = abi_val({v});")
        cv = self.clobber_v
        out.append(f"  int t = abi_clobber({lit(cv)});")
        out.append(f"  abi_ev({self.ev_clobber}, t);")
        for i, t in enumerate(self.ev_clobber_keeps):
            out.append(f"  abi_ev({t}, c_{i});")
        out.append(f"  if (t != {lit(cv)}) {{ abi_fail({self.site('abi_clobber: int result with dirty upper half')}); }}")
        for i, v in enumerate(cs):
            out.append(f"  if (c_{i} != abi_val({v})) {{ abi_fail({self.site('caller value live across abi_clobber')}); }}")
        out.append("  return 0;")
        out.append("}")
        return "\n".join(out) + "\n"

    def probe(self):
        out = self.header("probe unit (gcc only)")
        out += ["#include <stdint.h>",
                "void abi_fail(int site);",
                "extern int abi_probe_bad;",
                "long abi_probe_call(void *fn, const long *regs, const long *stack, long nstack);",
                "int abi_run(void);",
                "#define DIRTY(v) ((long)(0x5bd1e99500000000ul | (uint32_t)(v)))"]
        for k, f in enumerate(self.funcs):
            out.append(self.proto(f) + ";")
            for j, p in enumerate(f["params"]):
                if p["type"] == "gptr":
                    out.append(f"extern int abi_g_{k}_{j};")
            for i, cb in enumerate(f["callbacks"]):
                out.append(self.cb_proto(k, i, cb) + ";")
            if f["ret"] == "gptr":
                out.append(f"extern int abi_r_{k};")
        out.append("static void probe(void *fn, long *a, long n, int site, long *ret) {")
        out.append("  long regs[6] = {0, 0, 0, 0, 0, 0};")
        out.append("  for (long i = 0; i < n && i < 6; i++) regs[i] = a[i];")
        out.append("  int before = abi_probe_bad;")
        # The stack arguments start at a + 6 only when there are some: for
        # fewer than six arguments, a + 6 would point beyond one past the
        # end of a, which is undefined even though nothing reads it.
        out.append("  *ret = abi_probe_call(fn, regs, n > 6 ? a + 6 : a, n > 6 ? n - 6 : 0);")
        out.append("  if (abi_probe_bad != before) abi_fail(site);")
        out.append("}")
        # abi_run itself, as abi_rt.c's main calls it: a violation of the
        # callee-saved registers confined to the caller unit's abi_run is
        # caught here.
        # The expected call sequence of abi_run (plan_events), for abi_rt.c.
        kinds = {"int": 0, "val": 1, "ptr": 2}
        ne = len(self.events)
        out.append(f"const int abi_exp_n = {ne};")
        out.append(f"const int abi_exp_kind[{ne}] = {{{', '.join(str(kinds[e[0]]) for e in self.events)}}};")
        out.append(f"const int abi_exp_int[{ne}] = {{{', '.join(e[1] if e[0] != 'ptr' else '0' for e in self.events)}}};")
        out.append(f"int *const abi_exp_ptr[{ne}] = {{{', '.join(e[1] if e[0] == 'ptr' else '0' for e in self.events)}}};")
        sites = [self.site(f"abi_run call sequence, event {i}: {e[2]}") for i, e in enumerate(self.events)]
        out.append(f"const int abi_exp_site[{ne}] = {{{', '.join(map(str, sites))}}};")
        out.append(f"const int abi_clobber_ev = {self.ev_clobber_enter};")
        out.append(f"const int abi_exp_extra_site = {self.site('abi_run call sequence: more events than expected')};")
        out.append("extern int abi_recording;")
        out.append("void abi_run_probed(void) {")
        out.append("  long ret;")
        out.append("  long a[1] = {0};")
        s = self.site("abi_run: callee-saved registers and %rsp preserved (via abi_probe_call)")
        out.append("  abi_recording = 1;")
        out.append(f"  probe((void *)abi_run, a, 0, {s}, &ret);")
        out.append("  abi_recording = 0;")
        out.append(f"  if ((int)ret != 0) abi_fail({self.site('abi_run: int result (probe)')});")
        out.append("}")
        out.append("void abi_probes(void) {")
        out.append("  long ret;")
        for k, f in enumerate(self.funcs):
            n = f["name"]
            out.append("  {")
            vals = []
            for j, p in enumerate(f["params"]):
                t = p["type"]
                if t == "int":
                    vals.append(f"DIRTY({lit(p['v'])})")
                elif t == "ptr":
                    out.append(f"    int s_{j} = {lit(p['v'])};")
                    vals.append(f"(long)&s_{j}")
                else:
                    vals.append(f"(long)&abi_g_{k}_{j}")
            out.append(f"    long a[{max(1, len(vals))}] = {{{', '.join(vals) or '0'}}};")
            s = self.site(f"{n}: callee-saved registers and %rsp preserved (via abi_probe_call)")
            out.append(f"    probe((void *){n}, a, {len(vals)}, {s}, &ret);")
            if f["ret"] == "int":
                out.append(f"    if ((int)ret != {lit(f['rv'])}) abi_fail({self.site(f'{n}: int result (probe)')});")
            elif f["ret"] == "gptr":
                out.append(f"    if ((int *)ret != &abi_r_{k}) abi_fail({self.site(f'{n}: pointer result (probe)')});")
            for j, p in enumerate(f["params"]):
                if p["type"] == "ptr":
                    out.append(f"    if (s_{j} != {lit(p['w'])}) abi_fail({self.site(f'{n}: write through parameter {j} (probe)')});")
            out.append("  }")
            for i, cb in enumerate(f["callbacks"]):
                nm = self.cb_name(k, i)
                vals = [f"DIRTY({lit(a)})" for a in cb["args"]]
                out.append("  {")
                out.append(f"    long a[{max(1, len(vals))}] = {{{', '.join(vals) or '0'}}};")
                s = self.site(f"{nm}: callee-saved registers and %rsp preserved (via abi_probe_call)")
                out.append(f"    probe((void *){nm}, a, {len(vals)}, {s}, &ret);")
                out.append(f"    if ((int)ret != {lit(cb['ret'])}) abi_fail({self.site(f'{nm}: int result (probe)')});")
                out.append("  }")
        out.append("}")
        return "\n".join(out) + "\n"


def generate(seed):
    g = Gen(seed)
    files = g.generate()
    nparams = [len(f["params"]) for f in g.funcs]
    meta = {"generator": "gen_abi", "generator_version": GENERATOR_VERSION, "seed": seed,
            "functions": len(g.funcs), "max_params": max(nparams), "sites": g.sites,
            "callbacks": sum(len(f["callbacks"]) for f in g.funcs),
            "max_callback_params": max([len(c["args"]) for f in g.funcs for c in f["callbacks"]] or [0])}
    return files, meta


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--seed", type=int, required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args(argv)
    files, meta = generate(a.seed)
    os.makedirs(a.out, exist_ok=True)
    for name, text in files.items():
        with open(os.path.join(a.out, name), "w") as f:
            f.write(text)
    with open(os.path.join(a.out, "sites.json"), "w") as f:
        json.dump(meta, f, indent=1)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
