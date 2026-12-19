# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
#
# bench/compare.py: compare two bench/run.sh results files.
#
#   python3 -I bench/compare.py BASE.json NEW.json [--targets] [--json OUT]
#
# Ratios are NEW / BASE per workload (above 1 means NEW is slower or
# larger). The summary of a set of ratios is their geometric mean,
# exp(mean(ln r)). Only workloads whose output was checked in both files
# take part; any other workload is listed as excluded, and with --targets an
# excluded workload of the targets' suite is a failure (a workload cannot drop out silently).
# Workloads outside the targets' suite (run.py's targets=False: the
# classics) are reported with their ratios but take no part in the
# summaries, the worst ratio or the exclusions the targets count.
#
# --targets evaluates the PLAN's thresholds against BASE, which must be the
# pinned gcc -O1 baseline:
#   runtime: geomean <= 1.15 and every workload <= 2.0       (hard)
#   code size: geomean of total loadable size <= 1.25        (soft: reported)
# all over the targets' suite (the classics are reported beside it).
#   compile time of sqlite3.c <= 3.0                         (hard)
# It exits 1 if a hard target fails. A verdict is given only for
# protocol-grade inputs (see protocol_problems below): target mode, the
# pinned repetitions, the full workload set, a quiet pinned host, no noisy
# workload, BASE built by the pinned GCC with exactly -O1 and NEW with the
# same flags on the same host. Otherwise the targets are reported for
# information only and the exit status is 2. Without --targets the ratios
# of any two results files are reported. See docs/BENCHMARKS.md.

import argparse
import json
import math
import os
import sys

# The canonical workload table and input fingerprints come from run.py
# itself (this repository's code; added explicitly, as python3 -I does not
# put the script's directory on the path).
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run as bench_run  # noqa: E402

RUNTIME_GEOMEAN_MAX = 1.15
RUNTIME_WORST_MAX = 2.0
SIZE_GEOMEAN_SOFT = 1.25
COMPILE_TIME_MAX = 3.0
NOISY_SPREAD = 0.05

# The pinned protocol (docs/BENCHMARKS.md).
PROTOCOL_VERSION = bench_run.PROTOCOL_VERSION
# The baseline compilers (protocol version 5): GCC 14, run as gcc14-gcc
# (plain gcc is the machine's GCC 11.5, the host toolchain, not a
# baseline), and Clang 20, run as clang-20 --no-default-config. The
# targets' BASE must be PINNED_GCC; PINNED_CLANG is the Clang every
# committed clang results file records (tests/bench-smoke.sh).
PINNED_GCC = "gcc14-gcc (GCC) 14.2.1 20250110 (Red Hat 14.2.1-7)"
PINNED_CLANG = "clang version 20.1.8 (AWS 20.1.8-4.amzn2023.0.1)"
PINNED_CPU = "AMD EPYC 9R14"
PINNED_CPU_NUMBER = 8
PINNED_ONLINE_CPUS = 192
PINNED_KERNEL = "6.12.120-145.219.amzn2023.x86_64"
PINNED_LIBC = "glibc 2.34"
# The dedicated pinned instance (docs/BENCHMARKS.md, *The pinned machine*):
# its salted machine identity, OS build and C library package.
PINNED_MACHINE_ID = "cca2b18fb3d40396b88369eb59722628"
PINNED_OS = "Amazon Linux 2023.12.20261211"
PINNED_LIBC_RELEASE = "glibc-2.34-231.amzn2023.0.8.x86_64"
PINNED_REPS, PINNED_WARMUP, PINNED_COMPILE_REPS = 5, 1, 3
HOST_KEYS = ("machine", "cpu_model", "kernel", "os", "libc")

SIZE_METRICS = [("exe", "load_memsz", "total loadable (PT_LOAD memsz)"),
                ("exe", "text", "exe .text+exec"),
                ("exe", "rodata", "exe .rodata"),
                ("obj", "text", "objects .text"),
                ("obj", "rodata", "objects .rodata")]


def geomean(xs):
    """The geometric mean, or None for no values (JSON null, never NaN)."""
    return math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else None


def rnd(x, n=4):
    return None if x is None else round(x, n)


def fmt(x, w=7, p=3):
    return f"{'-':>{w}}" if x is None else f"{x:{w}.{p}f}"


def protocol_problems(base, new):
    """Why BASE and NEW are not a protocol-grade pair (empty if they are)."""
    probs = []
    canon = bench_run.canonical_target()
    fps = bench_run.input_fingerprints(os.path.join(bench_run.REPO, "tests", "MANIFEST"))
    for h, d in (("BASE", base), ("NEW", new)):
        p, host = d.get("protocol", {}), d.get("host", {})
        argv = d.get("cc_argv")
        if not isinstance(argv, list):
            probs.append(f"{h}: the full compiler command (cc_argv) is not recorded")
        elif len(argv) != 1:
            probs.append(f"{h}: compiler command {d.get('cc')!r} is not a single program "
                         "(flags must go in the flag list, where they are checked)")
        if p.get("inputs") != fps:
            probs.append(f"{h}: input fingerprints (sha256 of tests/MANIFEST and of the "
                         "repository's bench inputs) differ from this checkout's")
        wl, fl = d.get("workloads", {}), d.get("failures", {})
        missing = [n for n in canon if n not in wl and n not in fl]
        extra = [n for n in list(wl) + list(fl) if n not in canon and n != "compile-time"]
        if missing:
            probs.append(f"{h}: workloads missing: {', '.join(missing)}")
        if extra:
            probs.append(f"{h}: unknown workloads: {', '.join(extra)}")
        off = [n for n, w in wl.items() if n in canon and
               (w.get("args") != canon[n]["args"] or w.get("build_id") != canon[n]["build_id"])]
        if off:
            probs.append(f"{h}: not the canonical target-mode arguments or build: {', '.join(off)}")
        if host.get("pinned_cpu") != PINNED_CPU_NUMBER:
            probs.append(f"{h}: pinned to CPU {host.get('pinned_cpu')!r}, not {PINNED_CPU_NUMBER}")
        if host.get("online_cpus") != PINNED_ONLINE_CPUS or host.get("kernel") != PINNED_KERNEL \
                or host.get("libc") != PINNED_LIBC:
            probs.append(f"{h}: host is not the pinned machine configuration "
                         f"({host.get('online_cpus')} CPUs, kernel {host.get('kernel')!r}, "
                         f"{host.get('libc')!r})")
        if not host.get("machine_id"):
            probs.append(f"{h}: no machine identity recorded")
        elif host.get("machine_id") != PINNED_MACHINE_ID:
            probs.append(f"{h}: not the dedicated pinned instance (machine_id {host.get('machine_id')!r})")
        if host.get("os") != PINNED_OS or host.get("libc_release") != PINNED_LIBC_RELEASE:
            probs.append(f"{h}: OS build {host.get('os')!r} or C library package "
                         f"{host.get('libc_release')!r} is not the pinned "
                         f"{PINNED_OS!r} / {PINNED_LIBC_RELEASE!r}")
        if p.get("version") != PROTOCOL_VERSION:
            probs.append(f"{h}: protocol version {p.get('version')!r}, not {PROTOCOL_VERSION}")
        if p.get("mode") != "target":
            probs.append(f"{h}: mode {p.get('mode')!r}, not 'target' (CoreMark under its run rules)")
        if (p.get("reps"), p.get("warmup")) != (PINNED_REPS, PINNED_WARMUP):
            probs.append(f"{h}: {p.get('reps')} reps / {p.get('warmup')} warm-up, "
                         f"not {PINNED_REPS} / {PINNED_WARMUP}")
        if p.get("size_only") is not False:
            probs.append(f"{h}: sizes only, not timed")
        if p.get("workloads") != "all":
            probs.append(f"{h}: not the full workload set")
        if p.get("compile_reps") != PINNED_COMPILE_REPS or p.get("compile_input") is not None:
            probs.append(f"{h}: compile-time experiment is not the pinned sqlite3.c x{PINNED_COMPILE_REPS}")
        if p.get("manifest") != "tests/MANIFEST":
            probs.append(f"{h}: inputs verified against {p.get('manifest')!r}, not tests/MANIFEST")
        if not str(host.get("cpu_model", "")).startswith(PINNED_CPU):
            probs.append(f"{h}: host CPU {host.get('cpu_model')!r} is not the pinned {PINNED_CPU}")
        idle = bench_run.idle_problem(host)
        if idle:
            probs.append(f"{h}: host not idle ({idle})")
        noisy = [n for n, w in d.get("workloads", {}).items()
                 if w.get("runtime", {}).get("rel_spread", 0) > NOISY_SPREAD]
        if noisy:
            probs.append(f"{h}: noisy workloads: {', '.join(noisy)}")
    if base.get("cc_version") != PINNED_GCC:
        probs.append(f"BASE: compiler {base.get('cc_version')!r}, not the pinned {PINNED_GCC!r}")
    if base.get("cflags") != ["-O1"] or base.get("ldflags"):
        probs.append(f"BASE: flags {base.get('cflags')} {base.get('ldflags')}, not exactly -O1")
    if new.get("cflags") != base.get("cflags") or new.get("ldflags") != base.get("ldflags"):
        probs.append("NEW: flags differ from BASE's")
    bh, nh = base.get("host", {}), new.get("host", {})
    diff = [k for k in HOST_KEYS + ("machine_id", "pinned_cpu") if bh.get(k) != nh.get(k)]
    if diff:
        probs.append(f"BASE and NEW measured on different hosts ({', '.join(diff)} differ)")
    return probs


def load(path):
    with open(path, encoding="utf-8") as f:
        d = json.load(f)
    if d.get("schema") != "lvcc-bench-results/1":
        sys.exit(f"compare.py: {path}: unknown schema {d.get('schema')!r}")
    return d


def label(d):
    return f"{d['tag']} ({d['cc_version']}; flags {' '.join(d['cflags']) or '(none)'})"


def main():
    ap = argparse.ArgumentParser(prog="bench/compare.py", allow_abbrev=False)
    ap.add_argument("base")
    ap.add_argument("new")
    ap.add_argument("--targets", action="store_true", help="evaluate the PLAN thresholds")
    ap.add_argument("--json", help="also write the comparison as JSON to this file")
    a = ap.parse_args()
    base, new = load(a.base), load(a.new)
    bw, nw = base["workloads"], new["workloads"]
    names = list(dict.fromkeys(list(bw) + list(nw) + list(base.get("failures", {}))
                               + list(new.get("failures", {}))))
    names = [n for n in names if n != "compile-time"]
    out = dict(base=label(base), new=label(new), runtime={}, size={}, excluded={}, excluded_reported={})

    print(f"BASE: {label(base)}")
    print(f"NEW:  {label(new)}")
    print(f"ratio = NEW / BASE; summary = geometric mean\n")

    timed = []
    print(f"{'workload':22} {'base s':>9} {'new s':>9} {'ratio':>7}  notes")
    for n in names:
        b, w = bw.get(n), nw.get(n)
        why = None
        if b is None or w is None:
            why = "missing or failed in " + ("BASE" if b is None else "NEW")
        elif "runtime" not in b or "runtime" not in w:
            why = "not timed in " + ("BASE" if "runtime" not in b else "NEW")
        elif b.get("check") not in ("ok", "recorded") or w.get("check") not in ("ok", "recorded"):
            why = "output not checked"
        elif b.get("args") != w.get("args") or b.get("build_id") != w.get("build_id"):
            why = "different run arguments or build (e.g. smoke against target mode)"
        target = bench_run.in_targets(n)
        if why:
            # A workload outside the targets' suite (a classic) is listed,
            # but its exclusion does not fail "no excluded workloads".
            out["excluded" if target else "excluded_reported"][n] = why
            print(f"{n:22} {'-':>9} {'-':>9} {'-':>7}  excluded: {why}"
                  + ("" if target else " (not in the targets)"))
            continue
        rb, rn = b["runtime"]["median"], w["runtime"]["median"]
        r = rn / rb
        notes = []
        if max(b["runtime"]["rel_spread"], w["runtime"]["rel_spread"]) > NOISY_SPREAD:
            notes.append(f"noisy (spread {b['runtime']['rel_spread']:.0%}/{w['runtime']['rel_spread']:.0%})")
        if r > RUNTIME_WORST_MAX:
            notes.append("> 2x")
        if target:
            timed.append(r)
        else:
            notes.append("not in the targets")
        out["runtime"][n] = dict(base=rb, new=rn, ratio=round(r, 4), targets=target)
        print(f"{n:22} {rb:9.4f} {rn:9.4f} {r:7.3f}" + (f"  {'; '.join(notes)}" if notes else ""))
    gm = geomean(timed)
    worst = max(timed) if timed else None
    out["runtime_geomean"] = rnd(gm)
    out["runtime_worst"] = rnd(worst)
    print(f"{'runtime geomean':22} {'':9} {'':9} {fmt(gm)}  over {len(timed)} workloads "
          f"(the targets' suite); worst {fmt(worst, 0)}")

    print("\ncode size (one entry per distinct build):")
    seen = {}
    for n in names:
        b, w = bw.get(n), nw.get(n)
        if b is None or w is None or "size" not in b or "size" not in w:
            continue
        bid = b.get("build_id", n)
        if bid in seen.values():
            # A build both suites use is represented by a workload of the
            # targets' suite, so that it counts in the targets' summary.
            prev = next(k for k, v in seen.items() if v == bid)
            if bench_run.in_targets(n) and not bench_run.in_targets(prev):
                seen = {(n if k == prev else k): v for k, v in seen.items()}
            continue
        seen[n] = bid
    hdr = "".join(f" {m[0] + '.' + m[1]:>16}" for m in SIZE_METRICS)
    print(f"{'workload':22}{hdr}")
    per_metric = {m: [] for m in SIZE_METRICS}
    for n in seen:
        row = []
        out["size"][n] = {}
        for m in SIZE_METRICS:
            x, y = bw[n]["size"][m[0]].get(m[1]), nw[n]["size"][m[0]].get(m[1])
            if x and y:
                r = y / x
                if bench_run.in_targets(n):
                    per_metric[m].append(r)
                out["size"][n][f"{m[0]}.{m[1]}"] = dict(base=x, new=y, ratio=round(r, 4))
                row.append(f" {r:16.3f}")
            else:
                row.append(f" {'-':>16}")
        print(f"{n:22}{''.join(row)}" + ("" if bench_run.in_targets(n) else "  (not in the targets)"))
    gms = {m: geomean(v) for m, v in per_metric.items()}
    print(f"{'geomean (targets)':22}" + "".join(f" {fmt(gms[m], 16)}" for m in SIZE_METRICS))
    out["size_geomean"] = {f"{m[0]}.{m[1]}": rnd(g) for m, g in gms.items()}

    ct = None
    cb, cn = base.get("compile_time", {}), new.get("compile_time", {})
    for k in cb:
        if k in cn:
            ct = cn[k]["median"] / cb[k]["median"]
            out["compile_time"] = {k: dict(base=cb[k]["median"], new=cn[k]["median"], ratio=round(ct, 4),
                                           base_rss_kib=cb[k]["max_rss_kib"], new_rss_kib=cn[k]["max_rss_kib"])}
            print(f"\ncompile time {k}: base {cb[k]['median']:.3f}s new {cn[k]['median']:.3f}s "
                  f"ratio {ct:.3f}; peak RSS {cb[k]['max_rss_kib']} / {cn[k]['max_rss_kib']} KiB")

    for h, d in (("BASE", base), ("NEW", new)):
        if bench_run.idle_problem(d.get("host", {})):
            print(f"\nwarning: {h} was measured on a host that was not idle; not protocol-grade")

    status = 0
    if a.targets:
        probs = protocol_problems(base, new)
        out["protocol_problems"] = probs
        sg = gms[SIZE_METRICS[0]]
        checks = [
            ("runtime geomean <= 1.15", gm is not None and gm <= RUNTIME_GEOMEAN_MAX, True),
            ("every workload of the targets' suite <= 2.0x", worst is not None and worst <= RUNTIME_WORST_MAX, True),
            ("no excluded workloads in the targets' suite", not out["excluded"], True),
            ("compile time sqlite3.c <= 3.0x", ct is not None and ct <= COMPILE_TIME_MAX, True),
            ("total loadable size geomean <= 1.25 (soft)", sg is not None and sg <= SIZE_GEOMEAN_SOFT, False),
        ]
        if probs:
            print("\ntargets: NO VERDICT: the inputs are not protocol-grade (docs/BENCHMARKS.md):")
            for p in probs:
                print(f"  - {p}")
            print("informal evaluation only:")
        else:
            print("\ntargets (BASE is the pinned gcc -O1 baseline):")
        out["targets"] = {}
        hard_ok = True
        for desc, ok, hard in checks:
            ok = bool(ok)
            out["targets"][desc] = ok
            if probs:
                print(f"  {'met' if ok else 'NOT MET':7}  {desc}")
            else:
                print(f"  {'PASS' if ok else 'FAIL'}  {desc}")
            if hard and not ok:
                hard_ok = False
        if probs:
            out["targets_verdict"] = "no verdict (inputs not protocol-grade)"
            status = 2
        else:
            out["targets_verdict"] = "pass" if hard_ok else "fail"
            status = 0 if hard_ok else 1
    if a.json:
        with open(a.json, "w", encoding="utf-8") as f:
            json.dump(out, f, indent=1, allow_nan=False)
            f.write("\n")
    return status


if __name__ == "__main__":
    sys.exit(main())
