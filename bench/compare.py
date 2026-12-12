# SPDX-License-Identifier: Apache-2.0
# Copyright (c) the lean-verified-c-compiler contributors
#
# bench/compare.py: compare two bench/run.sh results files.
#
#   python3 -I bench/compare.py BASE.json NEW.json [--targets] [--json OUT]
#
# Ratios are NEW / BASE per workload (above 1 means NEW is slower or
# larger). The summary of a set of ratios is their geometric mean,
# exp(mean(ln r)). Only workloads whose output was checked in both files
# take part; any other workload is listed as excluded, and with --targets an
# excluded workload is a failure (a workload cannot drop out silently).
#
# --targets evaluates the PLAN's thresholds, with BASE taken to be gcc -O1:
#   runtime: geomean <= 1.15 and every workload <= 2.0       (hard)
#   code size: geomean of total loadable size <= 1.25        (soft: reported)
#   compile time of sqlite3.c <= 3.0                         (hard)
# and exits 1 if a hard target fails. See docs/BENCHMARKS.md.

import argparse
import json
import math
import sys

RUNTIME_GEOMEAN_MAX = 1.15
RUNTIME_WORST_MAX = 2.0
SIZE_GEOMEAN_SOFT = 1.25
COMPILE_TIME_MAX = 3.0
NOISY_SPREAD = 0.05

SIZE_METRICS = [("exe", "load_memsz", "total loadable (PT_LOAD memsz)"),
                ("exe", "text", "exe .text+exec"),
                ("exe", "rodata", "exe .rodata"),
                ("obj", "text", "objects .text"),
                ("obj", "rodata", "objects .rodata")]


def geomean(xs):
    return math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else float("nan")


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
    out = dict(base=label(base), new=label(new), runtime={}, size={}, excluded={})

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
        if why:
            out["excluded"][n] = why
            print(f"{n:22} {'-':>9} {'-':>9} {'-':>7}  excluded: {why}")
            continue
        rb, rn = b["runtime"]["median"], w["runtime"]["median"]
        r = rn / rb
        notes = []
        if max(b["runtime"]["rel_spread"], w["runtime"]["rel_spread"]) > NOISY_SPREAD:
            notes.append(f"noisy (spread {b['runtime']['rel_spread']:.0%}/{w['runtime']['rel_spread']:.0%})")
        if r > RUNTIME_WORST_MAX:
            notes.append("> 2x")
        timed.append(r)
        out["runtime"][n] = dict(base=rb, new=rn, ratio=round(r, 4))
        print(f"{n:22} {rb:9.4f} {rn:9.4f} {r:7.3f}  {'; '.join(notes)}")
    gm = geomean(timed)
    worst = max(timed) if timed else float("nan")
    out["runtime_geomean"] = round(gm, 4)
    out["runtime_worst"] = round(worst, 4)
    print(f"{'runtime geomean':22} {'':9} {'':9} {gm:7.3f}  over {len(timed)} workloads; worst {worst:.3f}")

    print("\ncode size (one entry per distinct build):")
    seen = {}
    for n in names:
        b, w = bw.get(n), nw.get(n)
        if b is None or w is None or "size" not in b or "size" not in w:
            continue
        bid = b.get("build_id", n)
        if bid in seen.values():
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
                per_metric[m].append(r)
                out["size"][n][f"{m[0]}.{m[1]}"] = dict(base=x, new=y, ratio=round(r, 4))
                row.append(f" {r:16.3f}")
            else:
                row.append(f" {'-':>16}")
        print(f"{n:22}{''.join(row)}")
    gms = {m: geomean(v) for m, v in per_metric.items()}
    print(f"{'geomean':22}" + "".join(f" {gms[m]:16.3f}" for m in SIZE_METRICS))
    out["size_geomean"] = {f"{m[0]}.{m[1]}": round(g, 4) for m, g in gms.items()}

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
        la = d.get("host", {})
        if max(la.get("loadavg_start", [0]) + la.get("loadavg_end", [0])) > 1.0:
            print(f"\nwarning: {h} was measured on a host that was not idle; not protocol-grade")

    status = 0
    if a.targets:
        print("\ntargets (BASE is taken to be gcc -O1):")
        checks = [
            ("runtime geomean <= 1.15", timed and gm <= RUNTIME_GEOMEAN_MAX, True),
            ("every workload <= 2.0x", timed and worst <= RUNTIME_WORST_MAX, True),
            ("no excluded workloads", not out["excluded"], True),
            ("compile time sqlite3.c <= 3.0x", ct is not None and ct <= COMPILE_TIME_MAX, True),
            ("total loadable size geomean <= 1.25 (soft)",
             gms[SIZE_METRICS[0]] <= SIZE_GEOMEAN_SOFT, False),
        ]
        out["targets"] = {}
        for desc, ok, hard in checks:
            ok = bool(ok)
            out["targets"][desc] = ok
            print(f"  {'PASS' if ok else 'FAIL'}  {desc}")
            if hard and not ok:
                status = 1
    if a.json:
        with open(a.json, "w", encoding="utf-8") as f:
            json.dump(out, f, indent=1)
            f.write("\n")
    return status


if __name__ == "__main__":
    sys.exit(main())
