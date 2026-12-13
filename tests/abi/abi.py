# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""ABI interoperability tests (PLAN.md, *Testing* item 2; docs/TESTING.md,
*ABI interop*), on signatures from gen_abi.py.

For each seed: generate caller.c, callee.c and probe.c; compile caller.c
and callee.c with the compiler under test and with gcc; link all four
combinations (caller by X, callee by Y) with probe.c (gcc -O2),
abi_rt.c and abi_asm.S (gcc); run each. A combination passes iff it
exits 0 and reports no failed check. The gcc side is compiled with -O0
for even seeds and -O2 for odd ones, so that gcc keeps values in
callee-saved registers across calls into the compiler under test.

Usage: python3 -I abi.py run --seeds A:B [--cc CC] [-j N] [--out DIR]
The compiler under test is --cc, else $CC_UNDER_TEST, else lean-cc.
"""

import argparse
import json
import os
import re
import shutil
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "difftest"))
import gen_abi  # noqa: E402
import harness  # noqa: E402

ABI_RT = os.path.join(HERE, "abi_rt.c")
ABI_ASM = os.path.join(HERE, "abi_asm.S")
GCC_FLAGS = (["-O0"], ["-O2"])
COMBOS = (("cut", "cut"), ("cut", "gcc"), ("gcc", "cut"), ("gcc", "gcc"))


def run_seed(seed, cut, scratch, out_dir, timeout, support):
    files, meta = gen_abi.generate(seed)
    work = os.path.join(scratch, f"seed-{seed}")
    os.makedirs(work, exist_ok=True)
    for name, text in files.items():
        with open(os.path.join(work, name), "w") as f:
            f.write(text)
    gflags = GCC_FLAGS[seed % 2]
    res = {"seed": seed, "gcc_flags": gflags, "combos": {}, "functions": meta["functions"],
           "max_params": meta["max_params"], "sites": len(meta["sites"])}
    objs = {}
    failed = False
    for unit in ("caller", "callee"):
        src = os.path.join(work, unit + ".c")
        for who, argv in (("cut", cut), ("gcc", ["gcc"] + gflags)):
            o = os.path.join(work, f"{unit}-{who}.o")
            st, _, err = harness.run(argv + ["-c", src, "-o", o], timeout=300)
            if st != 0 or not os.path.exists(o):
                res.setdefault("compile_failures", {})[f"{unit}-{who}"] = harness.decode(err, 2000)
                failed = True
            else:
                objs[(unit, who)] = o
    probe_o = os.path.join(work, "probe.o")
    st, _, err = harness.run(["gcc", "-O2", "-c", os.path.join(work, "probe.c"), "-o", probe_o], timeout=300)
    if st != 0:
        res["invalid"] = "probe.c does not compile: " + harness.decode(err)
        failed = True
    for cr, ce in COMBOS:
        key = f"caller-{cr}+callee-{ce}"
        if (("caller", cr) not in objs) or (("callee", ce) not in objs) or "invalid" in res:
            res["combos"][key] = {"status": "not built"}
            failed = True
            continue
        exe = os.path.join(work, key)
        st, _, err = harness.run(["gcc", objs[("caller", cr)], objs[("callee", ce)], probe_o] + support
                                 + ["-o", exe], timeout=300)
        if st != 0:
            res["combos"][key] = {"status": "link failure", "stderr": harness.decode(err, 2000)}
            failed = True
            continue
        st, out, err = harness.run([exe], timeout=timeout)
        text = out.decode(errors="replace")
        ok = st == 0 and text.rstrip().endswith("abi: 0 failures")
        c = {"status": st, "ok": ok}
        if not ok:
            failed = True
            c["stdout"] = harness.decode(out, 4000)
            c["stderr"] = harness.decode(err, 2000)
            c["failed_sites"] = [f"{s}: {meta['sites'][s]}" for s in
                                 (int(x) for x in re.findall(r"site (-?\d+)", text)) if 0 <= s < len(meta["sites"])]
        res["combos"][key] = c
    # The gcc-gcc combination is a control: if it fails, the test itself
    # is wrong, whatever the compiler under test does.
    gg = res["combos"].get("caller-gcc+callee-gcc", {})
    if not gg.get("ok"):
        res["invalid"] = res.get("invalid", "the gcc-gcc control combination fails")
    res["ok"] = not failed
    case = None
    if failed:
        case = os.path.join(out_dir, "cases", f"seed-{seed}")
        os.makedirs(case, exist_ok=True)
        for name in list(files) + []:
            shutil.copy(os.path.join(work, name), os.path.join(case, name))
        with open(os.path.join(case, "meta.json"), "w") as f:
            json.dump({"result": res, "generator": meta, "cut": cut}, f, indent=1)
    shutil.rmtree(work, ignore_errors=True)
    return res, case


def cmd_run(a):
    a0, _, b0 = a.seeds.partition(":")
    seeds = range(int(a0), int(b0) if b0 else int(a0) + 1)
    cut = harness.cut_argv(a.cc)
    out_dir = os.path.abspath(a.out)
    os.makedirs(out_dir, exist_ok=True)
    scratch = tempfile.mkdtemp(prefix="abi-", dir=os.environ.get("TMPDIR"))
    try:
        support = []
        for src in (ABI_RT, ABI_ASM):
            o = os.path.join(scratch, os.path.basename(src) + ".o")
            st, _, err = harness.run(["gcc", "-O0", "-c", src, "-o", o], timeout=120)
            if st != 0:
                print("abi: cannot build " + src + ": " + harness.decode(err), file=sys.stderr)
                return 2
            support.append(o)
        print(f"abi: compiler under test: {' '.join(cut)}; gcc side -O0 (even seeds) / -O2 (odd seeds); "
              f"generator gen_abi v{gen_abi.GENERATOR_VERSION}, seeds {seeds.start}:{seeds.stop}")
        t0 = time.time()
        n_ok = n_fail = n_invalid = combos = sites = 0
        failed_seeds = []
        with ThreadPoolExecutor(max_workers=a.jobs) as ex:
            for res, case in ex.map(lambda s: run_seed(s, cut, scratch, out_dir, a.timeout, support), seeds):
                combos += sum(1 for c in res["combos"].values() if "ok" in c)
                sites += res["sites"]
                if res["ok"]:
                    n_ok += 1
                    continue
                failed_seeds.append(res["seed"])
                if "invalid" in res:
                    n_invalid += 1
                else:
                    n_fail += 1
                bad = [k for k, c in res["combos"].items() if not c.get("ok")]
                why = res.get("invalid") or ", ".join(bad)
                if res.get("compile_failures"):
                    why += "; compile failures: " + ", ".join(res["compile_failures"])
                print(f"FAIL seed {res['seed']}: {why} (case {case})")
                for k in bad:
                    for s in res["combos"][k].get("failed_sites", [])[:3]:
                        print(f"     {k}: {s}")
        n = len(seeds)
        summary = {"harness": "abi", "generator": "gen_abi", "generator_version": gen_abi.GENERATOR_VERSION,
                   "seeds": [seeds.start, seeds.stop], "cut": cut, "passed": n_ok, "failed": n_fail,
                   "invalid": n_invalid, "combinations_run": combos, "check_sites": sites,
                   "failed_seeds": failed_seeds, "seconds": round(time.time() - t0, 1)}
        with open(os.path.join(out_dir, "summary.json"), "w") as f:
            json.dump(summary, f, indent=1)
        print(f"abi: {n} seeds, {n_fail + n_invalid} failing ({n_invalid} invalid), {combos} combinations "
              f"run, {sites} check sites, in {summary['seconds']}s")
        return 0 if n_fail + n_invalid == 0 else 1
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--seeds", required=True, help="A:B, the half-open range [A, B)")
    r.add_argument("--cc", help="compiler under test (default $CC_UNDER_TEST, else lean-cc)")
    r.add_argument("--timeout", type=float, default=20.0)
    r.add_argument("-j", "--jobs", type=int, default=min(8, os.cpu_count() or 1))
    r.add_argument("--out", default=os.path.join(harness.REPO, "tests", "out", "abi"))
    a = ap.parse_args(argv)
    return cmd_run(a)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
