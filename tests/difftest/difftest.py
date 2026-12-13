# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""Differential testing of the compiler under test against gcc -O0
(PLAN.md, *Testing* item 1), on programs from gen_slice1.py.

For each seed: generate prog.c; build it with the reference (gcc -O0)
and, when available, with sanitizers (the program is invalid unless every
sanitizer build runs cleanly with the same output); build it with the
compiler under test (`-c`, then linked by gcc with rt.c); run both;
compare standard output and exit status. When an interpreter is given
(--interp, the hook for the frontend's reference interpreter), its verdict
is compared too: see docs/TESTING.md, *Interpreter hook*.

Subcommands:
  run     --seeds A:B [options]   test a seed range; print the counters
  check   --meta CASE/meta.json FILE
                                  exit 0 iff FILE is still "interesting"
                                  (shows the same failure as the case);
                                  the interestingness test for reducers
  reduce  CASE_DIR                minimise CASE_DIR/prog.c into reduced.c
  probe                           exit 0 if the compiler under test
                                  compiles C, 3 if it is lean-cc before C
                                  support, 1 otherwise

The compiler under test is --cc, else $CC_UNDER_TEST, else lean-cc
(.lake/build/bin/lean-cc). It is invoked as `CC -c prog.c -o prog.o`.
"""

import argparse
import hashlib
import json
import os
import shutil
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_slice1  # noqa: E402
import harness  # noqa: E402
import reduce as reducer  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
RT_C = os.path.join(HERE, "rt.c")

# Outcome classes. FAILURES make the run fail; INCONCLUSIVE are reported.
FAILURES = ("disagree", "cut-compile-fail", "cut-link-fail", "invalid", "interp-disagree")
INCONCLUSIVE = ("interp-inconclusive",)


class Config:
    def __init__(self, cut, features, size, timeout, sanitizers, interp, scratch):
        self.cut = cut
        self.features = features
        self.size = size
        self.timeout = timeout
        self.sanitizers = sanitizers
        self.interp = interp
        self.scratch = scratch
        self.rt_objs = {}

    def to_json(self):
        return {"cut": self.cut, "features": gen_slice1.feature_string(self.features),
                "size": self.size, "timeout": self.timeout,
                "sanitizers": self.sanitizers, "interp": self.interp,
                "reference": harness.REFERENCE}

    @staticmethod
    def from_json(d, scratch):
        return Config(d["cut"], gen_slice1.parse_features(d["features"]), d["size"],
                      d["timeout"], [tuple(s) for s in d["sanitizers"]], d["interp"], scratch)

    def rt_obj(self):
        """rt.c compiled once by gcc -O0 (it is never compiled by the
        compiler under test)."""
        o = self.rt_objs.get("rt")
        if o is None:
            o = os.path.join(self.scratch, "rt.o")
            st, _, err = harness.run(harness.REFERENCE + ["-c", RT_C, "-o", o], timeout=120)
            if st != 0:
                raise RuntimeError("cannot compile rt.c: " + harness.decode(err))
            self.rt_objs["rt"] = o
        return o


def observe(exe, timeout):
    st, out, err = harness.run([exe], timeout=timeout)
    return {"status": st, "stdout": out, "stderr": err}


def same(a, b):
    return a["status"] == b["status"] and a["stdout"] == b["stdout"]


def classify(src, cfg, work, want=None):
    """Build and run src (a path) with the reference, the sanitizers, the
    compiler under test and the interpreter; return a dict with "class"
    and details. If `want` is a class, stop as soon as the result cannot
    be that class (for reducers)."""
    os.makedirs(work, exist_ok=True)
    rt = cfg.rt_obj()
    res = {}
    # The compiler under test first: when reducing a disagreement, most
    # candidates either break it or compile, and these steps are cheap.
    cut_o = os.path.join(work, "cut.o")
    st, _, err = harness.run(cfg.cut + ["-c", src, "-o", cut_o], timeout=max(120, cfg.timeout))
    cut_compiled = st == 0 and os.path.exists(cut_o)
    if not cut_compiled:
        res["cut_compile"] = {"status": st, "stderr": harness.decode(err)}
        if want not in (None, "cut-compile-fail"):
            return {"class": "uninteresting"}
    elif want == "cut-compile-fail":
        return {"class": "uninteresting"}
    # The reference, with the warnings that reject a broken program.
    ref_o, ref_exe = os.path.join(work, "ref.o"), os.path.join(work, "ref")
    st, _, err = harness.run(harness.REFERENCE + harness.REF_WERROR + ["-c", src, "-o", ref_o], timeout=120)
    if st != 0:
        return {"class": "invalid", "why": "reference does not compile: " + harness.decode(err)}
    st, _, err = harness.run(["gcc", ref_o, rt, "-o", ref_exe], timeout=120)
    if st != 0:
        return {"class": "invalid", "why": "reference does not link: " + harness.decode(err)}
    ref = observe(ref_exe, cfg.timeout)
    if ref["status"] == "timeout" or (isinstance(ref["status"], int) and ref["status"] < 0):
        return {"class": "invalid", "why": f"reference run: status {ref['status']}"}
    res["ref"] = ref
    cut = None
    if cut_compiled:
        cut_exe = os.path.join(work, "cut")
        st, _, err = harness.run(["gcc", cut_o, rt, "-o", cut_exe], timeout=120)
        if st != 0:
            res["cut_link"] = {"status": st, "stderr": harness.decode(err)}
            if want not in (None, "cut-link-fail"):
                return {"class": "uninteresting"}
        else:
            if want == "cut-link-fail":
                return {"class": "uninteresting"}
            cut = observe(cut_exe, cfg.timeout)
            res["cut"] = cut
            if want == "disagree" and same(ref, cut):
                return {"class": "uninteresting"}
    # Sanitizer builds of the program and rt.c: each must run cleanly and
    # observe exactly what the reference observes.
    for name, argv in cfg.sanitizers:
        exe = os.path.join(work, "san-" + name)
        st, _, err = harness.run(argv + ["-w", src, RT_C, "-o", exe], timeout=180)
        if st != 0:
            return {"class": "invalid", "why": f"{name} build fails: " + harness.decode(err)}
        o = observe(exe, cfg.timeout * 4)
        if not same(o, ref):
            return {"class": "invalid", "why": f"{name} run differs from the reference (status "
                    f"{o['status']}): " + harness.decode(o["stderr"], 2000)}
    # The interpreter hook.
    if cfg.interp:
        iv = interp_verdict(cfg.interp, src, work, cfg.timeout)
        res["interp"] = iv
        if iv["status"] == "ub":
            return {"class": "invalid", "why": "interpreter reports undefined behaviour", **res}
    if "cut_compile" in res:
        return {"class": "cut-compile-fail", **res}
    if "cut_link" in res:
        return {"class": "cut-link-fail", **res}
    if not same(ref, cut):
        return {"class": "disagree", **res}
    if cfg.interp:
        iv = res["interp"]
        obs = (cut["status"], cut["stdout"].decode(errors="replace"))
        if iv["status"] == "unique":
            if (iv["exit"], iv["stdout"]) != obs:
                return {"class": "interp-disagree", **res}
        elif iv["status"] == "set":
            if not any((o["exit"], o["stdout"]) == obs for o in iv["outcomes"]):
                return {"class": "interp-disagree", **res}
        else:
            return {"class": "interp-inconclusive", **res}
    return {"class": "agree", **res}


def interp_verdict(interp, src, work, timeout):
    """Run the interpreter hook: `INTERP prog.c rt.c` must print one JSON
    object (docs/TESTING.md, *Interpreter hook*)."""
    st, out, err = harness.run(harness.shlex.split(interp) + [src, RT_C], timeout=timeout * 10, cwd=work)
    try:
        v = json.loads(out.decode())
        if v.get("status") in ("unique", "set", "ub", "unsupported", "out-of-fuel"):
            return v
    except (ValueError, AttributeError):
        pass
    return {"status": "unsupported", "why": f"interpreter status {st}: " + harness.decode(err, 500)}


def jsonable(res):
    out = {}
    for k, v in res.items():
        if isinstance(v, dict):
            v = {kk: (harness.decode(vv) if isinstance(vv, bytes) else vv) for kk, vv in v.items()}
        out[k] = v
    return out


def run_seed(seed, cfg, out_dir, keep):
    src_text = gen_slice1.generate(seed, cfg.features, cfg.size)
    work = os.path.join(cfg.scratch, f"seed-{seed}")
    os.makedirs(work, exist_ok=True)
    src = os.path.join(work, "prog.c")
    with open(src, "w") as f:
        f.write(src_text)
    t0 = time.time()
    try:
        res = classify(src, cfg, work)
    except Exception as e:  # a harness bug is a failure, never a pass
        res = {"class": "invalid", "why": f"harness error: {e!r}"}
    res["seconds"] = round(time.time() - t0, 2)
    case = None
    if res["class"] in FAILURES or res["class"] in INCONCLUSIVE or keep:
        case = os.path.join(out_dir, "cases", f"seed-{seed}")
        os.makedirs(case, exist_ok=True)
        shutil.copy(src, os.path.join(case, "prog.c"))
        meta = {"seed": seed, "generator": "gen_slice1", "generator_version": gen_slice1.GENERATOR_VERSION,
                "config": cfg.to_json(), "result": jsonable(res),
                "prog_sha256": hashlib.sha256(src_text.encode()).hexdigest()}
        with open(os.path.join(case, "meta.json"), "w") as f:
            json.dump(meta, f, indent=1)
    shutil.rmtree(work, ignore_errors=True)
    return seed, res, case


def parse_seeds(spec):
    a, _, b = spec.partition(":")
    a = int(a)
    b = int(b) if b else a + 1
    if b <= a:
        raise ValueError("empty seed range")
    return range(a, b)


def cmd_run(a):
    seeds = parse_seeds(a.seeds)
    feats = gen_slice1.parse_features(a.features)
    out_dir = os.path.abspath(a.out)
    os.makedirs(out_dir, exist_ok=True)
    scratch = tempfile.mkdtemp(prefix="difftest-", dir=os.environ.get("TMPDIR"))
    try:
        if a.sanitize == "off":
            sans = []
        else:
            sans = harness.detect_sanitizers()
            if a.sanitize == "on" and not sans:
                print("difftest: --sanitize on, but no sanitizer build works on this host", file=sys.stderr)
                return 2
        cfg = Config(harness.cut_argv(a.cc), feats, a.size, a.timeout, sans, a.interp, scratch)
        print(f"difftest: compiler under test: {' '.join(cfg.cut)}")
        print(f"difftest: reference: {' '.join(harness.REFERENCE)}; sanitizers: "
              f"{', '.join(n for n, _ in sans) or 'none'}; interpreter: {a.interp or 'none (hook unused)'}")
        print(f"difftest: generator gen_slice1 v{gen_slice1.GENERATOR_VERSION}, size {a.size}, "
              f"features \"{gen_slice1.feature_string(feats)}\", seeds {seeds.start}:{seeds.stop}")
        cfg.rt_obj()
        counts = {}
        failures = []
        t0 = time.time()
        with ThreadPoolExecutor(max_workers=a.jobs) as ex:
            for seed, res, case in ex.map(lambda s: run_seed(s, cfg, out_dir, a.keep), seeds):
                c = res["class"]
                counts[c] = counts.get(c, 0) + 1
                if c in FAILURES or c in INCONCLUSIVE:
                    why = res.get("why", "")
                    print(f"{'FAIL' if c in FAILURES else 'NOTE'} seed {seed}: {c} {why[:300]}".rstrip())
                    if c in FAILURES:
                        failures.append((seed, c, case))
        reduced = []
        if a.reduce and failures:
            for seed, c, case in failures[:a.reduce_max]:
                if c == "invalid":
                    continue
                r = reduce_with(case, a.reducer)
                reduced.append({"seed": seed, "class": c, "reproducer": r})
        n = len(seeds)
        nfail = sum(counts.get(c, 0) for c in FAILURES)
        summary = {
            "harness": "difftest", "generator": "gen_slice1",
            "generator_version": gen_slice1.GENERATOR_VERSION,
            "seeds": [seeds.start, seeds.stop], "programs": n,
            "counts": counts, "failures": nfail,
            "disagreements": counts.get("disagree", 0) + counts.get("interp-disagree", 0),
            "inconclusive": sum(counts.get(c, 0) for c in INCONCLUSIVE),
            "config": cfg.to_json(), "seconds": round(time.time() - t0, 1),
            "failed_seeds": [s for s, _, _ in failures], "reduced": reduced,
        }
        with open(os.path.join(out_dir, "summary.json"), "w") as f:
            json.dump(summary, f, indent=1)
        print(f"difftest: {n} seeds, {summary['disagreements']} disagreements, "
              f"{counts.get('cut-compile-fail', 0)} compile failures, {counts.get('cut-link-fail', 0)} link "
              f"failures, {counts.get('invalid', 0)} invalid programs, {summary['inconclusive']} inconclusive "
              f"({counts.get('agree', 0)} agree) in {summary['seconds']}s")
        return 1 if nfail else 0
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


def make_checker(meta_path, scratch, timeout=None):
    """The interestingness test of a case, in process: a function from a
    path to True iff the file shows the case's failure class."""
    with open(meta_path) as f:
        meta = json.load(f)
    cfg = Config.from_json(meta["config"], scratch)
    if timeout:
        cfg.timeout = timeout
    want = meta["result"]["class"]
    count = [0]

    def check(path, verbose=False):
        count[0] += 1
        work = os.path.join(scratch, f"w{count[0]}")
        try:
            res = classify(os.path.abspath(path), cfg, work, want=want)
        finally:
            shutil.rmtree(work, ignore_errors=True)
        if verbose:
            print(json.dumps(jsonable(res), indent=1)[:4000])
        return res["class"] == want
    return check


def reduce_with(case, tool):
    scratch = tempfile.mkdtemp(prefix="difftest-reduce-", dir=os.environ.get("TMPDIR"))
    try:
        return reducer.reduce_case(case, tool=tool, log=print,
                                   checker=make_checker(os.path.join(case, "meta.json"), scratch))
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


def cmd_check(a):
    """Interestingness test: exit 0 iff FILE shows the case's failure class
    while remaining a valid program."""
    scratch = tempfile.mkdtemp(prefix="difftest-check-", dir=os.environ.get("TMPDIR"))
    try:
        return 0 if make_checker(a.meta, scratch, a.timeout)(a.file, a.verbose) else 1
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


def cmd_reduce(a):
    return 0 if reduce_with(os.path.abspath(a.case), a.reducer) else 1


def cmd_probe(a):
    scratch = tempfile.mkdtemp(prefix="difftest-probe-", dir=os.environ.get("TMPDIR"))
    try:
        st, msg = harness.probe_cut(harness.cut_argv(a.cc), scratch)
    finally:
        shutil.rmtree(scratch, ignore_errors=True)
    print(f"{st}{': ' + msg if msg else ''}")
    return {"ready": 0, "not-yet": 3}.get(st, 1)


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--seeds", required=True, help="A:B, the half-open range [A, B)")
    r.add_argument("--cc", help="compiler under test (default $CC_UNDER_TEST, else lean-cc)")
    r.add_argument("--features", default="", help="changes to the default feature set, e.g. +arrays")
    r.add_argument("--size", default="medium", choices=sorted(gen_slice1.SIZES))
    r.add_argument("--timeout", type=float, default=10.0, help="seconds per program run")
    r.add_argument("--sanitize", default="auto", choices=["auto", "on", "off"])
    r.add_argument("--interp", default=os.environ.get("INTERP_UNDER_TEST"),
                   help="interpreter hook command (default $INTERP_UNDER_TEST)")
    r.add_argument("-j", "--jobs", type=int, default=min(8, os.cpu_count() or 1))
    r.add_argument("--out", default=os.path.join(harness.REPO, "tests", "out", "difftest"))
    r.add_argument("--keep", action="store_true", help="keep every case, not only failures")
    r.add_argument("--reduce", action="store_true", help="minimise each failing case")
    r.add_argument("--reduce-max", type=int, default=3, help="minimise at most this many cases")
    r.add_argument("--reducer", default="auto", choices=["auto", "builtin", "cvise", "creduce"])
    c = sub.add_parser("check")
    c.add_argument("--meta", required=True)
    c.add_argument("--timeout", type=float)
    c.add_argument("-v", "--verbose", action="store_true")
    c.add_argument("file")
    d = sub.add_parser("reduce")
    d.add_argument("--reducer", default="auto", choices=["auto", "builtin", "cvise", "creduce"])
    d.add_argument("case")
    p = sub.add_parser("probe")
    p.add_argument("--cc")
    a = ap.parse_args(argv)
    return {"run": cmd_run, "check": cmd_check, "reduce": cmd_reduce, "probe": cmd_probe}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
