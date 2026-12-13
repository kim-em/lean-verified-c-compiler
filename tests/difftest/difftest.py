# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""Differential testing of the compiler under test against gcc -O0
(PLAN.md, *Testing* item 1), on programs from gen_slice1.py and on
corpora (the frontend corpus, c-testsuite), filtered by the first-slice
check.

For each program: check it is in the first slice (lean-cc -fsyntax-only
when available, else the lexical check_slice1.py); build it with the
reference (gcc -O0) and, when available, with sanitizers (the program is
invalid unless every sanitizer build runs without a sanitizer report and
with a permitted observation); build it with the compiler under test, both
as `-c` linked by gcc and through the compiler's own link (the delivery
path, which carries lean-cc's linked-image check); run them; compare
standard output and exit status. When an interpreter is given (--interp,
the hook for the frontend's reference interpreter), its validated verdict
decides which observations are permitted: see docs/TESTING.md,
*Interpreter hook*.

Subcommands:
  run     --seeds A:B [options]   test a seed range of generated programs
  corpus  [--dir D] [--frontend] [--c-testsuite] [options]
                                  test the in-slice programs of corpora,
                                  each with its own runtime (none)
  slice   --seeds A:B             check every generated program with the
                                  real slice check (exit 2 if unavailable)
  check   --meta CASE/meta.json FILE
                                  exit 0 iff FILE is still "interesting"
                                  (shows the same failure as the case, and
                                  stays a valid in-slice program); the
                                  interestingness test for reducers
  reduce  CASE_DIR                minimise CASE_DIR/prog.c into reduced.c
  probe                           exit 0 if the compiler under test
                                  compiles C, 3 if it is lean-cc before the
                                  frontend, 4 if it is lean-cc with the
                                  frontend and slice check but no code
                                  generation, 1 otherwise
  sanitizers                      print the sanitizer builds that work here

The compiler under test is --cc, else $CC_UNDER_TEST, else lean-cc
(.lake/build/bin/lean-cc). It is invoked as `CC -c prog.c -o prog.o` and,
for the delivery path, as `CC prog.c RUNTIME.o -o prog`.
"""

import argparse
import glob
import hashlib
import json
import os
import shutil
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_slice1  # noqa: E402
import gen_slice1  # noqa: E402
import harness  # noqa: E402
import reduce as reducer  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
RT_C = os.path.join(HERE, "rt.c")

# Outcome classes. FAILURES make the run fail; INCONCLUSIVE are reported;
# PASSES count as passes.
FAILURES = ("disagree", "cut-compile-fail", "cut-link-fail", "cut-deliver-fail", "invalid",
            "out-of-slice", "interp-disagree", "interp-error", "launch-fail")
INCONCLUSIVE = ("interp-inconclusive", "reference-rejects")
PASSES = ("agree", "compile-only")

# Interpreter verdicts (docs/TESTING.md, *Interpreter hook*).
CONCLUSIVE = ("unique", "set")
VERDICTS = CONCLUSIVE + ("ub", "unsupported", "out-of-fuel")


class Config:
    def __init__(self, cut, features, size, timeout, sanitizers, interp, scratch,
                 slice_argv=None, runtime="gen", deliver=True):
        self.cut = cut
        self.features = features
        self.size = size
        self.timeout = timeout
        self.sanitizers = sanitizers
        self.interp = interp
        self.scratch = scratch
        # The real slice check (argv of lean-cc), or None for the lexical one.
        self.slice_argv = slice_argv
        # "gen": the generated programs' environment rt.c; "none": a corpus
        # program, which is complete on its own.
        self.runtime = runtime
        self.deliver = deliver
        self.rt_objs = {}

    def to_json(self):
        return {"cut": self.cut, "features": gen_slice1.feature_string(self.features),
                "size": self.size, "timeout": self.timeout,
                "sanitizers": self.sanitizers, "interp": self.interp,
                "slice_check": self.slice_argv, "runtime": self.runtime,
                "deliver": self.deliver, "reference": harness.REFERENCE}

    @staticmethod
    def from_json(d, scratch):
        return Config(d["cut"], gen_slice1.parse_features(d["features"]), d["size"],
                      d["timeout"], [tuple(s) for s in d["sanitizers"]], d["interp"], scratch,
                      d.get("slice_check"), d.get("runtime", "gen"), d.get("deliver", True))

    def runtime_srcs(self):
        return [RT_C] if self.runtime == "gen" else []

    def runtime_objs(self):
        """rt.c compiled once by gcc -O0 (it is never compiled by the
        compiler under test)."""
        if self.runtime != "gen":
            return []
        o = self.rt_objs.get("rt")
        if o is None:
            o = os.path.join(self.scratch, "rt.o")
            st, _, err = harness.run(harness.REFERENCE + ["-c", RT_C, "-o", o], timeout=120)
            if st != 0:
                raise RuntimeError("cannot compile rt.c: " + harness.decode(err))
            self.rt_objs["rt"] = o
        return [o]

    def lexical_allow(self):
        return ("fnptr",) if "fnptr" in self.features else ()


def observe(exe, timeout, env=None):
    st, out, err = harness.run([exe], timeout=timeout, env=env)
    return {"status": st, "stdout": out, "stderr": err}


def same(a, b):
    return a["status"] == b["status"] and a["stdout"] == b["stdout"]


def runs_normally(o):
    """An observation of a program that ran: an exit status, not a
    timeout, a death by signal or a launch failure."""
    return isinstance(o["status"], int) and o["status"] >= 0


def membership(src, cfg):
    """(in_slice, why) under the real slice check if configured, else the
    lexical one."""
    if cfg.slice_argv:
        ok, diag = harness.slice_check(cfg.slice_argv, src)
        return ok, "" if ok else "slice check (lean-cc -fsyntax-only): " + diag
    with open(src, errors="replace") as f:
        errs = check_slice1.check(f.read(), cfg.lexical_allow())
    return not errs, "; ".join(f"line {ln}: {m}" for ln, m in errs[:5])


def validate_verdict(v):
    """The interpreter's reply, checked field by field; a malformed reply
    is an interpreter error, never a verdict about the program."""
    if not isinstance(v, dict):
        return "the reply is not a JSON object"
    s = v.get("status")
    if s not in VERDICTS:
        return f"unknown status {s!r}"

    def outcome_ok(o):
        return isinstance(o, dict) and isinstance(o.get("exit"), int) and not isinstance(o.get("exit"), bool) \
            and isinstance(o.get("stdout"), str)
    if s == "unique" and not outcome_ok(v):
        return "a unique verdict needs an integer exit and a string stdout"
    if s == "set":
        outs = v.get("outcomes")
        if not isinstance(outs, list) or not outs or not all(outcome_ok(o) for o in outs):
            return "a set verdict needs a non-empty list of outcomes, each with an integer exit and a string stdout"
    return None


def interp_verdict(interp, srcs, work, timeout):
    """Run the interpreter hook: `INTERP prog.c [rt.c]` must exit 0 and
    print one JSON object (docs/TESTING.md, *Interpreter hook*). Returns
    the verdict, or {"status": "error", "why": ...}."""
    st, out, err = harness.run(harness.shlex.split(interp) + srcs, timeout=timeout * 10, cwd=work)
    if st != 0:
        return {"status": "error", "why": f"interpreter exited with status {st}: " + harness.decode(err, 500)}
    try:
        v = json.loads(out.decode())
    except (ValueError, UnicodeDecodeError) as e:
        return {"status": "error", "why": f"interpreter output is not JSON: {e}"}
    bad = validate_verdict(v)
    if bad:
        return {"status": "error", "why": "malformed interpreter reply: " + bad, "reply": harness.decode(out, 500)}
    return v


def permitted_fn(iv, ref):
    """The observations the program may have: those of a conclusive
    interpreter verdict, else (generated programs have a unique observation
    by construction, and the corpora are deterministic) exactly the
    reference's."""
    if iv and iv["status"] == "unique":
        return lambda o: (o["status"], o["stdout"].decode(errors="replace")) == (iv["exit"], iv["stdout"])
    if iv and iv["status"] == "set":
        allowed = {(x["exit"], x["stdout"]) for x in iv["outcomes"]}
        return lambda o: (o["status"], o["stdout"].decode(errors="replace")) in allowed
    return lambda o: same(o, ref)


def classify(src, cfg, work, want=None, expected=None):
    """Build and run src (a path) with the reference, the sanitizers, the
    compiler under test and the interpreter; return a dict with "class"
    and details. If `want` is a class, stop as soon as the result cannot
    be that class (for reducers). `expected` is the expected standard
    output of a corpus program, if its suite records one."""
    os.makedirs(work, exist_ok=True)
    rt_objs = cfg.runtime_objs()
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
    # Slice membership, independently of code generation: a compiler that
    # rejects an out-of-slice program is right, and a reduction must not
    # drift out of the slice.
    ok, why = membership(src, cfg)
    if not ok:
        return {"class": "out-of-slice", "why": why, **res}
    # The reference, with the warnings that reject a broken program.
    ref_o, ref_exe = os.path.join(work, "ref.o"), os.path.join(work, "ref")
    st, _, err = harness.run(harness.REFERENCE + harness.REF_WERROR + ["-c", src, "-o", ref_o], timeout=120)
    if st != 0:
        if cfg.runtime == "none":
            # A corpus file that the frontend accepts but the host gcc
            # rejects (a GNU extension newer than this gcc, say): there is
            # no reference observation, which is reported, not a pass.
            return {"class": "reference-rejects", "why": "reference does not compile: " + harness.decode(err, 600)}
        return {"class": "invalid", "why": "reference does not compile: " + harness.decode(err)}
    st, _, err = harness.run(["gcc", ref_o] + rt_objs + ["-o", ref_exe], timeout=120)
    if st != 0:
        if cfg.runtime == "none" and b"main" in err:
            # A corpus file that is not a whole program: only compiled.
            if "cut_compile" in res:
                return {"class": "cut-compile-fail", **res}
            return {"class": "compile-only", **res}
        return {"class": "invalid", "why": "reference does not link: " + harness.decode(err)}
    ref = observe(ref_exe, cfg.timeout)
    res["ref"] = ref
    if ref["status"] == harness.LAUNCH_ERROR:
        return {"class": "launch-fail", "why": "reference could not be started: " + harness.decode(ref["stderr"]), **res}
    if not runs_normally(ref):
        return {"class": "invalid", "why": f"reference run: status {ref['status']}", **res}
    if expected is not None and ref["stdout"] != expected:
        return {"class": "invalid", "why": "the reference's output differs from the suite's expected output", **res}
    cut = cut_del = None
    if cut_compiled:
        cut_exe = os.path.join(work, "cut")
        st, _, err = harness.run(["gcc", cut_o] + rt_objs + ["-o", cut_exe], timeout=120)
        if st != 0:
            res["cut_link"] = {"status": st, "stderr": harness.decode(err)}
            if want not in (None, "cut-link-fail"):
                return {"class": "uninteresting"}
        else:
            if want == "cut-link-fail":
                return {"class": "uninteresting"}
            cut = observe(cut_exe, cfg.timeout)
            res["cut"] = cut
        # The delivery path: the compiler links the program itself (with
        # the gcc-built runtime object), so its linked-image check runs.
        if cfg.deliver:
            del_exe = os.path.join(work, "cut-delivered")
            st, _, err = harness.run(cfg.cut + [src] + rt_objs + ["-o", del_exe], timeout=max(120, cfg.timeout))
            if st != 0 or not os.path.exists(del_exe):
                res["cut_deliver"] = {"status": st, "stderr": harness.decode(err)}
            else:
                cut_del = observe(del_exe, cfg.timeout)
                res["cut_delivered"] = cut_del
        if want == "cut-deliver-fail" and "cut_deliver" not in res:
            return {"class": "uninteresting"}
    for o in (cut, cut_del):
        if o is not None and o["status"] == harness.LAUNCH_ERROR:
            return {"class": "launch-fail", "why": "compiled program could not be started: "
                    + harness.decode(o["stderr"]), **res}
    # The interpreter hook.
    iv = None
    if cfg.interp:
        iv = interp_verdict(cfg.interp, [src] + cfg.runtime_srcs(), work, cfg.timeout)
        res["interp"] = iv
        if iv["status"] == "error":
            return {"class": "interp-error", "why": iv["why"], **res}
        if iv["status"] == "ub":
            return {"class": "invalid", "why": "interpreter reports undefined behaviour", **res}
    conclusive = iv is not None and iv["status"] in CONCLUSIVE
    permitted = permitted_fn(iv if conclusive else None, ref)
    if want == "disagree" and all(o is None or permitted(o) for o in (cut, cut_del)):
        return {"class": "uninteresting"}
    # Sanitizer builds of the program and its runtime: each must run
    # without any sanitizer report (whatever it printed and however it
    # exited), and with a permitted observation.
    for name, argv in cfg.sanitizers:
        exe = os.path.join(work, "san-" + name)
        st, _, err = harness.run(argv + ["-w", src] + cfg.runtime_srcs() + ["-o", exe], timeout=180)
        if st != 0:
            return {"class": "invalid", "why": f"{name} build fails: " + harness.decode(err)}
        o = observe(exe, cfg.timeout * 4, env=harness.sanitizer_env())
        if o["status"] == harness.LAUNCH_ERROR:
            return {"class": "launch-fail", "why": f"{name} build could not be started: " + harness.decode(o["stderr"])}
        if harness.sanitizer_report(o["status"], o["stderr"]):
            return {"class": "invalid", "why": f"{name} reports an error (status {o['status']}): "
                    + harness.decode(o["stderr"], 2000)}
        if not permitted(o):
            return {"class": "invalid", "why": f"{name} run has an observation that is not permitted (status "
                    f"{o['status']}): " + harness.decode(o["stderr"], 2000)}
    if "cut_compile" in res:
        return {"class": "cut-compile-fail", **res}
    if "cut_link" in res:
        return {"class": "cut-link-fail", **res}
    if "cut_deliver" in res:
        return {"class": "cut-deliver-fail", **res}
    for what, o in (("compiled", cut), ("delivered", cut_del)):
        if o is not None and not permitted(o):
            if conclusive and same(o, ref):
                return {"class": "interp-disagree", "why": f"{what} program and reference agree, outside the "
                        "interpreter's verdict", **res}
            return {"class": "disagree", "why": f"{what} program", **res}
    if conclusive and not permitted(ref):
        return {"class": "interp-disagree", "why": "reference outside the interpreter's verdict", **res}
    if cfg.interp and not conclusive:
        return {"class": "interp-inconclusive", **res}
    return {"class": "agree", "three_way": conclusive, **res}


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


def resolve_slice(a, scratch):
    """The real slice check to use, per --slice auto|on|off: its argv, or
    None for the lexical check. Prints a notice; raises SystemExit(2) when
    --slice on and the check is unavailable or broken."""
    if a.slice == "off":
        print("difftest: slice check: lexical only (--slice off)")
        return None
    argv = harness.slice_argv(a.slice_check)
    st, why = harness.probe_slice(argv, scratch)
    if st == "ready":
        print(f"difftest: slice check: {' '.join(argv)} -fsyntax-only")
        return argv
    if a.slice == "on" or st == "broken" and (a.slice_check or os.environ.get("SLICE_CHECK")):
        print(f"difftest: --slice on, but the slice check is {st}: {why}", file=sys.stderr)
        raise SystemExit(2)
    print(f"difftest: slice check: lexical only (lean-cc -fsyntax-only is {st}: {why[:200]})")
    return None


def resolve_sanitizers(a):
    if a.sanitize == "off":
        return []
    sans = harness.detect_sanitizers()
    if a.sanitize == "on" and not sans:
        print("difftest: --sanitize on, but no sanitizer build works on this host", file=sys.stderr)
        raise SystemExit(2)
    return sans


def tally(results, label):
    """Count the classes of (name, res, case) results, print failures;
    return (counts, failures)."""
    counts, failures = {}, []
    three = 0
    for name, res, case in results:
        c = res["class"]
        counts[c] = counts.get(c, 0) + 1
        three += 1 if res.get("three_way") else 0
        if c in FAILURES or c in INCONCLUSIVE:
            why = res.get("why", "")
            print(f"{'FAIL' if c in FAILURES else 'NOTE'} {label} {name}: {c} {why[:300]}".rstrip())
            if c in FAILURES:
                failures.append((name, c, case))
    return counts, failures, three


def interp_coverage(cfg, counts, three):
    """PLAN.md requires the interpreter's verdict; until it is connected,
    a two-way agreement is not a three-way pass, and the coverage is
    reported as pending."""
    if not cfg.interp:
        return "pending"
    return f"{three} three-way, {counts.get('interp-inconclusive', 0)} inconclusive"


def cmd_run(a):
    seeds = harness.parse_seeds(a.seeds)
    feats = gen_slice1.parse_features(a.features)
    out_dir = os.path.abspath(a.out)
    os.makedirs(out_dir, exist_ok=True)
    scratch = tempfile.mkdtemp(prefix="difftest-", dir=os.environ.get("TMPDIR"))
    try:
        sans = resolve_sanitizers(a)
        sl = resolve_slice(a, scratch)
        cfg = Config(harness.cut_argv(a.cc), feats, a.size, a.timeout, sans, a.interp, scratch,
                     slice_argv=sl, deliver=not a.no_deliver)
        print(f"difftest: compiler under test: {' '.join(cfg.cut)} (-c, and its own link: "
              f"{'on' if cfg.deliver else 'off'})")
        print(f"difftest: reference: {' '.join(harness.REFERENCE)}; sanitizers: "
              f"{', '.join(n for n, _ in sans) or 'none'}; interpreter: {a.interp or 'none (coverage pending)'}")
        print(f"difftest: generator gen_slice1 v{gen_slice1.GENERATOR_VERSION}, size {a.size}, "
              f"features \"{gen_slice1.feature_string(feats)}\", seeds {seeds.start}:{seeds.stop}")
        cfg.runtime_objs()
        t0 = time.time()
        with ThreadPoolExecutor(max_workers=a.jobs) as ex:
            results = list(ex.map(lambda s: run_seed(s, cfg, out_dir, a.keep), seeds))
        counts, failures, three = tally(results, "seed")
        reduced = []
        if a.reduce and failures:
            for seed, c, case in failures[:a.reduce_max]:
                if c in ("invalid", "out-of-slice", "interp-error", "launch-fail"):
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
            "three_way": three, "interp_coverage": interp_coverage(cfg, counts, three),
            "slice_check": "frontend" if sl else "lexical",
            "config": cfg.to_json(), "seconds": round(time.time() - t0, 1),
            "failed_seeds": [s for s, _, _ in failures], "reduced": reduced,
        }
        with open(os.path.join(out_dir, "summary.json"), "w") as f:
            json.dump(summary, f, indent=1)
        print(f"difftest: {n} seeds, {summary['disagreements']} disagreements, "
              f"{counts.get('cut-compile-fail', 0)} compile failures, {counts.get('cut-link-fail', 0)} link "
              f"failures, {counts.get('cut-deliver-fail', 0)} delivery failures, {counts.get('invalid', 0)} invalid "
              f"programs, {counts.get('out-of-slice', 0)} out of slice, {counts.get('interp-error', 0)} interpreter "
              f"errors, {counts.get('launch-fail', 0)} launch failures, {summary['inconclusive']} inconclusive "
              f"({counts.get('agree', 0)} agree; interpreter: {summary['interp_coverage']}) in {summary['seconds']}s")
        return 1 if nfail else 0
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


# ---- corpora ----

FRONTEND_TESTS = os.path.join(harness.REPO, ".lake", "packages", "lean-c-frontend", "tests")
C_TESTSUITE = os.path.join(harness.REPO, ".cache", "bench", "c-testsuite", "unpacked")


def corpus_files(a):
    """(corpus name, path) of every candidate file. Directories named
    `fail` hold the frontend's rejection tests, never programs."""
    out = []
    for d in a.dir or []:
        for p in sorted(glob.glob(os.path.join(d, "**", "*.c"), recursive=True)):
            out.append(("dir", p))
    if a.frontend:
        if not os.path.isdir(FRONTEND_TESTS):
            print(f"difftest: --frontend: {FRONTEND_TESTS} not found (lean-c-frontend is not a dependency "
                  "of this checkout)", file=sys.stderr)
            raise SystemExit(2)
        for p in sorted(glob.glob(os.path.join(FRONTEND_TESTS, "**", "*.c"), recursive=True)):
            if "fail" not in os.path.relpath(p, FRONTEND_TESTS).split(os.sep):
                out.append(("frontend", p))
    if a.c_testsuite:
        ds = glob.glob(os.path.join(C_TESTSUITE, "c-testsuite-*", "tests", "single-exec"))
        if len(ds) != 1:
            print(f"difftest: --c-testsuite: no unique {C_TESTSUITE}/c-testsuite-*/tests/single-exec; "
                  "run bench/fetch.sh c-testsuite (tests/MANIFEST)", file=sys.stderr)
            raise SystemExit(2)
        for p in sorted(glob.glob(os.path.join(ds[0], "*.c"))):
            out.append(("c-testsuite", p))
    return out


def origin(path):
    """A c-testsuite case's recorded origin (its .otags file), if any."""
    for ext in (".otags",):
        if os.path.exists(path + ext):
            with open(path + ext, errors="replace") as f:
                return " ".join(f.read().split())
    return None


def run_corpus_file(item, cfg, out_dir):
    corpus, path = item
    work = tempfile.mkdtemp(prefix="corpus-", dir=cfg.scratch)
    rec = {"corpus": corpus, "path": path}
    with open(path, "rb") as f:
        rec["sha256"] = hashlib.sha256(f.read()).hexdigest()
    o = origin(path)
    if o:
        rec["origin"] = o
    try:
        ok, why = membership(path, cfg)
        if not ok:
            rec["class"] = "not-in-slice"
            return path, rec, None
        expected = None
        if os.path.exists(path + ".expected"):
            with open(path + ".expected", "rb") as f:
                expected = f.read()
        try:
            res = classify(path, cfg, work, expected=expected)
        except Exception as e:
            res = {"class": "invalid", "why": f"harness error: {e!r}"}
        rec.update(jsonable(res))
    finally:
        shutil.rmtree(work, ignore_errors=True)
    case = None
    if rec["class"] in FAILURES:
        # The case records the file's path and checksum, never a copy:
        # third-party corpus files are not redistributed (tests/MANIFEST).
        case = os.path.join(out_dir, "cases", f"{corpus}-{hashlib.sha256(path.encode()).hexdigest()[:12]}")
        os.makedirs(case, exist_ok=True)
        with open(os.path.join(case, "meta.json"), "w") as f:
            json.dump({"config": cfg.to_json(), "result": rec}, f, indent=1)
    return path, rec, case


def cmd_corpus(a):
    out_dir = os.path.abspath(a.out)
    os.makedirs(out_dir, exist_ok=True)
    scratch = tempfile.mkdtemp(prefix="difftest-corpus-", dir=os.environ.get("TMPDIR"))
    try:
        items = corpus_files(a)
        if not items:
            print("difftest: corpus: no candidate files", file=sys.stderr)
            return 2
        sans = resolve_sanitizers(a)
        sl = resolve_slice(a, scratch)
        cfg = Config(harness.cut_argv(a.cc), frozenset(), "medium", a.timeout, sans, a.interp, scratch,
                     slice_argv=sl, runtime="none", deliver=not a.no_deliver)
        print(f"difftest: corpus: {len(items)} candidate files; compiler under test: {' '.join(cfg.cut)}; "
              f"sanitizers: {', '.join(n for n, _ in sans) or 'none'}; interpreter: {a.interp or 'none (coverage pending)'}")
        t0 = time.time()
        with ThreadPoolExecutor(max_workers=a.jobs) as ex:
            results = list(ex.map(lambda it: run_corpus_file(it, cfg, out_dir), items))
        selected = [(p, r, c) for p, r, c in results if r["class"] != "not-in-slice"]
        counts, failures, three = tally([(os.path.relpath(p, harness.REPO), r, c) for p, r, c in selected], "file")
        nfail = sum(counts.get(c, 0) for c in FAILURES)
        by_corpus = {}
        for _, r, _ in results:
            b = by_corpus.setdefault(r["corpus"], {"candidates": 0, "in_slice": 0})
            b["candidates"] += 1
            b["in_slice"] += r["class"] != "not-in-slice"
        summary = {"harness": "difftest-corpus", "corpora": by_corpus, "counts": counts, "failures": nfail,
                   "three_way": three, "interp_coverage": interp_coverage(cfg, counts, three),
                   "slice_check": "frontend" if sl else "lexical", "config": cfg.to_json(),
                   "seconds": round(time.time() - t0, 1),
                   # Every selected file with its origin, as tests/MANIFEST requires.
                   "selected": [{k: r.get(k) for k in ("corpus", "path", "sha256", "origin", "class")}
                                for _, r, _ in selected]}
        with open(os.path.join(out_dir, "summary.json"), "w") as f:
            json.dump(summary, f, indent=1)
        per = ", ".join(f"{k}: {v['in_slice']} of {v['candidates']} in the slice" for k, v in sorted(by_corpus.items()))
        print(f"difftest: corpus: {per}; {len(selected)} tested, {nfail} failing "
              f"({counts.get('agree', 0)} agree, {counts.get('compile-only', 0)} compile-only, "
              f"{counts.get('reference-rejects', 0)} rejected by the reference compiler; "
              f"interpreter: {summary['interp_coverage']}) in {summary['seconds']}s")
        return 1 if nfail else 0
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


def cmd_slice(a):
    """Every generated program of a seed range under the real slice check."""
    seeds = harness.parse_seeds(a.seeds)
    feats = gen_slice1.parse_features(a.features)
    scratch = tempfile.mkdtemp(prefix="difftest-slice-", dir=os.environ.get("TMPDIR"))
    try:
        argv = harness.slice_argv(a.slice_check)
        st, why = harness.probe_slice(argv, scratch)
        if st != "ready":
            print(f"difftest: slice check is {st}: {why}", file=sys.stderr)
            return 2

        def one(seed):
            p = os.path.join(scratch, f"s{seed}.c")
            with open(p, "w") as f:
                f.write(gen_slice1.generate(seed, feats, a.size))
            return seed, harness.slice_check(argv, p)
        with ThreadPoolExecutor(max_workers=a.jobs) as ex:
            res = list(ex.map(one, seeds))
        bad = [(s, d) for s, (ok, d) in res if not ok]
        for s, d in bad[:10]:
            print(f"FAIL seed {s}: out of the slice: {d[:400]}")
        print(f"difftest: slice: {len(seeds)} programs (size {a.size}), {len(bad)} outside the first slice")
        return 1 if bad else 0
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


# ---- reduction ----

def make_checker(meta_path, scratch, timeout=None):
    """The interestingness test of a case, in process: a function from a
    path to True iff the file shows the case's failure class and is still
    in the first slice (checked with the case's slice check)."""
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
    return {"ready": 0, "not-yet": 3, "intake-only": 4}.get(st, 1)


def cmd_sanitizers(a):
    for n, _ in harness.detect_sanitizers():
        print(n)
    return 0


def add_common(r):
    r.add_argument("--cc", help="compiler under test (default $CC_UNDER_TEST, else lean-cc)")
    r.add_argument("--timeout", type=float, default=10.0, help="seconds per program run")
    r.add_argument("--sanitize", default="auto", choices=["auto", "on", "off"])
    r.add_argument("--slice", default="auto", choices=["auto", "on", "off"],
                   help="the real slice check (lean-cc -fsyntax-only): auto uses it when available")
    r.add_argument("--slice-check", help="slice checker command (default $SLICE_CHECK, else lean-cc)")
    r.add_argument("--no-deliver", action="store_true",
                   help="skip the delivery path (the compiler under test linking the program itself)")
    r.add_argument("--interp", default=os.environ.get("INTERP_UNDER_TEST"),
                   help="interpreter hook command (default $INTERP_UNDER_TEST)")
    r.add_argument("-j", "--jobs", type=int, default=min(8, os.cpu_count() or 1))


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--seeds", required=True, help="A:B, the half-open range [A, B)")
    r.add_argument("--features", default="", help="changes to the default feature set, e.g. -arrays")
    r.add_argument("--size", default="medium", choices=sorted(gen_slice1.SIZES))
    add_common(r)
    r.add_argument("--out", default=os.path.join(harness.REPO, "tests", "out", "difftest"))
    r.add_argument("--keep", action="store_true", help="keep every case, not only failures")
    r.add_argument("--reduce", action="store_true", help="minimise each failing case")
    r.add_argument("--reduce-max", type=int, default=3, help="minimise at most this many cases")
    r.add_argument("--reducer", default="auto", choices=["auto", "builtin", "cvise", "creduce"])
    k = sub.add_parser("corpus")
    k.add_argument("--dir", action="append", help="a directory of C files (recursively)")
    k.add_argument("--frontend", action="store_true", help="the lean-c-frontend corpus (its tests/, without fail/)")
    k.add_argument("--c-testsuite", action="store_true", help="c-testsuite single-exec (bench/fetch.sh c-testsuite)")
    add_common(k)
    k.add_argument("--out", default=os.path.join(harness.REPO, "tests", "out", "difftest-corpus"))
    s = sub.add_parser("slice")
    s.add_argument("--seeds", required=True)
    s.add_argument("--features", default="")
    s.add_argument("--size", default="medium", choices=sorted(gen_slice1.SIZES))
    s.add_argument("--slice-check")
    s.add_argument("-j", "--jobs", type=int, default=min(8, os.cpu_count() or 1))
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
    sub.add_parser("sanitizers")
    a = ap.parse_args(argv)
    try:
        return {"run": cmd_run, "corpus": cmd_corpus, "slice": cmd_slice, "check": cmd_check,
                "reduce": cmd_reduce, "probe": cmd_probe, "sanitizers": cmd_sanitizers}[a.cmd](a)
    except ValueError as e:
        print(f"difftest: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
