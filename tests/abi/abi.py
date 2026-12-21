# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""ABI interoperability tests (PLAN.md, *Testing* item 2; docs/TESTING.md,
*ABI interop*), on signatures from gen_abi.py.

For each seed: generate caller.c, callee.c and probe.c; check caller.c and
callee.c are in the first slice (lean-cc -fsyntax-only when available,
else the lexical check); compile them with the compiler under test and
with gcc; link all four combinations (caller by X, callee by Y) with
probe.c (gcc -O2), abi_rt.c and abi_asm.S (gcc); also let the compiler
under test compile both units and link the program itself (the delivery
path, which carries lean-cc's linked-image check); run each. A combination
passes iff it exits 0 and reports no failed check. The gcc side is
compiled with -O0 for even seeds and -O2 for odd ones, so that gcc keeps
values in callee-saved registers across calls into the compiler under
test.

Usage: python3 -I abi.py run --seeds A:B [--cc CC] [-j N] [--out DIR]
       python3 -I abi.py slice --seeds A:B   (the real slice check only)
       python3 -I abi.py one --seed N --caller CC --callee CC [--skip-probes]
         one combination, built by the given compilers (the self-tests
         use it with a fault in one unit only); prints the failed sites
       python3 -I abi.py narrow [--cc CC] [--values]
         the narrow-integer test (tests/abi/narrow/); exit 0 pass,
         1 an observed mismatch, 2 a build failure or no completed run
       python3 -I abi.py varargs [--cc CC] [--link-cc CMD]
         the varargs calls test (tests/abi/varargs/); exit statuses as
         narrow's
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
import check_slice  # noqa: E402
import gen_abi  # noqa: E402
import harness  # noqa: E402

ABI_RT = os.path.join(HERE, "abi_rt.c")
ABI_ASM = os.path.join(HERE, "abi_asm.S")
GCC_FLAGS = (["-O0"], ["-O2"])
COMBOS = (("cut", "cut"), ("cut", "gcc"), ("gcc", "cut"), ("gcc", "gcc"))
DELIVERED = "delivered-by-cut"


def full_env():
    """The environment of a full run: without ABI_SKIP_PROBES, which only
    `one --skip-probes` sets, so an exported variable cannot remove the
    standalone probes from every combination."""
    env = dict(os.environ)
    env.pop("ABI_SKIP_PROBES", None)
    return env


def run_exe(exe, timeout, meta):
    st, out, err = harness.run([exe], timeout=timeout, env=full_env())
    text = out.decode(errors="replace")
    ok = st == 0 and text.rstrip().endswith("abi: 0 failures")
    c = {"status": st, "ok": ok}
    if not ok:
        c["stdout"] = harness.decode(out, 4000)
        c["stderr"] = harness.decode(err, 2000)
        c["failed_sites"] = [f"{s}: {meta['sites'][s]}" for s in
                             (int(x) for x in re.findall(r"site (-?\d+)", text)) if 0 <= s < len(meta["sites"])]
    return c


# Every generated pair passes arguments on the stack (more than six
# parameters, at most 14), which the slice passes since stack parameters
# (Bounds.maxParams, 22, #755): a pair is valid for this harness when it
# is in the slice, and any compile failure fails.


def membership(work, slice_argv):
    """None if caller.c and callee.c are in the slice, else why not."""
    whys = []
    for unit in ("caller.c", "callee.c"):
        p = os.path.join(work, unit)
        if slice_argv:
            v, diag = harness.slice_check(slice_argv, p)
            if v != "in":
                whys.append(f"{unit}: {'slice checker error' if v == 'error' else 'rejected'}: {diag[:600]}")
        else:
            with open(p) as f:
                errs = check_slice.check(f.read())
            if errs:
                whys.append(f"{unit}: " + "; ".join(f"line {ln}: {m}" for ln, m in errs[:3]))
    return "; ".join(whys) or None


def run_seed(seed, cut, scratch, out_dir, timeout, support, slice_argv, deliver):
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
    why = membership(work, slice_argv)
    if why:
        res["invalid"] = "outside the slice: " + why
        failed = True
    for unit in ("caller", "callee"):
        src = os.path.join(work, unit + ".c")
        for who, argv in (("cut", cut), ("gcc", ["gcc"] + gflags)):
            o = os.path.join(work, f"{unit}-{who}.o")
            st, _, err = harness.run(argv + harness.CODE_MODEL_CC + ["-c", src, "-o", o], timeout=300)
            if st != 0 or not os.path.exists(o):
                res.setdefault("compile_failures", {})[f"{unit}-{who}"] = harness.decode(err, 2000)
                failed = True
            else:
                objs[(unit, who)] = o
    probe_o = os.path.join(work, "probe.o")
    st, _, err = harness.run(["gcc", "-O2"] + harness.CODE_MODEL_CC + ["-c", os.path.join(work, "probe.c"), "-o", probe_o],
                             timeout=300)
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
        st, _, err = harness.run(["gcc"] + harness.CODE_MODEL_LD + [objs[("caller", cr)], objs[("callee", ce)], probe_o] + support
                                 + ["-o", exe], timeout=300)
        if st != 0:
            res["combos"][key] = {"status": "link failure", "stderr": harness.decode(err, 2000)}
            failed = True
            continue
        c = run_exe(exe, timeout, meta)
        failed = failed or not c["ok"]
        res["combos"][key] = c
    # The delivery path: the compiler under test compiles both units and
    # links them itself, with the gcc-built probe and support objects.
    if deliver and "invalid" not in res:
        exe = os.path.join(work, DELIVERED)
        st, _, err = harness.run(cut + harness.CODE_MODEL_CC + harness.CODE_MODEL_LD
                                 + [os.path.join(work, "caller.c"), os.path.join(work, "callee.c"), probe_o]
                                 + support + ["-o", exe], timeout=300)
        if st != 0 or not os.path.exists(exe):
            res["combos"][DELIVERED] = {"status": "delivery failure", "stderr": harness.decode(err, 2000)}
            failed = True
        else:
            c = run_exe(exe, timeout, meta)
            failed = failed or not c["ok"]
            res["combos"][DELIVERED] = c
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
        for name in files:
            shutil.copy(os.path.join(work, name), os.path.join(case, name))
        with open(os.path.join(case, "meta.json"), "w") as f:
            json.dump({"result": res, "generator": meta, "cut": cut}, f, indent=1)
    shutil.rmtree(work, ignore_errors=True)
    return res, case


def resolve_slice(a, scratch):
    if a.slice == "off":
        print("abi: slice check: lexical only (--slice off)")
        return None
    argv = harness.slice_argv(a.slice_check)
    st, why = harness.probe_slice(argv, scratch)
    if st == "ready":
        print(f"abi: slice check: {' '.join(argv)} -fsyntax-only")
        return argv
    if a.slice == "on":
        print(f"abi: --slice on, but the slice check is {st}: {why}", file=sys.stderr)
        raise SystemExit(2)
    print(f"abi: slice check: lexical only (lean-cc -fsyntax-only is {st}: {why[:200]})")
    return None


def cmd_run(a):
    seeds = harness.parse_seeds(a.seeds)
    cut = harness.cut_argv(a.cc)
    out_dir = os.path.abspath(a.out)
    os.makedirs(out_dir, exist_ok=True)
    scratch = tempfile.mkdtemp(prefix="abi-", dir=os.environ.get("TMPDIR"))
    try:
        support = []
        for src in (ABI_RT, ABI_ASM):
            o = os.path.join(scratch, os.path.basename(src) + ".o")
            st, _, err = harness.run(["gcc", "-O0"] + harness.CODE_MODEL_CC + ["-c", src, "-o", o], timeout=120)
            if st != 0:
                print("abi: cannot build " + src + ": " + harness.decode(err), file=sys.stderr)
                return 2
            support.append(o)
        sl = resolve_slice(a, scratch)
        deliver = not a.no_deliver
        print(f"abi: compiler under test: {' '.join(cut)} (four combinations"
              f"{', and its own link' if deliver else ''}); gcc side -O0 (even seeds) / -O2 (odd seeds); "
              f"generator gen_abi v{gen_abi.GENERATOR_VERSION}, seeds {seeds.start}:{seeds.stop}")
        t0 = time.time()
        n_ok = n_fail = n_invalid = combos = sites = 0
        failed_seeds = []
        with ThreadPoolExecutor(max_workers=a.jobs) as ex:
            for res, case in ex.map(lambda s: run_seed(s, cut, scratch, out_dir, a.timeout, support, sl, deliver),
                                    seeds):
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
                print(f"FAIL seed {res['seed']}: {why[:600]} (case {case})")
                for k in bad:
                    for s in res["combos"][k].get("failed_sites", [])[:3]:
                        print(f"     {k}: {s}")
        n = len(seeds)
        summary = {"harness": "abi", "generator": "gen_abi", "generator_version": gen_abi.GENERATOR_VERSION,
                   "seeds": [seeds.start, seeds.stop], "cut": cut, "passed": n_ok, "failed": n_fail,
                   "invalid": n_invalid, "combinations_run": combos, "check_sites": sites,
                   "slice_check": "frontend" if sl else "lexical", "delivery_path": deliver,
                   "code_model": harness.CODE_MODEL,
                   "failed_seeds": failed_seeds, "seconds": round(time.time() - t0, 1)}
        with open(os.path.join(out_dir, "summary.json"), "w") as f:
            json.dump(summary, f, indent=1)
        print(f"abi: {n} seeds, {n_fail + n_invalid} failing ({n_invalid} invalid), {combos} combinations "
              f"run, {sites} check sites, in {summary['seconds']}s")
        return 0 if n_fail + n_invalid == 0 else 1
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


def cmd_slice(a):
    seeds = harness.parse_seeds(a.seeds)
    scratch = tempfile.mkdtemp(prefix="abi-slice-", dir=os.environ.get("TMPDIR"))
    try:
        argv = harness.slice_argv(a.slice_check)
        st, why = harness.probe_slice(argv, scratch)
        if st != "ready":
            print(f"abi: slice check is {st}: {why}", file=sys.stderr)
            return 2

        def one(seed):
            work = os.path.join(scratch, f"s{seed}")
            os.makedirs(work)
            files, _ = gen_abi.generate(seed)
            for name, text in files.items():
                with open(os.path.join(work, name), "w") as f:
                    f.write(text)
            return seed, membership(work, argv)
        with ThreadPoolExecutor(max_workers=a.jobs) as ex:
            res = list(ex.map(one, seeds))
        bad = [(s, w) for s, w in res if w]
        for s, w in bad[:10]:
            print(f"FAIL seed {s}: {w[:400]}")
        print(f"abi: slice: {len(seeds)} caller/callee pairs, {len(bad)} outside the slice")
        return 1 if bad else 0
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


def cmd_one(a):
    scratch = tempfile.mkdtemp(prefix="abi-one-", dir=os.environ.get("TMPDIR"))
    try:
        files, meta = gen_abi.generate(a.seed)
        for name, text in files.items():
            with open(os.path.join(scratch, name), "w") as f:
                f.write(text)
        objs = []
        for unit, cc in (("caller", a.caller), ("callee", a.callee)):
            o = os.path.join(scratch, unit + ".o")
            st, _, err = harness.run(harness.shlex.split(cc) + harness.CODE_MODEL_CC + ["-c", os.path.join(scratch, unit + ".c"),
                                     "-o", o], timeout=300)
            if st != 0:
                print(f"abi: {unit}.c does not compile with {cc}: " + harness.decode(err), file=sys.stderr)
                return 2
            objs.append(o)
        exe = os.path.join(scratch, "x")
        st, _, err = harness.run(["gcc", "-O2"] + harness.CODE_MODEL_CC + harness.CODE_MODEL_LD + [os.path.join(scratch, "probe.c"), ABI_RT, ABI_ASM]
                                 + objs + ["-o", exe], timeout=300)
        if st != 0:
            print("abi: link failure: " + harness.decode(err), file=sys.stderr)
            return 2
        env = full_env()
        if a.skip_probes:
            env["ABI_SKIP_PROBES"] = "1"
        st, out, _ = harness.run([exe], timeout=60, env=env)
        text = out.decode(errors="replace")
        for d in sorted({meta["sites"][int(x)] for x in re.findall(r"site (\d+)", text)
                         if int(x) < len(meta["sites"])}):
            print(d)
        # The runtime's other failures (misaligned calls), verbatim.
        for ln in text.splitlines():
            if ln.startswith("FAIL ") and not ln.startswith("FAIL site "):
                print(ln)
        return 0 if st == 0 and text.rstrip().endswith("abi: 0 failures") else 1
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


NARROW = os.path.join(HERE, "narrow")
VARARGS = os.path.join(HERE, "varargs")
S3 = os.path.join(HERE, "s3-22int-double")


def cmd_narrow(a):
    """The narrow-integer ABI test (tests/abi/narrow/): narrow.c compiled by
    the compiler under test (--cc, split as a command line, with the
    harness's non-PIE code model), linked by gcc with probe.c (gcc -O2),
    dirty.S, ext.S and abi_asm.S (-no-pie), and run. Exit 0 if every check
    passes; 1 if the program ran and reported a mismatch (each failing
    site printed); 2 if a part does not build or link, or the program
    did not run to completion (a crash or a timeout), which is never taken
    for a mismatch. With --values, the probes that index a table with an
    argument are skipped (probe.c), so that a callee relying on extended
    arguments shows as a wrong value rather than a crash."""
    cc = harness.cut_argv(a.cc)
    try:
        scratch = tempfile.mkdtemp(prefix="abi-narrow-", dir=os.environ.get("TMPDIR"))
    except OSError as e:
        print(f"abi: narrow: cannot create a scratch directory: {e}", file=sys.stderr)
        return 2
    try:
        objs = []
        parts = [(["gcc", "-O2"], os.path.join(NARROW, "probe.c")), (["gcc"], ABI_ASM),
                 (["gcc"], os.path.join(NARROW, "dirty.S")), (["gcc"], os.path.join(NARROW, "ext.S")),
                 (cc, os.path.join(NARROW, "narrow.c"))]
        for argv, src in parts:
            o = os.path.join(scratch, os.path.basename(src) + ".o")
            st, _, err = harness.run(argv + harness.CODE_MODEL_CC + ["-c", src, "-o", o], timeout=300)
            if st != 0 or not os.path.exists(o):
                print(f"abi: narrow: {os.path.basename(src)} does not compile with {' '.join(argv)}: "
                      + harness.decode(err), file=sys.stderr)
                return 2
            objs.append(o)
        exe = os.path.join(scratch, "narrow")
        st, _, err = harness.run(["gcc"] + harness.CODE_MODEL_LD + objs + ["-o", exe], timeout=300)
        if st != 0:
            print("abi: narrow: link failure: " + harness.decode(err), file=sys.stderr)
            return 2
        st, out, _ = harness.run([exe] + (["values"] if a.values else []), timeout=60)
        text = out.decode(errors="replace")
        sys.stdout.write(text)
        if st == 0 and text.rstrip().endswith("narrow abi ok"):
            return 0
        if st == 1 and "FAIL " in text:
            return 1
        print(f"abi: narrow: the test did not run to completion (status {st})", file=sys.stderr)
        return 2
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


def cmd_varargs(a):
    """The varargs calls ABI test (tests/abi/varargs/): caller.c compiled by
    the compiler under test (--cc, split as a command line, with the
    harness's non-PIE code model), linked by gcc with callee.c (gcc -O0, its
    variadic vmix reading the trailing arguments with va_arg) and al.S
    (-no-pie), and run. Calls 10 to 12 and 14 pass more than six
    arguments, the seventh on the stack, and vclob (call 12) overwrites
    its stack arguments after reading them; the caller then checks that
    it scribbled their 48 bytes and rereads the values it passed, whose
    addresses escaped, to another unit, before the call. Call 16 passes
    six named parameters, so that every trailing one is on the stack.
    Calls 17 to 21 pass floating trailing arguments (#868), call 21 through
    vmixd_al after a named double.
    Calls 9, 12 and 16 are direct, so they have no shim or %al check (call 12 has checks 13
    and 15). Exit 0 if every check passes; 1 if the
    program ran and reported a mismatch (the caller's status names the
    failing call n: n (1 to 12, 14, 16 to 21) a wrong value (for 17 to 21, the
    fold or a double's recorded bits or count); for a call through a
    shim (1 to 8, 10, 11, 14 and 17 to 21), 100 + n a %al above 8 and 200 + n a
    call that missed its shim or entered another; for calls 17 to 21,
    150 + n a %al below their number of floating arguments; 13 a value the caller
    passed to vclob changed; 15 vclob scribbled other than 48 bytes); 2
    if a part does not
    build or link, or the program did not run to completion (a crash, a
    timeout or another status), which is never taken for a mismatch. With
    --link-cc, the objects are linked by that command instead (split as a
    command line, with the harness's non-PIE link flag, as gcc is: lean-cc with -fvcc-require-image-check, so that its
    checked link resolves the GCC objects' own definitions)."""
    cc = harness.cut_argv(a.cc)
    try:
        scratch = tempfile.mkdtemp(prefix="abi-varargs-", dir=os.environ.get("TMPDIR"))
    except OSError as e:
        print(f"abi: varargs: cannot create a scratch directory: {e}", file=sys.stderr)
        return 2
    try:
        objs = []
        for argv, src in [(["gcc", "-O0"], os.path.join(VARARGS, "callee.c")), (["gcc"], os.path.join(VARARGS, "al.S")),
                          (cc, os.path.join(VARARGS, "caller.c"))]:
            o = os.path.join(scratch, os.path.basename(src) + ".o")
            st, _, err = harness.run(argv + harness.CODE_MODEL_CC + ["-c", src, "-o", o], timeout=300)
            if st != 0 or not os.path.exists(o):
                print(f"abi: varargs: {os.path.basename(src)} does not compile with {' '.join(argv)}: "
                      + harness.decode(err), file=sys.stderr)
                return 2
            objs.append(o)
        exe = os.path.join(scratch, "varargs")
        link = (harness.shlex.split(a.link_cc) if a.link_cc else ["gcc"]) + harness.CODE_MODEL_LD
        st, _, err = harness.run(link + objs + ["-o", exe], timeout=300)
        if st != 0:
            print("abi: varargs: link failure: " + harness.decode(err), file=sys.stderr)
            return 2
        st, _, _ = harness.run([exe], timeout=60)
        if st == 0:
            print("varargs abi ok")
            return 0
        if st == 13:
            print("FAIL varargs: check 13 of caller.c: a value the caller passed to vclob changed after vclob "
                  "overwrote its stack arguments")
            return 1
        if st == 15:
            print("FAIL varargs: check 15 of caller.c: vclob did not scribble the 48 bytes of its stack arguments")
            return 1
        if isinstance(st, int) and (1 <= st <= 12 or st in (14, 16, 17, 18, 19, 20, 21)):
            got = {8: "vput_seen, the void vput's record,", 9: "vmix2's value (a named short)",
                   12: "vclob's value", 16: "vmix6's value (six named parameters)",
                   21: "vmixd's value (a named double)"}.get(st, "vmix's value")
            what = ("differs from its fold, or a double it read (by position, or vmixd's named one) has other "
                    "bits or count" if st >= 17 else "differs from its fold")
            print(f"FAIL varargs: call {st} of caller.c: {got} {what}")
            return 1
        if isinstance(st, int) and (101 <= st <= 111 and st != 109 or st == 114 or 117 <= st <= 121):
            print(f"FAIL varargs: call {st - 100} of caller.c: %al above 8 (psABI 3.5.7)")
            return 1
        if isinstance(st, int) and 167 <= st <= 171:
            print(f"FAIL varargs: call {st - 150} of caller.c: %al below its number of floating arguments "
                  "(psABI 3.5.7)")
            return 1
        if isinstance(st, int) and (201 <= st <= 211 and st != 209 or st == 214 or 217 <= st <= 221):
            print(f"FAIL varargs: call {st - 200} of caller.c: did not enter its own shim exactly once, "
                  "or entered another one")
            return 1
        print(f"abi: varargs: the test did not run to completion (status {st})", file=sys.stderr)
        return 2
    finally:
        shutil.rmtree(scratch, ignore_errors=True)

def cmd_s3(a):
    """The 22 INTEGER arguments and a double ABI test
    (tests/abi/s3-22int-double/): caller.c compiled by the compiler under
    test (--cc, split as a command line, with the harness's non-PIE code
    model), linked by gcc with callee.c (gcc -O0), and run. caller.c calls
    g22 (22 INTEGER arguments, sixteen on the stack, and a double in
    %xmm0; check 1) and the variadic v through al.S's v_al (a named
    double and 22 INTEGER trailing arguments, read with va_arg; check 2),
    defines h22, of g22's type, which callee.c's c22 calls (check 3),
    calls its own static s22, of g22's type (check 4), calls g68 (six
    INTEGER and eight SSE arguments; check 5), and defines h68, of g68's
    type, which callee.c's c68 calls (check 6), and calls its own static
    s30 (22 INTEGER and eight SSE arguments; check 8); check 7 is v's
    call's %al (from 1 to 8, psABI 3.5.7). Exit 0 if every check passes;
    1 if the program ran and reported a mismatch (its status, 1 to 8,
    names the check); 2 if a part does not build or link, or the program did not
    run to completion."""
    cc = harness.cut_argv(a.cc)
    try:
        scratch = tempfile.mkdtemp(prefix="abi-s3-", dir=os.environ.get("TMPDIR"))
    except OSError as e:
        print(f"abi: s3: cannot create a scratch directory: {e}", file=sys.stderr)
        return 2
    try:
        objs = []
        for argv, src in [(["gcc", "-O0"], os.path.join(S3, "callee.c")), (["gcc"], os.path.join(S3, "al.S")),
                          (cc, os.path.join(S3, "caller.c"))]:
            o = os.path.join(scratch, os.path.basename(src) + ".o")
            st, _, err = harness.run(argv + harness.CODE_MODEL_CC + ["-c", src, "-o", o], timeout=300)
            if st != 0 or not os.path.exists(o):
                print(f"abi: s3: {os.path.basename(src)} does not compile with {' '.join(argv)}: "
                      + harness.decode(err), file=sys.stderr)
                return 2
            objs.append(o)
        exe = os.path.join(scratch, "s3")
        st, _, err = harness.run(["gcc"] + harness.CODE_MODEL_LD + objs + ["-o", exe], timeout=300)
        if st != 0:
            print("abi: s3: link failure: " + harness.decode(err), file=sys.stderr)
            return 2
        st, _, _ = harness.run([exe], timeout=60)
        if st == 0:
            print("s3 abi ok")
            return 0
        what = {1: "g22's value (22 INTEGER arguments and a double, called)",
                2: "v's value (a named double and 22 INTEGER trailing arguments)",
                3: "h22's value (22 INTEGER arguments and a double, defined, called from GCC code)",
                4: "s22's value (22 INTEGER arguments and a double, a same-unit static function)",
                5: "g68's value (six INTEGER and eight SSE arguments, called)",
                6: "h68's value (six INTEGER and eight SSE arguments, defined, called from GCC code)",
                8: "s30's value (22 INTEGER and eight SSE arguments, a same-unit static function)"}
        if st in what:
            print(f"FAIL s3: check {st} of caller.c: {what[st]} differs from its fold")
            return 1
        if st == 7:
            print("FAIL s3: check 7 of caller.c: v's call's %al is not from 1 to 8 (psABI 3.5.7)")
            return 1
        print(f"abi: s3: the test did not run to completion (status {st})", file=sys.stderr)
        return 2
    finally:
        shutil.rmtree(scratch, ignore_errors=True)

def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--seeds", required=True, help="A:B, the half-open range [A, B)")
    r.add_argument("--cc", help="compiler under test (default $CC_UNDER_TEST, else lean-cc)")
    r.add_argument("--timeout", type=float, default=20.0)
    r.add_argument("--slice", default="auto", choices=["auto", "on", "off"])
    r.add_argument("--slice-check", help="slice checker command (default $SLICE_CHECK, else lean-cc)")
    r.add_argument("--no-deliver", action="store_true", help="skip the delivery path")
    r.add_argument("-j", "--jobs", type=int, default=min(8, os.cpu_count() or 1))
    r.add_argument("--out", default=os.path.join(harness.REPO, "tests", "out", "abi"))
    s = sub.add_parser("slice")
    s.add_argument("--seeds", required=True)
    s.add_argument("--slice-check")
    s.add_argument("-j", "--jobs", type=int, default=min(8, os.cpu_count() or 1))
    o = sub.add_parser("one")
    o.add_argument("--seed", type=int, required=True)
    o.add_argument("--caller", required=True)
    o.add_argument("--callee", required=True)
    o.add_argument("--skip-probes", action="store_true", help="skip abi_probes (abi_run is still probed)")
    v = sub.add_parser("varargs")
    v.add_argument("--cc", help="compiler of caller.c (default $CC_UNDER_TEST, else lean-cc)")
    v.add_argument("--link-cc", help="link command (default gcc -no-pie)")
    s3 = sub.add_parser("s3")
    s3.add_argument("--cc", help="compiler of caller.c (default $CC_UNDER_TEST, else lean-cc)")
    n = sub.add_parser("narrow")
    n.add_argument("--cc", help="compiler of narrow.c (default $CC_UNDER_TEST, else lean-cc)")
    n.add_argument("--values", action="store_true", help="skip the probes that index with an argument")
    a = ap.parse_args(argv)
    try:
        return {"run": cmd_run, "slice": cmd_slice, "one": cmd_one, "narrow": cmd_narrow,
                "varargs": cmd_varargs, "s3": cmd_s3}[a.cmd](a)
    except ValueError as e:
        print(f"abi: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
