# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/generate.py: write the software tracker's static pages
(docs/TRACKER.md).

Reads the results of scripts/tracker/collect.py, any number of
bench/run.py results files (runtimes and code sizes), and the unblocker
table scripts/tracker/unblockers.toml, and writes index.html, one page per
program (p/NAME.html) and the stylesheets into the output directory. The
pages are static HTML: no script, no form, nothing loaded from another
site. Every string that comes from a tool's output or a data file is
HTML-escaped.

Run with python3 -I. Usage:
  generate.py --results FILE --out DIR [--bench FILE...] [--unblockers FILE]
              [--repo-url URL] [--check-witnesses]
With --check-witnesses it exits 3, after writing every page, when an
unblocker that blocks some program is the only blocker of none, or an
only-blocker demo is off target.
"""
import argparse
import hashlib
import html
import importlib.util
import json
import math
import os
import re
import shlex
import shutil
import subprocess
import sys
import urllib.parse

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -I omits it
import tomlsubset  # noqa: E402
import theoremrows  # noqa: E402
import externalrows  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
REPO_URL = "https://github.com/kim-em/lean-verified-c-compiler"
THEOREMS = os.path.join(HERE, "theorems.toml")
REV = re.compile(r"^[0-9a-f]{7,40}$")
LEAN_NAME = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
LEAN_QNAME = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$")
RESULTS_SCHEMA = "lvcc-tracker-results/3"
BENCH_SCHEMA = "lvcc-bench-results/1"
NAME = re.compile(r"^[a-z0-9][a-z0-9-]*$")
URL = re.compile(r"^https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$")
COMPILERS = ["lean-cc", "gcc", "clang"]
RUN_LEVELS = ["-O0", "-O1", "-O2", "-O3"]
MAX_SHOWN_DIAGS = 50
STATIC = ["chota.min.css", "style.css", "tracker.css", "LICENSE-chota.txt", "banner.webp"]
# An identifier in quotes, in a diagnostic: masked when reasons are
# grouped, so that "the function 'f' is a variadic definition without a
# prototype" and "the function 'g' is a variadic definition without a
# prototype" are one reason. Quoted types ('pointer to const char')
# contain spaces and are kept.
# The quoted parts of a diagnostic ('pointer to const char'), paired from
# the left.
QUOTED = re.compile(r"'([^']*)'")
# The quoted types of the intake's messages, by the words its templates put
# before a type (Slice.lean, QualType.show: "has type 'T'", "of type 'T'",
# "from 'T' to 'U'", "a cast of 'T'", "decay of 'T'", "a comparison of 'T'
# values"), not the names they quote ("'x' in 'f'", "function 'f'").
TYPE_QUOTED = re.compile(r"(?:\btype|\bfrom|\bto|\bcast of|\bdecay of|\bcomparison of) '([^']*)'")
QUOTED_IDENT = re.compile(r"'[A-Za-z_$][A-Za-z0-9_$.]*'")
# C17 6.4.1's keywords: a quoted keyword names a type or construct, not an
# identifier, and is kept (`'double'`, `'return'`).
C_KEYWORDS = frozenset("""auto break case char const continue default do double else enum extern float for
goto if inline int long register restrict return short signed sizeof static struct switch typedef union
unsigned void volatile while _Alignas _Alignof _Atomic _Bool _Complex _Generic _Imaginary _Noreturn
_Static_assert _Thread_local""".split())


def esc(x):
    return html.escape("" if x is None else str(x), quote=True)


class DataError(Exception):
    pass


# --- Inputs --------------------------------------------------------------

def load_results(path):
    with open(path, encoding="utf-8") as f:
        r = json.load(f)
    if not isinstance(r, dict) or r.get("schema") != RESULTS_SCHEMA:
        raise DataError(f"{path}: not a {RESULTS_SCHEMA} file")
    seen = set()
    for p in r.get("programs", []):
        n = p.get("name")
        if not isinstance(n, str) or not NAME.fullmatch(n) or n in seen:
            raise DataError(f"{path}: bad or repeated program name {n!r}")
        seen.add(n)
    return r


def load_unblockers(path):
    t = tomlsubset.load(path)
    ubs = {}
    for u in t.get("unblocker", []):
        uid = u.get("id")
        if not isinstance(uid, str) or uid in ubs:
            raise DataError(f"{path}: bad or repeated unblocker id {uid!r}")
        for k in ("prs", "issues", "frontend_issues"):
            v = u.get(k, [])
            if not (isinstance(v, list) and all(isinstance(n, int) and not isinstance(n, bool) and n > 0 for n in v)):
                raise DataError(f"{path}: {uid}: {k} must be a list of positive integers")
        if not isinstance(u.get("order"), int):
            raise DataError(f"{path}: {uid}: order must be an integer")
        if "no_demo" in u and not (isinstance(u["no_demo"], str) and u["no_demo"].strip()):
            raise DataError(f"{path}: {uid}: no_demo must be a reason")
        # (An empty plan is none.)
        if "plan" in u and not (isinstance(u["plan"], str) and re.fullmatch(r"[a-z0-9-]*", u["plan"])):
            raise DataError(f"{path}: {uid}: plan must be a heading slug")
        ubs[uid] = u
    rules = []
    for r in t.get("rule", []):
        if not isinstance(r.get("unblocker"), str) or r["unblocker"] not in ubs:
            raise DataError(f"{path}: rule for {r.get('code')!r}: unknown unblocker {r.get('unblocker')!r}")
        if "also" in r and r["also"] is not True:
            raise DataError(f"{path}: rule for {r.get('code')!r}: also must be true")
        if "alone" in r and (r["alone"] is not True or r.get("also")):
            raise DataError(f"{path}: rule for {r.get('code')!r}: alone must be true, on a rule without also")
        code = r.get("code")
        codes = code if isinstance(code, list) else [code]
        if not codes or not all(isinstance(c, str) and c for c in codes):
            raise DataError(f"{path}: rule for {code!r}: code must be a code or a nonempty list of them")
        if r.get("also") and any(c == "*" or c.endswith(".*") for c in codes):
            raise DataError(f"{path}: rule for {code!r}: an also rule names its codes exactly")
        # A pattern given is a string, compiled even when empty (an empty
        # `quoted` or `type` still requires a quoted part or a type).
        pats = {}
        for k in ("match", "quoted", "type"):
            if k not in r:
                pats[k] = None
                continue
            if not isinstance(r[k], str):
                raise DataError(f"{path}: rule for {code!r}: {k} must be a regular expression (a string)")
            try:
                pats[k] = re.compile(r[k])
            except (re.error, OverflowError, RecursionError) as e:
                raise DataError(f"{path}: rule for {code!r}: bad {k} pattern: {e}") from None
        rules.append(dict(code=code, **pats,
                          unblocker=r["unblocker"], also=r.get("also") is True,
                          alone=r.get("alone") is True))
    if "unclassified" not in ubs:
        raise DataError(f"{path}: no 'unclassified' unblocker")
    return ubs, rules


def rule_codes(r):
    """The codes rule R names: its code, or each of its list."""
    return tuple(r["code"]) if isinstance(r["code"], list) else (r["code"],)


def fits(r, code, message):
    """Whether rule R fits the diagnostic CODE/MESSAGE."""
    if not any(c == "*" or c == code or (c.endswith(".*") and code.startswith(c[:-1])) for c in rule_codes(r)):
        return False
    if r["match"] is not None and not r["match"].search(message):
        return False
    if r.get("type") is not None and not any(r["type"].search(t) for t in TYPE_QUOTED.findall(message)):
        return False
    return r["quoted"] is None or any(r["quoted"].search(q) for q in QUOTED.findall(message))


def first_rule(code, message, rules):
    """The first rule without `also` that fits the diagnostic, or None."""
    if not code:
        return None
    return next((r for r in rules if not r.get("also") and fits(r, code, message)), None)


def classify(code, message, rules):
    """The unblocker id of the diagnostic CODE/MESSAGE: the first rule that
    fits, of those without `also`."""
    r = first_rule(code, message, rules)
    return r["unblocker"] if r else "unclassified"


def classify_all(code, message, rules):
    """The unblocker ids of the diagnostic CODE/MESSAGE: its first match
    (classify), then each other unblocker an `also` rule that fits adds, in
    table order. A first match whose rule is marked `alone` (a refusal
    naming its own cause) takes no others."""
    r0 = first_rule(code, message, rules)
    out = [r0["unblocker"] if r0 else "unclassified"]
    if code and not (r0 and r0.get("alone")):
        for r in rules:
            if r.get("also") and r["unblocker"] not in out and fits(r, code, message):
                out.append(r["unblocker"])
    return out


# An optimisation option, in a plain spelling: -O, -O0 to -O3, -Os, -Oz,
# -Og, -Ofast (the page shows -O0 to -O3 and -Os; -O is -O1).
OPT = re.compile(r"^-O([0-3]|s|z|g|fast)?$")
# A joined option value: a directory, macro, standard, CPU or library
# name, with no character a driver might read specially (no `@`, `,` or
# space, and no leading `-`).
VALUE = r"[A-Za-z0-9_./+=][A-Za-z0-9_./+=-]*"
# The options a benchmark's recorded flags may hold and still get an -O
# label (docs/TRACKER.md, "Optimisation levels"). Fail closed: a file with
# any other argument, a forwarding option (-Wp, -Wa, -Wl, -Xpreprocessor,
# -Xassembler, -Xlinker, -Xclang), a response or option file (@FILE,
# --config), a long spelling (--optimize) or an option this list does not
# know, gets no label, whatever the compiler would make of it. Every
# option here is a single argument, so none takes the next as an operand.
ALLOWED_FLAGS = re.compile(
    r"(?:" + "|".join([
        r"-O([0-3]|s|z|g|fast)?",           # the levels (OPT)
        r"-[IDUL]" + VALUE,                 # include and library directories, macros (joined only)
        r"-l(?!azy_)" + VALUE,              # libraries (not Clang's -lazy_library X, -lazy_framework X)
        r"-std=" + VALUE,                   # the language standard
        r"-W(?!p\b|a\b|l\b)[a-z0-9][a-z0-9_=+-]*", # warnings (-Wall, -Werror=x), no `,` so no forwarding
        r"-W", r"-w", r"-pedantic", r"-pedantic-errors",
        r"-c", r"-g", r"-g[0-3]",
        r"-m(?:arch|tune|cpu)=" + VALUE,    # the target CPU
        r"-static", r"-pie", r"-no-pie", r"-pipe",
        r"--no-default-config",             # Clang: no implicit configuration file (bench_key)
    ]) + r")")  # matched in full (fullmatch: `$` would also match before a final newline)


def flags_allowed(flags):
    """Whether FLAGS is a list of ALLOWED_FLAGS arguments only; `-o FILE`
    is allowed too, with a plain FILE operand (VALUE)."""
    if not isinstance(flags, list):
        return False
    i = 0
    while i < len(flags):
        f = flags[i]
        if f == "-o" and i + 1 < len(flags) and isinstance(flags[i + 1], str) \
                and re.fullmatch(VALUE, flags[i + 1]):
            i += 2
            continue
        if not isinstance(f, str) or not ALLOWED_FLAGS.fullmatch(f):
            return False
        i += 1
    return True


def split_flags(flags):
    """(the last -O option or None, the other arguments) of FLAGS, which
    flags_allowed accepts (so no operand is an -O option)."""
    level, rest = None, []
    for f in flags:
        if isinstance(f, str) and OPT.fullmatch(f):
            level = f
        else:
            rest.append(f)
    return level, rest


SHOWN_LEVELS = {"-O0", "-O1", "-O2", "-O3", "-Os"}


# The Clang driver names that run it in its GCC-compatible mode, as every
# label assumes: `clang`, maybe target-prefixed (`x86_64-linux-gnu-clang`)
# and versioned (`clang-18`). Clang picks its mode from its name, so
# `clang-cl` (CL mode, which ignores -std= and -O3 with a warning),
# `clang++`, `clang-cpp` or `cl` would not compile what the label says.
CLANG_GCC_MODE_NAME = re.compile(r"(?:[A-Za-z0-9_.+]+-)*clang(?:-[0-9]+(?:\.[0-9]+)*)?")


def clang_gcc_mode(b):
    """Whether the Clang run B's driver (its single cc_argv element) has
    a GCC-compatible driver name (CLANG_GCC_MODE_NAME)."""
    argv = b.get("cc_argv")
    exe = argv[0] if isinstance(argv, list) and len(argv) == 1 and isinstance(argv[0], str) else ""
    return CLANG_GCC_MODE_NAME.fullmatch(os.path.basename(exe)) is not None


def clang_config_ruled_out(b, cflags):
    """Whether the Clang run B can have loaded no configuration file its
    command does not name. Clang 16 and later may load one (clang.cfg,
    <triple>-clang.cfg, beside the binary or in its configured
    directories) under any driver name, unless --no-default-config is
    given; Clang 15 and earlier (which reject that option) load one only
    for a target-prefixed driver name (x86_64-linux-gnu-clang), so there
    the plain name `clang` or `clang-N` rules it out. A version that cannot
    be read rules nothing out."""
    m = re.search(r"\bclang version (\d+)\.", str(b.get("cc_version", "")))
    if not m:
        return False
    if int(m.group(1)) >= 16:
        return "--no-default-config" in cflags
    # The driver as run: the single cc_argv element (bench_key has checked
    # there is one), not the `--cc` string, which may be shell-quoted.
    argv = b.get("cc_argv")
    exe = argv[0] if isinstance(argv, list) and len(argv) == 1 and isinstance(argv[0], str) else ""
    return re.fullmatch(r"clang(-[0-9]+)?", os.path.basename(exe)) is not None


def compiler_of(b):
    """The compiler of results file B: from its version banner
    (`cc_version`, the driver's own --version) when that names one, since
    a driver may be run under any name (a Clang called `lean-cc-clang`);
    from the driver's name only when the banner names none."""
    ver = str(b.get("cc_version", ""))
    if ver.startswith("lean-cc"):
        return "lean-cc"
    if re.search(r"\bclang version \d", ver):
        return "clang"
    if ver.startswith("gcc") or "(GCC)" in ver:
        return "gcc"
    cc = os.path.basename(str(b.get("cc", "")))
    hits = [c for c in ("lean-cc", "clang", "gcc") if c in cc]
    return hits[0] if len(hits) == 1 else None


def bench_key(b):
    """(compiler, level) of a bench/run.py results file, or None if the
    compiler is not one the page shows, its command is not a single program
    (cc_argv), its cflags or ldflags hold an argument off the allowlist
    (flags_allowed) or its ldflags an -O, or the optimisation mode is not
    one of its levels (-Og, -Ofast, -Oz). No -O flag is -O0, and -O is -O1,
    as in GCC; the last -O flag wins."""
    argv = b.get("cc_argv")
    if not isinstance(argv, list) or len(argv) != 1:
        return None  # flags given in --cc are not in cflags, so unchecked (compare.py: no verdict)
    cflags, ldflags = b.get("cflags"), b.get("ldflags")
    if not (isinstance(cflags, list) and isinstance(ldflags, list)):
        return None  # the flags used were not recorded: nothing to check them against
    if not (flags_allowed(cflags) and flags_allowed(ldflags)):
        return None  # an option off the allowlist: its effect on the level is not known
    if split_flags(ldflags)[0] is not None:
        return None  # an -O on the link line only, after cflags': not one level
    comp = compiler_of(b)
    if comp is None:
        return None
    if comp == "clang" and not clang_gcc_mode(b):
        return None  # a driver name that selects another mode (clang-cl, clang++)
    if comp == "clang" and not clang_config_ruled_out(b, cflags):
        return None
    ue = b.get("protocol", {}).get("unset_env") if isinstance(b.get("protocol"), dict) else None
    if comp == "clang" and not (isinstance(ue, list) and set(bench_run().UNSET_ENV) <= {v for v in ue if isinstance(v, str)}):
        return None  # CCC_OVERRIDE_OPTIONS, or CL mode's CL and _CL_, may have rewritten the recorded flags
    opt, _ = split_flags(cflags)
    level = {"-O": "-O1"}.get(opt, opt) if opt else "-O0"
    return (comp, level) if level in SHOWN_LEVELS else None


def load_bench(paths):
    """{(compiler, level): {"runtime": [files], "size": [files]}}: the timed
    files and all files (a timed file has sizes too) of each configuration,
    in the order given. A workload is read from the last file that has it,
    so runs of different workloads (bench/run.py --workloads) combine."""
    out = {}
    for path in paths:
        with open(path, encoding="utf-8") as f:
            b = json.load(f)
        try:
            # Text the page cannot be written in (a lone surrogate, from an
            # escape): a defined error, not one when the page is written.
            json.dumps(b, ensure_ascii=False).encode("utf-8")
        except UnicodeEncodeError as e:
            raise DataError(f"{path}: text that is not UTF-8 ({e.reason})")
        if not isinstance(b, dict) or b.get("schema") != BENCH_SCHEMA:
            raise DataError(f"{path}: not a {BENCH_SCHEMA} file")
        key = bench_key(b)
        if key is None:
            continue
        b["_file"] = os.path.basename(path)
        b["_path"] = path
        slot = out.setdefault(key, {"runtime": [], "size": []})
        slot["size"].append(b)
        if not b.get("protocol", {}).get("size_only"):
            slot["runtime"].append(b)
    # Files of one name from different directories are named by the path
    # given, so the pages can tell them apart.
    files = [b for slot in out.values() for b in slot["size"]]
    names = [b["_file"] for b in files]
    for b in files:
        if names.count(b["_file"]) > 1:
            b["_file"] = b["_path"]
    return out


def bench_file(bench, key, kind, workload):
    """The last KIND ("runtime" or "size") file of KEY that attempted
    WORKLOAD: measured it, or recorded it as failed (then there is no
    measurement; an older success does not stand in for it)."""
    for b in reversed(bench.get(key, {}).get(kind, [])):
        if isinstance(b.get("workloads", {}).get(workload), dict) or workload in (b.get("failures") or {}):
            return b
    return None


def measured(b, workload):
    """WORKLOAD's entry in B, or None if B recorded it as failed."""
    w = b.get("workloads", {}).get(workload) if b else None
    return w if isinstance(w, dict) else None


def median(bench, key, workload):
    w = measured(bench_file(bench, key, "runtime", workload), workload)
    v = w and w.get("runtime", {}).get("median")
    return v if isinstance(v, (int, float)) and not isinstance(v, bool) and v > 0 else None


def size(bench, key, workload, metric=("exe", "load_memsz")):
    w = measured(bench_file(bench, key, "size", workload), workload)
    v = w and w.get("size", {}).get(metric[0], {}).get(metric[1])
    return v if isinstance(v, int) and not isinstance(v, bool) and v > 0 else None


# The host fields that must be recorded, and agree, for two runtimes to be
# compared (the protocol's machine identity, docs/BENCHMARKS.md), and for
# two sizes (the C library's start files are part of every executable).
RUNTIME_HOST_KEYS = ("machine_id", "cpu_model", "kernel", "os", "libc_release", "pinned_cpu")
SIZE_HOST_KEYS = ("os", "libc_release")


def other_flags(b):
    """B's compiler and link flags other than its optimisation level, which
    the page varies on purpose, and Clang's --no-default-config, which only
    Clang needs (bench_key)."""
    return ([f for f in split_flags(b.get("cflags", []))[1] if f != "--no-default-config"],
            [f for f in b.get("ldflags", []) if f != "--no-default-config"])


_REPO_INPUTS = None


_BENCH_RUN = None


def bench_run():
    """bench/run.py, as a module (loaded once)."""
    global _BENCH_RUN
    if _BENCH_RUN is None:
        spec = importlib.util.spec_from_file_location("bench_run", os.path.join(REPO, "bench", "run.py"))
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        _BENCH_RUN = mod
    return _BENCH_RUN


def repo_inputs():
    """bench/run.py's REPO_INPUTS: the repository-owned workload inputs
    every results file must fingerprint."""
    global _REPO_INPUTS
    if _REPO_INPUTS is None:
        _REPO_INPUTS = list(bench_run().REPO_INPUTS)
    return _REPO_INPUTS


def workload_suite(workload):
    """WORKLOAD's suite in bench/run.py's table (the recipe's, not a results
    file's label), or None."""
    return next((w["suite"] for w in bench_run().WORKLOADS if w["name"] == workload), None)


def workload_repo_inputs(workload):
    """The repository inputs (REPO_INPUTS) that WORKLOAD's build and run
    read, as far as bench/run.py's table says: its repository sources and
    arguments, the REPO_INPUTS in a repository include directory of it, and
    the headers among them in the directory of one of its repository
    sources (which that source can include as "...") and the REPO_INPUTS
    beside a repository argument. Every REPO_INPUT for a name the table does not have,
    so that an unknown workload is never compared on fewer fingerprints."""
    ws = [w for w in bench_run().WORKLOADS if w["name"] == workload]
    if not ws:
        return repo_inputs()
    return bench_run().compared_inputs(bench_run().target_mode(ws[0]))


# The options that add a directory or file to the preprocessor's search,
# through which a build can read repository files the workload table does
# not name (C17 6.10.2).
INCLUDE_OPTS = re.compile(r"-(?:I|iquote|isystem|idirafter|include|imacros|iprefix|iwithprefix|iwithprefixbefore)")


def pair_repo_inputs(a, b, workload):
    """The repository inputs whose fingerprints results files A and B must
    both record, and agree on, for WORKLOAD: the workload's
    (workload_repo_inputs), or all of them when a file's flags add an
    include directory or file (which may be in the repository)."""
    flags = [f for x in (a, b) for k in ("cflags", "ldflags") for f in (x.get(k) or []) if isinstance(f, str)]
    if any(INCLUDE_OPTS.match(f) for f in flags):
        return repo_inputs()
    return workload_repo_inputs(workload)


def pair_problem(bench, new_key, base_key, workload, timed):
    """Why WORKLOAD's measurement under NEW_KEY cannot be compared with
    BASE_KEY's (None if it can): both files must be of one protocol
    version, with the same inputs, the same flags apart from the -O level,
    the same build of the workload, and the same recorded OS and C library
    release; a runtime also needs target mode, the same arguments, the
    same standard input (and the table's) and the same recorded host."""
    kind = "runtime" if timed else "size"
    a, b = bench_file(bench, new_key, kind, workload), bench_file(bench, base_key, kind, workload)
    if not a and not b:
        return "no results"
    # A recorded failure first: a failed attempt is not a measurement.
    failed = [" ".join(k) for k, x in ((new_key, a), (base_key, b)) if x and measured(x, workload) is None]
    if failed:
        return f"the latest {' and '.join(failed)} {kind} run of the workload failed"
    if not a or not b:
        return f"no {' '.join(new_key if not a else base_key)} {kind} measurement of the workload"
    pa, pb = a.get("protocol", {}), b.get("protocol", {})
    if pa.get("version") is None or pa.get("version") != pb.get("version"):
        return "different protocol versions"
    if any(isinstance(f, str) and (INCLUDE_OPTS.match(f) or re.match(r"-[Ll]|-Wl,", f))
           for x in (a, b) for k in ("cflags", "ldflags") if isinstance(x.get(k), list) for f in x[k]):
        # The files such a flag selects are not recorded, so whether both
        # builds read the same ones cannot be established (C17 6.10.2).
        return "include or library search flags (the files they select are not recorded)"
    ia, ib = pa.get("inputs"), pb.get("inputs")
    if not isinstance(ia, dict) or not isinstance(ib, dict) \
            or not isinstance(ia.get("repo"), dict) or not isinstance(ib.get("repo"), dict):
        return "inputs not recorded"  # the manifest's and the repository inputs' fingerprints
    need = pair_repo_inputs(a, b, workload)
    missing = [k for k in need for x in (ia, ib)
               if not re.fullmatch(r"[0-9a-f]{64}", str(x["repo"].get(k)))]
    if missing:
        return "inputs not recorded (no fingerprint of " + ", ".join(sorted(set(missing))) + ")"
    if not all(re.fullmatch(r"[0-9a-f]{64}", str(x.get("manifest_sha256"))) for x in (ia, ib)):
        return "inputs not recorded (no fingerprint of tests/MANIFEST)"
    if ia.get("manifest_sha256") != ib.get("manifest_sha256"):
        return "different inputs (re-measure the baselines with the same tests/MANIFEST)"
    # Both presence and equality only for the repository inputs the
    # workload reads: a fingerprint of an input it does not read neither
    # stops nor allows the comparison.
    if set(ia) != set(ib) or any(ia[k] != ib[k] for k in ia if k not in ("manifest_sha256", "repo")):
        return "different inputs"
    diff = sorted(k for k in need if ia["repo"][k] != ib["repo"][k])
    if diff:
        return "different repository inputs (re-measure with the same " + ", ".join(diff) + ")"
    if any(not isinstance(x.get(k), list) for x in (a, b) for k in ("cflags", "ldflags")):
        return "flags not recorded"
    if other_flags(a) != other_flags(b):
        return "different flags"
    if timed and (pa.get("mode") != "target" or pb.get("mode") != "target"):
        return "not both target mode"
    ha, hb = a.get("host", {}), b.get("host", {})
    keys = RUNTIME_HOST_KEYS if timed else SIZE_HOST_KEYS
    if any(ha.get(k) is None or hb.get(k) is None for k in keys):
        return "host not fully recorded"
    if any(ha.get(k) != hb.get(k) for k in keys):
        return "different hosts"
    wa, wb = measured(a, workload), measured(b, workload)
    if wa.get("build_id") is None or wa.get("build_id") != wb.get("build_id"):
        return "different builds or arguments"
    if timed and (not isinstance(wa.get("args"), list) or wa.get("args") != wb.get("args")):
        return "different builds or arguments"
    # The standard input (bench/run.py's workload `stdin`: a repository
    # file, fingerprinted with the workload's inputs, and its repeat count):
    # a runtime needs the same on both sides, and the one the current table
    # gives, when it gives one (a file from before the field has none).
    if timed and (wa.get("stdin") != wb.get("stdin") or wa.get("stdin") != recipe_stdin(workload)):
        return "different standard input"
    if timed and workload_suite(workload) == "Lua" and not all(
            isinstance(x.get("protocol", {}).get("unset_env"), list)
            and set(bench_run().RUN_UNSET_ENV) <= {v for v in x["protocol"]["unset_env"] if isinstance(v, str)}
            for x in (a, b)):
        return "Lua's startup code (LUA_INIT) not recorded as removed"
    return None


# The index's benchmark columns: lean-cc -O1's runtime against gcc -O1
# and clang -O1 only, so that the programs table fits the content column
# (settled ruling 12); every comparison of offered_pairs is on the
# program pages.
INDEX_PAIRS = [(("gcc", "-O1"), True), (("clang", "-O1"), True)]


def offered_pairs():
    """The (baseline, timed) comparisons the program pages show: runtimes
    against -O0 to -O3, sizes against gcc -O1 and -Os. A timed -Os
    baseline's median is shown but not compared (docs/TRACKER.md)."""
    return ([((comp, lv), True) for comp in ("gcc", "clang") for lv in RUN_LEVELS]
            + [(("gcc", lv), False) for lv in ("-O1", "-Os")])


def bench_ratio(bench, new_key, base_key, workload, timed):
    if not workload or pair_problem(bench, new_key, base_key, workload, timed):
        return None
    f = median if timed else size
    return ratio(f(bench, new_key, workload), f(bench, base_key, workload))


def provenance(b):
    p, h = b.get("protocol", {}), b.get("host", {})
    return (f"protocol {p.get('version')}, {p.get('mode')} mode"
            + (", sizes only" if p.get("size_only") else "")
            + f", {h.get('cpu_model')}, {h.get('os')}, {b.get('date')}")


# compare.py's NOISY_SPREAD: a workload whose relative spread exceeds it
# in a results file is noisy, and that file is not protocol-grade for it
# (docs/BENCHMARKS.md, Variance).
NOISY_SPREAD = 0.05
# The anchor of the program page's list of the results files it reads.
PROGRAM_FILES_ID = "results-files"


def ratio_grade(bench, new_key, base_key, workload, timed):
    """Why the ratio of WORKLOAD's measurements under NEW_KEY and BASE_KEY
    is not protocol-grade: a file that does not record GCC's search-path
    variables removed (bench/run.py SEARCH_UNSET_ENV: they change the
    headers and libraries a build reads); and, for a runtime, a file whose
    host was not quiet (grade_problem) or with a noisy runtime of any
    workload (a protocol-grade result has none: docs/BENCHMARKS.md,
    Variance; a size does not depend on the host's load); [] if none."""
    out = []
    for k in (new_key, base_key):
        f = bench_file(bench, k, "runtime" if timed else "size", workload)
        if f is None:
            continue
        # A size does not depend on the host's load, but one measured on a
        # host recorded as not the pinned machine is not protocol-grade.
        g = grade_problem(f) if timed else host_note_problem(f)
        if g:
            out.append(f"{' '.join(k)}: {g}")
        ue = (f.get("protocol") or {}).get("unset_env") if isinstance(f.get("protocol"), dict) else None
        if not (isinstance(ue, list) and set(bench_run().SEARCH_UNSET_ENV) <= {v for v in ue if isinstance(v, str)}):
            # (a file of an older bench/run.py: its builds may have read
            # headers or libraries through CPATH and the like)
            out.append(f"{' '.join(k)}: compiler search-path environment not recorded as removed")
        if not timed:
            continue
        for wn in sorted(f.get("workloads") or {}, key=lambda n: (n != workload, n)):
            m = measured(f, wn)
            if m is None:
                continue
            rt = m.get("runtime")
            sp = as_float(rt.get("rel_spread")) if isinstance(rt, dict) else None
            if sp is None or sp < 0:
                # ((max - min) / median is never negative: a negative one
                # is no evidence of a quiet run.)
                out.append(f"{' '.join(k)}: no spread recorded for {wn}" if sp is None
                           else f"{' '.join(k)}: an invalid spread recorded for {wn} ({sp:g})")
            elif sp > NOISY_SPREAD:
                out.append(f"{' '.join(k)}: noisy {'' if wn == workload else wn + ' '}"
                           f"(spread {sp:.1%}, limit {NOISY_SPREAD:.0%})")
    return out


def grade_mark(reasons, anchor):
    """The † after a ratio that is not protocol-grade (REASONS, its title),
    linking ANCHOR, the list of the files read; "" for none."""
    if not reasons:
        return ""
    return f'<sup title="not protocol-grade: {esc("; ".join(reasons))}"><a href="#{anchor}">†</a></sup>'


def as_float(x):
    """X as a finite float, if it is a number one holds (not a bool, NaN, an
    infinity, or an integer too large: no overflow); else None."""
    if isinstance(x, bool) or not isinstance(x, (int, float)):
        return None
    try:
        v = float(x)
    except OverflowError:
        return None
    return v if math.isfinite(v) else None


def host_note_problem(b):
    """Why results file B's host is not the pinned machine by its own
    record (host.note, bench/run-all.sh's --host-note), or None."""
    h = b.get("host")
    note = h.get("note") if isinstance(h, dict) else None
    if note is None:
        return None
    return f"measured on {note}" if isinstance(note, str) else "a host note that is not text"


def grade_problem(b):
    """Why results file B is not protocol-grade as to its host: a host it
    records as not the pinned machine (host_note_problem), and its
    recorded load averages (bench/run.py idle_problem); or None."""
    h = b.get("host")
    why = bench_run().idle_problem(h) if isinstance(h, dict) else "host not recorded"
    on = host_note_problem(b)
    if on:
        why = f"{on}; {why}" if why else on
    return why


def origin_html(b, repo):
    """Where results file B comes from (bench/run.py's `source`: the
    measured checkout's commit and the workflow run, docs/TRACKER.md,
    *Benchmark results*), when, and whether its host was quiet."""
    src = b.get("source") if isinstance(b.get("source"), dict) else {}
    c, run = src.get("commit"), src.get("run")
    at = (a_href(f"{repo}/commit/{c}", f"<code>{esc(c[:12])}</code>") if isinstance(c, str) and SHA.fullmatch(c)
          else "a commit not recorded")
    if src.get("clean") is False:
        at += " (with local changes)"
    where = (", " + a_href(run, "its workflow run") if isinstance(run, str)
             and re.fullmatch(r"https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+/actions/runs/[0-9]+", run)
             else "")
    g = grade_problem(b)
    return (f"measured {esc(b.get('date'))} at {at}{where}; "
            + ("its host quiet (protocol-grade as to the idle rule)" if g is None
               else f"<strong>not protocol-grade</strong>: {esc(g)}"))


# --- Analysis ------------------------------------------------------------

def norm(message):
    """MESSAGE with its quoted identifiers masked, so that one reason about
    different names is one row; quoted keywords are kept."""
    return QUOTED_IDENT.sub(lambda m: m.group(0) if m.group(0)[1:-1] in C_KEYWORDS else "'…'", message)


def program_status(p):
    if p.get("missing"):
        return "missing"
    r = p.get("results", {}).get("lean-cc", {}).get("-O1")
    return r.get("status", "error") if r else "missing"


def reasons(p, rules):
    """{unblocker: {(code, normalised message): [diagnostics]}} of P. A
    diagnostic counts under each unblocker it needs (classify_all)."""
    out = {}
    for d in p.get("diagnostics", []):
        us = classify_all(d.get("code"), d.get("message", ""), rules)
        for u in us:
            out.setdefault(u, {}).setdefault((d.get("code"), norm(d.get("message", ""))), []).append(d)
    if program_status(p) != "refused":
        # An error or a failed link is not a refusal: its messages are shown
        # on its page, and it adds nothing to the refusal tables.
        return {}
    # A refusal with no diagnostic code, the program's or one unit's (the
    # others' codes do not explain it), is unclassified: otherwise a known
    # unblocker would be credited as the only blocker of a program that
    # has another, unknown, reason too. collect.py records, for each of
    # lean-cc's units, whether one of its own reasons has a code (`coded`).
    units = p.get("results", {}).get("lean-cc", {}).get("-O1", {}).get("units", {})
    uncoded_unit = any(isinstance(r, dict) and r.get("refused") and r.get("coded") is False
                       for r in units.values())
    if not out or uncoded_unit:
        # Added to the unclassified reasons already there, not in place
        # of them.
        out.setdefault("unclassified", {}).setdefault((None, "refused without a diagnostic code"), [])
    return out


def truncated(p):
    """Whether P's diagnostics were capped (collect.py, MAX_DIAGS): a
    dropped one could be the only reason of another unblocker."""
    total = p.get("diagnostics_total")
    kept = sum(d.get("repeats", 1) for d in p.get("diagnostics", []))
    return isinstance(total, int) and not isinstance(total, bool) and total > kept


def analyse(results, ubs, rules):
    progs = results.get("programs", [])
    per_prog = {p["name"]: reasons(p, rules) for p in progs}
    capped = {p["name"] for p in progs if truncated(p)}
    ustats = {u: dict(programs=set(), only=set(), diags=0, codes=set()) for u in ubs}
    rstats = {}
    for name, rs in per_prog.items():
        for u, groups in rs.items():
            s = ustats[u]
            s["programs"].add(name)
            # A program whose diagnostics were capped witnesses nothing:
            # the reasons not kept may belong to other unblockers.
            if len(rs) == 1 and name not in capped:
                s["only"].add(name)
            for (code, msg), ds in groups.items():
                n = sum(d.get("repeats", 1) for d in ds)
                s["diags"] += n
                if code:
                    s["codes"].add(code)
                # Keyed by the unblocker too: two messages that mask to the
                # same reason can belong to different unblockers (a
                # `match` rule on the identifier, as math-builtins has).
                r = rstats.setdefault((u, code, msg), dict(unblocker=u, programs=set(), count=0))
                r["programs"].add(name)
                r["count"] += n
    return per_prog, ustats, rstats


def unwitnessed(ustats):
    """The unblockers that block some program but are the only blocker of
    none: no collected program has one as its only observed blocker.
    Those that block no program are not listed, so not flagged (ruling 7,
    read narrowly)."""
    return sorted(u for u, s in ustats.items() if s["programs"] and not s["only"])


# The verdicts collect.py gives a compile (its compile result's "status").
COMPILE_STATUSES = ("ok", "refused", "error", "link-failed")


def check_witness_rows(results, ubs):
    """A DataError unless every demo row (a row with `witness`) names an
    unblocker that can be witnessed (not unclassified, no no_demo), its results and their lean-cc entry
    are objects where present and, if its lean-cc -O1 key is present, it
    has a record with one of the collector's verdicts (collect.py). That
    holds beside missing inputs too: they take precedence in the verdict
    (the index's and the program page's headline), but the page's compile
    table still shows the record. Run before the rows are analysed and
    before any page is written."""
    for p in results.get("programs", []):
        if "witness" not in p:
            continue
        w = p["witness"]
        # `unclassified` is not an unblocker a demo can be written for
        # (docs/TRACKER.md), so it is no demo's witness.
        if not isinstance(w, str) or w not in ubs or w == "unclassified" or "no_demo" in ubs[w]:
            raise DataError(f"{p['name']}: witness {w!r} is not an unblocker id that can be witnessed")
        res = p.get("results", {})
        lean = res.get("lean-cc", {}) if isinstance(res, dict) else None
        if not isinstance(lean, dict):
            raise DataError(f"{p['name']}: its results, or their lean-cc entry, are not an object")
        if "-O1" in lean:
            r1 = lean["-O1"]
            if not isinstance(r1, dict) or r1.get("status") not in COMPILE_STATUSES:
                raise DataError(f"{p['name']}: lean-cc -O1 record "
                                f"{(r1.get('status') if isinstance(r1, dict) else r1)!r} has none of the "
                                "verdicts " + ", ".join(COMPILE_STATUSES))


def off_target(results, per_prog, ubs):
    """The only-blocker demos (a row with `witness`, programs.toml) in
    RESULTS that do not show it (a row left out of the collection is not
    checked): [(name, witness, what is observed)]. A demo row that is
    malformed (check_witness_rows) is a DataError instead. As everywhere
    on the index, the verdict is lean-cc -O1's (program_status). A demo is on
    target when lean-cc -O1 compiles it, whatever its diagnostics. A
    refused one is on target when it is refused for its witness alone with
    no diagnostics dropped (`truncated`), and off target otherwise; one
    neither refused nor compiled (an error, a failed link, missing inputs,
    no lean-cc -O1 result collected) is off target."""
    check_witness_rows(results, ubs)
    check_build_rows(results)
    out = []
    for p in results.get("programs", []):
        if "witness" not in p:
            continue
        w = p["witness"]
        st, rs = program_status(p), set(per_prog.get(p["name"], {}))
        if st == "ok" or (st == "refused" and rs == {w} and not truncated(p)):
            continue
        if st == "refused":
            # The id last, so that equal orders still give one order.
            got = (sorted(rs, key=lambda u: (ub_order(ubs, u), u))
                   + (["capped diagnostics"] if truncated(p) else []))
        elif st == "missing":
            # program_status's "missing" is either: inputs not found, or no
            # lean-cc -O1 result in the results file (collect.py always
            # collects -O1, so only a partial or hand-made file lacks it).
            got = ["inputs missing" if p.get("missing") else "lean-cc -O1 not collected"]
        else:
            got = [st]
        out.append((p["name"], w, got))
    return out


def only_cell(only):
    """The only-blocker cell: how many, and which (linked), or the flag."""
    if not only:
        return '<span class="tag bg-warning">none</span>'
    return (f"{len(only)}: " + ", ".join(f'<a href="p/{esc(n)}.html">{esc(n)}</a>' for n in sorted(only)))


def ub_order(ubs, u):
    return (ubs[u]["order"], ubs[u]["title"])


# --- HTML ----------------------------------------------------------------

def page(title, body, root, results, repo):
    rev = results.get("commit")
    foot = [f"Generated from results of {esc(results.get('date'))}"]
    if isinstance(rev, str) and re.match(r"^[0-9a-f]{7,40}$", rev):
        foot.append(f'<a href="{esc(repo)}/commit/{esc(rev)}">revision {esc(rev[:9])}</a>')
    foot.append(f'<a href="{esc(repo)}">source</a>')
    # The banner heads the index only: on a program page it would push the
    # tables below the fold.
    banner = ('<img class="banner" src="static/banner.webp" width="1200" height="400" '
              'alt="Software tracker banner">\n' if root == "" else "")
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'self'; img-src 'self'; base-uri 'none'; form-action 'none'">
<meta name="referrer" content="no-referrer">
<title>{esc(title)}</title>
<link rel="stylesheet" href="{root}static/chota.min.css">
<link rel="stylesheet" href="{root}static/style.css">
<link rel="stylesheet" href="{root}static/tracker.css">
</head>
<body>
<div class="container">
{banner}<header class="is-center"><h1>{esc(title)}</h1></header>
<main>
{body}
</main>
<footer class="text-center text-grey">
<p class="small">{" · ".join(foot)}</p>
<p class="small credit">Look adapted from the <a href="https://arena.lean-lang.org/">Lean Kernel Arena</a>
(<a href="https://github.com/leanprover/lean-kernel-arena">source</a>,
<a href="{root}static/LICENSE-Apache-2.0.txt">Apache-2.0</a>);
<a href="https://github.com/jenil/chota">chota.css</a> (<a href="{root}static/LICENSE-chota.txt">MIT</a>).</p>
</footer>
</div>
</body>
</html>
"""


def link_pr(repo, n):
    return f'<a href="{esc(repo)}/pull/{int(n)}">#{int(n)}</a>'


def link_issue(repo, n):
    return f'<a href="{esc(repo)}/issues/{int(n)}">#{int(n)}</a>'


# lean-c-frontend's repository, for the issues of its own refusals.
FRONTEND_URL = "https://github.com/kim-em/lean-c-frontend"


def ub_links(repo, u):
    parts = []
    if u.get("plan"):
        label = "PLAN.md" + (f", milestone {u['milestone']}" if u.get("milestone") else "")
        parts.append(f'<a href="{esc(repo)}/blob/main/PLAN.md#{esc(u["plan"])}">{esc(label)}</a>')
    if u.get("prs"):
        parts.append("PRs " + ", ".join(link_pr(repo, n) for n in u["prs"]))
    if u.get("issues"):
        parts.append("issues " + ", ".join(link_issue(repo, n) for n in u["issues"]))
    if u.get("frontend_issues"):
        parts.append("lean-c-frontend " + ", ".join(link_issue(FRONTEND_URL, n) for n in u["frontend_issues"]))
    return " · ".join(parts) or "—"


def location(d):
    """FILE:LINE:COL of a diagnostic, as far as it is recorded (the driver
    names only the file of some refusals); empty without a file."""
    if d.get("file") is None:
        return ""
    parts = [str(d["file"])]
    for k in ("line", "col"):
        if d.get(k) is None:
            break
        parts.append(str(d[k]))
    return ":".join(parts)


def fmt_s(x):
    if x is None:
        return "—"
    if 0 < x < 0.01:
        return f"{x * 1000:.2f} ms"  # 0.40 ms, not 0 ms
    return f"{x * 1000:.0f} ms" if x < 1 else f"{x:.2f} s"


def ratio_link(x, name, anchor):
    """A runtime ratio, linked to what its program page says was measured."""
    return fmt_ratio(x) if x is None else f'<a href="p/{esc(name)}.html#{esc(anchor)}">{fmt_ratio(x)}</a>'


def fmt_ratio(x):
    return "—" if x is None else f"{x:.2f}×"


def ratio(a, b):
    return a / b if a is not None and b else None


def status_cell(st, num=False):
    """A status cell; NUM in a numeric column, whose heading and cells are
    right-aligned."""
    label = {"ok": "compiles", "refused": "refused", "error": "error",
             "link-failed": "link failed", "missing": "not collected"}.get(st, st)
    cls = {"ok": "bg-success", "refused": "bg-error", "missing": "", "error": "bg-warning",
           "link-failed": "bg-warning"}.get(st, "bg-warning")
    return f'<td class="{"num " if num else ""}{cls}">{esc(label)}</td>'


def htime(p, comp, level):
    """The median seconds of the timed runs on the collection host."""
    r = p.get("results", {}).get(comp, {}).get(level)
    rt = r.get("runtime") if r else None
    return rt.get("median") if isinstance(rt, dict) else None


HOST_NOTE = "collection host (GitHub runner or local), not the benchmark protocol"


def ctime(p, comp, level):
    r = p.get("results", {}).get(comp, {}).get(level)
    return r.get("compile_seconds") if r and r.get("status") == "ok" else None


def shown_workloads(p):
    """The workloads whose results a row shows: its own build's (`bench`),
    or else the bench-sized builds of its source (`bench_sized`,
    load_bench_sized), whose ratios are labelled with what sizes them
    (defines, arguments, standard input)."""
    return list(p.get("bench") or p.get("bench_sized") or [])


def bench_workload(p):
    b = shown_workloads(p)
    return b[0] if b else None


# The keys a row with bench_sized may have (theorem-ast.py's REPO_KEYS):
# its build is then its one repository source alone, compiled with no
# other argument, so a bench-sized workload of that source differs from it
# only in what sizes it. Any other key (defines, include directories, a
# driver, a generation step, libraries) is refused unless it is an empty
# list.
SIZED_ROW_KEYS = {"name", "title", "kind", "record", "root", "srcs", "link", "run", "witness",
                  "args", "stdin", "unset_env", "inputs", "bench_sized"}


def load_bench_sized(path=None):
    """{program: [workload]} of programs.toml's `bench_sized` (docs/TRACKER.md):
    the bench/run.py workloads that are a bench-sized build of the row's
    own source (its one repository source, with defines, arguments or input
    the row's run does not have). The row's build, output and theorem stay
    its own. A DataError: a name bench/run.py's table does not have, named
    twice or by two rows; a workload of another source, or one that the
    row's own build and run already are; a row that also has the key
    `bench`, or whose build is not its one source alone (SIZED_ROW_KEYS)."""
    path = path or os.path.join(HERE, "programs.toml")
    with open(path, encoding="utf-8") as f:
        rows = tomlsubset.loads(f.read()).get("program", [])
    table = {w["name"]: w for w in bench_run().WORKLOADS}
    out, owner = {}, {}
    for q in rows:
        if not isinstance(q, dict) or "bench_sized" not in q:
            continue
        name, ws = q.get("name"), q["bench_sized"]
        if not (isinstance(ws, list) and ws and all(isinstance(x, str) for x in ws)):
            raise DataError(f"{path}: {name}: bench_sized is not a list of workload names")
        if len(set(ws)) != len(ws):
            raise DataError(f"{path}: {name}: bench_sized names a workload twice")
        if "bench" in q:
            raise DataError(f"{path}: {name}: has both bench and bench_sized")
        if not (isinstance(q.get("root", ""), str) and isinstance(q.get("srcs", []), list)
                and all(isinstance(x, str) for x in q.get("srcs", []))
                and isinstance(q.get("args", []), list) and all(isinstance(x, str) for x in q.get("args", []))
                and isinstance(q.get("stdin", ""), str)):
            raise DataError(f"{path}: {name}: root, srcs, args or stdin is not of its type (a string, or a list "
                            "of strings)")
        extra = sorted(k for k in q if k not in SIZED_ROW_KEYS and q[k] != [])
        if extra:
            raise DataError(f"{path}: {name}: its build is not its one source alone ({', '.join(extra)}), "
                            "so no workload is a bench-sized build of it")
        missing = [x for x in ws if x not in table]
        if missing:
            raise DataError(f"{path}: {name}: bench_sized names {', '.join(missing)}, not a bench/run.py workload")
        srcs = q.get("srcs") if isinstance(q.get("srcs"), list) else []
        own = ([("repo", os.path.normpath(os.path.join(q.get("root", ""), x))) for x in srcs]
               if q.get("record") == "repo" and len(srcs) == 1 else None)
        for x in ws:
            w = table[x]
            if not own or [(root, os.path.normpath(rel)) for root, rel in w["srcs"]] != own:
                raise DataError(f"{path}: {name}: bench_sized workload {x} is not a build of the row's own "
                                "repository source")
            # Sized by what sized_label names, on the workload's side:
            # defines, arguments other than the row's, or a standard input
            # other than the row's (another file, or repeated).
            st = w.get("stdin")
            sized = (w.get("defs")
                     or (st and (st["repeat"] != 1 or st["file"][1] != q.get("stdin")))
                     or bench_run().recorded_args(w) != list(q.get("args", [])))
            if not sized or w.get("incs") or w.get("libs"):
                raise DataError(f"{path}: {name}: bench_sized workload {x} is not the row's own build sized by "
                                "defines, arguments or standard input alone")
            if x in owner:
                raise DataError(f"{path}: {name}: bench_sized workload {x} is also {owner[x]}'s")
            owner[x] = name
        out[name] = list(ws)
    return out


def sized_source(wl):
    """The one repository source of bench-sized workload WL (load_bench_sized
    checks it has one), normalized, or None."""
    w = next((x for x in bench_run().WORKLOADS if x["name"] == wl), None)
    srcs = w["srcs"] if w else []
    return os.path.normpath(srcs[0][1]) if len(srcs) == 1 and srcs[0][0] == "repo" else None


def recipe_stdin(wl):
    """The standard input bench/run.py's table gives workload WL, as a
    results file records it ({"file", "repeat"}), or None."""
    w = next((x for x in bench_run().WORKLOADS if x["name"] == wl), None)
    s_ = w.get("stdin") if w else None
    return dict(file=s_["file"][1], repeat=s_["repeat"]) if s_ else None


def recorded_as_table(f, wl, timed):
    """Whether results file F's record of workload WL is the build (and,
    for a runtime, the arguments and standard input) bench/run.py's
    current table gives it, so the table's label describes it."""
    w = next((x for x in bench_run().WORKLOADS if x["name"] == wl), None)
    rec = ((f or {}).get("workloads") or {}).get(wl)
    if w is None or not isinstance(rec, dict) or rec.get("build_id") != bench_run().build_id(w):
        return False
    return not timed or (rec.get("args") == bench_run().recorded_args(w) and rec.get("stdin") == recipe_stdin(wl))


OTHER_BUILD_LABEL = ("bench-sized; a file does not record the current table's build and run, so its sizing is "
                     "not shown")


def ratio_sized_label(bench, base, wl, timed):
    """The label of bench-sized workload WL's ratio against BASE: what the
    current table sizes it by, when both files record the table's build
    (and, for a runtime, its arguments and input); else that it is not
    known."""
    kind = "runtime" if timed else "size"
    fs = [bench_file(bench, k, kind, wl) for k in (("lean-cc", "-O1"), base)]
    return sized_label(wl) if all(recorded_as_table(f, wl, timed) for f in fs) else OTHER_BUILD_LABEL


def sized_label(wl):
    """What makes workload WL bench-sized: its defines, arguments and
    standard input (bench/run.py), as the ratios' label."""
    w = next((x for x in bench_run().WORKLOADS if x["name"] == wl), None)
    if w is None:
        return f"bench-sized ({wl})"
    parts = list(w.get("defs", [])) + [x if isinstance(x, str) else x[1] for x in w.get("args", [])]
    if "stdin" in w:
        parts.append(f"< {w['stdin']['file'][1]} \u00d7 {w['stdin']['repeat']}")
    return "bench-sized: " + " ".join(parts)


# --- What the runtimes measure (docs/TRACKER.md) --------------------------
# Each runtime cell links to its program page's account of what was timed:
# the sources at the revision measured, the build, the run and its inputs,
# and the timing. The index's section (RUNTIMES_ID) explains both columns.
RUNTIMES_ID = "runtimes"
HOST_ID = "host-measured"
BENCH_ID = "bench-measured"
SHA = re.compile(r"^[0-9a-f]{40}$")


def manifest_records(text):
    """{record: dict(upstream, revision, fetch={dest: url}, unpack=[dest])}
    of the tests/MANIFEST TEXT, read as bench/fetch.sh reads it."""
    recs, cur = {}, None
    for line in text.split("\n"):
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        m = re.fullmatch(r"\[([a-z0-9-]+)\]\s*", line)
        if m:
            cur = recs.setdefault(m.group(1), dict(fetch={}, unpack=[]))
            continue
        k, sep, v = line.partition(": ")
        if not sep or cur is None:
            continue
        if k == "fetch" and len(v.split()) == 3:
            _, dest, url = v.split()
            cur["fetch"][dest] = url
        elif k == "unpack":
            cur["unpack"].append(v)
        elif k in ("upstream", "revision"):
            cur.setdefault(k, v.strip())
    return recs


def manifest_file_records(path):
    """manifest_records of the file PATH."""
    with open(path, encoding="utf-8") as f:
        return manifest_records(f.read())


def blob_url(url):
    """A fetched file's URL as a page to read it on: GitHub's and GitLab's
    raw URLs (a pinned commit's file) as their blob pages."""
    m = re.fullmatch(r"https://raw\.githubusercontent\.com/([^/]+)/([^/]+)/([^/]+)/(.+)", url)
    if m:
        return "https://github.com/{}/{}/blob/{}/{}".format(*m.groups())
    m = re.fullmatch(r"(https://salsa\.debian\.org/.+?)/-/raw/(.+)", url)
    if m:
        return f"{m.group(1)}/-/blob/{m.group(2)}"
    return url


def record_link(recs, rec, path):
    """(url, inside) for the file PATH of the cache directory of manifest
    record REC: the file itself (inside None), or for a file of an
    unpacked archive that is not a GitHub archive, the archive's URL and
    the file's path in it. None if the manifest does not say where it is
    from (a generated or tree record)."""
    r = (recs or {}).get(rec)
    if r is None:
        return None
    url = r["fetch"].get(path)
    if url:
        return (blob_url(url), None) if url.startswith("https://") else None
    if not path.startswith("unpacked/"):
        return None
    rest = path[len("unpacked/"):]
    top, _, inner = rest.partition("/")
    arcs = [d for d in r["unpack"] if re.sub(r"\.(tar\.gz|tgz|zip)$", "", d) == top]
    if not arcs and len(r["unpack"]) == 1:
        arcs = r["unpack"]
    url = r["fetch"].get(arcs[0]) if arcs else None
    if not url or not url.startswith("https://"):
        return None
    # GitHub's archive of a commit or tag has one top directory, REPO-REF.
    m = re.fullmatch(r"https://github\.com/([^/]+)/([^/]+)/archive/(?:refs/tags/)?([^/]+?)\.(?:tar\.gz|zip)", url)
    if m and inner:
        return "https://github.com/{}/{}/blob/{}/".format(*m.groups()) + urllib.parse.quote(inner), None
    if m:
        # The archive's top directory: the repository at its ref.
        return "https://github.com/{}/{}/tree/{}".format(*m.groups()), None
    return url, rest


def link_context(results, repo):
    """What the source links need: the repository, the revision the
    results were collected at (None if not recorded), the repository
    paths the collection checked it had as at that revision (`verified`;
    a row's own are its build's, row_context), and the manifest's records,
    read from this checkout's tests/MANIFEST only when it is the one the
    collection used (its sha256, results `inputs`), else None."""
    commit = results.get("commit")
    commit = commit if isinstance(commit, str) and SHA.fullmatch(commit) else None
    inputs = results.get("inputs") if isinstance(results.get("inputs"), dict) else {}
    ver = results.get("verified")
    ver = {x for x in ver if isinstance(x, str)} if isinstance(ver, list) else set()
    recs = None
    try:
        # Hashed and parsed from the same bytes.
        with open(os.path.join(REPO, "tests", "MANIFEST"), "rb") as f:
            data = f.read()
        if inputs.get("manifest_sha256") and hashlib.sha256(data).hexdigest() == inputs["manifest_sha256"]:
            recs = manifest_records(data.decode("utf-8"))
    except (OSError, UnicodeDecodeError):
        pass
    wt = results.get("workloads") if isinstance(results.get("workloads"), dict) else None
    ri = results.get("repo_inputs") if isinstance(results.get("repo_inputs"), list) else []
    pf = results.get("programs_file")
    return dict(repo=repo, commit=commit, recs=recs, inputs=inputs, verified=ver, workloads=wt, repo_inputs=ri,
                programs_file=pf if isinstance(pf, str) and pf else None,
                inputs_checked=results.get("inputs_checked") is True)


def row_context(ctx, p):
    """CTX for the row P: its build's `verified` paths in place of the
    collection's."""
    b = p.get("build") if isinstance(p.get("build"), dict) else {}
    ver = b.get("verified")
    return dict(ctx, verified={x for x in ver if isinstance(x, str)} if isinstance(ver, list) else set())


def repo_url(ctx, path, tree=False):
    """PATH of this repository at the measured revision, or None (no
    revision recorded, or the collection did not check that its checkout
    had PATH as at the revision)."""
    if not ctx["commit"] or path not in ctx["verified"]:
        return None
    return f"{ctx['repo']}/{'tree' if tree else 'blob'}/{ctx['commit']}/{urllib.parse.quote(path)}"


def a_href(url, inner):
    return f'<a href="{esc(url)}">{inner}</a>' if url else inner


def source_html(s, ctx, tree=False, quote=False):
    """One file (a collect.py `source`, or a bench/run.py path made one)
    as linked text (a repository path shell-quoted if QUOTE, as an
    operand in a command)."""
    if "repo" in s:
        url = repo_url(ctx, s["repo"], tree)
        why = ("" if url else " (no revision recorded: not linked)" if not ctx["commit"] else
               " (not checked to be the revision's in the collection's checkout: not linked)")
        shown = shlex.quote(s["repo"]) if quote else s["repo"] or "."
        return a_href(url, f"<code>{esc(shown)}</code>") + why
    if "record" in s:
        label = f"<code>{esc(s['record'])}/{esc(s.get('path'))}</code>"
        p = s.get("path", "").rstrip("/")
        if tree:
            # A directory: the headers the record fetches into it, each
            # linked; else a GitHub archive's directory as its tree page.
            r = (ctx["recs"] or {}).get(s["record"]) or {}
            hs = sorted(d for d in r.get("fetch", {}) if d.endswith(".h") and (not p or d.startswith(p + "/")))
            if hs:
                return label + " (its fetched headers: " + ", ".join(
                    source_html(dict(record=s["record"], path=h), ctx) for h in hs) + ")"
            lk = record_link(ctx["recs"], s["record"], p)
            if lk and lk[1] is None and "github.com" in lk[0]:
                return a_href(lk[0].replace("/blob/", "/tree/", 1), label)
            if lk and lk[1] is not None:
                return (label + f" (<code>{esc(lk[1])}</code> in <a href=\"{esc(lk[0])}\">"
                        f"{esc(lk[0].rsplit('/', 1)[-1])}</a>; its headers are that archive's, not listed here)")
            return label
        lk = record_link(ctx["recs"], s["record"], p)
        if lk is None:
            return label
        url, inside = lk
        if inside is None:
            return a_href(url, label)
        return f'<code>{esc(inside)}</code> in <a href="{esc(url)}">{esc(url.rsplit("/", 1)[-1])}</a>'
    if "generated" in s:
        return f"<code>generated/{esc(s['generated'])}</code> (written by the generation step)"
    return f"<code>{esc(shlex.quote(s.get('other') or '') if quote else s.get('other'))}</code>"


def sources_html(srcs, ctx):
    """SRCS as linked text, the files of one archive (not a GitHub one)
    together after it."""
    out, arcs = [], {}
    for s in srcs:
        lk = record_link(ctx["recs"], s["record"], s.get("path", "")) if "record" in s else None
        if lk and lk[1] is not None:
            if lk[0] not in arcs:
                arcs[lk[0]] = []
                out.append(("arc", lk[0]))
            arcs[lk[0]].append(lk[1])
        else:
            out.append(("html", source_html(s, ctx)))
    return ", ".join(x if k == "html" else f'<a href="{esc(x)}">{esc(x.rsplit("/", 1)[-1])}</a>: '
                     + ", ".join(f"<code>{esc(i)}</code>" for i in arcs[x]) for k, x in out)


def records_html(srcs, ctx, host=True):
    """The manifest records of SRCS, with their upstreams and revisions:
    the pins of the collection's tests/MANIFEST (for HOST runs, which
    bench/fetch.sh checked before the builds if `inputs_checked`)."""
    recs = sorted({s["record"] for s in srcs if "record" in s})
    if not recs:
        return ""
    if ctx["recs"] is None:
        return ("<li>Third-party files are from the <code>tests/MANIFEST</code> records "
                + ", ".join(f"<code>[{esc(r)}]</code>" for r in recs)
                + ("; this checkout's tests/MANIFEST is not the one the results were collected with"
                   if is_digest(ctx["inputs"].get("manifest_sha256")) else
                   "; the collection recorded no manifest fingerprint, so this checkout's tests/MANIFEST cannot be "
                   "matched to it") + ", so their revisions are not shown and their files are not linked.</li>")
    out = []
    for rec in recs:
        r = ctx["recs"].get(rec, {})
        up = r.get("upstream")
        up_html = a_href(up if isinstance(up, str) and up.startswith("https://") else None, esc(up or "upstream not recorded"))
        out.append(f"<code>[{esc(rec)}]</code> ({up_html}, {esc(r.get('revision') or 'revision not recorded')})")
    return ("<li>Third-party files are from the <code>tests/MANIFEST</code> records " + ", ".join(out)
            + ", at the pins of the collection's manifest"
            + ((", which bench/fetch.sh checked the cached files against (their SHA-256 checksums) before the builds "
                "and after them" if ctx["inputs_checked"] else ": not checked, so the files linked are the pinned "
                "ones, not confirmed to be the ones built (collect.py --no-verify, or the cached files did not "
                "verify again after the builds)") if host else "") + ".</li>")


def bench_source(p):
    """A bench/run.py path, (root, rel), as a collect.py source."""
    root, rel = p
    if root == "repo":
        return {"repo": rel}
    rec, _, sub = rel.partition("/")
    return dict(record=rec, path=sub)


class Ph(str):
    """A placeholder in a command shown (CC, LEVEL, UNIT, ...), written as
    it is rather than quoted as an argument."""


def cmd_html(args):
    """An argument vector as a shell would need it written: each real
    argument quoted where it has to be (shlex.quote), so its boundaries
    show; placeholders (Ph) as they are."""
    return "<code>" + esc(" ".join(a if isinstance(a, Ph) else shlex.quote(a) for a in args)) + "</code>"


def check_build_rows(results):
    """Every row with a host runtime describes its build (collect.py
    `build`, with its sources and run), and the results record the timed
    runs and fingerprints, so that each runtime cell can link to what was
    measured."""
    timed = False
    for p in results.get("programs", []):
        if any(htime(p, c, lv) is not None for c in COMPILERS for lv in results.get("levels", [])):
            timed = True
            b = p.get("build")
            if not (isinstance(b, dict) and isinstance(b.get("sources"), list) and b.get("sources") and b.get("run")):
                raise DataError(f"{p['name']}: host runtimes without a build description (collect.py `build`)")
    if timed and not (isinstance(results.get("run_reps"), int) and isinstance(results.get("inputs"), dict)):
        raise DataError("host runtimes without run_reps and inputs (collect.py)")


def programs_file_html(ctx):
    """The collection's configuration, linked if it is this repository's."""
    pf = ctx["programs_file"]
    return source_html({"repo": pf}, ctx) if pf else \
        "a programs file outside this repository (<code>collect.py --programs</code>; not linked)"


INC_PH = Ph("-IDIR")  # one -IDIR per include directory, in order


def host_measured_html(p, results, ctx):
    """The program page's account of its host runtimes."""
    b = p.get("build")
    if not isinstance(b, dict) or not b.get("run"):
        return ""
    comps = results.get("compilers", {})
    rev = ctx["commit"]
    rev_html = (a_href(f"{ctx['repo']}/commit/{rev}", f"<code>{esc(rev[:12])}</code>") if rev
                else "a revision not recorded")
    out = [f'<h3 id="{HOST_ID}">What the host runtimes measure</h3>',
           f'<p>The runs above, as <code>collect.py</code> made them at revision {rev_html} '
           f'(see <a href="../index.html#{RUNTIMES_ID}">what the runtimes measure</a>). A repository file is '
           "linked at that revision only where the collection checked that its checkout had it as there (as "
           "git status compares them), "
           "before this row's builds and after them.</p><ul>"]
    srcs = b.get("sources", [])
    out.append("<li>Sources, each compiled separately: " + sources_html(srcs, ctx)
               + (f" (the build of the <code>bench/run.py</code> workload <code>{esc(p['bench'][0])}</code>)"
                  if p.get("bench") else "") + ".</li>")
    if b.get("driver_calls"):
        drv = ", ".join(source_html(d, ctx) for d in b.get("driver") or [])
        out.append(f"<li>The library has no <code>main</code>; the timed program is our driver {drv}, "
                   f"which, in one run, calls {esc(b['driver_calls'])}.</li>")
    else:
        # A benchmark row's driver is bench/run.py's (HARNESS_CALLS).
        for c in sorted({HARNESS_CALLS[x["repo"]] for x in srcs
                         if isinstance(x, dict) and x.get("repo") in HARNESS_CALLS}):
            out.append(f"<li>{c}</li>")
    out.append(records_html(srcs + b.get("gen_inputs", []), ctx))
    incs = [source_html(i, ctx, tree=True) for i in b.get("incs", [])]
    if incs:
        out.append("<li>Include directories, in order (each as <code>-IDIR</code>): " + ", ".join(incs) + ".</li>")
    gcc = comps.get("gcc", {})
    if b.get("gen"):
        g = b["gen"]
        reads = [source_html(s, ctx) for s in b.get("gen_inputs", [])]
        out.append("<li>Generation step, run once before the builds, from the repository's top directory with "
                   f"<code>CC</code> set to the collection's gcc ({esc(gcc.get('version'))}): <code>bash</code> "
                   + (source_html(g[0], ctx, quote=True) if "repo" in g[0] else
                      "<code>SCRIPT</code>") + " " + cmd_html([Ph("ROOT"), Ph("GENDIR")] + g[1:])
                   + ("" if "repo" in g[0] else " (SCRIPT: the external script " + source_html(g[0], ctx)
                      + ", outside the repository, by its absolute path)")
                   + (" (ROOT: " + source_html(b["gen_root"], ctx, tree=True) + ")" if b.get("gen_root") else "")
                   + (", reading " + ", ".join(reads) if reads else "")
                   + "; it writes into <code>generated/</code> (GENDIR) the generated units listed among the "
                   "sources, if any, and what the builds include from there (headers, or links to them; see the "
                   "script), searched where the include directories above place it.</li>")
    defs = list(b.get("defs", [])) + ([Ph("'-DFLAGS_STR=\"LEVEL\"'")] if b.get("flags_str") else [])
    flags = {c: comps.get(c, {}).get("flags") or [] for c in COMPILERS}
    cc_list = "; ".join(f"{esc(c)}: {esc(comps[c].get('version'))}"
                        + (f" (given {cmd_html(flags[c])} first)" if flags[c] else "")
                        for c in COMPILERS if comps.get(c, {}).get("available"))
    out.append("<li>Build, for each compiler (" + cc_list + ") at each level: each unit as "
               + cmd_html([Ph("CC"), Ph("LEVEL"), "-std=gnu17"] + [INC_PH] * bool(incs or b.get("gen")) + defs
                          + ["-c", "-x", "c", Ph("UNIT"), "-o", Ph("UNIT.o")])
               + ", then linked as " + cmd_html([Ph("CC"), Ph("LEVEL"), "-std=gnu17", Ph("OBJECTS"), "-o", Ph("PROGRAM")]
                                                 + list(b.get("libs", [])))
               + " (a toolchain file by its base name).</li>")
    if b.get("redacted"):
        out.append("<li>A host path in these arguments is shown shortened (so not runnable as shown): "
                   + ", ".join(f"<code>{esc(x)}</code>" for x in b["redacted"]) + ".</li>")
    run = [Ph("./PROGRAM")] + list(b.get("args", []))
    stdin = (" with standard input " + source_html(b["stdin"], ctx)) if b.get("stdin") else \
        " with standard input empty (/dev/null)"
    unset = (", with " + ", ".join(f"<code>{esc(v)}</code>" for v in b.get("unset_env", [])) + " unset") \
        if b.get("unset_env") else ""
    data = [source_html(x, ctx) for x in b.get("inputs", [])]
    out.append("<li>Run: " + cmd_html(run) + stdin + unset + ", from its build directory"
               + ("; its data: " + ", ".join(data) if data else "") + ".</li>")
    n = results.get("run_reps")
    where = (esc(results.get("host", {}).get("cpu_model")) + ", " + esc(results.get("host", {}).get("os")))
    if n == 0:
        out.append("<li>Not timed: this collection made no timed runs (<code>collect.py --run-reps 0</code>), "
                   "only each build's checked run (gcc -O1's, which must exit 0, the reference; every other "
                   f"build's matching its standard output and exit status), on {where}.</li>")
    else:
        out.append("<li>Timed: the whole process, from its launch to its exit (wall clock, around Python's "
                   "<code>subprocess.run</code>, with its standard output and error read through pipes). gcc -O1's first run "
                   "is the reference if it exits 0 and every timed gcc -O1 run matches it (otherwise there is "
                   "none, and no other build is compared); every other build's first run must match its standard "
                   "output and exit status. Each first run is the warm-up, then "
                   + (f"up to {esc(n)} timed runs" if isinstance(n, int) else "the timed runs")
                   + " follow if that run passed, each matching the first again; timing stops at the first that "
                   "does not, and then no time is shown. The time shown is the median of "
                   + (f"all {esc(n)}" if isinstance(n, int) else "all of them") + f", on {where}.</li>")
    out.append("<li>Defined by the row <code>" + esc(p["name"]) + "</code> of " + programs_file_html(ctx)
               + (" and the workload table of " + source_html({"repo": "bench/run.py"}, ctx) if p.get("bench") else "")
               + "; collected and timed by " + source_html({"repo": "scripts/tracker/collect.py"}, ctx) + ".</li>")
    out.append("</ul>")
    return "".join(x for x in out if x)


def args_html(args, ctx):
    """A recorded bench/run.py argument list: strings quoted as a shell
    needs them, files ((root, rel)) as their links."""
    def operand(x):
        # bench/run.py passes a file as its absolute path: the repository's
        # (REPO) or the cache's (CACHE), the run being in its build directory.
        root = "REPO" if x[0] == "repo" else "CACHE"
        return (f"<code>{root}/</code>" + source_html(bench_source(x), ctx, quote=True))
    return " ".join(esc(shlex.quote(x)) if isinstance(x, str) else operand(x) for x in args)


def bench_run_html(recipe, ctx, label):
    """One recorded run recipe (a workload_table mode) as a list item."""
    ref, val = recipe.get("reference"), recipe.get("validate")
    files = any(not isinstance(x, str) for x in recipe.get("args", []))
    return ("<li>Run (" + esc(label) + "), from its build directory: <code>./PROGRAM</code> "
            + (args_html(recipe.get("args", []), ctx) or "with no arguments")
            + (" (REPO: the repository's top directory; CACHE: the benchmark cache)" if files else "")
            + (", its standard input " + source_html(bench_source(recipe["stdin"]["file"]), ctx)
               + f" repeated {esc(recipe['stdin']['repeat'])} times" if isinstance(recipe.get("stdin"), dict) else "")
            + (", after an untimed run at " + cmd_html(ref["args"]) + " whose output must equal "
               "the upstream reference " + source_html(bench_source(("cache", ref["file"])), ctx) if ref else "")
            + (", and an untimed validation run at " + cmd_html(val["args"]) + " of a validation build, whose "
               "defines this table gives as " + cmd_html(list(val["defs"]) + (
                   [Ph("'-DFLAGS_STR=\"CFLAGS\"'")] if recipe.get("flags_str") else []))
               + " (in place of the run's own; the results files record its arguments, not its defines)"
               if val else "")
            + ".</li>")


MODE_LABEL = {"target": "target mode", "smoke": "smoke mode", None: "mode not recorded"}

# What a driver of ours in bench/ calls in one run of the program it is the
# main of (read from the driver; the protocol's own warm-up runs are
# separate processes).
HARNESS_CALLS = {
    "bench/embench/harness.c": "<code>main</code> is our harness <code>bench/embench/harness.c</code>, which, "
    "in one run, calls the benchmark's <code>initialise_benchmark</code>, "
    "<code>warm_caches(WARMUP_HEAT)</code> (inside the timed process; WARMUP_HEAT is 1, one run of the benchmark's "
    "body, unless a results file's CFLAGS define it), <code>benchmark</code> and <code>verify_benchmark</code> "
    "once each.",
}

# What each library workload's driver (bench/libs/, bench/run.py's
# LIBRARIES) calls: its known-answer checks, then what one of its
# BENCH_PASSES passes over the 64 KiB buffer calls.
LIB_CALLS = {
    "bcon-md5": ("the MD5 digests of the empty message and of \"abc\", and of 1000 bytes of 'a' fed in 1000 one-byte "
                 "<code>md5_update</code> calls and in one", "<code>md5_init</code>, one <code>md5_update</code> of the "
                 "buffer and <code>md5_final</code>"),
    "bcon-sha1": ("the SHA-1 digests of the empty message and of \"abc\", and of 1000 bytes of 'a' fed in 1000 one-byte "
                  "<code>sha1_update</code> calls and in one", "<code>sha1_init</code>, one <code>sha1_update</code> of the "
                  "buffer and <code>sha1_final</code>"),
    "bcon-sha256": ("the SHA-256 digests of the empty message and of \"abc\", and of 1000 bytes of 'a' fed in 1000 "
                    "one-byte <code>sha256_update</code> calls and in one", "<code>sha256_init</code>, one "
                    "<code>sha256_update</code> of the buffer and <code>sha256_final</code>"),
    "bcon-md2": ("the MD2 digests of the empty message and of \"abc\", and of 1000 bytes of 'a' fed in 1000 one-byte "
                 "<code>md2_update</code> calls and in one", "<code>md2_init</code>, one <code>md2_update</code> of the "
                 "buffer and <code>md2_final</code>"),
    "bcon-arcfour": ("three published RC4 examples (keys \"Key\", \"Wiki\" and \"Secret\") through "
                     "<code>arcfour_key_setup</code> and <code>arcfour_generate_stream</code>",
                     "<code>arcfour_key_setup</code> with a 128-bit key from the buffer and one "
                     "<code>arcfour_generate_stream</code> of 65 536 bytes"),
    "bcon-base64": ("RFC 4648's six nonempty examples (the prefixes of \"foobar\"), each through <code>base64_encode</code> and "
                    "<code>base64_decode</code>", "one <code>base64_encode</code> of the buffer and one "
                    "<code>base64_decode</code> of the encoding, its length and contents compared with the buffer's"),
    "bcon-rot13": ("<code>rot13</code> of \"Hello, World!\", twice, and of both alphabets with digits and punctuation", "one <code>rot13</code> of a 65 536-character "
                   "string"),
    "bcon-aes": ("FIPS-197 appendix C's AES-128, -192 and -256 examples through <code>aes_key_setup</code>, "
                 "<code>aes_encrypt</code> and <code>aes_decrypt</code>", "<code>aes_key_setup</code> of a 128-bit key "
                 "from the buffer and one <code>aes_encrypt_cbc</code> of the buffer"),
    "bcon-blowfish": ("three of Eric Young's Blowfish vectors through <code>blowfish_key_setup</code>, "
                      "<code>blowfish_encrypt</code> and <code>blowfish_decrypt</code>",
                      "<code>blowfish_key_setup</code> of a 128-bit key from the buffer and 8192 "
                      "<code>blowfish_encrypt</code> calls (CBC mode, the chaining the driver's)"),
    "wjcrypt-aes": ("FIPS-197 appendix C's AES-128, -192 and -256 examples through <code>AesInitialise</code>, "
                    "<code>AesEncrypt</code> and <code>AesDecrypt</code>", "<code>AesInitialise</code> with a 128-bit "
                    "key from the buffer and 4096 <code>AesEncryptInPlace</code> calls (CBC mode, the chaining the "
                    "driver's)"),
    "wjcrypt-aes-modes": ("NIST SP 800-38A's AES-128 CBC and OFB examples' first block (<code>AesCbcEncrypt</code>, "
                          "<code>AesCbcDecrypt</code>, <code>AesOfbXor</code>) and AES-CTR's known output for one "
                          "64-byte and four 16-byte <code>AesCtrXor</code> calls", "<code>AesInitialise</code> with a "
                          "128-bit key from the buffer, then one <code>AesCbcEncrypt</code>, one <code>AesOfbXor</code> "
                          "and one <code>AesCtrXor</code> of 65 536 bytes, each of the previous one's output"),
    "wjcrypt-md5": ("the MD5 digests of the empty message and of \"abc\", and of 1000 bytes of 'a' fed in 1000 one-byte "
                    "<code>Md5Update</code> calls and through <code>Md5Calculate</code>", "<code>Md5Initialise</code>, "
                    "one <code>Md5Update</code> of the buffer and <code>Md5Finalise</code>"),
    "wjcrypt-rc4": ("three published RC4 examples (keys \"Key\", \"Wiki\" and \"Secret\") through "
                    "<code>Rc4XorWithKey</code>", "<code>Rc4Initialise</code> with a 128-bit key from the buffer and "
                    "one <code>Rc4Xor</code> of the buffer"),
    "wjcrypt-sha256": ("the SHA-256 digests of the empty message and of \"abc\", and of 1000 bytes of 'a' fed in 1000 "
                       "one-byte <code>Sha256Update</code> calls and through <code>Sha256Calculate</code>",
                       "<code>Sha256Initialise</code>, one <code>Sha256Update</code> of the buffer and "
                       "<code>Sha256Finalise</code>"),
    "wjcrypt-sha512": ("the SHA-512 digests of the empty message and of \"abc\", and of 1000 bytes of 'a' fed in 1000 "
                       "one-byte <code>Sha512Update</code> calls and through <code>Sha512Calculate</code>",
                       "<code>Sha512Initialise</code>, one <code>Sha512Update</code> of the buffer and "
                       "<code>Sha512Finalise</code>"),
    "tiny-aes": ("FIPS-197 appendix C.1 through <code>AES_ECB_encrypt</code> and <code>AES_ECB_decrypt</code>, and NIST "
                 "SP 800-38A's AES-128 CBC and CTR examples' first block", "<code>AES_init_ctx_iv</code> with a key "
                 "from the buffer, one <code>AES_CBC_encrypt_buffer</code> and, after <code>AES_ctx_set_iv</code>, one "
                 "<code>AES_CTR_xcrypt_buffer</code> of 65 536 bytes"),
    "amosnier-sha256": ("the SHA-256 digests of the empty message and of \"abc\", and of 1000 bytes of 'a' written in "
                        "1000 one-byte <code>sha_256_write</code> calls and through <code>calc_sha_256</code>",
                        "one <code>calc_sha_256</code> of the buffer"),
    "branchless-utf8": ("<code>utf8_decode</code> of one character of each length and of an overlong encoding and a "
                        "surrogate half (each valid one returning the address after its character)",
                        "<code>utf8_decode</code> of every character of a valid UTF-8 text of about 54 KB"),
    "zlib-adler32": ("<code>adler32</code> of \"Wikipedia\" and of nothing, <code>adler32_combine</code> of the "
                     "buffer's halves' checksums and <code>adler32</code> continued over the buffer in pieces, each "
                     "against <code>adler32</code> of the whole",
                     "one <code>adler32</code> of the buffer, continuing the running checksum"),
}
# How a library driver's pass feeds the next (bench/libs/); the others
# fold the pass's result into the buffer the next pass reads.
LIB_FEED = {
    "bcon-arcfour": "XORing the key stream's last 16 bytes into the key the next pass sets up",
    "wjcrypt-rc4": "XORing the output's last 16 bytes into the key the next pass sets up",
    "bcon-rot13": "then replacing the character at a position that moves with the pass by the next printable one",
    "branchless-utf8": "folding each code point into a checksum that runs across the passes, which then picks an "
                       "ASCII character of the text and its replacement, so that each pass decodes a different text",
}
HARNESS_CALLS.update({
    f"bench/libs/{name}.c": f"<code>main</code> is our driver <code>bench/libs/{esc(name)}.c</code>, which, in one run, "
    f"checks {checks} (exiting 1 if a result differs from the expected one, a library call's report of an error included), then, "
    "<code>BENCH_PASSES</code> times (a define of the build), calls "
    f"{each}, {LIB_FEED.get(name, 'folding the pass' + chr(39) + 's result into the buffer the next pass reads')}."
    for name, (checks, each) in LIB_CALLS.items()})


def file_mode(f):
    """A results file's protocol mode: "target", "smoke" or None (not
    recorded, or another value)."""
    m = (f.get("protocol") or {}).get("mode")
    return m if m in ("target", "smoke") else None


BUILD_KEYS = ("srcs", "incs", "defs", "libs", "flags_str")


def bench_build_html(recipe, ctx):
    """One mode's build (srcs, incs, defines, libraries) as list items,
    with the repository paths it uses."""
    srcs = [bench_source(s) for s in recipe["srcs"]]
    used = [s["repo"] for s in srcs if "repo" in s]
    incs = []
    for i in recipe.get("incs", []):
        s = bench_source(i)
        incs.append(source_html(s, ctx, tree=True))
        if "repo" in s:
            # bench/run.py requires a repository include directory to
            # hold exactly its REPO_INPUTS there (check_repo_include_dirs).
            inside = [x for x in ctx["repo_inputs"] if os.path.dirname(x) == s["repo"]]
            used += inside
            incs[-1] += " (" + ", ".join(source_html({"repo": x}, ctx) for x in inside) + ")"
    # The headers beside a repository source, which it can include as
    # "..." (C17 6.10.2p3): the same set workload_repo_inputs compares on.
    srcdirs = {os.path.dirname(x["repo"]) for x in srcs if "repo" in x}
    beside = [x for x in ctx["repo_inputs"] if x.endswith(".h") and os.path.dirname(x) in srcdirs and x not in used]
    used += beside
    ul = ["<li>Sources: " + sources_html(srcs, ctx) + ".</li>"]
    if beside:
        ul.append("<li>Headers beside the repository sources: "
                  + ", ".join(source_html({"repo": x}, ctx) for x in beside) + ".</li>")
    if incs:
        ul.append("<li>Include directories (each as <code>-IDIR</code>): " + ", ".join(incs) + ".</li>")
    defs = list(recipe.get("defs", [])) + ([Ph("'-DFLAGS_STR=\"CFLAGS\"'")] if recipe.get("flags_str") else [])
    ul.append("<li>Defines: " + (cmd_html(defs) if defs else "none")
              + "; libraries: " + (cmd_html(recipe.get("libs", [])) if recipe.get("libs") else "none") + ".</li>")
    return ul, used, srcs


def bench_measured_html(p, bench, results, ctx):
    """The program page's account of its benchmark-protocol runtimes: each
    workload's build and run from the collection revision's bench/run.py
    (the results' `workloads`), in the modes of the results files shown,
    checked against what those files recorded, and how each file timed
    it."""
    wls = shown_workloads(p)
    if not wls:
        return ""
    out = [f'<h3 id="{BENCH_ID}">What the protocol runtimes measure</h3>',
           "<p>The protocol (" + source_html({"repo": "docs/BENCHMARKS.md"}, ctx) + ") builds and runs each "
           "workload with " + source_html({"repo": "bench/run.py"}, ctx) + ", as "
           + ("its table at the collection's revision gives it" if "bench/run.py" in ctx["verified"] else
              "the table the collection loaded gives it (its bench/run.py not checked to be the revision's)")
           + ": every source compiled as "
           + cmd_html([Ph("CC"), Ph("CFLAGS"), INC_PH, Ph("DEFINES"), "-c", "-x", "c", Ph("SOURCE"), "-o", Ph("SOURCE.o")])
           + ", linked as " + cmd_html([Ph("CC"), Ph("CFLAGS"), Ph("LDFLAGS"), Ph("OBJECTS"), "-o", Ph("PROGRAM"), Ph("LIBS")])
           + ", then run as a whole process (standard input empty unless the run names one, standard output and "
           "error to files; wall clock from "
           "its launch to its <code>wait4</code>), the warm-up and each timed run's output "
           "checked against the workload's expected value in " + source_html({"repo": "bench/expected.tsv"}, ctx)
           + " (except where a results file below says the first run of the measured recipe supplied that "
           "value, which only the later runs were checked against)"
           + " (this revision's table, which the results files do not fingerprint) "
           f'(see <a href="../index.html#{RUNTIMES_ID}">what the runtimes measure</a>).</p>']
    have = ctx["inputs"].get("repo") if isinstance(ctx["inputs"].get("repo"), dict) else {}
    table = ctx["workloads"] or {}
    for wl in wls:
        out.append(f'<h4 id="{BENCH_ID}-{esc(wl)}">{esc(wl)}</h4>')
        modes = table.get(wl)
        if not isinstance(modes, dict) or "target" not in modes or "smoke" not in modes:
            out.append("<p>Not a workload of the collection revision's <code>bench/run.py</code>.</p>")
            continue
        files = [(k, f) for k in sorted(bench) for f in [bench_file(bench, k, "runtime", wl)]
                 if f is not None and measured(f, wl)]
        shown = sorted({file_mode(f) for _, f in files}, key=lambda m: ("target", "smoke", None).index(m)) \
            or ["target"]
        # The recipes the files shown could have been made by: a file of
        # unrecorded mode by either.
        cand = [m for m in ("target", "smoke") if m in shown or None in shown]
        ul = ["<ul>"]
        builds = {}
        for m in cand:
            builds.setdefault(tuple(json.dumps(modes[m].get(k)) for k in BUILD_KEYS), []).append(m)
        # Each mode's repository inputs: its build's and its arguments'.
        used_by = {m: [] for m in cand}
        rec_srcs = []
        for ms in builds.values():
            items, used, srcs = bench_build_html(modes[ms[0]], ctx)
            for m in ms:
                used_by[m] += used
            rec_srcs += srcs
            if len(builds) > 1:
                items = [f"<li>Build ({esc(' and '.join(MODE_LABEL[m] for m in ms))}):<ul>"] + items + ["</ul></li>"]
            ul += items
        arg_files = []
        for m in cand:
            fs = [bench_source(x) for x in modes[m]["args"] if not isinstance(x, str)]
            if isinstance(modes[m].get("stdin"), dict):
                fs.append(bench_source(modes[m]["stdin"]["file"]))
            arg_files += fs
            used_by[m] += [s["repo"] for s in fs if "repo" in s]
        repo_used = sorted({x for m in cand for x in used_by[m]})
        has_records = any("record" in x for x in rec_srcs + arg_files)
        ul.insert(1, records_html(rec_srcs + arg_files, ctx, host=False))
        runs = {}
        for m in cand:
            runs.setdefault(json.dumps({k: v for k, v in modes[m].items() if k not in BUILD_KEYS}, sort_keys=True),
                            []).append(m)
        for ms in runs.values():
            ul.append(bench_run_html(modes[ms[0]], ctx, " and ".join(MODE_LABEL[m] for m in ms)))
        calls = sorted({HARNESS_CALLS[s["repo"]] for s in rec_srcs if s.get("repo") in HARNESS_CALLS})
        for c in calls:
            ul.append(f"<li>{c}</li>")
        if any(s.get("record") == "lua" for s in rec_srcs):
            ul.append("<li>The Lua interpreter runs, inside each timed process, any startup code that "
                      "<code>LUA_INIT_5_4</code> (or, if that is unset, <code>LUA_INIT</code>) names; bench/run.py "
                      "removes both from its environment and records that (<code>protocol.unset_env</code>). "
                      "A file that does not record it (an older one) may have run such code, and its Lua runtimes "
                      "are not compared.</li>")
        # What the results files recorded against the collection's
        # revision: a build, arguments, untimed runs or repository input
        # that differs is named; the third-party files are pinned by
        # tests/MANIFEST, which the files fingerprint whole, so a different
        # manifest is said to be one.
        probs, other_manifest, no_manifest = [], [], []
        for k, f in files:
            rec = f["workloads"][wl]
            who = f"{k[0]} {k[1]}"
            mode = file_mode(f)
            if mode is None:
                probs.append(f"{who}: its mode is not recorded or not one bench/run.py has, so it is not checked against a recipe "
                             f"(it ran {args_text(rec.get('args'))})")
            else:
                want = modes[mode]
                if not isinstance(rec.get("build_id"), str):
                    probs.append(f"{who}: it records no build id")
                elif rec["build_id"] != want["build_id"]:
                    probs.append(f"{who}: its build ({rec['build_id']}) is not the one the collection's "
                                 f"bench/run.py gives ({want['build_id']})")
                if not isinstance(rec.get("args"), list):
                    probs.append(f"{who}: it records no arguments")
                elif rec["args"] != want["recorded_args"]:
                    probs.append(f"{who}: it ran {args_text(rec['args'])}, not the recipe's arguments")
                # The standard input: the file and repeat the recipe gives
                # (a JSON pair, ["repo", path]), as bench/run.py records them.
                ws_ = want.get("stdin") if isinstance(want.get("stdin"), dict) else None
                want_in = dict(file=ws_["file"][1], repeat=ws_["repeat"]) if ws_ else None
                if rec.get("stdin") != want_in:
                    probs.append(f"{who}: its standard input ({rec.get('stdin') or 'none'}) is not the recipe's "
                                 f"({want_in or 'none'})")
                for key, part, fields in (("reference_check", "reference", ("args", "file")),
                                          ("validation_run", "validate", ("args",))):
                    got = rec.get(key) if isinstance(rec.get(key), dict) else None
                    if got is None and part in want:
                        probs.append(f"{who}: it records no untimed {part} run, which the recipe has")
                    elif got is not None and part not in want:
                        probs.append(f"{who}: it records an untimed {part} run, which the recipe does not have")
                    elif got is not None and any(not isinstance(got.get(x), (str, list)) for x in fields):
                        probs.append(f"{who}: its untimed {part} run records no "
                                     + " or ".join(x for x in fields if not isinstance(got.get(x), (str, list))))
                    elif got is not None and any(got.get(x) != want[part].get(x) for x in fields):
                        probs.append(f"{who}: its untimed {part} run is not the recipe's: it ran "
                                     + args_text(got.get("args"))
                                     + (f", against {got.get('file')}" if "file" in fields else ""))
            inc = [x for x in f.get("cflags") or [] if isinstance(x, str)
                   and re.match(r"-(I|isystem|iquote|idirafter|include|imacros)", x)]
            if inc:
                probs.append(f"{who}: its CFLAGS ({' '.join(inc)}) add include directories or headers, which "
                             "the fingerprints do not cover")
            fin = (f.get("protocol") or {}).get("inputs")
            fin = fin if isinstance(fin, dict) else {}
            for path in sorted(set(used_by[mode] if mode else repo_used)):
                got = (fin.get("repo") or {}).get(path) if isinstance(fin.get("repo"), dict) else None
                if not is_digest(have.get(path)):
                    probs.append(f"{who}: {path} could not be read in the collection's checkout")
                elif not is_digest(got):
                    probs.append(f"{who}: it records no fingerprint of {path}")
                elif got != have[path]:
                    probs.append(f"{who}: its {path} differs from the collection checkout's"
                                 + (" (the revision's)" if path in ctx["verified"] else "")
                                 + " (by their SHA-256 fingerprints)")
            if has_records and not is_digest(fin.get("manifest_sha256")):
                no_manifest.append(who)
            elif has_records and is_digest(ctx["inputs"].get("manifest_sha256")) \
                    and fin["manifest_sha256"] != ctx["inputs"]["manifest_sha256"]:
                other_manifest.append(who)
        for path in repo_used + ["bench/run.py"]:
            if path not in ctx["verified"]:
                probs.append(f"{path} was not checked to be the revision's in the collection's checkout")
        if files:
            ul.append("<li>" + ("The results files' build ids (which cover the sources, include directories, "
                                "defines and libraries, not whether FLAGS_STR is given), arguments, and untimed runs' "
                                "arguments and reference files are those of the recipe above"
                                + ("; their SHA-256 fingerprints of the workload's repository inputs ("
                                   + ", ".join(f"<code>{esc(x)}</code>" for x in repo_used)
                                   + ") are the collection revision's, so those linked files are the ones measured."
                                   if repo_used else "; the workload has no repository input to fingerprint.")
                                if not probs else "What the results files recorded does not establish that the "
                                "recipe and files above are what they measured: "
                                + esc("; ".join(probs)) + ".")
                      + third_party_html(has_records, ctx, probs, other_manifest, no_manifest) + "</li>")
        for k, f in files:
            pr, h = f.get("protocol", {}), f.get("host", {})
            flags = " ".join(f.get("cflags") or []) or "none"
            ld = " ".join(f.get("ldflags") or []) or "none"
            cpu = h.get("pinned_cpu")
            pin = (f"pinned to CPU {esc(cpu)} of" if isinstance(cpu, int) and not isinstance(cpu, bool)
                   else "not pinned to a CPU by the runner (it set no affinity), on" if "pinned_cpu" in h and cpu is None
                   else "its CPU pinning not recorded, on")
            wrec = f["workloads"][wl]
            samples = (wrec.get("runtime") or {}).get("samples") if isinstance(wrec.get("runtime"), dict) else None
            n = len(samples) if isinstance(samples, list) else None
            reps = pr.get("reps") if isinstance(pr.get("reps"), int) and not isinstance(pr.get("reps"), bool) else None
            runs = (f"{esc(n)} timed runs (by its recorded samples"
                    + ("; it records no reps" if reps is None else
                       f"; it records reps {esc(reps)}, which does not agree with them" if n != reps else "") + ")"
                    if n is not None else f"timed runs (no samples recorded; reps {esc(pr.get('reps'))})")
            metric = pr.get("metric")
            metric_note = ("" if metric is None or str(metric).startswith("wall-clock seconds") else
                           f" (its protocol records the metric {esc(metric)}; the value shown is its recorded "
                           "wall-clock median, runtime.median)")
            stat = pr.get("statistic")
            stat_note = ("" if stat in (None, "median") else
                         f" (its protocol records the statistic {esc(stat)}; the value shown is its recorded median)")
            wu = pr.get("warmup")
            warm = (f"{esc(wu)} warm-up" if isinstance(wu, int) and not isinstance(wu, bool) and wu >= 0
                    else "a warm-up count not recorded" if wu is None else f"an invalid warm-up count ({esc(wu)})")
            chk = ("" if wrec.get("check") == "ok" else
                   "; its expected value was missing from bench/expected.tsv, so the first run of the measured "
                   "recipe (the first warm-up, or the first timed run without one), which passed the workload's "
                   "other output checks, supplied it (bench/run.py --update-expected), and every later run had to "
                   "match it"
                   if wrec.get("check") == "recorded" else f"; its output check: {esc(wrec.get('check'))}")
            mode_label = (MODE_LABEL[file_mode(f)] if file_mode(f) or pr.get("mode") is None
                          else f"mode {pr.get('mode')} (not one bench/run.py has)")
            ul.append(f"<li>{esc(k[0])} {esc(k[1])}: {esc(f.get('cc_version'))}, CFLAGS <code>{esc(flags)}</code>, "
                      f"LDFLAGS <code>{esc(ld)}</code>; wall-clock seconds{metric_note}, the "
                      f"recorded median{stat_note} of {runs} after "
                      f"{warm}{chk}, {esc(mode_label)}, "
                      f"protocol {esc(pr.get('version'))}, {pin} "
                      f"{esc(h.get('cpu_model'))} (<code>{esc(f.get('_file'))}</code>, "
                      f"{origin_html(f, ctx['repo'])}).</li>")
        ul.append("</ul>")
        out.append("".join(x for x in ul if x))
    return "\n".join(out)


def is_digest(x):
    """Whether X is a recorded SHA-256 fingerprint (64 hex digits)."""
    return isinstance(x, str) and re.fullmatch(r"[0-9a-f]{64}", x) is not None


def third_party_html(has_records, ctx, probs, other_manifest, no_manifest):
    """What the results files' manifest fingerprints say of the third-party
    files: the collection's pins are claimed as measured only when every
    file's manifest is the collection's and nothing else differs (PROBS);
    a different or missing fingerprint is said so, linked or not."""
    if not has_records:
        return ""
    if ctx["recs"] is None:
        out = (" The third-party files are not linked: "
               + ("this checkout's tests/MANIFEST is not the collection's." if is_digest(ctx["inputs"].get("manifest_sha256"))
                  else "the collection recorded no manifest fingerprint, so this checkout's tests/MANIFEST cannot be "
                  "matched to it."))
    elif not other_manifest and not no_manifest and not probs:
        out = (" The third-party files are the collection's tests/MANIFEST pins, the manifest the results were "
               "measured with.")
    else:
        out = " The third-party files are linked at the collection's tests/MANIFEST pins."
    if other_manifest:
        out += (" " + esc(", ".join(other_manifest)) + (" was" if len(other_manifest) == 1 else " were")
                + " measured with another tests/MANIFEST (the results record its fingerprint only), whose pins "
                "for these files may differ.")
    if no_manifest:
        out += (" " + esc(", ".join(no_manifest)) + " recorded no tests/MANIFEST fingerprint, so the pins its "
                "third-party files were measured at are not known.")
    return out


def args_text(args):
    """A recorded argument list as text: strings quoted, files by path."""
    if not isinstance(args, list):
        return "arguments not recorded"
    return " ".join(shlex.quote(x) if isinstance(x, str) else "/".join(map(str, x)) if isinstance(x, list)
                    else shlex.quote(str(x)) for x in args) or "no arguments"


def runtimes_html(results, repo, ctx):
    """The index's section on what the runtime columns measure."""
    rev = ctx["commit"]
    out = [f'<h2 id="{RUNTIMES_ID}">What the runtimes measure</h2>']
    out.append("<p>Each ratio is lean-cc <code>-O1</code>'s median wall-clock time over the baseline's, for "
               "one whole run of the program, from its launch to its exit; each ratio links to its program's "
               "page, which says what was measured: the sources, the defines, arguments and input files, the "
               "compilers and the timing, with each file linked at the revision measured where the collection "
               "has the evidence that it was the file measured (a page says why a file is not linked, or "
               "where the results files record something else). A library with no <code>main</code> is run through a "
               "driver of ours, and its page says what the driver calls, and how many times.</p>")
    out.append("<p><strong>Host runtime</strong>: the tracker's own runs, on the collection host (not the "
               "benchmark protocol), at revision "
               + (a_href(f"{repo}/commit/{rev}", f"<code>{esc(rev[:12])}</code>") if rev else "not recorded")
               + ": the program is built as its row of " + programs_file_html(ctx)
               + " gives it (every unit with <code>-std=gnu17</code> at the level and the row's defines), run "
               "with the row's arguments and standard input, once to check its output and exit status against "
               "gcc <code>-O1</code>'s (the reference, if that run exits 0 and its timed runs all match it), then "
               + (f"up to {esc(results.get('run_reps'))} times" if isinstance(results.get("run_reps"), int) else "a number of times")
               + ", each checked again (timing stops at the first that fails, and no time is shown), by " + source_html({"repo": "scripts/tracker/collect.py"}, ctx) + ".</p>")
    out.append("<p><strong>Runtime</strong> (the benchmark protocol, " + source_html({"repo": "docs/BENCHMARKS.md"}, ctx)
               + "): from the results files of " + source_html({"repo": "bench/run.py"}, ctx)
               + ", each workload built with the sources, defines and libraries its table gives, run with its "
               "arguments (target mode, pinned to one CPU, for the protocol's numbers; a page says when a "
               "results file records otherwise), the warm-up and timed runs' output checked against the workload's "
               "expected value (but the first, where a results file says that run supplied the value; an untimed "
               "reference or validation run, where a workload has one, is checked as its page says); the median of "
               "the timed "
               "runs after the warm-up. The repository's own inputs are the Embench harness "
               + source_html({"repo": "bench/embench"}, ctx, tree=True) + ", the Lua scripts "
               + source_html({"repo": "bench/lua"}, ctx, tree=True) + ", the library drivers "
               + source_html({"repo": "bench/libs"}, ctx, tree=True) + " and the classics in "
               + source_html({"repo": "scripts/tracker/classics"}, ctx, tree=True) + ".</p>")
    return "\n".join(out)


KIND_LABEL = {"benchmark": "benchmark", "software": "software", "classic": "classic"}
# The first group of program_groups, the index's Compiles table; the
# others are the Refused table's (its "not collected, or failed
# otherwise" group included).
COMPILES = "Compiles"
COMPILES_ID = "compiles"
REFUSED_ID = "refused"


def name_cell(p):
    return f'<td class="name"><a href="p/{esc(p["name"])}.html">{esc(p.get("title", p["name"]))}</a></td>'


def kind_cell(p):
    return f'<td>{esc(KIND_LABEL.get(p.get("kind"), p.get("kind")))}</td>'

KIND_ORDER = {"benchmark": 0, "software": 1, "classic": 2}


def program_groups(progs, per_prog, ubs):
    """The rows of the programs table, in groups: the programs lean-cc
    compiles first; then the refused ones, ordered by their observed
    blockers (by the latest unblocker each waits for, then by how many it
    waits for; later stages may refuse more); then those not collected or failing otherwise. Within a
    group, and for ties, the order of programs.toml by kind is kept."""
    pos = {p["name"]: (KIND_ORDER.get(p.get("kind"), 9), i) for i, p in enumerate(progs)}
    ok = [p for p in progs if program_status(p) == "ok"]
    refused = [p for p in progs if program_status(p) == "refused"]
    other = [p for p in progs if program_status(p) not in ("ok", "refused")]

    def when(p):
        us = per_prog.get(p["name"], {})
        latest = max((ubs[u]["order"] for u in us), default=0)
        return (latest, len(us), pos[p["name"]])
    groups = [(COMPILES, sorted(ok, key=lambda p: pos[p["name"]])),
              ("Refused, ordered by observed blockers", sorted(refused, key=when)),
              ("Not collected, or failed otherwise", sorted(other, key=lambda p: pos[p["name"]]))]
    return [(label, g) for label, g in groups if g]


BENCH_FILES_ID = "runtime-files"


def index_bench_files_html(progs, bench, repo):
    """The index's account of the results files its runtime columns read:
    for lean-cc -O1 and each baseline, each file one of PROGS's ratios
    comes from, with where and when it was measured and whether it is
    protocol-grade (a ratio from a file that is not is marked †)."""
    items = []
    for key in [("lean-cc", "-O1")] + [b for b, _ in INDEX_PAIRS]:
        seen = []
        for p in progs:
            w = bench_workload(p)
            f = bench_file(bench, key, "runtime", w) if w else None
            if f is not None and not any(f is x for x in seen):
                seen.append(f)
        for f in seen:
            items.append(f"<li>{esc(key[0])} {esc(key[1])}: <code>{esc(f.get('_file'))}</code>, "
                         f"{origin_html(f, repo)}.</li>")
    if not items:
        return ""
    return (f'<p id="{BENCH_FILES_ID}">For each workload, the runtime columns compare the last results file of '
            "each configuration that attempted it, in the order the files are given to the generator (the "
            "tracker workflow gives the committed results, bench/results). A ratio is marked † when a file it "
            "comes from had a host that was not quiet (its recorded load averages) or that it records as not "
            "the pinned machine (bench/run-all.sh's runs on the shared development host), a noisy runtime "
            f"of any workload (spread over {NOISY_SPREAD:.0%}), or does not record GCC's search-path variables "
            "removed; the tracker checks no other condition of the protocol (bench/compare.py --targets does). "
            "The files read:</p><ul class=\"small\">"
            + "".join(items) + "</ul>")


def index_html(results, bench, ubs, per_prog, ustats, rstats, repo, thms=None, exts=None):
    thms = thms or {}
    exts = exts or {}
    comps = results.get("compilers", {})
    progs = results.get("programs", [])
    sts = [program_status(p) for p in progs]
    n_ok, n_ref = sts.count("ok"), sts.count("refused")
    n_other = len(progs) - n_ok - n_ref
    clang_ok = comps.get("clang", {}).get("available")
    out = []
    out.append('<p class="intro">Standard programs and benchmarks, compiled with <code>lean-cc</code>, '
               'the verified C compiler. <code>lean-cc</code> has only verified compilation: a program '
               'outside what its verified pipeline covers (its <em>intake</em>) is refused, with the '
               'reasons below, each grouped under its kind: the planned work that removes it, a '
               'refusal by design, or <em>unclassified</em> when the reason is not known or is an '
               'intake limit with no unblocker of its own.</p>')
    out.append(f'<p class="is-center"><span class="tag is-large bg-success">{n_ok} compile</span> '
               f'<span class="tag is-large bg-error">{n_ref} refused</span> '
               + (f'<span class="tag is-large bg-warning">{n_other} other</span> ' if n_other else "") +
               f'<span class="tag is-large">{len(progs)} programs</span></p>')
    # The external theorems, once each (a row may show on several programs).
    ext_all = {x["name"]: x for xs in exts.values() for x in xs}
    if ext_all:
        # Only a current check counts, and apart from the in-repository
        # proofs (externalrows.counts).
        n_chk, n_un = externalrows.counts(x["status"] for x in ext_all.values())
        out.append(f'<p class="is-center"><span class="tag bg-success">{n_chk} checked externally by the tracker'
                   f'</span> <span class="tag">{n_un} external, counted as unproved</span> statements of this'
                   " repository registered as having a theorem in another repository (shown on their"
                   " programs' pages, for the programs this collection has; only a current check counts,"
                   " apart from this repository's own proofs)</p>")
    tool = [f"<li>lean-cc: {esc(comps.get('lean-cc', {}).get('version') or 'unknown')}</li>",
            f"<li>gcc: {esc(comps.get('gcc', {}).get('version') or 'unknown')}</li>"]
    if clang_ok:
        tool.append(f"<li>clang: {esc(comps['clang'].get('version'))}</li>")
    else:
        tool.append("<li>clang: unavailable during collection, so no clang compile times or host runtimes ("
                    f"{esc(comps.get('clang', {}).get('note', 'not recorded'))})</li>")
    host = results.get("host", {})
    tool.append(f"<li>Compile times measured on: {esc(host.get('cpu_model'))}, "
                f"{esc(host.get('os'))}; each source compiled separately with <code>-c</code></li>")
    out.append('<details class="description"><summary>Toolchains and method</summary><ul>'
               + "".join(tool) + "<li>Benchmark-protocol runtimes and code sizes come from the benchmark harness's results files "
               f'({source_html({"repo": "docs/BENCHMARKS.md"}, link_context(results, repo))}): '
               "median wall-clock time of lean-cc's <code>-O1</code> build against each baseline "
               "level, and total loadable size (PT_LOAD memsz). A ratio is shown only between files "
               "of the same protocol version, inputs and build; for runtimes also in target mode, "
               "with the same arguments, on the same host. Host runtimes (any row that runs) are the "
               "collector's own timed runs on the collection host.</li>"
               "<li>Refusal reasons are lean-cc's diagnostics at <code>-O1</code>. The frontend and the "
               "intake check each translation unit in stages, so each unit shows only the reasons of "
               "its own first refusing stage, and a program's reasons are its units' together; more "
               "may appear once those are removed.</li></ul></details>")

    # The programs, in two tables (Kim, 2026-12-19): those lean-cc
    # compiles, with their theorems and the ratios to gcc and clang; then
    # the rest, with what blocks them. The benchmark runtime columns
    # appear once there is a lean-cc benchmark results file to compare
    # (code sizes are on the program pages); until then a note says so.
    perf = any(k[0] == "lean-cc" for k in bench)
    groups = program_groups(progs, per_prog, ubs)
    compiles = [g for label, g in groups if label == COMPILES]
    rest = [(label, g) for label, g in groups if label != COMPILES]
    out.append(f'<h2 id="{COMPILES_ID}">Compiles</h2>')
    if not perf:
        out.append("<p>No lean-cc benchmark results yet, so there are no benchmark-protocol runtime "
                   "columns; each benchmark's page shows its gcc baselines and code sizes.</p>")
    if perf:
        out.append(index_bench_files_html(compiles[0] if compiles else [], bench, repo))
    host = any(htime(p, "lean-cc", "-O1") is not None for p in progs)
    if host:
        out.append(f"<p>Host runtime: lean-cc -O1 against gcc -O1 and clang -O1, median of the timed "
                   f"runs on the {esc(HOST_NOTE)}; benchmark-protocol numbers, where they exist, are "
                   + ("in the runtime columns (for the programs of this table) and " if perf else "")
                   + "on the program pages.</p>")
    # Each table keeps its headings when it has no rows (a collection with
    # --only), with a row saying so.
    head2 = '<th class="num">gcc</th><th class="num">clang</th>'
    head1 = ("<th rowspan=2>Program</th><th rowspan=2>Kind</th><th rowspan=2>lean-cc</th>"
             "<th rowspan=2 title=\"The program's sample theorem, about the unit recorded in its TrackerTheorems"
             " module, not the binaries of this page; and the external theorems registered for the program,"
             " each with its check's status\">Theorem</th><th colspan=2 class=\"text-center\">compile time vs</th>")
    if host:
        head1 += f'<th colspan=2 class="text-center"><a href="#{RUNTIMES_ID}">host runtime</a> vs</th>'
        head2 += '<th class="num">gcc</th><th class="num">clang</th>'
    if perf:
        head1 += f'<th colspan=2 class="text-center"><a href="#{RUNTIMES_ID}">runtime</a> vs</th>'
        head2 += "".join(f'<th class="num">{esc(b[0])}</th>' for b, _ in INDEX_PAIRS)
    out.append('<div class="sticky-table"><table class="striped">')
    out.append(f"<thead><tr>{head1}<th rowspan=2 class=\"spacer-col\"></th></tr><tr>{head2}</tr></thead>"
               "<tbody>")
    ncols = 6 + (2 if host else 0) + (len(INDEX_PAIRS) if perf else 0) + 1
    if not compiles:
        out.append(f'<tr><td colspan={ncols}>None yet.</td></tr>')
    for p in (compiles[0] if compiles else []):
        name = p["name"]
        lc = ctime(p, "lean-cc", "-O1")
        cells = [name_cell(p), kind_cell(p), status_cell(program_status(p)),
                 theorem_cell(theorem_of(thms, p, results), results, repo, ext=exts.get(name, ())),
                 f"<td class=\"num\">{fmt_ratio(ratio(lc, ctime(p, 'gcc', '-O1')))}</td>",
                 f"<td class=\"num\">{fmt_ratio(ratio(lc, ctime(p, 'clang', '-O1')))}</td>"]
        # A runtime ratio links to its program page's account of what
        # was measured (host_measured_html, bench_measured_html).
        if host:
            hl = htime(p, "lean-cc", "-O1")
            for base in ("gcc", "clang"):
                r = ratio(hl, htime(p, base, "-O1"))
                cells.append(f'<td class="num">{ratio_link(r, name, HOST_ID)}</td>')
        if perf:
            w = bench_workload(p)
            for base, timed in INDEX_PAIRS:
                r = bench_ratio(bench, ("lean-cc", "-O1"), base, w, timed)
                mark = (grade_mark(ratio_grade(bench, ("lean-cc", "-O1"), base, w, timed), BENCH_FILES_ID)
                        if r is not None else "")
                lab = (f'<br><span class="small sized-label">{esc(ratio_sized_label(bench, base, w, timed))}</span>'
                       if r is not None and p.get("bench_sized") and not p.get("bench") else "")
                cells.append(f'<td class="num">{ratio_link(r, name, BENCH_ID + "-" + w if w else BENCH_ID)}'
                             f'{mark}{lab}</td>')
        cells.append('<td class="spacer-col"></td>')
        out.append("<tr>" + "".join(cells) + "</tr>")
    out.append("</tbody></table></div>")
    out.append(f'<h2 id="{REFUSED_ID}">Refused</h2>')
    out.append('<div class="sticky-table"><table class="striped">')
    out.append("<thead><tr><th>Program</th><th>Kind</th><th>lean-cc</th><th>Blocked by</th>"
               '<th class="spacer-col"></th></tr></thead>')
    if not rest:
        out.append("<tbody><tr><td colspan=5>None.</td></tr></tbody>")
    for label, group in rest:
        out.append(f'<tbody><tr class="kind-row"><th colspan=5>{esc(label)}</th></tr>')
        for p in group:
            rs = per_prog.get(p["name"], {})
            tags = " ".join(f'<a class="tag" href="#u-{esc(u)}" title="{esc(ubs[u]["title"])}">{esc(u)}</a>'
                            for u in sorted(rs, key=lambda u: ub_order(ubs, u)))
            out.append("<tr>" + name_cell(p) + kind_cell(p) + status_cell(program_status(p))
                       + f'<td class="tags">{tags}</td><td class="spacer-col"></td></tr>')
        out.append("</tbody>")
    out.append("</table></div>")
    # Shown whenever a page links to it: a runtime column, or a program
    # page's account of its host runs.
    if host or bench or any(p.get("bench") or isinstance(p.get("build"), dict) and p["build"].get("run")
                            for p in progs):
        out.append(runtimes_html(results, repo, link_context(results, repo)))

    # Unblockers.
    out.append("<h2>What unblocks the refused programs</h2>")
    out.append("<p>The observed refusals, grouped by kind, roughly in the order the planned work "
               "lands (some kinds are refused by design and have no work planned, as their notes say). "
               "<em>Programs</em> counts the programs "
               "with at least one reason of this kind; <em>only blocker</em> names those it is the only "
               "kind observed so far, as far as each unit's first refusing stage shows. A program whose "
               "diagnostics were capped is no kind's only-blocker program, as a reason not kept could be "
               "another kind; a unit refused without a code adds <em>unclassified</em> to its program's "
               "kinds, so a coded kind beside it is not the only one. A unit whose stage has no reasons left "
               "goes on to the later stages, which may refuse it for other reasons (an option refused "
               "before any unit is read hides everything after it). A kind that blocks programs but is the only blocker of "
               "none is flagged: no collected program has it as its only observed blocker. A unit that lean-c-frontend "
               "refuses shows only the frontend's reasons: lean-cc's own intake reasons for it "
               "are hidden, and may appear once the frontend accepts it.</p>")
    flagged = unwitnessed(ustats)
    if flagged:
        out.append("<p>Flagged, the only blocker of no program: "
                   + ", ".join(f'<a href="#u-{esc(u)}">{esc(u)}</a>' for u in sorted(flagged, key=lambda u: ub_order(ubs, u)))
                   + ".</p>")
    off = off_target(results, per_prog, ubs)
    if off:
        out.append("<p>Only-blocker demos off target (the demo, the unblocker it is written for, "
                   "and what is observed): "
                   + "; ".join(f'<a href="p/{esc(n)}.html">{esc(n)}</a> ({esc(w)}): {esc(", ".join(got))}'
                               for n, w, got in off)
                   + ".</p>")
    out.append('<div class="sticky-table"><table class="striped"><thead><tr>'
               "<th>Unblocker</th><th class=\"num\">Programs</th><th>Only blocker</th>"
               "<th class=\"num\">Diagnostics</th>"
               "<th>Codes</th><th>Plan, PRs and issues</th><th class=\"spacer-col\"></th>"
               "</tr></thead><tbody>")
    for u in sorted((u for u in ubs if ustats[u]["programs"]), key=lambda u: ub_order(ubs, u)):
        s, ub = ustats[u], ubs[u]
        note = f'<br><span class="text-grey small">{esc(ub["note"])}</span>' if ub.get("note") else ""
        out.append(f'<tr id="u-{esc(u)}"><td class="wrap"><span class="tag">{esc(u)}</span> {esc(ub["title"])}{note}</td>'
                   f'<td class="num">{len(s["programs"])}</td>'
                   f'<td class="wrap">{only_cell(s["only"])}</td>'
                   f'<td class="num">{s["diags"]}</td>'
                   f"<td class=\"codes\">{' '.join(f'<code>{esc(c)}</code>' for c in sorted(s['codes']))}</td>"
                   f"<td class=\"wrap\">{ub_links(repo, ub)}</td><td class=\"spacer-col\"></td></tr>")
    out.append("</tbody></table></div>")

    # Reasons.
    out.append("<h2>Refusal reasons</h2>")
    out.append("<p>lean-cc's diagnostics, deduplicated: a reason is a diagnostic code and its "
               "message with the identifiers masked; <em>Count</em> is the number of diagnostics. "
               "<em>refused without a diagnostic code</em> lists the programs with a unit refused "
               "without one, and counts 0, as it has no diagnostic.</p>")
    out.append('<div class="sticky-table"><table class="striped"><thead><tr>'
               "<th>Code</th><th>Reason</th><th class=\"num\">Count</th><th>Programs</th><th>Unblocker</th>"
               "<th class=\"spacer-col\"></th></tr></thead><tbody>")
    for (_, code, msg), r in sorted(rstats.items(),
                                    key=lambda kv: (ub_order(ubs, kv[1]["unblocker"]), -kv[1]["count"],
                                                    kv[0][1] or "", kv[0][2])):
        progs_l = ", ".join(f'<a href="p/{esc(n)}.html">{esc(n)}</a>' for n in sorted(r["programs"]))
        out.append(f"<tr><td><code>{esc(code or '—')}</code></td><td class=\"wrap\">{esc(msg)}</td>"
                   f'<td class="num">{r["count"]}</td><td class="wrap">{progs_l}</td>'
                   f'<td><a href="#u-{esc(r["unblocker"])}">{esc(r["unblocker"])}</a></td>'
                   "<td class=\"spacer-col\"></td></tr>")
    out.append("</tbody></table></div>")
    return page("lean-cc software tracker", "\n".join(out), "", results, repo)


def lean_scan(text):
    """(code, comments): `text` with its comments (`--` to the end of the
    line, and `/- -/`, nested, doc comments among them) and the contents of
    its string and character literals (`"..."`, raw `r#"..."#`, `'c'`)
    blanked out, newlines kept, so that a declaration in a comment or a
    literal is not taken for one; the (start, end) offsets of each
    outermost block comment; and those of each string literal, from its
    opening to its closing delimiter."""
    out, i, n, depth, start, spans, lits = list(text), 0, len(text), 0, 0, [], []
    ident = re.compile(r"[\w.'!?\u0080-\uffff]")

    def blank(a, b):
        for k in range(a, min(b, n)):
            if text[k] != "\n":
                out[k] = " "

    while i < n:
        c = text[i]
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                blank(i, i + 2)
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                blank(i, i + 2)
                i += 2
                if depth == 0:
                    spans.append((start, i))
            else:
                blank(i, i + 1)
                i += 1
        elif text.startswith("/-", i):
            depth, start = 1, i
            blank(i, i + 2)
            i += 2
        elif text.startswith("--", i):
            e = text.find("\n", i)
            e = n if e < 0 else e
            blank(i, e)
            i = e
        elif c == "r" and (i == 0 or not ident.match(text[i - 1])) and re.match(r'r#*"', text[i:]):
            hashes = re.match(r'r(#*)"', text[i:]).group(1)
            close = '"' + hashes
            e = text.find(close, i + 2 + len(hashes))
            e = n if e < 0 else e + len(close)
            blank(i + 1, e)
            lits.append((i, e))
            i = e
        elif c == '"':
            k = i + 1
            while k < n and text[k] != '"':
                k += 2 if text[k] == "\\" else 1
            blank(i + 1, k)
            lits.append((i, k + 1))
            i = k + 1
        elif c == "'" and (i == 0 or not ident.match(text[i - 1])):
            m = re.match(r"'(\\.[^']*|[^'\\\n])'", text[i:])
            if m:
                blank(i + 1, i + m.end() - 1)
                i += m.end()
            else:
                i += 1
        else:
            i += 1
    return "".join(out), spans, lits


def lean_code(text):
    """`text` with comments and literals blanked (lean_scan)."""
    return lean_scan(text)[0]


COMMAND = re.compile(r"(@\[|#|(def|theorem|lemma|abbrev|instance|structure|inductive|class|namespace|section|end|"
                     r"open|variable|example|noncomputable|private|protected|set_option|attribute|mutual|universe)\b)")


def statement_span(text, name, where, ns=None):
    """The 1-based lines (first, last, def) of the statement `def NAME` in
    the Lean source `text`: from its doc comment (`/--`), if one ends on
    the line above, to the last non-blank line before the next line whose
    code (comments and literals blanked) starts at column 0 (the next
    top-level item; the body of a statement is indented), and the line of
    `def NAME` itself. A plain comment (`/-`) above it is no doc comment, and a
    `def NAME` in a comment does not count. The definition must be the
    plain form, `def NAME` at the start of a line (no attribute or
    modifier), and, given `ns`, in the namespace `ns` (by the `namespace`,
    `section` and `end` lines before it)."""
    lines = text.split("\n")
    code_text, spans, lits = lean_scan(text)
    code = code_text.split("\n")
    spaces, stack = [], []
    for l in code:
        spaces.append(".".join(x for x in stack if x))
        m = re.match(r"^namespace\s+(\S+)\s*$", l)
        if m:
            stack.append(m.group(1))
        elif re.match(r"^(noncomputable\s+)?section\b", l) or re.match(r"^mutual\s*$", l):
            stack.append(None)
        elif re.match(r"^end\b", l) and stack:
            stack.pop()
    anywhere = [i for i, l in enumerate(code) if re.search(r"(^|[^\w.'])def\s+" + re.escape(name) + r"(?![\w.'])", l)
                and (ns is None or spaces[i] == ns)]
    hits = [i for i in anywhere if re.match(r"^def " + re.escape(name) + r"(\s|:|$)", code[i])]
    if len(anywhere) != 1 or len(hits) != 1:
        raise DataError(f"{where}: {len(anywhere)} definitions of the statement {name}"
                        f"{' in the namespace ' + ns if ns else ''}, not one of the form `def {name}`")
    i = hits[0]
    lo = i
    # The doc comment: an outermost `/--` comment ending on the line above.
    line_start = [0]
    for l in lines:
        line_start.append(line_start[-1] + len(l) + 1)
    for a, b in spans:
        if i > 0 and line_start[i - 1] <= b - 1 < line_start[i] and text.startswith("/--", a):
            lo = text.count("\n", 0, a)
    hi = i
    k = i + 1

    def in_lit(j):
        """Line `j` starts inside a string literal (after its opening)."""
        return any(a < line_start[j] < b for a, b in lits)

    # The end: the next line that starts at column 0 outside a literal and
    # has code (comments and literals blanked). A line of comment only, at
    # column 0, does not end the body, nor a line inside a literal (its
    # closing delimiter at column 0 included), which counts as the body's.
    # A line that starts with a comment at column 0 and has code after it
    # ends the body if that code is a command (`/-- d -/ def T`, or a
    # block comment's closing line before one), and is refused otherwise,
    # as the body's or not.
    def ends(j):
        if in_lit(j) or not lines[j][:1].strip() or not code[j].strip():
            return False
        if code[j][:1].strip():
            return True
        if COMMAND.match(code[j].lstrip()):
            return True
        raise DataError(f"{where}: line {j + 1}, a column-0 comment then code, is ambiguous in the statement {name}")

    while k < len(code) and not ends(k):
        if code[k].strip() or (in_lit(k) and lines[k].strip()):
            hi = k
        k += 1
    return lo + 1, hi + 1, i + 1


def statement_lines(text, name, where, ns=None):
    """The 1-based lines (first, last) of the statement `def NAME`
    (statement_span, without its `def` line)."""
    return statement_span(text, name, where, ns)[:2]


def checkout_rev(root, file, text):
    """The commit of the checkout at `root`, if `file` there is `text`
    (so the lines read are that commit's), else None."""
    try:
        head = subprocess.run(["git", "-C", root, "rev-parse", "HEAD"], stdout=subprocess.PIPE,
                              stderr=subprocess.DEVNULL, text=True, check=True).stdout.strip()
        blob = subprocess.run(["git", "-C", root, "show", f"HEAD:{file}"], stdout=subprocess.PIPE,
                              stderr=subprocess.DEVNULL, check=True).stdout
    except (OSError, subprocess.CalledProcessError):
        return None
    return head if REV.match(head) and blob == text.encode("utf-8") else None


def statement_body(text, defline, last):
    """The statement from its `def` line `defline` (the one
    statement_lines found in the scanned code, not an example in its doc)
    to line `last` of `text`, as written (comments, line breaks and
    spacing kept)."""
    return "\n".join(text.split("\n")[defline - 1:last])


# A program module's doc-comment metadata, as theorem-ast.py writes it
# (theoremrows.comment), read back; and whether a text is exactly that.
uncomment = theoremrows.uncomment
encoded = theoremrows.encoded


def load_theorems(path=THEOREMS, root=REPO):
    """{program: {"file", "ast", "statements": [(name, first, last)],
    "summary", "fact", "proofs", "rev", "bench"}} of theorems.toml (docs/TRACKER.md,
    Theorems), the lines read from the Lean files of the checkout at
    `root`, whose commit is `rev` if the file and the table at `path` are
    that commit's, `fact` the C statement's source (statement_body), which
    the page shows, `bench` the program's workloads in programs.toml and
    `src` the source its program module records (theorem_of matches a
    result by both), or, for a row of several units, `units` its module's
    Unit blocks and Input lines (units_header; None for a row of one unit,
    and `src` None for one of several). `rev` also asks the program module to be the
    revision's. Each statement's `def NAME` is in
    the row's namespace (statement_lines), so it is `NAMESPACE.NAME`, the
    declaration theorem-proofs.py checks. A general row (theoremrows.GENERAL)
    is not among them: the Theorem column shows one fact of a sample run.
    An entry of externals.toml, a general statement's or another's, shows
    on the pages of the programs it names, with its status, whatever that
    is (load_externals)."""
    # The table is read once: the rows are parsed from, and the revision
    # checked against, the same bytes.
    with open(path, encoding="utf-8") as f:
        table = f.read()
    try:
        rows = theoremrows.load(path, os.path.join(HERE, "programs.toml"), text=table)
    except ValueError as e:
        raise DataError(str(e)) from e
    with open(os.path.join(HERE, "programs.toml"), encoding="utf-8") as f:
        programs_rows = {q.get("name"): q for q in tomlsubset.loads(f.read()).get("program", []) if isinstance(q, dict)}
    programs_bench = {n: q.get("bench") for n, q in programs_rows.items()}
    table_rev = checkout_rev(root, os.path.relpath(os.path.realpath(path), os.path.realpath(root)), table)
    # The checkout's tests/MANIFEST, which pins a fetched record's files (a
    # row of several units attaches only to a collection that verified its
    # record against the same manifest; theorem_of_units).
    try:
        with open(os.path.join(root, "tests", "MANIFEST"), "rb") as f:
            manifest_bytes = f.read()
        manifest_text = manifest_bytes.decode("utf-8")
    except (OSError, UnicodeDecodeError):
        manifest_text = None
    out = {}
    for r in rows:
        if r["kind"] == theoremrows.GENERAL:
            continue
        prog, file, names, ns, ast, proofs = (r["program"], r["file"], r["statements"], r["namespace"], r["ast"],
                                              r["proofs"])
        with open(os.path.join(root, file), encoding="utf-8") as f:
            text = f.read()
        spans = [(n, *statement_span(text, n, f"{file}", ns)) for n in names]
        stmts = [(n, lo, hi) for n, lo, hi, _ in spans]
        try:
            with open(os.path.join(root, ast), encoding="utf-8") as f:
                ast_text = f.read()
        except (OSError, UnicodeDecodeError):
            ast_text = None
        # Linked at a revision only if the statements, the table and the
        # program module are all that revision's.
        rev = (table_rev if table_rev and checkout_rev(root, file, text) == table_rev and ast_text is not None
               and checkout_rev(root, ast, ast_text) == table_rev else None)
        bench = programs_bench.get(prog)
        # The source the program module records (`Source: SHA  PATH`, the
        # path all of the rest of the line), normalized as collect.py's
        # display_path normalizes a repository source.
        srcm = re.search(r"^Source: ([0-9a-f]{64})  (.+)$", ast_text, re.M) if ast_text is not None else None
        cmdm = re.search(r"^    (lean-cc .*)$", ast_text, re.M) if ast_text is not None else None
        legacy = [m.group(i) for m, i in ((srcm, 2), (cmdm, 1)) if m and not encoded(m.group(i))]
        if legacy:
            raise DataError(f"{ast}: its metadata ({legacy[0]!r}) is not in theorem-ast.py's escaping (an older"
                            " generator's?); regenerate it with scripts/tracker/theorem-ast.py")
        src = os.path.normpath(uncomment(srcm.group(2))) if srcm else None
        src_sha = srcm.group(1) if srcm else None
        # The defines of the command it records (`    lean-cc ARGS`).
        try:
            defs = [x for x in shlex.split(uncomment(cmdm.group(1))) if x.startswith(("-D", "-U"))] if cmdm else None
        except ValueError:
            defs = None
        # A row of several units: its module's Unit blocks and Input lines
        # (units_header), and nothing for the one-unit match (theorem_of's
        # first case), which a module of several units never is.
        units = None
        if theoremrows.several_units(programs_rows.get(prog)):
            units = (units_header(ast_text, ast, programs_rows[prog], prog, manifest_text)
                     if ast_text is not None else None)
            src = src_sha = defs = None
        out[prog] = {"file": file, "ast": ast, "proofs": list(proofs), "rev": rev, "summary": r["summary"],
                     "statements": stmts, "fact": statement_body(text, spans[0][3], spans[0][2]),
                     "bench": bench, "src": src, "src_sha": src_sha, "defs": defs, "units": units}
    return out


# A module of several units' metadata (theorem-ast.py's units_module_text):
# each unit's block, and each input's line, the paths after their digests.
UNIT_BLOCK = re.compile(r"^Unit: ([A-Za-z_][A-Za-z0-9_]*)\n    (lean-cc .*)\nSource: ([0-9a-f]{64})  (.+)\n"
                        r"Document: [0-9a-f]{64}$", re.M)
INPUT_LINE = re.compile(r"^Input: ([0-9a-f]{64})  (.+)$", re.M)
RECORD_LINE = re.compile(r"^Record: ([0-9a-f]{64})  (.+)$", re.M)


def header_file(path):
    """The file a module of several units names (`repo/P`, this
    repository's P; `cache/R/P`, P in the fetched record R), as collect.py's
    `source` records it, ("repo", P) or ("record", R, P), P normalized (a
    root, `repo` or `cache/R`, being P "."); or None for any other
    spelling (absolute, empty, a '..' component)."""
    parts = path.split("/")
    if not path or os.path.isabs(path) or ".." in parts or "\0" in path:
        return None
    if parts[0] == "repo":
        return ("repo", os.path.normpath("/".join(parts[1:])))
    if parts[0] == "cache" and len(parts) >= 2 and parts[1] not in ("", "."):
        return ("record", parts[1], os.path.normpath("/".join(parts[2:])))
    return None


def built_file(x):
    """A file of a recorded build (collect.py's `source`: {"repo": P} or
    {"record": R, "path": P}, a source's also with its `unit`), as
    header_file gives it, or None if it is of neither kind."""
    if not isinstance(x, dict):
        return None
    keys = set(x) - {"unit"}
    # (source() gives a root itself the empty path, which normpath makes ".")
    if keys == {"repo"} and isinstance(x["repo"], str) and "\0" not in x["repo"]:
        return ("repo", os.path.normpath(x["repo"]))
    if (keys == {"record", "path"} and isinstance(x["record"], str) and isinstance(x["path"], str)
            and x["record"] not in ("", ".") and "\0" not in x["record"] + x["path"]):
        return ("record", x["record"], os.path.normpath(x["path"]))
    return None


def units_header(text, where, row, name="", manifest_text=None):
    """The metadata a module of several units records (theorem-ast.py's
    units_module_text), read back: {"srcs": [file], "shas": [sha256],
    "incs": [file], "defs": [define], "inputs": [file], "input_shas":
    [sha256], "manifest_sha256", "row"}, each file as header_file gives
    it, the units in link order, each unit's command `lean-cc -O1
    -std=gnu17 -I... -D/-U... -c -x c SRC` (SRC its Source line's path),
    the include directories and defines the same for every unit;
    `manifest_sha256` the digest of the checkout's tests/MANIFEST, whose
    text is `manifest_text`, and `row` the programs.toml row `row`'s
    (program `name`) fields a build is compared with (theorem_of_units).
    DataError if the module is not of that form; None if it is, but not
    the row's (theoremrows.units_recipe: its units, their constants,
    include directories, defines or inputs differ, or the row is
    refused), or, for a fetched record's row, its Record line is not the
    record's pin in `manifest_text` (theoremrows.record_pin: the module
    is of another pin of the record), or it is a module of one unit (the
    row's before it had several): a stale module no result attaches
    to."""
    def bad(why):
        return DataError(f"{where}: {why}; move the malformed module aside, then regenerate it with"
                         " scripts/tracker/theorem-ast.py")
    # A module of one unit (no Unit block, its one Source line), the row's
    # before it had several: stale.
    if not re.search(r"^Unit:", text, re.M) and len(re.findall(r"^Source: ", text, re.M)) == 1:
        return None
    blocks = UNIT_BLOCK.findall(text)
    if not blocks or len(blocks) != len(re.findall(r"^Unit: ", text, re.M)) \
            or len(blocks) != len(re.findall(r"^Source: ", text, re.M)):
        raise bad("its Unit blocks are not each a unit's command, Source and Document lines")
    srcs, shas, incs, defs = [], [], None, None
    for const, cmd, sha, path in blocks:
        if not (encoded(cmd) and encoded(path)):
            raise bad(f"its metadata ({const}) is not in theorem-ast.py's escaping")
        try:
            argv = shlex.split(uncomment(cmd))
        except ValueError:
            raise bad(f"the command of its unit {const} is not shell words") from None
        path = uncomment(path)
        if argv[:3] != ["lean-cc", "-O1", "-std=gnu17"] or argv[-4:] != ["-c", "-x", "c", path]:
            raise bad(f"the command of its unit {const} is not lean-cc -O1 -std=gnu17 ... -c -x c of its source")
        mid = argv[3:-4]
        k = 0
        while k < len(mid) and mid[k].startswith("-I"):
            k += 1
        u_incs = [header_file(x[2:]) for x in mid[:k]]
        u_defs = mid[k:]
        if None in u_incs or not all(theoremrows.MACRO_OPTION.fullmatch(d) for d in u_defs):
            raise bad(f"the command of its unit {const} has an argument that is no include directory of the"
                      " repository or cache, or no define")
        if incs is not None and (u_incs != incs or u_defs != defs):
            raise bad(f"its unit {const} has other include directories or defines than the first unit's")
        incs, defs = u_incs, u_defs
        f = header_file(path)
        if f is None:
            raise bad(f"the source of its unit {const} is not a file of the repository or of a record")
        srcs.append(f)
        shas.append(sha)
    ins = INPUT_LINE.findall(text)
    if len(ins) != len(re.findall(r"^Input:", text, re.M)) or not all(encoded(q) for _, q in ins):
        raise bad("its Input lines are not each a digest and a path")
    inputs = [header_file(uncomment(q)) for _, q in ins]
    if any(x is None or x[0] != "repo" for x in inputs):
        raise bad("an input it records is not a file of this repository")
    if len({x[1] for x in srcs + incs if x[0] == "record"}) > 1:
        raise bad("its units or include directories are in more than one record")
    # The module is the row's as programs.toml gives it now
    # (theoremrows.units_recipe, the rule theorem-ast.py checks it by): its
    # units (constants and files, in link order), include directories,
    # defines and inputs. A stale module (of an older row) is no theorem's
    # evidence: None, so no result attaches.
    try:
        rec = theoremrows.units_recipe(name, row)
    except ValueError:
        return None

    def file_of(base, path):
        if base == "repo":
            return ("repo", path)
        top, _, rest = path.partition("/")
        return ("record", top, os.path.normpath(rest) if rest else ".")
    pins = RECORD_LINE.findall(text)
    if len(pins) != len(re.findall(r"^Record:", text, re.M)) or not all(encoded(n) for _, n in pins):
        raise bad("its Record line is not a pin and a record's name")
    want_pin = (None if rec["record"] == "repo" or manifest_text is None
                else theoremrows.record_pin(manifest_text, rec["record"]))
    if rec["record"] == "repo":
        if pins:
            return None
    elif not (want_pin is not None and pins == [(want_pin, theoremrows.comment(rec["record"]))]):
        return None
    if ([c for c, *_ in blocks] != [c for c, _, _ in rec["units"]]
            or srcs != [file_of(b, q) for _, b, q in rec["units"]]
            or incs != [file_of(b, q) for b, q in rec["incs"]] or defs != rec["defs"]
            or inputs != [file_of(b, q) for b, q in rec["inputs"]]
            or any(x[0] == "record" and x[1] != rec["record"] for x in srcs + incs)):
        return None
    return {"srcs": srcs, "shas": shas, "incs": incs, "defs": defs, "inputs": inputs,
            "input_shas": [h for h, _ in ins],
            "manifest_sha256": (hashlib.sha256(manifest_text.encode("utf-8")).hexdigest()
                                if manifest_text is not None else None),
            "row": {"kind": row.get("kind"), "record": rec["record"],
                    "driver": ([("repo", os.path.normpath(x)) for x in row.get("repo_srcs", [])]
                               if row.get("driver_calls") else []),
                    "driver_calls": row.get("driver_calls"), "args": list(row.get("args", [])),
                    # A row with a standard input attaches to no result: its
                    # bytes are not compared here (fail closed).
                    "stdin": row.get("stdin"),
                    "unset_env": list(row.get("unset_env", [])),
                    "link": bool(row.get("link", False)), "run": bool(row.get("run", False))}}


def repo_recipe(b, t):
    """Whether the recorded build `b` (collect.py's `build`) is the plain
    recipe of the repository-source classic `t` (theorem-ast.py's
    repo_source): its one source this repository's file `t` records
    (collect.py's {"repo": path}), compiled with the defines `t` records
    and nothing else (include directories, FLAGS_STR, a generation step and
    a driver each recorded, and none) and linked with no extra link
    arguments (libc, for putchar, is the link's own). A row whose build was
    not recorded (its generation failed, or inputs were missing) has none."""
    if not isinstance(b, dict):
        return False
    srcs = b.get("sources")
    one = (isinstance(srcs, list) and len(srcs) == 1 and isinstance(srcs[0], dict)
           and isinstance(srcs[0].get("repo"), str) and os.path.normpath(srcs[0]["repo"]) == t.get("src"))
    return (one and b.get("defs") == t.get("defs") and b.get("incs") == [] and b.get("flags_str") is False
            and b.get("libs") == [] and b.get("gen") == [] and b.get("driver") == []
            and "driver_calls" in b and b["driver_calls"] is None)


def theorem_of(thms, p, results=None):
    """The theorem of the result program `p`: its name's row, if `p` was
    built from that program's workloads (programs.toml's `bench`), or, for
    program that is no workload, a classic built from this repository's
    file (`record` "repo", no workloads) by the plain recipe
    (`repo_recipe`), and its one unit is the source the theorem's module records, not another
    program given the same name (`collect.py --programs`) or a build of
    another source: the result's source digest and defines (collect.py
    records them) are the module's. A result without them shows none. A
    row of several units (theoremrows.several_units) matches only a
    result whose build is exactly the one its module records
    (theorem_of_units, given the results file `results` the result is
    from), never by the one-unit rule."""
    t = thms.get(p.get("name"))
    units = p.get("units")
    # A row whose program is no workload (theorem-ast.py's repository-source
    # classic) matches a result built from this repository's files with no
    # workload; a workload row only a result of its workloads. Either way
    # the result's recorded build is the plain one-unit recipe (repo_recipe:
    # no include directories, FLAGS_STR, libraries, generation step or
    # driver), so a result of an older workload definition with, say, an
    # extra -I has none.
    b = p.get("build")
    built = t is not None and ((t.get("bench") and p.get("bench") == t["bench"] and repo_recipe(b, t))
                               or (not t.get("bench") and p.get("bench") == [] and p.get("record") == "repo"
                                   and p.get("kind") == "classic" and repo_recipe(b, t)))
    ok = (built and t.get("src")
          and isinstance(units, list) and len(units) == 1 and isinstance(units[0], str)
          and os.path.normpath(units[0]) == t["src"]
          and t.get("src_sha") and p.get("unit_sha256") == [t["src_sha"]]
          and t.get("defs") is not None and p.get("defs") == t["defs"]
          # A result whose defines were redacted for publication (a host
          # path in one) has no identity to compare: no theorem. Only a
          # result that records it was not (`defs_redacted` false) has
          # one; an older result, without the field, has none.
          and p.get("defs_redacted") is False)
    return t if ok or (t is not None and theorem_of_units(t, p, results)) else None


def theorem_of_units(t, p, results):
    """Whether the result `p` is a build of the row of several units `t`
    (load_theorems' `units`, from its program module): a result of no
    workload, of the row's record and kind, whose recorded build
    (collect.py's `build`) is exactly the module's: its sources the
    module's units in link order, with the module's digests
    (`unit_sha256`); its include directories and defines (the build's and
    the result's, not redacted) the module's commands'; its inputs the
    module's Input lines, with their digests (`input_sha256`); its driver
    the row's repo_srcs; no FLAGS_STR, libraries, generation step or
    redacted argument; and its run the row's (link, run, args, stdin,
    unset_env; a row with a standard input attaches to none). A row of a
    fetched record's files attaches only if the results file says
    bench/fetch.sh verified the cached inputs before and after the builds
    (`inputs_checked`) against the manifest this checkout has
    (`inputs.manifest_sha256`), which pins the record's headers too (the
    module records that pin: units_header). Its
    unit list (`units`) is its sources' (the page shows it). A result that
    does not record one of these (an older one, without `input_sha256`)
    has none."""
    u = t.get("units")
    b = p.get("build")
    if not (isinstance(u, dict) and isinstance(b, dict) and isinstance(results, dict)):
        return False
    row = u["row"]
    if row["stdin"] is not None:
        return False
    if row["record"] != "repo" and not (
            results.get("inputs_checked") is True and isinstance(results.get("inputs"), dict)
            and u["manifest_sha256"] is not None
            and results["inputs"].get("manifest_sha256") == u["manifest_sha256"]):
        return False
    srcs, incs, ins = b.get("sources"), b.get("incs"), b.get("inputs")
    if not (isinstance(srcs, list) and isinstance(incs, list) and isinstance(ins, list)
            and isinstance(b.get("driver"), list)):
        return False
    return (p.get("bench") == [] and p.get("record") == row["record"] and p.get("kind") == row["kind"]
            and [built_file(x) for x in srcs] == u["srcs"]
            and all(isinstance(x.get("unit"), str) and x["unit"] for x in srcs)
            and p.get("units") == [x["unit"] for x in srcs]
            and p.get("unit_sha256") == u["shas"]
            and [built_file(x) for x in incs] == u["incs"]
            and b.get("defs") == u["defs"] and p.get("defs") == u["defs"] and p.get("defs_redacted") is False
            and [built_file(x) for x in ins] == u["inputs"] and p.get("input_sha256") == u["input_shas"]
            and [built_file(x) for x in b["driver"]] == row["driver"]
            and "driver_calls" in b and b["driver_calls"] == row["driver_calls"]
            and b.get("flags_str") is False and b.get("libs") == [] and b.get("gen") == []
            and "gen_root" in b and b["gen_root"] is None and b.get("gen_inputs") == [] and b.get("redacted") == []
            and b.get("link") is row["link"] and b.get("run") is row["run"] and b.get("args") == row["args"]
            # (Recorded as none: a build without the field, or with a file, has no theorem.)
            and "stdin" in b and b["stdin"] is None
            and b.get("unset_env") == row["unset_env"])


EXT_CHIP = {"current": "bg-success", "stale": "bg-warning", "failed": "bg-error", "unchecked": ""}


def load_externals(root=REPO, rev=None, externals=None, results=None, paths=None):
    """{program: [item]} of the rows of scripts/tracker/externals.toml
    (externalrows.load, with its checks; a bad table is a DataError), each
    item a row with its check record (`record`, or None) and its status
    (`status`, `why`). A row with no record, a record of another identity
    or a failed one has its status from the record alone
    (externalrows.status). A proved record is compared, as current or
    stale, only with the statement's golden file (tests/statement-deps/)
    as committed at the published revision `rev` (the results' commit, the
    full hash; None for none): the checkout `root` must be at that
    revision, with the file on disk its committed one. Otherwise the
    record is unchecked, so counted as unproved, with the reason. Git runs
    without the caller's GIT_* variables, which could point it at another
    repository. `externals`, `results` and `paths` (keyword arguments of
    externalrows.load) are for tests."""
    try:
        entries = (externalrows.load(**(paths or {})) if externals is None
                   else externalrows.load(externals, **(paths or {})))
        recs = externalrows.load_results(results or externalrows.RESULTS, entries)
    except (OSError, ValueError) as e:
        raise DataError(str(e)) from e
    genv = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}

    def git(*args):
        return subprocess.run(["git", "-C", root, *args], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                              env=genv, check=True).stdout
    # The checkout's commit, resolved once.
    try:
        head = git("rev-parse", "--verify", "HEAD^{commit}").decode().strip()
    except (OSError, subprocess.CalledProcessError, UnicodeDecodeError):
        head = None
    if head is not None and not REV.fullmatch(head):
        head = None
    out = {}
    for e in entries:
        rel = os.path.join("tests", "statement-deps", e["statement"] + ".txt")
        rec = recs.get(e["name"])
        grev = None
        if not externalrows.needs_listing(e, rec):
            st, why = externalrows.status(e, rec, None)
        elif not (isinstance(rev, str) and REV.fullmatch(rev)):
            st, why = "unchecked", "the results name no published revision to compare the check with"
        elif head is None or rev != head:
            st, why = "unchecked", (f"the generating checkout is at {head[:12] if head else 'no commit'}, not at the"
                                    " published revision, whose statement listing the check is compared with")
        else:
            try:
                blob = git("cat-file", "blob", f"{head}:{rel}") if git("ls-tree", head, "--", rel).strip() else None
            except (OSError, subprocess.CalledProcessError) as err:
                raise DataError(f"cannot read {rel} at {head[:12]}: {err}") from err
            try:
                with open(os.path.join(root, rel), "rb") as f:
                    disk = f.read()
            except (FileNotFoundError, IsADirectoryError):
                disk = None
            except OSError as err:
                raise DataError(f"cannot read {rel}: {err}") from err
            if disk != blob:
                st, why = "unchecked", "the statement listing in the generating checkout is not its committed file"
            else:
                st, why = externalrows.status(e, rec, blob)
                grev = head
        item = dict(e, record=rec, status=st, why=why, golden_rev=grev)
        for prog in e["programs"]:
            out.setdefault(prog, []).append(item)
    return out


def aedt(stamp):
    """A record's UTC time `YYYY-MM-DDTHH:MM:SSZ`, in Sydney time (AEDT or
    AEST), or UTC if this host has no time zone data."""
    import datetime
    t = datetime.datetime.strptime(stamp, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=datetime.timezone.utc)
    try:
        import zoneinfo
        loc = t.astimezone(zoneinfo.ZoneInfo("Australia/Sydney"))
    except Exception:  # no zoneinfo module or no tz data: UTC, said so
        return t.strftime("%Y-%m-%d %H:%M UTC")
    return loc.strftime("%Y-%m-%d %H:%M ") + (loc.tzname() or "")


def external_html(x, page=False):
    """An external theorem (load_externals' item): its summary, the
    theorem linked at the external repository's commit, and its status
    (externalrows.LABEL: "checked externally by the tracker" if current,
    else counted as unproved, never just "proved");
    on a program's page (`page`) also when and against which lvcc commit it
    was checked, its axioms and the status's reason."""
    st, rec = x["status"], x["record"]
    url = f'{x["repo"]}/blob/{x["commit"]}/{x["theorem_file"]}'
    short = x["repo"].rsplit("/", 1)[-1]
    chip = (f'<span class="tag {EXT_CHIP[st]}">{esc(externalrows.LABEL[st])}</span>'
            .replace('class="tag "', 'class="tag"'))
    head = (f'<br><span class="tag">external</span> <span class="summary">{esc(x["summary"])}</span>: '
            f'<a href="{esc(url)}"><code>{esc(x["theorem"])}</code></a> in {esc(short)}@'
            f'<code>{esc(x["commit"][:12])}</code> {chip}')
    if not page:
        return head
    more = []
    if rec is not None and st != "unchecked":
        lc = rec.get("lvcc_commit")
        more.append(f"checked {esc(aedt(rec['checked_at']))}"
                    + (f" against lvcc <code>{esc(lc[:12])}</code>" if lc else ""))
        if rec.get("axioms") and st != "failed":
            more.append("axioms: " + ", ".join(f"<code>{esc(a)}</code>" for a in rec["axioms"]))
    more.append(esc(x["why"]))
    more.append(f'target statement <code>{esc(x["statement"])}</code>, licence {esc(x["licence"])}')
    return head + '<br><span class="small">' + "; ".join(more) + "</span>"


def theorem_cell(t, results, repo, page=False, ext=()):
    """The Theorem column's cell: the row's summary (the fact, in words),
    linked to the C statement's lines at the revision published, if the
    lines were read at that revision (no link otherwise, and a note that
    the table is the generating checkout's, not the published revision's),
    and, if theorems.toml names no proofs, a note saying so (the page does
    not check them; tests/run.sh's theorems area does); a dash for a
    program with no theorem. On a program's page (`page`), also the C
    statement's text, each statement linked, the proofs named, and what
    the theorem is about. Then the external theorems shown with the
    program (`ext`, external_html), if any."""
    more = "".join(external_html(x, page) for x in ext)
    if t is None:
        return f'<td class="thm">{more}</td>' if more else "<td>—</td>"
    rev = results.get("commit")
    link = isinstance(rev, str) and REV.match(rev) and t.get("rev") is not None and t["rev"].startswith(rev)

    def url(lo, hi):
        return f'{esc(repo)}/blob/{esc(rev)}/{esc(t["file"])}#L{lo}-L{hi}'
    _, lo, hi = t["statements"][0]
    summary = (f'<a class="summary" href="{url(lo, hi)}">{esc(t["summary"])}</a>' if link
               else f'<span class="summary">{esc(t["summary"])}</span>')
    other = ""
    if not link:
        at = f'commit {esc(t["rev"][:12])}' if t.get("rev") else "an uncommitted file"
        other = (f' <span class="tag">read from {at} in the checkout that generated this page, not at the'
                 " published revision</span>")
    if not page:
        mark = "" if t["proofs"] else ' <span class="tag">no proof named yet</span>'
        return f'<td class="thm">{summary}{other}{mark}{more}</td>'
    parts = [f'<a href="{url(lo, hi)}"><code>{esc(n)}</code></a>' if link else f"<code>{esc(n)}</code>"
             for n, lo, hi in t["statements"]]
    fact = f'<br><code class="fact">{esc(t["fact"])}</code>' if t.get("fact") else ""
    if t["proofs"]:
        mark = ' <span class="tag">proofs named: ' + ", ".join(esc(n) for n in t["proofs"]) + "</span>"
    else:
        mark = ' <span class="tag">no proof named yet</span>'
    about = (f'<br>About the unit recorded in <code>{esc(t["ast"])}</code> (lean-cc -O1 on the host whose'
             " headers it lists), not this page's binaries.")
    return f'<td class="thm">{summary}{fact}<br>{" ".join(parts)}{other}{mark}{about}{more}</td>'


def program_html(p, results, bench, ubs, rs, repo, thm=None, ext=()):
    ctx = link_context(results, repo)
    comps = results.get("compilers", {})
    levels = results.get("levels", [])
    out = ['<p><a href="../index.html">&larr; all programs</a></p>']
    meta = [("Kind", p.get("kind")), ("lean-cc at -O1", {"ok": "compiles"}.get(program_status(p), program_status(p)))]
    if p.get("record") and p["record"] != "repo":
        meta.append(("Source", None))
    out.append('<table class="meta"><tbody>')
    for k, v in meta:
        if k == "Source":
            up = p.get("upstream")
            src = (f'<a href="{esc(up)}">{esc(up)}</a>' if isinstance(up, str) and up.startswith("https://")
                   else esc(up))
            v_html = (f"{src}, revision <code>{esc(p.get('revision'))}</code>, licence "
                      f"{esc(p.get('licence'))} (<code>tests/MANIFEST</code> record "
                      f"<code>[{esc(p['record'])}]</code>)")
            out.append(f"<tr><th>{esc(k)}</th><td>{v_html}</td></tr>")
        else:
            out.append(f"<tr><th>{esc(k)}</th><td>{esc(v)}</td></tr>")
    if p.get("record") == "repo":
        # The build's sources, as it classified them; else the units by name.
        srcs = (p.get("build") or {}).get("sources") if isinstance(p.get("build"), dict) else None
        units = (sources_html(srcs, row_context(ctx, p)) if isinstance(srcs, list) and srcs
                 else ", ".join(f"<code>{esc(u)}</code>" for u in p.get("units", [])))
        # "this repository" only where the build recorded every unit's origin as ours.
        ours = isinstance(srcs, list) and bool(srcs) and all("repo" in x for x in srcs)
        out.append(f"<tr><th>Source</th><td>{units}{' (this repository)' if ours else ''}</td></tr>")
    if p.get("bench"):
        out.append(f"<tr><th>Benchmark workloads</th><td>{esc(', '.join(p['bench']))}</td></tr>")
    elif p.get("bench_sized"):
        out.append("<tr><th>Bench-sized workloads</th><td>"
                   + "; ".join(f"{esc(x)} ({esc(sized_label(x))})" for x in p["bench_sized"])
                   + " (this row's own build is the source without them)</td></tr>")
    out.append(f"<tr><th>Units</th><td>{len(p.get('units', []))}</td></tr>")
    if thm is not None:
        out.append("<tr><th>Theorem</th>" + theorem_cell(thm, results, repo, page=True) + "</tr>")
    if ext:
        out.append("<tr><th>External theorem" + ("s" if len(ext) > 1 else "") + "</th>"
                   + theorem_cell(None, results, repo, page=True, ext=ext) + "</tr>")
    out.append("</tbody></table>")
    if p.get("missing"):
        # collect.py records a failed generation step as one entry,
        # "generated inputs (WHY)": that is not a missing download.
        gen_failed = [m for m in p["missing"] if str(m).startswith("generated inputs (")]
        unfetched = [m for m in p["missing"] if m not in gen_failed]
        if unfetched:
            out.append("<p>Inputs were not fetched when the results were collected: "
                       + esc(", ".join(map(str, unfetched))) + "</p>")
        if gen_failed:
            out.append("<p>The row's generation step failed when the results were collected: "
                       + esc(", ".join(map(str, gen_failed))) + "</p>")

    # Compile times.
    out.append("<h2>Compile time</h2><p>Sum over the units, each compiled separately with "
               "<code>-c</code>; only shown where every unit compiled.</p>")
    out.append('<table class="striped"><thead><tr><th>Compiler</th>'
               + "".join(f'<th class="num">{esc(lv)}</th>' for lv in levels) + "</tr></thead><tbody>")
    absent = []
    for comp in COMPILERS:
        if not comps.get(comp, {}).get("available"):
            absent.append(f"{esc(comp)}: {esc(comps.get(comp, {}).get('note', 'not available'))}")
            out.append(f"<tr><td>{esc(comp)}</td>" + '<td class="num">—</td>' * len(levels) + "</tr>")
            continue
        cells = []
        for lv in levels:
            r = p.get("results", {}).get(comp, {}).get(lv)
            if not r:
                cells.append('<td class="num">—</td>')
            elif r.get("status") == "ok":
                cells.append(f'<td class="num">{fmt_s(r.get("compile_seconds"))}</td>')
            else:
                cells.append(status_cell(r.get("status"), num=True))
        out.append(f"<tr><td>{esc(comp)}</td>{''.join(cells)}</tr>")
    out.append("</tbody></table>")
    if absent:
        out.append('<p class="small">Not available: ' + "; ".join(absent) + "</p>")
    def run_of(comp, lv):
        r = p.get("results", {}).get(comp, {}).get(lv)
        return r if isinstance(r, dict) and r.get("run") else None
    if any(run_of(c, lv) for c in COMPILERS for lv in levels):
        out.append(f"<h2>Host runtime</h2><p>Each run's output and exit status against gcc -O1's, "
                   f"and the median wall-clock time of the timed runs on the {esc(HOST_NOTE)}: "
                   "indicative only. A run whose output differs, or that times out, shows that "
                   "instead of a time.</p>")
        out.append('<table class="striped"><thead><tr><th>Compiler</th>'
                   + "".join(f'<th class="num">{esc(lv)}</th>' for lv in levels) + "</tr></thead><tbody>")
        for comp in COMPILERS:
            cells = []
            for lv in levels:
                r, m = run_of(comp, lv), htime(p, comp, lv)
                link = None
                if m is not None:
                    txt, link = fmt_s(m), f"#{HOST_ID}"
                elif r is None:
                    txt = "—"
                elif r["run"] in ("same", "reference") and isinstance(r.get("runtime"), dict):
                    txt = f"timed run {r['runtime'].get('failed') or 'failed'}"
                elif r["run"] == "unstable" and isinstance(r.get("runtime"), dict):
                    # gcc -O1, whose timed run failed: why it is no reference.
                    txt = f"unstable (timed run {r['runtime'].get('failed') or 'failed'})"
                else:
                    txt = r["run"]
                cells.append(f'<td class="num">{a_href(link, esc(txt))}</td>')
            out.append(f"<tr><td>{esc(comp)}</td>{''.join(cells)}</tr>")
        out.append("</tbody></table>")
        runs_n = sorted({len(r["runtime"].get("samples", [])) for c in COMPILERS
                         for r in p.get("results", {}).get(c, {}).values()
                         if isinstance(r, dict) and isinstance(r.get("runtime"), dict)
                         and r["runtime"].get("median") is not None})
        if runs_n:
            out.append(f'<p class="small">Timed runs per time shown: {esc(", ".join(map(str, runs_n)))}.</p>')
        out.append(host_measured_html(p, results, row_context(ctx, p)))

    # Runtimes.
    w = bench_workload(p)
    if w:
        out.append("<h2>Runtime and size</h2><p>From the benchmark protocol's results files "
                   "(<code>bench/run.py</code>). A median from a target-mode run is a protocol "
                   "measurement, valid only as far as the run met the protocol's conditions "
                   "(docs/BENCHMARKS.md), which this page does not check; a smoke-mode or other "
                   "median is labelled as such "
                   "(median wall-clock seconds; total loadable size in bytes).</p>")
        sized = bool(p.get("bench_sized")) and not p.get("bench")
        if sized:
            out.append("<p>This row's own build (above) is its source as the tracker compiles it; these are "
                       "bench-sized builds of the same source (bench/run.py's defines, arguments or input, named "
                       "with each), so their runtimes and ratios are of that build, not of this row's.</p>")
        for wl in shown_workloads(p):
            # The table's label only if every file shown records its build
            # (and, for a runtime, its arguments and input).
            shown_ok = all(recorded_as_table(f, wl, kind == "runtime") for key in bench
                           for kind in ("runtime", "size") for f in [bench_file(bench, key, kind, wl)] if f)
            out.append(f"<h3>{esc(wl)}" + (f" ({esc(sized_label(wl) if shown_ok else OTHER_BUILD_LABEL)})"
                                           if sized else "") + "</h3>")
            out.append('<table class="striped"><thead><tr><th>Compiler</th>'
                       + "".join(f'<th class="num">{esc(lv)}</th>' for lv in RUN_LEVELS + ["-Os"])
                       + "</tr></thead><tbody>")
            for comp in COMPILERS:
                cells = []
                for lv in RUN_LEVELS + ["-Os"]:
                    m, s = median(bench, (comp, lv), wl), size(bench, (comp, lv), wl)
                    # Only a target-mode median is a protocol measurement.
                    mode = (bench_file(bench, (comp, lv), "runtime", wl) or {}).get("protocol", {}).get("mode")
                    mt = (fmt_s(m) + ("" if mode == "target" else f" ({mode or 'mode not recorded'}, not protocol-grade)")
                          if m else None)
                    # The time links to what was measured; the size stays text.
                    parts = ([a_href(f"#{BENCH_ID}-{wl}", esc(mt))] if mt else []) + ([esc(f"{s} B")] if s else [])
                    cells.append(f'<td class="num">{" / ".join(parts) or "—"}</td>')
                out.append(f"<tr><td>{esc(comp)}</td>{''.join(cells)}</tr>")
            out.append("</tbody></table>")
            if any(k[0] == "lean-cc" for k in bench):
                # lean-cc -O1 against each baseline level (the index shows
                # the -O1 runtimes only).
                out.append('<table class="striped"><thead><tr><th>lean-cc -O1 against</th>'
                           + "".join(f'<th class="num">{esc(lv)}</th>' for lv in RUN_LEVELS + ["-Os"])
                           + "</tr></thead><tbody>")
                for label, comp, timed in (("gcc runtime", "gcc", True), ("clang runtime", "clang", True),
                                           ("gcc size", "gcc", False)):
                    cells = []
                    for lv in RUN_LEVELS + ["-Os"]:
                        offered = ((comp, lv), timed) in offered_pairs()
                        r = bench_ratio(bench, ("lean-cc", "-O1"), (comp, lv), wl, timed) if offered else None
                        txt = fmt_ratio(r) if offered else ""
                        if r is not None:
                            txt = (a_href(f"#{BENCH_ID}-{wl}", txt) if timed else txt) + grade_mark(
                                ratio_grade(bench, ("lean-cc", "-O1"), (comp, lv), wl, timed), PROGRAM_FILES_ID)
                        cells.append(f'<td class="num">{txt}</td>')
                    out.append(f"<tr><td>{esc(label)}</td>{''.join(cells)}</tr>")
                out.append("</tbody></table>")
        prov = []
        for wl in shown_workloads(p):
            for key in sorted(bench):
                for kind in ("runtime", "size"):
                    b = bench_file(bench, key, kind, wl)
                    if b is not None:
                        state = "" if measured(b, wl) else " (recorded as failed)"
                        prov.append(f"<li>{esc(wl)}, {esc(kind)}, {esc(key[0])} {esc(key[1])}: "
                                    f"<code>{esc(b.get('_file'))}</code>{esc(state)}, {esc(provenance(b))}, "
                                    f"{origin_html(b, repo)}</li>")
        if prov:
            out.append(f'<p class="small" id="{PROGRAM_FILES_ID}">Results files read (a ratio from a file that does '
                       "not record GCC's search-path variables removed is marked †, and a runtime ratio from a file "
                       "whose host was not quiet or not the pinned machine, or with a noisy runtime):</p>"
                       '<ul class="small">' + "".join(prov) + "</ul>")
        out.append(bench_measured_html(p, bench, results, ctx))
        if any(k[0] == "lean-cc" for k in bench):
            probs = []
            for wl in shown_workloads(p):
                absent = []
                for base, timed in offered_pairs():
                    why = pair_problem(bench, ("lean-cc", "-O1"), base, wl, timed)
                    metric = "runtime" if timed else "size"
                    if why == f"no {base[0]} {base[1]} {metric} measurement of the workload":
                        absent.append(f"{base[0]} {base[1]} ({metric})")  # lean-cc measured, no baseline
                    elif why and why != "no results":
                        probs.append(f"<li>{esc(wl)}: lean-cc -O1 against {esc(base[0])} {esc(base[1])} "
                                     f"({metric}): {esc(why)}</li>")
                if absent:
                    probs.append(f"<li>{esc(wl)}: lean-cc -O1 measured, but no baseline measurement of "
                                 f"{esc(', '.join(absent))}</li>")
            if probs:
                out.append('<p class="small">Not compared:</p><ul class="small">' + "".join(probs) + "</ul>")

    # Reasons.
    if rs:
        # One diagnostic can be under two unblockers (classify_all): the
        # total counts the row's diagnostics, not their placements.
        total = p.get("diagnostics_total", sum(d.get("repeats", 1) for d in p.get("diagnostics", [])))
        out.append(f"<h2>Why lean-cc refuses it</h2><p>{esc(total)} diagnostics at -O1, by unblocker.</p>")
        for u in sorted(rs, key=lambda u: ub_order(ubs, u)):
            ub = ubs[u]
            out.append(f'<h3><span class="tag">{esc(u)}</span> {esc(ub["title"])}</h3>'
                       f"<p class=\"small\">{ub_links(repo, ub)}</p>")
            out.append('<table class="striped"><thead><tr><th>Code</th><th>Reason</th><th class="num">Count</th>'
                       "<th>First locations</th></tr></thead><tbody>")
            for (code, msg), ds in sorted(rs[u].items(), key=lambda kv: -len(kv[1])):
                locs = []
                for d in ds[:5]:
                    if d.get("file") is not None:
                        locs.append(f"<code>{esc(location(d))}</code>")
                more = f" and {len(ds) - 5} more" if len(ds) > 5 else ""
                n = sum(d.get("repeats", 1) for d in ds)
                out.append(f"<tr><td><code>{esc(code or '—')}</code></td><td class=\"wrap\">{esc(msg)}</td>"
                           f'<td class="num">{n}</td><td class="wrap">{"<br>".join(locs)}{esc(more)}</td></tr>')
            out.append("</tbody></table>")
    if program_status(p) != "refused" and p.get("diagnostics"):
        ds = sorted(p["diagnostics"], key=lambda d: not d.get("failure"))
        shown = ds[:MAX_SHOWN_DIAGS]
        more = (f" The first {len(shown)} of {len(ds)} are shown, the failures first."
                if len(ds) > len(shown) else "")
        out.append("<h2>Diagnostics</h2><p>lean-cc failed rather than refused this program, so these "
                   f"count towards no unblocker. A failure (a bug report, a missing include, a limit) "
                   f"is marked as such.{esc(more)}</p>")
        out.append('<table class="striped"><thead><tr><th>Code</th><th>Message</th><th>Location</th>'
                   "</tr></thead><tbody>")
        for d in shown:
            loc = location(d)
            mark = '<span class="tag bg-warning">failure</span> ' if d.get("failure") else ""
            out.append(f"<tr><td>{mark}<code>{esc(d.get('code'))}</code></td>"
                       f"<td class=\"wrap\">{esc(d.get('message'))}</td><td><code>{esc(loc)}</code></td></tr>")
        out.append("</tbody></table>")
    if p.get("other_errors"):
        out.append("<h2>Other messages</h2><pre>" + esc("\n".join(p["other_errors"])) + "</pre>")
    return page(f"{p.get('title', p['name'])} · lean-cc software tracker", "\n".join(out), "../",
                results, repo)


def sized_row(p, sized):
    """Whether collected row P is the row SIZED (load_bench_sized) links
    bench-sized workloads to: of its name, no workload of its own (bench),
    record repo, and its one recorded unit those workloads' one repository
    source."""
    ws = sized.get(p.get("name")) or []
    units = p.get("units")
    return (bool(ws) and not p.get("bench") and p.get("record") == "repo"
            and isinstance(units, list) and len(units) == 1 and isinstance(units[0], str)
            and all(os.path.normpath(units[0]) == sized_source(w) for w in ws))


def generate(results, bench, ubs, rules, out_dir, repo=REPO_URL, thms=None, sized=None, exts=None):
    if not URL.fullmatch(repo):
        raise DataError(f"bad --repo-url {repo!r}")
    if thms is None:
        thms = load_theorems()
    if exts is None:
        exts = load_externals(rev=results.get("commit"))
    # Every demo row is checked (a DataError) before it is analysed and
    # before any page is written, so a bad one leaves an earlier site as
    # it was.
    check_witness_rows(results, ubs)
    check_build_rows(results)
    # The rows' bench-sized workloads (programs.toml), shown with a row
    # whose own build is no workload.
    sized = load_bench_sized() if sized is None else sized
    results = dict(results, programs=[dict(p, bench_sized=sized[p["name"]]) if sized_row(p, sized) else p
                                      for p in results.get("programs", [])])
    per_prog, ustats, rstats = analyse(results, ubs, rules)
    os.makedirs(os.path.join(out_dir, "p"), exist_ok=True)
    os.makedirs(os.path.join(out_dir, "static"), exist_ok=True)
    for f in STATIC:
        shutil.copyfile(os.path.join(HERE, "static", f), os.path.join(out_dir, "static", f))
    # The Apache License 2.0, under which the adapted stylesheet (and this
    # repository) is distributed.
    shutil.copyfile(os.path.join(REPO, "LICENSE"), os.path.join(out_dir, "static", "LICENSE-Apache-2.0.txt"))
    with open(os.path.join(out_dir, "index.html"), "w", encoding="utf-8") as f:
        f.write(index_html(results, bench, ubs, per_prog, ustats, rstats, repo, thms, exts))
    for p in results.get("programs", []):
        with open(os.path.join(out_dir, "p", p["name"] + ".html"), "w", encoding="utf-8") as f:
            f.write(program_html(p, results, bench, ubs, per_prog.get(p["name"], {}), repo,
                                 theorem_of(thms, p, results), exts.get(p["name"], ())))
    # GitHub Pages: serve the files as they are (no Jekyll).
    open(os.path.join(out_dir, ".nojekyll"), "w").close()


def main(argv=None):
    ap = argparse.ArgumentParser(prog="generate.py", allow_abbrev=False)
    ap.add_argument("--results", required=True)
    ap.add_argument("--bench", nargs="*", default=[])
    ap.add_argument("--unblockers", default=os.path.join(HERE, "unblockers.toml"))
    ap.add_argument("--repo-url", default=REPO_URL)
    ap.add_argument("--out", required=True)
    ap.add_argument("--check-witnesses", action="store_true",
                    help="exit 3 (after writing the pages) if an unblocker that blocks some program "
                         "is the only blocker of none, or an only-blocker demo in the results is off target")
    a = ap.parse_args(argv)
    try:
        results = load_results(a.results)
        bench = load_bench(a.bench)
        ubs, rules = load_unblockers(a.unblockers)
        generate(results, bench, ubs, rules, a.out, a.repo_url)
    except (DataError, OSError, ValueError) as e:
        print(f"generate: {e}", file=sys.stderr)
        return 1
    print(f"generate: wrote {a.out}/index.html and {len(results.get('programs', []))} program pages")
    if a.check_witnesses:
        per_prog, ustats, _ = analyse(results, ubs, rules)
        flagged, off = unwitnessed(ustats), off_target(results, per_prog, ubs)
        if flagged:
            # One summary line; the page names them.
            one = len(flagged) == 1
            print(f"generate: {len(flagged)} unblocker{'' if one else 's'} {'blocks' if one else 'block'} programs "
                  f"but {'is' if one else 'are'} the only blocker of none (flagged on the page)", file=sys.stderr)
        if off:
            print(f"generate: {len(off)} only-blocker demo{'s are' if len(off) != 1 else ' is'} off target "
                  "(named on the page)", file=sys.stderr)
        if flagged or off:
            return 3
    return 0


if __name__ == "__main__":
    sys.exit(main())
