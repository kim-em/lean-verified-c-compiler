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
              [--repo-url URL]
"""
import argparse
import html
import json
import os
import re
import shutil
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -I omits it
import tomlsubset  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
REPO_URL = "https://github.com/kim-em/lean-verified-c-compiler"
RESULTS_SCHEMA = "lvcc-tracker-results/1"
BENCH_SCHEMA = "lvcc-bench-results/1"
NAME = re.compile(r"^[a-z0-9][a-z0-9-]*$")
URL = re.compile(r"^https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$")
COMPILERS = ["lean-cc", "gcc", "clang"]
RUN_LEVELS = ["-O0", "-O1", "-O2", "-O3"]
MAX_SHOWN_DIAGS = 50
STATIC = ["chota.min.css", "style.css", "tracker.css", "LICENSE-chota.txt", "banner.webp"]
# An identifier in quotes, in a diagnostic: masked when reasons are
# grouped, so that "function 'printf' is variadic" and "function 'scanf'
# is variadic" are one reason. Quoted types ('pointer to const char')
# contain spaces and are kept.
# The quoted parts of a diagnostic ('pointer to const char'), paired from
# the left.
QUOTED = re.compile(r"'([^']*)'")
QUOTED_IDENT = re.compile(r"'[A-Za-z_$][A-Za-z0-9_$.]*'")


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
        if not isinstance(n, str) or not NAME.match(n) or n in seen:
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
        for k in ("prs", "issues"):
            if not all(isinstance(n, int) and not isinstance(n, bool) and n > 0 for n in u.get(k, [])):
                raise DataError(f"{path}: {uid}: {k} must be positive integers")
        if not isinstance(u.get("order"), int):
            raise DataError(f"{path}: {uid}: order must be an integer")
        if u.get("plan") and not re.match(r"^[a-z0-9-]+$", u["plan"]):
            raise DataError(f"{path}: {uid}: plan must be a heading slug")
        ubs[uid] = u
    rules = []
    for r in t.get("rule", []):
        if r.get("unblocker") not in ubs:
            raise DataError(f"{path}: rule for {r.get('code')!r}: unknown unblocker {r.get('unblocker')!r}")
        rules.append(dict(code=r["code"], match=re.compile(r["match"]) if r.get("match") else None,
                          quoted=re.compile(r["quoted"]) if r.get("quoted") else None,
                          unblocker=r["unblocker"]))
    if "unclassified" not in ubs:
        raise DataError(f"{path}: no 'unclassified' unblocker")
    return ubs, rules


def classify(code, message, rules):
    """The unblocker id of the diagnostic CODE/MESSAGE: the first rule that fits."""
    if not code:
        return "unclassified"
    for r in rules:
        c = r["code"]
        fits = (c == "*" or c == code or
                (c.endswith(".*") and code.startswith(c[:-1])))
        if not fits or (r["match"] is not None and not r["match"].search(message)):
            continue
        if r["quoted"] is not None and not any(r["quoted"].search(q) for q in QUOTED.findall(message)):
            continue
        return r["unblocker"]
    return "unclassified"


# An optimisation option: -O, -O<digits>, -Os, -Oz, -Og, -Ofast (not
# Clang's -ObjC or -ObjC++, which select a language).
OPT = re.compile(r"^-O([0-9]+|s|z|g|fast)?$")


def opt_level(f):
    """The -O option F is, or None: an OPT, or GCC's and Clang's long
    spellings of one (`--optimize` is -O, `--optimize=fast` -Ofast)."""
    if not isinstance(f, str):
        return None
    if f == "--optimize":
        f = "-O"
    elif f.startswith("--optimize="):
        f = "-O" + f[len("--optimize="):]
    return f if OPT.match(f) else None
# Options that take an operand in GCC's driver but not in Clang's, which
# ignores them (`clang -O1 -dumpbase -O2` compiles at -O2): a Clang run
# with one is not labelled, since its level depends on which reading holds.
GCC_ONLY_OPERAND_OPTS = {"-dumpbase", "-dumpbase-ext", "-dumpdir", "-aux-info"}
# Options that take an operand in Clang's driver but not in GCC's, which
# may read them as a joined option (`gcc -O0 -isystem-after -O2` is
# `-isystem -after` and a real -O2; `-include-pch` is `-include -pch`) or
# reject them: a GCC run with one is not labelled, as above.
CLANG_ONLY_OPERAND_OPTS = {"--config", "--config-system-dir", "--config-user-dir", "-iframework",
                           "-iframeworkwithsysroot", "-isystem-after", "-iwithsysroot", "-cxx-isystem",
                           "-target", "-arch", "-fdebug-compilation-dir", "-ivfsoverlay", "-include-pch",
                           "-MJ", "-serialize-diagnostics", "-Xopenmp-target", "-Xcuda-ptxas",
                           "-Xcuda-fatbinary", "-Xclang", "-mllvm", "-F"}
# GCC options whose operand is the next argument, so that an operand that
# looks like a flag (`-Xlinker -O`, `-o -O1`) is not read as one.
# The options whose operand may be the next argument: the driver's
# (Driver/Args.lean: cppJoinable, cppSeparate, its link and dependency
# options, -B, --sysroot, -x, -o) and GCC's other common ones.
OPERAND_OPTS = {"-o", "-x", "-I", "-D", "-U", "-L", "-l", "-B", "--sysroot", "-include", "-imacros",
                "-isystem", "-iquote", "-idirafter", "-iprefix", "-iwithprefix", "-iwithprefixbefore",
                "-isysroot", "-imultilib", "-MF", "-MT", "-MQ", "-T", "-Xlinker", "-Xassembler", "-Xclang", "-mllvm",
                "-Xpreprocessor", "-aux-info", "--config", "--config-system-dir", "--config-user-dir", "-dumpbase", "-dumpbase-ext", "-dumpdir",
                # GCC's long spellings and Clang's others.
                "--include-directory", "--include-directory-after", "--include-prefix",
                "--include-with-prefix", "--include-with-prefix-before", "--include", "--imacros",
                "--define-macro", "--undefine-macro", "--library-directory", "--output", "--language",
                "--prefix", "--dump", "--assert", "-A", "-F", "-iframework", "-iframeworkwithsysroot",
                "-isystem-after", "-iwithsysroot", "-cxx-isystem", "-target", "-arch", "-fdebug-compilation-dir", "-ivfsoverlay", "-include-pch", "-MJ", "-serialize-diagnostics",
                "-Xopenmp-target", "-Xcuda-ptxas", "-Xcuda-fatbinary", "-u", "-z", "-e", "--param"}
# Clang frontend (cc1) options, given with -Xclang, that take the next
# argument as their operand.
CC1_OPERAND_OPTS = {"-main-file-name", "-o", "-x", "-I", "-D", "-U", "-include", "-isystem", "-triple",
                    "-target-cpu", "-target-feature", "-target-abi", "-mllvm", "-load", "-plugin",
                    "-add-plugin", "-dependency-file", "-MT", "-MQ", "-fdebug-compilation-dir",
                    "-coverage-notes-file", "-coverage-data-file", "-resource-dir", "-isysroot",
                    "-internal-isystem", "-internal-externc-isystem", "-dwarf-debug-flags", "-split-dwarf-file",
                    "-stack-protector", "-mrelocation-model", "-pic-level", "-mframe-pointer"}
# Options spelt with a joined qualifier that still take the next argument
# (Clang's -Xopenmp-target=TRIPLE ARG, -Xarch_ARCH ARG).
OPERAND_PREFIXES = ("-Xopenmp-target=", "-Xarch_")


def driver_args(flags):
    """FLAGS as the driver reads them: (option, its operand or None) for
    each, an option of OPERAND_OPTS (or OPERAND_PREFIXES) taking the next
    argument, so that an operand (`-I --config`) is never read as an
    option."""
    fl = flags if isinstance(flags, list) else []
    out, i = [], 0
    while i < len(fl):
        f = fl[i]
        if isinstance(f, str) and (f in OPERAND_OPTS or f.startswith(OPERAND_PREFIXES)) and i + 1 < len(fl):
            out.append((f, fl[i + 1]))
            i += 2
        else:
            out.append((f, None))
            i += 1
    return out


def option_file(flags):
    """Whether FLAGS load options from a file whose contents the results
    file does not record: Clang's `--config FILE` / `--config=FILE`, or a
    response file forwarded to another tool (`-Wp,@FILE`, `-Wa,@FILE`,
    `-Wl,@FILE`, `-Xpreprocessor @FILE`, `-Xassembler @FILE`, `-Xlinker
    @FILE`: Clang's driver reads `-Wp,@FILE` itself, so its options, an -O
    among them, apply to the compilation), read as the driver reads its
    arguments (driver_args)."""
    return any(isinstance(f, str)
               and (f in ("--config", "--config-system-dir", "--config-user-dir")
                    or f.startswith(("--config=", "--config-system-dir=", "--config-user-dir="))
                    or (re.match(r"-W[a-z],", f) is not None
                        and any(w.startswith("@") for w in f[4:].split(",")))
                    or (f in ("-Xlinker", "-Xpreprocessor", "-Xassembler")
                        and isinstance(v, str) and v.startswith("@")))
               for f, v in driver_args(flags))


def response_file(flags):
    """Whether FLAGS name a response file (`@FILE`, in any position: GCC,
    Clang and lean-cc expand response files before they parse options, so
    even an option's operand may be one): the compiler reads more arguments
    from it, which the results file does not record."""
    return isinstance(flags, list) and any(isinstance(f, str) and f.startswith("@") for f in flags)


def forwarded_level(flags):
    """Whether FLAGS forward an -O option to Clang's frontend, to one of
    its compilations (`-Xclang -O3`, `-Xarch_host -O3`, `-Xopenmp-target
    -O3`) or to the preprocessor (`-Xpreprocessor -O3`, `-Wp,-O3`), which may override the driver's level; such a run's level is
    not known from the driver's options alone. The arguments are read as
    the driver reads them (driver_args), so `-I -Xclang -O3` is an include
    directory and a real -O3, not a forwarded one."""
    pairs = driver_args(flags)
    if any(isinstance(f, str) and (f.startswith(("-Xarch_", "-Xopenmp-target")) or f == "-Xpreprocessor")
           and opt_level(v) for f, v in pairs):
        return True
    # GCC's and Clang's preprocessor options reach the compilation proper
    # (GCC's cc1 preprocesses and compiles in one): `-Xpreprocessor -O3`
    # and `-Wp,-O3` set its level.
    if any(isinstance(f, str) and f.startswith("-Wp,") and any(opt_level(w) for w in f[4:].split(","))
           for f, _ in pairs):
        return True
    # The frontend's own arguments, in order, read as the frontend reads
    # them: an option of CC1_OPERAND_OPTS takes the next as its operand
    # (`-Xclang -main-file-name -Xclang -O` names a file `-O`).
    cc1 = [v for f, v in pairs if f == "-Xclang" and isinstance(v, str)]
    skip = False
    for f in cc1:
        if skip:
            skip = False
        elif f in CC1_OPERAND_OPTS:
            skip = True
        elif opt_level(f):
            return True
    return False


def split_flags(flags):
    """(the last -O option or None, the other arguments) of FLAGS, reading
    each operand of OPERAND_OPTS as part of its option."""
    level, rest, skip = None, [], False
    for f in flags:
        if not isinstance(f, str):
            rest.append(f)
        elif skip:
            rest.append(f)
            skip = False
        elif f in OPERAND_OPTS or f.startswith(OPERAND_PREFIXES):
            rest.append(f)
            skip = True
        elif opt_level(f):
            level = opt_level(f)
        else:
            rest.append(f)
    return level, rest
SHOWN_LEVELS = {"-O0", "-O1", "-O2", "-O3", "-Os"}


def bench_key(b):
    """(compiler, level) of a bench/run.py results file, or None if the
    compiler is not one the page shows, its command is not a single program
    (cc_argv), or the optimisation mode is not one of its levels (-Og,
    -Ofast, -Oz). No -O flag is -O0, and -O is -O1,
    as in GCC; the last -O flag wins."""
    argv = b.get("cc_argv")
    if not isinstance(argv, list) or len(argv) != 1:
        return None  # flags given in --cc are not in cflags, so unchecked (compare.py: no verdict)
    if any(response_file(b.get(k, [])) or option_file(b.get(k, [])) for k in ("cflags", "ldflags")):
        return None  # an @file's flags are not recorded, so neither its level nor its flags are known
    if forwarded_level(b.get("cflags", [])):
        return None  # -Xclang -O3 sets the frontend's level behind the driver's: not labelled
    cc = os.path.basename(str(b.get("cc", "")))
    ver = str(b.get("cc_version", ""))
    if "lean-cc" in cc or ver.startswith("lean-cc"):
        comp = "lean-cc"
    elif "clang" in cc or "clang" in ver:
        comp = "clang"
    elif "gcc" in cc or ver.startswith("gcc"):
        comp = "gcc"
    else:
        return None
    other_only = {"clang": GCC_ONLY_OPERAND_OPTS, "gcc": CLANG_ONLY_OPERAND_OPTS}.get(comp, set())
    if any(f in other_only for k in ("cflags", "ldflags") for f in b.get(k, []) if isinstance(f, str)):
        return None  # the two drivers read the arguments after it differently
    opt, _ = split_flags(b.get("cflags", []))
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
        if not isinstance(b, dict) or b.get("schema") != BENCH_SCHEMA:
            raise DataError(f"{path}: not a {BENCH_SCHEMA} file")
        key = bench_key(b)
        if key is None:
            continue
        b["_file"] = os.path.basename(path)
        slot = out.setdefault(key, {"runtime": [], "size": []})
        slot["size"].append(b)
        if not b.get("protocol", {}).get("size_only"):
            slot["runtime"].append(b)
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
    the page varies on purpose."""
    return split_flags(b.get("cflags", []))[1], b.get("ldflags", [])


def pair_problem(bench, new_key, base_key, workload, timed):
    """Why WORKLOAD's measurement under NEW_KEY cannot be compared with
    BASE_KEY's (None if it can): both files must be of one protocol
    version, with the same inputs, the same flags apart from the -O level,
    the same build of the workload, and the same recorded OS and C library
    release; a runtime also needs target mode, the same arguments and the
    same recorded host."""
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
    if pa.get("inputs") is None or pa.get("inputs") != pb.get("inputs"):
        return "different inputs (re-measure the baselines with the same tests/MANIFEST)"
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
    return None


def offered_pairs():
    """The (baseline, timed) comparisons the programs table shows."""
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


# --- Analysis ------------------------------------------------------------

def norm(message):
    return QUOTED_IDENT.sub("'…'", message)


def program_status(p):
    if p.get("missing"):
        return "missing"
    r = p.get("results", {}).get("lean-cc", {}).get("-O1")
    return r.get("status", "error") if r else "missing"


def reasons(p, rules):
    """{unblocker: {(code, normalised message): [diagnostics]}} of P."""
    out = {}
    for d in p.get("diagnostics", []):
        u = classify(d.get("code"), d.get("message", ""), rules)
        out.setdefault(u, {}).setdefault((d.get("code"), norm(d.get("message", ""))), []).append(d)
    if program_status(p) != "refused":
        # An error or a failed link is not a refusal: its messages are shown
        # on its page, and it adds nothing to the refusal tables.
        return {}
    if not out:
        out["unclassified"] = {(None, "refused without a diagnostic code"): []}
    return out


def analyse(results, ubs, rules):
    per_prog = {p["name"]: reasons(p, rules) for p in results.get("programs", [])}
    ustats = {u: dict(programs=set(), only=set(), diags=0, codes=set()) for u in ubs}
    rstats = {}
    for name, rs in per_prog.items():
        for u, groups in rs.items():
            s = ustats[u]
            s["programs"].add(name)
            if len(rs) == 1:
                s["only"].add(name)
            for (code, msg), ds in groups.items():
                n = sum(d.get("repeats", 1) for d in ds)
                s["diags"] += n
                if code:
                    s["codes"].add(code)
                r = rstats.setdefault((code, msg), dict(unblocker=u, programs=set(), count=0))
                r["programs"].add(name)
                r["count"] += n
    return per_prog, ustats, rstats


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


def ub_links(repo, u):
    parts = []
    if u.get("plan"):
        label = "PLAN.md" + (f", milestone {u['milestone']}" if u.get("milestone") else "")
        parts.append(f'<a href="{esc(repo)}/blob/main/PLAN.md#{esc(u["plan"])}">{esc(label)}</a>')
    if u.get("prs"):
        parts.append("PRs " + ", ".join(link_pr(repo, n) for n in u["prs"]))
    if u.get("issues"):
        parts.append("issues " + ", ".join(link_issue(repo, n) for n in u["issues"]))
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
    return f"{x * 1000:.0f} ms" if x < 1 else f"{x:.2f} s"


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


def bench_workload(p):
    b = p.get("bench") or []
    return b[0] if b else None


KIND_LABEL = {"benchmark": "benchmark", "software": "software", "classic": "classic"}
KIND_ORDER = {"benchmark": 0, "software": 1, "classic": 2}


def program_groups(progs, per_prog, ubs):
    """The rows of the programs table, in groups: the programs lean-cc
    compiles first; then the refused ones, roughly in the order they will
    compile (by the latest unblocker each waits for, then by how many it
    waits for); then those not collected or failing otherwise. Within a
    group, and for ties, the order of programs.toml by kind is kept."""
    pos = {p["name"]: (KIND_ORDER.get(p.get("kind"), 9), i) for i, p in enumerate(progs)}
    ok = [p for p in progs if program_status(p) == "ok"]
    refused = [p for p in progs if program_status(p) == "refused"]
    other = [p for p in progs if program_status(p) not in ("ok", "refused")]

    def when(p):
        us = per_prog.get(p["name"], {})
        latest = max((ubs[u]["order"] for u in us), default=0)
        return (latest, len(us), pos[p["name"]])
    groups = [("Compiles", sorted(ok, key=lambda p: pos[p["name"]])),
              ("Refused, roughly in the order they will compile", sorted(refused, key=when)),
              ("Not collected, or failed otherwise", sorted(other, key=lambda p: pos[p["name"]]))]
    return [(label, g) for label, g in groups if g]


def index_html(results, bench, ubs, per_prog, ustats, rstats, repo):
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
               'reasons below, and each reason is mapped to the work that removes it.</p>')
    out.append(f'<p class="is-center"><span class="tag is-large bg-success">{n_ok} compile</span> '
               f'<span class="tag is-large bg-error">{n_ref} refused</span> '
               + (f'<span class="tag is-large bg-warning">{n_other} other</span> ' if n_other else "") +
               f'<span class="tag is-large">{len(progs)} programs</span></p>')
    tool = [f"<li>lean-cc: {esc(comps.get('lean-cc', {}).get('version') or 'unknown')}</li>",
            f"<li>gcc: {esc(comps.get('gcc', {}).get('version') or 'unknown')}</li>"]
    if clang_ok:
        tool.append(f"<li>clang: {esc(comps['clang'].get('version'))}</li>")
    else:
        tool.append("<li>clang: not available; the clang columns are empty ("
                    f"{esc(comps.get('clang', {}).get('note', 'not recorded'))})</li>")
    host = results.get("host", {})
    tool.append(f"<li>Compile times measured on: {esc(host.get('cpu_model'))}, "
                f"{esc(host.get('os'))}; each source compiled separately with <code>-c</code></li>")
    out.append('<details class="description"><summary>Toolchains and method</summary><ul>'
               + "".join(tool) + "<li>Runtimes and code sizes come from the benchmark harness's results files "
               f'(<a href="{esc(repo)}/blob/main/docs/BENCHMARKS.md">docs/BENCHMARKS.md</a>): '
               "median wall-clock time of lean-cc's <code>-O1</code> build against each baseline "
               "level, and total loadable size (PT_LOAD memsz). A ratio is shown only between files "
               "of the same protocol version, inputs and build; for runtimes also in target mode, "
               "with the same arguments, on the same host.</li>"
               "<li>Refusal reasons are lean-cc's diagnostics at <code>-O1</code>. The frontend and the "
               "intake check in stages, so a program can show only the reasons of the first stage "
               "that refuses it; more may appear once those are removed.</li></ul></details>")

    # Programs table. The runtime and size columns appear once there is a
    # lean-cc benchmark results file to compare; until then a note says so.
    perf = any(k[0] == "lean-cc" for k in bench)
    out.append("<h2>Programs</h2>")
    if not perf:
        out.append("<p>No lean-cc benchmark results yet, so there are no benchmark-protocol runtime "
                   "or code-size columns; each benchmark's page shows its gcc baselines.</p>")
    host = any(htime(p, "lean-cc", "-O1") is not None for p in progs)
    if host:
        out.append(f"<p>Host runtime: lean-cc -O1 against gcc -O1 and clang -O1, median of the timed "
                   f"runs on the {esc(HOST_NOTE)}; benchmark-protocol numbers, where they exist, "
                   "are in the runtime columns and on the program pages.</p>")
    head2 = '<th class="num">gcc</th><th class="num">clang</th>'
    head1 = ("<th rowspan=2>Program</th><th rowspan=2>Kind</th><th rowspan=2>lean-cc</th><th rowspan=2>Blocked by</th>"
             "<th colspan=2 class=\"text-center\">compile time vs</th>")
    if host:
        head1 += "<th colspan=2 class=\"text-center\">host runtime vs</th>"
        head2 += '<th class="num">gcc</th><th class="num">clang</th>'
    if perf:
        head1 += ("<th colspan=4 class=\"text-center\">runtime vs gcc</th>"
                  "<th colspan=4 class=\"text-center\">runtime vs clang</th>"
                  "<th colspan=2 class=\"text-center\">size vs gcc</th>")
        head2 += ("".join(f'<th class="num">{lv}</th>' for lv in RUN_LEVELS) * 2
                  + '<th class="num">-O1</th><th class="num">-Os</th>')
    ncols = 7 + (2 if host else 0) + (10 if perf else 0)
    out.append('<div class="sticky-table"><table class="striped">')
    out.append(f"<thead><tr>{head1}<th rowspan=2 class=\"spacer-col\"></th></tr><tr>{head2}</tr></thead>")
    for label, group in program_groups(progs, per_prog, ubs):
        out.append(f'<tbody><tr class="kind-row"><th colspan={ncols}>{esc(label)}</th></tr>')
        for p in group:
            name = p["name"]
            st = program_status(p)
            lc = ctime(p, "lean-cc", "-O1")
            rs = per_prog.get(name, {})
            tags = " ".join(f'<a class="tag" href="#u-{esc(u)}" title="{esc(ubs[u]["title"])}">{esc(u)}</a>'
                            for u in sorted(rs, key=lambda u: ub_order(ubs, u)))
            cells = [f'<td><a href="p/{esc(name)}.html">{esc(p.get("title", name))}</a></td>',
                     f'<td>{esc(KIND_LABEL.get(p.get("kind"), p.get("kind")))}</td>',
                     status_cell(st),
                     f'<td class="tags">{tags}</td>',
                     f"<td class=\"num\">{fmt_ratio(ratio(lc, ctime(p, 'gcc', '-O1')))}</td>",
                     f"<td class=\"num\">{fmt_ratio(ratio(lc, ctime(p, 'clang', '-O1')))}</td>"]
            if host:
                hl = htime(p, "lean-cc", "-O1")
                for base in ("gcc", "clang"):
                    cells.append(f'<td class="num">{fmt_ratio(ratio(hl, htime(p, base, "-O1")))}</td>')
            if perf:
                w = bench_workload(p)
                for base, timed in offered_pairs():
                    r = bench_ratio(bench, ("lean-cc", "-O1"), base, w, timed)
                    cells.append(f'<td class="num">{fmt_ratio(r)}</td>')
            cells.append('<td class="spacer-col"></td>')
            out.append("<tr>" + "".join(cells) + "</tr>")
        out.append("</tbody>")
    out.append("</table></div>")

    # Unblockers.
    out.append("<h2>What unblocks the refused programs</h2>")
    out.append("<p>In roughly the order the work will land. <em>Programs</em> counts the programs "
               "with at least one reason of this kind; <em>only blocker</em> those it is the only "
               "remaining kind for (as far as the first refusing stage shows).</p>")
    out.append('<div class="sticky-table"><table class="striped"><thead><tr>'
               "<th>Unblocker</th><th class=\"num\">Programs</th><th class=\"num\">Only blocker</th>"
               "<th class=\"num\">Diagnostics</th>"
               "<th>Codes</th><th>Plan, PRs and issues</th><th class=\"spacer-col\"></th>"
               "</tr></thead><tbody>")
    for u in sorted((u for u in ubs if ustats[u]["programs"]), key=lambda u: ub_order(ubs, u)):
        s, ub = ustats[u], ubs[u]
        note = f'<br><span class="text-grey small">{esc(ub["note"])}</span>' if ub.get("note") else ""
        out.append(f'<tr id="u-{esc(u)}"><td class="wrap"><span class="tag">{esc(u)}</span> {esc(ub["title"])}{note}</td>'
                   f'<td class="num">{len(s["programs"])}</td>'
                   f'<td class="num">{len(s["only"])}</td>'
                   f'<td class="num">{s["diags"]}</td>'
                   f"<td>{' '.join(f'<code>{esc(c)}</code>' for c in sorted(s['codes']))}</td>"
                   f"<td class=\"wrap\">{ub_links(repo, ub)}</td><td class=\"spacer-col\"></td></tr>")
    out.append("</tbody></table></div>")

    # Reasons.
    out.append("<h2>Refusal reasons</h2>")
    out.append("<p>lean-cc's diagnostics, deduplicated: a reason is a diagnostic code and its "
               "message with the identifiers masked; <em>Count</em> is the number of diagnostics.</p>")
    out.append('<div class="sticky-table"><table class="striped"><thead><tr>'
               "<th>Code</th><th>Reason</th><th class=\"num\">Count</th><th>Programs</th><th>Unblocker</th>"
               "<th class=\"spacer-col\"></th></tr></thead><tbody>")
    for (code, msg), r in sorted(rstats.items(),
                                 key=lambda kv: (ub_order(ubs, kv[1]["unblocker"]), -kv[1]["count"],
                                                 kv[0][0] or "", kv[0][1])):
        progs_l = ", ".join(f'<a href="p/{esc(n)}.html">{esc(n)}</a>' for n in sorted(r["programs"]))
        out.append(f"<tr><td><code>{esc(code or '—')}</code></td><td class=\"wrap\">{esc(msg)}</td>"
                   f'<td class="num">{r["count"]}</td><td class="wrap">{progs_l}</td>'
                   f'<td><a href="#u-{esc(r["unblocker"])}">{esc(r["unblocker"])}</a></td>'
                   "<td class=\"spacer-col\"></td></tr>")
    out.append("</tbody></table></div>")
    return page("lean-cc software tracker", "\n".join(out), "", results, repo)


def program_html(p, results, bench, ubs, rs, repo):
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
        units = ", ".join(f'<a href="{esc(repo)}/blob/main/{esc(u)}"><code>{esc(u)}</code></a>'
                          for u in p.get("units", []))
        out.append(f"<tr><th>Source</th><td>{units} (this repository)</td></tr>")
    if p.get("bench"):
        out.append(f"<tr><th>Benchmark workloads</th><td>{esc(', '.join(p['bench']))}</td></tr>")
    out.append(f"<tr><th>Units</th><td>{len(p.get('units', []))}</td></tr>")
    out.append("</tbody></table>")
    if p.get("missing"):
        out.append("<p>Inputs were not fetched when the results were collected: "
                   + esc(", ".join(p["missing"])) + "</p>")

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
                if m is not None:
                    txt = fmt_s(m)
                elif r is None:
                    txt = "—"
                elif r["run"] in ("same", "reference") and isinstance(r.get("runtime"), dict):
                    txt = f"timed run {r['runtime'].get('failed') or 'failed'}"
                elif r["run"] == "unstable" and isinstance(r.get("runtime"), dict):
                    # gcc -O1, whose timed run failed: why it is no reference.
                    txt = f"unstable (timed run {r['runtime'].get('failed') or 'failed'})"
                else:
                    txt = r["run"]
                cells.append(f'<td class="num">{esc(txt)}</td>')
            out.append(f"<tr><td>{esc(comp)}</td>{''.join(cells)}</tr>")
        out.append("</tbody></table>")
        runs_n = sorted({len(r["runtime"].get("samples", [])) for c in COMPILERS
                         for r in p.get("results", {}).get(c, {}).values()
                         if isinstance(r, dict) and isinstance(r.get("runtime"), dict)
                         and r["runtime"].get("median") is not None})
        if runs_n:
            out.append(f'<p class="small">Timed runs per time shown: {esc(", ".join(map(str, runs_n)))}.</p>')

    # Runtimes.
    w = bench_workload(p)
    if w:
        out.append("<h2>Runtime and size</h2><p>From the benchmark protocol's results files "
                   "(<code>bench/run.py</code>). A median from a target-mode run is a protocol "
                   "measurement, valid only as far as the run met the protocol's conditions "
                   "(docs/BENCHMARKS.md), which this page does not check; a smoke-mode or other "
                   "median is labelled as such "
                   "(median wall-clock seconds; total loadable size in bytes).</p>")
        for wl in p.get("bench", []):
            out.append(f"<h3>{esc(wl)}</h3>")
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
                    txt = " / ".join(x for x in (mt, f"{s} B" if s else None) if x)
                    cells.append(f'<td class="num">{esc(txt or "—")}</td>')
                out.append(f"<tr><td>{esc(comp)}</td>{''.join(cells)}</tr>")
            out.append("</tbody></table>")
        prov = []
        for wl in p.get("bench", []):
            for key in sorted(bench):
                for kind in ("runtime", "size"):
                    b = bench_file(bench, key, kind, wl)
                    if b is not None:
                        state = "" if measured(b, wl) else " (recorded as failed)"
                        prov.append(f"<li>{esc(wl)}, {esc(kind)}, {esc(key[0])} {esc(key[1])}: "
                                    f"<code>{esc(b.get('_file'))}</code>{esc(state)}, {esc(provenance(b))}</li>")
        if prov:
            out.append('<p class="small">Results files read:</p><ul class="small">' + "".join(prov) + "</ul>")
        if any(k[0] == "lean-cc" for k in bench):
            probs = []
            for wl in p.get("bench", []):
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
        total = p.get("diagnostics_total", sum(len(v) for g in rs.values() for v in g.values()))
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


def generate(results, bench, ubs, rules, out_dir, repo=REPO_URL):
    if not URL.match(repo):
        raise DataError(f"bad --repo-url {repo!r}")
    per_prog, ustats, rstats = analyse(results, ubs, rules)
    os.makedirs(os.path.join(out_dir, "p"), exist_ok=True)
    os.makedirs(os.path.join(out_dir, "static"), exist_ok=True)
    for f in STATIC:
        shutil.copyfile(os.path.join(HERE, "static", f), os.path.join(out_dir, "static", f))
    # The Apache License 2.0, under which the adapted stylesheet (and this
    # repository) is distributed.
    shutil.copyfile(os.path.join(REPO, "LICENSE"), os.path.join(out_dir, "static", "LICENSE-Apache-2.0.txt"))
    with open(os.path.join(out_dir, "index.html"), "w", encoding="utf-8") as f:
        f.write(index_html(results, bench, ubs, per_prog, ustats, rstats, repo))
    for p in results.get("programs", []):
        with open(os.path.join(out_dir, "p", p["name"] + ".html"), "w", encoding="utf-8") as f:
            f.write(program_html(p, results, bench, ubs, per_prog.get(p["name"], {}), repo))
    # GitHub Pages: serve the files as they are (no Jekyll).
    open(os.path.join(out_dir, ".nojekyll"), "w").close()


def main(argv=None):
    ap = argparse.ArgumentParser(prog="generate.py", allow_abbrev=False)
    ap.add_argument("--results", required=True)
    ap.add_argument("--bench", nargs="*", default=[])
    ap.add_argument("--unblockers", default=os.path.join(HERE, "unblockers.toml"))
    ap.add_argument("--repo-url", default=REPO_URL)
    ap.add_argument("--out", required=True)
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
    return 0


if __name__ == "__main__":
    sys.exit(main())
