#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
#
# codegen-baseline.sh [--reps N] [--seeds N] [--timeout SECS] [--cc PATH] [--corpus DIR] [--level L] [--out FILE]:
# code size and compile time of lean-cc on the test corpus
# (docs/BENCHMARKS.md, *Code size and compile time on the test corpus*;
# docs/design/SSA.md, *The baseline*). Build the compiler first with
# `lake build lean-cc`: the script measures whatever binary is there.
#
# The corpus is every C source under DIR/tests (DIR is the repository by
# default; `--corpus` names another checkout: the smoke tests' fixture, or
# the baseline's commit for a same-input comparison) that is not generated output
# (tests/out), not an intake rejection test (tests/intake/reject,
# tests/intake/driver-reject) and not
# a build-system fixture (tests/build-systems, whose `config.h` the build
# systems generate), plus the difftest generator's programs at seeds 1..N
# (default 50, at most 100000; 0 for none) with the default features and
# with `+loops,+switch,+goto`, by DIR's own generator
# (DIR/tests/difftest/gen_slice.py). Each file is compiled with `lean-cc -<level> -c` (`<level>` the `--level`, default `O0`;
# the level requested: a `--cc` wrapper must compile at the level it is
# given, adding or overriding no `-O` option, which is not checked) N
# times (default 3, from 1 to 1000). Code size is the object's `.text`
# size (all sections named `.text`, summed). Compile time is the median over the repetitions (the mean of the
# two middle readings, rounded down, for an even count) of the
# `compileUnit` pass of `--time-report` (the verified pipeline and the
# rendering of its assembly text, which Driver/CUnit.lean's `emitText`
# does inside the timed interval; without the frontend and the
# assembler) and of the whole invocation's wall time on
# a monotonic clock.
#
# Output (TSV, one row per file, sorted by name): file, status, text
# bytes, compileUnit ns (median), wall ns (median). The status is `ok`,
# `rejected` (every repetition exits 1, with the driver's rejection,
# `outside the slice (...)`, `rejected by lean-c-frontend`, a
# deliberate refusal `... outside the verified subset` or a constraint
# violation `violates a constraint (C17 ...)`, as its last diagnostic,
# matched by the message's end, not anywhere in the line, which starts
# with the source path,
# no missing include and no bug or infrastructure diagnostic), or
# `failed` (anything else: a crash, a Lean panic (`PANIC at ...`) or
# uncaught exception (not a diagnostic whose file name begins so), a
# bug or infrastructure diagnostic (an error identified as a
# preprocessor failure `[cpp.failed]`, an internal error
# `[internal....]` and the like, as tests/build-systems/lib.sh counts
# them, a preprocessor resource limit, an unreadable source, or a
# `lean-cc:` line reporting a bug) whatever the exit status
# and even before a rejection, an assembler failure, a missing include,
# a missing object or one that is not an ELF64 relocatable object or
# whose section table or sections extend past its end or that `ld -r`
# refuses, a time report
# without a valid positive integer `compileUnit:` reading, or
# repetitions that disagree on the outcome or on the size).
# A last row `TOTAL` sums the `ok` rows; its status column is the
# level requested (`--level`, which every compile is given), so that a saved table
# names it. Rejected files stay in the
# table, so that a later PR that accepts more is visible. If any file
# failed, the script prints its diagnostics and exits 1 after writing the
# table, so a failure cannot pass for a rejection. Without `--out` the
# table goes to the inherited standard output, which is not reopened
# (so `>>` appends).
#
# Scope. The status column is a development aid, untrusted and outside
# every proof: it assumes the lean-cc built from this tree (or a wrapper
# that only adds its own options), run on the checked-in corpus and the
# generator's programs, whose paths and `#line` names do not imitate the
# driver's messages. It does not try to classify correctly a compiler or
# wrapper that misreports its own outcome, a source crafted so that a
# diagnostic's text or file name reads like one of the driver's bug,
# panic or rejection lines, or a malformed object that `ld -r` accepts;
# the cases above that go beyond that assumption are kept, but more are
# not sought. The script measures the code size and compile time of the
# listed sources on the bench machine (#325); cancellation and hostile
# or unusual environments are out of scope. A compilation still running
# after --timeout seconds is stopped by `timeout --kill-after`; Ctrl-C
# or SIGTERM stops the run once the compilation in progress ends, and
# nothing else about stopping a run is handled. Search-path variables
# are passed to the compiler as they are; TMPDIR is set to this run's
# own directory. Misuse of the script's own arguments is also out of
# scope: an --out or --corpus that aliases the script, a measured source
# or each other; an empty or odd corpus; an unwritable or special output
# path. The guards already present for some of these are kept,
# but no more are sought. A finding that could make a correct invocation
# report a wrong number or a wrong classification is in scope.
set -euo pipefail

root=$(cd -P "$(dirname "$0")/.." && pwd -P)   # physically, as the filesystem resolves `link/..`
corpus=$root
cc="$root/.lake/build/bin/lean-cc"
reps=3
seeds=50
timeout=600
out=
level=O0
usage() { echo "usage: $0 [--reps N] [--seeds N] [--timeout SECS] [--cc PATH] [--corpus DIR] [--level L] [--out FILE]" >&2; exit 2; }
while [ $# -gt 0 ]; do
  case "$1" in
    --reps|--seeds|--timeout|--cc|--corpus|--level|--out) [ $# -ge 2 ] || usage ;;
  esac
  case "$1" in
    --reps) reps=$2; shift 2 ;;
    --seeds) seeds=$2; shift 2 ;;
    --timeout) timeout=$2; shift 2 ;;
    --cc) cc=$2; shift 2 ;;
    --corpus) corpus=$2; shift 2 ;;
    --out) out=$2; shift 2 ;;
    --level) level=$2; shift 2 ;;
    *) usage ;;
  esac
done
# Digits only, and at most 6 of them, so that Bash's arithmetic can hold them.
case "$reps" in ''|*[!0-9]*|???????*) echo "--reps: not a number from 1 to 1000: $reps" >&2; exit 2 ;; esac
case "$seeds" in ''|*[!0-9]*|???????*) echo "--seeds: not a number from 0 to 100000: $seeds" >&2; exit 2 ;; esac
[ "$((10#$reps))" -ge 1 ] && [ "$((10#$reps))" -le 1000 ] || { echo "--reps: not a number from 1 to 1000: $reps" >&2; exit 2; }
[ "$((10#$seeds))" -le 100000 ] || { echo "--seeds: not a number from 0 to 100000: $seeds" >&2; exit 2; }
case "$timeout" in ''|*[!0-9]*|??????*) echo "--timeout: not a number of seconds from 1 to 86400: $timeout" >&2; exit 2 ;; esac
[ "$((10#$timeout))" -ge 1 ] && [ "$((10#$timeout))" -le 86400 ] || { echo "--timeout: not a number of seconds from 1 to 86400: $timeout" >&2; exit 2; }
reps=$((10#$reps)); seeds=$((10#$seeds)); timeout=$((10#$timeout))
# The optimisation level of every compile (docs/design/OPT.md, section
# 4.1): the driver's default, O0, unless given.
case "$level" in O0|O1|O2|O3|Os|Og) ;; *) echo "--level: not one of O0, O1, O2, O3, Os, Og: $level" >&2; exit 2 ;; esac
case "$cc" in /*) ;; *) cc="$PWD/$cc" ;; esac
[ -x "$cc" ] || { echo "$cc: not built; run lake build lean-cc" >&2; exit 1; }
command -v ld > /dev/null || { echo "ld: not found (each object is checked with ld -r)" >&2; exit 2; }
command -v timeout > /dev/null || { echo "timeout: not found (each compilation runs under it)" >&2; exit 2; }
# Resolved physically first (`cd -P`), so that the checks below and the
# scan see the same tree: a logical `cd` would collapse `link/..` to the
# directory holding the link, while the file system follows the link.
corpus=$(cd -P "$corpus" 2> /dev/null && pwd -P) || { echo "--corpus: no such directory" >&2; exit 2; }
[ -d "$corpus/tests" ] || { echo "$corpus/tests: no such directory" >&2; exit 2; }
# find does not follow a starting point that is a symbolic link, so a
# linked tests/ would give an empty corpus: refused.
[ ! -L "$corpus/tests" ] || { echo "$corpus/tests: a symbolic link (not followed; give its target as --corpus's tests/)" >&2; exit 2; }
# (absolute: each compilation runs in its source's directory)

work=$(mktemp -d "${TMPDIR:-/var/tmp}/codegen-baseline.XXXXXX")
# stage: the generated program being written (this run's own name,
# with its PID), removed if the run stops while writing it.
stage=
trap 'rm -rf "$work" ${stage:+"$stage"}' EXIT
# Ctrl-C does not reach a compilation in progress (timeout runs it in a
# group of its own): the run stops when that compilation ends.
trap 'exit 130' INT
trap 'exit 143' TERM
mkdir -p "$work/tmp"
export TMPDIR="$work/tmp"   # the compiler's

# The corpus.
list="$work/list"
# The excluded trees are pruned at their roots: find never enters them.
# NUL-separated, so that no name is split; a name with a tab, a carriage
# return or a new line, which would corrupt the TSV, is refused.
(cd "$corpus" && find tests \( -path tests/out -o -path tests/intake/reject -o -path tests/intake/driver-reject -o -path tests/build-systems \) -prune \
  -o -type f -name '*.c' -print0) > "$work/list0"   # regular files only, symlinks not followed
python3 -I -c '
import sys
names = open(sys.argv[1], "rb").read().split(b"\0")[:-1]
bad = [n for n in names if any(c in n for c in b"\t\r\n")]
if bad:
    sys.exit("codegen-baseline: a corpus path contains a tab, a carriage return or a new line: %r" % bad[0])
sys.stdout.buffer.write(b"".join(n + b"\n" for n in sorted(names)))
' "$work/list0" > "$list" || exit 2
# The table must not replace a source it measures (directly, through a
# symbolic link or as a hard link): refused before anything is compiled.
if [ -n "$out" ] && [ -e "$out" ]; then
  while IFS= read -r f; do
    if [ "$out" -ef "$corpus/$f" ]; then echo "--out $out: is the corpus source $f" >&2; exit 2; fi
  done < "$list"
fi
# The generator of the corpus measured, not of this checkout: a
# same-input comparison (docs/BENCHMARKS.md) needs the same programs.
gen="$corpus/tests/difftest/gen_slice.py"
if [ "$seeds" -gt 0 ] && [ ! -f "$gen" ]; then echo "$gen: no such file (needed for --seeds $seeds)" >&2; exit 2; fi
if [ "$seeds" -gt 0 ] && [ -n "$out" ] && [ -e "$out" ] && [ "$out" -ef "$gen" ]; then
  echo "--out $out: is the corpus generator $gen" >&2; exit 2
fi
# Written at a stable path in the corpus's build/ (ignored by git,
# outside tests/, so the scan does not see it and tests/run.sh, which
# clears tests/out, does not remove it), not in this run's temporary
# directory: the
# driver hashes a source's canonical path into its symbol names
# (CUnit.tagOf), so the generated programs must have the same paths in
# the two runs of a comparison, or the compilers render different
# assembly for the same C. Each file is written beside its place and
# renamed into it, so a concurrent run reads a whole file.
gendir="$corpus/build/codegen-baseline/gen"
if [ "$seeds" -gt 0 ]; then
  mkdir -p "$gendir" || { echo "$gendir: cannot be created (the generated programs live there)" >&2; exit 2; }
fi
s=1
while [ "$s" -le "$seeds" ]; do
  # A generator failure stops the run: the file left at the stable path
  # by an earlier run must not be measured as this one's.
  for v in "slice:" "ctl:--features +loops,+switch,+goto"; do
    name=${v%%:*}
    stage="$gendir/.$name-$s.c.$$"
    grc=0
    # shellcheck disable=SC2086
    python3 -I "$gen" --seed "$s" ${v#*:} < /dev/null > "$stage" || grc=$?
    if [ "$grc" -ne 0 ] || ! mv -f "$stage" "$gendir/$name-$s.c"; then
      echo "codegen-baseline: the generator failed for $name-$s.c" >&2; exit 2
    fi
    stage=
  done
  printf 'gen/slice-%s.c\ngen/ctl-%s.c\n' "$s" "$s" >> "$list"
  s=$((s + 1))
done
# An empty corpus (a wrong --corpus, say) is not a measurement.
[ -s "$list" ] || { echo "codegen-baseline: no sources to measure in $corpus/tests (and --seeds 0)" >&2; exit 2; }

# run.py DIR ERR CMD...: runs CMD in DIR with stdin empty (not the
# corpus list the loop reads), stdout discarded and stderr to ERR, prints
# its wall time in ns on a monotonic clock (a blocking wait, so the time
# has no polling delay), exits with its status (128 + the signal if
# killed). It runs under `timeout`, outside the interval it measures.
cat > "$work/run.py" <<'PY'
import os, subprocess, sys, time
d, err, cmd = sys.argv[1], sys.argv[2], sys.argv[3:]
with open(err, "w") as e:
    t = time.perf_counter_ns()
    p = subprocess.Popen(cmd, cwd=d, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=e)
    # The interval ends when the exit is observed, before the reap.
    os.waitid(os.P_PID, p.pid, os.WEXITED | os.WNOWAIT)
    ns = time.perf_counter_ns() - t
    r = p.wait()
print(ns)
sys.exit(r if r >= 0 else 128 - r)
PY
# elf.py OBJ: OBJ is one ELF64 relocatable object (not an archive, not an
# executable) whose section table and sections lie inside the file;
# prints the sizes of its sections named `.text` (an object may have
# several, COMDAT ones), summed.
cat > "$work/elf.py" <<'PY'
import sys
b = open(sys.argv[1], "rb").read()
if len(b) < 64 or b[:4] != b"\x7fELF":
    sys.exit("the object is not an ELF file")
if b[4] != 2 or b[5] not in (1, 2):
    sys.exit("the object is not ELF64")
if b[6] != 1:
    sys.exit("the object's ELF identification version is not EV_CURRENT")
o = "little" if b[5] == 1 else "big"
u = lambda at, n: int.from_bytes(b[at:at + n], o)
if u(52, 2) != 64:
    sys.exit("the object's ELF header size (e_ehsize) is not 64")
if u(16, 2) != 1:
    sys.exit("the object is not ELF relocatable (ET_REL)")
if u(20, 4) != 1:
    sys.exit("the object's ELF version is not EV_CURRENT")
shoff, shentsize, shnum, shstrndx = u(40, 8), u(58, 2), u(60, 2), u(62, 2)
if shentsize != 64 or shnum == 0 or shstrndx >= shnum or shoff + shnum * 64 > len(b):
    sys.exit("the object's section table is missing or extends past its end")
secs = []
for k in range(shnum):
    h = shoff + 64 * k
    name, typ, off, size = u(h, 4), u(h + 4, 4), u(h + 24, 8), u(h + 32, 8)
    if typ != 8 and off + size > len(b):  # SHT_NOBITS has no file data
        sys.exit("section %d extends past the end of the object" % k)
    secs.append((name, typ, off, size))
_, strtype, stroff, strsize = secs[shstrndx]
if strtype != 3:  # SHT_STRTAB
    sys.exit("the object's section-name table is not a string table (SHT_STRTAB)")
def name(n):
    if n >= strsize:
        sys.exit("a section name is outside the section-name table")
    e = b.find(b"\0", stroff + n, stroff + strsize)
    if e < 0:
        sys.exit("a section name is not terminated")
    return b[stroff + n:e]
texts = [(typ, size) for (n, typ, _, size) in secs if name(n) == b".text"]
if any(typ == 8 for (typ, _) in texts):
    sys.exit("a .text section has no file data (SHT_NOBITS)")
print(sum(size for (_, size) in texts))
PY
# report.py REPORT: the sum of the `compileUnit:` passes' ns.
cat > "$work/report.py" <<'PY'
import json, sys
try:
    # Records are separated by "\n" only: str.splitlines would also split
    # at U+2028 and the like, which a path in a record may contain.
    d = json.loads([l for l in open(sys.argv[1], encoding="utf-8", newline="").read().split("\n") if l.strip()][-1])
    ns = [p["ns"] for p in d["passes"] if p["pass"].startswith("compileUnit:")]
except (ValueError, KeyError, TypeError, IndexError, AttributeError) as e:
    sys.exit("malformed time report: %r" % e)
if not ns or not all(type(n) is int and n > 0 for n in ns):
    sys.exit("no positive integer compileUnit: reading in the time report")
print(sum(ns))
PY

# The median and the totals are computed in Python's integers, exactly:
# awk's numbers are doubles (which cannot represent every integer above
# 2^53, outside GNU awk's -M) and mawk's `%d` saturates at 2^31 - 1.
# median: of the integers on standard input, one per line (the lower
# middle's and the upper middle's mean, rounded down, for an even count).
cat > "$work/median.py" <<'PY'
import sys
v = sorted(int(l) for l in sys.stdin.read().split("\n") if l.strip())
if not v:
    sys.exit("no readings")
n = len(v)
print(v[n // 2] if n % 2 else (v[n // 2 - 1] + v[n // 2]) // 2)
PY
median() { python3 -I "$work/median.py"; }
# total.py ROWS LEVEL: the TOTAL row, the sums of the `ok` rows' columns
# (read as bytes: a file name need not be UTF-8).
cat > "$work/total.py" <<'PY'
import sys
n, t = 0, [0, 0, 0]
for l in open(sys.argv[1], "rb").read().split(b"\n"):
    f = l.split(b"\t")
    if len(f) == 5 and f[1] == b"ok":
        n += 1
        t = [a + int(b) for a, b in zip(t, f[2:])]
print("TOTAL(%d ok)\t%s\t%d\t%d\t%d" % (n, sys.argv[2], *t))
PY

rows="$work/rows"
: > "$rows"
: > "$work/failures"
# A bug of lean-cc or a failure of its infrastructure, anywhere in its
# diagnostics: never a rejection, whatever follows. Only the driver's
# own formats count, since warning text is the source's to choose (a
# `#pragma GCC warning "this is a bug"` is not one): an error whose
# identifier, the line's last bracket, is one of tests/build-systems/lib.sh's
# bug identifiers or one of the preprocessor's resource limits
# (`cpp.expansion-limit`, `cpp.expansion-depth`, `cpp.include-depth`,
# `cpp.if-depth`, and the parser's `parse.too-deeply-nested`, the elaborator's `init.too-deep`, and the
# frontend's size limits `unsupported.init-size`, `unsupported.json-depth`,
# `decl.array-too-large`, `decl.type-too-large`, the backend's
# `bounds.size` (VerifiedCCSpec/Frontend/Bounds.lean) and the slice's
# member-offset bound (a `slice.member` error with Slice.checkMember's
# offset message; the other `slice.member` refusals stay rejections), but not
# `decl.array-size-overflow`, a bound whose constant expression
# overflows, C17 6.6p4: the source's error, a rejection. These are
# implementation limits, which C17 5.2.4.1 allows: it sets only minimums
# a hosted implementation must reach (for an object, 65 535 bytes; others
# for nesting and macros). A source that reaches one is not the slice
# refusing the program but the compiler unable to take it, a failure to look at,
# not a row 'rejected'), or `cpp.file-not-found` (the frontend could not
# read a source the corpus lists: an unreadable file, not a rejection); a `lean-cc:` line ending in one of the driver's bug
# reports (Driver/: `(a bug in lean-cc: ...)`, `this is a bug in ...`)
# or reporting a failed preprocessor probe or host gcc query, matched at
# the line's end so that a source path cannot match. (A Lean panic and
# Lean's uncaught exception: below.)
bug=': error: .*\[(cpp\.(failed|probe|target|compiler|dialect|external-unavailable|file-not-found|diagnostic-limit|output-limit|expansion-limit|expansion-depth|include-depth|if-depth)|parse\.too-deeply-nested|init\.too-deep|unsupported\.(init-size|json-depth)|decl\.(array-too-large|type-too-large)|bounds\.size|internal\.[a-z0-9.-]+)\]$|^lean-cc: .*(\(a bug in lean-cc: [^)]*\)|; this is a bug in lean-c-frontend|; this is a bug in lean-cc.s intake)$|^lean-cc: .*: the frontend.s preprocessor probe failed: .*\[[a-z0-9.-]+\]$|^lean-cc: the host gcc failed to answer .* \(exit status -?[0-9]+\)$|: error: a member at an offset of 2\^62 bytes or more is outside the slice \[slice\.member\]$'
# A rendered diagnostic (`file:line:col: severity: text [id]`, or a note,
# `file:line:col: note: text`, which has no identifier), which a
# `#line` directive can give a file name that begins `PANIC at ` or
# `uncaught exception`: such a line is the source's diagnostic, not a
# panic or an exception.
diagline=':[0-9]+:[0-9]+: ((warning|error|fatal error): .*[[][^]]+[]]|note: .*)$'
# The driver's rejections (Driver/Frontend.lean), matched by how each
# message ends: the source path comes first and is the source's to
# choose, so a path containing rejection wording cannot make another
# failure a rejection.
# Known gap (#842): matched line by line, so a refusal split by a newline in a #line name is missed.
rejected='^lean-cc: .*(: outside the slice \([0-9]+ reasons? above\)|: rejected by lean-c-frontend|: violates a constraint \(C17 6\.8\.5p3\) that the elaborated program no longer shows| \[driver\.(overflow|overflow-check|folded-rem|bool-init|visibility|hidden-library|hidden-sysdef|alignof-function|alignof-assign|stmt-expr-decl|stmt-expr-attr|alignof-comma|fn-addr-pic|fn-addr-nopie)\])$'
fail() { status=failed; echo "== $f: $1" >> "$work/failures"; }
while IFS= read -r f; do
  case "$f" in
    gen/*) src="$gendir/${f#gen/}" ;;
    *) src="$corpus/$f" ;;
  esac
  obj="$work/o.o"
  rep="$work/t.json"
  status=
  text=
  : > "$work/cu"; : > "$work/wall"
  r=0
  while [ "$r" -lt "$reps" ] && [ "$status" != failed ]; do
    r=$((r + 1))
    rm -f "$obj" "$rep"
    rc=0
    # Fresh for each attempt, so that no earlier diagnostics are scanned.
    : > "$work/err"; : > "$work/ns"
    # `timeout` runs its command in a process group of its own and, after
    # SECS seconds, signals the whole group (the runner, the compiler and
    # the assembler or preprocessor it started) with SIGTERM, and with
    # SIGKILL if the runner is still running 10 seconds later. It then
    # exits 124 (137 if SIGKILL was needed). The
    # deadline counts from the runner's start, a few tens of milliseconds
    # before the compiler's; the wall time is the compiler's alone.
    timeout --kill-after=10 "$timeout" \
      python3 -I "$work/run.py" "$(dirname "$src")" "$work/err" "$cc" -"$level" -c "$src" -o "$obj" --time-report="$rep" \
      > "$work/ns" || rc=$?
    D="$diagline" awk '/^((INTERNAL )?PANIC at |uncaught exception)/ && $0 !~ ENVIRON["D"] && n < 5 { print; n++ }' \
      "$work/err" > "$work/panics"
    if [ -s "$work/panics" ]; then
      # A Lean panic need not change the exit status.
      fail "lean-cc panicked or threw an uncaught exception (exit $rc)"; cat "$work/panics" >> "$work/failures"; break
    fi
    if grep -Eq "$bug" "$work/err"; then
      # A bug or an infrastructure failure, even when the driver then
      # reports a rejection.
      fail "lean-cc reported a bug or an infrastructure failure (exit $rc)"; grep -E -m 5 "$bug" "$work/err" >> "$work/failures"; break
    fi
    # The runner's completion record (its wall time): without it the exit
    # status is timeout's or the runner's, not the compiler's, whatever the
    # compiler printed, so no rejection is read from it.
    if ! grep -Eqx '[0-9]+' "$work/ns"; then
      if [ "$rc" -eq 124 ] || [ "$rc" -eq 137 ]; then
        fail "lean-cc timed out (--timeout $timeout)"; tail -n 20 "$work/err" >> "$work/failures"; break
      fi
      fail "the runner did not complete (exit $rc)"; tail -n 20 "$work/err" >> "$work/failures"; break
    fi
    # The driver's own line, naming the report path this script chose.
    if grep -Fq "lean-cc: $rep: the time report is not written: " "$work/err"; then
      fail "lean-cc could not write the time report (exit $rc)"; grep -F -m 3 "lean-cc: $rep: the time report is not written: " "$work/err" >> "$work/failures"; break
    fi
    if grep -Eq ': error: .*\[cpp\.include-not-found\]$' "$work/err"; then
      # A missing include is an error identified as such (the line's last
      # bracket), not a warning's text that mentions it; a failure even
      # if the compiler then exits 0.
      fail "a missing include (exit $rc)"; grep -E -m 5 ': error: .*\[cpp\.include-not-found\]$' "$work/err" >> "$work/failures"; break
    fi
    if [ "$rc" -ne 0 ]; then
      last=$(tail -n 1 "$work/err")
      if [ "$rc" -eq 1 ] && grep -Eq "$rejected" <<< "$last"; then
        this=rejected
      else
        fail "lean-cc exited $rc"; tail -n 20 "$work/err" >> "$work/failures"; break
      fi
    else
      this=ok
      if ! t=$(python3 -I "$work/elf.py" "$obj" 2> "$work/perr"); then
        fail "$(cat "$work/perr")"; break
      fi
      # The checks above are of what the size needs; ld checks the rest
      # (symbol and relocation tables, ...), so a malformed object fails.
      if ! ld -r -o "$work/r.o" "$obj" 2> "$work/perr"; then
        fail "ld -r refuses the object: $(head -n 3 "$work/perr")"; break
      fi
      if [ -n "$text" ] && [ "${t:-0}" != "$text" ]; then
        fail "the repetitions disagree on the .text size ($text, then ${t:-0})"; break
      fi
      text=${t:-0}
      if ! python3 -I "$work/report.py" "$rep" >> "$work/cu" 2> "$work/perr"; then
        # The driver says why when it could not write the report.
        fail "$(cat "$work/perr")"; tail -n 20 "$work/err" >> "$work/failures"; break
      fi
      cat "$work/ns" >> "$work/wall"
    fi
    if [ -n "$status" ] && [ "$status" != "$this" ]; then
      fail "the repetitions disagree on the outcome ($status, then $this)"; break
    fi
    status=$this
  done
  if [ "$status" = ok ]; then
    # Each median is checked before the row is written: a failure of
    # median.py inside the command substitution would otherwise be masked
    # by the `printf`.
    if ! cu=$(median < "$work/cu") || ! wall=$(median < "$work/wall") \
       || ! [[ $cu =~ ^[1-9][0-9]*$ ]] || ! [[ $wall =~ ^[1-9][0-9]*$ ]]; then
      fail "the timing medians could not be computed (compileUnit '${cu-}', wall '${wall-}')"
    fi
  fi
  case "$status" in
    ok) printf '%s\tok\t%s\t%s\t%s\n' "$f" "$text" "$cu" "$wall" >> "$rows" ;;
    *) printf '%s\t%s\t-\t-\t-\n' "$f" "$status" >> "$rows" ;;
  esac
done < "$list"

# Rendered in full first: a failure here leaves an existing --out as it was.
{
  printf 'file\tstatus\ttext_bytes\tcompileUnit_ns\twall_ns\n'
  sort "$rows"
  python3 -I "$work/total.py" "$rows" "$level"
} > "$work/table"
if [ -n "$out" ]; then cat "$work/table" > "$out"; else cat "$work/table"; fi
if [ -s "$work/failures" ]; then
  echo "codegen-baseline: $(grep -c '^== ' "$work/failures") file(s) failed:" >&2
  cat "$work/failures" >&2
  exit 1
fi
