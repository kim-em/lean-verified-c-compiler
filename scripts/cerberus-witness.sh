#!/usr/bin/env bash
# Cerberus as a differential witness (PLAN.md, *Validation*, "An
# independent witness"). Runs the pinned Cerberus binary, as a black box,
# on the probes in tests/cerberus/, classifies each run in the categories
# of PLAN.md, prints them next to the spike semantics' verdict (from the
# probe's `// spike-verdict:` line, or `// c11-expectation:` for a probe
# outside the overlap), and compares everything with the recorded
# expectations in tests/cerberus/EXPECTED. Not part of tests/run.sh; run
# nightly (.github/workflows/nightly.yml, job `cerberus`). See
# docs/design/CERBERUS-WITNESS.md for the pinned version, the licence, the
# installation, the classification and the investigation of every
# disagreement.
#
# Usage: scripts/cerberus-witness.sh [-t SECONDS] [PROBE.c ...]
#   -t SECONDS  wall-clock bound per Cerberus run, a positive integer
#               (default 60); a run that hits it is "exhausted"
# Environment: CERB_OPAM_SWITCH (default "cerberus"), OPAM (default
# ~/.local/bin/opam, else opam on PATH).
#
# Exit status: 0 every result matches tests/cerberus/EXPECTED; 1 some
# result differs from it (or a probe has no entry, or, with no PROBE
# arguments, an entry has no probe); 2 a setup error, a runner error, or a
# malformed or unknown Cerberus result.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
pinned_version=cn-pin-164-g956cec5   # commit 956cec5c9318f38c2b077f7552e6ccec99838fa6
die() { echo "cerberus-witness: $*" >&2; exit 2; }

bound=60
if [ "${1:-}" = "-t" ]; then
  [ $# -ge 2 ] || die "-t needs a value"
  bound=$2; shift 2
fi
[[ "$bound" =~ ^[1-9][0-9]*$ ]] || die "-t: '$bound' is not a positive integer number of seconds"

opam=${OPAM:-$HOME/.local/bin/opam}
[ -x "$opam" ] || opam=$(command -v opam) || die "opam not found"
sw=${CERB_OPAM_SWITCH:-cerberus}
switches=$("$opam" switch list --short 2>/dev/null) || die "'$opam switch list' failed"
grep -qxF "$sw" <<<"$switches" || die "opam switch '$sw' is not installed"
env_sh=$("$opam" env --switch="$sw" --set-switch) || die "'opam env --switch=$sw' failed"
eval "$env_sh" || die "evaluating the environment of switch '$sw' failed"
[ "${OPAM_SWITCH_PREFIX:-}" = "$("$opam" var --switch="$sw" prefix)" ] ||
  die "switch '$sw' is not active after 'opam env' (OPAM_SWITCH_PREFIX=${OPAM_SWITCH_PREFIX:-unset})"
cerb=$(command -v cerberus) || die "cerberus is not installed in switch '$sw'"
[ "$cerb" = "$OPAM_SWITCH_PREFIX/bin/cerberus" ] || die "cerberus resolves to $cerb, not to switch '$sw'"
version=$("$cerb" --version) || die "'cerberus --version' failed"
[ "$version" = "$pinned_version" ] ||
  die "cerberus is version '$version', not the pinned '$pinned_version'"

# The pinned configuration (docs/design/CERBERUS-WITNESS.md, Invocation).
flags=(--exec --json-batch --mode=exhaustive --std=c11
       --impl=gcc_4.9.0_x86_64-apple-darwin10.8.0 --switches=PNVI_ae_udi)

full=0
if [ $# -eq 0 ]; then set -- "$root"/tests/cerberus/p*.c; full=1; fi
for f in "$@"; do [ -f "$f" ] || die "no such probe: $f"; done
tmp=$(mktemp -d) || die "mktemp failed"
trap 'rm -rf "$tmp"' EXIT
echo "cerberus $version ($cerb); flags: ${flags[*]}; bound ${bound}s per run"
# Results are keyed by argument index, so probes with the same basename
# do not collide. The bound kills with SIGKILL and --preserve-status, so a
# run that hits it exits 137; timeout's own 124 is not used, because
# Cerberus itself exits 124 on a command-line error.
i=0
for f in "$@"; do
  t0=$(date +%s.%N)
  timeout --preserve-status -s KILL "$bound" "$cerb" "${flags[@]}" "$f" \
    > "$tmp/$i.out" 2> "$tmp/$i.err" < /dev/null
  echo $? > "$tmp/$i.rc"
  t1=$(date +%s.%N)
  awk -v a="$t0" -v b="$t1" 'BEGIN { printf "%.3f\n", b - a }' > "$tmp/$i.sec"
  i=$((i + 1))
done
python3 -I "$root/scripts/cerberus_witness.py" "$tmp" "$bound" \
  "$root/tests/cerberus/EXPECTED" "$full" "$@"
