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
# Usage: scripts/cerberus-witness.sh [-t SECONDS] [--lean-check|--no-lean-check]
#                                    [PROBE.c ...]
#   -t SECONDS       wall-clock bound per Cerberus run, a positive integer
#                    (default 60); a run still running at the bound and
#                    then dead of SIGKILL is "exhausted" (the watchdog's
#                    kill; an outside SIGKILL at that same moment cannot be
#                    told apart, a known limit), one killed by any other
#                    signal, or before the bound, is a runner error
#   --lean-check     require that VerifiedCC/Spike/WitnessCheck.lean, which
#                    `lake build` elaborates, lists exactly the in-overlap
#                    probes of tests/cerberus/EXPECTED, each with its
#                    verdict, is imported in VerifiedCC.lean's import
#                    header, and (when `lake` is on PATH) builds
#                    (default: on exactly when that file exists)
#   --no-lean-check  skip that check
# Environment: CERB_OPAM_SWITCH (default "cerberus"), OPAM (default
# ~/.local/bin/opam, else opam on PATH).
#
# Exit status: 0 every result matches tests/cerberus/EXPECTED; 1 some
# result differs from it (or a probe has no entry, or, with no PROBE
# arguments, an entry has no probe), or the Lean verdict list differs
# from EXPECTED's, or (with `lake` on PATH and the Lean check on)
# `lake build VerifiedCC.Spike.WitnessCheck` fails; 2 a setup error
# (including a malformed or unimported WitnessCheck.lean), a runner
# error, or a malformed or unknown Cerberus result.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
pinned_version=cn-pin-164-g956cec5   # commit 956cec5c9318f38c2b077f7552e6ccec99838fa6
die() { echo "cerberus-witness: $*" >&2; exit 2; }

bound=60
lean=auto
while [ $# -gt 0 ]; do
  case "$1" in
    -t) [ $# -ge 2 ] || die "-t needs a value"; bound=$2; shift 2 ;;
    --lean-check) lean=on; shift ;;
    --no-lean-check) lean=off; shift ;;
    --) shift; break ;;
    -*) die "unknown option $1" ;;
    *) break ;;
  esac
done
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

# With the Lean check on and `lake` on PATH, elaborate the check module
# itself (and the translations it imports), independently of what
# VerifiedCC.lean imports: a verdict or hash line that does not
# type-check fails here (exit 1). Without `lake` (the nightly `cerberus`
# job installs no Lean, or a local run without it) this run skips the
# elaboration, and says so; the helper still checks the file's format, its
# verdict list and that VerifiedCC.lean imports it. Hosted CI on main
# (.github/workflows/ci.yml) and nightly.yml's long build the module
# explicitly, for the revisions they run on.
check_lean="$root/VerifiedCC/Spike/WitnessCheck.lean"
# --lean-check with no check file is a setup error (exit 2), found before
# Lake is invoked (which would fail on the missing module: exit 1).
if [ "$lean" = on ] && [ ! -f "$check_lean" ]; then
  die "--lean-check: $check_lean does not exist"
fi
helper_args=(--cerberus "$cerb" --version "$version" --bound "$bound"
  --expected "$root/tests/cerberus/EXPECTED"
  --lean-file "$check_lean" --lean-root "$root/VerifiedCC.lean" --lean-check "$lean")
if [ "$lean" = on ] || { [ "$lean" = auto ] && [ -f "$check_lean" ]; }; then
  # The fixed format (and the import) first: a malformed check file is a
  # setup error (exit 2), found before Lake, on which it may also fail to
  # parse (exit 1) (twenty-second review).
  python3 -I "$root/scripts/cerberus_witness.py" "${helper_args[@]}" --format-only || exit 2
  if lake=$(command -v lake); then
    echo "lake build VerifiedCC.Spike.WitnessCheck"
    log=$(mktemp) || die "mktemp failed"
    if ! (cd "$root" && "$lake" build VerifiedCC.Spike.WitnessProbes VerifiedCC.Spike.WitnessCheck) \
         > "$log" 2>&1; then
      tail -n 40 "$log" >&2; rm -f "$log"
      echo "cerberus-witness: VerifiedCC.Spike.WitnessCheck does not elaborate (lake build failed)" >&2
      exit 1
    fi
    rm -f "$log"
  else
    echo "lake not on PATH: this run did not elaborate VerifiedCC.Spike.WitnessCheck (hosted CI on main and nightly long build it, for the revisions they run on)"
  fi
fi

# The runs, the watchdog, the pinned flags and the classification are in
# the helper.
full=()
if [ $# -eq 0 ]; then set -- "$root"/tests/cerberus/p*.c; full=(--full); fi
for f in "$@"; do [ -f "$f" ] || die "no such probe: $f"; done
exec python3 -I "$root/scripts/cerberus_witness.py" "${helper_args[@]}" "${full[@]}" -- "$@"
