#!/usr/bin/env bash
# Run the test suite. Assumes `lake build` has been run.
# Usage: tests/run.sh [--only AREA[,AREA...]]
#        tests/run.sh --list
# With no option it runs every area. --only runs just the named areas'
# blocks, in this file's order, after the shared setup (the foreign components and
# the two-unit fixture variables). --list prints the areas, one per line
# with what each covers, and touches nothing else. A run of tests first
# clears tests/out, so to keep the logs of several areas, name them in one
# --only list. A PR's gate runs the areas its change touches
# (decision 57:b; the PR brief's TEST RULE); the full run, about 2.5 h
# under load, is for main. Hosted CI on pushes to main runs only a
# smoke subset (.github/workflows/ci.yml, ledger 200); nightly.yml's long
# job runs every area (docs/TESTING.md, *CI*).
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
# The areas, in the order each first appears in this file, with what each
# covers (for --list). An area can have several blocks; the selected
# blocks run in file order.
area_list=(
  "fixtures: the two-unit fixtures (tests/fixtures), all lean-cc/gcc combinations, PIE, the driver's links and ld's, --check-image, common definitions (tests/commons)"
  "driver: the driver's behaviour, the code model (PIE or not, the compile-default probe), the time report, tests/driver (flags, tooltables, probes, ast-record, frozen-ast, image-ast, frozen-kernel)"
  "separate-link: the linked-image check on the delivery path, separate links and their replay, --check-image of ld's links"
  "intake: tests/intake: accept/ and accept-libc/ end to end, the slice check's accept and reject fixtures, dialects, --emit-c-unit"
  "build-systems: tests/build-systems (Autoconf, CMake and Meson builds with CC=lean-cc) and its self-tests"
  "pipefail: the has helper and scripts/pipefail-lint.sh (#58, #68, #84)"
  "scripts: this script's own selector and area-block self-tests, its sub-harness wrapper, the test scripts' scratch location, emission's rows of docs/COMPLETENESS.md, scripts/spec-imports.sh, scripts/logic-imports.sh, scripts/dep_pins.py, scripts/doc_anchors.py, scripts/golden_merge.py, scripts/main-theorems.sh, scripts/statement-deps.sh's probe directory (#1186), tests/mutation_check_test.py, tests/daily_main_test.py, tests/compile_caps_test.py, tests/intake_lean_h_test.py, tests/musl_shared_inventory_test.py, tests/musl_run_guard_test.py"
  "theorems: the tracker's sample theorems (docs/TRACKER.md, Theorems): each program module is lean-cc's unit (scripts/tracker/theorem-ast.py --check; --gate under the merge gate, VCC_GATE_ENV=1, or with TRACKER_THEOREM_GATE=1), then each proof proves its statement with the standard axioms (scripts/tracker/theorem-proofs.py), tables broken one rule at a time refused"
  "tracker: tests/tracker_test.py, tests/externals_test.py (external proofs: externals.toml, their records, the page's status, scripts/tracker/external-check.py on local fixture repositories)"
  "libc: the contract libraries' header units (VerifiedCCSpec/C/Libc/Library.lean, #238): each is lean-cc's unit for its header-only source (scripts/libc/headers.py --check), a tampered module refused, an unreadable source reported; printf's rendering (Libc.Fmt.render) against glibc"
  "link-image: tests/link-image.sh"
  "unwind: the emitted CFI (tests/unwind): _Unwind_Backtrace through lean-cc's frames against gcc's, checked links (PIE and not), no CFI past the backend's CFI limits"
  "visibility: tests/visibility/run.sh (-fvisibility=hidden and visibility attributes, #245)"
  "emit: tests/emit/smoke.sh"
  "lines: the line rows (tests/lines/run.sh): vcc-line-rows' rows assembled and decoded, against gcc -g's, the placeholder and the file table"
  "debug: lean-cc -g (tests/debug/run.sh): levels and versions against gcc's, the modifiers' verdicts, the records' replay, backtrace() and gdb by line"
  "regalloc: tests/regalloc-corpus.sh"
  "bench: tests/bench-smoke.sh"
  "workflows: tests/workflow_check.py on .github/workflows, and the pinned-container and Lake restore blocks that ci.yml and nightly.yml share"
  "lake: lean-cc as Lake's C compiler: the leanc flag set, a pinned Lake package's extern_lib built, linked and run (#243), its lazy link refused and its -z now link passed by --check-image (#244)"
  "difftest: tests/difftest/quick.sh"
  "abi: tests/abi/quick.sh"
)
usage="usage: tests/run.sh [--gate] [--only AREA[,AREA...]] | tests/run.sh --gate --check-env | tests/run.sh --list"
only=; only_set=0; list=0; selftest=0; gate=0; check_env=0
# --selftest-areas, only as the first argument and only with
# VCC_RUN_SH_SELFTEST=1 in the environment, is internal to this script's
# self-test (the scripts area): see below. Either one alone is refused,
# so an inherited variable cannot turn a run into a false pass.
if [ "${1:-}" = --selftest-areas ]; then selftest=1; shift; fi
if { [ "$selftest" = 1 ] && [ "${VCC_RUN_SH_SELFTEST:-}" != 1 ]; } || { [ "$selftest" = 0 ] && [ -n "${VCC_RUN_SH_SELFTEST+set}" ]; }; then
  echo "run.sh: --selftest-areas and VCC_RUN_SH_SELFTEST=1 are internal to the self-test, and go together" >&2; exit 2
fi
while [ $# -gt 0 ]; do
  case $1 in
    --list) [ "$list" = 0 ] || { echo "run.sh: --list given twice; $usage" >&2; exit 2; }; list=1; shift ;;
    --gate) [ "$gate" = 0 ] || { echo "run.sh: --gate given twice; $usage" >&2; exit 2; }; gate=1; shift ;;
    --check-env) [ "$check_env" = 0 ] || { echo "run.sh: --check-env given twice; $usage" >&2; exit 2; }; check_env=1; shift ;;
    --only|--only=*)
      [ "$only_set" = 0 ] || { echo "run.sh: --only given twice (name the areas in one comma-separated list); $usage" >&2; exit 2; }
      if [ "$1" = --only ]; then
        [ $# -ge 2 ] || { echo "run.sh: --only needs AREA[,AREA...]" >&2; exit 2; }
        only=$2; shift 2
      else only=${1#--only=}; shift; fi
      only_set=1 ;;
    *) echo "run.sh: unknown argument '$1'; $usage" >&2; exit 2 ;;
  esac
done
if [ "$list" = 1 ]; then
  [ "$only_set" = 0 ] && [ "$gate" = 0 ] && [ "$check_env" = 0 ] || { echo "run.sh: --list takes no other option; $usage" >&2; exit 2; }
  printf '%s\n' "${area_list[@]}"; exit $?
fi
# --gate: the merge gate's run. scripts/regate_plan.py skips an area only
# for a run in the gate's fixed environment (its docstring's contract):
# `env -i` with only PATH, HOME, TMPDIR, LANG, LEAN_NUM_THREADS,
# LAKE_ARTIFACT_CACHE, LAKE_CACHE_DIR and PYTHONDONTWRITEBYTECODE, and
# the marker VCC_GATE_ENV=1 (no PYTHONPYCACHEPREFIX: a bytecode
# directory outside the checkout would outlive it).
# Without the marker, or with any other exported variable (but those
# bash sets itself, and this script's self-test marker in its self-test
# mode), or with an exported function (BASH_FUNC_*), --only
# is ignored, before its list is read, and every area runs, so a skip is
# never taken outside that environment. So too when PATH holds a newline,
# or an entry that is not an absolute directory outside this checkout (a
# relative or empty entry names the directory a command runs in; one in
# the checkout holds its files, whose changes the planner does not see as
# PATH's), resolved component by component (a link on the way into the
# checkout counts, a directory not yet made too), or holding a link
# whose resolution passes through the checkout; or when elan, if
# present, would not run this checkout's lean-toolchain here (a
# directory override in elan's settings wins over the file); or when the
# checkout is not exactly its commit (below).
# --gate --check-env makes that check alone, and runs nothing: exit 0 in
# the gate's environment, 1 outside it. A gate honours a skip (an area
# the planner does not name, or a `changed AREA` exit 1, under --gate-env)
# only when this check, in the environment the areas run in, exits 0, as
# when no area runs at all; and it reuses an earlier run's results only
# from a run whose check exited 0.
if [ "$check_env" = 1 ] && { [ "$gate" = 0 ] || [ "$only_set" = 1 ]; }; then
  echo "run.sh: --check-env goes with --gate alone; $usage" >&2; exit 2
fi
if [ "$gate" = 1 ]; then
  gate_extra=
  # The inherited environment as the kernel holds it (/proc/$$/environ,
  # read by a builtin: no function or PATH lookup), so that neither an
  # exported function (BASH_FUNC_*, which could shadow the commands this
  # check runs) nor a name bash does not list can hide. A failed read
  # rejects; so does a record that is no allowlisted name. The records
  # are read NUL-delimited (mapfile, a builtin), so a newline inside a
  # value stays in its record. The self-test's marker is allowed only in
  # its mode (--selftest-areas, which requires the value 1). The
  # allowlisted records, as inherited (gate_rec), feed the state below: a
  # name bash sets itself when it is not inherited (PATH) is recorded
  # unset.
  gate_rl=
  for t in /usr/bin/readlink /bin/readlink; do [ -x "$t" ] && { gate_rl=$t; break; }; done
  [ -n "$gate_rl" ] || gate_extra+=" readlink:absent"
  gate_envs=()
  if ! mapfile -d '' -t gate_envs 2> /dev/null < "/proc/$$/environ"; then
    gate_extra+=" environment:unread"; gate_envs=()
  fi
  gate_rec=()
  for kv in "${gate_envs[@]}"; do
    v=${kv%%=*}
    case $v in
      PATH|HOME|TMPDIR|LANG|LEAN_NUM_THREADS|LAKE_ARTIFACT_CACHE|LAKE_CACHE_DIR|PYTHONDONTWRITEBYTECODE) gate_rec+=("$kv") ;;
      VCC_GATE_ENV|PWD|OLDPWD|SHLVL|_) ;;
      VCC_RUN_SH_SELFTEST) [ "$selftest" = 1 ] || gate_extra+=" variable:$v" ;;
      BASH_FUNC_*) gate_extra+=" function:${v#BASH_FUNC_}" ;;
      *) gate_extra+=" variable:$v" ;;
    esac
  done
  root_p=$(cd "$root" && pwd -P)
  inside() {
    case "$1/" in
      "$root"/*|"$root_p"/*) return 0 ;;
    esac
    return 1
  }
  # gate_walk P: resolve the absolute path P component by component, in
  # filesystem order (each link, also an intermediate directory's, read
  # and its target walked in turn, and a .. after it taken physically),
  # into gate_w; status 1 if any component on the way is in the checkout,
  # 2 if a link cannot be read or there are more than 40.
  gate_walk() {
    local rest=$1 cur= c t hops=0
    while [ -n "$rest" ]; do
      rest=${rest#/}; c=${rest%%/*}
      if [ "$c" = "$rest" ]; then rest=; else rest=${rest#*/}; fi
      case $c in
        ''|.) continue ;;
        ..) cur=${cur%/*}; continue ;;
      esac
      if inside "$cur/$c"; then return 1; fi
      if [ -L "$cur/$c" ]; then
        hops=$((hops + 1))
        if [ "$hops" -gt 40 ] || [ -z "$gate_rl" ] || ! t=$("$gate_rl" -- "$cur/$c") || [ -z "$t" ]; then return 2; fi
        case $t in /*) cur= ;; esac
        rest=$t/$rest
      else cur=$cur/$c; fi
    done
    gate_w=${cur:-/}
  }
  case ${PATH:-} in *$'\n'*) gate_extra+=" PATH:newline" ;; esac
  IFS=: read -r -a gate_path <<< "${PATH:-}:"  # with the ":", read keeps a trailing empty entry
  for e in "${gate_path[@]}"; do
    case $e in
      /*) case "/$e/" in */./*|*/../*) gate_extra+=" PATH-entry:'$e'"; continue ;; esac ;;
      *) gate_extra+=" PATH-entry:'$e'"; continue ;;
    esac
    # The entry itself, every component on the way (a link to a
    # directory of the checkout that links on elsewhere passes through
    # it); then each link in the directory it resolves to, the same way.
    # A walk or a listing that fails is no evidence: it rejects too.
    gate_walk "$e"; r=$?
    case $r in
      1) gate_extra+=" PATH-entry:'$e'"; continue ;;
      2) gate_extra+=" PATH-entry-unscanned:'$e'"; continue ;;
    esac
    [ -d "$gate_w" ] || continue
    d=$gate_w
    mapfile -d '' -t links < <(find "$d/" -mindepth 1 -maxdepth 1 -type l -print0 2> /dev/null; printf '%s' "$?")
    if [ "${#links[@]}" = 0 ] || [ "${links[-1]}" != 0 ]; then gate_extra+=" PATH-entry-unscanned:'$e'"; continue; fi
    unset 'links[-1]'
    gate_hit=0
    for l in "${links[@]}"; do
      gate_walk "$l"; r=$?
      [ "$r" = 0 ] || { gate_hit=$r; break; }
    done
    case $gate_hit in
      1) gate_extra+=" PATH-link-into-checkout:'$e'" ;;
      2) gate_extra+=" PATH-entry-unscanned:'$e'" ;;
    esac
  done
  if command -v elan > /dev/null 2>&1; then
    tc=$(cat "$root/lean-toolchain")
    if ! got=$(cd "$root" && elan show 2> /dev/null) \
        || ! grep -qxF -e "$tc (overridden by '$root_p/lean-toolchain')" -e "$tc (overridden by '$root/lean-toolchain')" <<< "$got"; then
      gate_extra+=" elan:not-this-checkout's-lean-toolchain"
    fi
  fi
  # PYTHONDONTWRITEBYTECODE=1, exactly (the fixed environment's); and a
  # checkout path of plain characters only (letters, digits, . _ / + -):
  # the harnesses pass tool paths as strings split on blanks, and write
  # them unquoted into generated scripts.
  gate_b=0
  for kv in "${gate_rec[@]}"; do [ "$kv" = PYTHONDONTWRITEBYTECODE=1 ] && gate_b=1; done
  [ "$gate_b" = 1 ] || gate_extra+=" PYTHONDONTWRITEBYTECODE:not-1"
  # HOME, TMPDIR and LAKE_CACHE_DIR, when set, absolute: a relative one
  # names a different directory from each working directory (the state
  # records the spelling, not the place).
  for kv in "${gate_rec[@]}"; do
    case $kv in
      HOME=/*|TMPDIR=/*|LAKE_CACHE_DIR=/*) ;;
      HOME=*|TMPDIR=*|LAKE_CACHE_DIR=*) gate_extra+=" ${kv%%=*}:not-absolute" ;;
    esac
  done
  # A umask that leaves the owner every permission: the run creates its
  # outputs (tests/out/, probe files) and writes them again.
  gate_um=$(umask)
  case $gate_um in *[!0-7]*|'') gate_extra+=" umask:unread" ;; *) (( 8#$gate_um & 8#700 )) && gate_extra+=" umask:owner-bits" ;; esac
  for p in "$root" "$root_p"; do
    case $p in *[!A-Za-z0-9._/+-]*) gate_extra+=" checkout:path-characters"; break ;; esac
  done
  # The checkout itself: its commit's files and no others. No untracked
  # or modified file (executable bits compared whatever core.fileMode
  # says); no ignored entry but the build outputs, scratch and caches
  # (.lake/, tests/out/, .cache/, __pycache__/); no index entry marked
  # assume-unchanged or skip-worktree, and no sparse checkout, which
  # would hide a file's state. And each tracked file's bytes, as they
  # are (git hash-object --no-filters), are its blob's at HEAD: git's
  # status compares them after its conversions (core.autocrlf, eol,
  # filters), which can make a changed file read as clean.
  # Git without replacement objects (as the planner and
  # scripts/dep_pins.py run it): each commit and tree the original one;
  # and a repository with replacement refs is refused, since other users
  # of git would see the replacement.
  if ! gate_st=$(GIT_NO_REPLACE_OBJECTS=1 git -C "$root" -c core.fileMode=true -c core.sparseCheckout=false status --porcelain=v1 \
        --untracked-files=normal --ignored 2> /dev/null) \
      || ! gate_flags=$(GIT_NO_REPLACE_OBJECTS=1 git -C "$root" ls-files -v 2> /dev/null) \
      || ! gate_repl=$(GIT_NO_REPLACE_OBJECTS=1 git -C "$root" for-each-ref --format='%(refname)' refs/replace/ 2> /dev/null) \
      || ! gate_sparse=$(GIT_NO_REPLACE_OBJECTS=1 git -C "$root" config --bool core.sparseCheckout 2> /dev/null; [ $? -le 1 ]); then
    gate_extra+=" checkout:status-unknown"
  else
    while IFS= read -r l; do
      case $l in
        '') ;;
        '!! .lake/'|'!! tests/out/'|'!! .cache/'|'!! __pycache__/'|'!! '*/__pycache__/) ;;
        '!! '*) gate_extra+=" checkout:ignored-local-file:'${l#!! }'" ;;
        *) gate_extra+=" checkout:not-its-commit"; break ;;
      esac
    done <<< "$gate_st"
    case $'\n'"$gate_flags" in *$'\n'[a-zS]' '*) gate_extra+=" checkout:index-flags" ;; esac
    [ "$gate_sparse" = true ] && gate_extra+=" checkout:sparse"
    [ -z "$gate_repl" ] || gate_extra+=" checkout:replace-refs"
    # Entries git's status does not report: no FIFO, socket or device
    # (outside .git and .lake), which a reader would block on or an
    # inventory count; and every directory readable, writable and
    # searchable, as the run needs to write its outputs and probes. Over
    # the physical root (the checkout reached through a link to it would be
    # one link to find, not a tree). Not inside tests/out/, the run's own
    # outputs: its probes leave default ACLs there, and one stopped part
    # way could leave its FIFO (separate-link's and ast-record's remove
    # theirs), which the sample after the checks must allow; before the
    # run the gate's own scan (all of the checkout but .git) finds
    # anything planted there.
    gate_prune=( \( -path "$root_p/.git" -o -path "$root_p/.lake" -o -path "$root_p/tests/out" \) -prune -o )
    if ! gate_odd=$(find "$root_p" "${gate_prune[@]}" ! -type f ! -type d ! -type l -print -quit 2> /dev/null) \
        || ! gate_perm=$(find "$root_p" "${gate_prune[@]}" -type d \( ! -readable -o ! -writable -o ! -executable \) -print -quit 2> /dev/null); then
      gate_extra+=" checkout:status-unknown"
    else
      [ -z "$gate_odd" ] || gate_extra+=" checkout:special-file"
      [ -z "$gate_perm" ] || gate_extra+=" checkout:directory-permissions"
    fi
    # No default ACL on a directory there (outside .git, .lake and tests/out): it
    # would set the modes of what the run creates, whatever the umask.
    gate_acl=$(python3 -I -c '
import os, sys
r = sys.argv[1]
def stop(e):
    raise e
try:
    for top, dirs, _ in os.walk(r, onerror=stop):
        if top == r:
            dirs[:] = [x for x in dirs if x not in (".git", ".lake")]
        if top == os.path.join(r, "tests"):
            dirs[:] = [x for x in dirs if x != "out"]  # tests/out: the outputs of the run (see above)
        try:
            names = os.listxattr(top, follow_symlinks=False)
        except OSError as e:
            if e.errno != 95:  # EOPNOTSUPP: this filesystem has no extended attributes, so no ACL
                raise
            names = []
        if any(n.startswith("system.posix_acl_default") for n in names):
            print(os.path.relpath(top, r)); break
except OSError:
    sys.exit(2)
' "$root_p" 2> /dev/null) || gate_extra+=" checkout:status-unknown"
    [ -z "$gate_acl" ] || gate_extra+=" checkout:default-acl"
    # HEAD's blobs (regular files: a link's target, compared by status,
    # has no conversion), one per line, a quoted name (a newline, tab,
    # quote or backslash in it) refused; then the files' own bytes. Not
    # once the checkout is refused already (a tracked path that status
    # reports changed can be a FIFO, which hashing would block on).
    case $gate_extra in
      *checkout:*) ;;
      *)
    if ! gate_tree=$(GIT_NO_REPLACE_OBJECTS=1 git -C "$root" -c core.quotePath=false ls-tree -r --full-tree HEAD 2> /dev/null); then
      gate_extra+=" checkout:status-unknown"
    else
      gate_blobs= gate_paths=
      while IFS= read -r l; do
        case $l in
          '') ;;
          '100644 blob '*|'100755 blob '*)
            m=${l#* blob }; gate_blobs+="${m%%$'\t'*}"$'\n'; m=${m#*$'\t'}
            case $m in '"'*) gate_extra+=" checkout:quoted-path"; break ;; esac
            gate_paths+="$m"$'\n' ;;
        esac
      done <<< "$gate_tree"
      if ! gate_raw=$(cd "$root" && printf '%s' "$gate_paths" | GIT_NO_REPLACE_OBJECTS=1 git hash-object --no-filters --stdin-paths 2> /dev/null); then
        gate_extra+=" checkout:status-unknown"
      elif [ "$gate_raw"$'\n' != "$gate_blobs" ] && [ -n "$gate_paths$gate_raw" ]; then
        gate_extra+=" checkout:bytes-not-its-commit"
      fi
    fi
        ;;
    esac
  fi
  # --check-env also needs the dependency checkouts to be the pinned
  # ones, clean (scripts/dep_pins.py, as the run's preflight below: an
  # area run would stop there), at the manifest's own paths, with no
  # index entry marked, no sparse checkout, and their files' bytes their
  # blobs; .lake/ is otherwise outside the state.
  if [ "$check_env" = 1 ]; then
    (cd "$root" && python3 -I scripts/dep_pins.py --strict > /dev/null 2>&1) || gate_extra+=" deps:not-the-pinned-checkouts"
  fi
  if [ "${VCC_GATE_ENV:-}" != 1 ] || [ -n "$gate_extra" ]; then
    gate_why="not the gate's environment (VCC_GATE_ENV=${VCC_GATE_ENV:-unset}; reasons:${gate_extra:- none})"
    if [ "$check_env" = 1 ]; then echo "run.sh --gate --check-env: $gate_why" >&2; exit 1; fi
    echo "run.sh --gate: $gate_why: every area runs" >&2
    only_set=0; only=; only_areas=()
  fi
  if [ "$check_env" = 1 ]; then
    # The run's local inputs that no revision holds: the allowlisted
    # variables as inherited (each record, or the name unset), and the
    # checkout's bench cache (.cache/bench, which build-systems and
    # difftest use when present; a link to it followed, once, and below
    # it each entry's name, type, mode and size, and a link's target, not
    # followed; not its build/ and results/ directories, nor the fetcher's
    # .tmp.* and .lock.* at its top), as one digest. A gate reuses an
    # earlier run's results only from a run whose check printed the same
    # line, before the run and after it. Also the Lean the checkout
    # selects: `lean --print-prefix` run in it (an Elan proxy's choice, an
    # Elan directory override included, even with no elan command on PATH
    # for the check above), and the lake on PATH by its physical path and
    # by `lake --version` run in the checkout (one taken from a toolchain
    # directly; an Elan proxy's choice); a lean or lake that fails prints
    # no state.
    if ! gate_state=$( {
          if command -v lean > /dev/null 2>&1; then
            lp=$(cd "$root" && lean --print-prefix 2> /dev/null) || exit 1
            printf 'lean-prefix %q\n' "$lp"
          else printf 'lean-prefix absent\n'; fi
          if lk=$(command -v lake 2> /dev/null); then
            lk=$(realpath -e -- "$lk") || exit 1
            lv=$(cd "$root" && lake --version 2> /dev/null) || exit 1
            printf 'lake %q %q\n' "$lk" "$lv"
          else printf 'lake absent\n'; fi
          for v in PATH HOME TMPDIR LANG LEAN_NUM_THREADS LAKE_ARTIFACT_CACHE LAKE_CACHE_DIR PYTHONDONTWRITEBYTECODE; do
            seen=0; for kv in "${gate_rec[@]}"; do [ "${kv%%=*}" = "$v" ] && seen=1; done
            [ "$seen" = 1 ] || printf 'env %s unset\n' "$v"
          done
          for kv in "${gate_rec[@]}"; do printf 'env %q\n' "$kv"; done
          if [ -e "$root/.cache/bench" ] || [ -L "$root/.cache/bench" ]; then
            b=$(cd "$root/.cache/bench" && pwd -P) || exit 1
            find "$b" -mindepth 1 \( -path "$b/build" -o -path "$b/results" -o -path "$b/.tmp.*" -o -path "$b/.lock.*" \) -prune \
              -o -printf 'cache %P %y %m %s %l\n' || exit 1
          fi; } | LC_ALL=C sort | sha256sum; st=("${PIPESTATUS[@]}"); [ "${st[*]}" = "0 0 0" ]) \
        || ! echo "state=${gate_state%% *}"; then
      echo "run.sh --gate --check-env: the local inputs could not be read, or the state not printed" >&2; exit 1
    fi
    exit 0
  fi
fi
if [ "$only_set" = 1 ]; then
  # One line of comma-separated area names, nothing else (no empty name,
  # no blank or newline), so that a malformed list cannot run less than
  # it names.
  only_re='^[a-z-]+(,[a-z-]+)*$'
  [[ "$only" =~ $only_re ]] || { echo "run.sh: --only takes AREA[,AREA...], comma-separated area names: '$only'" >&2; exit 2; }
  IFS=, read -r -a only_areas <<< "$only"
  for a in "${only_areas[@]}"; do
    known=0; for e in "${area_list[@]}"; do [ "${e%%:*}" = "$a" ] && known=1; done
    [ "$known" = 1 ] || { echo "run.sh: unknown area '$a' (tests/run.sh --list)" >&2; exit 2; }
  done
fi
# area NAME: whether this run includes area NAME. A NAME area_list does
# not list (as --list prints it, read here) stops the whole run, even from
# a subshell: such a block would run in a full run but never under --only,
# so the merge gate (scripts/regate_plan.py) could not schedule it.
run_sh_areas=" "; for e in "${area_list[@]}"; do
  [[ ${e%%:*} =~ ^[a-z-]+$ ]] || { echo "run.sh: area_list entry '$e' does not start with one name" >&2; exit 2; }
  run_sh_areas+="${e%%:*} "
done
readonly run_sh_areas  # area() reads it; a block reusing the name fails at once
area() {
  if [ $# -ne 1 ] || [[ ! $1 =~ ^[a-z-]+$ ]] || [[ $run_sh_areas != *" $1 "* ]]; then
    echo "run.sh: area '$*' is not in area_list (one listed name)" >&2
    kill -TERM "$$"; sleep 1; kill -KILL "$$"; exit 2  # KILL if TERM was ignored on entry
  fi
  [ "$only_set" = 0 ] && return 0
  local a; for a in "${only_areas[@]}"; do [ "$a" = "$1" ] && return 0; done
  return 1
}
# For this script's self-test (the scripts area): print the areas `area`
# selects and stop, before tests/out is touched or anything runs.
if [ "$selftest" = 1 ]; then
  for e in "${area_list[@]}"; do area "${e%%:*}" && echo "${e%%:*}"; done
  exit 0
fi
cc="$root/.lake/build/bin/lean-cc"
out="$root/tests/out"
rm -rf "$out"; mkdir -p "$out"
fails=0; passes=0
pass() { passes=$((passes+1)); echo "PASS $1"; }
fail() { fails=$((fails+1)); echo "FAIL $1"; }
# has GREP-ARGS: grep -q of standard input that reads all of it (#58).
# Under pipefail, `PRODUCER | grep -q` fails with the producer's SIGPIPE
# (exit 141) when grep stops at a match while the producer still writes.
has() { local r; grep -q "$@"; r=$?; cat > /dev/null; return $r; }
# sub_harness LABEL NAME LOG RC [TAG [notes]]: the results of a sub-harness that wrote
# LOG and exited RC: its PASS, FAIL and SKIP lines printed (with TAG, a
# fixed word, as "PASS TAG: ..."; with notes, its "# " note lines too, in
# their place, uncounted, as "# TAG: ..."), its PASS and
# FAIL lines counted; a failure for a non-zero exit with no FAIL line; and
# a failure unless LOG's last line is the harness's completion trailer,
# "NAME: N results", N >= 1 the number of its result lines (SKIPs
# included), byte for byte and newline-ended: a harness that stopped early, or returned 0 having run
# nothing, did not finish (#649). LABEL names it in the failures.
sub_harness() {
  local label=$1 name=$2 log=$3 rc=$4 tag=${5-} notes=${6-} n=0 p=0 f=0 l st=0 pat='^(PASS|FAIL|SKIP) '
  [ -z "$notes" ] || pat='^(PASS|FAIL|SKIP|#) '
  # A log that is missing or cannot be read (its redirection failed) is
  # the failure, before any count is read from it.
  if [ ! -f "$log" ] || [ ! -r "$log" ]; then fail "$label: its log $log is missing or cannot be read (exit $rc)"; return; fi
  # One read of the result lines, as text (a binary diagnostic between
  # them does not stop their replay), its status checked: 1 is no match,
  # more is a read error, the failure (#649).
  # The lines are spooled to LOG.results and replayed from there, each as
  # the log has it (a NUL too; a last line without its newline gains one).
  grep -aE "$pat" -- "$log" > "$log.results" || st=$?
  if [ "$st" -gt 1 ]; then fail "$label: its log $log could not be read (grep exit $st; the harness's exit $rc)"; return; fi
  if [ -n "$tag" ]; then sed -E "s/^(PASS|FAIL|SKIP|#) /\1 $tag: /" -- "$log.results"; else cat -- "$log.results"; fi
  while IFS= read -r l; do
    case $l in "# "*) continue ;; esac
    n=$((n + 1)); case $l in "PASS "*) p=$((p + 1)) ;; "FAIL "*) f=$((f + 1)) ;; esac
  done < "$log.results" 2>/dev/null
  passes=$((passes + p)); fails=$((fails + f))
  if [ "$rc" -ne 0 ] && [ "$f" -eq 0 ]; then fail "$label exited $rc: $(tail -3 "$log" | tr '\n\000' '  ')"
  elif [ "$n" -lt 1 ]; then fail "$label ran nothing: no PASS, FAIL or SKIP line (exit $rc): $(tail -3 "$log" | tr '\n\000' '  ')"
  elif ! printf '%s: %s results\n' "$name" "$n" | cmp -s - <(tail -n 1 -- "$log"); then
    fail "$label did not finish: its last line is not \"$name: $n results\" ($n result lines): $(tail -3 "$log" | tr '\n\000' '  ')"
  fi
}
# lake_scratch: a new scratch directory for the lake area, as lake_dir,
# under $TMPDIR (default /var/tmp; #649: a hard kill leaves the tree where
# the caller's cleanup of its own $TMPDIR reaches it), resolved to an
# absolute path (a relative TMPDIR would not resolve from the package
# directory the fixture's commands run in).
lake_scratch() {
  local parent
  # NUL-delimited, so that a name ending in a newline keeps it.
  IFS= read -r -d '' parent < <(realpath -ez -- "${TMPDIR:-/var/tmp}") && [ -d "$parent" ] \
    && lake_dir=$(mktemp -d "$parent/vcc-lake.XXXXXX") && [ -d "$lake_dir" ]
}
# sq WORD: WORD quoted for sh (a path written into a generated script),
# every byte kept (a trailing newline too).
sq() { local q; q=$(printf '%sx' "$1" | sed "s/'/'\\\\''/g"); printf "'%s'" "${q%x}"; }
# abs_cmd NAME: the absolute path of the command NAME as PATH finds it.
abs_cmd() { local p; p=$(type -P "$1") || return 1; case $p in /*) ;; *) p="$PWD/$p" ;; esac; printf '%s' "$p"; }
# after PREFIX: the rest of each line of standard input that begins with
# the literal string PREFIX (a path, which may hold regex characters), so
# that only the rest is matched as a pattern.
after() { local l; while IFS= read -r l || [ -n "$l" ]; do case $l in "$1"*) printf '%s\n' "${l#"$1"}" ;; esac; done; }

# The dependency checkouts on disk are the pinned ones
# (scripts/dep_pins.py), checked before any Lake command or advice to
# run one,
# which would move a checkout at another revision to its pin (and git
# clean it) first.
pins=$(cd "$root" && python3 -I scripts/dep_pins.py 2>&1); r=$?
if [ "$r" -ne 0 ] && [ "$r" -ne 1 ]; then printf '%s\n' "$pins"; echo "the dependency check could not run (scripts/dep_pins.py, exit $r): see its message above"; exit 1
elif [ "$r" -eq 1 ]; then
  printf '%s\n' "$pins"; echo "the dependency checkouts are not the pinned ones (scripts/dep_pins.py): fix what it reports (save any local work first: when lake build moves a checkout to its pin, a conflicting tracked edit stops the checkout, and its git clean -xf there can delete untracked and ignored files)"; exit 1; fi
case $pins in *"note:"*) printf '%s\n' "$pins" ;; esac  # a check it skipped
[ -x "$cc" ] || { echo "lean-cc not built; run lake build"; exit 1; }
# A stale lean-cc (left over from an earlier build, when the current
# sources do not build) would test another compiler: refuse it.
if command -v lake > /dev/null && ! (cd "$root" && lake --no-build build lean-cc > /dev/null 2>&1); then
  echo "lean-cc is not up to date with the sources (lake --no-build build lean-cc fails); run lake build"; exit 1; fi

# --- The foreign components of the freestanding links: putchar by a
#     system call, and the startup code of tests/link-image (for links by
#     ld itself). Compiled by gcc, freestanding.
fcc=(gcc -c -O2 -fno-pic -ffreestanding -fno-stack-protector -fno-asynchronous-unwind-tables)
"${fcc[@]}" "$root/tests/freestanding/putchar.c" -o "$out/putchar.o" && as "$root/tests/link-image/start.s" -o "$out/start.o" \
  || fail "compile the freestanding foreign components"

# --- The two-translation-unit fixtures, end to end through the verified
#     pipeline (lean-cc compiles C with compileUnit), in all four
#     combinations of lean-cc and gcc for the two units, linked with the
#     C library as gcc links, and by the driver, which runs the
#     linked-image check on its link with the C library; then freestanding
#     (-nostdlib) links: by the driver, which requires the check to pass
#     (-fvcc-require-image-check), and by ld itself from
#     separately compiled objects, checked with lean-cc --check-image.
check_run() { # name exe [SECS]   (stdout compared byte for byte, and the exit status)
  # With SECS, the run is bounded (`timeout`, SIGKILL 10 s after its
  # SIGTERM). Its status 124 or 137 is also what a program exiting 124
  # or killed by SIGKILL gives, so it is compared as any other status,
  # and a mismatch names both readings.
  local rc why=
  if [ -n "${3:-}" ]; then
    timeout --kill-after=10 "$3" "$2" > "$out/stdout.txt"; rc=$?
    if [ "$rc" = 124 ] || [ "$rc" = 137 ]; then why="; the $3 s deadline passed, or the program exited $rc itself"; fi
  else "$2" > "$out/stdout.txt"; rc=$?; fi
  if cmp -s "$out/stdout.txt" "$exp_out" && [ "$rc" == "$exp_rc" ]; then pass "$1"
  else fail "$1 (stdout/exit differ: rc=$rc$why)"; fi
}
# check_run is shared by every area, so it stays outside the fixtures
# area; so is the host's code-model default, read only for the areas
# that use it (#187's nineteenth review).
# The host gcc's code-model default, which lean-cc follows (the link
# gets no -pie or -no-pie of the driver's, Driver.hostLinkArgs): the ELF type of a program gcc links given neither -pie nor -no-pie.
if area fixtures || area driver || area separate-link; then
  printf 'int main(void) { return 0; }\n' > "$out/hostpie.c"
  gcc "$out/hostpie.c" -o "$out/hostpie" && LC_ALL=C readelf -h "$out/hostpie" > "$out/hostpie.h" \
    || { echo "cannot link with the host gcc" >&2; exit 1; }
  if grep -q 'Type: *DYN' "$out/hostpie.h"; then host_pie=1 host_kind=DYN; else host_pie=0 host_kind=EXEC; fi
fi
if area fixtures; then
for dir in "$root"/tests/fixtures/*/; do
  name=$(basename "$dir"); fx="$dir"
  exp_out="$fx/expected.stdout"; exp_rc=$(cat "$fx/expected.exit")
  o="$out/$name"; mkdir -p "$o"
  gcc -O0 -c "$fx/a.c" -o "$o/gcc-a.o" && gcc -O0 -c "$fx/b.c" -o "$o/gcc-b.o"
  gcc "$o/gcc-a.o" "$o/gcc-b.o" -o "$o/gcc-gcc"
  check_run "$name: gcc -O0 reference matches expected" "$o/gcc-gcc"
  "$cc" -c "$fx/a.c" -o "$o/lean-a.o" && "$cc" -c "$fx/b.c" -o "$o/lean-b.o" \
    || fail "$name: lean-cc -c"
  for combo in "lean lean" "lean gcc" "gcc lean"; do
    set -- $combo
    gcc "$o/$1-a.o" "$o/$2-b.o" -o "$o/$1-$2" || { fail "$name: link $1-$2"; continue; }
    check_run "$name: a by $1, b by $2" "$o/$1-$2"
  done
  # A PIE of lean-cc's objects, linked by gcc (docs/design/CODE-MODELS.md):
  # the code is PC-relative and the address words become R_X86_64_RELATIVE
  # relocations of writable data, so no text relocation; with a gcc -fPIE
  # unit too, either way round (gcc's code reading a relocated address
  # word of ours, and ours reading gcc's).
  gcc -fPIE -O0 -c "$fx/a.c" -o "$o/gcc-pie-a.o" && gcc -fPIE -O0 -c "$fx/b.c" -o "$o/gcc-pie-b.o" \
    || fail "$name: gcc -fPIE -c"
  for combo in "lean-a.o lean-b.o" "lean-a.o gcc-pie-b.o" "gcc-pie-a.o lean-b.o"; do
    set -- $combo
    # readelf's output (in the C locale, as it is parsed) goes to files
    # first, so that readelf failing fails the test (a failing pipeline
    # under `!` would pass it).
    if gcc -pie -Wl,-z,now "$o/$1" "$o/$2" -o "$o/pie-$1-$2" 2>"$o/pie.err" && [ ! -s "$o/pie.err" ] \
       && LC_ALL=C readelf -h "$o/pie-$1-$2" > "$o/pie.h" && has "Type: *DYN" < "$o/pie.h" \
       && LC_ALL=C readelf -d "$o/pie-$1-$2" > "$o/pie.d" && ! has TEXTREL < "$o/pie.d"; then
      check_run "$name: a PIE of $1 and $2, linked by gcc" "$o/pie-$1-$2"
    else fail "$name: gcc -pie of $1 and $2: $(head -3 "$o/pie.err")"; fi
  done
  # A default link with the C library (dynamic, non-PIE, -z now): the
  # driver runs the linked-image check (lane D's dynamic reader), which
  # must pass, also under -fvcc-require-image-check.
  rm -f "$o/time.jsonl"
  "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -o "$o/driver-link" --time-report="$o/time.jsonl" 2>"$o/driver-link.err" \
    && [ ! -s "$o/driver-link.err" ] || fail "$name: driver link: $(head -3 "$o/driver-link.err")"
  check_run "$name: lean-cc compiles and links both units with the C library, the image checked" "$o/driver-link"
  python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); assert any(p["pass"] == "check-image" for p in r["passes"])' \
    "$o/time.jsonl" 2>/dev/null && pass "$name: the link with the C library ran the linked-image check" || fail "$name: no check-image pass in the time report of the glibc link"
  # The link with the C library is the host gcc's kind (a PIE if it links
  # PIEs by default, else not: Options.hostPie, docs/design/CODE-MODELS.md
  # section 6), binds eagerly and keeps its relocations
  # (Driver.hostLinkArgs), with no text relocation; the user's opposite
  # flag wins, and that link is checked too.
  LC_ALL=C readelf -h "$o/driver-link" > "$o/driver-link.h" 2>&1; LC_ALL=C readelf -d "$o/driver-link" > "$o/driver-link.d" 2>&1
  LC_ALL=C readelf -S -W "$o/driver-link" > "$o/driver-link.S" 2>&1
  if [ "$host_pie" = 1 ]; then kind=DYN other=-no-pie otherkind=EXEC; else kind=EXEC other=-pie otherkind=DYN; fi
  grep -q "Type: *$kind" "$o/driver-link.h" && grep -q "BIND_NOW" "$o/driver-link.d" \
    && { [ "$kind" = EXEC ] || grep -q "FLAGS_1.*PIE" "$o/driver-link.d"; } \
    && ! grep -q TEXTREL "$o/driver-link.d" && grep -q "\.rela\.text" "$o/driver-link.S" \
    && pass "$name: the link with the C library is the host gcc's kind ($kind), eagerly bound, with its relocations kept" \
    || fail "$name: the link with the C library is not $kind/-z now/--emit-relocs"
  rm -f "$o/time.jsonl"
  if "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" $other -o "$o/driver-other" --time-report="$o/time.jsonl" 2>"$o/driver-other.err" \
     && [ ! -s "$o/driver-other.err" ] && LC_ALL=C readelf -h "$o/driver-other" > "$o/driver-other.h" 2>&1 \
     && grep -q "Type: *$otherkind" "$o/driver-other.h"; then check_run "$name: a $other link by lean-cc, the image checked" "$o/driver-other"
  else fail "$name: $other does not override the host's default: $(head -3 "$o/driver-other.err")"; fi
  python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); assert any(p["pass"] == "check-image" for p in r["passes"])' \
    "$o/time.jsonl" 2>/dev/null && pass "$name: the $other link ran the linked-image check" || fail "$name: no check-image pass in the time report of the $other link"
  # Only the user's -static and -z lazy are outside the check: noted, or
  # refused under -fvcc-require-image-check.
  "$cc" "$fx/a.c" "$fx/b.c" -Wl,-z,lazy -o "$o/driver-lazy" 2>"$o/driver-lazy.err" \
    && grep -q "the linked-image check was not run: -z lazy" "$o/driver-lazy.err" \
    && pass "$name: a -z lazy link notes that the image is not checked" || fail "$name: no note for the -z lazy link: $(head -3 "$o/driver-lazy.err")"
  if "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -Wl,-z,lazy -o "$o/driver-lazy2" 2>"$o/req.err"; then fail "$name: -fvcc-require-image-check must refuse -z lazy"
  else grep -q "fvcc-require-image-check: -z lazy" "$o/req.err" && pass "$name: -fvcc-require-image-check refuses a -z lazy link" \
    || fail "$name: -fvcc-require-image-check -z lazy: $(head -3 "$o/req.err")"; fi
  # A lean-cc unit with the host gcc's plain -c object (its own default),
  # either way round, by the driver's default link, checked (#187's
  # thirteenth review).
  for side in a b; do
    if [ "$side" = a ]; then first="$fx/a.c" second="$o/gcc-b.o"; else first="$o/gcc-a.o" second="$fx/b.c"; fi
    if "$cc" -fvcc-require-image-check "$first" "$second" -o "$o/driver-plain" 2>"$o/plain.err" && [ ! -s "$o/plain.err" ] \
       && LC_ALL=C readelf -h "$o/driver-plain" > "$o/plain.h" && has "Type: *$host_kind" < "$o/plain.h"; then
      check_run "$name: lean-cc links $(basename "$first") with $(basename "$second") by default, checked ($host_kind)" "$o/driver-plain"
    else fail "$name: the driver's checked default link of $(basename "$first") and $(basename "$second"): $(head -3 "$o/plain.err")"; fi
  done
  # A lean-cc unit with a gcc -fPIE object, either way round, linked by
  # the driver as the host's default kind and with -pie and -no-pie, and
  # checked (#187's second and seventh reviews).
  for side in a b; do
    if [ "$side" = a ]; then first="$fx/a.c" second="$o/gcc-pie-b.o"; else first="$o/gcc-pie-a.o" second="$fx/b.c"; fi
    for mk in "":$host_kind -pie:DYN -no-pie:EXEC; do
      mf=${mk%%:*} mkind=${mk#*:}
      if "$cc" -fvcc-require-image-check $mf "$first" "$second" -o "$o/driver-mixed" 2>"$o/mixed.err" && [ ! -s "$o/mixed.err" ] \
         && LC_ALL=C readelf -h "$o/driver-mixed" > "$o/mixed.h" && has "Type: *$mkind" < "$o/mixed.h"; then
        check_run "$name: lean-cc links $(basename "$first") with $(basename "$second") ${mf:-by default}, checked ($mkind)" "$o/driver-mixed"
      else fail "$name: the driver's checked mixed link ${mf:-by default} of $(basename "$first") and $(basename "$second"): $(head -3 "$o/mixed.err")"; fi
    done
  done
  # Freestanding, by the driver: the check runs and must pass.
  rm -f "$o/time.jsonl"
  "$cc" -nostdlib -fvcc-require-image-check "$fx/a.c" "$fx/b.c" "$out/putchar.o" -o "$o/free" \
    --time-report="$o/time.jsonl" 2>"$o/free.err" && [ ! -s "$o/free.err" ] || fail "$name: freestanding driver link: $(head -3 "$o/free.err")"
  check_run "$name: lean-cc's freestanding link, the image checked, runs as gcc's" "$o/free"
  python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); assert any(p["pass"] == "check-image" for p in r["passes"])' \
    "$o/time.jsonl" 2>/dev/null && pass "$name: the freestanding link ran the linked-image check" || fail "$name: no check-image pass in the time report"
  "$cc" -nostdlib "$fx/a.c" "$o/gcc-b.o" "$out/putchar.o" -o "$o/free-mixed" 2>/dev/null || fail "$name: freestanding mixed link"
  check_run "$name: lean-cc's freestanding link with a gcc unit runs as gcc's" "$o/free-mixed"
  # Separately compiled, linked by ld against the foreign components, and
  # checked against both units.
  ld -static --emit-relocs "$out/start.o" "$o/lean-a.o" "$o/lean-b.o" "$out/putchar.o" -o "$o/ld-free" \
    || fail "$name: ld of the separately compiled units"
  check_run "$name: separately compiled, linked by ld with the foreign putchar, runs as gcc's" "$o/ld-free"
  "$cc" --check-image="$o/ld-free" --c-unit="$fx/a.c" --c-unit="$fx/b.c" --foreign=putchar:1 2>"$o/ld-free.err" \
    && pass "$name: the ld-linked image passes the linked-image check" || fail "$name: --check-image: $(head -3 "$o/ld-free.err")"
  # From its own records alone (PR 61's second review): the units found
  # in the image ld linked, and the foreign calls inferred from them.
  "$cc" --check-image="$o/ld-free" 2>"$o/ld-free-rec.err" \
    && pass "$name: the ld-linked image passes the check from its own unit records" || fail "$name: --check-image from records: $(head -3 "$o/ld-free-rec.err")"
done
# Common definitions (tests/commons, #1077): linked by the driver under
# -fvcc-require-image-check, and run. One unit's commons; a common beside
# a strong definition of ours (the strong one wins); three commons of one
# name; ours beside a larger foreign common request. A foreign strong definition overriding a common of ours is refused
# by the check (docs/COMPLETENESS.md).
cm="$root/tests/commons"; o="$out/commons"; mkdir -p "$o"
cm_run() { # label exe-name sources...
  local label=$1 exe=$2; shift 2
  if "$cc" -fvcc-require-image-check "$@" -o "$o/$exe" 2>"$o/$exe.err" && [ ! -s "$o/$exe.err" ]; then
    if "$o/$exe"; then pass "commons: $label"; else fail "commons: $label: exits $?"; fi
  else fail "commons: $label: the checked link: $(head -3 "$o/$exe.err")"; fi
}
cm_run "one unit's two commons, the image checked, run" one "$cm/one.c"
cm_run "a common and a strong definition of ours, the image checked, run (the strong one wins)" strong "$cm/common-get.c" "$cm/strong-main.c"
cm_run "three commons of one name, the image checked, run" three "$cm/common-get.c" "$cm/common-set.c" "$cm/common-main.c"
# A common the common rule makes a retained declaration (another unit
# defines x) is still a site of the cross-unit twin guard
# (slice.fnptr-twin): its function type names struct S, which a third
# unit completes differently.
rm -f "$o/twin"
"$cc" "$cm/twin-common.c" "$cm/twin-strong.c" "$cm/twin-other.c" -o "$o/twin" 2>"$o/twin.err"; st=$?
if [ "$st" = 1 ] && [ ! -e "$o/twin" ] && has -F -- "[slice.fnptr-twin]" < "$o/twin.err" && has -F -- "twin-common.c:1:" < "$o/twin.err"; then
  pass "commons: a shadowed common's function type is a site of the cross-unit twin guard"
else fail "commons: the twin guard on a shadowed common: exit $st, $(head -3 "$o/twin.err")"; fi
# A split allocation: our 4-byte common x beside a gcc object's 16-byte
# common request of x. Our 4 bytes load as zero, and the foreign code's
# store to byte 4, past our request, leaves them alone (the first and
# last of our 4 bytes are read before any store, and load as zero).
# gcc's object has the 16-byte common request.
if gcc -fcommon -O0 -c "$cm/split-foreign.c" -o "$o/split-foreign.o" 2>"$o/sf.err" \
   && [ "$(LC_ALL=C readelf -sW "$o/split-foreign.o" | awk '$8 == "x" { print $3, $7 }')" = "16 COM" ]; then
  cm_run "our common beside a larger foreign common request (a split allocation), the image checked, run" split "$cm/split-ours.c" "$o/split-foreign.o"
else fail "commons: gcc -c split-foreign.c (test setup): $(head -3 "$o/sf.err")"; fi
if gcc -O0 -c "$cm/foreign-strong.c" -o "$o/foreign-strong.o" 2>"$o/fs.err"; then
  rm -f "$o/override"
  "$cc" -fvcc-require-image-check "$cm/common-get.c" "$cm/main.c" "$o/foreign-strong.o" -o "$o/override" 2>"$o/override.err"; st=$?
  if [ "$st" != 1 ] || [ -e "$o/override" ]; then
    fail "commons: a foreign strong definition overriding a common of ours must be refused with exit 1 and no output (exit $st)"
  else has -F "common x: its regular provider: a foreign regular definition overrides a common of ours, which the check refuses" < "$o/override.err" \
    && pass "commons: a foreign strong definition overriding a common of ours is refused by the check" \
    || fail "commons: the override's refusal: $(head -3 "$o/override.err")"; fi
else fail "commons: gcc -c foreign-strong.c (test setup): $(head -3 "$o/fs.err")"; fi
# -fcommon (Q7 PR 5, #1055): two units' tentative definitions of g are
# common symbols (.comm), which the checked link merges, and which run.
cm_run "-fcommon: two units' tentative definitions of g, the image checked, run" tent -fcommon "$cm/tent-a.c" "$cm/tent-b.c"
"$cc" --emit-c-unit="$cm/tent-a.c" -fcommon -o "$o/tent-a.s" 2>"$o/tent-a-s.err" && has -x -E '[[:space:]]*\.comm[[:space:]]+g,[[:space:]]*4,[[:space:]]*4' < "$o/tent-a.s" \
  && pass "commons: --emit-c-unit -fcommon emits a tentative definition as .comm g, 4, 4" \
  || fail "commons: --emit-c-unit -fcommon: $(grep -m2 -E 'comm|g:' "$o/tent-a.s" 2>/dev/null; head -2 "$o/tent-a-s.err")"
"$cc" --emit-c-unit="$cm/tent-a.c" -o "$o/tent-a-nc.s" 2>"$o/tent-a-nc.err" && ! has -E '\.comm' < "$o/tent-a-nc.s" \
  && has -x 'g:' < "$o/tent-a-nc.s" && has -x -E '[[:space:]]*\.globl[[:space:]]+g' < "$o/tent-a-nc.s" \
  && pass "commons: --emit-c-unit without -fcommon emits no .comm, and g an ordinary external definition (-fno-common, the default)" \
  || fail "commons: --emit-c-unit, the default: $(head -2 "$o/tent-a-nc.err")"
"$cc" --emit-c-unit="$cm/tent-nocommon.c" -fcommon -o "$o/tent-nc.s" 2>"$o/tent-nc.err" \
  && has -x -E '[[:space:]]*\.comm[[:space:]]+g,[[:space:]]*4,[[:space:]]*4' < "$o/tent-nc.s" && ! has -E '\.comm[[:space:]]+h,' < "$o/tent-nc.s" \
  && has -x 'h:' < "$o/tent-nc.s" && has -x -E '[[:space:]]*\.globl[[:space:]]+h' < "$o/tent-nc.s" \
  && pass "commons: under -fcommon a nocommon tentative definition stays an ordinary definition" \
  || fail "commons: -fcommon with nocommon: $(grep -m2 comm "$o/tent-nc.s" 2>/dev/null; head -2 "$o/tent-nc.err")"
# The last of -fcommon and -fno-common given wins.
"$cc" --emit-c-unit="$cm/tent-a.c" -fcommon -fno-common -o "$o/tent-last.s" 2>"$o/tent-last.err" && ! has -E '\.comm' < "$o/tent-last.s" \
  && has -x 'g:' < "$o/tent-last.s" \
  && pass "commons: -fcommon -fno-common: the last given wins (no .comm, g an ordinary definition)" || fail "commons: -fcommon -fno-common: $(head -2 "$o/tent-last.err")"
"$cc" --emit-c-unit="$cm/tent-a.c" -fno-common -fcommon -o "$o/tent-last2.s" 2>"$o/tent-last2.err" \
  && has -x -E '[[:space:]]*\.comm[[:space:]]+g,[[:space:]]*4,[[:space:]]*4' < "$o/tent-last2.s" && ! has -x 'g:' < "$o/tent-last2.s" \
  && pass "commons: -fno-common -fcommon: the last given wins (.comm g)" || fail "commons: -fno-common -fcommon: $(head -2 "$o/tent-last2.err")"
# Without -fcommon the two tentative definitions are two definitions of g
# (C17 6.9p5), which the link refuses.
rm -f "$o/tent-nc"
if "$cc" -c "$cm/tent-a.c" -o "$o/tent-a0.o" 2>"$o/tent-nc-link.err" && "$cc" -c "$cm/tent-b.c" -o "$o/tent-b0.o" 2>>"$o/tent-nc-link.err"; then
  "$cc" "$o/tent-a0.o" "$o/tent-b0.o" -o "$o/tent-nc" 2>"$o/tent-nc-link.err"; st=$?
  if [ "$st" != 0 ] && [ ! -e "$o/tent-nc" ] && has -E "multiple definition of .g'" < "$o/tent-nc-link.err"; then
    pass "commons: without -fcommon the two units compile, and their two definitions of g do not link"
  else fail "commons: without -fcommon: exit $st, $(head -2 "$o/tent-nc-link.err")"; fi
else fail "commons: lean-cc -c of the units without -fcommon: $(head -2 "$o/tent-nc-link.err")"; fi
# Units compiled apart, one with -fcommon and one with -fno-common: each
# unit's record keeps its own flag, so the driver's checked link, and a
# standalone check from the records of gcc's link of the same objects
# (with its link map, which a check of commons needs), replay each unit as
# compiled; --check-image's --c-unit replays all its units under the flag
# given, whose effect must reproduce the compiled definitions (the
# fixtures make the setting observable: each has a tentative definition
# the setting decides).
if "$cc" -fcommon -c "$cm/tent-a.c" -o "$o/tent-a.o" 2>"$o/ta.err" && "$cc" -fcommon -c "$cm/tent-b.c" -o "$o/tent-b.o" 2>"$o/tb.err" \
   && "$cc" -fcommon -fno-common -c "$cm/tent-strong.c" -o "$o/tent-s.o" 2>"$o/ts.err"; then
  # tent-strong.c's tentative definition of t is an ordinary one: its unit
  # was compiled with -fcommon -fno-common, the last of which wins, so its
  # replays must give t the same form.
  LC_ALL=C readelf -sW "$o/tent-s.o" | awk '$8 == "t" { n++; if ($4 == "OBJECT" && $5 == "GLOBAL" && $7 ~ /^[0-9]+$/) ok++ } END { exit !(n == 1 && ok == 1) }' \
    && pass "commons: the -fcommon -fno-common unit's tentative definition of t is an ordinary definition" \
    || fail "commons: t in the -fcommon -fno-common unit: $(LC_ALL=C readelf -sW "$o/tent-s.o" | awk '$8 == "t"')"
  if "$cc" -fvcc-require-image-check "$o/tent-a.o" "$o/tent-s.o" -o "$o/tent-mixed" 2>"$o/tent-mixed.err" && [ ! -s "$o/tent-mixed.err" ] \
     && "$o/tent-mixed"; then
    pass "commons: a -fcommon unit beside a -fno-common unit with g's strong definition, the image checked, run"
  else fail "commons: the mixed -fcommon/-fno-common link: $(head -3 "$o/tent-mixed.err")"; fi
  if gcc -Wl,-z,now "$o/tent-a.o" "$o/tent-s.o" -o "$o/tent-gm" -Wl,-Map="$o/tent-gm.map" 2>"$o/tent-gm.err"; then
    "$cc" --check-image="$o/tent-gm" --link-map="$o/tent-gm.map" > "$o/tent-gm.chk" 2>&1 && [ ! -s "$o/tent-gm.chk" ] \
      && pass "commons: gcc's mixed -fcommon/-fno-common link passes --check-image from its unit records" \
      || fail "commons: --check-image of gcc's mixed link: $(head -3 "$o/tent-gm.chk")"
  else fail "commons: gcc's mixed link (test setup): $(head -3 "$o/tent-gm.err")"; fi
  if gcc -Wl,-z,now "$o/tent-a.o" "$o/tent-b.o" -o "$o/tent-g" -Wl,-Map="$o/tent-g.map" 2>"$o/tent-g.err"; then
    "$cc" --check-image="$o/tent-g" --link-map="$o/tent-g.map" -fcommon --c-unit="$cm/tent-a.c" --c-unit="$cm/tent-b.c" > "$o/tent-cu.chk" 2>&1 \
      && [ ! -s "$o/tent-cu.chk" ] && pass "commons: --check-image --c-unit -fcommon replays the -fcommon units and passes" \
      || fail "commons: --check-image --c-unit -fcommon: $(head -3 "$o/tent-cu.chk")"
    # The option set applies to every --c-unit, wherever it is given: a
    # final -fcommon after both, and then a -fno-common after that.
    "$cc" --check-image="$o/tent-g" --link-map="$o/tent-g.map" --c-unit="$cm/tent-a.c" --c-unit="$cm/tent-b.c" -fcommon > "$o/tent-cu2.chk" 2>&1 \
      && [ ! -s "$o/tent-cu2.chk" ] && pass "commons: --check-image --c-unit ... -fcommon, the flag after the units, passes" \
      || fail "commons: --check-image with -fcommon after the units: $(head -3 "$o/tent-cu2.chk")"
    "$cc" --check-image="$o/tent-g" --link-map="$o/tent-g.map" --c-unit="$cm/tent-a.c" --c-unit="$cm/tent-b.c" -fcommon -fno-common > "$o/tent-cu3.chk" 2>&1; st=$?
    [ "$st" = 1 ] && has -F "the declarations of 'g' do not agree" < "$o/tent-cu3.chk" \
      && pass "commons: --check-image --c-unit ... -fcommon -fno-common, the last given, refuses the image of -fcommon units" \
      || fail "commons: --check-image with -fcommon -fno-common after the units: exit $st, $(head -3 "$o/tent-cu3.chk")"
    "$cc" --check-image="$o/tent-g" --link-map="$o/tent-g.map" --c-unit="$cm/tent-a.c" --c-unit="$cm/tent-b.c" > "$o/tent-cu0.chk" 2>&1; st=$?
    [ "$st" = 1 ] && has -F "the declarations of 'g' do not agree" < "$o/tent-cu0.chk" \
      && pass "commons: --check-image --c-unit without -fcommon refuses the image of -fcommon units" \
      || fail "commons: --check-image --c-unit without -fcommon: exit $st, $(head -3 "$o/tent-cu0.chk")"
  else fail "commons: gcc's link of the -fcommon units (test setup): $(head -3 "$o/tent-g.err")"; fi
else fail "commons: lean-cc -c of the -fcommon fixtures: $(head -3 "$o/ta.err" "$o/tb.err" "$o/ts.err" 2>/dev/null)"; fi
# Forwarded to the preprocessor, -fcommon and -fno-common are refused (a
# completeness limit, in the driver's table of rejection reasons): they
# would not reach lean-cc's frontend. Each refusal names its argument.
for fw in "-Wp,-fcommon" "-Wp,-fno-common" "-Xpreprocessor -fcommon" "-Xpreprocessor -fno-common"; do
  # shellcheck disable=SC2086
  "$cc" $fw -c "$cm/tent-a.c" -o "$o/fw.o" 2>"$o/fw.err"; st=$?
  [ "$st" = 1 ] && has -F "is not supported: forwarded to the preprocessor" < "$o/fw.err" \
    && pass "commons: $fw is refused" || fail "commons: $fw: exit $st, $(head -2 "$o/fw.err")"
done
fi # fixtures
# The remaining tests use the two-unit fixture.
fx="$root/tests/fixtures/two-unit"
exp_out="$fx/expected.stdout"; exp_rc=$(cat "$fx/expected.exit")

# The code-model tests are the driver's (tests/run.sh --only driver).
if area driver; then
# --- The code model follows the host gcc's default both ways
#     (Driver.hostPieLevel; the link's kind is gcc's own): a gcc wrapper
#     first on PATH makes the default the one asked for, FAKE_PIE (-pie
#     or -no-pie). The frontend's macros and the host preprocessor's agree
#     with it, and the link is of that kind, checked.
mkdir -p "$out/fakepie"
#     The compile default is given to every run that compiles, and
#     FAKE_PIE to every other run (a link), first, so that the user's
#     flags come later and win, as a host's own default is. FAKE_LEVEL
#     sets the compile default apart from the link's (#187's fourth and
#     sixth reviews); FAKE_LOG, if set, logs each probe, and FAKE_ARGLOG
#     each probe's arguments.
printf '#!/bin/sh\n[ -n "$FAKE_ARGLOG" ] && echo "$*" >> "$FAKE_ARGLOG"\nm=-fno-PIE; [ "$FAKE_PIE" = -pie ] && m=-fPIE; [ -n "$FAKE_LEVEL" ] && m=$FAKE_LEVEL\ncase "$*" in\n  *"-E -Xpreprocessor -dM -x c /dev/null") [ -n "$FAKE_LOG" ] && echo level >> "$FAKE_LOG"; exec %s "$@" $m ;;\nesac\ncase " $* " in\n  *" -c "*|*" -S "*|*" -E "*|*" -M "*|*" -MM "*|*" -fsyntax-only "*) exec %s $m "$@" ;;\nesac\nexec %s $m $FAKE_PIE "$@"\n' \
  "$(command -v gcc)" "$(command -v gcc)" "$(command -v gcc)" > "$out/fakepie/gcc"
chmod +x "$out/fakepie/gcc"
printf '#if !defined __PIE__ || __PIE__ != 2 || __pic__ != 2\n#error not PIE\n#endif\nint main(void) { return 0; }\n' > "$out/fakepie/pie.c"
printf '#if defined __PIE__ || defined __pic__\n#error PIE\n#endif\nint main(void) { return 0; }\n' > "$out/fakepie/nopie.c"
for m in -pie -no-pie; do
  if [ "$m" = -pie ]; then src=pie.c kind=DYN; else src=nopie.c kind=EXEC; fi
  rm -f "$out/fakepie/time.jsonl"
  if PATH="$out/fakepie:$PATH" FAKE_PIE=$m "$cc" -fvcc-require-image-check "$out/fakepie/$src" -o "$out/fakepie/app$m" \
       --time-report="$out/fakepie/time.jsonl" 2>"$out/fakepie/err" \
     && PATH="$out/fakepie:$PATH" FAKE_PIE=$m "$cc" -E -x assembler-with-cpp "$out/fakepie/$src" -o /dev/null 2>>"$out/fakepie/err" \
     && LC_ALL=C readelf -h "$out/fakepie/app$m" > "$out/fakepie/h" 2>&1 && grep -q "Type: *$kind" "$out/fakepie/h" \
     && python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); assert any(p["pass"] == "check-image" for p in r["passes"])' \
       "$out/fakepie/time.jsonl" 2>/dev/null \
     && "$out/fakepie/app$m"; then
    pass "code model: a host gcc defaulting to $m gives its macros and a checked $kind link"
  else fail "code model: a host gcc defaulting to $m: $(head -3 "$out/fakepie/err")"; fi
done
#     The documented fallback for the address of a weak copied object
#     (CODE-MODELS.md, section 2; #187's eleventh review): under a PIE
#     default the check refuses a unit holding &environ, leaving the
#     existing output, and -no-pie links it, checked, and it runs.
printf 'extern char **environ;\nchar ***pe = &environ;\nint main(void) { return *pe == environ ? 3 : 4; }\n' > "$out/fakepie/envw.c"
echo old > "$out/fakepie/envw"
if ! PATH="$out/fakepie:$PATH" FAKE_PIE=-pie "$cc" -fvcc-require-image-check "$out/fakepie/envw.c" -o "$out/fakepie/envw" 2>"$out/fakepie/err" \
   && grep -q 'which meets our pieces' "$out/fakepie/err" && [ "$(cat "$out/fakepie/envw")" = old ] \
   && PATH="$out/fakepie:$PATH" FAKE_PIE=-pie "$cc" -no-pie -fvcc-require-image-check "$out/fakepie/envw.c" -o "$out/fakepie/envw" 2>"$out/fakepie/err" \
   && LC_ALL=C readelf -h "$out/fakepie/envw" > "$out/fakepie/h" 2>&1 && grep -q 'Type: *EXEC' "$out/fakepie/h" \
   && { "$out/fakepie/envw"; [ $? = 3 ]; }; then
  pass "code model: under a PIE default, &environ is refused (the output kept) and -no-pie links it, checked"
else fail "code model: the -no-pie fallback for &environ: $(head -3 "$out/fakepie/err")"; fi
#     The level a unit was compiled with is replayed (#187's first
#     review): a unit branching on __PIE__, compiled with -c and linked
#     apart, is checked from its record whatever the default at the check;
#     --check-image --c-unit and --emit-c-unit follow the default, or
#     -fPIE/-fno-pie; informational queries need no host gcc, nor does a
#     -fsyntax-only with a code-model flag (no probe is needed).
printf 'int main(void) {\n#ifdef __PIE__\n  return 3;\n#else\n  return 4;\n#endif\n}\n' > "$out/fakepie/pm.c"
fp() { PATH="$out/fakepie:$PATH" FAKE_PIE=$1 "${@:2}"; }
#     Under a PIE compile default the dependency file (-MD, written from
#     the frontend's own preprocessing, issue #540) follows it too: the
#     program and its dependency file take the PIE branch, with and
#     without -MD (#187's twenty-eighth review).
mkdir -p "$out/fakepie/pd"
printf '#if __PIE__ == 2\n#include "two.h"\n#else\n#include "none.h"\n#endif\nint main(void) { return V; }\n' > "$out/fakepie/pd/pd.c"
printf '#define V 2\n' > "$out/fakepie/pd/two.h"; printf '#define V 7\n' > "$out/fakepie/pd/none.h"
if fp -pie "$cc" -MD -c "$out/fakepie/pd/pd.c" -o "$out/fakepie/pd/pd.o" 2>"$out/fakepie/err" \
   && fp -pie "$cc" "$out/fakepie/pd/pd.o" -o "$out/fakepie/pd/pd" 2>>"$out/fakepie/err" \
   && { "$out/fakepie/pd/pd"; [ $? = 2 ]; } && grep -q 'two\.h' "$out/fakepie/pd/pd.d" && ! grep -q 'none\.h' "$out/fakepie/pd/pd.d" \
   && fp -pie "$cc" "$out/fakepie/pd/pd.c" -o "$out/fakepie/pd/pd2" 2>>"$out/fakepie/err" && { "$out/fakepie/pd/pd2"; [ $? = 2 ]; }; then
  pass "code model: under a PIE default, -MD's dependency file and the program take the PIE branch"
else fail "code model: -MD under a PIE default: $(head -3 "$out/fakepie/err")"; fi
for m in -pie -no-pie; do
  if [ "$m" = -pie ]; then other=-no-pie flag=-fPIE want=3; else other=-pie flag=-fno-pie want=4; fi
  app="$out/fakepie/pm$m"
  if fp $m "$cc" -c "$out/fakepie/pm.c" -o "$app.o" 2>"$out/fakepie/err" \
     && fp $m "$cc" -fvcc-require-image-check "$app.o" -o "$app" 2>>"$out/fakepie/err" \
     && fp $other "$cc" --check-image="$app" 2>>"$out/fakepie/err" \
     && fp $m "$cc" --check-image="$app" --c-unit="$out/fakepie/pm.c" 2>>"$out/fakepie/err" \
     && fp $other "$cc" --check-image="$app" --c-unit="$out/fakepie/pm.c" $flag 2>>"$out/fakepie/err" \
     && ! fp $other "$cc" --check-image="$app" --c-unit="$out/fakepie/pm.c" 2>/dev/null \
     && fp $m "$cc" -S "$out/fakepie/pm.c" -o "$app.s" 2>>"$out/fakepie/err" \
     && fp $m "$cc" --emit-c-unit="$out/fakepie/pm.c" -o "$app.e.s" 2>>"$out/fakepie/err" \
     && python3 -I -c 'import sys; e=open(sys.argv[1]).read(); assert e and open(sys.argv[2]).read().startswith(e)' "$app.e.s" "$app.s" \
     && { "$app"; [ $? = "$want" ]; }; then
    pass "code model: a __PIE__-dependent unit compiled under a $m default is replayed at its level (records, --c-unit, --emit-c-unit)"
  else fail "code model: the replay of a unit compiled under a $m default: $(head -3 "$out/fakepie/err")"; fi
done
#     An explicit -fpie (level 1) is recorded and replayed under either
#     default, and --emit-c-unit takes it (#187's third review).
printf 'int main(void) {\n#if __PIE__ == 1 && __pic__ == 1\n  return 5;\n#else\n  return 6;\n#endif\n}\n' > "$out/fakepie/p1.c"
app="$out/fakepie/p1"
if fp -no-pie "$cc" -fpie -c "$out/fakepie/p1.c" -o "$app.o" 2>"$out/fakepie/err" \
   && fp -pie "$cc" -fvcc-require-image-check "$app.o" -o "$app" 2>>"$out/fakepie/err" \
   && fp -pie "$cc" --check-image="$app" 2>>"$out/fakepie/err" \
   && fp -no-pie "$cc" --check-image="$app" 2>>"$out/fakepie/err" \
   && fp -pie "$cc" -fpie -S "$out/fakepie/p1.c" -o "$app.s" 2>>"$out/fakepie/err" \
   && fp -pie "$cc" --emit-c-unit="$out/fakepie/p1.c" -fpie -o "$app.e.s" 2>>"$out/fakepie/err" \
   && python3 -I -c 'import sys; e=open(sys.argv[1]).read(); assert e and open(sys.argv[2]).read().startswith(e)' "$app.e.s" "$app.s" \
   && { "$app"; [ $? = 5 ]; }; then
  pass "code model: a unit compiled with -fpie is recorded at level 1 and replayed under either default (and --emit-c-unit -fpie)"
else fail "code model: the -fpie unit's replay: $(head -3 "$out/fakepie/err")"; fi
#     -fpic and -fPIC (milestone 6's PIC compile side, docs/design/
#     CODE-MODELS.md section 10, PR 6a): PIC without PIE, so __pic__ and
#     __PIC__ are the level and __pie__ and __PIE__ undefined, as in gcc;
#     the unit compiles under the pic code model, with a local alias for
#     each external function it defines, which its own calls target. The
#     unit record and the AST record keep the levels, so their replays
#     (compileRecorded, the AST record's check) compile under them, and
#     --c-unit and --emit-c-unit under the invocation's flag ($flag): the
#     unit calls its own function, so a replay under another model has
#     other assembly, which the stale-unit gate and the AST record's digest
#     refuse. An object for an executable links checked under either
#     default; the checked -shared link is below (PIC PR 6b).
cat > "$out/fakepie/pc.c" <<'EOF'
static int k = 3;
int helper(int v) { return v + k; }
int main(void) {
#if defined(__PIE__) || defined(__pie__)
  return 1;
#elif __PIC__ == 2 && __pic__ == 2
  return helper(4);
#elif __PIC__ == 1 && __pic__ == 1
  return helper(5);
#else
  return 2;
#endif
}
EOF
# cm_word OBJECT: the code-model field of its unit record (the tenth).
cm_word() {
  python3 -I - "$1" <<'PY'
import sys
b = open(sys.argv[1], "rb").read()
print(b[b.index(b"vcc-unit-10\x00"):].split(b"\x00")[9].decode())
PY
}
for m in -pie -no-pie; do
  if [ "$m" = -pie ]; then other=-no-pie kind=DYN; else other=-pie kind=EXEC; fi
  for lv in -fPIC:7:2 -fpic:8:1; do
    flag=${lv%%:*} want=${lv#*:}; want=${want%%:*}; word=pic${lv##*:}
    app="$out/fakepie/pc$m$flag"; rm -f "$app" "$app.o" "$app.s" "$app.e.s" "$app.rec" "$app.1"
    if fp $m "$cc" $flag -c "$out/fakepie/pc.c" -o "$app.o" 2>"$out/fakepie/err" \
       && [ "$(cm_word "$app.o")" = "$word" ] \
       && fp $m "$cc" $flag -S "$out/fakepie/pc.c" -o "$app.s" 2>>"$out/fakepie/err" \
       && has -E '^\.Lv[^ ]*_a:' < "$app.s" && has -E '^	call[ 	]+\.Lv[^ ]*_a$' < "$app.s" \
       && fp $m "$cc" -fvcc-require-image-check "$app.o" -o "$app" 2>>"$out/fakepie/err" \
       && fp $other "$cc" --check-image="$app" 2>>"$out/fakepie/err" \
       && fp $other "$cc" --check-image="$app" --c-unit="$out/fakepie/pc.c" $flag 2>>"$out/fakepie/err" \
       && fp $other "$cc" --emit-c-unit="$out/fakepie/pc.c" $flag -o "$app.e.s" 2>>"$out/fakepie/err" \
       && python3 -I -c '
import re, sys
e, s = open(sys.argv[1], "rb").read(), open(sys.argv[2], "rb").read()
i = s.index(b"\n\t.section .note.vcc.unit,")
assert e and e == s[:i]
# The suffix is one whole note and nothing after it (as the -S check of
# issue #110 reads it): its header, descsz bytes of description, then
# the final alignment.
ls = s[i:].decode().split("\n")
assert ls[:4] == ["", "\t.section .note.vcc.unit,\"\",@note", "\t.balign 4", "\t.long 4"], ls[:4]
m = re.fullmatch(r"\t\.long (0|[1-9][0-9]*)", ls[4]); assert m, ls[4]
assert ls[5:7] == ["\t.long 1", "\t.byte 86, 67, 67, 0"] and ls[-2:] == ["\t.balign 4", ""], ls
body = ls[7:-2]
assert body and all(re.fullmatch(r"\t\.byte [0-9]+(, [0-9]+)*", l) for l in body), body
assert sum(l.count(",") + 1 for l in body) == int(m.group(1))' "$app.e.s" "$app.s" \
       && has -E '^\.Lv[^ ]*_a:' < "$app.e.s" && has -E '^	call[ 	]+\.Lv[^ ]*_a$' < "$app.e.s" \
       && fp $m "$cc" $flag -c "$out/fakepie/pc.c" -o "$app.r.o" -fvcc-ast-record="$app.rec" 2>>"$out/fakepie/err" \
       && fp $other "$cc" --check-ast-record="$app.rec" "$app.r.o" 2>>"$out/fakepie/err" | has "matches" \
       && rm -f "$out/fakepie/time.jsonl" \
       && fp $m "$cc" -fvcc-require-image-check $flag "$out/fakepie/pc.c" -o "$app.1" --time-report="$out/fakepie/time.jsonl" 2>>"$out/fakepie/err" \
       && python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); assert any(p["pass"] == "check-image" for p in r["passes"])' \
            "$out/fakepie/time.jsonl" 2>>"$out/fakepie/err" \
       && LC_ALL=C readelf -h "$app" | has "Type: *$kind" && LC_ALL=C readelf -h "$app.1" | has "Type: *$kind" \
       && { "$app"; [ $? = "$want" ]; } && { "$app.1"; [ $? = "$want" ]; }; then
      pass "code model: a unit compiled with $flag under a $m default is PIC without PIE, has its aliases, links checked (as $kind, -c and in one invocation, the check run), the record-only check and the AST record replay it under the pic model, --emit-c-unit prints its assembly, and --c-unit agrees with the image"
    else fail "code model: the $flag unit under a $m default: $(head -3 "$out/fakepie/err")"; fi
  done
done
# The last code-model flag wins in --c-unit and --emit-c-unit, as in a
# compile, on a unit whose result tells PIE levels 1 and 2, PIC levels 1
# and 2, and none apart: -fPIE -fPIC is -fPIC, -fPIC -fPIE is -fPIE and -fPIE -fpie is
# -fpie, under a non-PIE compile default (so that losing both flags gives
# neither expected answer); and a cancellation after a PIC flag
# (-fPIC -fno-PIC, -fPIC -fno-pic, -fPIC -fno-PIE, -fpic -fno-pie) is
# -fno-pie, under a PIE default (so that it is not the default either).
# Each agrees with the image of the ordinary compile with its last flag
# and fails the image check against another's, and --emit-c-unit's text
# is that compile's -S output before its note.
printf 'int helper(int v) { return v + 1; }\nint main(void) {\n#if __PIE__ == 2\n  return 20;\n#elif __PIE__ == 1\n  return 21;\n#elif __PIC__ == 2\n  return helper(4);\n#elif __PIC__ == 1\n  return helper(30);\n#else\n  return 2;\n#endif\n}\n' > "$out/fakepie/lw.c"
rm -f "$out/fakepie/lw"*.s "$out/fakepie/lw-"* "$out/fakepie/lw"-f*
lw_err=
for f in -fPIC -fpic -fPIE -fpie -fno-pie; do
  fp -no-pie "$cc" $f -fvcc-require-image-check "$out/fakepie/lw.c" -o "$out/fakepie/lw$f" 2>"$out/fakepie/err" \
    && fp -no-pie "$cc" $f -S "$out/fakepie/lw.c" -o "$out/fakepie/lw$f.S.s" 2>>"$out/fakepie/err" \
    && python3 -I -c '
import sys
s = open(sys.argv[1], "rb").read()
open(sys.argv[2], "wb").write(s[:s.index(b"\n\t.section .note.vcc.unit,")])' "$out/fakepie/lw$f.S.s" "$out/fakepie/lw$f.s" \
    || lw_err="$lw_err [$f alone: $(head -1 "$out/fakepie/err")]"
done
for c in "-no-pie:-fPIE -fPIC:-fPIC:-fPIE" "-no-pie:-fPIC -fPIE:-fPIE:-fPIC" "-no-pie:-fPIE -fpie:-fpie:-fPIE" \
         "-pie:-fPIC -fno-PIC:-fno-pie:-fPIC" "-pie:-fPIC -fno-pic:-fno-pie:-fPIC" "-pie:-fPIC -fno-PIE:-fno-pie:-fPIC" \
         "-pie:-fpic -fno-pie:-fno-pie:-fpic"; do
  IFS=: read -r def fl last wrong <<< "$c"
  rm -f "$out/fakepie/lw-e.s"
  # shellcheck disable=SC2086
  if ! fp $def "$cc" --check-image="$out/fakepie/lw$last" --c-unit="$out/fakepie/lw.c" $fl 2>"$out/fakepie/err"; then
    lw_err="$lw_err [$fl ($def default) against $last's image: $(head -1 "$out/fakepie/err")]"
  elif fp $def "$cc" --check-image="$out/fakepie/lw$wrong" --c-unit="$out/fakepie/lw.c" $fl 2>"$out/fakepie/lw.err" \
       || ! has -F "the linked image does not match" < "$out/fakepie/lw.err"; then
    lw_err="$lw_err [$fl ($def default) against $wrong's image, not refused as a mismatch: $(head -1 "$out/fakepie/lw.err")]"
  elif ! fp $def "$cc" --emit-c-unit="$out/fakepie/lw.c" $fl -o "$out/fakepie/lw-e.s" 2>"$out/fakepie/err" \
       || ! cmp -s "$out/fakepie/lw-e.s" "$out/fakepie/lw$last.s"; then
    lw_err="$lw_err [--emit-c-unit $fl ($def default) is not the $last compile's text: $(head -1 "$out/fakepie/err")]"
  fi
done
[ -z "$lw_err" ] && pass "code model: in --c-unit and --emit-c-unit the last code-model flag wins (-fPIE -fPIC, -fPIC -fPIE, -fPIE -fpie under a non-PIE default; -fPIC or -fpic then a cancellation under a PIE default), as the ordinary compile's image and -S text show" \
  || fail "code model: the last code-model flag in --c-unit or --emit-c-unit:$lw_err"
# A -fPIC unit in a freestanding link (-nostdlib: static, the driver's
# _start calling its main), checked; and in a hosted one, a -fPIC unit
# making both an alias call of its own function and a call of a libc
# function the link imports through the PLT, checked under either default.
app="$out/fakepie/pcf"; rm -f "$app"
if "$cc" -nostdlib -fPIC -fvcc-require-image-check "$out/fakepie/pc.c" -o "$app" 2>"$out/fakepie/err" \
   && { "$app"; [ $? = 7 ]; }; then
  pass "code model: a -fPIC unit links checked freestanding (-nostdlib), its main reached from the driver's _start"
else fail "code model: the freestanding -fPIC link: $(head -3 "$out/fakepie/err")"; fi
printf 'int abs(int);\nint helper(int v) { return v + 3; }\nint main(void) { return helper(abs(-4)); }\n' > "$out/fakepie/imp.c"
for m in -pie -no-pie; do
  app="$out/fakepie/imp$m"; rm -f "$app" "$app.s"
  if fp $m "$cc" -fPIC -S "$out/fakepie/imp.c" -o "$app.s" 2>"$out/fakepie/err" \
     && has -E '^	call[ 	]+\.Lv[^ ]*_a$' < "$app.s" && has -E '^	call[ 	]+abs$' < "$app.s" \
     && fp $m "$cc" -fPIC -fvcc-require-image-check "$out/fakepie/imp.c" -o "$app" 2>>"$out/fakepie/err" \
     && LC_ALL=C objdump -d "$app" | has -E 'call +[0-9a-f]+ <abs@plt>' \
     && { "$app"; [ $? = 7 ]; }; then
    pass "code model: a -fPIC unit with an alias call and a libc import through the PLT links checked under a $m default and runs"
  else fail "code model: the -fPIC unit importing abs under $m: $(head -3 "$out/fakepie/err")"; fi
done
# Either explicit -f[no-]semantic-interposition leaves the pic model's
# aliases: the assembly is the plain -fPIC compile's.
si_err=
for si in -fsemantic-interposition -fno-semantic-interposition; do
  rm -f "$out/fakepie/si.s"
  fp -pie "$cc" -fPIC $si -S "$out/fakepie/pc.c" -o "$out/fakepie/si.s" 2>"$out/fakepie/err" \
    && cmp -s "$out/fakepie/si.s" "$out/fakepie/pc-pie-fPIC.s" && has -E '^	call[ 	]+\.Lv[^ ]*_a$' < "$out/fakepie/si.s" \
    || si_err="$si_err [$si: $(head -1 "$out/fakepie/err")]"
done
[ -z "$si_err" ] && pass "code model: -fPIC with -fsemantic-interposition or -fno-semantic-interposition gives the same aliases and assembly" \
  || fail "code model: -fPIC with a semantic-interposition flag:$si_err"
# An explicit code-model flag needs no compile-default probe: a -fPIC
# compile, --c-unit and --emit-c-unit with -fPIC, and the record-only
# check make none (the wrapper logs each probe), where a bare compile
# makes one (the control).
app="$out/fakepie/pc-pie-fPIC"; rm -f "$out/fakepie/probes.log" "$out/fakepie/np.o" "$out/fakepie/np.s"
if FAKE_LOG="$out/fakepie/probes.log" fp -pie "$cc" -fPIC -c "$out/fakepie/pc.c" -o "$out/fakepie/np.o" 2>"$out/fakepie/err" \
   && FAKE_LOG="$out/fakepie/probes.log" fp -pie "$cc" --check-image="$app" --c-unit="$out/fakepie/pc.c" -fPIC 2>>"$out/fakepie/err" \
   && FAKE_LOG="$out/fakepie/probes.log" fp -pie "$cc" --emit-c-unit="$out/fakepie/pc.c" -fPIC -o "$out/fakepie/np.s" 2>>"$out/fakepie/err" \
   && FAKE_LOG="$out/fakepie/probes.log" fp -pie "$cc" --check-image="$app" 2>>"$out/fakepie/err" \
   && [ ! -e "$out/fakepie/probes.log" ] \
   && FAKE_LOG="$out/fakepie/probes.log" fp -pie "$cc" -c "$out/fakepie/pc.c" -o "$out/fakepie/np.o" 2>>"$out/fakepie/err" \
   && [ "$(cat "$out/fakepie/probes.log")" = level ]; then
  pass "code model: -fPIC (a compile, --c-unit, --emit-c-unit) and the record-only check probe no compile default; a bare compile probes once"
else fail "code model: probes with an explicit -fPIC: $(head -3 "$out/fakepie/err") $(tr '\n' ' ' 2>/dev/null < "$out/fakepie/probes.log")"; fi
# The dependency file (-MD) follows the last code-model flag and the
# user's -U, as the frontend's preprocessing does (it is written from
# that preprocessing, issue #540): -fPIE -fpic is PIC level 1,
# and -fPIC -U__PIC__ leaves __PIC__ undefined and __pic__ 2 (still PIC,
# no PIE macro: any other combination is an #error), in either order (the
# macros are seeded before every -U, wherever it is); the dependency file
# names the header of that branch, and the program its value; and the
# explicit-source check (--c-unit, its own option collector) replays the
# image with the same flags.
mkdir -p "$out/fakepie/pm"
printf '#if defined __PIE__ || defined __pie__\n#error PIE\n#elif __PIC__ == 1 && __pic__ == 1\n#include "one.h"\n#elif __PIC__ == 2 && __pic__ == 2\n#include "two.h"\n#elif !defined __PIC__ && __pic__ == 2\n#include "none.h"\n#else\n#error unexpected\n#endif\nint main(void) { return V; }\n' > "$out/fakepie/pm/pm.c"
printf '#define V 1\n' > "$out/fakepie/pm/one.h"; printf '#define V 2\n' > "$out/fakepie/pm/two.h"; printf '#define V 5\n' > "$out/fakepie/pm/none.h"
pm_ok=1; pm_err=
for c in "-fPIE -fpic:one.h:1" "-fPIC -U__PIC__:none.h:5" "-U__PIC__ -fPIC:none.h:5" "-fpic -fPIC:two.h:2"; do
  fl=${c%%:*} hd=${c#*:}; hd=${hd%%:*} rc=${c##*:}
  rm -f "$out/fakepie/pm/pm.o" "$out/fakepie/pm/pm.d" "$out/fakepie/pm/pm"
  # shellcheck disable=SC2086
  if ! (cd "$out/fakepie/pm" && fp -pie "$cc" $fl -MD -c pm.c -o pm.o && fp -pie "$cc" pm.o -o pm) 2>"$out/fakepie/err"; then
    pm_ok=0; pm_err="$pm_err [$fl: the compile or link failed: $(head -1 "$out/fakepie/err")]"; continue; fi
  # shellcheck disable=SC2086
  if ! (cd "$out/fakepie/pm" && fp -no-pie "$cc" --check-image=pm --c-unit=pm.c $fl) 2>"$out/fakepie/err"; then
    pm_ok=0; pm_err="$pm_err [$fl: --check-image --c-unit refused: $(head -1 "$out/fakepie/err")]"; fi
  pm_hd=$(tr ' \\' '\n\n' < "$out/fakepie/pm/pm.d" | grep -E '^(one|two|none)\.h$' | tr '\n' ' ')
  "$out/fakepie/pm/pm"; pm_rc=$?
  if [ "$pm_hd" != "$hd " ] || [ "$pm_rc" != "$rc" ]; then
    pm_ok=0; pm_err="$pm_err [$fl: want $hd and exit $rc; the dependency file names '$pm_hd', the program exits $pm_rc]"; fi
done
[ $pm_ok = 1 ] && pass "code model: -MD follows the last code-model flag and -U (-fPIE -fpic, -fPIC -U__PIC__, -U__PIC__ -fPIC, -fpic -fPIC): the dependency file and the program take one branch, and --c-unit replays it" \
  || fail "code model: -MD with mixed code-model flags:$pm_err"
# Without -fpic or -fPIC, no aliases: the code model is the PIE level's.
if fp -pie "$cc" -S "$out/fakepie/pc.c" -o "$out/fakepie/pc-def.s" 2>"$out/fakepie/err" \
   && fp -pie "$cc" -fPIC -fpie -S "$out/fakepie/pc.c" -o "$out/fakepie/pc-last.s" 2>>"$out/fakepie/err" \
   && has -E '^main:' < "$out/fakepie/pc-def.s" && has -E '^main:' < "$out/fakepie/pc-last.s" \
   && { grep -qE '^\.Lv[^ ]*_a:' "$out/fakepie/pc-def.s"; [ $? = 1 ]; } \
   && { grep -qE '^\.Lv[^ ]*_a:' "$out/fakepie/pc-last.s"; [ $? = 1 ]; }; then
  pass "code model: without -fpic or -fPIC last, no local aliases (the PIE models)"
else fail "code model: aliases outside the pic model: $(head -3 "$out/fakepie/err")"; fi
# The edition and the PIC model together: a -std=c99 -fPIC unit that
# elaborates only under C99 with __PIC__ 2 (#error otherwise) replays
# under both (its record's profile and code model), in the checked link,
# the record-only image check and the AST record; the same unit replayed
# from its source without -std=c99 is refused (the control).
cat > "$out/fakepie/c99pic.c" <<'EOF'
#if !(__STDC_VERSION__ == 199901L && __PIC__ == 2 && __pic__ == 2) || defined(__PIE__) || defined(__pie__)
#error "not C99 at PIC level 2"
#endif
int helper(int v) { return v + 1; }
int main(void) { return helper(1) - 2; }
EOF
app="$out/fakepie/c99pic"; rm -f "$app" "$app.o" "$app.s" "$app.rec" "$out/fakepie/c99pic.err"; c99_rc=
if fp -pie "$cc" -std=c99 -fPIC -c "$out/fakepie/c99pic.c" -o "$app.o" -fvcc-ast-record="$app.rec" 2>"$out/fakepie/err" \
   && [ "$(cm_word "$app.o")" = pic2 ] \
   && fp -pie "$cc" -std=c99 -fPIC -S "$out/fakepie/c99pic.c" -o "$app.s" 2>>"$out/fakepie/err" \
   && has -E '^\.Lv[^ ]*_a:' < "$app.s" && has -E '^	call[ 	]+\.Lv[^ ]*_a$' < "$app.s" \
   && fp -pie "$cc" -fvcc-require-image-check "$app.o" -o "$app" 2>>"$out/fakepie/err" \
   && "$app" \
   && fp -no-pie "$cc" --check-image="$app" 2>>"$out/fakepie/err" \
   && fp -no-pie "$cc" --check-image="$app" --c-unit="$out/fakepie/c99pic.c" -std=c99 -fPIC 2>>"$out/fakepie/err" \
   && "$cc" --check-ast-record="$app.rec" "$app.o" >/dev/null 2>>"$out/fakepie/err" \
   && python3 -I -c '
import json, sys
j = json.load(open(sys.argv[1]))
c = j["config"]
assert c["profile"]["std"] == "c99" and c["codegen"]["pie"] == 0 and c["codegen"]["pic"] == 2
assert j["source"]["std"] == "c99" and j["source"]["pie"] == 0 and j["source"]["pic"] == 2
' "$app.rec" \
   && { fp -no-pie "$cc" --check-image="$app" --c-unit="$out/fakepie/c99pic.c" -fPIC 2>"$out/fakepie/c99pic.err"; c99_rc=$?; [ "$c99_rc" != 0 ]; } \
   && has 'not C99 at PIC level 2' < "$out/fakepie/c99pic.err"; then
  pass "code model: a -std=c99 -fPIC unit replays under its edition and the pic model (checked link, record-only image check, AST record); without -std=c99 its source replay is refused"
else
  case $c99_rc in
    "") c99_ctl="not run (an earlier step failed)" ;;
    0) c99_ctl="it succeeded, but should be refused" ;;
    *) c99_ctl="refused (exit $c99_rc) without the #error: $(head -3 "$out/fakepie/c99pic.err")" ;;
  esac
  fail "code model: -std=c99 -fPIC replay: $(head -3 "$out/fakepie/err"); the control without -std=c99: $c99_ctl"
fi
# The AST record's replay is under the recorded model: the record of a
# -fPIC compile with its PIC level changed to 0 names other assembly.
app="$out/fakepie/pc-pie-fPIC"
if [ -s "$app.rec" ] && python3 -I -c '
import json, sys
r = json.load(open(sys.argv[1])); r["config"]["codegen"]["pic"] = 0; r["source"]["pic"] = 0
json.dump(r, open(sys.argv[2], "w"))' "$app.rec" "$app.bad.rec" \
   && ! fp -pie "$cc" --check-ast-record="$app.bad.rec" "$app.r.o" > "$out/fakepie/err2" 2>&1 \
   && has -Fx "lean-cc: $app.bad.rec: the record's unit compiles to other assembly than the record names" < "$out/fakepie/err2"; then
  pass "code model: an AST record of a -fPIC compile with its PIC level removed replays under nonPic, and check 6 refuses its assembly"
else fail "code model: the AST record's PIC level: $(head -3 "$out/fakepie/err2" 2>/dev/null)"; fi
# The checked -shared link (milestone 6, PIC PR 6b; docs/design/
# CODE-MODELS.md section 10; docs/DRIVER.md, *Shared objects*): PIC units
# only, the driver's own -z now, -z relro and -Bsymbolic-functions (D1),
# GCC's CRT objects the only foreign objects (link.shared.foreign), the
# image checked as a shared object. Each library goes to a fresh path,
# and the time report shows the check ran (shared_ok).
shd="$out/shared"; mkdir -p "$shd"
# The driver refuses -shared with the CRT search variables set; the
# positive fixtures run without them (scc), and each refusal sets one.
scc() { env -u GCC_EXEC_PREFIX -u COMPILER_PATH -u LIBRARY_PATH "$cc" "$@"; }
# rej1 CMD...: CMD exits with status 1, a refusal (not a crash or a
# signal, whose status is any other nonzero).
rej1() { "$@"; [ $? -eq 1 ]; }
shared_ok() { # NAME OUT ARGS...: lean-cc ARGS -o OUT links a checked shared object
  local name=$1 so=$2; shift 2
  rm -f "$so" "$shd/time.jsonl"
  if scc "$@" -o "$so" --time-report="$shd/time.jsonl" 2>"$shd/err" \
     && file -b "$so" | has "shared object" \
     && python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); assert any(p["pass"] == "check-image" for p in r["passes"])' "$shd/time.jsonl" 2>/dev/null; then
    return 0
  else fail "shared: $name: $(head -3 "$shd/err")"; return 1; fi
}
# D1: the library's f calls g of another of its units; the executable
# defines its own g. With -Bsymbolic-functions the library's call binds
# to the library's g (11), the executable's to its own (2); the control,
# the same objects linked by gcc -shared without it, binds the library's
# call to the executable's g (12), so the test can tell the two apart.
printf 'int g(void) { return 1; }\n' > "$shd/d1g.c"
printf 'int g(void);\nint f(void) { return g() + 10; }\n' > "$shd/d1f.c"
printf '#include <stdio.h>\nint g(void) { return 2; }\nint f(void);\nint main(void) { printf("%%d %%d\\n", f(), g()); return 0; }\n' > "$shd/main.c"
d1run() { # SO: the output of an executable linked against SO
  gcc "$shd/main.c" "$1" -Wl,-rpath,"$(dirname "$1")" -o "$shd/main" 2>>"$shd/err" && "$shd/main"
}
if shared_ok "-fPIC -shared" "$shd/libd1a.so" -fPIC -shared "$shd/d1f.c" "$shd/d1g.c"; then
  r=; if r=$(d1run "$shd/libd1a.so") && [ "$r" = "11 2" ]; then
    pass "shared: -fPIC -shared of two units links a checked library; its call of its other unit's g binds within it (D1), the executable's g to its own"
  else fail "shared: -fPIC -shared: D1: got '${r:-}', not '11 2'"; fi
fi
if shared_ok "-fpic -shared" "$shd/libd1p.so" -fpic -shared "$shd/d1f.c" "$shd/d1g.c"; then
  pass "shared: -fpic -shared links a checked library"
fi
# -fPIC -c objects, then a separate checked -shared link (their records).
scc -fPIC -c "$shd/d1f.c" -o "$shd/d1f.o" && scc -fPIC -c "$shd/d1g.c" -o "$shd/d1g.o"
if shared_ok "separate -shared link" "$shd/libd1b.so" -shared "$shd/d1f.o" "$shd/d1g.o"; then
  r=; if r=$(d1run "$shd/libd1b.so") && [ "$r" = "11 2" ]; then
    pass "shared: -fPIC -c objects link into a checked library in a separate -shared link, D1 binding"
  else fail "shared: separate -shared link: D1: got '${r:-}', not '11 2'"; fi
fi
r=; if gcc -shared "$shd/d1f.o" "$shd/d1g.o" -o "$shd/libd1c.so" && r=$(d1run "$shd/libd1c.so") && [ "$r" = "12 2" ]; then
  pass "shared: D1 control: without -Bsymbolic-functions the library's call binds to the executable's g"
else fail "shared: D1 control: got '${r:-}', not '12 2'"; fi
# The initialiser boundary (CODE-MODELS section 10, Initialisers): the
# root object dlopen loads, libctor.so (gcc's), has a constructor that
# calls bump, a checked export of its dependency libctr.so, during that
# dlopen. bump reaches its static count through a pointer the loader
# relocates (R_X86_64_RELATIVE), so the call needs the checked library
# relocated; a call of get after dlopen returns sees the update.
printf 'static int count;\nstatic int *p = &count;\nint bump(void) { *p = *p + 1; return *p; }\nint get(void) { return *p; }\n' > "$shd/ctr.c"
printf 'static int count;\nint bump(void) { count = count + 1; return count; }\nint get(void) { return count; }\n' > "$shd/ctr0.c"
nrel() { readelf -rW "$1" | grep -c R_X86_64_RELATIVE; }
printf 'int bump(void);\n__attribute__((constructor)) static void init(void) { bump(); }\n' > "$shd/ctor.c"
printf '#include <dlfcn.h>\n#include <stdio.h>\nint main(int c, char **v) {\n  if (c != 3) return 2;\n  void *h = dlopen(v[1], RTLD_NOW);\n  if (!h) { printf("%%s\\n", dlerror()); return 1; }\n  void *l = dlopen(v[2], RTLD_NOW | RTLD_NOLOAD);\n  if (!l) { printf("%%s\\n", dlerror()); return 1; }\n  int (*get)(void) = (int (*)(void))dlsym(l, "get");\n  if (!get) { printf("%%s\\n", dlerror()); return 1; }\n  printf("%%d\\n", get());\n  return 0;\n}\n' > "$shd/host.c"
if shared_ok "initialiser fixture" "$shd/libctr.so" -fPIC -shared "$shd/ctr.c" \
   && shared_ok "initialiser fixture, control" "$shd/libctr0.so" -fPIC -shared "$shd/ctr0.c"; then
  r=; if readelf -rW "$shd/libctr.so" > /dev/null && readelf -rW "$shd/libctr0.so" > /dev/null \
     && [ "$(nrel "$shd/libctr.so")" -eq $(( $(nrel "$shd/libctr0.so") + 1 )) ] \
     && gcc -fPIC -shared "$shd/ctor.c" "$shd/libctr.so" -Wl,-rpath,"$shd" -o "$shd/libctor.so" \
     && gcc "$shd/host.c" -o "$shd/host" -ldl \
     && r=$("$shd/host" "$shd/libctor.so" "$shd/libctr.so") && [ "$r" = "1" ]; then
    pass "shared: a foreign constructor of the dlopen root calls a checked export of its dependency, after the dependency's relocation; a later call sees the update"
  else fail "shared: initialiser fixture: got '${r:-}', not '1'"; fi
fi
# The caller's objects on the same stack (CODE-MODELS section 10, #645):
# run tests of the four fixtures there, a gcc host whose automatic
# buffers reach a checked library's exports by pointer. (a) A caller's
# buffer passed to an export, which reads and rewrites it. (b) One
# caller buffer passed to two exports in turn; the second sees the
# first's writes alone. (c) outer calls the host's host_cb with its own
# local loc; host_cb updates loc[0], passes its own local buffer to the
# export inner, and returns; outer then passes loc and a scalar it kept
# back to the host.
# (d) after calls host_announce, which passes its local buffer to put
# and returns; after then calls deep, whose recursion runs over that
# buffer's addresses: host_note sees each frame's array twice, around
# its recursive call where there is one, with its depth and values, and
# the host checks that the live arrays are disjoint, that one overlaps
# the old buffer and that one lies below it. The fixtures show machine
# behaviour only: their coverage by the theorem is #645's PR C.
cat > "$shd/stk.c" <<'EOF'
int host_cb(int *q, int x);
void host_resumed(int a, int b, int k);
int host_announce(int n);
void host_note(int *p, int d, int up);
int fill(int *p, int n) {
  int s = 0;
  for (int i = 0; i < n; i++) { s = s + p[i]; p[i] = p[i] * 2 + i; }
  return s;
}
void put(int *p, int n, int v) { for (int i = 0; i < n; i++) p[i] = v + i; }
int scale(int *p, int n) {
  int s = 0;
  for (int i = 0; i < n; i++) { s = s + p[i]; p[i] = p[i] * 3; }
  return s;
}
int inner(int *p, int n, int v) {
  int s = 0;
  for (int i = 0; i < n; i++) { s = s + p[i]; p[i] = v + i; }
  return s;
}
int outer(int x) {
  int loc[2];
  int k = x * 7;
  loc[0] = x;
  loc[1] = x + 1;
  int r = host_cb(loc, x);
  host_resumed(loc[0], loc[1], k);
  return r;
}
int deep(int d) {
  int a[64];
  for (int i = 0; i < 64; i++) a[i] = d * 64 + i;
  host_note(a, d, 0);
  int s = 0;
  if (d > 0) s = deep(d - 1);
  host_note(a, d, 1);
  for (int i = 0; i < 64; i++) s = s + a[i];
  return s;
}
int after(int n) {
  int r = host_announce(n);
  return deep(7) - r;
}
EOF
cat > "$shd/stkhost.c" <<'EOF'
#include <stdint.h>
#include <stdio.h>
int fill(int *, int); void put(int *, int, int); int scale(int *, int);
int inner(int *, int, int); int outer(int); int after(int);
/* pr: N ints of P, after a label. The buffers the host passes are the
   interior of arrays with a sentinel -7 at each end, printed too. */
static void pr(const char *l, const int *p, int n) {
  printf("%s", l);
  for (int i = 0; i < n; i++) printf(" %d", p[i]);
  printf("\n");
}
static int seen[2];
int host_cb(int *q, int x) {
  int hb[5] = { -7, 400, 5, 6, -7 };
  if (!q || x != 5 || q[0] != 5) { printf("bad call\n"); return 0; }
  seen[0] = q[0]; seen[1] = q[1];
  q[0] = q[0] + 70000;
  int s = inner(hb + 1, 3, q[0]);
  printf("inner %d", s);
  pr("", hb, 5);
  return s == 411 ? s + x : 0;
}
void host_resumed(int a, int b, int k) { printf("resumed %d %d %d\n", a, b, k); }
static uintptr_t ann_lo, ann_hi;
static int below, over, down, up, bad;
static int *arr[8];
int host_announce(int n) {
  int hb[10] = { -7, -1, -1, -1, -1, -1, -1, -1, -1, -7 };
  if (n != 20) return 0;
  put(hb + 1, 8, n);
  ann_lo = (uintptr_t)(hb + 1); ann_hi = (uintptr_t)(hb + 9);
  pr("put", hb, 10);
  for (int i = 0; i < 8; i++) if (hb[i + 1] != n + i) return 0;
  return hb[1] + hb[8];
}
static void values(const int *p, int d) {
  for (int i = 0; i < 64; i++) if (p[i] != 64 * d + i) bad = 1;
}
/* deep's array at p, at depth d: first with UP = 0, in the order
   d = 7, 6, ..., 0, and then with UP = 1, in the order d = 0, ..., 7,
   the same array (at d > 0 after the child call returns, at the leaf
   d = 0 right after its first note). Each time the array holds 64 d + i; it is disjoint
   from the arrays of the activations still live above it, and at depth
   0 all eight still hold their values. The host records whether one
   array lies wholly below host_announce's buffer and whether one
   overlaps it. */
void host_note(int *p, int d, int u) {
  if (!p || (u != 0 && u != 1)) { bad = 1; return; }
  if (u) {
    if (down != 8 || up >= 8 || d != up || p != arr[7 - d]) { bad = 1; return; }
    up++;
    values(p, d);
    return;
  }
  if (down >= 8 || d != 7 - down) { bad = 1; return; }
  uintptr_t lo = (uintptr_t)p, hi = lo + 64 * sizeof(int);
  for (int k = 0; k < down; k++)
    if (lo < (uintptr_t)arr[k] + 64 * sizeof(int) && (uintptr_t)arr[k] < hi) bad = 1;
  arr[down++] = p;
  values(p, d);
  if (hi <= ann_lo) below = 1;
  if (lo < ann_hi && ann_lo < hi) over = 1;
  if (d == 0)
    for (int k = 0; k < 8; k++) values(arr[k], 7 - k);
}
int main(int argc, char **argv) {
  if (argc != 2) return 2;
  int r;
  switch (argv[1][0]) {
  case 'a': {
    int a[6] = { -7, 1000, 2, 70000, 4, -7 };
    r = fill(a + 1, 4);
    printf("%d", r);
    pr("", a, 6);
    return 0; }
  case 'b': {
    int b[6] = { -7, 9, 9, 9, 9, -7 };
    put(b + 1, 4, 70000);
    pr("put", b, 6);
    r = scale(b + 1, 4);
    printf("%d", r);
    pr("", b, 6);
    return 0; }
  case 'c':
    r = outer(5);
    printf("%d %d %d\n", r, seen[0], seen[1]);
    return 0;
  case 'd':
    r = after(20);
    printf("%d %d %d %d %d %d\n", r, down, up, bad, below, over);
    return 0;
  }
  return 2;
}
EOF
if shared_ok "stack-buffer fixtures" "$shd/libstk.so" -fPIC -shared "$shd/stk.c"; then
  rm -f "$shd/stkhost"
  if gcc "$shd/stkhost.c" "$shd/libstk.so" -Wl,-rpath,"$shd" -o "$shd/stkhost" 2>"$shd/err"; then
    # stkrun FIXTURE WANT WHAT: the host's output for FIXTURE is the
    # lines of WANT, each ended by a line break, and it exits 0.
    stkrun() {
      local rc
      rm -f "$shd/stk-$1.out" "$shd/stk-$1.want"
      timeout --kill-after=10 60 "$shd/stkhost" "$1" > "$shd/stk-$1.out" 2>&1; rc=$?
      printf '%s\n' "$2" > "$shd/stk-$1.want"
      if [ "$rc" = 0 ] && cmp -s "$shd/stk-$1.out" "$shd/stk-$1.want"; then pass "shared: stack buffers ($1): $3"
      else fail "shared: stack buffers ($1): exit $rc, got '$(cat "$shd/stk-$1.out")', not '$2'"; fi
    }
    # fill returns 1000+2+70000+4 and leaves p[i] = 2 p[i] + i, the
    # sentinels untouched.
    stkrun a "71006 -7 2000 5 140002 11 -7" "a caller's buffer passed to an export: the export reads the caller's bytes, and the caller sees its writes"
    # put writes 70000..70003; scale returns their sum and triples them.
    stkrun b $'put -7 70000 70001 70002 70003 -7\n280006 -7 210000 210003 210006 210009 -7' "one caller buffer passed to two exports in turn: the second sees the first's writes"
    # host_cb sees loc = {5, 6} and makes loc[0] 70005; inner returns
    # 400+5+6 and writes 70005..70007; host_cb returns 411 + 5; resumed,
    # outer passes loc and its kept k = 35 back to the host.
    stkrun c $'inner 411 -7 70005 70006 70007 -7\nresumed 70005 6 35\n416 5 6' "a reentrant callback: the export's local reaches the host, whose local buffer reaches a second export; the first export's frame and the host's update survive"
    # put writes 20..27 and host_announce returns 20 + 27; deep(7) sums
    # 64 d + i over d = 0..7 and i = 0..63 (130816), less 47; the host
    # gets the 8 arrays in order on the way down and back up, disjoint
    # and each with its values, and one overlaps the buffer
    # host_announce passed and one lies below it.
    stkrun d $'put -7 20 21 22 23 24 25 26 27 -7\n130769 8 8 0 1 1' "a callback whose host function passes a local buffer and returns: the resumed export's deeper calls run over those addresses"
  else fail "shared: stack-buffer fixtures: link the host: $(head -3 "$shd/err")"; fi
fi
# Refusals: each names its cause and leaves no output.
gcc -fPIC -c -x c - -o "$shd/foreign.o" <<<'int z(void) { return 3; }'
printf 'extern int x;\n' > "$shd/decl.c"
"$cc" -fPIE -c "$shd/d1g.c" -o "$shd/d1pie.o"
"$cc" -fno-pie -c "$shd/d1g.c" -o "$shd/d1nopic.o"
rm -f "$shd/libunused.a"; ar rcs "$shd/libunused.a" "$shd/d1g.o"
shref() { # NAME EXPECTED ARGS...
  local name=$1 want=$2; shift 2
  rm -f "$shd/r.so"
  if ! scc "$@" -o "$shd/r.so" 2>"$shd/err" && has -F -- "$want" < "$shd/err" && [ ! -e "$shd/r.so" ] && [ ! -L "$shd/r.so" ]; then
    pass "shared: refused: $name"
  else fail "shared: $name: $(head -3 "$shd/err")"; fi
}
shref "a -fPIE unit" "was not compiled as PIC" -fPIE -shared "$shd/d1g.c"
shref "a -fno-pie unit" "was not compiled as PIC" -fno-pie -shared "$shd/d1g.c"
shref "a -fPIE object" "was not compiled as PIC" -shared "$shd/d1pie.o"
shref "a non-PIC object" "was not compiled as PIC" -shared "$shd/d1nopic.o"
shref "a foreign object" "link.shared.foreign: the shared object has input sections from '$shd/foreign.o'" -fPIC -shared "$shd/d1g.c" "$shd/foreign.o"
# One named crti.o, not the host gcc's: compared by real path, not name.
mkdir -p "$shd/fake" && gcc -fPIC -c -x c - -o "$shd/fake/crti.o" <<<'int fake_crti(void) { return 4; }'
shref "an object named crti.o that is not GCC's" "input sections from '$shd/fake/crti.o'" -shared "$shd/d1g.o" "$shd/fake/crti.o"
shref "an archive of which the link takes no member" "included none of the lean-cc units" -shared "$shd/libunused.a"
shref "units of declarations alone" "no code or data" -fPIC -shared "$shd/decl.c"
shref "-z lazy" "'-z lazy' is not supported: a checked shared object binds eagerly (-z now)" -fPIC -shared -Wl,-z,lazy "$shd/d1g.c"
shref "-z lazy then -z now" "binds eagerly (-z now)" -fPIC -shared -Wl,-z,lazy,-z,now "$shd/d1g.c"
shref "-z norelro" "must lie in its PT_GNU_RELRO range" -fPIC -shared -Wl,-z,norelro "$shd/d1g.c"
shref "-Bsymbolic" "binds the library's data references locally" -fPIC -shared -Wl,-Bsymbolic "$shd/d1g.c"
shref "-Bno-symbolic" "'-Bno-symbolic' is not supported: it changes the binding" -fPIC -shared -Wl,-Bno-symbolic "$shd/d1g.c"
printf '{ g; };\n' > "$shd/dl.txt"
shref "--dynamic-list" "'--dynamic-list' is not supported: it changes the binding" -fPIC -shared -Wl,--dynamic-list="$shd/dl.txt" "$shd/d1g.c"
shref "-nostdlib" "a freestanding link (-nostdlib)" -fPIC -shared -nostdlib "$shd/d1g.c"
shref "-s" "keeps its symbol table" -fPIC -shared -s "$shd/d1g.c"
shref "-static" "a static link is outside the checked shared profile" -fPIC -shared -static "$shd/d1g.c"
shref "-pie" "select an executable's kind" -fPIC -shared -pie "$shd/d1g.c"
shref "-no-pie" "select an executable's kind" -fPIC -shared -no-pie "$shd/d1g.c"
shref "-r" "a partial link (-r)" -shared -r "$shd/d1g.o"
shref "-Wl,-r" "a partial link (-r)" -shared -Wl,-r "$shd/d1g.o"
shref "-Xlinker --relocatable" "a partial link (-r)" -shared -Xlinker --relocatable "$shd/d1g.o"
shref "a foreign link alone" "no lean-cc unit record" -shared "$shd/foreign.o"
shref "the linker's -shared" "is linked by the driver's -shared" -fPIC -Wl,-shared "$shd/d1g.c"
# The address of a function with external linkage (CODE-MODELS section 10,
# Driver.FnAddr): refused in a PIC compile, each implicit form of it
# separately (an initialiser '= f', an assignment, a static initialiser
# naming it, a function only declared in the unit, defined in another,
# and since fn-ptr F3b-i '&f', 'return f;' and an argument 'apply(f)');
# a direct call, a static function's address (also '&f'), and an
# unevaluated one (sizeof &inc), are not.
printf 'int inc(int x) { return x + 1; }\nint main(void) { int (*f)(int) = inc; return f(0) - 1; }\n' > "$shd/fa-init.c"
printf 'int inc(int x) { return x + 1; }\nint (*g)(int);\nint main(void) { g = inc; return g(0) - 1; }\n' > "$shd/fa-assign.c"
printf 'int inc(int x) { return x + 1; }\nint (*const tab[1])(int) = {inc};\nint main(void) { return tab[0](0) - 1; }\n' > "$shd/fa-static.c"
printf 'int inc(int x);\nint main(void) { int (*f)(int) = inc; return f(0) - 1; }\n' > "$shd/fa-cross.c"
printf 'int inc(int x) { return x + 1; }\nint main(void) { return inc(0) - 1; }\n' > "$shd/fa-call.c"
printf 'static int inc(int x) { return x + 1; }\nint main(void) { int (*f)(int) = inc; return f(0) - 1; }\n' > "$shd/fa-local.c"
printf 'int inc(int x) { return x + 1; }\nint main(void) { int (*f)(int) = &inc; return f(0) - 1; }\n' > "$shd/fa-amp.c"
printf 'int inc(int x) { return x + 1; }\nint (*get(void))(int) { return inc; }\nint main(void) { return get()(0) - 1; }\n' > "$shd/fa-ret.c"
printf 'int inc(int x) { return x + 1; }\nstatic int apply(int (*f)(int), int x) { return f(x); }\nint main(void) { return apply(inc, 0) - 1; }\n' > "$shd/fa-arg.c"
printf 'static int inc(int x) { return x + 1; }\nstatic int apply(int (*f)(int), int x) { return f(x); }\nint main(void) { return apply(&inc, 0) - 1; }\n' > "$shd/fa-local-amp.c"
printf 'int inc(int x) { return x + 1; }\nstatic int apply(int (*f)(int), int x) { return f(x); }\nint main(void) { return apply(&inc, 0) - 1; }\n' > "$shd/fa-apply.c"
# The operand of sizeof is not evaluated (C17 6.5.3.4p2): no address is
# taken, so a PIC compile admits it (its size checked at translation).
printf 'int inc(int x) { return x + 1; }\n_Static_assert(sizeof &inc == 8, "a pointer");\nint main(void) { return (int)sizeof &inc - 8; }\n' > "$shd/fa-sizeof.c"
for t in init:2 assign:3 static:2 cross:2 amp:2 ret:2 arg:3; do
  n=${t%%:*}; l=${t#*:}; rm -f "$shd/fa.o"
  if rej1 scc -fPIC -c "$shd/fa-$n.c" -o "$shd/fa.o" 2>"$shd/err" && [ ! -e "$shd/fa.o" ] \
     && has -F -- "$shd/fa-$n.c:$l:" < "$shd/err" && has -F -- "the address of 'inc', a function with external linkage, taken in a PIC compile" < "$shd/err" \
     && has -F -- "[driver.fn-addr-pic]" < "$shd/err" \
     && has -F -- "or, if a unit of the executable defines it, compile as a PIE" < "$shd/err" && has -F -- "(#859)" < "$shd/err"; then
    pass "shared: -fPIC -c refuses the address of an external function: fa-$n.c"
  else fail "shared: -fPIC -c of fa-$n.c: $(head -3 "$shd/err")"; fi
done
# The standalone assembly path (CUnit.compileC) and -fsyntax-only apply
# the same refusal, to each form.
for t in init:2 assign:3 static:2 cross:2 amp:2 ret:2 arg:3; do
  n=${t%%:*}; l=${t#*:}; rm -f "$shd/fa.s"
  if rej1 "$cc" --emit-c-unit="$shd/fa-$n.c" -fPIC -o "$shd/fa.s" 2>"$shd/err" && [ ! -e "$shd/fa.s" ] \
     && has -F -- "$shd/fa-$n.c:$l:" < "$shd/err" && has -F -- "[driver.fn-addr-pic]" < "$shd/err" \
     && rej1 "$cc" -fsyntax-only -fPIC "$shd/fa-$n.c" 2>"$shd/err" \
     && has -F -- "$shd/fa-$n.c:$l:" < "$shd/err" && has -F -- "[driver.fn-addr-pic]" < "$shd/err"; then
    pass "shared: --emit-c-unit -fPIC and -fsyntax-only -fPIC refuse the address of an external function: fa-$n.c"
  else fail "shared: --emit-c-unit or -fsyntax-only -fPIC of fa-$n.c: $(head -3 "$shd/err")"; fi
done
for t in init:2 assign:3 static:2 cross:2 amp:2 ret:2 arg:3; do
  n=${t%%:*}; l=${t#*:}; rm -f "$shd/r.so"
  if rej1 scc -fpic -shared "$shd/fa-$n.c" -o "$shd/r.so" 2>"$shd/err" && [ ! -e "$shd/r.so" ] && [ ! -L "$shd/r.so" ] \
     && has -F -- "$shd/fa-$n.c:$l:" < "$shd/err" && has -F -- "[driver.fn-addr-pic]" < "$shd/err"; then
    pass "shared: refused: the address of an external function in a -shared compile: fa-$n.c"
  else fail "shared: -fpic -shared of fa-$n.c: $(head -3 "$shd/err")"; fi
done
for n in call local local-amp sizeof; do
  rm -f "$shd/fa.o"
  if scc -fPIC -c "$shd/fa-$n.c" -o "$shd/fa.o" 2>"$shd/err" && [ -e "$shd/fa.o" ]; then
    pass "shared: -fPIC -c accepts fa-$n.c (a direct call; a static function's address, by decay and by '&'; sizeof &inc)"
  else fail "shared: -fPIC -c of fa-$n.c: $(head -3 "$shd/err")"; fi
done
# An external function's address only in a static initialiser's folded
# condition (#862): since fn-ptr F3b-i the slice admits the retained
# '&ext', and the driver's scan sees only 'impl' in the flattened data,
# so -fPIC -c accepts it, and the object has no relocation naming 'ext'
# (its symbol table may list 'ext' undefined, which no relocation uses).
printf 'typedef int (*F)(int);\nint ext(int);\nstatic int impl(int x) { return x + 1; }\nstatic F p = &ext ? impl : 0;\nint get(int x) { return p(x); }\n' > "$shd/fa-condext.c"
rm -f "$shd/fa.o"
if scc -fPIC -c "$shd/fa-condext.c" -o "$shd/fa.o" 2>"$shd/err" && [ -e "$shd/fa.o" ] \
   && LC_ALL=C readelf -sW "$shd/fa.o" > "$shd/fa.sym" && has -w impl < "$shd/fa.sym" \
   && LC_ALL=C readelf -rW "$shd/fa.o" > "$shd/fa.rel" && ! has -w ext < "$shd/fa.rel"; then
  pass "shared: -fPIC -c accepts '&ext ? impl : 0' in a static initialiser, with no relocation naming ext in the object (#862)"
else fail "shared: -fPIC -c of fa-condext.c: $(head -3 "$shd/err" "$shd/fa.rel" 2>/dev/null)"; fi
# A PIE build takes an external function's address (#187): explicitly
# (-fPIE -pie), and by default under a host gcc defaulting to PIE (the
# fake gcc of the code-model tests above); each link is a checked PIE.
for t in explicit:-fPIE:-pie default:: ; do
  n=${t%%:*}; r=${t#*:}; c1=${r%%:*}; c2=${r#*:}; rm -f "$shd/fa-pie" "$shd/time.jsonl"
  if fp -pie scc $c1 $c2 -fvcc-require-image-check "$shd/fa-init.c" -o "$shd/fa-pie" --time-report="$shd/time.jsonl" 2>"$shd/err" \
     && LC_ALL=C readelf -h "$shd/fa-pie" 2>&1 | has "Type: *DYN" \
     && python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); assert any(p["pass"] == "check-image" for p in r["passes"])' "$shd/time.jsonl" 2>/dev/null \
     && "$shd/fa-pie"; then
    pass "shared: a $n PIE build takes the address of an external function, checked, linked and run"
  else fail "shared: $n PIE build of fa-init.c: $(head -3 "$shd/err")"; fi
done
# The default PIE compile: fa-cross.c only declares inc, whose address
# the link resolves to fa-def.c's definition (fn-ptr F3a's eighth review).
printf 'int inc(int x) { return x + 1; }\n' > "$shd/fa-def.c"
rm -f "$shd/fa-pie2"
if fp -pie scc -fvcc-require-image-check "$shd/fa-cross.c" "$shd/fa-def.c" -o "$shd/fa-pie2" 2>"$shd/err" \
   && LC_ALL=C readelf -h "$shd/fa-pie2" 2>&1 | has "Type: *DYN" && "$shd/fa-pie2"; then
  pass "shared: a default PIE build takes the address of a function another unit defines (fa-cross.c, fa-def.c), checked, linked and run"
else fail "shared: default PIE build of fa-cross.c with fa-def.c: $(head -3 "$shd/err")"; fi
# The reconstruction of --check-image --c-unit (CUnit.compileCSrc) applies
# the PIC refusal too: the same source, given as a -fPIC unit.
if [ -x "$shd/fa-pie" ] && rej1 scc --check-image="$shd/fa-pie" --c-unit="$shd/fa-init.c" -fPIC 2>"$shd/err" \
   && has -F -- "[driver.fn-addr-pic]" < "$shd/err"; then
  pass "shared: --check-image --c-unit -fPIC refuses the address of an external function"
else fail "shared: --check-image --c-unit -fPIC of fa-init.c: $(head -3 "$shd/err")"; fi
# The address of a shared library's function (CODE-MODELS section 2): in
# a function body, ld refuses its PC-relative reference in a PIE; as an
# address word in our data, what the link makes of the function decides:
# given no address in the image (the word alone), the model's link has no
# definition of it; given a PLT entry by a direct call, the loader writes
# our word, a dynamic relocation the check refuses. A non-PIE build is
# refused by the driver (Driver.FnAddr, fn-addr-nopie): our reference
# would resolve to a PLT entry, which is the function's address only if
# the link makes it canonical, so the library's own GOT can give it
# another (fn-ptr F3a's sixth review, fa-grab below). The refusal is the
# link's, whatever code model the unit was compiled with (for the same
# elaborated unit a -fno-pie compile's code is a -fPIE one's): a checked link, and the driver's own
# -z lazy link, refuse a unit linked -no-pie for the address of a
# function no lean-cc unit of the link defines.
printf 'int putchar(int);\nint main(void) { int (*p)(int) = putchar; return p(88) != 88; }\n' > "$shd/fa-dso.c"
printf 'int putchar(int);\nstatic int (*p)(int) = putchar;\nint main(void) { return p(88) != 88; }\n' > "$shd/fa-dso-data.c"
printf 'int putchar(int);\nstatic int (*p)(int) = putchar;\nint main(void) { putchar(89); return p(88) != 88; }\n' > "$shd/fa-dso-mixed.c"
printf 'int putchar(int);\nstatic int (*p)(int) = putchar;\nint main(void) { int (*q)(int) = putchar; return p == q && p(88) == 88 ? 0 : 1; }\n' > "$shd/fa-dso-canon.c"
rm -f "$shd/fa-dso"
if rej1 scc -fPIE -pie "$shd/fa-dso.c" -o "$shd/fa-dso" 2>"$shd/err" && [ ! -e "$shd/fa-dso" ] \
   && has -F -- "relocation R_X86_64_PC32 against symbol \`putchar" < "$shd/err" && has -F -- "can not be used when making a PIE object" < "$shd/err"; then
  pass "shared: ld refuses a PIE taking a shared library's function's address in a body"
else fail "shared: -pie fa-dso.c: $(head -3 "$shd/err")"; fi
for t in "data:declared foreign function putchar is not a function defined outside our units" \
         "mixed:the dynamic loader writes"; do
  n=${t%%:*}; want=${t#*:}
  rm -f "$shd/fa-dso"
  if rej1 scc -fPIE -pie "$shd/fa-dso-$n.c" -o "$shd/fa-dso" 2>"$shd/err" && [ ! -e "$shd/fa-dso" ] \
     && has -F -- "the linked image does not match the compiled program" < "$shd/err" && has -F -- "$want" < "$shd/err" \
     && { [ "$n" != data ] || has -F -- 'LinkError.undefinedRef 0 "putchar"' < "$shd/err"; }; then
    pass "shared: the check refuses a shared library's function's address in our data (-fPIE -pie): fa-dso-$n.c"
  else fail "shared: -fPIE -pie fa-dso-$n.c: $(head -3 "$shd/err")"; fi
done
# The provider of fn-ptr F3a's sixth review: a GCC library whose grab()
# stores the address of its own inc. A non-PIE consumer comparing it with
# its own address of inc got unequal pointers, checked; GCC's own
# -fno-pie -no-pie consumer gets equal ones (its absolute reference makes
# ld give inc a canonical PLT entry, a nonzero st_value in .dynsym).
printf 'typedef int (*F)(int);\nint inc(int x) { return x + 1; }\nvoid grab(void *out) { F p = inc; __builtin_memcpy(out, &p, sizeof p); }\n' > "$shd/grab.c"
# libgrab.so is also c17-151's referenced-import witness (fn-ptr F3a's
# tenth review): `F p = 0; grab(&p); return p(41) != inc(41);` in a
# checked PIE goes `wrong` in the model (the library's own body address
# has no block; inc's is at the PLT entry). Not run here: the GOT model,
# #859, gives the call its target and takes this as a regression.
printf 'typedef int (*F)(int);\nint inc(int);\nvoid grab(void *);\nint main(void) { F p = inc, q = 0; grab(&q); return q == p ? 0 : 1; }\n' > "$shd/fa-grab.c"
if gcc -fPIC -shared "$shd/grab.c" -o "$shd/libgrab.so" \
   && gcc -fno-pie -no-pie "$shd/fa-grab.c" -L"$shd" -lgrab -Wl,-rpath,"$shd" -o "$shd/fa-grab-gcc" && "$shd/fa-grab-gcc"; then
  pass "shared: fa-grab's control: GCC's non-PIE consumer gets equal addresses of the library's function"
else fail "shared: fa-grab's control (gcc -no-pie)"; fi
for t in fa-dso:2 fa-dso-data:2 fa-dso-mixed:2 fa-dso-canon:3 fa-grab:4; do
  n=${t%%:*}; l=${t#*:}
  for m in "-fno-pie -no-pie:no lean-cc C unit of the link defines with external linkage in the image (another compiler's object does not count" "-fPIE -no-pie:no lean-cc C unit of the link defines with external linkage in the image (another compiler's object does not count"; do
    fl=${m%%:*}; want=${m#*:}; rm -f "$shd/fa-dso"
    if rej1 scc $fl -fvcc-require-image-check "$shd/$n.c" -L"$shd" -lgrab -Wl,-rpath,"$shd" -o "$shd/fa-dso" 2>"$shd/err" && [ ! -e "$shd/fa-dso" ] \
       && has -F -- "$shd/$n.c:$l:" < "$shd/err" && has -F -- "$want" < "$shd/err" && has -F -- "[driver.fn-addr-nopie]" < "$shd/err"; then
      pass "shared: a non-PIE build ($fl) refuses a shared library's function's address: $n.c"
    else fail "shared: $fl $n.c: $(head -3 "$shd/err")"; fi
  done
done
# And passes it with '&f' as an argument (fn-ptr F3b-i, CODE-MODELS section 10).
rm -f "$shd/fa-apply-pie"
if fp -pie scc -fvcc-require-image-check "$shd/fa-apply.c" -o "$shd/fa-apply-pie" 2>"$shd/err" \
   && LC_ALL=C readelf -h "$shd/fa-apply-pie" 2>&1 | has "Type: *DYN" && "$shd/fa-apply-pie"; then
  pass "shared: a default-PIE build passes 'apply(&inc)' of an external function, checked, linked and run"
else fail "shared: default-PIE fa-apply.c: $(head -3 "$shd/err")"; fi
# --check-image refuses it too, of a -fPIE or -fno-pie unit gcc linked
# -no-pie (its records replayed, or the unit given); -fsyntax-only
# -fno-pie, which has no link, does not.
for c in -fPIE -fno-pie; do
  rm -f "$shd/fa-grab.o" "$shd/fa-grab"
  if scc $c -c "$shd/fa-grab.c" -o "$shd/fa-grab.o" 2>"$shd/err" \
     && gcc -no-pie -Wl,-z,now,--emit-relocs "$shd/fa-grab.o" -L"$shd" -lgrab -Wl,-rpath,"$shd" -o "$shd/fa-grab" \
     && rej1 scc --check-image="$shd/fa-grab" 2>"$shd/err" && has -F -- "[driver.fn-addr-nopie]" < "$shd/err" \
     && rej1 scc --check-image="$shd/fa-grab" --c-unit="$shd/fa-grab.c" $c 2>"$shd/err" && has -F -- "[driver.fn-addr-nopie]" < "$shd/err"; then
    pass "shared: --check-image of a -no-pie image of a $c unit refuses a shared library's function's address"
  else fail "shared: --check-image of $c fa-grab.c: $(head -3 "$shd/err")"; fi
done
if scc -fsyntax-only -fno-pie "$shd/fa-grab.c" 2>"$shd/err"; then
  pass "shared: -fsyntax-only -fno-pie accepts a declared function's address (the link decides)"
else fail "shared: -fsyntax-only -fno-pie fa-grab.c: $(head -3 "$shd/err")"; fi
# The driver's own -z lazy link, outside the check's scope, still refuses
# it, and leaves no output; an image with no dynamic segment (a static
# link) is not judged.
for c in -fno-pie -fPIE; do
  rm -f "$shd/fa-dso"
  if rej1 scc $c -no-pie -Wl,-z,lazy "$shd/fa-grab.c" -L"$shd" -lgrab -Wl,-rpath,"$shd" -o "$shd/fa-dso" 2>"$shd/err" && [ ! -e "$shd/fa-dso" ] \
     && has -F -- "$shd/fa-grab.c:4:" < "$shd/err" && has -F -- "[driver.fn-addr-nopie]" < "$shd/err"; then
    pass "shared: a -z lazy -no-pie link ($c) refuses a shared library's function's address"
  else fail "shared: -z lazy $c -no-pie fa-grab.c: $(head -3 "$shd/err")"; fi
done
# ... with no section headers (-z nosectionheader): no image (GNU ld 2.41
# cannot close one with the driver's --emit-relocs), and the guard reads
# its kind from its program headers in any case
# (CheckImage.mayBeDynamicNonPie); of a recorded object (its replay scanned);
# and with an archive member defining inc that the link does not take
# (libgrab.so already satisfied inc; -M, so no map says which members
# it took), refused in any case (libgrab.so binds inc; the case where
# only the member's definition could lift it is below).
printf 'int inc(int x) { return x + 1; }\nint other(void) { return 0; }\n' > "$shd/fa-fallback.c"
rm -f "$shd/fa-dso" "$shd/fa-grab-np.o" "$shd/fa-fallback.o" "$shd/libfallback.a"
if scc -fno-pie -c "$shd/fa-grab.c" -o "$shd/fa-grab-np.o" 2>"$shd/err" \
   && scc -fno-pie -c "$shd/fa-fallback.c" -o "$shd/fa-fallback.o" 2>"$shd/err" && ar rc "$shd/libfallback.a" "$shd/fa-fallback.o" \
   && ! scc -fno-pie -no-pie -Wl,-z,lazy -Wl,-z,nosectionheader "$shd/fa-grab.c" -L"$shd" -lgrab -Wl,-rpath,"$shd" -o "$shd/fa-dso" 2>"$shd/err" \
   && [ ! -e "$shd/fa-dso" ] \
   && rej1 scc -no-pie -Wl,-z,lazy "$shd/fa-grab-np.o" -L"$shd" -lgrab -Wl,-rpath,"$shd" -o "$shd/fa-dso" 2>"$shd/err" \
   && [ ! -e "$shd/fa-dso" ] && has -F -- "[driver.fn-addr-nopie]" < "$shd/err" \
   && rej1 scc -no-pie -Wl,-z,lazy -Wl,-M "$shd/fa-grab-np.o" -L"$shd" -lgrab "$shd/libfallback.a" -Wl,-rpath,"$shd" -o "$shd/fa-dso" > /dev/null 2>"$shd/err" \
   && [ ! -e "$shd/fa-dso" ] && has -F -- "[driver.fn-addr-nopie]" < "$shd/err"; then
  pass "shared: a -z lazy -no-pie link without section headers makes no image; one refuses it from a recorded object, and beside an archive member the link does not take"
else fail "shared: -z lazy nosectionheader, recorded object or untaken member: $(head -3 "$shd/err")"; fi
# ... and when a linker script drops the address-taking object's note (the
# object, named on the command line, is in the image all the same), and
# for a static address word (fa-dso-data.c); a dropped note of the object
# that defines inc does not hide its definition (fa-cross.c, fa-def.o).
printf 'SECTIONS { /DISCARD/ : { *fa-grab-np.o(.note.vcc.unit) } } INSERT AFTER .bss;\n' > "$shd/drop-grab.ld"
printf 'SECTIONS { /DISCARD/ : { *fa-def.o(.note.vcc.unit) } } INSERT AFTER .bss;\n' > "$shd/drop-def.ld"
rm -f "$shd/fa-dso" "$shd/fa-np" "$shd/fa-def.o"
if rej1 scc -no-pie -Wl,-z,lazy "$shd/fa-grab-np.o" "$shd/libgrab.so" -Wl,-rpath,"$shd" -Wl,-T,"$shd/drop-grab.ld" -o "$shd/fa-dso" 2>"$shd/err" \
   && [ ! -e "$shd/fa-dso" ] && has -F -- "[driver.fn-addr-nopie]" < "$shd/err" \
   && rej1 scc -fno-pie -no-pie -Wl,-z,lazy "$shd/fa-dso-data.c" -L"$shd" -lgrab -Wl,-rpath,"$shd" -o "$shd/fa-dso" 2>"$shd/err" \
   && [ ! -e "$shd/fa-dso" ] && has -F -- "$shd/fa-dso-data.c:2:" < "$shd/err" && has -F -- "[driver.fn-addr-nopie]" < "$shd/err" \
   && scc -fno-pie -c "$shd/fa-def.c" -o "$shd/fa-def.o" 2>"$shd/err" \
   && scc -fno-pie -no-pie -Wl,-z,lazy "$shd/fa-cross.c" "$shd/fa-def.o" -Wl,-T,"$shd/drop-def.ld" -o "$shd/fa-np" 2>"$shd/err" \
   && "$shd/fa-np"; then
  pass "shared: a -z lazy link refuses it with the taking object's note dropped, and for an address word; a dropped note does not hide a definition"
else fail "shared: -z lazy dropped notes or address word: $(head -3 "$shd/err")"; fi
# Not refused: a non-PIE build's address of a function its unit defines
# (fa-init.c), and of one another unit of the link defines, the taking
# unit compiled as a PIE or not (fa-cross.c with fa-def.c), checked, and
# in a -z lazy link, with the note that it is not checked.
printf 'int inc(int x) { return x + 1; }\n' > "$shd/fa-def.c"
rm -f "$shd/fa-np"
if scc -fno-pie -no-pie -fvcc-require-image-check "$shd/fa-init.c" -o "$shd/fa-np" 2>"$shd/err" && "$shd/fa-np" \
   && rm -f "$shd/fa-np" && scc -fPIE -c "$shd/fa-cross.c" -o "$shd/fa-cross.o" 2>"$shd/err" \
   && scc -fno-pie -no-pie -fvcc-require-image-check "$shd/fa-cross.o" "$shd/fa-def.c" -o "$shd/fa-np" 2>"$shd/err" && "$shd/fa-np"; then
  pass "shared: a non-PIE build takes the address of a function a unit of the link defines, checked"
else fail "shared: non-PIE fa-init.c or fa-cross.o with fa-def.c: $(head -3 "$shd/err")"; fi
# The address of a function the unit only declares without a prototype
# (`void ping();`, #1349's declaration) is refused at the intake
# (Slice.unprotoDeclAddr, slice.function), even linked -fPIE -no-pie with
# a lean-cc unit that defines it; the direct zero-argument call of the
# same declaration, linked so with `void ping(void)` and with `void
# ping()`, runs as gcc's program (-std=gnu17: under C23, gcc's default
# from GCC 15, `void ping();` would be a prototype).
printf 'int putchar(int);\nvoid ping();\nvoid (*fp)(void);\nint main(void) { fp = (void (*)(void))ping; fp(); return putchar(10) != 10; }\n' > "$shd/fa-unproto.c"
printf 'int putchar(int);\nvoid ping();\nint main(void) { ping(); ping(); return putchar(10) != 10; }\n' > "$shd/fa-unproto-call.c"
printf 'int putchar(int);\nvoid ping(void) { putchar(112); }\n' > "$shd/fa-unproto-def.c"
printf 'int putchar(int);\nvoid ping() { putchar(113); }\n' > "$shd/fa-unproto-knr.c"
rm -f "$shd/fa-up"
if rej1 scc -fPIE -no-pie "$shd/fa-unproto.c" "$shd/fa-unproto-def.c" -o "$shd/fa-up" 2>"$shd/err" && [ ! -e "$shd/fa-up" ] \
   && has -F -- "$shd/fa-unproto.c:4:" < "$shd/err" && has -F -- "[slice.function]" < "$shd/err"; then
  pass "shared: the address of a function declared without a prototype is refused at the intake (slice.function), -fPIE -no-pie"
else fail "shared: -fPIE -no-pie fa-unproto.c: $(head -3 "$shd/err")"; fi
for d in def knr; do
  rm -f "$shd/fa-up-gcc" "$shd/fa-up"
  if gcc -std=gnu17 -w "$shd/fa-unproto-call.c" "$shd/fa-unproto-$d.c" -o "$shd/fa-up-gcc" && "$shd/fa-up-gcc" > "$shd/fa-up-gcc.out" \
     && scc -fPIE -no-pie -fvcc-require-image-check "$shd/fa-unproto-call.c" "$shd/fa-unproto-$d.c" -o "$shd/fa-up" 2>"$shd/err" \
     && "$shd/fa-up" > "$shd/fa-up.out" && cmp -s "$shd/fa-up-gcc.out" "$shd/fa-up.out"; then
    pass "shared: the direct zero-argument call of a function declared without a prototype, defined by fa-unproto-$d.c, runs as gcc's"
  else fail "shared: fa-unproto-call.c with fa-unproto-$d.c: $(head -3 "$shd/err")"; fi
done
rm -f "$shd/fa-np" "$shd/fa-cross.o"
if scc -fno-pie -c "$shd/fa-cross.c" -o "$shd/fa-cross.o" 2>"$shd/err" \
   && scc -fno-pie -no-pie -fvcc-require-image-check "$shd/fa-cross.o" "$shd/fa-def.c" -o "$shd/fa-np" 2>"$shd/err" && "$shd/fa-np" \
   && rm -f "$shd/fa-np" && scc -fno-pie -no-pie -fvcc-require-image-check "$shd/fa-cross.c" "$shd/fa-def.c" -o "$shd/fa-np" 2>"$shd/err" && "$shd/fa-np" \
   && rm -f "$shd/fa-np" && scc -fno-pie -no-pie -Wl,-z,lazy "$shd/fa-cross.c" "$shd/fa-def.c" -o "$shd/fa-np" 2>"$shd/err" \
   && has -F -- "the linked-image check was not run" < "$shd/err" && "$shd/fa-np"; then
  pass "shared: a -fno-pie unit takes the address of a function another unit of the link defines, checked, and in a -z lazy link"
else fail "shared: -fno-pie fa-cross.c with fa-def.c: $(head -3 "$shd/err")"; fi
# ... and from recorded objects alone (both replayed): the definition a
# replayed unit gives counts.
rm -f "$shd/fa-np" "$shd/fa-def.o"
if scc -fno-pie -c "$shd/fa-def.c" -o "$shd/fa-def.o" 2>"$shd/err" \
   && scc -no-pie -Wl,-z,lazy "$shd/fa-cross.o" "$shd/fa-def.o" -o "$shd/fa-np" 2>"$shd/err" \
   && has -F -- "the linked-image check was not run" < "$shd/err" && "$shd/fa-np"; then
  pass "shared: a -z lazy link of recorded -fno-pie objects takes the address of a function a replayed unit defines"
else fail "shared: -z lazy fa-cross.o with fa-def.o: $(head -3 "$shd/err")"; fi
# The notes the scripts above drop are absent from an image the same
# script makes (controls, with a stub grab and fa-def.o defining inc),
# so the refusals and the acceptance above are of dropped notes.
hasnote() { objcopy -O binary -j .note.vcc.unit --set-section-flags .note.vcc.unit=alloc "$1" "$shd/notes.bin" 2>/dev/null && grep -qaF "$2" "$shd/notes.bin"; }
printf 'void grab(void *p) { (void)p; }\n' > "$shd/gstub.c"
rm -f "$shd/fa-np" "$shd/fa-np2" "$shd/gstub.o"
if gcc -c "$shd/gstub.c" -o "$shd/gstub.o" \
   && scc -no-pie -Wl,-z,lazy "$shd/fa-grab-np.o" "$shd/fa-def.o" "$shd/gstub.o" -Wl,-T,"$shd/drop-grab.ld" -o "$shd/fa-np" 2>"$shd/err" \
   && hasnote "$shd/fa-np" fa_def_ && ! hasnote "$shd/fa-np" fa_grab_ \
   && scc -no-pie -Wl,-z,lazy "$shd/fa-cross.o" "$shd/fa-def.o" -Wl,-T,"$shd/drop-def.ld" -o "$shd/fa-np2" 2>"$shd/err" \
   && "$shd/fa-np2" && hasnote "$shd/fa-np2" fa_cross_ && ! hasnote "$shd/fa-np2" fa_def_; then
  pass "shared: the -z lazy links' scripts drop the notes they name (controls)"
else fail "shared: -z lazy note-dropping controls: $(head -3 "$shd/err")"; fi
# A definition the image does not bind in the executable does not count
# (CheckImage.dynBound): a partial link (ld -r --gc-sections) that drops
# fa-def.o's code but keeps its note, and a --wrap=inc that sends the
# reference to a shared library's __wrap_inc, are refused; so is an
# address site in an archive member whose note a script drops, by the
# link's map and without one (-M); a definition credited only by an
# archive member's note counts.
printf 'int root(void) { return 0; }\n' > "$shd/fa-root.c"
printf 'typedef int (*F)(int);\nint __wrap_inc(int x) { return x + 1; }\nvoid grab(void *out) { F p = __wrap_inc; __builtin_memcpy(out, &p, sizeof p); }\n' > "$shd/wgrab.c"
printf 'SECTIONS { /DISCARD/ : { *libgrabber.a:fa-grab-np.o(.note.vcc.unit) } } INSERT AFTER .bss;\n' > "$shd/drop-mem.ld"
rm -f "$shd/fa-dso" "$shd/fa-np" "$shd/fa-root.o" "$shd/fa-part.o" "$shd/libwgrab.so" "$shd/libgrabber.a" "$shd/libinc.a"
if scc -fno-pie -c "$shd/fa-root.c" -o "$shd/fa-root.o" 2>"$shd/err" \
   && ld -r --gc-sections -u root "$shd/fa-root.o" "$shd/fa-def.o" -o "$shd/fa-part.o" && ! nm "$shd/fa-part.o" | has -w inc \
   && hasnote "$shd/fa-part.o" fa_def_ \
   && rej1 scc -no-pie -Wl,-z,lazy "$shd/fa-grab-np.o" "$shd/fa-part.o" -L"$shd" -lgrab -Wl,-rpath,"$shd" -o "$shd/fa-dso" 2>"$shd/err" \
   && [ ! -e "$shd/fa-dso" ] && has -F -- "$shd/fa-grab.c:4:" < "$shd/err" && has -F -- "[driver.fn-addr-nopie]" < "$shd/err" \
   && gcc -fPIC -shared "$shd/wgrab.c" -o "$shd/libwgrab.so" \
   && rej1 scc -no-pie -Wl,-z,lazy "$shd/fa-grab-np.o" "$shd/fa-def.o" -L"$shd" -lwgrab -Wl,--wrap=inc -Wl,-rpath,"$shd" -o "$shd/fa-dso" 2>"$shd/err" \
   && [ ! -e "$shd/fa-dso" ] && has -F -- "[driver.fn-addr-nopie]" < "$shd/err" \
   && ar rc "$shd/libgrabber.a" "$shd/fa-grab-np.o" \
   && rej1 scc -no-pie -Wl,-z,lazy "$shd/libgrabber.a" "$shd/libgrab.so" -Wl,-rpath,"$shd" -Wl,-T,"$shd/drop-mem.ld" -o "$shd/fa-dso" 2>"$shd/err" \
   && [ ! -e "$shd/fa-dso" ] && has -F -- "[driver.fn-addr-nopie]" < "$shd/err" \
   && rej1 scc -no-pie -Wl,-z,lazy -Wl,-M "$shd/libgrabber.a" "$shd/libgrab.so" -Wl,-rpath,"$shd" -Wl,-T,"$shd/drop-mem.ld" -o "$shd/fa-dso" > /dev/null 2>"$shd/err" \
   && [ ! -e "$shd/fa-dso" ] && has -F -- "[driver.fn-addr-nopie]" < "$shd/err" \
   && scc -no-pie -Wl,-z,lazy "$shd/libgrabber.a" "$shd/fa-def.o" "$shd/gstub.o" -Wl,-T,"$shd/drop-mem.ld" -o "$shd/fa-np" 2>"$shd/err" \
   && ! hasnote "$shd/fa-np" fa_grab_ \
   && rm -f "$shd/fa-np" && ar rc "$shd/libinc.a" "$shd/fa-def.o" \
   && scc -no-pie -Wl,-z,lazy "$shd/fa-cross.o" "$shd/libinc.a" -o "$shd/fa-np" 2>"$shd/err" && "$shd/fa-np"; then
  pass "shared: a -z lazy link refuses a definition the image does not bind (code dropped by a partial link, --wrap), and an archive member's address site with its note dropped; an archive member's note credits its definition"
else fail "shared: -z lazy partial link, --wrap, archive members: $(head -3 "$shd/err")"; fi
# Definitions count only from units known to be in the image: with inc
# defined by another compiler's object (so the image binds it), an
# untaken archive member's definition does not lift the refusal, by the
# map and with -M. A recorded unit whose replay fails (a stale fa-def.o)
# is named in the refusal, its definitions uncounted. Not judged: a
# -z lazy PIE (ET_DYN), here with a shared library's function's address
# in its data.
printf 'int inc(int x) { return x + 1; }\n' > "$shd/gdef.c"
printf 'typedef int (*F)(int);\nint putchar(int);\nstatic F p = putchar;\nint main(void) { return p(88) != 88; }\n' > "$shd/fa-pie-data.c"
mkdir -p "$shd/stale"
printf 'int inc(int x) { return x + 1; }\n' > "$shd/stale/fa-def.c"
rm -f "$shd/fa-dso" "$shd/fa-np" "$shd/gdef.o" "$shd/stale/fa-def.o"
if gcc -fno-pie -c "$shd/gdef.c" -o "$shd/gdef.o" \
   && rej1 scc -no-pie -Wl,-z,lazy "$shd/fa-grab-np.o" "$shd/gdef.o" "$shd/gstub.o" "$shd/libfallback.a" -o "$shd/fa-dso" 2>"$shd/err" \
   && [ ! -e "$shd/fa-dso" ] && has -F -- "[driver.fn-addr-nopie]" < "$shd/err" \
   && rej1 scc -no-pie -Wl,-z,lazy -Wl,-M "$shd/fa-grab-np.o" "$shd/gdef.o" "$shd/gstub.o" "$shd/libfallback.a" -o "$shd/fa-dso" > /dev/null 2>"$shd/err" \
   && [ ! -e "$shd/fa-dso" ] && has -F -- "[driver.fn-addr-nopie]" < "$shd/err" \
   && scc -fPIE -c "$shd/stale/fa-def.c" -o "$shd/stale/fa-def.o" 2>"$shd/err" \
   && printf 'int inc(int x) { return x + 2; }\n' > "$shd/stale/fa-def.c" \
   && rej1 scc -no-pie -Wl,-z,lazy "$shd/fa-cross.o" "$shd/stale/fa-def.o" -o "$shd/fa-dso" 2>"$shd/err" \
   && [ ! -e "$shd/fa-dso" ] && has -F -- "rebuild what the driver could not replay ($shd/stale/fa-def.c:" < "$shd/err" \
   && has -F -- "[driver.fn-addr-nopie]" < "$shd/err" \
   && scc -fPIE -pie -Wl,-z,lazy "$shd/fa-pie-data.c" -o "$shd/fa-np" 2>"$shd/err" \
   && ! has -F -- "[driver.fn-addr-nopie]" < "$shd/err" && has -F -- "the linked-image check was not run" < "$shd/err" \
   && "$shd/fa-np" > /dev/null; then
  pass "shared: a -z lazy link counts only definitions known to be in the image, names a failed replay in its refusal, and does not judge a PIE"
else fail "shared: -z lazy foreign definition with untaken member, stale object, or PIE: $(head -3 "$shd/err")"; fi
# A refusal after a -z lazy link removes its output, so --force-exe-suffix,
# whose second copy (OUT.exe) would outlive it, is refused before the link.
rm -f "$shd/fa-fx" "$shd/fa-fx.exe"
if rej1 scc -fno-pie -no-pie -Wl,-z,lazy -Wl,--force-exe-suffix "$shd/fa-cross.c" "$shd/fa-def.c" -o "$shd/fa-fx" 2>"$shd/err" \
   && [ ! -e "$shd/fa-fx" ] && [ ! -e "$shd/fa-fx.exe" ] && has -F -- "'--force-exe-suffix'" < "$shd/err"; then
  pass "shared: a -z lazy link refuses --force-exe-suffix before it runs"
else fail "shared: -z lazy --force-exe-suffix: $(head -3 "$shd/err")"; fi
# A static address word naming another unit's function (fa-cross-data.c,
# fa-def.c), checked and in a -z lazy link.
printf 'typedef int (*F)(int);\nint inc(int);\nstatic F p = inc;\nint main(void) { return p(0) - 1; }\n' > "$shd/fa-cross-data.c"
rm -f "$shd/fa-np"
if scc -fno-pie -no-pie -fvcc-require-image-check "$shd/fa-cross-data.c" "$shd/fa-def.c" -o "$shd/fa-np" 2>"$shd/err" && "$shd/fa-np" \
   && rm -f "$shd/fa-np" && scc -fno-pie -no-pie -Wl,-z,lazy "$shd/fa-cross-data.c" "$shd/fa-def.c" -o "$shd/fa-np" 2>"$shd/err" \
   && has -F -- "the linked-image check was not run" < "$shd/err" && "$shd/fa-np"; then
  pass "shared: a static address word of a function another unit defines, checked, and in a -z lazy link"
else fail "shared: fa-cross-data.c with fa-def.c: $(head -3 "$shd/err")"; fi
# No compile refuses it at the compile's other entry points (CUnit.compileC
# and CUnit.compileCSrc): --emit-c-unit -fno-pie of fa-cross.c gives the
# -fPIE compile's assembly, and the reconstruction of --check-image
# --c-unit -fno-pie of a PIE image accepts it.
rm -f "$shd/fa.s" "$shd/fa-pie.s" "$shd/fa-xpie"
if scc --emit-c-unit="$shd/fa-cross.c" -fno-pie -o "$shd/fa.s" 2>"$shd/err" \
   && scc --emit-c-unit="$shd/fa-cross.c" -fPIE -o "$shd/fa-pie.s" 2>"$shd/err" && cmp -s "$shd/fa.s" "$shd/fa-pie.s" \
   && scc -fPIE -pie "$shd/fa-cross.c" "$shd/fa-def.c" -o "$shd/fa-xpie" 2>"$shd/err" && "$shd/fa-xpie" \
   && scc --check-image="$shd/fa-xpie" --c-unit="$shd/fa-cross.c" --c-unit="$shd/fa-def.c" -fno-pie 2>"$shd/err"; then
  pass "shared: --emit-c-unit -fno-pie (the -fPIE assembly) and --check-image --c-unit -fno-pie accept a declared function's address"
else fail "shared: --emit-c-unit or --check-image --c-unit -fno-pie of fa-cross.c: $(head -3 "$shd/err")"; fi
# A static function of the same name in another unit is another function
# (C17 6.2.2p2, p3): it does not lift the link's refusal (fn-ptr F3a's
# seventh review).
printf 'static int inc(int x) { return x; }\nint helper(int x) { return inc(x); }\n' > "$shd/fa-static-inc.c"
rm -f "$shd/fa-dso"
if rej1 scc -fPIE -no-pie -fvcc-require-image-check "$shd/fa-grab.c" "$shd/fa-static-inc.c" -L"$shd" -lgrab -Wl,-rpath,"$shd" -o "$shd/fa-dso" 2>"$shd/err" \
   && [ ! -e "$shd/fa-dso" ] && has -F -- "$shd/fa-grab.c:4:" < "$shd/err" && has -F -- "[driver.fn-addr-nopie]" < "$shd/err"; then
  pass "shared: a -no-pie link refuses a shared library's function's address beside another unit's static function of its name"
else fail "shared: -fPIE -no-pie fa-grab.c with fa-static-inc.c: $(head -3 "$shd/err")"; fi
# A dynamically linked non-PIE link with both a function-address unit
# and a unit with a common (#1202): the driver reads the staged image
# once for the commons evidence and the non-PIE check together
# (Driver/Main.lean). With a shared library's function's address it is
# refused with fn-addr-nopie; with another unit's function's address it
# passes the check and runs.
printf 'int cx __attribute__((common));\nint getcx(void) { return cx; }\n' > "$shd/fa-common.c"
rm -f "$shd/fa-dso" "$shd/fa-np"
if scc -fPIE -c "$shd/fa-common.c" -o "$shd/fa-common.o" 2>"$shd/err" && nm "$shd/fa-common.o" | has -E '^ *[0-9a-f]+ C cx$' \
   && rej1 scc -fPIE -no-pie -fvcc-require-image-check "$shd/fa-grab.c" "$shd/fa-common.o" -L"$shd" -lgrab -Wl,-rpath,"$shd" -o "$shd/fa-dso" 2>"$shd/err" \
   && [ ! -e "$shd/fa-dso" ] && has -F -- "$shd/fa-grab.c:4:" < "$shd/err" && has -F -- "[driver.fn-addr-nopie]" < "$shd/err" \
   && has -F -- "taken by a unit linked into a non-PIE executable" < "$shd/err" \
   && scc -fPIE -c "$shd/fa-cross.c" -o "$shd/fa-cross.o" 2>"$shd/err" \
   && scc -fno-pie -no-pie -fvcc-require-image-check "$shd/fa-cross.o" "$shd/fa-def.c" "$shd/fa-common.o" -o "$shd/fa-np" 2>"$shd/err" \
   && [ ! -s "$shd/err" ] && LC_ALL=C readelf -h "$shd/fa-np" 2>&1 | has "Type: *EXEC" \
   && LC_ALL=C readelf -lW "$shd/fa-np" 2>&1 | has "INTERP" && "$shd/fa-np"; then
  pass "shared: a non-PIE link with a common and a function-address unit: refused with fn-addr-nopie for a library's function, checked and run for a unit's"
else fail "shared: non-PIE links of fa-grab.c or fa-cross.o with fa-common.c: $(head -3 "$shd/err")"; fi
# A unit the link discards whole (--gc-sections) is no part of the checked
# program: its address of a shared library's function is not refused.
printf 'int main(void) { return 0; }\n' > "$shd/fa-gc-main.c"
printf 'int putchar(int);\nint dead(void) { int (*p)(int) = putchar; return p(88); }\n' > "$shd/fa-gc-dead.c"
rm -f "$shd/fa-dso"
if scc -fPIE -no-pie -fvcc-require-image-check -ffunction-sections -fdata-sections -Wl,--gc-sections \
     "$shd/fa-gc-main.c" "$shd/fa-gc-dead.c" -o "$shd/fa-dso" > "$shd/out" 2>"$shd/err" \
   && has -F -- "discarded unit $shd/fa-gc-dead.c" < "$shd/out" && "$shd/fa-dso"; then
  pass "shared: a -no-pie link checks the kept units alone: a discarded unit's address of a shared library's function is not refused"
else fail "shared: -no-pie --gc-sections of fa-gc-dead.c: $(head -3 "$shd/err")"; fi
# --check-image of a shared object a separate link made from a -fPIE unit
# (-Bsymbolic-functions lets ld take its PC-relative reference) refuses
# the address of a function with external linkage, as a PIC compile does
# (fn-ptr F3a's seventh review): records replayed, or the unit given.
printf 'static int (*g)(int);\nint inc(int x) { return x + 1; }\nint run(int x) { g = inc; return g(x); }\n' > "$shd/fa-shl.c"
rm -f "$shd/fa-shl.o" "$shd/libfashl.so"
if scc -fPIE -c "$shd/fa-shl.c" -o "$shd/fa-shl.o" 2>"$shd/err" \
   && gcc -shared -Wl,-z,now,--emit-relocs,-Bsymbolic-functions "$shd/fa-shl.o" -o "$shd/libfashl.so" \
   && rej1 scc --check-image="$shd/libfashl.so" 2>"$shd/err" && has -F -- "$shd/fa-shl.c:3:" < "$shd/err" \
   && has -F -- "taken by a unit of a shared object" < "$shd/err" && has -F -- "[driver.fn-addr-pic]" < "$shd/err" \
   && has -F -- "link them into a PIE executable rather than a shared object" < "$shd/err" && ! has -F -- "compile as a PIE" < "$shd/err" \
   && rej1 scc --check-image="$shd/libfashl.so" --c-unit="$shd/fa-shl.c" -fPIE 2>"$shd/err" && has -F -- "[driver.fn-addr-pic]" < "$shd/err"; then
  pass "shared: --check-image of a separately linked shared object refuses a -fPIE unit's address of an external function"
else fail "shared: --check-image of libfashl.so: $(head -3 "$shd/err")"; fi
# A static PIE (ET_DYN with DF_1_PIE and no program interpreter, which
# Elf.File.isShared alone takes for a shared object) taking an external
# function's address gets the check's static-PIE diagnostic, not the
# shared-object refusal (`CheckImage.sharedImage` excludes DF_1_PIE;
# fn-ptr F3a's twelfth review).
printf '.globl _start\n_start:\n call main\n movl %%eax, %%edi\n movl $231, %%eax\n syscall\n hlt\n' > "$shd/spie-start.s"
printf 'typedef int (*F)(int);\nint inc(int x) { return x + 1; }\nF p = inc;\nint main(void) { return p(41) != 42; }\n' > "$shd/fa-spie.c"
rm -f "$shd/fa-spie.o" "$shd/fa-spie"
if scc -fPIE -c "$shd/fa-spie.c" -o "$shd/fa-spie.o" 2>"$shd/err" \
   && gcc -static-pie -nostdlib -nostartfiles "$shd/fa-spie.o" "$shd/spie-start.s" -o "$shd/fa-spie" 2>"$shd/err" \
   && rej1 scc --check-image="$shd/fa-spie" 2>"$shd/err" && has -F -- "(a static PIE)" < "$shd/err" && ! has -F -- "[driver.fn-addr" < "$shd/err"; then
  pass "shared: --check-image of a static PIE taking an external function's address gives the static-PIE diagnostic"
else fail "shared: --check-image of fa-spie: $(head -3 "$shd/err")"; fi
# D1's provenance: what a file with records places in the image's
# allocated sections is its units' pieces alone, but for call frame
# information the loader maps read-only (opaque foreign bytes), and the
# initialisers and finalisers are the CRT's. Mixed partial links, one
# with gcc's code and a constructor and one with a common symbol alone,
# are refused; a partial link of lean-cc's units alone is accepted.
printf 'int h(void) { return 5; }\n__attribute__((constructor)) static void c(void) { }\n' > "$shd/gc.c"
gcc -fPIC -c "$shd/gc.c" -o "$shd/gc.o"
printf 'int foreign_counter;\n' > "$shd/cm.c"
gcc -fPIC -fcommon -c "$shd/cm.c" -o "$shd/cm.o"
ld -r "$shd/d1g.o" "$shd/gc.o" -o "$shd/mixed.o" && ld -r "$shd/d1g.o" "$shd/cm.o" -o "$shd/mixc.o" \
  && ld -r "$shd/d1f.o" "$shd/d1g.o" -o "$shd/pure.o" || fail "shared: ld -r (test setup)"
shref "a partial link of a lean-cc unit with gcc's code" "the input section .text of '$shd/mixed.o'" -shared "$shd/mixed.o"
shref "a partial link of a lean-cc unit with a common symbol" "the input section COMMON of '$shd/mixc.o'" -shared "$shd/mixc.o"
# The map's columns are bytes: a UTF-8 section name (-ffunction-sections
# of an identifier with a non-ASCII letter) is read, and refused.
printf 'int caf\xc3\xa9(void) { return 3; }\n' > "$shd/u8.c"
gcc -fPIC -O1 -ffunction-sections -fno-asynchronous-unwind-tables -c "$shd/u8.c" -o "$shd/u8.o" \
  && ld -r "$shd/d1g.o" "$shd/u8.o" -o "$shd/mixu8.o" || fail "shared: ld -r of a UTF-8 section (test setup)"
shref "a partial link with a UTF-8 section name" "the input section .text.café of '$shd/mixu8.o'" -shared "$shd/mixu8.o"
# A recorded file with a section whose name ends in a space (which the
# map's trimmed column would misread): refused by the pre-scan.
# An output section whose name ends in a space, which the map's trimmed
# column reads as another name: still found, and refused.
printf '\t.section\t".pdata ","aw"\n\t.long 5\n' > "$shd/sp.s"
as "$shd/sp.s" -o "$shd/sp.o" && ld -r "$shd/d1g.o" "$shd/sp.o" -o "$shd/mixsp.o" || fail "shared: ld -r of a section named with a final space (test setup)"
shref "a partial link with a section named with a final space" "with a space or a control character" -shared "$shd/mixsp.o"
# One whose name starts with a space, which the map prints where an
# input row would be: refused.
printf '\t.section\t" .rprobe","aw"\n\t.long 5\n' > "$shd/lp.s"
as "$shd/lp.s" -o "$shd/lp.o" && ld -r "$shd/d1g.o" "$shd/lp.o" -o "$shd/mixlp.o" || fail "shared: ld -r of a section named with a leading space (test setup)"
shref "a partial link with a section named with a leading space" "has a section named \" .rprobe\", with a space" -shared "$shd/mixlp.o"
# A line break in a section name puts a line of its own into the map
# (here, an output section heading, or the discarded list's heading): a
# file with records and such a name is refused.
printf '\t.section\t".text.x\\n.comment","ax"\n\tret\n' > "$shd/nlc.s"
printf '\t.section\t".text.x\\nDiscarded input sections","ax"\n\tret\n\t.section\t".text.y\\nLinker script and memory map","ax"\n' > "$shd/nld.s"
for v in nlc nld; do
  as "$shd/$v.s" -o "$shd/$v.o" && ld -r "$shd/d1g.o" "$shd/$v.o" -o "$shd/mix$v.o" || fail "shared: ld -r of a section name with a line break (test setup)"
done
shref "a section name with a line break (an output heading)" "with a space or a control character" -shared "$shd/mixnlc.o"
shref "a section name with a line break (the discarded list)" "with a space or a control character" -shared "$shd/mixnld.o"
# Visibility (#245, ack 111): a hidden definition is refused in a shared
# object (hiddenLocalized); -fvisibility=hidden with a default-visibility
# export is a checked library.
shref "-fvisibility=hidden" "our units make g hidden" -fPIC -shared -fvisibility=hidden "$shd/d1g.c"
printf '__attribute__((visibility("default"))) int vd(int x) { return x + 1; }\n' > "$shd/vd.c"
if shared_ok "-fvisibility=hidden, a default export" "$shd/libvd.so" -fPIC -shared -fvisibility=hidden "$shd/vd.c"; then
  pass "shared: -fvisibility=hidden with a default-visibility export links a checked library"
fi
# Call frame information is read as foreign bytes when the loader maps
# it neither writable nor executable, in a section the image reader
# keeps; otherwise the provenance check's tiling rule refuses its rows
# (the refusal names the row and the rule: shtile).
shtile() { # NAME ROW ARGS...: refused, by the tiling rule, for ROW
  local name=$1 row=$2; shift 2
  rm -f "$shd/r.so"
  if ! scc "$@" -o "$shd/r.so" 2>"$shd/err" && grep -F -- "$row" "$shd/err" | has -F "is not exactly the pieces of the lean-cc units" \
      && [ ! -e "$shd/r.so" ] && [ ! -L "$shd/r.so" ]; then
    pass "shared: refused: $name"
  else fail "shared: $name: $(head -3 "$shd/err")"; fi
}
efseg() { # SO: the flags (R, W, E, run together) of the PT_LOAD that maps .eh_frame
  readelf -lW "$1" | python3 -I -c '
import re, sys
t = sys.stdin.read()
head, _, mapping = t.partition("Section to Segment mapping:")
phdrs = [l.split() for l in head.split("Program Headers:")[1].splitlines()[2:] if l.strip() and not l.strip().startswith("[")]
for n, secs in re.findall(r"^\s*(\d+)\s+(.*)$", mapping, re.M):
    ph = phdrs[int(n)]
    if ph[0] == "LOAD" and ".eh_frame" in secs.split():
        print("".join(ph[6:-1]))
'
}
# An executable .eh_frame (code) in a partial link: gcc's link maps it
# executable (the host control), and lean-cc refuses it.
printf '\t.section\t.eh_frame,"ax",@progbits\n\tret\n' > "$shd/efx.s"
as "$shd/efx.s" -o "$shd/efx.o" && ld -r "$shd/d1g.o" "$shd/efx.o" -o "$shd/mixefx.o" 2>/dev/null || fail "shared: ld -r of an executable .eh_frame (test setup)"
if gcc -shared "$shd/mixefx.o" -o "$shd/hefx.so" 2>/dev/null && efseg "$shd/hefx.so" | has -x 'RE'; then
  pass "shared: host control: an executable .eh_frame stays executable"
else fail "shared: host control: an executable .eh_frame is not in an R E load of gcc's link"; fi
shtile "an executable .eh_frame in a partial link" "the input section .eh_frame of '$shd/mixefx.o'" -shared "$shd/mixefx.o"
# -z noseparate-code maps a read-only .eh_frame with the code (R E):
# the units' call frame information is not exempt there.
shtile "-z noseparate-code" "the input section .eh_frame of '$shd/d1g.o'" -shared -Wl,-z,noseparate-code "$shd/d1g.o"
# A read-only note named .eh_frame_hdr, which the image reader drops,
# kept by --no-eh-frame-hdr in the output .eh_frame_hdr: not exempt.
printf '\t.section\t.eh_frame_hdr,"a",@note\n\t.long 4, 4, 1\n\t.asciz "abc"\n\t.long 7\n' > "$shd/ehn.s"
as "$shd/ehn.s" -o "$shd/ehn.o" && ld -r "$shd/d1g.o" "$shd/ehn.o" -o "$shd/mixehn.o" || fail "shared: ld -r of a note named .eh_frame_hdr (test setup)"
shtile "a note named .eh_frame_hdr" "the input section .eh_frame_hdr of '$shd/mixehn.o'" -shared -Wl,--no-eh-frame-hdr "$shd/mixehn.o"
# A writable .eh_frame, which gcc's link maps in the RW load: not exempt.
printf '\t.section\t.eh_frame,"aw",@progbits\n\t.long 5\n' > "$shd/efw.s"
as "$shd/efw.s" -o "$shd/efw.o" && ld -r "$shd/d1g.o" "$shd/efw.o" -o "$shd/mixefw.o" 2>/dev/null || fail "shared: ld -r of a writable .eh_frame (test setup)"
if gcc -shared "$shd/mixefw.o" -o "$shd/hefw.so" 2>/dev/null && efseg "$shd/hefw.so" | has -x 'RW'; then
  pass "shared: host control: a writable .eh_frame is mapped writable"
else fail "shared: host control: a writable .eh_frame is not in gcc's RW load"; fi
shtile "a writable .eh_frame in a partial link" "the input section .eh_frame of '$shd/mixefw.o'" -shared "$shd/mixefw.o"
shref "-fuse-ld=gold" "'-fuse-ld=gold' is not supported: a checked shared object is linked by GNU ld (bfd)" -fPIC -shared -fuse-ld=gold "$shd/d1g.c"
if shared_ok "a partial link of lean-cc units" "$shd/libpure.so" -shared "$shd/pure.o"; then
  r=; if r=$(d1run "$shd/libpure.so") && [ "$r" = "11 2" ]; then
    pass "shared: a partial link of lean-cc's units alone links into a checked library"
  else fail "shared: partial link of lean-cc units: got '${r:-}', not '11 2'"; fi
fi
# An archive member the link takes is checked like an object.
rm -f "$shd/libd1.a"; ar rcs "$shd/libd1.a" "$shd/d1g.o"
if shared_ok "an archive member" "$shd/libarch.so" -shared "$shd/d1f.o" "$shd/libd1.a"; then
  r=; if r=$(d1run "$shd/libarch.so") && [ "$r" = "11 2" ]; then
    pass "shared: a lean-cc unit taken from an archive links into a checked library"
  else fail "shared: archive member: got '${r:-}', not '11 2'"; fi
fi
# The CRT objects are the host gcc's own, found with no option and no
# search variable: -B, --sysroot and GCC_EXEC_PREFIX, COMPILER_PATH and
# LIBRARY_PATH are refused, as are -nostartfiles and a linker script.
mkdir -p "$shd/crt" && cp "$(gcc -print-file-name=crti.o)" "$shd/crt/crti.o"
shref "a CRT directory given with -B" "it changes which CRT objects" -B "$shd/crt/" -fPIC -shared "$shd/d1g.c"
shref "--sysroot" "it changes which CRT objects" --sysroot=/ -fPIC -shared "$shd/d1g.c"
for v in GCC_EXEC_PREFIX COMPILER_PATH LIBRARY_PATH; do
  rm -f "$shd/r.so"
  if ! env -u GCC_EXEC_PREFIX -u COMPILER_PATH -u LIBRARY_PATH "$v=$shd/crt/" "$cc" -fPIC -shared "$shd/d1g.c" -o "$shd/r.so" 2>"$shd/err" \
     && has -F "the environment sets $v" < "$shd/err" && [ ! -e "$shd/r.so" ]; then
    pass "shared: refused: $v set"
  else fail "shared: $v: $(head -3 "$shd/err")"; fi
done
shref "-nostartfiles" "'-nostartfiles' is not supported" -fPIC -shared -nostartfiles "$shd/d1g.c"
printf 'SECTIONS { .text : { *(.text) } } INSERT AFTER .init;\n' > "$shd/s.ld"
shref "a linker script" "a linker script of the link's own" -fPIC -shared -Wl,-T,"$shd/s.ld" "$shd/d1g.c"
shref "a default script (--dT)" "'--dT' is not supported: a linker script of the link's own" -fPIC -shared -Xlinker --dT -Xlinker "$shd/s.ld" "$shd/d1g.c"
printf 'ADDLIB %s\n' "$shd/libd1.a" > "$shd/mri.txt"
shref "an MRI script" "'-c' is not supported: a linker script of the link's own" -fPIC -shared -Wl,-c,"$shd/mri.txt" "$shd/d1g.c"
shref "a section-ordering script" "'--section-ordering-file' is not supported: a linker script of the link's own" -fPIC -shared -Wl,--section-ordering-file="$shd/s.ld" "$shd/d1g.c"
printf 'INPUT(-lm)\n' > "$shd/extra.ld"
shref "a linker script as an input" "neither an ELF file nor an archive" -fPIC -shared "$shd/d1g.c" "$shd/extra.ld"
# A script a library option names: by -l:FILE, or by -lNAME in a -L
# directory of the user's (the toolchain's own, libc.so, is read).
mkdir -p "$shd/sl" && cp "$shd/extra.ld" "$shd/sl/libxs.so"
shref "a linker script by -l:FILE" "is not supported with -shared: it is neither an ELF file nor an archive" -fPIC -shared -L"$shd" "$shd/d1g.c" -l:extra.ld
shref "a linker script by -Wl,-l:FILE" "is not supported with -shared: it is neither an ELF file nor an archive" -fPIC -shared -L"$shd" "$shd/d1g.c" -Wl,-l:extra.ld
shref "a linker script by -lNAME in a -L directory" "is not supported with -shared: it is neither an ELF file nor an archive" -fPIC -shared -L"$shd/sl" "$shd/d1g.c" -lxs
# gcc's own -lc finds a copy of the C library's script in a -L
# directory of the user's: the link loaded it, and it is refused.
mkdir -p "$shd/sdk" && cp "$(gcc -print-file-name=libc.so)" "$shd/sdk/libc.so"
shref "gcc's -lc finding a script in a -L directory" "the link loaded the linker script '$shd/sdk/libc.so', which is not one of the toolchain's" -fPIC -shared -L"$shd/sdk" "$shd/d1g.c"
shref "a -L directory read against the sysroot" "is read against the sysroot" -fPIC -shared -L="$shd/sdk" "$shd/d1g.c" -lc
shref "a --sysroot= word as an option's operand" "'--sysroot=/' is not supported" -fPIC -shared -u --sysroot=/ "$shd/d1g.c"
shref "the linker's -pie" "the linker's -pie" -fPIC -shared -Wl,-pie "$shd/d1g.c"
shref "-init" "'-init' is not supported: it changes the binding" -fPIC -shared -Wl,-init,g "$shd/d1g.c"
shref "-fini" "'-fini' is not supported: it changes the binding" -fPIC -shared -Wl,-fini,g "$shd/d1g.c"
# Only the linker options the driver lists (Driver.sharedLdOptions):
# others can change the inputs or definitions the link uses.
shref "--remap-inputs" "'--remap-inputs' is not supported" -fPIC -shared '-Wl,--remap-inputs=*crtn.o=/dev/null' "$shd/d1g.c"
shref "--defsym" "'--defsym' is not supported" -fPIC -shared -Wl,--defsym,_init=_fini "$shd/d1g.c"
shref "-z muldefs" "'-z muldefs' is not supported" -fPIC -shared -Wl,-z,muldefs "$shd/d1g.c"
shref "a script given to the linker itself" "an input given to the linker itself" -fPIC -shared -Wl,"$shd/extra.ld" "$shd/d1g.c"
# A refusal of the shared-object check itself, after the link.
shref "-z nodlopen (the image check)" "DT_FLAGS_1 0x41" -fPIC -shared -Wl,-z,nodlopen "$shd/d1g.c"
# A refusal after the link leaves an earlier output as it was.
printf 'sentinel\n' > "$shd/keep.so" && cp "$shd/keep.so" "$shd/keep.ref"
if ! scc -fPIC -shared -Wl,-z,nodlopen "$shd/d1g.c" -o "$shd/keep.so" 2>"$shd/err" && has -F "DT_FLAGS_1 0x41" < "$shd/err" \
   && cmp -s "$shd/keep.so" "$shd/keep.ref"; then
  pass "shared: a refused link leaves an earlier output as it was"
else fail "shared: a refused link changed an earlier output"; fi
# --gc-sections: a checked shared link with a kept unit.
if shared_ok "--gc-sections" "$shd/libgc.so" -fPIC -shared -Wl,--gc-sections "$shd/d1f.c" "$shd/d1g.c"; then
  pass "shared: a --gc-sections link is checked"
fi
# Without the default libraries: checked, and no libc dependency.
# The control, with --no-as-needed, has the dependency the options drop.
if shared_ok "default libraries, control" "$shd/libwlibc.so" -fPIC -shared -Wl,--no-as-needed "$shd/d1g.c" \
   && readelf -dW "$shd/libwlibc.so" > "$shd/dyn" && has -E 'NEEDED.*\[libc\.so' < "$shd/dyn"; then
  for f in -nodefaultlibs -nolibc; do
    if shared_ok "$f" "$shd/libnolibc.so" -fPIC -shared -Wl,--no-as-needed "$f" "$shd/d1g.c"; then
      if ! readelf -dW "$shd/libnolibc.so" > "$shd/dyn"; then fail "shared: $f: readelf cannot read the library"
      elif has -E 'NEEDED.*\[libc\.so' < "$shd/dyn"; then fail "shared: $f: a libc dependency"
      else pass "shared: $f links a checked library with no C library dependency"; fi
    fi
  done
else fail "shared: default libraries control: no libc dependency"; fi
# The plan -### shows is the checked shared link, with the driver's flags.
rm -f "$shd/x.so"
if scc -### -shared "$shd/d1g.o" -o "$shd/x.so" 2>&1 | has -F '"-Wl,-z,now" "-Wl,--emit-relocs" "-shared" "-Wl,-z,relro" "-Wl,-Bsymbolic-functions"' \
   && [ ! -e "$shd/x.so" ]; then
  pass "shared: -### shows the checked shared link's flags"
else fail "shared: -###: the plan lacks the shared link's flags"; fi
# -shared with -c compiles: an explicitly PIC compile still makes an
# object, which links into a checked library.
if scc -fPIC -shared -c "$shd/d1g.c" -o "$shd/c.o" 2>"$shd/err" && file -b "$shd/c.o" | has relocatable \
   && shared_ok "-shared -c object" "$shd/libc-o.so" -shared "$shd/c.o"; then
  pass "shared: -shared -c compiles a PIC object, which links into a checked library"
else fail "shared: -shared -c: $(head -3 "$shd/err")"; fi
# PIC PR 6c (#722): a consumer of a library with records treats it as
# foreign, as any shared library: a checked executable against the
# checked library, named and loaded by a linker script, and against one
# plain gcc -shared made of the same recorded objects, each checked (the
# time report shows the check) and calling the library's f (11).
printf 'int f(void);\nint main(void) { return f(); }\n' > "$shd/cm.c"
cons_ok() { # NAME OUT ARGS...: a checked executable that exits 11
  local name=$1 exe=$2; shift 2
  rm -f "$exe" "$shd/time.jsonl"
  if scc -fvcc-require-image-check "$shd/cm.c" "$@" -o "$exe" --time-report="$shd/time.jsonl" 2>"$shd/err" \
     && python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); assert any(p["pass"] == "check-image" for p in r["passes"])' "$shd/time.jsonl"; then
    local rc=0; "$exe" || rc=$?
    if [ "$rc" = 11 ]; then pass "shared: consumer: $name is checked and calls the library"
    else fail "shared: consumer: $name: exit $rc, not 11"; fi
  else fail "shared: consumer: $name: $(head -3 "$shd/err")"; fi
}
if [ -e "$shd/libd1a.so" ]; then
  cons_ok "a checked library by -l" "$shd/cons-l" -L"$shd" -ld1a -Wl,-rpath,"$shd"
  cons_ok "a checked library by path" "$shd/cons-p" "$shd/libd1a.so" -Wl,-rpath,"$shd"
  printf 'INPUT("%s")\n' "$shd/libd1a.so" > "$shd/d1a.ld"
  cons_ok "a checked library a linker script loads" "$shd/cons-s" "$shd/d1a.ld" -Wl,-rpath,"$shd"
else fail "shared: consumer: no checked libd1a.so to link against"; fi
if [ -e "$shd/libd1c.so" ]; then
  cons_ok "a library plain gcc -shared made of recorded objects" "$shd/cons-g" "$shd/libd1c.so" -Wl,-rpath,"$shd"
else fail "shared: consumer: no gcc-linked libd1c.so to link against"; fi
# A checked shared object against a checked library: the library's
# records are not the new one's, which is checked from its own unit.
printf 'int f(void);\nint use(void) { return f() + 100; }\n' > "$shd/use.c"
printf 'int use(void);\nint main(void) { return use() == 111 ? 0 : 1; }\n' > "$shd/usemain.c"
if [ -e "$shd/libd1a.so" ] && shared_ok "against a checked library" "$shd/libuse.so" -fPIC -shared "$shd/use.c" -L"$shd" -ld1a -Wl,-rpath,"$shd"; then
  if gcc "$shd/usemain.c" "$shd/libuse.so" -Wl,-rpath,"$shd" -o "$shd/usemain" 2>>"$shd/err" && "$shd/usemain"; then
    pass "shared: a checked shared object linked against a checked library is checked and runs"
  else fail "shared: against a checked library: the run failed: $(head -3 "$shd/err")"; fi
fi
# The library is told from its ELF header before its notes and section
# names are read: a recorded library with a section name the -shared
# pre-scan would refuse in an input it reads (a space) is foreign too.
printf '\t.section\t".build metadata",""\n\t.long 1\n' > "$shd/bm.s"
printf 'int g(void);\nint useg(void) { return g(); }\n' > "$shd/useg.c"
if as "$shd/bm.s" -o "$shd/bm.o" && gcc -shared "$shd/d1g.o" "$shd/bm.o" -o "$shd/libbm.so"; then
  if shared_ok "against a recorded library with a section name with a space" "$shd/libuseg.so" -fPIC -shared "$shd/useg.c" -L"$shd" -lbm -Wl,-rpath,"$shd"; then
    pass "shared: a recorded library's section names are not read: a checked shared object links against it"
  fi
else fail "shared: a library with a section named with a space (test setup)"; fi
# A foreign strong helper first, under --allow-multiple-definition: the
# public helper is the foreign body while the unit's alias calls its
# own, and the image check refuses the link.
printf 'int helper(int v) { return v; }\n' > "$out/fakepie/fh.c"
app="$out/fakepie/pc-pie-fPIC"
rm -f "$out/fakepie/pc-over" "$out/fakepie/pc-ctl"
hsize() { LC_ALL=C readelf -sW "$1" | awk '$8 == "helper" {print $3}'; }
if ! { gcc -fPIE -O1 -c "$out/fakepie/fh.c" -o "$out/fakepie/fh.o" \
       && gcc -pie "$out/fakepie/fh.o" "$app.o" -Wl,--allow-multiple-definition -o "$out/fakepie/pc-ctl"; } 2>"$out/fakepie/err"; then
  fail "code model: the override control (gcc's link) failed: $(head -3 "$out/fakepie/err")"
elif ! { "$out/fakepie/pc-ctl"; [ $? = 7 ]; } || [ -z "$(hsize "$out/fakepie/fh.o")" ] || [ -z "$(hsize "$app.o")" ] \
     || [ "$(hsize "$out/fakepie/fh.o")" = "$(hsize "$app.o")" ] || [ "$(hsize "$out/fakepie/pc-ctl")" != "$(hsize "$out/fakepie/fh.o")" ]; then
  fail "code model: the override control: the foreign helper (size $(hsize "$out/fakepie/fh.o")) is not told apart from ours ($(hsize "$app.o")) as the public helper ($(hsize "$out/fakepie/pc-ctl")), or the program does not exit 7"
elif ! fp -pie "$cc" -fvcc-require-image-check "$out/fakepie/fh.o" "$app.o" -Wl,--allow-multiple-definition -o "$out/fakepie/pc-over" 2>"$out/fakepie/err" \
   && has -F "the linked image does not match" < "$out/fakepie/err" && has -Fx '  image: VerifiedCC.Target.LinkCheck.ImageError.symbol "helper"' < "$out/fakepie/err" \
   && [ ! -e "$out/fakepie/pc-over" ]; then
  pass "code model: a foreign helper overriding the -fPIC unit's under --allow-multiple-definition (which GNU ld accepts: the public helper is the foreign body, the program still calling its own) fails the image check on the symbol helper, and nothing is written"
else fail "code model: the overridden -fPIC helper's checked link: $(head -3 "$out/fakepie/err")"; fi
# Two units of other code models in one executable: a -fPIC unit
# (calling its own function through its alias, and the other unit's) and
# a -fPIE or -fno-pie one (calling the first's), linked checked, and
# checked again from the records alone.
printf 'int pb(int);\nint pa2(int v) { return v + 1; }\nint pa(int v) { return pa2(v) + pb(v); }\n' > "$out/fakepie/ma.c"
printf 'int pa(int);\nint pa2(int);\nint pb(int v) { return v * 2; }\nint main(void) {\n#if __PIE__ == 2\n  return pa(3) + pa2(0) + 20;\n#else\n  return pa(3) + pa2(0);\n#endif\n}\n' > "$out/fakepie/mb.c"
for mm in "-pie -fPIE DYN 2 31" "-no-pie -fno-pie EXEC 0 11"; do
  read -r mdef mflag mkind mword mrc <<< "$mm"
  rm -f "$out/fakepie/mix$mdef" "$out/fakepie/ma.o" "$out/fakepie/mb.o"
  if fp $mdef "$cc" -fPIC -c "$out/fakepie/ma.c" -o "$out/fakepie/ma.o" 2>"$out/fakepie/err" \
     && fp $mdef "$cc" $mflag -c "$out/fakepie/mb.c" -o "$out/fakepie/mb.o" 2>>"$out/fakepie/err" \
     && [ "$(cm_word "$out/fakepie/ma.o")" = pic2 ] && [ "$(cm_word "$out/fakepie/mb.o")" = "$mword" ] \
     && fp $mdef "$cc" -fvcc-require-image-check "$out/fakepie/ma.o" "$out/fakepie/mb.o" -o "$out/fakepie/mix$mdef" 2>>"$out/fakepie/err" \
     && fp $mdef "$cc" --check-image="$out/fakepie/mix$mdef" 2>>"$out/fakepie/err" \
     && LC_ALL=C readelf -h "$out/fakepie/mix$mdef" | has "Type: *$mkind" \
     && { "$out/fakepie/mix$mdef"; [ $? = "$mrc" ]; }; then
    pass "code model: a -fPIC unit and a $mflag unit, calling each other, link checked into one $mkind executable, and the record-only check replays each under its own model"
  else fail "code model: the -fPIC and $mflag units: $(head -3 "$out/fakepie/err")"; fi
done
# A stale note (its assembly hash changed in place) on a -fPIC object:
# refused by the checked link and by --check-image of an image another
# driver linked from it.
app="$out/fakepie/pc-pie-fPIC"; rm -f "$out/fakepie/st" "$out/fakepie/st-gcc" "$out/fakepie/st-ctl"
if python3 -I - "$app.o" "$out/fakepie/st.o" <<'PY'
import sys
b = bytearray(open(sys.argv[1], "rb").read())
i = b.index(b"vcc-unit-10\x00")
fs = bytes(b[i:]).split(b"\x00")
j = i + sum(len(f) + 1 for f in fs[:5])
assert len(fs[5]) == 16, fs[5]
b[j] = ord("0") if b[j] != ord("0") else ord("1")
open(sys.argv[2], "wb").write(b)
PY
then
  if ! fp -pie "$cc" -fvcc-require-image-check "$out/fakepie/st.o" -o "$out/fakepie/st" 2>"$out/fakepie/err" \
     && has -F "recompiles to other assembly than its object's" < "$out/fakepie/err" && [ ! -e "$out/fakepie/st" ] \
     && { gcc -pie -Wl,-z,now -Wl,--emit-relocs "$app.o" -o "$out/fakepie/st-ctl" \
          && fp -pie "$cc" --check-image="$out/fakepie/st-ctl" \
          && gcc -pie -Wl,-z,now -Wl,--emit-relocs "$out/fakepie/st.o" -o "$out/fakepie/st-gcc"; } 2>"$out/fakepie/err4" \
     && ! fp -pie "$cc" --check-image="$out/fakepie/st-gcc" 2>"$out/fakepie/err3" \
     && has -F "recompiles to other assembly than its object's" < "$out/fakepie/err3"; then
    pass "code model: a -fPIC object whose note's assembly hash is stale is refused by the checked link and by --check-image of an eagerly bound gcc link, whose control (the fresh object) passes"
  else fail "code model: the stale -fPIC note: the checked link: $(head -2 "$out/fakepie/err"); the gcc control and link: $(head -2 "$out/fakepie/err4" 2>/dev/null); the standalone check: $(head -2 "$out/fakepie/err3" 2>/dev/null)"; fi
else fail "code model: the stale -fPIC note could not be made"; fi
#     A recorded -U__PIE__ still applies at replay: the level seeds the
#     macros, then the recorded options undefine __PIE__ (__PIC__ stays 2).
printf 'int main(void) {\n#if !defined(__PIE__) && __PIC__ == 2\n  return 8;\n#else\n  return 9;\n#endif\n}\n' > "$out/fakepie/pu.c"
app="$out/fakepie/pu"
if fp -no-pie "$cc" -fPIE -U__PIE__ -c "$out/fakepie/pu.c" -o "$app.o" 2>"$out/fakepie/err" \
   && fp -pie "$cc" -fvcc-require-image-check "$app.o" -o "$app" 2>>"$out/fakepie/err" \
   && fp -pie "$cc" --check-image="$app" 2>>"$out/fakepie/err" \
   && fp -no-pie "$cc" --check-image="$app" 2>>"$out/fakepie/err" \
   && { "$app"; [ $? = 8 ]; }; then
  pass "code model: a unit compiled with -fPIE -U__PIE__ is replayed with __PIE__ undefined and __PIC__ 2"
else fail "code model: the -fPIE -U__PIE__ unit's replay: $(head -3 "$out/fakepie/err")"; fi
#     A recorded -D__PIE__=2 at level 0 is replayed as given: __PIE__ is 2
#     and __PIC__ stays undefined, under either default.
printf 'int main(void) {\n#if __PIE__ == 2 && !defined(__PIC__)\n  return 6;\n#else\n  return 7;\n#endif\n}\n' > "$out/fakepie/pd2.c"
app="$out/fakepie/pd2"
if fp -pie "$cc" -fno-pie -D__PIE__=2 -c "$out/fakepie/pd2.c" -o "$app.o" 2>"$out/fakepie/err" \
   && fp -no-pie "$cc" -fvcc-require-image-check "$app.o" -o "$app" 2>>"$out/fakepie/err" \
   && fp -pie "$cc" --check-image="$app" 2>>"$out/fakepie/err" \
   && fp -no-pie "$cc" --check-image="$app" 2>>"$out/fakepie/err" \
   && { "$app"; [ $? = 6 ]; }; then
  pass "code model: a unit compiled with -fno-pie -D__PIE__=2 is replayed with __PIE__ 2 and no __PIC__"
else fail "code model: the -fno-pie -D__PIE__=2 unit's replay: $(head -3 "$out/fakepie/err")"; fi
#     A -B prefix whose specs file flips gcc's default (#187's second
#     review): a link of a recorded object under -B is of the flipped
#     kind, gcc's own (the driver adds neither -pie nor -no-pie), checked.
mkdir -p "$out/fakepie/B"
gcc -dumpspecs > "$out/fakepie/B/specs"
if [ "$host_pie" = 1 ]; then flip=EXEC; else flip=DYN; fi
if python3 -I -c '
import sys
p, pie = sys.argv[1], sys.argv[2] == "1"
s = open(p).read()
a, b = "%{static|shared|r:;pie:-pie}", "%{static|shared|r|no-pie:;:-pie}"
if pie: a, b = "%{static|shared|r:;!no-pie:-pie}", a
if s.count(a) != 1: sys.exit(1)
open(p, "w").write(s.replace(a, b))' "$out/fakepie/B/specs" "$host_pie"; then
  printf 'int main(void) { return 0; }\n' > "$out/fakepie/q.c"
  if "$cc" -c "$out/fakepie/q.c" -o "$out/fakepie/q.o" 2>"$out/fakepie/err" \
     && "$cc" -B"$out/fakepie/B/" -fvcc-require-image-check "$out/fakepie/q.o" -o "$out/fakepie/q" 2>>"$out/fakepie/err" \
     && LC_ALL=C readelf -h "$out/fakepie/q" > "$out/fakepie/q.h" && grep -q "Type: *$flip" "$out/fakepie/q.h" && "$out/fakepie/q"; then
    pass "code model: a -B prefix's specs that flip the default give a checked $flip link"
  else fail "code model: a -B prefix's flipped default: $(head -3 "$out/fakepie/err")"; fi
else echo "SKIP: code model under -B: this gcc's link spec has no known PIE clause"; fi
printf 'int f(void) { return 0; }\n' > "$out/fakepie/s.c"
if fp -pie "$cc" -fsyntax-only -fpie -fuse-ld=nonexistent "$out/fakepie/s.c" 2>"$out/fakepie/err"; then
  pass "code model: -fsyntax-only -fpie probes nothing (an unusable -fuse-ld= is not asked about)"
else fail "code model: -fsyntax-only -fpie ran a probe: $(head -3 "$out/fakepie/err")"; fi
#     Differing defaults in one invocation (#187's fourth and sixth
#     reviews): a level-1 compile default and a non-PIE link default give
#     the level-1 branch in a checked ET_EXEC (PIE code at a fixed
#     address, fine), and the reverse, code compiled for a non-PIE
#     executable linked as a PIE, never a silent binary: our level-0 unit
#     links into an ET_DYN checked under the PIE rules, and a foreign
#     plain `gcc -c` object (-fno-PIE by default) holding an absolute
#     R_X86_64_32S fails the link loudly, the existing output unchanged.
app="$out/fakepie/p1x"
printf 'int a[4] = {1, 2, 3, 4};\nint g(int i) { return a[i]; }\n' > "$out/fakepie/abs.c"
printf 'int g(int);\nint main(void) { return g(2); }\n' > "$out/fakepie/absm.c"
if FAKE_LEVEL=-fpie fp -no-pie "$cc" -fvcc-require-image-check "$out/fakepie/p1.c" -o "$app" 2>"$out/fakepie/err" \
   && LC_ALL=C readelf -h "$app" > "$app.h" 2>&1 && grep -q "Type: *EXEC" "$app.h" && { "$app"; [ $? = 5 ]; } \
   && FAKE_LEVEL=-fno-PIE fp -pie "$cc" -fvcc-require-image-check "$out/fakepie/pm.c" -o "$app.d" 2>>"$out/fakepie/err" \
   && LC_ALL=C readelf -h "$app.d" > "$app.h" 2>&1 && grep -q "Type: *DYN" "$app.h" && { "$app.d"; [ $? = 4 ]; } \
   && FAKE_LEVEL=-fno-PIE fp -pie "$out/fakepie/gcc" -O2 -c "$out/fakepie/abs.c" -o "$out/fakepie/abs.o" 2>>"$out/fakepie/err" \
   && LC_ALL=C readelf -r "$out/fakepie/abs.o" > "$app.r" 2>&1 && grep -q 'R_X86_64_32S' "$app.r" \
   && echo old > "$app.x" \
   && ! FAKE_LEVEL=-fno-PIE fp -pie "$cc" "$out/fakepie/absm.c" "$out/fakepie/abs.o" -o "$app.x" 2>"$app.err" \
   && grep -q 'R_X86_64_32S' "$app.err" && [ "$(cat "$app.x")" = old ] && ! ls -a "$out/fakepie" | has lean-cc \
   && printf 'int x = 7;\nint *p = &x;\n' > "$out/fakepie/abs64.c" \
   && printf 'extern int *p;\nint main(void) { return *p; }\n' > "$out/fakepie/abs64m.c" \
   && FAKE_LEVEL=-fno-PIE fp -pie "$out/fakepie/gcc" -c "$out/fakepie/abs64.c" -o "$out/fakepie/abs64.o" 2>>"$out/fakepie/err" \
   && LC_ALL=C readelf -r "$out/fakepie/abs64.o" > "$app.r64" 2>&1 && grep -q 'R_X86_64_64' "$app.r64" \
   && FAKE_LEVEL=-fno-PIE fp -pie "$cc" -fvcc-require-image-check "$out/fakepie/abs64m.c" "$out/fakepie/abs64.o" -o "$app.y" 2>>"$out/fakepie/err" \
   && LC_ALL=C readelf -h "$app.y" > "$app.h" 2>&1 && grep -q "Type: *DYN" "$app.h" && { "$app.y"; [ $? = 7 ]; }; then
  pass "code model: the compile and link defaults apart (level 1 in an ET_EXEC; level 0 in a checked ET_DYN; a -fno-PIE R_X86_64_32S object fails the PIE link, the output unchanged; a -fno-PIE R_X86_64_64 data word links checked and runs)"
else fail "code model: differing compile and link defaults: $(head -3 "$out/fakepie/err") $(head -3 "$app.err" 2>/dev/null)"; fi
#     The compile-default probe only where its default is used (#187's
#     fourth to sixth reviews): not for a plan, -E or -M, -r, a link, a
#     bare -v or -fsyntax-only with a code-model flag. The link default
#     is never probed. Every invocation must succeed (a failure logs X).
probelog() {
  rm -f "$out/fakepie/log"; : > "$out/fakepie/log"
  FAKE_LOG="$out/fakepie/log" fp -pie "$@" > /dev/null 2>"$out/fakepie/err" || echo X >> "$out/fakepie/log"
  tr '\n' ' ' < "$out/fakepie/log"
}
printf 'int main(void) { return 0; }\n' > "$out/fakepie/m.c"
"$cc" -c "$out/fakepie/m.c" -o "$out/fakepie/m.o" 2>/dev/null
gcc -c "$out/fakepie/m.c" -o "$out/fakepie/gm.o"
pl=$(probelog "$cc" -### -S "$out/fakepie/missing.c")
pl="$pl|$(probelog "$cc" -E "$out/fakepie/s.c")|$(probelog "$cc" -M "$out/fakepie/s.c")"
pl="$pl|$(probelog "$cc" -r "$out/fakepie/m.o" -o "$out/fakepie/m.r.o")|$(probelog "$cc" -pie "$out/fakepie/m.o" -o "$out/fakepie/pl")"
pl="$pl|$(probelog "$cc" -no-pie "$out/fakepie/m.o" -o "$out/fakepie/pl")|$(probelog "$cc" -v)"
pl="$pl|$(probelog "$cc" -fno-pie -nostdlib "$out/fakepie/m.c" -o "$out/fakepie/pl")|$(probelog "$cc" "$out/fakepie/gm.o" -o "$out/fakepie/pl")"
pl="$pl|$(probelog "$cc" -fsyntax-only "$out/fakepie/s.c")|$(probelog "$cc" -### "$out/fakepie/m.o")|$(probelog "$cc" "$out/fakepie/m.o" -o "$out/fakepie/pl")"
pl="$pl|$(probelog "$cc" -fsyntax-only -fpie "$out/fakepie/s.c")"  # a code-model flag: no probe (#187's ninth review)
want="|||||||||level |||"
if [ "$pl" = "$want" ]; then
  pass "code model: each probe runs only for an invocation that uses its default"
else fail "code model: the probes run ('$pl', want '$want')"; fi
#     A -D__PIE__ of the user's is not read as gcc's level: under a
#     non-PIE default, -D__PIE__=2 defines __PIE__ alone, as in gcc, and
#     -U of a PIE macro, however spelt, undefines it in the frontend as
#     in gcc (#187's twelfth review).
mkdir -p "$out/fakepie/pt"
printf '#if __PIE__ != 2 || defined __PIC__ || defined __pic__\n#error level\n#endif\nint main(void) { return 0; }\n' > "$out/fakepie/pt/dp.c"
printf '#if defined __PIE__ || __PIC__ != 2\n#error level\n#endif\nint main(void) { return 0; }\n' > "$out/fakepie/pt/up.c"
if fp -no-pie "$cc" -D__PIE__=2 -fsyntax-only "$out/fakepie/pt/dp.c" 2>"$out/fakepie/err" \
   && fp -no-pie gcc -D__PIE__=2 -fsyntax-only "$out/fakepie/pt/dp.c" 2>>"$out/fakepie/err" \
   && fp -no-pie "$cc" -D ' __PIE__ =2' -fsyntax-only "$out/fakepie/pt/dp.c" 2>>"$out/fakepie/err" \
   && fp -no-pie gcc -D ' __PIE__ =2' -fsyntax-only "$out/fakepie/pt/dp.c" 2>>"$out/fakepie/err" \
   && fp -no-pie "$cc" -D '/**/__PIE__=2' -fsyntax-only "$out/fakepie/pt/dp.c" 2>>"$out/fakepie/err" \
   && fp -no-pie gcc -D '/**/__PIE__=2' -fsyntax-only "$out/fakepie/pt/dp.c" 2>>"$out/fakepie/err" \
   && fp -pie "$cc" -U ' __PIE__' -fsyntax-only "$out/fakepie/pt/up.c" 2>>"$out/fakepie/err" \
   && fp -pie gcc -U ' __PIE__' -fsyntax-only "$out/fakepie/pt/up.c" 2>>"$out/fakepie/err" \
   && fp -pie "$cc" -U '/**/__PIE__' -fsyntax-only "$out/fakepie/pt/up.c" 2>>"$out/fakepie/err" \
   && fp -pie gcc -U '/**/__PIE__' -fsyntax-only "$out/fakepie/pt/up.c" 2>>"$out/fakepie/err"; then
  pass "code model: the user's -D__PIE__ is not gcc's level (nor -D ' __PIE__ =2', -D '/**/__PIE__=2'), and -U ' __PIE__' and -U '/**/__PIE__' undefine it, as in gcc"
else fail "code model: the user's -D and -U of PIE macros: $(head -3 "$out/fakepie/err")"; fi
#     A -U names the whole identifier gcc reads, a universal character
#     name or UTF-8 letter included, and the protected-macro checks see
#     that name (#187's thirteenth review): -U 'LOCALé' leaves LOCAL
#     defined, in lean-cc as in gcc, and -U ' /**/__STDC_NO_THREADS__' is
#     refused as -U __STDC_NO_THREADS__ is.
printf '#ifndef LOCAL\n#error LOCAL\n#endif\nint main(void) { return 0; }\n' > "$out/fakepie/pt/ucn.c"
if "$cc" -std=c17 -DLOCAL=3 -U 'LOCALé' -fsyntax-only "$out/fakepie/pt/ucn.c" 2>"$out/fakepie/err" \
   && gcc -std=c17 -DLOCAL=3 -U 'LOCALé' -fsyntax-only "$out/fakepie/pt/ucn.c" 2>>"$out/fakepie/err" \
   && "$cc" -std=c17 -DLOCAL=3 -U 'LOCAL\u00E9' -fsyntax-only "$out/fakepie/pt/ucn.c" 2>>"$out/fakepie/err" \
   && gcc -std=c17 -DLOCAL=3 -U 'LOCAL\u00E9' -fsyntax-only "$out/fakepie/pt/ucn.c" 2>>"$out/fakepie/err" \
   && printf '#ifdef LOCAL\303\251\n#error LOCAL\303\251\n#endif\nint main(void) { return 0; }\n' > "$out/fakepie/pt/ucn2.c" \
   && "$cc" -std=c17 -D"$(printf 'LOCAL\303\251=1')" -U 'LOCAL\u00E9' -fsyntax-only "$out/fakepie/pt/ucn2.c" 2>>"$out/fakepie/err" \
   && gcc -std=c17 -D"$(printf 'LOCAL\303\251=1')" -U 'LOCAL\u00E9' -fsyntax-only "$out/fakepie/pt/ucn2.c" 2>>"$out/fakepie/err" \
   && ! "$cc" -std=c17 -D"$(printf 'LOCAL\303\251=1')" -fsyntax-only "$out/fakepie/pt/ucn2.c" 2>/dev/null \
   && "$cc" -std=c17 -DLOCAL=3 -U 'LOCAL\u0024' -fsyntax-only "$out/fakepie/pt/ucn.c" 2>>"$out/fakepie/err" \
   && gcc -std=c17 -DLOCAL=3 -U 'LOCAL\u0024' -fsyntax-only "$out/fakepie/pt/ucn.c" 2>>"$out/fakepie/err" \
   && ! "$cc" -fPIE -U '__PIE__\u00A0' -fsyntax-only "$out/fakepie/pt/ucn.c" -DLOCAL 2>"$out/fakepie/err2" \
   && has 'macro names must be identifiers' < "$out/fakepie/err2" \
   && ! gcc -fPIE -U '__PIE__\u00A0' -fsyntax-only "$out/fakepie/pt/ucn.c" -DLOCAL 2>/dev/null \
   && "$cc" -std=c17 -fPIE -U '__PIE__\u00' -fsyntax-only "$out/fakepie/pt/up.c" 2>>"$out/fakepie/err" \
   && ! "$cc" -std=c17 -fPIE -U '\u0301foo' -fsyntax-only "$out/fakepie/pt/ucn.c" -DLOCAL 2>"$out/fakepie/err2" \
   && has 'macro names must be identifiers' < "$out/fakepie/err2" \
   && ! gcc -std=c17 -fPIE -U '\u0301foo' -fsyntax-only "$out/fakepie/pt/ucn.c" -DLOCAL 2>/dev/null \
   && "$cc" -std=c17 -fPIE -U 'LOCAL\u0301' -DLOCAL -fsyntax-only "$out/fakepie/pt/ucn.c" 2>>"$out/fakepie/err" \
   && gcc -std=c17 -fPIE -U 'LOCAL\u0301' -DLOCAL -fsyntax-only "$out/fakepie/pt/ucn.c" 2>>"$out/fakepie/err" \
   && ! "$cc" -std=c17 -fPIE -U '__PIE__ /*' -fsyntax-only "$out/fakepie/pt/up.c" 2>"$out/fakepie/err2" \
   && has 'unterminated comment' < "$out/fakepie/err2" \
   && ! gcc -std=c17 -fPIE -U '__PIE__ /*' -fsyntax-only "$out/fakepie/pt/up.c" 2>/dev/null \
   && "$cc" -std=c17 -fPIE -U '__PIE__ /* x */' -fsyntax-only "$out/fakepie/pt/up.c" 2>>"$out/fakepie/err" \
   && printf '#ifdef LOCAL\n#error LOCAL\n#endif\nint main(void) { return 0; }\n' > "$out/fakepie/pt/nl.c" \
   && ! "$cc" -std=c17 -fPIE -DLOCAL -U "$(printf 'LOCAL\n/*')" -fsyntax-only "$out/fakepie/pt/nl.c" 2>"$out/fakepie/err2" \
   && has 'a newline or carriage return in a macro operand' < "$out/fakepie/err2" \
   && gcc -std=c17 -fPIE -DLOCAL -U "$(printf 'LOCAL\n/*')" -fsyntax-only "$out/fakepie/pt/nl.c" 2>>"$out/fakepie/err" \
   && ! "$cc" -std=c17 -fPIE -DLOCAL -U "$(printf 'LOCAL\r/*')" -fsyntax-only "$out/fakepie/pt/nl.c" 2>"$out/fakepie/err2" \
   && has 'a newline or carriage return in a macro operand' < "$out/fakepie/err2" \
   && ! "$cc" -std=c17 -fPIE "-D$(printf 'LOCAL\nX')" -fsyntax-only "$out/fakepie/pt/up.c" 2>"$out/fakepie/err2" \
   && has "D 'LOCAL.nX': a newline or carriage return" < "$out/fakepie/err2" \
   && ! PATH=/nonexistent "$cc" --check-image="$out/fakepie/pm-no-pie" --c-unit="$out/fakepie/pm.c" -D "$(printf 'X\nY')" 2>"$out/fakepie/err2" \
   && has 'a newline or carriage return in a macro operand' < "$out/fakepie/err2" \
   && printf '#if CRV != 2\n#error CRV\n#endif\nint main(void) { return 0; }\n' > "$out/fakepie/pt/cr.c" \
   && "$cc" -E -D "$(printf 'CRV=2\r3')" "$out/fakepie/pt/cr.c" >/dev/null 2>>"$out/fakepie/err" \
   && ! "$cc" -E -D "$(printf 'CRV=3\r2')" "$out/fakepie/pt/cr.c" >/dev/null 2>/dev/null \
   && "$cc" -M -D "$(printf 'CRV=2\r3')" "$out/fakepie/pt/cr.c" >/dev/null 2>>"$out/fakepie/err" \
   && ! "$cc" -std=c17 -fPIE -U "$(printf 'A\rB')" -D "$(printf 'C\nD')" -fsyntax-only "$out/fakepie/pt/nl.c" 2>"$out/fakepie/err2" \
   && has "U 'A.rB': a newline or carriage return" < "$out/fakepie/err2" \
   && ! "$cc" -c -Xpreprocessor -I -Xpreprocessor "$(printf -- '-DX\nY')" "$out/fakepie/pt/up.c" -o "$out/fakepie/xp.o" 2>"$out/fakepie/err2" \
   && ! has 'a newline or carriage return in a macro operand' < "$out/fakepie/err2" \
   && printf '#ifdef M\\u00e9\n#error M\\u00e9 defined\n#endif\nint main(void) { return 0; }\n' > "$out/fakepie/pt/dl.c" \
   && ! "$cc" -std=gnu17 -fPIE '-DM\u{e9}=9' '-UM\u{e9}' -fsyntax-only "$out/fakepie/pt/dl.c" 2>"$out/fakepie/err2" \
   && has -F "lean-cc: -D 'M\u{e9}=9': a delimited or named universal character name" < "$out/fakepie/err2" \
   && ! "$cc" -std=gnu17 -fPIE -U 'M\N{LATIN SMALL LETTER E WITH ACUTE}' -fsyntax-only "$out/fakepie/pt/dl.c" 2>"$out/fakepie/err2" \
   && has -F "lean-cc: -U 'M\N{LATIN SMALL LETTER E WITH ACUTE}': a delimited or named universal character name" < "$out/fakepie/err2" \
   && "$cc" -std=gnu17 -fPIE '-DM\u00e9=9' '-UM\u00e9' -fsyntax-only "$out/fakepie/pt/dl.c" 2>>"$out/fakepie/err" \
   && ! "$cc" -std=gnu17 -fPIE '-DM\u00e9=9' -fsyntax-only "$out/fakepie/pt/dl.c" 2>"$out/fakepie/err2" \
   && has -F 'M\u00e9 defined' < "$out/fakepie/err2" \
   && ! "$cc" -std=gnu17 -fPIE -D 'S="\u{e9}"' -fsyntax-only "$out/fakepie/pt/dl.c" 2>"$out/fakepie/err2" \
   && has -F "lean-cc: -D 'S=\"\u{e9}\"': a delimited or named universal character name" < "$out/fakepie/err2" \
   && ! "$cc" -std=c17 -fPIE -DLOCAL -U 'LOCAL \u0041' -fsyntax-only "$out/fakepie/pt/nl.c" 2>"$out/fakepie/err2" \
   && has 'C17 6.4.3p2 forbids' < "$out/fakepie/err2" \
   && ! gcc -std=c17 -fPIE -DLOCAL -U 'LOCAL \u0041' -fsyntax-only "$out/fakepie/pt/nl.c" 2>/dev/null \
   && ! "$cc" -std=c17 -fPIE -DLOCAL -U 'LOCAL\u00\u0041' -fsyntax-only "$out/fakepie/pt/nl.c" 2>"$out/fakepie/err2" \
   && has 'C17 6.4.3p2 forbids' < "$out/fakepie/err2" \
   && ! gcc -std=c17 -fPIE -DLOCAL -U 'LOCAL\u00\u0041' -fsyntax-only "$out/fakepie/pt/nl.c" 2>/dev/null \
   && ! "$cc" -std=c17 -fPIE -DLOCAL -U 'LOCAL \u00A0' -fsyntax-only "$out/fakepie/pt/nl.c" 2>"$out/fakepie/err2" \
   && has 'Annex D does not list' < "$out/fakepie/err2" \
   && ! gcc -std=c17 -fPIE -DLOCAL -U 'LOCAL \u00A0' -fsyntax-only "$out/fakepie/pt/nl.c" 2>/dev/null \
   && ! "$cc" -std=c17 -fPIE -DLOCAL -U 'LOCAL \u0301' -fsyntax-only "$out/fakepie/pt/nl.c" 2>"$out/fakepie/err2" \
   && ! gcc -std=c17 -fPIE -DLOCAL -U 'LOCAL \u0301' -fsyntax-only "$out/fakepie/pt/nl.c" 2>/dev/null \
   && ! "$cc" -std=c17 -fPIE -DLOCAL -U "$(printf 'LOCAL \314\201')" -fsyntax-only "$out/fakepie/pt/nl.c" 2>"$out/fakepie/err2" \
   && ! gcc -std=c17 -fPIE -DLOCAL -U "$(printf 'LOCAL \314\201')" -fsyntax-only "$out/fakepie/pt/nl.c" 2>/dev/null \
   && "$cc" -std=c17 -fPIE -DLOCAL -U 'LOCAL 1e+\u0301' -fsyntax-only "$out/fakepie/pt/nl.c" 2>/dev/null \
   && gcc -std=c17 -fPIE -DLOCAL -U 'LOCAL 1e+\u0301' -fsyntax-only "$out/fakepie/pt/nl.c" 2>/dev/null \
   && ! "$cc" -std=c2x -fPIE -DLOCAL -U "LOCAL 1'000 /*" -fsyntax-only "$out/fakepie/pt/nl.c" 2>"$out/fakepie/err2" \
   && has "'-std=c2x' is not supported with C input" < "$out/fakepie/err2" \
   && gcc -std=c17 -fPIE -DLOCAL -U "$(printf 'LOCAL\r/*')" -fsyntax-only "$out/fakepie/pt/nl.c" 2>>"$out/fakepie/err" \
   && mkdir -p "$out/fakepie/pt/-D __STDC_NO_THREADS__" \
   && (cd "$out/fakepie/pt" && "$cc" -I '-D __STDC_NO_THREADS__' -DLOCAL -fsyntax-only ucn.c) 2>>"$out/fakepie/err" \
   && gcc -std=c17 -fPIE -U '__PIE__\u00' -fsyntax-only "$out/fakepie/pt/up.c" 2>>"$out/fakepie/err" \
   && ! "$cc" -U ' /**/__STDC_NO_THREADS__' -fsyntax-only "$out/fakepie/pt/ucn.c" -DLOCAL 2>"$out/fakepie/err2" \
   && has "is not supported with C input: '__STDC_NO_THREADS__'" < "$out/fakepie/err2"; then
  pass "code model: -U reads the whole identifier (a UCN, UTF-8), -U 'LOCAL\\u00E9' undefines LOCALé, -U '__PIE__\\u00' (no UCN) undefines __PIE__, an initial combining mark, an unterminated comment (C23, whose digit separators the helper reads, refused with C input) and a forbidden UCN on the line (Annex D.2 at an identifier's start, UTF-8 too; not after an exponent's sign) are refused, a newline or carriage return in a -D or -U operand is refused (passed to gcc under -E and -M; not read in an -Xpreprocessor word), an include directory named '-D __STDC_NO_THREADS__' is no -D, and a spelled-out -U of a profile macro is refused"
else fail "code model: -U names: $(head -3 "$out/fakepie/err") $(head -2 "$out/fakepie/err2")"; fi
#     A probe that fails is the build's failure (#187's eighth review),
#     with gcc's diagnostic, and a default the dump does not give as one
#     level for the four macros (-fPIC: __PIC__ alone) is refused;
#     nothing is compiled.
rm -f "$out/fakepie/pt/fail.o"
if FAKE_LEVEL=-fvcc-no-such-flag fp -no-pie "$cc" -c "$out/fakepie/s.c" -o "$out/fakepie/pt/fail.o" 2>"$out/fakepie/err"; then
  fail "code model: a failing compile-default probe must fail the build"
elif grep -q "cannot read the host gcc's compile default" "$out/fakepie/err" && grep -q "fvcc-no-such-flag" "$out/fakepie/err" \
   && [ ! -e "$out/fakepie/pt/fail.o" ] \
   && ! FAKE_LEVEL=-fPIC fp -no-pie "$cc" -c "$out/fakepie/s.c" -o "$out/fakepie/pt/fail.o" 2>"$out/fakepie/err" \
   && grep -q "is not -fpie, -fPIE or -fno-pie" "$out/fakepie/err" && [ ! -e "$out/fakepie/pt/fail.o" ]; then
  pass "code model: a failing compile-default probe fails the build, with gcc's diagnostic, and a -fPIC default (__PIC__ without __PIE__) is refused; nothing is compiled"
else fail "code model: the failing probe: $(head -3 "$out/fakepie/err")"; fi
#     The time report of the driver (Driver.main): written after a
#     failed build, whose status it keeps; one that cannot be written gets
#     a diagnostic and keeps a successful build's status (#378's first
#     review).
rm -f "$out/fakepie/fail.json" "$out/fakepie/pt/fail.o" "$out/fakepie/pt/ok.o"
FAKE_LEVEL=-fvcc-no-such-flag fp -no-pie "$cc" -c "$out/fakepie/s.c" -o "$out/fakepie/pt/fail.o" --time-report="$out/fakepie/fail.json" 2>"$out/fakepie/err"; rc=$?
"$cc" -c "$out/fakepie/s.c" -o "$out/fakepie/pt/ok.o" --time-report="$out/fakepie/none/t.json" 2>"$out/fakepie/err2"; rc2=$?
if [ "$rc" -eq 1 ] && [ ! -e "$out/fakepie/pt/fail.o" ] \
   && python3 -I -c 'import json,sys; ls=open(sys.argv[1]).read().splitlines(); assert len(ls) == 1; json.loads(ls[0])' "$out/fakepie/fail.json" 2>/dev/null \
   && [ "$rc2" -eq 0 ] && [ -s "$out/fakepie/pt/ok.o" ] && has 'the time report is not written' < "$out/fakepie/err2" && [ ! -e "$out/fakepie/none" ]; then
  pass "time report: written after a failed build (exit 1 kept); one that cannot be written is a diagnostic, the build's success kept"
else fail "time report: exit $rc and $rc2: $(head -2 "$out/fakepie/err") $(head -2 "$out/fakepie/err2")"; fi
#     A host gcc that cannot give its version fails -v, which still
#     appends its time report (the banner is in the report's try).
mkdir -p "$out/fakepie/nover"; rm -f "$out/fakepie/nv.json" "$out/fakepie/nv.o"
printf '#!/bin/sh\n[ "$1" = --version ] && { echo "no version here" >&2; exit 3; }\nexec %s "$@"\n' "$(command -v gcc)" > "$out/fakepie/nover/gcc"; chmod +x "$out/fakepie/nover/gcc"
PATH="$out/fakepie/nover:$PATH" "$cc" -v -c "$out/fakepie/s.c" -o "$out/fakepie/nv.o" --time-report="$out/fakepie/nv.json" 2>"$out/fakepie/err"; rc=$?
if [ "$rc" -eq 1 ] && has 'no version here' < "$out/fakepie/err" && [ ! -e "$out/fakepie/nv.o" ] && [ "$(wc -l < "$out/fakepie/nv.json")" -eq 1 ] && python3 -I -c 'import json,sys; json.loads(open(sys.argv[1]).read())' "$out/fakepie/nv.json" 2>/dev/null; then
  pass "time report: -v with a host gcc that cannot give its version fails (exit 1) and appends one record"
else fail "time report: -v and a failing gcc --version: exit $rc: $(tail -2 "$out/fakepie/err")"; fi
#     -fsyntax-only with a time report: a check that passes appends one
#     record with its frontend pass; one that fails keeps exit 1 and
#     appends one too.
printf 'int x = ;\n' > "$out/fakepie/sbad.c"; rm -f "$out/fakepie/so.json" "$out/fakepie/sb.json"
"$cc" -fsyntax-only "$out/fakepie/s.c" --time-report="$out/fakepie/so.json" 2>"$out/fakepie/err"; rc=$?
"$cc" -fsyntax-only "$out/fakepie/sbad.c" --time-report="$out/fakepie/sb.json" 2>"$out/fakepie/err2"; rc2=$?
if [ "$rc" -eq 0 ] && [ "$rc2" -eq 1 ] \
   && python3 -I -c 'import json,sys
for f in sys.argv[1:]:
    ls = open(f).read().splitlines(); assert len(ls) == 1
    assert any(p["pass"].startswith("frontend+slice:") for p in json.loads(ls[0])["passes"])' "$out/fakepie/so.json" "$out/fakepie/sb.json" 2>/dev/null; then
  pass "time report: -fsyntax-only appends one record with its frontend pass, whether the check passes (exit 0) or fails (exit 1)"
else fail "time report: -fsyntax-only: exit $rc and $rc2: $(head -2 "$out/fakepie/err") $(head -2 "$out/fakepie/err2")"; fi
#     A flag lean-cc accepts as having no effect that the host gcc may
#     not know (-mno-ibt, unknown to GCC 11) does not fail an invocation
#     with no host preprocessing step through the probe (#187's seventh
#     review).
if "$cc" -fsyntax-only -mno-ibt "$out/fakepie/s.c" 2>"$out/fakepie/err" \
   && "$cc" -c -mno-ibt "$out/fakepie/s.c" -o "$out/fakepie/ibt.o" 2>>"$out/fakepie/err"; then
  pass "code model: -mno-ibt with no host preprocessing step compiles, whatever the host gcc knows of it"
else fail "code model: -mno-ibt and the probe: $(head -3 "$out/fakepie/err")"; fi
#     The probe reads no header (-nostdinc): a stdc-predef.h from CPATH
#     is not read by it, and one the user's tools read is no difference.
#     It takes none of the invocation's options (no -fuse-ld=, no -I).
#     The rest: forms of -MT, -CC with comments and quotes under -save-temps,
#     a carriage return in a -D refused, a pure linker query with C
#     refused before the probe, --emit-c-unit -o - and an empty TMPDIR.
mkdir -p "$out/fakepie/incok" && printf '/* predef */\n' > "$out/fakepie/incok/stdc-predef.h"
#     The two overrides are expanded, so a dropped one fails (#378's
#     fourteenth review): the string has 5 bytes, and %:%: pastes aa.
printf '_Static_assert(sizeof __PIE__ == 5, "the -D string");\n' > "$out/fakepie/pq.c"
printf 'int aa;\nint g(void) { return __PIE__(a); }\n' > "$out/fakepie/pf.c"
rm -f "$out/fakepie/eu.s"; printf '#define MPH 0\n' > "$out/fakepie/mph.h"; printf '#include "mph.h"\nint f(void) { return MPH; }\n' > "$out/fakepie/mp.c"
mkdir -p "$out/fakepie/-Dinc"
if "$cc" -fsyntax-only -fuse-ld=nonexistent "$out/fakepie/s.c" 2>"$out/fakepie/err" \
   && CPATH="$out/fakepie/incok" "$cc" -fsyntax-only "$out/fakepie/s.c" 2>>"$out/fakepie/err" \
   && (cd "$out/fakepie" && "$cc" -fsyntax-only -I -Dinc s.c) 2>>"$out/fakepie/err" \
   && "$cc" -D '__PIE__="a  b"' -fsyntax-only "$out/fakepie/pq.c" 2>>"$out/fakepie/err" \
   && "$cc" -std=c17 -D '__PIE__(x)=x %:%: x' -fsyntax-only "$out/fakepie/pf.c" 2>>"$out/fakepie/err" \
   && TMPDIR= "$cc" -c "$out/fakepie/s.c" -o "$out/fakepie/tmpdir.o" 2>>"$out/fakepie/err" \
   && (cd "$out/fakepie" && "$cc" -std=c17 -CC -save-temps -D '__PIE__=1/**/' -c s.c -o cc.o) 2>>"$out/fakepie/err" \
   && ! (cd "$out/fakepie" && "$cc" -std=c17 -CC -save-temps -D "$(printf '__PIE__=1/* x\r y */ + 2')" -c s.c -o cc.o) 2>"$out/fakepie/err2" \
   && has 'a newline or carriage return in a macro operand' < "$out/fakepie/err2" \
   && "$cc" -c -MMD -MP "$out/fakepie/mp.c" -o "$out/fakepie/mp.o" 2>>"$out/fakepie/err" \
   && grep -qFx "$out/fakepie/mph.h:" "$out/fakepie/mp.d" \
   && ! PATH=/nonexistent "$cc" -Wl,--version "$out/fakepie/s.c" 2>"$out/fakepie/err2" && has 'a pure linker query' < "$out/fakepie/err2" \
   && "$cc" -c -MMD -MT 'foo\: bar' "$out/fakepie/s.c" -o "$out/fakepie/colon.o" 2>>"$out/fakepie/err" \
   && head -1 "$out/fakepie/colon.d" | has -F 'foo\: bar:' \
   && "$cc" -c -MD -MT '$(if yes,app.o,: /dev/null fallback)' "$out/fakepie/s.c" -o "$out/fakepie/mkexpr.o" 2>>"$out/fakepie/err" \
   && head -1 "$out/fakepie/mkexpr.d" | has -F '$(if yes,app.o,: /dev/null fallback):' \
   && printf '/* keep-me */ int f(void) { return 0; }\n' > "$out/fakepie/sq.c" \
   && printf '#define S(x) #x\n#define X(x) S(x)\nX(__PIE__)\n' > "$out/fakepie/sm.c" \
   && (cd "$out/fakepie" && "$cc" -std=gnu17 -CC -save-temps -D "__PIE__=1'/*' /**/ + 2" -c sq.c -o quote.o) 2>>"$out/fakepie/err" \
   && grep -q 'keep-me' "$out/fakepie/quote.i" \
   && "$cc" -std=gnu17 -CC -E -D "__PIE__=1'/*' /**/ + 2" "$out/fakepie/sm.c" 2>>"$out/fakepie/err" | has -F "\"1'/*' /**/ + 2\"" \
   && ! "$cc" --emit-unit=demo --c-unit="$out/fakepie/s.c" -o "$out/fakepie/eu.s" 2>"$out/fakepie/err2" \
   && has 'not of --emit-unit' < "$out/fakepie/err2" && [ ! -e "$out/fakepie/eu.s" ] \
   && "$cc" --emit-c-unit="$out/fakepie/s.c" -o - 2>>"$out/fakepie/err" | has 'globl f' && [ ! -e ./- ]; then
  pass "code model: the compile-default probe reads no header and takes no -fuse-ld= or -I; -MT forms, -CC under -save-temps, a carriage return in a -D refused, a pure linker query with C refused before the probe, --emit-c-unit -o -, an empty TMPDIR"
else fail "code model: the compile-default probe: $(head -3 "$out/fakepie/err") $(head -2 "$out/fakepie/err2")"; fi
#     The probe's own arguments (#378's first review): -nostdinc, so it
#     includes no header, and none of the invocation's options (its -I,
#     -include, -D, -fuse-ld=), for a compile given them all.
rm -f "$out/fakepie/args.log"
if FAKE_ARGLOG="$out/fakepie/args.log" fp -no-pie "$cc" -c -I "$out/fakepie/incok" -include "$out/fakepie/incok/stdc-predef.h" \
     -DPROBE_SEES=1 -fuse-ld=bfd "$out/fakepie/s.c" -o "$out/fakepie/args.o" 2>"$out/fakepie/err" \
   && grep -- '-dM' "$out/fakepie/args.log" | grep -- '-march=x86-64' > "$out/fakepie/dumps.log" \
   && [ "$(wc -l < "$out/fakepie/dumps.log")" -eq 1 ] \
   && grep -qxF -- '-march=x86-64 -mtune=generic -Xpreprocessor -nostdinc -E -Xpreprocessor -dM -x c /dev/null' "$out/fakepie/dumps.log"; then
  pass "code model: the probe runs once, its arguments the baseline (-march=x86-64 -mtune=generic) and -nostdinc, none of the invocation's -I, -include, -D or -fuse-ld="
else fail "code model: the probe's arguments: $(cat "$out/fakepie/dumps.log" 2>&1) $(head -2 "$out/fakepie/err")"; fi
#     The probe's arguments read no implicit header: a stdc-predef.h on
#     CPATH that gcc's own dump shows is not in the probe's dump.
mkdir -p "$out/fakepie/predefx" && printf '#define PROBE_READ_PREDEF 1\n' > "$out/fakepie/predefx/stdc-predef.h"
# shellcheck disable=SC2046
if CPATH="$out/fakepie/predefx" gcc -E -dM -x c /dev/null | has PROBE_READ_PREDEF \
   && CPATH="$out/fakepie/predefx" gcc $(cat "$out/fakepie/dumps.log") > "$out/fakepie/pdump" && grep -q '__x86_64__' "$out/fakepie/pdump" \
   && ! has PROBE_READ_PREDEF < "$out/fakepie/pdump"; then
  pass "code model: the probe reads no stdc-predef.h from CPATH (gcc's own dump reads it)"
else fail "code model: the probe and an implicit header on CPATH"; fi
#     -CC under -save-temps keeps the source's comments in the saved .i;
#     without it they are dropped.
mkdir -p "$out/fakepie/ccs" && printf '/* keep-me */\nint f(void) { return 0; }\n' > "$out/fakepie/ccs/cm.c"
if (cd "$out/fakepie/ccs" && "$cc" -CC -save-temps -c cm.c -o k.o && "$cc" -save-temps -c cm.c -o n.o) 2>"$out/fakepie/err" \
   && has 'keep-me' < "$out/fakepie/ccs/k.i" && [ -r "$out/fakepie/ccs/n.i" ] && has 'int f' < "$out/fakepie/ccs/n.i" \
   && ! has 'keep-me' < "$out/fakepie/ccs/n.i"; then
  pass "code model: -CC -save-temps keeps comments in the saved .i, and without -CC they are dropped"
else fail "code model: -CC -save-temps: $(head -2 "$out/fakepie/err"); $(ls "$out/fakepie/ccs")"; fi
#     A PIE linked at a fixed address (-Ttext-segment, #187's eighth
#     review): GNU ld gives an ET_EXEC with DF_1_PIE, refused with a note
#     to link with -no-pie, which then links a checked ET_EXEC.
if "$cc" -pie -Wl,-Ttext-segment=0x400000 "$out/fakepie/m.c" -o "$out/fakepie/tts" 2>"$out/fakepie/err"; then
  fail "code model: a -pie link at a fixed address must be refused"
elif grep -q "link it with -no-pie" "$out/fakepie/err" && [ ! -e "$out/fakepie/tts" ] \
   && "$cc" -fvcc-require-image-check -no-pie -Wl,-Ttext-segment=0x400000 "$out/fakepie/m.c" -o "$out/fakepie/tts" 2>"$out/fakepie/err" \
   && LC_ALL=C readelf -h "$out/fakepie/tts" > "$out/fakepie/tts.h" && grep -q "Type: *EXEC" "$out/fakepie/tts.h" && "$out/fakepie/tts"; then
  pass "code model: -pie at a fixed address (-Ttext-segment) is refused with a note to pass -no-pie, which links it checked"
else fail "code model: -pie -Ttext-segment: $(head -3 "$out/fakepie/err")"; fi
# ... and its fixed-address diagnostic is not preempted by the non-PIE
# refusal of an imported function's address (`CheckImage.dynamicNonPie`
# excludes DF_1_PIE; fn-ptr F3a's tenth review): a static initialiser
# naming putchar.
printf 'int putchar(int);\nstatic int (*g)(int) = putchar;\nint main(void) { return g(10) != 10; }\n' > "$out/fakepie/m2.c"
"$cc" -fPIE -pie -Wl,-Ttext-segment=0x400000 "$out/fakepie/m2.c" -o "$out/fakepie/tts2" 2>"$out/fakepie/err2"; st=$?
if [ "$st" = 0 ]; then
  fail "code model: a -pie link at a fixed address with an imported function's address must be refused"
elif [ "$st" = 1 ] && grep -q "link it with -no-pie" "$out/fakepie/err2" && ! grep -q "fn-addr-nopie" "$out/fakepie/err2"; then
  pass "code model: -pie at a fixed address taking an imported function's address gets the fixed-address diagnostic, not the non-PIE refusal"
else fail "code model: -pie -Ttext-segment with putchar's address: $(head -3 "$out/fakepie/err2")"; fi
# ... and so for --check-image of one gcc linked from a lean-cc -fPIE
# object (`CheckImage.dynamicNonPie`'s DF_1_PIE exclusion, on the
# standalone path; fn-ptr F3a's sixteenth review).
rm -f "$out/fakepie/m2.o" "$out/fakepie/tts3"
if "$cc" -fPIE -c "$out/fakepie/m2.c" -o "$out/fakepie/m2.o" 2>"$out/fakepie/err3" \
   && gcc -pie -Wl,-Ttext-segment=0x400000 "$out/fakepie/m2.o" -o "$out/fakepie/tts3" 2>>"$out/fakepie/err3" \
   && LC_ALL=C readelf -h "$out/fakepie/tts3" | has "Type: *EXEC" \
   && rej1 "$cc" --check-image="$out/fakepie/tts3" 2>"$out/fakepie/err3" \
   && grep -q "DF_1_PIE in an ET_EXEC file" "$out/fakepie/err3" && ! grep -q "fn-addr" "$out/fakepie/err3"; then
  pass "code model: --check-image of a fixed-address PIE taking an imported function's address gives the fixed-address diagnostic, not the non-PIE refusal"
else fail "code model: --check-image of a fixed-address PIE with putchar's address: $(head -3 "$out/fakepie/err3")"; fi
#     A link -fvcc-require-image-check refuses is refused with nothing
#     written, and -fsyntax-only, which links nothing, is no refused link
#     (#187's seventeenth and eighteenth reviews).
printf '.text\n' > "$out/fakepie/st.s"
if ! "$cc" -static -fvcc-require-image-check "$out/fakepie/s.c" "$out/fakepie/st.s" -o "$out/fakepie/st" 2>"$out/fakepie/err" \
   && has 'fvcc-require-image-check: -static' < "$out/fakepie/err" && [ ! -e "$out/fakepie/st" ] \
   && "$cc" -fsyntax-only -static -fvcc-require-image-check "$out/fakepie/s.c" 2>>"$out/fakepie/err" \
   && "$cc" -fsyntax-only -nostdlib -pie "$out/fakepie/s.c" 2>>"$out/fakepie/err"; then
  pass "code model: a link -fvcc-require-image-check refuses writes nothing; -fsyntax-only is no link"
else fail "code model: the refused link and -fsyntax-only: $(head -3 "$out/fakepie/err")"; fi
if PATH=/nonexistent "$cc" -dumpmachine > "$out/fakepie/dm" 2>&1 && PATH=/nonexistent "$cc" --help > /dev/null 2>&1; then
  pass "code model: -dumpmachine and --help answer without a host gcc (no probe)"
else fail "code model: -dumpmachine or --help needed the host gcc: $(head -3 "$out/fakepie/dm")"; fi
fi # driver

if area separate-link; then
# --- A foreign `ping` declared `void ping();` and reached through a
#     pointer foreign code returns, with arguments (issue #1437,
#     tests/separate-link/foreign-unproto): the units' call through a pointer
#     that passes an argument means `ping:0` is no contract for it, so the
#     build refuses the reference, and the image check, of the unit
#     compiled by lean-cc and linked by gcc, takes the truthful
#     `--foreign=ping:1`, needs one, and refuses `ping:7` by the
#     six-INTEGER gate. goto.c is seven.c with the direct call jumped
#     over, so the code does not mention ping: refused all the same.
#     three.c is one.c through a pointer to a type without a prototype.
fu="$root/tests/separate-link/foreign-unproto"; mkdir -p "$out/fu"
for n in one seven goto three; do
  e=$n; [ "$n" = goto ] && e=seven; [ "$n" = three ] && e=one
  if gcc -std=gnu17 -c "$fu/env-$e.c" -o "$out/fu/env-$n.o" 2>"$out/fu/err" && "$cc" -c "$fu/$n.c" -o "$out/fu/$n.o" 2>>"$out/fu/err" \
     && gcc -Wl,-z,now "$out/fu/$n.o" "$out/fu/env-$n.o" -o "$out/fu/$n" 2>>"$out/fu/err" && "$out/fu/$n"; then
    pass "foreign-unproto: $n.c, compiled by lean-cc and linked by gcc with its foreign object, exits 0"
  else fail "foreign-unproto: $n.c: $(head -3 "$out/fu/err")"; continue; fi
  if "$cc" "$fu/$n.c" "$out/fu/env-$n.o" -o "$out/fu/$n-lcc" 2>"$out/fu/b.err"; then
    fail "foreign-unproto: the build of $n.c must refuse ping, which has no contract"
  elif has -F 'LinkError.noArity "ping"' < "$out/fu/b.err"; then
    pass "foreign-unproto: the build of $n.c refuses ping for want of a contract (no ping:0)"
  else fail "foreign-unproto: the build of $n.c: wrong refusal: $(head -3 "$out/fu/b.err")"; fi
  if "$cc" --check-image="$out/fu/$n" --c-unit="$fu/$n.c" 2>"$out/fu/c.err"; then
    fail "foreign-unproto: --check-image of $n with no --foreign for ping must refuse"
  elif has -F 'LinkError.noArity "ping"' < "$out/fu/c.err"; then
    pass "foreign-unproto: --check-image of $n with no --foreign for ping refuses it"
  else fail "foreign-unproto: --check-image of $n: wrong refusal: $(head -3 "$out/fu/c.err")"; fi
done
if "$cc" --check-image="$out/fu/one" --c-unit="$fu/one.c" --foreign=ping:1 2>"$out/fu/c.err"; then
  pass "foreign-unproto: --check-image of one with the truthful --foreign=ping:1 passes"
else fail "foreign-unproto: --check-image of one with --foreign=ping:1: $(head -3 "$out/fu/c.err")"; fi
if "$cc" --check-image="$out/fu/three" --c-unit="$fu/three.c" --foreign=ping:1 2>"$out/fu/c.err"; then
  pass "foreign-unproto: --check-image of three with the truthful --foreign=ping:1 passes"
else fail "foreign-unproto: --check-image of three with --foreign=ping:1: $(head -3 "$out/fu/c.err")"; fi
if "$cc" --check-image="$out/fu/seven" --c-unit="$fu/seven.c" --foreign=ping:7 2>"$out/fu/c.err"; then
  fail "foreign-unproto: --check-image of seven with --foreign=ping:7 must refuse (six INTEGER arguments at most)"
elif has -F 'LinkError.arity "ping"' < "$out/fu/c.err"; then
  pass "foreign-unproto: --check-image of seven refuses ping:7 by the six-INTEGER gate"
else fail "foreign-unproto: --check-image of seven: wrong refusal: $(head -3 "$out/fu/c.err")"; fi
if "$cc" --check-image="$out/fu/goto" --c-unit="$fu/goto.c" --foreign=ping:7 2>"$out/fu/c.err"; then
  fail "foreign-unproto: --check-image of goto with --foreign=ping:7 must refuse (six INTEGER arguments at most)"
elif has -F 'LinkError.arity "ping"' < "$out/fu/c.err"; then
  pass "foreign-unproto: --check-image of goto refuses ping:7 by the six-INTEGER gate, unmentioned as ping is"
else fail "foreign-unproto: --check-image of goto: wrong refusal: $(head -3 "$out/fu/c.err")"; fi
# --- A freestanding image that does not match the compiled program makes
#     lean-cc fail: a linker wrapper corrupts one byte of main's code after
#     linking. gcc runs the linker it finds on PATH (gcc -print-prog-name=ld
#     is `ld`, a name, not a path), so the wrapper is put first on PATH;
#     where gcc names a linker by its path, the case is skipped.
mkdir -p "$out/badld"
printf '#!/usr/bin/env bash\nset -e\nreal=%s\n"$real" "$@"\nout=a.out; prev=\nfor a in "$@"; do [ "$prev" = -o ] && out=$a; prev=$a; done\n[ -e "$out" ] || exit 0\npython3 -I %s "$out" "$out.bad" code main 6 && mv "$out.bad" "$out" && chmod +x "$out"\n' \
  "$(command -v ld)" "$root/tests/link-image/corrupt.py" > "$out/badld/ld"; chmod +x "$out/badld/ld"
if [ "$(gcc -print-prog-name=ld)" != ld ]; then echo "SKIP freestanding: a corrupted image (gcc names its linker by path)"
elif PATH="$out/badld:$PATH" "$cc" -nostdlib "$fx/a.c" "$fx/b.c" "$out/putchar.o" -o "$out/badimg" 2>"$out/badimg.err"; then
  fail "freestanding: a corrupted image must make lean-cc fail"
elif grep -q "the linked image does not match the compiled program" "$out/badimg.err" && grep -q "ImageError.code" "$out/badimg.err"; then
  pass "freestanding: a corrupted image makes lean-cc fail (the check is on the delivery path)"
else fail "freestanding: corrupted image: wrong diagnostic: $(head -3 "$out/badimg.err")"; fi
#     A scratch allocation that fails after the private map's (a mktemp
#     that makes one directory, then refuses): the build fails and leaves
#     no directory in TMPDIR (#385, a3). Not with a '%' in the path, where
#     the second allocation is the map's own fallback.
rm -rf "$out/mkt"; mkdir -p "$out/mkt/bin" "$out/mkt/tmp"
case $out in *%*) echo "SKIP freestanding: scratch allocation (a '%' in the test directory)" ;; *)
printf '#!/bin/sh\nif [ -e %s ]; then echo "mktemp: refused" >&2; exit 1; fi\n: > %s\nexec %s "$@"\n' "$(sq "$out/mkt/once")" "$(sq "$out/mkt/once")" "$(sq "$(abs_cmd mktemp)")" > "$out/mkt/bin/mktemp"; chmod +x "$out/mkt/bin/mktemp"
if TMPDIR="$out/mkt/tmp" PATH="$out/mkt/bin:$PATH" "$cc" -nostdlib -fvcc-require-image-check "$fx/a.c" "$fx/b.c" "$out/putchar.o" -o "$out/mkt/free" 2>"$out/mkt/err"; then
  fail "freestanding: a failing second scratch allocation must fail the build"
elif [ -e "$out/mkt/once" ] && grep -q "mktemp: refused" "$out/mkt/err" && left=$(ls -A "$out/mkt/tmp") && [ -z "$left" ] && [ ! -e "$out/mkt/free" ]; then
  pass "freestanding: a failing second scratch allocation leaves no scratch directory behind"
else fail "freestanding: a failing second scratch allocation: $(head -3 "$out/mkt/err"); left: $(ls -A "$out/mkt/tmp")"; fi
#     The control: the same link with a working mktemp makes both
#     directories (the map's, the startup's) and removes them.
rm -rf "$out/mkt/tmp" && mkdir -p "$out/mkt/tmp"
if TMPDIR="$out/mkt/tmp" "$cc" -nostdlib -fvcc-require-image-check "$fx/a.c" "$fx/b.c" "$out/putchar.o" -o "$out/mkt/free" 2>"$out/mkt/err" \
   && left=$(ls -A "$out/mkt/tmp") && [ -z "$left" ]; then
  check_run "freestanding: a checked link in its own TMPDIR leaves no scratch directory behind" "$out/mkt/free"
else fail "freestanding: a checked link in its own TMPDIR: $(head -3 "$out/mkt/err"); left: $(ls -A "$out/mkt/tmp")"; fi
;; esac
# PR 21's fourth review: the rejected image is not published at the output.
if [ "$(gcc -print-prog-name=ld)" == ld ]; then
  [ ! -e "$out/badimg" ] && pass "freestanding: the rejected image is not published" || fail "freestanding: lean-cc left the rejected image at the output"
fi
# The same with the C library (a default link, dynamic): the check runs
# and the corrupted image makes lean-cc fail.
if [ "$(gcc -print-prog-name=ld)" != ld ]; then echo "SKIP glibc link: a corrupted image (gcc names its linker by path)"
elif PATH="$out/badld:$PATH" "$cc" "$fx/a.c" "$fx/b.c" -o "$out/badimg-dyn" 2>"$out/badimg-dyn.err"; then
  fail "glibc link: a corrupted image must make lean-cc fail"
elif grep -q "the linked image does not match the compiled program" "$out/badimg-dyn.err" && grep -q "ImageError.code" "$out/badimg-dyn.err"; then
  pass "glibc link: a corrupted image makes lean-cc fail (the check is on the delivery path)"
else fail "glibc link: corrupted image: wrong diagnostic: $(head -3 "$out/badimg-dyn.err")"; fi
if [ "$(gcc -print-prog-name=ld)" == ld ]; then
  [ ! -e "$out/badimg-dyn" ] && pass "glibc link: the rejected image is not published" || fail "glibc link: lean-cc left the rejected image at the output"
fi
#     An explicit -pie, whatever the host's default (#187's sixth review):
#     the corrupted PIE fails its check, and the existing output stays.
if [ "$(gcc -print-prog-name=ld)" == ld ]; then
  echo old > "$out/badimg-pie"
  if PATH="$out/badld:$PATH" "$cc" -pie "$fx/a.c" "$fx/b.c" -o "$out/badimg-pie" 2>"$out/badimg-pie.err"; then
    fail "glibc link: a corrupted -pie image must make lean-cc fail"
  elif grep -q "ImageError.code" "$out/badimg-pie.err" && [ "$(cat "$out/badimg-pie")" = old ]; then
    pass "glibc link: a corrupted -pie image makes lean-cc fail, the existing output unchanged"
  else fail "glibc link: corrupted -pie image: $(head -3 "$out/badimg-pie.err")"; fi
fi

# --- PR 21's fourth review: the driver's delivery path.
#     A link is staged and published only after the check passes: with
#     no independent disassembler the check fails, and neither the output
#     nor a staged file is left (also over an existing output, which
#     stays as it was).
mkdir -p "$out/stage"
if VCC_OBJDUMP=/nonexistent/objdump "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -o "$out/stage/noobjdump" 2>"$out/stage.err"; then
  fail "delivery: a failed check (no objdump) must make lean-cc fail"
elif [ -e "$out/stage/noobjdump" ]; then fail "delivery: the unchecked image was published"
elif ls -a "$out/stage" | has "lean-cc"; then fail "delivery: a staged image is left behind"
else pass "delivery: a failed check publishes nothing and leaves no staged file"; fi
echo old > "$out/stage/keep"
VCC_OBJDUMP=/nonexistent/objdump "$cc" "$fx/a.c" "$fx/b.c" -o "$out/stage/keep" 2>/dev/null
[ "$(cat "$out/stage/keep")" == old ] && pass "delivery: a failed check leaves an existing output as it was" \
  || fail "delivery: a failed check replaced the existing output"
(cd "$out/stage" && "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" 2>"$out/stage.err") && [ -x "$out/stage/a.out" ] \
  && ! ls -a "$out/stage" | has "lean-cc" && pass "delivery: a checked link without -o is published at a.out" \
  || fail "delivery: link without -o: $(head -3 "$out/stage.err")"
#     The source units must link as C (C.Linked.WF): a declaration
#     `int a[4]` against a definition `int a[1]` links with ld, not as C.
printf 'extern int a[4];\nint main(void) { return a[0]; }\n' > "$out/stage/wa.c"
printf 'int a[1];\n' > "$out/stage/wb.c"
if "$cc" -fvcc-require-image-check "$out/stage/wa.c" "$out/stage/wb.c" -o "$out/stage/wab" 2>"$out/stage.err"; then
  fail "delivery: units whose declarations of a disagree must not pass the check"
elif grep -q "the C units do not link" "$out/stage.err" && [ ! -e "$out/stage/wab" ]; then
  pass "delivery: units that do not link as C (int a[4] against int a[1]) are refused, nothing published"
else fail "delivery: int a[4] against int a[1]: $(head -3 "$out/stage.err")"; fi
"$cc" -c "$out/stage/wa.c" -o "$out/stage/wa.o" && "$cc" -c "$out/stage/wb.c" -o "$out/stage/wb.o" \
  && ld -static --emit-relocs "$out/start.o" "$out/stage/wa.o" "$out/stage/wb.o" -o "$out/stage/wab-ld" 2>/dev/null
if "$cc" --check-image="$out/stage/wab-ld" --c-unit="$out/stage/wa.c" --c-unit="$out/stage/wb.c" 2>"$out/stage.err"; then
  fail "--check-image: units that do not link as C must be refused"
else grep -q "the C units do not link" "$out/stage.err" && pass "--check-image: units that do not link as C are refused" \
  || fail "--check-image int a[4]/int a[1]: $(head -3 "$out/stage.err")"; fi
#     A noreturn symbol with two C names across the units
#     (C.Linked.WF.noreturnNames): f declared noreturn in one unit, r
#     defined with the assembler name f in the other. GCC compiles r's
#     return, which the model would make undefined, so the link is
#     refused, by the driver's link check and by the image replay; the
#     pair without the attribute links.
printf '__attribute__((noreturn)) int f(void);\nvoid use_f(int b) { if (b) f(); }\n' > "$out/stage/nra.c"
printf 'int r(void) __asm__("f");\nint r(void) { return 4; }\nint main(void) { return r() != 4; }\n' > "$out/stage/nrb.c"
sed 's/__attribute__((noreturn)) //' "$out/stage/nra.c" > "$out/stage/nrc.c"
nr_msg="the symbol 'f' has two C names in the linked units, 'f', declared _Noreturn (or noreturn), and 'r' ("
if "$cc" -fvcc-require-image-check "$out/stage/nra.c" "$out/stage/nrb.c" -o "$out/stage/nrab" 2>"$out/stage.err"; then
  fail "delivery: a noreturn symbol with two C names across units must not pass the check"
elif grep -qF -- "$nr_msg" "$out/stage.err" && [ ! -e "$out/stage/nrab" ]; then
  pass "delivery: a noreturn symbol with two C names across units is refused (C.Linked.WF.noreturnNames)"
else fail "delivery: noreturn two names: $(head -3 "$out/stage.err")"; fi
rm -f "$out/stage/nrab-ld"
if ! { "$cc" -c "$out/stage/nra.c" -o "$out/stage/nra.o" && "$cc" -c "$out/stage/nrb.c" -o "$out/stage/nrb.o" \
  && ld -static --emit-relocs "$out/start.o" "$out/stage/nra.o" "$out/stage/nrb.o" -o "$out/stage/nrab-ld"; } 2>"$out/stage.err"; then
  fail "--check-image noreturn two names: the image's setup failed: $(head -3 "$out/stage.err")"
elif "$cc" --check-image="$out/stage/nrab-ld" --c-unit="$out/stage/nra.c" --c-unit="$out/stage/nrb.c" 2>"$out/stage.err"; then
  fail "--check-image: a noreturn symbol with two C names across units must be refused"
else head -1 "$out/stage.err" | has -F -- "the linked image does not match the model" \
  && sed -n 2p "$out/stage.err" | has -F -- "$nr_msg" && pass "--check-image: a noreturn symbol with two C names across units is refused, for that reason first" \
  || fail "--check-image noreturn two names: $(head -3 "$out/stage.err")"; fi
"$cc" -fvcc-require-image-check "$out/stage/nrc.c" "$out/stage/nrb.c" -o "$out/stage/nrcb" 2>"$out/stage.err" \
  && [ ! -s "$out/stage.err" ] && "$out/stage/nrcb" \
  && pass "delivery: the same two-name pair without noreturn links, checked, and runs" \
  || fail "delivery: two names without noreturn: $(head -3 "$out/stage.err")"
#     One C name across units (6.2.2p2, 6.7.4p8): a noreturn prototype of
#     stop in one unit, an unmarked definition of stop that does not
#     return in the other, links, checked, and runs.
printf '__attribute__((noreturn)) void stop(int);\nint main(void) { stop(3); return 1; }\n' > "$out/stage/nrd.c"
printf '#include <stdlib.h>\nvoid stop(int c) { exit(c - 3); }\n' > "$out/stage/nre.c"
"$cc" -fvcc-require-image-check "$out/stage/nrd.c" "$out/stage/nre.c" -o "$out/stage/nrde" 2>"$out/stage.err" \
  && [ ! -s "$out/stage.err" ] && "$out/stage/nrde" \
  && pass "delivery: a noreturn prototype and another unit's unmarked definition of the same name link, checked, and run" \
  || fail "delivery: noreturn same name across units: $(head -3 "$out/stage.err")"
#     Opposing link flags: the last wins, so these links are checked.
#     The ELF type is the last code-model flag's.
for flags in "-pie -no-pie:EXEC" "-no-pie -pie:DYN" "-Wl,-z,lazy,-z,now:$host_kind"; do
  kind=${flags##*:}; flags=${flags%:*}
  # shellcheck disable=SC2086
  "$cc" -fvcc-require-image-check $flags "$fx/a.c" "$fx/b.c" -o "$out/stage/opp" 2>"$out/stage.err" && [ ! -s "$out/stage.err" ] \
    && LC_ALL=C readelf -h "$out/stage/opp" > "$out/stage/opp.h" && grep -q "Type: *$kind" "$out/stage/opp.h" \
    && check_run "link flags '$flags': the effective (last) one wins ($kind), the image checked" "$out/stage/opp" \
    || fail "link flags '$flags': not a checked $kind link: $(head -3 "$out/stage.err")"
done
#     A partial link (-r) of C: an object, no startup code and no check.
if "$cc" -fvcc-require-image-check -r "$fx/a.c" "$fx/b.c" -o "$out/stage/comb.o" 2>"$out/stage.err" \
   && readelf -h "$out/stage/comb.o" 2>/dev/null | has "Type: *REL" && ! nm "$out/stage/comb.o" | has " _start$"; then
  gcc "$out/stage/comb.o" -o "$out/stage/comb" && check_run "-r of C: a relocatable object (unchecked), linked by gcc, runs" "$out/stage/comb"
else fail "-r of C: $(head -3 "$out/stage.err")"; fi
#     Separate links (#57): the final link of that partial object alone
#     is checked by the driver, from the unit records lean-cc's objects
#     carry (docs/DRIVER.md, *Checking separate links*): it links under
#     -fvcc-require-image-check, and a disassembler that cannot run fails
#     it (so the check runs), publishing nothing.
sep_checked() {  # NAME OUT ARGS...: the separate link ARGS is checked
  # (with SEP_SECS set, the run is bounded by that many seconds, check_run's SECS)
  local name=$1 o=$2; shift 2
  if VCC_OBJDUMP=/nonexistent/objdump "$cc" -fvcc-require-image-check "$@" -o "$o" 2>"$out/stage.err"; then
    fail "separate link: $name: the check did not run (it passed with no disassembler)"
  elif grep -q "independent disassembler" "$out/stage.err" && [ ! -e "$o" ]; then
    "$cc" -fvcc-require-image-check "$@" -o "$o" 2>"$out/stage.err" && [ ! -s "$out/stage.err" ] \
      && check_run "separate link: $name is checked from its unit records (and refused when the check cannot run)" "$o" ${SEP_SECS:-} \
      || fail "separate link: $name: $(head -3 "$out/stage.err")"
  else fail "separate link: $name: $(head -3 "$out/stage.err")"; fi
}
sep_checked "a lean-cc -r object alone" "$out/stage/comb-app" "$out/stage/comb.o"
rm -f "$out/stage/libvccfoo.a"
if ar rcs "$out/stage/libvccfoo.a" "$out/stage/comb.o"; then
  sep_checked "an -l archive alone" "$out/stage/lib-app" -L"$out/stage" -lvccfoo
else fail "delivery: ar of the partial object"; fi
#     A final link with no unit record (a gcc object alone) is still
#     refused under -fvcc-require-image-check, before anything runs; without
#     the flag it links, with a note (PR 21's ninth and tenth reviews).
gcc -c "$fx/a.c" -o "$out/stage/gcc-a.o" && gcc -c "$fx/b.c" -o "$out/stage/gcc-b.o"
if VCC_OBJDUMP=/nonexistent/objdump "$cc" -fvcc-require-image-check "$out/stage/gcc-a.o" "$out/stage/gcc-b.o" -o "$out/stage/gcc-app" 2>"$out/stage.err"; then
  fail "delivery: a final link with no lean-cc unit must be refused under -fvcc-require-image-check"
elif grep -q "a link of an executable with no C compiled in this invocation" "$out/stage.err" && [ ! -e "$out/stage/gcc-app" ]; then
  pass "delivery: a final link with no lean-cc unit (gcc objects) is refused under -fvcc-require-image-check"
else fail "delivery: gcc-object link: $(head -3 "$out/stage.err")"; fi
"$cc" "$out/stage/gcc-a.o" "$out/stage/gcc-b.o" -o "$out/stage/gcc-app" 2>"$out/stage.err" \
  && grep -q "note: .*gcc-app: the linked-image check was not run: a link of an executable with no C" "$out/stage.err" \
  && check_run "delivery: a final link with no lean-cc unit links, with a note that it is not checked" "$out/stage/gcc-app" \
  || fail "delivery: gcc-object link without the flag: $(head -3 "$out/stage.err")"
mkdir -p "$out/stage/asm"
if (cd "$out/stage/asm" && "$cc" -S "$fx/a.c" "$fx/b.c" 2>"$out/stage.err") && [ -s "$out/stage/asm/a.s" ] && [ -s "$out/stage/asm/b.s" ]; then
  sep_checked "lean-cc -S assembly alone" "$out/stage/asm-app" "$out/stage/asm/a.s" "$out/stage/asm/b.s"
  "$cc" -fvcc-require-image-check -c "$out/stage/asm/a.s" -o "$out/stage/asm/a.o" 2>"$out/stage.err" \
    && "$cc" -fvcc-require-image-check -r "$out/stage/asm/a.s" "$out/stage/asm/b.s" -o "$out/stage/asm/ab.o" 2>>"$out/stage.err" \
    && "$cc" -fvcc-require-image-check -dumpversion > /dev/null 2>>"$out/stage.err" \
    && "$cc" -fvcc-require-image-check -print-prog-name=ld -L"$out/stage" -lvccfoo > /dev/null 2>>"$out/stage.err" \
    && pass "delivery: -c, -r and the queries still work under -fvcc-require-image-check" \
    || fail "delivery: -c/-r/queries under -fvcc-require-image-check: $(head -3 "$out/stage.err")"
else fail "delivery: lean-cc -S of the fixtures: $(head -3 "$out/stage.err")"; fi
#     Separate links (#57; docs/DRIVER.md, *Checking separate links*):
#     objects compiled one by one, in another directory with a relative
#     -I, then linked: checked from their records.
sl="$out/stage/sep"; mkdir -p "$sl/src/inc"
{ echo "#include \"h.h\""; cat "$fx/a.c"; } > "$sl/src/a.c"; cp "$fx/b.c" "$sl/src/"; echo '/* empty header */' > "$sl/src/inc/h.h"
(cd "$sl/src" && "$cc" -c -Iinc a.c -o ../a.o && "$cc" -c -Iinc b.c -o ../b.o) 2>"$out/stage.err" \
  || fail "separate link: the compiles in another directory: $(head -3 "$out/stage.err")"
readelf -SW "$sl/a.o" 2>/dev/null | has "\.note\.vcc\.unit *NOTE" \
  && pass "separate link: an object of lean-cc -c carries its unit record (.note.vcc.unit)" || fail "separate link: no .note.vcc.unit in a.o"
sep_checked "objects compiled elsewhere, with a relative -I" "$sl/app" "$sl/a.o" "$sl/b.o"
"$cc" --check-image="$sl/app" 2>"$out/stage.err" \
  && pass "separate link: --check-image=FILE alone checks the image against its records" || fail "--check-image from records: $(head -3 "$out/stage.err")"
#     The optimisation level (docs/DRIVER.md, *Code-generation settings*;
#     docs/design/OPT.md, *Separate links replay the level*): at -O0 the
#     scaled index of p[i] is an imul and an add, at -O1 one indexed lea
#     (`Rules.opt`'s ptrAddLea). Units compiled at different levels link,
#     the link is checked from records that replay each unit at its own
#     level, and --check-image takes a level per --c-unit. Every run of a
#     compiled program has a deadline (`timeout 60`).
lv="$out/stage/lvl"; mkdir -p "$lv"
printf 'long at_a(long *p, long i) { return p[i]; }\n' > "$lv/a.c"
printf 'long at_a(long *p, long i);\nlong at_b(long *p, long i) { return p[i]; }\nlong v[3] = { 1, 2, 3 };\nint main(void) {\n  long *q = v;\n  long r = at_a(v, 1);\n  return r + at_b(v, 2) + q[r] == 8 ? 0 : 1;\n}\n' > "$lv/b.c"
idx='lea (%[a-z0-9]*,%[a-z0-9]*,8)'
lvl_s() {  # FILE.s LEVEL: the assembly is that level's (imul at -O0, the indexed lea at -O1)
  case $2 in
    O0) grep -q imulq "$1" && ! grep -q "$idx" "$1" ;;
    *) grep -q "$idx" "$1" && ! grep -q imulq "$1" ;;
  esac
}
if "$cc" -O0 -S "$lv/a.c" -o "$lv/a0.s" && "$cc" -O1 -S "$lv/a.c" -o "$lv/a1.s" && lvl_s "$lv/a0.s" O0 && lvl_s "$lv/a1.s" O1; then
  pass "level: -O0 selects no optional rule (an imulq and no indexed lea), -O1 the indexed lea (and no imulq)"
else fail "level: -O0 and -O1 of p[i] do not differ as expected"; fi
#     The aliases: -O is -O1, no level is -O0, and every nonzero level
#     selects the optional rules (-O2, -O3, -Os, -Og); the last level given wins.
lok=1
for l in O O2 O3 Os Og; do "$cc" -$l -S "$lv/a.c" -o "$lv/a-$l.s" && lvl_s "$lv/a-$l.s" O1 || lok=0; done
"$cc" -S "$lv/a.c" -o "$lv/a-none.s" && lvl_s "$lv/a-none.s" O0 || lok=0
"$cc" -O1 -O0 -S "$lv/a.c" -o "$lv/a-10.s" && lvl_s "$lv/a-10.s" O0 && "$cc" -O0 -O2 -S "$lv/a.c" -o "$lv/a-02.s" && lvl_s "$lv/a-02.s" O1 || lok=0
[ $lok = 1 ] && pass "level: -O is -O1, -O2/-O3/-Os/-Og select the optional rules, no level is -O0, the last level wins" || fail "level: the aliases or the default level"
#     --emit-c-unit takes the level.
"$cc" --emit-c-unit="$lv/a.c" -O0 -o "$lv/e0.s" && "$cc" --emit-c-unit="$lv/a.c" -O1 -o "$lv/e1.s" && lvl_s "$lv/e0.s" O0 && lvl_s "$lv/e1.s" O1 \
  && pass "level: --emit-c-unit -O0 and -O1 emit each level's code" || fail "level: --emit-c-unit with a level"
#     And all of it: each standalone output is the same level's -S text up
#     to its unit note, and carries no note itself.
before_note() {  # the -S text before its note, less the blank line `noteAsm` opens with
  sed '/^\t\.section \.note\.vcc\.unit/,$d' "$1" | sed '${/^$/d}'
}
eok=1
for l in 0 1; do
  grep -qF '.note.vcc.unit' "$lv/a$l.s" && ! grep -qF '.note.vcc.unit' "$lv/e$l.s" \
    && cmp -s <(before_note "$lv/a$l.s") "$lv/e$l.s" || eok=0
done
[ $eok = 1 ] && pass "level: --emit-c-unit -O0 and -O1 print exactly the -S text of that level before its unit note, with no note" \
  || fail "level: --emit-c-unit at -O0 or -O1 differs from the -S text of that level before its note (or carries a note)"
"$cc" --emit-c-unit="$lv/a.c" -o "$lv/en.s" && lvl_s "$lv/en.s" O0 && "$cc" --emit-c-unit="$lv/a.c" -O -o "$lv/eo.s" && lvl_s "$lv/eo.s" O1 \
  && rm -f "$lv/e4.s" && ! "$cc" --emit-c-unit="$lv/a.c" -O4 -o "$lv/e4.s" 2>/dev/null && [ ! -e "$lv/e4.s" ] \
  && pass "level: --emit-c-unit with no level is -O0, -O is -O1, and -O4 is refused" || fail "level: --emit-c-unit's default level, -O or -O4"
#     Compare-and-branch (OPT.md B3): a branch whose condition is a
#     comparison (a switch with no case label tests its value against
#     itself) is selected as the comparison and a branch on its own
#     condition at -O1: in f, a cmpl straight before the cmovne that
#     picks the target (before B2 a branch is emitted through a cmov), and
#     no setcc. At -O0 it is the baseline: the comparison's sete, then a
#     compare of that 0/1 value with 0 and a cmove. The program runs alike
#     at both levels.
printf 'int f(int a) {\n  switch (a) { default: return a + 3; }\n}\nint main(void) { return f(4) == 7 ? 0 : 1; }\n' > "$lv/cb.c"
fn_f() {  # FILE.s OUT: f's lines (from its label to main's) into OUT, which must not be empty
  awk '/^f:/{p=1;next} /^main:/{p=0} p' "$1" > "$2" && [ -s "$2" ]
}
#     cmp_then FILE CMOV: some cmpl is followed, on the next assembly line,
#     by CMOV (an extended regular expression for the whole mnemonic)
cmp_then() {
  awk -v c="^($2)\$" '$1 == "cmpl" {k=1; next} k && $1 ~ c {f=1} {k=0} END {exit !f}' "$1"
}
if "$cc" -O0 -S "$lv/cb.c" -o "$lv/cb0.s" && "$cc" -O1 -S "$lv/cb.c" -o "$lv/cb1.s" \
   && fn_f "$lv/cb0.s" "$lv/cb0.f" && fn_f "$lv/cb1.s" "$lv/cb1.f" \
   && grep -qE '^[[:space:]]+sete ' "$lv/cb0.f" && cmp_then "$lv/cb0.f" cmove \
   && ! grep -qE '^[[:space:]]+set[a-z]+ ' "$lv/cb1.f" && cmp_then "$lv/cb1.f" cmovne \
   && "$cc" -O0 "$lv/cb.c" -o "$lv/cb0" && timeout --kill-after=10 60 "$lv/cb0" \
   && "$cc" -O1 "$lv/cb.c" -o "$lv/cb1" && timeout --kill-after=10 60 "$lv/cb1"; then
  pass "level: a branch on a comparison is a sete, a compare with 0 and a cmove at -O0, and at -O1 the compare and a cmovne on its condition with no setcc; both run"
else fail "level: compare-and-branch at -O1 (or the -O0 baseline) of a branch on a comparison"; fi
#     The pass (PR 2b-ii): `if (a < b)` is lowered as `x := a < b` and a
#     branch on x; at -O1 the comparison is substituted into the branch, so
#     f has no setcc and its cmpl is followed by the cmov on the
#     comparison's condition (on the next assembly line). At -O0 the setl
#     is there. Both run.
#     main also runs signed operands across the sign bit, an equality (e)
#     and unsigned operands with the high bit set (u); the emitter places u
#     and e before main, so fn_f's no-setcc check covers them too.
printf 'int f(int a, int b) {\n  if (a < b) return 1;\n  return 2;\n}\nint u(unsigned a, unsigned b);\nint e(int a, int b);\nint main(void) {\n  return f(1, 2) == 1 && f(3, 2) == 2 && f(-5, 2) == 1 && f(2, -5) == 2 && f(-2147483647 - 1, 0) == 1\n    && u(2147483648u, 1u) == 1 && u(1u, 2147483648u) == 2 && u(4294967295u, 4294967295u) == 1\n    && e(-1, -1) == 1 && e(-1, 1) == 2 ? 0 : 1;\n}\nint u(unsigned a, unsigned b) {\n  if (a >= b) return 1;\n  return 2;\n}\nint e(int a, int b) {\n  if (a == b) return 1;\n  return 2;\n}\n' > "$lv/cbp.c"
if "$cc" -O0 -S "$lv/cbp.c" -o "$lv/cbp0.s" && "$cc" -O1 -S "$lv/cbp.c" -o "$lv/cbp1.s" \
   && fn_f "$lv/cbp0.s" "$lv/cbp0.f" && fn_f "$lv/cbp1.s" "$lv/cbp1.f" \
   && grep -qE '^[[:space:]]+setl ' "$lv/cbp0.f" \
   && ! grep -qE '^[[:space:]]+set[a-z]+ ' "$lv/cbp1.f" && cmp_then "$lv/cbp1.f" 'cmov(l|ge)' \
   && "$cc" -O0 "$lv/cbp.c" -o "$lv/cbp0" && timeout --kill-after=10 60 "$lv/cbp0" \
   && "$cc" -O1 "$lv/cbp.c" -o "$lv/cbp1" && timeout --kill-after=10 60 "$lv/cbp1"; then
  pass "level: if (a < b) is a setl at -O0, and at -O1 a cmpl and a cmov on its condition with no setcc; both run"
else fail "level: compare-and-branch of if (a < b) at -O1 (or its -O0 baseline)"; fi
#     GCC's level macros (OPT.md F2): the frontend's predefined macros do
#     not depend on the level, so a unit branching on them elaborates alike.
printf 'int main(void) {\n  int r = 0;\n#ifdef __OPTIMIZE__\n  r = r | 1;\n#endif\n#ifdef __OPTIMIZE_SIZE__\n  r = r | 2;\n#endif\n#ifdef __NO_INLINE__\n  r = r | 4;\n#endif\n  return r;\n}\n' > "$lv/mac.c"
#     The frontend's defaults: __NO_INLINE__ defined, __OPTIMIZE__ and
#     __OPTIMIZE_SIZE__ not (status 4), at every level; -D still overrides.
mac_ok=1
for l in O0 O1 O2 O3 Os Og; do
  if "$cc" -$l "$lv/mac.c" -o "$lv/mac-$l"; then timeout --kill-after=10 60 "$lv/mac-$l"; r=$?; [ $r = 4 ] || { mac_ok=0; fail "level: the level macros at -$l give status $r, not 4"; }
  else mac_ok=0; fail "level: the macro fixture does not compile at -$l"; fi
done
"$cc" -O2 -D__OPTIMIZE__ "$lv/mac.c" -o "$lv/mac-d" && { timeout --kill-after=10 60 "$lv/mac-d"; r=$?; [ $r = 5 ]; } || { mac_ok=0; fail "level: -D__OPTIMIZE__ does not override the default"; }
"$cc" -O2 -U__NO_INLINE__ "$lv/mac.c" -o "$lv/mac-u" && { timeout --kill-after=10 60 "$lv/mac-u"; r=$?; [ $r = 0 ]; } || { mac_ok=0; fail "level: -U__NO_INLINE__ does not override the default"; }
[ $mac_ok = 1 ] && pass "level: __OPTIMIZE__ and __OPTIMIZE_SIZE__ undefined and __NO_INLINE__ defined at every level (-O0 … -Og), and -D and -U override"
lv_link() {  # NAME OUT ARGS...: the link of ARGS is checked (the check runs) and its program exits 0
  local name=$1 o=$2; shift 2
  if VCC_OBJDUMP=/nonexistent/objdump "$cc" -fvcc-require-image-check "$@" -o "$o" 2>"$out/stage.err"; then
    fail "level: $name: the check did not run"
  elif grep -q "independent disassembler" "$out/stage.err" && [ ! -e "$o" ] \
     && "$cc" -fvcc-require-image-check "$@" -o "$o" 2>"$out/stage.err" && [ ! -s "$out/stage.err" ] && timeout --kill-after=10 60 "$o"; then
    pass "level: $name, checked"
  else fail "level: $name: $(head -3 "$out/stage.err")"; fi
}
#     check_lv NAME EXPECT IMAGE ARGS...: --check-image=IMAGE ARGS passes
#     (EXPECT ok) or fails on the model (EXPECT mismatch).
check_lv() {
  local name=$1 want=$2 img=$3; shift 3
  if "$cc" --check-image="$img" "$@" 2>"$out/stage.err"; then
    [ "$want" = ok ] && pass "level: $name" || fail "level: $name: accepted"
  elif [ "$want" = mismatch ] && grep -q "the linked image does not match the model" "$out/stage.err"; then pass "level: $name"
  else fail "level: $name: $(head -3 "$out/stage.err")"; fi
}
#     Compare-and-branch per unit: each unit's zero-fill loop (the rest of
#     `int z[40] = {k}`, C17 6.7.9p21) branches on a comparison, so it is
#     selected by each unit's own level; links in both orders are checked
#     from the records, each replayed at its unit's level.
printf 'int za(int k, int i) {\n  int z[40] = {k};\n  return z[i];\n}\n' > "$lv/cba.c"
printf 'int za(int k, int i);\nint zb(int k, int i) {\n  int z[40] = {k};\n  return z[i];\n}\nint main(void) {\n  return za(3, 0) + zb(4, 0) + za(5, 39) + zb(6, 20) == 7 ? 0 : 1;\n}\n' > "$lv/cbb.c"
if "$cc" -O0 -c "$lv/cba.c" -o "$lv/cba0.o" 2>"$out/stage.err" && "$cc" -O1 -c "$lv/cbb.c" -o "$lv/cbb1.o" 2>>"$out/stage.err" \
   && "$cc" -O1 -c "$lv/cba.c" -o "$lv/cba1.o" 2>>"$out/stage.err" && "$cc" -O0 -c "$lv/cbb.c" -o "$lv/cbb0.o" 2>>"$out/stage.err"; then
  lv_link "compare-and-branch: an -O0 and an -O1 unit with zero-fill loops" "$lv/cb01" "$lv/cba0.o" "$lv/cbb1.o"
  lv_link "compare-and-branch: an -O1 and an -O0 unit with zero-fill loops" "$lv/cb10" "$lv/cba1.o" "$lv/cbb0.o"
  check_lv "compare-and-branch: --check-image replays each zero-fill unit at its level" ok "$lv/cb01"
  check_lv "compare-and-branch: --check-image of the other order" ok "$lv/cb10"
else fail "level: compare-and-branch: the zero-fill units do not compile: $(head -3 "$out/stage.err")"; fi
if "$cc" -O0 -c "$lv/a.c" -o "$lv/a0.o" 2>"$out/stage.err" && "$cc" -O1 -c "$lv/b.c" -o "$lv/b1.o" 2>>"$out/stage.err" \
   && "$cc" -O1 -c "$lv/a.c" -o "$lv/a1.o" 2>>"$out/stage.err" && "$cc" -O0 -c "$lv/b.c" -o "$lv/b0.o" 2>>"$out/stage.err"; then
  lv_link "an -O0 object and an -O1 object, replayed from their records at each unit's level" "$lv/app01" "$lv/a0.o" "$lv/b1.o"
  lv_link "an -O1 object and an -O0 object" "$lv/app10" "$lv/a1.o" "$lv/b0.o"
  #   One invocation that compiles one unit (-O1) and replays another (-O0).
  lv_link "an -O0 object linked with a source compiled at -O1 in the same invocation" "$lv/app0c" -O1 "$lv/a0.o" "$lv/b.c"
  check_lv "--check-image from records replays each record at its level" ok "$lv/app01"
  check_lv "the same-invocation link checks against a at -O0 and b at -O1" ok "$lv/app0c" -O0 --c-unit="$lv/a.c" -O1 --c-unit="$lv/b.c"
  #   The published image's notes: a's (from a0.o) names O0 and b's,
  #   written by the link that compiled it, O1 (field 10 of each
  #   vcc-unit-10 descriptor; -O1 and -O2 select the same rules, so the
  #   replay alone does not tell them apart).
  python3 -I -c 'import os, sys
b = open(sys.argv[1], "rb").read()
lv = {}
i = b.find(b"vcc-unit-10\0")
while i >= 0:
    fs = b[i:].split(b"\0")
    lv[os.path.basename(fs[1]).decode()] = fs[10].decode()
    i = b.find(b"vcc-unit-10\0", i + 1)
assert lv == {"a.c": "O0", "b.c": "O1"}, lv' "$lv/app0c" 2>"$out/stage.err" \
    && pass "level: the same-invocation link's notes name a at O0 and b at O1" \
    || fail "level: the same-invocation link's notes: $(tail -1 "$out/stage.err")"
  #   And from the published image's records alone: b's note, written by
  #   the link that compiled it, names -O1 (a note at -O0 would fail).
  check_lv "--check-image of the same-invocation link from its records alone replays b at -O1" ok "$lv/app0c"
  #   Recordless images (the unit notes removed): the explicit levels alone.
  for app in app01 app10; do
    if objcopy --remove-section=.note.vcc.unit "$lv/$app" "$lv/$app-n" && readelf -SW "$lv/$app-n" > "$lv/$app-n.sec" \
       && grep -q "\.text" "$lv/$app-n.sec" && ! grep -q "vcc\.unit" "$lv/$app-n.sec"; then :
    else fail "level: the unit notes of $app are not removed (or its sections not read)"; fi
  done
  check_lv "a recordless image of a at -O0 and b at -O1 checks with -O0 a.c -O1 b.c" ok "$lv/app01-n" -O0 --c-unit="$lv/a.c" -O1 --c-unit="$lv/b.c"
  #   The frontend options reach the nonzero-level compile too: d.c's
  #   code depends on a shared -DK=1 (and is compiled at -O1), so its
  #   recordless image checks with -DK=1 and fails on the model with -DK=2.
  printf 'long at_d(long *p, long i) { return p[i + K]; }\n' > "$lv/d.c"
  #   (e.c does not depend on K, so the -DK=2 mismatch is d.c's
  #   recompile; w has four elements, so K=2's w[3] is in bounds.)
  printf 'long at_d(long *p, long i);\nlong w[4] = { 1, 2, 3, 4 };\nint main(void) { return at_d(w, 1) == 3 ? 0 : 1; }\n' > "$lv/e.c"
  if "$cc" -DK=1 -O0 -c "$lv/e.c" -o "$lv/e0.o" 2>"$out/stage.err" && "$cc" -DK=1 -O1 -c "$lv/d.c" -o "$lv/d1.o" 2>>"$out/stage.err" \
     && "$cc" -fvcc-require-image-check "$lv/e0.o" "$lv/d1.o" -o "$lv/appde" 2>>"$out/stage.err" && timeout --kill-after=10 60 "$lv/appde" \
     && objcopy --remove-section=.note.vcc.unit "$lv/appde" "$lv/appde-n"; then
    check_lv "a recordless image of e at -O0 and d at -O1, both under -DK=1, checks with -DK=1 -O0 e.c -O1 d.c" ok "$lv/appde-n" -DK=1 -O0 --c-unit="$lv/e.c" -O1 --c-unit="$lv/d.c"
    check_lv "the same image fails on the model with -DK=2 (only the -O1 unit, d.c, depends on K)" mismatch "$lv/appde-n" -DK=2 -O0 --c-unit="$lv/e.c" -O1 --c-unit="$lv/d.c"
  else fail "level: the -DK=1 mixed-level fixture: $(head -3 "$out/stage.err")"; fi
  #   The PIC-only model at a nonzero level: pc1.c, whose code depends on
  #   __PIC__ (2 under -fPIC, so p[i]) and which calls its own function
  #   (an alias call under pic), at -fPIC -O1, with pm.c at -fPIC -O0.
  printf '#ifdef __PIC__\n#define PK __PIC__\n#else\n#define PK 0\n#endif\nlong at(long *p, long i) { return p[i + PK - 2]; }\nlong use(long *p, long i) { return at(p, i); }\n' > "$lv/pc1.c"
  printf 'long use(long *p, long i);\nlong w[4] = { 1, 2, 3, 4 };\nint main(void) { return use(w, 1) == 2 ? 0 : 1; }\n' > "$lv/pm.c"
  #   Standalone emission at -fPIC -O1: the -S text before its note, with
  #   the alias call, and not the -fPIC -O0 text.
  if "$cc" -fPIC -O1 -S "$lv/pc1.c" -o "$lv/pc1.s" 2>"$out/stage.err" && "$cc" --emit-c-unit="$lv/pc1.c" -fPIC -O1 -o "$lv/pce1.s" 2>>"$out/stage.err" \
     && "$cc" --emit-c-unit="$lv/pc1.c" -fPIC -O0 -o "$lv/pce0.s" 2>>"$out/stage.err" \
     && cmp -s <(before_note "$lv/pc1.s") "$lv/pce1.s" && has -E '^	call[ 	]+\.Lv[^ ]*_a$' < "$lv/pce1.s" && ! cmp -s "$lv/pce0.s" "$lv/pce1.s"; then
    pass "level: --emit-c-unit -fPIC -O1 prints the -fPIC -O1 -S text before its note (an alias call), not the -fPIC -O0 one"
  else fail "level: --emit-c-unit -fPIC -O1: $(head -3 "$out/stage.err")"; fi
  if "$cc" -fPIC -O1 -c "$lv/pc1.c" -o "$lv/pc1.o" 2>"$out/stage.err" && "$cc" -fPIC -O0 -c "$lv/pm.c" -o "$lv/pm0.o" 2>>"$out/stage.err"; then
    lv_link "a -fPIC -O0 object and a -fPIC -O1 object" "$lv/apppc" "$lv/pm0.o" "$lv/pc1.o"
    check_lv "--check-image of the -fPIC mixed-level link from its records (pic at O0 and at O1)" ok "$lv/apppc"
    if objcopy --remove-section=.note.vcc.unit "$lv/apppc" "$lv/apppc-n"; then
      check_lv "its recordless image checks with -fPIC -O0 pm.c -O1 pc1.c" ok "$lv/apppc-n" -fPIC -O0 --c-unit="$lv/pm.c" -O1 --c-unit="$lv/pc1.c"
      check_lv "and fails on the model with pc1.c at -O0 (the level)" mismatch "$lv/apppc-n" -fPIC -O0 --c-unit="$lv/pm.c" -O0 --c-unit="$lv/pc1.c"
      check_lv "and with -fno-pie (the PIC model: no alias, another PK)" mismatch "$lv/apppc-n" -fno-pie -O0 --c-unit="$lv/pm.c" -O1 --c-unit="$lv/pc1.c"
    else fail "level: the unit notes of apppc are not removed"; fi
  else fail "level: the -fPIC mixed-level objects: $(head -3 "$out/stage.err")"; fi
  check_lv "a recordless image of a at -O1 and b at -O0 checks with -O1 a.c -O0 b.c (an explicit -O0 resets the level)" ok "$lv/app10-n" -O1 --c-unit="$lv/a.c" -O0 --c-unit="$lv/b.c"
  check_lv "the level persists over --c-units: -O1 a.c b.c fails on the model (b is -O0 there)" mismatch "$lv/app10-n" -O1 --c-unit="$lv/a.c" --c-unit="$lv/b.c"
  check_lv "a at the wrong level alone fails on the model" mismatch "$lv/app01-n" -O1 --c-unit="$lv/a.c" -O1 --c-unit="$lv/b.c"
  check_lv "b at the wrong level alone fails on the model" mismatch "$lv/app01-n" -O0 --c-unit="$lv/a.c" -O0 --c-unit="$lv/b.c"
  check_lv "no level before the first --c-unit is -O0" ok "$lv/app01-n" --c-unit="$lv/a.c" -O1 --c-unit="$lv/b.c"
  check_lv "of consecutive levels the last applies: -O1 -O0 a.c -O0 -O1 b.c" ok "$lv/app01-n" -O1 -O0 --c-unit="$lv/a.c" -O0 -O1 --c-unit="$lv/b.c"
  for l in O O1 O2 O3 Os Og; do
    check_lv "-$l before a --c-unit compiled at -O1 checks it" ok "$lv/app10-n" -$l --c-unit="$lv/a.c" -O0 --c-unit="$lv/b.c"
  done
  "$cc" --check-image="$lv/app01" --c-unit="$lv/a.c" --c-unit="$lv/b.c" -O1 2>"$out/stage.err" && fail "level: a level after the last --c-unit must be refused" \
    || { grep -q "applies to the --c-unit options after it" "$out/stage.err" && pass "level: a level with no --c-unit after it is refused" \
      || fail "level: trailing level: $(head -3 "$out/stage.err")"; }
  #   A level with no --c-unit at all is refused too, on an image its
  #   records check without it (the control), not ignored by the replay.
  if "$cc" --check-image="$lv/app01" 2>"$out/stage.err"; then
    "$cc" --check-image="$lv/app01" -O1 2>"$out/stage.err" && fail "level: a level with no --c-unit must be refused" \
      || { grep -q "applies to the --c-unit options after it" "$out/stage.err" && pass "level: a level with no --c-unit at all is refused, on an image its records check" \
        || fail "level: level without --c-unit: $(head -3 "$out/stage.err")"; }
  else fail "level: the control check of app01 from its records: $(head -3 "$out/stage.err")"; fi
  #   A level spelling lean-cc does not take (-O4, -Ofast, -O01) is refused
  #   as an option, not read as -O0, on an image that the right levels check.
  for l in -O4 -Ofast -O01; do
    "$cc" --check-image="$lv/app01-n" "$l" --c-unit="$lv/a.c" -O1 --c-unit="$lv/b.c" 2>"$out/stage.err" && fail "level: --check-image $l must be refused" \
      || { grep -q "'$l' is not an option of --check-image" "$out/stage.err" && pass "level: --check-image refuses the level spelling $l" \
        || fail "level: --check-image $l: $(head -3 "$out/stage.err")"; }
  done
else fail "level: the compiles at -O0 and -O1: $(head -3 "$out/stage.err")"; fi
#     The level and the PIE level together: a at -O1 -fPIE (PIE level 2)
#     and b at -O0 -fpie (level 1), each branching on __PIE__ (so a replay
#     at another PIE level elaborates other code) and on its level (p[i]).
#     The link is checked from the records, which replay each unit at its
#     own level and PIE level.
printf '#if __PIE__ == 2\nlong at_a(long *p, long i) { return p[i]; }\n#else\nlong at_a(long *p, long i) { return p[i] + 100; }\n#endif\n' > "$lv/pa.c"
printf 'long at_a(long *p, long i);\n#if __PIE__ == 1\nlong at_b(long *p, long i) { return p[i]; }\n#else\nlong at_b(long *p, long i) { return p[i] + 100; }\n#endif\nlong v[3] = { 1, 2, 3 };\nint main(void) { return at_a(v, 1) + at_b(v, 2) == 5 ? 0 : 1; }\n' > "$lv/pb.c"
if "$cc" -O1 -fPIE -c "$lv/pa.c" -o "$lv/pa.o" 2>"$out/stage.err" && "$cc" -O0 -fpie -c "$lv/pb.c" -o "$lv/pb.o" 2>>"$out/stage.err" \
   && "$cc" -O1 -fPIE -S "$lv/pa.c" -o "$lv/pa.s" && lvl_s "$lv/pa.s" O1 && "$cc" -O0 -fpie -S "$lv/pb.c" -o "$lv/pb.s" && lvl_s "$lv/pb.s" O0; then
  lv_link "a at -O1 -fPIE and b at -O0 -fpie, replayed from their records at each unit's level and PIE level" "$lv/appp" "$lv/pa.o" "$lv/pb.o"
  check_lv "--check-image replays a at -O1, PIE level 2 and b at -O0, PIE level 1" ok "$lv/appp"
else fail "level: the compiles at -O1 -fPIE and -O0 -fpie: $(head -3 "$out/stage.err")"; fi
#     Level 0 and a nonzero PIE level (the .nonPic and .pie code models)
#     with different levels: a at -O1 -fno-pie, b at -O0 -fpie, linked
#     -no-pie (the link mode of a non-PIC unit), checked from the records.
printf '#ifndef __PIE__\nlong at_a(long *p, long i) { return p[i]; }\n#else\nlong at_a(long *p, long i) { return p[i] + 100; }\n#endif\n' > "$lv/na.c"
if "$cc" -O1 -fno-pie -c "$lv/na.c" -o "$lv/na.o" 2>"$out/stage.err" && "$cc" -O1 -fno-pie -S "$lv/na.c" -o "$lv/na.s" && lvl_s "$lv/na.s" O1; then
  lv_link "a at -O1 -fno-pie (non-PIC) and b at -O0 -fpie (PIE), linked -no-pie, replayed at each unit's level and PIE level" "$lv/appn" -no-pie "$lv/na.o" "$lv/pb.o"
  check_lv "--check-image replays a at -O1, PIE level 0 and b at -O0, PIE level 1" ok "$lv/appn"
else fail "level: the compile at -O1 -fno-pie: $(head -3 "$out/stage.err")"; fi
#     A foreign call-in across the levels: b's main (-O1) calls a foreign
#     shim (gcc), which calls a's level-sensitive function (-O0) while
#     main is suspended; main resumes after the foreign return into its
#     own level-sensitive code (q[r], whose -S differs between the
#     levels). (The shim calls a directly: the test is of the levels,
#     not of how the call reaches a.)
printf 'long at_a(long *p, long i) { return p[i]; }\n' > "$lv/fa.c"
printf 'long shim(long *p, long i);\nlong v[3] = { 1, 2, 3 };\nint main(void) {\n  long *q = v;\n  long r = shim(v, 1);\n  r = r + q[r];\n  return r == 5 ? 0 : 1;\n}\n' > "$lv/fb.c"
printf 'long at_a(long *p, long i);\nlong shim(long *p, long i) { return at_a(p, i); }\n' > "$lv/shim.c"
if "$cc" -O0 -c "$lv/fa.c" -o "$lv/fa.o" 2>"$out/stage.err" && "$cc" -O1 -c "$lv/fb.c" -o "$lv/fb.o" 2>>"$out/stage.err" && gcc -c "$lv/shim.c" -o "$lv/shim.o" 2>>"$out/stage.err" \
   && "$cc" -O1 -S "$lv/fb.c" -o "$lv/fb1.s" && lvl_s "$lv/fb1.s" O1 && "$cc" -O0 -S "$lv/fb.c" -o "$lv/fb0.s" && lvl_s "$lv/fb0.s" O0; then
  lv_link "a foreign call-in to -O0 while an -O1 caller is suspended, which resumes after the foreign return" "$lv/appf" "$lv/fa.o" "$lv/fb.o" "$lv/shim.o"
else fail "level: the foreign call-in fixture: $(head -3 "$out/stage.err")"; fi
#     And the other way round: the foreign call-in to an -O1 callee (its
#     -S the indexed lea) while the -O0 caller is suspended.
if "$cc" -O1 -c "$lv/fa.c" -o "$lv/fa1.o" 2>"$out/stage.err" && "$cc" -O0 -c "$lv/fb.c" -o "$lv/fb0.o" 2>>"$out/stage.err" \
   && "$cc" -O1 -S "$lv/fa.c" -o "$lv/fa1.s" && lvl_s "$lv/fa1.s" O1; then
  lv_link "a foreign call-in to -O1 while an -O0 caller is suspended, which resumes after the foreign return" "$lv/appf1" "$lv/fa1.o" "$lv/fb0.o" "$lv/shim.o"
else fail "level: the reversed foreign call-in fixture: $(head -3 "$out/stage.err")"; fi
#     The micro suite (bench/micro, docs/OPTIMISATIONS.md): each program
#     compiles at -O0 and -O1 and prints what gcc -O0's build prints,
#     each run within a deadline and its output kept to one byte more
#     than the reference's: an overlong output keeps that extra byte, so
#     `cmp` fails, and a producer that keeps writing after `head` exits
#     dies of SIGPIPE, which fails the pipeline; the reference's output
#     is kept to 1 MiB.
mok=1
for p in fib sieve matmul collatz interp isort; do
  gcc -O0 -w "$root/bench/micro/$p.c" -o "$lv/$p-ref" && timeout --kill-after=10 120 "$lv/$p-ref" | head -c 1048577 > "$lv/$p.ref" \
    && [ "$(wc -c < "$lv/$p.ref")" -le 1048576 ] || { mok=0; fail "micro suite: gcc -O0 of $p (or more than 1 MiB of output)"; continue; }
  n=$(( $(wc -c < "$lv/$p.ref") + 1 ))
  for l in -O0 -O1; do
    "$cc" $l "$root/bench/micro/$p.c" -o "$lv/$p$l" 2>"$out/stage.err" && timeout --kill-after=10 120 "$lv/$p$l" | head -c "$n" > "$lv/$p$l.out" && cmp -s "$lv/$p.ref" "$lv/$p$l.out" \
      || { mok=0; fail "micro suite: $p at $l (or no output within 120 s): $(head -2 "$out/stage.err")"; }
  done
done
[ $mok = 1 ] && pass "micro suite: the six programs compile at -O0 and -O1 and print what gcc -O0's builds print"
#     The replay enters each record's directory and returns (CUnit.withRecordedCwd):
#     a link whose output path is relative, and a --check-image of it from a
#     third directory by a relative path, both still find the output and the
#     recorded sources.
mkdir -p "$sl/deep/third"
(cd "$sl" && "$cc" -fvcc-require-image-check a.o b.o -o app-rel) 2>"$out/stage.err" \
  && { "$sl/app-rel" > /dev/null; [ $? = "$exp_rc" ]; } \
  && (cd "$sl/deep/third" && "$cc" --check-image=../../app-rel) 2>>"$out/stage.err" \
  && rm -rf "$sl/deep/third/xdg" "$sl/src/xdg" \
  && (cd "$sl/deep/third" && XDG_CACHE_HOME=xdg "$cc" --check-image=../../app-rel) 2>>"$out/stage.err" \
  && [ -d "$sl/deep/third/xdg/cfrontend" ] && [ ! -e "$sl/src/xdg" ] \
  && mkdir -p "$sl/deep/third/tz/Vcc" && cp /usr/share/zoneinfo/UTC "$sl/deep/third/tz/Vcc/Zone" \
  && (cd "$sl/deep/third" && env -u SOURCE_DATE_EPOCH TZDIR=tz TZ=Vcc/Zone "$cc" --check-image=../../app-rel) 2>>"$out/stage.err" \
  && pass "separate link: a link with a relative -o, and --check-image of it from a third directory by a relative path (a relative XDG_CACHE_HOME or TZDIR is the caller's)" \
  || fail "separate link: relative -o and --check-image from a third directory: $(head -3 "$out/stage.err")"
#     A recorded directory that is gone: the replay cannot enter it and
#     refuses the link, publishing nothing (an absolute source with a
#     relative -I records the directory; the source and object stay).
mkdir -p "$sl/gone/src/inc" "$sl/gone/keep"
printf '/* empty */\n' > "$sl/gone/src/inc/h.h"
{ echo '#include "h.h"'; cat "$fx/a.c"; } > "$sl/gone/keep/a.c"
rm -f "$sl/gone/app"
if (cd "$sl/gone/src" && "$cc" -c -Iinc "$sl/gone/keep/a.c" -o "$sl/gone/a.o") 2>"$out/stage.err" \
   && rm -rf "$sl/gone/src" \
   && { "$cc" -fvcc-require-image-check "$sl/gone/a.o" "$sl/b.o" -o "$sl/gone/app" 2>"$out/stage.err"; [ $? = 1 ]; } \
   && has -F "its working directory $(cd "$sl" && pwd -P)/gone/src cannot be entered" < "$out/stage.err" && [ ! -e "$sl/gone/app" ]; then
  pass "separate link: a recorded directory that is gone is refused (cannot be entered), and nothing is published"
else fail "separate link: a gone recorded directory: $(head -3 "$out/stage.err")"; fi
#     The same for a record-only --check-image, whose replay is not the
#     link's dependency listing: an image linked while the recorded
#     directory was there (an absolute source; its relative -I unused),
#     checked after the directory is gone.
mkdir -p "$sl/gone2/src/inc" "$sl/gone2/keep"
cp "$fx/a.c" "$sl/gone2/keep/a.c"
if (cd "$sl/gone2/src" && "$cc" -c -Iinc "$sl/gone2/keep/a.c" -o "$sl/gone2/a.o") 2>"$out/stage.err" \
   && "$cc" -fvcc-require-image-check "$sl/gone2/a.o" "$sl/b.o" -o "$sl/gone2/app" 2>"$out/stage.err" \
   && rm -rf "$sl/gone2/src" \
   && { "$cc" --check-image="$sl/gone2/app" 2>"$out/stage.err"; [ $? = 1 ]; } \
   && has -F "its working directory $(cd "$sl" && pwd -P)/gone2/src cannot be entered" < "$out/stage.err"; then
  pass "separate link: --check-image of an image whose recorded directory is gone is refused (cannot be entered)"
else fail "separate link: --check-image with a gone recorded directory: $(head -3 "$out/stage.err")"; fi
#     __TIMESTAMP__ in a header (docs/DRIVER.md, *Failures*): the fixed
#     SOURCE_DATE_EPOCH is only setup (the unit names neither __DATE__ nor
#     __TIME__); it does not fix __TIMESTAMP__, which follows the
#     modification time of the file it is expanded in. Unchanged, the link is checked; after the header is
#     touched, with its bytes and the epoch the same, the replay is stale
#     and the link is refused, publishing nothing.
mkdir -p "$sl/ts/inc"
printf 'const char *vcc_ts(void) { return __TIMESTAMP__; }\n' > "$sl/ts/inc/ts.h"
printf '#include "ts.h"\n' > "$sl/ts/c.c"
touch -d '2020-01-01 00:00:00 UTC' "$sl/ts/inc/ts.h"
rm -f "$sl/ts/app" "$sl/ts/app2"
if (cd "$sl/ts" && SOURCE_DATE_EPOCH=1 TZ=UTC "$cc" -c -Iinc c.c -o c.o) 2>"$out/stage.err" \
   && (cd "$sl/ts" && SOURCE_DATE_EPOCH=1 TZ=UTC "$cc" -fvcc-require-image-check "$sl/a.o" "$sl/b.o" c.o -o app) 2>>"$out/stage.err" \
   && touch -d '2021-06-01 12:00:00 UTC' "$sl/ts/inc/ts.h" \
   && { (cd "$sl/ts" && SOURCE_DATE_EPOCH=1 TZ=UTC "$cc" -fvcc-require-image-check "$sl/a.o" "$sl/b.o" c.o -o app2) 2>"$out/stage.err"; [ $? = 1 ]; } \
   && has -F "recompiles to other assembly than its object's" < "$out/stage.err" && [ ! -e "$sl/ts/app2" ]; then
  pass "separate link: SOURCE_DATE_EPOCH does not fix __TIMESTAMP__: a header touched after the compile makes the replay stale, and the link is refused"
else fail "separate link: __TIMESTAMP__ in a touched header: $(head -3 "$out/stage.err")"; fi
#     The same header with its bytes and modification time fixed, under a
#     zone found only through the caller-relative TZDIR: the replay reads
#     the zone there even with SOURCE_DATE_EPOCH set (the link is checked;
#     a replay that ignored TZDIR would expand the placeholder), and after
#     the zone's offset changes the replay is stale and the link refused.
mkdir -p "$sl/ts/tz/Vcc"
cp /usr/share/zoneinfo/Etc/GMT-5 "$sl/ts/tz/Vcc/Zone"
touch -d '2020-01-01 00:00:00 UTC' "$sl/ts/inc/ts.h"
rm -f "$sl/ts/app3" "$sl/ts/app4"
if (cd "$sl/ts" && SOURCE_DATE_EPOCH=1 TZDIR=tz TZ=Vcc/Zone "$cc" -c -Iinc c.c -o c2.o) 2>"$out/stage.err" \
   && (cd "$sl/ts" && SOURCE_DATE_EPOCH=1 TZDIR=tz TZ=Vcc/Zone "$cc" -fvcc-require-image-check "$sl/a.o" "$sl/b.o" c2.o -o app3) 2>>"$out/stage.err" \
   && cp /usr/share/zoneinfo/Etc/GMT+3 "$sl/ts/tz/Vcc/Zone" \
   && { (cd "$sl/ts" && SOURCE_DATE_EPOCH=1 TZDIR=tz TZ=Vcc/Zone "$cc" -fvcc-require-image-check "$sl/a.o" "$sl/b.o" c2.o -o app4) 2>"$out/stage.err"; [ $? = 1 ]; } \
   && has -F "recompiles to other assembly than its object's" < "$out/stage.err" && [ ! -e "$sl/ts/app4" ]; then
  pass "separate link: __TIMESTAMP__ follows the zone of the caller-relative TZDIR at the replay: a changed zone makes the replay stale, and the link is refused"
else fail "separate link: __TIMESTAMP__ under a caller-relative TZDIR zone: $(head -3 "$out/stage.err")"; fi
#     __DATE__ and __TIME__ (Q7 PR 6; C17 6.10.8.1p1, the date and time of
#     translation): a unit that names either keeps the expansions it had in
#     its record (vcc-unit-10: fields 17 and 18), and its replay expands them
#     so, under another SOURCE_DATE_EPOCH or none: the link and a
#     --check-image of it are checked. A -D body that names one is recorded
#     too. A unit that names neither, and whose output holds no text of
#     either expansion, records neither, so its object does not depend on
#     the time it was compiled (the control, p.c, returns 7; an ordinary
#     literal spelling the compile's expansion would record the pair). A changed recorded date is stale,
#     and a vcc-unit-9 record (which has no such fields) is refused by name.
mkdir -p "$sl/when"
printf 'const char *vcc_when(void) { return __DATE__ " " __TIME__; }\n' > "$sl/when/w.c"
printf 'const char *vcc_built(void) { return BUILT; }\n' > "$sl/when/d.c"
printf 'int vcc_plain(void) { return 7; }\n' > "$sl/when/p.c"
note_tt() {  # OBJ: its unit record's fields 17 and 18, joined by |
  python3 -I -c 'import sys
b = open(sys.argv[1], "rb").read()
assert b.count(b"vcc-unit-10\0") == 1
fs = b[b.index(b"vcc-unit-10\0"):].split(b"\0")
print(fs[17].decode() + "|" + fs[18].decode())' "$1"
}
rm -f "$sl/when/app" "$sl/when/app-d" "$sl/when/app-bad" "$sl/when/app-v8"
if (cd "$sl/when" && SOURCE_DATE_EPOCH=0 "$cc" -c w.c -o w.o) 2>"$out/stage.err" \
   && [ "$(note_tt "$sl/when/w.o")" = '"Jan  1 1970"|"00:00:00"' ] \
   && SOURCE_DATE_EPOCH=90061 "$cc" -fvcc-require-image-check "$sl/a.o" "$sl/b.o" "$sl/when/w.o" -o "$sl/when/app" 2>>"$out/stage.err" \
   && env -u SOURCE_DATE_EPOCH "$cc" --check-image="$sl/when/app" 2>>"$out/stage.err" \
   && SOURCE_DATE_EPOCH=1700000000 "$cc" --check-image="$sl/when/app" 2>>"$out/stage.err"; then
  pass "separate link: a unit's __DATE__ and __TIME__ are recorded, and its link and --check-image under another epoch, or none, replay them and are checked"
else fail "separate link: __DATE__ and __TIME__ recorded and replayed: $(head -3 "$out/stage.err")"; fi
if (cd "$sl/when" && SOURCE_DATE_EPOCH=0 "$cc" -c -DBUILT=__DATE__ d.c -o d.o) 2>"$out/stage.err" \
   && [ "$(note_tt "$sl/when/d.o")" = '"Jan  1 1970"|"00:00:00"' ] \
   && SOURCE_DATE_EPOCH=90061 "$cc" -fvcc-require-image-check "$sl/a.o" "$sl/b.o" "$sl/when/d.o" -o "$sl/when/app-d" 2>>"$out/stage.err"; then
  pass "separate link: a -D body naming __DATE__ has the date and time recorded, and the link under another epoch is checked"
else fail "separate link: -DBUILT=__DATE__: $(head -3 "$out/stage.err")"; fi
if (cd "$sl/when" && SOURCE_DATE_EPOCH=0 "$cc" -c p.c -o p0.o && SOURCE_DATE_EPOCH=1000000000 "$cc" -c p.c -o p1.o) 2>"$out/stage.err" \
   && [ "$(note_tt "$sl/when/p0.o")" = "|" ] && cmp -s "$sl/when/p0.o" "$sl/when/p1.o"; then
  pass "separate link: a unit naming neither __DATE__ nor __TIME__ records neither, and its objects compiled at two epochs are the same bytes"
else fail "separate link: a unit without __DATE__ or __TIME__: $(note_tt "$sl/when/p0.o" 2>&1) $(head -3 "$out/stage.err")"; fi
#     The recorded date changed in the object (same length, another valid
#     date): the replay expands it, its assembly differs, and the link is
#     refused as stale.
if python3 -I -c 'import sys
b = open(sys.argv[1], "rb").read()
assert b.count(b"\0\"Jan  1 1970\"\0") == 1
open(sys.argv[2], "wb").write(b.replace(b"\0\"Jan  1 1970\"\0", b"\0\"Jan  2 1970\"\0"))' "$sl/when/w.o" "$sl/when/w-bad.o" \
   && { "$cc" -fvcc-require-image-check "$sl/a.o" "$sl/b.o" "$sl/when/w-bad.o" -o "$sl/when/app-bad" 2>"$out/stage.err"; [ $? = 1 ]; } \
   && has -F "recompiles to other assembly than its object's" < "$out/stage.err" && [ ! -e "$sl/when/app-bad" ]; then
  pass "separate link: a changed recorded date of translation makes the replay stale, and the link is refused"
else fail "separate link: a changed recorded date: $(head -3 "$out/stage.err")"; fi
#     The unit's -S text with its note rewritten as a vcc-unit-9 record (no
#     date and time fields), then assembled: the link and --check-image
#     both refuse it by name.
v8msg="a unit record of format 'vcc-unit-9', not this lean-cc's 'vcc-unit-10' (rebuild the objects and archives an older lean-cc compiled)"
if (cd "$sl/when" && SOURCE_DATE_EPOCH=0 "$cc" -S w.c -o w.s) 2>"$out/stage.err" && python3 -I -c '
import re, sys
t = open(sys.argv[1]).read()
m = re.search(r"\n\t\.section \.note\.vcc\.unit,\"\",@note\n\t\.balign 4\n\t\.long 4\n\t\.long (\d+)\n\t\.long 1\n\t\.byte 86, 67, 67, 0\n((?:\t\.byte [0-9, ]+\n)+)\t\.balign 4\n", t)
assert m and t.count(".note.vcc.unit") == 1, "no single unit note"
d = bytes(int(x) for l in m.group(2).splitlines() for x in l.split(" ", 1)[1].split(", "))
assert len(d) == int(m.group(1))
fs = d.split(b"\0")
assert fs[0] == b"vcc-unit-10" and fs[-1] == b"", fs[:1]
fs = [b"vcc-unit-9"] + fs[1:17] + fs[19:]
d = b"\0".join(fs)
rows = "".join("\t.byte " + ", ".join(str(x) for x in d[k:k + 16]) + "\n" for k in range(0, len(d), 16))
note = "\n\t.section .note.vcc.unit,\"\",@note\n\t.balign 4\n\t.long 4\n\t.long %d\n\t.long 1\n\t.byte 86, 67, 67, 0\n%s\t.balign 4\n" % (len(d), rows)
open(sys.argv[2], "w").write(t[:m.start()] + note + t[m.end():])' "$sl/when/w.s" "$sl/when/w8.s" 2>>"$out/stage.err" \
   && as -o "$sl/when/w8.o" "$sl/when/w8.s" 2>>"$out/stage.err" \
   && { "$cc" -fvcc-require-image-check "$sl/a.o" "$sl/b.o" "$sl/when/w8.o" -o "$sl/when/app-v8" 2>"$out/stage.err"; [ $? = 1 ]; } \
   && has -F "$v8msg" < "$out/stage.err" && [ ! -e "$sl/when/app-v8" ] \
   && gcc -Wl,-z,now "$sl/a.o" "$sl/b.o" "$sl/when/w8.o" -o "$sl/when/app-v8g" 2>"$out/stage.err" \
   && { "$cc" --check-image="$sl/when/app-v8g" > "$out/stage.err" 2>&1; [ $? = 1 ]; } && has -F "$v8msg" < "$out/stage.err"; then
  pass "separate link: a vcc-unit-9 record (no date and time of translation) is refused by name, by the link and by --check-image"
else fail "separate link: a vcc-unit-9 record: $(head -3 "$out/stage.err")"; fi
#     A name only token pasting forms (CAT(__DA, TE__)): no file the
#     preprocessor read spells __DATE__, but the expansion's text is in its
#     output, so the pair is recorded, and the link and --check-image under
#     another epoch are checked. The same unit's note with the pair emptied
#     (as a scan that missed it would leave it): its replay expands its own
#     date, and the link and --check-image refuse it as stale (fail closed).
printf '#define CAT(a, b) a##b\nconst char *vcc_cat(void) { return CAT(__DA, TE__); }\n' > "$sl/when/c.c"
rm -f "$sl/when/app-c" "$sl/when/app-c0" "$sl/when/app-c0g"
if (cd "$sl/when" && SOURCE_DATE_EPOCH=0 "$cc" -c c.c -o c.o) 2>"$out/stage.err" \
   && [ "$(note_tt "$sl/when/c.o")" = '"Jan  1 1970"|"00:00:00"' ] \
   && SOURCE_DATE_EPOCH=90061 "$cc" -fvcc-require-image-check "$sl/a.o" "$sl/b.o" "$sl/when/c.o" -o "$sl/when/app-c" 2>>"$out/stage.err" \
   && env -u SOURCE_DATE_EPOCH "$cc" --check-image="$sl/when/app-c" 2>>"$out/stage.err"; then
  pass "separate link: a __DATE__ only token pasting forms is recorded (its text is in the output), and its link and --check-image under another epoch are checked"
else fail "separate link: a pasted __DATE__: $(note_tt "$sl/when/c.o" 2>&1) $(head -3 "$out/stage.err")"; fi
if (cd "$sl/when" && SOURCE_DATE_EPOCH=0 "$cc" -S c.c -o c.s) 2>"$out/stage.err" && python3 -I -c '
import re, sys
t = open(sys.argv[1]).read()
m = re.search(r"\n\t\.section \.note\.vcc\.unit,\"\",@note\n\t\.balign 4\n\t\.long 4\n\t\.long (\d+)\n\t\.long 1\n\t\.byte 86, 67, 67, 0\n((?:\t\.byte [0-9, ]+\n)+)\t\.balign 4\n", t)
assert m and t.count(".note.vcc.unit") == 1, "no single unit note"
d = bytes(int(x) for l in m.group(2).splitlines() for x in l.split(" ", 1)[1].split(", "))
assert len(d) == int(m.group(1))
fs = d.split(b"\0")
assert fs[0] == b"vcc-unit-10" and fs[17] and fs[18], fs[:19]
fs[17] = fs[18] = b""
d = b"\0".join(fs)
rows = "".join("\t.byte " + ", ".join(str(x) for x in d[k:k + 16]) + "\n" for k in range(0, len(d), 16))
note = "\n\t.section .note.vcc.unit,\"\",@note\n\t.balign 4\n\t.long 4\n\t.long %d\n\t.long 1\n\t.byte 86, 67, 67, 0\n%s\t.balign 4\n" % (len(d), rows)
open(sys.argv[2], "w").write(t[:m.start()] + note + t[m.end():])' "$sl/when/c.s" "$sl/when/c0.s" 2>>"$out/stage.err" \
   && as -o "$sl/when/c0.o" "$sl/when/c0.s" 2>>"$out/stage.err" \
   && { SOURCE_DATE_EPOCH=90061 "$cc" -fvcc-require-image-check "$sl/a.o" "$sl/b.o" "$sl/when/c0.o" -o "$sl/when/app-c0" 2>"$out/stage.err"; [ $? = 1 ]; } \
   && has -F "recompiles to other assembly than its object's" < "$out/stage.err" && [ ! -e "$sl/when/app-c0" ] \
   && gcc -Wl,-z,now "$sl/a.o" "$sl/b.o" "$sl/when/c0.o" -o "$sl/when/app-c0g" 2>"$out/stage.err" \
   && { SOURCE_DATE_EPOCH=90061 "$cc" --check-image="$sl/when/app-c0g" > "$out/stage.err" 2>&1; [ $? = 1 ]; } \
   && has -F "recompiles to other assembly than its object's" < "$out/stage.err"; then
  pass "separate link: a record missing the pair of a unit that uses __DATE__ fails closed: the link and --check-image refuse it as stale"
else fail "separate link: a record missing the pair: $(head -3 "$out/stage.err")"; fi
#     A gcc object among them is foreign, as before.
gcc -c "$fx/b.c" -o "$sl/gb.o"
sep_checked "a lean-cc object with a gcc object (foreign)" "$sl/app-g" "$sl/a.o" "$sl/gb.o"
#     A record's note removed: that object is foreign too.
objcopy --remove-section .note.vcc.unit "$sl/b.o" "$sl/b-bare.o"
sep_checked "a lean-cc object whose record was removed (foreign)" "$sl/app-bare" "$sl/a.o" "$sl/b-bare.o"
#     The source changed after the compile: the image no longer matches
#     the recompiled unit; nothing is published.
cp "$sl/src/b.c" "$sl/b.c.orig"; sed -i 's/scale = 3;/scale = 4;/' "$sl/src/b.c"
if cmp -s "$sl/src/b.c" "$sl/b.c.orig"; then fail "separate link: the fixture edit changed nothing"
elif "$cc" "$sl/a.o" "$sl/b.o" -o "$sl/app-stale" 2>"$out/stage.err"; then fail "separate link: a source changed after -c must fail the link"
elif grep -q "recompiles to other assembly.*rebuild the object" "$out/stage.err" && [ ! -e "$sl/app-stale" ]; then
  pass "separate link: a source changed after its compile refuses the link (rebuild the object), and nothing is published"
else fail "separate link: stale source: $(head -3 "$out/stage.err")"; fi
#     The user's map is copied only once the check has passed: a stale
#     unit's refusal, after ld wrote the private map, leaves a seeded
#     user map as it was.
echo 'seeded map' > "$sl/user-stale.map"; cp "$sl/user-stale.map" "$out/user-stale.seed"
if "$cc" "$sl/a.o" "$sl/b.o" -Wl,-Map="$sl/user-stale.map" -o "$sl/app-stale" 2>"$out/stage.err"; then fail "separate link: a stale unit with a map must fail"
elif grep -q "recompiles to other assembly" "$out/stage.err" && cmp -s "$sl/user-stale.map" "$out/user-stale.seed" && [ ! -e "$sl/app-stale" ]; then
  pass "separate link: a check that fails leaves the user's map as it was (copied only after the check)"
else fail "separate link: the map and a failed check: $(head -3 "$out/stage.err"); $(head -1 "$sl/user-stale.map")"; fi
cp "$sl/b.c.orig" "$sl/src/b.c"
#     A unit the pre-scan cannot see (an object a linker script brings
#     in) fails the link, rather than going unchecked.
printf 'INPUT(%s)\n' "$sl/b.o" > "$sl/in.ld"
if "$cc" "$sl/a.o" "$sl/in.ld" -o "$sl/app-script" 2>"$out/stage.err"; then fail "separate link: a unit brought in by a linker script must fail the link"
elif grep -q "did not find in its inputs before the link" "$out/stage.err" && [ ! -e "$sl/app-script" ]; then
  pass "separate link: a unit the pre-scan did not find (a linker script's INPUT) fails the link, publishing nothing"
else fail "separate link: linker-script unit: $(head -3 "$out/stage.err")"; fi
gcc -c "$fx/a.c" -o "$sl/ga.o"
"$cc" "$sl/ga.o" "$sl/in.ld" -o "$sl/app-script2" 2>"$out/stage.err" \
  && fail "separate link: an unscanned unit in a link with no other record must fail too" \
  || { grep -q "did not find in its inputs" "$out/stage.err" && [ ! -e "$sl/app-script2" ] \
    && pass "separate link: an unscanned unit fails a link that is otherwise foreign, and the output is removed" \
    || fail "separate link: unscanned unit, foreign link: $(head -3 "$out/stage.err")"; }
#     Without -o, a linker script's OUTPUT does not move the link away
#     from the a.out the driver reads for records (#378's second review):
#     gcc is given -o a.out, so the unscanned unit still fails the link.
rm -rf "$sl/outscr"; mkdir -p "$sl/outscr"
printf 'INPUT("%s")\nOUTPUT(custom-app)\n' "$sl/b.o" > "$sl/outscr/out.ld"
(cd "$sl/outscr" && "$cc" "$sl/ga.o" out.ld 2>"$out/stage.err") \
  && fail "separate link: an unscanned unit with a script's OUTPUT and no -o must fail" \
  || { grep -q "did not find in its inputs" "$out/stage.err" && [ ! -e "$sl/outscr/custom-app" ] && [ ! -e "$sl/outscr/a.out" ] \
    && pass "separate link: a script's OUTPUT without -o: the link writes a.out, the unscanned unit fails it, nothing left" \
    || fail "separate link: script OUTPUT without -o: $(head -3 "$out/stage.err"); $(ls "$sl/outscr")"; }
#     -### shows the -o a.out it runs; a foreign link without -o writes
#     a.out, as gcc.
(cd "$sl/outscr" && "$cc" -### "$sl/ga.o" out.ld 2>"$out/stage.err") && grep -q '"-o" "a.out"' "$out/stage.err" \
  && gcc -c "$fx/b.c" -o "$sl/outscr/gb.o" && (cd "$sl/outscr" && "$cc" "$sl/ga.o" gb.o 2>"$out/stage.err") && [ -x "$sl/outscr/a.out" ] \
  && pass "separate link: -### shows the default -o a.out, and a foreign link without -o writes a.out" \
  || fail "separate link: the default -o a.out: $(head -3 "$out/stage.err")"
#     A pure linker query gets no -o: its -### line is gcc's own.
(cd "$sl/outscr" && "$cc" -### "$sl/ga.o" -Wl,--version 2>"$out/stage.err") && grep -q '^ "gcc" .*"-Wl,--version"' "$out/stage.err" \
  && ! grep -q '"-o"' "$out/stage.err" \
  && pass "separate link: -### of a pure linker query shows no -o" \
  || fail "separate link: -### of a pure linker query: $(cat "$out/stage.err" | tail -2)"
#     And the query run: the gcc it runs gets no -o either (a logging gcc
#     first on PATH; #378's thirteenth review).
mkdir -p "$sl/qlog"; printf '#!/bin/sh\necho " $* " >> "%s"\nexec %s "$@"\n' "$sl/qlog/log" "$(command -v gcc)" > "$sl/qlog/gcc"; chmod +x "$sl/qlog/gcc"; : > "$sl/qlog/log"
(cd "$sl/outscr" && PATH="$sl/qlog:$PATH" "$cc" "$sl/ga.o" -Wl,--version > "$out/q.out" 2>"$out/stage.err") && has 'GNU ld' < "$out/q.out" \
  && grep -F -- "-Wl,--version" "$sl/qlog/log" | has -F "ga.o" && ! grep -F -- "-Wl,--version" "$sl/qlog/log" | has -- ' -o ' \
  && pass "separate link: a pure linker query runs gcc with no -o" \
  || fail "separate link: a pure linker query run: $(cat "$sl/qlog/log" | tail -2) $(head -2 "$out/stage.err")"
#     A relative TMPDIR: the replay's private directory is absolute, so it
#     is found from the recorded directory too (#378's second review), for
#     a link and for --check-image from records; nothing is left in it.
#     A gcc first on PATH lists the caller's tmp while the replay runs it:
#     the replay's private directory is there.
rm -rf "$sl/rel"; mkdir -p "$sl/rel/tmp" "$sl/rel/lsgcc"
#     A gcc run from the recorded directory (the replay's) logs the
#     replay script's directories there: a lean-cc.* holding a gcc script.
printf '#!/bin/sh\n[ "$(pwd -P)" = "%s" ] && ls -d "%s"/lean-cc.*/gcc >> "%s" 2>/dev/null\nexec %s "$@"\n' "$(cd "$sl/src" && pwd -P)" "$(cd "$sl/rel/tmp" && pwd -P)" "$sl/rel/lsgcc/log" "$(command -v gcc)" > "$sl/rel/lsgcc/gcc"; chmod +x "$sl/rel/lsgcc/gcc"
if (cd "$sl/rel" && TMPDIR=tmp PATH="$sl/rel/lsgcc:$PATH" "$cc" -fvcc-require-image-check "$sl/a.o" "$sl/b.o" -o app 2>"$out/stage.err") \
   && [ -s "$sl/rel/lsgcc/log" ] && : > "$sl/rel/lsgcc/log" \
   && (cd "$sl/rel" && TMPDIR=tmp PATH="$sl/rel/lsgcc:$PATH" "$cc" --check-image=app 2>>"$out/stage.err") \
   && [ -s "$sl/rel/lsgcc/log" ] && [ -z "$(ls -A "$sl/rel/tmp")" ]; then
  check_run "separate link: a relative TMPDIR: the link and --check-image replay the records, nothing left in it" "$sl/rel/app"
else fail "separate link: a relative TMPDIR: $(head -3 "$out/stage.err"); $(ls -A "$sl/rel/tmp")"; fi
#     A relative PATH entry: the replay runs the gcc the caller's PATH
#     finds from the caller's directory, not one the same entry names from
#     the recorded directory (#385, a1). A decoy gcc at that entry below the
#     recorded directory fails; the caller's logs its runs from there.
rm -rf "$sl/rp" "$sl/src/tools"; mkdir -p "$sl/rp/tools/bin" "$sl/src/tools/bin" "$sl/rp/nx" "$sl/rp/dg/gcc"
#     Before it on PATH, a gcc that is not executable and a directory named
#     gcc, which exec passes over (#442's fifth review).
printf '#!/bin/sh\nexit 1\n' > "$sl/rp/nx/gcc"; chmod -x "$sl/rp/nx/gcc"
printf '#!/bin/sh\necho "decoy gcc" >&2\nexit 1\n' > "$sl/src/tools/bin/gcc"; chmod +x "$sl/src/tools/bin/gcc"
printf '#!/bin/sh\n[ "$(pwd -P)" = %s ] && echo replay >> %s\nexec %s "$@"\n' "$(sq "$(cd "$sl/src" && pwd -P)")" "$(sq "$sl/rp/log")" "$(sq "$(abs_cmd gcc)")" > "$sl/rp/tools/bin/gcc"; chmod +x "$sl/rp/tools/bin/gcc"
if (cd "$sl/rp" && PATH="nx:dg:tools/bin:$PATH" "$cc" -fvcc-require-image-check "$sl/a.o" "$sl/b.o" -o app 2>"$out/stage.err") \
   && [ -s "$sl/rp/log" ] && : > "$sl/rp/log" \
   && (cd "$sl/rp" && PATH="nx:dg:tools/bin:$PATH" "$cc" --check-image=app 2>>"$out/stage.err") && [ -s "$sl/rp/log" ]; then
  check_run "separate link: a relative PATH entry: the link and --check-image replay with the caller's gcc" "$sl/rp/app"
else fail "separate link: a relative PATH entry: $(head -3 "$out/stage.err")"; fi
#     The control: with no gcc on the caller's PATH, the check fails before
#     it enters the recorded directory, where the same relative entry names
#     a gcc (here one that works and logs its runs).
printf '#!/bin/sh\necho decoy >> %s\nexec %s "$@"\n' "$(sq "$sl/rp/decoy")" "$(sq "$(abs_cmd gcc)")" > "$sl/src/tools/bin/gcc"
rm -rf "$sl/rp/tools/bin/gcc" "$sl/rp/nogcc" "$sl/rp/decoy"; mkdir -p "$sl/rp/nogcc"
(IFS=: read -r -d '' -a dirs < <(printf '%s' "$PATH"); for d in "${dirs[@]}"; do case $d in /*) ;; *) d="$PWD/$d" ;; esac; for f in "$d"/*; do
  case ${f##*/} in *gcc*|cc|c89|c99) ;; *) [ -f "$f" ] && [ -x "$f" ] && [ ! -e "$sl/rp/nogcc/${f##*/}" ] && ln -s "$f" "$sl/rp/nogcc/${f##*/}" ;; esac
done; done) 2>/dev/null
d=$(PATH="$sl/rp/nogcc" TMPDIR="$sl/rp" mktemp -d) && rmdir "$d" || fail "separate link: no gcc on the caller's PATH: the fixture's mktemp does not run"
if (cd "$sl/rp" && PATH="tools/bin:$sl/rp/nogcc" "$cc" --check-image=app 2>"$out/stage.err"); then
  fail "separate link: no gcc on the caller's PATH: --check-image must fail"
elif grep -q "the unit [^ ]* (compiled in [^)]*) cannot be recompiled: the host compiler .gcc. is not found on PATH" "$out/stage.err" && [ ! -e "$sl/rp/decoy" ]; then
  pass "separate link: no gcc on the caller's PATH: --check-image fails, the recorded directory's gcc not run"
else fail "separate link: no gcc on the caller's PATH: $(head -3 "$out/stage.err"); decoy: $(cat "$sl/rp/decoy" 2>/dev/null)"; fi
rm -rf "$sl/src/tools" "$sl/rp/nogcc"
#     The search is exec's, not a shell's: exported shell functions named
#     gcc and printf (which a bash /bin/sh imports) neither stand for the
#     compiler nor change the lookup, and a caller's directory whose name
#     has a newline is kept as it is (#442's second and third reviews).
rm -rf "$sl/rp/fnlog"
if ! (gcc() { :; }; export -f gcc; /bin/sh -c 'command -v gcc' | has -x gcc); then
  echo "SKIP separate link: exported shell functions (/bin/sh does not import them)"
elif (cd "$sl/rp" && gcc() { echo fn >> "$sl/rp/fnlog"; return 1; } && printf() { echo fn >> "$sl/rp/fnlog"; builtin printf 'X%s' "$@"; } \
      && export -f gcc printf && "$cc" -fvcc-require-image-check "$sl/a.o" "$sl/b.o" -o app-fn 2>"$out/stage.err") && [ ! -e "$sl/rp/fnlog" ]; then
  check_run "separate link: exported shell functions named gcc and printf: the replay runs the compiler" "$sl/rp/app-fn"
else fail "separate link: exported shell functions named gcc and printf: $(head -3 "$out/stage.err")"; fi
nl="$sl/nl
d"; tb="to
ols/bin"; rm -rf "$nl"; mkdir -p "$nl/$tb"
printf '#!/bin/sh\n[ "$(pwd -P)" = %s ] && echo replay >> %s\nexec %s "$@"\n' "$(sq "$(cd "$sl/src" && pwd -P)")" "$(sq "$nl/log")" "$(sq "$(abs_cmd gcc)")" > "$nl/$tb/gcc"; chmod +x "$nl/$tb/gcc"
if (cd "$nl" && PATH="$tb:$PATH" "$cc" -fvcc-require-image-check "$sl/a.o" "$sl/b.o" -o app 2>"$out/stage.err") && [ -s "$nl/log" ]; then
  check_run "separate link: a caller's directory with a newline in its name: the replay runs its PATH's gcc" "$nl/app"
else fail "separate link: a caller's directory with a newline: $(head -3 "$out/stage.err")"; fi
rm -rf "$nl"
#     An empty PATH entry is the caller's directory, and what the gcc found
#     runs by name is found on the caller's PATH too: a wrapper in the
#     caller's directory that runs its companion beside it on the relative
#     entry (#442's fourth review). The recorded directory holds decoys of
#     both.
rm -rf "$sl/ep" "$sl/src/tools"; mkdir -p "$sl/ep/tools" "$sl/src/tools"
printf '#!/bin/sh\necho decoy >> %s\nexit 1\n' "$(sq "$sl/ep/decoy")" | tee "$sl/src/gcc" > "$sl/src/tools/companion"; chmod +x "$sl/src/gcc" "$sl/src/tools/companion"
printf '#!/bin/sh\n[ "$(pwd -P)" = %s ] && echo replay >> %s\nexec %s "$@"\n' "$(sq "$(cd "$sl/src" && pwd -P)")" "$(sq "$sl/ep/log")" "$(sq "$(abs_cmd gcc)")" > "$sl/ep/tools/companion"
printf '#!/bin/sh\nexec companion "$@"\n' > "$sl/ep/gcc"; chmod +x "$sl/ep/gcc" "$sl/ep/tools/companion"
if (cd "$sl/ep" && PATH=":tools:$PATH" "$cc" -fvcc-require-image-check "$sl/a.o" "$sl/b.o" -o app 2>"$out/stage.err") && [ -s "$sl/ep/log" ] && [ ! -e "$sl/ep/decoy" ]; then
  check_run "separate link: an empty PATH entry and a wrapper's companion: the replay runs the caller's" "$sl/ep/app"
else fail "separate link: an empty PATH entry and a companion: $(head -3 "$out/stage.err"); decoy: $(cat "$sl/ep/decoy" 2>/dev/null)"; fi
rm -rf "$sl/ep" "$sl/src/gcc" "$sl/src/tools"
#     A caller's directory with a ':', which no PATH entry can hold: the
#     replay names it through an alias, so its relative entry is not split
#     into one the recorded directory resolves (here x/tools, a decoy).
cp="$sl/cp:x"; rm -rf "$cp" "$sl/src/x"; mkdir -p "$cp/tools" "$sl/src/x/tools"
case ${TMPDIR:-/tmp} in *:*) echo "SKIP separate link: a ':' caller directory (TMPDIR has a ':' too, refused by design)" ;; *)
printf '#!/bin/sh\necho decoy >> %s\nexit 1\n' "$(sq "$cp/decoy")" > "$sl/src/x/tools/companion"; chmod +x "$sl/src/x/tools/companion"
printf '#!/bin/sh\n[ "$(pwd -P)" = %s ] && echo replay >> %s\nexec %s "$@"\n' "$(sq "$(cd "$sl/src" && pwd -P)")" "$(sq "$cp/log")" "$(sq "$(abs_cmd gcc)")" > "$cp/tools/companion"
printf '#!/bin/sh\nexec companion "$@"\n' > "$cp/tools/gcc"; chmod +x "$cp/tools/gcc" "$cp/tools/companion"
if (cd "$cp" && PATH="tools:$PATH" "$cc" -fvcc-require-image-check "$sl/a.o" "$sl/b.o" -o app 2>"$out/stage.err") && [ -s "$cp/log" ] && [ ! -e "$cp/decoy" ]; then
  check_run "separate link: a caller's directory with ':' and a relative PATH entry: the replay runs the caller's companion" "$cp/app"
else fail "separate link: a caller's directory with ':': $(head -3 "$out/stage.err"); decoy: $(cat "$cp/decoy" 2>/dev/null)"; fi
;; esac
rm -rf "$cp" "$sl/src/x"
#     One probe for a loop of replays: the frontend's probe of the host
#     compiler (nine gcc runs) runs once for the four replayed units of a
#     checked link and once for those of --check-image, each through one
#     replay script shared by its units, whose directory is removed
#     afterwards (`CUnit.ReplayScripts`, `probeCheckedMemo`). A gcc first
#     on PATH logs each run's arguments, and at each `--version` the
#     directories in TMPDIR then holding a replay script (one named gcc);
#     each of the nine probe commands
#     must have run as many times as the others. From a caller's directory
#     with a ':' and no relative PATH entry, which shares the script too.
#     With a ready header cache (an absolute XDG_CACHE_HOME, primed by a
#     compile), once; with a fresh one, which the first probe makes, the
#     second repeats it: twice, for the link and for --check-image; and so
#     with a ready cache whose bundled headers were changed, which the
#     first probe repairs, and with one whose sibling for temporary files
#     is missing, which it makes. In those three the first replay is not
#     shared: it has a script of its own, in a directory of its own, removed
#     after it, and the second the shared one (`Driver.headerCacheReady`):
#     each probe sees one script directory, the two other ones. After each
#     command the cache it used is the primed one, file for file and byte
#     for byte. A unit before the others, first.c, and the last, third.c,
#     each have a `#warning`: each is printed once by each command, the
#     first's before the third's, whose replay comes after a probe and
#     reuses it.
printf '#warning stable-first\nint first(void) { return 1; }\n' > "$sl/src/first.c"
printf '#warning stable-third\nint third(void) { return 3; }\n' > "$sl/src/third.c"
(cd "$sl/src" && "$cc" -c first.c -o ../first.o && "$cc" -c third.c -o ../third.o) 2>"$out/stage.err" || fail "separate link: the first and third units' compiles: $(head -3 "$out/stage.err")"
#     PATH's absolute entries only, so that the shared script is used.
abs_path=; IFS=: read -r -d '' -a pdirs < <(printf '%s' "$PATH")
for d in "${pdirs[@]}"; do case $d in /*) abs_path=${abs_path:+$abs_path:}$d ;; esac; done
# probes FILE: the number of probe sets logged, or "x" when the nine probe
# commands did not all run that many times.
probes() { local n v a; n=$(grep -cxF -- '--version' "$1")
  for a in '-dM -E -x c /dev/null' -dumpmachine -print-sysroot -print-file-name=include \
      '-E -v -x c /dev/null -o /dev/null' '-std=gnu17 -E -x c /dev/null -o /dev/null' \
      '-E -P -x c -std=gnu17 -undef -nostdinc -' '-dM -E -x c -std=gnu17 -undef -nostdinc /dev/null'; do
    v=$(grep -cxF -- "$a" "$1"); [ "$v" = "$n" ] || { echo x; return; }; done; echo "$n"; }
# empty DIR: DIR exists and is empty.
empty() { local l; [ -d "$1" ] && l=$(ls -A -- "$1") && [ -z "$l" ]; }
# manifest DIR: every path under the header cache of the XDG_CACHE_HOME
# DIR with its type (a directory, a regular file, a symbolic link...),
# then each regular file's SHA-256; fails when one cannot be listed or read.
manifest() { (cd "$1/cfrontend" && find . -printf '%y %p\n' | LC_ALL=C sort && find . -type f -print0 | LC_ALL=C sort -z | xargs -0 -r sha256sum); }
# intact DIR: the header cache under DIR is the primed one ($pman), path
# for path and byte for byte, its sibling for temporary files included.
intact() { local m; m=$(manifest "$1") && [ "$m" = "$pman" ]; }
# logging_gcc BIN: a gcc in BIN that logs its arguments to BIN/n, and at a
# lone --version the directories in TMPDIR (pt) holding a script named
# gcc, their number and names ("scripts: N NAME...": the driver's scratch
# names, lean-cc.XXXXXX, hold no space), before running gcc.
logging_gcc() { printf '#!/bin/sh\nprintf "%%s\\n" "$*" >> %s\nif [ "$*" = --version ]; then s=; k=0; for d in %s/*; do [ -f "$d/gcc" ] && k=$((k+1)) && s="$s ${d##*/}"; done; printf "scripts: %%s%%s\\n" "$k" "$s" >> %s; fi\nexec %s "$@"\n' \
  "$(sq "$1/n")" "$(sq "$pt")" "$(sq "$1/n")" "$(sq "$(abs_cmd gcc)")" > "$1/gcc" && chmod +x "$1/gcc"; }
px="$sl/pcxdg"; rm -rf "$px"
pman=
if mkdir -p "$px" && (cd "$sl/src" && XDG_CACHE_HOME="$px" "$cc" -fsyntax-only third.c) 2>"$out/stage.err" \
   && pman=$(manifest "$px") && n=0 && for d in "$px"/cfrontend/*; do case $d in *.tmp) ;; *) [ -f "$d/stddef.h" ] && [ -d "$d.tmp" ] && n=$((n+1)) ;; esac; done && [ "$n" = 1 ]; then
# damage: append a comment to each bundled stddef.h of the primed cache;
# untmp: remove its sibling for temporary files.
damage() { local d; for d in "$px"/cfrontend/*; do case $d in *.tmp) ;; *) [ -f "$d/stddef.h" ] && printf '/* changed */\n' >> "$d/stddef.h" ;; esac; done; }
untmp() { local d; for d in "$px"/cfrontend/*.tmp; do [ -d "$d" ] && rmdir -- "$d"; done; }
pt="$sl/pctmp"; pb="$sl/pcbin"; warn1='first.c:1:2: warning: #warning stable-first [cpp.warning]'; warn3='third.c:1:2: warning: #warning stable-third [cpp.warning]'
# ordered FILE: FILE has the first unit's warning once and the third's once, in that order.
ordered() { local i j; [ "$(grep -cxF "$warn1" "$1")" = 1 ] && [ "$(grep -cxF "$warn3" "$1")" = 1 ] \
  && i=$(grep -nxF "$warn1" "$1" | cut -d: -f1) && j=$(grep -nxF "$warn3" "$1" | cut -d: -f1) && [ "$i" -lt "$j" ]; }
for pc in "$sl/pc" "$sl/pc:z" "$sl/pc-cold" "$sl/pc-repair" "$sl/pc-tmp"; do
  # The logging gcc, the scratch and the caches outside it (a ':' would split PATH).
  rm -rf "$pc" "$pt" "$pb" "$sl/pcx1" "$sl/pcx2"; links=; checks=; want=1; x1=$px; x2=$px; prep=:
  mkdir -p "$pc" "$pt" "$pb" || { fail "separate link: one probe for a loop of replays: fixture directories"; continue; }
  logging_gcc "$pb" || { fail "separate link: one probe for a loop of replays: the logging gcc"; continue; }
  case $pc in *:*) what=" from a caller's directory with ':'" ;; *-cold) what=" with a fresh header cache"; want=2; x1="$sl/pcx1"; x2="$sl/pcx2" ;;
    *-repair) what=" with changed bundled headers"; want=2; prep=damage ;; *-tmp) what=" with no sibling for temporary files"; want=2; prep=untmp ;; *) what="" ;; esac
  # own: each probe saw one script directory; with two probes, other ones.
  own() { local l; l=$(grep '^scripts:' "$pb/n") || return 1
    [ "$(printf '%s\n' "$l" | wc -l)" = "$want" ] && ! grep -qv '^scripts: 1 [^ ]*$' <<< "$l" \
      && [ "$(printf '%s\n' "$l" | sort -u | wc -l)" = "$want" ]; }
  w1=no; w2=no
  : > "$pb/n"; $prep
  if (cd "$pc" && XDG_CACHE_HOME="$x1" TMPDIR="$pt" PATH="$pb${abs_path:+:$abs_path}" "$cc" -fvcc-require-image-check "$sl/first.o" "$sl/a.o" "$sl/b.o" "$sl/third.o" -o app 2>"$out/stage.err") \
     && links=$(probes "$pb/n") && empty "$pt" && own && intact "$x1" && ordered "$out/stage.err" && w1=ok && : > "$pb/n" && $prep \
     && (cd "$pc" && XDG_CACHE_HOME="$x2" TMPDIR="$pt" PATH="$pb${abs_path:+:$abs_path}" "$cc" --check-image=app 2>"$out/stage.err") \
     && checks=$(probes "$pb/n") && empty "$pt" && own && intact "$x2" && [ "$links" = "$want" ] && [ "$checks" = "$want" ] \
     && ordered "$out/stage.err" && w2=ok; then
    check_run "separate link: $want probe set(s) for the four replayed units of a checked link and of --check-image$what, no replay directory left" "$pc/app"
  else fail "separate link: one probe for a loop of replays$what: link ${links:-?}, --check-image ${checks:-?} probe sets (want $want); warnings $w1, $w2; $(grep '^scripts:' "$pb/n" 2>&1 | head -3); $(head -3 "$out/stage.err"); left: $(ls -A "$pt" 2>&1)"; fi
  rm -rf "$pc" "$pt" "$pb" "$sl/pcx1" "$sl/pcx2"
done
#     The fixtures below share a checked image of the four units, the
#     primed cache and a logging gcc first on PATH.
pa="$sl/pcapp"; rm -rf "$pa" "$pt" "$pb"; mkdir -p "$pa" "$pt" "$pb" && logging_gcc "$pb" \
  && (cd "$pa" && XDG_CACHE_HOME="$px" "$cc" -fvcc-require-image-check "$sl/first.o" "$sl/a.o" "$sl/b.o" "$sl/third.o" -o app 2>"$out/stage.err") \
  || fail "separate link: the probe fixtures' image: $(head -3 "$out/stage.err")"
lg() { (cd "$1" && shift && XDG_CACHE_HOME="$px" TMPDIR="$pt" PATH="$pb${abs_path:+:$abs_path}" "$cc" "$@"); }
#     --check-image's --c-unit compiles: one probe for the four with the
#     primed cache, two with a fresh one (made by the first, which is not
#     kept), which is then the primed one. The units compiled from
#     source, not replayed: the probe saw no replay script; the first and
#     third sources' warnings once each, in order.
for cx in "$px" "$sl/pcx3"; do
  rm -rf "$sl/pcx3"; : > "$pb/n"; n=; want=1; [ "$cx" = "$px" ] || want=2
  if (cd "$sl/src" && XDG_CACHE_HOME="$cx" TMPDIR="$pt" PATH="$pb${abs_path:+:$abs_path}" "$cc" --check-image="$pa/app" -Iinc --c-unit=first.c --c-unit=a.c --c-unit=b.c --c-unit=third.c 2>"$out/stage.err") \
     && n=$(probes "$pb/n") && [ "$n" = "$want" ] && empty "$pt" && intact "$cx" \
     && [ "$(grep -cx 'scripts: 0' "$pb/n")" = "$want" ] && ordered "$out/stage.err"; then
    pass "separate link: $want probe set(s) for four --c-unit compiles of --check-image$([ "$want" = 1 ] || echo " with a fresh header cache"), compiled from their sources"
  else fail "separate link: --c-unit probes: ${n:-?} probe sets (want $want); $(head -3 "$out/stage.err")"; fi
done
rm -rf "$sl/pcx3"
#     A stale third unit (its source changed): both entry points name it,
#     so it was replayed, after the first unit (whose warning comes
#     before the refusal) and with its probe reused, publish nothing, and
#     leave no replay directory.
# first_then_stale FILE: the first unit's warning once, then the third's refusal.
first_then_stale() { local i j; [ "$(grep -cxF "$warn1" "$1")" = 1 ] && i=$(grep -nxF "$warn1" "$1" | cut -d: -f1) \
  && j=$(grep -n "the unit third.c .*recompiles to other assembly" "$1" | head -1 | cut -d: -f1) && [ -n "$j" ] && [ "$i" -lt "$j" ]; }
cp "$sl/src/third.c" "$sl/third.c.orig"; sed -i 's/return 3;/return 4;/' "$sl/src/third.c"; : > "$pb/n"
if cmp -s "$sl/src/third.c" "$sl/third.c.orig"; then fail "separate link: the third unit's edit changed nothing"
elif lg "$pa" -fvcc-require-image-check "$sl/first.o" "$sl/a.o" "$sl/b.o" "$sl/third.o" -o stale 2>"$out/stage.err"; then fail "separate link: a stale third unit must fail the checked link"
elif first_then_stale "$out/stage.err" && [ ! -e "$pa/stale" ] && empty "$pt" && [ "$(probes "$pb/n")" = 1 ] && : > "$pb/n" \
     && ! lg "$pa" --check-image=app 2>"$out/stage.err" && first_then_stale "$out/stage.err" && empty "$pt" && [ "$(probes "$pb/n")" = 1 ]; then
  pass "separate link: a stale third unit, its probe reused, is named by the checked link (nothing published) and by --check-image, no replay directory left"
else fail "separate link: a stale third unit: $(head -3 "$out/stage.err"); left: $(ls -A "$pt" 2>&1)"; fi
cp "$sl/third.c.orig" "$sl/src/third.c"; rm -f "$sl/third.c.orig"
#     The replays' scripts are removed after the loop, before the checks
#     that follow it and the link's publication: a script directory that
#     cannot be removed (the probe's gcc puts a read-only directory with a
#     file in it, and logs it) fails the checked link with nothing
#     published, and fails --check-image, each naming that file. Not as
#     root, who can remove it anyway.
printf '#!/bin/sh\nif [ "$*" = --version ]; then for d in %s/*; do [ -f "$d/gcc" ] && mkdir -p "$d/keep" && : > "$d/keep/f" && chmod a-w "$d/keep" && printf "%%s\\n" "$d/keep/f" >> %s; done; fi\nexec %s "$@"\n' \
  "$(sq "$pt")" "$(sq "$pb/keep.log")" "$(sq "$(abs_cmd gcc)")" > "$pb/gcc" && chmod +x "$pb/gcc"
# kept_named: the obstruction was put in one directory, and the error names it.
kept_named() { local k; [ "$(grep -c . "$pb/keep.log" 2>/dev/null)" = 1 ] && k=$(cat "$pb/keep.log") && grep -qF "$k" "$out/stage.err"; }
if [ "$(id -u)" = 0 ]; then echo "SKIP separate link: a replay directory that cannot be removed (root removes it)"
elif lg "$pa" -fvcc-require-image-check "$sl/first.o" "$sl/a.o" "$sl/b.o" "$sl/third.o" -o kept 2>"$out/stage.err"; then fail "separate link: a replay directory that cannot be removed must fail the checked link"
elif kept_named && [ ! -e "$pa/kept" ] && chmod -R u+w "$pt" && rm -rf "$pt" "$pb/keep.log" && mkdir -p "$pt" \
     && ! lg "$pa" --check-image=app 2>"$out/stage.err" && kept_named; then
  pass "separate link: the replays' scripts are removed before the link publishes: a directory that cannot be removed fails it, named, nothing published, and fails --check-image"
else fail "separate link: a replay directory that cannot be removed: $(head -3 "$out/stage.err"); put: $(cat "$pb/keep.log" 2>&1)"; fi
chmod -R u+w "$pt"; rm -rf "$pt" "$pb/keep.log"; mkdir -p "$pt"; logging_gcc "$pb"
#     Inputs of the probe that differ within one loop, each probed once:
#     the dialect (-std=c11), the recorded directory, CPATH, C_INCLUDE_PATH,
#     and units with none of these changed or with -std=c11 again (whose
#     probes are reused, the second from a bucket of two dialects): five
#     probes for seven units, each of all its commands. The host compiler
#     is found once per loop: the logging gcc puts another gcc first on
#     PATH at the first probe, which no later run of the loop starts.
pk="$sl/pk"; pe="$sl/pkbin"; rm -rf "$pk" "$pe"; mkdir -p "$pk/src" "$pk/src2" "$pk/inc" "$pe"
printf 'int k2(void); int k3(void); int k4(void); int k5(void); int k6(void); int k7(void);\nint main(void) { return k2() + k3() + k4() + k5() + k6() + k7() - 6; }\n' > "$pk/src/k1.c"
for k in 2 3 4 5 6 7; do printf 'int k%s(void) { return 1; }\n' "$k" > "$pk/src/k$k.c"; done; mv "$pk/src/k3.c" "$pk/src2/"
printf '#!/bin/sh\nprintf "%%s\\n" "$*" >> %s\nexec %s "$@"\n' "$(sq "$pe/n")" "$(sq "$(abs_cmd gcc)")" > "$pe/gcc.next"; chmod +x "$pe/gcc.next"
printf '#!/bin/sh\nprintf "%%s\\n" "$*" >> %s\n[ "$*" = --version ] && [ ! -e %s ] && cp %s %s\nexec %s "$@"\n' \
  "$(sq "$pb/n")" "$(sq "$pe/gcc")" "$(sq "$pe/gcc.next")" "$(sq "$pe/gcc")" "$(sq "$(abs_cmd gcc)")" > "$pb/gcc"; chmod +x "$pb/gcc"
kl() { (cd "$pk" && XDG_CACHE_HOME="$px" TMPDIR="$pt" PATH="$pe:$pb${abs_path:+:$abs_path}" "$cc" "$@"); }
if (cd "$pk/src" && "$cc" -c k1.c -o ../k1.o && "$cc" -c -std=c11 k2.c -o ../k2.o && CPATH="$pk/inc" "$cc" -c k4.c -o ../k4.o \
      && C_INCLUDE_PATH="$pk/inc" "$cc" -c k5.c -o ../k5.o && "$cc" -c k6.c -o ../k6.o && "$cc" -c -std=c11 k7.c -o ../k7.o \
      && cd ../src2 && "$cc" -c k3.c -o ../k3.o) 2>"$out/stage.err"; then
  # kprobes FILE: "ok" when FILE has five probes' commands, four of gnu17
  # and one of c11, else what it has.
  kprobes() { local a v r=ok
    for a in --version '-dM -E -x c /dev/null' -dumpmachine -print-sysroot -print-file-name=include '-E -v -x c /dev/null -o /dev/null'; do
      v=$(grep -cxF -- "$a" "$1"); [ "$v" = 5 ] || r="$a: $v"; done
    for a in 'X -E -x c /dev/null -o /dev/null' '-E -P -x c X -undef -nostdinc -' '-dM -E -x c X -undef -nostdinc /dev/null'; do
      v=$(grep -cxF -- "${a/X/-std=gnu17}" "$1"),$(grep -cxF -- "${a/X/-std=c11}" "$1"); [ "$v" = 4,1 ] || r="$a: $v"; done; echo "$r"; }
  : > "$pb/n"; : > "$pe/n"; links=; checks=
  if kl -fvcc-require-image-check k1.o k2.o k3.o k4.o k5.o k6.o k7.o -o app 2>"$out/stage.err" && links=$(kprobes "$pb/n") \
     && [ ! -s "$pe/n" ] && [ -x "$pe/gcc" ] && rm -f "$pe/gcc" && : > "$pb/n" \
     && kl --check-image=app 2>"$out/stage.err" && checks=$(kprobes "$pb/n") && [ ! -s "$pe/n" ] && [ -x "$pe/gcc" ] \
     && [ "$links" = ok ] && [ "$checks" = ok ] && empty "$pt" && timeout --kill-after=10 60 "$pk/app"; then
    pass "separate link: five probes for seven replayed units whose dialect, directory, CPATH and C_INCLUDE_PATH differ, the host compiler found once per loop"
  else fail "separate link: probes over differing inputs: link ${links:-?}, --check-image ${checks:-?}; $(head -3 "$out/stage.err"); later gcc: $(head -3 "$pe/n" 2>&1)"; fi
else fail "separate link: probes over differing inputs: the compiles: $(head -3 "$out/stage.err")"; fi
rm -rf "$pk" "$pe" "$pa" "$pt" "$pb"
#     A symbolic link to the header cache in C_INCLUDE_PATH does not
#     displace it (#559): the bundled float.h is read under the cache's
#     own name (the dependency file's, quoted for Make as `DepFile.munge`
#     quotes it: not checked under a path with a tab or a backslash).
# mk PATH: PATH quoted for Make ($ doubled; a backslash before a space or #).
mk() { printf '%s' "$1" | sed -e 's/\$/$$/g' -e 's/[ #]/\\&/g'; }
rm -rf "$sl/pcal"; mkdir -p "$sl/pcal"; printf '#include <float.h>\nint main(void) { return 0; }\n' > "$sl/pcal/fl.c"
own=; for d in "$px"/cfrontend/*; do case $d in *.tmp) ;; *) own=$d ;; esac; done
case $sl in *$'\t'*|*\\*) echo "SKIP separate link: a C_INCLUDE_PATH link to the header cache (a tab or backslash in the path)" ;; *)
if [ -n "$own" ] && [ -f "$own/float.h" ] && ln -s "$own" "$sl/pcal/alias" && [ -L "$sl/pcal/alias" ] && [ "$(readlink -f "$sl/pcal/alias")" = "$(readlink -f "$own")" ] \
   && (cd "$sl/pcal" && XDG_CACHE_HOME="$px" C_INCLUDE_PATH="$sl/pcal/alias" env -u CPATH "$cc" -MD -MF fl.d -c fl.c -o fl.o 2>"$out/stage.err") \
   && grep -qF " $(mk "$own/float.h")" "$sl/pcal/fl.d" && ! grep -qF "$(mk "$sl/pcal/alias")" "$sl/pcal/fl.d"; then
  pass "separate link: a C_INCLUDE_PATH link to the header cache does not displace it (#559)"
else fail "separate link: a C_INCLUDE_PATH link to the header cache: $(head -3 "$out/stage.err"); $(cat "$sl/pcal/fl.d" 2>&1 | head -3)"; fi ;; esac
rm -rf "$sl/pcal"
else fail "separate link: one probe for a loop of replays: priming the header cache: $(head -3 "$out/stage.err")"; fi
rm -rf "$px"
#     A PATH entry beginning with '~' is kept as it is: a bash wrapper
#     reads '~/bin' as the home directory's from any directory (#442's
#     eighth review). HOME is a fixture; a decoy helper under the caller's
#     literal '~' directory stays unused.
th="$sl/th"; rm -rf "$th"; mkdir -p "$th/home/bin" "$th/tools" "$th/~/bin"
printf '#!/bin/sh\n[ "$(pwd -P)" = %s ] && echo replay >> %s\nexec %s "$@"\n' "$(sq "$(cd "$sl/src" && pwd -P)")" "$(sq "$th/log")" "$(sq "$(abs_cmd gcc)")" > "$th/home/bin/helper"
printf '#!/bin/sh\necho decoy >> %s\nexit 1\n' "$(sq "$th/decoy")" > "$th/~/bin/helper"
printf '#!/bin/bash\nexec helper "$@"\n' > "$th/tools/gcc"; chmod +x "$th/home/bin/helper" "$th/~/bin/helper" "$th/tools/gcc"
if (cd "$th" && HOME="$th/home" PATH="tools:~/bin:$PATH" "$cc" -fvcc-require-image-check "$sl/a.o" "$sl/b.o" -o app 2>"$out/stage.err") && [ -s "$th/log" ] && [ ! -e "$th/decoy" ]; then
  check_run "separate link: a '~' PATH entry: a bash wrapper's helper is the home directory's in the replay too" "$th/app"
else fail "separate link: a '~' PATH entry: $(head -3 "$out/stage.err"); decoy: $(cat "$th/decoy" 2>/dev/null)"; fi
rm -rf "$th"
#     PATH unset: the default (/usr/bin:/bin), where the host's gcc is.
#     A logging gcc in the caller's directory and in the recorded one
#     stays unused: no current-directory search is added.
if [ "$(abs_cmd gcc)" = /usr/bin/gcc ]; then
  rm -f "$sl/rp/cwdgcc.log"
  printf '#!/bin/sh\necho cwd >> %s\nexit 1\n' "$(sq "$sl/rp/cwdgcc.log")" | tee "$sl/rp/gcc" > "$sl/src/gcc"; chmod +x "$sl/rp/gcc" "$sl/src/gcc"
  if (cd "$sl/rp" && env -u PATH "$cc" --check-image=app 2>"$out/stage.err") && [ ! -e "$sl/rp/cwdgcc.log" ]; then pass "separate link: PATH unset: --check-image replays with /usr/bin/gcc, no gcc in a current directory run"
  else fail "separate link: PATH unset: $(head -3 "$out/stage.err"); cwd gcc: $(cat "$sl/rp/cwdgcc.log" 2>/dev/null)"; fi
  rm -f "$sl/rp/gcc" "$sl/src/gcc" "$sl/rp/cwdgcc.log"
else echo "SKIP separate link: PATH unset (gcc is not /usr/bin/gcc)"; fi
#     One source compiled twice (one tag): refused, its anchors would be
#     ambiguous.
printf 'int NAME(void) { return 1; }\n' > "$sl/src/twice.c"
(cd "$sl/src" && "$cc" -c -DNAME=f1 twice.c -o ../t1.o && "$cc" -c -DNAME=f2 twice.c -o ../t2.o)
"$cc" "$sl/a.o" "$sl/b.o" "$sl/t1.o" "$sl/t2.o" -o "$sl/app-twice" 2>"$out/stage.err" && fail "separate link: one source compiled twice must be refused" \
  || { grep -q "two lean-cc units with the tag" "$out/stage.err" && [ ! -e "$sl/app-twice" ] \
    && pass "separate link: one source compiled twice into one link is refused (one tag)" || fail "separate link: twice: $(head -3 "$out/stage.err")"; }
#     A shared library with a record (t1.o's only relocations are its
#     .eh_frame's, PC-relative into its own .text, so gcc makes one of
#     it) is foreign, its record neither replayed nor trusted (PIC PR 6c,
#     #722): the link is checked from a.o's and b.o's records alone.
if gcc -shared "$sl/t1.o" -o "$sl/libvccsh.so" 2>"$out/stage.err"; then
  sep_checked "a link with a shared library that gcc -shared made of a recorded object" "$sl/app-so" \
    "$sl/a.o" "$sl/b.o" -L"$sl" -Wl,--no-as-needed -lvccsh -Wl,-rpath,"$sl"
else fail "separate link: gcc -shared of a lean-cc object: $(head -3 "$out/stage.err")"; fi
#     PR 61's first review (Codex round 1) of the separate-link check.
#     An archive of lean-cc's units of which the link takes no member:
#     nothing is checked, so -fvcc-require-image-check refuses it.
printf 'int unused_fn(int x) { return x + 1; }\n' > "$sl/src/unused.c"
(cd "$sl/src" && "$cc" -c unused.c -o ../unused.o) && ar rcs "$sl/libunused.a" "$sl/unused.o"
if VCC_OBJDUMP=/nonexistent/objdump "$cc" -fvcc-require-image-check "$sl/ga.o" "$sl/gb.o" -L"$sl" -lunused -o "$sl/app-unused" 2>"$out/stage.err"; then
  fail "separate link: an unused archive of lean-cc units must not satisfy -fvcc-require-image-check"
elif grep -q "included none of the lean-cc units its inputs carry" "$out/stage.err" && [ ! -e "$sl/app-unused" ]; then
  pass "separate link: a link that takes no member of a recorded archive is refused under -fvcc-require-image-check"
else fail "separate link: unused archive: $(head -3 "$out/stage.err")"; fi
"$cc" "$sl/ga.o" "$sl/gb.o" -L"$sl" -lunused -o "$sl/app-unused" 2>"$out/stage.err" \
  && grep -q "check was not run: the link included none of the lean-cc units" "$out/stage.err" \
  && pass "separate link: without the flag, that link gets a note that nothing was checked" \
  || fail "separate link: unused archive without the flag: $(head -3 "$out/stage.err")"
#     A unit record of an earlier format (`vcc-unit-3`, which has no
#     level): an object given to the link, or an archive member it takes,
#     is refused by name (rebuild it) and nothing is published; a member
#     the link does not take has its notes scanned but is not replayed, so
#     the link is checked and runs.
#     (The old layout itself, as an older lean-cc wrote it: the unit's -S
#     text, its note's descriptor given the format word vcc-unit-3 and
#     no level, visibility or stack-clash field (fields 9 to 11), its length and
#     padding recomputed, then assembled.)
v3s() {  # SRC OUT.o: SRC (in $sl/src, compiled with -Iinc) with a vcc-unit-3 note
  (cd "$sl/src" && "$cc" -S -Iinc "$1" -o "$2.s") && python3 -I -c '
import re, sys
t = open(sys.argv[1]).read()
m = re.search(r"\n\t\.section \.note\.vcc\.unit,\"\",@note\n\t\.balign 4\n\t\.long 4\n\t\.long (\d+)\n\t\.long 1\n\t\.byte 86, 67, 67, 0\n((?:\t\.byte [0-9, ]+\n)+)\t\.balign 4\n", t)
assert m and t.count(".note.vcc.unit") == 1, "no single unit note"
d = bytes(int(x) for l in m.group(2).splitlines() for x in l.split(" ", 1)[1].split(", "))
assert len(d) == int(m.group(1))
fs = d.split(b"\0")
assert fs[0] == b"vcc-unit-10" and fs[-1] == b"" and len(fs) - 1 == 21 + int(fs[19]) + 2 * int(fs[20 + int(fs[19])]), fs[:20]
# vcc-unit-3: the fixed fields to the code model (without the
# trailing-array level, field 7), then CPATH, C_INCLUDE_PATH, the count
# and the counted arguments (no maps, no date and time of translation).
fs = [b"vcc-unit-3"] + fs[1:7] + fs[8:10] + fs[15:17] + fs[19:20 + int(fs[19])] + [b""]
d = b"\0".join(fs)
rows = "".join("\t.byte " + ", ".join(str(x) for x in d[k:k + 16]) + "\n" for k in range(0, len(d), 16))
note = "\n\t.section .note.vcc.unit,\"\",@note\n\t.balign 4\n\t.long 4\n\t.long %d\n\t.long 1\n\t.byte 86, 67, 67, 0\n%s\t.balign 4\n" % (len(d), rows)
open(sys.argv[2], "w").write(t[:m.start()] + note + t[m.end():])' "$2.s" "$2.v3.s" && as -o "$2" "$2.v3.s"
}
v3msg="a unit record of format 'vcc-unit-3', not this lean-cc's 'vcc-unit-10' (rebuild"
if v3s b.c "$sl/b3.o" && v3s unused.c "$sl/unused3.o" \
   && rm -f "$sl/libb3.a" "$sl/libunused3.a" && ar rcs "$sl/libb3.a" "$sl/b3.o" && ar rcs "$sl/libunused3.a" "$sl/unused3.o"; then
  rm -f "$sl/app-v3"
  if "$cc" "$sl/a.o" "$sl/b3.o" -o "$sl/app-v3" 2>"$out/stage.err"; then fail "separate link: an object with a vcc-unit-3 record must be refused"
  elif grep -qF "$v3msg" "$out/stage.err" && [ ! -e "$sl/app-v3" ]; then pass "separate link: an object with a vcc-unit-3 record is refused by name (rebuild it), nothing published"
  else fail "separate link: vcc-unit-3 object: $(head -3 "$out/stage.err")"; fi
  rm -f "$sl/app-v3m"
  if "$cc" "$sl/a.o" -L"$sl" -lb3 -o "$sl/app-v3m" 2>"$out/stage.err"; then fail "separate link: a taken archive member with a vcc-unit-3 record must be refused"
  elif grep -qF "$v3msg" "$out/stage.err" && [ ! -e "$sl/app-v3m" ]; then pass "separate link: an archive member the link takes with a vcc-unit-3 record is refused by name, nothing published"
  else fail "separate link: vcc-unit-3 member: $(head -3 "$out/stage.err")"; fi
  SEP_SECS=60 sep_checked "a link with an untaken vcc-unit-3 archive member" "$sl/app-v3u" "$sl/a.o" "$sl/b.o" -L"$sl" -lunused3
  #   The standalone replay (`--check-image=FILE`, its own note reading)
  #   of images gcc links (-z now, --emit-relocs): with b.o the image
  #   passes (the control), with b3.o it is refused by name.
  rm -f "$sl/app-v3c" "$sl/app-v3i"
  if gcc -Wl,-z,now -Wl,--emit-relocs "$sl/a.o" "$sl/b.o" -o "$sl/app-v3c" 2>"$out/stage.err" && "$cc" --check-image="$sl/app-v3c" 2>>"$out/stage.err" \
     && gcc -Wl,-z,now -Wl,--emit-relocs "$sl/a.o" "$sl/b3.o" -o "$sl/app-v3i" 2>>"$out/stage.err"; then
    if "$cc" --check-image="$sl/app-v3i" 2>"$out/stage.err"; then fail "separate link: --check-image of an image with a vcc-unit-3 record must be refused"
    elif grep -qF "$v3msg" "$out/stage.err"; then pass "separate link: --check-image of an image with a vcc-unit-3 record is refused by name (the same link with the current record passes)"
    else fail "separate link: --check-image, vcc-unit-3 image: $(head -3 "$out/stage.err")"; fi
  else fail "separate link: --check-image of the gcc-linked control, or the vcc-unit-3 image: $(head -3 "$out/stage.err")"; fi
else fail "separate link: the vcc-unit-3 objects"; fi
#     A linker script that discards one included unit's note: refused,
#     not taken for foreign code.
printf 'SECTIONS { /DISCARD/ : { *b.o(.note.vcc.unit) } } INSERT AFTER .bss;\n' > "$sl/drop-note.ld"
if "$cc" "$sl/a.o" "$sl/b.o" -Wl,-T,"$sl/drop-note.ld" -o "$sl/app-dropped" 2>"$out/stage.err"; then
  fail "separate link: a linker script discarding a unit's record must fail the link"
elif grep -q "of $sl/b.o among its discarded input sections" "$out/stage.err" \
    && grep -q "so a lean-cc unit would not be checked" "$out/stage.err" && [ ! -e "$sl/app-dropped" ]; then
  pass "separate link: a unit whose record the linker script discards fails the link (the link's map lists the record as discarded)"
else fail "separate link: discarded record: $(head -3 "$out/stage.err")"; fi
#     A map on standard output replaces the one the check reads: refused;
#     a map file of the user's is written and read.
"$cc" "$sl/a.o" "$sl/b.o" -Wl,-M -o "$sl/app-m" > /dev/null 2>"$out/stage.err" && fail "separate link: -Wl,-M must be refused for a checked link" \
  || { grep -q "map printed on standard output" "$out/stage.err" && pass "separate link: a link map on standard output is refused for a checked link" \
    || fail "separate link: -Wl,-M: $(head -3 "$out/stage.err")"; }
"$cc" "$sl/a.o" "$sl/b.o" -Wl,-Map="$sl/user.map" -o "$sl/app-map" 2>"$out/stage.err" && [ -s "$sl/user.map" ] && [ ! -s "$out/stage.err" ] \
  && check_run "separate link: a map file of the user's is written, and the check reads it" "$sl/app-map" \
  || fail "separate link: -Wl,-Map=FILE: $(head -3 "$out/stage.err")"
#     A linker query writes no output: an existing output is neither read
#     nor removed, and the staged link of recorded objects says so (the
#     reserved staging file is no output of ld's; #385, a4).
#     ld answers each (its answer on standard output) before the driver
#     fails; --print-sysroot's default answer can be empty, so the test
#     gives a sysroot to make it observable.
for q in --version --target-help "--sysroot=$sl/sysr,--print-sysroot"; do
  case $q in --version) ans='GNU ld' ;; --target-help) ans='elf_x86_64' ;; *) ans="$sl/sysr" ;; esac
  rm -f "$sl/keep" "$sl/keep.orig"
  cp "$sl/app" "$sl/keep" && cp "$sl/app" "$sl/keep.orig" || { fail "separate link: a linker query ($q): seeding the output failed"; continue; }
  if "$cc" "$sl/a.o" "$sl/b.o" -Wl,"$q" -o "$sl/keep" > "$out/stage.out" 2>"$out/stage.err"; then
    fail "separate link: a linker query ($q) of recorded objects must fail (no output)"
  elif grep -q "the linker wrote no output" "$out/stage.err" && cmp -s "$sl/keep" "$sl/keep.orig" \
       && grep -qF -- "$ans" "$out/stage.out"; then
    pass "separate link: a linker query ($q) of recorded objects is no output, the existing checked output left alone"
  else fail "separate link: -Wl,$q of recorded objects: $(tail -2 "$out/stage.err")"; fi
done
#     The control: a query of foreign objects alone runs gcc's line, an
#     existing output named by -o left as it was.
rm -f "$sl/keep" "$sl/keep.orig"
cp "$sl/app" "$sl/keep" && cp "$sl/app" "$sl/keep.orig" || fail "separate link: a foreign linker query: seeding the output failed"
if "$cc" "$sl/ga.o" -Wl,--version -o "$sl/keep" > "$out/stage.out" 2>"$out/stage.err" && has 'GNU ld' < "$out/stage.out" \
   && cmp -s "$sl/keep" "$sl/keep.orig"; then
  pass "separate link: a linker query of a foreign object with -o: answered, the existing output left alone"
else fail "separate link: a linker query of a foreign object with -o: $(tail -2 "$out/stage.err")"; fi
rm -f "$sl/keep" "$sl/keep.orig"
#     A write of the build that clobbers a file the replay reads (here
#     the dependency file of a unit compiled in the same link, named
#     over a recorded unit's header) is not refused before it runs: the
#     replay then reads the changed header, the check fails, and no
#     image is published (the dependency file is, over the header; a
#     false failure, never a false pass; docs/DRIVER.md).
#     The control, the same link with the dependency file elsewhere,
#     links checked; the output seeded before the clobbering link is
#     left as it was, and the refusal is the replay's, of a.c. (One -MT
#     for both, so the clobbered header is the control's .d byte for
#     byte.)
cp "$sl/src/inc/h.h" "$sl/h.h.keep"
printf 'int extra_c(void) { return 0; }\n' > "$sl/c.c"
echo old > "$sl/app-clob"; cp "$sl/app-clob" "$out/app-clob.seed"
if ! "$cc" -fvcc-require-image-check -MD -MT clob -MF "$sl/c.d" "$sl/c.c" "$sl/a.o" "$sl/b.o" -o "$sl/app-ctl" 2>"$out/stage.err" || [ ! -x "$sl/app-ctl" ]; then
  fail "separate link: the control link with the dependency file elsewhere: $(head -3 "$out/stage.err")"
elif "$cc" -MD -MT clob -MF "$sl/src/inc/h.h" "$sl/c.c" "$sl/a.o" "$sl/b.o" -o "$sl/app-clob" 2>"$out/stage.err"; then
  fail "separate link: a dependency file written over a recorded unit's header must fail the check"
elif cmp -s "$sl/src/inc/h.h" "$sl/c.d" && cmp -s "$sl/app-clob" "$out/app-clob.seed" \
   && grep -q "the unit [^ ]*a\.c (compiled in [^)]*) \(cannot be recompiled\|recompiles to other assembly\)" "$out/stage.err"; then
  pass "separate link: a build write over a header the replay reads fails a.c's replay, the output left as it was; with the dependency file elsewhere it links checked"
else fail "separate link: a write over a replayed header: $(head -3 "$out/stage.err")"; fi
cp "$sl/h.h.keep" "$sl/src/inc/h.h"
#     A recorded unit whose source is gone (its directory still there)
#     cannot be replayed: the checked link is refused, the output left as
#     it was (#378's seventh review).
mkdir -p "$sl/gone"; printf 'int main(void) { return 0; }\n' > "$sl/gone/g.c"
echo old > "$sl/gone/app"; cp "$sl/gone/app" "$out/gone.seed"
if ! (cd "$sl/gone" && "$cc" -c g.c 2>"$out/stage.err"); then fail "separate link: a gone source: the compile: $(head -3 "$out/stage.err")"
elif rm "$sl/gone/g.c" && (cd "$sl/gone" && "$cc" g.o -o app 2>"$out/stage.err"); then fail "separate link: a recorded unit whose source is gone must fail the check"
elif grep -q "the unit [^ ]*g\.c (compiled in [^)]*) cannot be recompiled" "$out/stage.err" && cmp -s "$sl/gone/app" "$out/gone.seed"; then
  pass "separate link: a recorded unit whose source is gone refuses the checked link, the output left as it was"
else fail "separate link: a gone source: $(head -3 "$out/stage.err")"; fi
#     The replay writes no dependency file, whatever the environment says.
rm -f "$sl/deps.out"
SUNPRO_DEPENDENCIES="$sl/deps.out x" "$cc" "$sl/a.o" "$sl/b.o" -o "$sl/app-env" 2>"$out/stage.err" \
  && SUNPRO_DEPENDENCIES="$sl/deps.out x" DEPENDENCIES_OUTPUT="$sl/deps.out" "$cc" --check-image="$sl/app-env" 2>>"$out/stage.err" \
  && [ ! -e "$sl/deps.out" ] && pass "separate link: the replay writes no dependency file (SUNPRO_DEPENDENCIES, DEPENDENCIES_OUTPUT)" \
  || fail "separate link: dependency variables: $(ls "$sl/deps.out" 2>&1) $(head -3 "$out/stage.err")"
#     The replay preprocesses in the compile's directory, with the
#     arguments as spelled: -include finds the header through -I as it
#     did, not a same-named file where the link runs, and __FILE__ is as
#     given (sizeof "m.c" is 4).
mkdir -p "$sl/inc6/src/inc" "$sl/inc6/link"
printf '#define VAL 3\n' > "$sl/inc6/src/inc/config.h"; printf '#define VAL 9\n' > "$sl/inc6/link/config.h"
printf 'int main(void) { return VAL + sizeof __FILE__; }\n' > "$sl/inc6/src/m.c"
(cd "$sl/inc6/src" && "$cc" -Iinc -include config.h -c m.c -o ../link/m.o) \
  && (cd "$sl/inc6/link" && "$cc" m.o -o app 2>"$out/stage.err") && [ ! -s "$out/stage.err" ]
"$sl/inc6/link/app"; rc=$?
[ "$rc" -eq 7 ] && pass "separate link: the replay reads -include and __FILE__ as the compile did (in its directory)" \
  || fail "separate link: replay directory: exit $rc, $(head -3 "$out/stage.err")"
#     Libraries are found as the link finds them: a freestanding link is
#     static (so -lfoo is libfoo.a, not libfoo.so), and --pop-state
#     restores the state --push-state saved.
mkdir -p "$sl/lib7"
printf 'int foo(void) { return 7; }\n' > "$sl/lib7/foo.c"; printf 'int foo(void) { return 8; }\n' > "$sl/lib7/gfoo.c"
printf 'int foo(void);\nint main(void) { return foo(); }\n' > "$sl/lib7/m.c"
(cd "$sl/lib7" && "$cc" -c foo.c && ar rcs libfoo.a foo.o && gcc -shared -fPIC gfoo.c -o libfoo.so && "$cc" -c m.c) 2>"$out/stage.err"
(cd "$sl/lib7" && "$cc" -fvcc-require-image-check -nostdlib m.o -L. -lfoo -o free 2>"$out/stage.err") && "$sl/lib7/free"; rc=$?
[ "$rc" -eq 7 ] && pass "separate link: a freestanding link scans libfoo.a, which its -static selects over libfoo.so" \
  || fail "separate link: freestanding -l: exit $rc, $(head -3 "$out/stage.err")"
#     A rebuild of a link of C and a used recorded archive member with
#     -MD, the dependency file of the first build left in place: both
#     builds link, checked (#378's first review: no overwrite refusal).
#     The second build's dependency file is the new one: mm.c gains an
#     include in between, which it names.
rm -f "$sl/lib7/mdapp" "$sl/lib7/mdapp.d"; rc=1; fresh=no; cp "$sl/lib7/m.c" "$sl/lib7/mm.c"; printf '#define MMH 1\n' > "$sl/lib7/mmh.h"
if (cd "$sl/lib7" && "$cc" -fvcc-require-image-check -MD mm.c libfoo.a -o mdapp 2>"$out/stage.err") \
   && { "$sl/lib7/mdapp"; [ $? -eq 7 ]; } && [ -s "$sl/lib7/mdapp.d" ] \
   && ! has 'mmh\.h' < "$sl/lib7/mdapp.d"; then
  { printf '#include "mmh.h"\n'; cat "$sl/lib7/m.c"; } > "$sl/lib7/mm.c"
  if (cd "$sl/lib7" && "$cc" -fvcc-require-image-check -MD mm.c libfoo.a -o mdapp 2>"$out/stage.err"); then "$sl/lib7/mdapp"; rc=$?; else rc=1; fi
  has 'mmh\.h' < "$sl/lib7/mdapp.d" && fresh=yes
fi
[ "$rc" -eq 7 ] && [ "$fresh" = yes ] && pass "separate link: a -MD link of C and a recorded archive member rebuilds over its dependency file, checked" \
  || fail "separate link: -MD rebuild with a recorded archive: exit $rc, mdapp.d refreshed: $fresh, $(head -3 "$out/stage.err")"
#     ld also searches its default script's SEARCH_DIRs, after every -L,
#     read against the sysroot (Codex round 6 on PR 61): a recorded
#     archive in SYSROOT/usr/local/lib64 is scanned, not refused.
mkdir -p "$sl/srt/usr/local/lib64" && rm -f "$sl/srt/usr/local/lib64/libsrfoo.a" && ar rcs "$sl/srt/usr/local/lib64/libsrfoo.a" "$sl/lib7/foo.o"
(cd "$sl/lib7" && "$cc" -fvcc-require-image-check -nostdlib --sysroot="$sl/srt" m.o -lsrfoo -o srapp 2>"$out/stage.err") && "$sl/lib7/srapp"; rc=$?
[ "$rc" -eq 7 ] && pass "separate link: a recorded archive in ld's default directory under the sysroot is scanned" \
  || fail "separate link: -l from ld's SEARCH_DIR: exit $rc, $(head -3 "$out/stage.err")"
#     The sysroot is the linker's own, a forwarded -Wl,--sysroot, which
#     overrides the driver's (Codex round 1 on PR #128).
(cd "$sl/lib7" && "$cc" -fvcc-require-image-check -nostdlib --sysroot=/nonexistent -Wl,--sysroot="$sl/srt" m.o -lsrfoo -o srapp2 2>"$out/stage.err") && "$sl/lib7/srapp2"; rc=$?
[ "$rc" -eq 7 ] && pass "separate link: ld's default directory is read against the forwarded -Wl,--sysroot" \
  || fail "separate link: -l from ld's SEARCH_DIR under -Wl,--sysroot: exit $rc, $(head -3 "$out/stage.err")"
#     The default directories are those of the linker -fuse-ld selects
#     (Codex round 1 on PR #128): an ld.bfd in a -B directory, with a
#     sysroot of its own.
mkdir -p "$sl/fl/bin" "$sl/fl/srt/usr/local/lib64" && rm -f "$sl/fl/srt/usr/local/lib64/libflfoo.a" && ar rcs "$sl/fl/srt/usr/local/lib64/libflfoo.a" "$sl/lib7/foo.o"
printf '#!/bin/sh\nexec "%s" "--sysroot=%s" "$@"\n' "$(command -v ld.bfd || command -v ld)" "$sl/fl/srt" > "$sl/fl/bin/ld.bfd"; chmod +x "$sl/fl/bin/ld.bfd"
(cd "$sl/lib7" && "$cc" -fvcc-require-image-check -nostdlib -B"$sl/fl/bin/" -fuse-ld=bfd m.o -lflfoo -o flapp 2>"$out/stage.err") && "$sl/lib7/flapp"; rc=$?
[ "$rc" -eq 7 ] && pass "separate link: ld's default directories are those of the linker -fuse-ld selects" \
  || fail "separate link: -fuse-ld and ld's SEARCH_DIR: exit $rc, $(head -3 "$out/stage.err")"
#     With a linker script of the link's own (-T), ld does not search its
#     default directories, and where it looks next is the script's: a -l
#     not in the -L directories refuses a link with records (Codex round 1
#     on PR #128), rather than the scan guessing.
printf 'SEARCH_DIR("%s")\n' "$sl/fl" > "$sl/lib7/own.ld"
if (cd "$sl/lib7" && "$cc" -fvcc-require-image-check -nostdlib --sysroot="$sl/srt" -T own.ld m.o -lsrfoo -o tapp 2>"$out/stage.err"); then
  fail "separate link: -T with a -l outside the -L directories must be refused"
elif grep -q "where ld looks for it next is not modelled" "$out/stage.err" && [ ! -e "$sl/lib7/tapp" ]; then
  pass "separate link: -T with a -l outside the -L directories is refused, not guessed"
else fail "separate link: -T and -l: $(head -3 "$out/stage.err")"; fi
(cd "$sl/lib7" && "$cc" -fvcc-require-image-check m.o -L. -Wl,--push-state,-Bstatic -Wl,--push-state,-Bdynamic -Wl,--pop-state -lfoo -Wl,--pop-state -o pop 2>"$out/stage.err") \
  && "$sl/lib7/pop"; rc=$?
[ "$rc" -eq 7 ] && pass "separate link: --pop-state restores the static state the scan resolves -lfoo in" \
  || fail "separate link: --pop-state: exit $rc, $(head -3 "$out/stage.err")"
(cd "$sl/lib7" && "$cc" m.o -L. -Wl,--pop-state -lfoo -o unmod 2>"$out/stage.err") && fail "separate link: a state the scan cannot model must be refused" \
  || { grep -q "cannot be known before it runs" "$out/stage.err" && pass "separate link: a linker state the scan cannot model (a --pop-state alone) is refused with records" \
    || fail "separate link: unmodelled state: $(head -3 "$out/stage.err")"; }
#     A thin archive of a regular archive (ar -T: /NAMEOFFSET:MEMBEROFFSET).
rm -f "$sl/reg.a" "$sl/nest.a"
(cd "$sl" && ar rcs reg.a b.o && ar -rcsT nest.a reg.a)
sep_checked "a thin archive of a regular archive" "$sl/app-nest" "$sl/a.o" "$sl/nest.a"
#     Foreign assembly is scanned in linear time.
{ printf '\t.text\n\t.globl main\nmain:\n'; yes $'\tnop' | head -100000; printf '\txor %%eax, %%eax\n\tret\n'; } > "$sl/big.s"
timeout 30 "$cc" "$sl/big.s" -o "$sl/app-big" 2>"$out/stage.err" && "$sl/app-big" \
  && pass "separate link: 100,000 lines of foreign assembly are scanned quickly (under 30 s)" \
  || fail "separate link: big assembly: $(head -3 "$out/stage.err")"
#     -### reads no input: the decision for an object link is conditional,
#     not a refusal for want of records.
"$cc" -### -fvcc-require-image-check "$sl/a.o" "$sl/b.o" -o "$sl/app-dry" > /dev/null 2>"$out/stage.err" \
  && grep -q "this plan is conditional" "$out/stage.err" \
  && pass "separate link: -### says the check of an object link is conditional, and does not refuse it" \
  || fail "separate link: -###: $(head -3 "$out/stage.err")"
#     PR 61's second review (Codex round 2) of the separate-link check.
#     A record's options reach no subprocess unless the frontend takes
#     them: an object whose record has -o FILE refuses the link (the
#     object is always included), writing nothing; in an archive member
#     the link does not include, nothing is run for it.
python3 -I - "$sl" > "$sl/evil.s" <<'PY'
import sys
sl = sys.argv[1]
fs = ["vcc-unit-10", "evil.c", sl + "/src/evil.c", sl + "/src", "evil_1", "0" * 16, "", "0", "", "0", "O0", "", "", "", "", "", "", "", "", "2", "-o", sl + "/evil.dep", "0"]
d = "".join(f + "\0" for f in fs).encode()
print('\t.section .note.vcc.unit,"",@note\n\t.balign 4\n\t.long 4\n\t.long %d\n\t.long 1\n\t.byte 86, 67, 67, 0' % len(d))
for i in range(0, len(d), 16):
    print("\t.byte " + ", ".join(str(b) for b in d[i:i + 16]))
print("\t.balign 4\n\t.text\n\t.globl evil_fn\nevil_fn:\n\tret")
PY
printf 'int evil_fn(void) { return 0; }\n' > "$sl/src/evil.c"
gcc -c "$sl/evil.s" -o "$sl/evil.o" && rm -f "$sl/libevil.a" && ar rcs "$sl/libevil.a" "$sl/evil.o"
cp "$sl/app" "$sl/app-evil"; rm -f "$sl/evil.dep"
"$cc" "$sl/a.o" "$sl/b.o" "$sl/evil.o" -o "$sl/app-evil" 2>"$out/stage.err" && fail "separate link: a record with options the frontend does not take must refuse the link" \
  || { grep -q "is not supported with C input" "$out/stage.err" && [ ! -e "$sl/evil.dep" ] \
    && pass "separate link: a record's options are validated before anything runs for it (refused, nothing written)" \
    || fail "separate link: unvalidated record: $(ls "$sl/evil.dep" 2>&1) $(head -3 "$out/stage.err")"; }
cp "$sl/app" "$sl/app-evil2"
"$cc" "$sl/a.o" "$sl/b.o" -L"$sl" -levil -o "$sl/app-evil2" 2>"$out/stage.err" && [ ! -e "$sl/evil.dep" ] \
  && check_run "separate link: nothing runs for the record of an archive member the link does not include" "$sl/app-evil2" \
  || fail "separate link: unused member's record: $(ls "$sl/evil.dep" 2>&1) $(head -3 "$out/stage.err")"
#     The map is read by its columns: an object whose relative path
#     starts with 0x is an owner like any other.
cp "$sl/b.o" "$sl/0xb.o"
printf 'SECTIONS { /DISCARD/ : { *0xb.o(.note.vcc.unit) } } INSERT AFTER .bss;\n' > "$sl/drop-0x.ld"
if (cd "$sl" && "$cc" a.o 0xb.o -Wl,-T,drop-0x.ld -o app-0x 2>"$out/stage.err"); then
  fail "separate link: a discarded record of 0xb.o must fail the link"
elif grep -q "input section .note.vcc.unit of 0xb.o among its discarded input sections" "$out/stage.err" \
    && grep -q "so a lean-cc unit would not be checked" "$out/stage.err" && [ ! -e "$sl/app-0x" ]; then
  pass "separate link: the map's owner 0xb.o (a relative path starting with 0x) is read, and its discarded record fails the link"
else fail "separate link: 0x owner: $(head -3 "$out/stage.err")"; fi
#     A relative CPATH directory is read against the compile's directory,
#     which the record keeps even for an absolute source path.
mkdir -p "$sl/cp9/inc"; printf '#define V 7\n' > "$sl/cp9/inc/v.h"
printf '#include "v.h"\nint main(void) { return V; }\n' > "$sl/cp9/m.c"
(cd "$sl/cp9" && CPATH=inc "$cc" -c "$sl/cp9/m.c" -o m.o && "$cc" -fvcc-require-image-check m.o -o app 2>"$out/stage.err") \
  && "$sl/cp9/app"; rc=$?
[ "$rc" -eq 7 ] && pass "separate link: a unit compiled with a relative CPATH directory replays in its directory, with that CPATH (the link sets none)" \
  || fail "separate link: CPATH: exit $rc, $(head -3 "$out/stage.err")"
#     PR 61's third review: the include-path variables of the compile are
#     the replay's, though the link sets none, or others.
mkdir -p "$sl/cp9/other"; printf '#define V 9\n' > "$sl/cp9/other/v.h"
(cd "$sl/cp9" && C_INCLUDE_PATH=inc "$cc" -c "$sl/cp9/m.c" -o mi.o && C_INCLUDE_PATH=other CPATH=other "$cc" -fvcc-require-image-check mi.o -o appi 2>"$out/stage.err") \
  && "$sl/cp9/appi"; rc=$?
[ "$rc" -eq 7 ] && pass "separate link: the replay searches the compile's C_INCLUDE_PATH, not the link's" \
  || fail "separate link: C_INCLUDE_PATH: exit $rc, $(head -3 "$out/stage.err")"
#     A definition removed from the source since its compile: the image
#     holds the old object's code, which the replay lacks; refused, by the
#     link and by --check-image of an image linked before.
mkdir -p "$sl/st2"
printf 'int f(void) { return 1; }\nint g(void) { return 2; }\n' > "$sl/st2/aux.c"
printf 'int f(void);\nint main(void) { return f(); }\n' > "$sl/st2/m.c"
(cd "$sl/st2" && "$cc" -c aux.c && "$cc" -c m.c && "$cc" -fvcc-require-image-check aux.o m.o -o app0) 2>"$out/stage.err" \
  || fail "separate link: the definition-removed fixture: $(head -3 "$out/stage.err")"
printf 'int f(void) { return 1; }\nint g(void);\n' > "$sl/st2/aux.c"
if (cd "$sl/st2" && "$cc" aux.o m.o -o app1 2>"$out/stage.err"); then fail "separate link: a definition removed after -c must fail the link"
elif grep -q "aux.c (compiled in .*) recompiles to other assembly.*rebuild the object from aux.c" "$out/stage.err" && [ ! -e "$sl/st2/app1" ]; then
  pass "separate link: a definition removed from a source since its compile refuses the link (its old code is not taken for foreign)"
else fail "separate link: removed definition: $(head -3 "$out/stage.err")"; fi
if "$cc" --check-image="$sl/st2/app0" 2>"$out/stage.err"; then fail "separate link: --check-image of a unit whose definition was removed since must fail"
elif grep -q "recompiles to other assembly.*rebuild the object" "$out/stage.err"; then
  pass "separate link: --check-image from records refuses a unit whose source lost a definition since its compile"
else fail "separate link: --check-image, removed definition: $(head -3 "$out/stage.err")"; fi
#     A map owner lib.a(debug).a(helper.o) is a member of the archive
#     that has it (lib.a(debug).a), not of an lib.a without it: a stale
#     helper.o is found, and refused.
mkdir -p "$sl/nest2"
printf 'int helper(void) { return 4; }\n' > "$sl/nest2/helper.c"
printf 'int helper(void);\nint main(void) { return helper(); }\n' > "$sl/nest2/m.c"
printf 'int other(void) { return 5; }\n' > "$sl/nest2/other.c"
(cd "$sl/nest2" && "$cc" -c helper.c && "$cc" -c m.c && "$cc" -c other.c && ar rcs 'lib.a(debug).a' helper.o && ar rcs lib.a other.o) 2>"$out/stage.err" \
  || fail "separate link: the nested-owner fixture: $(head -3 "$out/stage.err")"
(cd "$sl/nest2" && "$cc" -fvcc-require-image-check m.o 'lib.a(debug).a' -o app 2>"$out/stage.err") && "$sl/nest2/app"; rc=$?
[ "$rc" -eq 4 ] && pass "separate link: a member of an archive named lib.a(debug).a is checked, beside an lib.a" \
  || fail "separate link: nested owner: exit $rc, $(head -3 "$out/stage.err")"
printf 'int helper(void) { return 6; }\n' > "$sl/nest2/helper.c"
if (cd "$sl/nest2" && "$cc" m.o 'lib.a(debug).a' -o app2 2>"$out/stage.err"); then fail "separate link: a stale member of lib.a(debug).a must fail the link"
elif grep -q "helper.c (compiled in .*) recompiles to other assembly" "$out/stage.err" && [ ! -e "$sl/nest2/app2" ]; then
  pass "separate link: the map's lib.a(debug).a(helper.o) is read as the member that exists (its stale unit refused)"
else fail "separate link: nested owner, stale: $(head -3 "$out/stage.err")"; fi
#     The library directory of gcc's -B comes before the linker's -Wl,-L,
#     as ld searches them.
mkdir -p "$sl/bord/bdir" "$sl/bord/wl"
(cd "$sl/bord" && cp "$sl/lib7/foo.c" "$sl/lib7/m.c" . && "$cc" -c foo.c && ar rcs bdir/libfoo.a foo.o \
  && gcc -c "$sl/lib7/gfoo.c" -o gfoo.o && ar rcs wl/libfoo.a gfoo.o && "$cc" -c m.c) 2>"$out/stage.err"
(cd "$sl/bord" && "$cc" -fvcc-require-image-check -B"$sl/bord/bdir/" -Wl,-L"$sl/bord/wl" m.o -lfoo -o app 2>"$out/stage.err") && "$sl/bord/app"; rc=$?
[ "$rc" -eq 7 ] && pass "separate link: -lfoo is found in the -B directory before a -Wl,-L one, as ld finds it" \
  || fail "separate link: -B before -Wl,-L: exit $rc, $(head -3 "$out/stage.err")"
#     PR 61's fourth review, and PIC PR 6c (#722). A shared library with
#     records that a linker script loads (its notes are not copied into
#     the image) is foreign, as a named one is: the link is checked from
#     m.o's record, refused when the check cannot run, and calls foo. The
#     library's source is moved away first: its unit is not replayed.
mkdir -p "$sl/dso"
printf 'int foo(void) { return 3; }\n' > "$sl/dso/foo.c"; printf 'int foo(void);\nint main(void) { return foo(); }\n' > "$sl/dso/m.c"
(cd "$sl/dso" && "$cc" -c foo.c && gcc -shared foo.o -o libfs.so && mv foo.c foo.c.away && "$cc" -c m.c && gcc -c m.c -o gm.o \
  && printf 'INPUT(libfs.so)\n' > fs.ld) 2>"$out/stage.err" \
  || fail "separate link: the DSO fixture: $(head -3 "$out/stage.err")"
#     The library's records are not the link's: gcc's main with it has
#     no unit to check, which -fvcc-require-image-check refuses.
if (cd "$sl/dso" && "$cc" -fvcc-require-image-check gm.o libfs.so -o gapp 2>"$out/stage.err"); then
  fail "separate link: a recorded DSO's records must not make a link of gcc's code checked"
elif grep -q "no lean-cc unit record in its inputs" "$out/stage.err" && [ ! -e "$sl/dso/gapp" ]; then
  pass "separate link: a recorded DSO's records do not count: gcc's main with it is refused under -fvcc-require-image-check"
else fail "separate link: gcc's main with a recorded DSO: $(head -3 "$out/stage.err")"; fi
if (cd "$sl/dso" && VCC_OBJDUMP=/nonexistent/objdump "$cc" -fvcc-require-image-check m.o fs.ld -Wl,-rpath,"$sl/dso" -o app 2>"$out/stage.err"); then
  fail "separate link: DSO from a linker script: the check did not run (it passed with no disassembler)"
elif ! grep -q "independent disassembler" "$out/stage.err" || [ -e "$sl/dso/app" ]; then
  fail "separate link: DSO from a linker script, no disassembler: $(head -3 "$out/stage.err")"
elif (cd "$sl/dso" && "$cc" -fvcc-require-image-check m.o fs.ld -Wl,-rpath,"$sl/dso" -o app 2>"$out/stage.err") && [ ! -s "$out/stage.err" ]; then
  (cd "$sl/dso" && ./app); rc=$?
  [ "$rc" = 3 ] && pass "separate link: a shared library with records that a linker script loads is foreign: the link is checked and runs" \
    || fail "separate link: DSO from a linker script: exit $rc, not 3"
else fail "separate link: DSO from a linker script: $(head -3 "$out/stage.err")"; fi
#     A map owner lib.a(x.o) that is also an object of that name: refused.
mkdir -p "$sl/lit"
printf 'int x(void) { return 2; }\n' > "$sl/lit/x.c"; printf 'int x(void);\nint main(void) { return x(); }\n' > "$sl/lit/m.c"
(cd "$sl/lit" && "$cc" -c x.c && "$cc" -c m.c && ar rcs lib.a x.o && cp x.o 'lib.a(x.o)') 2>"$out/stage.err" \
  || fail "separate link: the literal-owner fixture: $(head -3 "$out/stage.err")"
if (cd "$sl/lit" && "$cc" m.o lib.a -o app 2>"$out/stage.err"); then fail "separate link: an owner that is both a file and a member must be refused"
elif grep -q "which is an object file of that name and also reads as a member of lib.a" "$out/stage.err" && [ ! -e "$sl/lit/app" ]; then
  pass "separate link: a map owner lib.a(x.o) that is also an object of that name is refused"
else fail "separate link: literal owner: $(head -3 "$out/stage.err")"; fi
#     The link and gcc's search path are read in the C locale: a checked
#     link under a translated one (fr_BE, if ld's French is installed).
if locale -a 2>/dev/null | has -x 'fr_BE.utf8' && [ -e /usr/share/locale/fr/LC_MESSAGES/ld.mo ]; then
  LC_ALL=fr_BE.utf8 "$cc" -fvcc-require-image-check "$sl/a.o" "$sl/b.o" -o "$sl/app-fr" 2>"$out/stage.err" \
    && check_run "separate link: a checked link under LC_ALL=fr_BE.utf8 reads its map (the link runs in the C locale)" "$sl/app-fr" \
    || fail "separate link: LC_ALL=fr_BE.utf8: $(head -3 "$out/stage.err")"
  (cd "$sl/bord" && LC_ALL=fr_BE.utf8 "$cc" -fvcc-require-image-check -B"$sl/bord/bdir/" -Wl,-L"$sl/bord/wl" m.o -lfoo -o app-fr 2>"$out/stage.err") && "$sl/bord/app-fr"; rc=$?
  [ "$rc" -eq 7 ] && pass "separate link: gcc's library path is read under LC_ALL=fr_BE.utf8 (in the C locale)" \
    || fail "separate link: -B under fr_BE: exit $rc, $(head -3 "$out/stage.err")"
else echo "SKIP separate link: no fr_BE.utf8 locale with ld's French messages"; fi
#     The link's gcc gets LC_ALL=C, and LANG is left as it was (the
#     frontend's own preprocessing clears both, as before).
mkdir -p "$sl/envgcc"
printf '#!/bin/sh\nprintf "%%s|%%s\\n" "${LC_ALL-unset}" "${LANG-unset}" >> "%s"\nexec %s "$@"\n' "$sl/envgcc/log" "$(command -v gcc)" > "$sl/envgcc/gcc"
chmod +x "$sl/envgcc/gcc"; rm -f "$sl/envgcc/log"
env -u LC_ALL LANG=de_DE.utf8 PATH="$sl/envgcc:$PATH" "$cc" "$sl/a.o" "$sl/b.o" -o "$sl/app-env2" 2>"$out/stage.err" \
  && grep -qx 'C|de_DE.utf8' "$sl/envgcc/log" \
  && pass "separate link: the link's gcc runs with LC_ALL=C, LANG as it was" \
  || fail "separate link: the link's environment: $(cat "$sl/envgcc/log" 2>&1 | head -3) $(head -3 "$out/stage.err")"
#     The user's map is written before the output is published: one that
#     cannot be written leaves an existing output as it was.
printf 'an earlier output\n' > "$sl/app-keep"; cp "$sl/app-keep" "$sl/app-keep.orig"
if "$cc" "$sl/a.o" "$sl/b.o" -Wl,-Map="$sl/no-such-dir/u.map" -o "$sl/app-keep" 2>"$out/stage.err"; then fail "separate link: a map that cannot be written must fail the link"
elif cmp -s "$sl/app-keep" "$sl/app-keep.orig"; then
  pass "separate link: a user's map that cannot be written fails the link, the existing output unchanged"
else fail "separate link: map write failure: the output changed; $(head -3 "$out/stage.err")"; fi
#     A link outside the check's scope keeps its map on standard output.
"$cc" -Wl,-z,lazy "$sl/a.o" "$sl/b.o" -Wl,-M -o "$sl/app-pm" > "$out/pm.out" 2>"$out/stage.err" \
  && grep -q "Linker script and memory map" "$out/pm.out" && grep -q "check was not run" "$out/stage.err" \
  && pass "separate link: -z lazy -Wl,-M prints the map (the link is not checked, so it needs none)" \
  || fail "separate link: -z lazy -Wl,-M: $(head -3 "$out/stage.err")"
mkdir -p "$sl/res"
#     The resolved-input fixture: the objects and a library -l finds.
(cd "$sl/res" && cp "$sl/lib7/foo.o" "$sl/lib7/m.o" . && rm -f libf.a && ar rcs libf.a foo.o) 2>"$out/stage.err" || fail "separate link: the resolved-input fixture: $(head -3 "$out/stage.err")"
#     GCC's LTO: a foreign object of gcc -flto is compiled at the link to
#     a temporary object gcc removes, which the map loads; the checked
#     link takes it for foreign code.
mkdir -p "$sl/lto"
printf 'int g(void) { return 4; }\n' > "$sl/lto/g.c"; printf 'int g(void);\nint main(void) { return g(); }\n' > "$sl/lto/m.c"
(cd "$sl/lto" && gcc -flto -O1 -c g.c -o g.o && "$cc" -c m.c) 2>"$out/stage.err" || fail "separate link: the LTO fixture: $(head -3 "$out/stage.err")"
(cd "$sl/lto" && "$cc" -fvcc-require-image-check m.o g.o -o app 2>"$out/stage.err") && "$sl/lto/app"; rc=$?
[ "$rc" -eq 4 ] && pass "separate link: a lean-cc object with a gcc -flto object is checked (gcc's ltrans object is foreign)" \
  || fail "separate link: lean-cc with gcc -flto: exit $rc, $(head -3 "$out/stage.err")"
#     With TMP a directory gcc cannot write, gcc's temporaries go to /tmp
#     (libiberty's choose_tmpdir), and so does the driver's expectation
#     of them (Codex round 6 on PR 61).
mkdir -p "$sl/lto/ro"; chmod 0500 "$sl/lto/ro"
if [ -w "$sl/lto/ro" ]; then
  # Root (or CAP_DAC_OVERRIDE) may still write there, so the fallback
  # would not be exercised (Codex round 5 on PR #128).
  pass "separate link: gcc -flto with an unwritable TMP: skipped, this process can write a 0500 directory"
else
  (cd "$sl/lto" && env -u TMPDIR -u TEMP TMP="$sl/lto/ro" "$cc" -fvcc-require-image-check m.o g.o -o app-ro 2>"$out/stage.err") && "$sl/lto/app-ro"; rc=$?
  [ "$rc" -eq 4 ] && pass "separate link: gcc -flto with an unwritable TMP (gcc's temporaries in /tmp) is checked" \
    || fail "separate link: gcc -flto with an unwritable TMP: exit $rc, $(head -3 "$out/stage.err")"
fi
chmod 0700 "$sl/lto/ro"
#     An explicit archive with an unused 32-bit member: skipped, as ld
#     skips it.
printf '\t.text\n\t.globl other32\nother32:\n\tret\n' | as --32 -o "$sl/res/o32.o"
(cd "$sl/res" && rm -f mix.a && ar rcs mix.a foo.o o32.o) && (cd "$sl/res" && "$cc" -fvcc-require-image-check m.o mix.a -o app-mix 2>"$out/stage.err") && "$sl/res/app-mix"; rc=$?
[ "$rc" -eq 7 ] && pass "separate link: an explicit archive's unused 32-bit member is skipped, the link checked" \
  || fail "separate link: explicit mixed archive: exit $rc, $(head -3 "$out/stage.err")"
#     A thin archive's member whose file is gone, which the link does not
#     need: not an error.
printf 'int unused_fn(void) { return 9; }\n' > "$sl/res/un.c"
(cd "$sl/res" && gcc -c un.c -o un.o && rm -f thin2.a && ar rcsT thin2.a foo.o un.o && rm un.o) \
  && (cd "$sl/res" && "$cc" -fvcc-require-image-check m.o thin2.a -o app-thin 2>"$out/stage.err") && "$sl/res/app-thin"; rc=$?
[ "$rc" -eq 7 ] && pass "separate link: a thin archive's member that is gone and not needed is no error" \
  || fail "separate link: thin archive with a gone member: exit $rc, $(head -3 "$out/stage.err")"
#     The same through -l (Codex round 6 on PR 61): the -l search passes
#     over the gone member, as the link by name does.
(cd "$sl/res" && cp thin2.a libthin2.a && "$cc" -fvcc-require-image-check m.o -L. -lthin2 -o app-lthin 2>"$out/stage.err") \
  && "$sl/res/app-lthin"; rc=$?
[ "$rc" -eq 7 ] && pass "separate link: -l of a thin archive with a gone, unneeded member is no error" \
  || fail "separate link: -l thin archive with a gone member: exit $rc, $(head -3 "$out/stage.err")"
#     A linker script found for -l whose OUTPUT_FORMAT is 32-bit is skipped,
#     as ld skips it ("skipping incompatible"), and the search goes on.
(cd "$sl/res" && rm -rf sa sb && mkdir sa sb && printf '/* GNU ld script */\nOUTPUT_FORMAT(elf32-i386)\nGROUP ( libnone.so )\n' > sa/libf.so \
  && cp libf.a sb/libf.a && "$cc" -fvcc-require-image-check m.o -Lsa -Lsb -lf -o app-script 2>"$out/stage.err") \
  && "$sl/res/app-script"; rc=$?
[ "$rc" -eq 7 ] && pass "separate link: a -l script of a 32-bit OUTPUT_FORMAT is skipped, the next library found" \
  || fail "separate link: -l script of an incompatible format: exit $rc, $(head -3 "$out/stage.err")"
#     No build asks gcc for its plan (gcc -###): a plain -c runs one
#     code-model probe, the compile default (Driver.hostPieLevel, gcc -E
#     -dM), and a link of objects none (its kind is gcc's own default, and
#     a replay takes the level from its record, #187's sixth review), and neither reads its inputs' dependencies first (-M or
#     -MM). Every gcc call is logged, each kind counted by its own words.
mkdir -p "$sl/cnt"; printf '#!/bin/sh\necho " $* " >> "%s"\nexec %s "$@"\n' "$sl/cnt/log" "$(command -v gcc)" > "$sl/cnt/gcc"
plans() { grep -c -- ' -### ' "$sl/cnt/log" 2>/dev/null; }
# A dump of the driver's, in either spelling (-dM or -Xpreprocessor -dM),
# is one with the baseline (-march=x86-64); the frontend's own probes of
# the host (-dM -E with no baseline) are not the driver's.
probes() { grep -- ' -dM ' "$sl/cnt/log" 2>/dev/null | grep -c -- ' -march=x86-64 '; }
mreads() { grep -Ec -- ' -MM? ' "$sl/cnt/log" 2>/dev/null; }
# The calls that name WORD (a link's input, a compile's source): there
# must be some, so that a count of none is not a trace that missed them.
calls() { grep -cF -- " $1 " "$sl/cnt/log" 2>/dev/null; }
chmod +x "$sl/cnt/gcc"; : > "$sl/cnt/log"
#     Each must also succeed and write what it was asked to (Codex round 6
#     on PR 61), so that a count of one is not a build that stopped early.
rm -f "$sl/cnt/foo.o" "$sl/cnt/u.map" "$sl/cnt/t.json" "$sl/cnt/app"
PATH="$sl/cnt:$PATH" "$cc" -c "$sl/lib7/foo.c" -o "$sl/cnt/foo.o" 2>"$out/stage.err"; rc=$?; n=$(plans); probes=$(probes)
[ "$rc" -eq 0 ] && [ -s "$sl/cnt/foo.o" ] && [ "$n" -eq 0 ] && [ "$probes" -eq 1 ] && [ "$(mreads)" -eq 0 ] && pass "separate link: a plain -c asks gcc for no plan and probes its code model once" \
  || fail "separate link: a plain -c: exit $rc, gcc -### asked $n times (probe $probes): $(head -3 "$out/stage.err")"
: > "$sl/cnt/log"
PATH="$sl/cnt:$PATH" "$cc" "$sl/a.o" "$sl/b.o" -Wl,-Map="$sl/cnt/u.map" --time-report="$sl/cnt/t.json" -o "$sl/cnt/app" 2>"$out/stage.err"; rc=$?; n=$(plans); probes=$(probes)
[ "$rc" -eq 0 ] && [ -x "$sl/cnt/app" ] && has "^LOAD " < "$sl/cnt/u.map" && [ "$(calls "$sl/a.o")" -ge 1 ] && [ "$n" -eq 0 ] && [ "$probes" -eq 0 ] && [ "$(mreads)" -eq 0 ] \
  && python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); assert any(p["pass"] == "check-image" for p in r["passes"])' "$sl/cnt/t.json" 2>/dev/null \
  && pass "separate link: a checked link with a map and a time report asks gcc for no plan and runs no code-model probe" \
  || fail "separate link: a checked link with a map and a time report: exit $rc, gcc -### asked $n times (probe $probes): $(head -3 "$out/stage.err")"
#     A rebuild of C with -MD over its earlier outputs (with a recorded
#     archive member) asks gcc for no plan and no -M read either (#378's
#     eighth review: no pre-pass comes back for rebuilds), and gcc
#     preprocesses nothing for the dependency file (issue #540: the
#     compilation writes it).
rm -f "$sl/cnt/mdapp" "$sl/cnt/mdapp.d"
# The earlier .d is replaced by a stale one first, so the rule checked is
# the rebuild's.
(cd "$sl/lib7" && PATH="$sl/cnt:$PATH" "$cc" -MD mm.c libfoo.a -o "$sl/cnt/mdapp" 2>"$out/stage.err") && : > "$sl/cnt/log" \
  && printf 'stale:\n' > "$sl/cnt/mdapp.d" \
  && (cd "$sl/lib7" && PATH="$sl/cnt:$PATH" "$cc" -MD mm.c libfoo.a -o "$sl/cnt/mdapp" 2>"$out/stage.err"); rc=$?; n=$(plans)
# A gcc run that preprocesses the source (-E, with mm.c by any path) or
# writes a dependency file (-MD).
mmpp=$(awk '{ e = 0; m = 0; d = 0; for (i = 1; i <= NF; i++) { if ($i == "-E") e = 1; if ($i ~ /(^|\/)mm\.c$/) m = 1; if ($i == "-MD") d = 1 }
             if ((e && m) || d) { print; exit } }' "$sl/cnt/log")
[ "$rc" -eq 0 ] && [ -x "$sl/cnt/mdapp" ] && has 'mm\.c' < "$sl/cnt/mdapp.d" && ! grep -q '^stale:' "$sl/cnt/mdapp.d" \
  && [ "$(calls libfoo.a)" -ge 1 ] && [ -z "$mmpp" ] && [ "$n" -eq 0 ] && [ "$(mreads)" -eq 0 ] \
  && pass "separate link: a -MD rebuild over its earlier outputs asks gcc for no plan and no -M read" \
  || fail "separate link: a -MD rebuild: exit $rc, gcc -### asked $n times, -M $(mreads) times, preprocessed by: ${mmpp:-none}: $(head -3 "$out/stage.err")"
#     A link outside the check's scope (-z lazy) is not staged, so whether it
#     wrote its output is judged by the output's stamp: a linker query
#     with an earlier output there is no output of this link.
cp "$sl/app" "$sl/app-q" && cp "$sl/app" "$sl/app-q.keep"
if "$cc" -Wl,-z,lazy "$sl/a.o" "$sl/b.o" -Wl,--version -o "$sl/app-q" > /dev/null 2>"$out/stage.err"; then
  fail "separate link: a -z lazy linker query over an earlier output must fail"
elif grep -q "the linker wrote no output" "$out/stage.err" && cmp -s "$sl/app-q" "$sl/app-q.keep"; then
  pass "separate link: a -z lazy (unstaged) linker query is no output, the earlier one unchanged"
else fail "separate link: -z lazy linker query: $(head -3 "$out/stage.err")"; fi
#     A link in place to /dev/null changes no stamp, and is no linker
#     query (Codex round 6 on PR 61): -z lazy of C here and of objects with
#     records both link, with their note.
#     (Each fixture path is one argument: a checkout path with spaces;
#     Codex round 3 on PR #128.)
pie_discard() { # first second
  if "$cc" -Wl,-z,lazy "$1" "$2" -o /dev/null 2>"$out/stage.err" && grep -q "the linked-image check was not run: -z lazy" "$out/stage.err"; then
    pass "separate link: -z lazy ${2##*/} -o /dev/null links, unchecked"
  else fail "separate link: -z lazy ${2##*/} -o /dev/null: $(head -3 "$out/stage.err")"; fi
}
pie_discard "$fx/a.c" "$fx/b.c"
pie_discard "$sl/a.o" "$sl/b.o"
#     A linker query to /dev/null is still no link (Codex round 1 on PR
#     #128): ld only prints its answer; so for --print-sysroot (round 2).
for q in --version --print-sysroot; do
  if "$cc" -Wl,-z,lazy "$sl/a.o" "$sl/b.o" -Wl,$q -o /dev/null > /dev/null 2>"$out/stage.err"; then
    fail "separate link: a -z lazy linker query ($q) to /dev/null must fail (no output)"
  elif grep -q "the linker wrote no output" "$out/stage.err"; then
    pass "separate link: a -z lazy linker query ($q) to /dev/null is no output"
  else fail "separate link: -z lazy linker query ($q) to /dev/null: $(head -3 "$out/stage.err")"; fi
done
#     A -l candidate ld cannot link (32-bit) is skipped, as ld skips it;
#     an archive the scan cannot judge (32- and 64-bit members) refuses a
#     link with records.
mkdir -p "$sl/l32" "$sl/l64" "$sl/lmix"
printf '\t.text\n\t.globl foo\nfoo:\n\tret\n' | as --32 -o "$sl/l32/foo32.o"
rm -f "$sl/l32/libfoo.a" "$sl/lmix/libfoo.a"; ar rcs "$sl/l32/libfoo.a" "$sl/l32/foo32.o"; cp "$sl/lib7/libfoo.a" "$sl/l64/"
gcc -c "$sl/lib7/gfoo.c" -o "$sl/lmix/gfoo.o" && ar rcs "$sl/lmix/libfoo.a" "$sl/l32/foo32.o" "$sl/lmix/gfoo.o"
"$cc" -fvcc-require-image-check "$sl/lib7/m.o" -L"$sl/l32" -L"$sl/l64" -lfoo -o "$sl/app-l64" 2>"$out/stage.err" && "$sl/app-l64"; rc=$?
[ "$rc" -eq 7 ] && pass "separate link: a 32-bit libfoo.a is skipped for the next directory's, as ld does" \
  || fail "separate link: incompatible library: exit $rc, $(head -3 "$out/stage.err")"
"$cc" "$sl/lib7/m.o" -L"$sl/lmix" -L"$sl/l64" -lfoo -o "$sl/app-lmix" 2>"$out/stage.err" && fail "separate link: an archive of 32- and 64-bit members must be refused with records" \
  || { grep -q "cannot be told" "$out/stage.err" && pass "separate link: a library the scan cannot judge (32- and 64-bit members) is refused with records" \
    || fail "separate link: mixed archive: $(head -3 "$out/stage.err")"; }
#     Two members of one name in an archive with lean-cc's units: the map
#     does not say which the link took, so the link is refused.
mkdir -p "$sl/dup/d1" "$sl/dup/d2"
printf 'int c1(void) { return 3; }\n' > "$sl/dup/d1/common.c"; printf 'int c2(void) { return 4; }\n' > "$sl/dup/d2/common.c"
printf 'int c1(void);\nint main(void) { return c1(); }\n' > "$sl/dup/m.c"
(cd "$sl/dup" && "$cc" -c d1/common.c -o d1/common.o && "$cc" -c d2/common.c -o d2/common.o && "$cc" -c m.c \
  && rm -f libdup.a && ar q libdup.a d1/common.o d2/common.o) 2>"$out/stage.err"
(cd "$sl/dup" && "$cc" m.o -L. -ldup -o app 2>"$out/stage.err") && fail "separate link: two members of one name with records must be refused" \
  || { grep -q "2 members of that name" "$out/stage.err" && [ ! -e "$sl/dup/app" ] \
    && pass "separate link: an archive with two members of one name and lean-cc's units is refused (the map cannot tell them apart)" \
    || fail "separate link: duplicate member names: $(head -3 "$out/stage.err")"; }
#     A link outside the check's scope (-z lazy) replays nothing: a missing
#     source does not fail it.
mkdir -p "$sl/pie"; cp "$fx/a.c" "$fx/b.c" "$sl/pie/"
(cd "$sl/pie" && "$cc" -c a.c && "$cc" -c b.c && mv a.c a.c.gone \
  && "$cc" a.o b.o -Wl,-z,lazy -o app 2>"$out/stage.err") && grep -q "check was not run" "$out/stage.err" \
  && check_run "separate link: a -z lazy link replays nothing (a recorded source may be gone) and gets the note" "$sl/pie/app" \
  || fail "separate link: -z lazy: $(head -3 "$out/stage.err")"
#     Units of declarations alone leave the check nothing to compare: not
#     checked (refused under the flag), and --check-image refuses them.
printf 'int f(void);\nextern int x;\n' > "$sl/src/decl.c"; printf 'int main(void) { return 0; }\n' > "$sl/gmain.c"
(cd "$sl/src" && "$cc" -c decl.c -o ../decl.o) && gcc -c "$sl/gmain.c" -o "$sl/gmain.o"
"$cc" -fvcc-require-image-check "$sl/gmain.o" "$sl/decl.o" -o "$sl/app-decl" 2>"$out/stage.err" && fail "separate link: units with no code or data must not satisfy -fvcc-require-image-check" \
  || { grep -q "have no code or data" "$out/stage.err" && [ ! -e "$sl/app-decl" ] && pass "separate link: units of declarations alone do not satisfy -fvcc-require-image-check" \
    || fail "separate link: declarations alone: $(head -3 "$out/stage.err")"; }
"$cc" "$sl/gmain.o" "$sl/decl.o" -o "$sl/app-decl" 2>"$out/stage.err" && grep -q "check was not run: its lean-cc units have no code or data" "$out/stage.err" \
  && pass "separate link: without the flag, units of declarations alone get the note that nothing was checked" \
  || fail "separate link: declarations alone without the flag: $(head -3 "$out/stage.err")"
"$cc" --check-image="$sl/app-decl" 2>"$out/stage.err" && fail "separate link: --check-image of declarations alone must fail" \
  || { grep -q "have no code or data" "$out/stage.err" && pass "separate link: --check-image of an image whose units are declarations alone fails" \
    || fail "separate link: --check-image declarations alone: $(head -3 "$out/stage.err")"; }
#     Each archive is read once for the map: a link taking 3000 members
#     of one archive.
mkdir -p "$sl/many"; as -o "$sl/many/e.o" /dev/null
(cd "$sl/many" && for i in $(seq 3000); do cp e.o e$i.o; done && rm -f libmany.a && ar rcs libmany.a e[0-9]*.o)
timeout 60 "$cc" "$sl/a.o" "$sl/b.o" -L"$sl/many" -Wl,--whole-archive -lmany -Wl,--no-whole-archive -o "$sl/app-many" 2>"$out/stage.err" \
  && check_run "separate link: 3000 members of one archive in the map are read quickly (under 60 s)" "$sl/app-many" \
  || fail "separate link: many members: $(head -3 "$out/stage.err")"
#     PR 21's ninth review: the staging name is short, so an output name
#     of 244 bytes (valid, too long for a suffix) is checked and published.
long=$(printf 'x%.0s' $(seq 1 244))
"$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -o "$out/stage/$long" 2>"$out/stage.err" && [ ! -s "$out/stage.err" ] \
  && ! ls -a "$out/stage" | has "lean-cc" \
  && check_run "delivery: an output name of 244 bytes is checked and published" "$out/stage/$long" \
  || fail "delivery: a 244-byte output name: $(head -3 "$out/stage.err")"
rm -f "$out/stage/$long"
#     The standalone check replays the unit's frontend options.
printf '#ifndef VAL\n#define VAL 1\n#endif\nint main(void) { return VAL; }\n' > "$out/stage/val.c"
"$cc" -c -DVAL=2 "$out/stage/val.c" -o "$out/stage/val.o" && ld -static --emit-relocs "$out/start.o" "$out/stage/val.o" -o "$out/stage/val"
"$cc" --check-image="$out/stage/val" --c-unit="$out/stage/val.c" -DVAL=2 2>"$out/stage.err" \
  && pass "--check-image --c-unit -DVAL=2 checks a unit compiled with -DVAL=2" || fail "--check-image -DVAL=2: $(head -3 "$out/stage.err")"
"$cc" --check-image="$out/stage/val" --c-unit="$out/stage/val.c" 2>/dev/null \
  && fail "--check-image without -DVAL=2 must reject the unit compiled with it" || pass "--check-image without the unit's -DVAL=2 rejects it"
#     Given units compare nothing unless one has code or data (#447):
#     declarations alone are refused, one or several; beside a unit
#     with code or data they may come and the check runs.
printf 'int unused(int);\nextern int unused_decl;\n' > "$out/stage/decl.c"; printf 'int other(void);\n' > "$out/stage/decl2.c"
for ds in "decl.c" "decl.c decl2.c"; do
  args=(); for d in $ds; do args+=(--c-unit="$out/stage/$d"); done
  "$cc" --check-image="$out/stage/val" "${args[@]}" 2>"$out/stage.err"; drc=$?
  [ "$drc" = 1 ] && grep -q "the given units (--unit, --c-unit) have no code or data" "$out/stage.err" \
    && pass "--check-image --c-unit of declarations alone ($ds) is refused (nothing would be compared)" \
    || fail "--check-image --c-unit declarations alone ($ds): rc=$drc $(head -3 "$out/stage.err")"
done
"$cc" --check-image="$out/stage/val" --loader-only --c-unit="$out/stage/decl.c" 2>"$out/stage.err"; drc=$?
[ "$drc" = 1 ] && grep -q "loader-only takes no" "$out/stage.err" && pass "--check-image --loader-only with a declaration-only --c-unit is refused as a --loader-only conflict" \
  || fail "--check-image --loader-only declarations: rc=$drc $(head -3 "$out/stage.err")"
for order in "val.c decl.c" "decl.c val.c"; do
  args=(); for d in $order; do args+=(--c-unit="$out/stage/$d"); done
  "$cc" --check-image="$out/stage/val" "${args[@]}" -DVAL=2 2>"$out/stage.err" \
    && pass "--check-image --c-unit of declarations beside a unit with code checks ($order)" \
    || fail "--check-image declarations beside code ($order): $(head -3 "$out/stage.err")"
  "$cc" --check-image="$out/stage/val" "${args[@]}" 2>"$out/stage.err"; drc=$?
  [ "$drc" = 0 ] && fail "--check-image beside declarations must still compare the unit with code ($order, without -DVAL=2)" \
    || { [ "$drc" = 1 ] && grep -Eq '^  image: VerifiedCC\.Target\.LinkCheck\.ImageError\.code [0-9]+$' "$out/stage.err" && pass "--check-image beside declarations still compares the unit with code ($order; without its -DVAL=2 it is rejected)" \
      || fail "--check-image beside declarations, code mismatch ($order): $(head -3 "$out/stage.err")"; }
done
#     A unit with only data (.data, .bss or .rodata) has bytes to compare:
#     NAME, its definition, its main's declaration, a changed definition,
#     the ERE of the line its image check must then fail with, and what
#     that failure shows the check compared (for .bss, whose zeros have
#     no other value, a larger object whose extent does not fit the
#     image's section).
while IFS='|' read -r -u 3 dn ddef dext dbad dpat dwhat; do
  dd="$out/stage/dat-$dn"; mkdir -p "$dd"
  printf '%s\n' "$ddef" > "$dd/d.c"; printf '%s\nint main(void) { return v[0]; }\n' "$dext" > "$dd/main.c"
  if ! { "$cc" -c "$dd/d.c" -o "$dd/d.o" && "${fcc[@]}" "$dd/main.c" -o "$dd/main.o" \
      && ld -static --emit-relocs "$out/start.o" "$dd/main.o" "$dd/d.o" -o "$dd/app"; } 2>"$dd/setup.err"; then
    fail "--check-image $dn only: setup: $(head -3 "$dd/setup.err")"; continue; fi
  for order in "d.c decl.c" "decl.c d.c"; do
    args=(); for d in $order; do [ "$d" = d.c ] && args+=(--c-unit="$dd/d.c") || args+=(--c-unit="$out/stage/$d"); done
    "$cc" --check-image="$dd/app" "${args[@]}" 2>"$dd/err" \
      && pass "--check-image of a unit with $dn only beside declarations checks ($order)" \
      || fail "--check-image $dn only ($order): $(head -3 "$dd/err")"
  done
  #   The same path, so the same tag: only the definition differs.
  printf '%s\n' "$dbad" > "$dd/d.c"
  for order in "d.c decl.c" "decl.c d.c"; do
    args=(); for d in $order; do [ "$d" = d.c ] && args+=(--c-unit="$dd/d.c") || args+=(--c-unit="$out/stage/$d"); done
    "$cc" --check-image="$dd/app" "${args[@]}" 2>"$dd/err"; drc=$?
    [ "$drc" = 0 ] && fail "--check-image must compare a $dn-only unit's $dwhat beside declarations ($order, a changed definition)" \
      || { [ "$drc" = 1 ] && grep -Eq "$dpat" "$dd/err" \
        && pass "--check-image compares a $dn-only unit's $dwhat beside declarations ($order; a changed definition is rejected)" \
        || fail "--check-image $dn mismatch ($order): rc=$drc $(head -3 "$dd/err")"; }
  done
done 3<<'DATA'
.data|int v[1] = {7};|extern int v[];|int v[1] = {8};|^  image: VerifiedCC\.Target\.LinkCheck\.ImageError\.data [0-9]+$|data
.bss|int v[1];|extern int v[];|int v[4096];|^  unit .*/dat-\.bss/d\.c: the piece placed by __vcc_bss\..* is not inside the section its symbol names$|extent with its section
.rodata|const int v[1] = {7};|extern const int v[];|const int v[1] = {8};|^  image: VerifiedCC\.Target\.LinkCheck\.ImageError\.data [0-9]+$|data
DATA
#     ... and -pthread (_REENTRANT; PR 50's first review): a unit compiled
#     separately with -pthread, linked by the driver from its object (as
#     build systems link), is checked with -pthread, and not without it.
printf '#ifdef _REENTRANT\nint main(void) { return 3; }\n#else\nint main(void) { return 4; }\n#endif\n' > "$out/stage/pth.c"
"$cc" -pthread -c "$out/stage/pth.c" -o "$out/stage/pth.o" \
  && "$cc" -pthread -no-pie -Wl,-z,now -Wl,--emit-relocs "$out/stage/pth.o" -o "$out/stage/pth" 2>/dev/null \
  || fail "--check-image -pthread: the separate compile and link"
"$cc" --check-image="$out/stage/pth" --c-unit="$out/stage/pth.c" -pthread 2>"$out/stage.err" \
  && pass "--check-image --c-unit -pthread checks a unit compiled separately with -pthread" || fail "--check-image -pthread: $(head -3 "$out/stage.err")"
#     The rejection must be the model mismatch (exit 1), not some other
#     failure (PR 50's second review).
"$cc" --check-image="$out/stage/pth" --c-unit="$out/stage/pth.c" 2>"$out/stage.err"; prc=$?
[ "$prc" -eq 1 ] && grep -q "the linked image does not match the model" "$out/stage.err" \
  && pass "--check-image without the unit's -pthread rejects it as a model mismatch" \
  || fail "--check-image without -pthread: exit $prc, not the model mismatch: $(head -3 "$out/stage.err")"

# --- PR 21's fifth review: the delivery path.
r5="$out/r5"; mkdir -p "$r5"
#     A linker option's operand that looks like -r (a map named -r) is no
#     partial link: the image is an executable and checked (the check
#     fails without objdump, so it ran).
if (cd "$r5" && VCC_OBJDUMP=/nonexistent/objdump "$cc" -fvcc-require-image-check -Wl,-Map,-r "$fx/a.c" "$fx/b.c" -o mapr 2>"$r5/err"); then
  fail "delivery: -Wl,-Map,-r skipped the linked-image check"
else pass "delivery: -Wl,-Map,-r (a map named -r) is checked, not taken for a partial link"; fi
(cd "$r5" && "$cc" -fvcc-require-image-check -Wl,-Map,-r "$fx/a.c" "$fx/b.c" -o mapr 2>"$r5/err") \
  && readelf -h "$r5/mapr" | has "Type: *$host_kind" && [ -s "$r5/-r" ] \
  && check_run "delivery: -Wl,-Map,-r links a checked executable and writes the map" "$r5/mapr" \
  || fail "delivery: -Wl,-Map,-r: $(head -3 "$r5/err")"
#     Forwarded partial links are GCC's -r (no startup files, no -lc).
for flags in "-Wl,-r" "-Xlinker --relocatable"; do
  # shellcheck disable=SC2086
  "$cc" $flags "$fx/a.c" "$fx/b.c" -o "$r5/part.o" 2>"$r5/err" && readelf -h "$r5/part.o" | has "Type: *REL" \
    && pass "delivery: '$flags' is a partial link (a relocatable object)" || fail "delivery: '$flags': $(head -3 "$r5/err")"
done
#     /dev/null: the image is checked in a private file and discarded;
#     another non-regular destination is refused.
"$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -o /dev/null 2>"$r5/err" && [ -c /dev/null ] \
  && pass "delivery: a checked link to /dev/null is checked and discarded" || fail "delivery: -o /dev/null: $(head -3 "$r5/err")"
VCC_OBJDUMP=/nonexistent/objdump "$cc" "$fx/a.c" "$fx/b.c" -o /dev/null 2>/dev/null \
  && fail "delivery: the check of a link to /dev/null must run" || pass "delivery: a link to /dev/null is still checked (fails without objdump)"
rm -f "$r5/fifo"; mkfifo "$r5/fifo"
"$cc" "$fx/a.c" "$fx/b.c" -o "$r5/fifo" 2>"$r5/err" && fail "delivery: a FIFO destination must be refused" \
  || { grep -q "not a regular file" "$r5/err" && [ -p "$r5/fifo" ] && pass "delivery: a non-regular destination (a FIFO) is refused" \
       || fail "delivery: FIFO: $(head -3 "$r5/err")"; }
# The FIFO is removed at once, and its removal checked: a FIFO left in
# tests/out/ makes the next gate in this worktree refuse to run (gate.sh
# exits 2 on a FIFO, socket or device in the worktree).
rm -f "$r5/fifo" && [ ! -e "$r5/fifo" ] || fail "delivery: the FIFO fixture $r5/fifo could not be removed"
#     The freestanding startup calls main with no arguments.
printf 'int main(int argc, int **argv) { return argc; }\n' > "$r5/argm.c"
"$cc" -nostdlib "$r5/argm.c" -o "$r5/argm" 2>"$r5/err" && fail "freestanding: main(int, int **) must be refused" \
  || { grep -q "only 'int main(void)' is supported" "$r5/err" && [ ! -e "$r5/argm" ] && pass "freestanding: a main with parameters is refused" \
       || fail "freestanding: main(int, int **): $(head -3 "$r5/err")"; }
# --- Issue #82 (Codex round 1 on PR #81).
r82="$out/r82"; rm -rf "$r82"; mkdir -p "$r82/gw"
#     A checked link to a symbolic link to /dev/null in a directory its
#     group can write (not sticky) is discarded; a new name there is
#     published (issue #324: no check of the directory for other users).
chmod 0775 "$r82/gw"; ln -s /dev/null "$r82/gw/app"
if "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -o "$r82/gw/app" 2>"$r82/err" && [ -c /dev/null ] && [ -L "$r82/gw/app" ] \
   && [ "$(readlink "$r82/gw/app")" = /dev/null ]; then
  if "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -o "$r82/gw/new" 2>"$r82/err" && [ -f "$r82/gw/new" ] && [ ! -L "$r82/gw/new" ]; then
    check_run "delivery: a link to /dev/null in a group-writable directory is discarded; a new name there is published" "$r82/gw/new"
  else fail "delivery: a new name in a group-writable directory: $(head -3 "$r82/err")"; fi
else fail "delivery: a link to /dev/null in a group-writable directory: $(head -3 "$r82/err")"; fi
#     PR 21's sixth review: the startup's main must be a checked int
#     main(void) of a unit compiled here, not a foreign object's.
r6="$out/r6"; mkdir -p "$r6"
printf 'int helper(int x) { return x + 1; }\n' > "$r6/helper.c"
printf 'int main(int argc, char **argv) { (void)argv; return argc; }\n' > "$r6/fmain.c"
gcc -c -O1 -fno-pie "$r6/fmain.c" -o "$r6/fmain.o"
"$cc" -nostdlib "$r6/helper.c" "$r6/fmain.o" -o "$r6/fm" 2>"$r6/err" && fail "freestanding: a foreign main must be refused" \
  || { grep -q "must define 'int main(void)' in a C unit compiled by lean-cc" "$r6/err" && [ ! -e "$r6/fm" ] \
       && pass "freestanding: a main defined only by a foreign object is refused" \
       || fail "freestanding: foreign main: $(head -3 "$r6/err")"; }
#     PR 61's third review: also when the C units have no code (a unit
#     of declarations alone), where the link is otherwise not checked.
printf 'int helper(int x);\n' > "$r6/decl.c"
"$cc" -nostdlib "$r6/decl.c" "$r6/fmain.o" -o "$r6/fmd" 2>"$r6/err" && fail "freestanding: a foreign main beside a declaration-only unit must be refused" \
  || { grep -q "must define 'int main(void)' in a C unit compiled by lean-cc" "$r6/err" && [ ! -e "$r6/fmd" ] \
       && pass "freestanding: a foreign main beside a declaration-only C unit is refused (before the no-byte exit)" \
       || fail "freestanding: foreign main, declarations only: $(head -3 "$r6/err")"; }
#     PR 21's seventh review: the startup's call must reach the checked
#     main, not a foreign wrapper (-Wl,--wrap=main with __wrap_main).
printf 'int main(void) { return 3; }\n' > "$r6/wm.c"
printf '\t.text\n\t.globl __wrap_main\n\t.type __wrap_main, @function\n__wrap_main:\n\tmovl $42, %%eax\n\tret\n\t.size __wrap_main, .-__wrap_main\n\t.section .note.GNU-stack,"",@progbits\n' > "$r6/wrap.s"
gcc -c "$r6/wrap.s" -o "$r6/wrap.o"
"$cc" -nostdlib -fvcc-require-image-check "$r6/wm.c" "$r6/wrap.o" -Wl,--wrap=main -o "$r6/wm" 2>"$r6/err" \
  && fail "freestanding: a startup calling __wrap_main (-Wl,--wrap=main) must be refused" \
  || { grep -q "not the compiled main" "$r6/err" && [ ! -e "$r6/wm" ] && pass "freestanding: -Wl,--wrap=main (the startup calls a wrapper) is refused" \
       || fail "freestanding: --wrap=main: $(head -3 "$r6/err")"; }
"$cc" -nostdlib -fvcc-require-image-check "$r6/wm.c" "$r6/wrap.o" -o "$r6/wm" 2>"$r6/err" \
  && { "$r6/wm"; [ $? -eq 3 ]; } && pass "freestanding: the startup calls the checked main (exit 3)" \
  || fail "freestanding: wm.c with an unused wrapper: $(head -3 "$r6/err")"
r7="$out/r7"; mkdir -p "$r7"
rm -f "$r7/app" "$r7/timing"; ln -s other "$r7/timing"
"$cc" "$fx/a.c" "$fx/b.c" -o "$r7/app" --time-report="$r7/timing" 2>"$r7/err" && [ -x "$r7/app" ] && [ -s "$r7/other" ] \
  && pass "delivery: a time report through a dangling link elsewhere is written there" || fail "delivery: dangling time report elsewhere: $(head -3 "$r7/err")"
#     The linker's outputs derived from its -o (the staging name) are
#     refused for a checked link: a map in a directory, --dependency-file.
mkdir -p "$r6/maps"
for flags in "-Wl,-Map=$r6/maps" "-Wl,--dependency-file=$r6/app.d"; do
  # shellcheck disable=SC2086
  if "$cc" $flags "$fx/a.c" "$fx/b.c" -o "$r6/app" 2>"$r6/err"; then fail "delivery: '$flags' must be refused for a staged link"
  elif grep -q "under a temporary name" "$r6/err" && [ ! -e "$r6/app" ] && [ -z "$(ls -A "$r6/maps")" ] && [ ! -e "$r6/app.d" ]; then
    pass "delivery: '${flags%%=*}' naming its output after the staging name is refused, nothing written"
  else fail "delivery: '$flags': $(head -3 "$r6/err")"; fi
done
#     A -Map whose lookup fails (below a directory that cannot be
#     searched) counts as no directory, as on main: overridden by a later
#     one, the link is checked and published, and the driver copies the
#     private map ld wrote to the later name (#378's fifteenth, sixteenth
#     and nineteenth reviews).
mkdir -p "$r6/hid/maps"; chmod 0000 "$r6/hid"
rm -f "$r6/app" "$r6/last.map"
rm -f "$r6/ov.json"
"$cc" -Wl,-Map="$r6/hid/maps" -Wl,-Map="$r6/last.map" "$fx/a.c" "$fx/b.c" -o "$r6/app" --time-report="$r6/ov.json" 2>"$r6/err" && [ -x "$r6/app" ] && has '^Linker script and memory map' < "$r6/last.map" && has -w main < "$r6/last.map" \
  && python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); assert any(p["pass"] == "check-image" for p in r["passes"])' "$r6/ov.json" 2>/dev/null \
  && pass "delivery: an overridden map name whose lookup fails counts as no directory, as on main; the later map written" || fail "delivery: overridden -Map=hid/maps: $(head -3 "$r6/err")"
chmod 0700 "$r6/hid"; rm -f "$r6/app"
#     A superseded map is not judged at all: an accessible directory, or a
#     name with %, given before the map ld writes (#385, a5). The checked
#     link is published, its map at the later name, and the directory
#     left empty.
for m in "$r6/maps" "$r6/m%.map"; do
  rm -f "$r6/app" "$r6/last.map" "$r6/ov.json"
  "$cc" -Wl,-Map="$m" -Wl,-Map="$r6/last.map" "$fx/a.c" "$fx/b.c" -o "$r6/app" --time-report="$r6/ov.json" 2>"$r6/err" && [ -x "$r6/app" ] && has '^Linker script and memory map' < "$r6/last.map" && has -w main < "$r6/last.map" \
    && left=$(ls -A "$r6/maps") && [ -z "$left" ] && ! ls -A "$r6" | has '^m.*\.map$' \
    && python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); assert any(p["pass"] == "check-image" for p in r["passes"])' "$r6/ov.json" 2>/dev/null \
    && pass "delivery: a superseded map (${m##*/}) is not judged; the checked link writes the later map" || fail "delivery: superseded -Map=${m##*/}: $(head -3 "$r6/err")"
done
rm -f "$r6/app"
"$cc" -Wl,-Map="$r6/app.map" "$fx/a.c" "$fx/b.c" -o "$r6/app" 2>"$r6/err" && [ -s "$r6/app.map" ] && [ -x "$r6/app" ] \
  && pass "delivery: an explicit map file is still written for a checked link" || fail "delivery: -Wl,-Map=FILE: $(head -3 "$r6/err")"
#     The standalone check replays the driver's unit tags: a static-only
#     unit given twice.
printf 'static int k(void) { return 1; }\n' > "$r5/st.c"
printf 'int main(void) { return 5; }\n' > "$r5/sm.c"
"$cc" -nostdlib -fvcc-require-image-check "$r5/st.c" "$r5/st.c" "$r5/sm.c" -o "$r5/st2" 2>"$r5/err" \
  && "$cc" --check-image="$r5/st2" --c-unit="$r5/st.c" --c-unit="$r5/st.c" --c-unit="$r5/sm.c" 2>"$r5/err" \
  && pass "--check-image --c-unit: a unit given twice is replayed with the driver's distinct tags" \
  || fail "--check-image: a unit given twice: $(head -3 "$r5/err")"
#     A large tentative array: the C-link gate does not expand its zeros.
printf 'int big[16777216];\nint main(void) { return big[5]; }\n' > "$r5/big.c"
if [ -x /usr/bin/time ]; then
  /usr/bin/time -f "%M" -o "$r5/rss" "$cc" -fvcc-require-image-check "$r5/big.c" -o "$r5/big" 2>"$r5/err" \
    && [ "$(cat "$r5/rss")" -lt 400000 ] && pass "delivery: a 64 MiB tentative array is checked in bounded memory ($(cat "$r5/rss") KB)" \
    || fail "delivery: 64 MiB tentative array: rss $(cat "$r5/rss" 2>/dev/null) KB: $(head -3 "$r5/err")"
fi

# --- PR 21's eleventh review (issue #40): the delivery path and the replay.
r11="$out/r11"; rm -rf "$r11"; mkdir -p "$r11/wrap"
#     The image is staged in a private directory (mode 0700) of the
#     staging root (TMPDIR, here a directory of ours; PR #43's third
#     review): a linker wrapper records the mode of its -o's directory.
printf '#!/usr/bin/env bash\nreal=%s\nout=a.out; prev=\nfor a in "$@"; do [ "$prev" = -o ] && out=$a; prev=$a; done\nstat -c "%%a %%n" "$(dirname "$out")" >> %s\nexec "$real" "$@"\n' \
  "$(command -v ld)" "$r11/modes" > "$r11/wrap/ld"; chmod +x "$r11/wrap/ld"
if [ "$(gcc -print-prog-name=ld)" != ld ]; then echo "SKIP delivery: the staging directory's mode (gcc names its linker by path)"
else
  rm -f "$r11/modes"
  # Group-writable and not sticky: still the staging root (no check of
  # TMPDIR for other users, issue #324; #378's sixth review).
  mkdir -p "$r11/root"; chmod 0775 "$r11/root"; r11root=$(realpath "$r11/root")
  TMPDIR="$r11/root" PATH="$r11/wrap:$PATH" "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -o "$r11/app" 2>"$r11/err"; rc=$?
  if [ "$rc" -eq 0 ] && [ -x "$r11/app" ] && grep -q "^[0-7]\?700 $r11root/\.lean-cc-" "$r11/modes" && ! ls -a "$r11" | has "lean-cc" \
      && [ -z "$(ls -A "$r11/root" | grep lean-cc)" ]; then
    pass "delivery: the image is staged in a private (0700) directory of the staging root, removed once published"
  else fail "delivery: private staging: exit $rc, $(cat "$r11/modes" 2>&1) $(head -3 "$r11/err")"; fi
fi
#     A link the check does not read (-z lazy) is not staged, so the linker's
#     dependency file, which names the output, is allowed; it gets its note.
#     -fvcc-require-image-check still refuses it before anything runs.
"$cc" -Wl,-z,lazy -Wl,--dependency-file="$r11/pie.d" "$fx/a.c" "$fx/b.c" -o "$r11/pie" 2>"$r11/err" \
  && grep -q "the linked-image check was not run: -z lazy" "$r11/err" && grep -q "^$r11/pie:" "$r11/pie.d" \
  && check_run "delivery: an unchecked -z lazy link with -Wl,--dependency-file links (not staged), with its note" "$r11/pie" \
  || fail "delivery: -z lazy with --dependency-file: $(head -3 "$r11/err")"
rm -f "$r11/pie2" "$r11/pie2.d"
"$cc" -fvcc-require-image-check -Wl,-z,lazy -Wl,--dependency-file="$r11/pie2.d" "$fx/a.c" "$fx/b.c" -o "$r11/pie2" 2>"$r11/err" \
  && fail "delivery: -fvcc-require-image-check must still refuse the -z lazy link" \
  || { grep -q "fvcc-require-image-check: -z lazy" "$r11/err" && [ ! -e "$r11/pie2" ] && [ ! -e "$r11/pie2.d" ] \
       && pass "delivery: -fvcc-require-image-check refuses the unchecked -z lazy link before anything runs" \
       || fail "delivery: -fvcc-require-image-check -z lazy --dependency-file: $(head -3 "$r11/err")"; }
#     The replay derives the foreign arities as the post-link check does
#     (putchar:1 from its prototype), and still refuses a disagreeing one.
"$cc" -nostdlib -fvcc-require-image-check "$fx/a.c" "$fx/b.c" "$out/putchar.o" -o "$r11/free" 2>"$r11/err" \
  && "$cc" --check-image="$r11/free" --c-unit="$fx/a.c" --c-unit="$fx/b.c" 2>"$r11/err" \
  && pass "--check-image --c-unit: the foreign putchar's arity is derived from its prototype (no --foreign)" \
  || fail "--check-image without --foreign: $(head -3 "$r11/err")"
"$cc" --check-image="$r11/free" --c-unit="$fx/a.c" --c-unit="$fx/b.c" --foreign=putchar:2 2>"$r11/err" \
  && fail "--check-image --foreign=putchar:2 must be refused (the prototype has 1)" \
  || { grep -q "foreign function putchar is declared as putchar:2 (--foreign, or one of our units' declarations), but our units' declarations give putchar:1" "$r11/err" \
       && pass "--check-image: an explicit arity disagreeing with the prototype is still refused" \
       || fail "--check-image --foreign=putchar:2: $(head -3 "$r11/err")"; }
#     An output the file system refuses (/dev/full) is an error, not a
#     short file reported as written: assembly, the dependency copy,
#     --emit-c-unit, --emit-unit and the user's map copy, to a file or to
#     standard output (#385, a2). The small ones fail only at the flush; a
#     map larger than the stdio buffer fails at its write. A failure
#     publishes no image.
# full_case NAME SINK ARGS...: lean-cc ARGS, standard output to SINK
# (/dev/full for a case that writes there, else /dev/null), fails with the
# device's error and publishes no new image at full-app.
full_case() {
  local name=$1 sink=$2; shift 2
  if "$cc" "$@" > "$sink" 2>"$r11/err"; then fail "output to /dev/full ($name) reported as written"
  elif grep -q "No space left on device\|resource exhausted" "$r11/err" && cmp -s "$r11/full-app" "$r11/full-app.orig"; then
    pass "output to /dev/full ($name) is an error"
  else fail "output to /dev/full ($name): $(head -3 "$r11/err")"; fi
}
if [ -c /dev/full ]; then
  rm -f "$r11/full.o"; printf 'old\n' > "$r11/full-app"; cp "$r11/full-app" "$r11/full-app.orig"
  # A unit whose assembly fits in the stdio buffer, so that its write
  # fails only at the flush (#442's seventh review).
  printf 'int f(void) { return 0; }\n' > "$r11/tiny.c"
  "$cc" -S "$r11/tiny.c" -o "$r11/tiny.s" && n=$(wc -c < "$r11/tiny.s") && [ "$n" -gt 0 ] && [ "$n" -lt 4096 ] \
    || fail "output to /dev/full: tiny.c's assembly is not between 1 and 4095 bytes"
  rm -f "$r11/tiny.s"
  full_case "-S -o /dev/full" /dev/null -S "$r11/tiny.c" -o /dev/full
  full_case "-S -o -" /dev/full -S "$r11/tiny.c" -o -
  full_case "-c -MD -MF /dev/full" /dev/null -c -MD -MF /dev/full "$fx/a.c" -o "$r11/full.o"
  full_case "-MD -MF - link" /dev/full -MD -MF - "$fx/a.c" "$fx/b.c" -o "$r11/full-app"
  full_case "--emit-c-unit -o /dev/full" /dev/null --emit-c-unit="$r11/tiny.c" -o /dev/full
  full_case "--emit-c-unit" /dev/full --emit-c-unit="$r11/tiny.c"
  full_case "--emit-c-unit -o -" /dev/full --emit-c-unit="$r11/tiny.c" -o -
  full_case "--emit-unit -o /dev/full" /dev/null --emit-unit=demo -o /dev/full
  full_case "--emit-unit" /dev/full --emit-unit=demo
  full_case "-Wl,-Map=/dev/full" /dev/null -Wl,-Map=/dev/full "$fx/a.c" "$fx/b.c" -o "$r11/full-app"
  rm -f "$r11/full.o" "$r11/full-app" "$r11/full-app.orig" "$r11/tiny.c"
fi
#     The emitters' standard output is what they write to a named file.
if "$cc" --emit-unit=demo > "$r11/eu.stdout" && "$cc" --emit-unit=demo -o "$r11/eu.s" && [ -s "$r11/eu.s" ] && cmp -s "$r11/eu.stdout" "$r11/eu.s" \
   && "$cc" --emit-c-unit="$fx/a.c" > "$r11/ecu.stdout" && "$cc" --emit-c-unit="$fx/a.c" -o "$r11/ecu.s" && [ -s "$r11/ecu.s" ] && cmp -s "$r11/ecu.stdout" "$r11/ecu.s"; then
  pass "--emit-unit and --emit-c-unit: standard output is the named file's text"
else fail "--emit-unit/--emit-c-unit: standard output differs from the named file"; fi
rm -f "$r11/eu.stdout" "$r11/eu.s" "$r11/ecu.stdout" "$r11/ecu.s"
#     The replay and --emit-c-unit refuse to run the frontend's host
#     preprocessor while DEPENDENCIES_OUTPUT or SUNPRO_DEPENDENCIES is set
#     (it would write the file named there).
for v in DEPENDENCIES_OUTPUT SUNPRO_DEPENDENCIES; do
  rm -f "$r11/env.d" "$r11/env.s"
  if env "$v=$r11/env.d" "$cc" --check-image="$r11/free" --c-unit="$fx/a.c" --c-unit="$fx/b.c" 2>"$r11/err"; then
    fail "--check-image with $v set must be refused"
  elif grep -q "environment variable $v is set" "$r11/err" && [ ! -e "$r11/env.d" ]; then
    pass "--check-image --c-unit with $v set is refused, no dependency file written"
  else fail "--check-image with $v: $(head -3 "$r11/err"); $(ls "$r11/env.d" 2>&1)"; fi
  if env "$v=$r11/env.d" "$cc" --emit-c-unit="$fx/a.c" -o "$r11/env.s" 2>"$r11/err"; then
    fail "--emit-c-unit with $v set must be refused"
  elif grep -q "environment variable $v is set" "$r11/err" && [ ! -e "$r11/env.d" ]; then
    pass "--emit-c-unit with $v set is refused, no dependency file written"
  else fail "--emit-c-unit with $v: $(head -3 "$r11/err")"; fi
  # Issue #65: set empty counts as set (GCC fails to open the empty name).
  if env "$v=" "$cc" --emit-c-unit="$fx/a.c" -o "$r11/env.s" 2>"$r11/err"; then
    fail "--emit-c-unit with $v set empty must be refused"
  elif grep -q "environment variable $v is set" "$r11/err"; then
    pass "--emit-c-unit with $v set empty is refused before the frontend's probe"
  else fail "--emit-c-unit with $v set empty: $(head -3 "$r11/err")"; fi
  # PR #74's first review: refused at preflight, before any step: with
  # -save-temps=obj the host preprocessing would leave env-app-a.i
  # before the frontend's own guard refused.
  rm -f "$r11"/env-app*
  if env "$v=" "$cc" -save-temps=obj "$fx/a.c" "$fx/b.c" -o "$r11/env-app" 2>"$r11/err"; then
    fail "a build of C with $v set empty must be refused"
  elif grep -q "environment variable $v is set" "$r11/err" && [ -z "$(ls "$r11" | grep '^env-app')" ]; then
    pass "a build of C with $v set empty is refused before any step (no -save-temps file)"
  else fail "a build of C with $v set empty: $(head -3 "$r11/err"); $(ls "$r11" | grep '^env-app')"; fi
done
#     Issue #39: a pure linker query (Meson's probe -Wl,--version) is not
#     refused under -fvcc-require-image-check, gets no note and writes no
#     output; -Wl,-v (ld goes on to link) is still refused.
mkdir -p "$r11/probe"
(cd "$r11/probe" && "$cc" -fvcc-require-image-check -Wl,--version > "$r11/probe.out" 2>"$r11/err") \
  && grep -q "GNU ld\|LLD\|GNU gold\|mold" "$r11/probe.out" && ! grep -q "lean-cc" "$r11/err" && [ -z "$(ls -A "$r11/probe")" ] \
  && pass "issue #39: -Wl,--version under -fvcc-require-image-check answers, with no note and no output" \
  || fail "issue #39: -Wl,--version: $(head -3 "$r11/err")"
(cd "$r11/probe" && "$cc" -fvcc-require-image-check -Wl,-v > /dev/null 2>"$r11/err") \
  && fail "issue #39: -Wl,-v links an executable and must still be refused" \
  || { grep -q "a link of an executable with no C compiled in this invocation" "$r11/err" && [ -z "$(ls -A "$r11/probe")" ] \
       && pass "issue #39: -Wl,-v (not a pure query) is still refused" || fail "issue #39: -Wl,-v: $(head -3 "$r11/err")"; }
#     PR #43's first review: with a .c input a pure linker query is refused
#     before anything runs (there would be no image to check).
(cd "$r11/probe" && "$cc" "$fx/a.c" "$fx/b.c" -Wl,--version > /dev/null 2>"$r11/err") \
  && fail "a pure linker query with C input must be refused" \
  || { grep -q "a pure linker query" "$r11/err" && [ -z "$(ls -A "$r11/probe")" ] \
       && pass "a pure linker query with C input is refused, nothing written" || fail "C with -Wl,--version: $(head -3 "$r11/err")"; }
# PR #43's third and fourth reviews, and issue #324: the image is staged
# and checked in a fresh private directory (mktemp -d) in TMPDIR, and
# published by the output directory's real path, whatever its mode (0777,
# 0775, sticky); nothing else is left there. A TMPDIR that does not
# exist, or lies below a regular file, is passed over for /tmp, as GCC
# passes it over; one that cannot
# be written refuses the build, nothing written. The staging's checks
# are numeric (a German locale links).
r12="$r11/stable"; rm -rf "$r12"; mkdir -p "$r12/w" "$r12/s" "$r12/g"; chmod 0777 "$r12/w"; chmod 1777 "$r12/s"; chmod 0775 "$r12/g"
for x in w g s; do
  "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -o "$r12/$x/app" 2>"$r11/err" && [ "$(ls -A "$r12/$x")" = app ] \
    && check_run "delivery: an output directory of mode $(stat -c %a "$r12/$x") gets the checked image, nothing else left there" "$r12/$x/app" \
    || fail "delivery: an output directory of mode $(stat -c %a "$r12/$x"): $(head -3 "$r11/err"); $(ls -A "$r12/$x")"
done
#     (That the staging is made in TMPDIR, and removed, is the linker
#     wrapper's test above.)
#     A TMPDIR with a % in its name, which ld would read in a map's name:
#     the driver's private map is made in /tmp instead (#378's seventeenth
#     review).
mkdir -p "$r12/scratch%build"
TMPDIR="$r12/scratch%build" "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -o "$r12/tp" 2>"$r11/err" && [ -z "$(ls -A "$r12/scratch%build")" ] \
  && check_run "delivery: a TMPDIR whose name has a % gives a checked link" "$r12/tp" \
  || fail "delivery: a TMPDIR with a %: $(head -3 "$r11/err")"
TMPDIR="$r12/none" "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -o "$r12/tn" 2>"$r11/err" && [ ! -e "$r12/none" ] \
  && check_run "delivery: a TMPDIR that does not exist is passed over for /tmp, as by gcc" "$r12/tn" \
  || fail "delivery: a TMPDIR that does not exist: $(head -3 "$r11/err")"
#     An output below a regular file is refused before the link: a seeded
#     map is left as it was (#378's ninth review).
#     (No link runs: the linker wrapper above logs none.)
printf x > "$r12/regout"; echo 'seeded map' > "$r12/ro.map"; cp "$r12/ro.map" "$r12/ro.map.seed"; rm -f "$r11/modes"
if PATH="$r11/wrap:$PATH" "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -Wl,-Map="$r12/ro.map" -o "$r12/regout/app" 2>"$r11/err"; then fail "delivery: an output below a regular file: linked"
elif grep -q "is not a directory" "$r11/err" && cmp -s "$r12/ro.map" "$r12/ro.map.seed" \
     && { [ "$(gcc -print-prog-name=ld)" != ld ] || [ ! -e "$r11/modes" ]; }; then pass "delivery: an output below a regular file is refused before the link, the map left as it was"
else fail "delivery: an output below a regular file: $(head -3 "$r11/err")"; fi
printf x > "$r12/reg"
TMPDIR="$r12/reg/c" "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -o "$r12/tf" 2>"$r11/err" && [ "$(cat "$r12/reg")" = x ] \
  && check_run "delivery: a TMPDIR below a regular file is passed over for /tmp, as by gcc" "$r12/tf" \
  || fail "delivery: a TMPDIR below a regular file: $(head -3 "$r11/err")"
mkdir -p "$r12/ro"; chmod 0500 "$r12/ro"
TMPDIR="$r12/ro" "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -o "$r12/tr" 2>"$r11/err" \
  && fail "delivery: a TMPDIR that cannot be written: linked" \
  || { grep -q "cannot create a private directory in $(realpath "$r12/ro")" "$r11/err" && [ ! -e "$r12/tr" ] && [ -z "$(ls -A "$r12/ro")" ] \
       && pass "delivery: a TMPDIR that cannot be written refuses the build, nothing written" \
       || fail "delivery: a TMPDIR that cannot be written: $(head -3 "$r11/err")"; }
chmod 0700 "$r12/ro"
# PR #43's fifth review: the checked bytes are copied into a private
# directory made in the output's directory and renamed from there, so the
# output has the group and mode a link by gcc there gives it: under umask
# 027, in a set-group-ID directory of another of the user's groups (else
# the user's own group, which is noted).
gid=$(id -g); g2=$(id -G | tr ' ' '\n' | grep -v -x -e "$gid" | head -1)
mkdir -p "$r12/sg"; [ -n "$g2" ] && chgrp "$g2" "$r12/sg"; chmod 2755 "$r12/sg"
[ -n "$g2" ] || echo "NOTE delivery: the user has one group, so the set-group-ID directory has the user's own group"
( umask 027; gcc "$fx/a.c" "$fx/b.c" -o "$r12/sg/gcc-app" && "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -o "$r12/sg/app" ) 2>"$r11/err" \
  && [ "$(stat -c '%a %g' "$r12/sg/app")" = "$(stat -c '%a %g' "$r12/sg/gcc-app")" ] && [ "$(stat -c %g "$r12/sg/app")" = "$(stat -c %g "$r12/sg")" ] \
  && [ "$(ls -A "$r12/sg" | sort | tr '\n' ' ')" = "app gcc-app " ] \
  && check_run "delivery: in a set-group-ID directory under umask 027, the group and mode gcc gives ($(stat -c '%a %G' "$r12/sg/app")), nothing else left" "$r12/sg/app" \
  || fail "delivery: a set-group-ID output directory: $(head -3 "$r11/err"); $(stat -c '%n %a %G' "$r12/sg"/* 2>&1)"
# Issue #65: under a default ACL that gives the group and others nothing
# (umask 022), the output has the mode a link by gcc there gets (0711),
# not the staged file's (TMPDIR has no such ACL).
mkdir -p "$r12/acl"
if setfacl -d -m u::rwx,g::---,o::--- "$r12/acl" 2>/dev/null; then
  ( umask 022; gcc "$fx/a.c" "$fx/b.c" -o "$r12/acl/gcc-app" && "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -o "$r12/acl/app" ) 2>"$r11/err" \
    && [ "$(stat -c %a "$r12/acl/app")" = "$(stat -c %a "$r12/acl/gcc-app")" ] \
    && [ "$(ls -A "$r12/acl" | sort | tr '\n' ' ')" = "app gcc-app " ] \
    && check_run "delivery: under a default ACL, the mode gcc gives ($(stat -c %a "$r12/acl/app")), nothing else left" "$r12/acl/app" \
    || fail "delivery: a default-ACL output directory: $(head -3 "$r11/err"); $(stat -c '%n %a' "$r12/acl"/* 2>&1)"
else echo "NOTE delivery: setfacl does not work here; the default-ACL case is not run"; fi
loc=$(locale -a 2>/dev/null | grep -i -m1 '^de_.*\.utf-\?8$')
if [ -n "$loc" ]; then
  LC_ALL="$loc" "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -o "$r12/de" 2>"$r11/err" && ! ls -a "$r12" | has "lean-cc" \
    && check_run "delivery: a checked link under LC_ALL=$loc (the staging checks are numeric)" "$r12/de" \
    || fail "delivery: a checked link under LC_ALL=$loc: $(head -3 "$r11/err")"
else echo "NOTE no German UTF-8 locale installed: the locale test is not run"; fi
chmod 0700 "$r12/w"
fi # separate-link

if area intake; then
# --- tests/intake/accept, end to end: each unit compiled by lean-cc and
#     by gcc, linked with its foreign component (accept-env/NAME.c, by
#     gcc), with the C library and freestanding (the check required on
#     lean-cc's links of both kinds); the
#     program must print and exit as gcc's.
# accept/trap.c ends by __builtin_trap, after marking where with
# unbuffered output: GCC guarantees only abnormal termination (it may call
# abort), lean-cc's ud2 raises SIGILL. Both are read from the wait status,
# not the shell's 128 + N, and the shell-status comparison is skipped.
trap_run() { # name exe (sigill|abnormal)
  if python3 -I -c 'import signal, subprocess, sys
r = subprocess.run([sys.argv[1]], stdout=subprocess.PIPE)
ok = r.returncode == -signal.SIGILL if sys.argv[2] == "sigill" else r.returncode < 0
sys.exit(0 if ok and r.stdout == b"0123456789:T" else 1)' "$2" "$3"
  then pass "$1"; else fail "$1 (wrong termination or output)"; fi
}
run_as_gcc() { # name exe: as gcc's program, or for trap.c killed by SIGILL
  local suf=", runs as gcc's"
  if [ "$n" = trap ]; then trap_run "${1%"$suf"}, killed by SIGILL after printing 0123456789:T" "$2" sigill
  else check_run "$1" "$2"; fi
}
for f in "$root"/tests/intake/accept/*.c; do
  n=$(basename "$f" .c); o="$out/accept-$n"; mkdir -p "$o"; env=()
  if [ -e "$root/tests/intake/accept-env/$n.c" ]; then
    # -fPIE: position-independent code, so that gcc's default PIE link
    # (as on CI's toolchain) takes it too.
    "${fcc[@]}" -fPIE "$root/tests/intake/accept-env/$n.c" -o "$o/env.o" || { fail "accept $n: compile its foreign component"; continue; }
    env=("$o/env.o")
  fi
  gcc -O0 -c "$f" -o "$o/gcc.o" || { fail "accept $n: gcc -c"; continue; }
  nm "$o/gcc.o" "${env[@]}" > "$o/nm.txt"; grep -q " T main$" "$o/nm.txt" || { fail "accept $n: no main in the unit or its foreign component"; continue; }
  gcc "$o/gcc.o" "${env[@]}" -o "$o/gcc-run" || { fail "accept $n: gcc link"; continue; }
  "$o/gcc-run" > "$o/exp.stdout"; echo $? > "$o/exp.exit"
  # A unit with a fixed observation (NAME.stdout): gcc's program must exit
  # 0 printing it, so that a foreign component doing nothing cannot pass.
  if [ -e "${f%.c}.stdout" ]; then
    if [ "$(cat "$o/exp.exit")" = 0 ] && cmp -s "$o/exp.stdout" "${f%.c}.stdout"; then
      pass "accept $n: gcc's program exits 0 printing $n.stdout"
    else fail "accept $n: gcc's program does not exit 0 printing $n.stdout"; continue; fi
  fi
  exp_out="$o/exp.stdout"; exp_rc=$(cat "$o/exp.exit")
  # string-init.c's checks return early: as gcc's program it must pass
  # them all (status 0) and reach its dumps, or the comparison is vacuous.
  if [ "$n" = string-init ]; then
    if [ "$exp_rc" = 0 ]; then pass "accept string-init: gcc's program passes its checks (status 0)"
    else fail "accept string-init: gcc's program exits $exp_rc, not 0 (no comparison run)"; continue; fi
  fi
  [ "$n" = trap ] && trap_run "accept trap: gcc's program terminates abnormally after printing 0123456789:T" "$o/gcc-run" abnormal
  "$cc" -c "$f" -o "$o/lean.o" && gcc "$o/lean.o" "${env[@]}" -o "$o/lean-run" \
    && run_as_gcc "accept $n: compiled by lean-cc (-c), linked by gcc with the C library, runs as gcc's" "$o/lean-run" \
    || fail "accept $n: lean-cc -c and gcc link"
  # ext-bind-unproto-arg.c declares only `int ext_klen();` and calls it
  # through a pointer with an argument, so ext_klen's arity must come from
  # the foreign metadata (issue #1437, as tests/separate-link/foreign-unproto):
  # lean-cc's own links, which take none, refuse it, and the image check of
  # gcc's link of lean-cc's object takes the truthful --foreign=ext_klen:1.
  if [ "$n" = ext-bind-unproto-arg ]; then
    if "$cc" -fvcc-require-image-check "$f" "${env[@]}" -o "$o/dyn" 2>"$o/dyn.err"; then
      fail "accept $n: lean-cc's link with the C library must refuse ext_klen, which has no contract"
    elif has -F 'LinkError.noArity "ext_klen"' < "$o/dyn.err"; then
      pass "accept $n: lean-cc's link with the C library refuses ext_klen for want of a contract"
    else fail "accept $n: link with the C library: wrong refusal: $(head -3 "$o/dyn.err")"; fi
    if "$cc" -nostdlib -fvcc-require-image-check "$f" "${env[@]}" "$out/putchar.o" -o "$o/free" 2>"$o/free.err"; then
      fail "accept $n: lean-cc's freestanding link must refuse ext_klen, which has no contract"
    elif has -F 'LinkError.noArity "ext_klen"' < "$o/free.err"; then
      pass "accept $n: lean-cc's freestanding link refuses ext_klen for want of a contract"
    else fail "accept $n: freestanding link: wrong refusal: $(head -3 "$o/free.err")"; fi
    if gcc -Wl,-z,now "$o/lean.o" "${env[@]}" -o "$o/now" 2>"$o/now.err" \
       && "$cc" --check-image="$o/now" --c-unit="$f" --foreign=ext_klen:1 2>>"$o/now.err"; then
      run_as_gcc "accept $n: gcc's link of lean-cc's object, the image checked with --foreign=ext_klen:1, runs as gcc's" "$o/now"
    else fail "accept $n: the image check with --foreign=ext_klen:1: $(head -3 "$o/now.err")"; fi
    continue
  fi
  "$cc" -fvcc-require-image-check "$f" "${env[@]}" -o "$o/dyn" 2>"$o/dyn.err" \
    && run_as_gcc "accept $n: lean-cc link with the C library, the image checked, runs as gcc's" "$o/dyn" \
    || fail "accept $n: link with the C library: $(head -3 "$o/dyn.err")"
  # Two representative units whose code the optional rules (`Rules.opt`)
  # change, also at -O1, the level that selects them (others, memcpy.c
  # among them, have eligible accesses too; the -O1 harness over every
  # fixture is PR 1b's), and float-arrays.c and float-quals.c, whose
  # floating element accesses (#869, #870) the same rules see, and
  # fnptr-float.c and fnptr-float-env.c, whose indirect calls pass and
  # return SSE values (fn-ptr F3c), and fnptr-va.c and fnptr-va-env.c,
  # whose indirect calls are variadic (fn-ptr F3d), va-arg-sum.c,
  # whose va_arg reads INTEGER, SSE and function-pointer arguments
  # (varargs-defs PR 2), and va-copy.c, whose copies of a list read it
  # again (varargs-defs PR 3).
  case $n in const-left|ptr-scaled|float-arrays|float-quals|struct-assign-pad|fnptr-float|fnptr-float-env|fnptr-va|fnptr-va-env|va-arg-sum|va-copy)
    "$cc" -O1 -fvcc-require-image-check "$f" "${env[@]}" -o "$o/dyn1" 2>"$o/dyn1.err" \
      && check_run "accept $n: lean-cc -O1 link with the C library, the image checked, runs as gcc's (within 60 s)" "$o/dyn1" 60 \
      || fail "accept $n: -O1 link with the C library: $(head -3 "$o/dyn1.err")" ;;
  esac
  if nm "$o/gcc.o" | has " T main$"; then
    "$cc" -nostdlib -fvcc-require-image-check "$f" "${env[@]}" "$out/putchar.o" -o "$o/free" 2>"$o/free.err" \
      && run_as_gcc "accept $n: freestanding lean-cc link, the image checked, runs as gcc's" "$o/free" \
      || fail "accept $n: freestanding link: $(head -3 "$o/free.err")"
  else
    # The freestanding startup calls main unchecked if a foreign component
    # defines it, so that link is refused (PR 21's sixth review).
    "$cc" -nostdlib -fvcc-require-image-check "$f" "${env[@]}" "$out/putchar.o" -o "$o/free" 2>"$o/free.err" \
      && fail "accept $n: a freestanding link with main in its foreign component must be refused" \
      || { grep -q "must define 'int main(void)' in a C unit compiled by lean-cc" "$o/free.err" && [ ! -e "$o/free" ] \
           && pass "accept $n: freestanding link with a foreign main refused" || fail "accept $n: freestanding link: $(head -3 "$o/free.err")"; }
  fi
done
# --- tests/gcc14, end to end: units whose output GCC 11 and GCC 14 give
#     differently (docs/design/ENUMS.md E3b: GCC 14's typing of a GNU
#     enumeration with a constant outside `int`, ruling 2). The host's gcc
#     is not consulted: each unit's expected output is NAME.stdout, GCC
#     14.2's, and lean-cc's program (linked with the C library and
#     freestanding, the image checked) must exit 0 printing it. Where
#     gcc14-gcc is installed, its program must print NAME.stdout too, so
#     the pin is checked against GCC 14; elsewhere that check is skipped.
for f in "$root"/tests/gcc14/*.c; do
  n=$(basename "$f" .c); o="$out/gcc14-$n"; mkdir -p "$o"
  exp_out="${f%.c}.stdout"; exp_rc=0
  if command -v gcc14-gcc >/dev/null 2>&1; then
    if gcc14-gcc -std=gnu17 -O0 -w "$f" -o "$o/gcc14-run" && "$o/gcc14-run" > "$o/gcc14.stdout" && cmp -s "$o/gcc14.stdout" "$exp_out"; then
      pass "gcc14 $n: GCC 14's program exits 0 printing $n.stdout"
    else fail "gcc14 $n: GCC 14's program does not exit 0 printing $n.stdout"; fi
  fi
  "$cc" -fvcc-require-image-check "$f" -o "$o/dyn" 2>"$o/dyn.err" \
    && check_run "gcc14 $n: lean-cc link with the C library, the image checked, prints $n.stdout" "$o/dyn" \
    || fail "gcc14 $n: link with the C library: $(head -3 "$o/dyn.err")"
  "$cc" -nostdlib -fvcc-require-image-check "$f" "$out/putchar.o" -o "$o/free" 2>"$o/free.err" \
    && check_run "gcc14 $n: freestanding lean-cc link, the image checked, prints $n.stdout" "$o/free" \
    || fail "gcc14 $n: freestanding link: $(head -3 "$o/free.err")"
done
# --- tests/intake/accept-libc, end to end: units that call the C library
#     (malloc, free, memset, ...), so linked with it only, never
#     freestanding: each compiled by lean-cc (-c, and linked by lean-cc with
#     the image checked) and by gcc; gcc's program must exit 0 printing
#     NAME.stdout (so that it reached its end), and lean-cc's must print and
#     exit as gcc's. gcc's reference is built with -fno-builtin, so that it
#     calls the library too, and lean-cc's object must have at least as
#     many call relocations of each function as the unit's `calls:` line
#     names it (one name per call site: every call reaches the C library,
#     none is an inline copy).
libc_wrap="$out/accept-libc-wrap.c"
cat > "$libc_wrap" <<'WRAP'
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
void *__real_malloc(size_t n);
void __real_free(void *p);
void *__real_memset(void *d, int c, size_t n);
void *__real_memcpy(void *d, const void *s, size_t n);
/* The record goes to its own file, $VCC_LIBC_TRACE (not the program's
   stderr, which fprintf may write), through vfprintf, which is not
   wrapped, flushed at each record. */
static void trace(const char *fmt, ...) {
  static FILE *t;
  const char *path = getenv("VCC_LIBC_TRACE");
  if (!t && (!path || !(t = fopen(path, "a")))) { fputs("trace: cannot open VCC_LIBC_TRACE\n", stderr); _Exit(97); }
  va_list ap; va_start(ap, fmt); int w = vfprintf(t, fmt, ap); va_end(ap);
  if (w < 0 || fflush(t) != 0) { fputs("trace: cannot write VCC_LIBC_TRACE\n", stderr); _Exit(98); } }
void *__wrap_malloc(size_t n) { trace("malloc %zu\n", n); return __real_malloc(n); }
void __wrap_free(void *p) { trace("free %s\n", p ? "ptr" : "null"); __real_free(p); }
void *__wrap_memset(void *d, int c, size_t n) { trace("memset %zu %d\n", n, c); return __real_memset(d, c, n); }
void *__wrap_memcpy(void *d, const void *s, size_t n) { trace("memcpy %zu\n", n); return __real_memcpy(d, s, n); }
/* The variadic ones forward their arguments through the v* functions. */
int __wrap_printf(const char *f, ...) {
  va_list ap; va_start(ap, f); trace("printf %zu\n", strlen(f)); int r = vprintf(f, ap); va_end(ap); return r; }
int __wrap_fprintf(FILE *s, const char *f, ...) {
  va_list ap; va_start(ap, f); trace("fprintf %s\n", s == stdout ? "stdout" : s == stderr ? "stderr" : "file");
  int r = vfprintf(s, f, ap); va_end(ap); return r; }
int __wrap_snprintf(char *d, size_t n, const char *f, ...) {
  va_list ap; va_start(ap, f); trace("snprintf %zu %s\n", n, d ? "buf" : "null"); int r = vsnprintf(d, n, f, ap); va_end(ap); return r; }
int __real_puts(const char *s);
int __wrap_puts(const char *s) { trace("puts %zu\n", strlen(s)); return __real_puts(s); }
/* qsort calls the unit's comparison back through a counting one: the
   record has the element count and size and, after it returns, the
   number of comparisons (C17 7.22.5.2 fixes no count, but the same
   libc, in both runs, sorting this fixture's small input makes the same
   comparisons). A comparison may call qsort again: 7.22.5p3 forbids
   altering only the array being sorted, and the tested glibc's qsort is
   reentrant, though C17 does not guarantee it (7.1.4p4). Each call keeps
   its own comparison and count, restoring the caller's, and the records
   nest. */
void __real_qsort(void *b, size_t n, size_t sz, int (*c)(const void *, const void *));
static int (*qsort_cmp)(const void *, const void *);
static unsigned long qsort_ncmp;
static int qsort_count(const void *a, const void *b) { qsort_ncmp++; return qsort_cmp(a, b); }
void __wrap_qsort(void *b, size_t n, size_t sz, int (*c)(const void *, const void *)) {
  int (*oc)(const void *, const void *) = qsort_cmp; unsigned long on = qsort_ncmp;
  trace("qsort %zu %zu\n", n, sz); qsort_cmp = c; qsort_ncmp = 0;
  __real_qsort(b, n, sz, qsort_count); trace("qsort-compared %lu\n", qsort_ncmp);
  qsort_cmp = oc; qsort_ncmp = on; }
WRAP
# check_run_err NAME EXE DIR: one run of EXE, its stdout, stderr and exit
# status compared with gcc's (exp_out, DIR/exp.stderr, exp_rc).
check_run_err() {
  local rc
  "$2" > "$3/run.stdout" 2> "$3/run.stderr"; rc=$?
  if cmp -s "$3/run.stdout" "$exp_out" && cmp -s "$3/run.stderr" "$3/exp.stderr" && [ "$rc" == "$exp_rc" ]; then pass "$1"
  else fail "$1 (stdout/stderr/exit differ: rc=$rc)"; fi
}
for f in "$root"/tests/intake/accept-libc/*.c; do
  n=$(basename "$f" .c); o="$out/accept-libc-$n"; mkdir -p "$o"
  gcc -O0 -fno-builtin "$f" -o "$o/gcc-run" || { fail "accept-libc $n: gcc"; continue; }
  "$o/gcc-run" > "$o/exp.stdout" 2> "$o/exp.stderr"; echo $? > "$o/exp.exit"
  if [ "$(cat "$o/exp.exit")" = 0 ] && cmp -s "$o/exp.stdout" "${f%.c}.stdout"; then
    pass "accept-libc $n: gcc's program exits 0 printing $n.stdout"
  else fail "accept-libc $n: gcc's program does not exit 0 printing $n.stdout"; continue; fi
  exp_out="$o/exp.stdout"; exp_rc=$(cat "$o/exp.exit")
  "$cc" -c "$f" -o "$o/lean.o" && gcc "$o/lean.o" -o "$o/lean-run" \
    && check_run_err "accept-libc $n: compiled by lean-cc (-c), linked by gcc with the C library, runs as gcc's (stdout, stderr, exit)" "$o/lean-run" "$o" \
    || fail "accept-libc $n: lean-cc -c and gcc link"
  calls=$(sed -n 's/^ *calls (one name per call site): \(.*\) \*\/$/\1/p' "$f")
  if [ -z "$calls" ]; then fail "accept-libc $n: no calls: line"
  elif objdump -r "$o/lean.o" > "$o/relocs.txt" 2>/dev/null; then
    miss=""
    for c in $(printf '%s\n' $calls | sort -u); do
      want=$(printf '%s\n' $calls | grep -cx "$c")
      got=$(grep -cE "R_X86_64_PLT32 +$c-0x" "$o/relocs.txt")
      [ "$got" -ge "$want" ] || miss="$miss $c ($got of $want)"
    done
    if [ -z "$miss" ]; then pass "accept-libc $n: lean-cc's object has at least the call relocations its calls: line names, per function ($calls)"
    else fail "accept-libc $n: lean-cc's object has too few call relocations:$miss"; fi
  else fail "accept-libc $n: objdump -r of lean-cc's object"; fi
  # Executed calls: gcc's program and lean-cc's object, each linked with
  # wrappers (ld --wrap) that count the calls of malloc, free, memset,
  # memcpy, printf, fprintf, snprintf, puts and qsort, one line per call in order with
  # its byte count (and free's null arguments, printf's format length,
  # fprintf's stream, snprintf's size, puts's string length and qsort's
  # element count and size, then its comparisons; each line is the name, a space
  # and its details, written to the file $VCC_LIBC_TRACE names, apart
  # from the program's stderr, which must also be gcc's), and forward them to the C library (the variadic ones
  # through vprintf, vfprintf and vsnprintf), must both exit 0
  # printing NAME.stdout and record the same calls, every wrapped call
  # (also of a function the `calls:` line does not name), each function
  # the line names called at least as often as it names it (a skipped,
  # inlined, added or misdirected call changes the record). The relocation
  # count above is a separate, static check.
  wraps="-Wl,--wrap=malloc -Wl,--wrap=free -Wl,--wrap=memset -Wl,--wrap=memcpy -Wl,--wrap=printf -Wl,--wrap=fprintf -Wl,--wrap=snprintf -Wl,--wrap=puts -Wl,--wrap=qsort"
  if gcc -O0 -c "$libc_wrap" -o "$o/wrap.o" \
     && gcc -O0 -fno-builtin "$f" "$o/wrap.o" $wraps -o "$o/gcc-traced" \
     && gcc "$o/lean.o" "$o/wrap.o" $wraps -o "$o/lean-traced"; then
    why=""
    for w in gcc lean; do
      : > "$o/$w-trace.txt"
      VCC_LIBC_TRACE="$o/$w-trace.txt" "$o/$w-traced" > "$o/$w-traced.stdout" 2> "$o/$w-traced.stderr" \
        || why="$why; the traced $w program failed"
      cmp -s "$o/$w-traced.stdout" "${f%.c}.stdout" || why="$why; the traced $w program's stdout is not $n.stdout"
    done
    cmp -s "$o/gcc-traced.stderr" "$o/lean-traced.stderr" || why="$why; the traced programs' stderr differ"
    cmp -s "$o/gcc-traced.stderr" "$o/exp.stderr" || why="$why; the traced gcc program's stderr is not the untraced one's"
    for c in $(printf '%s\n' $calls | sort -u); do
      want=$(printf '%s\n' $calls | grep -cx "$c")
      got=$(grep -c "^$c " "$o/gcc-trace.txt")
      [ "$got" -ge "$want" ] || why="$why; gcc's trace has $got of the $want $c calls the calls: line names"
    done
    # Each qsort call records its comparisons, in both traces: exactly
    # one record closing each qsort record, nested records allowed (a
    # comparison sorting another array); a count of 0 only for fewer than
    # two elements, and exactly 0 for none (7.22.5p1 asks no comparison
    # of an empty array), else positive; qsort.c nests one call and sorts
    # an empty array once.
    for w in gcc lean; do
      awk '/^qsort-compared /{ if (d == 0 || $2 !~ /^[0-9]+$/ || (st[d] >= 2 && $2 == 0) || (st[d] == 0 && $2 != 0)) bad=1; if (d > 0) d--; next }
           /^qsort /{ st[++d] = $2 }
           END { exit (bad || d) }' "$o/$w-trace.txt" \
        || why="$why; $w's trace lacks one qsort-compared record closing each qsort call, positive for two or more elements"
      # qsort.c's nested call and empty sort reach the trace.
      if [ "$n" = qsort ]; then
        awk '/^qsort /{ if (++d > m) m = d; next } /^qsort-compared /{ d--; next } END { exit (m < 2) }' "$o/$w-trace.txt" \
          && grep -q '^qsort 0 ' "$o/$w-trace.txt" \
          || why="$why; $w's qsort trace lacks the nested call or the empty sort"
      fi
    done
    cmp -s "$o/gcc-trace.txt" "$o/lean-trace.txt" \
      || why="$why; library calls differ from gcc's: $(tr '\n' ' ' < "$o/lean-trace.txt") vs $(tr '\n' ' ' < "$o/gcc-trace.txt")"
    if [ -z "$why" ]; then
      pass "accept-libc $n: lean-cc's program makes gcc's library calls ($(grep -vc '^qsort-compared ' "$o/gcc-trace.txt") calls, in order, with their sizes)"
    else fail "accept-libc $n: traced runs${why#;}"; fi
  else fail "accept-libc $n: the traced links"; fi
  "$cc" -fvcc-require-image-check "$f" -o "$o/dyn" 2>"$o/dyn.err" \
    && check_run_err "accept-libc $n: lean-cc link with the C library, the image checked, runs as gcc's (stdout, stderr, exit)" "$o/dyn" "$o" \
    || fail "accept-libc $n: link with the C library: $(head -3 "$o/dyn.err")"
done
# A variadic prototype's arity is its fixed parameters' count (issue #687;
# ImageCheck.protosOf): the replay of printf.c's checked link, from the
# source (--c-unit) or from the image's own unit records, derives
# printf:1 whatever its calls pass, accepts it, fprintf:2 and snprintf:3
# explicitly, and refuses printf:2, fprintf:1 and snprintf:2.
o="$out/accept-libc-printf"; f="$root/tests/intake/accept-libc/printf.c"
if [ -x "$o/dyn" ]; then
  "$cc" --check-image="$o/dyn" --c-unit="$f" 2>"$o/replay.err" \
    && "$cc" --check-image="$o/dyn" --c-unit="$f" --foreign=printf:1 2>>"$o/replay.err" \
    && "$cc" --check-image="$o/dyn" 2>>"$o/replay.err" \
    && "$cc" --check-image="$o/dyn" --foreign=printf:1 2>>"$o/replay.err" \
    && "$cc" --check-image="$o/dyn" --c-unit="$f" --foreign=fprintf:2 --foreign=snprintf:3 2>>"$o/replay.err" \
    && "$cc" --check-image="$o/dyn" --foreign=fprintf:2 --foreign=snprintf:3 2>>"$o/replay.err" \
    && pass "accept-libc printf: the replay (from the source and from the image's records) derives and accepts printf:1, fprintf:2 and snprintf:3, their fixed parameters' counts" \
    || fail "accept-libc printf: replay: $(head -3 "$o/replay.err")"
  "$cc" --check-image="$o/dyn" --c-unit="$f" --foreign=printf:2 2>"$o/replay2.err" \
    && fail "accept-libc printf: --foreign=printf:2 must be refused (the prototype has 1 fixed parameter)" \
    || { grep -q "foreign function printf is declared as printf:2 (--foreign, or one of our units' declarations), but our units' declarations give printf:1" "$o/replay2.err" \
         && pass "accept-libc printf: the replay refuses printf:2" \
         || fail "accept-libc printf: --foreign=printf:2: $(head -3 "$o/replay2.err")"; }
  for t in fprintf:1:2 snprintf:2:3; do
    fn=${t%%:*}; r=${t#*:}; bad=${r%%:*}; good=${r#*:}
    "$cc" --check-image="$o/dyn" --c-unit="$f" --foreign="$fn:$bad" 2>"$o/replay-$fn.err" \
      && fail "accept-libc printf: --foreign=$fn:$bad must be refused (the prototype has $good)" \
      || { grep -q "foreign function $fn is declared as $fn:$bad (--foreign, or one of our units' declarations), but our units' declarations give $fn:$good" "$o/replay-$fn.err" \
           && pass "accept-libc printf: the replay refuses $fn:$bad ($good fixed parameters)" \
           || fail "accept-libc printf: --foreign=$fn:$bad: $(head -3 "$o/replay-$fn.err")"; }
  done
  "$cc" --check-image="$o/dyn" --foreign=printf:2 2>"$o/replay3.err" \
    && fail "accept-libc printf: --foreign=printf:2 must be refused from the image's records too" \
    || { grep -qF -e "foreign function printf is declared as printf:2 (--foreign, or one of our units' declarations), but our units' declarations give printf:1" \
           -e "foreign function printf is declared with conflicting contracts printf:2 and printf:1" \
           -e "foreign function printf is declared with conflicting contracts printf:1 and printf:2" "$o/replay3.err" \
         && pass "accept-libc printf: the replay from the image's records refuses printf:2" \
         || fail "accept-libc printf: --foreign=printf:2 (records): $(head -3 "$o/replay3.err")"; }
  # The floating fields of a variadic prototype's contract: printf's named
  # parameter is INTEGER and its result INTEGER, so printf:1+1 and
  # printf:1:sse are refused, from the source and from the records.
  for c in 1+1 1:sse; do
    for mode in src rec; do
      if [ $mode = src ]; then set -- --c-unit="$f"; else set --; fi
      # From the source the explicit contract replaces the derived one, so
      # the prototype comparison reports it; from the records both are
      # declared, and the conflict may be reported too.
      if [ $mode = src ]; then alt1=; alt2=; else
        alt1="foreign function printf is declared with conflicting contracts printf:$c and printf:1"
        alt2="foreign function printf is declared with conflicting contracts printf:1 and printf:$c"; fi
      "$cc" --check-image="$o/dyn" "$@" --foreign="printf:$c" 2>"$o/replay-f.err" \
        && fail "accept-libc printf: --foreign=printf:$c ($mode) must be refused" \
        || { grep -qF -e "foreign function printf is declared as printf:$c (--foreign, or one of our units' declarations), but our units' declarations give printf:1" \
               ${alt1:+-e "$alt1"} ${alt2:+-e "$alt2"} "$o/replay-f.err" \
             && pass "accept-libc printf: the replay ($mode) refuses printf:$c" \
             || fail "accept-libc printf: --foreign=printf:$c ($mode): $(head -3 "$o/replay-f.err")"; }
    done
  done
else fail "accept-libc printf: no checked link to replay"; fi
exp_out="$fx/expected.stdout"; exp_rc=$(cat "$fx/expected.exit")
# An external old-style definition and another unit's prototype that does
# not agree with its promoted parameter types (C17 6.7.6.3p15, 6.2.7p2):
# the units do not link as C (C.Linked.WF.knrProto, the driver's link
# check), for an empty identifier list against a parameter (`int f(int);`
# against `int f() { ... }`) and for a K&R `int` parameter against a
# prototype's `long`. tests/fixtures/knr-proto has prototypes that agree.
o="$out/knr-proto-link"; mkdir -p "$o"
printf 'int f(int);\nint main(void) { return f(1); }\n' > "$o/fa.c"
printf 'int f() { return 0; }\n' > "$o/fb.c"
printf 'int g(long);\nint main(void) { return g(1); }\n' > "$o/ga.c"
printf 'int g(x) int x; { return x - 1; }\n' > "$o/gb.c"
for pr in "fa fb" "ga gb"; do
  set -- $pr
  if "$cc" "$o/$1.c" "$o/$2.c" -o "$o/$1$2" 2>"$o/$1$2.err"; then
    fail "knr-proto link: $1.c with $2.c must not link as C"
  elif grep -q "the C units do not link: the declarations of '${1%a}' do not agree" "$o/$1$2.err" && [ ! -e "$o/$1$2" ]; then
    pass "knr-proto link: $1.c with $2.c (a prototype that disagrees with an old-style definition) does not link as C"
  else fail "knr-proto link: $1.c with $2.c: $(head -3 "$o/$1$2.err")"; fi
done
# Another unit's prototype against an external K&R definition whose
# parameter the promotions change (C17 6.7.6.3p15: compatible only with
# the promoted type). `int f(char);` or `int f(float);` against
# `int f(c) char c;` / `int f(x) float x;` does not link as C
# (DriverTests.link_compat_c17 pins C.Linked.WF.knrProto's refusal); the
# intake refuses the definition before the link check, as a parameter
# passed with another type. `int f(int);` against the `char` definition
# is C: with the definition by gcc and the caller by lean-cc it runs as
# gcc's. `int f(char *);` against `int f(p) char *p;` links and runs.
printf 'int f(char);\nint main(void) { return f(3) - 4; }\n' > "$o/pca.c"
printf 'int f(int);\nint main(void) { return f(3) - 4; }\n' > "$o/pia.c"
printf 'int f(c) char c; { return c + 1; }\n' > "$o/pcb.c"
printf 'int f(float);\nint main(void) { return f(3.0f) - 4; }\n' > "$o/pfa.c"
printf 'int f(x) float x; { return (int)x + 1; }\n' > "$o/pfb.c"
printf 'int f(char *);\nint main(void) { char s[] = "abc"; return f(s) - 98; }\n' > "$o/ppa.c"
printf 'int f(p) char *p; { return p[1]; }\n' > "$o/ppb.c"
for pr in "pca pcb" "pia pcb" "pfa pfb"; do
  set -- $pr
  if "$cc" "$o/$1.c" "$o/$2.c" -o "$o/$1$2" 2>"$o/$1$2.err"; then
    fail "knr-proto link: $1.c with $2.c (a K&R parameter the promotions change) must be refused"
  elif grep -q "a parameter of the function 'f' is passed with another type \[slice.function\]" "$o/$1$2.err" \
       && [ ! -e "$o/$1$2" ]; then
    pass "knr-proto link: $1.c with $2.c (a K&R parameter the promotions change) is refused"
  else fail "knr-proto link: $1.c with $2.c: $(head -3 "$o/$1$2.err")"; fi
done
if gcc -std=c17 -O0 "$o/pia.c" "$o/pcb.c" -o "$o/gpiapcb" 2>"$o/gpiapcb.err" \
   && gcc -std=c17 -O0 -c "$o/pcb.c" -o "$o/pcb.o" 2>>"$o/gpiapcb.err" \
   && "$cc" -c "$o/pia.c" -o "$o/pia.o" 2>>"$o/gpiapcb.err" \
   && gcc "$o/pia.o" "$o/pcb.o" -o "$o/lpiapcb" 2>>"$o/gpiapcb.err"; then
  "$o/gpiapcb"; g=$?; "$o/lpiapcb"; l=$?
  if [ "$g" = 0 ] && [ "$l" = "$g" ]; then
    pass "knr-proto link: lean-cc's int f(int) caller of gcc's K&R char definition runs as gcc's"
  else fail "knr-proto link: int f(int) against K&R char: gcc $g, lean-cc caller $l"; fi
else fail "knr-proto link: int f(int) against K&R char: $(head -3 "$o/gpiapcb.err")"; fi
if gcc -std=c17 -O0 "$o/ppa.c" "$o/ppb.c" -o "$o/gppappb" 2>"$o/ppappb.err" \
   && "$cc" "$o/ppa.c" "$o/ppb.c" -o "$o/ppappb" 2>>"$o/ppappb.err"; then
  "$o/gppappb"; g=$?; "$o/ppappb"; l=$?
  if [ "$g" = 0 ] && [ "$l" = "$g" ]; then
    pass "knr-proto link: int f(char *) against K&R char *p links and runs as gcc's"
  else fail "knr-proto link: int f(char *) against K&R char *p: gcc $g, lean-cc $l"; fi
else fail "knr-proto link: int f(char *) against K&R char *p: $(head -3 "$o/ppappb.err")"; fi
# A gcc unit calling lean-cc's external definitions without a prototype
# (`T f();`): a K&R one with a pointer, an `unsigned long` and a `double`
# parameter (an SSE argument, `%al` set by gcc's call), and one with an
# empty identifier list. The arguments arrive promoted, at the
# definitions' incoming types (C.InArgs), as lean-cc's entry expects.
printf 'unsigned long s();\ndouble h();\nint z();\nint main(void) { int k = 3; return s(5UL, &k) == 15 && h(2.5, 4L) == 10.0 ? z() : 1; }\n' > "$o/sa.c"
printf 'unsigned long s(v, k) unsigned long v; int *k; { return v * (unsigned long)*k; }\ndouble h(x, n) double x; long n; { return x * (double)n; }\nint z() { return 0; }\n' > "$o/sb.c"
if ! gcc -std=c17 -O0 -c "$o/sa.c" -o "$o/sa.o" 2>"$o/sa.err"; then
  fail "knr-proto link: gcc -c of the caller without a prototype: $(head -3 "$o/sa.err")"
elif ! "$cc" -c "$o/sb.c" -o "$o/sb.o" 2>"$o/sb.err"; then
  fail "knr-proto link: lean-cc -c of the external definitions without a prototype: $(head -3 "$o/sb.err")"
elif ! gcc "$o/sa.o" "$o/sb.o" -o "$o/sasb" 2>"$o/sasb.err"; then
  fail "knr-proto link: gcc link of the caller without a prototype: $(head -3 "$o/sasb.err")"
elif "$o/sasb"; then pass "knr-proto link: gcc calls without a prototype of lean-cc's external K&R and empty-list definitions"
else fail "knr-proto link: gcc's calls without a prototype of lean-cc's definitions returned $?"; fi
fi # intake

if area driver; then
# The driver's link-mode tests take the two-unit fixture's gcc objects,
# which the fixtures area builds; build them when it did not run.
mkdir -p "$out/two-unit"
for u in a b; do
  [ -e "$out/two-unit/gcc-$u.o" ] || gcc -O0 -c "$fx/$u.c" -o "$out/two-unit/gcc-$u.o" || fail "driver: gcc -c two-unit/$u.c"
done
# --- Reproducibility: identical inputs give identical bytes.
# reproducible_s CC SRC DIR: both compiles of SRC (from the current
# directory and from DIR) succeed and give identical assembly, written
# afresh (a stale pair that cannot be removed fails the check).
reproducible_s() {
  rm -f "$3/r1.s" "$3/r2.s" && [ ! -e "$3/r1.s" ] && [ ! -e "$3/r2.s" ] || return 1
  "$1" -S "$2" -o "$3/r1.s" && (cd "$3" && "$1" -S "$2" -o r2.s) && cmp -s "$3/r1.s" "$3/r2.s"
}
reproducible_s "$cc" "$fx/a.c" "$out" && pass "reproducible assembly output" || fail "reproducible assembly output"
# A compile that fails is no reproducibility, even when it leaves the
# same bytes twice: a stand-in compiler writes its -o file, then exits
# with the status REPRO_FAIL_AT names for its call (0 0: both succeed, the
# control; 1 0: the first fails; 0 1: the second). With REPRO_NOWRITE it
# writes nothing and succeeds: identical stale outputs left from before
# must not pass for its own. With REPRO_DIFF its second call writes
# other bytes: two successful compiles that differ fail.
mkdir -p "$out/repro-fail"
printf '#!/bin/sh\nn=$(cat "$REPRO_COUNT" 2>/dev/null || echo 0); n=$((n + 1)); echo $n > "$REPRO_COUNT"\n[ -n "${REPRO_NOWRITE:-}" ] && exit 0\nb=same; [ -n "${REPRO_DIFF:-}" ] && [ $n = 2 ] && b=other\nwhile [ $# -gt 0 ]; do [ "$1" = -o ] && echo $b > "$2"; shift; done\nset -- $REPRO_FAIL_AT\nshift $((n - 1)); exit "$1"\n' > "$out/repro-fail/cc"
chmod +x "$out/repro-fail/cc" || fail "reproducible assembly output: the stand-in compiler could not be made"
for at in "0 0" "1 0" "0 1" "nowrite" "differ"; do
  rm -f "$out/repro-fail/count"
  nw=; [ "$at" = nowrite ] && { nw=1; echo stale > "$out/repro-fail/r1.s"; echo stale > "$out/repro-fail/r2.s"; }
  df=; [ "$at" = differ ] && df=1
  fa=$at; case $at in nowrite|differ) fa="0 0" ;; esac
  if REPRO_COUNT="$out/repro-fail/count" REPRO_FAIL_AT="$fa" REPRO_NOWRITE=$nw REPRO_DIFF=$df \
     reproducible_s "$out/repro-fail/cc" "$fx/a.c" "$out/repro-fail"; then
    r=passes
  else r=fails; fi
  case "$at:$r" in
    "0 0:passes"|"1 0:fails"|"0 1:fails"|"nowrite:fails"|"differ:fails") pass "reproducible assembly output: stand-in compiles ($at): $r the check" ;;
    *) fail "reproducible assembly output: stand-in compiles ($at) must $([ "$at" = "0 0" ] && echo pass || echo fail) the check" ;;
  esac
done

# --- Per-pass compile-time report.
# report_meets REPORT PYTHON-CONDITION: the first line of the time report
# REPORT, as r, meets the condition.
report_meets() { python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); sys.exit(0 if eval(sys.argv[2]) else 1)' "$1" "$2" 2>/dev/null; }
# timed REPORT PYTHON-CONDITION COMMAND...: COMMAND (its exit status in
# timed_rc, its stderr in REPORT.err) exits 0 and the time report it
# wrote, REPORT (removed first; a report that cannot be removed is the
# failure, timed_rc 125), meets the condition. Once its timed build has
# started, the driver attempts the report however that build ends (in
# `finally`), so a failed link's report can name host:link too: the
# command's exit status is checked first (#717).
timed() {
  local f=$1 c=$2; shift 2
  if ! rm -f "$f" || [ -e "$f" ]; then timed_rc=125; return 1; fi
  "$@" 2> "$f.err"; timed_rc=$?
  [ "$timed_rc" -eq 0 ] && report_meets "$f" "$c"
}
# timed_pair WHAT PYTHON-CONDITION DIAGNOSTIC STEM: the check of WHAT, through
# `timed`, on the command in tp_good (it must pass; its report is
# $out/STEM-good.jsonl) and on its control in tp_bad (its report
# $out/STEM-bad.jsonl, so that it cannot replace the first's; each pair has
# its own STEM), a command that fails with DIAGNOSTIC (a fixed string) on stderr
# after writing a report that meets the condition (`timed` must refuse
# it). One function for both, so that the normal check cannot drift from
# the gate its control shows.
timed_pair() {
  local what=$1 c=$2 diag=$3 good=$out/$4-good.jsonl bad=$out/$4-bad.jsonl
  timed "$good" "$c" "${tp_good[@]}" && pass "$what" || fail "$what (exit $timed_rc; its report $good)"
  if timed "$bad" "$c" "${tp_bad[@]}"; then fail "time report: a failed command's report passes the check: $what"
  elif [ "$timed_rc" -ne 0 ] && [ "$timed_rc" -ne 125 ] && report_meets "$bad" "$c" && has -F "$diag" < "$bad.err"; then
    pass "time report: a command that fails (exit $timed_rc, \"$diag\") with a report meeting the check fails it: $what"
  else fail "time report: the control did not fail as planned (exit $timed_rc, its report and \"$diag\"), so it shows nothing: $what: $(head -c 300 "$bad.err" 2>/dev/null | tr '\n' ' ')"; fi
}
passes_rss='r["passes"] and r["peak_rss_kb"] > 0'
delegated='(lambda n: "host:assemble" in n and "host:link" in n and any(x.startswith("compileUnit:") for x in n))([p["pass"] for p in r["passes"]])'
# The controls: an -S whose output's directory is missing (its report has
# the compile's passes and peak memory), and a link whose image the
# required check then refuses (`counter` moved by --defsym; its report
# has every delegated stage, host:link included).
rm -rf "$out/no-such-dir"
tp_good=("$cc" -S "$fx/b.c" -o "$out/t.s" --time-report="$out/time-s-good.jsonl")
tp_bad=("$cc" -S "$fx/b.c" -o "$out/no-such-dir/t.s" --time-report="$out/time-s-bad.jsonl")
timed_pair "time report is valid JSON with passes and peak memory" "$passes_rss" "$out/no-such-dir/t.s" time-s
tp_good=("$cc" "$fx/a.c" "$fx/b.c" -o "$out/tl" --time-report="$out/time-link-good.jsonl")
tp_bad=("$cc" -fvcc-require-image-check -Wl,--defsym,counter=0 "$fx/a.c" "$fx/b.c" -o "$out/tl-bad" --time-report="$out/time-link-bad.jsonl")
timed_pair "time report covers delegated stages" "$delegated" "the linked image does not match the compiled program" time-link

# --- The middle end's outcome counts (docs/design/OPT.md, section 2.3,
# *Reporting*): one entry per pass per compiled unit, at the level the
# unit ran. The schedule is slot promotion (M3), then constant folding
# (M1), then compare-and-branch (B3), at every level but -O0. Each pass's
# PR adds its counts here.
#   outcome_rows REPORT...: the outcome rows of each report, by unit, the
#   compilation ordinal dropped (so that a unit's rows in a two-unit
#   invocation compare with its own compilation's).
outcome_rows='import json, sys
def rows(f):
    r = json.loads(open(f).readline())
    d = {}
    for o in r["outcomes"]:
        d.setdefault(o["unit"], []).append({k: v for k, v in o.items() if k != "compilation"})
    return r, d
'
#   At -O0 nothing runs: two units recorded, no rows.
rm -f "$out/time.jsonl"
"$cc" -O0 "$fx/a.c" "$fx/b.c" -o "$out/tlv" --time-report="$out/time.jsonl" 2>/dev/null && \
python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); o=r["outcomes"]; assert isinstance(o, list) and o == [] and r["compilations"] == 2, r' \
  "$out/time.jsonl" && pass "time report: outcome counts at -O0 (two units recorded, no pass run)" || fail "time report: outcome counts at -O0"
#   At every other level, a promote row, a fold row and a cmpbr row per
#   unit, each the unit's own compilation's (a.c's main promotes its
#   local i, folding changes main, folding -7 / 2's negation and the
#   conversion promotion adds to i's initial 0, and both its functions
#   branch on comparisons, so its counts differ from b.c's, which has
#   nothing to promote, fold or substitute).
for lvl in -O1 -O2 -O3 -Os -Og; do
  rm -f "$out/time.jsonl" "$out/ta.jsonl" "$out/tb.jsonl"
  "$cc" $lvl "$fx/a.c" "$fx/b.c" -o "$out/tlv" --time-report="$out/time.jsonl" 2>/dev/null && \
  "$cc" $lvl -S "$fx/a.c" -o "$out/tla.s" --time-report="$out/ta.jsonl" && "$cc" $lvl -S "$fx/b.c" -o "$out/tlb.s" --time-report="$out/tb.jsonl" && \
  python3 -I -c "$outcome_rows"'
r, d = rows(sys.argv[1]); _, a = rows(sys.argv[2]); _, b = rows(sys.argv[3])
ua, ub = sys.argv[4], sys.argv[5]
assert r["compilations"] == 2 and [(o["unit"], o["compilation"]) for o in r["outcomes"]] == [(ua, 0)] * 3 + [(ub, 1)] * 3, r
assert d == {ua: a[ua], ub: b[ub]}, (d, a, b)
c = lambda rs: [(o["pass"], o["changed"], o["noChange"], o["fallback"]) for o in rs]
assert c(a[ua]) == [("promote", 1, 1, 0), ("fold", 1, 1, 0), ("cmpbr", 2, 0, 0)] and c(b[ub]) == [("promote", 0, 1, 0), ("fold", 0, 1, 0), ("cmpbr", 0, 1, 0)], (a, b)' \
    "$out/time.jsonl" "$out/ta.jsonl" "$out/tb.jsonl" "$fx/a.c" "$fx/b.c" \
    && pass "time report: outcome counts at $lvl (a promote, a fold and a cmpbr row per unit, each its own compilation's, a.c's and b.c's differing)" || fail "time report: outcome counts at $lvl"
done
#   The fold in the emitted code: 6 * 7 is an imul at -O0, the constant
#   42 at every other level.
printf 'int f(void) { return 6 * 7; }\n' > "$out/fold.c"
fok=1
"$cc" -O0 -S "$out/fold.c" -o "$out/fold-O0.s" && grep -q imul "$out/fold-O0.s" && ! grep -q '\$42\b' "$out/fold-O0.s" || fok=0
for lvl in -O1 -O2 -O3 -Os -Og; do
  "$cc" $lvl -S "$out/fold.c" -o "$out/fold$lvl.s" && grep -q '\$42\b' "$out/fold$lvl.s" && ! grep -q imul "$out/fold$lvl.s" || fok=0
done
[ $fok = 1 ] && pass "constant folding: 6 * 7 is an imul at -O0 and the constant 42 at -O1, -O2, -O3, -Os and -Og" \
  || fail "constant folding: 6 * 7 not folded as expected"
#   Slot promotion in the emitted code (OPT.md M3, `Opt.promote`): f's
#   locals s and i are read from the frame at -O0 and kept in
#   temporaries at every other level, where the only C slot f reads is
#   its parameter n's (a parameter's slot is no candidate), and the
#   writes of s and i are kept (M3-c keeps every write; the test checks
#   this fixture's write counts). The test's
#   recognition rule, for the current emitter: within f's own body (from
#   `f:` to its `.cfi_endproc`, with no other global label between), a
#   C slot access is `lea K(%rsp), %rcx` then a move from `(%rcx)` (a
#   read of slot K) or to it (a write); n's slot is the first one
#   written (the emitter stores the parameters first); and every other
#   line with a memory operand is the stack probe `cmpb $0, (%rsp)`, a
#   `(%rip)` address, the entry's save of a callee-saved register
#   (`movq %R, K(%rsp)`, before f's first jump) or that register's
#   matching reload from the same offset (anywhere in f's body). The
#   program checks the loop's zero-, one- and many-trip results (each
#   iteration adds i + 1), the same at every level.
printf 'int f(int n) { int s = 0; for (int i = 0; i < n; i++) s += i + 1; return s; }\nint main(void) { return f(0) == 0 && f(1) == 1 && f(10) == 55 ? 0 : 1; }\n' > "$out/prom.c"
#   prom_loads FILE.s MODE: with either MODE, f writes n's slot once and
#   two other slots twice each (an initialiser's and the loop's store);
#   with MODE O0, the slots f reads are exactly the three it writes; with
#   MODE opt, exactly n's.
prom_loads='import re, sys
L = [l.strip() for l in open(sys.argv[1])]
i = L.index("f:")
L = L[i + 1:L.index(".cfi_endproc", i)]
if any(re.fullmatch(r"[A-Za-z_][\w.$]*:", l) for l in L): sys.exit(1)
j = next(k for k, l in enumerate(L) if l.startswith("jmp"))
cs = {"rbx", "rbp", "r12", "r13", "r14", "r15"}
saved, rd, wr, used = set(), [], [], set()
for k, l in enumerate(L):
    m = re.fullmatch(r"movq %(\w+), (\d*)\(%rsp\)", l)
    if k < j and m and m.group(1) in cs: saved.add((m.group(1), m.group(2))); used.add(k)
for k, l in enumerate(L):
    if k in used or "(" not in l or l.startswith("."): continue
    m = re.fullmatch(r"leaq? (\d*)\(%rsp\), %rcx", l)
    n = L[k + 1] if k + 1 < len(L) else ""
    if m and re.fullmatch(r"mov\w* \(%rcx\), %\w+", n): rd.append(m.group(1)); used.add(k + 1); continue
    if m and re.fullmatch(r"mov\w* %\w+, \(%rcx\)", n): wr.append(m.group(1)); used.add(k + 1); continue
    m = re.fullmatch(r"movq (\d*)\(%rsp\), %(\w+)", l)
    if m and (m.group(2), m.group(1)) in saved: continue
    if l == "cmpb $0, (%rsp)" or re.fullmatch(r"leaq? [\w.$]+\(%rip\), %\w+", l): continue
    sys.exit(1)
if not wr: sys.exit(1)
p = wr[0]
o = set(wr) - {p}
ok = len(o) == 2 and wr.count(p) == 1 and all(wr.count(x) == 2 for x in o)
ok = ok and set(rd) == (set(wr) if sys.argv[2] == "O0" else {p})
sys.exit(0 if ok else 1)'
pok=1
"$cc" -O0 -S "$out/prom.c" -o "$out/prom-O0.s" && python3 -I -c "$prom_loads" "$out/prom-O0.s" O0 || pok=0
"$cc" -O0 "$out/prom.c" -o "$out/prom-O0" && timeout --kill-after=10 60 "$out/prom-O0" || pok=0
for lvl in -O1 -O2 -O3 -Os -Og; do
  "$cc" $lvl -S "$out/prom.c" -o "$out/prom$lvl.s" && python3 -I -c "$prom_loads" "$out/prom$lvl.s" opt || pok=0
  "$cc" $lvl "$out/prom.c" -o "$out/prom$lvl" && timeout --kill-after=10 60 "$out/prom$lvl" || pok=0
done
[ $pok = 1 ] && pass "slot promotion: f's locals are read from the frame at -O0, and at -O1, -O2, -O3, -Os and -Og only its parameter's slot is, their writes kept, with the same zero-, one- and many-trip results" \
  || fail "slot promotion: f's slot reads at -O0 or at another level, or a result, differ from what promotion gives"
#   A 32-bit value set by a 64-bit copy (OPT.md B1, `Rules.set64Rule`):
#   at -O0 a 32-bit copy whose source and destination share a register
#   is emitted as `movq %rX, %rax; movl %eax, %eax; movq %rax, %rX`; at
#   every other level the copy is 64-bit and destruction drops it, so
#   neither that pattern nor a kept 64-bit self-copy (`movq %rX, %rax;
#   movq %rax, %rX`) is left. b1.c's f converts a computed 32-bit value;
#   b1w.c narrows an unsigned long with nonzero upper bits, so the
#   64-bit copy carries them in the 32-bit temporary's register, and
#   stores, compares, returns and widens the result. Each program's
#   result is the same at every level.
printf 'unsigned f(int a, int b) { unsigned u = (unsigned)(a - b); return u + 1u; }\nint main(void) { return f(5, 3) == 3u && f(0, 1) == 0u ? 0 : 1; }\n' > "$out/b1.c"
printf 'unsigned long g(unsigned long a) { return (unsigned)a; }\nunsigned h(unsigned long a) { unsigned u = (unsigned)a; return u; }\nint main(void) {\n  unsigned long a = 0x1234567800000001UL;\n  unsigned long w = h(a);\n  return g(a) == 1 && w == 1 && h(a) == 1u ? 0 : 1;\n}\n' > "$out/b1w.c"
#   b1_count FILE.s KIND [FUNC]: the number of same-register copies
#   through rax, with the zero-extension between (KIND movl) or without
#   (KIND movq), in the whole file or in function FUNC's body only.
b1_count='import re, sys
L = [l.strip() for l in open(sys.argv[1])]
if len(sys.argv) > 3:
    i = L.index(sys.argv[3] + ":")
    L = L[i:L.index(".cfi_endproc", i)]
n = 0
if sys.argv[2] == "movl":
    for i in range(1, len(L) - 1):
        a = re.fullmatch(r"movq %(r\w+), %rax", L[i - 1])
        c = re.fullmatch(r"movq %rax, %(r\w+)", L[i + 1])
        n += bool(a and c and L[i] == "movl %eax, %eax" and a.group(1) == c.group(1))
else:
    for i in range(len(L) - 1):
        a = re.fullmatch(r"movq %(r\w+), %rax", L[i])
        c = re.fullmatch(r"movq %rax, %(r\w+)", L[i + 1])
        n += bool(a and c and a.group(1) == c.group(1))
print(n)'
bok=1
for p in b1 b1w; do
  "$cc" -O0 "$out/$p.c" -o "$out/$p-O0" && timeout --kill-after=10 60 "$out/$p-O0" || bok=0
  for lvl in -O1 -O2 -O3 -Os -Og; do
    "$cc" $lvl -S "$out/$p.c" -o "$out/$p$lvl.s" && [ "$(python3 -I -c "$b1_count" "$out/$p$lvl.s" movq)" = 0 ] || bok=0
    #   g's widening of its 32-bit result is a real zero-extension
    #   (`movx`), so in b1w.c only h (the narrowing set by the copy) has
    #   no movl pattern left.
    if [ $p = b1w ]; then [ "$(python3 -I -c "$b1_count" "$out/$p$lvl.s" movl h)" = 0 ] || bok=0
    else [ "$(python3 -I -c "$b1_count" "$out/$p$lvl.s" movl)" = 0 ] || bok=0; fi
    "$cc" $lvl "$out/$p.c" -o "$out/$p$lvl" && timeout --kill-after=10 60 "$out/$p$lvl" || bok=0
  done
done
"$cc" -O0 -S "$out/b1.c" -o "$out/b1-O0.s" && [ "$(python3 -I -c "$b1_count" "$out/b1-O0.s" movl)" -gt 0 ] || bok=0
"$cc" -O0 -S "$out/b1w.c" -o "$out/b1w-O0.s" && [ "$(python3 -I -c "$b1_count" "$out/b1w-O0.s" movl h)" -gt 0 ] || bok=0
[ $bok = 1 ] && pass "32-bit copies: the same-register movl %eax, %eax copy is emitted at -O0 and gone, with no 64-bit self-copy left, at -O1, -O2, -O3, -Os and -Og, with the same results (upper bits carried through a narrowing included)" \
  || fail "32-bit copies: the -O0 copy pattern, its absence (or a kept self-copy) at the other levels, or a result differs"
# A checked separate link of two objects recompiles both for the image
# check: each replay is recorded too, with its unit's own counts. Both
# units are compiled at -O1, and each has code that depends on the level
# (a fold: an imul at -O0, the constant 42 at -O1), so that a replay at
# -O0 would fail the check (-O1 and -O2 give the same code here).
printf 'int g(void);\nint main(void) { return g() - 6 * 7; }\n' > "$out/ra.c"
printf 'int g(void) { return 2 * 21; }\nint h(int x) { return x; }\n' > "$out/rb.c"
rok=1
for u in ra rb; do
  "$cc" -O0 -S "$out/$u.c" -o "$out/$u-0.s" && "$cc" -O1 -S "$out/$u.c" -o "$out/$u-1.s" && \
    grep -q imul "$out/$u-0.s" && ! grep -q '\$42\b' "$out/$u-0.s" && grep -q '\$42\b' "$out/$u-1.s" && ! grep -q imul "$out/$u-1.s" || rok=0
done
rm -f "$out/time.jsonl" "$out/ta.jsonl" "$out/tb.jsonl"
[ $rok = 1 ] && "$cc" -O1 -c "$out/ra.c" -o "$out/ora.o" --time-report="$out/ta.jsonl" && "$cc" -O1 -c "$out/rb.c" -o "$out/orb.o" --time-report="$out/tb.jsonl" && \
  "$cc" -fvcc-require-image-check "$out/ora.o" "$out/orb.o" -o "$out/tlr" --time-report="$out/time.jsonl" 2>/dev/null && \
  timeout --kill-after=10 60 "$out/tlr" && \
  python3 -I -c "$outcome_rows"'
r, d = rows(sys.argv[1]); _, a = rows(sys.argv[2]); _, b = rows(sys.argv[3])
ua, ub = sys.argv[4], sys.argv[5]
n = [p["pass"] for p in r["passes"]]
assert r["compilations"] == 2 and sum(x.startswith("replay:") for x in n) == 2 and "check-image" in n, n
assert all(o["replay"] for o in r["outcomes"]) and not any(o["replay"] for o in a[ua] + b[ub]), r
assert sorted((o["unit"], o["compilation"]) for o in r["outcomes"]) == sorted([(ua, 0)] * 3 + [(ub, 1)] * 3), r
strip = lambda rs: [{k: v for k, v in o.items() if k != "replay"} for o in rs]
assert {u: strip(rs) for u, rs in d.items()} == {ua: strip(a[ua]), ub: strip(b[ub])}, (d, a, b)
c = lambda rs: [(o["pass"], o["changed"], o["noChange"], o["fallback"]) for o in rs]
assert c(a[ua]) == [("promote", 0, 1, 0), ("fold", 1, 0, 0), ("cmpbr", 0, 1, 0)] and c(b[ub]) == [("promote", 0, 2, 0), ("fold", 1, 1, 0), ("cmpbr", 0, 2, 0)], (a, b)' \
    "$out/time.jsonl" "$out/ta.jsonl" "$out/tb.jsonl" "$out/ra.c" "$out/rb.c" \
    && pass "time report: a checked separate link of two -O1 units with level-dependent code, the image checked, each replay recorded with its unit's own counts" \
    || fail "time report: replayed units recorded"
# A replay whose source changed since its object was compiled is refused,
# and recorded before the refusal.
"$cc" -O1 -c "$fx/a.c" -o "$out/oa.o" && cp "$fx/b.c" "$out/stale.c" && "$cc" -c "$out/stale.c" -o "$out/ostale.o" && \
  printf '%s\n' 'int bump2(int x) { return x + 1; }' >> "$out/stale.c" && rm -f "$out/time.jsonl" && \
  ! "$cc" "$out/oa.o" "$out/ostale.o" -o "$out/tls" --time-report="$out/time.jsonl" 2>"$out/tls.err" && \
  has -F "recompiles to other assembly than its object's" < "$out/tls.err" && \
  python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); assert r["compilations"] == 2, r' "$out/time.jsonl" \
  && pass "time report: a stale replay recorded before its refusal" || fail "time report: stale replay: $(tail -1 "$out/tls.err")"
rm -f "$out/time.jsonl"
# The stage-by-stage timer runs the compiler's stages, the two prunes
# at their places included: its assembly is
# `compileUnit`'s, at each level, with the schedule's counts (at -O1,
# slot promotion's, constant folding's and compare-and-branch's, each
# timed as its own stage, with a.c's counts in its own lean-cc report;
# none at -O0).
opt_timer="$root/.lake/build/bin/opt-timer"
if (cd "$root" && lake build opt-timer > "$out/opt-timer-build.log" 2>&1) && [ -x "$opt_timer" ]; then
  for lvl in -O0 -O1; do
    rm -f "$out/ta.jsonl"
    "$opt_timer" --runs=2 $lvl "$fx/a.c" > "$out/opt-timer.jsonl" 2>"$out/opt-timer.err" && \
    "$cc" $lvl -S "$fx/a.c" -o "$out/ot.s" --time-report="$out/ta.jsonl" && \
    python3 -I -c 'import json,sys
rs = [json.loads(l) for l in open(sys.argv[1])]
own = [{k: o[k] for k in ("pass", "changed", "noChange", "fallback")} for o in json.loads(open(sys.argv[3]).readline())["outcomes"]]
mid = ["pass:promote", "pass:fold", "pass:cmpbr"] if sys.argv[2] != "O0" else []
want = ["lower","checkLowered","linearise","prune:linearised","ssa"] + mid + ["prune:middle","checkLinearised","select","prepare","place","emit"]
assert own == ([{"pass": "promote", "changed": 1, "noChange": 1, "fallback": 0}, {"pass": "fold", "changed": 1, "noChange": 1, "fallback": 0}, {"pass": "cmpbr", "changed": 2, "noChange": 0, "fallback": 0}] if mid else []), own
assert len(rs)==2 and all(r["agrees"] is True and r["outcomes"]==own and r["level"]==sys.argv[2] and [s["stage"] for s in r["stages"]]==want and all(type(t["ns"]) is int and t["ns"] >= 0 for t in r["stages"]) for r in rs), rs' \
      "$out/opt-timer.jsonl" "${lvl#-}" "$out/ta.jsonl" && pass "opt-timer $lvl: the compiler's stages, timed, with lean-cc's counts" || fail "opt-timer $lvl: $(head -c 300 "$out/opt-timer.err")"
  done
  # It resolves lean-cc's options as lean-cc does (the host's PIE default,
  # the code-model flags, the unit's tag): its assembly is `lean-cc -S`'s
  # before the unit note, for a source whose code depends on `__PIE__`.
  printf '#ifdef __PIE__\nint datum = 2;\n#else\nint datum = 1;\n#endif\nint get(void) { return datum; }\n' > "$out/opt-pie.c"
  for f in "" -fno-pie -fPIE -fPIC "-O0 -fPIE"; do
    "$opt_timer" --asm="$out/opt-pie-t.s" -O1 $f "$out/opt-pie.c" > /dev/null 2>"$out/opt-timer.err" && \
      "$cc" -O1 $f -S "$out/opt-pie.c" -o "$out/opt-pie-d.s" && \
      python3 -I -c 'import sys; d=open(sys.argv[1]).read(); t=open(sys.argv[2]).read(); k=d.rfind("\n\t.section .note.vcc.unit,"); assert t and k > 0 and d[:k] == t' \
        "$out/opt-pie-d.s" "$out/opt-pie-t.s" && \
      pass "opt-timer ${f:-(default)}: lean-cc's assembly" || fail "opt-timer ${f:-(default)}: not lean-cc's assembly $(head -c 300 "$out/opt-timer.err")"
  done
  # The last of repeated levels wins, as lean-cc's (the JSON's level).
  "$opt_timer" -O1 -O0 -fPIE "$fx/b.c" > "$out/opt-timer.jsonl" 2>"$out/opt-timer.err" && \
    python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); assert r["level"] == "O0", r' "$out/opt-timer.jsonl" \
    && pass "opt-timer: the last -O wins" || fail "opt-timer: repeated -O: $(head -c 300 "$out/opt-timer.err")"
  # It refuses every option it does not take (another mode, a dependency
  # file, a host side pass, an output, a timer option after a compiler
  # word), what lean-cc -S refuses before compiling (an unhonoured
  # setting) and after (a hidden library name), two inputs, its input or
  # its standard output as --asm (by path or by a hard link), and a full
  # device for either output: each with exit 1 and the diagnostic named.
  # The words are passed one by one (`"$@"`), so that no path is split.
  cp "$fx/b.c" "$out/opt-src.c"; rm -f "$out/opt-hl.s"; ln "$out/opt-src.c" "$out/opt-hl.s"
  printf '%s\n' "int fwrite_unlocked(void) { return 0; }" > "$out/opt-ul.c"
  timer_refuses() { local why=$1; shift
    "$opt_timer" "$@" > /dev/null 2>"$out/opt-timer.err"; local r=$?
    [ $r -eq 1 ] && has -F -- "$why" < "$out/opt-timer.err" && pass "opt-timer refuses: $*" \
      || fail "opt-timer: $* (exit $r): $(head -c 300 "$out/opt-timer.err")"; }
  timer_refuses "not an option opt-timer takes" -fno-plt "$fx/b.c"
  timer_refuses "not an option opt-timer takes" -E "$fx/b.c"
  timer_refuses "not an option opt-timer takes" -fsyntax-only "$fx/b.c"
  timer_refuses "not an option opt-timer takes" -MD -MF "$out/opt.d" "$fx/b.c"
  timer_refuses "not an option opt-timer takes" -H "$fx/b.c"
  timer_refuses "not an option opt-timer takes" "-fvcc-frozen-record=$out/x.json" "$fx/b.c"
  timer_refuses "not an option opt-timer takes" -o "$out/opt-o.s" "$fx/b.c"
  timer_refuses "--runs=2: not an option opt-timer takes" -O1 --runs=2 "$fx/b.c"
  timer_refuses "a.c: not an option opt-timer takes" "$fx/a.c" "$fx/b.c"
  timer_refuses "the verified backend that compiles" -fvisibility=protected "$fx/b.c"
  timer_refuses "fwrite_unlocked would be hidden" -fvisibility=hidden "$out/opt-ul.c"
  timer_refuses "is the same file" "--asm=$out/opt-src.c" "$out/opt-src.c"
  timer_refuses "is the same file" "--asm=$out/opt-hl.s" "$out/opt-src.c"
  timer_refuses "standard output, where the timings go, is the same file" --asm=/dev/stdout "$fx/b.c"
  # In lean-cc's order: with the PIE probe needed, the frontend's option
  # mapping before the backend's refusal; with an explicit code model, a
  # missing input before the frontend's.
  timer_refuses "__STDC_NO_THREADS__" -fvisibility=protected -D__STDC_NO_THREADS__=1 "$fx/b.c"
  timer_refuses "No such file or directory" -fno-pie -D__STDC_NO_THREADS__=1 "$out/opt-missing.c"
  # The streams as the timer resolves them: standard input and standard
  # error naming the input or the file.
  : > "$out/opt-io.txt"
  "$opt_timer" --asm=/dev/stdin "$fx/b.c" < "$out/opt-io.txt" > "$out/opt-io.txt" 2>"$out/opt-timer.err"; r=$?
  [ $r -eq 1 ] && has -F "is the same file" < "$out/opt-timer.err" \
    && pass "opt-timer refuses --asm=/dev/stdin naming its standard output's file" || fail "opt-timer: --asm=/dev/stdin (exit $r)"
  cp "$fx/b.c" "$out/opt-src2.c"; rm -f "$out/opt-al.c"; ln "$out/opt-src2.c" "$out/opt-al.c"
  "$opt_timer" --asm=/dev/stderr "$out/opt-src2.c" > /dev/null 2>>"$out/opt-al.c"; r=$?
  [ $r -eq 1 ] && cmp -s "$fx/b.c" <(head -c "$(wc -c < "$fx/b.c")" "$out/opt-src2.c") \
    && has -F "is the same file" < "$out/opt-al.c" \
    && pass "opt-timer refuses --asm=/dev/stderr linked to its input" || fail "opt-timer: --asm=/dev/stderr (exit $r)"
  : > "$out/opt-so.txt"
  "$opt_timer" "--asm=$out/opt-so.txt" "$fx/b.c" > "$out/opt-so.txt" 2>"$out/opt-timer.err"; r=$?
  [ $r -eq 1 ] && has -F "standard output, where the timings go" < "$out/opt-timer.err" \
    && pass "opt-timer refuses --asm naming the file standard output goes to" || fail "opt-timer: --asm = stdout's file (exit $r)"
  timer_refuses "no space left on device" --asm=/dev/full "$fx/b.c"
  "$opt_timer" "$fx/b.c" > /dev/full 2>"$out/opt-timer.err"; r=$?
  [ $r -eq 1 ] && [ -s "$out/opt-timer.err" ] && pass "opt-timer: standard output on a full device is an error" \
    || fail "opt-timer: stdout on /dev/full (exit $r)"
  cmp -s "$fx/b.c" "$out/opt-src.c" && pass "opt-timer leaves its input" || fail "opt-timer overwrote its input"
  "$opt_timer" -Ox "$fx/b.c" > /dev/null 2>"$out/opt-timer.err"; r=$?
  [ $r -eq 1 ] && [ -s "$out/opt-timer.err" ] && pass "opt-timer refuses an option lean-cc refuses" || fail "opt-timer: unknown level (exit $r)"
else
  fail "lake build opt-timer failed: $(tail -3 "$out/opt-timer-build.log")"
fi

# --- Driver behaviour.
"$cc" --version | has "^lean-cc " && pass "driver: --version" || fail "driver: --version"
[ "$("$cc" -dumpmachine)" == "x86_64-pc-linux-gnu" ] && pass "driver: -dumpmachine" || fail "driver: -dumpmachine"
[ -n "$("$cc" -dumpversion)" ] && pass "driver: -dumpversion" || fail "driver: -dumpversion"
[ "$("$cc" -print-prog-name=ld)" == "$(gcc -print-prog-name=ld)" ] && pass "driver: -print-prog-name" || fail "driver: -print-prog-name"
printf -- "%s\n'%s'\n-o %s\n" "$fx/a.c" "$fx/b.c" "$out/rsp-link" > "$out/args.rsp"
"$cc" @"$out/args.rsp" 2>/dev/null && check_run "driver: response file" "$out/rsp-link" || fail "driver: response file"
"$cc" -c "$fx/a.c" -o "$out/x.o" 2>"$out/err.txt" && [ -s "$out/x.o" ] && [ ! -s "$out/err.txt" ] \
  && pass "driver: C input in the slice compiles to an object, silently" || fail "driver: -c of C: $(head -3 "$out/err.txt")"
if "$cc" -ffast-math "$fx/a.c" -S -o "$out/y.s" 2>/dev/null; then fail "driver: -ffast-math must be rejected"
else pass "driver: semantics-changing flag rejected"; fi
"$cc" -E -DFOO=3 -x c - <<<"int y = FOO;" | has "int y = 3;" && pass "driver: -E reads standard input" || fail "driver: -E from stdin"
"$cc" -c - <<<"" >/dev/null 2>&1 && fail "driver: -c - without -x must fail" || pass "driver: -c - without -x rejected"
printf '#include "h.h"\nint x = FOO;\n' > "$out/p.c"; printf '#define FOO 41\n' > "$out/h.h"
"$cc" -E -I"$out" "$out/p.c" | has "int x = 41;" && pass "driver: -E via the external preprocessor" || fail "driver: -E"
# -MM lists system headers too (read as -M: the host's implicit
# <stdc-predef.h> after p.c), a deliberate departure from GCC.
"$cc" -MM -I"$out" "$out/p.c" | tr -d '\\\n' | has -E "^p\.o: *[^ ]*p\.c +([^ ]* +)*[^ ]*/stdc-predef\.h +([^ ]* +)*[^ ]*h\.h *$" && pass "driver: -MM emits a make rule, system headers listed" || fail "driver: -MM"
"$cc" -MM -MF"$out/dep.d" -I"$out" "$out/p.c" && grep -q "h.h" "$out/dep.d" && pass "driver: joined -MF" || fail "driver: joined -MF"
# Mode precedence: -E wins over -c whatever the order.
"$cc" -E -c -I"$out" "$out/p.c" | has "int x = 41;" && pass "driver: -E takes precedence over -c" || fail "driver: mode precedence"
# Flags that change predefined macros reach the host preprocessor.
printf '#ifdef __OPTIMIZE__\nopt\n#endif\n#ifdef __PIE__\npie\n#endif\n' > "$out/m.c"
"$cc" -E -O2 "$out/m.c" | has -x opt && pass "driver: -O2 defines __OPTIMIZE__" || fail "driver: -O2 macro"
if "$cc" -E -fpie "$out/m.c" > "$out/pie.i" && grep -qx pie "$out/pie.i" \
   && "$cc" -E -fno-pie "$out/m.c" > "$out/nopie.i" && ! grep -qx pie "$out/nopie.i"; then
  pass "driver: -fpie/-fno-pie reach the preprocessor"
else fail "driver: -fpie/-fno-pie"; fi
printf '#warning w\n' > "$out/w.c"
"$cc" -E -Werror "$out/w.c" >/dev/null 2>&1 && fail "driver: -Werror dropped" || pass "driver: -Werror reaches the preprocessor"
# Other source languages are rejected, never compiled by the host.
printf 'int main(){}\n' > "$out/x.cc"
"$cc" "$out/x.cc" -o "$out/xcc" 2>/dev/null && fail "driver: C++ source must be rejected" || pass "driver: foreign source rejected"
# A link whose only inputs are libraries.
gcc -c "$fx/a.c" -o "$out/la.o" && gcc -c "$fx/b.c" -o "$out/lb.o" && ar rcs "$out/libfx.a" "$out/la.o" "$out/lb.o"
"$cc" -L"$out" -lfx -o "$out/libonly" && check_run "driver: link with only -l inputs" "$out/libonly" || fail "driver: -l-only link"
# Response files: long acyclic chains work, cycles are rejected.
for i in $(seq 1 40); do echo "@$out/r$((i+1)).rsp" > "$out/r$i.rsp"; done; echo "--version" > "$out/r41.rsp"
"$cc" @"$out/r1.rsp" | has "^lean-cc " && pass "driver: 40 nested response files" || fail "driver: nested response files"
echo "@$out/c2.rsp" > "$out/c1.rsp"; echo "@$out/c1.rsp" > "$out/c2.rsp"
if timeout 20 "$cc" @"$out/c1.rsp" >/dev/null 2>"$out/cyc.err"; then fail "driver: response-file cycle must fail"
elif grep -q "includes itself" "$out/cyc.err"; then pass "driver: response-file cycle rejected"
else fail "driver: response-file cycle: wrong diagnostic"; fi
# -S on assembly with preprocessing preprocesses it.
printf '#define N 7\n\t.long N\n' > "$out/k.S"
(cd "$out" && "$cc" -S k.S -o ignored.s > k.out) && grep -q "\.long 7" "$out/k.out" && [ ! -e "$out/ignored.s" ] \
  && pass "driver: -S preprocesses .S to stdout, as GCC does" || fail "driver: -S on .S"
# -MD in link mode names the dependency file after the output.
printf '#include "h.h"\n\t.text\n' > "$out/dl.S"
(cd "$out" && "$cc" -MD -I. dl.S two-unit/gcc-a.o two-unit/gcc-b.o -o 'dl main') \
  && grep -q '^dl\\ main: .*dl.S' "$out/dl main.d" && grep -q "h.h" "$out/dl main.d" \
  && pass "driver: -MD in link mode (file and quoted target from -o)" || fail "driver: -MD in link mode"
cp "$out/dl.S" "$out/dm.S"
(cd "$out" && rm -f a-*.d && "$cc" -MD -I. dl.S dm.S two-unit/gcc-a.o two-unit/gcc-b.o) \
  && grep -q '^dl.o:' "$out/a-dl.d" && grep -q '^dm.o:' "$out/a-dm.d" \
  && pass "driver: -MD in link mode without -o (a-STEM.d)" || fail "driver: -MD without -o"
(cd "$out" && "$cc" -MD -MF custom.d -I. dl.S two-unit/gcc-a.o two-unit/gcc-b.o -o dlapp) \
  && grep -q '^dlapp:' "$out/custom.d" && pass "driver: -MD -MF in link mode targets the output" || fail "driver: -MD -MF"
# The output may not be an input (it would overwrite the source).
cp "$out/k.S" "$out/alias.S"
"$cc" "$out/alias.S" -o "$out/alias.S" 2>/dev/null && fail "driver: output aliasing an input must fail" \
  || { grep -q "define N" "$out/alias.S" && pass "driver: output aliasing an input rejected, source intact" || fail "driver: alias source destroyed"; }
# Queries stop the driver: nothing is compiled.
"$cc" --version "$fx/a.c" | has "^lean-cc " && pass "driver: --version with inputs only answers" || fail "driver: --version with inputs"
# -E ignores inputs that produce no preprocessor output.
"$cc" -E -I"$out" "$out/p.c" "$out/two-unit/gcc-a.o" -o "$out/p.i" 2>/dev/null && grep -q "int x = 41;" "$out/p.i" \
  && pass "driver: -E -o with an object input" || fail "driver: -E with object"
# -S -o - writes to standard output.
"$cc" -S "$fx/b.c" -o - | has "^bump:" && [ ! -e ./- ] && pass "driver: -S -o - to stdout" || fail "driver: -S -o -"

# --- The driver against the host gcc, flag family by flag family
#     (tests/driver/flags.sh), the assembler and linker tables against the
#     host tools (tests/driver/tooltables.sh), the configure-time compiler detection of
#     Autoconf, CMake and Meson (tests/driver/probes.sh), and the AST records of
#     -fvcc-ast-record= with their check (tests/driver/ast-record.sh, docs/LVCC-COMPILE.md),
#     and the frozen-AST compile, --compile-frozen (tests/driver/frozen-ast.sh, with
#     the fixture tool vcc-frozen-fixture), and the AST-only image check of
#     frozen units (tests/driver/image-ast.sh, with the same tool), and the
#     freshness of tests/lean/FrozenKernelTests.lean's include_c fixture
#     (tests/driver/frozen-kernel.sh, with the same tool).
fixture_tool="$root/.lake/build/bin/vcc-frozen-fixture"
fixture_built=
for ts in "$root/tests/driver/flags.sh" "$root/tests/driver/tooltables.sh" "$root/tests/driver/probes.sh" \
    "$root/tests/driver/ast-record.sh" "$root/tests/driver/frozen-ast.sh" "$root/tests/driver/image-ast.sh" \
    "$root/tests/driver/frozen-kernel.sh"; do
  t=${ts##*/}; t=${t%.sh}
  if [ "$t" = frozen-ast ] || [ "$t" = image-ast ] || [ "$t" = frozen-kernel ]; then
    # Not a default target (lakefile.toml): built here once, for these tests
    # (scripts/intake-lean-h.py, in the intake area, builds it too when the
    # host's headers match its fixture's).
    if [ -z "$fixture_built" ]; then
      if (cd "$root" && lake build vcc-frozen-fixture > "$out/driver-frozen-fixture-build.log" 2>&1) && [ -x "$fixture_tool" ]; then
        fixture_built=yes; else fixture_built=no; fi
    fi
    if [ "$fixture_built" != yes ]; then
      fail "tests/driver/$t.sh: lake build vcc-frozen-fixture failed: $(tail -3 "$out/driver-frozen-fixture-build.log")"; continue; fi
    "$ts" "$cc" "$fixture_tool" "$out/driver-$t" > "$out/driver-$t.log" 2>&1; trc=$?
  else
    "$ts" "$cc" "$out/driver-$t" > "$out/driver-$t.log" 2>&1; trc=$?
  fi
  sub_harness "tests/driver/$t.sh" "$t" "$out/driver-$t.log" "$trc" "driver-$t"
done
fi # driver

if area build-systems; then
# --- Real builds with CC=lean-cc (milestone 5; tests/build-systems/run.sh):
#     the Autoconf, CMake and Meson toy projects, configured, built and
#     tested, and the pinned real projects when their cache is present
#     (BUILD_SYSTEMS_REQUIRE, set by the nightly long job, makes a part
#     that cannot run a failure). The harness pins CMake's generator, so
#     it runs here with CMAKE_GENERATOR=Ninja, which must not change it
#     (PR 50's first review). Then its self-tests (selftest.sh).
for ts in "$root/tests/build-systems/run.sh" "$root/tests/build-systems/selftest.sh"; do
  t=${ts##*/}; t=${t%.sh}
  CMAKE_GENERATOR=Ninja "$ts" "$cc" "$out/build-systems-$t" > "$out/build-systems-$t.log" 2>&1; trc=$?
  sub_harness "tests/build-systems/$t.sh" "build-systems-$t" "$out/build-systems-$t.log" "$trc" "build-systems-$t" notes
done
fi # build-systems

if area pipefail; then
# --- #58: under pipefail, `PRODUCER | grep -q` fails with the producer's
#     SIGPIPE (exit 141) when grep stops at a match while the producer
#     still writes. The slice1 check of reject/fpclassify.c failed so under
#     load. In the setup that reproduced it, its [slice.type] lines came
#     to 4108 bytes (they hold absolute paths, so the size differs between
#     checkouts), over the 4096-byte output buffer of the grep feeding
#     grep -q, so that grep wrote twice. `has` reads all of its input. A
#     producer that writes after the match passes through `has`, and fails
#     through grep -q (so this test can fail); `has` keeps grep's status
#     (1 for no match, #68); and no tracked script pipes into a quiet grep
#     (scripts/pipefail-lint.sh, every *.sh whether or not it sets
#     pipefail, as a sourced helper inherits it), but where a site gives
#     its own reason (`# pipefail-ok: REASON`).
late_writer() { echo match; sleep 0.3; head -c 200000 /dev/zero | tr '\0' x; echo; }
if late_writer | has match; then pass "#58: has reads a producer that writes after the match"
else fail "#58: has fails on a producer that writes after the match (exit ${PIPESTATUS[0]})"; fi
late_writer | has nomatch; r=$?
[ "$r" -eq 1 ] && pass "#68: has returns 1, as grep does, for no match (with all of its input read)" \
  || fail "#68: has returns $r, not 1, for no match"
has match <<<"other"; r=$?
[ "$r" -eq 1 ] && pass "#68: has returns 1 for no match in a short input" || fail "#68: has returns $r, not 1, for a short input without a match"
# The control: the producer fails (141 from SIGPIPE, or a write error
# where the launcher ignores SIGPIPE), grep -q itself succeeds.
late_writer | grep -q match  # pipefail-ok: the idiom has replaces, run to see it fail
st=("${PIPESTATUS[@]}")
[ "${st[0]}" -ne 0 ] && [ "${st[1]}" -eq 0 ] \
  && pass "#58: the plain pipe into grep -q fails with its producer (exit ${st[0]}), so the test above can fail" \
  || fail "#58: the plain pipe into grep -q exits ${st[*]}: the has test cannot fail"
lint=$("$root/scripts/pipefail-lint.sh" --repo "$root" 2>&1); r=$?
case $r in
  0) pass "#58: no tracked script pipes into a quiet grep (scripts/pipefail-lint.sh)" ;;
  1) fail "#58: pipes into a quiet grep (use has, or give the site its reason): $(head -3 <<<"$lint")" ;;
  *) fail "#68: the pipefail lint could not scan the scripts (exit $r): $(head -3 <<<"$lint")" ;;
esac
#     The lint's own fixtures: every spelling is reported, at the line its
#     pipeline starts on; what it does not follow is reported as
#     unsupported; nothing else is; and a scan that cannot be done (no
#     files, a file it cannot read, no git checkout, a git checkout with no
#     *.sh, a file it cannot scan to its end) fails. Names reach it as they
#     are: one that looks like an awk assignment, one git would quote, and
#     a --repo DIR that CDPATH would send elsewhere (#84).
pl="$root/tests/pipefail-lint"
got=$("$root/scripts/pipefail-lint.sh" "$pl/reported.txt" | cut -d: -f2 | tr '\n' ' ')
want=$(sed -n 's/^# expect: //p' "$pl/reported.txt")
[ "$got" = "$want " ] && pass "#68, #84: the lint reports every spelling of a quiet grep after a pipe, in a compound command reading one, and past comments, blank lines and escaped newlines; and an exemption without a reason or on another pipeline" \
  || fail "#68, #84: the lint reports lines '$got', not '$want'"
"$root/scripts/pipefail-lint.sh" "$pl/reported.txt" > "$out/pl.out"; r=$?
[ "$r" -eq 1 ] && pass "#68: the lint exits 1 on findings" || fail "#68: the lint exits $r on findings"
got=$(grep -F ': unsupported (' "$out/pl.out" | cut -d: -f2 | tr '\n' ' ')
[ "$got" = "37 38 39 40 58 59 60 70 " ] && pass "#84, #104: a wrapper, a command named by an expansion, sh -c and env with options, path-qualified or not, and env -S are reported as unsupported" \
  || fail "#84, #104: the lint reports unsupported at lines '$got', not '37 38 39 40 58 59 60 70 '"
"$root/scripts/pipefail-lint.sh" "$pl/clean.txt" > "$out/pl.out" 2>&1 \
  && [ ! -s "$out/pl.out" ] && pass "#68, #84: has, other greps, ||, process substitution, here-strings and here-documents, comments, quoted text, case patterns, arithmetic, greps reading a file in a loop and reasoned exemptions are not reported" \
  || fail "#68, #84: the lint reports clean sites: $(head -3 "$out/pl.out")"
if plt=$(mktemp -d); then
  mkdir -p "$plt/nogit" "$plt/empty" "$plt/repo" "$plt/cd/r" "$plt/work/r"
  printf '%s\n' "echo 'unterminated | grep -q x" > "$plt/open.sh"
  git -C "$plt/empty" init -q
  lint_cannot() {
    "$root/scripts/pipefail-lint.sh" "$@" < /dev/null > /dev/null 2>&1; local r=$?
    [ "$r" -eq 2 ] && pass "#68, #84: the lint fails (2) when it cannot scan: '${*:-no files}'" \
      || fail "#68, #84: the lint exits $r, not 2, for '${*:-no files}'"
  }
  lint_cannot
  lint_cannot "$plt/nogit/missing.sh"
  lint_cannot --repo "$plt/nogit"
  lint_cannot --repo "$plt/empty"
  lint_cannot "$plt/open.sh"
  # #104: no synthetic last line closes a here-document.
  printf "cat <<''\n" > "$plt/openhd.sh"
  lint_cannot "$plt/openhd.sh"
  printf 'producer | grep -q pat\n' > "$plt/nogit/mode=other.sh"
  got=$(cd "$plt/nogit" && "$root/scripts/pipefail-lint.sh" mode=other.sh); r=$?
  [ "$r" -eq 1 ] && [ "$got" = "mode=other.sh:1: producer | grep -q pat" ] \
    && pass "#84: the lint scans a file named like an awk assignment (mode=other.sh)" \
    || fail "#84: the lint exits $r on mode=other.sh, printing '$got'"
  printf 'producer | grep -q pat\n' > "$plt/repo/h$(printf '\303\251')lper x.sh"
  git -C "$plt/repo" init -q && git -C "$plt/repo" add -A
  got=$("$root/scripts/pipefail-lint.sh" --repo "$plt/repo" 2>&1); r=$?
  [ "$r" -eq 1 ] && [ "$got" = "h$(printf '\303\251')lper x.sh:1: producer | grep -q pat" ] \
    && pass "#84: --repo scans a tracked script whose name git would quote" \
    || fail "#84: --repo exits $r on a tracked non-ASCII name, printing '$got'"
  cp "$plt/repo/"*.sh "$plt/cd/r/"; printf 'true\n' > "$plt/work/r/clean.sh"
  git -C "$plt/cd/r" init -q && git -C "$plt/cd/r" add -A
  git -C "$plt/work/r" init -q && git -C "$plt/work/r" add -A
  got=$(cd "$plt/work" && CDPATH="$plt/cd" "$root/scripts/pipefail-lint.sh" --repo r 2>&1); r=$?
  [ "$r" -eq 0 ] && [ -z "$got" ] && pass "#84: --repo DIR scans DIR, not a namesake on CDPATH" \
    || fail "#84: --repo r under CDPATH exits $r, printing '$got'"
  # #104: --repo - is the directory ./-, not $OLDPWD (cd's -).
  mkdir -p "$plt/work/-"; printf 'true\n' > "$plt/work/-/clean.sh"
  git -C "$plt/work/-" init -q && git -C "$plt/work/-" add -A
  got=$(cd "$plt/cd/r" && cd "$plt/work" && "$root/scripts/pipefail-lint.sh" --repo - 2>&1); r=$?
  [ "$r" -eq 0 ] && [ -z "$got" ] && pass "#104: --repo - scans ./-, not \$OLDPWD" \
    || fail "#104: --repo - exits $r, printing '$got'"
  # The subset (#206, the coordinator's scope ruling): a construct outside
  # the allowlist, which the repository's scripts do not use, is refused
  # (exit 2) with a request to rewrite it.
  # outside_cannot FILE CONSTRUCT: the first diagnostic names CONSTRUCT
  # (Codex round 45 on PR #206).
  outside_cannot() {
    local f=$1 want="pipefail-lint: $1:1: cannot scan: $2 is outside the subset the lint follows; rewrite it" msg r
    msg=$(cd "$plt" && "$root/scripts/pipefail-lint.sh" "$f" < /dev/null 2>&1 > /dev/null); r=$?
    [ "$r" -eq 2 ] && [ "${msg%%$'\n'*}" = "$want" ] && pass "#104: the lint refuses $f as outside the subset ($2)" \
      || fail "#104: the lint exits $r on $f, not 2 with '$want': $msg"
  }
  printf 'select x in a; do :; done\n' > "$plt/select.sh"
  printf 'coproc cat\n' > "$plt/coproc.sh"
  printf 'function f { :; }\n' > "$plt/fnkw.sh"
  printf 'producer |& grep -q pat\n' > "$plt/pipeamp.sh"
  printf 'case x in x) : ;& y) : ;; esac\n' > "$plt/fallthru.sh"
  printf 'case x in x) : ;;& y) : ;; esac\n' > "$plt/testnext.sh"
  printf 'cat <<-END\n\tEND\n' > "$plt/tabhd.sh"
  printf 'echo ok > >(cat)\n' > "$plt/outsub.sh"
  printf 'grep -q pat 4<input\n' > "$plt/fd4.sh"
  printf 'grep -q pat 3>output\n' > "$plt/fd3out.sh"
  printf 'time -p true\n' > "$plt/time.sh"
  outside_cannot select.sh select; outside_cannot coproc.sh 'the coproc keyword'
  outside_cannot fnkw.sh 'the function keyword'; outside_cannot pipeamp.sh '|&'
  outside_cannot fallthru.sh ';&'; outside_cannot testnext.sh ';;&'
  outside_cannot tabhd.sh 'a <<- here-document'; outside_cannot outsub.sh '>(...)'
  outside_cannot fd4.sh 'a 4< redirection'; outside_cannot fd3out.sh 'a 3> redirection'
  outside_cannot time.sh time
  printf 'cat <<A "$(cat <<B\nb\nB\n)"\na\nA\n' > "$plt/nesthd.sh"
  outside_cannot nesthd.sh 'a here-document in a substitution while an outer one is pending'
  printf '{ cat <<A; } | cat < <(cat <<B\nb\nB\n)\na\nA\n' > "$plt/nesthd2.sh"
  outside_cannot nesthd2.sh 'a here-document in a substitution while an outer one is pending'
  printf 'case x in x) : ;; esac|& tee log\n' > "$plt/esacamp.sh"
  outside_cannot esacamp.sh '|&'
  rm -rf "$plt"
else
  fail "#84: mktemp -d failed for the lint's scan tests"
fi
fi # pipefail

if area scripts; then
# --- The specification (VerifiedCCSpec) imports nothing from the compiler,
#     directly or transitively, and the check fails on planted bad imports
#     (scripts/spec-imports.sh, with its self-test).
(cd "$root" && scripts/spec-imports.sh) > "$out/spec-imports.log" 2>&1; r=$?
if [ "$r" -eq 0 ]; then pass "spec-imports: VerifiedCCSpec imports nothing from the compiler, and the check fails on planted imports"
else fail "spec-imports: exit $r: $(grep -m3 -E 'FAIL|spec-imports:' "$out/spec-imports.log")"; fi
# --- The proof tools (VerifiedCCLogic) import only the specification, and
#     nothing trusted imports them; the checks fail on planted imports
#     (scripts/logic-imports.sh, with its self-test).
(cd "$root" && scripts/logic-imports.sh) > "$out/logic-imports.log" 2>&1; r=$?
if [ "$r" -eq 0 ]; then pass "logic-imports: VerifiedCCLogic imports only the specification, nothing trusted imports it, and the checks fail on planted imports"
else fail "logic-imports: exit $r: $(grep -m3 -E 'FAIL|logic-imports:' "$out/logic-imports.log")"; fi
# --- statement-deps.sh keeps its self-test's probe module in its own
#     scratch directory (#1186). A copy of the script, its lister, its
#     theorem lists and its golden files (the checkout, $sd/co) runs from
#     that copy, in a scratch tree (absolute,
#     under $TMPDIR, or /var/tmp when it is unset or empty), under a
#     deadline, with the main build stubbed: a fake `lake` logs each
#     command's arguments, `build` succeeds, and `env` puts /fake-lake ahead
#     of LEAN_PATH and runs its command; a fake `mktemp` logs the directory
#     the real one made. A fake `lean` records each command's LEAN_PATH, the
#     resolved first LEAN_PATH entry, a listing's resolved output directory
#     and output files, a probe listing's resolved .olean and any other probe
#     file beside it, and its arguments (NUL-separated). For a
#     compile it requires the source, notes an `-o` file already there, and
#     creates it, except that the second compile fails and creates nothing;
#     for a probe listing it notes a missing .olean in the first LEAN_PATH
#     entry. It writes no listing, so the run ends with exit 1.
#     sd_calls checks the logs: Lake ran one `build` (not of the probe) and
#     then only `env lean --run scripts/StatementDeps.lean` and `env sh -c`;
#     lean ran the main listing (into the run's directory, the one mktemp
#     made under the given TMPDIR, also when resolved, loading only the
#     theorem lists' modules) and --selftest first, then only probe
#     commands, each with that directory's `probe` subdirectory (also when
#     resolved) first on LEAN_PATH, ahead of Lake's entry and the inherited
#     path; each compile is `-R DIR -o DIR/StatementDepsProbe.olean
#     DIR/StatementDepsProbe.lean` and is followed by exactly one listing,
#     except the failed one, which is followed by none (in the normal run;
#     the TERM run stops at its first probe command); a listing's output
#     directory and files (also resolved) and elision paths are under the
#     run's directory, the probe files it finds resolve into the probe
#     directory, and it
#     names at least one declaration; the last listing is the self-test's
#     last case (P, which names probeNone). Every entry of the copied
#     checkout keeps its inode, size and mtime, and files planted at the old
#     probe path and at the build outputs of either module stem listed in
#     `planted`, in .lake/build and at the checkout root, keep their inode
#     and bytes. The TMPDIR given (relative in the normal case)
#     keeps its inode and its sentinel's contents, and is otherwise empty,
#     after a normal end and after a TERM (exit 143). A TMPDIR with a ':',
#     which LEAN_PATH would split, is refused before any Lake or Lean
#     command, with the checkout unchanged.
sd_case() {  # TMPDIR: run the copy; its exit status in sdr (255: the logs could not be reset), its output in $sd/log/out
  sdr=255
  rm -rf -- "$sd/log" && mkdir -p -- "$sd/log/calls" && echo 0 > "$sd/log/count" && echo 0 > "$sd/log/ccount" \
    && : > "$sd/log/lake.log" && : > "$sd/log/mktemp.log" && echo 2 > "$sd/log/failat" || return 0
  (cd "$sd/co" && env -u mt_list -u mt_stmt LC_ALL=C TMPDIR="$1" LEAN_PATH=/lake-path PATH="$sd/bin:$PATH" \
    timeout -k 10 120 bash scripts/statement-deps.sh) > "$sd/log/out" 2>&1; sdr=$?
}
sd_tree() { (cd "$sd/co" && find . -printf '%p %y %i %s %T@\n' | LC_ALL=C sort); }
# sd_tmpclean DIR INODE: DIR is still the directory with that inode, its
# sentinel's contents unchanged, and nothing else in it.
sd_tmpclean() { local i l; [ -d "$1" ] && [ ! -L "$1" ] && i=$(stat -c %i -- "$1") && [ "$i" = "$2" ] \
  && cmp -s "$1/.keep" "$sd/ref/keep" && l=$(find "$1" -mindepth 1 -maxdepth 1 ! -name .keep -printf x) && [ -z "$l" ]; }
# sd_calls TMPDIR [partial]: check the logs (above); print "COMPILES
# LISTINGS". With `partial` (the TERM case) the end-of-run checks are
# skipped: the last compile may be unlisted, and case P need not be reached.
sd_calls() {
  python3 -I -c '
import os, sys
t, log, co, partial = sys.argv[1], sys.argv[2], sys.argv[3], len(sys.argv) > 4
n = lambda p: os.path.normpath(os.path.join(co, p))
err = []
lake = open(os.path.join(log, "lake.log"), encoding="utf-8", errors="surrogateescape").read().splitlines()
if not lake or not lake[0].startswith("build ") or "StatementDepsProbe" in lake[0]: err.append("the first Lake command was %r" % lake[:1])
for l in lake[1:]:
    if not (l.startswith("env lean --run scripts/StatementDeps.lean ") or l.startswith("env sh -c ")): err.append("Lake ran %r" % l)
mk = open(os.path.join(log, "mktemp.log"), encoding="utf-8", errors="surrogateescape").read().splitlines()
if len(mk) != 1: sys.exit("mktemp made %r" % mk)
S = n(mk[0]); D = S + "/probe"
if os.path.dirname(S) != os.path.normpath(t): err.append("the run directory %r is not directly under TMPDIR" % S)
failat = int(open(os.path.join(log, "failat")).read())
mods = set()
for lst_file in ("main-theorems.txt", "main-statements.txt"):
    for l in open(os.path.join(co, "scripts", lst_file), encoding="utf-8"):
        w = l.split()
        if w and not w[0].startswith("#"): mods.add(w[0])
def under(p):
    q = n(p)
    return os.path.isabs(p) and q != S and os.path.commonpath([q, S]) == S
comp = lst = 0; prev = None; mains = []; last = []
cdir = os.path.join(log, "calls")
def side(f, ext):
    p = os.path.join(cdir, f + ext)
    return [x.decode("utf-8", "surrogateescape") for x in open(p, "rb").read().split(b"\0")[:-1]] if os.path.exists(p) else []
for f in sorted(x for x in os.listdir(cdir) if "." not in x):
    r = [x.decode("utf-8", "surrogateescape") for x in open(os.path.join(cdir, f), "rb").read().split(b"\0")[:-1]]
    lp, real, out, ol, a = r[0], r[1], r[2], r[3], r[4:]
    run = a[:2] == ["--run", "scripts/StatementDeps.lean"]
    if prev is None and len(mains) < 2 and run and len(a) >= 3 and (a[2:] == ["--selftest"] if mains else len(a) >= 4):
        if lp != "/fake-lake:/lake-path": err.append("a main listing had LEAN_PATH %r" % lp)
        if not mains:
            if n(a[2]) != S + "/now" or out != S + "/now": err.append("the main listing wrote to %r (resolved %r)" % (a[2], out))
            if not a[3] or any(m not in mods for m in a[3].split(",")): err.append("the main listing loaded %r" % a[3])
            if any(not x.startswith(S + "/now/") for x in side(f, ".names")): err.append("the main listing wrote a file outside its directory")
        mains.append(f); continue
    if a[:1] == ["-R"]: kind = "compile"
    elif run and len(a) >= 4 and a[3] == "StatementDepsProbe": kind = "list"
    else: err.append("an unexpected lean command %r" % a); continue
    if len(mains) < 2: err.append("a probe command came before the main listing and --selftest")
    d = lp.split(":")[0]
    if n(d) != D or real != D or lp != d + ":/fake-lake:/lake-path": err.append("a probe command had LEAN_PATH %r (resolved %r)" % (lp, real))
    if kind == "compile":
        if a != ["-R", d, "-o", d + "/StatementDepsProbe.olean", d + "/StatementDepsProbe.lean"]: err.append("a compile was %r" % a)
        if prev == "compile": err.append("a compile was not listed")
        comp += 1
        if comp == failat: kind = "failed"
    else:
        if prev != "compile": err.append("a listing did not follow a compile it could use")
        if a[2].startswith("-") or not under(a[2]) or not under(out): err.append("a listing wrote to %r (resolved %r)" % (a[2], out))
        if ol != D + "/StatementDepsProbe.olean": err.append("a listing loaded %r" % ol)
        if any(not x.startswith(S + "/") for x in side(f, ".names")): err.append("a listing wrote a file outside the run directory")
        if any(not x.startswith(D + "/") for x in side(f, ".aux")): err.append("a listing found a probe file outside the probe directory")
        names = []
        for x in a[4:]:
            if x.startswith("--elide="):
                if not under(x[len("--elide="):]): err.append("a listing read %r" % x)
            elif x and "/" not in x and not x.startswith("-"): names.append(x)
            else: err.append("a listing had the operand %r" % x)
        if not names: err.append("a listing named no declaration")
        last = names; lst += 1
    prev = kind
if len(mains) != 2: err.append("the main listing and --selftest were not both run first")
if not partial:
    if prev == "compile": err.append("the last compile was not listed")
    if "probeNone" not in last: err.append("the self-test did not reach its last case")
    if comp < failat: err.append("the failing compile was not reached")
if err or not comp: sys.exit("; ".join(err[:3]) or "no probe command")
print(comp, lst)' "$1" "$sd/log" "$sd/co" "${@:2}"
}
# sd_fakes: write the fake lake, mktemp and lean (above) into $sd/bin.
sd_fakes() {
  local mk; mk=$(command -v mktemp) || return 1
  { printf '#!/usr/bin/env bash\nL=%s\n' "$(sq "$sd/log")" && cat <<'LAKE'; } > "$sd/bin/lake" &&
printf '%s\n' "$*" >> "$L/lake.log" || exit 99
case "$1" in build) exit 0 ;; env) shift; LEAN_PATH="/fake-lake${LEAN_PATH:+:$LEAN_PATH}"; export LEAN_PATH; exec "$@" ;; esac
exit 1
LAKE
  { printf '#!/usr/bin/env bash\nL=%s\nM=%s\n' "$(sq "$sd/log")" "$(sq "$mk")" && cat <<'MKTEMP'; } > "$sd/bin/mktemp" &&
out=$("$M" "$@") || exit $?
printf '%s\n' "$out" >> "$L/mktemp.log" || exit 99
printf '%s\n' "$out"
MKTEMP
  { printf '#!/usr/bin/env bash\nL=%s\n' "$(sq "$sd/log")" && cat <<'LEAN'; } > "$sd/bin/lean"
c=$(( $(cat "$L/count") + 1 )) && echo "$c" > "$L/count" || exit 99
real=$(realpath -e -- "${LEAN_PATH%%:*}" 2>/dev/null) || real=
out=; ol=
if [ "${1-}" = --run ] && [ -n "${3-}" ]; then out=$(realpath -m -- "$3" 2>/dev/null) || out=; fi
if [ "${4-}" = StatementDepsProbe ]; then ol=$(realpath -e -- "${LEAN_PATH%%:*}/StatementDepsProbe.olean" 2>/dev/null) || ol=; fi
f="$L/calls/$(printf %04d "$c")"
printf '%s\0' "$LEAN_PATH" "$real" "$out" "$ol" "$@" > "$f" || exit 99
if [ "${1-}" = --run ] && [ $# -ge 4 ]; then
  for x in "${@:5}"; do case $x in -*) ;; *) printf '%s\0' "$(realpath -m -- "$3/$x.txt")" >> "$f.names" || exit 99 ;; esac; done
fi
if [ "${4-}" = StatementDepsProbe ]; then
  for x in ilean ir ir.sig olean.private olean.server; do
    if [ -e "${LEAN_PATH%%:*}/StatementDepsProbe.$x" ] || [ -L "${LEAN_PATH%%:*}/StatementDepsProbe.$x" ]; then
      printf '%s\0' "$(realpath -m -- "${LEAN_PATH%%:*}/StatementDepsProbe.$x")" >> "$f.aux" || exit 99
    fi
  done
fi
if [ "${1-}" = -R ] && [ "${3-}" = -o ]; then
  k=$(( $(cat "$L/ccount") + 1 )) && echo "$k" > "$L/ccount" || exit 99
  [ -f "${5-}" ] || exit 1
  if [ -e "$4" ]; then : > "$L/stale"; fi
  [ "$k" != "$(cat "$L/failat")" ] || exit 1
  : > "$4" || exit 1
elif [ "${4-}" = StatementDepsProbe ] && [ ! -f "${LEAN_PATH%%:*}/StatementDepsProbe.olean" ]; then
  : > "$L/nolean"
fi
if [ -e "$L/../lean.term" ] && { [ "${1-}" = -R ] || [ "${4-}" = StatementDepsProbe ]; }; then kill -TERM "$PPID"; fi
exit 0
LEAN
}
sd=; sdp=; sd_ok=0
if IFS= read -r -d '' sdp < <(realpath -ez -- "${TMPDIR:-/var/tmp}") && [ -d "$sdp" ] \
   && sd=$(mktemp -d "$sdp/vcc-sdeps.XXXXXX") && [ -d "$sd" ]; then
  sd_ok=1
  co="$sd/co"
  # Planted: the old probe path, its build outputs, and the top-level module's.
  planted=(VerifiedCC/StatementDepsProbe.lean StatementDepsProbe.lean)
  for st in VerifiedCC/StatementDepsProbe StatementDepsProbe; do
    for ext in olean ilean trace hash olean.hash ilean.hash olean.server olean.private ir ir.sig; do
      planted+=(".lake/build/lib/lean/$st.$ext" "$st.$ext")
    done
    for ext in c c.hash setup.json ir.trace; do planted+=(".lake/build/ir/$st.$ext" "$st.$ext"); done
  done
  mkdir -p "$co/scripts" "$co/VerifiedCC" "$co/.lake/build/lib/lean/VerifiedCC" "$co/.lake/build/ir/VerifiedCC" \
      "$sd/bin" "$sd/ref" "$sd/tmp" "$sd/tmp:x" \
    && cp "$root"/scripts/statement-deps.sh "$root"/scripts/main-theorems.sh "$root"/scripts/list_grammar.py \
      "$root"/scripts/StatementDeps.lean \
      "$root"/scripts/main-theorems.txt "$root"/scripts/main-statements.txt "$co/scripts/" \
    && mkdir -p "$co/tests" && cp -R "$root"/tests/statement-deps "$co/tests/" \
    && sd_fakes && chmod +x "$sd/bin/lake" "$sd/bin/mktemp" "$sd/bin/lean" \
    && printf 'keep\n' > "$sd/ref/keep" && cp "$sd/ref/keep" "$sd/tmp/.keep" && cp "$sd/ref/keep" "$sd/tmp:x/.keep" \
    || { sd_ok=2; fail "#1186: setup of the statement-deps probe tests"; }
  if [ "$sd_ok" = 1 ]; then
    i=0
    for f in "${planted[@]}"; do
      i=$((i+1))
      printf 'planted %s\n' "$f" > "$co/$f" && cp "$co/$f" "$sd/ref/$i" && ln "$co/$f" "$sd/ref/$i.hold" \
        || { sd_ok=2; fail "#1186: setup: the planted $f"; break; }
    done
  fi
else sd=; fail "#1186: no scratch directory for the statement-deps probe tests"; fi
if [ "$sd_ok" = 1 ] && before=$(sd_tree) && [ -n "$before" ] && ti=$(stat -c %i -- "$sd/tmp") && txi=$(stat -c %i -- "$sd/tmp:x"); then
  sd_mine() { local f i=0 a b; for f in "${planted[@]}"; do i=$((i+1))
      a=$(stat -c %d:%i -- "$co/$f") && b=$(stat -c %d:%i -- "$sd/ref/$i.hold") && [ "$a" = "$b" ] \
        && [ -f "$co/$f" ] && [ ! -L "$co/$f" ] && cmp -s "$co/$f" "$sd/ref/$i" || return 1; done; }
  sd_same() { local now; now=$(sd_tree) && [ "$now" = "$before" ]; }
  sd_case ../tmp
  if [ "$sdr" -eq 1 ] && nc=$(sd_calls "$sd/tmp") && [ ! -e "$sd/log/stale" ] && [ ! -e "$sd/log/nolean" ]; then
    pass "#1186: statement-deps.sh compiles and lists its probe (compiles, listings: $nc) only in the directory it made, first on LEAN_PATH ahead of Lake's; no compile finds an older .olean, and a failed compile is not listed"
  else fail "#1186: statement-deps.sh with fake lake and lean: exit $sdr$( [ -e "$sd/log/stale" ] && echo ", a compile found an older .olean")$( [ -e "$sd/log/nolean" ] && echo ", a listing found no .olean"): $(sd_calls "$sd/tmp" 2>&1 | head -2 | tr '\n' ' ') $(head -2 "$sd/log/out" | tr '\n' ' ')"; fi
  sd_mine && pass "#1186: statement-deps.sh leaves files at the old probe path and at its build outputs (old and top-level module stems) as they are (the same inode, the same bytes)" \
    || fail "#1186: statement-deps.sh changed a planted file at the old probe path or its build outputs"
  sd_same && pass "#1186: statement-deps.sh, its main build stubbed, leaves the checkout as it was" \
    || fail "#1186: statement-deps.sh changed the checkout: $(diff <(echo "$before") <(sd_tree) | head -3 | tr '\n' ' ')"
  sd_tmpclean "$sd/tmp" "$ti" && pass "#1186: statement-deps.sh (with a relative TMPDIR) removes its scratch directory when it ends, and leaves TMPDIR as it was" \
    || fail "#1186: statement-deps.sh left TMPDIR changed: $(ls -A -- "$sd/tmp" | head -3 | tr '\n' ' ')"
  # TERM at the first probe command (the fake `lean` signals the script).
  if : > "$sd/lean.term"; then
    sd_case "$sd/tmp"
    if [ "$sdr" -eq 143 ] && [ "$(sd_calls "$sd/tmp" partial)" = "1 0" ] && sd_tmpclean "$sd/tmp" "$ti" && sd_mine && sd_same; then
      pass "#1186: statement-deps.sh sent TERM during its self-test exits 143, removes its scratch directory, and leaves the checkout as it was"
    else fail "#1186: statement-deps.sh sent TERM: exit $sdr, $(sd_calls "$sd/tmp" partial 2>&1 | head -1), TMPDIR: $(ls -A -- "$sd/tmp" | head -3 | tr '\n' ' ')"; fi
    rm -f "$sd/lean.term"
  else fail "#1186: setup: the signalling lean"; fi
  # A TMPDIR with a ':' (LEAN_PATH's separator): refused before any Lake or Lean command.
  sd_case "$sd/tmp:x"
  l=$(ls -A -- "$sd/log/calls") || l=x
  if [ "$sdr" -eq 2 ] && has -F "which LEAN_PATH cannot carry" < "$sd/log/out" && [ -f "$sd/log/lake.log" ] && [ ! -s "$sd/log/lake.log" ] \
     && [ -z "$l" ] && sd_tmpclean "$sd/tmp:x" "$txi" && sd_mine && sd_same; then
    pass "#1186: statement-deps.sh refuses a scratch directory with a ':' in its path (LEAN_PATH's separator) before any Lake or Lean command, removes it, and leaves the checkout as it was"
  else fail "#1186: statement-deps.sh with a ':' in TMPDIR: exit $sdr, lake ran '$(head -2 "$sd/log/lake.log" | tr '\n' ' ')': $(head -2 "$sd/log/out" | tr '\n' ' ')"; fi
elif [ "$sd_ok" = 1 ]; then fail "#1186: setup: the snapshot of the scratch tree"; fi
# Only the scratch directory made above is removed.
if [ "$sd_ok" != 0 ]; then rm -rf "$sd" && [ ! -e "$sd" ] || fail "#1186: the probe tests' scratch $sd could not be removed"; fi
sd=
# --- The dependency-pin check fails on each kind of drift (its self-test).
python3 -I "$root/scripts/dep_pins.py" --selftest > "$out/dep-pins-selftest.log" 2>&1; r=$?
if [ "$r" -eq 0 ] && has -m1 '^SKIP' < "$out/dep-pins-selftest.log"; then pass "dep-pins: the check fails on each kind of checkout drift it covers ($(grep -m1 '^SKIP' "$out/dep-pins-selftest.log"))"
elif [ "$r" -eq 0 ]; then pass "dep-pins: the check fails on each kind of checkout drift it covers"
else fail "dep-pins selftest: exit $r: $(grep -m3 '^FAIL' "$out/dep-pins-selftest.log" || tail -n 3 "$out/dep-pins-selftest.log")"; fi
# Round 28: the self-test under a TMPDIR of 100 bytes or more (agent shells
# here run with long ones; its socket probe must not pass the path limit).
# The setup must succeed, and Python must take that directory (tempfile
# falls back to another one it can write). The scratch directory is taken
# by its physical absolute path, so that a TMPDIR spelt with a trailing
# slash or relatively names the directory as Python does.
# (CDPATH unset for that cd, which would otherwise print the directory
# too; mktemp's template after --, for a TMPDIR starting with -.) The
# length is counted in bytes.
dpl= dpm= dplong= dpok=0
if dpm=$(mktemp -d -- "${TMPDIR:-/var/tmp}/dep-pins-long.XXXXXX") && dpl=$(CDPATH= cd -P -- "$dpm" && pwd -P) && dplong=$dpl/$(printf 'd%.0s' $(seq 100)) && mkdir "$dplong" \
    && [ "$(TMPDIR=$dplong python3 -I -c 'import tempfile; print(tempfile.gettempdir())')" = "$dplong" ]; then dpok=1; fi
dpbytes=$(LC_ALL=C; printf '%s' "${#dplong}")
if [ "$dpok" = 1 ] && [ "$dpbytes" -ge 100 ] && TMPDIR=$dplong python3 -I "$root/scripts/dep_pins.py" --selftest > "$out/dep-pins-selftest-long.log" 2>&1; then
  pass "dep-pins: its self-test passes under a TMPDIR of $dpbytes bytes"
elif [ "$dpok" != 1 ]; then fail "dep-pins selftest under a long TMPDIR: its scratch directory ${dplong:-?} could not be made or is not the one Python takes"
else fail "dep-pins selftest under a TMPDIR of $dpbytes bytes: $(grep -m3 '^FAIL' "$out/dep-pins-selftest-long.log" || tail -n 3 "$out/dep-pins-selftest-long.log")"; fi
[ -z "$dpm" ] || rm -r -- "$dpm"
# --- The goldens' merge driver merges per constant, falls back to git's
#     text merge on input that is not the writer's, works through git with
#     the documented config, and .gitattributes routes the goldens to it
#     (scripts/golden_merge.py, docs/design/MERGE-GATE.md).
python3 -I "$root/scripts/golden_merge.py" --selftest > "$out/golden-merge-selftest.log" 2>&1; r=$?
gn=$(grep -c '^PASS golden_merge: ' "$out/golden-merge-selftest.log")
if [ "$r" -eq 0 ] && [ "$gn" -gt 0 ] && ! grep -q '^FAIL' "$out/golden-merge-selftest.log" \
   && tail -n 1 "$out/golden-merge-selftest.log" | cmp -s - <(printf 'golden_merge: 0 failed\n'); then
  pass "golden_merge: its self-test's $gn cases pass (per-constant merges, the text fallback, git end to end, .gitattributes)"
else fail "golden_merge selftest: exit $r: $(grep -m3 '^FAIL' "$out/golden-merge-selftest.log" || tail -n 3 "$out/golden-merge-selftest.log")"; fi
# --- The documents' HTML anchors are unique in each file and every
#     inline `(#c17-N)` or `(FILE.md#c17-N)` link names one (#721), and the check fails on planted
#     duplicates and dangling links (scripts/doc_anchors.py --selftest,
#     which also checks this tree).
python3 -I "$root/scripts/doc_anchors.py" --selftest > "$out/doc-anchors.log" 2>&1; r=$?
if [ "$r" -eq 0 ]; then pass "doc-anchors: no duplicated anchor or dangling c17 link in the documents, and the check fails on planted ones"
else fail "doc-anchors: exit $r (log $out/doc-anchors.log): $(grep -m3 -A3 '^FAIL' "$out/doc-anchors.log" || tail -n 3 "$out/doc-anchors.log")"; fi
fi # scripts

if area intake; then
# --- C input: lean-c-frontend and the first-slice check (tests/intake).
# Every file in accept/, accept-libc/ and tests/gcc14/ (and every fixture source) is in
# the slice; every
# file in reject/ is not, for the reason its `expect:` line names. An
# `expect: ID (frontend)` line means lean-c-frontend itself rejects it,
# before the slice check.
for f in "$root"/tests/intake/accept/*.c "$root"/tests/intake/accept-libc/*.c "$root"/tests/gcc14/*.c "$root"/tests/fixtures/*/[ab].c; do
  n=${f#"$root"/tests/}
  # With NAME.stderr beside the unit, the diagnostics are that file's
  # (the unit named relative to the repository root, where it is run):
  # the frontend's warning on a GNU enumerator outside `int` (C17
  # 6.7.2.2p2, 5.1.1.3p1; C-SEMANTICS c17-845-1), which must be emitted.
  # Every other unit has none.
  if [ -e "${f%.c}.stderr" ]; then
    if (cd "$root" && "$cc" -fsyntax-only "tests/$n") 2>"$out/s1.err" && cmp -s "$out/s1.err" "${f%.c}.stderr"; then
      pass "intake: accepts $n, with the diagnostics of ${n%.c}.stderr"
    else fail "intake: accepts $n, with the diagnostics of ${n%.c}.stderr: $(head -3 "$out/s1.err")"; fi
  elif "$cc" -fsyntax-only "$f" 2>"$out/s1.err" && [ ! -s "$out/s1.err" ]; then pass "intake: accepts $n"
  else fail "intake: accepts $n: $(head -3 "$out/s1.err")"; fi
done
# Returning a void expression in a void function (lean-c-frontend#231):
# accepted in a gnu* dialect (the accept loop above, under the default
# gnu17), refused under -std=c17 at the return, where C17 6.8.6.4p1 makes
# it a constraint violation (stmt.return-value, the tracker's
# return-void-expr; docs/TRACKER.md).
rvf="$root/tests/intake/accept/return-void-expr.c"
if "$cc" -std=c17 -fsyntax-only "$rvf" 2>"$out/rv.err"; then
  fail "intake: -std=c17 refuses returning a void expression (it was accepted)"
elif rvl=$(grep -n 'return g();' "$rvf" | cut -d: -f1) && [ -n "$rvl" ] \
     && grep -F -- "[stmt.return-value]" "$out/rv.err" | has -F -- "$rvf:$rvl:" \
     && "$cc" -std=gnu17 -fsyntax-only "$rvf" 2>"$out/rv.err"; then
  pass "intake: returning a void expression is refused under -std=c17 (stmt.return-value), accepted under -std=gnu17"
else fail "intake: return of a void expression under c17/gnu17: $(head -3 "$out/rv.err")"; fi
# The placement of const globals from C source (docs/design/SLICES.md,
# *Qualifiers*): `k` and the tentative `tentative` in .rodata, the
# address-initialised `pc` in .data, `counter` in .bss. objdump's table
# goes to a file first, so that objdump failing fails the test.
if "$cc" -c "$root/tests/intake/accept/const.c" -o "$out/const.o" 2>"$out/s1.err" \
   && LC_ALL=C objdump -t "$out/const.o" > "$out/const.syms"; then
  place() { awk -v s="$1" '$NF == s { print $(NF-2) }' "$out/const.syms"; }
  if [ "$(place k)" == .rodata ] && [ "$(place tentative)" == .rodata ] && [ "$(place pc)" == .data ] \
     && [ "$(place counter)" == .bss ]; then
    pass "intake: const globals from C source are placed in .rodata, an address-initialised one in .data"
  else fail "intake: const placement: k $(place k), tentative $(place tentative), pc $(place pc), counter $(place counter)"; fi
else fail "intake: const placement: $(head -3 "$out/s1.err")"; fi
# The placement and binding of string-initialised arrays (docs/design/SLICES.md,
# *Arrays initialised from string literals*): the const `gc` and the
# static const `gcw` in .rodata, the writable `g` and `gs` in .data; `g`
# and `gc` global under their own names (external linkage, C17 6.2.2p5),
# `gs` and `gcw` local and qualified by their unit (`UNIT.gs`, internal
# linkage, 6.2.2p3). Checked on the object the accept loop compiled.
so="$out/accept-string-init/lean.o"
if [ -e "$so" ] && LC_ALL=C objdump -t "$so" > "$out/strinit.syms"; then
  # The section and binding of the symbol named exactly `s`, or with `q`
  # of `TAG.s`, TAG the unit's tag (see `CUnit.tagOf`: here
  # `string_init_` then a hexadecimal hash).
  sym() { awk -v s="$1" -v q="${2:-}" '(q == "" && $NF == s) || (q != "" && $NF ~ ("^string_init_[0-9a-f]+[.]" s "$")) { print $(NF-2) ":" $2 }' "$out/strinit.syms"; }
  # The tags of the two qualified symbols: one shared tag of the expected
  # shape, which the unit's static function `sum` (a text label,
  # `Open.localLabel`) carries too.
  tags=$(awk '$NF ~ /^string_init_[0-9a-f]+[.](gs|gcw|sum)$/ { sub(/[.][^.]*$/, "", $NF); print $NF }' "$out/strinit.syms" | sort -u | wc -l)
  nsym=$(awk '$NF ~ /^string_init_[0-9a-f]+[.](gs|gcw|sum)$/' "$out/strinit.syms" | wc -l)
  [ "$nsym" = 3 ] || tags=0
  if [ "$(sym gc)" == .rodata:g ] && [ "$(sym g)" == .data:g ] && [ "$(sym gcw q)" == .rodata:l ] \
     && [ "$(sym gs q)" == .data:l ] && [ -z "$(sym gs)" ] && [ -z "$(sym gcw)" ] && [ "$tags" = 1 ]; then
    pass "intake: string-initialised arrays: const ones in .rodata, writable ones in .data, external ones global, internal ones local"
  else fail "intake: string array placement: gc $(sym gc), g $(sym g), gcw $(sym gcw q) $(sym gcw), gs $(sym gs q) $(sym gs)"; fi
elif [ ! -e "$so" ]; then fail "intake: string array placement: no object from the accept loop ($so)"
else fail "intake: string array placement: objdump -t failed on $so"; fi
# glibc's <string.h>, <stdio.h> and <stdlib.h> declarations with const and
# restrict parameters are in the slice when called (the qualifiers slice,
# docs/design/SLICES.md, *Qualifiers*); hosted, so this one is checked,
# not linked.
cat > "$out/libc-const.c" <<'EOF'
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
int main(void) {
  char a[8]; char b[8];
  a[0] = 'h'; a[1] = 'i'; a[2] = 0;
  strcpy(b, a); strcat(b, a); strncpy(b, a, 2);
  const char *c = strchr(b, 'i');
  int r = (int)strlen(b) + strcmp(a, b) + strncmp(a, b, 2) + (c != 0) + (strstr(b, a) != 0);
  r += atoi(a) + (int)strtol(a, 0, 10) + (int)strtol(a, NULL, 10) + (getenv(a) != 0);
  FILE *f = fopen(a, a);
  if (f) { fputs(a, f); fclose(f); }
  puts(b);
  return r;
}
EOF
if "$cc" -fsyntax-only "$out/libc-const.c" 2>"$out/s1.err" && [ ! -s "$out/s1.err" ]; then
  pass "intake: calls of glibc's string.h, stdio.h and stdlib.h functions with const and restrict parameters are in the slice"
else fail "intake: glibc const declarations: $(head -3 "$out/s1.err")"; fi
# And a linked one: calls through the qualified prototypes reach glibc's
# code (the slice's ABI guidance, docs/design/SLICES.md) and return what
# gcc's build of the same file returns (status 0).
cat > "$out/libc-const-run.c" <<'EOF'
#include <string.h>
int main(void) {
  const char s[6] = {'h', 'e', 'l', 'l', 'o', 0};
  char d[8];
  strcpy(d, s);
  const char *l = strchr(s, 'l');
  return strlen(s) == 5 && strcmp(d, s) == 0 && l == s + 2 && strncmp(l, d + 2, 3) == 0 ? 0 : 1;
}
EOF
if "$cc" -fvcc-require-image-check "$out/libc-const-run.c" -o "$out/libc-const-run" 2>"$out/s1.err" && [ ! -s "$out/s1.err" ] \
   && gcc "$out/libc-const-run.c" -o "$out/libc-const-run-gcc" && "$out/libc-const-run-gcc"; then
  if "$out/libc-const-run"; then pass "intake: lean-cc's code calls glibc's strcpy, strchr, strlen, strcmp and strncmp through const prototypes, linked and run"
  else fail "intake: the glibc const calls returned $? (gcc's build returns 0)"; fi
else fail "intake: glibc const calls, compiled and linked: $(head -3 "$out/s1.err")"; fi
for f in "$root"/tests/intake/reject/*.c; do
  n=${f#"$root"/tests/}; id=$(sed -n 's/.*expect: \([a-z0-9.-]*\).*/\1/p' "$f")
  [ -n "$id" ] || { fail "intake: $n has no expect: line"; continue; }
  why="outside the slice"; grep -qE "expect: $id \(frontend(, header)?\)" "$f" && why="rejected by lean-c-frontend"
  # `expect: ID (header)`: the refusal is in a header the fixture
  # includes (a used helper the intake keeps and checks), not in the file:
  # its diagnostic is located at a line and column of a `.h` file. The
  # fixture's own path is matched as a fixed string (it may hold regular
  # expression characters), the header location as a pattern.
  at="$f:"; hdr=0; grep -qE "expect: $id \((frontend, )?header\)" "$f" && { at='\.h:[0-9]+:[0-9]+: error: '; hdr=1; }

  # Each fixture's stderr is kept: the comparison check below reads the
  # same run.
  e="$out/reject-${n##*/}.err"; rm -f -- "$e"
  # Its status too, for the position check of string-init-volatile.c.
  "$cc" -fsyntax-only "$f" 2>"$e"; st=$?; echo "$st" > "$e.st"
  if [ "$st" = 0 ]; then fail "intake: rejects $n (it was accepted)"; rm -f -- "$e"
  elif { if [ "$hdr" = 1 ]; then grep -F -- "[$id]" "$e" | has -E -- "$at"; else grep -F -- "[$id]" "$e" | grep -F -- ': error: ' | has -F -- "$at"; fi; } \
       && grep -q "lean-cc: .*: $why" "$e" && [ "$st" = 1 ]; then pass "intake: rejects $n ($id)"
  else fail "intake: rejects $n: expected [$id] located by $at, got: $(head -3 "$e")"; fi
done
# const-common.c is refused by the same intake check when compiled (-S),
# not only under -fsyntax-only: [slice.const-common], not the lowering's
# [lower.const-common], and no output.
rm -f "$out/const-common.s"
"$cc" -S "$root/tests/intake/reject/const-common.c" -o "$out/const-common.s" 2>"$out/const-common-S.err"; st=$?
if [ "$st" = 1 ] && [ ! -e "$out/const-common.s" ] && has -F -- "[slice.const-common]" < "$out/const-common-S.err" \
   && ! has -F -- "[lower.const-common]" < "$out/const-common-S.err"; then
  pass "intake: const-common.c compiled with -S is refused by slice.const-common, with no output"
else fail "intake: -S const-common.c: exit $st, $(head -3 "$out/const-common-S.err")"; fi
# alloca-redeclaration.c is refused by an error at the call (line 9), not
# the declaration (line 8), and not by the profile class alloca: the
# frontend's refusal of the use comes first (lean-c-frontend#482).
e="$out/reject-alloca-redeclaration.c.err"
if [ -f "$e" ] && [ "$(cat "$e.st" 2>/dev/null)" = 1 ] \
   && has -E -- "alloca-redeclaration\.c:9:[0-9]+: error: .*\[unsupported\.builtin-redeclaration\]$" < "$e" \
   && ! has -F -- "[profile.alloca]" < "$e"; then
  pass "intake: alloca-redeclaration.c is refused by an error at the call, not by profile.alloca"
else fail "intake: alloca-redeclaration.c: expected the error at the call and no profile.alloca; $(head -3 "$e" 2>/dev/null)"; fi
# va_copy's operand limit (varargs-defs PR 3, Slice.vaOperandMsg) is
# pinned at its own site, not only by the file's slice.expr:
# va-copy-env.c's va_copy (line 16), whose cast to a va_list pointer is
# its only other refusal (its va_end on line 17 is admitted). Each count
# is the located errors of the fixture's own path (`after`, a literal
# prefix) and the intake summary's, which counts unlocated rejections too.
vc_re=": error: a va_start, va_end or va_copy whose operands are not automatic va_list objects of the function, neither const nor volatile, named directly, is outside the slice \\[slice\\.expr\\]$"
vp_re=": error: the conversion between different pointer types has type .* \\[slice\\.va-list-ptr\\]$"
for c in "va-copy-env.c|16:$vc_re|2|operand (slice.expr)" "va-copy-env.c|16:$vp_re|2|cast (slice.va-list-ptr)"; do
  n=${c%%|*}; rest=${c#*|}; r1=${rest%%|*}; rest=${rest#*|}; cnt=${rest%%|*}; what=${rest#*|}
  e="$out/reject-$n.err"; vcp="$root/tests/intake/reject/$n"
  if [ -f "$e" ] && [ "$(cat "$e.st" 2>/dev/null)" = 1 ] && after "$vcp:" < "$e" | has -E -- "^${r1%%:*}:[0-9]+${r1#*:}" 2>/dev/null \
     && [ "$(after "$vcp:" < "$e" | grep -cE -- '^[0-9]+:[0-9]+: error: ')" = "$cnt" ] \
     && has -Fx -- "lean-cc: $vcp: outside the slice ($cnt reasons above)" < "$e"; then
    pass "intake: $n is refused for its $what at its pinned site, with $cnt refusals in all"
  else fail "intake: $n: expected its pinned refusal for its $what, and $cnt in all; $(head -3 "$e" 2>/dev/null)"; fi
done
# A va_list's cursor state is its 24 bytes (#1378; C/SemTestsVarargs.lean,
# va_arg_memcpy_copy and va_arg_other_function): GCC's va_arg on a byte
# copy of a started list, and through a va_list * in another function,
# reads the first trailing argument, 5, as the model's does, at -O0 and
# -O2. (Only gcc runs these; lean-cc's own va_arg, since varargs-defs
# PR 2, is checked against gcc's by the accept fixtures va-arg-*.c.)
vs="$out/va-state"; mkdir -p "$vs"
cat > "$vs/memcpy.c" <<'VAEOF'
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
static int f(int n, ...) {
  va_list ap, aq;
  va_start(ap, n);
  memcpy(aq, ap, sizeof ap);
  int x = va_arg(aq, int);
  va_end(ap);
  return x;
}
int main(void) { printf("%d\n", f(1, 5, 7L, -1)); return 0; }
VAEOF
cat > "$vs/ptr.c" <<'VAEOF'
#include <stdarg.h>
#include <stdio.h>
static int get(va_list *p) { return va_arg(*p, int); }
static int f(int n, ...) {
  va_list ap;
  va_start(ap, n);
  int x = get(&ap);
  va_end(ap);
  return x;
}
int main(void) { printf("%d\n", f(1, 5, 7L, -1)); return 0; }
VAEOF
for t in memcpy ptr; do
  for O in -O0 -O2; do
    if gcc $O "$vs/$t.c" -o "$vs/$t$O" 2>"$vs/$t$O.err" && vo=$("$vs/$t$O") && [ "$vo" = 5 ]; then
      pass "intake: va-state: gcc $O's va_arg ($t) reads 5, as the model's (C/SemTestsVarargs)"
    else fail "intake: va-state: gcc $O's va_arg ($t) does not read 5: $(head -3 "$vs/$t$O.err")"; fi
  done
done
# The refusals of _Bool read a volatile _Bool as _Bool (Slice.notBoolTy,
# c-2a-iii-0): volatile-bool-param.c carries the _Bool refusal and,
# beside it, the refusal of the volatile parameter ('b', not of the
# slice's volatile objects, Slice.checkLocal's checkObjTyV); its control,
# accept/volatile-int-param.c, is in the slice since the third volatile
# flip. Since c-2c a volatile read-modify-write
# is refused as a form (Slice.ExprNode.volForbidden?, slice.volatile, a
# completeness limit), before its operands' checks: volatile-bool-compound.c,
# -incdec.c and their control volatile-int-rmw.c carry that refusal at
# each update and none of the _Bool refusals.
vb_cmp="a compound assignment to a _Bool is outside the slice \\[slice\\.expr\\]$"
vb_inc="'\\+\\+' or '--' of a _Bool is outside the slice \\[slice\\.expr\\]$"
vb_par="a _Bool parameter of the function 'f' is outside the slice \\[slice\\.type\\]$"
vp_tail=", outside the slice's volatile objects .*\\[slice\\.volatile\\]$"
vr_msg="a compound assignment, '\\+\\+' or '--' of a volatile object is outside the slice .*\\[slice\\.volatile\\]$"
e="$out/reject-volatile-bool-param.c.err"
if [ -f "$e" ] && has -E -- "volatile-bool-param.c:5:[0-9]+: error: $vb_par" < "$e" \
   && has -E -- "volatile-bool-param.c:5:[0-9]+: error: 'b' in 'f' has type 'volatile _Bool'$vp_tail" < "$e"; then
  pass "intake: volatile-bool-param.c carries the _Bool refusal and the volatile parameter's"
else fail "intake: volatile-bool-param.c: expected the _Bool refusal and the volatile parameter's; $(head -3 "$e" 2>/dev/null)"; fi
# The columns of each update ('+=' and '++').
for c in "volatile-bool-compound.c|32|$vr_msg" "volatile-bool-incdec.c|33|$vr_msg" "volatile-int-rmw.c|30 42|$vr_msg"; do
  n=${c%%|*}; rest=${c#*|}; cols=${rest%%|*}; vt=${rest#*|}; e="$out/reject-$n.err"
  ok=1; for col in $cols; do has -E -- "$n:5:$col: error: $vt" 2>/dev/null < "$e" || ok=0; done
  if [ -f "$e" ] && [ "$(cat "$e.st" 2>/dev/null)" = 1 ] && [ "$ok" = 1 ] \
     && ! has -E -- "$vb_cmp|$vb_inc|$vb_par" < "$e"; then
    pass "intake: $n is refused for its volatile update, with no _Bool refusal"
  else fail "intake: $n: expected the volatile refusal and no _Bool refusal; $(head -3 "$e" 2>/dev/null)"; fi
done
# extern-incomplete-array.c's three refusals (#1107): the decay of `a`
# (slice.conv) and its type (slice.type) at the use, and the declaration
# (slice.type).
e="$out/reject-extern-incomplete-array.c.err"
if [ -f "$e" ] && [ "$(cat "$e.st" 2>/dev/null)" = 1 ] \
   && has -E -- "extern-incomplete-array\.c:8:22: error: an array-to-pointer decay .*\[slice\.conv\]$" < "$e" \
   && has -E -- "extern-incomplete-array\.c:8:22: error: a variable has type .*\[slice\.type\]$" < "$e" \
   && has -E -- "extern-incomplete-array\.c:7:12: error: the global 'a' has type .*\[slice\.type\]$" < "$e"; then
  pass "intake: extern-incomplete-array.c refuses the decay, the use and the declaration"
else fail "intake: extern-incomplete-array.c: expected slice.conv and slice.type at 8:22 and slice.type at 7:12; $(head -3 "$e" 2>/dev/null)"; fi
# knr-later-proto.c's refusal names the merged-prototype restriction.
e="$out/reject-knr-later-proto.c.err"
if [ -f "$e" ] && [ "$(cat "$e.st" 2>/dev/null)" = 1 ] \
   && has -E -- "knr-later-proto\.c:4:[0-9]+: error: a call without a prototype of 'f', whose merged type has one .*\[slice\.call\]$" < "$e" \
   && ! has -F -- "write the K&R definition in prototype form" < "$e"; then
  pass "intake: knr-later-proto.c's refusal names the merged prototype"
else fail "intake: knr-later-proto.c: expected the merged-prototype refusal; $(head -3 "$e" 2>/dev/null)"; fi
# With a K&R definition and a later prototype, the advice also asks for
# the definition in prototype form (declaring the prototype alone would
# leave slice.function).
printf 'static int f();\nint main(void) { return f(1) != 1; }\nstatic int f(x) int x; { return x; }\nstatic int f(int);\n' > "$out/knr-merged.c"
"$cc" -fsyntax-only "$out/knr-merged.c" 2>"$out/s1.err"; rc=$?
if [ "$rc" -eq 0 ]; then fail "intake: knr-merged.c must be refused"
elif [ "$rc" -ne 1 ]; then fail "intake: knr-merged.c: exit $rc, not a refusal: $(head -3 "$out/s1.err")"
elif has -E -- "knr-merged\.c:2:[0-9]+: error: a call without a prototype of 'f', whose merged type has one .*, and write the K&R definition in prototype form too.*\[slice\.call\]$" < "$out/s1.err"; then
  pass "intake: a call without a prototype of a K&R definition with a later prototype asks for both fixes"
else fail "intake: knr-merged.c: $(head -3 "$out/s1.err")"; fi
# A lexer diagnostic for an escape in a string from a macro's replacement
# is at the token after the string where the macro is used (2:26, the '['
# after 'S'), as GCC 14 has it, not at its column in the preprocessed
# text (2:31): the driver takes the frontend's diagnostics with the text's
# provenance (lean-c-frontend#625).
printf '#define S "ab\\q"\nint main(void) { return S[0]; }\n' > "$out/esc-macro.c"
"$cc" -fsyntax-only "$out/esc-macro.c" 2>"$out/s1.err"; rc=$?
if [ "$rc" -ne 1 ]; then fail "intake: esc-macro.c: exit $rc, not a refusal: $(head -3 "$out/s1.err")"
elif has -E -- "esc-macro\.c:2:26: error: unknown escape sequence '\\\\q' \[lex\.bad-escape\]$" < "$out/s1.err" \
     && ! has -F -- "esc-macro.c:2:31:" < "$out/s1.err"; then
  pass "intake: an escape diagnostic in a string from a macro is at the token after the string"
else fail "intake: esc-macro.c: expected lex.bad-escape at 2:26; $(head -3 "$out/s1.err")"; fi
# A call C17 defines only by 6.5.2.2p6's exception (a 'char *' for an
# 'unsigned char *'): the advice says a prototype needs a cast there.
printf 'static int f();\nint main(void) { char c = 0; return f(&c); }\nstatic int f(p) unsigned char *p; { return *p; }\nstatic int f(unsigned char *);\n' > "$out/knr-merged-cp.c"
"$cc" -fsyntax-only "$out/knr-merged-cp.c" 2>"$out/s1.err"; rc=$?
if [ "$rc" -ne 1 ]; then fail "intake: knr-merged-cp.c: exit $rc, not a refusal: $(head -3 "$out/s1.err")"
elif has -E -- "knr-merged-cp\.c:2:[0-9]+: error: a call without a prototype of 'f', whose merged type has one .*needs a cast where that assignment is not allowed \(a 'char \*' for an 'unsigned char \*'; .*, and write the K&R definition in prototype form too, its parameters at their promoted types .*\[slice\.call\]$" < "$out/s1.err"; then
  pass "intake: the merged-prototype advice for a call by 6.5.2.2p6's exception names the cast"
else fail "intake: knr-merged-cp.c: $(head -3 "$out/s1.err")"; fi
# The advised rewrites: with the prototype first and the definition in
# prototype form, the character-pointer call needs its cast in C17 (the
# conversion without it violates 6.5.16.1p1) and the signed-for-unsigned
# call does not; both rewrites, with the cast where needed, compile and
# run. Note (2026-12-21 AEDT, PR #978): since the frontend pin a467f1b8
# (lean-c-frontend#418, the character-pointer rule of ledger 176 (a)) the
# call without the cast is accepted with the warning
# conv.char-pointer-sign, as GCC accepts it, and elaborated as the explicit
# cast, so it compiles and runs like the cast rewrite.
printf 'static int f(unsigned char *p);\nint main(void) { char c = 0; return f((unsigned char *)&c); }\nstatic int f(unsigned char *p) { return *p; }\n' > "$out/knr-rw-cast.c"
printf 'static int f(unsigned char *p);\nint main(void) { char c = 0; return f(&c); }\nstatic int f(unsigned char *p) { return *p; }\n' > "$out/knr-rw-nocast.c"
printf 'static unsigned f(unsigned x);\nint main(void) { return f(1) != 1u; }\nstatic unsigned f(unsigned x) { return x; }\n' > "$out/knr-rw-uns.c"
rm -f "$out/knr-rw"
if "$cc" "$out/knr-rw-cast.c" -o "$out/knr-rw" 2>"$out/s1.err" && "$out/knr-rw" \
   && rm -f "$out/knr-rw" && "$cc" "$out/knr-rw-uns.c" -o "$out/knr-rw" 2>>"$out/s1.err" && "$out/knr-rw" \
   && rm -f "$out/knr-rw" && "$cc" "$out/knr-rw-nocast.c" -o "$out/knr-rw" 2>"$out/s2.err" && "$out/knr-rw" \
   && has -E -- "knr-rw-nocast\.c:2:[0-9]+: warning: .*\[conv\.char-pointer-sign\]" < "$out/s2.err"; then
  pass "intake: the advised prototype rewrites compile and run; the character-pointer call without its cast too, with the warning conv.char-pointer-sign, as GCC"
else fail "intake: knr-rw: $(head -3 "$out/s1.err")"; fi
# Every file in driver-reject/ is refused by the driver's own check after
# elaboration (Driver/Refusal.lean), for the code its `expect:` line
# names. Issue #980's (driver.alignof-function, driver.alignof-assign) are
# refused at their one line marked
# `/* trigger */` and by nothing else (exit 1, one refusal line, then the
# summary); as gcc's program it exits 0, its trigger asserting GCC's value
# (one a frontend pin got wrong: alignof-assign-effect.c's d4fe3bf7's,
# alignof-assign.c's and alignof-function.c's a467f1b8's), and its NEIGHBOUR branch,
# the closest program the frontend gets right, is accept/NAME-neighbour.c,
# which includes it and is compared with gcc's program by the accept loop
# above. Another names its control in its comment.
for f in "$root"/tests/intake/driver-reject/*.c; do
  n=${f#"$root"/tests/}; id=$(sed -n 's/.*expect: \([a-z0-9.-]*\).*/\1/p' "$f")
  [ -n "$id" ] || { fail "intake: $n has no expect: line"; continue; }
  case $id in driver.alignof-function|driver.alignof-assign) strict=1 ;; *) strict=0 ;; esac
  if [ "$strict" = 0 ]; then
    loc=$f
    if "$cc" -fsyntax-only "$f" 2>"$out/dr.err"; then fail "intake: the driver refuses $n (it was accepted)"
    elif grep -F -- "[$id]" "$out/dr.err" | grep -F -- "$loc:" | has -F -- "outside the verified subset"; then
      pass "intake: the driver refuses $n ($id)"
    else fail "intake: the driver refuses $n: expected [$id], got: $(head -3 "$out/dr.err")"; fi
    continue
  fi
  ln=$(grep -n '/\* trigger \*/' "$f" | cut -d: -f1)
  case $ln in ''|*[!0-9]*) fail "intake: $n has no single /* trigger */ line"; continue ;; esac
  rc=0; "$cc" -fsyntax-only "$f" 2>"$out/dr.err" || rc=$?
  if [ "$rc" = 0 ]; then fail "intake: the driver refuses $n (it was accepted)"
  elif [ "$rc" = 1 ] && [ "$(wc -l < "$out/dr.err")" = 2 ] && sed -n 2p "$out/dr.err" | has -xF "lean-cc: 1 of 1 C inputs rejected" \
       && head -1 "$out/dr.err" | grep -F -- "lean-cc: $f:$ln:" | grep -F -- "[$id]" | has -F -- "outside the verified subset"; then
    pass "intake: the driver refuses $n ($id) at its trigger, line $ln, and nothing else"
  else fail "intake: the driver refuses $n: expected exit 1 and only [$id] at line $ln, got rc=$rc: $(head -3 "$out/dr.err")"; fi
  if gcc -w "$f" -o "$out/dr-gcc" 2>"$out/dr-gcc.err" && "$out/dr-gcc"; then
    pass "intake: $n as gcc's program exits 0 (its trigger has GCC's value)"
  else fail "intake: $n as gcc's program does not exit 0: $(head -3 "$out/dr-gcc.err")"; fi
  b=${f##*/}; nb="$root/tests/intake/accept/${b%.c}-neighbour.c"; ninc="../driver-reject/$b"
  if [ -f "$nb" ] && has -xF "#include \"$ninc\"" < "$nb" && has -x '#define NEIGHBOUR 1' < "$nb" \
     && gcc -w "$nb" -o "$out/dr-nb-gcc" && "$out/dr-nb-gcc"; then
    pass "intake: $n has its neighbour, accept/${b%.c}-neighbour.c, which as gcc's program exits 0"
  else fail "intake: $n has no accept/${b%.c}-neighbour.c including it with NEIGHBOUR defined"; fi
done
# Every file in driver-accept/ compiles and its program exits with the
# status its `expect-exit:` line names, recorded rather than computed:
# GCC 14's where the host's gcc (11) refuses the program or differs
# (stmt-expr-decl.c: assume(1), which GCC 11 ignores, gives it 32; stmt-expr-attr.c: 3), and
# GCC's otherwise (alignof-no-comma.c, which GCC 11 and 14 both give 8). Units that
# have several C names of one symbol, as glibc's <signal.h> under
# -std=c17 does by its redirections, and use __builtin_constant_p are no
# longer refused for it (lean-c-frontend#382, fixed in the pin); a
# reference through the other name is still slice.asm-shared.
for f in "$root"/tests/intake/driver-accept/*.c; do
  n=${f#"$root"/tests/}; want=$(sed -n 's/.*expect-exit: \([0-9]*\).*/\1/p' "$f")
  [ -n "$want" ] || { fail "intake: $n has no expect-exit: line"; continue; }
  if "$cc" "$f" -o "$out/da" 2>"$out/da.err"; then
    "$out/da"; st=$?
    if [ "$st" = "$want" ]; then pass "intake: $n compiles and exits $want"
    else fail "intake: $n exits $st, expected $want"; fi
  else fail "intake: $n: $(head -3 "$out/da.err")"; fi
done
printf '#include <signal.h>\nint main(void) { return __builtin_constant_p(1); }\n' > "$out/sigcp.c"
if "$cc" -std=c17 -fsyntax-only "$out/sigcp.c" 2>"$out/sig.err"; then
  pass "intake: <signal.h> under -std=c17 with __builtin_constant_p is admitted (lean-c-frontend#382 fixed)"
else fail "intake: <signal.h> under -std=c17 with __builtin_constant_p: $(head -3 "$out/sig.err")"; fi
# A label's address in a static initialiser (lean-c-frontend#283) is
# refused twice at the object, line 10: for the function it records
# (GlobalVar.labelOwner) and for the items of its flattened initialiser
# (DataItem.labelAddr). From the loop's run.
f="$root/tests/intake/reject/label-address-static.c"; e="$out/reject-label-address-static.c.err"
if [ -f "$e" ] \
   && grep -F -- "$f:10:" "$e" | has -F -- "takes the address of a label ('&&label', a GNU extension), outside the slice [slice.label-address]" \
   && grep -F -- "$f:10:" "$e" | has -F -- "has the address of a label ('&&label', a GNU extension), outside the slice [slice.label-address]"; then
  pass "intake: a label's address in a static initialiser is refused for its owner and its flattened item"
else fail "intake: label-address-static.c: expected the owner and item refusals at line 10, got: $(grep -F -- '[slice.label-address]' "$e" 2>/dev/null | head -3)"; fi
# Calls of variadic functions (issue #687): each refusal is the variadic
# call's own (Slice.checkVaArgs), at the call, beside whatever else the
# unit gives. From the loop's run.
for t in "variadic-long-double:7:slice.type:a variadic argument of 'printf' has type 'long double', outside the slice" \
         "variadic-sse-nine:7:slice.call:a call of the variadic function 'printf' passes 9 arguments counted as of class SSE (its float and double ones); the slice passes at most 8, all in registers" \
         "variadic-struct:8:slice.type:a variadic argument of 'printf' has type 'a structure or union type', outside the slice" \
         "variadic-many:7:slice.call:a call of the variadic function 'printf' passes 23 arguments counted as of class INTEGER (every argument but a float or double); the slice passes at most 22"; do
  n=${t%%:*}; r=${t#*:}; ln=${r%%:*}; r=${r#*:}; id=${r%%:*}; msg=${r#*:}
  f="$root/tests/intake/reject/$n.c"; e="$out/reject-$n.c.err"
  if [ -f "$e" ] && grep -F -- "$f:$ln:" "$e" | grep -F -- "$msg" | has -F -- "[$id]"; then
    pass "intake: $n.c is refused by its variadic check, at line $ln ($id)"
  else fail "intake: $n.c: expected at line $ln: $msg [$id]; got: $(head -3 "$e" 2>/dev/null)"; fi
done
# The refusals of va_arg (varargs-defs PR 2; Slice.vaArgAt): each
# fixture is refused at its va_arg (a list that escapes, at its
# declaration: Slice.checkVaUses), with the message of its own case
# (docs/C-SEMANTICS.md, Variadic functions, *The compiler*). From the
# loop's run.
for t in "va-arg-comp:15:slice.va-arg-comp:a va_arg of a type that names a structure or union (a pointer to one, say) is outside the slice" \
         "va-arg-float:10:slice.expr:a va_arg of type float is outside the slice" \
         "va-arg-short:11:slice.expr:a va_arg of type _Bool, char or short is outside the slice" \
         "va-arg-wide:9:slice.expr:a va_arg of type __int128, long double or a complex type is outside the slice" \
         "va-arg-struct:10:slice.expr:a va_arg of a structure or union type is outside the slice" \
         "va-arg-other:10:slice.expr:a va_arg of a type other than int, long, long long, their unsigned types, a pointer, double and an enumerated type of the slice compatible with one of these is outside the slice" \
         "va-arg-operand:11:slice.expr:a va_arg whose operand is not a pointer to a va_list structure, neither const nor volatile, is outside the slice" \
         "va-arg-list-shared:10:slice.va-arg-list:a va_arg whose operand is not an automatic va_list object of the function, named directly, used only as an operand of va_start, va_end, va_copy and va_arg, and copied by va_copy only from such objects, is outside the slice (another function could write the list; a completeness limit)" \
         "va-arg-list-addr:9:slice.va-arg-list:a va_arg whose operand is not an automatic va_list object of the function, named directly, used only as an operand of va_start, va_end, va_copy and va_arg, and copied by va_copy only from such objects, is outside the slice (another function could write the list; a completeness limit)" \
         "va-arg-list-decay:8:slice.va-arg-list:a va_arg whose operand is not an automatic va_list object of the function, named directly, used only as an operand of va_start, va_end, va_copy and va_arg, and copied by va_copy only from such objects, is outside the slice (another function could write the list; a completeness limit)" \
         "va-arg-list-copy:11:slice.va-arg-list:a va_arg whose operand is not an automatic va_list object of the function, named directly, used only as an operand of va_start, va_end, va_copy and va_arg, and copied by va_copy only from such objects, is outside the slice (another function could write the list; a completeness limit)"; do
  n=${t%%:*}; r=${t#*:}; ln=${r%%:*}; r=${r#*:}; id=${r%%:*}; msg=${r#*:}
  f="$root/tests/intake/reject/$n.c"; e="$out/reject-$n.c.err"
  if [ -f "$e" ] && grep -F -- "$f:$ln:" "$e" | grep -F -- "$msg" | has -F -- "[$id]"; then
    pass "intake: $n.c is refused at line $ln ($id), with its case's message"
  else fail "intake: $n.c: expected at line $ln: $msg [$id]; got: $(head -3 "$e" 2>/dev/null)"; fi
done
# An automatic va_list declared with an initialiser (Slice.checkVaUses,
# slice.va-list-init): each fixture is refused at that declaration, the
# list read by va_arg or not, written as an environment's area or not,
# and copied by va_copy or not; va-list-init-null.c's initialiser starts
# on the line after its declarator, so the refusal is at the declaration,
# not the first store (docs/C-SEMANTICS.md, Variadic functions, *The
# compiler*). From the loop's run.
for t in "va-list-init-env:11" "va-list-init-null:8" "va-list-init-unread:9" "va-list-init-copy:8"; do
  n=${t%%:*}; ln=${t#*:}
  f="$root/tests/intake/reject/$n.c"; e="$out/reject-$n.c.err"
  if [ -f "$e" ] && grep -F -- "$f:$ln:" "$e" | grep -F -- "an automatic va_list object with an initialiser is outside the slice (an initialiser can write a list the semantics' va_arg accepts, though only va_start and va_copy make a list fit for va_arg, C17 7.16.1.1p2; decision 72)" | has -F -- "[slice.va-list-init]"; then
    pass "intake: $n.c is refused at its va_list's initialiser, line $ln (slice.va-list-init)"
  else fail "intake: $n.c: expected the va_list initialiser's refusal at line $ln; got: $(head -3 "$e" 2>/dev/null)"; fi
done
# A static va_list is named by symbol (VarRef.global), never as a local,
# so va_arg on one is refused at its operand (slice.va-arg-list, line 10),
# not by slice.va-list-init, and that refusal alone: slice.va-list-init
# needs to refuse automatic lists only. From the loop's run.
f="$root/tests/intake/reject/va-arg-list-static.c"; e="$out/reject-va-arg-list-static.c.err"
if [ -f "$e" ] && [ "$(grep -c -- ': error: ' "$e")" = 1 ] \
   && grep -F -- "$f:10:" "$e" | has -F -- "[slice.va-arg-list]"; then
  pass "intake: va-arg-list-static.c is refused at its va_arg's operand alone (slice.va-arg-list)"
else fail "intake: va-arg-list-static.c: expected the operand's refusal alone at line 10; got: $(head -3 "$e" 2>/dev/null)"; fi
# va-copy-static.c's va_copy is refused at line 12 for its operand, a
# static list named by symbol (Expr.vaObj? asks .local; slice.expr), and
# that refusal alone. From the loop's run.
f="$root/tests/intake/reject/va-copy-static.c"; e="$out/reject-va-copy-static.c.err"
if [ -f "$e" ] && [ "$(grep -c -- ': error: ' "$e")" = 1 ] \
   && grep -F -- "$f:12:" "$e" | grep -F -- "a va_start, va_end or va_copy whose operands are not automatic va_list objects of the function" | has -F -- "[slice.expr]"; then
  pass "intake: va-copy-static.c is refused at its va_copy's operand alone, line 12 (slice.expr)"
else fail "intake: va-copy-static.c: expected the va_copy operand's refusal alone at line 12; got: $(head -3 "$e" 2>/dev/null)"; fi
# The other refusals of two of those fixtures, each pinned at its own
# site so that dropping either fails: va-arg-list-addr.c's '&ap' and the
# parameter's type (slice.va-list-ptr, Slice.typeReject), and
# va-arg-operand.c's pointer to a volatile list (slice.va-list-ptr at the
# declaration, slice.volatile at the operand). From the loop's run.
for t in "va-arg-list-addr:11:slice.va-list-ptr:'&' has type 'pointer to array of a structure or union type'" \
         "va-arg-list-addr:7:slice.va-list-ptr:a parameter of 'vfoo' has type" \
         "va-arg-operand:10:slice.va-list-ptr:'q' in 'first' has type" \
         "va-arg-operand:11:slice.volatile:an operand with a volatile part, or a pointer to an object with one, is outside the slice here"; do
  n=${t%%:*}; r=${t#*:}; ln=${r%%:*}; r=${r#*:}; id=${r%%:*}; msg=${r#*:}
  f="$root/tests/intake/reject/$n.c"; e="$out/reject-$n.c.err"
  if [ -f "$e" ] && grep -F -- "$f:$ln:" "$e" | grep -F -- "$msg" | has -F -- "[$id]"; then
    pass "intake: $n.c is also refused at line $ln: $msg ($id)"
  else fail "intake: $n.c: expected at line $ln: $msg [$id]; got: $(head -3 "$e" 2>/dev/null)"; fi
done
# Fixtures with two refusals of one ID, each its own witness (#908's
# '&*' of a call, Slice.derefCallCheck; a parameter of a pointer to a
# function type outside the slice, Slice.checkFunType and the parameter
# object's check): each is asserted at its own line, or, for fnptr-sig-ldouble's
# two at line 10, by its own message fragment (the signature check's and
# the parameter object's), so that dropping either one fails. From the
# loop's run.
dc="'&*' of an operand that may be a function call's result"
for t in "addr-deref-call-arm:14:slice.expr:$dc" "addr-deref-call-arm:15:slice.expr:$dc" \
         "addr-deref-call-callee:12:slice.expr:$dc" "addr-deref-call-callee:13:slice.expr:$dc" \
         "addr-deref-call-fnptrptr:13:slice.expr:$dc" "addr-deref-call-fnptrptr:14:slice.expr:$dc" \
         "addr-deref-call-param:13:slice.expr:$dc" "addr-deref-call-param:14:slice.expr:$dc" \
         "fnptr-sig-ldouble:10:slice.type:a parameter of 'take' has type 'pointer to a function type'" \
         "fnptr-sig-ldouble:10:slice.type:'p' in 'take' has type 'pointer to a function type'"; do
  n=${t%%:*}; r=${t#*:}; ln=${r%%:*}; r=${r#*:}; id=${r%%:*}; msg=${r#*:}
  f="$root/tests/intake/reject/$n.c"; e="$out/reject-$n.c.err"
  if [ -f "$e" ] && grep -F -- "$f:$ln:" "$e" | grep -F -- "$msg" | has -F -- "[$id]"; then
    pass "intake: $n.c is refused at line $ln: $msg ($id)"
  else fail "intake: $n.c: expected at line $ln: $msg [$id]; got: $(head -3 "$e" 2>/dev/null)"; fi
done
# The memory-result fixtures (Quake Q5 PR 4): each refusal asserted at
# its line and column, the result's declaration (`Slice.checkFunType`, as
# `retMemDefOk` fails) or the definition (`Bounds`), the operand, the
# call or the parameter, so that a refusal of the body cannot stand in
# for it. From the loop's run.
rr="the result of 'f' has type"
for t in "retmem-complex:5:10:slice.type:$rr" \
         "retmem-flex:5:10:slice.type:$rr" "retmem-knr:5:10:slice.type:$rr" \
         "retmem-long-double:5:10:slice.type:$rr" "retmem-union:4:9:slice.type:$rr" \
         "retmem-variadic:5:10:slice.type:$rr" "retmem-volatile-member:6:10:slice.type:$rr" \
         "retmem-params:6:10:bounds.params:the function 'f' has 23 parameters of class INTEGER (including the address of the memory result) and 0 of class SSE" \
         "retmem-enum-param-params:8:10:bounds.params:the function 'f' has 23 parameters of class INTEGER (including the address of the memory result) and 0 of class SSE" \
         "retmem-return-global:6:27:slice.type:the lvalue conversion has type" \
         "retmem-call:6:21:slice.type:a call has type"; do
  n=${t%%:*}; r=${t#*:}; ln=${r%%:*}; r=${r#*:}; col=${r%%:*}; r=${r#*:}; id=${r%%:*}; msg=${r#*:}
  f="$root/tests/intake/reject/$n.c"; e="$out/reject-$n.c.err"
  if [ -f "$e" ] && grep -F -- "$f:$ln:$col: error: $msg" "$e" | has -F -- "[$id]"; then
    pass "intake: $n.c is refused at $ln:$col: $msg ($id)"
  else fail "intake: $n.c: expected at $ln:$col: $msg [$id]; got: $(head -3 "$e" 2>/dev/null)"; fi
done
# The twin refusal (fn-ptr F3b-ii, slice.fnptr-twin; decision 72), each
# fixture at the expression or object its type refuses. From the loop's
# run.
tw="whose function type names"
for t in "fncast-blockstruct:12:slice.fnptr-twin:$tw" "fnptr-twin-tag:16:slice.fnptr-twin:$tw" \
         "fnptr-twin-untagged:15:slice.fnptr-twin:$tw" "fnptr-twin-union:16:slice.fnptr-twin:$tw" \
         "fnptr-twin-flex:18:slice.fnptr-twin:$tw" "fnptr-twin-flex:19:slice.fnptr-twin:$tw" \
         "fnptr-twin-bytes:10:slice.fnptr-twin:'fa' in 'use' has type" \
         "fnptr-twin-bytes:11:slice.fnptr-twin:'fb' in 'use' has type" \
         "fnptr-twin-member:10:slice.fnptr-twin:an expression has type"; do
  n=${t%%:*}; r=${t#*:}; ln=${r%%:*}; r=${r#*:}; id=${r%%:*}; msg=${r#*:}
  f="$root/tests/intake/reject/$n.c"; e="$out/reject-$n.c.err"
  if [ -f "$e" ] && grep -F -- "$f:$ln:" "$e" | grep -F -- "$msg" | has -F -- "[$id]"; then
    pass "intake: $n.c is refused at line $ln: $msg ($id)"
  else fail "intake: $n.c: expected at line $ln: $msg [$id]; got: $(head -3 "$e" 2>/dev/null)"; fi
done
# fnptr-twin-tag.c's call is defined in C17: linked by GCC with its
# foreign unit (f taking a pointer to an incomplete struct S, compatible
# with both of the unit's struct S), the program prints "ok" and exits 0.
# lean-cc refuses the unit (above) rather than give the call the
# semantics' undefined meaning.
tt="$out/fnptr-twin-tag"; mkdir -p "$tt"
if gcc -std=c17 -w "$root/tests/intake/reject/fnptr-twin-tag.c" "$root/tests/intake/reject-env/fnptr-twin-tag.c" -o "$tt/gcc-run" 2>"$tt/err" \
   && got=$("$tt/gcc-run") && [ "$got" = ok ]; then
  pass "intake: fnptr-twin-tag.c's call through the cast, linked by GCC with its foreign unit, prints ok and exits 0"
else fail "intake: fnptr-twin-tag.c with its foreign unit: $(head -3 "$tt/err")"; fi
# The twin refusals of #1404's fixtures at their sites, each fixture's one
# refusal, so that a misplaced twin diagnostic fails (docs/C-SEMANTICS.md,
# the home of an external definition): one located error of the fixture's
# own path, and the intake summary's one reason (unlocated ones included),
# with exit status 1 (a rejection, not a crash or another failure).
rt="$out/twin-sites"; mkdir -p "$rt"
for c in "ext-bind-twin-unit:20" "fnptr-twin-packed:15"; do
  IFS=: read -r f ln <<< "$c"
  e="$rt/$f.err"
  "$cc" -c "$root/tests/intake/reject/$f.c" -o "$rt/$f.o" 2>"$e"; st=$?
  if [ "$st" = 0 ]; then
    fail "intake: $f.c must be refused (slice.fnptr-twin) (exit $st)"
  elif [ "$st" = 1 ] && [ "$(after "$root/tests/intake/reject/$f.c:" < "$e" | grep -cE -- '^[0-9]+:[0-9]+: error: ')" = 1 ] \
       && has -Fx -- "lean-cc: $root/tests/intake/reject/$f.c: outside the slice (1 reason above)" < "$e" \
       && after "$root/tests/intake/reject/$f.c:" < "$e" | grep -E -- "^$ln:[0-9]+: error: " \
       | grep -F -- "whose function type names" | has -E -- '\[slice\.fnptr-twin\]$'; then
    pass "intake: $f.c is refused once, at line $ln, [slice.fnptr-twin]"
  else fail "intake: $f.c: expected one [slice.fnptr-twin] refusal at line $ln, exit 1 (exit $st); $(head -3 "$e")"; fi
done
# Twins in two units (fn-ptr F3b-ii; Driver.CLinkCheck.twinUnitsOK):
# tests/link-units/twin-get.c's `struct S` and twin-call.c's, with a
# foreign `f` taking an incomplete `struct S` (twin-foreign.c), and
# twin-flex-get.c's and twin-flex-call.c's untagged structures of sizes 4
# and 12, and the struct case of #1404, ext-bind-twin-a.c's first direct
# call of f with its struct S and ext-bind-twin-b.c's later call through
# a cast naming its other struct S (docs/C-SEMANTICS.md, the home of an
# external definition), and
# twin-packed-get.c's untagged structure against twin-packed-call.c's
# `__attribute__((packed))` copy, twins without offsets since #1404. Each pair is refused by the link check at the conversion in its
# first unit; GCC's build of each prints 41 and exits 0. The control,
# twin-plain-a.c and twin-plain-b.c, has the tagged twins and no function
# type naming them, and links.
lu="$root/tests/link-units"; tx="$out/twin-link"; mkdir -p "$tx"
gcc -fPIE -c "$lu/twin-foreign.c" -o "$tx/foreign.o"
for t in "twin-get twin-call foreign.o:twin-get.c:10:" "twin-flex-get twin-flex-call :twin-flex-get.c:10:" \
         "ext-bind-twin-a ext-bind-twin-b foreign.o:ext-bind-twin-a.c:15:" \
         "twin-packed-get twin-packed-call :twin-packed-get.c:10:"; do
  read -r ua ub uf <<< "${t%%:*}"; pos=${t#*:}
  extra=(); gsrc=("$lu/$ua.c" "$lu/$ub.c")
  if [ -n "$uf" ]; then extra=("$tx/$uf"); gsrc+=("$lu/twin-foreign.c"); fi
  if "$cc" -fPIE -pie "$lu/$ua.c" "$lu/$ub.c" "${extra[@]}" -o "$tx/$ua" 2>"$tx/$ua.err"; then
    fail "link check: $ua.c with $ub.c must be refused (slice.fnptr-twin)"
  elif grep -F "the C units do not link: $lu/$pos" "$tx/$ua.err" | grep -F "whose function type names" | has -F "[slice.fnptr-twin]"; then
    pass "link check: $ua.c with $ub.c is refused at $pos (slice.fnptr-twin)"
  else fail "link check: $ua.c with $ub.c: $(head -3 "$tx/$ua.err")"; fi
  if gcc -std=c17 -w "${gsrc[@]}" -o "$tx/$ua-gcc" 2>"$tx/$ua-gcc.err" && got=$("$tx/$ua-gcc") && [ "$got" = 41 ]; then
    pass "link check: $ua.c with $ub.c, built by GCC, prints 41 and exits 0"
  else fail "link check: GCC's $ua.c with $ub.c: $(head -3 "$tx/$ua-gcc.err")"; fi
done
if "$cc" "$lu/twin-plain-a.c" "$lu/twin-plain-b.c" -o "$tx/plain" 2>"$tx/plain.err" && got=$("$tx/plain") && [ "$got" = 3 ]; then
  pass "link check: twins no function type names link (twin-plain-a.c, twin-plain-b.c print 3)"
else fail "link check: twin-plain-a.c with twin-plain-b.c: $(head -3 "$tx/plain.err")"; fi
# A call out with an enumerated type in the signature (docs/design/ENUMS.md
# E3-ii round 3; Driver.CLinkCheck.enumOutOK): enum-return.c calls the
# environment's `enum e get(void)`, defined by its foreign component
# enum-return-env.c; the intake takes the unit, and the link check refuses
# the declaration (line 12), since another unit's enumerated type may be
# compatible with types no unit's tables relate. GCC's build prints 42.
gcc -fPIE -c "$lu/enum-return-env.c" -o "$tx/enum-return-env.o"
if "$cc" -fPIE -pie "$lu/enum-return.c" "$tx/enum-return-env.o" -o "$tx/enum-return" 2>"$tx/enum-return.err"; then
  fail "link check: enum-return.c, calling the environment's enum e get(void), must be refused"
elif grep -F "the C units do not link: $lu/enum-return.c:12:" "$tx/enum-return.err" | grep -F "the function 'get'" | has -F "[slice.type]"; then
  pass "link check: enum-return.c's call out with an enumerated result is refused at line 12 (slice.type)"
else fail "link check: enum-return.c: $(head -3 "$tx/enum-return.err")"; fi
if gcc -std=c17 -w "$lu/enum-return.c" "$lu/enum-return-env.c" -o "$tx/enum-return-gcc" && got=$("$tx/enum-return-gcc") && [ "$got" = 42 ]; then
  pass "link check: GCC's build of enum-return.c with enum-return-env.c prints 42"
else fail "link check: GCC's build of enum-return.c with enum-return-env.c"; fi
# Two units sharing a GNU enumeration with a constant outside `int`
# (docs/design/ENUMS.md E3b): a call between them passes and returns one,
# and one unit's global holds one; the link check takes them, and the
# program prints as GCC's build (both GCC 11 and 14).
if "$cc" -fPIE -pie "$lu/enum-wide-a.c" "$lu/enum-wide-b.c" -o "$tx/enum-wide" 2>"$tx/enum-wide.err" \
   && got=$("$tx/enum-wide") && [ "$got" = "1099511627777 2199023255552" ]; then
  pass "link check: enum-wide-a.c with enum-wide-b.c links and prints 1099511627777 2199023255552"
else fail "link check: enum-wide-a.c with enum-wide-b.c: $(head -3 "$tx/enum-wide.err")"; fi
if gcc -w "$lu/enum-wide-a.c" "$lu/enum-wide-b.c" -o "$tx/enum-wide-gcc" && got=$("$tx/enum-wide-gcc") && [ "$got" = "1099511627777 2199023255552" ]; then
  pass "link check: GCC's build of enum-wide-a.c with enum-wide-b.c prints 1099511627777 2199023255552"
else fail "link check: GCC's build of enum-wide-a.c with enum-wide-b.c"; fi
# A use of a member of a function pointer type outside the slice (a
# pointer to a function type with a `long double` parameter; a variadic
# one until fn-ptr F3d) is refused by type at the node
# using it (F3b-i settled item 21), with the reason the tracker routes to
# fn-ptr (scripts/tracker/unblockers.toml): each fixture's node and
# line. From the loop's run.
for t in "fnptr-member:11:the lvalue conversion has type" "fnptr-member-addr:9:'&' has type" \
         "fnptr-member-assign:7:an assignment has type" "fnptr-member-call:8:the called pointer has type" \
         "fnptr-member-init-auto:9:the lvalue conversion has type" "fnptr-member-init-nested:9:the function-to-pointer decay has type" \
         "fnptr-member-arr:11:the function-to-pointer decay has type"; do
  n=${t%%:*}; r=${t#*:}; ln=${r%%:*}; msg=${r#*:}; e="$out/reject-$n.c.err"
  f="$root/tests/intake/reject/$n.c"
  if [ -f "$e" ] && grep -F -- "$f:$ln:" "$e" | grep -F -- "[slice.type]" | grep -F -- "$msg" | has -F -- "its parameter 2 has type 'long double'"; then
    pass "intake: $n.c is refused by type at line $ln: $msg ... (slice.type)"
  else fail "intake: $n.c: expected at line $ln: $msg ... its parameter 2 has type 'long double' [slice.type]; got: $(head -3 "$e" 2>/dev/null)"; fi
done
# main declared _Noreturn (C17 6.7.4p4): refused by its own message, at
# the definition, from the loop's run; and with GNU's noreturn attribute,
# which the frontend records as _Noreturn, the same way.
f="$root/tests/intake/reject/noreturn-main.c"; e="$out/reject-noreturn-main.c.err"
if [ -f "$e" ] && grep -F -- "$f:7:" "$e" | has -F -- "the function 'main' is _Noreturn; C17 6.7.4p4 forbids a function specifier on main [slice.function]"; then
  pass "intake: noreturn-main.c is refused by the _Noreturn main check, at line 7"
else fail "intake: noreturn-main.c: expected the _Noreturn main refusal at line 7; got: $(head -3 "$e" 2>/dev/null)"; fi
printf '__attribute__((noreturn)) int main(void) { for (;;) {} }\n' > "$out/noreturn-main-gnu.c"
if "$cc" -fsyntax-only "$out/noreturn-main-gnu.c" 2>"$out/s1.err"; then
  fail "intake: main with GNU's noreturn attribute must be refused"
elif has -F -- "the function 'main' is _Noreturn; C17 6.7.4p4 forbids a function specifier on main [slice.function]" < "$out/s1.err"; then
  pass "intake: main with GNU's noreturn attribute is refused by the _Noreturn main check"
else fail "intake: noreturn-main-gnu.c: $(head -3 "$out/s1.err")"; fi
# A noreturn that GCC can ignore (Driver.NoreturnAttr,
# slice.noreturn-attribute), refused conservatively: a possibly
# conflicting attribute, in either order and on another declaration
# (which of the two GCC ignores depends on the order), a possible type
# position, a structure body inside the declaration, and a name GCC's
# built-in declaration makes const. Controls: plain GNU noreturn,
# _Noreturn, noreturn with cold, and exit (a built-in that is noreturn).
nr_refused() {  # NAME SOURCE (with backslash escapes, printf %b)
  printf '%b' "$2" > "$out/nr-attr.c"
  if "$cc" -fsyntax-only "$out/nr-attr.c" 2>"$out/s1.err"; then
    fail "intake: $1 must be refused (slice.noreturn-attribute)"
  elif has -F -- "[slice.noreturn-attribute]" < "$out/s1.err"; then pass "intake: $1 is refused (slice.noreturn-attribute)"
  else fail "intake: $1: $(head -3 "$out/s1.err")"; fi
}
# Since lean-c-frontend d2e1ee7 (#379, in the pin since a467f1b8, PR
# #978) the frontend records only the noreturn GCC 14 applies: where GCC
# ignores the promise, so does the frontend, with GCC's warning, and the
# unit has no promise to refuse. Such a unit is admitted; GCC (the host's)
# warns the same, and a program with a main exits as GCC's does.
nr_ignored() {  # NAME SOURCE (with backslash escapes, printf %b)
  printf '%b' "$2" > "$out/nr-ign.c"
  if ! "$cc" -fsyntax-only "$out/nr-ign.c" 2>"$out/s1.err"; then
    fail "intake: $1 must be admitted (the frontend ignores the promise, as GCC does): $(head -3 "$out/s1.err")"; return
  fi
  if ! has "ignoring attribute 'noreturn'" < "$out/s1.err"; then
    fail "intake: $1: the frontend does not say it ignores the promise: $(head -3 "$out/s1.err")"; return
  fi
  if ! gcc -fsyntax-only "$out/nr-ign.c" 2>&1 | has -E "ignoring attribute .{1,3}noreturn"; then
    fail "intake: $1: GCC does not ignore the promise here"; return
  fi
  if grep -q 'int main' "$out/nr-ign.c"; then
    rm -f "$out/nr-ign-l" "$out/nr-ign-g"
    if "$cc" "$out/nr-ign.c" -o "$out/nr-ign-l" 2>"$out/s1.err" && gcc -w "$out/nr-ign.c" -o "$out/nr-ign-g"; then
      local l=0 g=0; "$out/nr-ign-l" || l=$?; "$out/nr-ign-g" || g=$?
      [ "$l" = "$g" ] && pass "intake: $1 is admitted, the promise ignored as GCC does (exit $l, as GCC's)" \
        || fail "intake: $1: exits $l, GCC's program $g"
    else fail "intake: $1: does not build: $(head -3 "$out/s1.err")"; fi
  else pass "intake: $1 is admitted, the promise ignored as GCC does"; fi
}
nr_admitted() {  # NAME SOURCE (with backslash escapes, printf %b)
  printf '%b' "$2" > "$out/nr-attr.c"
  if "$cc" -fsyntax-only "$out/nr-attr.c" 2>"$out/s1.err"; then pass "intake: $1 is admitted"
  else fail "intake: $1 must be admitted: $(head -3 "$out/s1.err")"; fi
}
for a in pure const returns_twice malloc warn_unused_result 'alloc_size(1)' 'alloc_align(1)'; do
  nr_refused "noreturn after $a" "int *g(int n) __attribute__(($a, noreturn));\n"
  nr_refused "noreturn before $a" "int *g(int n) __attribute__((__noreturn__, $a));\n"
done
nr_ignored "a redeclaration with pure of a noreturn function" "int g(void) __attribute__((__pure__));\nint g(void) __attribute__((noreturn));\n"
nr_refused "a redeclaration with const of a _Noreturn function" "_Noreturn int g(void);\nint g(void) __attribute__((const));\n"
nr_refused "noreturn in a type position" "int (__attribute__((noreturn)) *f(void));\n"
nr_ignored "pure before a structure body in the declaration" "__attribute__((pure)) struct S { int x; } *f(void);\nstruct S *f(void) __attribute__((noreturn));\n"
nr_ignored "noreturn on the built-in abs (const)" "__attribute__((noreturn)) int abs(int);\nint main(void) { return abs(-1) != 1; }\n"
nr_refused "_Noreturn on the built-in strlen (pure)" "_Noreturn unsigned long strlen(const char *);\n"
# (A declaration of the builtin's name alone: since lean-c-frontend #482
# a definition or use of a function with external linkage spelt as a
# builtin is unsupported.builtin-redeclaration, reject/builtin-redeclaration.c.)
nr_ignored "noreturn on the explicit built-in __builtin_abs (const)" "int __builtin_abs(int) __attribute__((noreturn));\nint main(int argc, char **argv) { return argc != 1; }\n"
nr_ignored "pure beside a compound literal under sizeof in an array bound" "int g(void) {\n  int f(int a[sizeof ((int){0})]) __attribute__((pure));\n  return f(0);\n}\nint f(int *a) __attribute__((noreturn));\nint f(int *a) { return 4; }\nint main(void) { return g() != 4; }\n"
nr_ignored "pure beside a statement expression under __typeof__" "int g(void) {\n  int f(__typeof__(({ 0; })) a) __attribute__((pure));\n  return f(0);\n}\nint f(int a) __attribute__((noreturn));\nint f(int a) { return 4; }\nint main(void) { return g() != 4; }\n"
nr_ignored "pure before a compound literal in an array bound, inside brackets only" "int g(void) {\n  __attribute__((pure)) int a[sizeof (int){0}], f(void);\n  return f() + (int)sizeof a;\n}\nint f(void) __attribute__((noreturn));\nint f(void) { return 4; }\nint main(void) { return g() != 20; }\n"
nr_ignored "pure before a union body in the declaration" "__attribute__((pure)) union U { int x; } *f(void);\nunion U *f(void) __attribute__((noreturn));\n"
nr_ignored "pure before a compound literal in an initialiser" "int g(void) {\n  __attribute__((pure)) int n = (int){0}, f(void);\n  return f() + n;\n}\nint f(void) __attribute__((noreturn));\nint f(void) { return 4; }\nint main(void) { return g() != 4; }\n"
nr_refused "noreturn on the built-in realloc (alloc_size, warn_unused_result)" "__attribute__((noreturn)) void *realloc(void *, unsigned long);\n"
nr_refused "_Noreturn on the explicit built-in __builtin_realloc" "_Noreturn void *__builtin_realloc(void *, unsigned long);\n"
nr_refused "noreturn through a typedef name with warn_unused_result" "typedef int Fn(void) __attribute__((warn_unused_result));\nFn f __attribute__((noreturn));\nint f(void) { return 7; }\nint main(void) { return f() != 7; }\n"
nr_refused "a typedef-declared function marked _Noreturn later" "typedef int Fn(void) __attribute__((warn_unused_result));\nFn f;\n_Noreturn int f(void);\nint f(void) { return 7; }\n"
nr_refused "noreturn through __typeof__ of a pure function" "int orig(void) __attribute__((pure));\n__typeof__(orig) f __attribute__((noreturn));\nint f(void) { return 7; }\n"
nr_refused "noreturn through __typeof__ of realloc" "void *realloc(void *, unsigned long);\n__typeof__(realloc) f __attribute__((noreturn));\n"
# Feature queries on noreturn or a conflicting attribute: the frontend's
# answer can differ from GCC's, hiding a conflict or adding a promise.
nr_ignored "a conflict selected by __has_attribute(pure)" "#if __has_attribute(pure)\n__attribute__((pure)) int f(void);\n#endif\n__attribute__((noreturn)) int f(void);\nint f(void) { return 7; }\nint main(void) { return f() != 7; }\n"
nr_ignored "a conflict selected by __has_attribute(__pure__)" "#if __has_attribute(__pure__)\n__attribute__((pure)) int f(void);\n#endif\n__attribute__((noreturn)) int f(void);\n"
nr_refused "a conflict selected by __has_c_attribute(gnu::pure)" "#if __has_c_attribute(gnu::pure)\n__attribute__((pure)) int f(void);\n#endif\n__attribute__((noreturn)) int f(void);\n"
nr_refused "a promise selected by __has_c_attribute(noreturn)" "#if __has_c_attribute(noreturn)\n__attribute__((noreturn)) int f(void);\n#endif\nint f(void) { return 7; }\nint main(void) { return f() != 7; }\n"
nr_refused "a promise selected by __has_attribute(noreturn) == 1" "#if __has_attribute(noreturn) == 1\n__attribute__((noreturn)) int f(void);\n#endif\nint f(void) { return 7; }\n"
nr_admitted "noreturn on exit" "__attribute__((noreturn)) void exit(int);\nint main(void) { exit(0); }\n"
# GCC's side of the queries: both reference compilers answer
# __has_attribute(pure) 1, ignore the promise and return; GCC 11.5 answers
# __has_c_attribute(noreturn) 0 in GNU17, so its program has no promise
# and returns.
printf '#if __has_attribute(pure)\n__attribute__((pure)) int f(void);\n#endif\n__attribute__((noreturn)) int f(void);\nint f(void) { return 7; }\nint main(void) { return f() != 7; }\n' > "$out/nr-q1.c"
printf '#if __has_c_attribute(noreturn)\n__attribute__((noreturn)) int f(void);\n#endif\nint f(void) { return 7; }\nint main(void) { return f() != 7; }\n' > "$out/nr-q2.c"
for qc in "gcc nr-q1" "gcc14-gcc nr-q1" "gcc nr-q2"; do
  qcc=${qc% *}; qf=${qc#* }
  command -v "$qcc" >/dev/null 2>&1 || continue
  if LC_ALL=C "$qcc" -std=gnu17 -O0 -o "$out/nr-q" "$out/$qf.c" 2>"$out/s1.err" && "$out/nr-q"; then
    pass "intake: $qcc compiles $qf.c (a feature query) to a returning program (the refusal's reason)"
  else fail "intake: $qcc on $qf.c: expected a returning program; $(head -3 "$out/s1.err")"; fi
done
# GCC's side of the cases without a written conflict next to the
# promise: GCC says it ignores the promise (the refusal's reason), and
# the program, at -O0, returns 0.
if command -v gcc >/dev/null 2>&1; then
  for t in struct builtin explicit realloc typedef; do
    case $t in
      realloc) printf '__attribute__((noreturn)) void *realloc(void *, unsigned long);\nint main(void) { void *p = realloc(0, 1); (void)p; return 0; }\n' > "$out/nr-gcc.c" ;;
      typedef) printf 'typedef int Fn(void) __attribute__((warn_unused_result));\nFn f __attribute__((noreturn));\nint f(void) { return 7; }\nint main(void) { return f() != 7; }\n' > "$out/nr-gcc.c" ;;
      struct) printf '__attribute__((pure)) struct S { int x; } *f(void);\nstruct S *f(void) __attribute__((noreturn));\nstruct S *f(void) { return 0; }\nint main(void) { return f() != 0; }\n' > "$out/nr-gcc.c" ;;
      builtin) printf '__attribute__((noreturn)) int abs(int);\nint main(int argc, char **argv) { return abs(-argc) != argc; }\n' > "$out/nr-gcc.c" ;;
      explicit) printf 'int __builtin_abs(int) __attribute__((noreturn));\nint main(int argc, char **argv) { return __builtin_abs(-argc) != argc; }\n' > "$out/nr-gcc.c" ;;
    esac
    if LC_ALL=C gcc -O0 -o "$out/nr-gcc" "$out/nr-gcc.c" 2>"$out/s1.err" && has -F -- "ignoring attribute 'noreturn'" < "$out/s1.err" \
      && "$out/nr-gcc"; then
      pass "intake: GCC ignores the $t case's noreturn and returns (the refusal's reason)"
    else fail "intake: GCC on the $t case: expected the ignored-attribute warning and a returning program; $(head -3 "$out/s1.err")"; fi
  done
fi
nr_admitted "a plain GNU noreturn" "__attribute__((noreturn)) void f(void);\nvoid g(int b) { if (b) f(); }\n"
nr_admitted "a GNU noreturn after the declarator" "void f(void) __attribute__((__noreturn__));\n"
nr_admitted "_Noreturn" "_Noreturn void f(void);\n"
nr_admitted "noreturn with cold" "void f(void) __attribute__((noreturn, cold));\n"
# An identifier the elaborated unit resolves to a parameter or automatic
# object that shadows a function with the flag is not the function
# (NoreturnAttr.blockObjectPositions; the tracker's naugroup.c, directg.c,
# multig.c and vcolg.c name a parameter and a local abort): a parameter,
# a local, a use in a nested block, one after a multi-token macro
# expansion on the line, and one in a declaration with a conflicting
# attribute. Controls: the function's own name, not followed by '(',
# stays refused, as a value, in the specifiers before a shadowing
# declarator, after the shadowing block ends, as a parameter of a
# declaration that is not a definition, in a block-scope redeclaration
# of the function inside the shadowing parameter's scope, and in another
# file at a shadowed use's offset.
nr_admitted "a parameter named abort" "#include <stdlib.h>\nvoid g(int *abort) { *abort = 1; }\n"
nr_admitted "a local named abort, its address taken" "#include <stdlib.h>\nvoid h(int *);\nint g(void) { int abort = 0; h(&abort); return abort; }\n"
nr_admitted "a local named abort used in nested blocks" "#include <stdlib.h>\nint g(int x) { int abort = x; { int y = abort; { abort = y + 1; } } return abort; }\n"
nr_admitted "a local named abort declared in a nested block" "#include <stdlib.h>\nint g(int x) { if (x) { int abort = x; return abort; } abort(); }\n"
nr_admitted "a local named abort after a macro expansion on its line" "#include <stdlib.h>\n#define Z ((int *)0)\nvoid h(int *, int *);\nint g(void) { int abort = 0; h(Z, &abort); return abort; }\n"
nr_admitted "a parameter named abort in a definition with pure" "#include <stdlib.h>\n__attribute__((pure)) int g(int abort) { return abort; }\n"
# The controls name the refused occurrences, all of them: the
# "file:line:col" of each [slice.noreturn-attribute] (nr-attr.c is the
# fixture; #line gives other names).
nr_refused_at() {  # NAME SOURCE LOCATIONS (space-separated FILE:LINE:COL, in order)
  printf '%b' "$2" > "$out/nr-attr.c"
  if (cd "$out" && "$cc" -fsyntax-only nr-attr.c 2>"$out/s1.err"); then
    fail "intake: $1 must be refused (slice.noreturn-attribute)"; return
  fi
  local got; got=$(grep -F -- "[slice.noreturn-attribute]" "$out/s1.err" | sed -n 's/^\([^ ]*\): error: .*/\1/p' | tr '\n' ' ')
  if [ "$got" = "$3 " ]; then pass "intake: $1 is refused (slice.noreturn-attribute) at $3 only"
  else fail "intake: $1: expected the noreturn refusals at '$3', got '$got': $(head -3 "$out/s1.err")"; fi
}
nr_refused_at "abort's address" "#include <stdlib.h>\nvoid (*p)(void) = abort;\n" "nr-attr.c:2:19"
nr_refused_at "abort's address beside a parameter named abort" "#include <stdlib.h>\nvoid g(int abort) { (void)abort; }\nvoid (*p)(void) = abort;\n" "nr-attr.c:3:19"
nr_refused_at "abort under __typeof__ before a local named abort" "#include <stdlib.h>\nvoid g(void) { __typeof__(abort) *abort = 0; (void)abort; }\n" "nr-attr.c:2:27"
nr_refused_at "abort after the block of a local named abort" "#include <stdlib.h>\nvoid g(void) { { int abort = 0; (void)abort; } void (*q)(void) = abort; q(); }\n" "nr-attr.c:2:66"
nr_refused_at "a parameter named abort of a declaration only" "#include <stdlib.h>\nvoid g(int *abort);\n" "nr-attr.c:2:13"
nr_refused_at "a block-scope redeclaration of abort through a typedef name, inside a parameter named abort" "#include <stdlib.h>\ntypedef void Fn(void);\nvoid g(int abort) { { Fn abort; abort(); } }\n" "nr-attr.c:3:26"
# The key is the file and the offset: abort's address in shadow-b.c, at the
# offset (26) of shadow-a.c's use of a parameter named abort, is refused.
nr_refused_at "abort's address in another file at a shadowed use's offset" "#include <stdlib.h>\n#line 1 \"shadow-a.c\"\nvoid g(int abort) { (void)abort; }\n#line 1 \"shadow-b.c\"\nvoid (*ppppppppp)(void) = abort;\n" "shadow-b.c:1:27"
# Conservative boundaries that stay refused: a member, a use in
# sizeof's operand (not kept by the elaborated unit), and a K&R
# definition's declaration list.
nr_refused_at "a member named abort" "#include <stdlib.h>\nstruct S { int abort; };\nint g(struct S *s) { return s->abort; }\n" "nr-attr.c:2:16 nr-attr.c:3:32"
nr_refused_at "a parameter named abort under sizeof" "#include <stdlib.h>\nint g(int abort) { return (int)sizeof abort; }\n" "nr-attr.c:2:39"
nr_refused_at "a K&R parameter named abort, its declaration" "#include <stdlib.h>\nint g(abort) int abort; { return abort; }\n" "nr-attr.c:2:18"
# Seven fixed parameters of a variadic prototype, the seventh on the
# stack, are within both parameter bounds (Bounds.maxParams, 22), and the
# call's eight arguments within the call's (Slice.checkVaArgs, 22).
printf 'int v(int, int, int, int, int, int, int, ...);\nint f(void) { return v(1, 2, 3, 4, 5, 6, 7, 8); }\n' > "$out/va-seven-fixed.c"
if "$cc" -fsyntax-only "$out/va-seven-fixed.c" 2>"$out/s1.err"; then
  pass "intake: a call through a seven-fixed-parameter variadic prototype is accepted"
else fail "intake: va-seven-fixed.c: $(head -4 "$out/s1.err")"; fi
# Its foreign callee keeps the link's arity gate (six fixed parameters,
# LinkError.arity, until abi-match PR C3): linked with a gcc definition,
# the checked link refuses it and writes nothing.
printf 'int v(int, int, int, int, int, int, int, ...);\nint f(void) { return v(1, 2, 3, 4, 5, 6, 7, 8); }\nint main(void) { return f() != 0; }\n' \
  > "$out/va-seven-main.c"
printf 'int v(int a, int b, int c, int d, int e, int f, int g, ...) { return a + g; }\n' > "$out/va-seven-def.c"
rm -f "$out/va-seven"
if ! gcc -c "$out/va-seven-def.c" -o "$out/va-seven-def.o" 2>"$out/s1.err"; then fail "intake: va-seven-def.c: gcc: $(head -2 "$out/s1.err")"
elif "$cc" "$out/va-seven-main.c" "$out/va-seven-def.o" -o "$out/va-seven" 2>"$out/s1.err"; then
  fail "link: a foreign callee with seven fixed parameters must be refused by the arity gate"
elif grep -q 'LinkError.arity "v"' "$out/s1.err" && [ ! -e "$out/va-seven" ]; then
  pass "link: a foreign variadic callee with seven fixed parameters is refused by the arity gate, no image"
else fail "link: va-seven: $(head -4 "$out/s1.err")"; fi
# 23 fixed parameters: the call's bound (slice.call, at the call on line
# 2), then both parameter bounds (bounds.params, at the declaration on
# line 1 and at the call on line 2), in that order.
printf 'int v(%s...);\nint f(void) { return v(%s22); }\n' "$(printf 'int, %.0s' $(seq 23))" "$(printf '%s, ' $(seq 0 21))" \
  > "$out/va-many-fixed.c"
if "$cc" -fsyntax-only "$out/va-many-fixed.c" 2>"$out/s1.err"; then fail "intake: va-many-fixed.c must be refused"
elif [ "$(grep -oE '\[(slice|bounds)\.[a-z-]+\]' "$out/s1.err" | tr '\n' ' ')" = "[slice.call] [bounds.params] [bounds.params] " ] \
     && [ "$(grep -cE 'va-many-fixed\.c:2:23: error: a call of the variadic function .v. passes 23 arguments.*\[slice\.call\]$' "$out/s1.err")" -eq 1 ] \
     && [ "$(grep -cE 'va-many-fixed\.c:1:5: error: the function .v. has 23 parameters.*\[bounds\.params\]$' "$out/s1.err")" -eq 1 ] \
     && [ "$(grep -cE 'va-many-fixed\.c:2:23: error: a call has 23 parameters.*\[bounds\.params\]$' "$out/s1.err")" -eq 1 ]; then
  pass "intake: a call through a 23-fixed-parameter variadic prototype gets slice.call and both bounds.params"
else fail "intake: va-many-fixed.c: $(head -4 "$out/s1.err")"; fi
# A static K&R definition and its direct call (Bounds at Slice.defType
# and Slice.callType): 22 int parameters are within both bounds, and the
# compiled call passes the seventh and the 22nd (on the stack) where the
# definition reads them; 23 get bounds.params at the definition (line 1)
# and at the call (line 2), and nothing else.
for k in 22 23; do
  printf 'static int f(%s) %s{ return p7 * 100 + p%d; }\nint main(void) { return f(%s) != 722; }\n' \
    "$(seq -s, -f 'p%g' 1 $k)" "$(for i in $(seq 1 $k); do printf 'int p%d; ' "$i"; done)" "$k" "$(seq -s, 1 $k)" > "$out/knr-params$k.c"
done
rm -f "$out/knr-params22"
if "$cc" "$out/knr-params22.c" -o "$out/knr-params22" 2>"$out/s1.err" && "$out/knr-params22"; then
  pass "intake: a direct call of a static K&R definition with 22 int parameters compiles and passes its seventh and 22nd"
else fail "intake: knr-params22.c: $(head -3 "$out/s1.err")"; fi
"$cc" -fsyntax-only "$out/knr-params23.c" 2>"$out/s1.err"; rc=$?
if [ "$rc" -eq 0 ]; then fail "intake: knr-params23.c must be refused"
elif [ "$rc" -ne 1 ]; then fail "intake: knr-params23.c: exit $rc, not a refusal: $(head -3 "$out/s1.err")"
elif [ "$(grep -oE '\[(slice|bounds)\.[a-z-]+\]' "$out/s1.err" | tr '\n' ' ')" = "[bounds.params] [bounds.params] " ] \
     && [ "$(grep -cE 'knr-params23\.c:1:12: error: the function .f. has 23 parameters.*\[bounds\.params\]$' "$out/s1.err")" -eq 1 ] \
     && [ "$(grep -cE 'knr-params23\.c:2:[0-9]+: error: a call has 23 parameters.*\[bounds\.params\]$' "$out/s1.err")" -eq 1 ]; then
  pass "intake: a static K&R definition with 23 int parameters gets bounds.params at the definition and at its call"
else fail "intake: knr-params23.c: $(head -4 "$out/s1.err")"; fi
# Two units each with a static K&R 'f' (C17 6.2.2p3: separate functions):
# unit A calls f and unit B's exported cb, which calls B's f; distinct
# results, so a mix-up of the two targets fails the run.
printf 'static int f(x) int x; { return x + 1; }\nint cb(int);\nint main(void) { return !(f(1) == 2 && cb(f(2)) == 300); }\n' > "$out/knr-two-a.c"
printf 'static int f(x) int x; { return x * 100; }\nint cb(int v) { return f(v); }\n' > "$out/knr-two-b.c"
rm -f "$out/knr-two"
if "$cc" "$out/knr-two-a.c" "$out/knr-two-b.c" -o "$out/knr-two" 2>"$out/s1.err" && "$out/knr-two"; then
  pass "intake: two units' static K&R definitions of 'f' are separate functions, each unit's call reaching its own"
else fail "intake: knr-two: $(head -3 "$out/s1.err")"; fi
# A K&R parameter's refusal names its cause: a short or float one, which
# the default argument promotions change (passed as an int or a double),
# volatile or not, is a parameter passed with another type
# (slice.function), and a double one is admitted (below).
knr_param() {  # NAME SOURCE
  printf '%b' "$2" > "$out/knr-param.c"
  "$cc" -fsyntax-only "$out/knr-param.c" 2>"$out/s1.err"; local rc=$?
  if [ "$rc" -eq 0 ]; then fail "intake: $1 must be refused"
  elif [ "$rc" -ne 1 ]; then fail "intake: $1: exit $rc, not a refusal: $(head -3 "$out/s1.err")"
  elif has -F -- "is passed with another type [slice.function]" < "$out/s1.err"; then
    pass "intake: $1 is refused as passed with another type"
  else fail "intake: $1: $(head -3 "$out/s1.err")"; fi
}
# A K&R volatile int parameter is in the slice since #1679
# (accept/volatile-param-knr.c); a volatile short one, which the
# promotions change, is refused as passed with another type, as a short
# one is.
knr_param "a K&R volatile short parameter (promoted to int)" 'static int f(x) volatile short x; { return x; }\nint main(void) { return 0; }\n'
knr_param "a K&R short parameter (promoted to int, C17 6.3.1.1p2)" 'static int f(x) short x; { return x; }\nint main(void) { return f(3) != 3; }\n'
knr_param "a K&R float parameter" 'static int f(x) float x; { return 0; }\nint main(void) { return 0; }\n'
# A K&R double parameter is passed as itself (C17 6.5.2.2p6: double is
# its own promoted type), so the call is defined and runs; the argument
# 2.5 is not an integer, so an integer-register or truncating pass fails.
# A float argument is promoted to double (6.5.2.2p6): the second call
# passes a float local, so a pass that drops the conversion (the float's
# bits in the low half of %xmm0) fails too.
printf 'static int f(x) double x; { return x == 2.5 ? 7 : 1; }\nint main(void) { float y = 2.5f; return f(2.5) != 7 || f(y) != 7; }\n' > "$out/knr-dbl.c"
rm -f "$out/knr-dbl"
if "$cc" "$out/knr-dbl.c" -o "$out/knr-dbl" 2>"$out/s1.err" && "$out/knr-dbl"; then
  pass "intake: a K&R double parameter is admitted, a double argument and a promoted float argument reaching it"
else fail "intake: knr-dbl: $(head -3 "$out/s1.err")"; fi
# A system header's unused function whose block-scope static, kept by
# 'used', takes one of its labels' addresses: pruning keeps the function
# with the object (Slice.prune, labelOwner), so the unit reaches the
# intake's refusal rather than failing the frontend's checker; with no
# attribute both are pruned and the unit is accepted (hg's computed goto
# would be refused if it were kept).
mkdir -p "$out/lav-sys"
printf 'static inline void hf(void) { static void *t __attribute__((used)) = &&L; L: ; }\n' > "$out/lav-sys/lavu.h"
printf 'static inline void hg(void) { static void *t = &&L; goto *t; L: ; }\n' > "$out/lav-sys/lavp.h"
printf '#include <lavu.h>\nint main(void) { return 0; }\n' > "$out/lav-used.c"
printf '#include <lavp.h>\nint main(void) { return 0; }\n' > "$out/lav-pruned.c"
if C_INCLUDE_PATH="$out/lav-sys" "$cc" -fsyntax-only "$out/lav-used.c" 2>"$out/s1.err"; then
  fail "intake: a kept header static taking a label's address (lav-used.c) must be refused"
elif grep -F -- "$out/lav-sys/lavu.h:1:" "$out/s1.err" | has -F -- "[slice.label-address]" && ! grep -qi "bug in lean-cc" "$out/s1.err"; then
  pass "intake: a kept header static taking a label's address keeps its function and is refused (slice.label-address)"
else fail "intake: lav-used.c: $(head -3 "$out/s1.err")"; fi
if C_INCLUDE_PATH="$out/lav-sys" "$cc" -fsyntax-only "$out/lav-pruned.c" 2>"$out/s1.err" && [ ! -s "$out/s1.err" ]; then
  pass "intake: an unused header function taking a label's address is pruned with its static"
else fail "intake: lav-pruned.c: $(head -3 "$out/s1.err")"; fi
# Precedence: a computed goto to a label's address is refused once, at the
# statement (its operand is not checked); a label's address as a _Bool's
# static initialiser is refused by the driver's _Bool initialiser check,
# before the intake sees its owner.
printf 'int f(void) { goto *&&L; L: return 0; }\n' > "$out/lav-goto.c"
if "$cc" -fsyntax-only "$out/lav-goto.c" 2>"$out/s1.err"; then fail "intake: lav-goto.c must be refused"
elif [ "$(grep -c -E '\[slice\.[a-z-]+\]' "$out/s1.err")" = 1 ] && grep -F -- "$out/lav-goto.c:1:" "$out/s1.err" | has -F -- "[slice.computed-goto]" \
    && grep -qF "lean-cc: $out/lav-goto.c: outside the slice (1 reason above)" "$out/s1.err"; then
  pass "intake: goto *&&L is refused once, at the statement (slice.computed-goto)"
else fail "intake: lav-goto.c: $(head -3 "$out/s1.err")"; fi
printf 'int f(void) {\n  static _Bool b = &&L;\nL:\n  return b;\n}\n' > "$out/lav-bool.c"
if "$cc" -fsyntax-only "$out/lav-bool.c" 2>"$out/s1.err"; then fail "intake: lav-bool.c must be refused"
elif grep -qF "lean-cc: $out/lav-bool.c:2:" "$out/s1.err" && grep -qF "could convert a pointer to _Bool" "$out/s1.err" && ! grep -qF "[slice." "$out/s1.err"; then
  pass "intake: a label's address as a _Bool's static initialiser is refused by the driver's _Bool check first"
else fail "intake: lav-bool.c: $(head -3 "$out/s1.err")"; fi
# A refused comparison names its operand type (Slice.lean, checkExpr), so
# a long double one is told from an __int128 or complex one: the whole
# located diagnostic, with the code at the end of the line.
for t in "long double:compare-long-double" "__int128:compare-int128" "double _Complex:compare-complex"; do
  ty=${t%%:*}; f="$root/tests/intake/reject/${t#*:}.c"; e="$out/reject-${t#*:}.c.err"
  [ -f "$e" ] || { fail "intake: a comparison of $ty: the reject loop did not refuse ${t#*:}.c"; continue; }
  # Through ENVIRON, not awk -v, which would read escapes in the path.
  if PRE="$f:" MSG=": error: a comparison of '$ty' values outside the supported integer, floating and pointer comparisons [slice.expr]" awk '
       BEGIN { pre = ENVIRON["PRE"]; msg = ENVIRON["MSG"] }
       index($0, pre) == 1 && substr($0, length($0) - length(msg) + 1) == msg \
         && substr($0, length(pre) + 1, length($0) - length(pre) - length(msg)) ~ /^[0-9]+:[0-9]+$/ { ok = 1 }
       END { exit !ok }' "$e"; then pass "intake: a refused comparison of $ty names its operand type"
  else fail "intake: a refused comparison of $ty: expected its operand type named, got: $(grep -F -- '[slice.expr]' "$e" | head -2)"; fi
done
# The initialiser's refusal is at the declaration (line 8), not at the
# statement before it (line 7): from the loop's run, rejected (status 1,
# the driver's summary last), exactly one [slice.volatile], at line 8
# (since the third volatile flip the automatic volatile array is in the
# slice, and its string initialisation is refused, Slice.compInitStep's
# N1).
e="$out/reject-string-init-volatile.c.err"
if [ -f "$e" ] && grep -E -- '\[slice\.volatile\]$' "$e" > "$out/s2.err" && [ "$(cat "$e.st")" = 1 ] \
   && PRE="$root/tests/intake/reject/string-init-volatile.c:8:" awk 'BEGIN { pre = ENVIRON["PRE"] }
        { n++ } !(index($0, pre) == 1 && substr($0, length(pre) + 1) ~ /^[0-9]+: error: /) { bad = 1 }
        END { exit !(n == 1 && !bad) }' "$out/s2.err" \
   && grep -c -F -- 'a zero or string initialisation of a subobject of an automatic object of type' "$out/s2.err" | has -Fx 1 \
   && tail -1 "$e" | has -Fx "lean-cc: 1 of 1 C inputs rejected"; then
  pass "intake: string-init-volatile.c's one slice.volatile, its initialiser's, is reported at the declaration's line"
else fail "intake: string-init-volatile.c: slice.volatile not at line 8: $(head -3 "$e" 2>/dev/null)"; fi
# The third volatile flip's refusals of parameters and automatic objects
# with a volatile part (completeness limits), each fixture's at its line
# and column, with its diagnostic: R1 (not of the slice's volatile
# objects), R2 (const volatile), R3 (an initialiser of another type with
# a volatile part), N1 (the zero steps of the elements an initialiser
# leaves out, one per element), R4 (no initialiser), and a K&R
# definition's volatile parameter of a type the default argument
# promotions change (slice.function; one they leave unchanged is in the
# slice since #1679, accept/volatile-param-knr.c). From the loop's
# run.
vo="outside the slice's volatile objects"
for t in "volatile-local-ptr|7:29|slice.volatile|'p' in 'f' has type 'volatile pointer to int', $vo|1" \
         "volatile-local-const|5:26|slice.volatile|'p' in 'f' has type 'const volatile int', const and volatile: a const volatile automatic object or parameter is outside the slice|1" \
         "volatile-local-const|5:50|slice.volatile|'c' in 'f' has type 'const volatile int', const and volatile|1" \
         "volatile-local-const|5:76|slice.volatile|'a' in 'f' has type 'array of const volatile int', const and volatile|1" \
         "volatile-local-bool-init|6:34|slice.volatile|an initialiser of an automatic object of type 'volatile _Bool' (with a volatile part) is outside the slice|1" \
         "volatile-local-zero-init|6:28|slice.volatile|a zero or string initialisation of a subobject of an automatic object of type 'array of volatile int' (with a volatile part) is outside the slice|2" \
         "volatile-local-noinit|5:28|slice.volatile|'x' in 'f' is an automatic object with a volatile part and no initialiser, outside the slice|1" \
         "volatile-param-knr|11:14|slice.function|a parameter of the function 'f' is passed with another type|1" \
         "volatile-param-knr|12:14|slice.function|a parameter of the function 'g' is passed with another type|1"; do
  n=${t%%|*}; r=${t#*|}; lc=${r%%|*}; r=${r#*|}; id=${r%%|*}; r=${r#*|}; msg=${r%|*}; k=${r##*|}
  f="$root/tests/intake/reject/$n.c"; e="$out/reject-$n.c.err"
  if [ -f "$e" ] && [ "$(cat "$e.st" 2>/dev/null)" = 1 ] \
     && [ "$(grep -F -- "$f:$lc: error: $msg" "$e" | grep -c -F -- "[$id]")" = "$k" ]; then
    pass "intake: $n.c is refused at $lc ($k): $msg ($id)"
  else fail "intake: $n.c: expected $k at $lc: $msg [$id]; got: $(head -3 "$e" 2>/dev/null)"; fi
done
# volatile-param-knr.c has exactly its two refusals, both slice.function
# (no signature or volatile-object refusal besides).
e="$out/reject-volatile-param-knr.c.err"
if [ -f "$e" ] && [ "$(grep -c -E -- '\[slice\.[a-z-]+\]$' "$e")" = 2 ] \
   && [ "$(grep -c -F -- '[slice.function]' "$e")" = 2 ]; then
  pass "intake: volatile-param-knr.c has exactly its two slice.function refusals"
else fail "intake: volatile-param-knr.c: expected exactly two slice.function refusals; got: $(head -5 "$e" 2>/dev/null)"; fi
# memcpy-volatile-dst.c's one refusal is its operand's (Slice.checkMemcpyPtr),
# at the call (line 12): the volatile array itself is in the slice. Its
# one located error, by the fixture's own path (`after`, a literal
# prefix), and the intake summary's one reason, unlocated ones included,
# with the reject loop's saved exit status 1.
e="$out/reject-memcpy-volatile-dst.c.err"; mvp="$root/tests/intake/reject/memcpy-volatile-dst.c"
if [ -f "$e" ] && [ "$(cat "$e.st" 2>/dev/null)" = 1 ] && [ "$(after "$mvp:" < "$e" | grep -cE -- '^[0-9]+:[0-9]+: error: ')" = 1 ] \
   && has -Fx -- "lean-cc: $mvp: outside the slice (1 reason above)" < "$e" \
   && after "$mvp:" < "$e" | grep -E -- '^12:[0-9]+: error: ' \
      | grep -F -- "a __builtin_memcpy operand" | has -E -- '\[slice\.volatile\]$'; then
  pass "intake: memcpy-volatile-dst.c is refused for its operand alone"
else fail "intake: memcpy-volatile-dst.c: expected the operand's refusal alone, exit 1 (exit $(cat "$e.st" 2>/dev/null)); $(head -3 "$e" 2>/dev/null)"; fi
# fnptr-qual-call.c's global declaration gives a slice.type of its own;
# the call `p(1)` (line 9) must give one too, naming the qualified
# function type (fn-ptr F3a's seventeenth review): since LeanCFrontend
# 650ee909 the callee is `p`'s read converted to the unqualified type,
# and the read's own slice.type names it (before, checkCallee's did).
e="$out/reject-fnptr-qual-call.c.err"
if [ -f "$e" ] && grep -F -- "$root/tests/intake/reject/fnptr-qual-call.c:9:" "$e" \
     | grep -E -- ': error: the (called pointer|lvalue conversion) .*: it points to a qualified function type, .*\[slice\.type\]$' >/dev/null; then
  pass "intake: fnptr-qual-call.c's call through the pointer is refused at line 9, naming the qualified function type"
else fail "intake: fnptr-qual-call.c: no slice.type for the called pointer at line 9: $(head -3 "$e" 2>/dev/null)"; fi
# The same for the use's or the declaration's own diagnostic in more
# fixtures, each of which another diagnostic could otherwise satisfy
# (fn-ptr F3a's twenty-first, twenty-third and twenty-fourth reviews):
# FILE:LINE, then the pattern.
while IFS='|' read -r fx ln pat; do
  e="$out/reject-$fx.err"
  if [ -f "$e" ] && grep -F -- "$root/tests/intake/reject/$fx:$ln:" "$e" | grep -E -- "$pat" >/dev/null; then
    pass "intake: $fx is refused at line $ln with its own reason"
  else fail "intake: $fx: no diagnostic matching '$pat' at line $ln: $(head -3 "$e" 2>/dev/null)"; fi
done <<'PINS'
fncast-blockstruct.c|12|: error: an expression has type .*whose function type names .*\[slice\.fnptr-twin\]$
fnptr-memcpy.c|11|: error: a __builtin_memcpy operand converted from a pointer to a function .*pass its address \('&fp'\).*\[slice\.conv\]$
fnptr-memcpy.c|12|: error: a __builtin_memcpy operand converted from a pointer to a function to 'pointer to void' .*pass its address \('&fp'\).*\[slice\.conv\]$
fnptr-builtin-local.c|11|: error: a use of '__builtin_memcpy', declared as a function with external linkage, is not supported .*\[unsupported\.builtin-redeclaration\]$
fnptr-builtin-static.c|9|: error: a use of '__builtin_putchar', declared as a function with external linkage, is not supported .*\[unsupported\.builtin-redeclaration\]$
fnptr-builtin-table.c|10|: error: a use of '__builtin_abs', declared as a function with external linkage, is not supported .*\[unsupported\.builtin-redeclaration\]$
fnptr-builtin-shared.c|14|: error: a use of '__builtin_abs', declared as a function with external linkage, is not supported .*\[unsupported\.builtin-redeclaration\]$
fnptr-builtin-fold.c|13|: error: a use of '__builtin_abs', declared as a function with external linkage, is not supported .*\[unsupported\.builtin-redeclaration\]$
fnptr-builtin-rename.c|9|: error: a use of '__builtin_abs', declared as a function with external linkage, is not supported .*\[unsupported\.builtin-redeclaration\]$
builtin-shared-objptr.c|11|: error: a use of '__builtin_abs', declared as a function with external linkage, is not supported .*\[unsupported\.builtin-redeclaration\]$
builtin-fold-objptr.c|10|: error: a use of '__builtin_abs', declared as a function with external linkage, is not supported .*\[unsupported\.builtin-redeclaration\]$
builtin-rename-call.c|8|: error: a use of '__builtin_abs', declared as a function with external linkage, is not supported .*\[unsupported\.builtin-redeclaration\]$
builtin-name-attr.c|8|: error: a definition of '__builtin_x' with external linkage is not supported .*\[unsupported\.builtin-redeclaration\]$
builtin-name-constant-p-object.c|7|: error: called object is not a function or function pointer \[expr\.call\]$
builtin-name-enum-call.c|7|: error: called object is not a function or function pointer \[expr\.call\]$
builtin-name-param-call.c|7|: error: called object is not a function or function pointer \[expr\.call\]$
PINS
# The fixture refused in its system header, at the header's line
# (fn-ptr F3a's twenty-fifth review): FILE|HEADER:LINE|pattern.
while IFS='|' read -r fx at pat; do
  e="$out/reject-$fx.err"
  if [ -f "$e" ] && grep -F -- "$at:" "$e" | grep -E -- "^$at:[0-9]+$pat" >/dev/null; then
    pass "intake: $fx is refused at $at with its own reason"
  else fail "intake: $fx: no diagnostic matching '$pat' at $at: $(head -3 "$e" 2>/dev/null)"; fi
done <<'HPINS'
builtin-name-shared-sysheader.c|vendor.h:8|: error: a use of '__builtin_abs', declared as a function with external linkage, is not supported .*\[unsupported\.builtin-redeclaration\]$
HPINS
# The string fixtures' refusals end normally: status 1 and the driver's
# summary last. The designated volatile one is refused by the driver
# alone, before the slice check (one reason, no slice.init).
for n in init-order-string string-init-order string-init-utf16-long string-init-volatile string-init-volatile-designator string-init-wide-type; do
  e="$out/reject-$n.c.err"
  if [ -f "$e" ] && [ "$(cat "$e.st")" = 1 ] && tail -1 "$e" | has -Fx "lean-cc: 1 of 1 C inputs rejected"; then
    pass "intake: $n.c is refused with status 1 and the driver's summary"
  else fail "intake: $n.c: status $(cat "$e.st" 2>/dev/null), $(tail -1 "$e" 2>/dev/null)"; fi
done
e="$out/reject-string-init-volatile-designator.c.err"
# The located diagnostics: the fixture's path, then line:column: error:.
PRE="$root/tests/intake/reject/string-init-volatile-designator.c:" awk 'BEGIN { pre = ENVIRON["PRE"] }
  index($0, pre) == 1 && substr($0, length(pre) + 1) ~ /^[0-9]+:[0-9]+: error: / { print }' "$e" > "$out/svd.err" 2>/dev/null
if [ -f "$e" ] && has -F "outside the slice (1 reason above)" < "$e" && [ "$(wc -l < "$out/svd.err")" = 1 ] \
   && has -E '\[slice\.volatile-designator\]$' < "$out/svd.err"; then
  pass "intake: a designated volatile string initialiser is refused by the driver alone"
else fail "intake: string-init-volatile-designator.c: $(head -3 "$e" 2>/dev/null)"; fi
# The frontend's profile (Driver.Frontend.frontendProfile, frontendMacros)
# has no Annex F, VLAs, atomics, complex types or threads, and says so (C17
# 6.10.8.3): a program selects its fallbacks; the host side pass that
# writes the .i of -save-temps sees the same macros (profileCppArgs), and
# the dependency file, written from the frontend's own preprocessing
# (issue #540), names the header that is compiled. A missing or wrong macro is a preprocessing error in either
# pass. A user's -D or -U of one of them is refused (profileMacroNames).
mkdir -p "$out/prof"
printf 'int iec = 1;\n' > "$out/prof/iec.h"; printf 'int noiec = 0;\n' > "$out/prof/noiec.h"
{ printf '#ifdef __STDC_IEC_559__\n#include "iec.h"\n#else\n#include "noiec.h"\n#endif\n'
  printf '#if !defined __GCC_IEC_559 || !defined __GCC_IEC_559_COMPLEX\n#error missing __GCC_IEC_559\n#endif\n'
  printf '#if defined __STDC_IEC_559_COMPLEX__\n#error __STDC_IEC_559_COMPLEX__\n#endif\n'
  printf '#if __GCC_IEC_559 != 0 || __GCC_IEC_559_COMPLEX != 0\n#error __GCC_IEC_559\n#endif\n'
  for x in __STDC_NO_VLA__ __STDC_NO_ATOMICS__ __STDC_NO_COMPLEX__ __STDC_NO_THREADS__; do
    printf '#if !defined %s || %s != 1\n#error %s is not 1\n#endif\n' "$x" "$x" "$x"; done
  printf 'int main(void) { return noiec; }\n'; } > "$out/prof/m.c"
if (cd "$out/prof" && "$cc" -MMD -save-temps -c m.c -o m.o 2>"$out/s1.err") \
   && grep -q "noiec.h" "$out/prof/m.d" && ! grep -q "[^o]iec.h" "$out/prof/m.d" && grep -q "int noiec = 0" "$out/prof/m.i" && ! grep -q "int iec = 1" "$out/prof/m.i"; then
  pass "intake: the profile's feature macros select the fallbacks, and the dependency file and .i follow them"
else fail "intake: profile macros: $(head -3 "$out/s1.err") $(cat "$out/prof/m.d" 2>/dev/null)"; fi
for d in -D__GCC_IEC_559=2 -U__GCC_IEC_559 -U__STDC_NO_THREADS__ "-D __STDC_NO_VLA__=0"; do
  # shellcheck disable=SC2086
  if "$cc" -fsyntax-only $d "$out/prof/m.c" 2>"$out/s1.err"; then fail "intake: $d must be refused"
  else grep -q "says what the verified subset leaves out" "$out/s1.err" \
    && pass "intake: $d (a profile macro) is refused" || fail "intake: $d: $(head -3 "$out/s1.err")"; fi
done
# A -D of _FORTIFY_SOURCE with a -D of __OPTIMIZE__ is refused with C
# input, conservatively, whatever the values (c17-1137-1,
# Frontend.fortifyArg?): the driver's diagnostic.
if "$cc" -fsyntax-only -D__OPTIMIZE__=1 -D_FORTIFY_SOURCE=2 "$out/prof/m.c" 2>"$out/s1.err"; then
  fail "intake: -D__OPTIMIZE__=1 -D_FORTIFY_SOURCE=2 must be refused"
else grep -q "'-D_FORTIFY_SOURCE=2' with a -D of __OPTIMIZE__ is not supported with C input" "$out/s1.err" \
  && pass "intake: a -D of _FORTIFY_SOURCE with -D__OPTIMIZE__ is refused" || fail "intake: fortify: $(head -3 "$out/s1.err")"; fi
if "$cc" -fsyntax-only -D_FORTIFY_SOURCE=2 "$out/prof/m.c" 2>"$out/s1.err"; then
  pass "intake: -D_FORTIFY_SOURCE=2 alone is accepted (glibc does not fortify without __OPTIMIZE__)"
else fail "intake: -D_FORTIFY_SOURCE=2 alone: $(head -3 "$out/s1.err")"; fi
# A definition of a symbol GNU ld's script assigns (_edata) is refused at
# every compile, so no link outside the image check's scope (-z lazy,
# -static) makes one (issue #984, CUnit.ldAssignedSymbol); a static one
# is the unit's own and stays accepted.
mkdir -p "$out/ldassign"
printf 'int x __asm__("_edata") = 5;\nint main(void) { return x; }\n' > "$out/ldassign/d.c"
printf 'int x __asm__("_end");\nint main(void) { return x; }\n' > "$out/ldassign/t.c"
printf 'static int x __asm__("_edata") = 5;\nint main(void) { return x != 5; }\n' > "$out/ldassign/s.c"
for n in d t; do
  if "$cc" -c "$out/ldassign/$n.c" -o "$out/ldassign/$n.o" 2>"$out/s1.err"; then fail "ldassign: $n.c must be refused"
  elif [ -e "$out/ldassign/$n.o" ]; then fail "ldassign: $n.c was refused but wrote its object"
  else grep -q "a name lean-cc reserves because GNU ld may assign it" "$out/s1.err" \
    && pass "ldassign: a definition of an ld-assigned symbol ($n.c) is refused" || fail "ldassign: $n.c: $(head -3 "$out/s1.err")"; fi
done
if "$cc" --emit-c-unit="$out/ldassign/d.c" -o "$out/ldassign/d.s" 2>"$out/s1.err"; then fail "ldassign: --emit-c-unit of d.c must be refused"
else grep -q "a name lean-cc reserves because GNU ld may assign it" "$out/s1.err" \
  && pass "ldassign: --emit-c-unit of d.c is refused" || fail "ldassign: --emit-c-unit: $(head -3 "$out/s1.err")"; fi
printf '__attribute__((visibility("hidden"))) int _DYNAMIC = 5;\nint f(void) { return _DYNAMIC; }\n' > "$out/ldassign/h.c"
# The intake refuses it before the hidden-library check (whose visibility
# advice would not resolve it) on every C path: -c, -S, -fsyntax-only and
# --emit-c-unit each exit non-zero and write no output.
for mode in -c -S -fsyntax-only --emit-c-unit; do
  rm -f -- "$out/ldassign/h.out"
  case $mode in
    -fsyntax-only) args=(-fsyntax-only "$out/ldassign/h.c" -o "$out/ldassign/h.out") ;;
    --emit-c-unit) args=("--emit-c-unit=$out/ldassign/h.c" -o "$out/ldassign/h.out") ;;
    *) args=("$mode" "$out/ldassign/h.c" -o "$out/ldassign/h.out") ;;
  esac
  if "$cc" "${args[@]}" 2>"$out/s1.err"; then fail "ldassign: a hidden definition of _DYNAMIC must be refused ($mode)"
  elif [ -e "$out/ldassign/h.out" ]; then fail "ldassign: h.c ($mode) was refused but wrote its output"
  else grep -q "a name lean-cc reserves because GNU ld may assign it" "$out/s1.err" && ! grep -q "hidden-library" "$out/s1.err" \
    && pass "ldassign: a hidden definition of _DYNAMIC ($mode) gets the ld refusal, not visibility advice" || fail "ldassign: h.c ($mode): $(head -3 "$out/s1.err")"; fi
done
# The asm-labelled form with a visibility attribute gets the ld refusal
# too, not visibility advice; a hidden declaration of such a name is
# still the hidden-library check's; an inline-only definition emits no
# symbol (C17 6.7.4p7) and is not the ld refusal's.
printf '__attribute__((visibility("hidden"))) int x __asm__("_edata") = 5;\nint f(void) { return x; }\n' > "$out/ldassign/v.c"
if "$cc" -fsyntax-only "$out/ldassign/v.c" 2>"$out/s1.err"; then fail "ldassign: v.c must be refused"
else grep -q "a name lean-cc reserves because GNU ld may assign it" "$out/s1.err" && ! grep -q "driver.visibility" "$out/s1.err" \
  && pass "ldassign: a hidden asm-labelled _edata definition gets the ld refusal, not visibility advice" || fail "ldassign: v.c: $(head -3 "$out/s1.err")"; fi
printf '__attribute__((visibility("hidden"))) extern int _DYNAMIC;\nint f(void) { return _DYNAMIC; }\n' > "$out/ldassign/hd.c"
if "$cc" -fsyntax-only "$out/ldassign/hd.c" 2>"$out/s1.err"; then fail "ldassign: a hidden declaration of _DYNAMIC must be refused"
else grep -q "driver.hidden-library" "$out/s1.err" && ! grep -q "a name lean-cc reserves because GNU ld may assign it" "$out/s1.err" \
  && pass "ldassign: a hidden declaration of _DYNAMIC is the hidden-library check's" || fail "ldassign: hd.c: $(head -3 "$out/s1.err")"; fi
printf 'inline int f(void) __asm__("_edata");\ninline int f(void) { return 1; }\n' > "$out/ldassign/i.c"
if "$cc" -fsyntax-only "$out/ldassign/i.c" 2>"$out/s1.err"; then fail "ldassign: i.c's inline-only body must be refused as outside the slice"
else grep -q "slice.function" "$out/s1.err" && ! grep -q "a name lean-cc reserves because GNU ld may assign it" "$out/s1.err" \
  && pass "ldassign: an inline-only _edata body is the slice's refusal, not the ld check's" || fail "ldassign: i.c: $(head -3 "$out/s1.err")"; fi
# Its external counterpart, under the same label, is the ld refusal's.
printf 'int f(void) __asm__("_edata");\nint f(void) { return 1; }\n' > "$out/ldassign/ie.c"
if "$cc" -fsyntax-only "$out/ldassign/ie.c" 2>"$out/s1.err"; then fail "ldassign: an external _edata function definition must be refused"
else grep -q "a name lean-cc reserves because GNU ld may assign it" "$out/s1.err" \
  && pass "ldassign: an external _edata function definition gets the ld refusal" || fail "ldassign: ie.c: $(head -3 "$out/s1.err")"; fi
printf 'extern int x __asm__("_edata");\nint f(void) { return x; }\n' > "$out/ldassign/r.c"
if "$cc" -c "$out/ldassign/r.c" -o "$out/ldassign/r.o" 2>"$out/s1.err"; then
  pass "ldassign: a reference to an ld-assigned name (r.c) is not refused by the gate"
else fail "ldassign: r.c: $(head -3 "$out/s1.err")"; fi
rm -f -- "$out/ldassign/d"
if "$cc" -Wl,-z,lazy "$out/ldassign/d.c" -o "$out/ldassign/d" 2>"$out/s1.err"; then fail "ldassign: d.c linked -z lazy must be refused"
elif [ -e "$out/ldassign/d" ]; then fail "ldassign: d.c linked -z lazy was refused but wrote its executable"
else grep -q "a name lean-cc reserves because GNU ld may assign it" "$out/s1.err" \
  && pass "ldassign: d.c linked -z lazy (no image check) is refused" || fail "ldassign: -z lazy: $(head -3 "$out/s1.err")"; fi
if "$cc" "$out/ldassign/s.c" -o "$out/ldassign/s" 2>"$out/s1.err" && "$out/ldassign/s"; then
  pass "ldassign: a static object named _edata is the unit's own"
else fail "ldassign: s.c: $(head -3 "$out/s1.err")"; fi
# Complex types are not in the profile's rejected features, so <tgmath.h>
# works for real arguments; a use of a complex type is the slice's.
printf '#include <tgmath.h>\nint main(void) { return sizeof(sin(1)) == sizeof(double) ? 0 : 1; }\n' > "$out/prof/tg.c"
if "$cc" -std=c17 -fsyntax-only "$out/prof/tg.c" 2>"$out/s1.err"; then pass "intake: <tgmath.h> with a real argument is accepted"
else fail "intake: tgmath: $(head -3 "$out/s1.err")"; fi
s1="$root/tests/intake"
# The frontend's own rejections are reported as such.
printf 'int f(void) { return 1 +; }\n' > "$out/bad.c"
if "$cc" -fsyntax-only "$out/bad.c" 2>"$out/s1.err"; then fail "intake: a syntax error must fail"
else grep -q "rejected by lean-c-frontend" "$out/s1.err" && grep -q "^$out/bad.c:1:" "$out/s1.err" \
  && pass "intake: frontend diagnostics are reported" || fail "intake: frontend diagnostics: $(head -3 "$out/s1.err")"; fi
# break outside a loop or switch, and continue outside a loop (also in a
# switch that no loop encloses), are constraint violations (C17 6.8.6.2p1,
# 6.8.6.3p1): the frontend rejects them, as gcc does, before the slice check.
printf 'int main(void) { break; return 0; }\n' > "$out/brk.c"
printf 'int main(void) { if (1) { continue; } return 0; }\n' > "$out/cnt.c"
printf 'int f(int n) { switch (n) { default: continue; } return 0; }\n' > "$out/cnts.c"
for j in brk cnt cnts; do
  if "$cc" -fsyntax-only "$out/$j.c" 2>"$out/s1.err" || gcc -fsyntax-only "$out/$j.c" 2>/dev/null; then fail "intake: $j.c must be rejected by lean-cc and gcc"
  else grep -q "^$out/$j.c:1:.*\[stmt\.\(break\|continue\)-outside\]" "$out/s1.err" && grep -q "rejected by lean-c-frontend" "$out/s1.err" \
    && pass "intake: $j.c (a jump outside its statement) rejected by the frontend, as by gcc" || fail "intake: $j.c: $(head -3 "$out/s1.err")"; fi
done
# A for clause 1 declares only auto or register objects (C17 6.8.5p3).
# Two paths reject a function declarator there, under -fsyntax-only and
# -c, as gcc does:
#  - a clause 1 that declares no object at all (forfn.c: only a function,
#    through a typedef name) is rejected by lean-c-frontend itself
#    ([stmt.for-decl], "declares no object");
#  - a function declarator beside an object (forfnmix.c), which the
#    frontend elaborates to the object alone, is rejected by the
#    driver's own check of the syntax tree (forDeclFunctions, "violates a
#    constraint (C17 6.8.5p3)"; also tested on syntax trees in
#    tests/lean/DriverTests.lean, for_decl_functions).
# A valid clause 1 with a typedef name is accepted.
printf 'typedef int F(void);\nint main(void) { for (int x = 0; x < 1; x++) for (F g; 0;) ; return 0; }\n' > "$out/forfn.c"
for m in -fsyntax-only -c; do
  "$cc" -std=c17 $m "$out/forfn.c" -o "$out/forfn.o" 2>"$out/s1.err"; r=$?
  LC_ALL=C gcc -std=c17 -fsyntax-only "$out/forfn.c" 2>"$out/gcc.err"; g=$?
  if [ $r = 0 ] || [ $g != 1 ] || ! has "error: declaration of non-variable .*g.* in .*for.* loop initial declaration" < "$out/gcc.err"; then fail "intake: forfn.c must be rejected by lean-cc $m and gcc (gcc: $g, $(grep -m1 error "$out/gcc.err"))"
  else [ $r = 1 ] && after "$out/forfn.c:" < "$out/s1.err" | has "^2:.*\[stmt\.for-decl\]" && grep -q "for' loop initial declaration declares no object" "$out/s1.err" && grep -qxF "lean-cc: $out/forfn.c: rejected by lean-c-frontend" "$out/s1.err" && [ ! -e "$out/forfn.o" ] \
    && pass "intake: a function declared in a for clause 1 is rejected by the frontend ($m), as by gcc" || fail "intake: forfn.c $m: $(head -3 "$out/s1.err")"; fi
done
printf 'int main(void) { for (int x = 0, g(void); x < 1; ++x) ; return 0; }\n' > "$out/forfnmix.c"
for m in -fsyntax-only -c; do
  "$cc" -std=c17 $m "$out/forfnmix.c" -o "$out/forfnmix.o" 2>"$out/s1.err"; r=$?
  LC_ALL=C gcc -std=c17 -fsyntax-only "$out/forfnmix.c" 2>"$out/gcc.err"; g=$?
  if [ $r = 0 ] || [ $g != 1 ] || ! has "error: declaration of non-variable .*g.* in .*for.* loop initial declaration" < "$out/gcc.err"; then fail "intake: forfnmix.c must be rejected by lean-cc $m and gcc (gcc: $g, $(grep -m1 error "$out/gcc.err"))"
  else [ $r = 1 ] && after "$out/forfnmix.c:" < "$out/s1.err" | has "^1:34: error: .*(C17 6\.8\.5p3).*\[stmt\.for-decl\]" \
      && grep -qxF "lean-cc: $out/forfnmix.c: violates a constraint (C17 6.8.5p3) that the elaborated program no longer shows" "$out/s1.err" && [ ! -e "$out/forfnmix.o" ] \
    && pass "intake: a function declared beside an object in a for clause 1 is rejected by the driver's check ($m), as by gcc" || fail "intake: forfnmix.c $m: $(head -3 "$out/s1.err")"; fi
done
printf 'typedef int I;\nint main(void) { int s = 0; for (register I i = 0, j = 2; i < j; i++) s += i; return s; }\n' > "$out/forobj.c"
"$cc" -std=c17 -fsyntax-only "$out/forobj.c" 2>"$out/s1.err" && [ ! -s "$out/s1.err" ] && gcc -std=c17 -fsyntax-only "$out/forobj.c" \
  && pass "intake: objects declared in a for clause 1 are accepted, as by gcc" || fail "intake: forobj.c: $(head -3 "$out/s1.err")"
# A static initialiser whose constant folding overflowed (C11 6.6p4) is
# rejected, also under -w (PR 10's fourth review); one that does not
# overflow is accepted.
printf 'int x = 2147483647 + 1;\nint main(void) { return x; }\n' > "$out/ovf.c"
for w in "" "-w"; do
  if "$cc" -fsyntax-only $w "$out/ovf.c" 2>"$out/s1.err"; then fail "intake: overflowing static initialiser must fail ${w:-(no -w)}"
  else grep -q "a constant expression overflows (C11 6.6p4)" "$out/s1.err" \
    && pass "intake: overflowing static initialiser rejected ${w:-(no -w)}" || fail "intake: overflow message: $(head -3 "$out/s1.err")"; fi
done
printf 'int x = 2147483646 + 1;\nint main(void) { return x; }\n' > "$out/novf.c"
"$cc" -fsyntax-only "$out/novf.c" 2>"$out/s1.err" && [ ! -s "$out/s1.err" ] \
  && pass "intake: static initialiser at the int bound accepted" || fail "intake: no overflow: $(head -3 "$out/s1.err")"
# PR #76, Codex round 1: gcc's answer for reject/goto-reinit.c, which the
# loop above checks lean-cc refuses (it would answer 1), is 42.
gcc -std=c17 -w "$s1/reject/goto-reinit.c" -o "$out/reinit-gcc" && { "$out/reinit-gcc"; grc=$?; } || grc=x
[ "$grc" = 42 ] && pass "intake: gcc's program for reject/goto-reinit.c exits with 42" \
  || fail "intake: goto-reinit.c: gcc's program should exit with 42 (got $grc)"
# PR #69, Codex round 1: the frontend drops a GNU case range that is
# empty only before its endpoints are converted (kim-em/lean-c-frontend#92),
# so a program gcc runs to exit status 1 would compile to one exiting with 2.
# Every GNU case range is refused (Driver/CaseRange.lean); a variadic
# prototype and a range designator elsewhere are not case ranges.
printf 'int pick(unsigned int u) {\n  switch (u) {\n  case 4294967296UL ... 1: return 1;\n  default: return 2;\n  }\n}\nint main(void) { return pick(0); }\n' > "$out/crange.c"
gcc -std=gnu17 -w "$out/crange.c" -o "$out/crange-gcc" && { "$out/crange-gcc"; grc=$?; } || grc=x
rm -f "$out/crange.o"
if [ "$grc" != 1 ]; then fail "intake: crange.c: gcc's program should exit with 1 (got $grc)"
elif "$cc" -std=gnu17 -c "$out/crange.c" -o "$out/crange.o" 2>"$out/s1.err"; then fail "intake: a GNU case range (crange.c, gcc exits 1) must be refused"
else grep -q "^$out/crange.c:3:3: .*\[slice.case-range\]" "$out/s1.err" && [ ! -e "$out/crange.o" ] \
  && pass "intake: a GNU case range the frontend would drop (gcc exits 1) is refused" || fail "intake: crange.c: $(head -3 "$out/s1.err")"; fi
# The other direction (Codex round 2 on PR #69): a range empty only once
# its endpoints are converted, which the frontend reports as a duplicate
# case during elaboration; the refusal must come first.
printf 'int pick(unsigned int u) {\n  switch (u) {\n  case 0: return 3;\n  case 4294967295UL ... 4294967296UL: return 1;\n  default: return 2;\n  }\n}\nint main(void) { return pick(0); }\n' > "$out/crange3.c"
rm -f "$out/crange3.o"
if "$cc" -std=gnu17 -c "$out/crange3.c" -o "$out/crange3.o" 2>"$out/s1.err"; then fail "intake: a GNU case range (crange3.c) must be refused"
else grep -q "^$out/crange3.c:4:3: .*\[slice.case-range\]" "$out/s1.err" && [ ! -e "$out/crange3.o" ] \
  && pass "intake: a GNU case range is refused before the frontend's elaboration diagnostics" || fail "intake: crange3.c: $(head -3 "$out/s1.err")"; fi
printf 'int g(int, ...);\nint a[4] = {[0 ... 3] = 1};\nint main(void) { switch (a[0]) { case 1 ? 1 : 2: return g(0, 1) - 7; default: return 3; } }\nint g(int n, ...) { return n + 7; }\n' > "$out/crange2.c"
# Its variadic definition is in the slice since varargs-defs PR 1a, so
# the unit is accepted, with no diagnostic.
"$cc" -std=gnu17 -fsyntax-only "$out/crange2.c" 2>"$out/s1.err" && [ ! -s "$out/s1.err" ] \
  && pass "intake: a variadic prototype, a range designator and a ?: in a case label are no case ranges (accepted)" || fail "intake: crange2.c: $(head -3 "$out/s1.err")"
# The placement attributes the frontend discards (noinit, persistent,
# retain; Driver/PlacementAttr.lean) are refused (a C23 [[gnu::...]] unit
# meets the dialect refusal first; DriverTests covers the C23 scan), in a system header (where the frontend gives no warning), on
# a label (where it gives none either), across an ignored pragma inside
# the group's opener, through a macro under -c (no object is written), and
# together with the intake's own [slice.attribute] for a kept section.
# The file:line:col prefix is matched literally, at the start of the
# line, followed by "error: ", and the line must end in the code (pa_at);
# pa_n counts the error lines that contain a text and end in a code.
pa_at() { PA_P="$1: error: " PA_C="[$2]" awk 'index($0, ENVIRON["PA_P"]) == 1 && substr($0, length($0) - length(ENVIRON["PA_C"]) + 1) == ENVIRON["PA_C"] { f = 1 } END { exit !f }' "$out/s1.err"; }
# pa_codes lists the codes of all error lines in order; pa_kinds the kind
# (written attribute or preprocessor query) of each placement refusal.
pa_codes() { awk 'index($0, "error: ") > 0 { if (match($0, /\[[^][]+\]$/)) printf "%s ", substr($0, RSTART); else printf "[uncoded] " }' "$out/s1.err"; }
# pa_verdict: the driver's closing verdict for file $1.
pa_verdict() { PA_F="lean-cc: $1: " awk 'index($0, ENVIRON["PA_F"]) == 1 { v = substr($0, length(ENVIRON["PA_F"]) + 1) } END { print v }' "$out/s1.err"; }
pa_kinds() { grep -E 'error: .*\[slice\.placement-attribute\]$' "$out/s1.err" | sed -E 's/.*error: the (attribute|preprocessor query) .*/\1/' | tr '\n' ',' ; }
pa_n() { PA_T="$2" PA_C="[$1]" awk 'index($0, "error: ") > 0 && index($0, ENVIRON["PA_T"]) > 0 && substr($0, length($0) - length(ENVIRON["PA_C"]) + 1) == ENVIRON["PA_C"] { n++ } END { print n + 0 }' "$out/s1.err"; }
printf '[[gnu::noinit]] int x;\nint main(void) { return x; }\n' > "$out/pa-c23.c"
# C23 modes are refused at dialect selection, before the scan (its C23
# handling is tested in DriverTests); in GNU C17 the frontend rejects '[['.
if "$cc" -std=c2x -fsyntax-only "$out/pa-c23.c" 2>"$out/s1.err"; then fail "intake: pa-c23.c under -std=c2x must be refused"
else grep -qF "'-std=c2x' is not supported with C input" "$out/s1.err" && [ "$(pa_codes)" = "" ] \
  && pass "intake: [[gnu::noinit]] under -std=c2x meets the dialect refusal first" || fail "intake: pa-c23.c: $(head -3 "$out/s1.err")"; fi
mkdir -p "$out/pa-sys"
printf 'static int pa_kept __attribute__((retain)) = 7;\n' > "$out/pa-sys/pa.h"
printf '#include <pa.h>\nint main(void) { return 0; }\n' > "$out/pa-sys.c"
if C_INCLUDE_PATH="$out/pa-sys" "$cc" -fsyntax-only "$out/pa-sys.c" 2>"$out/s1.err"; then fail "intake: retain in a system header (pa-sys.c) must be refused"
else pa_at "$out/pa-sys/pa.h:1:35" slice.placement-attribute && ! grep -qF "[attr.ignored]" "$out/s1.err" \
  && pass "intake: retain in a system header is refused, with no frontend warning" || fail "intake: pa-sys.c: $(head -3 "$out/s1.err")"; fi
printf 'int f(void) { goto L; L: __attribute__((retain)) return 0; }\nint main(void) { return f(); }\n' > "$out/pa-label.c"
if "$cc" -fsyntax-only "$out/pa-label.c" 2>"$out/s1.err"; then fail "intake: retain on a label (pa-label.c) must be refused"
else pa_at "$out/pa-label.c:1:41" slice.placement-attribute && ! grep -qF "[attr.ignored]" "$out/s1.err" \
  && pass "intake: retain on a label is refused, with no frontend warning" || fail "intake: pa-label.c: $(head -3 "$out/s1.err")"; fi
printf 'int x __attribute__\n#pragma clang diagnostic push\n((noinit));\nint main(void) { return x; }\n' > "$out/pa-pragma.c"
if "$cc" -fsyntax-only "$out/pa-pragma.c" 2>"$out/s1.err"; then fail "intake: noinit after an ignored pragma (pa-pragma.c) must be refused"
else pa_at "$out/pa-pragma.c:3:3" slice.placement-attribute \
  && pass "intake: noinit is refused across an ignored pragma in its group's opener" || fail "intake: pa-pragma.c: $(head -3 "$out/s1.err")"; fi
printf '#define KEEP __attribute__((retain))\nKEEP int x = 1;\nint main(void) { return x - 1; }\n' > "$out/pa-macro.c"
rm -f "$out/pa-macro.o"
if "$cc" -c "$out/pa-macro.c" -o "$out/pa-macro.o" 2>"$out/s1.err"; then fail "intake: retain through a macro (pa-macro.c) must be refused under -c"
else pa_at "$out/pa-macro.c:2:1" slice.placement-attribute && [ ! -e "$out/pa-macro.o" ] \
  && pass "intake: retain through a macro is refused under -c, and no object is written" || fail "intake: pa-macro.c: $(head -3 "$out/s1.err")"; fi
# A macro that reverses two declarations: the refusals follow the expanded tokens (retain, then noinit), not the source.
printf '#define SWAP(a, b) b a\nSWAP(int __attribute__((noinit)) p;, int __attribute__((retain)) q = 1;)\nint main(void) { return q - 1 + p; }\n' > "$out/pa-swap.c"
if "$cc" -fsyntax-only "$out/pa-swap.c" 2>"$out/s1.err"; then fail "intake: pa-swap.c must be refused"
elif [ "$(grep -E 'error: .*\[slice\.placement-attribute\]$' "$out/s1.err" | sed -E "s/.*error: the attribute '([^']*)' is outside the slice.*/\\1/" | tr '\n' ' ')" = "retain noinit " ]; then pass "intake: refusals follow the order of the expanded tokens"
else fail "intake: pa-swap.c: $(head -3 "$out/s1.err")"; fi
printf '#if __has_attribute(noinit)\n#endif\n_Thread_local int t;\nint x __attribute__((retain, section(".bank"))) = 1;\nint main(void) { return x - 1 + t; }\n' > "$out/pa-sec.c"
if "$cc" -fsyntax-only "$out/pa-sec.c" 2>"$out/s1.err"; then fail "intake: retain with section (pa-sec.c) must be refused"
else pa_at "$out/pa-sec.c:4:5" slice.attribute && pa_at "$out/pa-sec.c:4:22" slice.placement-attribute \
  && [ "$(pa_codes)" = "[slice.global] [slice.attribute] [slice.placement-attribute] [slice.placement-attribute] " ] \
  && [ "$(pa_verdict "$out/pa-sec.c")" = "outside the slice (4 reasons above)" ] \
  && [ "$(pa_n slice.placement-attribute "the preprocessor query __has_attribute(noinit) is outside the slice")" = 1 ] \
  && [ "$(pa_kinds)" = "attribute,preprocessor query," ] \
  && pass "intake: retain with section is refused with both reasons, alongside a thread-local object, and the query's after the written attribute's" || fail "intake: pa-sec.c: $(head -3 "$out/s1.err")"; fi
# A byte column, not a character one: retain starts at byte 29, character 28.
printf '/*\xc3\xa9*/ int x __attribute__((retain));\nint main(void) { return x; }\n' > "$out/pa-utf8.c"
if "$cc" -fsyntax-only "$out/pa-utf8.c" 2>"$out/s1.err"; then fail "intake: pa-utf8.c must be refused"
else pa_at "$out/pa-utf8.c:1:29" slice.placement-attribute && pass "intake: the refusal's column is a byte column" || fail "intake: pa-utf8.c: $(head -3 "$out/s1.err")"; fi
# A #line remapping gives the presumed file and line (C17 6.10.4).
printf '#line 200 "generated.c"\nint x __attribute__((retain));\nint main(void) { return x; }\n' > "$out/pa-line.c"
if "$cc" -fsyntax-only "$out/pa-line.c" 2>"$out/s1.err"; then fail "intake: pa-line.c must be refused"
else pa_at "generated.c:200:22" slice.placement-attribute && pass "intake: a #line remapping gives the refusal's presumed position" || fail "intake: pa-line.c: $(head -3 "$out/s1.err")"; fi
# Presumed lines that descend: the refusals keep token order (retain at 200, then noinit at 10).
printf '#line 200 "generated.c"\nint x __attribute__((retain));\n#line 10 "generated.c"\nint y __attribute__((noinit));\nint main(void) { return x + y; }\n' > "$out/pa-line2.c"
if "$cc" -fsyntax-only "$out/pa-line2.c" 2>"$out/s1.err"; then fail "intake: pa-line2.c must be refused"
elif [ "$(grep -E 'error: .*\[slice\.placement-attribute\]$' "$out/s1.err" | cut -d: -f1-3 | tr '\n' ' ')" = "generated.c:200:22 generated.c:10:22 " ]; then pass "intake: refusals keep token order where presumed lines descend"
else fail "intake: pa-line2.c: $(head -3 "$out/s1.err")"; fi
# An attribute written after a macro expansion on the same line keeps its
# own column.
printf '#define DECL int ordinary_var;\nDECL int x __attribute__((retain));\nint main(void) { return x; }\n' > "$out/pa-col.c"
if "$cc" -fsyntax-only "$out/pa-col.c" 2>"$out/s1.err"; then fail "intake: retain after a macro expansion (pa-col.c) must be refused"
else pa_at "$out/pa-col.c:2:27" slice.placement-attribute \
  && pass "intake: retain after a macro expansion is reported at its own column" || fail "intake: pa-col.c: $(head -3 "$out/s1.err")"; fi
# A unit gets the driver's reasons (members' alignment specifiers, the
# placement attribute, the query) when Compile.sourceCheck accepts it.
printf '#if __has_attribute(noinit)\n#endif\nstruct S { _Alignas(4) int n; };\nstruct T { _Alignas(4) int m; };\nint get(struct S *s, struct T *u) { return s->n + u->m; }\nint x __attribute__((retain));\nint main(void) { return x; }\n' > "$out/pa-mem.c"
if "$cc" -fsyntax-only "$out/pa-mem.c" 2>"$out/s1.err"; then fail "intake: retain with a member alignment specifier (pa-mem.c) must be refused"
else [ "$(pa_codes)" = "[slice.member-align] [slice.member-align] [slice.placement-attribute] [slice.placement-attribute] " ] && pa_at "$out/pa-mem.c:6:22" slice.placement-attribute \
  && [ "$(pa_verdict "$out/pa-mem.c")" = "outside the slice (4 reasons above)" ] \
  && [ "$(pa_n slice.placement-attribute "the preprocessor query __has_attribute(noinit) is outside the slice")" = 1 ] \
  && [ "$(pa_kinds)" = "attribute,preprocessor query," ] \
  && pass "intake: retain and a query (in that order) are refused alongside two member alignment specifiers" || fail "intake: pa-mem.c: $(head -3 "$out/s1.err")"; fi
# Strict C17 under -w: the reserved spelling __persistent__ is still
# refused, with no frontend warning shown.
if "$cc" -std=c17 -w -fsyntax-only "$root/tests/intake/reject/placement-persistent.c" 2>"$out/s1.err"; then fail "intake: placement-persistent.c under -std=c17 -w must be refused"
else [ "$(pa_n slice.placement-attribute "the attribute 'persistent'")" -ge 1 ] && ! grep -qF "[attr.ignored]" "$out/s1.err" \
  && pass "intake: persistent is refused under -std=c17 -w" || fail "intake: placement-persistent.c under -std=c17 -w: $(head -3 "$out/s1.err")"; fi
# A backslash-newline splice in the group does not hide retain (its
# position can be the logical line's start: the pinned frontend's
# provenance has no line per token, #458).
printf 'int x __attribute__((\\\nretain));\nint main(void) { return x; }\n' > "$out/pa-splice.c"
if "$cc" -fsyntax-only "$out/pa-splice.c" 2>"$out/s1.err"; then fail "intake: retain after a line splice (pa-splice.c) must be refused"
else [ "$(pa_n slice.placement-attribute "$out/pa-splice.c:")" = 1 ] \
  && pass "intake: retain after a line splice is refused" || fail "intake: pa-splice.c: $(head -3 "$out/s1.err")"; fi
# After a pointer declarator's '*', where the frontend keeps only
# 'aligned': 'used' on an unreferenced static function of a system header
# (which pruning would otherwise remove, though GCC emits it), and
# 'common' under -w (the frontend's warning hidden) are refused. A
# placement attribute in a unit that an earlier check refuses (a GNU case
# range) reports only that check.
mkdir -p "$out/pa-sys2"
printf 'static int * __attribute__((used)) pa_helper(void) { return 0; }\n' > "$out/pa-sys2/pa2.h"
printf '#include <pa2.h>\nint main(void) { return 0; }\n' > "$out/pa-used.c"
if C_INCLUDE_PATH="$out/pa-sys2" "$cc" -fsyntax-only "$out/pa-used.c" 2>"$out/s1.err"; then fail "intake: used after '*' in a system header (pa-used.c) must be refused"
else pa_at "$out/pa-sys2/pa2.h:1:29" slice.placement-attribute \
  && pass "intake: used after a pointer's '*' in a system header is refused" || fail "intake: pa-used.c: $(head -3 "$out/s1.err")"; fi
if "$cc" -w -fsyntax-only "$root/tests/intake/reject/placement-ptr-common.c" 2>"$out/s1.err"; then fail "intake: placement-ptr-common.c under -w must be refused"
else [ "$(pa_n slice.placement-attribute "the attribute 'common'")" -ge 1 ] && ! grep -qF "[attr.ignored]" "$out/s1.err" \
  && pass "intake: common after a pointer's '*' is refused under -w, with no frontend warning shown" || fail "intake: placement-ptr-common.c under -w: $(head -3 "$out/s1.err")"; fi
printf '#if __has_attribute(noinit)\n#endif\nint x __attribute__((retain));\nint pick(int u) { switch (u) { case 0 ... 1: return 1; default: return x; } }\nint main(void) { return pick(0) - 1; }\n' > "$out/pa-first.c"
if "$cc" -fsyntax-only "$out/pa-first.c" 2>"$out/s1.err"; then fail "intake: pa-first.c must be refused"
else [ "$(pa_codes)" = "[slice.case-range] " ] && [ "$(pa_verdict "$out/pa-first.c")" = "outside the slice (1 reason above)" ] \
  && pass "intake: an earlier refusal (a case range) is reported alone, without a recorded query's" || fail "intake: pa-first.c: $(head -3 "$out/s1.err")"; fi
# The TLS fixture's two refusals, both reported.
if "$cc" -fsyntax-only "$root/tests/intake/reject/placement-ptr-tls-model.c" 2>"$out/s1.err"; then fail "intake: placement-ptr-tls-model.c must be refused"
else [ "$(pa_n slice.placement-attribute "the attribute 'tls_model'")" = 1 ] && [ "$(pa_n slice.global "the global 'x' is thread-local")" = 1 ] \
  && case "$(pa_codes)" in "[slice.global] [slice.placement-attribute] "|"[slice.placement-attribute] [slice.global] ") true;; *) false;; esac \
  && pass "intake: placement-ptr-tls-model.c reports both the pointer attribute and the thread-local object" || fail "intake: placement-ptr-tls-model.c: $(head -3 "$out/s1.err")"; fi
printf '#if __has_attribute(noinit)\n#endif\n__attribute__((constructor)) static void init(void) {}\n__attribute__((destructor)) static void fini(void) {}\nint x __attribute__((retain));\nint main(void) { return x; }\n' > "$out/pa-ctor.c"
if "$cc" -fsyntax-only "$out/pa-ctor.c" 2>"$out/s1.err"; then fail "intake: pa-ctor.c must be refused"
else [ "$(pa_codes)" = "[unsupported.attribute] [unsupported.attribute] " ] && [ "$(pa_verdict "$out/pa-ctor.c")" = "rejected by lean-c-frontend" ] \
  && pass "intake: the frontend's two errors (an unsupported constructor and destructor) are the only refusal reasons, without a recorded query's" || fail "intake: pa-ctor.c: $(head -3 "$out/s1.err")"; fi
# A frontend error with no program (#error; a parse error): it alone is reported, not the recorded query.
printf '#if __has_attribute(noinit)\n#endif\n#error stop\nint main(void) { return 0; }\n' > "$out/pa-err1.c"
printf '#if __has_attribute(noinit)\n#endif\nint y = ;\nint main(void) { return 0; }\n' > "$out/pa-err2.c"
for t in "pa-err1:[cpp.error] " "pa-err2:[parse.expected-expression] "; do
  f=${t%%:*}
  if "$cc" -fsyntax-only "$out/$f.c" 2>"$out/s1.err"; then fail "intake: $f.c must be refused"
  else [ "$(pa_codes)" = "${t#*:}" ] && [ "$(pa_verdict "$out/$f.c")" = "rejected by lean-c-frontend" ] \
    && pass "intake: $f.c: the frontend error alone, without a recorded query's" || fail "intake: $f.c: $(head -3 "$out/s1.err")"; fi
done
# Attribute feature queries on the refused attributes, unscoped or under
# gnu:: or __gnu__:: (not another namespace), are refused (a
# guard could otherwise select, under the built-in preprocessor, a branch
# GCC does not), each with the query named; a plain __has_attribute the
# frontend answers 1, as GCC does, is not (glibc asks __has_attribute
# (__used__)). Accepted units: an identifier or an argument spelling a
# refused name, 'aligned' and a function hint after '*'.
pa_q() { # file, std, expected query text
  if "$cc" -std="$2" -fsyntax-only "$out/$1.c" 2>"$out/s1.err"; then fail "intake: $1.c (the query $3) must be refused"
  else [ "$(pa_n slice.placement-attribute "the preprocessor query $3 is outside the slice")" = 1 ] && [ "$(pa_codes)" = "[slice.placement-attribute] " ] \
    && pass "intake: $1.c, the query $3, is refused" || fail "intake: $1.c: $(head -3 "$out/s1.err")"; fi
}
printf '#if __has_attribute(noinit)\n__attribute__((noinit))\n#endif\nint x;\nint main(void) { return x; }\n' > "$out/pa-q1.c"
pa_q pa-q1 gnu17 "__has_attribute(noinit)"
printf '#if __has_c_attribute(gnu::retain)\n#define KEEP __attribute__((retain))\n#else\n#define KEEP\n#endif\nKEEP int y = 1;\nint main(void) { return y - 1; }\n' > "$out/pa-q2.c"
pa_q pa-q2 gnu17 "__has_c_attribute(gnu::retain)"
for q in "__has_cpp_attribute(section)" "__has_attribute(gnu::section)" "!__has_c_attribute(gnu::section)"; do
  n=pa-q-$(printf '%s' "$q" | tr -c 'a-z' '_')
  printf '#if %s\n# define ATTR __attribute__((section(".bank")))\n#else\n# define ATTR\n#endif\nint *ATTR x;\nint main(void) { return x == 0; }\n' "$q" > "$out/$n.c"
  pa_q "$n" c17 "${q#!}"
done
# A query-only unit whose answer GCC shares (0) is refused too: the rule covers the whole set.
printf 'int main(void) { return __has_c_attribute(retain); }\n' > "$out/pa-q3.c"
pa_q pa-q3 gnu17 "__has_c_attribute(retain)"
# A plain __has_attribute the frontend answers 0 (common) is refused; GCC 11.5 and 14 answer 1 and emit .comm.
printf '#if __has_attribute(common)\nint * __attribute__((common)) x;\n#endif\nint main(void) { return 0; }\n' > "$out/pa-q5.c"
pa_q pa-q5 gnu17 "__has_attribute(common)"
# A query and a written attribute in one unit: both are reported.
printf '#if __has_attribute(noinit)\n#endif\nint x __attribute__((retain));\nint main(void) { return x; }\n' > "$out/pa-q6.c"
if "$cc" -std=gnu17 -fsyntax-only "$out/pa-q6.c" 2>"$out/s1.err"; then fail "intake: pa-q6.c must be refused"
elif [ "$(pa_n slice.placement-attribute "the preprocessor query __has_attribute(noinit) is outside the slice")" = 1 ] && pa_at "$out/pa-q6.c:3:22" slice.placement-attribute && [ "$(pa_kinds)" = "attribute,preprocessor query," ]; then pass "intake: pa-q6.c reports the written attribute, then the query"
else fail "intake: pa-q6.c: $(head -4 "$out/s1.err")"; fi
# Each distinct full query once across the unit (two directives; two
# queries share an operator, two an operand), a macro-supplied
# __gnu__::__retain__ among them.
printf '#define R __gnu__::__retain__\n#if __has_attribute(R) || __has_cpp_attribute(noinit) || __has_attribute(R)\n#endif\n#if __has_attribute(R) || __has_attribute(noinit) || __has_cpp_attribute(retain)\n#endif\nint main(void) { return 0; }\n' > "$out/pa-q4.c"
if "$cc" -std=gnu17 -fsyntax-only "$out/pa-q4.c" 2>"$out/s1.err"; then fail "intake: pa-q4.c must be refused"
elif ok=1; for q in "__has_attribute(__gnu__::__retain__)" "__has_cpp_attribute(noinit)" "__has_attribute(noinit)" "__has_cpp_attribute(retain)"; do
    [ "$(pa_n slice.placement-attribute "the preprocessor query $q is outside the slice")" = 1 ] || ok=0; done
  [ $ok = 1 ] && [ "$(pa_n slice.placement-attribute "")" = 4 ]; then pass "intake: pa-q4.c reports each distinct query once"
else fail "intake: pa-q4.c: $(head -4 "$out/s1.err")"; fi
# Every name of the refusal set, by a scoped query (always refused), and
# the five the frontend answers 0 by a plain __has_attribute.
for n in noinit persistent retain section used common nocommon weak alias visibility tls_model gnu_inline; do
  printf '#if __has_c_attribute(gnu::%s)\n#endif\nint main(void) { return 0; }\n' "$n" > "$out/pa-qs-$n.c"
  pa_q "pa-qs-$n" gnu17 "__has_c_attribute(gnu::$n)"
done
for n in noinit persistent retain common nocommon; do
  printf '#if __has_attribute(%s)\n#endif\nint main(void) { return 0; }\n' "$n" > "$out/pa-qp-$n.c"
  pa_q "pa-qp-$n" gnu17 "__has_attribute($n)"
done
# Unscoped __has_c_attribute(section) and scoped __has_cpp_attribute(gnu::retain).
printf 'int main(void) { return __has_c_attribute(section); }\n' > "$out/pa-qc1.c"
pa_q pa-qc1 gnu17 "__has_c_attribute(section)"
printf 'int main(void) { return __has_cpp_attribute(gnu::retain); }\n' > "$out/pa-qc2.c"
pa_q pa-qc2 gnu17 "__has_cpp_attribute(gnu::retain)"
# A live #elif, a system header and a forced include: the query is in no main-file #if.
printf '#if 0\n#elif __has_attribute(noinit)\n#endif\nint main(void) { return 0; }\n' > "$out/pa-qe.c"
pa_q pa-qe gnu17 "__has_attribute(noinit)"
mkdir -p "$out/pa-qinc"
printf '#if __has_attribute(noinit)\n#endif\n' > "$out/pa-qinc/qh.h"
printf '#include <qh.h>\nint main(void) { return 0; }\n' > "$out/pa-qh.c"
printf 'int main(void) { return 0; }\n' > "$out/pa-qf.c"
if C_INCLUDE_PATH="$out/pa-qinc" "$cc" -fsyntax-only "$out/pa-qh.c" 2>"$out/s1.err"; then fail "intake: a query in a system header (pa-qh.c) must be refused"
else [ "$(pa_n slice.placement-attribute "the preprocessor query __has_attribute(noinit) is outside the slice")" = 1 ] \
  && pass "intake: a query in a system header is refused" || fail "intake: pa-qh.c: $(head -3 "$out/s1.err")"; fi
if "$cc" -include "$out/pa-qinc/qh.h" -fsyntax-only "$out/pa-qf.c" 2>"$out/s1.err"; then fail "intake: a query in a forced include (pa-qf.c) must be refused"
else [ "$(pa_n slice.placement-attribute "the preprocessor query __has_attribute(noinit) is outside the slice")" = 1 ] \
  && pass "intake: a query in a forced include is refused" || fail "intake: pa-qf.c: $(head -3 "$out/s1.err")"; fi
# The plain and the reserved spelling are distinct queries, each reported once.
printf '#if __has_attribute(noinit) || __has_attribute(__noinit__) || __has_attribute(noinit)\n#endif\nint main(void) { return 0; }\n' > "$out/pa-qsp.c"
if "$cc" -std=gnu17 -fsyntax-only "$out/pa-qsp.c" 2>"$out/s1.err"; then fail "intake: pa-qsp.c must be refused"
elif [ "$(pa_n slice.placement-attribute "the preprocessor query __has_attribute(noinit) is outside")" = 1 ] \
  && [ "$(pa_n slice.placement-attribute "the preprocessor query __has_attribute(__noinit__) is outside")" = 1 ] \
  && [ "$(pa_n slice.placement-attribute "")" = 2 ]; then pass "intake: noinit and __noinit__ queries are each refused once"
else fail "intake: pa-qsp.c: $(head -3 "$out/s1.err")"; fi
# A guard on GCC's version, which the built-in preprocessor (GNU C 4.2.1)
# skips: the written retain and the query behind it are not seen, and the
# unit is accepted (the documented boundary).
printf '#if __GNUC__ >= 11\nint x __attribute__((retain));\n#if __has_attribute(noinit)\n#endif\n#else\nint x;\n#endif\nint main(void) { return x; }\n' > "$out/pa-gv.c"
if "$cc" -std=gnu17 -fsyntax-only "$out/pa-gv.c" 2>"$out/s1.err"; then pass "intake: retain and a query behind a GCC-version guard the frontend skips are not seen"
else fail "intake: pa-gv.c must be accepted: $(head -3 "$out/s1.err")"; fi
# The seven plain __has_attribute exceptions, together, are accepted.
printf '#if __has_attribute(section) && __has_attribute(used) && __has_attribute(weak) && __has_attribute(alias) && __has_attribute(visibility) && __has_attribute(tls_model) && __has_attribute(gnu_inline)\n#else\n#error the frontend answers 1\n#endif\nint main(void) { return 0; }\n' > "$out/pa-qx.c"
if "$cc" -std=gnu17 -fsyntax-only "$out/pa-qx.c" 2>"$out/s1.err"; then pass "intake: the seven plain __has_attribute exceptions are accepted"
else fail "intake: pa-qx.c must be accepted: $(head -3 "$out/s1.err")"; fi
# An allowed query selecting a refused written attribute: the attribute is still refused, the query is not.
printf '#if __has_attribute(section)\nint * __attribute__((section(".bank"))) x;\n#else\nint *x;\n#endif\nint main(void) { return x == 0; }\n' > "$out/pa-qa.c"
if "$cc" -std=gnu17 -fsyntax-only "$out/pa-qa.c" 2>"$out/s1.err"; then fail "intake: pa-qa.c must be refused"
elif pa_at "$out/pa-qa.c:2:22" slice.placement-attribute && [ "$(pa_n slice.placement-attribute "")" = 1 ] && ! grep -qF "the preprocessor query" "$out/s1.err"; then pass "intake: an allowed query selecting section after '*': the attribute alone is refused"
else fail "intake: pa-qa.c: $(head -3 "$out/s1.err")"; fi
printf '#if 0\n#if __has_attribute(noinit)\n#endif\nint __attribute__((noinit)) z;\n#elif 1\n#elif __has_attribute(retain)\n#endif\n#define UNUSED __attribute__((retain)) __has_attribute(noinit)\n#if !__has_attribute(section) || !__has_attribute(__used__)\n#error the frontend answers 1\n#endif\n#if __has_c_attribute(project::retain) || __has_c_attribute(gnu::aligned) || __has_attribute(xxretain__) || __has_attribute(__noinitxx)\n#endif\nint one_sided __attribute__((xxretain__, __noinitxx));\nint retain;\nint g __attribute__((aligned(sizeof (retain))));\nint * __attribute__((aligned(8))) p;\nstatic int * __attribute__((noinline)) f(void) { return 0; }\nint main(void) { int a[2] = { 0, 1 }; return a[a[0]] + retain + (f() != 0) + (p != 0); }\n' > "$out/pa-ok.c"
if "$cc" -std=gnu17 -fsyntax-only "$out/pa-ok.c" 2>"$out/s1.err"; then pass "intake: names spelling a placement attribute, aligned and noinline after '*', a plain __has_attribute answered 1, queries under another namespace or on aligned, dormant queries and attributes (#if 0, a bypassed #elif, an unused macro), and one-sided underscores (xxretain__, __noinitxx) are accepted"
else fail "intake: pa-ok.c must be accepted: $(head -3 "$out/s1.err")"; fi
# Issue #48: a '%' the frontend folds (an array bound, a static
# initialiser, an enumerator, sizeof's operand) may hide an unrepresentable
# quotient (C17 6.5.5p6): every folded '%' is refused, also when its value
# is defined and also under -w (Driver/FoldedRem.lean); remainders
# evaluated at run time, and '%=', are compiled and run. The pinned
# frontend itself now refuses the overflowing ones (LLONG_MIN % -1).
printf 'long a[1 + (7L %% 3L)];\nint main(void) { return 0; }\n' > "$out/frem1.c"
printf 'long g = 1 + (7L %% 3L);\nint main(void) { return 0; }\n' > "$out/frem2.c"
printf 'enum { E = 1 + (7 %% 3) };\nint main(void) { return E; }\n' > "$out/frem3.c"
printf 'int main(void) { long a[1 + (7L %% 3L)]; a[0] = 0; return (int)a[0]; }\n' > "$out/frem4.c"
for f in frem1 frem2 frem3 frem4; do
  for w in "" "-w"; do
    if "$cc" -fsyntax-only $w "$out/$f.c" 2>"$out/s1.err"; then fail "intake: a folded remainder ($f.c) must be refused ${w:-(no -w)}"
    else grep -q "^lean-cc: $out/$f.c:1:[0-9]*: a '%' (or '%=') that the program does not evaluate at run time" "$out/s1.err" \
      && pass "intake: a folded remainder ($f.c) refused ${w:-(no -w)}" || fail "intake: folded remainder $f.c: $(head -3 "$out/s1.err")"; fi
  done
done
printf 'long a[1 + ((-9223372036854775807L - 1L) %% -1L)];\nint main(void) { return 0; }\n' > "$out/fremo1.c"
printf 'long g = 1 + ((-9223372036854775807L - 1L) %% -1L);\nint main(void) { return 0; }\n' > "$out/fremo2.c"
printf 'enum { E = 1 + ((-2147483647 - 1) %% -1) };\nint main(void) { return E; }\n' > "$out/fremo3.c"
for f in fremo1 fremo2 fremo3; do
  case $f in fremo1) why="decl.array-size-overflow" ;; *) why="a constant expression overflows" ;; esac
  if "$cc" -fsyntax-only -w "$out/$f.c" 2>"$out/s1.err"; then fail "intake: an overflowing folded remainder ($f.c) must be refused"
  else grep -q -- "$why" "$out/s1.err" \
    && pass "intake: an overflowing folded remainder ($f.c) refused ($why)" || fail "intake: $f.c: $(head -3 "$out/s1.err")"; fi
done
# PR #53, review 1: a system header's macro expanded into user code (GCC
# flags those tokens as in a system header) is checked like the user's own
# text (tests/lean/DriverTests folded_rems_sys_macro: a '%' written in a
# system header itself is not).
printf '#pragma GCC system_header\n#define FREM_N (1 + (7 %% 3))\n' > "$out/fremh.h"
printf '#include "fremh.h"\nint a[FREM_N];\nint main(void) { return 0; }\n' > "$out/frem5.c"
# The pragma makes GCC flag the expansion's tokens as a system header's
# (flag 3), which is what this test is about. Since the repin (#147) the
# frontend no longer counts the header as a system file from the pragma's
# same-file "3" marker (kim-em/lean-c-frontend#139), which this test does
# not need.
gcc -E "$out/frem5.c" | has -Fx "# 2 \"$out/frem5.c\" 3" && pass "intake: frem5.c's macro expansion is flagged as a system header's" \
  || fail "intake: frem5.c: gcc no longer flags the system-header macro's expansion (test setup)"
if "$cc" -fsyntax-only "$out/frem5.c" 2>"$out/s1.err"; then fail "intake: a folded remainder from a system-header macro (frem5.c) must be refused"
else grep -q "^lean-cc: $out/frem5.c:2:[0-9]*: a '%' (or '%=') that the program does not evaluate at run time" "$out/s1.err" \
  && pass "intake: a folded remainder from a system-header macro, expanded in user code, refused" || fail "intake: frem5.c: $(head -3 "$out/s1.err")"; fi
# PR #53, review 2: also after a nested include returns into a user header
# marked as a system header (flags "2 3"); and an overflow in a user
# initialiser that expands <stdbool.h>'s true (flagged as a system-header
# token) is still refused (Driver/Overflow.lean).
: > "$out/frem-empty.h"
printf '#pragma GCC system_header\n#include "frem-empty.h"\nint fa[1 + (7 %% 3)];\n' > "$out/fremh2.h"
printf '#include "fremh2.h"\nint main(void) { return 0; }\n' > "$out/frem6.c"
gcc -E "$out/frem6.c" | has -Fx "# 3 \"$out/fremh2.h\" 2 3" && pass "intake: frem6.c returns into fremh2.h with flags 2 3" \
  || fail "intake: frem6.c: gcc no longer returns into fremh2.h with flags 2 3 (test setup)"
if "$cc" -fsyntax-only "$out/frem6.c" 2>"$out/s1.err"; then fail "intake: a folded remainder after a nested include (frem6.c) must be refused"
else grep -q "^lean-cc: $out/fremh2.h:3:[0-9]*: a '%' (or '%=') that the program does not evaluate at run time" "$out/s1.err" \
  && pass "intake: a folded remainder in a system-marked user header after a nested include refused" || fail "intake: frem6.c: $(head -3 "$out/s1.err")"; fi
printf '#include <stdbool.h>\n_Bool b = true + 2147483647;\nint main(void) { return b; }\n' > "$out/booltrue.c"
if "$cc" -fsyntax-only -w "$out/booltrue.c" 2>"$out/s1.err"; then fail "intake: an overflow beside a system macro (booltrue.c) must be refused"
else grep -q "a constant expression overflows" "$out/s1.err" \
  && pass "intake: an overflow in a user initialiser expanding <stdbool.h>'s true refused" || fail "intake: booltrue.c: $(head -3 "$out/s1.err")"; fi
# PR #53, review 3: an overflow is refused also in user code renamed by
# #line to a system header's name, and after a line marker in the source
# that claims to enter one; the slice's glibc headers have none (the
# overflow check covers system headers too).
sb=$(printf '#include <stdbool.h>\n' | gcc -E -x c - | sed -n 's/^# 1 "\(.*stdbool.h\)" 1 3.*/\1/p' | head -1)
printf '#include <stdbool.h>\n#line 1 "%s"\nint ox = 2147483647 + 1;\nint main(void) { return 0; }\n' "$sb" > "$out/ovfline.c"
printf '# 7 "%s" 1 3 4\nint oy = 2147483647 + 1;\n# 3 "ovfmark.c" 2\nint main(void) { return 0; }\n' "$sb" > "$out/ovfmark.c"
for f in ovfline ovfmark; do
  if "$cc" -fsyntax-only -w "$out/$f.c" 2>"$out/s1.err"; then fail "intake: an overflow in user code passing for a system header ($f.c) must be refused"
  else grep -q "a constant expression overflows" "$out/s1.err" \
    && pass "intake: an overflow in user code passing for a system header ($f.c) refused" || fail "intake: $f.c: $(head -3 "$out/s1.err")"; fi
done
# PR #53, review 4: the overflow check fails closed if its second pass
# stops at an error the first did not report (tests/lean/DriverTests
# overflow_fail_closed). In a system file the frontend accepts sizeof
# (void) as a GNU extension, also under -std=c17, and the second pass,
# without that leniency, rejects it. The header is entered by a line
# marker with flags "1 3 4", and left by one naming the file as gcc is
# given it. Since the repin (#147) the frontend counts a file as a system
# file only from an entering or returning marker with flag 3 ("1 3",
# "2 3"), not from the same-file "3" marker '#pragma GCC system_header'
# makes at the pragma (kim-em/lean-c-frontend#139).
printf '# 1 "sysvoid.h" 1 3 4\n_Bool flags[sizeof(void)] = {1};\n# 2 "%s" 2\nint main(void) { return flags[0]; }\n' "$out/sysvoid.c" > "$out/sysvoid.c"
if "$cc" -std=c17 -fsyntax-only "$out/sysvoid.c" 2>"$out/s1.err"; then fail "intake: sizeof (void) in a system header (sysvoid.c, -std=c17) must be refused"
else grep -q "the check for overflowing constant expressions (C11 6.6p4) could not be completed" "$out/s1.err" \
  && pass "intake: sizeof (void) in a system header fails the overflow check closed (sysvoid.c, -std=c17)" || fail "intake: sysvoid.c: $(head -3 "$out/s1.err")"; fi
{ for h in stdio.h stdlib.h string.h limits.h stdint.h stddef.h stdbool.h inttypes.h ctype.h errno.h assert.h; do printf '#include <%s>\n' "$h"; done
  printf 'int main(void) { return 0; }\n'; } > "$out/allhdr.c"
for std in "" "-std=c17"; do
  "$cc" -fsyntax-only $std "$out/allhdr.c" 2>"$out/s1.err" \
    && pass "intake: the slice's glibc headers have no overflow or folded remainder (${std:-default})" || fail "intake: allhdr.c ${std}: $(head -3 "$out/s1.err")"
done
# PR #53, review 3: block-scope statics without an initialiser are
# zero-initialised (C17 6.7.9p10), so the driver's _Bool-initialiser
# check passes them, and since block-scope statics (#711) the unit is
# accepted; 40 sizeof
# terms in a static initialiser are checked quickly (the scan was
# exponential in them).
printf 'int f(void) { static int x; static _Bool b; static _Bool ba[3]; return x + b + ba[0]; }\nint main(void) { return f(); }\n' > "$out/bstatic.c"
"$cc" -fsyntax-only "$out/bstatic.c" 2>"$out/s1.err"; bst=$?
if [ "$bst" = 0 ] && [ ! -s "$out/s1.err" ]; then
  pass "intake: block-scope statics without an initialiser pass the _Bool-initialiser check"
else fail "intake: bstatic.c: $(head -3 "$out/s1.err")"; fi
printf 'unsigned long n = %s0;\nint main(void) { return 0; }\n' "$(for i in $(seq 40); do printf 'sizeof(int) + '; done)" > "$out/sizeofs.c"
timeout 20 "$cc" -fsyntax-only "$out/sizeofs.c" 2>"$out/s1.err" \
  && pass "intake: a static initialiser with 40 sizeof terms checked in 20 s" || fail "intake: sizeofs.c (exit $?): $(head -3 "$out/s1.err")"
# PR #53, review 1: a pointer converted to a static _Bool is folded by
# the frontend without checking its arithmetic (Driver/BoolInit.lean).
printf 'int a[2];\n_Bool flag = a + 1;\nint main(void) { return flag; }\n' > "$out/boolinit.c"
if "$cc" -fsyntax-only "$out/boolinit.c" 2>"$out/s1.err"; then fail "intake: a pointer in a static _Bool initialiser (boolinit.c) must be refused"
else grep -q "^lean-cc: $out/boolinit.c:2:14: this token of the initialiser of an integer, structure or union object with static or thread storage duration could form a pointer, or could convert a pointer to _Bool" "$out/s1.err" \
  && pass "intake: a pointer in a static _Bool initialiser refused" || fail "intake: boolinit.c: $(head -3 "$out/s1.err")"; fi
# Issue #62: a cast to a typeof type may convert to _Bool with no _Bool
# keyword (C23's typeof(true), GNU17's __typeof__ of a _Bool object);
# the fold would hide the null-pointer arithmetic. C23 is refused with C
# input, so the regression is GNU17's (the C23 spellings are checked at
# the helper level, DriverTests' bool_init_typeof). Since
# lean-c-frontend#357 the frontend refuses out-of-bounds and null
# arithmetic itself where the conversion is not the _Bool object's own,
# and an overflowing index is its const.overflow, so these use in-bounds
# addresses (DriverTests' bool_init_* keep the frontend's refusals).
printf 'int a[2]; _Bool b;\nint x = (__typeof__(b))(a + 1);\nint main(void) { return x; }\n' > "$out/booltypeof.c"
if "$cc" -std=gnu17 -fsyntax-only "$out/booltypeof.c" 2>"$out/s1.err"; then fail "intake: a pointer converted to __typeof__ of a _Bool in a static initialiser (booltypeof.c, -std=gnu17) must be refused"
else grep -q "^lean-cc: $out/booltypeof.c:2:10: this token of the initialiser of an integer, structure or union object with static or thread storage duration could form a pointer, or could convert a pointer to _Bool" "$out/s1.err" \
  && pass "intake: a pointer converted to __typeof__ of a _Bool in a static initialiser refused (-std=gnu17)" || fail "intake: booltypeof.c: $(head -3 "$out/s1.err")"; fi
# Milestone 12's RC-1 (Codex round 1 on PR #795, issue #807): an integer
# object's static initialiser names only enumeration constants, typedef
# names of integer types other than _Bool or an enumerated type, tags and
# offsetof members, and forms no pointer value outside an unevaluated
# operand (but a comma operand's string); in a unit with a scope hazard
# (BoolInit.scopeHazard) no identifier at all (ri-hazard), since
# the frontend folds pointer arithmetic, its overflow and references to
# undefined names without a check. Each form is refused at its token;
# real code's forms pass (tests/intake/accept/static-int-idents.c).
# The ri-agg cases are milestone 12's RC-1b (issue #807): a structure or
# union's integer members are scanned the same way, through designators
# and nested braces (ri-agg-tls a thread-local union's, before its
# thread-storage refusal; ri-agg-lit the earlier of a compound literal's
# object and a later member's token).
# ri-922 is issue #922's form: a name the typed initialiser keeps and the
# flat form drops (a _Bool's folded byte), which before #922 got no
# startup block (C.usedSyms took no symbol from a typed static
# initialiser), so InitExprsOK held vacuously; the scan refuses the name.
# ri-agg-922 is the same name in an overridden member of an object
# holding only integers (dropped from the typed initialiser too, c17-848-1),
# refused as every element of such an object is scanned (but a string
# literal, strElem, where no typed scalar is placed). DriverTests'
# bool_init_typed_only_refs checks that usedSyms leaves out no typed
# reference of example shapes, among them a pointer condition
# (lean-c-frontend#367 keeps it in the typed form), which RC-1b admits in
# a pointer member as the driver admits it in a pointer object:
# ri-922-cond (below) records both as admitted, #922's case; ri-922-slice
# (below) is one the slice refuses.
# ri-nested-td and ri-proto are scope-hazard units (a tag body in
# parentheses), refused by the strict scan, and refused by the ordinary
# scan too (ri-proto's P is a pointer typedef name, ri-nested-td's B a
# _Bool one): both scans refuse them; the fallback's own case is
# ri-hazard, and the typedef scan's depth fix is ri-struct-td's and
# ri-block-td's. Since lean-c-frontend#357 the frontend refuses null and
# out-of-bounds arithmetic itself, an overflowing index is its
# const.overflow, and an offsetof index outside its array is its
# expr.offsetof-bounds (#341), so these forms use zero offsets and
# in-bounds addresses and indexes, which it still folds.
for t in 'ri-null|enum { I = 0 };\nint x = (int)((char *)0 + I);|2:22' \
         'ri-ovf|enum { I = 2147483646 };\nint x = (int)(void *)(I + 1);|2:21' \
         'ri-and|extern int missing;\nint x = 0 && &missing;|2:15' \
         'ri-cond|extern int missing;\nint x = 1 ? 7 : !&missing;|2:19' \
         'ri-generic|extern int missing;\nint x = _Generic(&missing, int *: 1, default: 2);|2:19' \
         'ri-offsetof|struct S { int a[2]; };\nenum { I = 1 };\nunsigned long x = __builtin_offsetof(struct S, a[I]);|3:49' \
         'ri-nested-td|typedef _Bool Pred(struct { int key; } *), B;\nint a[2];\nint x = (B)(a + 1);|3:10' \
         'ri-td|typedef _Bool B;\nint a[2];\nint x = 1 + (B)(a + 1);|3:14' \
         'ri-td2|typedef _Bool B;\ntypedef B C;\nint a[2];\nint x = 1 + (C)(a + 1);|4:14' \
         'ri-obj|int x;\nunsigned long t = (unsigned long)&x;|2:35' \
         'ri-lit|long t = (long)(int *)0;|1:22' \
         'ri-shadow|typedef char *P;\nint f(void) { enum { P = 3 }; return P; }\nint y = (int)((P)0 + 0);|3:16' \
         'ri-proto|typedef char *P;\nint g(enum { P = 1 } k);\nint y = (int)((P)0 + 0);|3:16' \
         'ri-struct-td|typedef _Bool Pred(struct { int key; } *), B;\nint a[2];\nstruct { int m; } s = { (B)(a + 1) };|3:26' \
         'ri-block-td|typedef int T;\nint f(void) { typedef struct { int k; } S, *T; static int x = (int)((T)0 + 0); return x; }|2:70' \
         'ri-pragma|enum { I = 0 };\nint x = (int)((char *_Pragma("vendor"))0 + I);|2:39' \
         'ri-agg-null|struct { int x; } s = { (int)((char *)0 + 0) };|1:38' \
         'ri-agg-and|extern int missing;\nstruct { int x; } s[2] = { [1] = { .x = 0 && &missing } };|2:47' \
         'ri-agg-obj|int x;\nstruct S { unsigned long n; } s = { (unsigned long)&x };|2:53' \
         'ri-agg-tls|int x;\n_Thread_local union U { unsigned long n; } u = { .n = (unsigned long)&x };|2:71' \
         'ri-agg-lit|struct S {int x;};\nstruct {struct S *p; int a;} s = { &(struct S){1}, (int)((int *)0) };|2:37' \
         'ri-922|extern int a[2];\n_Bool f = a + 100;|2:11' \
         'ri-agg-922|extern int a[2];\nstruct { int x, y; } s = { .x = a + 100 != 0, .x = 1 };|2:33' \
         'ri-hazard|enum { N = 1 };\nint f(void) {\n  enum { K = sizeof(char[sizeof(enum { N = 2 })][N]) };\n  static int x = K;\n  return x;\n}|4:18'; do
  n=${t%%|*}; r=${t#*|}; body=${r%|*}; at=${r##*|}
  printf '%b\nint main(void) { return 0; }\n' "$body" > "$out/$n.c"
  if "$cc" -fsyntax-only "$out/$n.c" 2>"$out/s1.err"; then fail "intake: $n.c must be refused (driver.bool-init)"
  # The path and position as a literal prefix (a checkout path may hold
  # regex characters: Codex round 12 on PR #848), through ENVIRON, not awk
  # -v, which would read escapes in the path (round 13), then the reason.
  else P="lean-cc: $out/$n.c:$at: this token of the initialiser of an integer, structure or union object with static or thread storage duration could form a pointer" awk \
      'index($0, ENVIRON["P"]) == 1 && / \[driver\.bool-init\]$/ { f = 1 } END { exit !f }' "$out/s1.err" \
    && pass "intake: $n.c refused at $at (driver.bool-init)" || fail "intake: $n.c: $(head -3 "$out/s1.err")"; fi
done
# Issue #922's form behind the slice, not BoolInit: a pointer member's
# overflow predicate keeps `x` only in the typed initialiser (the flat
# form is a null pointer), and the full intake refuses it (slice.builtin;
# Codex round 10 on PR #848).
printf 'extern int x;\nstruct { int *p; } s = { __builtin_add_overflow_p(0, 0, x) };\nint main(void) { return 0; }\n' > "$out/ri-922-slice.c"
if "$cc" -fsyntax-only "$out/ri-922-slice.c" 2>"$out/s1.err"; then fail "intake: ri-922-slice.c must be refused (slice.builtin)"
else P="$out/ri-922-slice.c:2:50: error: the overflow predicates" awk \
    'index($0, ENVIRON["P"]) == 1 && / \[slice\.builtin\]$/ { f = 1 } END { exit !f }' "$out/s1.err" \
  && pass "intake: ri-922-slice.c refused at 2:50 (slice.builtin)" || fail "intake: ri-922-slice.c: $(head -3 "$out/s1.err")"; fi
# Issue #922's case, admitted: a pointer condition stays in the typed
# initialiser (lean-c-frontend#367) and names `a`, which the flat form
# drops. Since #922 `a`, though only declared, gets a startup block, so
# InitExprsOK reaches the misaligned conversion (C17 6.3.2.3p7) and the
# undefined behaviour is the semantics' (SemTestsR2's
# typed_only_misaligned_ub). Both forms pass the full intake, in a
# structure's pointer member and in a pointer object (Codex round 17 on
# PR #848).
for t in 'ri-922-cond|extern int a[2];\nint b;\nstruct { int *p; } s = { (int *)((char *)a + 1) ? &b : 0 };' \
         'ri-922-cond-obj|extern int a[2];\nint b;\nint *p = (int *)((char *)a + 1) ? &b : 0;'; do
  n=${t%%|*}; body=${t#*|}
  printf '%b\nint main(void) { return 0; }\n' "$body" > "$out/$n.c"
  if "$cc" -fsyntax-only "$out/$n.c" 2>"$out/s1.err"; then pass "intake: $n.c admitted (issue #922's case)"
  else fail "intake: $n.c: expected admission (issue #922's case), got: $(head -3 "$out/s1.err")"; fi
done
# The overflow gate runs before BoolInit's: a member's overflow the
# frontend reports (const.overflow) is refused as driver.overflow, not
# driver.bool-init (Codex round 17 on PR #848; the unreported companion,
# `(int)(void *)((2147483647 + 1) ? 0 : 0)`, is BoolInit's, in
# DriverTests' bool_init_comp).
printf 'struct { int x; } s = { (int)(void *)(2147483647 + 1) };\nint main(void) { return 0; }\n' > "$out/ri-agg-ovf.c"
if "$cc" -fsyntax-only "$out/ri-agg-ovf.c" 2>"$out/s1.err"; then fail "intake: ri-agg-ovf.c must be refused (driver.overflow)"
else grep -q '\[driver\.overflow\]$' "$out/s1.err" && ! grep -q 'driver\.bool-init' "$out/s1.err" \
  && pass "intake: ri-agg-ovf.c refused as driver.overflow, before BoolInit" || fail "intake: ri-agg-ovf.c: $(head -3 "$out/s1.err")"; fi
# The folded-remainder gate runs before BoolInit's (Driver/BoolInit.lean's
# module doc): a member initialiser failing both is refused as
# driver.folded-rem, at its `%` (Codex round 12 on PR #848).
printf 'struct { int i; } s = { sizeof((_Bool)1) + 7 %% 3 };\nint main(void) { return 0; }\n' > "$out/ri-agg-rem.c"
if "$cc" -fsyntax-only "$out/ri-agg-rem.c" 2>"$out/s1.err"; then fail "intake: ri-agg-rem.c must be refused (driver.folded-rem)"
else P="lean-cc: $out/ri-agg-rem.c:1:46: a '%' (or '%=') that the program does not evaluate at run time" awk \
    'index($0, ENVIRON["P"]) == 1 && / \[driver\.folded-rem\]$/ { f = 1 } END { exit !f }' "$out/s1.err" \
  && ! grep -q 'driver\.bool-init' "$out/s1.err" \
  && pass "intake: ri-agg-rem.c refused at 1:46 as driver.folded-rem, before BoolInit" || fail "intake: ri-agg-rem.c: $(head -3 "$out/s1.err")"; fi
# The edition (docs/DRIVER.md, *Dialect*): C23 is refused with C input by
# -c, -E, -M, -MM and -fsyntax-only, given directly, with -Wp, and with
# -Xpreprocessor (the separate-link replay is tested at the helper
# level, DriverTests; the AST record of a C99 object and its
# --check-ast-record are CLI tests in tests/driver/ast-record.sh); a
# C23-looking operand of a forwarded option is no dialect; a C99
# compile succeeds.
printf 'int main(void) { return 0; }\n' > "$out/ed.c"
ed_ok=1
for a in "-std=c23 -c" "-std=gnu2x -E" "-std=c2x -M" "-std=gnu23 -MM" "-Wp,-std=c23 -E" "-Xpreprocessor -std=c2x -M" "-std=c23 -fsyntax-only"; do
  # shellcheck disable=SC2086
  if "$cc" $a "$out/ed.c" -o "$out/ed.out" 2>"$out/ed.err" || ! grep -q "is not supported with C input: lean-cc implements the C99 and C17 editions of C" "$out/ed.err"; then
    ed_ok=0; fail "edition: '$a' with C input must be refused as C23: $(head -2 "$out/ed.err")"
  fi
done
if [ $ed_ok = 1 ] && "$cc" -M -Wp,-MT,-std=c23 "$out/ed.c" > "$out/ed.d" 2>"$out/ed.err" && grep -q '^-std=c23:' "$out/ed.d" \
   && "$cc" -std=c99 -c "$out/ed.c" -o "$out/ed.o" 2>>"$out/ed.err"; then
  pass "edition: C23 refused with C input for -c, -E, -M, -MM, -fsyntax-only and forwarded dialects; -MT's operand -std=c23 is a target; -std=c99 compiles"
elif [ $ed_ok = 1 ]; then fail "edition: the forwarded operand or the C99 compile: $(head -3 "$out/ed.err")"; fi
# <threads.h> in a C99 unit (decision 70(b); docs/DRIVER.md, *`<threads.h>`
# in a C99 unit*). A user's own threads.h found through -I, whose
# declaration the source needs, is not the system header and is accepted
# under -std=c99 on any host, also when it calls itself a system header
# and includes one (`#pragma GCC system_header`, then <stddef.h>), and
# when found through C_INCLUDE_PATH (a system directory to GCC, not one
# of the probed ones). Here and below CPATH, C_INCLUDE_PATH and the
# dependency-output variables are unset (`thr_env`) unless a test sets
# one, so that no user directory joins the host's search list and no
# dependency output is requested by the environment.
thr_env() { env -u CPATH -u C_INCLUDE_PATH -u DEPENDENCIES_OUTPUT -u SUNPRO_DEPENDENCIES "$@"; }
thr_cc() { thr_env "$cc" "$@"; }
mkdir -p "$out/thr-inc"
printf '#pragma GCC system_header\n#include <stddef.h>\ntypedef int thr_local_t;\n' > "$out/thr-inc/threads.h"
printf '#include <threads.h>\nthr_local_t thr_x;\nint main(void) { return thr_x; }\n' > "$out/thr-own.c"
if thr_cc -std=c99 -I"$out/thr-inc" -c "$out/thr-own.c" -o "$out/thr-own.o" 2>"$out/thr.err" \
   && thr_env C_INCLUDE_PATH="$out/thr-inc" "$cc" -std=c99 -c "$out/thr-own.c" -o "$out/thr-own.o" 2>>"$out/thr.err"; then
  pass "edition: a user's own threads.h through -I or C_INCLUDE_PATH (even one calling itself a system header) is accepted in a C99 unit"
else fail "edition: a user's own threads.h through -I: $(head -3 "$out/thr.err")"; fi
# A C99 unit defining and calling a function of the library's name
# (static void thrd_yield(void)), and one only declaring and calling
# it, with no header: accepted.
printf 'static void thrd_yield(void) { }\nint main(void) { thrd_yield(); return 0; }\n' > "$out/thr-name.c"
printf 'void thrd_yield(void);\nint main(void) { thrd_yield(); return 0; }\n' > "$out/thr-name2.c"
if thr_cc -std=c99 -c "$out/thr-name.c" -o "$out/thr-name.o" 2>"$out/thr.err" \
   && thr_cc -std=c99 -c "$out/thr-name2.c" -o "$out/thr-name2.o" 2>>"$out/thr.err"; then
  pass "edition: a C99 unit's own thrd_yield, defined or only declared, with no header, is accepted"
else fail "edition: a C99 unit's own thrd_yield: $(head -3 "$out/thr.err")"; fi
# The system header: the first threads.h of the host's default
# `#include <...>` search list (`gcc -E -v`, the frontend's probe, with
# no dialect flag, read as the probe reads it: every entry of the list,
# framework directories aside); on a host without one the refusal cannot
# be exercised and these tests are skipped, as they are when the header
# is on a relative entry (whose spellings the assertions below do not
# derive), and a list without an entry fails. Refused by -c and -fsyntax-only under each C99 spelling, after
# the frontend's earlier diagnostics and in place of the elaborator's;
# refused however it is included and spelled; not refused when only
# named in a skipped group or looked up; accepted with its declarations
# used under -std=c11, -std=gnu17 and the default; refused by
# --check-image --c-unit and by the replay of a recorded unit too. -E,
# -M and -MM of C99 input are the host's.
printf '#include <threads.h>\nint main(void) { return 0; }\n' > "$out/thr.c"
thr_hdr=; thr_n=0
if LC_ALL=C thr_env gcc -E -v -x c /dev/null -o /dev/null 2>"$out/thr-probe.err"; then
  thr_in=0
  while IFS= read -r thr_l; do
    case $thr_l in
      "#include <...> search starts here:"*) thr_in=1 ;;
      "End of search list."*) thr_in=0 ;;
      " "*) if [ $thr_in = 1 ]; then
          thr_d=$(printf '%s' "$thr_l" | sed -e 's/^[[:space:]]*//' -e 's/[[:space:]]*$//')
          case $thr_d in *"(framework directory)"|"") ;; *)
            thr_n=$((thr_n+1))
            [ -z "$thr_hdr" ] && [ -f "$thr_d/threads.h" ] && thr_hdr="$thr_d/threads.h" ;;
          esac
        fi ;;
    esac
  done < "$out/thr-probe.err"
fi
if [ $thr_n = 0 ]; then fail "edition: the host's #include <...> search list has no entry: $(head -2 "$out/thr-probe.err")"
elif [ -z "$thr_hdr" ]; then echo "SKIP: edition: <threads.h> in C99 units: the host has no <threads.h>"
else case $thr_hdr in /*) ;; *) echo "SKIP: edition: <threads.h> in C99 units: the host's is on a relative search entry"; thr_hdr= ;; esac; fi
if [ -n "$thr_hdr" ]; then
  thr_dir=${thr_hdr%/threads.h}
  # thr_has PATH FILE [SPELLING]: FILE holds the refusal of PATH, naming
  # the header as SPELLING (by default its path).
  thr_has() { after "lean-cc: $1: " < "$2" | has -xF "<threads.h> (${3-$thr_hdr}) is not supported in a C99 unit: it is the thread support library of C11 (C11 7.26), which C99 does not have; compile with -std=c11 or -std=c17 (or gnu11, gnu17)"; }
  thr_ok=1
  for std in c99 gnu99 iso9899:1999; do
    for mode in -c -fsyntax-only; do
      if thr_cc -std=$std $mode "$out/thr.c" -o "$out/thr.o" 2>"$out/thr.err" || ! thr_has "$out/thr.c" "$out/thr.err"; then
        thr_ok=0; fail "edition: <threads.h> under -std=$std $mode must be refused: $(head -2 "$out/thr.err")"
      fi
    done
  done
  [ $thr_ok = 1 ] && pass "edition: <threads.h> refused in C99 units by -c and -fsyntax-only (c99, gnu99, iso9899:1999)"
  # Earlier diagnostics first, in order (a preprocessing warning, then a
  # parse error), the warning hidden by -w, the order otherwise kept.
  printf '#warning thr-warn\n#include <threads.h>\nint main(void) { return 0 }\n' > "$out/thr-bad.c"
  thr_cc -std=c99 -fsyntax-only "$out/thr-bad.c" 2>"$out/thr.err"; thr_rc=$?
  thr_cc -std=c99 -w -fsyntax-only "$out/thr-bad.c" 2>"$out/thr-w.err"; thr_rcw=$?
  thr_lw=$(grep -nF "thr-warn" "$out/thr.err" | head -1 | cut -d: -f1)
  thr_lp=$(grep -nF "$out/thr-bad.c:3:" "$out/thr.err" | grep -F "[parse.expected]" | head -1 | cut -d: -f1)
  thr_lr=$(grep -nF "is not supported in a C99 unit" "$out/thr.err" | head -1 | cut -d: -f1)
  thr_lpw=$(grep -nF "$out/thr-bad.c:3:" "$out/thr-w.err" | grep -F "[parse.expected]" | head -1 | cut -d: -f1)
  thr_lrw=$(grep -nF "is not supported in a C99 unit" "$out/thr-w.err" | head -1 | cut -d: -f1)
  if [ $thr_rc -ne 0 ] && [ -n "$thr_lw" ] && [ -n "$thr_lp" ] && [ -n "$thr_lr" ] && [ "$thr_lw" -lt "$thr_lp" ] && [ "$thr_lp" -lt "$thr_lr" ] \
     && thr_has "$out/thr-bad.c" "$out/thr.err" && [ $thr_rcw -ne 0 ] && ! grep -qF "thr-warn" "$out/thr-w.err" \
     && [ -n "$thr_lpw" ] && [ -n "$thr_lrw" ] && [ "$thr_lpw" -lt "$thr_lrw" ] && thr_has "$out/thr-bad.c" "$out/thr-w.err"; then
    pass "edition: the frontend's diagnostics before the <threads.h> refusal are shown, in order (-w hides the warning)"
  else fail "edition: diagnostics with the <threads.h> refusal: $(head -4 "$out/thr.err")"; fi
  # A preprocessing error after the read (#error, C17 6.10.5): shown,
  # then the refusal.
  printf '#include <threads.h>\n#error after_read\nint main(void) { return 0; }\n' > "$out/thr-err.c"
  thr_cc -std=c99 -fsyntax-only "$out/thr-err.c" 2>"$out/thr.err"; thr_rc=$?
  thr_le=$(grep -nF "after_read" "$out/thr.err" | head -1 | cut -d: -f1)
  thr_lr=$(grep -nF "is not supported in a C99 unit" "$out/thr.err" | head -1 | cut -d: -f1)
  if [ $thr_rc -ne 0 ] && grep -qF "[cpp.error]" "$out/thr.err" && [ -n "$thr_le" ] && [ -n "$thr_lr" ] && [ "$thr_le" -lt "$thr_lr" ] \
     && thr_has "$out/thr-err.c" "$out/thr.err"; then
    pass "edition: a preprocessing error after <threads.h> is read is shown before the refusal"
  else fail "edition: #error after <threads.h>: $(head -3 "$out/thr.err")"; fi
  # Before the refusal of a GNU case range (which gnu99 gives without
  # the header).
  if thr_cc -std=gnu99 -fsyntax-only "$root/tests/intake/reject/case-range.c" 2>"$out/thr.err" \
     || ! grep -qF "[slice.case-range]" "$out/thr.err"; then
    fail "edition: the gnu99 case-range control: $(head -3 "$out/thr.err")"
  elif thr_cc -std=gnu99 -fsyntax-only -include threads.h "$root/tests/intake/reject/case-range.c" 2>"$out/thr.err" \
     || ! thr_has "$root/tests/intake/reject/case-range.c" "$out/thr.err" || grep -qF "[slice.case-range]" "$out/thr.err"; then
    fail "edition: <threads.h> with a GNU case range must be refused for the header: $(head -3 "$out/thr.err")"
  else pass "edition: <threads.h> in a C99 unit is refused before a GNU case range"; fi
  # In place of the elaborator: an undeclared identifier (a unit that
  # parses) is reported in C11, at the fixture; in C99 the refusal comes
  # with neither it nor a parse diagnostic.
  printf '#include <threads.h>\nint main(void) { return thr_undeclared; }\n' > "$out/thr-und.c"
  if ! thr_cc -std=c11 -fsyntax-only "$out/thr-und.c" 2>"$out/thr.err" \
     && grep -F "$out/thr-und.c:2:" "$out/thr.err" | has -F "[expr.undeclared]" && ! grep -qF "[parse." "$out/thr.err" \
     && ! thr_cc -std=c99 -fsyntax-only "$out/thr-und.c" 2>"$out/thr.err" && thr_has "$out/thr-und.c" "$out/thr.err" \
     && ! grep -qF "[expr.undeclared]" "$out/thr.err" && ! grep -qF "[parse." "$out/thr.err"; then
    pass "edition: <threads.h> is refused in a C99 unit in place of the elaborator's diagnostics"
  else fail "edition: the <threads.h> refusal and elaboration: $(head -3 "$out/thr.err")"; fi
  # However included and spelled: through another header, by -include
  # (found on the search list, and as a relative name from the header's
  # directory), by its absolute path, by a path through `.`, and with its
  # body skipped (its include guard defined; checked on the host's text,
  # else skipped).
  printf '#include <threads.h>\n' > "$out/thr-wrap.h"
  printf '#include "thr-wrap.h"\nint main(void) { return 0; }\n' > "$out/thr-wrap.c"
  printf 'int main(void) { return 0; }\n' > "$out/thr-plain.c"
  printf '#include "%s"\nint main(void) { return 0; }\n' "$thr_hdr" > "$out/thr-abs.c"
  printf '#include "%s/./threads.h"\nint main(void) { return 0; }\n' "$thr_dir" > "$out/thr-dot.c"
  printf '#define _THREADS_H 1\n#include <threads.h>\nint main(void) { return 0; }\n' > "$out/thr-skip.c"
  mkdir -p "$out/thr-ln" "$out/thr-rel"; ln -sf "$thr_hdr" "$out/thr-ln/compat.h"
  printf '#include "compat.h"\nint main(void) { return 0; }\n' > "$out/thr-ln.c"
  printf '#pragma GCC system_header\n#line 1 "%s"\ntypedef int thr_local_t;\n' "$thr_hdr" > "$out/thr-rel/threads.h"
  if thr_cc -std=c99 -c "$out/thr-wrap.c" -o "$out/thr.o" 2>"$out/thr.err" || ! thr_has "$out/thr-wrap.c" "$out/thr.err"; then
    fail "edition: <threads.h> through another header: $(head -2 "$out/thr.err")"
  elif (cd "$out" && thr_cc -std=c99 -include threads.h -c thr-plain.c -o thr.o) 2>"$out/thr.err" || ! thr_has "thr-plain.c" "$out/thr.err"; then
    fail "edition: <threads.h> by -include: $(head -2 "$out/thr.err")"
  elif (cd "$thr_dir" && thr_cc -std=c99 -include threads.h -fsyntax-only "$out/thr-plain.c") 2>"$out/thr.err" \
       || ! thr_has "$out/thr-plain.c" "$out/thr.err" "threads.h"; then
    fail "edition: <threads.h> by -include as a name relative to its directory: $(head -2 "$out/thr.err")"
  elif thr_cc -std=c99 -c "$out/thr-abs.c" -o "$out/thr.o" 2>"$out/thr.err" || ! thr_has "$out/thr-abs.c" "$out/thr.err"; then
    fail "edition: <threads.h> by its absolute path: $(head -2 "$out/thr.err")"
  elif thr_cc -std=c99 -c "$out/thr-dot.c" -o "$out/thr.o" 2>"$out/thr.err" || ! thr_has "$out/thr-dot.c" "$out/thr.err" "$thr_dir/./threads.h"; then
    fail "edition: <threads.h> by a path through '.': $(head -2 "$out/thr.err")"
  elif thr_cc -std=c99 -I"$out/thr-ln" -c "$out/thr-ln.c" -o "$out/thr.o" 2>"$out/thr.err" || ! thr_has "$out/thr-ln.c" "$out/thr.err" "$out/thr-ln/compat.h"; then
    fail "edition: <threads.h> through a symbolic link of another name: $(head -2 "$out/thr.err")"
  elif ! thr_cc -std=c99 -I"$out/thr-rel" -c "$out/thr-own.c" -o "$out/thr.o" 2>"$out/thr.err"; then
    fail "edition: a user's threads.h whose #line names the system header must be accepted: $(head -2 "$out/thr.err")"
  else pass "edition: <threads.h> refused in a C99 unit through another header, by -include (also relative), by its absolute path, through '.' and through a symbolic link; a user header naming it by #line accepted"; fi
  # The guard's control, by the built-in preprocessor: in C11 a unit
  # using thrd_t compiles, and with _THREADS_H defined first fails only
  # at the use, thrd_t not being a type name (the header's body skipped);
  # otherwise this host's header has another guard and the case is
  # skipped.
  printf '#include <threads.h>\nthrd_t thr_t0;\nint main(void) { return sizeof thr_t0 == 0; }\n' > "$out/thr-use.c"
  printf '#define _THREADS_H 1\n#include <threads.h>\nthrd_t thr_t0;\nint main(void) { return sizeof thr_t0 == 0; }\n' > "$out/thr-skipuse.c"
  if ! thr_cc -std=c11 -fsyntax-only "$out/thr-use.c" 2>"$out/thr.err"; then
    fail "edition: the guard control (thrd_t from <threads.h> in C11): $(head -2 "$out/thr.err")"
  elif ! thr_cc -std=c11 -fsyntax-only "$out/thr-skipuse.c" 2>"$out/thr.err" && grep -qF "is not supported in a C99 unit" "$out/thr.err"; then
    fail "edition: the guard control in C11 was refused for <threads.h>: $(head -2 "$out/thr.err")"
  elif thr_cc -std=c11 -fsyntax-only "$out/thr-skipuse.c" 2>"$out/thr.err" \
       || ! grep -F "$out/thr-skipuse.c:3:" "$out/thr.err" | has -F "found identifier 'thr_t0' [parse.expected]"; then
    echo "SKIP: edition: <threads.h> with its body skipped: _THREADS_H does not hide the host's thrd_t (and only it)"
  elif thr_cc -std=c99 -c "$out/thr-skip.c" -o "$out/thr.o" 2>"$out/thr.err" || ! thr_has "$out/thr-skip.c" "$out/thr.err"; then
    fail "edition: <threads.h> with its body skipped: $(head -2 "$out/thr.err")"
  else pass "edition: <threads.h> refused in a C99 unit with its body skipped"; fi
  # The header as the primary input: this check does not apply.
  if thr_cc -std=c99 -fsyntax-only -x c "$thr_hdr" 2>"$out/thr.err" && ! grep -qF "is not supported in a C99 unit" "$out/thr.err"; then
    pass "edition: <threads.h> as the primary input of a C99 check is accepted"
  else fail "edition: <threads.h> as the primary input: $(head -3 "$out/thr.err")"; fi
  # Read again by -include: refused; and with its directory named in
  # CPATH too (still a probed directory): refused.
  if thr_cc -std=c99 -fsyntax-only -include "$thr_hdr" -x c "$thr_hdr" 2>"$out/thr.err" || ! thr_has "$thr_hdr" "$out/thr.err"; then
    fail "edition: <threads.h> as the primary input and by -include must be refused: $(head -2 "$out/thr.err")"
  elif thr_env CPATH="$thr_dir" "$cc" -std=c99 -fsyntax-only "$out/thr.c" 2>"$out/thr.err" || ! thr_has "$out/thr.c" "$out/thr.err"; then
    fail "edition: <threads.h> with its directory in CPATH must be refused: $(head -2 "$out/thr.err")"
  else pass "edition: <threads.h> as the primary input and by -include, and with its directory in CPATH, refused"; fi
  # Read by the GNU resource extensions (#embed of one byte and of none,
  # a zero-limit __has_embed, a __has_embed read in the operands of one
  # with a parameter it does not support): refused in gnu99; a
  # __has_embed with a parameter it does not support answers 0 without
  # reading: accepted, its #error not reached. Read by #include_next and
  # #import: refused in c99.
  printf 'const unsigned char thr_e[] = {\n#embed <threads.h> limit(1)\n};\nint main(void) { return thr_e[0] == 0; }\n' > "$out/thr-emb.c"
  printf 'int thr_e0[] = { 1,\n#embed <threads.h> limit(0)\n};\nint main(void) { return thr_e0[0] - 1; }\n' > "$out/thr-emb0.c"
  printf '#if __has_embed(<threads.h> limit(0))\n#endif\nint main(void) { return 0; }\n' > "$out/thr-hemb.c"
  printf 'x\n' > "$out/thr-res.txt"
  printf '#if __has_embed("thr-res.txt" limit(__has_embed(<threads.h>)) vendor::unsupported)\n#endif\nint main(void) { return 0; }\n' > "$out/thr-hembn.c"
  printf '#if __has_embed(<threads.h> limit(1) vendor::unsupported)\n#error thr-hemb2-nonzero\n#endif\nint main(void) { return 0; }\n' > "$out/thr-hemb2.c"
  printf '#include_next <threads.h>\nint main(void) { return 0; }\n' > "$out/thr-next.c"
  mkdir -p "$out/thr-nx"; printf '#include_next <threads.h>\n' > "$out/thr-nx/threads.h"
  printf '#include <threads.h>\nint main(void) { return 0; }\n' > "$out/thr-nxw.c"
  printf '#import <threads.h>\nint main(void) { return 0; }\n' > "$out/thr-imp.c"
  thr_ok=1
  for thr_f in gnu99:thr-emb gnu99:thr-emb0 gnu99:thr-hemb gnu99:thr-hembn c99:thr-next c99:thr-imp; do
    thr_s=${thr_f%%:*}; thr_f=$out/${thr_f#*:}.c
    if [ ! -s "$thr_f" ] || thr_cc -std=$thr_s -fsyntax-only "$thr_f" 2>"$out/thr.err" || ! thr_has "$thr_f" "$out/thr.err"; then
      thr_ok=0; fail "edition: $(basename "$thr_f") under -std=$thr_s must be refused for <threads.h>: $(head -2 "$out/thr.err")"
    fi
  done
  if [ ! -s "$out/thr-hemb2.c" ] || ! thr_cc -std=gnu99 -fsyntax-only "$out/thr-hemb2.c" 2>"$out/thr.err"; then
    thr_ok=0; fail "edition: __has_embed(<threads.h>) with an unsupported parameter must be 0 and accepted: $(head -2 "$out/thr.err")"
  fi
  if thr_cc -std=c99 -I"$out/thr-nx" -fsyntax-only "$out/thr-nxw.c" 2>"$out/thr.err" || ! thr_has "$out/thr-nxw.c" "$out/thr.err"; then
    thr_ok=0; fail "edition: #include_next <threads.h> from a user wrapper must be refused: $(head -2 "$out/thr.err")"
  fi
  [ $thr_ok = 1 ] && pass "edition: <threads.h> read by #embed (also limit(0)), __has_embed (also nested), #include_next and #import refused; a __has_embed that does not read it is 0 and accepted"
  # Named in a skipped group, or only looked up (__has_include, whose
  # answer the unit needs): not read, accepted.
  printf '#if 0\n#include <threads.h>\n#endif\nint main(void) { return 0; }\n' > "$out/thr-if0.c"
  printf '#if __has_include(<threads.h>)\nint thr_found;\n#endif\nint main(void) { return thr_found; }\n' > "$out/thr-hi.c"
  if thr_cc -std=c99 -c "$out/thr-if0.c" -o "$out/thr.o" 2>"$out/thr.err" \
     && thr_cc -std=c99 -c "$out/thr-hi.c" -o "$out/thr.o" 2>>"$out/thr.err"; then
    pass "edition: <threads.h> named in a skipped group or only looked up is accepted in a C99 unit"
  else fail "edition: <threads.h> not read: $(head -3 "$out/thr.err")"; fi
  # Outside a C99 unit, with a declaration of the header used.
  if thr_cc -std=c11 -c "$out/thr-use.c" -o "$out/thr11.o" 2>"$out/thr.err" \
     && thr_cc -std=gnu17 -c "$out/thr-use.c" -o "$out/thr17.o" 2>>"$out/thr.err" \
     && thr_cc -c "$out/thr-use.c" -o "$out/thrd.o" 2>>"$out/thr.err"; then
    pass "edition: <threads.h> accepted, its thrd_t used, under -std=c11, -std=gnu17 and the default"
  else fail "edition: <threads.h> outside a C99 unit: $(head -3 "$out/thr.err")"; fi
  # The host's -E (the header's line markers in its text), -M (the rule
  # of thr.o lists the header) and -MM (read as -M, so it lists thr.c and
  # the header too: lean-cc's -MM lists system headers, docs/DRIVER.md),
  # the rules' prerequisites decoded (`thr_deps`: continuation lines
  # joined, the target dropped, split at unescaped spaces, `\ `, `\#`
  # and `$$` decoded).
  thr_deps() { sed -e ':a' -e '/\\$/{N;s/\\\n//;ba' -e '}' "$1" | sed -e 's/^[^:]*: *//' -e 's/\\ /\x01/g' -e 's/\\#/#/g' -e 's/\$\$/$/g' \
    | tr -s ' \t' '\n\n' | tr '\001' ' ' | sed '/^$/d' > "$2"; }
  if thr_cc -std=c99 -E "$out/thr.c" -o "$out/thr.i" 2>"$out/thr.err" && grep -qF "\"$thr_hdr\"" "$out/thr.i" \
     && thr_cc -std=c99 -M "$out/thr.c" > "$out/thr.d" 2>>"$out/thr.err" && grep -q '^thr\.o:' "$out/thr.d" \
     && thr_deps "$out/thr.d" "$out/thr.dl" && grep -qxF "$thr_hdr" "$out/thr.dl" \
     && thr_cc -std=c99 -MM "$out/thr.c" > "$out/thr.dd" 2>>"$out/thr.err" && grep -q '^thr\.o:' "$out/thr.dd" \
     && thr_deps "$out/thr.dd" "$out/thr.ddl" && grep -qxF "$out/thr.c" "$out/thr.ddl" && grep -qxF "$thr_hdr" "$out/thr.ddl"; then
    pass "edition: -E, -M and -MM of C99 input with <threads.h> are the host's (its text, the header listed by both)"
  else fail "edition: -E, -M or -MM with <threads.h>: $(head -3 "$out/thr.err")"; fi
  # With a dependency file (-MD): the intake's refusal publishes neither
  # the object nor the dependency file.
  mkdir -p "$out/thr-md"; cp "$out/thr.c" "$out/thr-md/m.c"
  if ! thr_cc -std=c99 -c -MD "$out/thr-md/m.c" -o "$out/thr-md/m.o" 2>"$out/thr.err" && thr_has "$out/thr-md/m.c" "$out/thr.err" \
     && [ ! -e "$out/thr-md/m.o" ] && [ ! -e "$out/thr-md/m.d" ]; then
    pass "edition: -c -MD refuses <threads.h> in a C99 unit, publishing neither object nor dependency file"
  else fail "edition: -c -MD with <threads.h> under -std=c99: $(head -3 "$out/thr.err"; ls "$out/thr-md")"; fi
  if thr_cc "$out/thr.c" -o "$out/thr-app" 2>"$out/thr.err" \
     && ! thr_cc --check-image="$out/thr-app" --c-unit="$out/thr.c" -std=c99 2>"$out/thr.err" && thr_has "$out/thr.c" "$out/thr.err"; then
    pass "edition: --check-image --c-unit refuses <threads.h> in a C99 unit"
  else fail "edition: --check-image --c-unit with <threads.h> under -std=c99: $(head -3 "$out/thr.err")"; fi
  mkdir -p "$out/thr-rp"; printf 'int main(void) { return 0; }\n' > "$out/thr-rp/r.c"
  if thr_cc -std=c99 -c "$out/thr-rp/r.c" -o "$out/thr-rp/r.o" 2>"$out/thr.err"; then
    printf '#include <threads.h>\nint main(void) { return 0; }\n' > "$out/thr-rp/r.c"
    if ! thr_cc -fvcc-require-image-check "$out/thr-rp/r.o" -o "$out/thr-rp/app" 2>"$out/thr.err" \
       && grep -qF "cannot be recompiled" "$out/thr.err" && grep -qF "<threads.h> ($thr_hdr) is not supported in a C99 unit" "$out/thr.err"; then
      pass "edition: the replay of a recorded C99 unit refuses <threads.h> added to its source"
    else fail "edition: the replay of a recorded C99 unit with <threads.h>: $(head -3 "$out/thr.err")"; fi
  else fail "edition: the C99 unit to replay: $(head -3 "$out/thr.err")"; fi
fi
# The same through a static structure's member (its initialiser is folded
# member by member, Driver/BoolInit.lean, compInitBad).
printf 'int a[2];\nstruct s { int x; } g = { (_Bool)(a + 1) };\nint main(void) { return g.x; }\n' > "$out/boolinit-s.c"
if "$cc" -fsyntax-only "$out/boolinit-s.c" 2>"$out/s1.err"; then fail "intake: a cast to _Bool in a static structure's initialiser (boolinit-s.c) must be refused"
else grep -q "^lean-cc: $out/boolinit-s.c:2:[0-9]*: this token of the initialiser of an integer, structure or union object" "$out/s1.err" \
  && pass "intake: a cast to _Bool in a static structure's initialiser refused" || fail "intake: boolinit-s.c: $(head -3 "$out/s1.err")"; fi
printf 'int f(int a, int b) { int x = a %% b; x %%= 3; return x + (a %% 7); }\nint main(void) { return f(10, 3); }\n' > "$out/frem-ok.c"
rm -f "$out/frem-ok"
if "$cc" "$out/frem-ok.c" -o "$out/frem-ok" 2>"$out/s1.err" && [ ! -s "$out/s1.err" ]; then
  "$out/frem-ok"; rc=$?
  [ "$rc" -eq 4 ] && pass "intake: remainders evaluated at run time are compiled" || fail "intake: run-time remainders (exit $rc)"
else fail "intake: run-time remainders not compiled cleanly: $(head -3 "$out/s1.err")"; fi
# -fsyntax-only and compilation make one decision (Compile.sourceCheck,
# Main.sourceCheck_ok_iff): a Names rejection is reported by both, with
# the same reason at the same position.
"$cc" -fsyntax-only "$s1/reject/names1.c" 2>"$out/n1s.err"; "$cc" -S "$s1/reject/names1.c" -o "$out/n1.s" 2>"$out/n1c.err"
if grep -F "[names.symbol]" "$out/n1s.err" > "$out/n1s.ids" && grep -F "[names.symbol]" "$out/n1c.err" > "$out/n1c.ids" \
   && cmp -s "$out/n1s.ids" "$out/n1c.ids" && [ ! -e "$out/n1.s" ]; then pass "intake: -fsyntax-only and -S agree on a Names rejection"
else fail "intake: Names rejection: syntax-only $(head -2 "$out/n1s.err") / -S $(head -2 "$out/n1c.err")"; fi
# Every input is checked, and the run fails if one is rejected: a
# rejection first and last, around an accepted input, each reported.
if "$cc" -fsyntax-only "$s1/reject/names1.c" "$s1/accept/control.c" "$s1/reject/long-double.c" 2>"$out/s1.err"; then fail "intake: mixed inputs must fail"
else grep -q "2 of 3 C inputs rejected" "$out/s1.err" && grep -q "names1\.c:[0-9]*:[0-9]*: .*\[names\.symbol\]" "$out/s1.err" \
  && grep -q "long-double\.c:[0-9]*:[0-9]*: .*\[slice\.type\]" "$out/s1.err" \
  && pass "intake: every input is checked" || fail "intake: mixed inputs: $(tail -3 "$out/s1.err")"; fi
# And a rejection in the middle, between accepted inputs.
if "$cc" -fsyntax-only "$s1/accept/control.c" "$s1/reject/names1.c" "$s1/accept/control.c" 2>"$out/s1.err"; then fail "intake: a rejected middle input must fail"
else grep -q "1 of 3 C inputs rejected" "$out/s1.err" && grep -q "names1\.c:[0-9]*:[0-9]*: .*\[names\.symbol\]" "$out/s1.err" \
  && pass "intake: a rejected middle input is checked" || fail "intake: rejected middle input: $(tail -3 "$out/s1.err")"; fi
# A rejected program also stops -c, before code generation.
if "$cc" -c "$s1/reject/long-double.c" -o "$out/long-double.o" 2>"$out/s1.err"; then fail "intake: -c on a rejected program must fail"
else grep -qF "[slice.type]" "$out/s1.err" && [ ! -e "$out/long-double.o" ] && pass "intake: -c reports the rejection" || fail "intake: -c rejection"; fi
# A unit outside Bounds (more than 22 parameters, which `lower` rejects,
# CompileError.rejected) gets its reason and a non-zero exit from -c and
# from --emit-c-unit (and from -fsyntax-only, reject/many-params.c); no
# object is written.
printf 'int f(int a0, int a1, int a2, int a3, int a4, int a5, int a6, int a7, int a8, int a9, int a10, int a11, int a12, int a13, int a14, int a15, int a16, int a17, int a18, int a19, int a20, int a21, int a22) { return a0; }\n' > "$out/many23.c"
if "$cc" -c "$out/many23.c" -o "$out/many23.o" 2>"$out/s1.err"; then fail "compile: a 23-parameter function must be rejected"
else grep -q "many23.c:1:.*\[bounds.params\]" "$out/s1.err" && grep -q "lean-cc: .*many23.c: outside the slice (1 reason above)" "$out/s1.err" \
  && [ ! -e "$out/many23.o" ] && pass "compile: compileUnit's rejection (bounds.params) is reported, no object" \
  || fail "compile: bounds.params rejection: $(head -3 "$out/s1.err")"; fi
rm -f "$out/many23.s"
"$cc" --emit-c-unit="$out/many23.c" -o "$out/many23.s" 2>"$out/s1.err" && fail "--emit-c-unit: a 23-parameter function must be rejected" \
  || { grep -q "\[bounds.params\]" "$out/s1.err" && [ ! -e "$out/many23.s" ] && pass "--emit-c-unit: compileUnit's rejection is reported, no assembly" || fail "--emit-c-unit rejection: $(head -3 "$out/s1.err")"; }
rm -f "$out/long-double.s"
"$cc" --emit-c-unit="$s1/reject/long-double.c" -o "$out/long-double.s" 2>"$out/s1.err" && fail "--emit-c-unit: long-double.c must be rejected" \
  || { grep -qF "[slice.type]" "$out/s1.err" && [ ! -e "$out/long-double.s" ] && pass "--emit-c-unit: an intake rejection is reported, no assembly" || fail "--emit-c-unit intake rejection: $(head -3 "$out/s1.err")"; }
# Issue #110: -S writes the text the driver's emission returns (`emitText`),
# which --emit-c-unit prints too: the -S assembly is --emit-c-unit's text
# followed by the unit's record note, and nothing else.
if "$cc" -S "$s1/accept/control.c" -o "$out/emitS.s" && "$cc" --emit-c-unit="$s1/accept/control.c" -o "$out/emitU.s"; then
  n=$(wc -c < "$out/emitU.s")
  # The standalone text carries no record of its own (Codex round 50 on
  # PR #206), so the one note is the one -S appends.
  if [ "$n" -gt 0 ] && ! grep -qF .note.vcc.unit "$out/emitU.s" && cmp -s -n "$n" "$out/emitS.s" "$out/emitU.s" \
     && tail -c +$((n + 1)) "$out/emitS.s" > "$out/emitS.note" \
     && python3 -I -c '
import re, sys
# The whole suffix: one ELF note, section .note.vcc.unit, name "VCC",
# type 1, and exactly descsz bytes of description, then the alignment,
# and nothing else (Codex round 2 on PR #206).
# newline="": a carriage return is no line break here, as for as (Codex
# round 49 on PR #206).
ls = open(sys.argv[1], newline="").read().split("\n")
head = ["", "\t.section .note.vcc.unit,\"\",@note", "\t.balign 4", "\t.long 4"]
assert ls[:4] == head, ls[:4]
# Decimal numbers as the printer writes them, no leading zero (which as
# reads as octal; Codex round 48 on PR #206).
m = re.fullmatch(r"\t\.long (0|[1-9][0-9]*)", ls[4]); assert m, ls[4]
assert ls[5:7] == ["\t.long 1", "\t.byte 86, 67, 67, 0"], ls[5:7]
assert ls[-2:] == ["\t.balign 4", ""], ls[-2:]
body = ls[7:-2]
dec = r"(0|[1-9][0-9]*)"
assert body and all(re.fullmatch(r"\t\.byte " + dec + "(, " + dec + ")*", l) for l in body), body
assert sum(l.count(",") + 1 for l in body) == int(m.group(1))
# The description is the unit record of the fixture (Codex rounds 9 and
# 10 on PR #206): NUL-terminated fields (Record.encode), the version
# first, then the source path, and the count of the trailing cpp words.
desc = bytes(int(b) for l in body for b in l.split(" ", 1)[1].split(", "))
desc.decode("utf-8")  # as UnitRecord.notesOfSection reads it (Codex round 48)
fs = desc.split(b"\0")
assert fs[-1] == b"", desc[-16:]
fs = fs[:-1]
# (vcc-unit-10: the trailing-array level is field 7, the PIE level field
# 9, the optimisation level field 10, the visibility field 11, the
# stack-clash setting field 12, the debug setting field 13, the
# compilation directory field 14, the count field 19 (after the date and
# time of translation, fields 17 and 18), then the arguments and the
# count of the debug prefix maps; Codex round 25 on PR #206, #424, #245,
# milestone 9 PR 7a, M11 D1b3a and D1b3b, S2a.)
assert fs[0] == b"vcc-unit-10", fs[:1]
import os
assert fs[1] == os.fsencode(sys.argv[3]), fs[1]
assert fs[2] == os.fsencode(os.path.realpath(sys.argv[3])), fs[2]
# The fields UnitRecord.decode requires (Codex round 45 on PR #206): the
# path, canonical path, directory and tag nonempty, -w empty or "w", and
# the PIE level 0, 1 or 2.
assert all(fs[i] for i in (1, 2, 3, 4)), fs[1:5]
assert fs[7] == b"0", fs[7]  # compiled without -fstrict-flex-arrays
assert fs[8] in (b"", b"w"), fs[8]
assert fs[9] in (b"0", b"1", b"2"), fs[9]
# A compile with no level is at -O0 (the default level).
assert fs[10] == b"O0", fs[10]
assert fs[11] == b"", fs[11]  # compiled without -fvisibility=hidden
assert fs[12] == b"", fs[12]  # compiled without -fstack-clash-protection
assert fs[13] == b"", fs[13]  # compiled without -g
assert fs[14] == b"", fs[14]  # so with no compilation directory
assert fs[3].startswith(b"/"), fs[3]  # an absolute directory (Codex round 55)
# No preprocessor arguments, so the count is exactly "0"; the tag is the
# one the anchors of the text carry (Codex round 46 on PR #206).
assert fs[17] == b"" and fs[18] == b""  # it names neither __DATE__ nor __TIME__
assert fs[19] == b"0" and fs[20] == b"0" and len(fs) == 21, fs[19:]
# The whole tag: the label of the static fib of the fixture is TAG.fib
# (Codex round 47 on PR #206).
assert b"\n" + fs[4] + b".fib:\n" in open(sys.argv[2], "rb").read(), fs[4]
assert len(fs) >= 21 and len(fs) == 21 + int(fs[19]) + 2 * int(fs[20 + int(fs[19])]), fs
# Field 5 is the FNV-1a 64 hash of the text before the note, the
# standalone emission (CUnit.recordOf; Codex round 40 on PR #206).
h = 0xcbf29ce484222325
for b in open(sys.argv[2], "rb").read():
    h = ((h ^ b) * 0x100000001b3) & 0xffffffffffffffff
assert fs[5] == b"%016x" % h, (fs[5], "%016x" % h)
' "$out/emitS.note" "$out/emitU.s" "$s1/accept/control.c" 2>"$out/emitS.why"; then
    pass "-S writes --emit-c-unit's text (emitText) and the unit's note"
  elif grep -qF .note.vcc.unit "$out/emitU.s"; then
    fail "--emit-c-unit: the standalone text carries a unit record note"
  elif [ "$n" -gt 0 ] && cmp -s -n "$n" "$out/emitS.s" "$out/emitU.s" && [ -s "$out/emitS.why" ]; then
    # The text agrees, the note does not (Codex round 47 on PR #206).
    fail "-S: the note after --emit-c-unit's text is not the unit's record: $(tail -1 "$out/emitS.why")"
  else fail "-S and --emit-c-unit differ: $(cmp "$out/emitS.s" "$out/emitU.s" 2>&1 | head -1)"; fi
else fail "-S / --emit-c-unit of control.c"; fi
# Without -o, --emit-c-unit prints the same text, and only it, on
# standard output (Codex round 13 on PR #206).
if "$cc" --emit-c-unit="$s1/accept/control.c" > "$out/emitO.s" 2>"$out/emitO.err" && [ -s "$out/emitO.s" ] \
   && cmp -s "$out/emitO.s" "$out/emitU.s"; then pass "--emit-c-unit without -o prints the text it writes with -o"
else fail "--emit-c-unit without -o: $(cmp "$out/emitO.s" "$out/emitU.s" 2>&1 | head -1)"; fi
# And with -o -, the same (Codex round 48 on PR #206).
if "$cc" --emit-c-unit="$s1/accept/control.c" -o - > "$out/emitD.s" 2>"$out/emitO.err" && [ -s "$out/emitD.s" ] \
   && cmp -s "$out/emitD.s" "$out/emitU.s"; then pass "--emit-c-unit -o - prints the text it writes with -o FILE"
else fail "--emit-c-unit -o -: $(cmp "$out/emitD.s" "$out/emitU.s" 2>&1 | head -1)"; fi
# Settings the verified backend does not carry out are refused for C input
# (-g3: -g itself is carried out since M11 D1b3a, below).
for f in -g3 -fno-omit-frame-pointer -fvisibility=protected -fno-plt; do
  rm -f "$out/cg.o"
  "$cc" $f -c "$s1/accept/control.c" -o "$out/cg.o" 2>"$out/s1.err"; r=$?
  if [ "$r" -eq 1 ] && grep -qxF "lean-cc: '$f' is not supported: the verified backend that compiles '$s1/accept/control.c' does not implement it (docs/DRIVER.md, Code-generation settings)" "$out/s1.err" && [ ! -e "$out/cg.o" ]
  then pass "compile: $f refused with C input (exit 1)"; else fail "compile: $f: exit $r, $(head -3 "$out/s1.err")"; fi
done
for f in -g -g1 -fpie -fno-pie -fomit-frame-pointer -O2 -fno-asynchronous-unwind-tables -fasynchronous-unwind-tables -fexceptions -ffunction-sections -fdata-sections -fstack-clash-protection -O3 -fvisibility=hidden; do
  rm -f "$out/cg.o"
  "$cc" $f -c "$s1/accept/control.c" -o "$out/cg.o" && [ -s "$out/cg.o" ] && pass "compile: $f accepted with C input" || fail "compile: $f with C input"
done
"$cc" -nostdlib -pie "$s1/accept/control.c" -o "$out/pie" 2>"$out/s1.err" && fail "link: -nostdlib -pie must be refused" \
  || { grep -q "'-pie' is not supported: a freestanding link" "$out/s1.err" && pass "link: -nostdlib -pie refused" || fail "link: -pie: $(head -3 "$out/s1.err")"; }
# Unit tags: file names that are not plain labels are sanitized (d-x.c,
# 9x.c), and two units of one stem in one link get distinct tags, so the
# freestanding image is checked and runs.
mkdir -p "$out/tags/sub"
printf 'static int k(void) { return 1; }\nint one(void) { return k(); }\n' > "$out/tags/d-x.c"
printf 'static int k(void) { return 2; }\nint two(void) { return k(); }\n' > "$out/tags/9x.c"
printf 'static int k(void) { return 4; }\nint four(void) { return k(); }\n' > "$out/tags/sub/9x.c"
printf 'int one(void); int two(void); int four(void);\nint main(void) { return one() + two() + four(); }\n' > "$out/tags/m.c"
"$cc" -nostdlib -fvcc-require-image-check "$out/tags/d-x.c" "$out/tags/9x.c" "$out/tags/sub/9x.c" "$out/tags/m.c" -o "$out/tags/t" 2>"$out/s1.err" \
  && { "$out/tags/t"; [ $? -eq 7 ]; } && pass "compile: sanitized and distinct unit tags; the image is checked and runs" \
  || fail "compile: unit tags: $(head -3 "$out/s1.err")"
# Preprocessor options reach the frontend: -D, -U, -I, -include.
# The header lives in its own directory, found only through -I.
mkdir -p "$out/inc"
printf '#include "t.h"\nT f(T x) { return x; }\n#ifdef BAD\n#error BAD is defined\n#endif\n' > "$out/d.c"; printf '/* empty */\n' > "$out/inc/t.h"
"$cc" -fsyntax-only -DT=int -DBAD -UBAD -I"$out/inc" "$out/d.c" 2>/dev/null && pass "intake: -D, -U and -I reach the frontend" || fail "intake: -D/-U/-I"
"$cc" -fsyntax-only -DT=int "$out/d.c" 2>/dev/null && fail "intake: without -I the header must not be found" || pass "intake: the header needs the -I path"
printf '_Static_assert(_Generic((T)0, unsigned long: 1, default: 0), "T is unsigned long");\nint g(void) { return 0; }\n' > "$out/d2.c"
"$cc" -fsyntax-only -D 'T=unsigned long' -I "$out/inc" "$out/d.c" "$out/d2.c" 2>"$out/s1.err" && pass "intake: a multi-token -D reaches the frontend whole" \
  || fail "intake: -D 'T=unsigned long': $(head -3 "$out/s1.err")"
"$cc" -fsyntax-only -D 'T=unsigned' "$out/d2.c" 2>"$out/s1.err" && fail "intake: the -D probe's type assertion must fail for T=unsigned" \
  || { grep -qE 'd2\.c:1:[0-9]+: error: static assertion failed: "T is unsigned long" \[static-assert\.failed\]' "$out/s1.err" \
       && pass "intake: the -D probe's type assertion sees the expanded type" || fail "intake: -D 'T=unsigned': $(head -3 "$out/s1.err")"; }
"$cc" -fsyntax-only -D 'T=long double' -I "$out/inc" "$out/d.c" 2>"$out/s1.err" && fail "intake: -D T=long double must be rejected" \
  || { grep -qE "d\.c:2:[0-9]+: error: the result of 'f' has type 'long double', .*\[slice\.type\]" "$out/s1.err" && pass "intake: a -D that leaves the slice is rejected" \
       || fail "intake: -D 'T=long double': $(head -3 "$out/s1.err")"; }
printf '#define T int\n' > "$out/inc.h"
"$cc" -fsyntax-only -include "$out/inc.h" -I"$out/inc" "$out/d.c" 2>/dev/null && pass "intake: -include reaches the frontend" || fail "intake: -include"
# Options and inputs the frontend path does not take are refused, not dropped.
"$cc" -fsyntax-only -isystem "$out" "$s1/accept/control.c" 2>"$out/s1.err" && fail "intake: -isystem must be refused" \
  || { grep -q "not supported with C input" "$out/s1.err" && pass "intake: unsupported preprocessor option refused" || fail "intake: -isystem message"; }
# -std= takes the frontend's dialects (PLAN.md), C99 among them; C89,
# which gcc has and the frontend does not, is refused.
# -std=c99 is taken, as the frontend's C99 (__STDC_VERSION__ 199901L),
# not dropped: the same file fails without it, on its #error.
printf '#if __STDC_VERSION__ != 199901L\n#error not C99\n#endif\nint main(void) { return 0; }\n' > "$out/c99.c"
"$cc" -fsyntax-only -std=c99 "$out/c99.c" 2>"$out/s1.err" \
  && { "$cc" -fsyntax-only "$out/c99.c" 2>"$out/c99d.err"; [ $? = 1 ]; } \
  && after "$out/c99.c:" < "$out/c99d.err" | has "^2:2: error: #error not C99 \[cpp\.error\]$" \
  && pass "intake: -std=c99 accepted, as C99 (__STDC_VERSION__ == 199901L)" || fail "intake: -std=c99: $(head -3 "$out/s1.err") / without it: $(head -3 "$out/c99d.err" 2>/dev/null)"
"$cc" -fsyntax-only -std=c89 "$s1/accept/control.c" 2>"$out/s1.err"; r=$?
[ $r = 0 ] && fail "intake: -std=c89 must be refused" \
  || { [ $r = 1 ] && grep -q "^lean-cc: unsupported dialect '-std=c89'$" "$out/s1.err" && pass "intake: a dialect the frontend lacks (-std=c89) is refused" || fail "intake: -std=c89 message: $(head -3 "$out/s1.err")"; }
"$cc" -fsyntax-only -std=c11 "$s1/accept/control.c" && pass "intake: -std=c11 accepted" || fail "intake: -std=c11"
cp "$s1/accept/control.c" "$out/pre.i"
"$cc" -c "$out/pre.i" -o "$out/pre.o" 2>"$out/s1.err" && fail "intake: .i input must be refused" \
  || { grep -q "preprocessed (.i) input is not supported" "$out/s1.err" && pass "intake: .i input refused" || fail "intake: .i message"; }
# PR 10's first review: with -fsyntax-only a .i input beside a .c one is
# refused too, not dropped unchecked.
printf 'int f(void) { return 1 +; }\n' > "$out/bad.i"
"$cc" -fsyntax-only "$s1/accept/control.c" "$out/bad.i" 2>"$out/s1.err" && fail "intake: -fsyntax-only with a .i input must fail" \
  || { grep -q "bad.i: preprocessed (.i) input is not supported" "$out/s1.err" && pass "intake: -fsyntax-only refuses a .i input beside a .c one" \
       || fail "intake: -fsyntax-only .i message: $(head -3 "$out/s1.err")"; }
# -Werror cannot be applied by the frontend, so it is refused with C input.
printf '#warning w\nint x;\n' > "$out/warn.c"
"$cc" -fsyntax-only -Werror "$out/warn.c" 2>"$out/s1.err" && fail "intake: -Werror with #warning must fail" \
  || { grep -q "'-Werror' is not supported with C input" "$out/s1.err" && pass "intake: -Werror refused with C input" \
       || fail "intake: -Werror message: $(head -3 "$out/s1.err")"; }
"$cc" -fsyntax-only -Werror=unused "$s1/accept/control.c" 2>/dev/null && fail "intake: -Werror= must be refused" \
  || pass "intake: -Werror= refused with C input"
# Milestone 5: -pthread with C input is GCC's -D_REENTRANT, before the
# command line's -D and -U (so -pthread -U_REENTRANT leaves it undefined),
# and -lpthread at the link: the program's exit status is gcc's.
printf '#ifdef _REENTRANT\nint main(void) { return _REENTRANT + 40; }\n#else\nint main(void) { return 7; }\n#endif\n' > "$out/pth.c"
for pa in "-pthread" "-pthread -U_REENTRANT" "-U_REENTRANT -pthread" "-pthread -D_REENTRANT=3" ""; do
  # shellcheck disable=SC2086
  if gcc $pa "$out/pth.c" -o "$out/pth-gcc" 2>/dev/null && "$cc" $pa "$out/pth.c" -o "$out/pth-lean" 2>"$out/s1.err"; then
    "$out/pth-gcc"; grc=$?; "$out/pth-lean"; lrc=$?
    [ "$grc" -eq "$lrc" ] && pass "intake: C with '$pa' preprocesses as gcc's (_REENTRANT: exit $lrc)" \
      || fail "intake: C with '$pa': exit $lrc, gcc's $grc"
  else fail "intake: C with '$pa' does not build: $(head -3 "$out/s1.err")"; fi
done
# With a dependency file, the frontend still checks the C source: a
# rejected program is reported as such, and no dependency file is
# published.
mkdir -p "$out/mdc"; cp "$s1/reject/long-double.c" "$out/mdc/"
if (cd "$out/mdc" && "$cc" -c -MD long-double.c 2>"$out/s1.err"); then fail "intake: -c -MD on a rejected program must fail"
else grep -qF "[slice.type]" "$out/s1.err" && [ ! -e "$out/mdc/long-double.d" ] && [ ! -e "$out/mdc/long-double.o" ] \
  && pass "intake: -c -MD reports the slice rejection, publishes nothing" || fail "intake: -c -MD: $(head -3 "$out/s1.err")"; fi
rm -f "$out/mdc/long-double.o" "$out/mdc/long-double.s" "$out/mdc/long-double.i"
if (cd "$out/mdc" && "$cc" -c -save-temps long-double.c 2>"$out/s1.err"); then fail "intake: -c -save-temps on a rejected program must fail"
else grep -qF "[slice.type]" "$out/s1.err" && [ -s "$out/mdc/long-double.i" ] && [ ! -e "$out/mdc/long-double.o" ] && [ ! -e "$out/mdc/long-double.s" ] \
  && pass "intake: -c -save-temps keeps the .i, writes no object or assembly, and reports the slice rejection" || fail "intake: -c -save-temps: $(head -3 "$out/s1.err")"; fi
cp "$s1/accept/control.c" "$out/mdc/"
if (cd "$out/mdc" && "$cc" -c -MD control.c 2>"$out/s1.err") && [ -s "$out/mdc/control.o" ] && grep -q "^control.o: control.c" "$out/mdc/control.d"; then
  pass "intake: -c -MD of an in-slice program writes the object and publishes the dependency file"
else fail "intake: -c -MD in slice: $(head -3 "$out/s1.err")"; fi
# An option the frontend does not take is refused with -c too.
"$cc" -c -isystem "$out" "$s1/accept/control.c" -o "$out/is.o" 2>"$out/s1.err" && fail "intake: -c -isystem must be refused" \
  || { grep -q "not supported with C input" "$out/s1.err" && [ ! -e "$out/is.o" ] && pass "intake: -c with an unsupported preprocessor option refused" \
       || fail "intake: -c -isystem message: $(head -3 "$out/s1.err")"; }
# -fsyntax-only writes nothing, so outputs it would owe are refused.
"$cc" -fsyntax-only -MD "$s1/accept/control.c" 2>"$out/s1.err" && fail "intake: -fsyntax-only -MD must be refused" \
  || { grep -q "'-MD' is not supported with -fsyntax-only" "$out/s1.err" && pass "intake: -fsyntax-only -MD refused" \
       || fail "intake: -fsyntax-only -MD message: $(head -3 "$out/s1.err")"; }
"$cc" -fsyntax-only -save-temps "$s1/accept/control.c" 2>"$out/s1.err" && fail "intake: -fsyntax-only -save-temps must be refused" \
  || { grep -q "'-save-temps' is not supported with -fsyntax-only" "$out/s1.err" && pass "intake: -fsyntax-only -save-temps refused" \
       || fail "intake: -fsyntax-only -save-temps message: $(head -3 "$out/s1.err")"; }
# Codex review of PR 15, round 1: the frontend's force-included feature
# header redefines __has_builtin and the like after the command line, so a
# -D or -U of them is refused rather than silently overridden.
printf '#if __has_builtin(__builtin_expect)\nint f(void) { return 0; }\n#endif\n' > "$out/hb.c"
"$cc" -fsyntax-only "$out/hb.c" && pass "intake: __has_builtin answers for the frontend" || fail "intake: __has_builtin"
for d in "-D__has_builtin(x)=0" "-U__has_feature" "-D__has_extension(x)=1" "-D__lean_cfront_has_builtin___builtin_expect=0"; do
  "$cc" -fsyntax-only "$d" "$out/hb.c" 2>"$out/s1.err" && fail "intake: $d must be refused" \
    || { grep -q "lean-c-frontend defines '.*' itself" "$out/s1.err" && pass "intake: $d refused" \
         || fail "intake: $d message: $(head -3 "$out/s1.err")"; }
done
"$cc" -fsyntax-only -U __has_builtin "$out/hb.c" 2>"$out/s1.err" && fail "intake: separate -U __has_builtin must be refused" \
  || { grep -q "'-U __has_builtin' is not supported" "$out/s1.err" && pass "intake: separate -U __has_builtin refused" \
       || fail "intake: separate -U message: $(head -3 "$out/s1.err")"; }
# Same round: an unused helper of <math.h> is removed (accept/mathh.c), but
# a used one is kept and checked: fpclassify's helper's body pragma is reported.
"$cc" -fsyntax-only "$s1/reject/fpclassify.c" 2>"$out/s1.err" && fail "intake: fpclassify must be rejected" \
  || { grep -qE "/math\.h:[0-9]+:[0-9]+: error: a #pragma in a function body \('STDC FENV_ROUND FE_DYNAMIC'\) is outside the slice \[slice\.pragma\]" "$out/s1.err" && pass "intake: a used <math.h> helper is checked" \
       || fail "intake: fpclassify helper: $(head -3 "$out/s1.err")"; }
# The lean.h unit of the kernel intake test (tests/lean/IntakeLeanHTests.lean,
# issue #933): the committed tests/lean/IntakeLeanHUnit.lean is what
# scripts/intake-lean-h.py regenerates now (with vcc-frozen-fixture, which
# it builds only when the host's headers match the module's; it checks the
# recorded inputs first). SKIP (printed with its reason) on a host whose Lean
# toolchain's headers or system headers are not those the module lists; a
# changed source, manifest or pin, or another Lean release selected by
# `lean` (whose installation's Lake builds the tool, with no variable
# selecting another Lean), fails on every host. Its output is exactly one result
# line, consistent with its status.
python3 -I "$root/scripts/intake-lean-h.py" --check > "$out/intake-lean-h.log" 2>&1; r=$?
ilh=()
if ! mapfile -t ilh < "$out/intake-lean-h.log"; then
  fail "intake: scripts/intake-lean-h.py --check (exit $r): its log $out/intake-lean-h.log cannot be read"
elif [ "${#ilh[@]}" -ne 1 ] || ! printf '%s\n' "${ilh[0]}" | cmp -s - "$out/intake-lean-h.log"; then
  fail "intake: scripts/intake-lean-h.py --check (exit $r) printed ${#ilh[@]} lines, not one terminated line: $(tail -3 "$out/intake-lean-h.log")"
else
  case "$r:${ilh[0]}" in
    "0:PASS intake-lean-h: "?*) pass "intake: ${ilh[0]#PASS }" ;;
    "0:SKIP intake-lean-h: "?*) echo "${ilh[0]}" ;;
    *) fail "intake: scripts/intake-lean-h.py --check (exit $r): ${ilh[0]}" ;;
  esac
fi
fi # intake

if area scripts; then
# --- This script's own options: --list names each area once; --only
#     selects exactly the areas it names; a malformed command line is
#     refused (exit 2). Each probe runs with --selftest-areas and
#     VCC_RUN_SH_SELFTEST=1, under which run.sh prints the areas it selects
#     and stops before touching tests/out, and either alone is refused, so
#     a parser regression cannot recurse into the suite.
all_areas=$(for e in "${area_list[@]}"; do echo "${e%%:*}"; done)
listed=$(VCC_RUN_SH_SELFTEST=1 timeout 20 "$root/tests/run.sh" --selftest-areas --list); r=$?
if [ "$r" -eq 0 ] && [ "$listed" = "$(printf '%s\n' "${area_list[@]}")" ] && [ -z "$(cut -d: -f1 <<< "$listed" | sort | uniq -d)" ]; then
  pass "run.sh: --list names each area once, in order of first appearance"
else fail "run.sh: --list: $(tr '\n' ' ' <<< "$listed")"; fi
touch "$out/selector-canary"
# Each case is its arguments separated by '|', then '=>' and the areas
# selected, comma-separated.
for good in "=>$(paste -sd, <<< "$all_areas")" "--only|driver=>driver" "--only=workflows=>workflows" \
            "--only|intake,driver=>driver,intake" "--only|abi,difftest,abi=>difftest,abi"; do
  IFS='|' read -r -d '' -a good_args < <(printf '%s' "${good%%=>*}")
  [ -n "${good%%=>*}" ] || good_args=()
  got=$(VCC_RUN_SH_SELFTEST=1 timeout 20 "$root/tests/run.sh" --selftest-areas "${good_args[@]}" 2>&1 | paste -sd, -); r=$?
  if [ "$r" -eq 0 ] && [ "$got" = "${good#*=>}" ] && [ -e "$out/selector-canary" ]; then
    pass "run.sh: '${good%%=>*}' selects ${good#*=>}"
  else fail "run.sh: '${good%%=>*}' selects '$got' (exit $r), not ${good#*=>}"; fi
done
for bad in "--only" "--only=" "--only|nope" "--only|intake," "--only=,intake" "--only|intake|--only|driver" \
           "--only|intake|--list" "--list|--only|intake" "--list|--list" "--frob" $'--only=tracker\n,intake' "--only=intake driver" \
           "--only|driver|--selftest-areas"; do
  IFS='|' read -r -d '' -a bad_args < <(printf '%s' "$bad")
  VCC_RUN_SH_SELFTEST=1 timeout 20 "$root/tests/run.sh" --selftest-areas "${bad_args[@]}" > "$out/selector.out" 2> "$out/selector.err"; r=$?
  if [ "$r" -eq 2 ] && [ ! -s "$out/selector.out" ] && [ -e "$out/selector-canary" ] && has '^run.sh: ' < "$out/selector.err"; then
    pass "run.sh: refuses $(printf '%q ' "${bad_args[@]}")before running anything"
  else fail "run.sh: $(printf '%q ' "${bad_args[@]}"): exit $r, $(head -1 "$out/selector.err")"; fi
done
# Either half of the self-test mode alone is refused: an inherited
# VCC_RUN_SH_SELFTEST, and --selftest-areas without it.
for half in env empty-env arg; do
  # With --list, which exits before tests/out is touched, so that a
  # regressed guard cannot clear this run's output or start tests.
  if [ "$half" = env ]; then VCC_RUN_SH_SELFTEST=1 timeout 20 "$root/tests/run.sh" --list > "$out/selector.out" 2> "$out/selector.err"; r=$?
  elif [ "$half" = empty-env ]; then VCC_RUN_SH_SELFTEST= timeout 20 "$root/tests/run.sh" --list > "$out/selector.out" 2> "$out/selector.err"; r=$?
  else env -u VCC_RUN_SH_SELFTEST timeout 20 "$root/tests/run.sh" --selftest-areas --list > "$out/selector.out" 2> "$out/selector.err"; r=$?; fi
  if [ "$r" -eq 2 ] && [ ! -s "$out/selector.out" ] && [ -e "$out/selector-canary" ] && has 'internal to the self-test' < "$out/selector.err"; then
    pass "run.sh: the self-test mode's $half half alone is refused"
  else fail "run.sh: the self-test mode's $half half alone: exit $r, $(head -1 "$out/selector.err")"; fi
done
# --gate: --only holds only in the gate's environment (env -i, the
# allowlist, VCC_GATE_ENV=1); without the marker, or with another
# variable, every area runs. The probes run a copy of this script in a
# scratch repository holding only it, lean-toolchain, .gitignore and a
# link, committed (a clean checkout, outside this one, whatever this
# one's state; git run with a scratch HOME, no system configuration, no
# hooks and no signing), from a fixed baseline: PATH an elan that
# reports the copy's toolchain, then /usr/bin:/bin; HOME an empty
# scratch directory. Each probe changes one thing. A setup step that
# fails is a failure, and no probe runs; the scratch is removed either way.
gate_tmp=${TMPDIR:-/var/tmp}
case $gate_tmp in /*) ;; *) gate_tmp=/var/tmp ;; esac
gate_tmp=$(cd "$gate_tmp" 2> /dev/null && pwd -P) || gate_tmp=/var/tmp
case $gate_tmp in *[!A-Za-z0-9._/+-]*) gate_tmp=/var/tmp ;; esac  # the probes' checkout path, physical, must pass --check-env's rule
case "$(realpath -m -- "$gate_tmp")/" in "$(cd "$root" && pwd -P)"/*|"$root"/*) gate_tmp=/var/tmp ;; esac
# gate_gitc DIR ARG...: git in DIR, isolated (scratch HOME, no system
# configuration, no hooks or signing); gate_git ARG...: in the probes'
# repository, quietly.
gate_gitc() { local d=$1; shift; env -i PATH=/usr/bin:/bin HOME="$gate_dir/home" GIT_CONFIG_NOSYSTEM=1 git -C "$d" \
  -c user.name=t -c user.email=t@t -c commit.gpgsign=false -c core.hooksPath=/dev/null "$@" 2> /dev/null; }
gate_git() { gate_gitc "$gate_repo" "$@" > /dev/null; }
gate_set() {
  gate_dir=$(mktemp -d "$gate_tmp/run-sh-gate.XXXXXX") && [ -d "$gate_dir" ] || { gate_dir=; return 1; }
  gate_repo=$(cd "$gate_dir" && pwd -P)/repo
  mkdir "$gate_dir/home" "$gate_dir/bad" "$gate_dir/good" "$gate_dir/fails" "$gate_dir/link" "$gate_dir/mid" "$gate_dir/badsort" \
    "$gate_dir/unlisted" "$gate_dir/chain" "$gate_dir/ext" "$gate_dir/dep" "$gate_repo" "$gate_repo/tests" \
    "$gate_repo/scripts" "$gate_repo/.cache" "$gate_repo/.lake" "$gate_repo/.lake/packages" || return 1
  cp "$root/tests/run.sh" "$gate_repo/tests/run.sh" && cp "$root/lean-toolchain" "$gate_repo/lean-toolchain" \
    && cp "$root/scripts/dep_pins.py" "$gate_repo/scripts/dep_pins.py" || return 1
  printf '/tests/out/\n/.cache/\n/.lake/\n/stray\n' > "$gate_repo/.gitignore" && printf 'a\nb\n' > "$gate_repo/lf.txt" || return 1
  printf '#!/bin/sh\n' > "$gate_dir/ext/tool" && chmod +x "$gate_dir/ext/tool" || return 1
  ln -s "$gate_dir/ext/tool" "$gate_repo/tests/hop" || return 1
  # A dependency, pinned and checked out (scripts/dep_pins.py's inputs).
  printf '' > "$gate_dir/dep/lakefile.toml" && gate_gitc "$gate_dir/dep" init -q && gate_gitc "$gate_dir/dep" add -A \
    && gate_gitc "$gate_dir/dep" commit -qm d && dep_rev=$(gate_gitc "$gate_dir/dep" rev-parse HEAD) || return 1
  gate_gitc "$gate_dir" clone -q "$gate_dir/dep" "$gate_repo/.lake/packages/Dep" || return 1
  printf '{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [{"name": "Dep", "rev": "%s", "url": "%s", "configFile": "lakefile.toml", "type": "git"}]}\n' \
    "$dep_rev" "$gate_dir/dep" > "$gate_repo/lake-manifest.json" || return 1
  gate_git init -q && gate_git add -A && gate_git commit -qm t || return 1
  tc=$(cat "$gate_repo/lean-toolchain") || return 1
  printf '#!/bin/sh\necho "%s (overridden by '"'"'%s/lean-toolchain'"'"')"\n' "$tc" "$gate_repo" > "$gate_dir/good/elan" || return 1
  printf '#!/bin/sh\necho "leanprover/lean4:v0.0.0 (overridden by '"'"'%s/lean-toolchain'"'"')"\n' "$gate_repo" > "$gate_dir/bad/elan" || return 1
  printf '#!/bin/sh\necho "%s (overridden by '"'"'%s/lean-toolchain'"'"')"\nexit 42\n' "$tc" "$gate_repo" > "$gate_dir/fails/elan" || return 1
  printf '#!/bin/sh\ncat > /dev/null\nexit 2\n' > "$gate_dir/badsort/sort" || return 1
  chmod +x "$gate_dir/good/elan" "$gate_dir/bad/elan" "$gate_dir/fails/elan" "$gate_dir/badsort/sort" || return 1
  # A link into the checkout; one in a directory searchable but not
  # listable (the scan fails, where permissions bind); one whose chain
  # passes through the checkout (tests/hop) and ends outside it; an
  # entry (via) that is a link to a directory of the checkout which links
  # on outside (.cache/pbin); a link (mid/gcc) whose target's directory
  # component (alias) is such a link.
  ln -s "$gate_repo/tests/run.sh" "$gate_dir/link/lake" && ln -s "$gate_repo/tests/run.sh" "$gate_dir/unlisted/lake" \
    && ln -s "$gate_repo/tests/hop" "$gate_dir/chain/gcc" && ln -s "$gate_dir/ext" "$gate_repo/.cache/pbin" \
    && ln -s "$gate_repo/.cache/pbin" "$gate_dir/via" && ln -s "$gate_repo/.cache/pbin" "$gate_dir/alias" \
    && ln -s "$gate_dir/alias/tool" "$gate_dir/mid/gcc" || return 1
  chmod 311 "$gate_dir/unlisted" || return 1
}
gate_unset() {
  if [ -n "$gate_dir" ]; then chmod 755 "$gate_dir/unlisted" 2> /dev/null; rm -rf -- "$gate_dir"; fi
}
gate_dir=
if ! gate_set; then
  gate_unset
  fail "run.sh --gate: the probes' scratch setup failed (under $gate_tmp)"
else
gate_base="$gate_dir/good:/usr/bin:/bin"
g_benv=(PYTHONDONTWRITEBYTECODE=1)  # the fixed environment's, in every probe but those of it
# gate_probe PATH ARG... -- VAR=VALUE...: the areas the copy's run.sh --selftest-areas --gate ARG...
# selects under env -i with that PATH, the baseline HOME and the VARs,
# comma-separated, then ":" and its exit status.
gate_probe() { local pa=$1 r; shift; local args=(); while [ "$1" != -- ]; do args+=("$1"); shift; done; shift
  r=$(env -i PATH="$pa" HOME="$gate_dir/home" "${g_benv[@]}" "$@" VCC_RUN_SH_SELFTEST=1 timeout 60 bash "$gate_repo/tests/run.sh" \
    --selftest-areas --gate "${args[@]}" 2>/dev/null | paste -sd, -; exit "${PIPESTATUS[0]}")
  echo "$r:$?"; }
gate_run() { local o=$1; shift; gate_probe "$gate_base" --only="$o" -- "$@"; }
all_areas=$(for e in "${area_list[@]}"; do echo "${e%%:*}"; done | paste -sd, -)
g_in=$(gate_run scripts VCC_GATE_ENV=1); g_benv=(); g_py=$(gate_run scripts VCC_GATE_ENV=1); g_benv=(PYTHONDONTWRITEBYTECODE=1); g_pfx=$(gate_run scripts VCC_GATE_ENV=1 PYTHONPYCACHEPREFIX=/var/tmp/x); g_nomark=$(gate_run scripts); g_extra=$(gate_run scripts VCC_GATE_ENV=1 CC_UNDER_TEST=x)
g_fn=$(gate_run scripts VCC_GATE_ENV=1 'BASH_FUNC_gcc%%=() {  command gcc "$@"; }')
g_sed=$(gate_run scripts VCC_GATE_ENV=1 'BASH_FUNC_sed%%=() {  return 1; }')
g_decl=$(gate_run scripts VCC_GATE_ENV=1 'BASH_FUNC_declare%%=() {  return 0; }')
g_odd=$(gate_run scripts VCC_GATE_ENV=1 'foo-bar=visible')
g_stale=$(gate_run not-an-area); g_bad=$(gate_run not-an-area VCC_GATE_ENV=1)
g_all="$all_areas:0"
if [ "$g_in" = scripts:0 ] && [ "$g_py" = "$g_all" ] && [ "$g_pfx" = "$g_all" ] && [ "$g_nomark" = "$g_all" ] && [ "$g_extra" = "$g_all" ] && [ "$g_fn" = "$g_all" ] \
    && [ "$g_sed" = "$g_all" ] && [ "$g_decl" = "$g_all" ] && [ "$g_odd" = "$g_all" ] && [ "$g_stale" = "$g_all" ] && [ "$g_bad" = ":2" ]; then
  pass "run.sh --gate: --only holds in the gate's environment (PYTHONDONTWRITEBYTECODE=1 in it; without it, or with a bytecode prefix, every area runs); without VCC_GATE_ENV=1, with another variable (one bash does not list too) or an exported function (one shadowing declare or sed too), every area runs (an --only list is then not read); in it, an unknown area is refused"
else fail "run.sh --gate: in [$g_in] python [$g_py] prefix [$g_pfx] no marker [$g_nomark] extra [$g_extra] function [$g_fn] sed [$g_sed] declare [$g_decl] odd name [$g_odd] stale [$g_stale] bad [$g_bad]"; fi
# Round 14 F04, F05, rounds 15-18: PATH entries, and elan (one that
# reports another toolchain, one that reports this one but fails).
g_p=; g_n=0
for pe in "tests:$gate_base" "$gate_base:" ":$gate_base" "$gate_base::/usr/bin" "$gate_repo/tests:$gate_base" "$gate_base:$gate_repo" \
    "/usr/../$gate_repo/tests:$gate_base" "$gate_base:/usr/./bin" "$gate_dir/bad:$gate_base" "$gate_dir/fails:$gate_base" \
    "$gate_base"$'\n'":rel" "${gate_repo%/*}//${gate_repo##*/}/tests/out/no-such-dir:$gate_base" "$gate_dir/link:$gate_base" \
    "/usr/lib/../bin:$gate_base" "$gate_dir/chain:$gate_base" "$gate_dir/via:$gate_base" "$gate_dir/mid:$gate_base"; do
  g_p+=" $(gate_probe "$pe" --only=scripts -- VCC_GATE_ENV=1)"; g_n=$((g_n + 1))
done
g_unl=" (the entry whose links cannot be listed skipped: its mode does not bind here)"
if ! ls "$gate_dir/unlisted" > /dev/null 2>&1; then  # the mode binds (not root)
  g_p+=" $(gate_probe "$gate_dir/unlisted:$gate_base" --only=scripts -- VCC_GATE_ENV=1)"; g_n=$((g_n + 1)); g_unl=
fi
g_want=$(for _ in $(seq "$g_n"); do printf ' %s' "$g_all"; done)
if [ "$g_p" = "$g_want" ]; then
  pass "run.sh --gate: a PATH entry relative, empty, with a . or .. component, in the checkout (also through a doubled /, or not yet made), holding a link into it or one whose chain passes through it (also through a directory component of a link target), an entry that resolves through it, one whose links cannot be listed, or a newline in PATH, or an elan that reports another toolchain here or fails: every area runs$g_unl"
else fail "run.sh --gate: PATH entries and elan: got [$g_p]"; fi
# --gate --check-env: the check alone, nothing run; 0 and the state line
# (64 hexadecimal digits) in the environment, 1 and its reason outside
# it; with --only, or without --gate, refused. The checkout: an
# untracked file, a modified one, an ignored one outside the caches, an
# assume-unchanged entry: the check fails. The state: a bench cache file,
# its mode, the cache reached through a link, and an allowlisted value
# each change it, and the same cache reached through a link from
# .cache/bench is read as it is (its state the same, not an absent
# cache's); nothing else among these changes it (the Lean selection
# probe below covers the toolchain records).
gate_ce() { local r pa=$1; shift; r=$(env -i PATH="$pa" HOME="$gate_dir/home" VCC_GATE_ENV=1 "${g_benv[@]}" "$@" VCC_RUN_SH_SELFTEST=1 \
  timeout 60 bash "${g_run:-$gate_repo/tests/run.sh}" --selftest-areas --gate --check-env 2>&1); echo "$r:$?"; }
g_hex='state=[0-9a-f]{64}:0'
g_why="run.sh --gate --check-env: not the gate's environment (VCC_GATE_ENV=1; reasons:"
g_c0=$(gate_ce "$gate_base"); g_c0b=$(gate_ce "$gate_base"); g_c1=$(gate_ce "$gate_base:")
g_c2=$(gate_probe "$gate_base" --check-env --only=scripts -- VCC_GATE_ENV=1)
g_c3=$(env -i PATH="$gate_base" HOME="$gate_dir/home" VCC_GATE_ENV=1 VCC_RUN_SH_SELFTEST=1 timeout 60 bash "$gate_repo/tests/run.sh" \
  --selftest-areas --check-env > /dev/null 2>&1; echo $?)
g_lang=$(gate_ce "$gate_base" LANG=C)
# Rounds 33-34: the Lean the checkout selects is in the state, on a PATH
# with no elan command (verified): a lean (an Elan proxy's stand-in)
# whose --print-prefix changes, a lake linked to another toolchain's, and
# a lake at the same path whose --version changes (a proxy's dispatch)
# each change the state; a lean or a lake that fails prints none.
g_sel="$gate_dir/sel" g_pp="$gate_dir/sel:/usr/bin:/bin"
if ! env -i PATH="$g_pp" sh -c 'command -v elan' > /dev/null 2>&1 && mkdir -p "$g_sel" "$gate_dir/tcA/bin" "$gate_dir/tcB/bin" \
    && printf '#!/bin/sh\nexec cat "%s/lakechoice"\n' "$gate_dir" > "$gate_dir/tcA/bin/lake" && cp "$gate_dir/tcA/bin/lake" "$gate_dir/tcB/bin/lake" \
    && printf '#!/bin/sh\nexec cat "%s/selchoice"\n' "$gate_dir" > "$g_sel/lean" && chmod +x "$g_sel/lean" "$gate_dir/tcA/bin/lake" "$gate_dir/tcB/bin/lake" \
    && ln -s "$gate_dir/tcA/bin/lake" "$g_sel/lake" && echo "$gate_dir/tcA" > "$gate_dir/selchoice" && echo "Lake A" > "$gate_dir/lakechoice"; then
  g_sl0=$(gate_ce "$g_pp"); g_sl0b=$(gate_ce "$g_pp")
  echo "$gate_dir/tcB" > "$gate_dir/selchoice"; g_sl1=$(gate_ce "$g_pp"); echo "$gate_dir/tcA" > "$gate_dir/selchoice"
  ln -sfn "$gate_dir/tcB/bin/lake" "$g_sel/lake"; g_sl2=$(gate_ce "$g_pp"); ln -sfn "$gate_dir/tcA/bin/lake" "$g_sel/lake"
  echo "Lake B" > "$gate_dir/lakechoice"; g_sl3=$(gate_ce "$g_pp")
  rm "$gate_dir/lakechoice"; g_slkf=$(gate_ce "$g_pp")
  rm "$gate_dir/selchoice"; g_slf=$(gate_ce "$g_pp")
  g_sln=$(printf '%s\n' "$g_sl0" "$g_sl1" "$g_sl2" "$g_sl3" | sort -u | wc -l)
  g_nost="run.sh --gate --check-env: the local inputs could not be read, or the state not printed:1"
  if [[ $g_sl0 =~ ^$g_hex$ ]] && [[ $g_sl1 =~ ^$g_hex$ ]] && [[ $g_sl2 =~ ^$g_hex$ ]] && [[ $g_sl3 =~ ^$g_hex$ ]] && [ "$g_sl0b" = "$g_sl0" ] \
      && [ "$g_sln" = 4 ] && [ "$g_slf" = "$g_nost" ] && [ "$g_slkf" = "$g_nost" ]; then
    pass "run.sh --gate --check-env: the state holds the Lean the checkout selects (with the same PATH and no elan command on it, another lean prefix, a lake from another toolchain, or a lake at the same path reporting another version, changes it; a lean or a lake that fails prints no state)"
  else fail "run.sh --gate --check-env: Lean selection: [$g_sl0|$g_sl0b] prefix [$g_sl1] lake link [$g_sl2] lake version [$g_sl3] failing lean [$g_slf] failing lake [$g_slkf]"; fi
  rm -r "$g_sel" "$gate_dir/tcA" "$gate_dir/tcB"
else fail "run.sh --gate --check-env: the Lean-selection fixture could not be made (or an elan is on $g_pp)"; fi
mkdir -p "$gate_repo/.cache/bench/c-testsuite" && echo x > "$gate_repo/.cache/bench/c-testsuite/a"; g_c4=$(gate_ce "$gate_base")
chmod +x "$gate_repo/.cache/bench/c-testsuite/a"; g_mode=$(gate_ce "$gate_base")
# A record replaced by a link to it: both setup steps made and the link
# verified, and the state also unlike that of the cache without the record
# (so that deletion alone cannot pass).
g_sub="(the link fixture could not be made)" g_abs=
if mv "$gate_repo/.cache/bench/c-testsuite" "$gate_dir/cts"; then
  g_abs=$(gate_ce "$gate_base")
  if ln -s "$gate_dir/cts" "$gate_repo/.cache/bench/c-testsuite" && [ -L "$gate_repo/.cache/bench/c-testsuite" ] \
      && [ "$(readlink "$gate_repo/.cache/bench/c-testsuite")" = "$gate_dir/cts" ] && [ -x "$gate_repo/.cache/bench/c-testsuite/a" ]; then
    g_sub=$(gate_ce "$gate_base")
  fi
  rm -f "$gate_repo/.cache/bench/c-testsuite"; mv "$gate_dir/cts" "$gate_repo/.cache/bench/c-testsuite"
fi
mv "$gate_repo/.cache/bench" "$gate_dir/shared-bench" && ln -s "$gate_dir/shared-bench" "$gate_repo/.cache/bench"; g_lnk=$(gate_ce "$gate_base")
rm "$gate_repo/.cache/bench"; g_c0c=$(gate_ce "$gate_base")
echo x > "$gate_repo/untracked"; g_c5=$(gate_ce "$gate_base"); rm "$gate_repo/untracked"
echo x > "$gate_repo/stray"; g_ign=$(gate_ce "$gate_base"); rm "$gate_repo/stray"
gate_git update-index --assume-unchanged lean-toolchain; g_au=$(gate_ce "$gate_base"); gate_git update-index --no-assume-unchanged lean-toolchain
# CRLF line ends under core.autocrlf=input, added: the blob is the same,
# so git's status is clean, but the file's bytes are not the commit's.
gate_git config core.autocrlf input; printf 'a\r\nb\r\n' > "$gate_repo/lf.txt"; gate_git add lf.txt; g_crlf=$(gate_ce "$gate_base")
printf 'a\nb\n' > "$gate_repo/lf.txt"; gate_git add lf.txt; gate_git config --unset core.autocrlf
g_dep=$gate_repo/.lake/packages/Dep
echo x >> "$g_dep/lakefile.toml"; g_dd=$(gate_ce "$gate_base"); gate_gitc "$g_dep" checkout -q -- lakefile.toml
gate_gitc "$g_dep" update-index --assume-unchanged lakefile.toml; g_da=$(gate_ce "$gate_base")
gate_gitc "$g_dep" update-index --no-assume-unchanged lakefile.toml
echo '{"version": "1.1.0", "packages": []}' > "$gate_repo/.lake/package-overrides.json"; g_ov=$(gate_ce "$gate_base")
rm "$gate_repo/.lake/package-overrides.json"
# An ignored file in the dependency checkout (scripts/dep_pins.py --strict).
echo 'scratch.lean' >> "$g_dep/.git/info/exclude"; echo x > "$g_dep/scratch.lean"; g_dign=$(gate_ce "$gate_base")
rm "$g_dep/scratch.lean"
# Replacement refs, in the checkout and in the dependency: a commit with
# the same tree standing in for HEAD.
g_alt=$(gate_gitc "$gate_repo" commit-tree -m alt 'HEAD^{tree}'); gate_git replace HEAD "$g_alt"; g_repl=$(gate_ce "$gate_base")
gate_git replace -d HEAD
g_alt=$(gate_gitc "$g_dep" commit-tree -m alt 'HEAD^{tree}'); gate_gitc "$g_dep" replace HEAD "$g_alt" > /dev/null
g_drepl=$(gate_ce "$gate_base"); gate_gitc "$g_dep" replace -d HEAD > /dev/null
# PYTHONDONTWRITEBYTECODE absent, empty or another value.
g_benv=(); g_nob=$(gate_ce "$gate_base"); g_nob0=$(gate_ce "$gate_base" PYTHONDONTWRITEBYTECODE=); g_nob1=$(gate_ce "$gate_base" PYTHONDONTWRITEBYTECODE=0)
g_benv=(PYTHONDONTWRITEBYTECODE=1)
# The checkout reached through a path with a blank.
ln -s "$gate_dir" "$gate_dir/sp ace"; g_sp=$(g_run="$gate_dir/sp ace/repo/tests/run.sh" gate_ce "$gate_base"); rm "$gate_dir/sp ace"
# PATH not inherited (bash then sets its own, unexported) and PATH
# inherited with that same value: different states. Bash's own PATH is
# the host's, so these two run only when it finds no elan (one the
# probes do not control); otherwise they are reported skipped.
g_tmo=$(type -P timeout); g_dpath=$(env -i /bin/bash --norc --noprofile -c 'printf %s "$PATH"')
g_pathok=1 g_pathnote=
if [ -n "$(env -i PATH="$g_dpath" /bin/bash --norc --noprofile -c 'command -v elan')" ]; then
  g_pathnote=" (the PATH-presence pair skipped: bash's default PATH finds an elan)"
else
  g_nopath=$(r=$(env -i HOME="$gate_dir/home" VCC_GATE_ENV=1 "${g_benv[@]}" VCC_RUN_SH_SELFTEST=1 "$g_tmo" 60 /bin/bash "$gate_repo/tests/run.sh" \
    --selftest-areas --gate --check-env 2>&1); echo "$r:$?")
  g_defpath=$(gate_ce "$g_dpath")
  [[ $g_nopath =~ ^$g_hex$ ]] && [[ $g_defpath =~ ^$g_hex$ ]] && [ "$g_nopath" != "$g_defpath" ] || g_pathok=0
fi
# Round 23: a FIFO in the checkout and one in the dependency checkout
# (a reader would block on either), a directory the run cannot write,
# and a newline inside an allowlisted value that spells another record.
mkfifo "$gate_repo/pipe"; g_fifo=$(gate_ce "$gate_base")
ln -s "$gate_repo" "$gate_dir/rootalias"; g_afifo=$(g_run="$gate_dir/rootalias/tests/run.sh" gate_ce "$gate_base"); rm "$gate_dir/rootalias" "$gate_repo/pipe"
mkfifo "$g_dep/scratch.lean"; g_dfifo=$(gate_ce "$gate_base"); rm "$g_dep/scratch.lean"
# Round 29: the run's own outputs (tests/out/) can hold a default ACL
# after a full run, and a FIFO after a probe stopped part way
# (separate-link's and ast-record's remove theirs once checked): allowed,
# the state that of the checkout without them. The fixture plants both.
# Each fixture verified made (a FIFO; a default ACL, where the filesystem
# takes one, else the ACL half reported skipped).
g_ownok=0 g_ownacl=" (the default-ACL half skipped: no ACL here)"
mkdir -p "$gate_repo/tests/out/r5" "$gate_repo/tests/out/acl" && mkfifo "$gate_repo/tests/out/r5/fifo" && [ -p "$gate_repo/tests/out/r5/fifo" ] && g_ownok=1
if command -v setfacl > /dev/null 2>&1 && setfacl -d -m u::r-x "$gate_repo/tests/out/acl" 2> /dev/null \
    && python3 -I -c 'import os, sys; sys.exit(0 if "system.posix_acl_default" in os.listxattr(sys.argv[1]) else 1)' "$gate_repo/tests/out/acl" 2> /dev/null; then
  g_ownacl=
fi
g_own=$(gate_ce "$gate_base"); rm -r "$gate_repo/tests/out"
[ "$g_ownok" = 1 ] || g_own="(the FIFO fixture under tests/out/ could not be made) $g_own"
g_ro=skip g_ronote=
if ! chmod a-w "$gate_repo/tests"; then g_ro="(chmod a-w on tests/ failed)"
elif [ ! -w "$gate_repo/tests" ]; then g_ro=$(gate_ce "$gate_base")  # the mode binds (not root)
else g_ronote=" (the unwritable-directory case skipped: its mode does not bind here)"; fi
chmod u+w "$gate_repo/tests"
g_benv=(); g_nl=$(gate_ce "$gate_base" LANG=$'C\nPYTHONDONTWRITEBYTECODE=1'); g_benv=(PYTHONDONTWRITEBYTECODE=1)
# Round 24: a relative HOME, a umask that takes the owner's write bit,
# and a default ACL on a directory (when setfacl is there and binds).
g_home=$(gate_ce "$gate_base" HOME=..)
g_um=$(umask 0277; gate_ce "$gate_base")
# The ACL verified set (its xattr) before sampling; skipped, and said so,
# only without setfacl or on a filesystem that takes no ACL; any other
# setup error fails.
g_acl=skip g_aclnote=
if ! command -v setfacl > /dev/null 2>&1; then g_aclnote=" (the default-ACL rejection skipped: no setfacl)"
elif g_aclerr=$(setfacl -d -m u::r-x "$gate_repo/tests" 2>&1); then
  if python3 -I -c 'import os, sys; sys.exit(0 if "system.posix_acl_default" in os.listxattr(sys.argv[1]) else 1)' "$gate_repo/tests" 2> /dev/null; then
    g_acl=$(gate_ce "$gate_base")
  else g_acl="(setfacl succeeded but the default ACL is not on tests/)"; fi
  setfacl -k "$gate_repo/tests"
elif [[ $g_aclerr == *"not supported"* ]]; then g_aclnote=" (the default-ACL rejection skipped: the filesystem takes no ACL)"
else g_acl="(setfacl failed: $g_aclerr)"; fi
# A sort that reads its input whole, then fails: no state line.
g_sort=$(gate_ce "$gate_dir/badsort:$gate_base")
echo '#' >> "$gate_repo/tests/run.sh"; g_c6=$(gate_ce "$gate_base")
gate_unset
g_states=$(printf '%s\n' "$g_c0" "$g_lang" "$g_c4" "$g_mode" | sort -u | wc -l)
if [[ $g_c0 =~ ^$g_hex$ ]] && [[ $g_lang =~ ^$g_hex$ ]] && [[ $g_c4 =~ ^$g_hex$ ]] && [[ $g_mode =~ ^$g_hex$ ]] && [[ $g_lnk =~ ^$g_hex$ ]] \
    && [ "$g_c0b" = "$g_c0" ] && [ "$g_c0c" = "$g_c0" ] && [ "$g_states" = 4 ] && [ "$g_lnk" = "$g_mode" ] && [ "$g_c2" = ":2" ] && [ "$g_c3" = 2 ] \
    && [[ $g_sub =~ ^$g_hex$ ]] && [ "$g_sub" != "$g_mode" ] && [[ $g_abs =~ ^$g_hex$ ]] && [ "$g_sub" != "$g_abs" ] && [ "$g_pathok" = 1 ] \
    && [ "$g_sort" = "run.sh --gate --check-env: the local inputs could not be read, or the state not printed:1" ] \
    && [ "$g_crlf" = "$g_why checkout:bytes-not-its-commit):1" ] \
    && [ "$g_dd" = "$g_why deps:not-the-pinned-checkouts):1" ] && [ "$g_da" = "$g_why deps:not-the-pinned-checkouts):1" ] \
    && [ "$g_ov" = "$g_why deps:not-the-pinned-checkouts):1" ] && [ "$g_dign" = "$g_ov" ] && [ "$g_drepl" = "$g_ov" ] \
    && [ "$g_repl" = "$g_why checkout:replace-refs deps:not-the-pinned-checkouts):1" ] && [ "$g_sp" = "$g_why checkout:path-characters):1" ] \
    && [ "$g_nob" = "$g_why PYTHONDONTWRITEBYTECODE:not-1):1" ] && [ "$g_nob0" = "$g_nob" ] && [ "$g_nob1" = "$g_nob" ] \
    && [ "$g_c1" = "$g_why PATH-entry:''):1" ] && [ "$g_c5" = "$g_why checkout:not-its-commit):1" ] \
    && [ "$g_ign" = "$g_why checkout:ignored-local-file:'stray'):1" ] && [ "$g_au" = "$g_why checkout:index-flags):1" ] \
    && [ "$g_fifo" = "$g_why checkout:special-file):1" ] && [ "$g_afifo" = "$g_fifo" ] && [ "$g_own" = "$g_c0" ] && [ "$g_dfifo" = "$g_ov" ] && [ "$g_nl" = "$g_nob" ] \
    && { { [ "$g_ro" = skip ] && [ -n "$g_ronote" ]; } || [ "$g_ro" = "$g_why checkout:directory-permissions):1" ]; } \
    && [ "$g_home" = "$g_why HOME:not-absolute):1" ] && [ "$g_um" = "$g_why umask:owner-bits):1" ] \
    && { { [ "$g_acl" = skip ] && [ -n "$g_aclnote" ]; } || [ "$g_acl" = "$g_why checkout:default-acl):1" ]; } \
    && [ "$g_c6" = "$g_why checkout:not-its-commit):1" ]; then
  pass "run.sh --gate --check-env: exit 0 and the local inputs' state line in the gate's environment (a bench cache file, its mode, a record replaced by a link to it, an allowlisted value, and PATH inherited rather than bash's own each change it; the cache through a link reads as itself), 1 and its reason outside it (also for an untracked, a modified or a stray ignored file, an assume-unchanged entry, bytes git's conversions call clean, a dirty dependency checkout or one with an assume-unchanged entry, a Lake package overrides file beside clean pinned checkouts, an ignored file in a dependency checkout, replacement refs in either, PYTHONDONTWRITEBYTECODE absent, empty or not 1 (also when a newline in another value spells it), a checkout path with a blank, a FIFO in the checkout (also reached through a link to it; not in the run's own tests/out/, which may hold a FIFO and a default ACL) or a dependency checkout, a directory the run cannot write, a relative HOME, a umask taking the owner's bits, a default ACL on a directory), running nothing, and no state line when a step of its digest fails; with --only, or without --gate, refused$g_pathnote$g_ownacl$g_aclnote$g_ronote"
else fail "run.sh --gate --check-env: in [$g_c0|$g_c0b|$g_c0c] lang [$g_lang] cache [$g_c4] mode [$g_mode] sub-link [$g_sub] absent [$g_abs] link [$g_lnk] out [$g_c1] untracked [$g_c5] ignored [$g_ign] assume [$g_au] crlf [$g_crlf] dep dirty [$g_dd] dep assume [$g_da] overrides [$g_ov] dep ignored [$g_dign] dep replace [$g_drepl] replace [$g_repl] no bytecode setting [$g_nob|$g_nob0|$g_nob1] blank path [$g_sp] no PATH [${g_nopath:-}] default PATH [${g_defpath:-}] sort [$g_sort] fifo [$g_fifo|$g_afifo|$g_dfifo] own outputs [$g_own] read-only [$g_ro] newline [$g_nl] home [$g_home] umask [$g_um] acl [$g_acl] modified [$g_c6] with --only [$g_c2] without --gate [$g_c3]"; fi
fi
# The blocks themselves, by the textual convention (lines that are exactly
# `if area NAME; then` and `fi # NAME`, from column 0; not shell parsing):
# each such NAME is a listed area, closed by its own line before the next
# opens, and every listed area has one. Other guard spellings (indented,
# compound, in a substitution) are not read here: the runner's own guard
# stops a run that reaches one naming an unlisted area.
IFS= read -r -d '' blocks_py <<'PY' || true
import re, sys
open_, bad, seen, order = None, [], set(), []
for n, l in enumerate(open(sys.argv[1]), 1):
    m = re.match(r"if area ([a-z-]+); then$", l)
    if m:
        if open_: bad.append(f"{n}: {m[1]} opens inside {open_}")
        open_ = m[1]
        if m[1] not in seen: order.append(m[1])
        seen.add(m[1])
    m = re.match(r"fi # ([a-z-]+)$", l)
    if m:
        if m[1] != open_: bad.append(f"{n}: fi # {m[1]} closes {open_}")
        open_ = None
if open_: bad.append(f"{open_} is not closed")
print(" ".join(order), "|", "; ".join(bad))
PY
blocks=$(python3 -I -c "$blocks_py" "$root/tests/run.sh")
want_blocks="$(for e in "${area_list[@]}"; do echo "${e%%:*}"; done | paste -sd' ' -) | "
if [ "$blocks" = "$want_blocks" ]; then
  pass "run.sh: every line that is exactly \`if area NAME; then\` (from column 0; a textual convention, not shell parsing) names a listed area and is closed by its own \`fi # NAME\` line, and every listed area has one, first appearing in area_list's order"
else fail "run.sh: area blocks: $blocks (want $want_blocks)"; fi

# --- The completeness census (docs/COMPLETENESS.md) of emission's error
#     branches (#717: row 5 named a check emit does not make and a theorem
#     that does not exist, and the duplicate-definition branch had no row).
#     Each `if H : COND then` of `X64.emit`, with its `.error` (any
#     payload; comments and strings aside), has exactly one row, the one
#     whose Branch column cites a name that resolves to COND's function's
#     full name (a row's "`emit`'s Nth check" must be its place), and every
#     name a row cites is a declaration (by its full name, namespaces
#     tracked, or a suffix of one). The controls: the census without row
#     5a; with row 5 in place of row 5a; with an unknown qualified name;
#     with row 5 citing another `check` (`Cfg.check`); emit with a fourth
#     branch, of another payload, which fails; emit with the code-model
#     check called in its first guard, another check as that guard, or a
#     conjunct added to it, each of which fails; a row citing a declaration
#     that is commented out, which fails; and emit with `.error`
#     in a comment and a string, which passes.
IFS= read -r -d '' census_py <<'PY' || true
import os, re, sys
# argv: the repository, the census, and optionally emit's source (a control's).
root, doc = sys.argv[1], open(sys.argv[2]).read()
src = open(sys.argv[3] if len(sys.argv) > 3 and sys.argv[3] else os.path.join(root, "VerifiedCC/Backend/X64/Emit.lean")).read()
# argv[4], a control's: one more Lean file whose declarations count.
extra = sys.argv[4:5]
body = re.search(r"^def emit \(.*?(?=^\S)", src, re.M | re.S)
# emit's code, comments and string literals blanked (so that `.error` in
# prose or a diagnostic is not a branch).
def blank(t):
    """T with its comments (block comments nested, as Lean's) and string
    literals blanked, newlines kept."""
    out, i, depth, n = [], 0, 0, len(t)
    while i < n:
        if t.startswith("/-", i):
            depth += 1; out.append("  "); i += 2; continue
        if depth:
            if t.startswith("-/", i):
                depth -= 1; out.append("  "); i += 2; continue
            out.append("\n" if t[i] == "\n" else " "); i += 1; continue
        if t.startswith("--", i):
            j = t.find("\n", i); j = n if j < 0 else j
            out.append(" " * (j - i)); i = j; continue
        m = re.match(r"'(?:\\.|[^\\'])'", t[i:]) if t[i] == "'" and (i == 0 or not (t[i - 1].isalnum() or t[i - 1] in "_'.")) else None
        if m:
            out.append(m[0]); i += len(m[0]); continue
        if t[i] == '"':
            j = i + 1
            while j < n and t[j] != '"':
                j += 2 if t[j] == "\\" else 1
            j = min(j + 1, n)
            out.append(re.sub(r"[^\n]", " ", t[i:j])); i = j; continue
        out.append(t[i]); i += 1
    return "".join(out)
code = blank(body[0] if body else "")
# The branches: each `if H : COND then` (or plain `if COND then`), its `.error` in its else. Each
# guard's function is the declaration its row must cite (in the Branch
# column), by full name; a guard not listed here fails, to be added with
# its row.
GUARDS = {"check": "VerifiedAsm.Program.check", "unitChecks": "VerifiedCC.Backend.X64.unitChecks",
          "commLabelFree": "VerifiedCC.Backend.X64.commLabelFree", "nodupB": "VerifiedCC.Backend.X64.nodupB",
          "noDynForms": "VerifiedCC.Backend.X64.Emit.noDynForms"}
# Each guard's callee as emit spells it: `check` as the projection
# `e.asm.check` (e.asm a VerifiedAsm.Program), the others unqualified (in
# emit's namespace); another `X.check` is not the first guard.
SPELL = {"check": r"(?<![\w'.])e\.asm\.check(?![\w'])", "unitChecks": r"(?<![\w'.])unitChecks(?![\w'])",
         "commLabelFree": r"(?<![\w'.])commLabelFree(?![\w'])", "nodupB": r"(?<![\w'.])nodupB(?![\w'])",
         "noDynForms": r"(?<![\w'.])Emit\.noDynForms(?![\w'])"}
# And each guard's whole condition, as emit has it: a conjunct added to a
# known guard is a branch the census does not describe.
CONDS = {"check": "e.asm.check.isEmpty = true", "unitChecks": "unitChecks u e.sections = true",
         "commLabelFree": "commLabelFree o u e.sections = true", "nodupB": "nodupB (e.defs.map (·.name)) ∅ = true",
         "noDynForms": "Emit.noDynForms u = true"}
# (A guard may be a plain `if COND then`, unannotated, as the dynamic
# stack's interim `Emit.noDynForms` is.)
conds = re.findall(r"^\s*if (?:\w+ : )?(.*?) then\s*$", code, re.M)
errors = len(re.findall(r"\.error\b", code))
rows = [l for l in doc.splitlines() if re.match(r"\| \w+ \| `Backend/X64/Emit\.lean`, `emit` \|", l)]
bad = []
if not conds or errors != len(conds) or len(rows) != errors:
    bad.append(f"{len(rows)} census rows for emit, {errors} error branches, {len(conds)} guards")
want = []
for c in conds:
    ws = [w for w in GUARDS if re.search(SPELL[w], c)]
    if len(ws) == 1 and " ".join(c.split()) != CONDS[ws[0]]:
        bad.append(f"the guard {c.strip()!r} is not the census's condition for {GUARDS[ws[0]]} ({CONDS[ws[0]]!r})")
        ws = []
    elif len(ws) != 1:
        bad.append(f"the guard {c.strip()!r} is not one the census check knows (add it to GUARDS with its row)")
    want.append(GUARDS[ws[0]] if len(ws) == 1 else None)
# Declarations, by full name (namespace blocks tracked), and structure fields.
decls = set()
def lean_files():
    for d in ("VerifiedCC", "VerifiedCCLogic", "VerifiedCCSpec", "Main", "Driver", ".lake/packages/lean-verified-asm"):
        for dp, dns, fs in os.walk(os.path.join(root, d)):
            dns[:] = [x for x in dns if x not in (".lake", "tests")]
            yield from (os.path.join(dp, f) for f in fs if f.endswith(".lean"))
    yield from extra
for path in lean_files():
    ns, struct = [], None
    # Comments blanked (nested block comments too; their lines kept), so
    # that a commented-out declaration is not one.
    text = blank(open(path, encoding="utf-8", errors="replace").read())
    for l in text.splitlines(keepends=True):
        m = re.match(r"namespace ([\w.']+)\s*$", l)
        if m:
            ns.append(m[1]); continue
        m = re.match(r"end ([\w.']+)\s*$", l)
        if m and ns and ns[-1] == m[1]:
            ns.pop(); continue
        m = re.match(r"(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe) )*(def|theorem|abbrev|structure|inductive|class|opaque|axiom) ([\w.']+)", l)
        if m:
            full = ".".join(ns + [m[2]])
            decls.add(full)
            struct = full if m[1] in ("structure", "class") else None
            continue
        if struct and re.match(r"\S", l):
            struct = None
        m = re.match(r"  ([\w']+) :", l)
        if struct and m:
            decls.add(f"{struct}.{m[1]}")
def resolve(n):
    """The full names a cited name can denote: itself, or one it is a suffix of."""
    return {d for d in decls if d == n or d.endswith("." + n)}
cites = lambda t: re.findall(r"`([A-Za-z_][\w.']*)`", t)
for r in rows:
    for n in cites(r):
        if not resolve(n):
            bad.append(f"`{n}` names no declaration")
# Each branch's declaration is cited in exactly one row's Branch column, and each row cites one branch's.
hit = [[i for i, w in enumerate(want) if w and any(w in resolve(n) for n in cites(r.split(" | ")[2]))] for r in rows]
for r, h in zip(rows, hit):
    if len(h) != 1:
        bad.append(f"row {r.split(' | ')[0][2:]} cites {len(h)} of emit's branches")
for i, w in enumerate(want):
    if w and sum(h == [i] for h in hit) != 1:
        bad.append(f"the branch on {w} has {sum(h == [i] for h in hit)} rows")
# A row that names its branch's place ("`emit`'s first check") names the
# place the guard has in emit.
ORD = ("first", "second", "third", "fourth", "fifth")
for r, h in zip(rows, hit):
    for o in re.findall(r"`emit`'s (\w+) check", r):
        if len(h) == 1 and (o not in ORD or ORD.index(o) != h[0]):
            bad.append(f"row {r.split(' | ')[0][2:]} calls its branch emit's {o} check; it is the {ORD[h[0]]}")
# Row 5's correction (#717): the code-model check is named as not run,
# and emit makes no call of it.
if re.search(r"(?<![\w'])checkCodeModel(?![\w'])", code):
    bad.append("emit calls the code-model check (checkCodeModel), which row 5 says is not run")
if not any(r.startswith("| 5 |") and "`X86Asm.Program.checkCodeModel`, is not run" in r for r in rows):
    bad.append("row 5 does not say that the code-model check (X86Asm.Program.checkCodeModel) is not run")
print("; ".join(bad) if bad else f"{len(rows)} rows for {errors} branches")
sys.exit(1 if bad else 0)
PY
mkdir -p "$out/census"; cdoc="$root/docs/COMPLETENESS.md"
grep -v '^| 5a | `Backend/X64/Emit\.lean`, `emit` |' "$cdoc" > "$out/census/no-5a.md"
awk '/^\| 5 \| `Backend\/X64\/Emit\.lean`, `emit` \|/ { r5 = $0 } /^\| 5a \| `Backend\/X64\/Emit\.lean`, `emit` \|/ { sub(/^\| 5 /, "| 5a ", r5); print r5; next } { print }' "$cdoc" > "$out/census/dup-5.md"
sed 's/`emitUnit_defNames`/`MissingNamespace.Program.check`/' "$cdoc" > "$out/census/unknown.md"
sed 's/`Program.check` reports/`Cfg.check` reports/' "$cdoc" > "$out/census/other-check.md"
sed 's/`X86Asm.Program.checkCodeModel`, is not run/`X86Asm.Program.checkCodeModel`, is run/' "$cdoc" > "$out/census/code-model.md"
sed "s/\`emit\`'s first check/\`emit\`'s second check/" "$cdoc" > "$out/census/ordinal.md"
# (UTF-8 mode, -X utf8, here and for the census itself: emit's source and
# the controls are UTF-8 whatever the locale.)
python3 -I -X utf8 - "$root/VerifiedCC/Backend/X64/Emit.lean" "$out/census/Emit4.lean" "$out/census/EmitProse.lean" "$out/census/EmitCM.lean" "$out/census/EmitOther.lean" "$out/census/EmitConj.lean" "$out/census/Commented.lean" <<'PY' \
  || fail "completeness: the census controls could not be generated"
import sys
s = open(sys.argv[1]).read()
k = s.index("\ndef emit (")
k = s.index("\n  let e := emitUnit o u alloc\n", k) + len("\n  let e := emitUnit o u alloc\n")
open(sys.argv[2], "w").write(s[:k] + '  if hv : e.frames.length < 1000000 then\n' + s[k:].replace("\n\n", "\n  else .error (.internal \"validate\" \"too many frames\")\n\n", 1))
open(sys.argv[3], "w").write(s[:k] + '  -- Each .error below is internal.\n  /- Outer /- inner -/ .error in a nested comment -/\n' + s[k:].replace('"a symbol is defined twice', '"(.error) a symbol is defined twice', 1))
g = "  if h : e.asm.check.isEmpty = true then\n"
assert s.count(g) == 1
# A guard that also runs the code-model check (its structural-check proof
# taken from the conjunction).
assert s.count("checked := h,") == 1
open(sys.argv[4], "w").write(s.replace(g, "  if h : e.asm.check.isEmpty = true ∧ (X86Asm.Program.checkCodeModel e.asm .nonPic).isEmpty = true then\n")
                             .replace("checked := h,", "checked := h.1,"))
# Another check of the program in the first guard's place (a textual
# control: its proof term no longer has the type `checked` needs).
open(sys.argv[5], "w").write(s.replace(g, "  if h : e.asm.commOrder.isEmpty = true then\n"))
# A conjunct added to the first guard.
open(sys.argv[6], "w").write(s.replace(g, "  if h : e.asm.check.isEmpty = true ∧ e.frames.length < 1000000 then\n").replace("checked := h,", "checked := h.1,"))
open(sys.argv[7], "w").write("/-\ntheorem census_commented_out : True := trivial\n-/\n/- outer /- inner -/\ntheorem census_nested_out : True := trivial\n-/\n")
PY
sed 's/`emitUnit_defNames`/`census_commented_out`/' "$cdoc" > "$out/census/commented.md"
sed 's/`emitUnit_defNames`/`census_nested_out`/' "$cdoc" > "$out/census/nested.md"
census_ctl() { # DOC WANT [SRC [EXTRA]]: the check fails on DOC (emit's source SRC, one more Lean file EXTRA) with a message containing WANT
  ! python3 -I -X utf8 -c "$census_py" "$root" "$1" "${3:-}" ${4:+"$4"} > "$1.out" 2>&1 && has -F "$2" < "$1.out"; }
if census=$(python3 -I -X utf8 -c "$census_py" "$root" "$cdoc") && census_ctl "$out/census/no-5a.md" "census rows for emit" \
   && census_ctl "$out/census/dup-5.md" "has 2 rows" && census_ctl "$out/census/unknown.md" "names no declaration" \
   && census_ctl "$out/census/other-check.md" "the branch on VerifiedAsm.Program.check has 0 rows" \
   && census_ctl "$out/census/code-model.md" "code-model check" \
   && census_ctl "$out/census/ordinal.md" "calls its branch emit's second check; it is the first" \
   && cp "$cdoc" "$out/census/four.md" && census_ctl "$out/census/four.md" "6 error branches, 6 guards" "$out/census/Emit4.lean" \
   && cp "$cdoc" "$out/census/cm.md" && census_ctl "$out/census/cm.md" "emit calls the code-model check" "$out/census/EmitCM.lean" \
   && cp "$cdoc" "$out/census/other-guard.md" && census_ctl "$out/census/other-guard.md" "is not one the census check knows" "$out/census/EmitOther.lean" \
   && cp "$cdoc" "$out/census/conj.md" && census_ctl "$out/census/conj.md" "is not the census's condition for VerifiedAsm.Program.check" "$out/census/EmitConj.lean" \
   && census_ctl "$out/census/commented.md" "\`census_commented_out\` names no declaration" "" "$out/census/Commented.lean" \
   && census_ctl "$out/census/nested.md" "\`census_nested_out\` names no declaration" "" "$out/census/Commented.lean" \
   && python3 -I -X utf8 -c "$census_py" "$root" "$cdoc" "$out/census/EmitProse.lean" > "$out/census/prose.out" 2>&1; then
  pass "completeness: the census has one row per error branch of X64.emit ($census), each citing its declaration; it fails without row 5a, with row 5 twice, with an unknown name, with another check cited, with a branch's place misstated, with the code-model check called in a guard, with another check as the first guard, with a conjunct added to it, citing a commented-out declaration (in a nested comment too), and for a sixth branch, and ignores .error in prose (a nested comment's too)"
else fail "completeness: emission's census rows: ${census:-} / the controls: $(cat "$out/census/"*.out 2>/dev/null | head -c 400)"; fi

# --- No test script names a hard-coded /var/tmp parent for its scratch,
#     in place of the caller's $TMPDIR, where the caller's cleanup of its
#     own $TMPDIR misses a tree a hard kill leaves (#649). A fallback to
#     /var/tmp when TMPDIR is unset (the Lake area's and the tracker
#     classics') is allowed. The control: planted scripts with each
#     hard-coded form are found, and the forms that honour $TMPDIR are not.
IFS= read -r -d '' scratch_py <<'PY' || true
import ast, os, re, shlex, sys
# argv: a directory to leave out (tests/out), then the trees to read.
def vt_path(p):
    p = re.sub(r"/+", "/", p)  # //var/tmp is /var/tmp on Linux
    return p == "/var/tmp" or p.startswith("/var/tmp/")
def sh_lines(text):
    """Logical lines (backslash continuations joined, numbered by their
    first line), comments removed (a # that starts a word outside quotes)."""
    logical, start, acc = [], 1, ""
    for n, raw in enumerate(text.split("\n"), 1):
        if not acc:
            start = n
        if raw.endswith("\\"):
            acc += raw[:-1] + " "
        else:
            logical.append((start, acc + raw)); acc = ""
    for n, l in logical:
        out, q, i = [], None, 0
        while i < len(l):
            c = l[i]
            if q:
                if c == "\\" and q == '"' and i + 1 < len(l):
                    out.append(l[i:i + 2]); i += 2; continue
                q = None if c == q else q
            elif c in "'\"":
                q = c
            elif c == "\\" and i + 1 < len(l):
                out.append(l[i:i + 2]); i += 2; continue
            elif c == "#" and (i == 0 or l[i - 1] in " \t;|&("):
                break
            out.append(c); i += 1
        yield n, "".join(out)
def sh_bad(line):
    """Whether a mktemp command of LINE names a directory under /var/tmp
    itself (an operand, or -p/--tmpdir's), or one whose fallback is
    /var/tmp under a variable other than TMPDIR."""
    if not re.search(r"\bmktemp\b", line):
        return False
    lx = shlex.shlex(line, posix=True, punctuation_chars=True)
    lx.whitespace_split, lx.commenters = True, ""
    try:
        toks = list(lx)
    except ValueError:
        return False  # not a shell line (unbalanced quotes: a heredoc's text, such as this one's)
    # mktemp counts in command position only: at the start, after shell
    # punctuation, or after assignments (`VAR=value mktemp`, `x=$(mktemp`).
    cmd, cmdpos, local_tmp = False, True, False
    for t in toks:
        if t and all(c in "();<>|&" for c in t):
            cmd, cmdpos, local_tmp = False, True, False
            continue
        if not cmd and cmdpos and (t == "mktemp" or t.endswith("/mktemp")):
            if local_tmp:
                return True
            cmd = True
            continue
        if not cmd:
            if cmdpos and t in ("if", "then", "else", "elif", "do", "while", "until", "!", "{", "time", "exec", "command", "env"):
                continue
            if cmdpos and re.match(r"\w+=", t):
                # A command-local TMPDIR=/var/tmp in place of the caller's.
                local_tmp = local_tmp or (t.startswith("TMPDIR=") and vt_path(t[len("TMPDIR="):]))
            else:
                cmdpos = False
            continue
        if cmd:
            # -p's operand, joined or in an option bundle (-dp/var/tmp).
            m = re.match(r"-[a-zA-Z]*p(.+)", t) if not t.startswith("--") else None
            if t.startswith("--tmpdir=") and len(t) > len("--tmpdir="):
                t = t[len("--tmpdir="):]
            elif m:
                t = m[1]
            m = re.match(r"\$\{(\w+):?-([^}]*)\}", t)
            if vt_path(t) or (m and m[1] != "TMPDIR" and vt_path(m[2])):
                return True
    return False
TEMP = {"mkdtemp": 2, "mkstemp": 2, "TemporaryDirectory": 2, "NamedTemporaryFile": 6, "TemporaryFile": 6, "SpooledTemporaryFile": 7}
def py_hits(text):
    try:
        tree = ast.parse(text)
    except SyntaxError as e:
        return [f"unparsed ({e.msg})"]
    hits = []
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        f = node.func
        name = f.attr if isinstance(f, ast.Attribute) else f.id if isinstance(f, ast.Name) else None
        if name not in TEMP:
            continue
        vals = [k.value for k in node.keywords if k.arg == "dir"]
        if len(node.args) > TEMP[name]:
            vals.append(node.args[TEMP[name]])
        for v in vals:
            # A fallback, `os.environ.get(VAR) or "/var/tmp"` or
            # `os.environ.get(VAR, "/var/tmp")`, is exempt only under TMPDIR.
            if isinstance(v, ast.BoolOp) and isinstance(v.op, ast.Or) and len(v.values) == 2:
                g, v = v.values
            elif isinstance(v, ast.Call) and len(v.args) == 2:
                g, v = v, v.args[1]
            else:
                g = None
            if g is not None:
                # os.environ.get or os.getenv, of TMPDIR (another mapping's .get is not).
                gf = g.func if isinstance(g, ast.Call) else None
                env = isinstance(gf, ast.Attribute) and (
                    (gf.attr == "get" and isinstance(gf.value, ast.Attribute) and gf.value.attr == "environ"
                     and isinstance(gf.value.value, ast.Name) and gf.value.value.id == "os")
                    or (gf.attr == "getenv" and isinstance(gf.value, ast.Name) and gf.value.id == "os"))
                tmpdir = env and g.args and isinstance(g.args[0], ast.Constant) and g.args[0].value == "TMPDIR"
                if tmpdir:
                    continue
            if isinstance(v, ast.Constant) and isinstance(v.value, (str, bytes)):
                p = v.value.decode("utf-8", "replace") if isinstance(v.value, bytes) else v.value
                if vt_path(p.rstrip("/") or "/"):
                    hits.append(node.lineno)
    return hits
skip, bad = os.path.realpath(sys.argv[1]), []
def unread(e):
    sys.exit(f"scratch: cannot read {e.filename}: {e.strerror}")
for top in sys.argv[2:]:
    for dp, dns, fs in os.walk(top, onerror=unread):
        dns[:] = [d for d in dns if os.path.realpath(os.path.join(dp, d)) != skip]
        for f in fs:
            path = os.path.join(dp, f)
            if f.endswith(".sh"):
                text = open(path, encoding="utf-8", errors="replace").read()
                bad += [f"{path}:{n}" for n, l in sh_lines(text) if sh_bad(l)]
            elif f.endswith(".py"):
                bad += [f"{path}:{n}" for n in py_hits(open(path, encoding="utf-8", errors="replace").read())]
print(" ".join(sorted(bad)))
PY
mkdir -p "$out/scratch-lint"
# The planted lines are made from vt, so that this file has none. Found:
# an operand, a call continued onto the next line, -p's operand before
# shell punctuation, a fallback under another variable, a command-local
# TMPDIR=/var/tmp (after env too), -p in an option bundle, mktemp after
# `if`, //var/tmp; in Python a
# keyword dir=, one over two lines, one after a nested call, a bytes path
# and a positional directory. Not found: the TMPDIR fallback (with a
# comment naming /var/tmp), a sibling of /var/tmp, another command
# on the line naming it, and mktemp as another command's argument; in
# Python, os.getenv's TMPDIR fallback (another mapping's .get is found).
vt=/var/tmp
printf 'd=$(mktemp -d %s/x.XXXXXX)\ne=$(mktemp -d \\\n  %s/y.XXXXXX)\nmktemp -d -p %s; echo done\nmktemp -d -p %s>/dev/null\nf=$(mktemp -d "${VCC_SCRATCH:-%s}/x.XXXXXX")\ng=$(TMPDIR=%s mktemp -d)\nmktemp -dp%s x.XXXXXX\nif mktemp -d -p %s; then :; fi\nenv TMPDIR=%s mktemp -d\nmktemp -d -p /%s\n' "$vt" "$vt" "$vt" "$vt" "$vt" "$vt" "$vt" "$vt" "$vt" "$vt" > "$out/scratch-lint/bad.sh"
printf 'import tempfile\nd = tempfile.mkdtemp(prefix="x-", dir="%s")\ne = tempfile.mkdtemp(\n    dir="%s/")\nf = tempfile.mkdtemp(prefix=str("t"), dir="%s")\ng = tempfile.mkdtemp(dir=b"%s")\nh = tempfile.mkdtemp("", "vcc-", "%s")\ni = tempfile.TemporaryFile(dir="%s")\nj = tempfile.SpooledTemporaryFile(0, "w+b", -1, None, None, None, None, "%s")\nimport os\nk = tempfile.mkdtemp(dir=os.environ.get("TEMP") or "%s")\nl = tempfile.mkdtemp(dir=os.environ.get("TEMP", "%s"))\ncfg = {}\nm = tempfile.mkdtemp(dir=cfg.get("TMPDIR", "%s"))\n' "$vt" "$vt" "$vt" "$vt" "$vt" "$vt" "$vt" "$vt" "$vt" "$vt" > "$out/scratch-lint/bad.py"
printf 'd=$(mktemp -d "${TMPDIR:-%s}/x.XXXXXX")  # falls back to %s\ne=$(mktemp -d %s-cache/x.XXXXXX)\nf=$(mktemp -d); echo "mention %s"\nprintf "%%s\\n" mktemp %s\n' "$vt" "$vt" "$vt" "$vt" "$vt" > "$out/scratch-lint/good.sh"
printf 'import os, tempfile\nd = tempfile.mkdtemp(prefix="x-", dir=os.environ.get("TMPDIR") or "%s")\ne = tempfile.mkdtemp(dir="%s2")\nf = tempfile.mkdtemp(dir=os.environ.get("TMPDIR", "%s"))\ng = tempfile.mkdtemp(dir=os.getenv("TMPDIR", "%s"))\n' "$vt" "$vt" "$vt" "$vt" > "$out/scratch-lint/good.py"
ctl=$(python3 -I -c "$scratch_py" /nonexistent "$out/scratch-lint")
sl=$out/scratch-lint
want_ctl="$sl/bad.py:11 $sl/bad.py:12 $sl/bad.py:14 $sl/bad.py:2 $sl/bad.py:3 $sl/bad.py:5 $sl/bad.py:6 $sl/bad.py:7 $sl/bad.py:8 $sl/bad.py:9 $sl/bad.sh:1 $sl/bad.sh:10 $sl/bad.sh:11 $sl/bad.sh:2 $sl/bad.sh:4 $sl/bad.sh:5 $sl/bad.sh:6 $sl/bad.sh:7 $sl/bad.sh:8 $sl/bad.sh:9"
found=$(python3 -I -c "$scratch_py" "$out" "$root/tests"); r=$?
if [ "$r" -eq 0 ] && [ -z "$found" ] && [ "$ctl" = "$want_ctl" ]; then
  pass "scratch: no test script makes scratch directly under /var/tmp in the forms checked (mktemp operands, tempfile's dir); the planted forms are found, the TMPDIR fallback and siblings are not"
else fail "scratch: made directly under /var/tmp: ${found:-none} (exit $r; the control found: $ctl; want $want_ctl)"; fi
# A directory the scan cannot read is the scan's failure, not skipped.
mkdir -p "$out/scratch-ur/sub"; chmod 000 "$out/scratch-ur/sub"
if [ -r "$out/scratch-ur/sub" ]; then echo "SKIP scratch: the unreadable-directory control needs a user that permissions bind (not root)"
elif ur=$(python3 -I -c "$scratch_py" /nonexistent "$out/scratch-ur" 2>&1); then fail "scratch: an unreadable directory is skipped silently: $ur"
else case $ur in *"cannot read $out/scratch-ur/sub"*) pass "scratch: a directory the scan cannot read fails it" ;;
  *) fail "scratch: an unreadable directory: $ur" ;; esac; fi
chmod 700 "$out/scratch-ur/sub"
# The lake area's scratch (lake_scratch) is made under the caller's
# TMPDIR, given relative, as an absolute path.
mkdir -p "$out/lake-tmp" "$out/lake-cdpath/lake-tmp"
if ls_dir=$(cd "$out" && TMPDIR=lake-tmp CDPATH=$out/lake-cdpath && lake_scratch && printf '%s' "$lake_dir") \
   && [ "${ls_dir%/vcc-lake.*}" = "$(realpath "$out/lake-tmp")" ] && [ -d "$ls_dir" ]; then
  pass "lake: the scratch directory is made under TMPDIR (relative here, with a CDPATH that has another lake-tmp), as an absolute path"
else fail "lake: the scratch directory under TMPDIR=lake-tmp: ${ls_dir:-none}"; fi

# --- The sub-harness wrapper (sub_harness) fails a harness that exits 0
#     without its completion trailer (#649): one that ran nothing, one
#     that stopped early, one whose trailer miscounts; and passes a
#     finished one, SKIPs only included. Each case runs in a subshell
#     with its own counts.
mkdir -p "$out/sub-harness"
sh_case() { # NAME RC WANT LINES...: sub_harness on a log of LINES (none: an empty file), exit RC;
  # WANT is "PASSES FAILS REPLAYED": what it adds to the counts, and how many lines it prints
  local name=$1 rc=$2 want=$3 got; shift 3
  if [ "${1-}" = --missing ]; then rm -f "$out/sub-harness/$name.log"; shift
  elif [ "${1-}" = --raw ]; then printf "$2" > "$out/sub-harness/$name.log"; shift 2
  elif [ $# -eq 0 ]; then : > "$out/sub-harness/$name.log"; else printf '%s\n' "$@" > "$out/sub-harness/$name.log"; fi
  got=$(passes=0 fails=0; sub_harness "case $name" fake "$out/sub-harness/$name.log" "$rc" > "$out/sub-harness/$name.out"
        echo "$passes $fails $(grep -acE '^(PASS|FAIL|SKIP) fake: ' "$out/sub-harness/$name.out")")
  # The replay is exactly the log's result lines, in order, as grep -a gives them: no other line of it.
  { grep -av '^FAIL case ' "$out/sub-harness/$name.out" || :; } | cmp -s - <(grep -aE '^(PASS|FAIL|SKIP) ' "$out/sub-harness/$name.log" 2>/dev/null) || got="$got (replay differs)"
  if [ "$got" = "$want" ]; then pass "sub_harness: $name: adds $want (passes, failures, replayed lines)"
  else fail "sub_harness: $name: adds $got (passes, failures, replayed lines), not $want"; fi
}
sh_case "an empty exit 0" 0 "0 1 0"
sh_case "an exit 0 with results but no trailer (stopped early)" 0 "2 1 2" "PASS fake: a" "PASS fake: b"
sh_case "a trailer that miscounts" 0 "2 1 2" "PASS fake: a" "PASS fake: b" "fake: 3 results"
sh_case "a trailer of 0 results" 0 "0 1 0" "fake: 0 results"
sh_case "a trailer that is not the last line" 0 "1 1 1" "PASS fake: a" "fake: 1 results" "more"
sh_case "a finished harness" 0 "1 0 2" "PASS fake: a" "# note" "SKIP fake: b" "fake: 2 results"
sh_case "a finished harness of SKIPs only" 0 "0 0 1" "SKIP fake: a" "fake: 1 results"
sh_case "a failing finished harness" 1 "1 1 2" "PASS fake: a" "FAIL fake: b" "fake: 2 results"
sh_case "a crash with no FAIL line" 2 "1 1 1" "PASS fake: a" "fake: 1 results"
sh_case "a missing log" 0 "0 1 0" --missing
sh_case "results in mixed order" 1 "2 1 4" "SKIP fake: a" "PASS fake: b" "FAIL fake: c" "PASS fake: d" "fake: 4 results"
sh_case "a trailer with no final newline" 0 "1 1 1" --raw 'PASS fake: a\nfake: 1 results'
sh_case "a trailer with a NUL in it" 0 "1 1 1" --raw 'PASS fake: a\nfake: 1 res\0ults\n'
sh_case "a NUL inside a result line" 0 "1 0 1" --raw 'PASS fake: a\0b\nfake: 1 results\n'
sh_case "a binary diagnostic between results" 0 "1 0 2" --raw 'PASS fake: a\n\0diag\nSKIP fake: b\nfake: 2 results\n'
# A log that passes the file checks but cannot be read (grep's status 2,
# stubbed for that file) fails, with nothing counted from it.
printf '%s\n' "PASS fake: a" "fake: 1 results" > "$out/sub-harness/read-error.log"
sh_got=$(passes=0 fails=0
  grep() { [ "${*: -1}" = "$out/sub-harness/read-error.log" ] && return 2; command grep "$@"; }
  sub_harness "case read-error" fake "$out/sub-harness/read-error.log" 0 > "$out/sub-harness/read-error.out"; echo "$passes $fails")
if [ "$sh_got" = "0 1" ] && [ "$(cat "$out/sub-harness/read-error.out")" = "FAIL case read-error: its log $out/sub-harness/read-error.log could not be read (grep exit 2; the harness's exit 0)" ]
then pass "sub_harness: a log whose read fails after the file checks is a failure"
else fail "sub_harness: a log read error: adds $sh_got (want 0 1): $(head -c 300 "$out/sub-harness/read-error.out")"; fi
# Each sub-harness run in the table below is checked by sub_harness with
# its trailer name, on the next line, and its log is not read otherwise.
if python3 -I -X utf8 - "$root/tests/run.sh" <<'PY'
import re, sys
t = open(sys.argv[1]).read()
want = {"mutation_check_test.py": ("mutation-check", "mutation-check-test.log"), "tracker_test.py": ("tracker", "tracker-test.log"),
        "link-image.sh": ("link-image", "link-image.log"), "bench-smoke.sh": ("bench", "bench-smoke.log"),
        "difftest/quick.sh": ("difftest", "difftest-quick.log"), "abi/quick.sh": ("abi", "abi-quick.log"),
        "intake_lean_h_test.py": ("intake-lean-h-test", "intake-lean-h-test.log"),
        "musl_shared_inventory_test.py": ("musl-shared-inventory-test", "musl-shared-inventory-test.log"),
        "musl_run_guard_test.py": ("musl-run-guard-test", "musl-run-guard-test.log"),
        "externals_test.py": ("externals", "externals-test.log")}
for prog, (name, log) in want.items():
    m = re.search(rf'^ *(?!#)(?:\S+ )*"\$root/tests/{re.escape(prog)}" > "\$out/{re.escape(log)}" 2>&1; (\w+)=\$\?\n *sub_harness "[^"]+" {re.escape(name)} "\$out/{re.escape(log)}" "\$\1"\n', t, re.M)
    assert m and t.count(f'"$out/{log}"') == 2, prog
PY
then pass "sub_harness: each sub-harness run of the self-test's table is checked by it"
else fail "sub_harness: a sub-harness run not checked by sub_harness"; fi
# With a TAG, each replayed line is relabelled "PASS TAG: ...", and only that.
printf '%s\n' "PASS a" "# note" "SKIP b" "FAIL c" "tagged: 3 results" > "$out/sub-harness/tag.log"
sh_got=$(passes=0 fails=0; sub_harness "case tag" tagged "$out/sub-harness/tag.log" 1 driver-x > "$out/sub-harness/tag.out"; echo "$passes $fails")
if [ "$sh_got" = "1 1" ] && printf '%s\n' "PASS driver-x: a" "SKIP driver-x: b" "FAIL driver-x: c" | cmp -s - "$out/sub-harness/tag.out"
then pass "sub_harness: a TAG relabels each replayed line, and the counts are the log's"
else fail "sub_harness: with a TAG: adds $sh_got (want 1 1), replays $(head -c 300 "$out/sub-harness/tag.out" | tr '\n' '|')"; fi
# With notes too, the "# " lines are replayed in their place, relabelled,
# and not counted (the trailer's 3 holds).
sh_got=$(passes=0 fails=0; sub_harness "case notes" tagged "$out/sub-harness/tag.log" 1 driver-x notes > "$out/sub-harness/notes.out"; echo "$passes $fails")
if [ "$sh_got" = "1 1" ] && printf '%s\n' "PASS driver-x: a" "# driver-x: note" "SKIP driver-x: b" "FAIL driver-x: c" | cmp -s - "$out/sub-harness/notes.out"
then pass "sub_harness: with notes, each note is replayed in its place, relabelled, and not counted"
else fail "sub_harness: with notes: adds $sh_got (want 1 1), replays $(head -c 300 "$out/sub-harness/notes.out" | tr '\n' '|')"; fi
# With notes and an empty TAG (as the regalloc run asks), each line as it is.
sh_got=$(passes=0 fails=0; sub_harness "case notes, no tag" tagged "$out/sub-harness/tag.log" 1 "" notes > "$out/sub-harness/notes0.out"; echo "$passes $fails")
if [ "$sh_got" = "1 1" ] && printf '%s\n' "PASS a" "# note" "SKIP b" "FAIL c" | cmp -s - "$out/sub-harness/notes0.out"
then pass "sub_harness: with notes and no TAG, each note is replayed in its place, unchanged, and not counted"
else fail "sub_harness: with notes, no TAG: adds $sh_got (want 1 1), replays $(head -c 300 "$out/sub-harness/notes0.out" | tr '\n' '|')"; fi
# #773: the driver children, build-systems, visibility, emit smoke and
# regalloc runs are each launched (an active line, the loops' children
# all there) with their exit status captured on the same line and passed
# to sub_harness, with the trailer name their script prints; their logs
# are read nowhere else; each script's last lines are its trailer, then at
# most its status; and difftest's quick.sh checks its unit tests' run.
# A layout check only: that the trailer is reached is sub_harness's check
# of each run's log. {O} is "$out/, so that this check holds no log path.
if python3 -I -X utf8 - "$root" 2> "$out/sub-harness/773.err" <<'PY'
import re, sys
root = sys.argv[1]
def src(p): return open(f"{root}/{p}").read()
t = src("tests/run.sh")
O = '"$out/'
blocks = {
  "the driver loop": [
    'for ts in "$root/tests/driver/flags.sh" "$root/tests/driver/tooltables.sh" "$root/tests/driver/probes.sh" \\',
    '    "$root/tests/driver/ast-record.sh" "$root/tests/driver/frozen-ast.sh" "$root/tests/driver/image-ast.sh" \\',
    '    "$root/tests/driver/frozen-kernel.sh"; do',
    '  t=${ts##*/}; t=${t%.sh}'],
  "the driver launches": [
    '    if [ "$fixture_built" != yes ]; then',
    '      fail "tests/driver/$t.sh: lake build vcc-frozen-fixture failed: $(tail -3 {O}driver-frozen-fixture-build.log")"; continue; fi',
    '    "$ts" "$cc" "$fixture_tool" {O}driver-$t" > {O}driver-$t.log" 2>&1; trc=$?',
    '  else',
    '    "$ts" "$cc" {O}driver-$t" > {O}driver-$t.log" 2>&1; trc=$?',
    '  fi',
    '  sub_harness "tests/driver/$t.sh" "$t" {O}driver-$t.log" "$trc" "driver-$t"',
    'done'],
  "the build-systems loop": [
    'for ts in "$root/tests/build-systems/run.sh" "$root/tests/build-systems/selftest.sh"; do',
    '  t=${ts##*/}; t=${t%.sh}',
    '  CMAKE_GENERATOR=Ninja "$ts" "$cc" {O}build-systems-$t" > {O}build-systems-$t.log" 2>&1; trc=$?',
    '  sub_harness "tests/build-systems/$t.sh" "build-systems-$t" {O}build-systems-$t.log" "$trc" "build-systems-$t" notes',
    'done'],
  "the visibility run": [
    '"$root/tests/visibility/run.sh" > {O}visibility.log" 2>&1; vrc=$?',
    'sub_harness "visibility tests" visibility {O}visibility.log" "$vrc"'],
  "the emit smoke run": [
    '  "$root/tests/emit/smoke.sh" > {O}emit-smoke.log" 2>&1; erc=$?',
    '  sub_harness "emit smoke (tests/emit/smoke.sh)" "emit smoke" {O}emit-smoke.log" "$erc"'],
  "the regalloc run": [
    '  "$root/tests/regalloc-corpus.sh" > {O}regalloc-corpus.log" 2>&1; rrc=$?',
    '  sub_harness "regalloc corpus (tests/regalloc-corpus.sh)" "regalloc corpus" {O}regalloc-corpus.log" "$rrc" "" notes'],
}
for what, b in blocks.items():
    if "\n" + "\n".join(b).replace("{O}", O) + "\n" not in t: sys.exit(f"run.sh: {what} is not as checked")
uses = {"driver-$t.log": 3, "build-systems-$t.log": 2, "visibility.log": 2, "emit-smoke.log": 2, "regalloc-corpus.log": 2}
for log, n in uses.items():  # $out/LOG, ${out}/LOG, quoted or not
    if len(re.findall(r"\$\{?out\}?/" + re.escape(log), t)) != n: sys.exit(f"run.sh: {log} is read other than by its launch and sub_harness")
def ends(p, want):  # the script's last active lines are WANT, its first line the only one so
    ls = [l for l in src(p).split("\n") if l.strip() and not l.lstrip().startswith("#")]
    if ls[-len(want):] != want or ls.count(want[0]) != 1: sys.exit(f"{p}: does not end with its trailer, {want[0]}")
for c in ("flags", "tooltables", "probes", "ast-record", "frozen-ast", "image-ast"):
    ends(f"tests/driver/{c}.sh", [f'echo "{c}: $(wc -c < "$results" | tr -d \' \') results"', '[ "$fails" -eq 0 ]'])
ends("tests/visibility/run.sh", ['echo "visibility: $(wc -c < "$results" | tr -d \' \') results"', '[ "$nfail" = 0 ]'])
ends("tests/emit/smoke.sh", ['echo "emit smoke: 1 results"'])
ends("tests/regalloc-corpus.sh", ['echo "regalloc corpus: 1 results"'])
for c in ("run", "selftest"):
    ends(f"tests/build-systems/{c}.sh", [f'finish_results build-systems-{c} "$outdir"'])
q = src("tests/difftest/quick.sh")
for line in ('py "$here/harness_test.py" > "$out/unit.log" 2>&1; urc=$?',
             'why=$(unit_unfinished "$out/unit.log" "$urc"); [ -z "$why" ] || fail "$why"'):
    if f"\n{line}\n" not in q: sys.exit(f"quick.sh: the unit tests' run is not checked: {line}")
lib = src("tests/build-systems/lib.sh")
body = lib.partition("\nfinish_results() {\n")[2].partition("\n}\n")[0]
if not body.endswith('\n  echo "$1: $n results"\n  [ "$fails" -eq 0 ]'): sys.exit("lib.sh: finish_results does not end with the trailer")
PY
then pass "sub_harness: the driver children, build-systems, visibility, emit smoke and regalloc runs are each wired to it, their scripts' last lines the trailer (#773, layout)"
else fail "sub_harness: a driver, build-systems, visibility, emit or regalloc run is not checked by sub_harness (#773): $(tail -n 1 "$out/sub-harness/773.err")"; fi
fi # scripts

if area scripts; then
# --- The table of built-in names on which GCC ignores noreturn
#     (Driver/NoreturnBuiltins.lean) is the rendering of the probe's last
#     committed output (scripts/noreturn-builtins.txt), not edited by hand.
if "$root/scripts/probe-noreturn-builtins.sh" --check 2>"$out/nrb.err"; then
  pass "noreturn-builtins: Driver/NoreturnBuiltins.lean is the rendering of scripts/noreturn-builtins.txt"
else fail "noreturn-builtins: $(head -3 "$out/nrb.err")"; fi
# --- The theorem-list parser (scripts/main-theorems.sh) reads a last line
#     without a newline (PR 10's first review).
mkdir -p "$out/mt/scripts"
printf '# c\nM.A a.one\nM.B b.two' > "$out/mt/scripts/main-theorems.txt"
if (cd "$out/mt" && . "$root/scripts/main-theorems.sh" && [ "${mt_names[*]}" == "a.one b.two" ] && [ "$mt_modules" == "M.A,M.B" ]); then
  pass "main-theorems: an unterminated last line is read"
else fail "main-theorems: an unterminated last line is read"; fi
printf 'M.A a.one\nM.B' > "$out/mt/scripts/main-theorems.txt"
(cd "$out/mt" && . "$root/scripts/main-theorems.sh") 2>/dev/null && fail "main-theorems: a malformed unterminated last line must be refused" \
  || pass "main-theorems: a malformed unterminated last line is refused"
printf 'M.A a.one S.one\nM.B b.two S.two' > "$out/mt/scripts/main-proved.txt"
if (cd "$out/mt" && mt_list=scripts/main-proved.txt mt_stmt=1 && . "$root/scripts/main-theorems.sh" && [ "${mt_names[*]}" == "a.one b.two" ] && [ "${mt_stmts[*]}" == "S.one S.two" ]); then
  pass "main-proved: theorems and their statements are read"
else fail "main-proved: theorems and their statements are read"; fi
printf 'M.A a.one\n' > "$out/mt/scripts/main-proved.txt"
(cd "$out/mt" && mt_list=scripts/main-proved.txt mt_stmt=1 && . "$root/scripts/main-theorems.sh") 2>/dev/null && fail "main-proved: a line without a statement must be refused" \
  || pass "main-proved: a line without a statement is refused"
# The lists' one grammar (scripts/list_grammar.py): the shell's reader and
# the tracker's (externalrows.read_list, which theorem-proofs.py uses) take
# the same lists, with the same names, and refuse the same ones: a CRLF
# comment line, a non-breaking space between the fields, a name listed
# twice.
for lg in ok crlf nbsp dup; do
  case $lg in
    ok) printf '# c\nM.A\ta.one\n  M.B  b.two' ;;
    crlf) printf '# c\r\nM.A a.one\n' ;;
    nbsp) printf 'M.A\xc2\xa0a.one\n' ;;
    dup) printf 'M.A a.one\nM.B a.one\n' ;;
  esac > "$out/mt/scripts/main-theorems.txt"
  lg_sh=$(cd "$out/mt" && . "$root/scripts/main-theorems.sh" 2>/dev/null && echo "${mt_names[*]}") || lg_sh=REFUSED
  lg_py=$(python3 -I -c 'import sys; sys.path.insert(0, sys.argv[1]); import externalrows
try: print(" ".join(n for _, n in externalrows.read_list(sys.argv[2])))
except ValueError: print("REFUSED")' "$root/scripts/tracker" "$out/mt/scripts/main-theorems.txt" 2>/dev/null) || lg_py=ERROR
  lg_want=REFUSED; [ $lg = ok ] && lg_want="a.one b.two"
  if [ "$lg_sh" = "$lg_want" ] && [ "$lg_py" = "$lg_want" ]; then
    pass "main-theorems: the shell's and the tracker's list readers agree ($lg: $lg_want)"
  else fail "main-theorems: the shell's and the tracker's list readers agree ($lg: shell '$lg_sh', tracker '$lg_py', want '$lg_want')"; fi
done

# --- The mutation harness's helpers (test spans, private scratch copies).
python3 -I "$root/tests/mutation_check_test.py" > "$out/mutation-check-test.log" 2>&1; mrc=$?
sub_harness "mutation-check unit tests" mutation-check "$out/mutation-check-test.log" "$mrc"
# The report step of scripts/daily-main.sh, the daily full run of main.
python3 -I "$root/tests/daily_main_test.py" > "$out/daily-main-test.log" 2>&1; drc=$?
grep -E '^(PASS|FAIL) ' "$out/daily-main-test.log"
passes=$((passes + $(grep -c '^PASS ' "$out/daily-main-test.log")))
fails=$((fails + $(grep -c '^FAIL ' "$out/daily-main-test.log")))
if { [ "$drc" -ne 0 ] && ! grep -q '^FAIL ' "$out/daily-main-test.log"; } || [ "$drc" -gt 1 ]; then
  # 1 is its status for failed tests; anything else is a crash.
  fail "daily-main unit tests exited $drc: $(tail -3 "$out/daily-main-test.log")"
elif dn=$(grep -c -E '^(PASS|FAIL) ' "$out/daily-main-test.log"); [ "$(tail -1 "$out/daily-main-test.log")" != "daily-main: $dn tests" ] \
     || [ "$dn" -lt 1 ]; then
  # Its last line counts its tests: a run cut short, or with none, fails.
  fail "daily-main unit tests did not finish: $(tail -3 "$out/daily-main-test.log")"; fi
# The compile-time cap calculator (scripts/compile_caps.py, docs/OPTIMISATIONS.md).
python3 -I "$root/tests/compile_caps_test.py" > "$out/compile-caps-test.log" 2>&1; ccrc=$?
grep -E '^(PASS|FAIL) ' "$out/compile-caps-test.log"
passes=$((passes + $(grep -c '^PASS ' "$out/compile-caps-test.log")))
fails=$((fails + $(grep -c '^FAIL ' "$out/compile-caps-test.log")))
if { [ "$ccrc" -ne 0 ] && ! grep -q '^FAIL ' "$out/compile-caps-test.log"; } || [ "$ccrc" -gt 1 ]; then
  # 1 is its status for failed tests; anything else is a crash.
  fail "compile-caps unit tests exited $ccrc: $(tail -3 "$out/compile-caps-test.log")"
elif cn=$(grep -c -E '^(PASS|FAIL) ' "$out/compile-caps-test.log"); [ "$(tail -1 "$out/compile-caps-test.log")" != "compile-caps: $cn tests" ] \
     || [ "$cn" -lt 1 ]; then
  # Its last line counts its tests: a run cut short, or with none, fails.
  fail "compile-caps unit tests did not finish: $(tail -3 "$out/compile-caps-test.log")"; fi
# The merge gate's re-run planner (scripts/regate_plan.py): its rules on
# planted repositories, and tests/area-inputs.toml naming exactly the
# areas this script's --list prints (which the planner runs to read them).
python3 -I "$root/scripts/regate_plan.py" --selftest > "$out/regate-plan-test.log" 2>&1; rprc=$?
sub_harness "regate-plan self-test" regate-plan "$out/regate-plan-test.log" "$rprc"
# The verdicts of scripts/intake-lean-h.py --check, with stand-in inputs
# (issue #933): on every host, whatever its headers.
python3 -I "$root/tests/intake_lean_h_test.py" > "$out/intake-lean-h-test.log" 2>&1; ilrc=$?
sub_harness "intake-lean-h unit tests" intake-lean-h-test "$out/intake-lean-h-test.log" "$ilrc"
# The shared musl build's inventory and pre-handoff binding check
# (scripts/musl_shared_inventory.py, docs/design/MUSL-SHARED.md, MUSL-SH-2),
# on stand-in objects the host gcc compiles.
python3 -I "$root/tests/musl_shared_inventory_test.py" > "$out/musl-shared-inventory-test.log" 2>&1; msrc=$?
sub_harness "musl-shared-inventory unit tests" musl-shared-inventory-test "$out/musl-shared-inventory-test.log" "$msrc"
# The musl run guard (scripts/musl_run_guard.py, docs/TRUST.md, *musl's
# dynamic loader*, *Identity*; MUSL-SH-3), on a stand-in interpreter and
# libc.so the host's gcc, as and ld build.
python3 -I -B "$root/tests/musl_run_guard_test.py" > "$out/musl-run-guard-test.log" 2>&1; mrgrc=$?
sub_harness "musl-run-guard unit tests" musl-run-guard-test "$out/musl-run-guard-test.log" "$mrgrc"
fi # scripts

# The theorems area's fetch sets this to 1 where it passes; the tracker area
# reads it (#1599). Set here so an inherited value is never read.
thm_rec_ok=0
if area theorems; then
# --- The tracker's sample theorems (docs/TRACKER.md, Theorems), in order:
# 1. theorem-ast.py --check: each program module is the unit lean-cc
#    compiles now (SKIP on a host whose system headers are not those the
#    module lists);
# 2. theorem-proofs.py, only if no module check failed: each proof that
#    theorems.toml names proves its statement with the standard axioms
#    only (a proof is not checked against a program module that failed;
#    a row whose module check was a SKIP has its statements a SKIP).
# With TRACKER_THEOREM_GATE=1, or under the merge gate (whose fixed
# environment carries VCC_GATE_ENV=1), a module whose listed headers this
# host lacks is a FAIL, reported as a missing prerequisite.
# The negative tables below are checked whatever the stages' verdicts.
gate=()
if [ "${TRACKER_THEOREM_GATE:-}" = 1 ] || [ "${VCC_GATE_ENV:-}" = 1 ]; then gate=(--gate); fi
# The record of the theorem rows built on a fetched record (the first such
# rows: nauty-canon16 and nauty-canonio), provisioned into the bench
# cache this area's theorem-ast.py and theorem-proofs.py read, so that their
# replay stays byte for byte under the gate: $BENCH_CACHE if set (the gate's
# environment has none), and otherwise tests/out/theorem-bench, never the
# checkout's .cache/bench, which is one of the run's local inputs (the
# --check-env state, sampled before and after the run) and so must not
# change during it. The fetch's command sets BENCH_MANIFEST to this
# checkout's tests/MANIFEST, so an inherited BENCH_MANIFEST is not the
# manifest it reads (#1610).
# bench/fetch.sh keeps a copy whose every sha matches tests/MANIFEST and
# fetches the rest; one it cannot provision verified (a mismatch it
# cannot repair, no network) is a FAIL under the gate, and elsewhere a note,
# theorem-ast.py then judging the rows (a SKIP with no record, a FAIL for
# one that does not verify). tests/tracker_test.py's check (4) allows this
# one fetch, of this one record, in this area only.
thm_cache=${BENCH_CACHE:-"$out/theorem-bench"}
if BENCH_CACHE=$thm_cache TMPDIR=${TMPDIR:-/var/tmp} BENCH_MANIFEST="$root/tests/MANIFEST" bash "$root/bench/fetch.sh" --kind=tool -- nauty > "$out/theorem-fetch.log" 2>&1; then
  pass "theorems: bench/fetch.sh provides the theorem rows' record nauty, verified against tests/MANIFEST"
  thm_rec_ok=1  # the tracker block below reads this cache where selected (#1599)
elif [ "${#gate[@]}" -gt 0 ]; then
  fail "theorems: bench/fetch.sh could not provide the theorem rows' record nauty verified (a missing prerequisite under the gate): $(tail -n 1 "$out/theorem-fetch.log")"
else
  echo "SKIP theorems: bench/fetch.sh could not provide the record nauty, so theorem-ast.py judges its rows: $(tail -n 1 "$out/theorem-fetch.log")"
fi
proofs_ran=0
for tn in theorem-ast theorem-proofs; do
  if [ "$tn" = theorem-ast ]; then targs=(--lean-cc "$cc" --check "${gate[@]}")
  else
    targs=()
    if [ "$ast_rc" -ne 0 ]; then
      fail "theorems: theorem-proofs.py not run, since theorem-ast.py --check did not pass"; continue; fi
    # The replay's verdicts, parsed once: exactly one for each row of the
    # table (none missing, none twice) and none a FAIL, or no proof is
    # checked. A row whose module check was a SKIP on this host (its listed
    # headers absent) has its statements reported as a SKIP too, not
    # checked against a module this host could not confirm: the SKIP set is
    # taken from the same records. The verdicts the proof stage then owes,
    # one per (program, statement), are written beside them.
    if ! sks=$(python3 -I -B - "$root/scripts/tracker" "$root/scripts/tracker/theorems.toml" "$out/theorem-ast.log" \
                 "$out/theorem-proofs.expect" 2> "$out/theorem-roster.err" <<'PY'
import re, sys
sys.path.insert(0, sys.argv[1])
import tomlsubset
rows = tomlsubset.load(sys.argv[2]).get("theorem", [])
with open(sys.argv[3], encoding="utf-8") as f:
    recs = [m.groups() for m in (re.match(r"(PASS|FAIL|SKIP) ([^:]+): ", x) for x in f) if m]
if sorted(p for _, p in recs) != sorted(r["program"] for r in rows):
    sys.exit("theorem-ast.py did not give exactly one verdict per row")
failed = [p for k, p in recs if k == "FAIL"]
if failed:
    sys.exit(f"theorem-ast.py failed {', '.join(failed)}")
skipped = {p for k, p in recs if k == "SKIP"}
with open(sys.argv[4], "w", encoding="utf-8") as f:
    for r in rows:
        prog, ns = r["program"], r["namespace"]
        for i, st in enumerate(r["statements"]):
            if prog in skipped and r.get("kind") == "general":
                f.write(f"SKIP {prog}: the general statement {ns}.{st} is listed in scripts/main-statements.txt"
                        " (checked); its Lean checks are skipped: its program module's check (theorem-ast.py) was a"
                        " SKIP on this host\n")
            elif prog in skipped:
                f.write(f"SKIP {prog}: the statement {ns}.{st} is not checked here: its program module's check"
                        " (theorem-ast.py) was a SKIP on this host\n")
            elif r.get("kind") == "general":
                f.write(f"SKIP {prog}: the general statement {ns}.{st} checks and is listed in"
                        " scripts/main-statements.txt; its proof is not checked here\n")
            elif r.get("proofs"):
                f.write(f"PASS {prog}: {ns}.{r['proofs'][i]} proves {ns}.{st}, with the standard axioms only\n")
            else:
                f.write(f"SKIP {prog}: the statement {ns}.{st} checks; no proof named yet\n")
print("\n".join(sorted(skipped)))
PY
); then
      fail "theorems: theorem-proofs.py not run: $(tail -1 "$out/theorem-roster.err")"; continue; fi
    while IFS= read -r sk; do [ -z "$sk" ] || targs+=(--skip "$sk"); done <<< "$sks"
    proofs_ran=1
  fi
  BENCH_CACHE=$thm_cache TMPDIR=${TMPDIR:-/var/tmp} python3 -I -B "$root/scripts/tracker/$tn.py" "${targs[@]}" > "$out/$tn.log" 2>&1; trc=$?
  grep -E '^(PASS|FAIL|SKIP) ' "$out/$tn.log"
  passes=$((passes + $(grep -c '^PASS ' "$out/$tn.log")))
  fails=$((fails + $(grep -c '^FAIL ' "$out/$tn.log")))
  if [ "$trc" -ne 0 ] && ! grep -q '^FAIL ' "$out/$tn.log"; then
    fail "$tn.py exited $trc: $(tail -3 "$out/$tn.log")"; fi
  if [ "$tn" = theorem-ast ]; then ast_rc=$trc; fi
  # Each (program, statement) its own verdict, as owed: the same lines,
  # not only as many.
  if [ "$tn" = theorem-proofs ]; then
    if [ "$(grep -E '^(PASS|FAIL|SKIP) ' "$out/$tn.log" | LC_ALL=C sort)" \
         = "$(LC_ALL=C sort "$out/theorem-proofs.expect")" ]; then
      pass "theorems: theorem-proofs.py gave each (program, statement) the verdict it owes"
    else fail "theorems: theorem-proofs.py did not give each (program, statement) the verdict it owes"; fi
  fi
done
# The negative rows (docs/design/TRACKER-THEOREMS.md section 3.6): from the
# table's rows, independent tables, one per rule of theorem-proofs.py
# that a change of the table can break, each with the verdicts it owes;
# a case with no row to perturb is a SKIP.
negs=(swapped:"a proof of another statement is refused"
      otherast:"a proof about another module's program is refused"
      otherstmt:"a statement other than its place's generic statement is refused"
      nomath:"a proved row without its math module and fact is refused"
      factowner:"a fact not declared in the row's math module is refused"
      bypass:"a proof that does not use the row's named fact is refused"
      impuremath:"a math module that imports the semantics is refused"
      otherworld:"a statement whose world is not the row's world module's is refused"
      libc:"a world listing a library function with no contract in this revision is refused")
if ! python3 -I -B - "$root/scripts/tracker" "$root/scripts/tracker/theorems.toml" "$out" "$out/theorems-counts" "$root" \
    > "$out/theorems-negatives.log" 2>&1 <<'PY'
import json, os, re, sys
sys.path.insert(0, sys.argv[1])
import tomlsubset
with open(sys.argv[2], encoding="utf-8") as f:
    rows = tomlsubset.loads(f.read()).get("theorem", [])
out_dir, root = sys.argv[3], sys.argv[5]
templates = ["TrackerTheorems.Common.CSpecOf", "TrackerTheorems.Common.MachineSpecOf"]


def mod(path):
    return path.removesuffix(".lean").replace("/", ".")


def write(name, table, expect):
    with open(os.path.join(out_dir, f"theorems-{name}.toml"), "w", encoding="utf-8") as f:
        f.write("\n".join("[[theorem]]\n" + "".join(f"{k} = {json.dumps(v, ensure_ascii=False)}\n"
                                                  for k, v in r.items()) for r in table))
    with open(os.path.join(out_dir, f"theorems-{name}.expect"), "w", encoding="utf-8") as f:
        f.write("".join(expect))


def fails(r, why):
    ns = r["namespace"]
    return [f"FAIL {r['program']}: {ns}.{p} as a proof of {ns}.{st}: {why(i)}\n"
            for i, (st, p) in enumerate(zip(r["statements"], r["proofs"]))]


proved = [r for r in rows if len(r.get("proofs", [])) == 2]
# Each proved row's proofs swapped: each is refused, its type the other statement.
write("swapped", [dict(r, proofs=r["proofs"][::-1]) for r in proved],
      [x for r in proved for x in fails(dict(r, proofs=r["proofs"][::-1]),
                                        lambda i: "the proof's declared type is not the statement")])
# Each proved row's unit said to be another row's module: the next proved
# row's (rotated, so no module is named twice), or, for a single one, a
# shared module of the library. Each proof is refused, as about another
# module's program.
wrong = ([proved[(i + 1) % len(proved)]["ast"] for i in range(len(proved))] if len(proved) >= 2
         else ["TrackerTheorems/Common.lean"] * len(proved))
oa = [dict(r, ast=w) for r, w in zip(proved, wrong)]
write("otherast", oa, [x for r, w in zip(oa, wrong) for x in
                       fails(r, lambda i, w=w, r=r: f"{r['namespace']}.{r['statements'][0]}: unit 1 of the"
                                    f" statement is not a program declared in {mod(w)}")])
# Each proved row's statements (and proofs) in the other order: the
# first is not the generic statement of its place, which refuses both
# (the pair probe checks both statements before either verdict).
os_ = [dict(r, statements=r["statements"][::-1], proofs=r["proofs"][::-1]) for r in proved]
write("otherstmt", os_, [x for r in os_ for x in
                         fails(r, lambda i, r=r: f"{r['namespace']}.{r['statements'][0]}: the statement is"
                                 f" not {templates[0]} UNITS W FACT")])
# Each proved row without math and fact: refused, as a proved row must name them.
nm = [{k: v for k, v in r.items() if k not in ("math", "fact")} for r in proved]
write("nomath", nm, [x for r in nm for x in
                     fails(r, lambda i: "a row with proofs names its math module and fact (math, fact)")])
withmath = [r for r in proved if "math" in r]
# The first proved row with math, its math module said to be its model
# (Model.lean beside it, which imports no semantics), its fact named as
# before: refused, as not declared in the module the row names.
def model(r):
    m = os.path.join(os.path.dirname(r["math"]), "Model.lean")
    return m if os.path.isfile(os.path.join(root, m)) else None
fo = [dict(r, math=model(r)) for r in withmath if model(r)][:1]
write("factowner", fo, [x for r in fo for x in
                        fails(r, lambda i, r=r: f"{r['namespace']}.{r['fact']} is not declared in {mod(r['math'])}")])
# The first proved row whose math module declares another theorem, its
# fact said to be that one: a theorem of the math module, which neither
# proof uses, as written. Refused, as bypassing the row's fact.
def other_fact(r):
    with open(os.path.join(root, r["math"]), encoding="utf-8") as f:
        names = re.findall(r"^theorem ([A-Za-z_][A-Za-z0-9_]*)\s", f.read(), re.M)
    return next((n for n in names if n != r["fact"] and n == "output_bytes"), None)
bp = [dict(r, fact=other_fact(r)) for r in withmath if other_fact(r)][:1]
write("bypass", bp, [x for r in bp for x in fails(r, lambda i, r=r: "the proof is not, as written, RUN.mono"
                                                  f" (TrackerTheorems.Common.says_of_outcome _ {r['namespace']}.{r['fact']})")])
# The first proved row with math, its math module said to be Common
# (which imports the semantics), alone in its table so no module is named
# twice: refused, as its math module imports the semantics.
im = [dict(withmath[0], math="TrackerTheorems/Common.lean")] if withmath else []
write("impuremath", im, [x for r in im for x in
                         fails(r, lambda i: "the math module TrackerTheorems.Common imports the semantics")])
# The first proved row without a world, said to have one (a module of the
# library that is none of the table's): its statements' world `{}` is not
# that module's `world`. Refused, for each statement.
ow = [dict(r, world="TrackerTheorems/Text.lean") for r in proved if "world" not in r][:1]
write("otherworld", ow, [x for r in ow for x in
                         fails(r, lambda i, r=r: f"{r['namespace']}.{r['statements'][0]}: the statement's"
                                 f" world is not {r['namespace']}.world")])
# The first proved row, its world's libc said to list memset too: no
# contract in this revision (WorldFits), refused before any Lean.
lc = [dict(r, world="TrackerTheorems/Text.lean", libc=["putchar", "memset"]) for r in proved][:1]
write("libc", lc, [x for r in lc for x in fails(r, lambda i: "the row's libc lists memset, with no contract in this"
                                                 " revision (WorldFits: putchar, printf, puts, fputs, malloc, free, getchar only)")])
# The first proved row with one proof broken, the other kept: the C
# statement's proof the machine one (a FAIL), the machine statement's its
# own (a PASS); then the reverse. One failing proof does not fail its
# sibling.
def passes(r, i):
    ns = r["namespace"]
    return f"PASS {r['program']}: {ns}.{r['proofs'][i]} proves {ns}.{r['statements'][i]}, with the standard axioms only\n"
for name, k in (("mixedc", 0), ("mixedm", 1)):
    mx = [dict(r, proofs=[r["proofs"][1 - k]] * 2) for r in proved[:1]]
    write(name, mx, [x for r in mx for x in
                     [fails(r, lambda i: "the proof's declared type is not the statement")[k], passes(r, 1 - k)]])
# The verdicts each checker owes: one per row (theorem-ast.py), one per
# statement (theorem-proofs.py).
with open(sys.argv[4], "w", encoding="utf-8") as f:
    f.write(f"{len(rows)} {sum(len(r['statements']) for r in rows)}\n")
PY
then fail "theorems: the negative tables are written ($(tail -3 "$out/theorems-negatives.log"))"; fi
read -r want_ast want_proofs < "$out/theorems-counts" || { want_ast=-; want_proofs=-; }
for tn in theorem-ast theorem-proofs; do
  if [ "$tn" = theorem-ast ]; then want=$want_ast; else want=$want_proofs; fi
  if [ "$tn" = theorem-proofs ] && [ "$proofs_ran" = 0 ]; then continue; fi
  got=$(grep -cE '^(PASS|FAIL|SKIP) ' "$out/$tn.log")
  if [ "$got" != "$want" ]; then fail "theorems: $tn.py gave $got verdicts, not $want"; fi
done
for neg in "${negs[@]}"; do
  nn=${neg%%:*}; nd=${neg#*:}; nd=${nd//\"/}
  if [ ! -s "$out/theorems-$nn.expect" ]; then
    # No proved row to perturb (a table of draft rows only): nothing to refuse.
    echo "SKIP theorems: $nd (no row of theorems.toml to perturb)"; continue; fi
  # Each case owes a FAIL of each listed verdict, and exit status 1.
  TMPDIR=${TMPDIR:-/var/tmp} python3 -I -B "$root/scripts/tracker/theorem-proofs.py" --toml "$out/theorems-$nn.toml" \
    > "$out/theorem-proofs-$nn.log" 2>&1; src=$?
  sok=1
  while IFS= read -r want; do grep -Fxq -- "$want" "$out/theorem-proofs-$nn.log" || sok=0; done \
    < "$out/theorems-$nn.expect"
  if [ "$src" = 1 ] && [ "$sok" = 1 ] && ! grep -qE '^(PASS|SKIP) ' "$out/theorem-proofs-$nn.log" \
      && [ "$(grep -c '^FAIL ' "$out/theorem-proofs-$nn.log")" = "$(wc -l < "$out/theorems-$nn.expect")" ]; then
    pass "theorems: $nd"
  else fail "theorems: $nd (exit $src: $(tail -2 "$out/theorem-proofs-$nn.log"))"; fi
done
# Statements no row of the table has, in scratch modules of fib's
# program (a namespace of this run, removed after, with their build
# outputs, which bypass the artifact cache): each a draft row, alone in
# its table, whose statements are both refused, by the pair probe's rule
# it names. A world with a stdin, a world whose libc is not the row's,
# a machine statement whose fact differs from the C statement's in one
# literal only, a math module importing the interpreter's semantics,
# and a C statement declared in a module other than the row's file.
scr=Scratch$$
# Removed however the area ends: a hangup, an interrupt or a termination
# during a probe included (the trap removes them, then dies of the signal).
scr_clean() { rm -rf "$root/TrackerTheorems/$scr" "$root/.lake/build/lib/lean/TrackerTheorems/$scr" \
  "$root/.lake/build/ir/TrackerTheorems/$scr"; }
scr_sig() { scr_clean; trap - HUP INT TERM EXIT; kill -"$1" $$; }
trap 'scr_sig HUP' HUP; trap 'scr_sig INT' INT; trap 'scr_sig TERM' TERM; trap 'scr_clean' EXIT
if ! python3 -I -B - "$root" "$scr" "$out" > "$out/theorems-scratch.log" 2>&1 <<'PY'
import json, os, sys
root, scr, out_dir = sys.argv[1:4]
base = os.path.join(root, "TrackerTheorems", scr)
fib = "TrackerTheorems.Fib.program"


def spec(ns, w, c_fact="39088169", m_fact="39088169", imports=(), c=True, m=True):
    say = lambda lit: f"(Common.Says {w} (Common.Piece '\\n' 38 \"{lit}\"))"
    lines = [f"import {m}" for m in ("TrackerTheorems.Fib.Program", "TrackerTheorems.Statements", *imports)]
    lines += [f"namespace {ns}", "open TrackerTheorems"]
    if c:
        lines.append(f"def CSpec : Prop := Common.CSpecOf [{fib}] {w} {say(c_fact)}")
    if m:
        lines.append(f"def MachineSpec : Prop := Common.MachineSpecOf [{fib}] {w} {say(m_fact)}")
    return "\n".join(lines + [f"end {ns}", ""])


cases = {}
def case(name, why, files, **row):
    ns = f"TrackerTheorems.{scr}.{name}"
    d = os.path.join(base, name)
    os.makedirs(d)
    for fn, text in files(ns).items():
        with open(os.path.join(d, fn), "w", encoding="utf-8") as f:
            f.write(text)
    rel = lambda fn: f"TrackerTheorems/{scr}/{name}/{fn}"
    r = dict(program="fib", namespace=ns, ast="TrackerTheorems/Fib/Program.lean", file=rel("Spec.lean"),
             statements=["CSpec", "MachineSpec"], summary="A scratch statement")
    r.update({k: rel(v) if k in ("world", "math") else v for k, v in row.items()})
    with open(os.path.join(out_dir, f"theorems-scratch-{name}.toml"), "w", encoding="utf-8") as f:
        f.write("[[theorem]]\n" + "".join(f"{k} = {json.dumps(v, ensure_ascii=False)}\n" for k, v in r.items()))
    with open(os.path.join(out_dir, f"theorems-scratch-{name}.expect"), "w", encoding="utf-8") as f:
        if why is None:
            f.write("".join(f"SKIP {r['program']}: the statement {ns}.{st} checks; no proof named yet\n"
                            for st in r["statements"]))
        else:
            f.write("".join(f"FAIL {r['program']}: the statement {ns}.{st}: {why(ns)}\n" for st in r["statements"]))


def world_files(value):
    return lambda ns: {"World.lean": f"import TrackerTheorems.Statements\nnamespace {ns}\n"
                                     f"def world : TrackerTheorems.Common.World := {value}\nend {ns}\n",
                       "Spec.lean": spec(ns, "world", imports=(f"{ns}.World",))}


case("Stdin", lambda ns: "the world has a stdin, and the row's programs.toml row has no stdin file (WorldFits: a stdin"
                         " only with getchar, which reads the row's file)",
     world_files("{ stdin := some [] }"), world="World.lean")
# wc's row has a stdin file (scripts/tracker/classics/wc.input): a getchar
# world whose stdin differs from it in its last byte, or has none, is
# refused by Lean's probe; one with exactly its bytes is a draft's SKIP
# (StdinOK, below).
wc_in = "scripts/tracker/classics/wc.input"
with open(os.path.join(root, wc_in), "rb") as f:
    wc_bytes = f.read()
lit = lambda bs: "[" + ", ".join(f"{b}#8" for b in bs) + "]"
wc_why = (f"the world's stdin is not the bytes of the row's stdin file {wc_in} ({len(wc_bytes)} bytes, SHA-256"
          f" {__import__('hashlib').sha256(wc_bytes).hexdigest()})")
case("StdinBad", lambda ns: wc_why,
     world_files("{ libc := [.getchar, .printf], stdin := some " + lit(wc_bytes[:-1] + bytes([wc_bytes[-1] ^ 1])) + " }"),
     world="World.lean", program="wc", libc=["getchar", "printf"])
case("StdinNone", lambda ns: f"the world has no stdin, and the row's programs.toml row has the stdin file {wc_in}",
     world_files("{ libc := [.getchar, .printf] }"), world="World.lean", program="wc", libc=["getchar", "printf"])
case("StdinOK", None, world_files("{ libc := [.getchar, .printf], stdin := some " + lit(wc_bytes) + " }"),
     world="World.lean", program="wc", libc=["getchar", "printf"])
# A world whose stdin is an empty file, `some []` (StdinEmpty, below).
case("StdinEmpty", None, world_files("{ libc := [.getchar, .printf], stdin := some [] }"),
     world="World.lean", program="wc", libc=["getchar", "printf"])
case("Libc", lambda ns: "the world's libc is not the row's (putchar)",
     world_files("{ libc := [.putchar, .memset] }"), world="World.lean")
case("Fact", lambda ns: f"the C and machine statements ({ns}.CSpec, {ns}.MachineSpec) do not state the same"
                        " units, world and fact",
     lambda ns: {"Spec.lean": spec(ns, "{}", m_fact="39088170")})
case("Interp", lambda ns: f"the math module {ns}.Math imports the semantics",
     lambda ns: {"Spec.lean": spec(ns, "{}"),
                 "Math.lean": f"import LeanCFrontend.Interp.Run\nnamespace {ns}\ntheorem fact : True := trivial\n"
                              f"end {ns}\n"},
     math="Math.lean", fact="fact")
case("Owner", lambda ns: f"{ns}.CSpec: the statement is declared in {ns}.Defs, not {ns}.Spec",
     lambda ns: {"Defs.lean": spec(ns, "{}", m=False),
                 "Spec.lean": spec(ns, "{}", imports=(f"{ns}.Defs",), c=False)})
case("OwnerM", lambda ns: f"{ns}.MachineSpec: the statement is declared in {ns}.Defs, not {ns}.Spec",
     lambda ns: {"Defs.lean": spec(ns, "{}", c=False),
                 "Spec.lean": spec(ns, "{}", imports=(f"{ns}.Defs",), m=False)})
# A row of several units (theoremrows.units_recipe): the first linked and
# run programs.toml row of several units, its units' constants in a
# scratch ast module (each fib's program: the probe checks the list, and
# theorem-ast.py the documents). Its statements listing them in link order
# are a draft's two SKIPs (Units, in theorems-scratch-units.ok); the units
# out of order, one missing, one extra, or one constant of another name
# refuse both statements. None written without such a row.
sys.path.insert(0, os.path.join(root, "scripts", "tracker"))
import theoremrows


def recipe(p):
    try:
        return theoremrows.units_recipe(p["name"], p)
    except ValueError:
        return None


multi = next((p for p in theoremrows.programs(os.path.join(root, "scripts", "tracker", "programs.toml")).values()
              if p.get("link") and p.get("run") and theoremrows.several_units(p) and recipe(p)), None)
units_cases = []


def units_case(name, why, consts, listed):
    ns = f"TrackerTheorems.{scr}.{name}"
    d = os.path.join(base, name)
    os.makedirs(d)
    defs = "".join(f"def {c} : LeanCFrontend.Ast.Program := {fib}\n" for c in consts)
    say = "(Common.Says {} (Common.Piece '\\n' 38 \"39088169\"))"
    units = "[" + ", ".join(f"{ns}.{c}" for c in listed) + "]"
    files = {"Units.lean": f"import TrackerTheorems.Fib.Program\nnamespace {ns}\n{defs}end {ns}\n",
             "Spec.lean": f"import {ns}.Units\nimport TrackerTheorems.Statements\nnamespace {ns}\nopen TrackerTheorems\n"
                          f"def CSpec : Prop := Common.CSpecOf {units} {{}} {say}\n"
                          f"def MachineSpec : Prop := Common.MachineSpecOf {units} {{}} {say}\nend {ns}\n"}
    for fn, text in files.items():
        with open(os.path.join(d, fn), "w", encoding="utf-8") as f:
            f.write(text)
    r = dict(program=multi["name"], namespace=ns, ast=f"TrackerTheorems/{scr}/{name}/Units.lean",
             file=f"TrackerTheorems/{scr}/{name}/Spec.lean", statements=["CSpec", "MachineSpec"],
             summary="A scratch statement")
    with open(os.path.join(out_dir, f"theorems-scratch-{name}.toml"), "w", encoding="utf-8") as f:
        f.write("[[theorem]]\n" + "".join(f"{k} = {json.dumps(v, ensure_ascii=False)}\n" for k, v in r.items()))
    with open(os.path.join(out_dir, f"theorems-scratch-{name}.expect"), "w", encoding="utf-8") as f:
        f.write("".join(f"SKIP {multi['name']}: the statement {ns}.{st} checks; no proof named yet\n" if why is None else
                        f"FAIL {multi['name']}: the statement {ns}.{st}: {why(ns)}\n" for st in r["statements"]))
    units_cases.append(name)


if multi:
    cs = [c for c, _, _ in recipe(multi)["units"]]
    n = len(cs)
    first = lambda ns: f"{ns}.CSpec: unit 1 of the statement is not {ns}.{cs[0]}, declared in {ns}.Units"
    units_case("Units", None, cs, cs)
    units_case("UnitsOrder", first, cs, [cs[1], cs[0]] + cs[2:])
    units_case("UnitsMissing", lambda ns: f"{ns}.CSpec: the statement has {n - 1} units, and the row {n}", cs, cs[:-1])
    units_case("UnitsExtra", lambda ns: f"{ns}.CSpec: the statement has {n + 1} units, and the row {n}", cs, cs + cs[:1])
    units_case("UnitsName", first, [cs[0] + "_x"] + cs[1:], [cs[0] + "_x"] + cs[1:])
# General rows (kind = "general", theorem-proofs.py's general_text), with
# a scratch statements list each (theorem-proofs.py --statements),
# statements about every k, each naming the units constant
# `General.units` of its file and its place's generic statement. Of the
# first linked and run row of several units, when programs.toml has one:
# both listed, two SKIPs, exit status 0 (General); the units out of order,
# both refused (GeneralOrder). The rest are of fib's one unit, in a
# scratch ast module, on every table: the C statement alone, one SKIP
# (GeneralOne); the machine statement not listed (GeneralUnlisted),
# listed with another module (GeneralWrongModule), naming the list of
# units, not `General.units` (GeneralNoUnits), naming CSpecOf in its place
# (GeneralWrongTemplate), or not listed on a host whose program module's
# check was a SKIP (--skip, GeneralSkipUnlisted): its FAIL beside the C
# statement's SKIP (under --skip, a SKIP that says the listing was
# checked); the C statement a theorem (GeneralTheorem), a predicate of a
# Nat (GeneralNatParam) or with a universe parameter (GeneralUniverse):
# its FAIL; a list whose unit is another namespace's `program`, declared
# in the row's ast module (GeneralOtherProgram): refused. A statements list
# naming a statement twice (GeneralDup) or with CRLF line ends
# (GeneralCRLF): refused (exit status 2), no verdict. Each line of
# theorems-scratch-general is the case, the exit status it owes and the
# program named with --skip (or -).
general_cases = []


def general_case(name, rc, expect, one=False, order=None, machine_units="units", statements=("GSpec", "GMachineSpec"),
                 listing=None, universe=False, units_list=None, skip=False, extra_defs="", c_stmt=None, m_stmt=None):
    ns = f"TrackerTheorems.{scr}.{name}"
    d = os.path.join(base, name)
    os.makedirs(d)
    prog = "fib" if one else multi["name"]
    cs = ["program"] if one else [c for c, _, _ in recipe(multi)["units"]]
    defs = "".join(f"def {c} : LeanCFrontend.Ast.Program := {fib}\n" for c in cs) + extra_defs
    lst = units_list(ns) if units_list else "[" + ", ".join(f"{ns}.{c}" for c in (order or cs)) + "]"
    say = "(Common.Says {} (Common.Piece '\\n' k \"x\"))"
    mu = lst if machine_units != "units" else "General.units"
    c_head = "def GSpec.{u} : Prop := ∀ (_ : PUnit.{u}) (k : Nat)," if universe else "def GSpec : Prop := ∀ k : Nat,"
    stmts = {"GSpec": c_stmt(say) if c_stmt else f"{c_head} Common.CSpecOf General.units {{}} {say}\n",
             "GMachineSpec": m_stmt(say) if m_stmt else
             f"def GMachineSpec : Prop := ∀ k : Nat, Common.MachineSpecOf {mu} {{}} {say}\n"}
    files = {"Units.lean": f"import TrackerTheorems.Fib.Program\nnamespace {ns}\n{defs}end {ns}\n",
             "Spec.lean": f"import {ns}.Units\nimport TrackerTheorems.Statements\nnamespace {ns}\nopen TrackerTheorems\n"
                          f"def General.units : List LeanCFrontend.Ast.Program := {lst}\n"
                          + "".join(stmts[st] for st in statements) + f"end {ns}\n"}
    for fn, text in files.items():
        with open(os.path.join(d, fn), "w", encoding="utf-8") as f:
            f.write(text)
    spec_mod = f"TrackerTheorems.{scr}.{name}.Spec"
    path = os.path.join(out_dir, f"theorems-scratch-{name}.statements")
    r = dict(program=prog, kind="general", namespace=ns, ast=f"TrackerTheorems/{scr}/{name}/Units.lean",
             file=f"TrackerTheorems/{scr}/{name}/Spec.lean", statements=list(statements),
             summary="A scratch general statement")
    with open(os.path.join(out_dir, f"theorems-scratch-{name}.toml"), "w", encoding="utf-8") as f:
        f.write("[[theorem]]\n" + "".join(f"{k} = {json.dumps(v, ensure_ascii=False)}\n" for k, v in r.items()))
    with open(path, "w", encoding="utf-8", newline="") as f:
        f.write(listing(ns, spec_mod) if listing else
                "# A scratch statements list\n" + "".join(f"{spec_mod} {ns}.{st}\n" for st in statements))
    with open(os.path.join(out_dir, f"theorems-scratch-{name}.expect"), "w", encoding="utf-8") as f:
        f.write("".join(expect(prog, ns, spec_mod, path)))
    general_cases.append(f"{name} {rc} {prog if skip else '-'}")


def g_skip(prog, ns, st, path):
    return f"SKIP {prog}: the general statement {ns}.{st} checks and is listed in {path}; its proof is not checked here\n"


def g_fail(prog, ns, st, why):
    return f"FAIL {prog}: the statement {ns}.{st}: {why}\n"


def only_c(ns, m):
    return f"{m} {ns}.GSpec\n"


if multi:
    gcs = [c for c, _, _ in recipe(multi)["units"]]
    general_case("General", 0, lambda p, ns, m, l: [g_skip(p, ns, "GSpec", l), g_skip(p, ns, "GMachineSpec", l)])
    general_case("GeneralOrder", 1, lambda p, ns, m, l: [
        g_fail(p, ns, st, f"{ns}.General.units: unit 1 of the list is not {ns}.{gcs[0]}, declared in {ns}.Units")
        for st in ("GSpec", "GMachineSpec")], order=[gcs[1], gcs[0]] + gcs[2:])
# The rest are rows of fib's one unit, whatever programs.toml's rows of
# several units are.
general_case("GeneralOne", 0, lambda p, ns, m, l: [g_skip(p, ns, "GSpec", l)], one=True, statements=("GSpec",))
general_case("GeneralUnlisted", 1, lambda p, ns, m, l: [
    g_skip(p, ns, "GSpec", l),
    g_fail(p, ns, "GMachineSpec", f"the statement is not listed in {l} as `{m} {ns}.GMachineSpec`")],
    one=True, listing=only_c)
general_case("GeneralWrongModule", 1, lambda p, ns, m, l: [
    g_skip(p, ns, "GSpec", l),
    g_fail(p, ns, "GMachineSpec", f"the statement is not listed in {l} as `{m} {ns}.GMachineSpec` (it is listed"
                                  f" with {ns}.Units)")],
    one=True, listing=lambda ns, m: f"{m} {ns}.GSpec\n{ns}.Units {ns}.GMachineSpec\n")
general_case("GeneralNoUnits", 1, lambda p, ns, m, l: [
    g_skip(p, ns, "GSpec", l),
    g_fail(p, ns, "GMachineSpec", f"the statement does not name {ns}.General.units, the row's units")],
    one=True, machine_units="list")
# The machine place's generic statement wrong, its units right.
general_case("GeneralWrongTemplate", 1, lambda p, ns, m, l: [
    g_skip(p, ns, "GSpec", l),
    g_fail(p, ns, "GMachineSpec", "the statement does not name TrackerTheorems.Common.MachineSpecOf")],
    one=True, m_stmt=lambda say: f"def GMachineSpec : Prop := ∀ k : Nat, Common.CSpecOf General.units {{}} {say}\n")
# The C statement a theorem, or a predicate of a Nat: refused for that.
general_case("GeneralTheorem", 1, lambda p, ns, m, l: [
    g_fail(p, ns, "GSpec", "the statement is not a definition"), g_skip(p, ns, "GMachineSpec", l)],
    one=True, c_stmt=lambda say: "theorem GSpec : True := trivial\n")
general_case("GeneralNatParam", 1, lambda p, ns, m, l: [
    g_fail(p, ns, "GSpec", "the statement is not a proposition"), g_skip(p, ns, "GMachineSpec", l)],
    one=True, c_stmt=lambda say: f"def GSpec (k : Nat) : Prop := Common.CSpecOf General.units {{}} {say}\n")
general_case("GeneralSkipUnlisted", 1, lambda p, ns, m, l: [
    f"SKIP {p}: the general statement {ns}.GSpec is listed in {l} (checked); its Lean checks are skipped: its"
    " program module's check (theorem-ast.py) was a SKIP on this host\n",
    g_fail(p, ns, "GMachineSpec", f"the statement is not listed in {l} as `{m} {ns}.GMachineSpec`")],
    one=True, listing=only_c, skip=True)
general_case("GeneralUniverse", 1, lambda p, ns, m, l: [
    g_fail(p, ns, "GSpec", "the statement has universe parameters"), g_skip(p, ns, "GMachineSpec", l)],
    one=True, universe=True)
# Another namespace's `program`, declared in the row's own ast module: only
# the full name tells it from the row's.
general_case("GeneralOtherProgram", 1, lambda p, ns, m, l: [
    g_fail(p, ns, "GSpec", f"{ns}.General.units: unit 1 of the list is not {ns}.program, declared in {ns}.Units")],
    one=True, statements=("GSpec",), extra_defs=f"def Other.program : LeanCFrontend.Ast.Program := {fib}\n",
    units_list=lambda ns: f"[{ns}.Other.program]")
general_case("GeneralDup", 2, lambda p, ns, m, l: ["listed twice"], one=True,
             listing=lambda ns, m: f"{m} {ns}.GSpec\n{m} {ns}.GSpec\n{m} {ns}.GMachineSpec\n")
general_case("GeneralCRLF", 2, lambda p, ns, m, l: ["which the lists' grammar refuses"], one=True,
             listing=lambda ns, m: f"{m} {ns}.GSpec\r\n{m} {ns}.GMachineSpec\r\n")
with open(os.path.join(out_dir, "theorems-scratch-general"), "w", encoding="utf-8") as f:
    f.write("".join(f"{c}\n" for c in general_cases))
with open(os.path.join(out_dir, "theorems-scratch-units"), "w", encoding="utf-8") as f:
    f.write("".join(f"{c}\n" for c in units_cases[1:]))
with open(os.path.join(out_dir, "theorems-scratch-units.ok"), "w", encoding="utf-8") as f:
    f.write("".join(f"{c}\n" for c in units_cases[:1]))
PY
then fail "theorems: the scratch statements are written ($(tail -3 "$out/theorems-scratch.log"))"; fi
units_neg=(); units_ok=()
{ mapfile -t units_neg < "$out/theorems-scratch-units" && mapfile -t units_ok < "$out/theorems-scratch-units.ok"; } 2>/dev/null \
  || fail "theorems: the scratch rows of several units are listed"
if [ "${#units_ok[@]}" = 0 ]; then echo "SKIP theorems: a row of several units (no linked and run row of several units)"; fi
for nn in "${units_ok[@]}"; do
  LAKE_ARTIFACT_CACHE=false TMPDIR=${TMPDIR:-/var/tmp} python3 -I -B "$root/scripts/tracker/theorem-proofs.py" \
    --toml "$out/theorems-scratch-$nn.toml" > "$out/theorem-proofs-scratch-$nn.log" 2>&1; src=$?
  if [ "$src" = 0 ] && [ -s "$out/theorems-scratch-$nn.expect" ] \
      && [ "$(grep -E '^(PASS|FAIL|SKIP) ' "$out/theorem-proofs-scratch-$nn.log" | LC_ALL=C sort)" \
           = "$(LC_ALL=C sort "$out/theorems-scratch-$nn.expect")" ]; then
    pass "theorems: a scratch row of several units, its units listed in link order, checks ($nn)"
  else fail "theorems: a scratch row of several units, its units listed in link order, checks ($nn; exit $src: $(tail -2 "$out/theorem-proofs-scratch-$nn.log"))"; fi
done
general_rows=()
mapfile -t general_rows < "$out/theorems-scratch-general" 2>/dev/null \
  || fail "theorems: the scratch general rows are listed"
if [ "${#general_rows[@]}" = 0 ]; then echo "SKIP theorems: a general row (no scratch general rows were written)"; fi
# Each general case owes exactly its verdicts, in its exit status; a
# refused list (exit status 2) owes its reason and no verdict.
for gr in "${general_rows[@]}"; do
  read -r nn grc gskip <<< "$gr"
  gargs=(); [ "$gskip" = - ] || gargs=(--skip "$gskip")
  LAKE_ARTIFACT_CACHE=false TMPDIR=${TMPDIR:-/var/tmp} python3 -I -B "$root/scripts/tracker/theorem-proofs.py" \
    --toml "$out/theorems-scratch-$nn.toml" --statements "$out/theorems-scratch-$nn.statements" "${gargs[@]}" \
    > "$out/theorem-proofs-scratch-$nn.log" 2>&1; src=$?
  if [ "$grc" = 2 ]; then
    if [ "$src" = 2 ] && [ -s "$out/theorems-scratch-$nn.expect" ] \
        && grep -qF -- "$(cat "$out/theorems-scratch-$nn.expect")" "$out/theorem-proofs-scratch-$nn.log" \
        && ! grep -qE '^(PASS|FAIL|SKIP) ' "$out/theorem-proofs-scratch-$nn.log"; then
      pass "theorems: a scratch general row's statements list is refused ($nn)"
    else fail "theorems: a scratch general row's statements list is refused ($nn; exit $src: $(tail -2 "$out/theorem-proofs-scratch-$nn.log"))"; fi
  elif [ "$src" = "$grc" ] && [ -s "$out/theorems-scratch-$nn.expect" ] \
      && [ "$(grep -E '^(PASS|FAIL|SKIP) ' "$out/theorem-proofs-scratch-$nn.log" | LC_ALL=C sort)" \
           = "$(LC_ALL=C sort "$out/theorems-scratch-$nn.expect")" ]; then
    pass "theorems: a scratch general row gives the verdicts it owes ($nn)"
  else fail "theorems: a scratch general row gives the verdicts it owes ($nn; exit $src: $(tail -2 "$out/theorem-proofs-scratch-$nn.log"))"; fi
done
for nn in Stdin StdinBad StdinNone Libc Fact Interp Owner OwnerM "${units_neg[@]}"; do
  LAKE_ARTIFACT_CACHE=false TMPDIR=${TMPDIR:-/var/tmp} python3 -I -B "$root/scripts/tracker/theorem-proofs.py" \
    --toml "$out/theorems-scratch-$nn.toml" > "$out/theorem-proofs-scratch-$nn.log" 2>&1; src=$?
  sok=1
  while IFS= read -r want; do grep -Fxq -- "$want" "$out/theorem-proofs-scratch-$nn.log" || sok=0; done \
    < "$out/theorems-scratch-$nn.expect"
  if [ "$src" = 1 ] && [ "$sok" = 1 ] && [ -s "$out/theorems-scratch-$nn.expect" ] \
      && [ "$(grep -cE '^(PASS|FAIL|SKIP) ' "$out/theorem-proofs-scratch-$nn.log")" = 2 ]; then
    pass "theorems: a scratch row's statements are refused ($nn)"
  else fail "theorems: a scratch row's statements are refused ($nn; exit $src: $(tail -2 "$out/theorem-proofs-scratch-$nn.log"))"; fi
done
# A getchar draft whose world's stdin is exactly wc's stdin file: both
# statements a SKIP (the pair probe accepts it), exit 0: the verdict
# lines are exactly the expected ones, the CSpec's and the MachineSpec's.
LAKE_ARTIFACT_CACHE=false TMPDIR=${TMPDIR:-/var/tmp} python3 -I -B "$root/scripts/tracker/theorem-proofs.py" \
  --toml "$out/theorems-scratch-StdinOK.toml" > "$out/theorem-proofs-scratch-StdinOK.log" 2>&1; src=$?
if [ "$src" = 0 ] && [ "$(wc -l < "$out/theorems-scratch-StdinOK.expect")" = 2 ] \
    && grep -E '^(PASS|FAIL|SKIP) ' "$out/theorem-proofs-scratch-StdinOK.log" | cmp -s - "$out/theorems-scratch-StdinOK.expect"; then
  pass "theorems: a getchar draft whose world's stdin is its row's stdin file is accepted (StdinOK)"
else fail "theorems: a getchar draft whose world's stdin is its row's stdin file is accepted (StdinOK; exit $src: $(tail -2 "$out/theorem-proofs-scratch-StdinOK.log"))"; fi
# Through Lean's pair probe, with the row's stdin file stood in for
# (row_stdin replaced, as no committed file has these names): an empty
# file against a world whose stdin is `some []` (StdinEmpty), both
# statements a SKIP; and wc's bytes under a path holding a line separator
# (U+2028) against StdinBad's world, both a FAIL whose reason, as the
# checker reads Lean's error, is one line: the path escaped, then the
# byte count and the SHA-256.
if LAKE_ARTIFACT_CACHE=false TMPDIR=${TMPDIR:-/var/tmp} python3 -I -B - "$root" "$out" \
    > "$out/theorems-stdin-probe.log" 2>&1 <<'PY'
import hashlib, importlib.util, os, sys
root, out = sys.argv[1:3]
spec = importlib.util.spec_from_file_location("theorem_proofs", os.path.join(root, "scripts", "tracker",
                                                                             "theorem-proofs.py"))
tp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tp)
progs = tp.programs_rows()


def verdicts(name, stdin):
    r = tp.load_rows(os.path.join(out, f"theorems-scratch-{name}.toml"))[0]
    tp.row_stdin = lambda q: stdin
    return tp.row_verdicts(r, progs[r["program"]])


with open(os.path.join(root, "scripts", "tracker", "classics", "wc.input"), "rb") as f:
    wc = f.read()
empty = verdicts("StdinEmpty", ("in/empty.input", b""))
bad = verdicts("StdinBad", ("in/a\u2028part.input", wc))
want = (f"the world's stdin is not the bytes of the row's stdin file in/a\\u2028part.input ({len(wc)} bytes,"
        f" SHA-256 {hashlib.sha256(wc).hexdigest()})")
print(empty)
print(bad)
sys.exit(0 if [v[0] for v in empty] == ["SKIP", "SKIP"] and [v[0] for v in bad] == ["FAIL", "FAIL"]
         and all(v[3] == want for v in bad) else 1)
PY
then pass "theorems: an empty stdin file matches a world's some [], and a path with a line separator is one line of a reason, with its byte count and SHA-256"
else fail "theorems: an empty stdin file and a path with a line separator through the pair probe ($(tail -3 "$out/theorems-stdin-probe.log"))"; fi
trap - HUP INT TERM EXIT
scr_clean
# A row with one proof broken owes that FAIL and the other's PASS (exit
# status 1).
for nn in mixedc mixedm; do
  if [ ! -s "$out/theorems-$nn.expect" ]; then
    echo "SKIP theorems: one broken proof does not fail its sibling ($nn; no proved row)"; continue; fi
  TMPDIR=${TMPDIR:-/var/tmp} python3 -I -B "$root/scripts/tracker/theorem-proofs.py" --toml "$out/theorems-$nn.toml" \
    > "$out/theorem-proofs-$nn.log" 2>&1; src=$?
  sok=1
  while IFS= read -r want; do grep -Fxq -- "$want" "$out/theorem-proofs-$nn.log" || sok=0; done \
    < "$out/theorems-$nn.expect"
  if [ "$src" = 1 ] && [ "$sok" = 1 ] && [ "$(grep -cE '^(PASS|FAIL|SKIP) ' "$out/theorem-proofs-$nn.log")" = 2 ]; then
    pass "theorems: one broken proof does not fail its sibling ($nn)"
  else fail "theorems: one broken proof does not fail its sibling ($nn; exit $src: $(tail -2 "$out/theorem-proofs-$nn.log"))"; fi
done
# A row without its summary: the table is refused (exit status 2), before
# any statement is checked.
if ! python3 -I -B - "$root/scripts/tracker" "$root/scripts/tracker/theorems.toml" "$out/theorems-nosummary.toml" <<'PY'
import json, sys
sys.path.insert(0, sys.argv[1])
import tomlsubset
with open(sys.argv[2], encoding="utf-8") as f:
    rows = tomlsubset.loads(f.read()).get("theorem", [])
rows = [{k: v for k, v in r.items() if k != "summary"} if i == 0 else r for i, r in enumerate(rows)]
with open(sys.argv[3], "w", encoding="utf-8") as f:
    f.write("\n".join("[[theorem]]\n" + "".join(f"{k} = {json.dumps(v, ensure_ascii=False)}\n" for k, v in r.items())
                      for r in rows))
PY
then fail "theorems: the table without a summary is written"; fi
TMPDIR=${TMPDIR:-/var/tmp} python3 -I -B "$root/scripts/tracker/theorem-proofs.py" --toml "$out/theorems-nosummary.toml" \
  > "$out/theorem-proofs-nosummary.log" 2>&1; src=$?
if [ "$src" = 2 ] && grep -q "a row has the keys" "$out/theorem-proofs-nosummary.log" \
    && ! grep -qE '^(PASS|FAIL|SKIP) ' "$out/theorem-proofs-nosummary.log"; then
  pass "theorems: a row without its summary is refused"
else fail "theorems: a row without its summary is refused (exit $src: $(tail -2 "$out/theorem-proofs-nosummary.log"))"; fi
# A general row (kind = "general") broken in one key, or in the pair math
# and fact: the table is refused (exit status 2), before any statement is
# checked, for that reason: another kind, a sample row's key (proofs,
# world, libc, math alone, fact alone, or both), three statements, or one
# statement named twice. The first row of the table, made general, is the
# base of each.
if ! python3 -I -B - "$root/scripts/tracker" "$root/scripts/tracker/theorems.toml" "$out" <<'PY'
import json, sys
sys.path.insert(0, sys.argv[1])
import tomlsubset
with open(sys.argv[2], encoding="utf-8") as f:
    rows = tomlsubset.loads(f.read()).get("theorem", [])
g = {k: v for k, v in rows[0].items() if k not in ("proofs", "world", "libc", "math", "fact")}
g["kind"] = "general"
cases = {"kind": (dict(g, kind="sample"), "kind, if given, is 'general'"),
         "proofs": (dict(g, proofs=rows[0]["statements"]), "a general row has no proofs"),
         "world": (dict(g, world="TrackerTheorems/Text.lean"), "a general row has no world"),
         "libc": (dict(g, libc=["putchar"]), "a general row has no libc"),
         "mathonly": (dict(g, math="TrackerTheorems/Text.lean"), "a general row has no math ("),
         "factonly": (dict(g, fact="fact"), "a general row has no fact ("),
         "fact": (dict(g, math="TrackerTheorems/Text.lean", fact="fact"), "a general row has no math, fact"),
         "three": (dict(g, statements=["A", "B", "C"]), "a general row's statements must be 1 or 2 distinct"),
         "twice": (dict(g, statements=["A", "A"]), "a general row's statements must be 1 or 2 distinct")}
for name, (r, why) in cases.items():
    with open(f"{sys.argv[3]}/theorems-general-{name}.toml", "w", encoding="utf-8") as f:
        f.write("\n".join("[[theorem]]\n" + "".join(f"{k} = {json.dumps(v, ensure_ascii=False)}\n"
                                                    for k, v in x.items()) for x in [r] + rows[1:]))
    with open(f"{sys.argv[3]}/theorems-general-{name}.why", "w", encoding="utf-8") as f:
        f.write(why + "\n")
PY
then fail "theorems: the broken general tables are written"; fi
for nn in kind proofs world libc mathonly factonly fact three twice; do
  TMPDIR=${TMPDIR:-/var/tmp} python3 -I -B "$root/scripts/tracker/theorem-proofs.py" --toml "$out/theorems-general-$nn.toml" \
    > "$out/theorem-proofs-general-$nn.log" 2>&1; src=$?
  if [ "$src" = 2 ] && grep -qF -- "$(cat "$out/theorems-general-$nn.why")" "$out/theorem-proofs-general-$nn.log" \
      && ! grep -qE '^(PASS|FAIL|SKIP) ' "$out/theorem-proofs-general-$nn.log"; then
    pass "theorems: a general row with a broken key is refused ($nn)"
  else fail "theorems: a general row with a broken key is refused ($nn; exit $src: $(tail -2 "$out/theorem-proofs-general-$nn.log"))"; fi
done
# theorem-ast.py's header list takes absolute paths only: a header line
# whose path has lost its leading slash makes the list malformed (a FAIL),
# not a header this host lacks (a SKIP).
if python3 -I -B - "$root/scripts/tracker/theorem-ast.py" "$root/TrackerTheorems/Fib/Program.lean" <<'PY'
import importlib.util, sys
spec = importlib.util.spec_from_file_location("theorem_ast", sys.argv[1])
ta = importlib.util.module_from_spec(spec)
sys.dont_write_bytecode = True
spec.loader.exec_module(ta)
h = "0" * 64
good = f"System headers: 1\n    {h}  /usr/include/stdio.h\n\n"
bad = f"System headers: 1\n    {h}  usr/include/stdio.h\n\n"
ok = ta.listed_headers(good) == [(h, "/usr/include/stdio.h")] and ta.listed_headers(bad) is None
# The document line: one generated literal, of the recorded digest.
with open(sys.argv[2], encoding="utf-8") as f:
    mod = f.read()
i = mod.index("  ast_document% ") + len("  ast_document% ") + 1
other = mod[:i] + ("a" if mod[i] != "a" else "b") + mod[i + 1:]
ok = ok and ta.document_ok(mod) is None and ta.document_ok(other) is not None \
    and ta.document_ok(mod.replace("  ast_document% ", "  ast_document% \"\" ++ ", 1)) is not None
# Regeneration overwrites only the row's generated module: one whose
# document changed is that, a hand-written one quoting its title is not.
hand = "/-\n# fib: the program (generated; do not edit)\n-/\ndef program := 1\n"
ok = ok and ta.wrapper(other) == ta.wrapper(mod) and ta.wrapper(hand) != ta.wrapper(mod)
# ... and one whose header list grew from none, or shrank to none, is too.
row = {"program": "fib", "namespace": "N", "src": "s.c"}
none_ = ta.module_text(row, "d", [], "lean-cc x", "0" * 64)
some_ = ta.module_text(row, "d", [("1" * 64, "/usr/include/a.h"), ("2" * 64, "/usr/include/b.h")], "lean-cc x", "0" * 64)
ok = ok and ta.wrapper(none_) == ta.wrapper(some_)
sys.exit(0 if ok else 1)
PY
then pass "theorems: a relative header path makes the header list malformed; a document not of its digest is refused"
else fail "theorems: a relative header path makes the header list malformed; a document not of its digest is refused"; fi
# A classic that is no bench workload is one source of this repository,
# with nothing else that would change the unit: a row with defines, two
# sources, another record or kind, or a path out of the repository is
# refused.
if python3 -I -B - "$root/scripts/tracker/theorem-ast.py" <<'PY'
import importlib.util, os, sys
spec = importlib.util.spec_from_file_location("theorem_ast", sys.argv[1])
ta = importlib.util.module_from_spec(spec)
sys.dont_write_bytecode = True
spec.loader.exec_module(ta)
base = {"name": "p", "title": "t", "kind": "classic", "record": "repo", "root": "scripts/tracker/classics",
        "srcs": ["p.c"], "link": True, "run": True}
def refused(p):
    try:
        ta.repo_source("p", p)
    except ta.InputError:
        return True
    return False
ok = ta.repo_source("p", base) == "scripts/tracker/classics/p.c"
# An empty list of build settings adds nothing.
ok = ok and ta.repo_source("p", dict(base, defs=[], incs=[], repo_incs=[], repo_srcs=[], libs=[], gen=[])) \
    == "scripts/tracker/classics/p.c"
# A name beginning with two dots is in the repository.
ok = ok and ta.repo_source("p", dict(base, root=".", srcs=["..x/p.c"])) == "..x/p.c"
# What only its run is given does not change the unit: wc's row has stdin.
ok = ok and ta.repo_source("p", dict(base, args=["x"], stdin="i.txt", unset_env=["E"], inputs=["d"])) \
    == "scripts/tracker/classics/p.c"
progs = ta.theoremrows.programs(ta.PROGRAMS)
ok = ok and ta.repo_source("wc", progs["wc"]) == os.path.normpath(os.path.join(progs["wc"]["root"], progs["wc"]["srcs"][0]))
for bad in ({"defs": ["-DN=1"]}, {"srcs": ["a.c", "b.c"]}, {"record": "zlib"}, {"root": "../x"},
            {"repo_srcs": ["d.c"]}, {"incs": ["i"]}, {"srcs": ["/abs.c"]}, {"srcs": [""]}, {"srcs": ["../../../../p.c"]}, {"kind": "software"}):
    ok = ok and refused(dict(base, **bad))
sys.exit(0 if ok else 1)
PY
then pass "theorems: a classic of one repository source is its own source, its run's settings aside (wc); one with defines, units, includes, no source, another kind or a path outside the repository is refused"
else fail "theorems: a classic of one repository source is its own source, its run's settings aside (wc); one with defines, units, includes, no source, another kind or a path outside the repository is refused"; fi
# A row of several units elaborates when a unit is deep: ast_document%'s
# term nests a `let` for each entry of the unit's frontend type table
# (Embed.freezeLit), and a real program's unit has thousands of them
# (a real one needed a depth over 32768), beyond Lean's default maxRecDepth
# (512). A scratch row of two units, a shallow one and then a deep one
# (3000 globals, each an array of another length, so 3000 distinct fixed
# array types): its module, as units_module_text writes it, has the line
# `set_option maxRecDepth 200000 in` before each unit's constant, and
# elaborates; the same module without the line of the deep unit, the
# second, does not (so the unit is deep enough to show the line matters).
if lake_scratch; then
  deep=$lake_dir
  if python3 -I -B - "$root/scripts/tracker/theorem-ast.py" "$cc" "$deep" <<'PY'
import importlib.util, os, sys
spec = importlib.util.spec_from_file_location("theorem_ast", sys.argv[1])
ta = importlib.util.module_from_spec(spec)
sys.dont_write_bytecode = True
spec.loader.exec_module(ta)
cc, d = sys.argv[2], sys.argv[3]
srcs = {"shallow": "int shallow(void) { return 1; }\n",
        "deep": "".join(f"int g{k}[{k + 1}];\n" for k in range(3000)) + "int main(void) { return g2999[0]; }\n"}
docs = []
for name in ("shallow", "deep"):
    u = os.path.join(d, name)
    os.makedirs(u)
    with open(os.path.join(u, name + ".c"), "w", encoding="utf-8") as f:
        f.write(srcs[name])
    docs.append(ta.record_of(cc, ["-O1", "-std=gnu17", "-c", "-x", "c", name + ".c"], name + ".c", u, u)["unit"]["document"])
row = {"program": "deep", "namespace": "TrackerTheorems.ScratchDeep",
       "recipe": {"units": [("shallow", "repo", "shallow.c"), ("deep", "repo", "deep.c")], "incs": [], "defs": [],
                  "record": "repo"}}
text = ta.units_module_text(row, docs, [], ["0" * 64, "0" * 64], [])
line = "set_option maxRecDepth 200000 in\n"
k = text.rindex(line)
ok = text.count(line) == 2 and text.index(line) < text.index("def shallow ") < k < text.index("def deep ")
for name, t in (("Deep.lean", text), ("Shallow.lean", text[:k] + text[k + len(line):])):
    with open(os.path.join(d, name), "w", encoding="utf-8") as f:
        f.write(t)
sys.exit(0 if ok else 1)
PY
  then
    (cd "$root" && TMPDIR="$deep" lake lean "$deep/Deep.lean") > "$out/theorems-deep.log" 2>&1; drc=$?
    (cd "$root" && TMPDIR="$deep" lake lean "$deep/Shallow.lean") > "$out/theorems-shallow.log" 2>&1; shrc=$?
    if [ "$drc" = 0 ] && [ "$shrc" != 0 ] && grep -q "maximum recursion depth" "$out/theorems-shallow.log"; then
      pass "theorems: a row of several units whose second unit is deep (3000 types) elaborates, and needs that unit's maxRecDepth line"
    else fail "theorems: a row of several units whose second unit is deep (3000 types) elaborates, and needs that unit's maxRecDepth line (exit $drc: $(tail -2 "$out/theorems-deep.log"); without the line, exit $shrc: $(tail -2 "$out/theorems-shallow.log"))"; fi
  else fail "theorems: a deep scratch row's module is written, with a maxRecDepth 200000 line before each unit"; fi
  rm -rf -- "$deep"
else fail "theorems: no scratch directory for the deep unit's module"; fi
fi # theorems

if area tracker; then
# --- The software tracker's scripts (scripts/tracker, docs/TRACKER.md).
# This block follows the theorems block (#1599). Where both areas are
# selected and that area's bench/fetch.sh provided its fetched record
# verified (thm_rec_ok), into
# $thm_cache ($BENCH_CACHE, or tests/out/theorem-bench), tracker_test.py's
# build of the theorem rows' drivers reads that cache, as
# VCC_TRACKER_RECORD_CACHE; otherwise it reads $BENCH_CACHE or
# .cache/bench, as before. Either way the check is made only where gcc is
# on PATH and the cache has the record's directory, and it then verifies the
# record again (bench/fetch.sh --verify-only) before building from it: a
# record directory that does not verify is its FAIL. A handed-over cache
# without the record's directory is tracker_test.py's FAIL.
trk_rec=
if [ "${thm_rec_ok:-0}" = 1 ]; then trk_rec=$thm_cache; fi
VCC_TRACKER_RECORD_CACHE="$trk_rec" VCC_TRACKER_LEAN_CC="$cc" python3 -I "$root/tests/tracker_test.py" > "$out/tracker-test.log" 2>&1; trc=$?
sub_harness "tracker unit tests" tracker "$out/tracker-test.log" "$trc"
# The external proofs (docs/design/EXTERNAL-PROOFS.md): the table, the
# records, the page's status and the checker, on local fixture
# repositories built with the pinned toolchain (no network).
python3 -I "$root/tests/externals_test.py" > "$out/externals-test.log" 2>&1; xrc=$?
sub_harness "external proofs unit tests" externals "$out/externals-test.log" "$xrc"
fi # tracker

if area libc; then
# --- The contract libraries' header units (VerifiedCCSpec/C/Libc/Library.lean,
# #238). Each generated module is the unit lean-cc records now for its
# library's header-only source (SKIP on a host whose system headers are not
# those the module lists). Then the check is run on a scratch copy of the
# repository's scripts and sources in which the module's document is one
# byte off, and must fail: it compares the module, not only its header list.
# Last, the same copy without a readable library source must say so.
TMPDIR=${TMPDIR:-/var/tmp} python3 -I -B "$root/scripts/libc/headers.py" --lean-cc "$cc" --check > "$out/libc-headers.log" 2>&1; lrc=$?
grep -E '^(PASS|FAIL|SKIP) ' "$out/libc-headers.log"
passes=$((passes + $(grep -c '^PASS ' "$out/libc-headers.log")))
fails=$((fails + $(grep -c '^FAIL ' "$out/libc-headers.log")))
if [ "$lrc" -ne 0 ] && ! grep -q '^FAIL ' "$out/libc-headers.log"; then
  fail "headers.py exited $lrc: $(tail -3 "$out/libc-headers.log")"; fi
if [ "$(grep -c -E '^(PASS|FAIL|SKIP) ' "$out/libc-headers.log")" -lt 1 ]; then
  fail "headers.py gave no verdict: $(tail -3 "$out/libc-headers.log")"; fi
lscr=$(mktemp -d "${TMPDIR:-/var/tmp}/libc-headers.XXXXXX")
mkdir -p "$lscr/scripts/tracker" "$lscr/scripts/libc" "$lscr/VerifiedCCSpec/C/Libc/Glibc"
cp "$root/scripts/tracker/"*.py "$lscr/scripts/tracker/"
cp "$root/scripts/libc/headers.py" "$root/scripts/libc/glibc.c" "$lscr/scripts/libc/"
# The document's version field changed (its digest line kept): the module
# no longer records the document its digest names.
python3 -I -B - "$root/VerifiedCCSpec/C/Libc/Glibc/Headers.lean" "$lscr/VerifiedCCSpec/C/Libc/Glibc/Headers.lean" <<'PY'
import sys
s = open(sys.argv[1], encoding="utf-8").read()
key = '\\"version\\":1,'
assert s.count(key) >= 1, "no version field in the document"
open(sys.argv[2], "w", encoding="utf-8").write(s.replace(key, key.replace("1", "2"), 1))
PY
TMPDIR=${TMPDIR:-/var/tmp} python3 -I -B "$lscr/scripts/libc/headers.py" --lean-cc "$cc" --check > "$out/libc-headers-tampered.log" 2>&1
if grep -q '^FAIL glibc: VerifiedCCSpec/C/Libc/Glibc/Headers.lean has a document whose digest' "$out/libc-headers-tampered.log"; then
  passes=$((passes+1)); echo "PASS libc: a tampered header module is refused"
else fail "libc: a tampered header module is not refused: $(tail -3 "$out/libc-headers-tampered.log")"; fi
# The library's source missing, then a directory in its place (the module
# itself untouched): the check gives its one verdict, that it cannot read the
# source, and exits 1, rather than stopping with a traceback (#1203).
if ! cp "$root/VerifiedCCSpec/C/Libc/Glibc/Headers.lean" "$lscr/VerifiedCCSpec/C/Libc/Glibc/Headers.lean"; then
  fail "libc: cannot restore the scratch header module"
elif ! mv "$lscr/scripts/libc/glibc.c" "$lscr/scripts/libc/glibc.c.moved"; then
  fail "libc: cannot move the scratch library source"
else
  for nosrc in missing directory; do
    if [ "$nosrc" = directory ] && ! mkdir "$lscr/scripts/libc/glibc.c"; then
      fail "libc: cannot make a directory at the scratch library source"; continue; fi
    TMPDIR=${TMPDIR:-/var/tmp} python3 -I -B "$lscr/scripts/libc/headers.py" --lean-cc "$cc" --check > "$out/libc-headers-nosrc-$nosrc.log" 2>&1; nrc=$?
    if [ "$nrc" -eq 1 ] && [ "$(grep -c -E '^(PASS|FAIL|SKIP) ' "$out/libc-headers-nosrc-$nosrc.log")" -eq 1 ] \
       && grep -q -F 'FAIL glibc: cannot read scripts/libc/glibc.c: ' "$out/libc-headers-nosrc-$nosrc.log" \
       && [ "$(grep -c -F 'FAIL glibc: cannot read scripts/libc/glibc.c: ' "$out/libc-headers-nosrc-$nosrc.log")" -eq 1 ] \
       && ! grep -q '^Traceback' "$out/libc-headers-nosrc-$nosrc.log"; then
      passes=$((passes+1)); echo "PASS libc: an unreadable library source ($nosrc) is reported, not a traceback"
    else fail "libc: an unreadable library source ($nosrc) is not reported (exit $nrc): $(tail -3 "$out/libc-headers-nosrc-$nosrc.log")"; fi
  done
fi
rm -r "$lscr"
# printf's rendering in the stdio contracts (Libc.Fmt.render,
# VerifiedCCSpec/C/Libc/Stdio.lean) against gcc and glibc: the C program
# tests/lean/StdioRender.lean generates (its #guard checks the committed
# copy) writes what the Lean renderer's committed record says, byte for byte
# (the record is in hexadecimal, one case to a line; the output is put in
# hexadecimal to compare).
# The reference is glibc's only on a host whose gcc builds against glibc
# (its <stdio.h> defines __GLIBC__): elsewhere (a musl sysroot, say) the
# check is a SKIP, not a PASS labelled glibc's; a failure to tell, or a
# glibc whose gnu_get_libc_version probe fails, is a FAIL. The program is built as C17
# with format type errors refused, signedness included (-Wformat-signedness;
# C17 7.21.6.1p9: an argument of the wrong
# type would be undefined, so the bytes would not be defined C's), only the
# surplus-argument warning off (the case with an extra argument is
# deliberate, p2); a copy with an int passed for %u must be refused for that
# argument's type (gcc's diagnostic, in the C locale).
# The Lean side first: StdioRenderFixtureTests, whose trace has both
# fixtures (lakefile.toml), is up to date with them, so its #guards ran on
# these bytes.
# The flags of the strict build (C17 mode, format type errors refused,
# signedness included, the surplus-argument warning alone off).
srflags="-std=c17 -O0 -Wformat -Wformat-signedness -Werror=format -Werror=format-signedness -Wno-format-extra-args"
if ! (cd "$root" && lake --no-build build StdioRenderFixtureTests > "$out/stdio-render-lake.log" 2>&1); then
  fail "libc: StdioRenderFixtureTests is not built on the current fixtures (lake --no-build build StdioRenderFixtureTests fails); run lake build"
elif ! gcc -std=c17 -dM -E -x c -include stdio.h /dev/null > "$out/stdio-render-macros.txt" 2> "$out/stdio-render-glibc.log"; then
  fail "libc: cannot preprocess <stdio.h> with gcc to tell its C library: $(tail -2 "$out/stdio-render-glibc.log" | tr '\n' ' ')"
elif { grep -q '^#define __GLIBC__ ' "$out/stdio-render-macros.txt"; grc=$?; [ "$grc" -eq 1 ]; }; then
  echo "SKIP libc: printf's rendering against glibc: this host's gcc builds against a C library that is not glibc (its <stdio.h> defines no __GLIBC__), so its output is not glibc's reference"
elif [ "$grc" -ne 0 ]; then
  fail "libc: cannot read gcc's <stdio.h> macros to tell its C library (grep exit $grc)"
elif ! printf '#include <stdio.h>\n#include <gnu/libc-version.h>\nint main(void) { return puts(gnu_get_libc_version()) < 0; }\n' > "$out/stdio-render-glibc.c" \
     || ! gcc -std=c17 -o "$out/stdio-render-glibc" "$out/stdio-render-glibc.c" > "$out/stdio-render-glibc.log" 2>&1 \
     || ! "$out/stdio-render-glibc" > "$out/stdio-render-glibc.out" 2>> "$out/stdio-render-glibc.log" \
     || ! grep -qE '^[0-9]+\.[0-9]+' "$out/stdio-render-glibc.out"; then
  fail "libc: gcc's <stdio.h> defines __GLIBC__, but the gnu_get_libc_version probe does not build, run or print a version: $(tail -2 "$out/stdio-render-glibc.log" | tr '\n' ' ')"
elif ! gcc $srflags -o "$out/stdio-render" "$root/tests/lean/stdio-render.c" > "$out/stdio-render-cc.log" 2>&1; then
  fail "libc: tests/lean/stdio-render.c does not build with gcc $srflags: $(tail -3 "$out/stdio-render-cc.log")"
elif ! sed 's/(unsigned)(7u)/(int)(7)/' "$root/tests/lean/stdio-render.c" > "$out/stdio-render-badarg.c" \
     || cmp -s "$out/stdio-render-badarg.c" "$root/tests/lean/stdio-render.c"; then
  fail "libc: cannot make the stdio-render copy with an int argument for %u"
elif LC_ALL=C gcc $srflags -fsyntax-only "$out/stdio-render-badarg.c" > "$out/stdio-render-badarg.log" 2>&1; then
  fail "libc: gcc $srflags accepts the stdio-render copy with an int argument for %u (C17 7.21.6.1p9): its signedness check is off"
elif ! grep -qF "expects argument of type 'unsigned int', but argument" "$out/stdio-render-badarg.log"; then
  fail "libc: the stdio-render copy with an int argument for %u is refused, but not for that argument's type: $(tail -3 "$out/stdio-render-badarg.log")"
elif ! "$out/stdio-render" > "$out/stdio-render.bin" 2> "$out/stdio-render.err"; then
  fail "libc: the stdio-render program exits with a failure: $(tail -3 "$out/stdio-render.err")"
elif ! { od -An -v -tx1 "$out/stdio-render.bin" | tr -d ' \n' > "$out/stdio-render.hex"; } \
     || ! tr -d '\n' < "$root/tests/lean/stdio-render.out" > "$out/stdio-render.want"; then
  fail "libc: cannot put the stdio-render output or tests/lean/stdio-render.out in hexadecimal to compare"
else
  cmp -s "$out/stdio-render.hex" "$out/stdio-render.want"; crc=$?
  if [ "$crc" -eq 0 ]; then
    pass "libc: printf's rendering (Libc.Fmt.render) is glibc's ($(head -1 "$out/stdio-render-glibc.out")) on tests/lean/StdioRender.lean's cases, built as C17 with format type errors refused (an int for %u is)"
  elif [ "$crc" -eq 1 ]; then
    fail "libc: printf's rendering differs from glibc's: $(cmp "$out/stdio-render.hex" "$out/stdio-render.want" 2>&1 | head -1)"
  else fail "libc: cannot compare the stdio-render output with tests/lean/stdio-render.out (cmp exit $crc)"; fi
fi
fi # libc

if area link-image; then
# --- The linked-image check end to end (tests/link-image.sh).
"$root/tests/link-image.sh" > "$out/link-image.log" 2>&1; lrc=$?
sub_harness "link-image tests" link-image "$out/link-image.log" "$lrc"
fi # link-image

if area unwind; then
# --- The emitted CFI (docs/TRUST.md, *Call frame information*): the
#     system unwinder walks lean-cc's frames as it walks gcc's. top, f, g
#     and h of tests/unwind/chain.c are compiled by lean-cc at each level,
#     linked by lean-cc with the linked-image check required (non-PIE and
#     PIE), and bt (gcc) prints the backtrace; it must be the all-gcc
#     build's. Controls: the same assembly without its CFI stops at h's frame, and
#     without its remember/restore pairs it reaches h and then names a
#     wrong or incomplete chain (or crashes).
uw="$root/tests/unwind"; uo="$out/unwind"; mkdir -p "$uo"
want="h g f top main "
if gcc -O0 -fno-inline "$uw/chain.c" "$uw/bt.c" -o "$uo/ref" 2>"$uo/ref.err" && timeout 20 "$uo/ref" > "$uo/ref.txt" \
   && [ "$(tr '\n' ' ' < "$uo/ref.txt")" = "$want" ]; then
  gcc -O0 -fPIE -c "$uw/bt.c" -o "$uo/bt.o"
  for lvl in -O0 -O1 -O2; do
    # top's call of f follows one of its epilogues in address order.
    if "$cc" $lvl -S "$uw/chain.c" -o "$uo/chain$lvl.s" \
       && awk '/^top:/{t=1} t && /^\t\.cfi_endproc/{exit} t && /^\tret/{r=1} t && r && /^\tcall f$/{ok=1; exit} END{exit !ok}' "$uo/chain$lvl.s"; then
      pass "unwind: $lvl: top calls f after an epilogue in address order"
    else fail "unwind: $lvl: top's layout does not put an epilogue before its call (the test needs it)"; fi
    for pie in -no-pie -pie; do
      case $pie in -no-pie) kind=EXEC ;; *) kind=DYN ;; esac
      rm -f "$uo/lcc" "$uo/time.jsonl" "$uo/lcc.txt"
      if "$cc" $lvl $pie -fvcc-require-image-check "$uw/chain.c" "$uo/bt.o" -o "$uo/lcc" --time-report="$uo/time.jsonl" 2>"$uo/lcc.err" \
         && python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); assert any(p["pass"] == "check-image" for p in r["passes"])' "$uo/time.jsonl" \
         && LC_ALL=C readelf -hW "$uo/lcc" | has "Type: *$kind " \
         && timeout 20 "$uo/lcc" > "$uo/lcc.txt" && cmp -s "$uo/lcc.txt" "$uo/ref.txt"; then
        pass "unwind: _Unwind_Backtrace through lean-cc $lvl frames ($pie, $kind, image checked) is gcc's"
      else fail "unwind: $lvl $pie: $(head -2 "$uo/lcc.err") $(tr '\n' ' ' 2>/dev/null < "$uo/lcc.txt")"; fi
      # The image keeps, among its retained relocations, one of
      # .rela.eh_frame against each compiled function's entry (its FDE's
      # start), and --check-image, from the units' records, accepts it.
      if LC_ALL=C readelf -rW "$uo/lcc" > "$uo/rel.txt" && LC_ALL=C nm "$uo/lcc" > "$uo/nm.txt" \
         && python3 -I - "$uo/rel.txt" "$uo/nm.txt" <<'PY'
import sys
rel, nm = (open(a).read().split("\n") for a in sys.argv[1:3])
targets, sec = set(), None
for l in rel:
    if l.startswith("Relocation section"): sec = l.split("'")[1]; continue
    f = l.split()
    if sec == ".rela.eh_frame" and len(f) >= 7 and f[2] == "R_X86_64_PC32" and f[5] == "+":
        targets.add(int(f[3], 16) + int(f[6], 16))
fns = {f[2]: int(f[0], 16) for f in (l.split() for l in nm) if len(f) == 3 and f[1] == "T"}
sys.exit(0 if all(n in fns and fns[n] in targets for n in ("top", "f", "g", "h")) else 1)
PY
      then
        if "$cc" --check-image="$uo/lcc" 2>"$uo/ci.err"; then
          pass "unwind: --check-image accepts the $lvl $pie image with our .eh_frame and its relocations into .text"
        else fail "unwind: --check-image of the $lvl $pie image: $(head -2 "$uo/ci.err")"; fi
      else fail "unwind: the $lvl $pie image has no retained .rela.eh_frame entry for each compiled function"; fi
    done
  done
  # With -g (line rows and the DWARF sections GNU as writes from them,
  # D1b3a), the frames unwind as without it, and the image is checked.
  for lvl in -O0 -O2; do
    rm -f "$uo/lccg" "$uo/lccg.txt"
    if "$cc" $lvl -g -fvcc-require-image-check "$uw/chain.c" "$uo/bt.o" -o "$uo/lccg" 2>"$uo/lccg.err" \
       && LC_ALL=C readelf -SW "$uo/lccg" | has ' \.debug_line ' \
       && timeout 20 "$uo/lccg" > "$uo/lccg.txt" && cmp -s "$uo/lccg.txt" "$uo/ref.txt" \
       && "$cc" --check-image="$uo/lccg" 2>>"$uo/lccg.err"; then
      pass "unwind: _Unwind_Backtrace through lean-cc $lvl -g frames is gcc's, and --check-image accepts the image"
    else fail "unwind: $lvl -g: $(head -2 "$uo/lccg.err") $(tr '\n' ' ' 2>/dev/null < "$uo/lccg.txt")"; fi
  done
  # The controls link -O1's assembly by gcc: unchanged it gives gcc's
  # backtrace; without its CFI the walk ends normally at h's frame, which
  # has no region (FDE), so it is named "?"; without
  # its remember/restore pairs it gets past h (so the run reached the
  # unwinder) and then names a wrong or incomplete chain, whether it ends
  # normally, with an error status or by a signal (128 + n). A timeout
  # (124), timeout's own failure (125) or a failed launch (126, 127) fails
  # the control.
  ctl() {  # ctl NAME PCRE: -O1's assembly without the matching lines, linked and run; sets crc
    crc=127; grep -vP -- "$2" "$uo/chain-O1.s" > "$uo/$1.s" && gcc -no-pie "$uo/$1.s" "$uw/bt.c" -o "$uo/$1" \
      && { timeout 20 "$uo/$1" > "$uo/$1.txt" 2>/dev/null; crc=$?; }
  }
  if ctl base '(?!)' && [ "$crc" -eq 0 ] && cmp -s "$uo/base.txt" "$uo/ref.txt"; then
    pass "unwind: the control path (-O1 assembly linked by gcc) gives gcc's backtrace"
  else fail "unwind: the control path: exit $crc, $(tr '\n' ' ' 2>/dev/null < "$uo/base.txt")"; fi
  if ctl nocfi '^\t\.cfi_' && [ "$crc" -eq 0 ] && [ "$(tr '\n' ' ' < "$uo/nocfi.txt")" = "? " ]; then
    pass "unwind: without its CFI the backtrace ends at h's frame, which has no FDE (the test sees the CFI)"
  else fail "unwind: the backtrace without CFI: exit $crc, $(tr '\n' ' ' 2>/dev/null < "$uo/nocfi.txt")"; fi
  if ctl norr '^\t\.cfi_(remember|restore)_state' && { [ "$crc" -lt 124 ] || [ "$crc" -gt 127 ]; } \
     && [ "$(head -1 "$uo/norr.txt")" = h ] && [ "$(tr '\n' ' ' < "$uo/norr.txt")" != "$want" ]; then
    pass "unwind: without its remember/restore pairs the walk reaches h, then goes wrong (exit $crc: the test sees them)"
  else fail "unwind: the backtrace without remember/restore pairs: exit $crc, $(tr '\n' ' ' 2>/dev/null < "$uo/norr.txt")"; fi
else fail "unwind: the all-gcc reference: $(head -2 "$uo/ref.err") $(tr '\n' ' ' 2>/dev/null < "$uo/ref.txt")"; fi
# The unwind and exception flags, either way and mixed, give the default
# assembly, CFI and all: the tables are always emitted.
if "$cc" -S "$uw/chain.c" -o "$uo/fl0.s" 2>"$uo/fl.err" && [ "$(grep -cP '^\t\.cfi_startproc' "$uo/fl0.s")" = 4 ]; then
  for fl in -fno-unwind-tables -fno-asynchronous-unwind-tables "-fno-unwind-tables -fno-asynchronous-unwind-tables" \
            -funwind-tables -fasynchronous-unwind-tables -fexceptions "-funwind-tables -fno-asynchronous-unwind-tables" \
            "-fasynchronous-unwind-tables -fno-unwind-tables" "-fexceptions -fno-unwind-tables -fno-asynchronous-unwind-tables" \
            -fno-exceptions "-fexceptions -fno-exceptions"; do
    # shellcheck disable=SC2086
    rm -f "$uo/fl.s"
    if "$cc" $fl -S "$uw/chain.c" -o "$uo/fl.s" 2>"$uo/fl.err" && cmp -s "$uo/fl.s" "$uo/fl0.s"; then
      pass "unwind: $fl: the default assembly, CFI included"
    else fail "unwind: $fl: $(head -1 "$uo/fl.err") $(cmp "$uo/fl.s" "$uo/fl0.s" 2>&1 | head -1)"; fi
  done
else fail "unwind: the default assembly of chain.c has not one CFI procedure per function: $(head -1 "$uo/fl.err")"; fi
# A function whose frame's CFA offset would be 2^31 or more gets no CFI
# (the checker's limit; approved narrowing, docs/TRUST.md); one just below
# keeps it, and the unit still assembles.
printf '%s\n' 'int big(int i) { char a[2147483648]; a[i] = 1; return a[i]; }' \
  'int below(int i) { char a[2147480000]; a[i] = 1; return a[i]; }' 'int small(int i) { return i + 1; }' > "$uo/big.c"
if "$cc" -S "$uo/big.c" -o "$uo/big.s" 2>"$uo/big.err" && gcc -c "$uo/big.s" -o "$uo/big.o" 2>>"$uo/big.err" \
   && [ "$(grep -cP '^\t\.cfi_startproc' "$uo/big.s")" = 2 ] \
   && awk '/^(big|below|small):/{f=$0} /^\t\.cfi_startproc/{print f}' "$uo/big.s" | tr '\n' ' ' | has -x 'below: small: '; then
  pass "unwind: a frame past the CFI limit gets no CFI, one just below and its neighbour keep it"
else fail "unwind: the frames at the CFI limit: $(head -2 "$uo/big.err")"; fi
rm -f "$uo/big.s" "$uo/big.o"
fi # unwind
if area visibility; then
# --- Symbol visibility end to end (tests/visibility/run.sh, #245).
"$root/tests/visibility/run.sh" > "$out/visibility.log" 2>&1; vrc=$?
sub_harness "visibility tests" visibility "$out/visibility.log" "$vrc"
fi # visibility

if area emit; then
# --- The emission smoke test (tests/emit/smoke.sh: the hand-built Mx
#     unit printed, assembled by GNU as, its instruction boundaries
#     compared with objdump's, linked with a C driver and run); skipped
#     without GNU as, objdump or gcc (PR 21's first review).
if command -v as > /dev/null && as --version 2>/dev/null | has "GNU assembler" \
   && command -v objdump > /dev/null && command -v gcc > /dev/null; then
  "$root/tests/emit/smoke.sh" > "$out/emit-smoke.log" 2>&1; erc=$?
  sub_harness "emit smoke (tests/emit/smoke.sh)" "emit smoke" "$out/emit-smoke.log" "$erc"
else echo "SKIP emit smoke: needs GNU as, objdump and gcc"; fi
fi # emit

if area lines; then
# --- The line rows (tests/lines/run.sh, M11 D1b2): the rows of
#     vcc-line-rows' assembly, assembled by GNU as and decoded, compared
#     with gcc -g's; the placeholder and the file table.
#     Its last line is its trailer, "lines: N results" (sub_harness).
"$root/tests/lines/run.sh" > "$out/lines.log" 2>&1; lrc=$?
sub_harness "lines tests" lines "$out/lines.log" "$lrc"
fi # lines

if area debug; then
# --- lean-cc -g (tests/debug/run.sh, M11 D1b3a): the levels and DWARF
#     versions against gcc's, the -g modifiers' verdicts and the absence
#     of what the negative ones turn off, -fdebug-prefix-map= at -g, the
#     records' debug setting replayed and refused when switched on or
#     off, the entry points without rows refusing -g, glibc's
#     backtrace() and gdb (a breakpoint by line, bt with file and line;
#     skipped without gdb, failed under CI). Its last line is its
#     trailer, "debug: N results" (sub_harness).
"$root/tests/debug/run.sh" > "$out/debug.log" 2>&1; drc=$?
sub_harness "debug tests" debug "$out/debug.log" "$drc"
fi # debug

if area regalloc; then
# --- The register allocator on the intake corpus as it is now, and a
#     C program compiled with it, run (tests/regalloc-corpus.sh).
if command -v as > /dev/null && command -v gcc > /dev/null; then
  "$root/tests/regalloc-corpus.sh" > "$out/regalloc-corpus.log" 2>&1; rrc=$?
  sub_harness "regalloc corpus (tests/regalloc-corpus.sh)" "regalloc corpus" "$out/regalloc-corpus.log" "$rrc" "" notes
else echo "SKIP regalloc corpus: needs GNU as and gcc"; fi
fi # regalloc

if area bench; then
# --- The benchmark scripts (offline; tests/bench-smoke.sh).
"$root/tests/bench-smoke.sh" > "$out/bench-smoke.log" 2>&1; brc=$?
sub_harness "bench smoke tests" bench "$out/bench-smoke.log" "$brc"
fi # bench

if area workflows; then
# --- The workflows: no context GitHub rejects (which stops a workflow
#     from starting any job), and actionlint if it is installed.
python3 -I "$root/tests/workflow_check.py" "$root"/.github/workflows/*.yml \
  && pass "workflows: contexts allowed where used (and actionlint$([ "${REQUIRE_ACTIONLINT:-}" = 1 ] && echo ", required" || echo ", if installed"))" \
  || fail "workflows: tests/workflow_check.py"
printf 'on: push\njobs:\n  j:\n    runs-on: ubuntu-latest\n    env:\n      TMPDIR: ${{ runner.temp }}\n    steps:\n      - run: "true"\n' > "$out/bad-workflow.yml"
wc_out=$(python3 -I "$root/tests/workflow_check.py" --no-actionlint "$out/bad-workflow.yml"); wc_rc=$?
if [ "$wc_rc" -eq 1 ] && grep -q 'context "runner" is not available in job-level env' <<< "$wc_out"
then pass "workflows: the runner context in job-level env is rejected"
else fail "workflows: the runner context in job-level env is not rejected"; fi
# Each scope has its own allowlist: matrix exists for a job, not for the
# workflow-level env.
printf 'on: push\nenv:\n  X: ${{ matrix.foo }}\njobs:\n  j:\n    runs-on: ubuntu-latest\n    env:\n      Y: ${{ matrix.foo }}\n    steps:\n      - run: "true"\n' > "$out/bad-workflow-env.yml"
wc_out=$(python3 -I "$root/tests/workflow_check.py" --no-actionlint "$out/bad-workflow-env.yml"); wc_rc=$?
if [ "$wc_rc" -eq 1 ] && grep -q ':3: context "matrix" is not available in workflow-level env' <<< "$wc_out" \
   && ! grep -q ':8:' <<< "$wc_out"
then pass "workflows: matrix in workflow-level env is rejected, in job-level env accepted"
else fail "workflows: per-scope env contexts: $wc_out"; fi
# Where actionlint is required (CI), a missing one is an error.
wc_rc=0; ACTIONLINT= PATH=/nonexistent REQUIRE_ACTIONLINT=1 "$(command -v python3)" -I "$root/tests/workflow_check.py" "$root"/.github/workflows/ci.yml > /dev/null 2>&1 || wc_rc=$?
if [ "$wc_rc" -eq 1 ]; then pass "workflows: REQUIRE_ACTIONLINT=1 without actionlint fails"
else fail "workflows: REQUIRE_ACTIONLINT=1 without actionlint passes (exit $wc_rc)"; fi
# Shellcheck is handed to actionlint explicitly, so the verdict cannot
# depend on whether the host happens to have one: a stub actionlint
# records the arguments it gets.
printf '#!/bin/sh\nprintf "%%s\\n" "$@" > "%s"\n' "$out/al.args" > "$out/stub-actionlint"; chmod +x "$out/stub-actionlint"
printf '#!/bin/sh\nexit 0\n' > "$out/stub-shellcheck"; chmod +x "$out/stub-shellcheck"
wc_rc=0; rm -f "$out/al.args"
ACTIONLINT="$out/stub-actionlint" SHELLCHECK= PATH=/nonexistent REQUIRE_ACTIONLINT=1 "$(command -v python3)" -I "$root/tests/workflow_check.py" "$root"/.github/workflows/ci.yml > /dev/null 2> "$out/wc.err" || wc_rc=$?
if [ "$wc_rc" -eq 1 ] && [ ! -e "$out/al.args" ] && has 'shellcheck is required' < "$out/wc.err"; then pass "workflows: REQUIRE_ACTIONLINT=1 without shellcheck fails"
else fail "workflows: REQUIRE_ACTIONLINT=1 without shellcheck: exit $wc_rc, $(head -1 "$out/wc.err")"; fi
wc_rc=0; rm -f "$out/al.args"
ACTIONLINT="$out/stub-actionlint" SHELLCHECK= PATH=/nonexistent REQUIRE_ACTIONLINT= "$(command -v python3)" -I "$root/tests/workflow_check.py" "$root"/.github/workflows/ci.yml > /dev/null 2> "$out/wc.err" || wc_rc=$?
if [ "$wc_rc" -eq 0 ] && grep -qx -- '-shellcheck=' "$out/al.args" && grep -qx -- '-pyflakes=' "$out/al.args" && has 'shellcheck not found' < "$out/wc.err"
then pass "workflows: without shellcheck, actionlint runs with its shellcheck and pyflakes integrations off, and says so"
else fail "workflows: without shellcheck: exit $wc_rc, $(tr '\n' ' ' < "$out/al.args" 2>&1)"; fi
wc_rc=0; rm -f "$out/al.args"
ACTIONLINT="$out/stub-actionlint" SHELLCHECK="$out/stub-shellcheck" PATH=/nonexistent REQUIRE_ACTIONLINT=1 "$(command -v python3)" -I "$root/tests/workflow_check.py" "$root"/.github/workflows/ci.yml > /dev/null 2>&1 || wc_rc=$?
if [ "$wc_rc" -eq 0 ] && grep -qx -- "-shellcheck=$out/stub-shellcheck" "$out/al.args" && grep -qx -- '-pyflakes=' "$out/al.args"
then pass "workflows: SHELLCHECK is the shellcheck actionlint runs"
else fail "workflows: SHELLCHECK: exit $wc_rc, $(tr '\n' ' ' < "$out/al.args" 2>&1)"; fi
wc_rc=0; rm -f "$out/al.args"
(cd "$out" && ACTIONLINT="$out/stub-actionlint" SHELLCHECK=stub-shellcheck PATH=/nonexistent REQUIRE_ACTIONLINT=1 "$(command -v python3)" -I "$root/tests/workflow_check.py" "$root"/.github/workflows/ci.yml > /dev/null 2>&1) || wc_rc=$?
if [ "$wc_rc" -eq 0 ] && grep -qx -- "-shellcheck=$out/stub-shellcheck" "$out/al.args"
then pass "workflows: a relative SHELLCHECK is passed to actionlint as an absolute path"
else fail "workflows: a relative SHELLCHECK: exit $wc_rc, $(tr '\n' ' ' < "$out/al.args" 2>&1)"; fi
mkdir -p "$out/sc-dir"; wc_rc=0; rm -f "$out/al.args"
ACTIONLINT="$out/stub-actionlint" SHELLCHECK="$out/sc-dir" PATH=/nonexistent REQUIRE_ACTIONLINT=1 "$(command -v python3)" -I "$root/tests/workflow_check.py" "$root"/.github/workflows/ci.yml > /dev/null 2>&1 || wc_rc=$?
if [ "$wc_rc" -eq 1 ] && [ ! -e "$out/al.args" ]; then pass "workflows: a SHELLCHECK that is a directory is refused"
else fail "workflows: a SHELLCHECK directory: exit $wc_rc"; fi
# The nightly long job runs in ci.yml's container, set up by the same step
# (issue #573, docs/TOOLCHAIN.md). The lines from runs-on: through the
# setup step are one block between two marker comments in each file. The
# check's contract: the two marked blocks (the bytes between the markers)
# are the same bytes, and it fails if they differ (or if a file does not
# have exactly one pair of markers).
cat > "$out/same-setup.py" <<'PY'
import sys
B = b"    # >>> The pinned container: this block is the same, byte for byte, in ci.yml's build-and-test and nightly.yml's long (tests/run.sh, area workflows)."
E = b"    # <<< The pinned container (end)."
# Other markers (the Lake restore's), given as the third and fourth arguments.
if len(sys.argv) > 3:
    B, E = sys.argv[3].encode(), sys.argv[4].encode()
def block(path):
    lines = open(path, "rb").read().split(b"\n")
    b = [k for k, l in enumerate(lines) if l.rstrip(b"\r") == B]
    e = [k for k, l in enumerate(lines) if l.rstrip(b"\r") == E]
    if len(b) != 1 or len(e) != 1 or e[0] < b[0]:
        print("%s: no single pair of markers" % path.rsplit("/", 1)[-1]); sys.exit(1)
    return lines[b[0] + 1:e[0]]
if block(sys.argv[1]) != block(sys.argv[2]):
    print("the marked blocks differ"); sys.exit(1)
PY
wf_rc=0; wf_out=$(python3 -I "$out/same-setup.py" "$root/.github/workflows/ci.yml" "$root/.github/workflows/nightly.yml" 2>&1) || wf_rc=$?
if [ "$wf_rc" -eq 0 ]; then pass "workflows: the pinned-container blocks of ci.yml and nightly.yml are the same bytes"
else fail "workflows: the pinned-container blocks (exit $wf_rc): $wf_out"; fi
# The check fails when nightly.yml's block differs (a changed line, an
# added line, one line's CRLF ending) or loses a marker, and passes after the same edit to both
# (a comment, CRLF line endings).
wf_mut() { # both-edit nightly-edit (sed scripts)
  sed -e "$1" "$root/.github/workflows/ci.yml" > "$out/ci-edited.yml" || { echo "sed failed"; return 2; }
  sed -e "$1" -e "$2" "$root/.github/workflows/nightly.yml" > "$out/nightly-edited.yml" || { echo "sed failed"; return 2; }
  cmp -s "$root/.github/workflows/nightly.yml" "$out/nightly-edited.yml" && { echo "the edit changed nothing"; return 2; }
  python3 -I "$out/same-setup.py" "$out/ci-edited.yml" "$out/nightly-edited.yml"
}
open='^    # >>> The pinned container'; close='^    # <<< The pinned container'
for m in "the marked blocks differ||/$open/{n;s/\$/ x/;}" \
         "the marked blocks differ||/$close/i\\          # an added last line" \
         "the marked blocks differ||/$open/{n;s/\$/\\r/;}" \
         "no single pair of markers||/$close/d" \
         "|/$open/a\\    # a comment in both|" \
         "|s/\$/\\r/|"; do
  want=${m%%|*}; rest=${m#*|}; both=${rest%%|*}; edit=${rest#*|}
  wf_rc=0; wf_out=$(wf_mut "$both" "$edit" 2>&1) || wf_rc=$?
  if [ -n "$want" ]; then
    if [ "$wf_rc" -eq 1 ] && [[ "$wf_out" == *"$want"* ]]; then pass "workflows: the edit '$edit' to nightly.yml is caught ($wf_out)"
    else fail "workflows: the edit '$edit': exit $wf_rc, '$wf_out', wanted '$want'"; fi
  elif [ "$wf_rc" -eq 0 ]; then pass "workflows: after the same edit '$both' to both files the blocks still match"
  else fail "workflows: the edit '$both' to both: exit $wf_rc, '$wf_out'"; fi
done
# nightly.yml's long restores CI's Lake cache read only, with ci.yml's
# Lake restore step: the marked blocks are the same bytes (same-setup.py,
# with the Lake restore's markers). The check fails when nightly's block
# alone differs (a changed key, one line's CRLF ending).
lb="      # >>> The Lake restore: this block is the same, byte for byte, in ci.yml's build-and-test and nightly.yml's long (tests/run.sh, area workflows)."
le="      # <<< The Lake restore (end)."
wf_rc=0; wf_out=$(python3 -I "$out/same-setup.py" "$root/.github/workflows/ci.yml" "$root/.github/workflows/nightly.yml" "$lb" "$le" 2>&1) || wf_rc=$?
if [ "$wf_rc" -eq 0 ]; then pass "workflows: the Lake restore blocks of ci.yml and nightly.yml are the same bytes"
else fail "workflows: the Lake restore blocks (exit $wf_rc): $wf_out"; fi
lopen='^      # >>> The Lake restore'; lclose='^      # <<< The Lake restore'
for edit in "/$lopen/,/$lclose/s/b70dd3c4c010/000000000000/" "/$lopen/,/$lclose/{/path: .lake/s/\$/\\r/;}"; do
  sed -e "$edit" "$root/.github/workflows/nightly.yml" > "$out/nightly-edited.yml"
  wf_rc=0; wf_out=""
  if cmp -s "$root/.github/workflows/nightly.yml" "$out/nightly-edited.yml"; then wf_rc=2; wf_out="the edit changed nothing"
  else wf_out=$(python3 -I "$out/same-setup.py" "$root/.github/workflows/ci.yml" "$out/nightly-edited.yml" "$lb" "$le" 2>&1) || wf_rc=$?; fi
  if [ "$wf_rc" -eq 1 ] && [[ "$wf_out" == *"the marked blocks differ"* ]]; then pass "workflows: the Lake restore edit '$edit' to nightly.yml is caught"
  else fail "workflows: the Lake restore edit '$edit': exit $wf_rc, '$wf_out'"; fi
done
fi # workflows

if area lake; then
# --- lean-cc as Lake's C compiler (#243, milestone 14; docs/DRIVER.md,
#     *Lean's Lake*). A Lake package pinned to Lean v4.37.0 (tests/MANIFEST,
#     [lean-toolchain-v4-37-0]) compiles the C file of its extern_lib with
#     lean-cc, selected per target through buildO's compiler argument,
#     under an unmodified Lake; Lake links it (its bundled clang with lld)
#     into a lean_exe, which runs and checks the results; --check-image
#     refuses its lazy link and passes its -z now link (#244). The package's
#     Lean files are written here, under $TMPDIR (default /var/tmp; #649:
#     a hard kill leaves the tree where the caller's cleanup of its own
#     $TMPDIR reaches it), from the heredocs below:
#     the repository tracks no Lean file with the FFI attribute
#     (scripts/audit_source.py). The C file is scalar-only: it includes no
#     lean.h, which lean-cc refuses today (docs/DRIVER.md).
lake_tc=leanprover/lean4:v4.37.0
lake_githash=8ace68f13a4e75a6379035dc8cb6366221ca8c1d
# A Lean string literal of $1 (backslashes and quotes escaped).
lean_str() { local v=${1//\\/\\\\}; v=${v//\"/\\\"}; printf '"%s"' "$v"; }
# A Lean array literal of the arguments, each a string literal.
lean_arr() { local s="" f; for f in "$@"; do s="$s${s:+, }$(lean_str "$f")"; done; printf '#[%s]' "$s"; }
# lake_tree_py: a Python program whose output, for an installed toolchain's
# directory DIR (its argument), is the digest of its tree (tests/MANIFEST,
# tree:).
lake_tree_py() {
  cat <<'PY'
import hashlib, os, sys
root = os.path.realpath(sys.argv[1]); h = hashlib.sha256()
for d, ds, fs in os.walk(root):
    ds.sort()
    for n in sorted(fs + [x for x in ds if os.path.islink(os.path.join(d, x))]):
        p = os.path.join(d, n); r = os.path.relpath(p, root)
        if os.path.islink(p):
            h.update(b"l %s %s\n" % (r.encode(), os.readlink(p).encode()))
        else:
            f = hashlib.sha256()
            with open(p, "rb") as fh:
                for c in iter(lambda: fh.read(1 << 20), b""): f.update(c)
            h.update(b"f %s %d %s\n" % (r.encode(), os.stat(p).st_mode & 0o111 != 0, f.hexdigest().encode()))
print(h.hexdigest())
PY
}
# A single-quoted sh word of $1.
sh_word() { printf "'%s'" "${1//\'/\'\\\'\'}"; }
lake_area() { # LK: the scratch directory, made by the caller
  # No job control while it runs (the area's options are restored when
  # it returns): with it, an asynchronous command leads its own process
  # group, so setsid would fork and $! name the short-lived parent.
  local -; set +m
  local lk=$1 r f fxo
  mkdir -p "$lk/pkg/c" "$lk/bin" "$lk/tmp" && echo "$lake_tc" > "$lk/pkg/lean-toolchain" \
    || { fail "lake: cannot make the scratch package in $lk"; return; }
  # lake_bg CMD...: CMD in the background, bounded (timeout 900) and
  # waited for, so that a signal's trap (below) runs at once and stops
  # it (lake_pid). Every command of the area that can take long runs
  # so, with TMPDIR in the scratch tree, so that a compile cut short
  # leaves its scratch files there, and without an inherited shared
  # library path (a lake env's), which could load another Lean's.
  # It runs in a session of its own (setsid), so that the trap can stop
  # its whole process tree (lake_stop), and the watchdog kills what
  # outlives its TERM by 30 seconds; when it returns, whatever of the
  # session is left (a descendant stuck after the watchdog's signal) is
  # killed too.
  # A signal between the launch and the assignment of lake_pid finds
  # lake_launching set and takes the command's pid from $! (lake_stop).
  lake_bg() {
    lake_launching=1
    setsid env -u LD_LIBRARY_PATH TMPDIR="$lk/tmp" timeout -k 30 900 "$@" &
    lake_pid=$!; lake_launching=; wait "$lake_pid"; local rc=$?
    kill -KILL -- -"$lake_pid" 2>/dev/null; lake_pid=; return "$rc"; }
  # Throwaway builds: outputs stay in the scratch package, not Lake's
  # shared artifact cache. What would make Lake use another compiler,
  # linker or Lean than the pinned toolchain's is cleared: a global
  # LEAN_CC or LEAN_AR (docs/DRIVER.md), and Lake's Lean override inputs
  # (LAKE_OVERRIDE_LEAN, LEAN_SYSROOT, LEAN, LEAN_PATH, LEAN_SRC_PATH).
  # LEAN_GITHASH (which Lake puts in its traces) is cleared too.
  lake_run() {
    lake_bg env -C "$lk/pkg" -u LEAN_CC -u LEAN_AR -u LAKE_OVERRIDE_LEAN -u LEAN_SYSROOT -u LEAN -u LEAN_PATH \
      -u LEAN_SRC_PATH -u LEAN_GITHASH LAKE_ARTIFACT_CACHE=false elan run "$lake_tc" "$@"; }
  # The pinned toolchain, installed by elan when missing: before any of
  # it runs, the licence files (the file: lines of its record in
  # tests/MANIFEST) have their recorded sha256, and the whole installed
  # tree (executables, libraries, headers and the rest) has the
  # record's tree: digest; then its commit is the recorded one, and the flags of its leanc are
  # the set this area expects: the include path, which Lake's pattern
  # passes as weakArgs, then the rest (traceArgs), each one argument.
  # elan's home, resolved once (a relative ELAN_HOME would name another
  # directory from the package's), for every elan command of the area.
  local lean_prefix cflags githash want_sum got_sum rel
  local -x ELAN_HOME="${ELAN_HOME:-$HOME/.elan}"
  ELAN_HOME=$(realpath -m -- "$ELAN_HOME") || { fail "lake: cannot resolve elan's home"; return; }
  lean_prefix="$ELAN_HOME/toolchains/$(printf '%s' "$lake_tc" | sed 's|/|--|; s|:|---|')"
  lake_bg elan toolchain install "$lake_tc" > "$lk/err" 2>&1; r=$?
  if [ "$r" -ne 0 ]; then fail "lake: elan cannot install $lake_tc (exit $r): $(tail -1 "$lk/err")"; return; fi
  if ! awk '/^\[/{r=($0=="[lean-toolchain-v4-37-0]")} r&&/^file: /{print $2, $3}' "$root/tests/MANIFEST" > "$lk/files" \
     || [ ! -s "$lk/files" ]; then
    fail "lake: cannot read the file: lines of tests/MANIFEST's [lean-toolchain-v4-37-0]"; return; fi
  while read -r want_sum rel; do
    got_sum=$(sha256sum < "$lean_prefix/$rel" 2>/dev/null | cut -d' ' -f1)
    if [ "$got_sum" != "$want_sum" ]; then
      fail "lake: the toolchain's $rel has sha256 '${got_sum:-unreadable}', not the recorded $want_sum (tests/MANIFEST)"; return; fi
  done < "$lk/files"
  # The whole installed tree (lake_tree_py: every file, its path, whether it
  # is executable and its sha256, and every symbolic link and its target,
  # in path order), as the record's tree: line.
  local want_tree got_tree
  want_tree=$(awk '/^\[/{r=($0=="[lean-toolchain-v4-37-0]")} r&&/^tree: /{print $2}' "$root/tests/MANIFEST")
  lake_tree_py > "$lk/tree.py"
  lake_bg python3 -I "$lk/tree.py" "$lean_prefix" > "$lk/tree" 2> "$lk/err"; r=$?
  if [ "$r" -ne 0 ]; then fail "lake: cannot compute the installed toolchain's tree digest (exit $r): $(tail -1 "$lk/err")"; return; fi
  got_tree=$(cat "$lk/tree")
  if [ -z "$want_tree" ] || [ "$got_tree" != "$want_tree" ]; then
    fail "lake: the installed toolchain's tree digest is '$got_tree', not the recorded '${want_tree:-none}' (tests/MANIFEST)"; return; fi
  local printed
  local q
  for q in "lean --githash:githash" "lean --print-prefix:prefix" "leanc --print-cflags:cflags"; do
    # shellcheck disable=SC2086
    lake_run ${q%%:*} > "$lk/${q##*:}" 2> "$lk/err"; r=$?
    if [ "$r" -ne 0 ]; then fail "lake: the pinned $lake_tc's ${q%%:*} (exit $r): $(head -1 "$lk/err")"; return; fi
  done
  githash=$(cat "$lk/githash"); printed=$(cat "$lk/prefix"); cflags=$(cat "$lk/cflags")
  if [ "$githash" != "$lake_githash" ]; then
    fail "lake: the toolchain's commit is $githash, not the recorded $lake_githash (tests/MANIFEST)"; return; fi
  # The toolchain that ran is the one verified (its prefix, as it names
  # it, is the same directory).
  if [ ! "$printed" -ef "$lean_prefix" ]; then
    fail "lake: the toolchain that ran is at $printed, not the verified $lean_prefix"; return; fi
  lean_prefix=$printed
  local inc=(-I "$lean_prefix/include")
  local rest=(-fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fPIC -fvisibility=hidden)
  if [ "$cflags" = "${inc[*]} ${rest[*]}" ]; then pass "lake: leanc --print-cflags of $lake_tc is the expected set"
  else fail "lake: leanc --print-cflags of $lake_tc: '$cflags'"; return; fi
  # Lake applies its release build's -O3 -DNDEBUG to the C Lean emits, not
  # to a buildO target: the fixture gives them itself, as a lakefile that
  # wants them does.
  local exact=("${rest[@]}" -O3 -DNDEBUG)
  # Every flag of the set is accepted: -fPIC (milestone 6's PIC compile
  # side, PIC PR 6a) and -fvisibility=hidden (#245) included, so Lake
  # passes the exact set.
  local src="$lk/pkg/c/fx.c" fxo="$lk/pkg/.lake/build/c/fx.o"
  local interim=("${exact[@]}")
  cat > "$src" <<'EOF' || { fail "lake: cannot write the C file"; return; }
/* The C side of the Lake fixture: scalar functions only (no lean.h). */
static const unsigned weights[4] = {3, 5, 7, 11};
static unsigned bias = 2;
static unsigned mix(unsigned a, unsigned b) { return a * 31u + b; }
unsigned vcc_lake_add(unsigned a, unsigned b) { return a + b; }
unsigned vcc_lake_dot(unsigned x) {
  unsigned s = 0;
  for (unsigned i = 0; i < 4; i++) s += weights[i] * (x + i);
  return mix(vcc_lake_add(s, 0), bias);
}
EOF
  # Each flag alone (the include path as its pair): accepted with an
  # object; then the whole set as Lake passes it.
  local args
  for f in INC "${exact[@]}"; do
    if [ "$f" = INC ]; then args=("${inc[@]}"); else args=("$f"); fi
    rm -f "$lk/one.o"
    lake_bg "$cc" -c "${args[@]}" "$src" -o "$lk/one.o" 2> "$lk/one.err"; r=$?
    if [ "$r" -eq 0 ] && [ -s "$lk/one.o" ]; then pass "lake: ${args[0]} accepted"
    else fail "lake: ${args[0]} (exit $r): $(head -1 "$lk/one.err")"; fi
  done
  rm -f "$lk/interim.o"
  lake_bg "$cc" -c "${inc[@]}" "${interim[@]}" "$src" -o "$lk/interim.o" 2> "$lk/one.err"; r=$?
  if [ "$r" -eq 0 ] && [ -s "$lk/interim.o" ]
  then pass "lake: the exact leanc set (${interim[*]}) accepted"; else fail "lake: the exact leanc set (exit $r): $(head -1 "$lk/one.err")"; fi
  # The compiler the lakefile names: a launcher of lean-cc, which records
  # the arguments Lake passes (each ended by a NUL, as a path may hold a
  # newline), lean-cc's diagnostics and its
  # exit status (cc.args, cc.err, cc.rc), with a revision line, so that
  # the digest test below can change its bytes and keep its size and
  # time. It is the file the lakefile traces.
  local launcher="$lk/bin/lean-cc" ccl="$lk/cc"
  {
    printf '#!/bin/sh\n# revision 1\nprintf "%%s\\000" "$@" > %s\n' "$(sh_word "$ccl.args")"
    printf '%s "$@" 2> %s\nrc=$?\n' "$(sh_word "$cc")" "$(sh_word "$ccl.err")"
    printf 'cat %s >&2\necho "$rc" > %s\nexit "$rc"\n' "$(sh_word "$ccl.err")" "$(sh_word "$ccl.rc")"
  } > "$launcher" && chmod +x "$launcher" || { fail "lake: cannot write the compiler launcher"; return; }
  # args_are WANT...: lean-cc got Lake's -c -o FXO SRC, then WANT.
  args_are() {
    python3 -I - "$ccl.args" "$fxo" "$src" "$@" <<'PY'
import os, sys
raw = open(sys.argv[1], "rb").read()
# Every argument NUL-ended: a truncated last one is a failure.
got = [os.fsdecode(a) for a in raw.split(b"\0")[:-1]] if raw.endswith(b"\0") else None
fxo, src, want = sys.argv[2], sys.argv[3], sys.argv[4:]
same = lambda a, b: os.path.abspath(a) == os.path.abspath(b) or (os.path.exists(a) and os.path.exists(b) and os.path.samefile(a, b))
ok = got is not None and len(got) == 4 + len(want) and got[:2] == ["-c", "-o"] and got[4:] == want
ok = ok and os.path.basename(got[2]) == "fx.o" and os.path.realpath(os.path.dirname(got[2])) == os.path.realpath(os.path.dirname(fxo))
sys.exit(0 if ok and same(got[3], src) else 1)
PY
  }
  # The link's extra arguments (moreLinkArgs): none until the image check
  # below asks for eager binding.
  lake_link=()
  write_lakefile() { # TRACEARG...: the include path is the weakArgs
    cat > "$lk/pkg/lakefile.lean" <<EOF
import Lake
open Lake DSL System

package lakefx

lean_lib Fx

@[default_target] lean_exe lakefx where
  root := \`Main
  moreLinkArgs := $(lean_arr "${lake_link[@]}")

-- lean-cc (here, a launcher of it) for this target only, through
-- buildO's compiler argument; the named file's digest is in the trace,
-- so a change of that digest (other bytes) changes the object's
-- dependency key (Lake's default mode; lake --old falls back to
-- modification times only where a hash differs): with no artifact for the new key, as here, where the artifact
-- cache is off, Lake recompiles.
target fx.o pkg : FilePath := do
  let cc : FilePath := $(lean_str "$launcher")
  let srcJob ← inputTextFile <| pkg.dir / "c" / "fx.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  buildO (pkg.buildDir / "c" / "fx.o") srcJob weakArgs $(lean_arr "$@") cc (computeTrace cc)

extern_lib libfx pkg := do
  let o ← fx.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "fx") #[o]
EOF
  }
  { cat > "$lk/pkg/Fx.lean" <<'EOF'
@[extern "vcc_lake_add"] opaque lakeAdd : UInt32 → UInt32 → UInt32
@[extern "vcc_lake_dot"] opaque lakeDot : UInt32 → UInt32
EOF
  } && { cat > "$lk/pkg/Main.lean" <<'EOF'
import Fx
def main : IO UInt32 := do
  let a := lakeAdd 2 3
  let d := lakeDot 1
  IO.println s!"add {a} dot {d}"
  return (if a == 5 && d == 2420 then 0 else 1)
EOF
  } && printf 'add 5 dot 2420\n' > "$lk/want.txt" && write_lakefile "${interim[@]}" \
    || { fail "lake: cannot write the package"; return; }
  local run_rc=none
  rm -f "$ccl.args" "$ccl.err" "$ccl.rc"
  lake_run lake build > "$lk/b1.log" 2>&1; r=$?
  if [ "$r" -ne 0 ]; then fail "lake: the package's build (exit $r): $(grep -m1 -i error "$lk/b1.log")"
  elif [ ! -s "$fxo" ]; then fail "lake: the package built, but with no object $fxo"
  elif ! LC_ALL=C readelf -SW "$fxo" 2>&1 | has -E '\] \.note\.vcc\.unit +NOTE '; then fail "lake: the package's object has no .note.vcc.unit NOTE section (not lean-cc's)"
  # The exact set's two code-generation settings together: the note
  # records the PIC level and the hidden visibility (vcc-unit-10: fields 9
  # and 11), and the external definitions are hidden.
  elif ! python3 -I -c 'import sys; b = open(sys.argv[1], "rb").read(); fs = b[b.index(b"vcc-unit-10\x00"):].split(b"\x00"); sys.exit(0 if fs[9] == b"pic2" and fs[11] == b"hidden" else 1)' "$fxo" \
       || ! LC_ALL=C readelf -sW "$fxo" > "$lk/fx.syms" \
       || ! awk '$8 == "vcc_lake_add" || $8 == "vcc_lake_dot" { print $8, $5, $6 }' "$lk/fx.syms" | sort > "$lk/fx.vis" \
       || [ "$(cat "$lk/fx.vis")" != "$(printf 'vcc_lake_add GLOBAL HIDDEN\nvcc_lake_dot GLOBAL HIDDEN')" ]; then
    fail "lake: the object's note is not pic2 and hidden, or its definitions are not GLOBAL HIDDEN: $(tr '\n' ' ' < "$lk/fx.vis" 2>/dev/null)"
  else
    lake_bg "$lk/pkg/.lake/build/bin/lakefx" > "$lk/got.txt"; run_rc=$?
    if [ "$run_rc" = 0 ] && cmp -s "$lk/want.txt" "$lk/got.txt" && args_are "${inc[@]}" "${interim[@]}"; then
      pass "lake: the package builds with lean-cc for its extern_lib (given Lake's -c -o, the include pair and the exact leanc set), links under Lake, and its test passes"
    else fail "lake: the package (exit $run_rc; stdout $(od -c "$lk/got.txt" | head -2 | tr -s ' \n' ' '); lean-cc got: $(tr '\0' ' ' < "$ccl.args" 2>&1))"; fi
  fi
  # Unchanged, nothing is rebuilt: Lake finds every target up to date.
  lake_run lake --no-build build > "$lk/b2.log" 2>&1; r=$?
  if [ "$r" -eq 0 ]; then pass "lake: an unchanged package is up to date (lake --no-build build)"
  else fail "lake: an unchanged package is not up to date (exit $r): $(tail -2 "$lk/b2.log" | tr '\n' ' ')"; fi
  # The compiler file (the launcher) with other bytes, its size and
  # modification time (to the nanosecond) kept, recompiles the C file:
  # its digest is in the trace.
  local before=unread after=unread
  cp -p "$launcher" "$lk/stamp" && before=$(stat -c '%s %y' "$launcher") \
    && sed -i 's/^# revision 1$/# revision 2/' "$launcher" && touch -r "$lk/stamp" "$launcher" \
    && after=$(stat -c '%s %y' "$launcher"); r=$?
  cmp -s "$lk/stamp" "$launcher"; local differ=$? b3=none
  if [ "$r" -eq 0 ] && [ "$differ" -eq 1 ] && [ "$before" = "$after" ]; then
    lake_run lake build > "$lk/b3.log" 2>&1; b3=$?; fi
  if [ "$b3" = 0 ] && has -F "Built lakefx/fx.o" < "$lk/b3.log"; then
    pass "lake: the traced compiler file with other bytes (same size and time) recompiles the C file"
  else fail "lake: a changed compiler ($before / $after, cmp $differ, build exit $b3): $(tail -2 "$lk/b3.log" 2>&1 | tr '\n' ' ')"; fi
  # The image check of Lake's link (issue #244): Lake's default link is
  # lazy, which the check refuses (exit 1, its diagnostic); with
  # moreLinkArgs -z now it passes, silently, though the Lean runtime has
  # objects in PT_GNU_RELRO (its C++ typeinfo and vtables, which our unit
  # does not mention). That the exemption is exercised is checked too:
  # some global or weak object of the image other than __dso_handle, of
  # positive size, meets the page-rounded range (one the check before
  # #244's foreign-RELRO PR refused). Both checks and the run go through
  # lake_bg (its timeout and session cleanup).
  local exe="$lk/pkg/.lake/build/bin/lakefx" chk=none lz=none nrel=none run_rc=none
  if [ ! -x "$exe" ]; then fail "lake: no executable $exe after the earlier builds, for the lazy-link check"
  else
    lake_bg "$cc" --check-image="$exe" > "$lk/chk-lazy.log" 2>&1; lz=$?
    if [ "$lz" = 1 ] && has -F "lazy binding" < "$lk/chk-lazy.log"; then pass "lake: --check-image refuses Lake's default (lazy) link"
    else fail "lake: Lake's lazy link: check exit $lz, not 1 with the lazy-binding diagnostic: $(head -2 "$lk/chk-lazy.log" | tr '\n' ' ')"; fi
  fi
  lake_link=(-Wl,-z,now)
  # The exact set (-fPIC and -fvisibility=hidden): Lake's eager link is
  # a PIE in which lld makes our hidden definitions local (LOCAL HIDDEN),
  # which the check reads as localised definitions and compares at their
  # addresses (Elf.File.rawSymbols, #245).
  write_lakefile "${interim[@]}" || { fail "lake: cannot rewrite the lakefile"; return; }
  lake_run lake build > "$lk/b5.log" 2>&1; r=$?
  if [ "$r" -ne 0 ]; then fail "lake: the eager Lake link: build exit $r: $(tail -3 "$lk/b5.log" | tr '\n' ' ')"
  else
    lake_bg "$cc" --check-image="$exe" > "$lk/chk-now.log" 2>&1; chk=$?
    lake_bg "$exe" > "$lk/got-now.txt"; run_rc=$?
    # The exemption is exercised: the file has one PT_GNU_RELRO header,
    # whose page-rounded range is nonempty, and global or weak objects of
    # positive size other than __dso_handle, defined in `.data.rel.ro`
    # (so in the model's symbol table), meet it, among them the runtime's
    # vtable _ZTVN4lean9exceptionE. The hex fields are read by awk digit
    # by digit (mawk has no strtonum); each readelf must succeed.
    local rlo rhi ra
    if LC_ALL=C readelf -lW "$exe" > "$lk/now.seg" 2>&1 && LC_ALL=C readelf -SW "$exe" > "$lk/now.sec" 2>&1 \
       && LC_ALL=C readelf -sW "$exe" > "$lk/now.sym" 2>&1 && [ "$(awk '$1 == "GNU_RELRO"' "$lk/now.seg" | wc -l)" -eq 1 ]; then
      ra=$(awk '$1 == "GNU_RELRO" { print $3, $6 }' "$lk/now.seg")
      rlo=$(( ${ra% *} & ~0xfff )); rhi=$(( (${ra% *} + ${ra#* }) & ~0xfff ))
      if [ "$rlo" -lt "$rhi" ]; then
        local scan=0
        sed -n 's/^ *\[ *\([0-9]*\)\] \([^ ]*\) .*/\1 \2/p' "$lk/now.sec" > "$lk/now.secidx" || scan=1
        awk -v lo="$rlo" -v hi="$rhi" '
          function hx(s,  n, i) { sub(/^0x/, "", s); n = 0; for (i = 1; i <= length(s); i++) n = n * 16 + index("0123456789abcdef", substr(s, i, 1)) - 1; return n }
          FNR == NR { sec[$1] = $2; next }
          $4 == "OBJECT" && ($5 == "GLOBAL" || $5 == "WEAK") && sec[$7] == ".data.rel.ro" && $8 != "__dso_handle" {
            v = hx($2); z = ($3 ~ /^0x/) ? hx($3) : $3 + 0
            if (z > 0 && v < hi && v + z > lo) print $8 }' "$lk/now.secidx" "$lk/now.sym" > "$lk/now.relobjs" || scan=1
        if [ "$scan" = 0 ] && grep -qx '_ZTVN4lean9exceptionE' "$lk/now.relobjs"; then nrel=$(sort -u "$lk/now.relobjs" | wc -l); else nrel=0; fi
      fi
    fi
    local hl pie=no
    hl=$(awk '$8 == "vcc_lake_add" || $8 == "vcc_lake_dot" { print $8, $5, $6 }' "$lk/now.sym" 2>/dev/null | sort)
    # The link is a PIE (ET_DYN), as Lake links Lean executables.
    LC_ALL=C readelf -hW "$exe" > "$lk/now.hdr" 2>&1 && grep -qE 'Type:[[:space:]]+DYN' "$lk/now.hdr" && pie=yes
    if [ "$chk" = 0 ] && [ "$pie" = yes ] && [ ! -s "$lk/chk-now.log" ] && [ "$nrel" != none ] && [ "$nrel" -gt 0 ] \
       && [ "$run_rc" = 0 ] && cmp -s "$lk/want.txt" "$lk/got-now.txt" \
       && [ "$hl" = "$(printf 'vcc_lake_add LOCAL HIDDEN\nvcc_lake_dot LOCAL HIDDEN')" ]; then
      pass "lake: Lake's link of the Lean executable with the exact set and -z now passes --check-image (a PIE, our hidden definitions LOCAL HIDDEN, $nrel runtime objects in PT_GNU_RELRO) and runs"
    else fail "lake: the eager Lake link: check exit $chk, PIE $pie, objects in PT_GNU_RELRO $nrel, run exit $run_rc, hidden $(printf '%s' "$hl" | tr '\n' ' '): $(head -2 "$lk/chk-now.log" | tr '\n' ' ')"; fi
  fi
  lake_link=()
}
if ! command -v elan > /dev/null; then echo "SKIP lake: needs elan, to run the pinned $lake_tc"
elif ! lake_scratch; then
  fail "lake: cannot make a scratch directory under ${TMPDIR:-/var/tmp}"
else
  # The scratch directory goes however the area ends, a hangup, an
  # interrupt or a termination included, unless VCC_KEEP_LAKE asks to keep
  # it: the trap stops a running Lake command and waits for it, removes
  # the directory, then dies of the same signal.
  lake_pid= lake_launching=
  # lake_stop (defined before the traps): TERM to the running command's session, or to the command
  # itself while it has not yet made one (before setsid), up to 30
  # seconds for it to end, then KILL to both.
  lake_stop() {
    [ -n "$lake_pid" ] || { [ -n "$lake_launching" ] && lake_pid=$!; } || return 0
    kill -TERM -- -"$lake_pid" 2>/dev/null || kill -TERM "$lake_pid" 2>/dev/null
    local i=0
    while { kill -0 -- -"$lake_pid" || kill -0 "$lake_pid"; } 2>/dev/null && [ $i -lt 30 ]; do sleep 1; i=$((i + 1)); done
    kill -KILL -- -"$lake_pid" 2>/dev/null; kill -KILL "$lake_pid" 2>/dev/null
    wait "$lake_pid" 2>/dev/null; lake_pid=; }
  lake_clean() { [ -n "${VCC_KEEP_LAKE:-}" ] || rm -rf "$lake_dir"; }
  lake_sig() {
    lake_stop
    lake_clean; trap - HUP INT TERM; kill -"$1" $$; }
  trap 'lake_sig HUP' HUP; trap 'lake_sig INT' INT; trap 'lake_sig TERM' TERM
  # A shell exit inside the area (set -u, say) removes it too.
  trap 'lake_clean' EXIT
  # Lake's compiler launcher and the executable it links run from the
  # scratch directory: a probe first, under the traps.
  if ! { printf '#!/bin/sh\nexit 0\n' > "$lake_dir/exec-probe" && chmod +x "$lake_dir/exec-probe" && "$lake_dir/exec-probe"; } 2>/dev/null; then
    fail "lake: a program cannot run from the scratch directory under ${TMPDIR:-/var/tmp} (a noexec mount?); the area needs one that can"
  else lake_area "$lake_dir"; fi
  trap - HUP INT TERM EXIT
  lake_clean
fi
fi # lake

# --- The differential and ABI harnesses, quick modes (docs/TESTING.md):
#     self-tests against gcc and injected faults, and the compiler under
#     test once it compiles C.
if area difftest; then
"$root/tests/difftest/quick.sh" > "$out/difftest-quick.log" 2>&1; hrc=$?
sub_harness "difftest quick mode" difftest "$out/difftest-quick.log" "$hrc"
fi # difftest

if area abi; then
"$root/tests/abi/quick.sh" > "$out/abi-quick.log" 2>&1; hrc=$?
sub_harness "abi quick mode" abi "$out/abi-quick.log" "$hrc"
fi # abi

echo "---"; echo "$passes passed, $fails failed${only:+ (areas: $only)}"
[ "$fails" -eq 0 ]
