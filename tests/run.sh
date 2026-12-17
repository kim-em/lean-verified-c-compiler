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
# under load, is for main.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
# The areas, in the order each first appears in this file, with what each
# covers (for --list). An area can have several blocks; the selected
# blocks run in file order.
area_list=(
  "fixtures: the two-unit fixtures (tests/fixtures), all lean-cc/gcc combinations, PIE, the driver's links and ld's, --check-image"
  "separate-link: the linked-image check on the delivery path, separate links and their replay, --check-image of ld's links"
  "intake: tests/intake: accept/ end to end, the slice check's accept and reject fixtures, dialects, --emit-c-unit"
  "driver: the driver's behaviour, the code model (PIE or not, the compile-default probe), the time report, tests/driver (flags, tooltables, probes)"
  "build-systems: tests/build-systems (Autoconf, CMake and Meson builds with CC=lean-cc) and its self-tests"
  "pipefail: the has helper and scripts/pipefail-lint.sh (#58, #68, #84)"
  "scripts: this script's own selector and area-block self-tests, scripts/spec-imports.sh, scripts/main-theorems.sh, tests/mutation_check_test.py"
  "tracker: tests/tracker_test.py"
  "link-image: tests/link-image.sh"
  "emit: tests/emit/smoke.sh"
  "regalloc: tests/regalloc-corpus.sh"
  "bench: tests/bench-smoke.sh"
  "workflows: tests/workflow_check.py on .github/workflows"
  "difftest: tests/difftest/quick.sh"
  "abi: tests/abi/quick.sh"
)
usage="usage: tests/run.sh [--only AREA[,AREA...]] | tests/run.sh --list"
only=; only_set=0; list=0; selftest=0
# --selftest-areas, only as the first argument and only with
# VCC_RUN_SH_SELFTEST=1 in the environment, is internal to this script's
# self-test (the scripts area): see below. Either one alone is refused,
# so an inherited variable cannot turn a run into a false pass.
if [ "${1:-}" = --selftest-areas ]; then selftest=1; shift; fi
if { [ "$selftest" = 1 ] && [ "${VCC_RUN_SH_SELFTEST:-}" != 1 ]; } || { [ "$selftest" = 0 ] && [ -n "${VCC_RUN_SH_SELFTEST:-}" ]; }; then
  echo "run.sh: --selftest-areas and VCC_RUN_SH_SELFTEST=1 are internal to the self-test, and go together" >&2; exit 2
fi
while [ $# -gt 0 ]; do
  case $1 in
    --list) [ "$list" = 0 ] || { echo "run.sh: --list given twice; $usage" >&2; exit 2; }; list=1; shift ;;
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
  [ "$only_set" = 0 ] || { echo "run.sh: --list takes no other option; $usage" >&2; exit 2; }
  printf '%s\n' "${area_list[@]}"; exit $?
fi
if [ "$only_set" = 1 ]; then
  # One line of comma-separated area names, nothing else (no empty name,
  # no blank or newline), so that a malformed list cannot run less than
  # it names.
  [[ "$only" =~ ^[a-z-]+(,[a-z-]+)*$ ]] || { echo "run.sh: --only takes AREA[,AREA...], comma-separated area names: '$only'" >&2; exit 2; }
  IFS=, read -r -a only_areas <<< "$only"
  for a in "${only_areas[@]}"; do
    known=0; for e in "${area_list[@]}"; do [ "${e%%:*}" = "$a" ] && known=1; done
    [ "$known" = 1 ] || { echo "run.sh: unknown area '$a' (tests/run.sh --list)" >&2; exit 2; }
  done
fi
# area NAME: whether this run includes area NAME.
area() {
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

[ -x "$cc" ] || { echo "lean-cc not built; run lake build"; exit 1; }
# A stale lean-cc (left over from an earlier build, when the current
# sources do not build) would test another compiler: refuse it.
if command -v lake > /dev/null && ! (cd "$root" && lake --no-build build lean-cc > /dev/null 2>&1); then
  echo "lean-cc is not up to date with the sources (lake --no-build build lean-cc fails); run lake build"; exit 1; fi

# --- tests/MANIFEST records the lean-c-frontend revision that
#     lake-manifest.json pins, with the checksums of its corpus files at it
#     (difftest.py pins; the corpus mode refuses otherwise): checked first,
#     as it is cheap, and the suite stops there if it fails: a repin must
#     update the record.
if python3 -I "$root/tests/difftest/difftest.py" pins > "$out/pins.log" 2>&1; then
  pass "tests/MANIFEST's lean-c-frontend record matches lake-manifest.json"
else fail "tests/MANIFEST's lean-c-frontend record: $(tail -1 "$out/pins.log")"; echo "---"; echo "$passes passed, $fails failed (stopped: update the record first)"; exit 1; fi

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
check_run() { # name exe   (stdout compared byte for byte, and the exit status)
  local rc
  "$2" > "$out/stdout.txt"; rc=$?
  if cmp -s "$out/stdout.txt" "$exp_out" && [ "$rc" == "$exp_rc" ]; then pass "$1"
  else fail "$1 (stdout/exit differ: rc=$rc)"; fi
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
#     sixth reviews), and FAKE_SEL_PIE=WORD makes it -fpie under the
#     argument WORD (-pthread, -DSELECT_PIE), as a specs file may (#187's
#     fifth and seventh reviews); FAKE_LOG, if set, logs
#     each probe.
printf '#!/bin/sh\nm=-fno-PIE; [ "$FAKE_PIE" = -pie ] && m=-fPIE; [ -n "$FAKE_LEVEL" ] && m=$FAKE_LEVEL\n[ -n "$FAKE_SEL_PIE" ] && case " $* " in *" $FAKE_SEL_PIE "*) m=-fpie ;; esac\ncase "$*" in\n  *"-E -Xpreprocessor -dM -x c /dev/null") [ -n "$FAKE_LOG" ] && echo level >> "$FAKE_LOG"; exec %s "$@" $m ;;\nesac\ncase " $* " in\n  *" -c "*|*" -S "*|*" -E "*|*" -M "*|*" -MM "*|*" -fsyntax-only "*) exec %s $m "$@" ;;\nesac\nexec %s $m $FAKE_PIE "$@"\n' \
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
#     Under a PIE compile default the host preprocessing step (-MD)
#     follows it too: the program and its dependency file take the PIE
#     branch, with and without -MD (#187's twenty-eighth review).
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
want="|||||||||level level level level |||"
if [ "$pl" = "$want" ]; then
  pass "code model: each probe runs only for an invocation that uses its default"
else fail "code model: the probes run ('$pl', want '$want')"; fi
#     The compile default is the bare baseline's; a specs file that
#     selects the code model by another option of the invocation is not
#     supported, and the options probe refuses it (the coordinator, on
#     #187's twelfth review): faked here by FAKE_SEL_PIE, -fpie under
#     -pthread, a -D, -include, -MD, the profile's -D__STDC_NO_THREADS__=1,
#     the alias scan's -M or -MG, or the preprocessing step's -H or -o. Each is refused, with nothing written, and
#     the same build without the selecting option compiles at the
#     default (status 6, zero.h).
mkdir -p "$out/fakepie/pt"
printf '#if __PIE__ == 1\n#include "one.h"\n#else\n#include "zero.h"\n#endif\nint main(void) { return V; }\n' > "$out/fakepie/pt/pt.c"
printf '#define V 5\n' > "$out/fakepie/pt/one.h"; printf '#define V 6\n' > "$out/fakepie/pt/zero.h"
cp "$out/fakepie/pt/one.h" "$out/fakepie/pt/one.keep"
specs_ok=1
for k in 0 1 2 3 4 5 6 7 8 9 10 11; do
  case $k in
    0) word=-pthread opts=(-pthread) ;;
    1) word=-DSELECT_PIE=__PIE__ opts=(-DSELECT_PIE=__PIE__) ;;
    2) word=-include opts=(-include "$out/fakepie/pt/one.keep") ;;
    3) word=-MD opts=(-MD -MF "$out/fakepie/pt/sp.d") ;;
    4) word=-D__STDC_NO_THREADS__=1 opts=() ;;
    5) word=-M opts=() ;;
    6) word=-MQ opts=(-MD -MF "$out/fakepie/pt/sp.d") ;;  # the driver's own -MQ (#187's fifteenth review)
    7) word=-MT opts=() ;;  # the alias scan's -MT
    8) word=-H opts=(-H) ;;  # the preprocessing step's -H (#187's sixteenth review)
    9) word=-o opts=() ;;  # the preprocessing step's -o (#187's seventeenth review)
    10) word=-MG opts=(-MG) ;;  # the alias scan's -MG
    11) word=-v opts=(-v -MD -MF "$out/fakepie/pt/sp.d") ;;  # the step's -v (#187's twenty-sixth review)
  esac
  rm -f "$out/fakepie/pt/sp.o" "$out/fakepie/pt/sp.d" "$out/fakepie/pt/sp.json"
  if FAKE_SEL_PIE=$word fp -no-pie "$cc" "${opts[@]}" -c "$out/fakepie/pt/pt.c" -o "$out/fakepie/pt/sp.o" \
       --time-report="$out/fakepie/pt/one.h" 2>"$out/fakepie/err" \
     || ! has 'depends on this invocation.s options' < "$out/fakepie/err" \
     || [ -e "$out/fakepie/pt/sp.o" ] || [ -e "$out/fakepie/pt/sp.d" ] || ! cmp -s "$out/fakepie/pt/one.h" "$out/fakepie/pt/one.keep"; then
    specs_ok=0; echo "  selecting by $word: $(head -2 "$out/fakepie/err")"
  fi
done
if [ $specs_ok = 1 ] && FAKE_SEL_PIE=-pthread fp -no-pie "$cc" -c "$out/fakepie/pt/pt.c" -o "$out/fakepie/pt/sp.o" -MD -MF "$out/fakepie/pt/sp.d" 2>"$out/fakepie/err" \
   && fp -no-pie "$cc" "$out/fakepie/pt/sp.o" -o "$out/fakepie/pt/sp" 2>>"$out/fakepie/err" \
   && { "$out/fakepie/pt/sp"; [ $? = 6 ]; } && grep -q 'zero\.h' "$out/fakepie/pt/sp.d" && ! grep -q 'one\.h' "$out/fakepie/pt/sp.d" \
   && ! FAKE_SEL_PIE=-pthread fp -no-pie "$cc" --check-image="$out/fakepie/pt/sp" --c-unit="$out/fakepie/pt/pt.c" -pthread 2>"$out/fakepie/err" \
   && has 'depends on this invocation.s options' < "$out/fakepie/err"; then
  pass "code model: a specs file selecting the code model by an option (-pthread, -D, -include, -MD, the profile's macros, -M, -H, -o, -MG, -v) is refused, nothing written; without it the default applies"
else fail "code model: specs selecting by an option: $(head -3 "$out/fakepie/err")"; fi
#     A -D__PIE__ of the user's is not read as gcc's level: under a
#     non-PIE default, -D__PIE__=2 defines __PIE__ alone, as in gcc, and
#     -U of a PIE macro, however spelt, undefines it in the frontend as
#     in gcc (#187's twelfth review).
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
#     The scan gets the profile's macros before the user's options, as
#     the preprocessing pass does, so -U__STDC_NO_THREADS__ applies over
#     them in both: with an existing output, a header only the profile's
#     branch includes is neither compiled nor scanned (#187's eleventh
#     review).
printf '#ifdef __STDC_NO_THREADS__\n#include "nothere.h"\n#endif\nint u;\n' > "$out/fakepie/pt/nt.c"
echo old > "$out/fakepie/pt/nt.i"
if "$cc" -E -U__STDC_NO_THREADS__ "$out/fakepie/pt/nt.c" -o "$out/fakepie/pt/nt.i" 2>"$out/fakepie/err" \
   && grep -q 'int u;' "$out/fakepie/pt/nt.i"; then
  pass "code model: the alias scan puts the profile's macros before the user's -U, as the preprocessing pass does"
else fail "code model: the alias scan and -U of a profile macro: $(head -3 "$out/fakepie/err")"; fi
#     ... and gets them at all (#187's fifteenth review): a header only the
#     profile's branch includes is a read of the build, which a time
#     report may not overwrite.
printf '#ifdef __STDC_NO_THREADS__\n#include "pm.h"\n#endif\nint u;\n' > "$out/fakepie/pt/pm.c"
printf '/* pm */\n' > "$out/fakepie/pt/pm.h"; cp "$out/fakepie/pt/pm.h" "$out/fakepie/pt/pm.keep"
if ! "$cc" -c "$out/fakepie/pt/pm.c" -o "$out/fakepie/pt/pm.o" --time-report="$out/fakepie/pt/pm.h" 2>"$out/fakepie/err" \
   && cmp -s "$out/fakepie/pt/pm.h" "$out/fakepie/pt/pm.keep"; then
  pass "code model: the alias scan sees a header the profile's macros include"
else fail "code model: the alias scan and the profile's macros: $(head -3 "$out/fakepie/err")"; fi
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
   && has 'unterminated comment' < "$out/fakepie/err2" \
   && gcc -std=c17 -fPIE -DLOCAL -U "$(printf 'LOCAL\r/*')" -fsyntax-only "$out/fakepie/pt/nl.c" 2>>"$out/fakepie/err" \
   && mkdir -p "$out/fakepie/pt/-D __STDC_NO_THREADS__" \
   && (cd "$out/fakepie/pt" && "$cc" -I '-D __STDC_NO_THREADS__' -DLOCAL -fsyntax-only ucn.c) 2>>"$out/fakepie/err" \
   && gcc -std=c17 -fPIE -U '__PIE__\u00' -fsyntax-only "$out/fakepie/pt/up.c" 2>>"$out/fakepie/err" \
   && ! "$cc" -U ' /**/__STDC_NO_THREADS__' -fsyntax-only "$out/fakepie/pt/ucn.c" -DLOCAL 2>"$out/fakepie/err2" \
   && has "is not supported with C input: '__STDC_NO_THREADS__'" < "$out/fakepie/err2"; then
  pass "code model: -U reads the whole identifier (a UCN, UTF-8), -U 'LOCAL\\u00E9' undefines LOCALé, -U '__PIE__\\u00' (no UCN) undefines __PIE__, an initial combining mark, an unterminated comment (after a C23 digit separator too) and a forbidden UCN on the line (Annex D.2 at an identifier's start, UTF-8 too; not after an exponent's sign) are refused, a newline or carriage return in a -D or -U operand is refused (passed to gcc under -E and -M; not read in an -Xpreprocessor word), an include directory named '-D __STDC_NO_THREADS__' is no -D, and a spelled-out -U of a profile macro is refused"
else fail "code model: -U names: $(head -3 "$out/fakepie/err") $(head -2 "$out/fakepie/err2")"; fi
#     A probe that fails is the build's failure (#187's eighth review);
#     the files the build reads are then not known, so no time report
#     is written, with a note, over the source or a header it includes
#     or anywhere (#187's ninth and tenth reviews).
rm -f "$out/fakepie/pt/fail.json"
printf '#include "h.h"\nint f(void) { return 0; }\n' > "$out/fakepie/pt/inc.c"; printf '/* h */\n' > "$out/fakepie/pt/h.h"
cp "$out/fakepie/pt/h.h" "$out/fakepie/pt/h.keep"; cp "$out/fakepie/pt/inc.c" "$out/fakepie/pt/inc.keep"
if FAKE_LEVEL=-fvcc-no-such-flag fp -no-pie "$cc" -fsyntax-only --time-report="$out/fakepie/pt/fail.json" "$out/fakepie/s.c" 2>"$out/fakepie/err"; then
  fail "code model: a failing compile-default probe must fail the build"
elif grep -q "cannot read the host gcc's compile default" "$out/fakepie/err" && grep -q "the time report is not written" "$out/fakepie/err" \
   && [ ! -e "$out/fakepie/pt/fail.json" ] \
   && ! FAKE_LEVEL=-fvcc-no-such-flag fp -no-pie "$cc" -c "$out/fakepie/pt/inc.c" -o "$out/fakepie/pt/inc.o" --time-report="$out/fakepie/pt/h.h" 2>/dev/null \
   && ! FAKE_LEVEL=-fvcc-no-such-flag fp -no-pie "$cc" -c "$out/fakepie/pt/inc.c" -o "$out/fakepie/pt/inc.o" --time-report="$out/fakepie/pt/inc.c" 2>/dev/null \
   && cmp -s "$out/fakepie/pt/h.h" "$out/fakepie/pt/h.keep" && cmp -s "$out/fakepie/pt/inc.c" "$out/fakepie/pt/inc.keep"; then
  pass "code model: a failing compile-default probe fails the build and writes no time report (not over the source or its header)"
else fail "code model: the failing probe: $(head -3 "$out/fakepie/err")"; fi
#     A flag lean-cc accepts as having no effect that the host gcc may
#     not know (-mno-ibt, unknown to GCC 11) does not fail an invocation
#     with no host preprocessing step through the probe (#187's seventh
#     review).
if "$cc" -fsyntax-only -mno-ibt "$out/fakepie/s.c" 2>"$out/fakepie/err" \
   && "$cc" -c -mno-ibt "$out/fakepie/s.c" -o "$out/fakepie/ibt.o" 2>>"$out/fakepie/err"; then
  pass "code model: -mno-ibt with no host preprocessing step compiles, whatever the host gcc knows of it"
else fail "code model: -mno-ibt and the probe: $(head -3 "$out/fakepie/err")"; fi
mkdir -p "$out/fakepie/inc"
printf '#define __PIE__ 9\n' > "$out/fakepie/inc/stdc-predef.h"
#     The baseline probe reads no header; the options probes read
#     stdc-predef.h as the host preprocessing pass does, so one from
#     CPATH or C_INCLUDE_PATH that redefines __PIE__ is refused, an
#     unsupported setup (#187's fourteenth review), and so is a
#     function-like definition (#187's sixteenth review).
if "$cc" -fsyntax-only -fuse-ld=nonexistent "$out/fakepie/s.c" 2>"$out/fakepie/err" \
   && ! CPATH="$out/fakepie/inc" "$cc" -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err2" \
   && has 'depends on this invocation.s options or headers' < "$out/fakepie/err2" \
   && ! C_INCLUDE_PATH="$out/fakepie/inc" "$cc" -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err2" \
   && has 'depends on this invocation.s options or headers' < "$out/fakepie/err2" \
   && mkdir -p "$out/fakepie/incpic" && printf '#undef __PIC__\n#define __PIC__ 1\n' > "$out/fakepie/incpic/stdc-predef.h" \
   && ! CPATH="$out/fakepie/incpic" fp -pie "$cc" -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err2" \
   && has 'depends on this invocation.s options or headers' < "$out/fakepie/err2" \
   && mkdir -p "$out/fakepie/incfn" && printf '#define __PIE__(x) 1\n' > "$out/fakepie/incfn/stdc-predef.h" \
   && ! CPATH="$out/fakepie/incfn" fp -no-pie "$cc" -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err2" \
   && has 'depends on this invocation.s options or headers' < "$out/fakepie/err2" \
   && mkdir -p "$out/fakepie/inccond" \
   && printf '#if defined __PIE__ && __PIE__ == 7\n#undef __PIC__\n#define __PIC__ 9\n#endif\n' > "$out/fakepie/inccond/stdc-predef.h" \
   && CPATH="$out/fakepie/inccond" fp -no-pie "$cc" -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err2" \
   && fp -no-pie "$cc" -D__PIE__=7 -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err2" \
   && ! CPATH="$out/fakepie/inccond" fp -no-pie "$cc" -D__PIE__=7 -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err2" \
   && has 'depends on this invocation.s options or headers' < "$out/fakepie/err2" \
   && mkdir -p "$out/fakepie/incfn2" && printf '#undef __PIE__\n#define __PIE__(x) 2\n' > "$out/fakepie/incfn2/stdc-predef.h" \
   && fp -no-pie "$cc" -D '__PIE__(x)=1' -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err2" \
   && ! CPATH="$out/fakepie/incfn2" fp -no-pie "$cc" -D '__PIE__(x)=1' -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err2" \
   && has 'depends on this invocation.s options or headers' < "$out/fakepie/err2" \
   && "$cc" -D '__PIE__="a  b"' -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err2" \
   && "$cc" -D '/* __PIE__ */ __PIE__=1' -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err2" \
   && mkdir -p "$out/fakepie/incok" && printf '/* predef */\n' > "$out/fakepie/incok/stdc-predef.h" \
   && cp "$out/fakepie/incok/stdc-predef.h" "$out/fakepie/incok/keep" \
   && { CPATH="$out/fakepie/incok" "$cc" -fsyntax-only --time-report="$out/fakepie/incok/stdc-predef.h" "$out/fakepie/s.c" 2>/dev/null; true; } \
   && { CPATH="$out/fakepie/incok" "$cc" -static -fvcc-require-image-check --time-report="$out/fakepie/incok/stdc-predef.h" \
        "$out/fakepie/s.c" -o "$out/fakepie/incok/x" 2>/dev/null; true; } \
   && ! CPATH="$out/fakepie/incok" "$cc" -S "$out/fakepie/s.c" -o "$out/fakepie/incok/stdc-predef.h" 2>/dev/null \
   && ! CPATH="$out/fakepie/incok" "$cc" --emit-c-unit="$out/fakepie/s.c" -o "$out/fakepie/incok/stdc-predef.h" 2>/dev/null \
   && cmp -s "$out/fakepie/incok/stdc-predef.h" "$out/fakepie/incok/keep" \
   && mkdir -p "$out/fakepie/incobj" && printf '#undef __PIE__\n#define __PIE__(x) + 1\n' > "$out/fakepie/incobj/stdc-predef.h" \
   && fp -no-pie "$cc" -D '__PIE__=(x) + 1' -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err2" \
   && ! CPATH="$out/fakepie/incobj" fp -no-pie "$cc" -D '__PIE__=(x) + 1' -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err2" \
   && has 'depends on this invocation.s options or headers' < "$out/fakepie/err2" \
   && mkdir -p "$out/fakepie/inctok" && printf '#undef __PIE__\n#define __PIE__ 2+ +3\n' > "$out/fakepie/inctok/stdc-predef.h" \
   && ! CPATH="$out/fakepie/inctok" fp -no-pie "$cc" -D '__PIE__=2++3' -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err2" \
   && has 'depends on this invocation.s options or headers' < "$out/fakepie/err2" \
   && "$cc" -std=c17 -D '__PIE__(x)=x %:%: x' -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err2" \
   && TMPDIR= "$cc" -c "$out/fakepie/s.c" -o "$out/fakepie/tmpdir.o" 2>"$out/fakepie/err2" \
   && ! (cd "$out/fakepie" && "$cc" -std=c17 -CC -save-temps -D '__PIE__=1/**/' -c s.c -o cc.o) 2>"$out/fakepie/err2" && has "'-CC' is not supported when compiling C" < "$out/fakepie/err2" \
   && (cd "$out/fakepie" && "$cc" -std=c17 -E -CC -D '__PIE__=1/**/' s.c -o cc.i) 2>"$out/fakepie/err2" \
   && ! (cd "$out/fakepie" && "$cc" -std=c17 -CC -save-temps -D "$(printf '__PIE__=1/* x\r y */ + 2')" -c s.c -o cc.o) 2>"$out/fakepie/err2" && has "'-CC' is not supported when compiling C" < "$out/fakepie/err2" \
   && (cd "$out/fakepie" && "$cc" -std=c17 -E -CC -D "$(printf '__PIE__=1/* x\r y */ + 2')" s.c -o cc.i) 2>"$out/fakepie/err2" \
   && ! (cd "$out/fakepie" && "$cc" -std=c17 -save-temps -D "$(printf '__PIE__=1/* x\r y */ + 2')" -c s.c -o cc.o) 2>"$out/fakepie/err2" \
   && has 'a newline or carriage return in a macro operand' < "$out/fakepie/err2" \
   && "$cc" -c -MMD -MP "$out/fakepie/s.c" -o "$out/fakepie/mp.o" 2>"$out/fakepie/err2" && [ -s "$out/fakepie/mp.d" ] \
   && ! PATH=/nonexistent "$cc" -Wl,--version "$out/fakepie/s.c" 2>"$out/fakepie/err2" && has 'a pure linker query' < "$out/fakepie/err2" \
   && mkdir -p "$out/fakepie/nl
dir" && cp "$out/fakepie/incok/keep" "$out/fakepie/nl
dir/stdc-predef.h" \
   && ! CPATH="$out/fakepie/nl
dir" "$cc" -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err2" \
   && has 'cannot identify the' < "$out/fakepie/err2" \
   && mkdir -p "$out/fakepie/nl" \
   && ! CPATH="$out/fakepie/nl
dir" "$cc" -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err2" \
   && has 'cannot identify the' < "$out/fakepie/err2" \
   && "$cc" -c -MMD -MT 'foo\: bar' "$out/fakepie/s.c" -o "$out/fakepie/colon.o" 2>"$out/fakepie/err2" \
   && "$cc" -c -MMD -MT '$(ROOT:a=b)/m.o' "$out/fakepie/s.c" -o "$out/fakepie/subst.o" 2>"$out/fakepie/err2" \
   && "$cc" -c -MMD -MT 'build\:' -MT '/dev/null.stamp' "$out/fakepie/s.c" -o "$out/fakepie/stamp.o" 2>"$out/fakepie/err2" \
   && "$cc" -c -MD -MT '$(if yes,app.o,: /dev/null fallback)' "$out/fakepie/s.c" -o "$out/fakepie/mkexpr.o" 2>"$out/fakepie/err2" \
   && "$cc" -c -MD -MT '$(if yes,app.o,}: /dev/null fallback)' "$out/fakepie/s.c" -o "$out/fakepie/mkexpr2.o" 2>"$out/fakepie/err2" \
   && "$cc" -c -MD -MT 'app.o$: /dev/null other.o' "$out/fakepie/s.c" -o "$out/fakepie/mkexpr3.o" 2>"$out/fakepie/err2" \
   && { make -pq -f "$out/fakepie/mkexpr.d" > /dev/null 2>"$out/fakepie/err2"; [ $? -le 1 ] && ! has 'missing separator' < "$out/fakepie/err2"; } \
   && { make -pq -f "$out/fakepie/mkexpr2.d" > /dev/null 2>"$out/fakepie/err2"; [ $? -le 1 ] && ! has 'missing separator' < "$out/fakepie/err2"; } \
   && { make -pq -f "$out/fakepie/mkexpr3.d" > /dev/null 2>"$out/fakepie/err2"; [ $? -le 1 ] && ! has 'missing separator' < "$out/fakepie/err2"; } \
   && "$cc" -c -MD -MT 'spat.o: %.o' "$out/fakepie/s.c" -o "$out/fakepie/spat.o" 2>"$out/fakepie/err2" \
   && ! (cd "$out/fakepie" && "$cc" -std=c2x -CC -save-temps -D "__PIE__=1'/*' /**/ + 2" -c s.c -o c2x.o) 2>"$out/fakepie/err2" && has -e "'-CC' is not supported when compiling C" -e "'-std=c23' is not supported with C input on this host" < "$out/fakepie/err2" \
   && (cd "$out/fakepie" && "$cc" -std=c2x -E -CC -D "__PIE__=1'/*' /**/ + 2" s.c -o c2x.i) 2>"$out/fakepie/err2" \
   && ! (cd "$out/fakepie" && "$cc" -std=c17 -CC -save-temps -D "__PIE__=1'/*' /**/ + 2" -c s.c -o c17.o) 2>"$out/fakepie/err2" && has "'-CC' is not supported when compiling C" < "$out/fakepie/err2" \
   && (cd "$out/fakepie" && "$cc" -std=c17 -E -CC -D "__PIE__=1'/*' /**/ + 2" s.c -o c17.i) 2>"$out/fakepie/err2" \
   && mkdir -p "$out/fakepie/crA" "$out/fakepie/crA$(printf '\r')B" "$out/fakepie/B" \
   && cp "$out/fakepie/incok/keep" "$out/fakepie/crA$(printf '\r')B/stdc-predef.h" \
   && ! CPATH="$out/fakepie/crA$(printf '\r')B" "$cc" -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err2" \
   && has 'cannot identify the' < "$out/fakepie/err2" \
   && ! "$cc" --emit-unit=demo --c-unit="$out/fakepie/s.c" -o "$out/fakepie/incok/stdc-predef.h" 2>"$out/fakepie/err2" \
   && has 'not of --emit-unit' < "$out/fakepie/err2" && cmp -s "$out/fakepie/incok/stdc-predef.h" "$out/fakepie/incok/keep" \
   && ! "$cc" -std=c2x -CC -save-temps -D "__PIE__=1'000/* note */" -c "$out/fakepie/s.c" -o "$out/fakepie/sep.o" 2>"$out/fakepie/err2" && has -e "'-CC' is not supported when compiling C" -e "'-std=c23' is not supported with C input on this host" < "$out/fakepie/err2" \
   && "$cc" -std=c2x -E -CC -D "__PIE__=1'000/* note */" "$out/fakepie/s.c" -o "$out/fakepie/sep.i" 2>"$out/fakepie/err2" \
   && "$cc" --emit-c-unit="$out/fakepie/s.c" -o - 2>"$out/fakepie/err2" | has 'globl f' && [ ! -e ./- ]; then
  pass "code model: the compile-default probe takes no -fuse-ld=, and a stdc-predef.h from CPATH or C_INCLUDE_PATH redefining __PIE__ (function-like too, or under a -D of the user's), or __PIC__ alone, is refused; the user's -D of one is compared as gcc prints it (object- or function-like, digraphs); neither a time report, -S -o nor --emit-c-unit -o replaces a header the probes read, and one it cannot name (even with an existing prefix) is refused; an escaped colon, a substitution reference or a /dev/null-prefixed target or a Make expression (delimiters matched, one-character references) in -MT, a carriage return in a directory (refused) and --emit-unit's -o are handled; -CC -save-temps -c of C is refused (settled), and the comment and token cases are preprocessed (-E -CC) instead, Make parses the rules with Make expressions (Codex round 12 on PR #213), and a carriage return in a -D (in a comment too) is refused; -MMD -MP compiles; a pure linker query with C is refused before the probes; --emit-c-unit -o - is standard output; an empty TMPDIR is no failure"
  mkdir -p "$out/fakepie/-Dinc"
  #   -I -Dinc is a directory (#187's seventh review): kept with its
  #   option, so no -I is left to take the probe's -nostdinc.
  (cd "$out/fakepie" && "$cc" -fsyntax-only -I -Dinc s.c) 2>>"$out/fakepie/err" \
    && pass "code model: -I with a directory named -Dinc reaches the probe whole" \
    || fail "code model: -I -Dinc and the probe: $(head -3 "$out/fakepie/err")"
else fail "code model: the compile-default probe: $(head -3 "$out/fakepie/err")"; fi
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
#     A link -fvcc-require-image-check refuses is refused with nothing
#     written, not over an assembly input a time report names, and
#     -fsyntax-only, which links nothing, is no refused link (#187's
#     seventeenth and eighteenth reviews).
printf '.text\n' > "$out/fakepie/st.s"; cp "$out/fakepie/st.s" "$out/fakepie/st.keep"
if ! "$cc" -static -fvcc-require-image-check "$out/fakepie/s.c" "$out/fakepie/st.s" -o "$out/fakepie/st" \
       --time-report="$out/fakepie/st.s" 2>"$out/fakepie/err" \
   && has 'fvcc-require-image-check: -static' < "$out/fakepie/err" && [ ! -e "$out/fakepie/st" ] \
   && cmp -s "$out/fakepie/st.s" "$out/fakepie/st.keep" \
   && "$cc" -fsyntax-only -static -fvcc-require-image-check "$out/fakepie/s.c" 2>>"$out/fakepie/err" \
   && "$cc" -fsyntax-only -nostdlib -pie "$out/fakepie/s.c" 2>>"$out/fakepie/err"; then
  pass "code model: a link -fvcc-require-image-check refuses writes nothing, not over an input; -fsyntax-only is no link"
else fail "code model: the refused link and -fsyntax-only: $(head -3 "$out/fakepie/err")"; fi
#     A real specs file whose clause holds only without -dM (#187's
#     eighteenth review): the probes give -dM to the preprocessor, not to
#     the driver, so the -pthread clause is seen, and refused.
mkdir -p "$out/fakepie/dmspecs"
printf '*cpp:\n+ %%{pthread:%%{!dM:-fpie}}\n\n' > "$out/fakepie/dmspecs/specs"
printf '#!/bin/sh\nexec %s -specs=%s "$@"\n' "$(command -v gcc)" "$out/fakepie/dmspecs/specs" > "$out/fakepie/dmspecs/gcc"; chmod +x "$out/fakepie/dmspecs/gcc"
if PATH="$out/fakepie/dmspecs:$PATH" "$cc" -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err" \
   && ! PATH="$out/fakepie/dmspecs:$PATH" "$cc" -pthread -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err" \
   && has 'depends on this invocation.s options' < "$out/fakepie/err"; then
  pass "code model: a specs clause on -pthread that holds only without -dM is refused"
else fail "code model: specs without -dM: $(head -3 "$out/fakepie/err")"; fi
#     A real specs rule defining __PIE__ under -std=c17: the reference run
#     gets its dialect through -Xpreprocessor, unseen by the rule (#187's
#     twenty-seventh review), so the probes differ from it, refused.
mkdir -p "$out/fakepie/stdspecs"
printf '*cpp:\n+ %%{std=c17:-D__PIE__=1}\n\n' > "$out/fakepie/stdspecs/specs"
printf '#!/bin/sh\nexec %s -specs=%s "$@"\n' "$(command -v gcc)" "$out/fakepie/stdspecs/specs" > "$out/fakepie/stdspecs/gcc"; chmod +x "$out/fakepie/stdspecs/gcc"
if PATH="$out/fakepie/stdspecs:$PATH" "$cc" -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err" \
   && ! PATH="$out/fakepie/stdspecs:$PATH" "$cc" -std=c17 -fsyntax-only "$out/fakepie/s.c" 2>"$out/fakepie/err" \
   && has 'depends on this invocation.s options' < "$out/fakepie/err"; then
  pass "code model: a specs rule defining __PIE__ under -std=c17 is refused"
else fail "code model: specs on -std: $(head -3 "$out/fakepie/err")"; fi
if PATH=/nonexistent "$cc" -dumpmachine > "$out/fakepie/dm" 2>&1 && PATH=/nonexistent "$cc" --help > /dev/null 2>&1; then
  pass "code model: -dumpmachine and --help answer without a host gcc (no probe)"
else fail "code model: -dumpmachine or --help needed the host gcc: $(head -3 "$out/fakepie/dm")"; fi
fi # driver

if area separate-link; then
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
  local name=$1 o=$2; shift 2
  if VCC_OBJDUMP=/nonexistent/objdump "$cc" -fvcc-require-image-check "$@" -o "$o" 2>"$out/stage.err"; then
    fail "separate link: $name: the check did not run (it passed with no disassembler)"
  elif grep -q "independent disassembler" "$out/stage.err" && [ ! -e "$o" ]; then
    "$cc" -fvcc-require-image-check "$@" -o "$o" 2>"$out/stage.err" && [ ! -s "$out/stage.err" ] \
      && check_run "separate link: $name is checked from its unit records (and refused when the check cannot run)" "$o" \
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
#     One source compiled twice (one tag): refused, its anchors would be
#     ambiguous.
printf 'int NAME(void) { return 1; }\n' > "$sl/src/twice.c"
(cd "$sl/src" && "$cc" -c -DNAME=f1 twice.c -o ../t1.o && "$cc" -c -DNAME=f2 twice.c -o ../t2.o)
"$cc" "$sl/a.o" "$sl/b.o" "$sl/t1.o" "$sl/t2.o" -o "$sl/app-twice" 2>"$out/stage.err" && fail "separate link: one source compiled twice must be refused" \
  || { grep -q "two lean-cc units with the tag" "$out/stage.err" && [ ! -e "$sl/app-twice" ] \
    && pass "separate link: one source compiled twice into one link is refused (one tag)" || fail "separate link: twice: $(head -3 "$out/stage.err")"; }
#     A shared library with a record (t1.o has no relocations, so gcc
#     makes one of it) is outside the profile.
if gcc -shared "$sl/t1.o" -o "$sl/libvccsh.so" 2>"$out/stage.err"; then
  "$cc" "$sl/a.o" "$sl/b.o" -L"$sl" -lvccsh -o "$sl/app-so" 2>"$out/stage.err" && fail "separate link: a shared library with a record must be refused" \
    || { grep -q "a shared library with lean-cc's units" "$out/stage.err" && [ ! -e "$sl/app-so" ] \
      && pass "separate link: a shared library with a unit record is refused" \
      || fail "separate link: shared library: $(head -3 "$out/stage.err")"; }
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
#     A linker script that discards one included unit's note: refused,
#     not taken for foreign code.
printf 'SECTIONS { /DISCARD/ : { *b.o(.note.vcc.unit) } } INSERT AFTER .bss;\n' > "$sl/drop-note.ld"
if "$cc" "$sl/a.o" "$sl/b.o" -Wl,-T,"$sl/drop-note.ld" -o "$sl/app-dropped" 2>"$out/stage.err"; then
  fail "separate link: a linker script discarding a unit's record must fail the link"
elif grep -q "its unit record is not in the image" "$out/stage.err" && [ ! -e "$sl/app-dropped" ]; then
  pass "separate link: a unit whose record the linker script discards fails the link (the link's map shows it was included)"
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
#     nor removed.
cp "$sl/app" "$sl/keep" && cp "$sl/app" "$sl/keep.orig"
"$cc" "$sl/ga.o" -Wl,--version -o "$sl/keep" > /dev/null 2>"$out/stage.err"
cmp -s "$sl/keep" "$sl/keep.orig" && pass "separate link: a linker query (-Wl,--version) leaves an existing checked output alone" \
  || fail "separate link: -Wl,--version removed or changed the existing output: $(head -3 "$out/stage.err")"
#     The sources the check recompiles are read by the link: no output of
#     it may replace one (`main.o -o main.c`, or a header).
cp "$sl/src/b.c" "$sl/b.c.keep"
if (cd "$sl/src" && "$cc" ../a.o ../b.o -o b.c 2>"$out/stage.err"); then fail "separate link: -o naming a recorded unit's source must be refused"
elif grep -q "would be overwritten" "$out/stage.err" && cmp -s "$sl/src/b.c" "$sl/b.c.keep"; then
  pass "separate link: an output naming a source the check recompiles is refused, the source kept"
else fail "separate link: -o SOURCE: $(head -3 "$out/stage.err")"; fi
(cd "$sl/src" && "$cc" ../a.o ../b.o -Wl,-Map=inc/h.h -o ../app-h 2>"$out/stage.err") \
  && fail "separate link: a map naming a header the check reads must be refused" \
  || { grep -q "would be overwritten" "$out/stage.err" && pass "separate link: an auxiliary output naming a header the check reads is refused" \
    || fail "separate link: -Map=HEADER: $(head -3 "$out/stage.err")"; }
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
#     The replay opens the recorded relative source in the compile's
#     directory, not a same-named file where the link runs (an m.c there
#     whose code differs would otherwise be the one replayed).
mkdir -p "$sl/rel7/src" "$sl/rel7/link"
printf 'int main(void) { return 7; }\n' > "$sl/rel7/src/m.c"; printf 'int main(void) { return 9; }\n' > "$sl/rel7/link/m.c"
if (cd "$sl/rel7/src" && "$cc" -c m.c -o ../link/m.o) && (cd "$sl/rel7/link" && "$cc" m.o -o app 2>"$out/stage.err") \
  && { "$sl/rel7/link/app"; [ $? -eq 7 ]; } && rm "$sl/rel7/link/m.c" && (cd "$sl/rel7/link" && "$cc" m.o -o app2 2>>"$out/stage.err"); then
  pass "separate link: the replay reads a relative source in the compile's directory, with or without a same-named file where the link runs"
else fail "separate link: relative source replay: $(head -3 "$out/stage.err")"; fi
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
fs = ["vcc-unit-3", "evil.c", sl + "/src/evil.c", sl + "/src", "evil_1", "0" * 16, "", "", "0", "", "", "2", "-o", sl + "/evil.dep"]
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
elif grep -q "the link included 0xb.o, a lean-cc unit" "$out/stage.err" && [ ! -e "$sl/app-0x" ]; then
  pass "separate link: the map's owner 0xb.o (a relative path starting with 0x) is read, and its discarded record fails the link"
else fail "separate link: 0x owner: $(head -3 "$out/stage.err")"; fi
#     The headers the replay reads are those of the frontend's own
#     preprocessing (its __has_feature): no output may replace one.
{ printf '#ifdef __has_feature\n#include "hf.h"\n#endif\n'; cat "$fx/b.c"; } > "$sl/src/bh.c"
echo '/* read under the frontend only */' > "$sl/src/hf.h"; cp "$sl/src/hf.h" "$sl/hf.h.keep"
(cd "$sl/src" && "$cc" -c bh.c -o ../bh.o) 2>"$out/stage.err" || fail "separate link: compile bh.c: $(head -3 "$out/stage.err")"
if (cd "$sl/src" && "$cc" ../a.o ../bh.o -o hf.h 2>"$out/stage.err"); then fail "separate link: -o naming a header the replay reads must be refused"
elif grep -q "would be overwritten" "$out/stage.err" && cmp -s "$sl/src/hf.h" "$sl/hf.h.keep"; then
  pass "separate link: a header the replay reads under the frontend's own macros is protected (__has_feature)"
else fail "separate link: -o HEADER under __has_feature: $(head -3 "$out/stage.err")"; fi
rm -f "$sl/libbh.a"; ar rcs "$sl/libbh.a" "$sl/bh.o"
if (cd "$sl/src" && "$cc" ../a.o -L.. -lbh -o hf.h 2>"$out/stage.err"); then fail "separate link: -o naming a header of an included archive member must be refused"
elif grep -q "would be overwritten" "$out/stage.err" && cmp -s "$sl/src/hf.h" "$sl/hf.h.keep"; then
  pass "separate link: a header of an archive member the link included is protected (checked after the link, before publishing)"
else fail "separate link: -o HEADER of a member: $(head -3 "$out/stage.err")"; fi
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
#     Auxiliary outputs are written after the checks: a -Map, or a
#     --time-report, naming a header the replay of an included archive
#     member reads is refused, and the header is left as it was.
for flags in "-Wl,-Map=hf.h" "--time-report=hf.h"; do
  if (cd "$sl/src" && "$cc" ../a.o -L.. -lbh $flags -o ../app-aux 2>"$out/stage.err"); then fail "separate link: $flags naming a member's header must be refused"
  elif grep -q "would be overwritten" "$out/stage.err" && cmp -s "$sl/src/hf.h" "$sl/hf.h.keep" && [ ! -e "$sl/app-aux" ]; then
    pass "separate link: $flags naming a header of an included member's replay is refused, the header unchanged"
  else fail "separate link: $flags over a member's header: $(cmp "$sl/src/hf.h" "$sl/hf.h.keep" 2>&1) $(head -3 "$out/stage.err")"; fi
  cp "$sl/hf.h.keep" "$sl/src/hf.h"
done
#     A dependency file is written by the compile, before the link says
#     which members' headers the replay reads: an existing one is refused
#     when the link may include such members.
if (cd "$sl/src" && "$cc" -Iinc a.c -L.. -lbh -MD -MF hf.h -o ../app-dep 2>"$out/stage.err"); then fail "separate link: an existing dependency file must be refused with archive members' records"
elif grep -q "'hf.h' exists already and this build writes it before its link" "$out/stage.err" && cmp -s "$sl/src/hf.h" "$sl/hf.h.keep"; then
  pass "separate link: an existing file the compile writes before the link is refused when archive members may need it, the file unchanged"
else fail "separate link: -MF over a member's header: $(head -3 "$out/stage.err")"; fi
cp "$sl/hf.h.keep" "$sl/src/hf.h"
#     The user's map, written after the checks, may not be the output.
if "$cc" "$sl/a.o" "$sl/b.o" -Wl,-Map="$sl/app-mm" -o "$sl/app-mm" 2>"$out/stage.err"; then fail "separate link: -Map naming the output must be refused"
elif grep -q "the build also writes" "$out/stage.err" && [ ! -e "$sl/app-mm" ]; then
  pass "separate link: a user's map naming the output is refused (it would be copied over the checked image)"
else fail "separate link: -Map=OUTPUT: $(head -3 "$out/stage.err")"; fi
#     The library directory of gcc's -B comes before the linker's -Wl,-L,
#     as ld searches them.
mkdir -p "$sl/bord/bdir" "$sl/bord/wl"
(cd "$sl/bord" && cp "$sl/lib7/foo.c" "$sl/lib7/m.c" . && "$cc" -c foo.c && ar rcs bdir/libfoo.a foo.o \
  && gcc -c "$sl/lib7/gfoo.c" -o gfoo.o && ar rcs wl/libfoo.a gfoo.o && "$cc" -c m.c) 2>"$out/stage.err"
(cd "$sl/bord" && "$cc" -fvcc-require-image-check -B"$sl/bord/bdir/" -Wl,-L"$sl/bord/wl" m.o -lfoo -o app 2>"$out/stage.err") && "$sl/bord/app"; rc=$?
[ "$rc" -eq 7 ] && pass "separate link: -lfoo is found in the -B directory before a -Wl,-L one, as ld finds it" \
  || fail "separate link: -B before -Wl,-L: exit $rc, $(head -3 "$out/stage.err")"
#     PR 61's fourth review. A shared library with records that a linker
#     script loads (its notes are not copied into the image) is refused,
#     as a named one is.
mkdir -p "$sl/dso"
printf 'int foo(void) { return 3; }\n' > "$sl/dso/foo.c"; printf 'int foo(void);\nint main(void) { return foo(); }\n' > "$sl/dso/m.c"
(cd "$sl/dso" && "$cc" -c foo.c && gcc -shared foo.o -o libfs.so && "$cc" -c m.c && printf 'INPUT(libfs.so)\n' > fs.ld) 2>"$out/stage.err" \
  || fail "separate link: the DSO fixture: $(head -3 "$out/stage.err")"
if (cd "$sl/dso" && "$cc" -fvcc-require-image-check m.o fs.ld -o app 2>"$out/stage.err"); then fail "separate link: a recorded DSO a linker script loads must be refused"
elif grep -q "libfs.so: a shared library with lean-cc's units (loaded by the link" "$out/stage.err" && [ ! -e "$sl/dso/app" ]; then
  pass "separate link: a shared library with records that a linker script loads is refused (the map's LOAD rows)"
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
#     A probe that fails keeps the reads found before it: a time report
#     naming one is not written (the link fails).
mkdir -p "$sl/gone2"; printf 'int gone2(void) { return 1; }\n' > "$sl/gone2/g.c"
(cd "$sl/gone2" && "$cc" -c g.c) && rm "$sl/gone2/g.c"
cp "$sl/src/inc/h.h" "$sl/h.h.keep"
if (cd "$sl/src" && "$cc" ../a.o ../gone2/g.o --time-report=inc/h.h -o ../app-tr 2>"$out/stage.err"); then fail "separate link: a link with a gone source must fail"
elif cmp -s "$sl/src/inc/h.h" "$sl/h.h.keep"; then
  pass "separate link: a failed probe writes no time report over a header an earlier probe found read"
else fail "separate link: time report after a failed probe: $(cmp "$sl/src/inc/h.h" "$sl/h.h.keep" 2>&1) $(head -3 "$out/stage.err")"; cp "$sl/h.h.keep" "$sl/src/inc/h.h"; fi
#     A planned write that is also a deferred one is refused before
#     anything runs, header or not.
if (cd "$sl/src" && "$cc" -Iinc a.c -L.. -lbh -MD -MF fresh.d --time-report=fresh.d -o ../app-dd 2>"$out/stage.err"); then fail "separate link: -MF and --time-report naming one file must be refused"
elif grep -q "is written by this build and also, after it" "$out/stage.err" && [ ! -e "$sl/src/fresh.d" ]; then
  pass "separate link: a dependency file that is also the time report is refused before anything runs"
else fail "separate link: -MF = --time-report: $(head -3 "$out/stage.err")"; fi
if (cd "$sl/src" && "$cc" -Iinc a.c -L.. -lbh -MD -MF hf.h --time-report=hf.h -o ../app-dd 2>"$out/stage.err"); then fail "separate link: -MF and --time-report naming a member's header must be refused"
elif cmp -s "$sl/src/hf.h" "$sl/hf.h.keep"; then
  pass "separate link: -MF and --time-report naming a member's header are refused, the header unchanged"
else fail "separate link: -MF = --time-report = header: $(head -3 "$out/stage.err")"; cp "$sl/hf.h.keep" "$sl/src/hf.h"; fi
#     GCC doubles the backslashes before an escaped space in its
#     dependency output: a header 'a\ b.h' is read back as itself.
mkdir -p "$sl/bsl"; printf '/* a backslash and a space */\n' > "$sl/bsl/a\\ b.h"; cp "$sl/bsl/a\\ b.h" "$sl/bsl.keep"
printf '#include "a\\ b.h"\nint main(void) { return 0; }\n' > "$sl/bsl/m.c"
(cd "$sl/bsl" && "$cc" -c m.c) 2>"$out/stage.err" || fail "separate link: the backslash fixture: $(head -3 "$out/stage.err")"
if (cd "$sl/bsl" && "$cc" m.o -o 'a\ b.h' 2>"$out/stage.err"); then fail "separate link: -o naming a header 'a\\ b.h' the replay reads must be refused"
elif grep -q "would be overwritten" "$out/stage.err" && cmp -s "$sl/bsl/a\\ b.h" "$sl/bsl.keep"; then
  pass "separate link: a header named with a backslash and a space is read back from the dependency output, and protected"
else fail "separate link: -o 'a\\ b.h': $(head -3 "$out/stage.err")"; fi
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
#     PR 61's fifth review. The files the pre-scan resolved (a library -l
#     finds, a thin archive's member) are inputs too: a map naming one is
#     refused, and the input is left as it was.
mkdir -p "$sl/res"
(cd "$sl/res" && cp "$sl/lib7/foo.o" "$sl/lib7/m.o" . && rm -f libf.a thin.a && ar rcs libf.a foo.o && ar rcsT thin.a foo.o \
  && cp libf.a libf.a.keep && cp foo.o foo.o.keep) 2>"$out/stage.err" || fail "separate link: the resolved-input fixture: $(head -3 "$out/stage.err")"
for c in "-L. -lf -Wl,-Map=libf.a:libf.a" "thin.a -Wl,-Map=foo.o:foo.o"; do
  args=${c%:*}; f=${c##*:}
  # shellcheck disable=SC2086
  if (cd "$sl/res" && "$cc" m.o $args -o app 2>"$out/stage.err"); then fail "separate link: $args must be refused (the map would replace $f)"
  elif grep -q "would be overwritten" "$out/stage.err" && cmp -s "$sl/res/$f" "$sl/res/$f.keep" && [ ! -e "$sl/res/app" ]; then
    pass "separate link: $args is refused, $f (an input the pre-scan resolved) unchanged"
  else fail "separate link: $args: $(cmp "$sl/res/$f" "$sl/res/$f.keep" 2>&1) $(head -3 "$out/stage.err")"; fi
  cp "$sl/res/$f.keep" "$sl/res/$f"; rm -f "$sl/res/app"
done
#     A link refused before it runs (-z lazy under -fvcc-require-image-check)
#     writes no time report over a file the pre-scan read (Codex round 6
#     on PR 61).
if (cd "$sl/res" && "$cc" -fvcc-require-image-check -Wl,-z,lazy m.o -L. -lf --time-report=libf.a -o app 2>"$out/stage.err"); then
  fail "separate link: -z lazy under -fvcc-require-image-check must be refused"
elif grep -q "fvcc-require-image-check" "$out/stage.err" && cmp -s "$sl/res/libf.a" "$sl/res/libf.a.keep"; then
  pass "separate link: a refused link writes no time report over a library the pre-scan read"
else fail "separate link: early refusal and --time-report=libf.a: $(cmp "$sl/res/libf.a" "$sl/res/libf.a.keep" 2>&1) $(head -3 "$out/stage.err")"; fi
cp "$sl/res/libf.a.keep" "$sl/res/libf.a"
#     A link the pre-scan itself refuses (here: records, and a --pop-state
#     without a --push-state) writes no time report over an input it read,
#     though it fails before returning its reads (Codex round 1 on PR #128).
cp "$sl/res/m.o" "$sl/res/m.o.keep"
if (cd "$sl/res" && "$cc" m.o -L. -lf -Wl,--pop-state --time-report=m.o -o app 2>"$out/stage.err"); then
  fail "separate link: a --pop-state without a --push-state, with records, must be refused"
elif grep -q "cannot be known before it runs" "$out/stage.err" && cmp -s "$sl/res/m.o" "$sl/res/m.o.keep"; then
  pass "separate link: a link the pre-scan refuses writes no time report over an input"
else fail "separate link: pre-scan refusal and --time-report=m.o: $(cmp "$sl/res/m.o" "$sl/res/m.o.keep" 2>&1) $(head -3 "$out/stage.err")"; fi
cp "$sl/res/m.o.keep" "$sl/res/m.o"; rm -f "$sl/res/app"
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
#     A link that fails before the members' probes writes no time report
#     over a member's header (the reads are not all known yet).
#     The script is a library -l finds, which the early guard against
#     scripts' reads (issue #19) does not scan, so the recorded-DSO check
#     refuses it; named as an input, the early guard does (below).
printf 'INPUT(%s)\n' "$sl/dso/libfs.so" > "$sl/dso/fs-abs.ld"; cp "$sl/dso/fs-abs.ld" "$sl/dso/libfsabs.so"
if (cd "$sl/src" && "$cc" ../a.o -L.. -lbh -L"$sl/dso" -lfsabs --time-report=hf.h -o ../app-trd 2>"$out/stage.err"); then fail "separate link: a recorded DSO from a linker script must be refused"
elif grep -q "a shared library with lean-cc's units (loaded by the link" "$out/stage.err" && cmp -s "$sl/src/hf.h" "$sl/hf.h.keep"; then
  pass "separate link: a link refused before the members' probes writes no time report over a member's header"
else fail "separate link: time report before the members' probes: $(cmp "$sl/src/hf.h" "$sl/hf.h.keep" 2>&1) $(head -3 "$out/stage.err")"; cp "$sl/hf.h.keep" "$sl/src/hf.h"; fi
if (cd "$sl/src" && "$cc" ../a.o -L.. -lbh "$sl/dso/fs-abs.ld" --time-report=hf.h -o ../app-trd 2>"$out/stage.err"); then fail "separate link: a linker script with INPUT on a rebuild must be refused"
elif grep -q "ld reads the linker script '[^']*fs-abs.ld', whose reads lean-cc does not follow" "$out/stage.err" && cmp -s "$sl/src/hf.h" "$sl/hf.h.keep"; then
  pass "separate link: a linker script input with INPUT, replacing a member's header: refused early, the header intact"
else fail "separate link: a linker script with INPUT on a rebuild: $(cmp "$sl/src/hf.h" "$sl/hf.h.keep" 2>&1) $(head -3 "$out/stage.err")"; cp "$sl/hf.h.keep" "$sl/src/hf.h"; fi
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
#     The skipped script is read by the search too, so a time report that
#     names it is refused as over any input, and the script is left as it
#     was (Codex round 2 on PR #128).
cp "$sl/res/sa/libf.so" "$sl/res/sa/libf.so.keep"
if (cd "$sl/res" && "$cc" -fvcc-require-image-check m.o -Lsa -Lsb -lf --time-report=sa/libf.so -o app-script2 2>"$out/stage.err"); then
  fail "separate link: a time report over a -l script the search skipped must be refused"
elif grep -q "would be overwritten" "$out/stage.err" && cmp -s "$sl/res/sa/libf.so" "$sl/res/sa/libf.so.keep"; then
  pass "separate link: a time report naming a -l script the search skipped is refused, the script unchanged"
else fail "separate link: --time-report over a skipped -l script: $(cmp "$sl/res/sa/libf.so" "$sl/res/sa/libf.so.keep" 2>&1) $(head -3 "$out/stage.err")"; fi
#     A plain -c asks gcc for its plan once per host step (one assembly),
#     as before the alias checks grew, besides one code-model probe: the
#     compile default (Driver.hostPieLevel, gcc -E -dM) for a compile, and
#     none for a link (its kind is gcc's own default, #187's sixth review).
mkdir -p "$sl/cnt"; printf '#!/bin/sh\ncase " $* " in *" -### "*|*" -E -Xpreprocessor -dM -x c /dev/null ") echo "$*" >> "%s" ;; esac\nexec %s "$@"\n' "$sl/cnt/log" "$(command -v gcc)" > "$sl/cnt/gcc"
plans() { grep -Evc -- '-x c /dev/null( -o /dev/null)?$' "$sl/cnt/log" 2>/dev/null; } # plan queries but the probes
probes() { grep -Ec -- '-x c /dev/null( -o /dev/null)?$' "$sl/cnt/log" 2>/dev/null; }
chmod +x "$sl/cnt/gcc"; rm -f "$sl/cnt/log"
#     Each must also succeed and write what it was asked to (Codex round 6
#     on PR 61), so that a count of one is not a build that stopped early.
rm -f "$sl/cnt/foo.o" "$sl/cnt/u.map" "$sl/cnt/t.json" "$sl/cnt/app"
PATH="$sl/cnt:$PATH" "$cc" -c "$sl/lib7/foo.c" -o "$sl/cnt/foo.o" 2>"$out/stage.err"; rc=$?; n=$(plans); probes=$(probes)
[ "$rc" -eq 0 ] && [ -s "$sl/cnt/foo.o" ] && [ "$n" -eq 1 ] && [ "$probes" -eq 4 ] && pass "separate link: a plain -c asks gcc -### for its plan once (and its code model four times: the baseline, the reference run, the preprocessing step's options, the alias scan's)" \
  || fail "separate link: a plain -c: exit $rc, gcc -### asked $n times (probe $probes): $(head -3 "$out/stage.err")"
rm -f "$sl/cnt/log"
PATH="$sl/cnt:$PATH" "$cc" "$sl/a.o" "$sl/b.o" -Wl,-Map="$sl/cnt/u.map" --time-report="$sl/cnt/t.json" -o "$sl/cnt/app" 2>"$out/stage.err"; rc=$?; n=$(plans); probes=$(probes)
[ "$rc" -eq 0 ] && [ -x "$sl/cnt/app" ] && has "^LOAD " < "$sl/cnt/u.map" && [ -s "$sl/cnt/t.json" ] && [ "$n" -eq 1 ] && [ "$probes" -eq 0 ] \
  && pass "separate link: a checked link with a map and a time report asks gcc -### for its plan once (and no code-model probe)" \
  || fail "separate link: a checked link with a map and a time report: exit $rc, gcc -### asked $n times (probe $probes): $(head -3 "$out/stage.err")"
#     A recorded unit's replay makes its private directory in the stable
#     root, as every scratch directory (PR #43's fourth review): with
#     TMPDIR a directory other users can write (not sticky), nothing of
#     lean-cc's is made in it; a gcc shim lists it while the replay runs.
mkdir -p "$sl/opentmp" "$sl/lsgcc"; chmod 0777 "$sl/opentmp"
printf '#!/bin/sh\n{ echo ran; ls -A "%s"; } >> "%s"\nexec %s "$@"\n' "$sl/opentmp" "$sl/lsgcc/log" "$(command -v gcc)" > "$sl/lsgcc/gcc"
chmod +x "$sl/lsgcc/gcc"; rm -f "$sl/lsgcc/log"
TMPDIR="$sl/opentmp" PATH="$sl/lsgcc:$PATH" "$cc" -fvcc-require-image-check "$sl/a.o" "$sl/b.o" -o "$sl/app-opentmp" 2>"$out/stage.err" \
  && "$sl/app-opentmp" > /dev/null; rc=$?
if [ "$rc" == "$exp_rc" ] && [ -s "$sl/lsgcc/log" ] && ! has lean-cc < "$sl/lsgcc/log"; then
  pass "separate link: the replay's scratch directory is in the stable root, not an unstable TMPDIR"
else fail "separate link: replay scratch with an unstable TMPDIR: exit $rc, $(head -3 "$sl/lsgcc/log" 2>&1) $(head -3 "$out/stage.err")"; fi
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
#     The published output is a write too: -o naming a header a compiled
#     source includes (a transitive input) is refused, the header kept.
printf '#define V 3\n' > "$r5/defs.h"; printf '#include "defs.h"\nint main(void) { return V; }\n' > "$r5/u.c"
if (cd "$r5" && "$cc" -fvcc-require-image-check u.c -o defs.h 2>"$r5/err"); then fail "delivery: -o defs.h overwrote an included header"
elif grep -q "would be overwritten" "$r5/err" && grep -q "define V 3" "$r5/defs.h"; then pass "delivery: -o naming an included header is refused, the header kept"
else fail "delivery: -o defs.h: $(head -3 "$r5/err")"; fi
#     An auxiliary linker output at the final destination is refused
#     before the link, leaving the existing output as it was.
echo old > "$r5/keep"
if "$cc" -Wl,-Map,"$r5/keep" "$fx/a.c" "$fx/b.c" -o "$r5/keep" 2>"$r5/err"; then fail "delivery: a map at the output path must be refused"
elif grep -q "aliasing the output" "$r5/err" && [ "$(cat "$r5/keep")" == old ]; then pass "delivery: a linker map aliasing the output is refused, the output kept"
else fail "delivery: map at the output: $(head -3 "$r5/err")"; fi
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
#     The freestanding startup calls main with no arguments.
printf 'int main(int argc, int **argv) { return argc; }\n' > "$r5/argm.c"
"$cc" -nostdlib "$r5/argm.c" -o "$r5/argm" 2>"$r5/err" && fail "freestanding: main(int, int **) must be refused" \
  || { grep -q "only 'int main(void)' is supported" "$r5/err" && [ ! -e "$r5/argm" ] && pass "freestanding: a main with parameters is refused" \
       || fail "freestanding: main(int, int **): $(head -3 "$r5/err")"; }
# --- Issue #82 (Codex round 1 on PR #81).
r82="$out/r82"; rm -rf "$r82"; mkdir -p "$r82/wrap" "$r82/a" "$r82/b" "$r82/gw"
#     A checked link to a symbolic link to /dev/null in a directory its
#     group can write (not sticky) is discarded, not refused: only a
#     published output needs a stable directory. A new name there is
#     still refused.
chmod 0775 "$r82/gw"; ln -s /dev/null "$r82/gw/app"
if "$cc" "$fx/a.c" "$fx/b.c" -o "$r82/gw/app" 2>"$r82/err" && [ -c /dev/null ] && [ -L "$r82/gw/app" ]; then
  if "$cc" "$fx/a.c" "$fx/b.c" -o "$r82/gw/new" 2>"$r82/err"; then fail "delivery: a checked link published into a group-writable directory must be refused"
  elif grep -q "published only into a directory no other user can change" "$r82/err" && [ ! -e "$r82/gw/new" ]; then
    pass "delivery: a link to /dev/null in a group-writable directory is discarded; a new name there refused"
  else fail "delivery: a new name in a group-writable directory: $(head -3 "$r82/err")"; fi
else fail "delivery: a link to /dev/null in a group-writable directory: $(head -3 "$r82/err")"; fi
#     The time report's guard end to end, through a failed build: the
#     report is named through rep, a link to another directory when the
#     build starts; a linker wrapper points it at the output's directory,
#     and the check then fails. The report, which now names the output as
#     the build resolved it, is not written, and the existing output is
#     unchanged byte for byte.
printf 'old image\n' > "$r82/a/app"; cp "$r82/a/app" "$r82/app.keep"; ln -s "$r82/b" "$r82/rep"
printf '#!/bin/sh\nrm -f "%s"; ln -s "%s" "%s"\nexec %s "$@"\n' "$r82/rep" "$r82/a" "$r82/rep" "$(command -v ld)" > "$r82/wrap/ld"; chmod +x "$r82/wrap/ld"
if [ "$(gcc -print-prog-name=ld)" != ld ]; then echo "SKIP delivery: the time report's guard end to end (gcc names its linker by path)"
elif VCC_OBJDUMP=/nonexistent/objdump PATH="$r82/wrap:$PATH" "$cc" "$fx/a.c" "$fx/b.c" --time-report="$r82/rep/app" -o "$r82/a/app" 2>"$r82/err"; then
  fail "delivery: a link whose check cannot run must fail"
elif cmp -s "$r82/a/app" "$r82/app.keep" && [ ! -e "$r82/b/app" ] && grep -q "the time report is not written: it names the output" "$r82/err"; then
  pass "delivery: a time report that comes to name the output is not written after a failed build; the output unchanged"
else fail "delivery: the time report's guard: $(cmp "$r82/a/app" "$r82/app.keep" 2>&1) $(head -3 "$r82/err")"; fi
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
#     Every write of a staged build is compared with the output before
#     anything runs: a dependency file or the time report at the output is
#     refused, and the existing output is kept byte for byte.
for flags in "-MD -MF $r6/keep" "--time-report=$r6/keep"; do
  echo old > "$r6/keep"
  # shellcheck disable=SC2086
  if VCC_OBJDUMP=/nonexistent/objdump "$cc" $flags "$fx/a.c" "$fx/b.c" -o "$r6/keep" 2>"$r6/err"; then fail "delivery: '$flags' at the output must be refused"
  elif grep -q "aliasing the output" "$r6/err" && [ "$(cat "$r6/keep")" == old ]; then pass "delivery: '${flags%% *}' aliasing the output is refused, the output kept"
  else fail "delivery: '$flags' at the output: $(head -3 "$r6/err"); output now $(head -c 40 "$r6/keep")"; fi
done
#     PR 21's seventh review: an auxiliary output through a dangling
#     symbolic link to the output (not yet created) is refused, and
#     nothing is written at the output, even when the check fails.
r7="$out/r7"; mkdir -p "$r7"
for flags in "--time-report=$r7/timing" "-MD -MF $r7/timing"; do
  rm -f "$r7/app" "$r7/timing"; ln -s app "$r7/timing"
  # shellcheck disable=SC2086
  if VCC_OBJDUMP=/nonexistent/objdump "$cc" $flags "$fx/a.c" "$fx/b.c" -o "$r7/app" 2>"$r7/err"; then fail "delivery: '$flags' through a dangling link to the output must be refused"
  elif grep -q "aliasing the output" "$r7/err" && [ ! -e "$r7/app" ]; then pass "delivery: '${flags%%=*}' through a dangling symlink to the output is refused, nothing written there"
  else fail "delivery: '$flags' through a dangling link: $(head -3 "$r7/err"); output $(ls -l "$r7/app" 2>&1)"; fi
done
#     PR 21's eighth review: the same with an output name ending in a
#     space (the link's target keeps its trailing whitespace).
rm -f "$r7/app " "$r7/timing"; ln -s "app " "$r7/timing"
if VCC_OBJDUMP=/nonexistent/objdump "$cc" --time-report="$r7/timing" "$fx/a.c" "$fx/b.c" -o "$r7/app " 2>"$r7/err"; then fail "delivery: a time report through a dangling link to 'app ' must be refused"
elif grep -q "aliasing the output" "$r7/err" && [ ! -e "$r7/app " ]; then pass "delivery: a time report through a dangling link to an output ending in a space is refused, nothing written there"
else fail "delivery: dangling link to 'app ': $(head -3 "$r7/err"); output $(ls -l "$r7/app " 2>&1)"; fi
rm -f "$r7/app " "$r7/timing"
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
  mkdir -p "$r11/root"; r11root=$(realpath "$r11/root")
  TMPDIR="$r11/root" PATH="$r11/wrap:$PATH" "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -o "$r11/app" 2>"$r11/err"
  if [ -x "$r11/app" ] && grep -q "^[0-7]\?700 $r11root/\.lean-cc-" "$r11/modes" && ! ls -a "$r11" | has "lean-cc" \
      && [ -z "$(ls -A "$r11/root" | grep lean-cc)" ]; then
    pass "delivery: the image is staged in a private (0700) directory of the staging root, removed once published"
  else fail "delivery: private staging: $(cat "$r11/modes" 2>&1) $(head -3 "$r11/err")"; fi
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
  || { grep -q "foreign function putchar is declared with 2 arguments (--foreign), but our units' prototype has 1" "$r11/err" \
       && pass "--check-image: an explicit arity disagreeing with the prototype is still refused" \
       || fail "--check-image --foreign=putchar:2: $(head -3 "$r11/err")"; }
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
# PR #43's third and fourth reviews: the image is staged and checked in a
# private directory of a stable root, and published only into an output
# directory no other user can change: one writable by others (0777) or by
# its group (0775) is refused before anything is staged, and nothing is
# written there; a sticky one (as /tmp) is fine; an unstable TMPDIR is
# passed over for /tmp; the staging's checks are numeric (a German
# locale links).
r12="$r11/stable"; rm -rf "$r12"; mkdir -p "$r12/w" "$r12/s" "$r12/g"; chmod 0777 "$r12/w"; chmod 1777 "$r12/s"; chmod 0775 "$r12/g"
for x in w g; do
  "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -o "$r12/$x/app" 2>"$r11/err" \
    && fail "delivery: an output directory of mode $(stat -c %a "$r12/$x"): linked" \
    || { grep -q "a checked link is published only into a directory no other user can change" "$r11/err" && [ -z "$(ls -A "$r12/$x")" ] \
         && pass "delivery: an output directory of mode $(stat -c %a "$r12/$x") is refused, nothing written there" \
         || fail "delivery: an output directory of mode $(stat -c %a "$r12/$x"): $(head -3 "$r11/err"); $(ls -A "$r12/$x")"; }
done
"$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -o "$r12/s/app" 2>"$r11/err" && [ "$(ls -A "$r12/s")" = app ] \
  && check_run "delivery: a sticky output directory (as /tmp) gets the checked image, nothing else left there" "$r12/s/app" \
  || fail "delivery: a sticky output directory: $(head -3 "$r11/err"); $(ls -A "$r12/s")"
TMPDIR="$r12/w" "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -o "$r12/tw" 2>"$r11/err" && [ -z "$(ls -A "$r12/w")" ] \
  && check_run "delivery: an unstable TMPDIR is passed over for /tmp, nothing staged in it" "$r12/tw" \
  || fail "delivery: an unstable TMPDIR: $(head -3 "$r11/err"); $(ls -A "$r12/w")"
# PR #43's fifth review: the checked bytes are copied into a private
# directory made in the output's directory and renamed from there, so the
# output has the group and mode a link by gcc there gives it: under umask
# 027, in a set-group-ID directory of another of the user's groups (else
# the user's own group, which is noted).
g2=$(id -G | tr ' ' '\n' | grep -v -x "$(id -g)" | head -1)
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
    "${fcc[@]}" "$root/tests/intake/accept-env/$n.c" -o "$o/env.o" || { fail "accept $n: compile its foreign component"; continue; }
    env=("$o/env.o")
  fi
  gcc -O0 -c "$f" -o "$o/gcc.o" || { fail "accept $n: gcc -c"; continue; }
  nm "$o/gcc.o" "${env[@]}" > "$o/nm.txt"; grep -q " T main$" "$o/nm.txt" || { fail "accept $n: no main in the unit or its foreign component"; continue; }
  gcc "$o/gcc.o" "${env[@]}" -o "$o/gcc-run" || { fail "accept $n: gcc link"; continue; }
  "$o/gcc-run" > "$o/exp.stdout"; echo $? > "$o/exp.exit"
  exp_out="$o/exp.stdout"; exp_rc=$(cat "$o/exp.exit")
  [ "$n" = trap ] && trap_run "accept trap: gcc's program terminates abnormally after printing 0123456789:T" "$o/gcc-run" abnormal
  "$cc" -c "$f" -o "$o/lean.o" && gcc "$o/lean.o" "${env[@]}" -o "$o/lean-run" \
    && run_as_gcc "accept $n: compiled by lean-cc (-c), linked by gcc with the C library, runs as gcc's" "$o/lean-run" \
    || fail "accept $n: lean-cc -c and gcc link"
  "$cc" -fvcc-require-image-check "$f" "${env[@]}" -o "$o/dyn" 2>"$o/dyn.err" \
    && run_as_gcc "accept $n: lean-cc link with the C library, the image checked, runs as gcc's" "$o/dyn" \
    || fail "accept $n: link with the C library: $(head -3 "$o/dyn.err")"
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
exp_out="$fx/expected.stdout"; exp_rc=$(cat "$fx/expected.exit")
fi # intake

if area driver; then
# The driver's link-mode tests take the two-unit fixture's gcc objects,
# which the fixtures area builds; build them when it did not run.
mkdir -p "$out/two-unit"
for u in a b; do
  [ -e "$out/two-unit/gcc-$u.o" ] || gcc -O0 -c "$fx/$u.c" -o "$out/two-unit/gcc-$u.o" || fail "driver: gcc -c two-unit/$u.c"
done
# --- Reproducibility: identical inputs give identical bytes.
"$cc" -S "$fx/a.c" -o "$out/r1.s"; (cd "$out" && "$cc" -S "$fx/a.c" -o r2.s)
cmp -s "$out/r1.s" "$out/r2.s" && pass "reproducible assembly output" || fail "reproducible assembly output"

# --- Per-pass compile-time report.
rm -f "$out/time.jsonl"
"$cc" -S "$fx/b.c" -o "$out/t.s" --time-report="$out/time.jsonl"
python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); assert r["passes"] and r["peak_rss_kb"]>0' \
  "$out/time.jsonl" && pass "time report is valid JSON with passes and peak memory" || fail "time report"
rm -f "$out/time.jsonl"
"$cc" "$fx/a.c" "$fx/b.c" -o "$out/tl" --time-report="$out/time.jsonl" 2>/dev/null
python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); n=[p["pass"] for p in r["passes"]]; assert "host:assemble" in n and "host:link" in n and any(x.startswith("compileUnit:") for x in n), n' \
  "$out/time.jsonl" && pass "time report covers delegated stages" || fail "time report: delegated stages"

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
"$cc" -MM -I"$out" "$out/p.c" | tr -d '\\\n' | has -E "^p\.o: *[^ ]*p\.c +[^ ]*h\.h *$" && pass "driver: -MM emits a make rule" || fail "driver: -MM"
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
#     host tools (tests/driver/tooltables.sh), and the configure-time compiler detection of
#     Autoconf, CMake and Meson (tests/driver/probes.sh).
for t in flags tooltables probes; do
  "$root/tests/driver/$t.sh" "$cc" "$out/driver-$t" > "$out/driver-$t.log" 2>&1; trc=$?
  grep -E '^(PASS|FAIL|SKIP) ' "$out/driver-$t.log" | sed "s/^\(PASS\|FAIL\|SKIP\) /\1 driver-$t: /"
  passes=$((passes + $(grep -c '^PASS ' "$out/driver-$t.log")))
  fails=$((fails + $(grep -c '^FAIL ' "$out/driver-$t.log")))
  if [ "$trc" -ne 0 ] && ! grep -q '^FAIL ' "$out/driver-$t.log"; then
    fail "tests/driver/$t.sh exited $trc: $(tail -3 "$out/driver-$t.log")"; fi
done
fi # driver

if area build-systems; then
# --- Real builds with CC=lean-cc (milestone 5; tests/build-systems/run.sh):
#     the Autoconf, CMake and Meson toy projects, configured, built and
#     tested, and the pinned real projects when their cache is present
#     (BUILD_SYSTEMS_REQUIRE, set by CI and the nightly job, makes a part
#     that cannot run a failure). The harness pins CMake's generator, so
#     it runs here with CMAKE_GENERATOR=Ninja, which must not change it
#     (PR 50's first review). Then its self-tests (selftest.sh).
for t in run selftest; do
  CMAKE_GENERATOR=Ninja "$root/tests/build-systems/$t.sh" "$cc" "$out/build-systems-$t" > "$out/build-systems-$t.log" 2>&1; trc=$?
  grep -E '^(PASS|FAIL|SKIP|#) ' "$out/build-systems-$t.log" | sed -E "s/^(PASS|FAIL|SKIP|#) /\1 build-systems-$t: /"
  passes=$((passes + $(grep -c '^PASS ' "$out/build-systems-$t.log")))
  fails=$((fails + $(grep -c '^FAIL ' "$out/build-systems-$t.log")))
  if [ "$trc" -ne 0 ] && ! grep -q '^FAIL ' "$out/build-systems-$t.log"; then
    fail "tests/build-systems/$t.sh exited $trc: $(tail -3 "$out/build-systems-$t.log")"; fi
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
[ "$got" = "38 39 40 41 " ] && pass "#84: a wrapper, a command named by an expansion, sh -c and env with options are reported as unsupported" \
  || fail "#84: the lint reports unsupported at lines '$got', not '38 39 40 41 '"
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
fi # scripts

if area intake; then
# --- C input: lean-c-frontend and the first-slice check (tests/intake).
# Every file in accept/ (and every fixture source) is in the slice; every
# file in reject/ is not, for the reason its `expect:` line names. An
# `expect: ID (frontend)` line means lean-c-frontend itself rejects it,
# before the slice check.
for f in "$root"/tests/intake/accept/*.c "$root"/tests/fixtures/*/[ab].c; do
  n=${f#"$root"/tests/}
  if "$cc" -fsyntax-only "$f" 2>"$out/s1.err" && [ ! -s "$out/s1.err" ]; then pass "intake: accepts $n"
  else fail "intake: accepts $n: $(head -3 "$out/s1.err")"; fi
done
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
  r += atoi(a) + (int)strtol(a, 0, 10) + (getenv(a) != 0);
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
  why="outside the slice"; grep -q "expect: $id (frontend)" "$f" && why="rejected by lean-c-frontend"
  if "$cc" -fsyntax-only "$f" 2>"$out/s1.err"; then fail "intake: rejects $n (it was accepted)"
  elif grep -F -- "[$id]" "$out/s1.err" | has -F -- "$f:" \
       && grep -q "lean-cc: .*: $why" "$out/s1.err"; then pass "intake: rejects $n ($id)"
  else fail "intake: rejects $n: expected [$id] at a position in the file, got: $(head -3 "$out/s1.err")"; fi
done
# The frontend's profile (Driver.Frontend.frontendProfile, frontendMacros)
# has no Annex F, VLAs, atomics, complex types or threads, and says so (C17
# 6.10.8.3): a program selects its fallbacks; the host preprocessing pass
# that writes the dependency file and the .i sees the same macros
# (profileCppArgs), so the dependency file names the header that is
# compiled. A missing or wrong macro is a preprocessing error in either
# pass. A user's -D or -U of one of them is refused (profileMacroNames).
mkdir -p "$out/prof"
printf 'int iec = 1;\n' > "$out/prof/iec.h"; printf 'int noiec = 0;\n' > "$out/prof/noiec.h"
{ printf '#ifdef __STDC_IEC_559__\n#include "iec.h"\n#else\n#include "noiec.h"\n#endif\n'
  printf '#if __GCC_IEC_559 != 0 || __GCC_IEC_559_COMPLEX != 0\n#error __GCC_IEC_559\n#endif\n'
  for x in __STDC_NO_VLA__ __STDC_NO_ATOMICS__ __STDC_NO_COMPLEX__ __STDC_NO_THREADS__; do
    printf '#ifndef %s\n#error missing %s\n#endif\n' "$x" "$x"; done
  printf 'int main(void) { return noiec; }\n'; } > "$out/prof/m.c"
if (cd "$out/prof" && "$cc" -MMD -save-temps -c m.c -o m.o 2>"$out/s1.err") \
   && grep -q "noiec.h" "$out/prof/m.d" && ! grep -q "[^o]iec.h" "$out/prof/m.d" && grep -q "noiec" "$out/prof/m.i"; then
  pass "intake: the profile's feature macros select the fallbacks, and the dependency file and .i follow them"
else fail "intake: profile macros: $(head -3 "$out/s1.err") $(cat "$out/prof/m.d" 2>/dev/null)"; fi
for d in -D__GCC_IEC_559=2 -U__GCC_IEC_559 -U__STDC_NO_THREADS__ "-D __STDC_NO_VLA__=0"; do
  # shellcheck disable=SC2086
  if "$cc" -fsyntax-only $d "$out/prof/m.c" 2>"$out/s1.err"; then fail "intake: $d must be refused"
  else grep -q "says what the verified subset leaves out" "$out/s1.err" \
    && pass "intake: $d (a profile macro) is refused" || fail "intake: $d: $(head -3 "$out/s1.err")"; fi
done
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
# _Pragma of a u8, u or U string literal: the host GCC may leave
# `#pragma 8"pack(1)` (C17 6.10.9p1 drops the prefix), which the frontend
# would ignore, so it is refused; the unprefixed form reaches the frontend.
printf '_Pragma(u8"pack(1)")\nstruct s { char c; int i; };\nint main(void) { return sizeof(struct s); }\n' > "$out/pragu8.c"
printf '_Pragma(u8"GCC diagnostic push")\nint main(void) { return 0; }\n' > "$out/pragu8b.c"
{ gcc -E "$out/pragu8b.c" 2>/dev/null | grep -x '#pragma GCC diagnostic push' > /dev/null; } && gccprag=ok || gccprag=old
if [ "$gccprag" = old ]; then
  if "$cc" -c "$out/pragu8.c" -o "$out/pragu8.o" 2>"$out/s1.err"; then fail "intake: _Pragma(u8\"pack(1)\") must be refused"
  else grep -q "it may be a _Pragma of a u, U or u8 string literal that the host preprocessor did not destringize" "$out/s1.err" && [ ! -e "$out/pragu8.o" ] \
    && pass "intake: _Pragma(u8\"...\") the host preprocessor mangles is refused" || fail "intake: pragu8.c: $(head -2 "$out/s1.err")"; fi
else
  "$cc" -c "$out/pragu8.c" -o "$out/pragu8.o" 2>"$out/s1.err" && fail "intake: _Pragma(u8\"pack(1)\") must be refused (as pack)" \
    || { grep -q "unsupported.pragma-pack" "$out/s1.err" && pass "intake: _Pragma(u8\"pack(1)\") reaches the frontend as #pragma pack" || fail "intake: pragu8.c: $(head -2 "$out/s1.err")"; }
fi
# A pragma not starting with a string literal is not the mangled form: it
# reaches the frontend, which ignores it; one starting with a string
# literal is refused, as the mangled form cannot be told from it (Codex
# round 5 on PR #213), also with a comment pairing the quotes.
printf '#pragma 123\nint main(void) { return 0; }\n' > "$out/prag123.c"
"$cc" -c "$out/prag123.c" -o "$out/prag123.o" 2>"$out/s1.err" && [ -e "$out/prag123.o" ] \
  && pass "intake: #pragma 123 is not refused" || fail "intake: prag123.c: $(head -2 "$out/s1.err")"
printf '_Pragma(u8"pack(1) /* \\" */")\nstruct s { char c; int i; };\nint main(void) { return sizeof(struct s); }\n' > "$out/pragcm.c"
printf '#pragma "note" %s\nint main(void) { return 0; }\n' "'\"'" > "$out/pragstr.c"
# pragcm.c is the mangled form only on a host that mangles (Codex round 8
# on PR #213); a conforming one gives #pragma pack, refused as such.
for f in pragcm pragstr; do
  want="which starts with a string literal"
  [ "$f" = pragcm ] && [ "$gccprag" = ok ] && want="unsupported.pragma-pack"
  if "$cc" -c "$out/$f.c" -o "$out/$f.o" 2>"$out/s1.err"; then fail "intake: $f.c must be refused"
  else grep -q "$want" "$out/s1.err" && pass "intake: $f.c refused ($want)" || fail "intake: $f.c: $(head -2 "$out/s1.err")"; fi
done
# #elifdef, #elifndef and __has_embed in a file the unit reads are refused:
# GCC 11 skips the first two outside C23, and the frontend command removes
# #embed's result macros (Codex round 8 on PR #213).
printf '#define ENABLE 1\n#if 0\nint main(void) { return 1; }\n#elifdef ENABLE\nint main(void) { return 17; }\n#else\nint main(void) { return 19; }\n#endif\n' > "$out/elifd.c"
printf 'int main(void) { return 0; }\n' > "$out/elifh.c"; printf '#if 0\n#elifndef X\n#endif\n' > "$out/elifh.h"
printf '#include "elifh.h"\nint main(void) { return 0; }\n' > "$out/elifi.c"
printf '#ifdef __has_embed\n#endif\nint main(void) { return 0; }\n' > "$out/hasemb.c"
# Also however the # is spelled, and the embed result macros by name
# (Codex round 9 on PR #213).
printf '#define ENABLE 1\n#if 0\nint main(void) { return 1; }\n#/**/elifdef ENABLE\nint main(void) { return 17; }\n#else\nint main(void) { return 19; }\n#endif\n' > "$out/elifc.c"
printf '#ifdef __STDC_EMBED_FOUND__\n#endif\nint main(void) { return 0; }\n' > "$out/embm.c"
# And split by GCC's splices: blanks before the line end, a bare CR, ??/
# (Codex rounds 10 and 11 on PR #213).
printf '#define ENABLE 1\n#if 0\nint main(void) { return 1; }\n#elif\\ \ndef ENABLE\nint main(void) { return 17; }\n#else\nint main(void) { return 19; }\n#endif\n' > "$out/elifs.c"
printf '#define ENABLE 1\n#if 0\nint main(void) { return 1; }\n#elif\\\rdef ENABLE\nint main(void) { return 17; }\n#else\nint main(void) { return 19; }\n#endif\n' > "$out/elifr.c"
printf '#define ENABLE 1\n#if 0\nint main(void) { return 1; }\n#elif??/\ndef ENABLE\nint main(void) { return 17; }\n#else\nint main(void) { return 19; }\n#endif\n' > "$out/eliftg.c"
for f in elifd:elifdef elifi:elifndef hasemb:__has_embed elifc:elifdef embm:__STDC_EMBED_FOUND__ elifs:elifdef elifr:elifdef; do
  if "$cc" -c "$out/${f%%:*}.c" -o "$out/${f%%:*}.o" 2>"$out/s1.err"; then fail "intake: ${f%%:*}.c (${f#*:}) must be refused"
  else grep -q "uses #\?${f#*:}, which the host preprocessor does not take" "$out/s1.err" && [ ! -e "$out/${f%%:*}.o" ] \
    && pass "intake: ${f%%:*}.c (${f#*:} in a file it reads) refused" || fail "intake: ${f%%:*}.c: $(head -2 "$out/s1.err")"; fi
done
# ??/ is a backslash where trigraphs are on (-std=c17; Codex round 10).
if "$cc" -std=c17 -c "$out/eliftg.c" -o "$out/eliftg.o" 2>"$out/s1.err"; then fail "intake: eliftg.c (-std=c17, #elif??/ splice) must be refused"
else grep -q "uses #elifdef, which the host preprocessor does not take" "$out/s1.err" && [ ! -e "$out/eliftg.o" ] \
  && pass "intake: eliftg.c (a ??/ splice, -std=c17) refused" || fail "intake: eliftg.c: $(head -2 "$out/s1.err")"; fi
# A header in a directory whose name has a newline is read by its
# decoded marker name (Codex round 11 on PR #213).
nld="$out/nl
dir"; mkdir -p "$nld"; printf '#if 0\n#elifndef X\n#endif\n' > "$nld/nlh.h"
printf '#include "nlh.h"\nint main(void) { return 0; }\n' > "$out/nlinc.c"
if "$cc" -I"$nld" -c "$out/nlinc.c" -o "$out/nlinc.o" 2>"$out/s1.err"; then fail "intake: nlinc.c (#elifndef in a header under a newline directory) must be refused"
else grep -q "uses #elifndef" "$out/s1.err" && pass "intake: a header under a directory with a newline in its name is scanned" \
  || fail "intake: nlinc.c: $(head -2 "$out/s1.err")"; fi
# A header the unit read that is gone when lean-cc scans it is refused
# (a gcc that removes it once it has run), also when a comment in the
# source spells a marker naming it (Codex rounds 12 and 13 on PR #213).
vd="$out/vanish"; mkdir -p "$vd"; printf '#if 0\n#elifndef X\n#endif\n' > "$vd/h.h"
printf '#include "h.h"\nint x;\n' > "$vd/x.c"
printf '#!/bin/sh\n%s "$@"\nrc=$?\nfor a in "$@"; do [ "$a" != x.c ] || mv h.h h.old; done\nexit $rc\n' "$(command -v gcc)" > "$vd/gcc"; chmod +x "$vd/gcc"
if (cd "$vd" && PATH="$vd:$PATH" "$cc" -std=c17 -fsyntax-only x.c 2>"$out/s1.err"); then fail "intake: a header gone before the scan must be refused"
else grep -q "cannot read h.h, a file the unit read" "$out/s1.err" && pass "intake: a header gone before the directive scan is refused" \
  || fail "intake: vanish: $(head -2 "$out/s1.err")"; fi
mv "$vd/h.old" "$vd/h.h"; printf '#include "h.h"\n/* # 1 "h.h" */\nint x;\n' > "$vd/x.c"
if (cd "$vd" && PATH="$vd:$PATH" "$cc" -std=c17 -fsyntax-only x.c 2>"$out/s1.err"); then fail "intake: a header gone before the scan, with a marker in a comment, must be refused"
else grep -q "cannot read h.h, a file the unit read" "$out/s1.err" && pass "intake: a header gone before the directive scan is refused, a marker in a comment no excuse" \
  || fail "intake: vanish2: $(head -2 "$out/s1.err")"; fi
# Codex round 14 on PR #213: a test of #embed's result macros formed by
# ##, a prefixed string literal after #pragma, a FIFO read by the reads
# pre-pass (an output that exists), a library-only link's time report
# over a recorded source, and a query's report named a.out.
r14="$out/r14"; rm -rf "$r14"; mkdir -p "$r14"
printf '#define P(a,b) a ## b\n#if P(__STDC_, EMBED_FOUND__) == 1\nint x = 1;\n#else\nint x = 2;\n#endif\nint main(void) { return x; }\n' > "$r14/p.c"
# (C17 has no such macro, so the name is 0 in #if, C17 6.10.1p4: Codex
# round 15 on PR #213.)
if "$cc" -std=c17 "$r14/p.c" -o "$r14/p.out" 2>"$out/s1.err"; then "$r14/p.out"; rc=$?
  [ "$rc" -eq 2 ] && pass "intake: a name of #embed's result macros formed by ## is no macro under C17" || fail "intake: paste: exit $rc"
else fail "intake: paste: $(head -2 "$out/s1.err")"; fi
for pr in 'L"note"' 'u8"note"'; do
  printf '#pragma %s\nint main(void) { return 0; }\n' "$pr" > "$r14/pr.c"
  if "$cc" -std=c17 -c "$r14/pr.c" -o "$r14/pr.o" 2>"$out/s1.err"; then fail "intake: #pragma $pr must be refused"
  else grep -q "which starts with a string literal" "$out/s1.err" && pass "intake: #pragma $pr is refused" || fail "intake: #pragma $pr: $(head -2 "$out/s1.err")"; fi
done
# unblock_fifo FIFO: open FIFO for reading and writing (which does not
# block on Linux) and close it, so that a preprocessor left blocked on it
# by a regression, in a session of its own that timeout does not reach,
# reads end of file and exits (Codex round 17 on PR #213).
unblock_fifo() { [ -p "$1" ] && python3 -I -c 'import os, sys; os.close(os.open(sys.argv[1], os.O_RDWR | os.O_NONBLOCK))' "$1"; return 0; }
mkfifo "$r14/g.h"; printf '#include "g.h"\nint main(void) { return g; }\n' > "$r14/f.c"; : > "$r14/f.o"
{ printf 'int g;\n' > "$r14/g.h"; } & fpid=$!
if (cd "$r14" && timeout 120 "$cc" -std=c17 -c f.c -o f.o 2>"$out/s1.err"); then fail "intake: a FIFO header with an existing output must be refused"
else grep -q "g.h, a file the unit reads, is not a regular file" "$out/s1.err" && pass "intake: a FIFO header read by the reads pre-pass is refused" || fail "intake: fifo pre-pass: $(head -2 "$out/s1.err")"; fi
kill "$fpid" 2>/dev/null; wait "$fpid" 2>/dev/null; unblock_fifo "$r14/g.h"
# Codex round 15 on PR #213: a FIFO header on a first build with a
# dependency file (the preprocessing pass consumes it), and a NUL byte.
rm -f "$r14/f.o" "$r14/g.h"; mkfifo "$r14/g.h"
{ printf 'int g;\n' > "$r14/g.h"; } & fpid=$!
if (cd "$r14" && timeout 120 "$cc" -std=c17 -c -MD f.c -o f.o 2>"$out/s1.err"); then fail "intake: a FIFO header on a first -MD build must be refused"
else grep -q "g.h, a file the unit reads, is not a regular file or cannot be found again by its name in the dependency rule" "$out/s1.err" && [ ! -e "$r14/f.o" ] \
  && pass "intake: a FIFO header consumed by the preprocessing pass is refused" || fail "intake: fifo -MD: $(head -2 "$out/s1.err")"; fi
kill "$fpid" 2>/dev/null; wait "$fpid" 2>/dev/null; unblock_fifo "$r14/g.h"
# Codex round 16: -save-temps -P (a .i with no line markers) and a
# header named in UTF-8.
for v in "g.h:-save-temps -P" "gén.h:-MD"; do
  hn=${v%%:*}; fl=${v#*:}
  rm -f "$r14/f.o" "$r14/$hn" "$r14"/f.i "$r14"/f.s "$r14"/f.d; mkfifo "$r14/$hn"
  printf '#include "%s"\nint main(void) { return g; }\n' "$hn" > "$r14/f2.c"
  { printf 'int g;\n' > "$r14/$hn"; } & fpid=$!
  if (cd "$r14" && timeout 120 "$cc" -std=c17 -c $fl f2.c -o f.o 2>"$out/s1.err"); then fail "intake: a FIFO header $hn with $fl must be refused"
  else grep -q "$hn, a file the unit reads, is not a regular file" "$out/s1.err" && [ ! -e "$r14/f.o" ] \
    && pass "intake: a FIFO header $hn with $fl is refused after the preprocessing pass" || fail "intake: fifo $hn $fl: $(head -2 "$out/s1.err")"; fi
  kill "$fpid" 2>/dev/null; wait "$fpid" 2>/dev/null; unblock_fifo "$r14/$hn"; rm -f "$r14/$hn"
done
printf '#if 0\n#elif\\\0\ndef X\n#endif\nint main(void) { return 0; }\n' > "$r14/nul.c"
if "$cc" -std=c17 -c "$r14/nul.c" -o "$r14/nul.o" 2>"$out/s1.err"; then fail "intake: a NUL byte in a splice must be refused"
else grep -q "has a NUL byte" "$out/s1.err" && pass "intake: a file with a NUL byte is refused" || fail "intake: nul: $(head -2 "$out/s1.err")"; fi
# Codex round 19 on PR #213: the reads pre-pass expands macros (GCC's
# -M does not, so __COUNTER__ there reads 0 and misses victim.h), and
# host -E with a time report replacing a file refuses a FIFO header.
printf 'int v;\n' > "$r14/victim.h"; cp "$r14/victim.h" "$r14/victim.keep"
printf 'int n = __COUNTER__;\n#if __COUNTER__ == 1\n#include "victim.h"\n#endif\nint main(void) { return 0; }\n' > "$r14/ctr.c"
if (cd "$r14" && "$cc" -std=c17 -c ctr.c -o victim.h 2>"$out/s1.err"); then fail "intake: an output over a header read under __COUNTER__ must be refused"
else grep -q "would be overwritten" "$out/s1.err" && cmp -s "$r14/victim.h" "$r14/victim.keep" \
  && pass "intake: the reads pre-pass expands macros (__COUNTER__), so an output over the header it reads is refused" || fail "intake: counter: $(head -2 "$out/s1.err")"; fi
rm -f "$r14/f.i" "$r14/g.h"; mkfifo "$r14/g.h"; printf '{}\n' > "$r14/rep.json"
{ printf 'int g;\n' > "$r14/g.h"; } & fpid=$!
if (cd "$r14" && timeout 120 "$cc" -E f.c --time-report=rep.json -o f.i 2>"$out/s1.err"); then fail "intake: a FIFO header with -E and a time report replacing a file must be refused"
else grep -q "g.h, a file the unit reads, is not a regular file" "$out/s1.err" && [ ! -e "$r14/f.i" ] \
  && pass "intake: a FIFO header read by -E with a time report over an existing file is refused" || fail "intake: fifo -E report: $(head -2 "$out/s1.err")"; fi
kill "$fpid" 2>/dev/null; wait "$fpid" 2>/dev/null; unblock_fifo "$r14/g.h"; rm -f "$r14/g.h"
# Codex round 20 on PR #213: preprocessing alone under -M, -MM and -dM
# expands no macros in the text, which the reads scan follows too; a
# header named with a colon at its end (GCC writes it unescaped) hides
# no FIFO before it.
printf 'int n = __COUNTER__;\n#if __COUNTER__ == 0\n#include "victim.h"\n#endif\nint main(void) { return 0; }\n' > "$r14/ctr0.c"
for m in "-M" "-MM" "-M -MG" "-E -dM"; do
  # shellcheck disable=SC2086 # $m is the options, split
  if (cd "$r14" && "$cc" $m ctr0.c -o victim.h 2>"$out/s1.err"); then fail "intake: $m over a header it reads without expanding __COUNTER__ must be refused"
  else grep -q "would be overwritten" "$out/s1.err" && cmp -s "$r14/victim.h" "$r14/victim.keep" \
    && pass "intake: $m -o over a header read with no macro expansion in the text is refused" || fail "intake: counter $m: $(head -2 "$out/s1.err")"; fi
  cp "$r14/victim.keep" "$r14/victim.h"
done
rm -f "$r14/t.o" "$r14/pipe.h"; mkfifo "$r14/pipe.h"; printf 'int q;\n' > "$r14/last:"; printf 'int r;\n' > "$r14/regular.h"
printf '#include "pipe.h"\n#include "last:"\n#include "regular.h"\nint main(void) { return 0; }\n' > "$r14/t.c"
{ printf 'int p;\n' > "$r14/pipe.h"; } & fpid=$!
if (cd "$r14" && timeout 120 "$cc" -std=c17 -c -save-temps t.c -o t.o 2>"$out/s1.err"); then fail "intake: a FIFO header before one named last: must be refused"
else grep -q "pipe.h, a file the unit reads, is not a regular file" "$out/s1.err" && [ ! -e "$r14/t.o" ] \
  && pass "intake: a FIFO header before a header named with a trailing colon is refused" || fail "intake: fifo last:: $(head -2 "$out/s1.err")"; fi
kill "$fpid" 2>/dev/null; wait "$fpid" 2>/dev/null; unblock_fifo "$r14/pipe.h"; rm -f "$r14/pipe.h"
printf 'int lib(void) { return 1; }\n' > "$r14/lib.c"; cp "$r14/lib.c" "$r14/lib.keep"
if (cd "$r14" && "$cc" -c lib.c -o lib.o && ar rcs libentry.a lib.o) 2>"$out/s1.err" \
   && ! (cd "$r14" && "$cc" -L. -lentry -Wl,-Map=- --time-report=lib.c 2>"$out/s1.err") && cmp -s "$r14/lib.c" "$r14/lib.keep"; then
  pass "driver: a refused library-only link writes no time report over a recorded source"
else fail "driver: library-only link: $(head -2 "$out/s1.err")"; fi
if (cd "$r14" && "$cc" --version --time-report=a.out > /dev/null 2>"$out/s1.err") && [ -s "$r14/a.out" ]; then pass "driver: --version --time-report=a.out writes the report"
else fail "driver: --version --time-report=a.out: $(head -2 "$out/s1.err")"; fi
# A header read from a FIFO is refused, not read again (which would
# block; Codex round 13 on PR #213).
ffd="$out/fifo"; rm -rf "$ffd"; mkdir -p "$ffd"; mkfifo "$ffd/gen.h"
printf '#include "gen.h"\nint main(void) { return g; }\n' > "$ffd/f.c"
{ printf 'int g;\n' > "$ffd/gen.h"; } & fpid=$!
if (cd "$ffd" && timeout 120 "$cc" -std=c17 -fsyntax-only f.c 2>"$out/s1.err"); then fail "intake: a header read from a FIFO must be refused"
else grep -q "gen.h, a file the unit read, is not a regular file" "$out/s1.err" && pass "intake: a header read from a FIFO is refused, not read again" \
  || fail "intake: fifo: $(head -2 "$out/s1.err")"; fi
kill "$fpid" 2>/dev/null; wait "$fpid" 2>/dev/null; unblock_fifo "$ffd/gen.h"
# A name continued by a universal character name is another identifier
# (Codex round 11 on PR #213).
printf '#define elifdef\\u00e9 1\nint main(void) { return 0; }\n' > "$out/elifu.c"
"$cc" -std=c17 -c "$out/elifu.c" -o "$out/elifu.o" 2>"$out/s1.err" && pass "intake: elifdef\\u00e9 is not elifdef" \
  || fail "intake: elifu.c: $(head -2 "$out/s1.err")"
# A #line name is a presumed location, not a file the unit reads: an
# unrelated file it names is not scanned (Codex round 9 on PR #213).
printf '#if 0\n#elifndef X\n#endif\n' > "$out/unrel.h"
printf '#line 17 "%s"\nint main(void) { return 0; }\n' "$out/unrel.h" > "$out/lineu.c"
"$cc" -c "$out/lineu.c" -o "$out/lineu.o" 2>"$out/s1.err" && pass "intake: a #line naming a file with #elifndef is not refused" \
  || fail "intake: lineu.c: $(head -2 "$out/s1.err")"
# Nor, with a preprocessing pass, is a #line device name taken for a
# file the pass read (Codex round 16 on PR #213).
printf '#line 17 "/dev/null"\nint main(void) { return 0; }\n' > "$out/linedev.c"
for f in -MD -H -save-temps; do
  if (cd "$out" && "$cc" -std=c17 -c $f linedev.c -o linedev.o 2>"$out/s1.err"); then pass "intake: #line \"/dev/null\" with $f is not refused"
  else fail "intake: #line /dev/null with $f: $(head -2 "$out/s1.err")"; fi
done
# A replayed unit's relative line-marker names are the recorded
# directory's, not the linking directory's (Codex round 9 on PR #213).
mkdir -p "$out/rrel/src" "$out/rrel/link"
printf 'int main(void) { return 0; }\n' > "$out/rrel/src/m.c"
printf '#if 0\n#elifndef X\n#endif\nint main(void) { return 0; }\n' > "$out/rrel/link/m.c"
if (cd "$out/rrel/src" && "$cc" -c m.c -o m.o 2>"$out/s1.err") && (cd "$out/rrel/link" && "$cc" ../src/m.o -o app 2>"$out/s1.err"); then
  pass "separate link: a replay reads its unit's files in the recorded directory"
else fail "separate link of src/m.o from link/: $(head -2 "$out/s1.err")"; fi
# -E writes its time report once its alias check has found the reads,
# and not over a header it includes (Codex round 10 on PR #213).
mkdir -p "$out/tre"; printf 'int v;\n' > "$out/tre/h.h"; cp "$out/tre/h.h" "$out/tre/h.keep"
printf '#include "h.h"\nint main(void) { return 0; }\n' > "$out/tre/m.c"
(cd "$out/tre" && "$cc" -E m.c -o m.i --time-report=report.json 2>"$out/s1.err") && [ -s "$out/tre/report.json" ] \
  && pass "-E writes its time report" || fail "-E --time-report: $(head -2 "$out/s1.err")"
(cd "$out/tre" && "$cc" -E m.c -o m.i --time-report=h.h 2>"$out/s1.err"); cmp -s "$out/tre/h.h" "$out/tre/h.keep" \
  && pass "-E does not write its time report over an included header" || fail "-E --time-report=h.h changed h.h"
# Its reads are the -E command's own: under the profile's macros, and
# with -C (Codex round 11 on PR #213).
printf 'int t;\n' > "$out/tre/t.h"; cp "$out/tre/t.h" "$out/tre/t.keep"
printf '#ifdef __STDC_NO_THREADS__\n#include "t.h"\n#endif\n#ifndef __STDC_NO_THREADS__\n#include "missing.h"\n#endif\nint main(void) { return 0; }\n' > "$out/tre/p.c"
(cd "$out/tre" && "$cc" -E p.c -o p.i --time-report=t.h 2>"$out/s1.err"); cmp -s "$out/tre/t.h" "$out/tre/t.keep" \
  && pass "-E does not write its time report over a header included under the profile's macros" || fail "-E --time-report=t.h changed t.h"
(cd "$out/tre" && "$cc" -E -C p.c -o p.i --time-report=report.json 2>"$out/s1.err") \
  && pass "-E -C with an existing time report reads as the -E pass does" || fail "-E -C --time-report: $(head -2 "$out/s1.err")"
# A replay under a relative XDG_CACHE_HOME is refused (Codex round 11 on
# PR #213): the frontend's cache would be looked for from the recorded
# directory.
mkdir -p "$out/xdgr"; printf 'int main(void) { return 0; }\n' > "$out/xdgr/m.c"
if (cd "$out/xdgr" && "$cc" -c "$out/xdgr/m.c" -o m.o 2>"$out/s1.err") && ! (cd "$out/xdgr" && XDG_CACHE_HOME=./cache "$cc" m.o -o app 2>"$out/s1.err"); then
  grep -q "XDG_CACHE_HOME is a relative path" "$out/s1.err" && [ ! -e "$out/xdgr/app" ] && pass "separate link: a relative XDG_CACHE_HOME is refused" \
    || fail "separate link under XDG_CACHE_HOME=./cache: $(head -2 "$out/s1.err")"
else fail "separate link under XDG_CACHE_HOME=./cache must be refused: $(head -2 "$out/s1.err")"; fi
# A refusal before the build has found its reads writes no time report,
# over a header the unit includes either (Codex round 9 on PR #213).
mkdir -p "$out/trh"; printf 'int v;\n' > "$out/trh/h.h"; cp "$out/trh/h.h" "$out/trh/h.keep"
printf '#include "h.h"\nint main(void) { return 0; }\n' > "$out/trh/x.c"
if (cd "$out/trh" && "$cc" -C -c x.c -o x.c --time-report=h.h 2>"$out/s1.err"); then fail "-C -c x.c -o x.c --time-report=h.h must be refused"
else cmp -s "$out/trh/h.h" "$out/trh/h.keep" && pass "a refused -C build with --time-report naming an included header leaves it" \
  || fail "a refused build changed h.h: $(head -c 80 "$out/trh/h.h")"; fi
# Compiled C is preprocessed by the frontend's own command only: a header
# included only under its feature answers (gcc has __builtin_apply, the
# frontend does not) is in the dependency file and protected from the
# build's outputs (Codex round 5 on PR #213).
mkdir -p "$out/fcpp"; printf 'int g(void) { return 3; }\n' > "$out/fcpp/defs.h"; cp "$out/fcpp/defs.h" "$out/fcpp/defs.keep"
printf '#if __has_attribute(nonstring) && !__has_builtin(__builtin_apply)\n#include "defs.h"\n#endif\nint main(void) { return 0; }\n' > "$out/fcpp/x.c"
if (cd "$out/fcpp" && "$cc" -MD -c x.c -o x.o 2>"$out/s1.err") && grep -q '^ *defs\.h' "$out/fcpp/x.d"; then pass "intake: -MD lists a header the frontend alone includes"
else fail "intake: -MD with a frontend-only header: $(head -2 "$out/s1.err") $(cat "$out/fcpp/x.d" 2>/dev/null | tr '\n' ' ')"; fi
if (cd "$out/fcpp" && "$cc" -c x.c -o defs.h 2>"$out/s1.err"); then fail "intake: -o over a header the frontend alone includes must be refused"
elif grep -q "input file 'defs.h' would be overwritten" "$out/s1.err" && cmp -s "$out/fcpp/defs.h" "$out/fcpp/defs.keep"; then pass "intake: -o over a header the frontend alone includes is refused, the header kept"
else fail "intake: -o defs.h: $(head -2 "$out/s1.err")"; fi
if (cd "$out/fcpp" && "$cc" -fsyntax-only --time-report=defs.h x.c 2>"$out/s1.err"); then fail "intake: -fsyntax-only --time-report must be refused"
elif grep -q "'--time-report' is not supported with -fsyntax-only" "$out/s1.err" && cmp -s "$out/fcpp/defs.h" "$out/fcpp/defs.keep"; then pass "intake: -fsyntax-only --time-report refused, the header kept"
else fail "intake: -fsyntax-only --time-report=defs.h: $(head -2 "$out/s1.err")"; fi
# The dependency file names none of lean-c-frontend's own headers (a cache
# that may be cleared), and -C keeps comments as tokens, so it is refused
# when compiling C (Codex round 6 on PR #213).
if grep -q cfrontend "$out/fcpp/x.d"; then fail "intake: -MD names the frontend's own headers: $(tr '\n' ' ' < "$out/fcpp/x.d")"
else pass "intake: -MD names none of the frontend's own headers"; fi
# -H and -save-temps show what the frontend read: its feature answers
# included defs.h (Codex round 13 on PR #213).
if (cd "$out/fcpp" && "$cc" -c -H -save-temps x.c -o xh.o 2>"$out/s1.err") && grep -q '^\. defs\.h$' "$out/s1.err" && grep -q 'int g' "$out/fcpp/xh.i"; then
  pass "intake: -H and -save-temps show the header the frontend alone includes"
else fail "intake: -H -save-temps: $(head -3 "$out/s1.err")"; fi
# Under a cache directory spelled through a symbolic link, /./ or /../,
# the dependency file names none of the frontend's headers either (Codex
# round 20 on PR #213).
mkdir -p "$out/fcpp/realcache"; ln -sfn realcache "$out/fcpp/lnkcache"; printf '#include <float.h>\nint main(void) { return 0; }\n' > "$out/fcpp/sx.c"
for x in "$out/fcpp/lnkcache" "$out/fcpp/./realcache" "$out/fcpp/realcache/../realcache"; do
  rm -f "$out/fcpp/sx.d"
  if (cd "$out/fcpp" && XDG_CACHE_HOME=$x "$cc" -c -MD -MP sx.c -o sx.o 2>"$out/s1.err") && [ -s "$out/fcpp/sx.d" ] && ! grep -q cfrontend "$out/fcpp/sx.d"; then
    pass "intake: -MD -MP under XDG_CACHE_HOME=$x drops the frontend's own headers"
  else fail "intake: -MD -MP under XDG_CACHE_HOME=$x: $(tr '\n' ' ' < "$out/fcpp/sx.d") $(head -2 "$out/s1.err")"; fi
done
# A Make expression in -MT keeps the filter of the frontend's headers
# (Codex rounds 12 and 13 on PR #213: a { is text in $(...)).
for t in '$(if yes,x.o,: /dev/null fallback)' '$(if yes,x.o,{)' 'x.o$: /dev/null'; do
  rm -f "$out/fcpp/mt.d"
  if (cd "$out/fcpp" && "$cc" -c -MD -MF mt.d -MT "$t" x.c -o mt.o 2>"$out/s1.err") && [ -s "$out/fcpp/mt.d" ] && ! grep -q cfrontend "$out/fcpp/mt.d"; then
    pass "intake: -MT '$t' drops the frontend's own headers"
  else fail "intake: -MT '$t': $(tr '\n' ' ' < "$out/fcpp/mt.d") $(head -2 "$out/s1.err")"; fi
done
# Neither the saved intermediates (xc.i, xc.s) nor a time report over the
# input are written (Codex round 7 on PR #213).
for f in -C -CC; do
  cp "$out/fcpp/x.c" "$out/fcpp/x.keep"
  if (cd "$out/fcpp" && "$cc" $f -save-temps -c --time-report=x.c x.c -o xc.o 2>"$out/s1.err"); then fail "intake: $f -save-temps -c of C must be refused"
  elif grep -q "'$f' is not supported when compiling C" "$out/s1.err" && [ ! -e "$out/fcpp/xc.i" ] && [ ! -e "$out/fcpp/xc.s" ] && [ ! -e "$out/fcpp/xc.o" ] && cmp -s "$out/fcpp/x.c" "$out/fcpp/x.keep"; then pass "intake: $f -save-temps -c --time-report=x.c of C refused, nothing written"
  else fail "intake: $f -save-temps: $(head -2 "$out/s1.err")"; fi
  rm -f "$out/fcpp/x.keep"
done
# -### probes nothing: no cache needed.
(cd "$out/fcpp" && env -u HOME -u XDG_CACHE_HOME "$cc" -### -MD -c x.c 2>"$out/s1.err") && grep -q '"lean-cc" "-cc1"' "$out/s1.err" \
  && pass "intake: -### with no cache directory prints the plan" || fail "intake: -### with no cache: $(head -2 "$out/s1.err")"
# A for clause 1 declares only auto or register objects (C17 6.8.5p3):
# a function declarator there is rejected (by the frontend's own
# [stmt.for-decl] since its pin 82abe900; lean-cc's check of the syntax
# tree, with the same id, stays behind it), under -fsyntax-only and -c, as
# by gcc; a valid clause 1 with a typedef name is accepted.
printf 'typedef int F(void);\nint main(void) { for (int x = 0; x < 1; x++) for (F g; 0;) ; return 0; }\n' > "$out/forfn.c"
for m in -fsyntax-only -c; do
  if "$cc" -std=c17 $m "$out/forfn.c" -o "$out/forfn.o" 2>"$out/s1.err" || gcc -std=c17 -fsyntax-only "$out/forfn.c" 2>/dev/null; then fail "intake: forfn.c must be rejected by lean-cc $m and gcc"
  else grep -q "^$out/forfn.c:2:.*\[stmt\.for-decl\]" "$out/s1.err" && [ ! -e "$out/forfn.o" ] \
    && pass "intake: a function declared in a for clause 1 is rejected ($m), as by gcc" || fail "intake: forfn.c $m: $(head -3 "$out/s1.err")"; fi
done
# With an object beside the function (`F g, *p`) the frontend accepts the
# clause, and lean-cc's own check of the syntax tree refuses it.
printf 'typedef int F(void);\nint main(void) { for (F g, *p = 0; 0;) ; return 0; }\n' > "$out/forfn2.c"
if "$cc" -std=c17 -fsyntax-only "$out/forfn2.c" 2>"$out/s1.err" || gcc -std=c17 -fsyntax-only "$out/forfn2.c" 2>/dev/null; then fail "intake: forfn2.c must be rejected by lean-cc and gcc"
else grep -q "^$out/forfn2.c:2:.*\[stmt\.for-decl\]" "$out/s1.err" && grep -q "violates a constraint (C17 6.8.5p3)" "$out/s1.err" \
  && pass "intake: a function beside an object in a for clause 1 is rejected by lean-cc's own check, as by gcc" || fail "intake: forfn2.c: $(head -3 "$out/s1.err")"; fi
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
"$cc" -std=gnu17 -fsyntax-only "$out/crange2.c" 2>"$out/s1.err"
grep -q "slice.function" "$out/s1.err" && ! grep -q "slice.case-range" "$out/s1.err" \
  && pass "intake: a variadic prototype, a range designator and a ?: in a case label are no case ranges" || fail "intake: crange2.c: $(head -3 "$out/s1.err")"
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
# (The marker names a file, which the directive scan reads: Codex round
# 13 on PR #213.)
: > "$out/sysvoid.h"
printf '# 1 "%s" 1 3 4\n_Bool flags[sizeof(void)] = {1};\n# 2 "%s" 2\nint main(void) { return flags[0]; }\n' "$out/sysvoid.h" "$out/sysvoid.c" > "$out/sysvoid.c"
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
# zero-initialised, so the driver's _Bool-initialiser check passes them
# (the slice then refuses their renamed symbols, names.symbol); 40 sizeof
# terms in a static initialiser are checked quickly (the scan was
# exponential in them).
printf 'int f(void) { static int x; static _Bool b; static _Bool ba[3]; return x + b + ba[0]; }\nint main(void) { return f(); }\n' > "$out/bstatic.c"
"$cc" -fsyntax-only "$out/bstatic.c" 2>"$out/s1.err"
if grep -q "names.symbol" "$out/s1.err" && ! grep -q "could convert a pointer to _Bool" "$out/s1.err"; then
  pass "intake: block-scope statics without an initialiser pass the _Bool-initialiser check"
else fail "intake: bstatic.c: $(head -3 "$out/s1.err")"; fi
printf 'unsigned long n = %s0;\nint main(void) { return 0; }\n' "$(for i in $(seq 40); do printf 'sizeof(int) + '; done)" > "$out/sizeofs.c"
timeout 20 "$cc" -fsyntax-only "$out/sizeofs.c" 2>"$out/s1.err" \
  && pass "intake: a static initialiser with 40 sizeof terms checked in 20 s" || fail "intake: sizeofs.c (exit $?): $(head -3 "$out/s1.err")"
# PR #53, review 1: a pointer converted to a static _Bool is folded by
# the frontend without checking its arithmetic (Driver/BoolInit.lean).
printf 'int a[2];\n_Bool flag = a + ((2147483647 + 1) == 0);\nint main(void) { return flag; }\n' > "$out/boolinit.c"
if "$cc" -fsyntax-only "$out/boolinit.c" 2>"$out/s1.err"; then fail "intake: a pointer in a static _Bool initialiser (boolinit.c) must be refused"
else grep -q "^lean-cc: $out/boolinit.c:2:[0-9]*: this token of the initialiser of an integer, structure or union object with static storage could convert a pointer to _Bool" "$out/s1.err" \
  && pass "intake: a pointer in a static _Bool initialiser refused" || fail "intake: boolinit.c: $(head -3 "$out/s1.err")"; fi
# Issue #62: in C23 a cast to typeof(true) converts to _Bool with no
# _Bool keyword; the fold would hide the null-pointer arithmetic.
printf 'int x = (typeof(true))((int *)0 + 1);\nint main(void) { return x; }\n' > "$out/booltypeof.c"
# C23 with C input needs a host preprocessor whose __STDC_VERSION__ is
# C23's (decision 43: on GCC 11, -std=c2x gives 202000L, and `#if true`
# takes the #else arm): otherwise -std=c23 is refused before the frontend.
# Probed as the driver probes it: no implicit headers, no include-path
# variables (Codex round 5 on PR #213).
{ env -u CPATH -u C_INCLUDE_PATH -u CPLUS_INCLUDE_PATH -u OBJC_INCLUDE_PATH -u DEPENDENCIES_OUTPUT -u SUNPRO_DEPENDENCIES gcc -std=c23 -nostdinc -dM -E -x c /dev/null 2>/dev/null \
  || env -u CPATH -u C_INCLUDE_PATH -u CPLUS_INCLUDE_PATH -u OBJC_INCLUDE_PATH -u DEPENDENCIES_OUTPUT -u SUNPRO_DEPENDENCIES gcc -std=c2x -nostdinc -dM -E -x c /dev/null; } > "$out/c23.dm"
c23v=$(sed -n 's/^#define __STDC_VERSION__ \([0-9]*\)L$/\1/p' "$out/c23.dm")
# A C23 host that implements #embed is refused too (its result macros
# would be removed; Codex round 7 on PR #213).
if grep -q '^#define __STDC_EMBED_FOUND__ ' "$out/c23.dm"; then c23embed=1; else c23embed=0; fi
printf '#if true\nint main(void) { return 17; }\n#else\nint main(void) { return 19; }\n#endif\n' > "$out/iftrue.c"
if [ "${c23v:-0}" -lt 202311 ]; then
  if "$cc" -std=c23 -c "$out/iftrue.c" -o "$out/iftrue.o" 2>"$out/s1.err"; then fail "intake: -std=c23 with a host preprocessor below C23 ($c23v) must be refused"
  else grep -q "is not supported with C input on this host: its preprocessor gives __STDC_VERSION__ ${c23v}L" "$out/s1.err" && [ ! -e "$out/iftrue.o" ] \
    && pass "intake: -std=c23 refused, the host preprocessor gives __STDC_VERSION__ ${c23v}L" || fail "intake: -std=c23 on this host: $(head -2 "$out/s1.err")"; fi
  # The probe ignores include-path variables and implicit headers: a
  # CPATH stdc-predef.h claiming C23 does not change it.
  mkdir -p "$out/c23inc"; printf '#undef __STDC_VERSION__\n#define __STDC_VERSION__ 202311L\n' > "$out/c23inc/stdc-predef.h"
  if CPATH="$out/c23inc" C_INCLUDE_PATH="$out/c23inc" "$cc" -std=c23 -fsyntax-only "$out/iftrue.c" 2>"$out/s1.err"; then fail "intake: -std=c23 with a CPATH stdc-predef.h must still be refused"
  else grep -q "its preprocessor gives __STDC_VERSION__ ${c23v}L" "$out/s1.err" \
    && pass "intake: the C23 probe ignores CPATH and stdc-predef.h" || fail "intake: -std=c23 with CPATH: $(head -2 "$out/s1.err")"; fi
  # Before the PIE probes, which read that header (Codex round 18 on PR
  # #213): a CPATH stdc-predef.h redefining __PIE__ is not reported first.
  mkdir -p "$out/c23pie"; printf '#define __PIE__ 7\n' > "$out/c23pie/stdc-predef.h"
  if CPATH="$out/c23pie" "$cc" -std=c23 -c "$out/iftrue.c" -o "$out/iftrue.o" 2>"$out/s1.err"; then fail "intake: -std=c23 with a CPATH __PIE__ must be refused"
  else grep -q "is not supported with C input on this host" "$out/s1.err" \
    && pass "intake: the C23 refusal comes before the PIE probes" || fail "intake: -std=c23 before the PIE probes: $(head -2 "$out/s1.err")"; fi
  if "$cc" -std=gnu2x -fsyntax-only "$out/iftrue.c" 2>"$out/s1.err"; then fail "intake: -std=gnu2x below C23 must be refused"
  else grep -q "'-std=gnu23' is not supported with C input on this host: its preprocessor gives __STDC_VERSION__ ${c23v}L" "$out/s1.err" \
    && pass "intake: -std=gnu2x refused on this host" || fail "intake: -std=gnu2x on this host: $(head -2 "$out/s1.err")"; fi
  # Before any step writes a file: -save-temps's .i, an assembly input's
  # object.
  mkdir -p "$out/c23st"; cp "$out/iftrue.c" "$out/c23st/"; printf '\t.text\n' > "$out/c23st/first.s"
  if (cd "$out/c23st" && "$cc" -std=c2x -c -save-temps iftrue.c 2>/dev/null) || (cd "$out/c23st" && "$cc" -std=c2x -c first.s iftrue.c 2>/dev/null); then fail "intake: -std=c2x -c with -save-temps or an assembly input must be refused"
  elif [ -n "$(ls "$out/c23st" | grep -v -e '^iftrue\.c$' -e '^first\.s$')" ]; then fail "intake: a refused -std=c2x build wrote $(ls "$out/c23st" | tr '\n' ' ')"
  else pass "intake: -std=c2x is refused before any step writes a file (-save-temps, an assembly input)"; fi
  # Nor the time report, even where it names an input.
  cp "$out/iftrue.c" "$out/c23st/tr.c"; cp "$out/iftrue.c" "$out/c23st/tr.keep"
  (cd "$out/c23st" && "$cc" -std=c2x -c --time-report=tr.c tr.c 2>/dev/null) && fail "intake: -std=c2x --time-report=tr.c tr.c must be refused" \
    || { cmp -s "$out/c23st/tr.c" "$out/c23st/tr.keep" && pass "intake: a refused -std=c2x build writes no time report over its input" || fail "intake: a refused -std=c2x build changed its input"; }
  # Nor under -fsyntax-only, nor before a -nostdlib link's startup object
  # (Codex round 5 on PR #213).
  (cd "$out/c23st" && "$cc" -std=c2x -fsyntax-only --time-report=tr.c tr.c 2>/dev/null) && fail "intake: -std=c2x -fsyntax-only must be refused" \
    || { cmp -s "$out/c23st/tr.c" "$out/c23st/tr.keep" && pass "intake: a refused -std=c2x -fsyntax-only writes no time report over its input" || fail "intake: a refused -std=c2x -fsyntax-only changed its input"; }
  if (cd "$out/c23st" && TMPDIR="$out/c23st/tmp" && mkdir -p "$TMPDIR" && export TMPDIR && "$cc" -std=c2x -nostdlib tr.c -o tr.out 2>"$out/s1.err"); then fail "intake: -std=c2x -nostdlib must be refused"
  elif grep -q "is not supported with C input on this host" "$out/s1.err" && [ -z "$(ls -A "$out/c23st/tmp")" ] && [ ! -e "$out/c23st/tr.out" ]; then pass "intake: -std=c2x -nostdlib refused before its startup object"
  else fail "intake: -std=c2x -nostdlib: $(head -1 "$out/s1.err") $(ls -A "$out/c23st/tmp")"; fi
elif [ "$c23embed" -eq 1 ]; then
  if "$cc" -std=c23 -c "$out/iftrue.c" -o "$out/iftrue.o" 2>"$out/s1.err"; then fail "intake: -std=c23 on a host that implements #embed must be refused"
  else grep -q "its preprocessor implements #embed" "$out/s1.err" && [ ! -e "$out/iftrue.o" ] \
    && pass "intake: -std=c23 refused, the host preprocessor implements #embed" || fail "intake: -std=c23 on an #embed host: $(head -2 "$out/s1.err")"; fi
else
  # A C23 host without #embed is refused too (Codex round 15 on PR #213).
  if "$cc" -std=c23 -c "$out/iftrue.c" -o "$out/iftrue.o" 2>"$out/s1.err"; then fail "intake: -std=c23 on a host without #embed must be refused"
  else grep -q "its preprocessor does not implement #embed" "$out/s1.err" && [ ! -e "$out/iftrue.o" ] \
    && pass "intake: -std=c23 refused, the host preprocessor does not implement #embed" || fail "intake: -std=c23 on a host without #embed: $(head -2 "$out/s1.err")"; fi
fi
# (booltypeof.c, -std=c23: C23 with C input is refused on every host.)
# The same through a static structure's member (its initialiser is folded
# member by member, Driver/BoolInit.lean, compInitBad).
printf 'int a[2];\nstruct s { int x; } g = { (_Bool)(a + 100) };\nint main(void) { return g.x; }\n' > "$out/boolinit-s.c"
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
# Every input is checked, and the run fails if one is rejected.
if "$cc" -fsyntax-only "$s1/accept/control.c" "$s1/reject/float.c" 2>"$out/s1.err"; then fail "intake: mixed inputs must fail"
else grep -q "1 of 2 C inputs rejected" "$out/s1.err" && pass "intake: every input is checked" || fail "intake: mixed inputs: $(tail -1 "$out/s1.err")"; fi
# A rejected program also stops -c, before code generation.
if "$cc" -c "$s1/reject/float.c" -o "$out/float.o" 2>"$out/s1.err"; then fail "intake: -c on a rejected program must fail"
else grep -q "\[slice.type\]" "$out/s1.err" && [ ! -e "$out/float.o" ] && pass "intake: -c reports the rejection" || fail "intake: -c rejection"; fi
# A unit outside Bounds (more than six parameters, which `lower` rejects,
# CompileError.rejected) gets its reason and a non-zero exit from -c and
# from --emit-c-unit (and from -fsyntax-only, reject/seven-params.c); no
# object is written.
printf 'int f(int a, int b, int c, int d, int e, int g, int h) { return a; }\n' > "$out/seven.c"
if "$cc" -c "$out/seven.c" -o "$out/seven.o" 2>"$out/s1.err"; then fail "compile: a seven-parameter function must be rejected"
else grep -q "seven.c:1:.*\[bounds.params\]" "$out/s1.err" && grep -q "lean-cc: .*seven.c: outside the slice (1 reason above)" "$out/s1.err" \
  && [ ! -e "$out/seven.o" ] && pass "compile: compileUnit's rejection (bounds.params) is reported, no object" \
  || fail "compile: bounds1 rejection: $(head -3 "$out/s1.err")"; fi
"$cc" --emit-c-unit="$out/seven.c" -o "$out/seven.s" 2>"$out/s1.err" && fail "--emit-c-unit: a seven-parameter function must be rejected" \
  || { grep -q "\[bounds.params\]" "$out/s1.err" && pass "--emit-c-unit: compileUnit's rejection is reported" || fail "--emit-c-unit rejection: $(head -3 "$out/s1.err")"; }
"$cc" --emit-c-unit="$s1/reject/float.c" -o "$out/float.s" 2>"$out/s1.err" && fail "--emit-c-unit: float.c must be rejected" \
  || { grep -q "\[slice.type\]" "$out/s1.err" && pass "--emit-c-unit: an intake rejection is reported" || fail "--emit-c-unit intake rejection: $(head -3 "$out/s1.err")"; }
# Settings the verified backend does not carry out are refused for C input.
for f in -g -fno-omit-frame-pointer -ffunction-sections -fasynchronous-unwind-tables -fno-plt; do
  "$cc" $f -c "$s1/accept/control.c" -o "$out/cg.o" 2>"$out/s1.err" && fail "compile: $f must be refused with C input" \
    || { grep -q "'$f' is not supported: the verified backend that compiles" "$out/s1.err" && [ ! -e "$out/cg.o" ] \
         && pass "compile: $f refused with C input" || fail "compile: $f: $(head -3 "$out/s1.err")"; }
done
for f in -fpie -fno-pie -fomit-frame-pointer -O2 -fno-asynchronous-unwind-tables; do
  "$cc" $f -c "$s1/accept/control.c" -o "$out/cg.o" && pass "compile: $f honoured with C input" || fail "compile: $f with C input"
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
printf '#include "t.h"\nT f(T x) { return x; }\n#ifdef BAD\ndouble y;\n#endif\n' > "$out/d.c"; printf '/* empty */\n' > "$out/inc/t.h"
"$cc" -fsyntax-only -DT=int -DBAD -UBAD -I"$out/inc" "$out/d.c" 2>/dev/null && pass "intake: -D, -U and -I reach the frontend" || fail "intake: -D/-U/-I"
"$cc" -fsyntax-only -DT=int "$out/d.c" 2>/dev/null && fail "intake: without -I the header must not be found" || pass "intake: the header needs the -I path"
"$cc" -fsyntax-only -D T=double -I "$out/inc" "$out/d.c" 2>/dev/null && fail "intake: -D T=double must be rejected" || pass "intake: a -D that leaves the slice is rejected"
printf '#define T int\n' > "$out/inc.h"
"$cc" -fsyntax-only -include "$out/inc.h" -I"$out/inc" "$out/d.c" 2>/dev/null && pass "intake: -include reaches the frontend" || fail "intake: -include"
# Options and inputs the frontend path does not take are refused, not dropped.
"$cc" -fsyntax-only -isystem "$out" "$s1/accept/control.c" 2>"$out/s1.err" && fail "intake: -isystem must be refused" \
  || { grep -q "not supported with C input" "$out/s1.err" && pass "intake: unsupported preprocessor option refused" || fail "intake: -isystem message"; }
"$cc" -fsyntax-only -std=c99 "$s1/accept/control.c" 2>"$out/s1.err" && fail "intake: -std=c99 must be refused" \
  || { grep -q "takes C11 and C17 and their gnu forms, not C99" "$out/s1.err" && pass "intake: C99, which the frontend takes but lean-cc does not, refused" || fail "intake: -std=c99: $(head -1 "$out/s1.err")"; }
"$cc" -fsyntax-only -std=gnu99 "$s1/accept/control.c" 2>"$out/s1.err" && fail "intake: -std=gnu99 must be refused" \
  || { grep -q "takes C11 and C17 and their gnu forms, not C99" "$out/s1.err" && pass "intake: -std=gnu99 refused by lean-cc" || fail "intake: -std=gnu99: $(head -1 "$out/s1.err")"; }
"$cc" -fsyntax-only -std=c90 "$s1/accept/control.c" 2>/dev/null && fail "intake: -std=c90 must be refused" || pass "intake: dialect the frontend lacks refused"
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
# Where the driver host-preprocesses C (a dependency file, -save-temps),
# the frontend still checks the C source itself: a rejected program is
# reported as such, and no dependency file is published.
mkdir -p "$out/mdc"; cp "$s1/reject/float.c" "$out/mdc/"
if (cd "$out/mdc" && "$cc" -c -MD float.c 2>"$out/s1.err"); then fail "intake: -c -MD on a rejected program must fail"
else grep -q "\[slice.type\]" "$out/s1.err" && [ ! -e "$out/mdc/float.d" ] && [ ! -e "$out/mdc/float.o" ] \
  && pass "intake: -c -MD reports the slice rejection, publishes nothing" || fail "intake: -c -MD: $(head -3 "$out/s1.err")"; fi
if (cd "$out/mdc" && "$cc" -c -save-temps float.c 2>"$out/s1.err"); then fail "intake: -c -save-temps on a rejected program must fail"
else grep -q "\[slice.type\]" "$out/s1.err" && [ -s "$out/mdc/float.i" ] \
  && pass "intake: -c -save-temps keeps the .i and reports the slice rejection" || fail "intake: -c -save-temps: $(head -3 "$out/s1.err")"; fi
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
# a used one is kept and checked: fpclassify's double helper is reported.
"$cc" -fsyntax-only "$s1/reject/fpclassify.c" 2>"$out/s1.err" && fail "intake: fpclassify must be rejected" \
  || { grep -q "'__lean_cfront_fpclassify' has type 'double'" "$out/s1.err" && pass "intake: a used <math.h> helper is checked" \
       || fail "intake: fpclassify helper: $(head -3 "$out/s1.err")"; }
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
            "--only|driver,intake=>intake,driver" "--only|abi,difftest,abi=>difftest,abi"; do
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
for half in env arg; do
  # With --list, which exits before tests/out is touched, so that a
  # regressed guard cannot clear this run's output or start tests.
  if [ "$half" = env ]; then VCC_RUN_SH_SELFTEST=1 timeout 20 "$root/tests/run.sh" --list > "$out/selector.out" 2> "$out/selector.err"; r=$?
  else env -u VCC_RUN_SH_SELFTEST timeout 20 "$root/tests/run.sh" --selftest-areas --list > "$out/selector.out" 2> "$out/selector.err"; r=$?; fi
  if [ "$r" -eq 2 ] && [ ! -s "$out/selector.out" ] && [ -e "$out/selector-canary" ] && has 'internal to the self-test' < "$out/selector.err"; then
    pass "run.sh: the self-test mode's $half half alone is refused"
  else fail "run.sh: the self-test mode's $half half alone: exit $r, $(head -1 "$out/selector.err")"; fi
done
# The blocks themselves: every `if area NAME; then` names a listed area
# and is closed by its own `fi # NAME` before the next block opens, and
# every listed area has a block, or is one of the guarded harness loop.
blocks=$(python3 -I - "$root/tests/run.sh" <<'PY'
import re, sys
open_, bad, seen = None, [], set()
for n, l in enumerate(open(sys.argv[1]), 1):
    m = re.match(r"if area ([a-z-]+); then$", l)
    if m:
        if open_: bad.append(f"{n}: {m[1]} opens inside {open_}")
        open_ = m[1]; seen.add(m[1])
    m = re.match(r"fi # ([a-z-]+)$", l)
    if m:
        if m[1] != open_: bad.append(f"{n}: fi # {m[1]} closes {open_}")
        open_ = None
if open_: bad.append(f"{open_} is not closed")
# difftest and abi are the areas of one loop, guarded on its first line.
text = open(sys.argv[1]).read()
loop = re.search(r"^for h in ([a-z -]+); do\n  area \"\$h\" \|\| continue\n", text, re.M)
if loop: seen.update(loop[1].split())
else: bad.append("no guarded harness loop")
print(" ".join(sorted(seen)), "|", "; ".join(bad))
PY
)
want_blocks="$(for e in "${area_list[@]}"; do echo "${e%%:*}"; done | sort | paste -sd' ' -) | "
if [ "$blocks" = "$want_blocks" ]; then
  pass "run.sh: every area block is a listed area, closed by its own fi, and every listed area has one (difftest and abi: their loop)"
else fail "run.sh: area blocks: $blocks (want $want_blocks)"; fi
fi # scripts

if area scripts; then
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

# --- The mutation harness's helpers (test spans, private scratch copies).
python3 -I "$root/tests/mutation_check_test.py" > "$out/mutation-check-test.log" 2>&1; mrc=$?
grep -E '^(PASS|FAIL) ' "$out/mutation-check-test.log"
passes=$((passes + $(grep -c '^PASS ' "$out/mutation-check-test.log")))
fails=$((fails + $(grep -c '^FAIL ' "$out/mutation-check-test.log")))
if [ "$mrc" -ne 0 ] && ! grep -q '^FAIL ' "$out/mutation-check-test.log"; then
  fail "mutation-check unit tests exited $mrc: $(tail -3 "$out/mutation-check-test.log")"; fi
fi # scripts

if area tracker; then
# --- The software tracker's scripts (scripts/tracker, docs/TRACKER.md).
python3 -I "$root/tests/tracker_test.py" > "$out/tracker-test.log" 2>&1; trc=$?
grep -E '^(PASS|FAIL) ' "$out/tracker-test.log"
passes=$((passes + $(grep -c '^PASS ' "$out/tracker-test.log")))
fails=$((fails + $(grep -c '^FAIL ' "$out/tracker-test.log")))
if [ "$trc" -ne 0 ] && ! grep -q '^FAIL ' "$out/tracker-test.log"; then
  fail "tracker unit tests exited $trc: $(tail -3 "$out/tracker-test.log")"; fi
fi # tracker

if area link-image; then
# --- The linked-image check end to end (tests/link-image.sh).
"$root/tests/link-image.sh" > "$out/link-image.log" 2>&1; lrc=$?
grep -E '^(PASS|FAIL) ' "$out/link-image.log"
passes=$((passes + $(grep -c '^PASS ' "$out/link-image.log")))
fails=$((fails + $(grep -c '^FAIL ' "$out/link-image.log")))
if [ "$lrc" -ne 0 ] && ! grep -q '^FAIL ' "$out/link-image.log"; then
  fail "link-image tests exited $lrc: $(tail -3 "$out/link-image.log")"; fi
fi # link-image

if area emit; then
# --- The emission smoke test (tests/emit/smoke.sh: the hand-built Mx
#     unit printed, assembled by GNU as, its instruction boundaries
#     compared with objdump's, linked with a C driver and run); skipped
#     without GNU as, objdump or gcc (PR 21's first review).
if command -v as > /dev/null && as --version 2>/dev/null | has "GNU assembler" \
   && command -v objdump > /dev/null && command -v gcc > /dev/null; then
  if "$root/tests/emit/smoke.sh" > "$out/emit-smoke.log" 2>&1; then pass "emit smoke: $(tail -1 "$out/emit-smoke.log")"
  else fail "emit smoke (tests/emit/smoke.sh): $(tail -3 "$out/emit-smoke.log")"; fi
else echo "SKIP emit smoke: needs GNU as, objdump and gcc"; fi
fi # emit

if area regalloc; then
# --- The register allocator on the intake corpus as it is now, and a
#     C program compiled with it, run (tests/regalloc-corpus.sh).
if command -v as > /dev/null && command -v gcc > /dev/null; then
  if "$root/tests/regalloc-corpus.sh" > "$out/regalloc-corpus.log" 2>&1; then
    pass "$(tail -2 "$out/regalloc-corpus.log" | paste -sd ';' -)"
  else fail "regalloc corpus (tests/regalloc-corpus.sh): $(tail -3 "$out/regalloc-corpus.log")"; fi
else echo "SKIP regalloc corpus: needs GNU as and gcc"; fi
fi # regalloc

if area bench; then
# --- The benchmark scripts (offline; tests/bench-smoke.sh).
"$root/tests/bench-smoke.sh" > "$out/bench-smoke.log" 2>&1; brc=$?
grep -E '^(PASS|FAIL|SKIP) ' "$out/bench-smoke.log"
passes=$((passes + $(grep -c '^PASS ' "$out/bench-smoke.log")))
fails=$((fails + $(grep -c '^FAIL ' "$out/bench-smoke.log")))
if [ "$brc" -ne 0 ] && ! grep -q '^FAIL ' "$out/bench-smoke.log"; then
  fail "bench smoke tests exited $brc: $(tail -3 "$out/bench-smoke.log")"; fi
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
fi # workflows

# --- The differential and ABI harnesses, quick modes (docs/TESTING.md):
#     self-tests against gcc and injected faults, and the compiler under
#     test once it compiles C.
for h in difftest abi; do
  area "$h" || continue
  "$root/tests/$h/quick.sh" > "$out/$h-quick.log" 2>&1; hrc=$?
  grep -E '^(PASS|FAIL|SKIP) ' "$out/$h-quick.log"
  passes=$((passes + $(grep -c '^PASS ' "$out/$h-quick.log")))
  fails=$((fails + $(grep -c '^FAIL ' "$out/$h-quick.log")))
  if [ "$hrc" -ne 0 ] && ! grep -q '^FAIL ' "$out/$h-quick.log"; then
    fail "$h quick mode exited $hrc: $(tail -3 "$out/$h-quick.log")"; fi
done

echo "---"; echo "$passes passed, $fails failed${only:+ (areas: $only)}"
[ "$fails" -eq 0 ]
