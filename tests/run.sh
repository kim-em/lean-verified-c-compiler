#!/usr/bin/env bash
# Run the whole test suite. Assumes `lake build` has been run.
# Usage: tests/run.sh
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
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
  # A default link with the C library (dynamic, non-PIE, -z now): the
  # driver runs the linked-image check (lane D's dynamic reader), which
  # must pass, also under -fvcc-require-image-check.
  rm -f "$o/time.jsonl"
  "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -o "$o/driver-link" --time-report="$o/time.jsonl" 2>"$o/driver-link.err" \
    && [ ! -s "$o/driver-link.err" ] || fail "$name: driver link: $(head -3 "$o/driver-link.err")"
  check_run "$name: lean-cc compiles and links both units with the C library, the image checked" "$o/driver-link"
  python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); assert any(p["pass"] == "check-image" for p in r["passes"])' \
    "$o/time.jsonl" 2>/dev/null && pass "$name: the link with the C library ran the linked-image check" || fail "$name: no check-image pass in the time report of the glibc link"
  # The link with the C library is non-PIE, binds eagerly and keeps its
  # relocations (Driver.hostLinkArgs), and the user's -pie still wins.
  readelf -h "$o/driver-link" > "$o/driver-link.h" 2>&1; readelf -d "$o/driver-link" > "$o/driver-link.d" 2>&1
  readelf -S -W "$o/driver-link" > "$o/driver-link.S" 2>&1
  grep -q "Type: *EXEC" "$o/driver-link.h" && grep -q "BIND_NOW" "$o/driver-link.d" && grep -q "\.rela\.text" "$o/driver-link.S" \
    && pass "$name: the link with the C library is non-PIE, eagerly bound, with its relocations kept" \
    || fail "$name: the link with the C library is not non-PIE/-z now/--emit-relocs"
  if "$cc" "$fx/a.c" "$fx/b.c" -pie -o "$o/driver-pie" 2>"$o/driver-pie.err" && readelf -h "$o/driver-pie" > "$o/driver-pie.h" 2>&1 \
     && grep -q "Type: *DYN" "$o/driver-pie.h"; then check_run "$name: a -pie link by lean-cc" "$o/driver-pie"
  else fail "$name: -pie does not override the driver's -no-pie"; fi
  # Only the user's -pie, -static and -z lazy are outside the check: noted,
  # or refused under -fvcc-require-image-check.
  grep -q "note: $o/driver-pie: the linked-image check was not run: -pie" "$o/driver-pie.err" \
    && pass "$name: a -pie link notes that the image is not checked" || fail "$name: no note for the -pie link: $(head -3 "$o/driver-pie.err")"
  "$cc" "$fx/a.c" "$fx/b.c" -Wl,-z,lazy -o "$o/driver-lazy" 2>"$o/driver-lazy.err" \
    && grep -q "the linked-image check was not run: -z lazy" "$o/driver-lazy.err" \
    && pass "$name: a -z lazy link notes that the image is not checked" || fail "$name: no note for the -z lazy link: $(head -3 "$o/driver-lazy.err")"
  if "$cc" -fvcc-require-image-check "$fx/a.c" "$fx/b.c" -pie -o "$o/driver-pie2" 2>"$o/req.err"; then fail "$name: -fvcc-require-image-check must refuse -pie"
  else grep -q "fvcc-require-image-check: -pie" "$o/req.err" && pass "$name: -fvcc-require-image-check refuses a -pie link" \
    || fail "$name: -fvcc-require-image-check -pie: $(head -3 "$o/req.err")"; fi
  "$cc" "$fx/a.c" "$o/gcc-b.o" -o "$o/driver-mixed" 2>/dev/null || fail "$name: driver mixed link"
  check_run "$name: lean-cc links its unit with a gcc object" "$o/driver-mixed"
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
done
# The remaining tests use the two-unit fixture.
fx="$root/tests/fixtures/two-unit"
exp_out="$fx/expected.stdout"; exp_rc=$(cat "$fx/expected.exit")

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
for flags in "-pie -no-pie" "-Wl,-z,lazy,-z,now"; do
  # shellcheck disable=SC2086
  "$cc" -fvcc-require-image-check $flags "$fx/a.c" "$fx/b.c" -o "$out/stage/opp" 2>"$out/stage.err" && [ ! -s "$out/stage.err" ] \
    && check_run "link flags '$flags': the effective (last) one wins, the image checked" "$out/stage/opp" \
    || fail "link flags '$flags': $(head -3 "$out/stage.err")"
done
"$cc" -fvcc-require-image-check -no-pie -pie "$fx/a.c" "$fx/b.c" -o "$out/stage/opp2" 2>"$out/stage.err" \
  && fail "link flags '-no-pie -pie' must be refused under -fvcc-require-image-check" \
  || { grep -q "fvcc-require-image-check: -pie" "$out/stage.err" && pass "link flags '-no-pie -pie': the PIE is refused" \
    || fail "link flags '-no-pie -pie': $(head -3 "$out/stage.err")"; }
#     A partial link (-r) of C: an object, no startup code and no check.
if "$cc" -fvcc-require-image-check -r "$fx/a.c" "$fx/b.c" -o "$out/stage/comb.o" 2>"$out/stage.err" \
   && readelf -h "$out/stage/comb.o" 2>/dev/null | has "Type: *REL" && ! nm "$out/stage/comb.o" | has " _start$"; then
  gcc "$out/stage/comb.o" -o "$out/stage/comb" && check_run "-r of C: a relocatable object (unchecked), linked by gcc, runs" "$out/stage/comb"
else fail "-r of C: $(head -3 "$out/stage.err")"; fi
#     PR 21's ninth review: the final link of that partial object alone
#     cannot be checked (the driver does not know its units), so
#     -fvcc-require-image-check refuses it, before anything runs (no
#     disassembler needed), and publishes nothing; without the flag it
#     links, with a note.
if VCC_OBJDUMP=/nonexistent/objdump "$cc" -fvcc-require-image-check "$out/stage/comb.o" -o "$out/stage/comb-app" 2>"$out/stage.err"; then
  fail "delivery: a final link of a partial object alone must be refused under -fvcc-require-image-check"
elif grep -q "a link of an executable with no C compiled in this invocation" "$out/stage.err" && [ ! -e "$out/stage/comb-app" ]; then
  pass "delivery: a final link of objects alone (a lean-cc -r object) is refused under -fvcc-require-image-check"
else fail "delivery: object-only link: $(head -3 "$out/stage.err")"; fi
"$cc" "$out/stage/comb.o" -o "$out/stage/comb-app" 2>"$out/stage.err" \
  && grep -q "note: .*comb-app: the linked-image check was not run: a link of an executable with no C" "$out/stage.err" \
  && check_run "delivery: a final link of objects alone links, with a note that it is not checked" "$out/stage/comb-app" \
  || fail "delivery: object-only link without the flag: $(head -3 "$out/stage.err")"
#     PR 21's tenth review: any final link for which the plan compiles no
#     C here is refused under -fvcc-require-image-check, decided from the
#     plan: an archive selected by -l, and assembly made by lean-cc -S,
#     with no .c in the link; without the flag each links, with a note.
rm -f "$out/stage/libvccfoo.a"
if ar rcs "$out/stage/libvccfoo.a" "$out/stage/comb.o"; then
  if VCC_OBJDUMP=/nonexistent/objdump "$cc" -fvcc-require-image-check -L"$out/stage" -lvccfoo -o "$out/stage/lib-app" 2>"$out/stage.err"; then
    fail "delivery: a final link of an -l archive alone must be refused under -fvcc-require-image-check"
  elif grep -q "a link of an executable with no C compiled in this invocation" "$out/stage.err" && [ ! -e "$out/stage/lib-app" ]; then
    pass "delivery: a final link of an -l archive alone is refused under -fvcc-require-image-check"
  else fail "delivery: -l archive link: $(head -3 "$out/stage.err")"; fi
  "$cc" -L"$out/stage" -lvccfoo -o "$out/stage/lib-app" 2>"$out/stage.err" \
    && grep -q "note: .*lib-app: the linked-image check was not run: a link of an executable with no C" "$out/stage.err" \
    && check_run "delivery: a final link of an -l archive alone links, with a note that it is not checked" "$out/stage/lib-app" \
    || fail "delivery: -l archive link without the flag: $(head -3 "$out/stage.err")"
else fail "delivery: ar of the partial object"; fi
mkdir -p "$out/stage/asm"
if (cd "$out/stage/asm" && "$cc" -S "$fx/a.c" "$fx/b.c" 2>"$out/stage.err") && [ -s "$out/stage/asm/a.s" ] && [ -s "$out/stage/asm/b.s" ]; then
  if VCC_OBJDUMP=/nonexistent/objdump "$cc" -fvcc-require-image-check "$out/stage/asm/a.s" "$out/stage/asm/b.s" -o "$out/stage/asm-app" 2>"$out/stage.err"; then
    fail "delivery: a final link of lean-cc -S assembly alone must be refused under -fvcc-require-image-check"
  elif grep -q "a link of an executable with no C compiled in this invocation" "$out/stage.err" && [ ! -e "$out/stage/asm-app" ]; then
    pass "delivery: a final link of lean-cc -S assembly alone is refused under -fvcc-require-image-check"
  else fail "delivery: assembly link: $(head -3 "$out/stage.err")"; fi
  "$cc" "$out/stage/asm/a.s" "$out/stage/asm/b.s" -o "$out/stage/asm-app" 2>"$out/stage.err" \
    && grep -q "note: .*asm-app: the linked-image check was not run: a link of an executable with no C" "$out/stage.err" \
    && check_run "delivery: a final link of lean-cc -S assembly alone links, with a note that it is not checked" "$out/stage/asm-app" \
    || fail "delivery: assembly link without the flag: $(head -3 "$out/stage.err")"
  "$cc" -fvcc-require-image-check -c "$out/stage/asm/a.s" -o "$out/stage/asm/a.o" 2>"$out/stage.err" \
    && "$cc" -fvcc-require-image-check -r "$out/stage/asm/a.s" "$out/stage/asm/b.s" -o "$out/stage/asm/ab.o" 2>>"$out/stage.err" \
    && "$cc" -fvcc-require-image-check -dumpversion > /dev/null 2>>"$out/stage.err" \
    && "$cc" -fvcc-require-image-check -print-prog-name=ld -L"$out/stage" -lvccfoo > /dev/null 2>>"$out/stage.err" \
    && pass "delivery: -c, -r and the queries still work under -fvcc-require-image-check" \
    || fail "delivery: -c/-r/queries under -fvcc-require-image-check: $(head -3 "$out/stage.err")"
else fail "delivery: lean-cc -S of the fixtures: $(head -3 "$out/stage.err")"; fi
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
  && readelf -h "$r5/mapr" | has "Type: *EXEC" && [ -s "$r5/-r" ] \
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
#     A link the check does not read (-pie) is not staged, so the linker's
#     dependency file, which names the output, is allowed; it gets its note.
#     -fvcc-require-image-check still refuses it before anything runs.
"$cc" -pie -Wl,--dependency-file="$r11/pie.d" "$fx/a.c" "$fx/b.c" -o "$r11/pie" 2>"$r11/err" \
  && grep -q "the linked-image check was not run: -pie" "$r11/err" && grep -q "^$r11/pie:" "$r11/pie.d" \
  && check_run "delivery: an unchecked -pie link with -Wl,--dependency-file links (not staged), with its note" "$r11/pie" \
  || fail "delivery: -pie with --dependency-file: $(head -3 "$r11/err")"
rm -f "$r11/pie2" "$r11/pie2.d"
"$cc" -fvcc-require-image-check -pie -Wl,--dependency-file="$r11/pie2.d" "$fx/a.c" "$fx/b.c" -o "$r11/pie2" 2>"$r11/err" \
  && fail "delivery: -fvcc-require-image-check must still refuse the -pie link" \
  || { grep -q "fvcc-require-image-check: -pie" "$r11/err" && [ ! -e "$r11/pie2" ] && [ ! -e "$r11/pie2.d" ] \
       && pass "delivery: -fvcc-require-image-check refuses the unchecked -pie link before anything runs" \
       || fail "delivery: -fvcc-require-image-check -pie --dependency-file: $(head -3 "$r11/err")"; }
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

# --- tests/slice1/accept, end to end: each unit compiled by lean-cc and
#     by gcc, linked with its foreign component (accept-env/NAME.c, by
#     gcc), with the C library and freestanding (the check required on
#     lean-cc's links of both kinds); the
#     program must print and exit as gcc's.
for f in "$root"/tests/slice1/accept/*.c; do
  n=$(basename "$f" .c); o="$out/accept-$n"; mkdir -p "$o"; env=()
  if [ -e "$root/tests/slice1/accept-env/$n.c" ]; then
    "${fcc[@]}" "$root/tests/slice1/accept-env/$n.c" -o "$o/env.o" || { fail "accept $n: compile its foreign component"; continue; }
    env=("$o/env.o")
  fi
  gcc -O0 -c "$f" -o "$o/gcc.o" || { fail "accept $n: gcc -c"; continue; }
  nm "$o/gcc.o" "${env[@]}" > "$o/nm.txt"; grep -q " T main$" "$o/nm.txt" || { fail "accept $n: no main in the unit or its foreign component"; continue; }
  gcc "$o/gcc.o" "${env[@]}" -o "$o/gcc-run" || { fail "accept $n: gcc link"; continue; }
  "$o/gcc-run" > "$o/exp.stdout"; echo $? > "$o/exp.exit"
  exp_out="$o/exp.stdout"; exp_rc=$(cat "$o/exp.exit")
  "$cc" -c "$f" -o "$o/lean.o" && gcc "$o/lean.o" "${env[@]}" -o "$o/lean-run" \
    && check_run "accept $n: compiled by lean-cc (-c), linked by gcc with the C library, runs as gcc's" "$o/lean-run" \
    || fail "accept $n: lean-cc -c and gcc link"
  "$cc" -fvcc-require-image-check "$f" "${env[@]}" -o "$o/dyn" 2>"$o/dyn.err" \
    && check_run "accept $n: lean-cc link with the C library, the image checked, runs as gcc's" "$o/dyn" \
    || fail "accept $n: link with the C library: $(head -3 "$o/dyn.err")"
  if nm "$o/gcc.o" | has " T main$"; then
    "$cc" -nostdlib -fvcc-require-image-check "$f" "${env[@]}" "$out/putchar.o" -o "$o/free" 2>"$o/free.err" \
      && check_run "accept $n: freestanding lean-cc link, the image checked, runs as gcc's" "$o/free" \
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

# --- #58: under pipefail, `PRODUCER | grep -q` fails with the producer's
#     SIGPIPE (exit 141) when grep stops at a match while the producer
#     still writes. The slice1 check of reject/fpclassify.c failed so under
#     load. In the setup that reproduced it, its [slice1.type] lines came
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
#     command starts on; nothing else is; and a scan that cannot be done
#     (no files, a file it cannot read, no git checkout) fails.
pl="$root/tests/pipefail-lint"
got=$("$root/scripts/pipefail-lint.sh" "$pl/reported.txt" | cut -d: -f2 | tr '\n' ' '); r=$?
want=$(sed -n 's/^# expect: //p' "$pl/reported.txt")
[ "$got" = "$want " ] && pass "#68: the lint reports -F -q, -Fxq, --quiet, --silent, |&, continued lines, -q after operands and an exemption without a reason" \
  || fail "#68: the lint reports lines '$got', not '$want'"
"$root/scripts/pipefail-lint.sh" "$pl/reported.txt" > /dev/null; r=$?
[ "$r" -eq 1 ] && pass "#68: the lint exits 1 on findings" || fail "#68: the lint exits $r on findings"
"$root/scripts/pipefail-lint.sh" "$pl/clean.txt" > "$out/pl.out" 2>&1 \
  && [ ! -s "$out/pl.out" ] && pass "#68: has, other greps, ||, process substitution, here-strings, comments and reasoned exemptions are not reported" \
  || fail "#68: the lint reports clean sites: $(head -3 "$out/pl.out")"
nogit=$(mktemp -d)  # outside any git checkout
for args in "" "$nogit/missing.sh" "--repo $nogit"; do
  # shellcheck disable=SC2086
  "$root/scripts/pipefail-lint.sh" $args < /dev/null > /dev/null 2>&1; r=$?
  [ "$r" -eq 2 ] && pass "#68: the lint fails (2) when it cannot scan: '${args:-no files}'" \
    || fail "#68: the lint exits $r, not 2, for '${args:-no files}'"
done
rm -rf "$nogit"

# --- C input: lean-c-frontend and the first-slice check (tests/slice1).
# Every file in accept/ (and every fixture source) is in the slice; every
# file in reject/ is not, for the reason its `expect:` line names.
for f in "$root"/tests/slice1/accept/*.c "$root"/tests/fixtures/*/[ab].c; do
  n=${f#"$root"/tests/}
  if "$cc" -fsyntax-only "$f" 2>"$out/s1.err" && [ ! -s "$out/s1.err" ]; then pass "slice1: accepts $n"
  else fail "slice1: accepts $n: $(head -3 "$out/s1.err")"; fi
done
for f in "$root"/tests/slice1/reject/*.c; do
  n=${f#"$root"/tests/}; id=$(sed -n 's/.*expect: \([a-z0-9.-]*\).*/\1/p' "$f")
  [ -n "$id" ] || { fail "slice1: $n has no expect: line"; continue; }
  if "$cc" -fsyntax-only "$f" 2>"$out/s1.err"; then fail "slice1: rejects $n (it was accepted)"
  elif grep -F -- "[$id]" "$out/s1.err" | has -F -- "$f:" \
       && grep -q "lean-cc: .*: outside the first slice" "$out/s1.err"; then pass "slice1: rejects $n ($id)"
  else fail "slice1: rejects $n: expected [$id] at a position in the file, got: $(head -3 "$out/s1.err")"; fi
done
s1="$root/tests/slice1"
# The frontend's own rejections are reported as such.
printf 'int f(void) { return 1 +; }\n' > "$out/bad.c"
if "$cc" -fsyntax-only "$out/bad.c" 2>"$out/s1.err"; then fail "slice1: a syntax error must fail"
else grep -q "rejected by lean-c-frontend" "$out/s1.err" && grep -q "^$out/bad.c:1:" "$out/s1.err" \
  && pass "slice1: frontend diagnostics are reported" || fail "slice1: frontend diagnostics: $(head -3 "$out/s1.err")"; fi
# break outside a loop or switch, and continue outside a loop (also in a
# switch that no loop encloses), are constraint violations (C17 6.8.6.2p1,
# 6.8.6.3p1): the frontend rejects them, as gcc does, before the slice check.
printf 'int main(void) { break; return 0; }\n' > "$out/brk.c"
printf 'int main(void) { if (1) { continue; } return 0; }\n' > "$out/cnt.c"
printf 'int f(int n) { switch (n) { default: continue; } return 0; }\n' > "$out/cnts.c"
for j in brk cnt cnts; do
  if "$cc" -fsyntax-only "$out/$j.c" 2>"$out/s1.err" || gcc -fsyntax-only "$out/$j.c" 2>/dev/null; then fail "slice1: $j.c must be rejected by lean-cc and gcc"
  else grep -q "^$out/$j.c:1:.*\[stmt\.\(break\|continue\)-outside\]" "$out/s1.err" && grep -q "rejected by lean-c-frontend" "$out/s1.err" \
    && pass "slice1: $j.c (a jump outside its statement) rejected by the frontend, as by gcc" || fail "slice1: $j.c: $(head -3 "$out/s1.err")"; fi
done
# A for clause 1 declares only auto or register objects (C17 6.8.5p3):
# a function declarator there, which elaboration erases, is rejected from
# the syntax tree, under -fsyntax-only and -c, as by gcc; a valid clause 1
# with a typedef name is accepted.
printf 'typedef int F(void);\nint main(void) { for (int x = 0; x < 1; x++) for (F g; 0;) ; return 0; }\n' > "$out/forfn.c"
for m in -fsyntax-only -c; do
  if "$cc" -std=c17 $m "$out/forfn.c" -o "$out/forfn.o" 2>"$out/s1.err" || gcc -std=c17 -fsyntax-only "$out/forfn.c" 2>/dev/null; then fail "slice1: forfn.c must be rejected by lean-cc $m and gcc"
  else grep -q "^$out/forfn.c:2:.*\[stmt\.for-decl\]" "$out/s1.err" && grep -q "violates a constraint (C17 6.8.5p3)" "$out/s1.err" && [ ! -e "$out/forfn.o" ] \
    && pass "slice1: a function declared in a for clause 1 is rejected ($m), as by gcc" || fail "slice1: forfn.c $m: $(head -3 "$out/s1.err")"; fi
done
printf 'typedef int I;\nint main(void) { int s = 0; for (register I i = 0, j = 2; i < j; i++) s += i; return s; }\n' > "$out/forobj.c"
"$cc" -std=c17 -fsyntax-only "$out/forobj.c" 2>"$out/s1.err" && [ ! -s "$out/s1.err" ] && gcc -std=c17 -fsyntax-only "$out/forobj.c" \
  && pass "slice1: objects declared in a for clause 1 are accepted, as by gcc" || fail "slice1: forobj.c: $(head -3 "$out/s1.err")"
# A static initialiser whose constant folding overflowed (C11 6.6p4) is
# rejected, also under -w (PR 10's fourth review); one that does not
# overflow is accepted.
printf 'int x = 2147483647 + 1;\nint main(void) { return x; }\n' > "$out/ovf.c"
for w in "" "-w"; do
  if "$cc" -fsyntax-only $w "$out/ovf.c" 2>"$out/s1.err"; then fail "slice1: overflowing static initialiser must fail ${w:-(no -w)}"
  else grep -q "a constant expression overflows (C11 6.6p4)" "$out/s1.err" \
    && pass "slice1: overflowing static initialiser rejected ${w:-(no -w)}" || fail "slice1: overflow message: $(head -3 "$out/s1.err")"; fi
done
printf 'int x = 2147483646 + 1;\nint main(void) { return x; }\n' > "$out/novf.c"
"$cc" -fsyntax-only "$out/novf.c" 2>"$out/s1.err" && [ ! -s "$out/s1.err" ] \
  && pass "slice1: static initialiser at the int bound accepted" || fail "slice1: no overflow: $(head -3 "$out/s1.err")"
# PR #76, Codex round 1: gcc's answer for reject/goto-reinit.c, which the
# loop above checks lean-cc refuses (it would answer 1), is 42.
gcc -std=c17 -w "$s1/reject/goto-reinit.c" -o "$out/reinit-gcc" && { "$out/reinit-gcc"; grc=$?; } || grc=x
[ "$grc" = 42 ] && pass "slice1: gcc's program for reject/goto-reinit.c exits with 42" \
  || fail "slice1: goto-reinit.c: gcc's program should exit with 42 (got $grc)"
# PR #69, Codex round 1: the frontend drops a GNU case range that is
# empty only before its endpoints are converted (kim-em/lean-c-frontend#92),
# so a program gcc runs to exit status 1 would compile to one exiting with 2.
# Every GNU case range is refused (Driver/CaseRange.lean); a variadic
# prototype and a range designator elsewhere are not case ranges.
printf 'int pick(unsigned int u) {\n  switch (u) {\n  case 4294967296UL ... 1: return 1;\n  default: return 2;\n  }\n}\nint main(void) { return pick(0); }\n' > "$out/crange.c"
gcc -std=gnu17 -w "$out/crange.c" -o "$out/crange-gcc" && { "$out/crange-gcc"; grc=$?; } || grc=x
rm -f "$out/crange.o"
if [ "$grc" != 1 ]; then fail "slice1: crange.c: gcc's program should exit with 1 (got $grc)"
elif "$cc" -std=gnu17 -c "$out/crange.c" -o "$out/crange.o" 2>"$out/s1.err"; then fail "slice1: a GNU case range (crange.c, gcc exits 1) must be refused"
else grep -q "^$out/crange.c:3:3: .*\[slice1.case-range\]" "$out/s1.err" && [ ! -e "$out/crange.o" ] \
  && pass "slice1: a GNU case range the frontend would drop (gcc exits 1) is refused" || fail "slice1: crange.c: $(head -3 "$out/s1.err")"; fi
# The other direction (Codex round 2 on PR #69): a range empty only once
# its endpoints are converted, which the frontend reports as a duplicate
# case during elaboration; the refusal must come first.
printf 'int pick(unsigned int u) {\n  switch (u) {\n  case 0: return 3;\n  case 4294967295UL ... 4294967296UL: return 1;\n  default: return 2;\n  }\n}\nint main(void) { return pick(0); }\n' > "$out/crange3.c"
rm -f "$out/crange3.o"
if "$cc" -std=gnu17 -c "$out/crange3.c" -o "$out/crange3.o" 2>"$out/s1.err"; then fail "slice1: a GNU case range (crange3.c) must be refused"
else grep -q "^$out/crange3.c:4:3: .*\[slice1.case-range\]" "$out/s1.err" && [ ! -e "$out/crange3.o" ] \
  && pass "slice1: a GNU case range is refused before the frontend's elaboration diagnostics" || fail "slice1: crange3.c: $(head -3 "$out/s1.err")"; fi
printf 'int g(int, ...);\nint a[4] = {[0 ... 3] = 1};\nint main(void) { switch (a[0]) { case 1 ? 1 : 2: return g(0, 1) - 7; default: return 3; } }\nint g(int n, ...) { return n + 7; }\n' > "$out/crange2.c"
"$cc" -std=gnu17 -fsyntax-only "$out/crange2.c" 2>"$out/s1.err"
grep -q "slice1.function" "$out/s1.err" && ! grep -q "slice1.case-range" "$out/s1.err" \
  && pass "slice1: a variadic prototype, a range designator and a ?: in a case label are no case ranges" || fail "slice1: crange2.c: $(head -3 "$out/s1.err")"
# Issue #48: a '%' the frontend folds (an array bound, a static
# initialiser, an enumerator, sizeof's operand) may hide an unrepresentable
# quotient (C17 6.5.5p6), which its fold does not check: refused, also
# under -w (Driver/FoldedRem.lean); remainders evaluated at run time, and
# '%=', are compiled and run.
printf 'long a[1 + ((-9223372036854775807L - 1L) %% -1L)];\nint main(void) { return 0; }\n' > "$out/frem1.c"
printf 'long g = 1 + ((-9223372036854775807L - 1L) %% -1L);\nint main(void) { return 0; }\n' > "$out/frem2.c"
printf 'enum { E = 1 + ((-2147483647 - 1) %% -1) };\nint main(void) { return E; }\n' > "$out/frem3.c"
printf 'int main(void) { long a[1 + ((-9223372036854775807L - 1L) %% -1L)]; a[0] = 0; return (int)a[0]; }\n' > "$out/frem4.c"
for f in frem1 frem2 frem3 frem4; do
  for w in "" "-w"; do
    if "$cc" -fsyntax-only $w "$out/$f.c" 2>"$out/s1.err"; then fail "slice1: a folded remainder ($f.c) must be refused ${w:-(no -w)}"
    else grep -q "^lean-cc: $out/$f.c:1:[0-9]*: a '%' (or '%=') that the program does not evaluate at run time" "$out/s1.err" \
      && pass "slice1: a folded remainder ($f.c) refused ${w:-(no -w)}" || fail "slice1: folded remainder $f.c: $(head -3 "$out/s1.err")"; fi
  done
done
# PR #53, review 1: a system header's macro expanded into user code (GCC
# flags those tokens as in a system header) is checked like the user's own
# text (tests/lean/DriverTests folded_rems_sys_macro: a '%' written in a
# system header itself is not).
printf '#pragma GCC system_header\n#define FREM_N (1 + ((-2147483647 - 1) %% -1))\n' > "$out/fremh.h"
printf '#include "fremh.h"\nint a[FREM_N];\nint main(void) { return 0; }\n' > "$out/frem5.c"
if "$cc" -fsyntax-only "$out/frem5.c" 2>"$out/s1.err"; then fail "slice1: a folded remainder from a system-header macro (frem5.c) must be refused"
else grep -q "^lean-cc: $out/frem5.c:2:[0-9]*: a '%' (or '%=') that the program does not evaluate at run time" "$out/s1.err" \
  && pass "slice1: a folded remainder from a system-header macro, expanded in user code, refused" || fail "slice1: frem5.c: $(head -3 "$out/s1.err")"; fi
# PR #53, review 2: also after a nested include returns into a user header
# marked as a system header (flags "2 3"); and an overflow in a user
# initialiser that expands <stdbool.h>'s true (flagged as a system-header
# token) is still refused (Driver/Overflow.lean).
: > "$out/frem-empty.h"
printf '#pragma GCC system_header\n#include "frem-empty.h"\nint fa[1 + ((-2147483647 - 1) %% -1)];\n' > "$out/fremh2.h"
printf '#include "fremh2.h"\nint main(void) { return 0; }\n' > "$out/frem6.c"
if "$cc" -fsyntax-only "$out/frem6.c" 2>"$out/s1.err"; then fail "slice1: a folded remainder after a nested include (frem6.c) must be refused"
else grep -q "^lean-cc: $out/fremh2.h:3:[0-9]*: a '%' (or '%=') that the program does not evaluate at run time" "$out/s1.err" \
  && pass "slice1: a folded remainder in a system-marked user header after a nested include refused" || fail "slice1: frem6.c: $(head -3 "$out/s1.err")"; fi
printf '#include <stdbool.h>\n_Bool b = true + 2147483647;\nint main(void) { return b; }\n' > "$out/booltrue.c"
if "$cc" -fsyntax-only -w "$out/booltrue.c" 2>"$out/s1.err"; then fail "slice1: an overflow beside a system macro (booltrue.c) must be refused"
else grep -q "a constant expression overflows" "$out/s1.err" \
  && pass "slice1: an overflow in a user initialiser expanding <stdbool.h>'s true refused" || fail "slice1: booltrue.c: $(head -3 "$out/s1.err")"; fi
# PR #53, review 3: an overflow is refused also in user code renamed by
# #line to a system header's name, and after a line marker in the source
# that claims to enter one; the slice's glibc headers have none (the
# overflow check covers system headers too).
sb=$(printf '#include <stdbool.h>\n' | gcc -E -x c - | sed -n 's/^# 1 "\(.*stdbool.h\)" 1 3.*/\1/p' | head -1)
printf '#include <stdbool.h>\n#line 1 "%s"\nint ox = 2147483647 + 1;\nint main(void) { return 0; }\n' "$sb" > "$out/ovfline.c"
printf '# 7 "%s" 1 3 4\nint oy = 2147483647 + 1;\n# 3 "ovfmark.c" 2\nint main(void) { return 0; }\n' "$sb" > "$out/ovfmark.c"
for f in ovfline ovfmark; do
  if "$cc" -fsyntax-only -w "$out/$f.c" 2>"$out/s1.err"; then fail "slice1: an overflow in user code passing for a system header ($f.c) must be refused"
  else grep -q "a constant expression overflows" "$out/s1.err" \
    && pass "slice1: an overflow in user code passing for a system header ($f.c) refused" || fail "slice1: $f.c: $(head -3 "$out/s1.err")"; fi
done
# PR #53, review 4: without the system headers' leniency the second pass
# may stop before an overflow (strict C17, sizeof (void) in a header marked
# as a system header): the check fails closed.
printf '#pragma GCC system_header\n_Bool flags[sizeof(void)] = {2147483647 + 1};\n' > "$out/sysvoid.h"
printf '#include "sysvoid.h"\nint main(void) { return flags[0]; }\n' > "$out/sysvoid.c"
if "$cc" -std=c17 -fsyntax-only "$out/sysvoid.c" 2>"$out/s1.err"; then fail "slice1: an overflow behind system-header leniency (sysvoid.c, -std=c17) must be refused"
else grep -q "the check for overflowing constant expressions (C11 6.6p4) could not be completed: the program depends on the leniency" "$out/s1.err" \
  && pass "slice1: an overflow check that system-header leniency stops is refused (sysvoid.c, -std=c17)" || fail "slice1: sysvoid.c: $(head -3 "$out/s1.err")"; fi
{ for h in stdio.h stdlib.h string.h limits.h stdint.h stddef.h stdbool.h inttypes.h ctype.h errno.h assert.h; do printf '#include <%s>\n' "$h"; done
  printf 'int main(void) { return 0; }\n'; } > "$out/allhdr.c"
for std in "" "-std=c17"; do
  "$cc" -fsyntax-only $std "$out/allhdr.c" 2>"$out/s1.err" \
    && pass "slice1: the slice's glibc headers have no overflow or folded remainder (${std:-default})" || fail "slice1: allhdr.c ${std}: $(head -3 "$out/s1.err")"
done
# PR #53, review 3: block-scope statics without an initialiser are
# zero-initialised, so the driver's _Bool-initialiser check passes them
# (the slice then refuses their renamed symbols, names1.symbol); 40 sizeof
# terms in a static initialiser are checked quickly (the scan was
# exponential in them).
printf 'int f(void) { static int x; static _Bool b; static _Bool ba[3]; return x + b + ba[0]; }\nint main(void) { return f(); }\n' > "$out/bstatic.c"
"$cc" -fsyntax-only "$out/bstatic.c" 2>"$out/s1.err"
if grep -q "names1.symbol" "$out/s1.err" && ! grep -q "could convert a pointer to _Bool" "$out/s1.err"; then
  pass "slice1: block-scope statics without an initialiser pass the _Bool-initialiser check"
else fail "slice1: bstatic.c: $(head -3 "$out/s1.err")"; fi
printf 'unsigned long n = %s0;\nint main(void) { return 0; }\n' "$(for i in $(seq 40); do printf 'sizeof(int) + '; done)" > "$out/sizeofs.c"
timeout 20 "$cc" -fsyntax-only "$out/sizeofs.c" 2>"$out/s1.err" \
  && pass "slice1: a static initialiser with 40 sizeof terms checked in 20 s" || fail "slice1: sizeofs.c (exit $?): $(head -3 "$out/s1.err")"
# PR #53, review 1: a pointer converted to a static _Bool is folded by
# the frontend without checking its arithmetic (Driver/BoolInit.lean).
printf 'int a[2];\n_Bool flag = a + ((2147483647 + 1) == 0);\nint main(void) { return flag; }\n' > "$out/boolinit.c"
if "$cc" -fsyntax-only "$out/boolinit.c" 2>"$out/s1.err"; then fail "slice1: a pointer in a static _Bool initialiser (boolinit.c) must be refused"
else grep -q "^lean-cc: $out/boolinit.c:2:[0-9]*: this token of the initialiser of an integer, structure or union object with static storage could convert a pointer to _Bool" "$out/s1.err" \
  && pass "slice1: a pointer in a static _Bool initialiser refused" || fail "slice1: boolinit.c: $(head -3 "$out/s1.err")"; fi
# Issue #62: in C23 a cast to typeof(true) converts to _Bool with no
# _Bool keyword; the fold would hide the null-pointer arithmetic.
printf 'int x = (typeof(true))((int *)0 + 1);\nint main(void) { return x; }\n' > "$out/booltypeof.c"
if "$cc" -std=c23 -fsyntax-only "$out/booltypeof.c" 2>"$out/s1.err"; then fail "slice1: a pointer converted to typeof(true) in a static initialiser (booltypeof.c, -std=c23) must be refused"
else grep -q "^lean-cc: $out/booltypeof.c:1:10: this token of the initialiser of an integer, structure or union object with static storage could convert a pointer to _Bool" "$out/s1.err" \
  && pass "slice1: a pointer converted to typeof(true) in a static initialiser refused (-std=c23)" || fail "slice1: booltypeof.c: $(head -3 "$out/s1.err")"; fi
# The same through a static structure's member (its initialiser is folded
# member by member, Driver/BoolInit.lean, compInitBad).
printf 'int a[2];\nstruct s { int x; } g = { (_Bool)(a + 100) };\nint main(void) { return g.x; }\n' > "$out/boolinit-s.c"
if "$cc" -fsyntax-only "$out/boolinit-s.c" 2>"$out/s1.err"; then fail "slice1: a cast to _Bool in a static structure's initialiser (boolinit-s.c) must be refused"
else grep -q "^lean-cc: $out/boolinit-s.c:2:[0-9]*: this token of the initialiser of an integer, structure or union object" "$out/s1.err" \
  && pass "slice1: a cast to _Bool in a static structure's initialiser refused" || fail "slice1: boolinit-s.c: $(head -3 "$out/s1.err")"; fi
printf 'int f(int a, int b) { int x = a %% b; x %%= 3; return x + (a %% 7); }\nint main(void) { return f(10, 3); }\n' > "$out/frem-ok.c"
rm -f "$out/frem-ok"
if "$cc" "$out/frem-ok.c" -o "$out/frem-ok" 2>"$out/s1.err" && [ ! -s "$out/s1.err" ]; then
  "$out/frem-ok"; rc=$?
  [ "$rc" -eq 4 ] && pass "slice1: remainders evaluated at run time are compiled" || fail "slice1: run-time remainders (exit $rc)"
else fail "slice1: run-time remainders not compiled cleanly: $(head -3 "$out/s1.err")"; fi
# -fsyntax-only and compilation make one decision (Compile.sourceCheck,
# Main.sourceCheck_ok_iff): a Names1 rejection is reported by both, with
# the same reason at the same position.
"$cc" -fsyntax-only "$s1/reject/names1.c" 2>"$out/n1s.err"; "$cc" -S "$s1/reject/names1.c" -o "$out/n1.s" 2>"$out/n1c.err"
if grep -F "[names1.symbol]" "$out/n1s.err" > "$out/n1s.ids" && grep -F "[names1.symbol]" "$out/n1c.err" > "$out/n1c.ids" \
   && cmp -s "$out/n1s.ids" "$out/n1c.ids" && [ ! -e "$out/n1.s" ]; then pass "slice1: -fsyntax-only and -S agree on a Names1 rejection"
else fail "slice1: Names1 rejection: syntax-only $(head -2 "$out/n1s.err") / -S $(head -2 "$out/n1c.err")"; fi
# Every input is checked, and the run fails if one is rejected.
if "$cc" -fsyntax-only "$s1/accept/control.c" "$s1/reject/float.c" 2>"$out/s1.err"; then fail "slice1: mixed inputs must fail"
else grep -q "1 of 2 C inputs rejected" "$out/s1.err" && pass "slice1: every input is checked" || fail "slice1: mixed inputs: $(tail -1 "$out/s1.err")"; fi
# A rejected program also stops -c, before code generation.
if "$cc" -c "$s1/reject/float.c" -o "$out/float.o" 2>"$out/s1.err"; then fail "slice1: -c on a rejected program must fail"
else grep -q "\[slice1.type\]" "$out/s1.err" && [ ! -e "$out/float.o" ] && pass "slice1: -c reports the rejection" || fail "slice1: -c rejection"; fi
# A unit outside Bounds1 (more than six parameters, which `lower` rejects,
# CompileError.rejected) gets its reason and a non-zero exit from -c and
# from --emit-c-unit (and from -fsyntax-only, reject/seven-params.c); no
# object is written.
printf 'int f(int a, int b, int c, int d, int e, int g, int h) { return a; }\n' > "$out/seven.c"
if "$cc" -c "$out/seven.c" -o "$out/seven.o" 2>"$out/s1.err"; then fail "compile: a seven-parameter function must be rejected"
else grep -q "seven.c:1:.*\[bounds1.params\]" "$out/s1.err" && grep -q "lean-cc: .*seven.c: outside the first slice (1 reason above)" "$out/s1.err" \
  && [ ! -e "$out/seven.o" ] && pass "compile: compileUnit's rejection (bounds1.params) is reported, no object" \
  || fail "compile: bounds1 rejection: $(head -3 "$out/s1.err")"; fi
"$cc" --emit-c-unit="$out/seven.c" -o "$out/seven.s" 2>"$out/s1.err" && fail "--emit-c-unit: a seven-parameter function must be rejected" \
  || { grep -q "\[bounds1.params\]" "$out/s1.err" && pass "--emit-c-unit: compileUnit's rejection is reported" || fail "--emit-c-unit rejection: $(head -3 "$out/s1.err")"; }
"$cc" --emit-c-unit="$s1/reject/float.c" -o "$out/float.s" 2>"$out/s1.err" && fail "--emit-c-unit: float.c must be rejected" \
  || { grep -q "\[slice1.type\]" "$out/s1.err" && pass "--emit-c-unit: an intake rejection is reported" || fail "--emit-c-unit intake rejection: $(head -3 "$out/s1.err")"; }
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
"$cc" -fsyntax-only -DT=int -DBAD -UBAD -I"$out/inc" "$out/d.c" 2>/dev/null && pass "slice1: -D, -U and -I reach the frontend" || fail "slice1: -D/-U/-I"
"$cc" -fsyntax-only -DT=int "$out/d.c" 2>/dev/null && fail "slice1: without -I the header must not be found" || pass "slice1: the header needs the -I path"
"$cc" -fsyntax-only -D T=double -I "$out/inc" "$out/d.c" 2>/dev/null && fail "slice1: -D T=double must be rejected" || pass "slice1: a -D that leaves the slice is rejected"
printf '#define T int\n' > "$out/inc.h"
"$cc" -fsyntax-only -include "$out/inc.h" -I"$out/inc" "$out/d.c" 2>/dev/null && pass "slice1: -include reaches the frontend" || fail "slice1: -include"
# Options and inputs the frontend path does not take are refused, not dropped.
"$cc" -fsyntax-only -isystem "$out" "$s1/accept/control.c" 2>"$out/s1.err" && fail "slice1: -isystem must be refused" \
  || { grep -q "not supported with C input" "$out/s1.err" && pass "slice1: unsupported preprocessor option refused" || fail "slice1: -isystem message"; }
"$cc" -fsyntax-only -std=c99 "$s1/accept/control.c" 2>/dev/null && fail "slice1: -std=c99 must be refused" || pass "slice1: dialect the frontend lacks refused"
"$cc" -fsyntax-only -std=c11 "$s1/accept/control.c" && pass "slice1: -std=c11 accepted" || fail "slice1: -std=c11"
cp "$s1/accept/control.c" "$out/pre.i"
"$cc" -c "$out/pre.i" -o "$out/pre.o" 2>"$out/s1.err" && fail "slice1: .i input must be refused" \
  || { grep -q "preprocessed (.i) input is not supported" "$out/s1.err" && pass "slice1: .i input refused" || fail "slice1: .i message"; }
# PR 10's first review: with -fsyntax-only a .i input beside a .c one is
# refused too, not dropped unchecked.
printf 'int f(void) { return 1 +; }\n' > "$out/bad.i"
"$cc" -fsyntax-only "$s1/accept/control.c" "$out/bad.i" 2>"$out/s1.err" && fail "slice1: -fsyntax-only with a .i input must fail" \
  || { grep -q "bad.i: preprocessed (.i) input is not supported" "$out/s1.err" && pass "slice1: -fsyntax-only refuses a .i input beside a .c one" \
       || fail "slice1: -fsyntax-only .i message: $(head -3 "$out/s1.err")"; }
# -Werror cannot be applied by the frontend, so it is refused with C input.
printf '#warning w\nint x;\n' > "$out/warn.c"
"$cc" -fsyntax-only -Werror "$out/warn.c" 2>"$out/s1.err" && fail "slice1: -Werror with #warning must fail" \
  || { grep -q "'-Werror' is not supported with C input" "$out/s1.err" && pass "slice1: -Werror refused with C input" \
       || fail "slice1: -Werror message: $(head -3 "$out/s1.err")"; }
"$cc" -fsyntax-only -Werror=unused "$s1/accept/control.c" 2>/dev/null && fail "slice1: -Werror= must be refused" \
  || pass "slice1: -Werror= refused with C input"
# Milestone 5: -pthread with C input is GCC's -D_REENTRANT, before the
# command line's -D and -U (so -pthread -U_REENTRANT leaves it undefined),
# and -lpthread at the link: the program's exit status is gcc's.
printf '#ifdef _REENTRANT\nint main(void) { return _REENTRANT + 40; }\n#else\nint main(void) { return 7; }\n#endif\n' > "$out/pth.c"
for pa in "-pthread" "-pthread -U_REENTRANT" "-U_REENTRANT -pthread" "-pthread -D_REENTRANT=3" ""; do
  # shellcheck disable=SC2086
  if gcc $pa "$out/pth.c" -o "$out/pth-gcc" 2>/dev/null && "$cc" $pa "$out/pth.c" -o "$out/pth-lean" 2>"$out/s1.err"; then
    "$out/pth-gcc"; grc=$?; "$out/pth-lean"; lrc=$?
    [ "$grc" -eq "$lrc" ] && pass "slice1: C with '$pa' preprocesses as gcc's (_REENTRANT: exit $lrc)" \
      || fail "slice1: C with '$pa': exit $lrc, gcc's $grc"
  else fail "slice1: C with '$pa' does not build: $(head -3 "$out/s1.err")"; fi
done
# Where the driver host-preprocesses C (a dependency file, -save-temps),
# the frontend still checks the C source itself: a rejected program is
# reported as such, and no dependency file is published.
mkdir -p "$out/mdc"; cp "$s1/reject/float.c" "$out/mdc/"
if (cd "$out/mdc" && "$cc" -c -MD float.c 2>"$out/s1.err"); then fail "slice1: -c -MD on a rejected program must fail"
else grep -q "\[slice1.type\]" "$out/s1.err" && [ ! -e "$out/mdc/float.d" ] && [ ! -e "$out/mdc/float.o" ] \
  && pass "slice1: -c -MD reports the slice rejection, publishes nothing" || fail "slice1: -c -MD: $(head -3 "$out/s1.err")"; fi
if (cd "$out/mdc" && "$cc" -c -save-temps float.c 2>"$out/s1.err"); then fail "slice1: -c -save-temps on a rejected program must fail"
else grep -q "\[slice1.type\]" "$out/s1.err" && [ -s "$out/mdc/float.i" ] \
  && pass "slice1: -c -save-temps keeps the .i and reports the slice rejection" || fail "slice1: -c -save-temps: $(head -3 "$out/s1.err")"; fi
cp "$s1/accept/control.c" "$out/mdc/"
if (cd "$out/mdc" && "$cc" -c -MD control.c 2>"$out/s1.err") && [ -s "$out/mdc/control.o" ] && grep -q "^control.o: control.c" "$out/mdc/control.d"; then
  pass "slice1: -c -MD of an in-slice program writes the object and publishes the dependency file"
else fail "slice1: -c -MD in slice: $(head -3 "$out/s1.err")"; fi
# An option the frontend does not take is refused with -c too.
"$cc" -c -isystem "$out" "$s1/accept/control.c" -o "$out/is.o" 2>"$out/s1.err" && fail "slice1: -c -isystem must be refused" \
  || { grep -q "not supported with C input" "$out/s1.err" && [ ! -e "$out/is.o" ] && pass "slice1: -c with an unsupported preprocessor option refused" \
       || fail "slice1: -c -isystem message: $(head -3 "$out/s1.err")"; }
# -fsyntax-only writes nothing, so outputs it would owe are refused.
"$cc" -fsyntax-only -MD "$s1/accept/control.c" 2>"$out/s1.err" && fail "slice1: -fsyntax-only -MD must be refused" \
  || { grep -q "'-MD' is not supported with -fsyntax-only" "$out/s1.err" && pass "slice1: -fsyntax-only -MD refused" \
       || fail "slice1: -fsyntax-only -MD message: $(head -3 "$out/s1.err")"; }
"$cc" -fsyntax-only -save-temps "$s1/accept/control.c" 2>"$out/s1.err" && fail "slice1: -fsyntax-only -save-temps must be refused" \
  || { grep -q "'-save-temps' is not supported with -fsyntax-only" "$out/s1.err" && pass "slice1: -fsyntax-only -save-temps refused" \
       || fail "slice1: -fsyntax-only -save-temps message: $(head -3 "$out/s1.err")"; }
# Codex review of PR 15, round 1: the frontend's force-included feature
# header redefines __has_builtin and the like after the command line, so a
# -D or -U of them is refused rather than silently overridden.
printf '#if __has_builtin(__builtin_expect)\nint f(void) { return 0; }\n#endif\n' > "$out/hb.c"
"$cc" -fsyntax-only "$out/hb.c" && pass "slice1: __has_builtin answers for the frontend" || fail "slice1: __has_builtin"
for d in "-D__has_builtin(x)=0" "-U__has_feature" "-D__has_extension(x)=1" "-D__lean_cfront_has_builtin___builtin_expect=0"; do
  "$cc" -fsyntax-only "$d" "$out/hb.c" 2>"$out/s1.err" && fail "slice1: $d must be refused" \
    || { grep -q "lean-c-frontend defines '.*' itself" "$out/s1.err" && pass "slice1: $d refused" \
         || fail "slice1: $d message: $(head -3 "$out/s1.err")"; }
done
"$cc" -fsyntax-only -U __has_builtin "$out/hb.c" 2>"$out/s1.err" && fail "slice1: separate -U __has_builtin must be refused" \
  || { grep -q "'-U __has_builtin' is not supported" "$out/s1.err" && pass "slice1: separate -U __has_builtin refused" \
       || fail "slice1: separate -U message: $(head -3 "$out/s1.err")"; }
# Same round: an unused helper of <math.h> is removed (accept/mathh.c), but
# a used one is kept and checked: fpclassify's double helper is reported.
"$cc" -fsyntax-only "$s1/reject/fpclassify.c" 2>"$out/s1.err" && fail "slice1: fpclassify must be rejected" \
  || { grep -q "'__lean_cfront_fpclassify' has type 'double'" "$out/s1.err" && pass "slice1: a used <math.h> helper is checked" \
       || fail "slice1: fpclassify helper: $(head -3 "$out/s1.err")"; }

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

# --- The linked-image check end to end (tests/link-image.sh).
"$root/tests/link-image.sh" > "$out/link-image.log" 2>&1; lrc=$?
grep -E '^(PASS|FAIL) ' "$out/link-image.log"
passes=$((passes + $(grep -c '^PASS ' "$out/link-image.log")))
fails=$((fails + $(grep -c '^FAIL ' "$out/link-image.log")))
if [ "$lrc" -ne 0 ] && ! grep -q '^FAIL ' "$out/link-image.log"; then
  fail "link-image tests exited $lrc: $(tail -3 "$out/link-image.log")"; fi

# --- The emission smoke test (tests/emit/smoke.sh: the hand-built Mx
#     unit printed, assembled by GNU as, its instruction boundaries
#     compared with objdump's, linked with a C driver and run); skipped
#     without GNU as, objdump or gcc (PR 21's first review).
if command -v as > /dev/null && as --version 2>/dev/null | has "GNU assembler" \
   && command -v objdump > /dev/null && command -v gcc > /dev/null; then
  if "$root/tests/emit/smoke.sh" > "$out/emit-smoke.log" 2>&1; then pass "emit smoke: $(tail -1 "$out/emit-smoke.log")"
  else fail "emit smoke (tests/emit/smoke.sh): $(tail -3 "$out/emit-smoke.log")"; fi
else echo "SKIP emit smoke: needs GNU as, objdump and gcc"; fi

# --- The benchmark scripts (offline; tests/bench-smoke.sh).
"$root/tests/bench-smoke.sh" > "$out/bench-smoke.log" 2>&1; brc=$?
grep -E '^(PASS|FAIL|SKIP) ' "$out/bench-smoke.log"
passes=$((passes + $(grep -c '^PASS ' "$out/bench-smoke.log")))
fails=$((fails + $(grep -c '^FAIL ' "$out/bench-smoke.log")))
if [ "$brc" -ne 0 ] && ! grep -q '^FAIL ' "$out/bench-smoke.log"; then
  fail "bench smoke tests exited $brc: $(tail -3 "$out/bench-smoke.log")"; fi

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

# --- The differential and ABI harnesses, quick modes (docs/TESTING.md):
#     self-tests against gcc and injected faults, and the compiler under
#     test once it compiles C.
for h in difftest abi; do
  "$root/tests/$h/quick.sh" > "$out/$h-quick.log" 2>&1; hrc=$?
  grep -E '^(PASS|FAIL|SKIP) ' "$out/$h-quick.log"
  passes=$((passes + $(grep -c '^PASS ' "$out/$h-quick.log")))
  fails=$((fails + $(grep -c '^FAIL ' "$out/$h-quick.log")))
  if [ "$hrc" -ne 0 ] && ! grep -q '^FAIL ' "$out/$h-quick.log"; then
    fail "$h quick mode exited $hrc: $(tail -3 "$out/$h-quick.log")"; fi
done

echo "---"; echo "$passes passed, $fails failed"
[ "$fails" -eq 0 ]
