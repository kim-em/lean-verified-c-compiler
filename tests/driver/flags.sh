#!/usr/bin/env bash
# Driver behaviour against the host gcc, flag family by flag family
# (docs/DRIVER.md). This checks argument parsing and pass-through, and,
# for the code-generation settings, the verified backend's refusals and
# its no-op settings (the assembly unchanged, its sections, its probed
# frame growth); otherwise not code generation: wherever lean-cc hands a step to the host toolchain (the
# user's assembly, preprocessing of assembly and its dependency files,
# linking; compiled C's dependency file is lean-cc's own, from the
# frontend's preprocessing, compared with gcc's where both read the same
# files),
# lean-cc and gcc are run with the same arguments (gcc with -M and -MD for
# -MM and -MMD, which lean-cc reads so; where units share a dependency
# file, lean-cc's is compared with gcc's rule for each unit alone) in the
# same directory,
# and their exit statuses (zero or not), their standard output and every
# file they leave behind must be identical. Flags lean-cc rejects are
# checked to be rejected with a diagnostic naming them, and to be accepted
# by gcc, so that each rejection is a deliberate one.
#
# The reference is gcc targeting baseline x86-64 (`-march=x86-64
# -mtune=generic`), the target lean-cc preprocesses and assembles for
# (docs/PROFILE.md, CPU features), whatever the host gcc's default -march.
#
# Usage: tests/driver/flags.sh LEAN-CC OUTDIR
set -uo pipefail
cc=$1; out=$2
rm -rf "$out"; mkdir -p "$out"
passes=0; fails=0
# The completion trailer tests/run.sh checks (#773): each result line adds
# a byte to this file (from a subshell too), and the last line printed is
# "flags: N results", N the number of result lines (each one line: a
# message's newlines become spaces).
# Absolute (the harness may cd), and resolved before the counter is opened
# (an unresolved OUTDIR is the failure, not a counter at /.results.count).
# A newline in it is refused (command substitution would drop a trailing one).
case $out in *$'\n'*) echo "FAIL refusing an output directory with a newline"; exit 2 ;; esac
rdir=$(CDPATH= cd -- "$out" && pwd) && [ -d "$rdir" ] || { echo "FAIL cannot create or resolve the output directory $out"; exit 2; }
results="$rdir/.results.count"; : > "$results" || { echo "FAIL cannot create $results"; exit 2; }
# tally: one byte for a result; a counter that cannot be written is a
# failure, reported (the trailer then disagrees with the result lines).
tally() { printf . >> "$results" || { fails=$((fails+1)); echo "FAIL the result counter $results cannot be written"; }; }
pass() { tally; passes=$((passes+1)); printf 'PASS %s\n' "${1//$'\n'/ }"; }
fail() { tally; fails=$((fails+1)); printf 'FAIL %s\n' "${1//$'\n'/ }"; }
skip() { tally; printf 'SKIP %s\n' "${1//$'\n'/ }"; }
# has GREP-ARGS: grep -q of standard input that reads all of it (#58).
# Under pipefail, `PRODUCER | grep -q` fails with the producer's SIGPIPE
# (exit 141) when grep stops at a match while the producer still writes.
has() { local r; grep -q "$@"; r=$?; cat > /dev/null; return $r; }
base=(-march=x86-64 -mtune=generic)

# --- The template directory every comparison starts from.
tmpl="$out/tmpl"; mkdir -p "$tmpl/sub" "$tmpl/inc"
cat > "$tmpl/main.S" <<'EOF'
#include "hdr.h"
	.text
	.globl main
main:
	subq $8, %rsp
	call f
	movl $RESULT, %eax
	addq $8, %rsp
	ret
	.section .note.GNU-stack,"",@progbits
EOF
printf '#define RESULT 0\n' > "$tmpl/hdr.h"
printf '\t.text\n\t.globl f\nf:\n\tret\n\t.section .note.GNU-stack,"",@progbits\n' > "$tmpl/f.s"
printf '#include "my hdr.h"\n\t.text\n' > "$tmpl/odd name.S"
printf '#define ODD 1\n' > "$tmpl/my hdr.h"
printf '#include <inc.h>\n#include "missing.h"\n\t.text\n' > "$tmpl/mg.S"
printf '#define INC 1\n' > "$tmpl/inc/inc.h"
printf '#warning probe\n\t.text\n' > "$tmpl/warn.S"
printf '#include "hdr.h"\nint x = RESULT + 41;\n' > "$tmpl/t.c"
printf 'int fa(int v) { return v + 1; }\n' > "$tmpl/a.c"
printf '/* c */ X Y __FILE__ __OPTIMIZE__\n' > "$tmpl/macros.S"
cp "$tmpl/f.s" "$tmpl/notes.txt"
printf '{ global: *; };\n' > "$tmpl/vers.map"
# A program in one input (links alone).
printf '#define RET 0\n\t.text\n\t.globl main\nmain:\n\tmovl $RET, %%eax\n\tret\n\t.section .note.GNU-stack,"",@progbits\n' > "$tmpl/solo.S"
(cd "$tmpl" && gcc -c f.s -o lib.o && ar rcs libfx.a lib.o) || { fail "cannot build the template"; exit 1; }
work="$out/work"

# same_as_gcc DESC ARGS...: run `gcc BASE ARGS` and `lean-cc ARGS` in the
# same fresh copy of the template (the same path, so that recorded
# directories agree), and compare exit status, stdout and the whole tree.
# gcc is given -M for the option -MM and -MD for -MMD (not for an operand
# of -MT, -MQ or -MF so spelled): lean-cc's -MM and -MMD list system
# headers too, a deliberate departure from GCC (docs/DRIVER.md,
# Dependency files).
same_as_gcc() {
  local desc=$1; shift
  local ga=() a op=0
  for a in "$@"; do
    if [ $op = 1 ]; then ga+=("$a"); op=0; continue; fi
    case $a in -MM) ga+=(-M) ;; -MMD) ga+=(-MD) ;; -MT|-MQ|-MF) ga+=("$a"); op=1 ;; *) ga+=("$a") ;; esac
  done
  rm -rf "$work" "$out/g" "$out/l"
  cp -a "$tmpl" "$work"; (cd "$work" && gcc "${base[@]}" "${ga[@]}" >"$out/g.stdout" 2>"$out/g.stderr" </dev/null); local rg=$?
  mv "$work" "$out/g"
  cp -a "$tmpl" "$work"; (cd "$work" && "$cc" "$@" >"$out/l.stdout" 2>"$out/l.stderr" </dev/null); local rl=$?
  mv "$work" "$out/l"
  if [ $((rg == 0)) -ne $((rl == 0)) ]; then
    fail "$desc (gcc exit $rg, lean-cc exit $rl: $(grep -m1 . "$out/l.stderr"))"
  elif ! diff -r "$out/g" "$out/l" >/dev/null; then
    fail "$desc (files differ: $(diff -rq "$out/g" "$out/l" 2>&1 | head -2 | tr '\n' ' '))"
  elif ! cmp -s "$out/g.stdout" "$out/l.stdout"; then
    fail "$desc (standard output differs)"
  else pass "$desc"; fi
}

# rejected FLAG... : lean-cc refuses the flag, naming it, and produces
# nothing; gcc accepts the same flag (so the refusal is deliberate), at
# the stage the flag is for: an assembly for -Wa/-Xassembler, a link for
# -Wl/-Xlinker and the link flags, else preprocessing. With KIND set,
# gcc's output at that stage must be of that kind (`file` output), which
# is what the flag selects: for example an ELF32 object for -Wa,-32; with
# NOKIND set, it must not say that (a static PIE has no interpreter).
rejected() {
  rm -rf "$work"; cp -a "$tmpl" "$work"
  local ctl
  case $1 in
    -Wa,*|-Xassembler) ctl=(-c f.s -o ctl.o) ;;
    -Wl,*|-Xlinker) ctl=(-nostartfiles f.s -o ctl.o) ;;
    # A link without the C library (the host may have no static one).
    -static-pie) ctl=(-nostdlib f.s -Wl,-e,f -o ctl.o) ;;
    *) ctl=(-E -x c /dev/null -o /dev/null) ;;
  esac
  if (cd "$work" && "$cc" "$@" -c f.s -o rej.o 2>"$out/rej.err"); then
    fail "rejects $*: lean-cc accepted it"
  elif ! grep -qF -- "'$1" "$out/rej.err"; then
    fail "rejects $*: diagnostic does not name the flag: $(head -1 "$out/rej.err")"
  elif [ -e "$work/rej.o" ]; then fail "rejects $*: an output was written"
  elif ! (cd "$work" && gcc "$@" "${ctl[@]}" >/dev/null 2>&1); then
    fail "rejects $*: gcc rejects it too at its stage, so the test proves nothing"
  elif [ -n "${KIND:-}" ] && ! file -b "$work/ctl.o" | has -- "$KIND"; then
    fail "rejects $*: with gcc it does not give $KIND ($(file -b "$work/ctl.o" | cut -c1-40))"
  elif [ -n "${NOKIND:-}" ] && file -b "$work/ctl.o" | has -- "$NOKIND"; then
    fail "rejects $*: with gcc its output has $NOKIND ($(file -b "$work/ctl.o" | cut -c1-60))"
  else pass "rejects $* ($(sed -e "s/^lean-cc: '[^']*' is not supported: //" -e 's/^lean-cc: //' "$out/rej.err" | head -1 | cut -c1-60)...)${KIND:+ (gcc: $KIND)}"; fi
}

# macros_as_gcc FLAG...: the flags reach the host preprocessor: the
# predefined macros are gcc's under the same flags.
macros_as_gcc() { same_as_gcc "macros: $*" -E -dM "$@" -x assembler-with-cpp /dev/null; }

echo "# warnings"
for f in -Wall -Wextra -Werror -Wno-unused -Werror=format -Wformat=2 -Wpedantic -pedantic \
         -pedantic-errors -w -Wno-error -Wno-bogus-option -fdiagnostics-color=never \
         -fmax-errors=3 -fno-diagnostics-show-caret -fmessage-length=0; do
  macros_as_gcc "$f"
done
same_as_gcc "-Wbogus is an error, as in gcc" -E -Wbogus-option macros.S
same_as_gcc "-Werror makes #warning fail (configure -Werror probes)" -E -Werror warn.S
same_as_gcc "-Werror -Wno-error=cpp" -E -Werror -Wno-error=cpp warn.S
same_as_gcc "-w silences #warning" -E -w warn.S
# The warning goes to standard error, which same_as_gcc does not compare:
# check that it is there without -w and gone with it, for both compilers.
rm -rf "$work"; cp -a "$tmpl" "$work"
for c in gcc lean; do
  if [ $c = gcc ]; then run=(gcc "${base[@]}"); else run=("$cc"); fi
  (cd "$work" && "${run[@]}" -E warn.S >/dev/null 2>"$out/w0-$c.err")
  (cd "$work" && "${run[@]}" -E -w warn.S >/dev/null 2>"$out/w1-$c.err")
done
if grep -q "#warning probe" "$out/w0-gcc.err" && grep -q "#warning probe" "$out/w0-lean.err" \
   && ! grep -q "probe" "$out/w1-gcc.err" && ! grep -q "probe" "$out/w1-lean.err"; then
  pass "-w removes the #warning diagnostic from standard error, as in gcc"
else fail "-w: the #warning diagnostic is not removed as in gcc"; fi

echo "# optimisation"
for f in -O -O0 -O1 -O2 -O3 -Os -Og "-O2 -O0" -funroll-loops -fno-tree-vectorize \
         -finline-limit=100 --param=max-inline-insns-single=10 "--param max-unroll-times=4" \
         -fno-inline -fomit-frame-pointer -fno-omit-frame-pointer -fno-strict-aliasing; do
  # shellcheck disable=SC2086
  macros_as_gcc $f
done
rejected -Ofast
rejected -ffast-math
rejected -fno-math-errno
rejected -funsafe-math-optimizations
# The profile: requested less defined semantics, compiled under the stricter
# choice it refines (docs/DRIVER.md, *The profile*).
for f in -fstrict-aliasing -ffp-contract=on -ffp-contract=fast -ffinite-loops -fno-finite-loops; do
  macros_as_gcc "$f"
done

echo "# debug information"
for f in -g -g0 -g1 -g3 -ggdb -gdwarf-4 -gdwarf-5 "-g -gno-column-info"; do
  # shellcheck disable=SC2086
  same_as_gcc "assembly with $f" -c $f main.S -o m.o
done
rejected -gsplit-dwarf

echo "# code generation (-f)"
for f in -fpie -fPIE -fpic -fPIC -fno-pie -fno-PIE -fno-pic -fno-PIC -ffunction-sections -fdata-sections \
         -fvisibility=hidden -fvisibility=default -fno-common -fcommon -fno-builtin -fno-builtin-memcpy \
         -ffreestanding -fno-plt -fno-semantic-interposition -fasynchronous-unwind-tables \
         -fno-asynchronous-unwind-tables -fexceptions -fno-ident -ffile-prefix-map=/a=/b \
         -fdebug-prefix-map=/a=/b -fmacro-prefix-map=/a=/b -fno-stack-protector \
         -fcf-protection=none -fno-stack-clash-protection -fstack-clash-protection -fsigned-char -ffp-contract=off \
         -fexcess-precision=standard -fno-fast-math -fmath-errno -fstrict-overflow -fwrapv-pointer; do
  case $f in -fwrapv-pointer) continue ;; esac
  macros_as_gcc "$f"
done
# The eight code-model flags are one family, the last winning, as in gcc:
# mixed PIC and PIE flags in both orders, and each cancellation.
for f in "-fPIC -fpie" "-fpie -fPIC" "-fPIE -fpic" "-fpic -fPIE" "-fPIC -fno-PIC" "-fpic -fno-PIE" \
         "-fPIC -fno-pic" "-fpic -fno-pie" "-fno-pic -fPIC" "-fpie -fno-PIC" "-fPIC -fpic" "-fpic -fPIC"; do
  # shellcheck disable=SC2086
  macros_as_gcc $f
done
same_as_gcc "-ffile-prefix-map reaches the assembler's debug info" -c -g -ffile-prefix-map="$work"=/src main.S -o m.o
for f in -fwrapv -ftrapv -fno-strict-overflow -fwrapv-pointer -funsigned-char -fshort-enums \
         -fshort-wchar -fpack-struct -fno-delete-null-pointer-checks -fgnu89-inline \
         -fms-extensions -fopenmp -fstack-protector -fstack-protector-strong \
         -fstack-protector-all -fcf-protection -fcf-protection=full \
         -fsanitize=address -fsanitize=undefined -fprofile-arcs -fprofile-generate -pg --coverage \
         -finstrument-functions -ftls-model=initial-exec -fexec-charset=latin1 -frounding-math \
         -fsignaling-nans -fmerge-all-constants; do
  case $f in
    -pg|--coverage) ;;  # not single -f words; checked below
    *) rejected "$f" ;;
  esac
done
for f in -pg --coverage; do
  rm -rf "$work"; cp -a "$tmpl" "$work"
  (cd "$work" && "$cc" $f -c f.s -o x.o 2>/dev/null) && fail "rejects $f" || pass "rejects $f"
done
rm -rf "$work"; cp -a "$tmpl" "$work"
if (cd "$work" && "$cc" -fbogus-flag -c f.s -o x.o 2>"$out/e") ; then fail "unknown -f flag accepted"
elif grep -q "unsupported option '-fbogus-flag'" "$out/e" && ! gcc -fbogus-flag -E -x c /dev/null 2>/dev/null; then
  pass "unknown -f flag rejected (gcc rejects it too)"
else fail "unknown -f flag: $(head -1 "$out/e")"; fi

echo "# code-generation settings reach the backend"
# The settings are passed to the backend with each input; one it does not
# carry out is refused before anything runs, never accepted unseen
# (docs/DRIVER.md, Code-generation settings). C inputs go through the
# verified backend (compileUnit). (-g is carried out since D1b3a; -g3 is
# not: tests/debug/run.sh.)
for f in -fvisibility=protected -fvisibility=internal -g3 \
         -fno-plt -fno-omit-frame-pointer; do
  rm -rf "$work"; cp -a "$tmpl" "$work"
  # shellcheck disable=SC2086
  (cd "$work" && "$cc" $f -c a.c -o fx.o 2>"$out/cg.err"); r=$?
  if [ "$r" -eq 0 ]; then
    fail "$f with the verified backend: accepted although it is not carried out"
  elif [ "$r" -ne 1 ]; then fail "$f with the verified backend: exit $r, not 1 (a refusal): $(head -1 "$out/cg.err")"
  elif ! grep -qF -- "'${f%% *}' is not supported: the verified backend" "$out/cg.err"; then fail "$f with the verified backend: $(head -1 "$out/cg.err")"
  elif [ -e "$work/fx.o" ]; then fail "$f with the verified backend: an output was written"
  else pass "$f refused by the verified backend, which does not carry it out"; fi
done
# The unwind tables are always emitted (CFI, docs/TRUST.md): asking for
# them, or for unwinding through the frames, is honoured; asking for none
# is accepted, and they are emitted all the same.
for f in -O2 -fomit-frame-pointer -fpie -fno-pie -fno-builtin -fno-unwind-tables \
         -fvisibility=default -fvisibility=hidden -g0 -fno-asynchronous-unwind-tables -fno-ident -fplt \
         -funwind-tables -fasynchronous-unwind-tables -fexceptions \
         -ffunction-sections -fdata-sections -fstack-clash-protection -O3; do
  rm -rf "$work"; cp -a "$tmpl" "$work"
  (cd "$work" && "$cc" "$f" -c a.c -o fx.o 2>"$out/cg.err") && [ -s "$work/fx.o" ] \
    && pass "$f accepted by the verified backend (emission tested elsewhere)" || fail "$f with the verified backend: $(head -1 "$out/cg.err")"
done

# Honoured as no-ops, so the assembly is the same as without them (for
# -fstack-clash-protection, the assembly before its unit note, which
# names the setting):
# -ffunction-sections and -fdata-sections (layout requests: at most one
# section of each kind per unit, docs/DRIVER.md), each alone and
# together, on a unit of several functions and objects of every section
# kind; -fstack-clash-protection and -fno-stack-clash-protection (every
# frame is probed whatever the setting, and the flag's guarantee is
# compile_stackFrontier), on a frame that grows in several probed steps, which
# both keep; and -O3 alone, whose code is -O2's (both select the optional rules; the unit note names the level), on a unit with a loop
# and calls.
rm -rf "$work"; cp -a "$tmpl" "$work"
cat > "$work/lay.c" <<'EOF'
int g1 = 1;
int g2 = 2;
int *gp = &g1;
static int s1;
static int s2;
static const int tbl[3] = {4, 5, 6};
static const int tbl2[3] = {7, 8, 9};
static int helper(int v) { s2 += v; return v * g2 + s1 + s2 + tbl[v & 1] + tbl2[v & 1]; }
int fa(int v) { return v + 1; }
int loop(int n) { int s = 0; for (int i = 0; i < n; i++) s += helper(i); return s + g1; }
int big(int i) {
  int a[3000];
  for (int k = 0; k < 3000; k++) a[k] = k;
  return a[i & 1023] + fa(i);
}
EOF
# probes_ok FILE: in every function, the prologue is a run of steps,
# each a decrement of %rsp by at most 4096 bytes followed at once by its
# probe; every ret follows at once an addq of exactly that total (and
# none of a frameless one); no other instruction writes %rsp, push and
# pop included (a call's own push aside); and big's frame takes two
# full steps and covers its 12000-byte array.
probes_ok() {
  python3 -I - "$1" <<'PY'
import re, sys
# The CFI directives (docs/TRUST.md, *Call frame information*) put no
# bytes in the code: the probes are checked on the instructions alone.
ls = [l for l in open(sys.argv[1]).read().split("\n") if not l.startswith("\t.cfi_")]
step = re.compile(r"\tsubq \$(\d+), %rsp")
restore = re.compile(r"\taddq \$(\d+), %rsp")
probe = "\tcmpb $0, (%rsp)"
writes = re.compile(r"\t([a-z]+ [^#]*, %rsp|push[a-z]* .*|pop[a-z]* .*|leave|enter .*)")
label = re.compile(r"[A-Za-z_][A-Za-z0-9_.]*:")
frames, cur, i = {}, None, 0
while i < len(ls):
    l = ls[i]
    if label.fullmatch(l):
        cur, i = l[:-1], i + 1
        frames[cur] = []
        while i + 1 < len(ls) and step.fullmatch(ls[i]) and ls[i + 1] == probe:
            n = int(step.fullmatch(ls[i])[1])
            if n > 4096: sys.exit(1)
            frames[cur].append(n); i += 2
        continue
    if re.fullmatch(r"\.Lv\w*_end:", l): cur = None
    elif l == "\tret":
        total = sum(frames.get(cur, [])) if cur else 0
        m = restore.fullmatch(ls[i - 1])
        if cur is None or (total and not (m and int(m[1]) == total)) or (not total and m): sys.exit(1)
    elif writes.fullmatch(l):
        m = restore.fullmatch(l)
        if cur is None or not m or ls[i + 1] != "\tret": sys.exit(1)
    i += 1
big = frames.get("big", [])
sys.exit(0 if big.count(4096) >= 2 and sum(big) >= 12000 else 1)
PY
}
# sections_ok OBJECT: the assembled object's text and data sections are
# exactly one of each kind the unit populates (two live objects of each
# data kind), whatever directive spelled them, and each function and
# object symbol is in the section of its kind.
sections_ok() {
  LC_ALL=C python3 -I - "$1" <<'PY'
import os, subprocess, sys
run = lambda *a: subprocess.run(["readelf", *a, sys.argv[1]], capture_output=True, text=True, check=True).stdout
secs = {}
for l in run("-SW").split("\n"):
    l = l.strip().replace("[ ", "[")
    if l.startswith("[") and "]" in l:
        k, rest = l[1:].split("]", 1)
        if k.strip().isdigit(): secs[int(k)] = rest.split()[0]
kinds = sorted(n for n in secs.values() if n.split(".")[1:2] and n.split(".")[1] in ("text", "rodata", "data", "bss"))
if kinds != [".bss", ".data", ".rodata", ".text"]: sys.exit("its text and data sections are %s" % kinds)
want = {"helper": ".text", "fa": ".text", "loop": ".text", "big": ".text", "g1": ".data", "g2": ".data", "gp": ".data",
        "s1": ".bss", "s2": ".bss", "tbl": ".rodata", "tbl2": ".rodata"}
got = {}
for l in run("-sW").split("\n"):
    f = l.split()
    if len(f) >= 8 and f[3] in ("FUNC", "OBJECT") and f[6].isdigit():
        got[f[7].rsplit(".", 1)[-1]] = secs.get(int(f[6]))
if got != want:
    sys.exit("symbols in other sections: %s" % sorted((k, got.get(k)) for k in set(got) | set(want) if got.get(k) != want.get(k)))
PY
}
# code_of OBJECT OUT: its machine code and data, with their relocations
# (objdump -d -r and -s of the four sections), without the file name,
# then the four sections' headers (name, type, size, flags, alignment),
# then every relocation (readelf -rW: its section, offset, type, symbol
# and addend), into OUT; fails if either tool does.
code_of() {
  LC_ALL=C objdump -d -r -s -j .text -j .rodata -j .data -j .bss "$1" > "$2.raw" \
    && tail -n +3 "$2.raw" > "$2" && LC_ALL=C readelf -SW "$1" > "$2.sh" \
    && sed 's/^ *\[ *[0-9]*\] //' "$2.sh" | awk '$1 ~ /^\.(text|rodata|data|bss)$/ {print $1, $2, $5, $7, $(NF)}' >> "$2" \
    && [ "$(grep -cE '^\.(text|rodata|data|bss) ' "$2")" = 4 ] \
    && LC_ALL=C readelf -rW "$1" > "$2.rel" \
    && awk '/^Relocation section/ {print $3; next} NF >= 5 && $1 ~ /^[0-9a-f]+$/ {print $1, $3, $5, $6, $7}' "$2.rel" >> "$2" \
    && has '^.\.rela\.data.$' < "$2"
}
# note_fields OBJ: the fields of OBJ's one vcc-unit-9 descriptor (the
# NUL-terminated fields of Record.encode), one repr per line, read from
# the ELF note's exact descriptor bytes (its descsz) in the one
# .note.vcc.unit section, of the notes whose owner is VCC and whose type
# is the unit note's (1, UnitRecord.noteType); it fails unless exactly
# one such descriptor is of that format, ends with a NUL and has exactly
# 19 fields, the argument count (field 17) and the debug prefix maps'
# count among them, beside the arguments and the maps those declare.
note_fields() {
  python3 -I -c 'import struct, sys
b = open(sys.argv[1], "rb").read()
assert b[:4] == b"\x7fELF" and b[4] == 2 and b[5] == 1
shoff, = struct.unpack_from("<Q", b, 0x28)
shentsize, shnum, shstrndx = struct.unpack_from("<HHH", b, 0x3a)
sh = [struct.unpack_from("<IIQQQQ", b, shoff + k * shentsize) for k in range(shnum)]
strs = sh[shstrndx][4]
def name(h): return b[strs + h[0]:b.index(b"\0", strs + h[0])]
secs = [h for h in sh if name(h) == b".note.vcc.unit"]
assert len(secs) == 1
sec = b[secs[0][4]:secs[0][4] + secs[0][5]]
assert len(sec) == secs[0][5]
descs = []
off = 0
while off < len(sec):
    assert off + 12 <= len(sec)
    namesz, descsz, ty = struct.unpack_from("<III", sec, off)
    d = off + 12 + (namesz + 3) // 4 * 4
    assert d + descsz <= len(sec)
    if sec[off + 12:off + 12 + namesz] == b"VCC\0" and ty == 1:
        descs.append(sec[d:d + descsz])
    off = d + (descsz + 3) // 4 * 4
descs = [d for d in descs if d.startswith(b"vcc-unit-9\0")]
assert len(descs) == 1 and descs[0].endswith(b"\0")
fs = descs[0][:-1].split(b"\0")
assert len(fs) >= 19 and len(fs) == 19 + int(fs[17]) + 2 * int(fs[18 + int(fs[17])])
print("\n".join(repr(f) for f in fs))' "$1"
}
# note_field OBJ K: field K of that descriptor (10 the optimisation level,
# 12 the stack-clash setting); it fails as note_fields does.
note_field() {
  local fs
  fs=$(note_fields "$1") || return 1
  python3 -I -c 'import ast, sys
v = ast.literal_eval(sys.stdin.read().split("\n")[int(sys.argv[1])])
assert b"\n" not in v  # a trailing newline would be lost to the caller
print(v.decode())' "$2" <<< "$fs"
}
# note_level OBJ: its note's optimisation level (field 10).
note_level() { note_field "$1" 10; }
# image_levels IMG: the trailing-array level (field 7) of each unit note
# in IMG's .note.vcc.unit, in order, space-separated.
image_levels() {
  python3 -I -c 'import struct, sys
b = open(sys.argv[1], "rb").read()
assert b[:4] == b"\x7fELF" and b[4] == 2 and b[5] == 1
shoff, = struct.unpack_from("<Q", b, 0x28)
shentsize, shnum, shstrndx = struct.unpack_from("<HHH", b, 0x3a)
sh = [struct.unpack_from("<IIQQQQ", b, shoff + k * shentsize) for k in range(shnum)]
strs = sh[shstrndx][4]
secs = [h for h in sh if b[strs + h[0]:b.index(b"\0", strs + h[0])] == b".note.vcc.unit"]
assert len(secs) == 1
off, end, out = secs[0][4], secs[0][4] + secs[0][5], []
while off < end:
    nz, dz, ty = struct.unpack_from("<III", b, off)
    d = off + 12 + ((nz + 3) & ~3)
    fs = b[d:d + dz].split(b"\0")
    assert b[off + 12:off + 12 + nz] == b"VCC\0" and ty == 1 and fs[0] == b"vcc-unit-9"
    out.append(fs[7].decode())
    off = d + ((dz + 3) & ~3)
print(" ".join(out))' "$1"
}
nop_ok=1; nop_err=
if ! (cd "$work" && "$cc" -O2 -S lay.c -o base.s) 2>"$out/cg.err"; then nop_ok=0; nop_err="the baseline: $(head -1 "$out/cg.err")"
elif ! probes_ok "$work/base.s"; then nop_ok=0; nop_err="the baseline's frames do not grow in probed steps of at most 4096 bytes"
elif ! (cd "$work" && "$cc" -O2 -c lay.c -o base.o) 2>"$out/cg.err"; then nop_ok=0; nop_err="the baseline object: $(head -1 "$out/cg.err")"
elif ! sections_ok "$work/base.o" 2>"$out/cg.err"; then nop_ok=0; nop_err="the baseline object: $(tail -1 "$out/cg.err")"
elif ! code_of "$work/base.o" "$work/base.code"; then nop_ok=0; nop_err="cannot dump the baseline object (objdump, readelf), or it has no .rela.data"
elif [ "$(note_level "$work/base.o" 2>/dev/null)" != O2 ]; then nop_ok=0; nop_err="the baseline object's unit note does not name O2 (field 10)"
elif ! f11=$(note_field "$work/base.o" 12 2>/dev/null) || [ -n "$f11" ]; then nop_ok=0; nop_err="the baseline object's unit note cannot be read, or names a stack-clash setting (field 12)"
elif ! as -o "$work/base-s.o" "$work/base.s" 2>"$out/cg.err" || [ "$(note_level "$work/base-s.o" 2>/dev/null)" != O2 ]; then nop_ok=0; nop_err="the baseline -S text's unit note (assembled) does not name O2 (field 10)"
else
  for v in "-O2 -ffunction-sections" "-O2 -fdata-sections" "-O2 -ffunction-sections -fdata-sections" \
           "-O2 -fstack-clash-protection" "-O2 -fno-stack-clash-protection" "-O3"; do
    rm -f "$work/v.s" "$work/v.o" "$work/v-s.o" "$work/v.code"
    # shellcheck disable=SC2086
    why=
    if ! (cd "$work" && "$cc" $v -S lay.c -o v.s && "$cc" $v -c lay.c -o v.o) 2>"$out/cg.err"; then why="a compile failed: $(head -1 "$out/cg.err")"
    elif [ ! -s "$work/v.s" ] || [ ! -s "$work/v.o" ]; then why="no assembly or no object"
    # -O3's unit record (the -S text's final .note.vcc.unit section) names
    # its own level, O3 (docs/DRIVER.md, *Checking separate links*), so
    # for it only the text before the note is compared, and the note must
    # name O3 (field 10 of the descriptor, in the -c object and in the
    # assembled -S text, the baseline's naming O2 in both); every other
    # variant is the same level, note and all, but for
    # -fstack-clash-protection's, whose note names it (field 12,
    # `stack-clash`; milestone 9's 7a), its text before the note the same.
    elif [ "$v" = "-O2 -fstack-clash-protection" ] && ! { cmp -s <(sed '/^\t\.section \.note\.vcc\.unit/,$d' "$work/base.s") <(sed '/^\t\.section \.note\.vcc\.unit/,$d' "$work/v.s") \
           && ! cmp -s "$work/base.s" "$work/v.s" && [ "$(note_field "$work/v.o" 12 2>/dev/null)" = stack-clash ] \
           && as -o "$work/v-s.o" "$work/v.s" 2>/dev/null && [ "$(note_field "$work/v-s.o" 12 2>/dev/null)" = stack-clash ]; }; then why="other assembly before the unit note (or the object's or the assembled -S text's note does not name stack-clash)"
    elif [ "$v" = -O3 ] && ! { cmp -s <(sed '/^\t\.section \.note\.vcc\.unit/,$d' "$work/base.s") <(sed '/^\t\.section \.note\.vcc\.unit/,$d' "$work/v.s") \
           && grep -qF '.section .note.vcc.unit' "$work/v.s" && ! cmp -s "$work/base.s" "$work/v.s" \
           && [ "$(note_level "$work/v.o" 2>/dev/null)" = O3 ] \
           && as -o "$work/v-s.o" "$work/v.s" 2>/dev/null && [ "$(note_level "$work/v-s.o" 2>/dev/null)" = O3 ]; }; then why="other assembly before the unit note (or no note, or the object's or the assembled -S text's note does not name O3)"
    elif [ "$v" != -O3 ] && [ "$v" != "-O2 -fstack-clash-protection" ] && ! cmp -s "$work/base.s" "$work/v.s"; then why="other assembly"
    elif ! sections_ok "$work/v.o" 2>"$out/cg.err"; then why="the section check: $(tail -1 "$out/cg.err")"
    elif ! code_of "$work/v.o" "$work/v.code"; then why="cannot dump its object, or it has no .rela.data"
    elif ! cmp -s "$work/base.code" "$work/v.code"; then why="other code, data, section headers or relocations"; fi
    [ -z "$why" ] || { nop_ok=0; nop_err="$nop_err [$v: $why]"; }
  done
fi
[ $nop_ok = 1 ] && pass "-ffunction-sections, -fdata-sections, -f[no-]stack-clash-protection and -O3 give -O2's assembly (-O3's unit note naming its level, -fstack-clash-protection's the setting; one section of each kind; every frame step probed)" \
  || fail "the no-op settings or -O3 change the assembly: $nop_err"
# The recorded stack-clash setting (milestone 9, 7a). These check that
# the setting is written (field 12, the last flag winning, nothing else
# in the note changed) and that a note naming it replays: through the
# checked link, a one-invocation link, --check-image from the records and
# with explicit --c-unit, and --emit-c-unit, each taking the flags. A
# static unit passes the gate either way, so these cannot tell a dropped
# gate call from a kept one: the gate's own tests are DriverTests'
# (dynAllocGate_*) and FrozenTests' (sharedVlaSrc).
note_desc() {  # OBJ: the descriptor's fields but field 12, one per line; it fails as note_fields does
  local fs
  fs=$(note_fields "$1") || return 1
  sed 13d <<< "$fs"
}
printf 'int main(void) { return 0; }\n' > "$work/scm.c"
rm -f "$work/scm.o" "$work/scm" "$work/scm0.o" "$work/scm1.o" "$work/scm2"
if (cd "$work" && "$cc" -fstack-clash-protection -c scm.c -o scm.o && "$cc" -fvcc-require-image-check scm.o -o scm \
      && "$cc" --check-image=scm && "$cc" --check-image=scm -fstack-clash-protection --c-unit=scm.c \
      && "$cc" -c scm.c -o scm0.o && "$cc" -fno-stack-clash-protection -fstack-clash-protection -fno-stack-clash-protection -c scm.c -o scm1.o \
      && "$cc" -fstack-clash-protection -fvcc-require-image-check scm.c -o scm2 && "$cc" --check-image=scm2 \
      && "$cc" --emit-c-unit=scm.c -fstack-clash-protection -o scm-e1.s && "$cc" --emit-c-unit=scm.c -fno-stack-clash-protection -o scm-e0.s \
      && cmp -s scm-e0.s scm-e1.s) > "$out/scm.log" 2>&1 \
   && [ "$(note_field "$work/scm.o" 12 2>/dev/null)" = stack-clash ] && f0=$(note_field "$work/scm0.o" 12 2>/dev/null) && [ -z "$f0" ] \
   && f1=$(note_field "$work/scm1.o" 12 2>/dev/null) && [ -z "$f1" ] \
   && d1=$(note_desc "$work/scm.o" 2>/dev/null) && d0=$(note_desc "$work/scm0.o" 2>/dev/null) && [ "$d1" = "$d0" ] \
   && [ "$(note_field "$work/scm2" 12 2>/dev/null)" = stack-clash ] \
   && (cd "$work" && "$cc" -fstack-clash-protection -S scm.c -o scm-S.s) 2>/dev/null \
   && cmp -s "$work/scm-e1.s" <(sed '/^\t\.section \.note\.vcc\.unit/,$d' "$work/scm-S.s" | sed '${/^$/d}') \
   && "$work/scm" && "$work/scm2"; then
  pass "-fstack-clash-protection: the note names it (field 12 alone, the last flag winning), and the checked link, a one-invocation link, --check-image (records and --c-unit) and --emit-c-unit take it"
else fail "-fstack-clash-protection recording and replay: $(tail -2 "$out/scm.log")"; fi
# Both spellings on the explicit-source route (a flag-off image, checked
# with -fno-stack-clash-protection), and a stack-clash flag without
# --c-unit refused (the frontend options apply to --c-unit only), as
# -fcommon and -fno-common are.
rm -f "$work/scm0"
if (cd "$work" && "$cc" -fvcc-require-image-check scm0.o -o scm0 && "$cc" --check-image=scm0 -fno-stack-clash-protection --c-unit=scm.c) > "$out/scm0.log" 2>&1; then
  pass "--check-image --c-unit takes -fno-stack-clash-protection"
else fail "--check-image --c-unit -fno-stack-clash-protection: $(tail -2 "$out/scm0.log")"; fi
for f in -fstack-clash-protection -fno-stack-clash-protection -fcommon -fno-common; do
  if (cd "$work" && "$cc" --check-image=scm0 "$f") > "$out/scm0.log" 2>&1; then fail "--check-image $f without --c-unit accepted"
  elif grep -qF -- "-f[no-]stack-clash-protection, -f[no-]strict-flex-arrays and -f[no-]common) apply to --c-unit only" "$out/scm0.log"; then pass "--check-image $f without --c-unit is refused"
  else fail "--check-image $f without --c-unit: $(tail -1 "$out/scm0.log")"; fi
done

# The trailing-array level (-fstrict-flex-arrays, Profile.flexArrays,
# S2a): written to the note (field 7, the last spelling winning), not
# passed to the host gcc (GCC 11 has no such flag; -S with it gives the
# same assembly as without), and replayed. Each separately compiled unit
# passes its own checks (its AST record against its object), but a
# checked link of a unit at level 0 with one at level 3 is refused
# (C.Linked.WF.flexLevel), from the replayed objects and in one
# invocation, naming the units by their sources; the agreeing links at
# one level are checked, and --check-image --c-unit takes the flag.
printf 'int g(void) { return 1; }\n' > "$work/fxa.c"
printf 'int g(void);\nint main(void) { return g() - 1; }\n' > "$work/fxb.c"
rm -f "$work/fxab" "$work/fxab3" "$work/fxab1" "$work/fxab0" "$work/fxabh" "$work/fxdab" "$work/fxa3s.o" "$work/fxas.o"
if (cd "$work" && "$cc" -c fxa.c -o fxa.o -fvcc-ast-record=fxa.rec && "$cc" --check-ast-record=fxa.rec fxa.o \
      && "$cc" -fstrict-flex-arrays=1 -fstrict-flex-arrays -c fxb.c -o fxb.o -fvcc-ast-record=fxb.rec && "$cc" --check-ast-record=fxb.rec fxb.o \
      && "$cc" -fstrict-flex-arrays=3 -c fxa.c -o fxa3.o \
      && "$cc" -fvcc-require-image-check fxa3.o fxb.o -o fxab3 && "$cc" --check-image=fxab3 && ./fxab3 \
      && "$cc" --check-image=fxab3 -fstrict-flex-arrays=3 --c-unit=fxa.c --c-unit=fxb.c \
      && "$cc" -fstrict-flex-arrays=2 -fvcc-require-image-check fxa.c fxb.c -o fxab1 && ./fxab1 \
      && "$cc" -S fxa.c -o fxa.s && "$cc" -fstrict-flex-arrays=3 -S fxa.c -o fxa3.s \
      && cmp -s <(sed '/^\t\.section \.note\.vcc\.unit/,$d' fxa.s) <(sed '/^\t\.section \.note\.vcc\.unit/,$d' fxa3.s) \
      && as -o fxas.o fxa.s && as -o fxa3s.o fxa3.s) > "$out/fx.log" 2>&1 \
   && [ "$(note_field "$work/fxa.o" 7 2>/dev/null)" = 0 ] && [ "$(note_field "$work/fxb.o" 7 2>/dev/null)" = 3 ] \
   && [ "$(note_field "$work/fxa3.o" 7 2>/dev/null)" = 3 ] \
   && [ "$(note_field "$work/fxas.o" 7 2>/dev/null)" = 0 ] && [ "$(note_field "$work/fxa3s.o" 7 2>/dev/null)" = 3 ] \
   && [ "$(image_levels "$work/fxab1" 2>/dev/null)" = "2 2" ]; then
  pass "-fstrict-flex-arrays: the note names the level (field 7, the last spelling winning; in the -S text too, assembled), each unit checks alone, and the agreeing links are checked (the level-2 link's two notes at level 2)"
else fail "-fstrict-flex-arrays recording and replay: $(tail -2 "$out/fx.log")"; fi
fxmix="the C units do not link: the units are compiled at different trailing-array levels (-fstrict-flex-arrays): fxa.c at level 0 and fxb.c at level 3"
if (cd "$work" && "$cc" -fvcc-require-image-check fxa.o fxb.o -o fxab) > "$out/fxab.log" 2>&1; then fail "-fstrict-flex-arrays: a link of separately compiled units at levels 0 and 3 accepted"
elif grep -qF -- "$fxmix" "$out/fxab.log" && [ ! -e "$work/fxab" ]; then pass "-fstrict-flex-arrays: a link of separately compiled units at levels 0 and 3 is refused (C.Linked.WF.flexLevel)"
else fail "-fstrict-flex-arrays: mixed separate link: $(tail -1 "$out/fxab.log")"; fi
if (cd "$work" && "$cc" -fvcc-require-image-check fxa.c fxb.o -o fxab) > "$out/fxab2.log" 2>&1; then fail "-fstrict-flex-arrays: a level-0 source linked with a level-3 object accepted"
elif grep -qF -- "$fxmix" "$out/fxab2.log" && [ ! -e "$work/fxab" ]; then pass "-fstrict-flex-arrays: a level-0 source linked with a level-3 object is refused"
else fail "-fstrict-flex-arrays: mixed one-invocation link: $(tail -1 "$out/fxab2.log")"; fi
# The units are named by their sources whatever the order of the inputs.
if (cd "$work" && "$cc" -fvcc-require-image-check fxb.o fxa.c -o fxab) > "$out/fxab3.log" 2>&1; then fail "-fstrict-flex-arrays: a level-3 object linked with a level-0 source accepted"
elif grep -qF -- "$fxmix" "$out/fxab3.log" && [ ! -e "$work/fxab" ]; then pass "-fstrict-flex-arrays: a level-3 object before a level-0 source is refused, the units named by their sources"
else fail "-fstrict-flex-arrays: mixed link, object first: $(tail -1 "$out/fxab3.log")"; fi
# A host link of the two mixed objects: the record-only --check-image
# replays each at its note's level and refuses the pair.
if ! (cd "$work" && gcc -Wl,-z,now fxa.o fxb.o -o fxabh) > "$out/fxabh.log" 2>&1; then fail "-fstrict-flex-arrays: the host link of fxa.o and fxb.o: $(tail -1 "$out/fxabh.log")"
elif (cd "$work" && "$cc" --check-image=fxabh) > "$out/fxabh.log" 2>&1; then fail "-fstrict-flex-arrays: --check-image of a host-linked image of units at levels 0 and 3 accepted"
elif grep -qF -- "$fxmix" "$out/fxabh.log"; then pass "-fstrict-flex-arrays: --check-image of a host-linked image of units at levels 0 and 3 is refused (C.Linked.WF.flexLevel)"
else fail "-fstrict-flex-arrays: --check-image of the mixed host link: $(tail -2 "$out/fxabh.log")"; fi
# A unit the link discards whole, at level 0, before two kept units at
# level 3: only the kept units' levels are compared, by the checked link
# and by the record-only --check-image.
printf 'int dead(void) { return 7; }\n' > "$work/fxd.c"
if (cd "$work" && "$cc" -ffunction-sections -fdata-sections -c fxd.c -o fxd.o \
      && "$cc" -fvcc-require-image-check -Wl,--gc-sections fxd.o fxa3.o fxb.o -o fxdab && ./fxdab && "$cc" --check-image=fxdab) > "$out/fxd.log" 2>&1 \
   && [ "$(grep -c "discarded unit fxd.c " "$out/fxd.log")" = 2 ]; then
  pass "-fstrict-flex-arrays: a discarded level-0 unit before two kept level-3 units: the link and --check-image check the kept pair"
else fail "-fstrict-flex-arrays: the discarded level-0 unit: $(tail -2 "$out/fxd.log")"; fi
# --check-image --c-unit takes the bare and the negated spellings, and
# refuses a level that is not one by the level parser.
if (cd "$work" && "$cc" -c fxb.c -o fxb0.o && "$cc" -fvcc-require-image-check fxa.o fxb0.o -o fxab0 \
      && "$cc" --check-image=fxab3 -fstrict-flex-arrays --c-unit=fxa.c --c-unit=fxb.c \
      && "$cc" --check-image=fxab0 -fstrict-flex-arrays -fno-strict-flex-arrays --c-unit=fxa.c --c-unit=fxb.c) > "$out/fxcu.log" 2>&1; then
  pass "-fstrict-flex-arrays: --check-image --c-unit takes -fstrict-flex-arrays and -fno-strict-flex-arrays"
else fail "-fstrict-flex-arrays: --check-image --c-unit spellings: $(tail -2 "$out/fxcu.log")"; fi
if (cd "$work" && "$cc" --check-image=fxab3 -fstrict-flex-arrays=9 --c-unit=fxa.c --c-unit=fxb.c) > "$out/fxcu9.log" 2>&1; then fail "--check-image --c-unit -fstrict-flex-arrays=9 accepted"
elif grep -qF -- "lean-cc: invalid argument to '-fstrict-flex-arrays=9': the level of -fstrict-flex-arrays= is 0, 1, 2 or 3" "$out/fxcu9.log"; then pass "--check-image --c-unit -fstrict-flex-arrays=9 is refused by the level parser"
else fail "--check-image --c-unit -fstrict-flex-arrays=9: $(tail -1 "$out/fxcu9.log")"; fi
# The discarded level-0 unit beside kept units at levels 0 and 3: the
# kept pair is still refused, by the checked link and by --check-image
# of a host link.
rm -f "$work/fxdm" "$work/fxdmh"
if (cd "$work" && "$cc" -fvcc-require-image-check -Wl,--gc-sections fxd.o fxa.o fxb.o -o fxdm) > "$out/fxdm.log" 2>&1; then fail "-fstrict-flex-arrays: kept units at levels 0 and 3 beside a discarded unit accepted"
elif grep -qF -- "$fxmix" "$out/fxdm.log" && grep -qF "discarded unit fxd.c " "$out/fxdm.log" && [ ! -e "$work/fxdm" ]; then pass "-fstrict-flex-arrays: kept units at levels 0 and 3 beside a discarded unit are refused by the checked link"
else fail "-fstrict-flex-arrays: the discarded unit beside a mixed pair: $(tail -1 "$out/fxdm.log")"; fi
if ! (cd "$work" && gcc -Wl,--gc-sections -Wl,-z,now fxd.o fxa.o fxb.o -o fxdmh) > "$out/fxdmh.log" 2>&1; then fail "-fstrict-flex-arrays: the host link of fxd.o, fxa.o and fxb.o: $(tail -1 "$out/fxdmh.log")"
elif (cd "$work" && "$cc" --check-image=fxdmh) > "$out/fxdmh.log" 2>&1; then fail "-fstrict-flex-arrays: --check-image of a mixed pair beside a discarded unit accepted"
elif grep -qF -- "$fxmix" "$out/fxdmh.log" && grep -qF "discarded unit fxd.c " "$out/fxdmh.log"; then pass "-fstrict-flex-arrays: --check-image of a host link of a mixed pair beside a discarded unit refuses the pair"
else fail "-fstrict-flex-arrays: --check-image of the mixed pair beside a discarded unit: $(tail -2 "$out/fxdmh.log")"; fi
# A level-3 definition in an archive: a level-0 source that uses it is
# refused (the selected member replayed at its level); one that does not
# links checked (the unused member's level not compared).
printf 'int main(void) { return 0; }\n' > "$work/fxm.c"
rm -f "$work/libfx3.a" "$work/fxar1" "$work/fxar2"
if ! (cd "$work" && ar rcs libfx3.a fxa3.o) > "$out/fxar.log" 2>&1; then fail "-fstrict-flex-arrays: the archive of fxa3.o: $(tail -1 "$out/fxar.log")"
else
  if (cd "$work" && "$cc" -fvcc-require-image-check fxb.c libfx3.a -o fxar1) > "$out/fxar1.log" 2>&1; then fail "-fstrict-flex-arrays: a level-0 source using a level-3 archive member accepted"
  elif grep -qF -- "the C units do not link: the units are compiled at different trailing-array levels (-fstrict-flex-arrays): fxb.c at level 0 and fxa.c at level 3" "$out/fxar1.log" && [ ! -e "$work/fxar1" ]; then
    pass "-fstrict-flex-arrays: a level-0 source using a level-3 archive member is refused"
  else fail "-fstrict-flex-arrays: the selected archive member: $(tail -1 "$out/fxar1.log")"; fi
  if (cd "$work" && "$cc" -fvcc-require-image-check fxm.c libfx3.a -o fxar2 && ./fxar2) > "$out/fxar2.log" 2>&1; then
    pass "-fstrict-flex-arrays: a level-0 source beside an unused level-3 archive member links checked"
  else fail "-fstrict-flex-arrays: the unused archive member: $(tail -1 "$out/fxar2.log")"; fi
fi
# Two units of one path, compiled in two directories at levels 0 and 3:
# the diagnosis names each by its own object's tag (note field 4).
mkdir -p "$work/fxd1" "$work/fxd2" && cp "$work/fxa.c" "$work/fxd1/unit.c" && cp "$work/fxb.c" "$work/fxd2/unit.c"
rm -f "$work/fxuu"
if ! (cd "$work/fxd1" && "$cc" -c unit.c -o ../fxu1.o && cd ../fxd2 && "$cc" -fstrict-flex-arrays=3 -c unit.c -o ../fxu2.o) > "$out/fxuu.log" 2>&1; then fail "-fstrict-flex-arrays: the two unit.c objects: $(tail -1 "$out/fxuu.log")"
elif (cd "$work" && "$cc" -fvcc-require-image-check fxu1.o fxu2.o -o fxuu) > "$out/fxuu.log" 2>&1; then fail "-fstrict-flex-arrays: two unit.c at levels 0 and 3 linked"
elif t1=$(note_field "$work/fxu1.o" 4) && t2=$(note_field "$work/fxu2.o" 4) && [ -n "$t1" ] && [ "$t1" != "$t2" ] \
    && grep -qF -- "-fstrict-flex-arrays): unit.c (tag $t1) at level 0 and unit.c (tag $t2) at level 3; " "$out/fxuu.log" && [ ! -e "$work/fxuu" ]; then
  pass "-fstrict-flex-arrays: two units of one path at levels 0 and 3 are refused, each named with its tag"
else fail "-fstrict-flex-arrays: two units of one path: $(tail -1 "$out/fxuu.log")"; fi
# Not passed to the host preprocessor (GCC 11 has no such flag): -E's
# command plan has no -fstrict-flex-arrays, and -E runs.
if (cd "$work" && "$cc" -### -E -fstrict-flex-arrays=3 fxa.c) > "$out/fxE.log" 2>&1 && grep -q '^ "gcc" "-E" ' "$out/fxE.log" && ! grep -q 'strict-flex' "$out/fxE.log" \
   && (cd "$work" && "$cc" -E -fstrict-flex-arrays=3 fxa.c) > "$out/fxE.i" 2>&1 && grep -qF 'int g(void) { return 1; }' "$out/fxE.i"; then
  pass "-fstrict-flex-arrays: -E's host command has no -fstrict-flex-arrays, and -E runs"
else fail "-fstrict-flex-arrays: -E: $(tail -2 "$out/fxE.log")"; fi
for v in 4 -1 x; do
  if (cd "$work" && "$cc" "-fstrict-flex-arrays=$v" -c fxa.c -o fxa4.o) > "$out/fx4.log" 2>&1; then fail "-fstrict-flex-arrays=$v accepted"
  elif grep -qF -- "the level of -fstrict-flex-arrays= is 0, 1, 2 or 3" "$out/fx4.log"; then pass "-fstrict-flex-arrays=$v is refused"
  else fail "-fstrict-flex-arrays=$v: $(tail -1 "$out/fx4.log")"; fi
done

echo "# machine (-m)"
for f in -m64 -mtune=native -mtune=haswell -march=x86-64 -mfpmath=sse -msse -msse2 -mno-avx \
         -mno-avx2 -mno-sse4.2 -mno-popcnt -mred-zone -mcmodel=small -mno-omit-leaf-frame-pointer; do
  macros_as_gcc "$f"
done
for f in -m32 -mx32 -march=native -march=haswell -march=x86-64-v2 -mavx2 -msse4.2 -mpopcnt \
         -mno-red-zone -mno-sse2 -mabi=ms -mcmodel=large -mlong-double-64 -mgeneral-regs-only \
         -mshstk -mindirect-branch=thunk; do
  rejected "$f"
done

echo "# preprocessor"
same_as_gcc "-I -D -U -include -imacros -isystem -iquote -idirafter" \
  -E -P -Iinc -DX=1 -D Y=2 -UY -include hdr.h -imacros hdr.h -isystem inc -iquote inc -idirafter inc macros.S
same_as_gcc "-Wp, and -Xpreprocessor" -E -P -Wp,-DX=3 -Xpreprocessor -DY=4 macros.S
same_as_gcc "-undef and -nostdinc" -E -dM -undef -nostdinc -x assembler-with-cpp /dev/null
for f in -dM -dD -dN -dI -dU -C -CC -P -H; do same_as_gcc "-E $f" -E "$f" main.S; done
same_as_gcc "-E -o FILE" -E main.S -o main.i
same_as_gcc "-E of two inputs to stdout" -E main.S "odd name.S"
same_as_gcc "-E -o with two inputs is an error" -E main.S "odd name.S" -o both.i
same_as_gcc "-E of a missing header fails (AC_PROG_CPP)" -E mg.S
same_as_gcc "-E ignores object inputs" -E main.S lib.o
same_as_gcc "-x assembler-with-cpp from stdin" -E -x assembler-with-cpp -
rm -rf "$work"; cp -a "$tmpl" "$work"
if (cd "$work" && printf '#define V 7\nint v = V;\n' | "$cc" -E -DW=1 -) > "$out/stdin.i" && grep -q "int v = 7;" "$out/stdin.i"; then
  pass "-E - reads C from standard input (Meson's -E -dM - probe)"; else fail "-E - from stdin"; fi
(cd "$work" && echo | "$cc" -E -dM -DPROBE=1 -) > "$out/dm.txt"
grep -q "#define __x86_64__ 1" "$out/dm.txt" && grep -q "#define PROBE 1" "$out/dm.txt" && grep -q "#define __STDC_VERSION__" "$out/dm.txt" \
  && pass "-dM -E - lists the predefined and user macros" || fail "-dM -E -"
(cd "$work" && "$cc" -E -Iinc t.c) > "$out/t.i" && grep -q "int x = 0 + 41;" "$out/t.i" \
  && pass "-E of a C file" || fail "-E of a C file"
for s in c11 c17 gnu11 gnu17 c2x; do macros_as_gcc "-std=$s"; done
for f in -ansi -std=c89 -std=c++17 -traditional-cpp; do
  rm -rf "$work"; cp -a "$tmpl" "$work"
  (cd "$work" && "$cc" "$f" -E t.c >/dev/null 2>&1) && fail "rejects $f" || pass "rejects $f (dialect outside lean-c-frontend's)"
done
macros_as_gcc -pthread

echo "# options forwarded to the preprocessor"
# The target policy applies to them as on the command line.
for f in "-Xpreprocessor -m32" "-Xpreprocessor -mx32" "-Xpreprocessor -m16" -Wp,-m32 -Wp,-funsigned-char; do
  # shellcheck disable=SC2086
  rejected $f
done
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -E -dM -Xpreprocessor -m32 -x c /dev/null 2>/dev/null) | has "__i386__" \
  && fail "-Xpreprocessor -m32 reached the preprocessor (__i386__ defined)" || pass "-Xpreprocessor -m32 does not reach the preprocessor"
macros_as_gcc -Wp,-DX=1,-UY -Xpreprocessor -O2
same_as_gcc "-Wp,-MT with an operand that looks like an option" -E -MD -Wp,-MT,-m32 t.c -o out.i
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -E -Xpreprocessor @nofile t.c 2>"$out/pr.err" >/dev/null) && fail "-Xpreprocessor @file accepted" \
  || { grep -q "a response file forwarded" "$out/pr.err" && pass "-Xpreprocessor @file refused" || fail "-Xpreprocessor @file: $(head -1 "$out/pr.err")"; }

echo "# dependency files"
same_as_gcc "-M" -M main.S
same_as_gcc "-E -MD -o of C" -E -MD t.c -o out.i
same_as_gcc "-E -MD -Wp,-MT,custom of C: no default target is added" -E -MD -Wp,-MT,custom t.c -o out.i
same_as_gcc "-E -MD -Xpreprocessor -MQ of C" -E -MD -Xpreprocessor -MQ -Xpreprocessor 'q$' t.c -o out.i
same_as_gcc "-E -MD of standard input: the target is -" -E -MD -x c - -o out.i
same_as_gcc "-E -MD of standard input without -o" -E -MD -x c -
same_as_gcc "-E -MD -Wp,-MF of C" -E -MD -Wp,-MF,sub/w.d t.c -o out.i
same_as_gcc "-E -M -MT -MF: the target is named -MF, no file is written" -E -M -MT -MF t.c
same_as_gcc "-MM -c -MD -o all.d: the rule is for STEM.o" -MM -c -MD t.c -o all.d
same_as_gcc "-M -MD -o out" -M -MD t.c -o out
same_as_gcc "-M - without -E or -x is an error" -M -
same_as_gcc "-M -x c -" -M -x c -
same_as_gcc "-c -MD -o out.d: the object replaces the dependency file" -c -MD main.S -o out.d
same_as_gcc "link -MD -o out.d" -MD main.S f.s -o out.d
rm -rf "$work"; cp -a "$tmpl" "$work"
# C from standard input with -MD: the plan (-###) names standard input
# in one step only, the compilation's, which writes the dependency file
# from what its preprocessing read (issue #540; no host pass). Run, C
# from standard input is refused before anything is written, so no
# dependency file is left.
(cd "$work" && "$cc" -### -x c -MD -c - -o si.o 2>"$out/si-dry.err") \
  && [ "$(grep -c '"-"' "$out/si-dry.err")" -eq 1 ] && grep -q '"-cc1" "-" .*"-MD"' "$out/si-dry.err" && ! grep -q '"-E"' "$out/si-dry.err" \
  && pass "-x c -MD -c -: the plan names standard input once, in the compile step, which writes the dependencies" \
  || fail "-x c -MD -c -: the plan names standard input in $(grep -c '"-"' "$out/si-dry.err") steps, not in the compile step alone"
if (cd "$work" && printf '#include "hdr.h"\nint v;\n' | "$cc" -x c -MD -c - -o si.o 2>"$out/si.err"); then
  fail "-x c -MD -c -: C from standard input compiled, where it is refused"
elif grep -q "C from standard input is not supported yet" "$out/si.err" && [ ! -e "$work/si.d" ] && [ ! -e "$work/si.o" ]; then
  pass "-x c -MD -c -: refused when run, no dependency file or object left"
else fail "-x c -MD -c -: $(head -1 "$out/si.err")"; fi
same_as_gcc "-MM" -MM main.S -isystem inc
same_as_gcc "-M -MF -MT -MQ -MP" -M -MF dep.d -MT 'odd $tgt' -MQ 'odd $tgt#2' -MP main.S
same_as_gcc "-MM -MG with a missing header" -MM -MG mg.S -Iinc
same_as_gcc "escaping of a file name with a space" -M "odd name.S"
same_as_gcc "-c -MD" -c -MD main.S
same_as_gcc "-c -MMD -o sub/x.o" -c -MMD main.S -o sub/x.o
same_as_gcc "-c -MD -MF -MT" -c -MD -MF sub/m.dep -MT custom main.S
same_as_gcc "-c -MD with odd names" -c -MD "odd name.S" -o "sub/odd out.o"
same_as_gcc "-E -MD -o" -E -MD main.S -o out.i
same_as_gcc "link -MD -o" -MD main.S f.s -o prog
same_as_gcc "link -MD without -o" -MD main.S f.s
same_as_gcc "link -MMD -MP -o with a space" -MMD -MP main.S f.s -o "my prog"
[ -x "$out/l/my prog" ] || fail "link -MMD -MP -o with a space: no program linked"
# Two preprocessed units of one link: gcc's "my prog.d" keeps the last
# one's rule (odd name.S), lean-cc's both, in order (#634).
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && gcc "${base[@]}" -MMD -MP main.S "odd name.S" f.s -o "my prog" && grep -q 'odd\\ name\.S' "my prog.d" \
   && ! grep -q 'main\.S' "my prog.d") \
  && pass "link of main.S and odd name.S (control): gcc's dependency file has the last unit's rule only" \
  || fail "link of main.S and odd name.S (control): $(tr '\n' '|' < "$work/my prog.d" 2>/dev/null)"
(cd "$work" && gcc "${base[@]}" -c -MD -MP -MF g-main.d -MQ "my prog" -x assembler-with-cpp main.S -o /dev/null \
  && gcc "${base[@]}" -c -MD -MP -MF "g-odd name.d" -MQ "my prog" -x assembler-with-cpp "odd name.S" -o /dev/null \
  && cat g-main.d "g-odd name.d" > g-both.d && rm -f "my prog" "my prog.d") || fail "link of two .S: the gcc references failed"
if (cd "$work" && "$cc" -MMD -MP main.S "odd name.S" f.s -o "my prog" 2>"$out/l.stderr") && [ -x "$work/my prog" ] \
   && cmp -s "$work/g-both.d" "$work/my prog.d"; then
  pass "link -MMD -MP of main.S and odd name.S -o 'my prog': both units' rules, each gcc's"
else fail "link -MMD -MP of two .S: $(head -1 "$out/l.stderr") $(tr '\n' '|' < "$work/my prog.d" 2>/dev/null)"; fi
# -S on .S writes the text to standard output, but -o still names the
# dependency file and its target.
same_as_gcc "-S -MD on .S -o sub/ex.s: sub/ex.d, for sub/ex.s" -S -MD main.S -o sub/ex.s
same_as_gcc "-S -MMD -MT on .S -o" -S -MMD -MT tgt main.S -o sub/ex.s
same_as_gcc "-S -Wa,--version: no assembly step, accepted" -S -Wa,--version main.S -o sub/ex.s
same_as_gcc "-S -MD -MF on .S -o" -S -MD -MF sub/m.dep main.S -o sub/ex.s
same_as_gcc "-S -MD on .S without -o" -S -MD main.S
same_as_gcc "-S -MD on two .S inputs" -S -MD main.S "odd name.S"
# Only the effective destination counts: the forwarded -MF comes last, so
# gcc writes dep.d and leaves t.c alone.
same_as_gcc "-M -MF t.c -Wp,-MF,dep.d t.c: only dep.d is written" -M -MF t.c -Wp,-MF,dep.d t.c
same_as_gcc "-M -MF main.S -Xpreprocessor -MF -Xpreprocessor dep.d main.S" -M -MF main.S -Xpreprocessor -MF -Xpreprocessor dep.d main.S
same_as_gcc "-c -Wa,--MD=f.s,--MD=dep.d: only the last --MD is written" -c -Wa,--MD=f.s,--MD=dep.d main.S f.s
# A dependency option without a dependency mode is refused for C, as by
# GCC's preprocessor (#385, a8), though not by -###, which runs none.
# -MF, -MT, -MQ and -MP are taken with -MD or -MMD; -MG only with -M or
# -MM (GCC refuses -MD -MG itself).
for f in "-MF x.d" "-MT tgt" "-MQ tgt" "-MP" "-MG"; do
  # shellcheck disable=SC2086
  same_as_gcc "-c $f t.c, no -MD: refused" -c $f t.c -o t.o
  has -- "'$f': to generate dependencies you must specify either -M or -MM" < "$out/l.stderr" \
    && pass "-c $f t.c: refused for the dependency mode" || fail "-c $f t.c: wrong refusal: $(head -1 "$out/l.stderr")"
done
same_as_gcc "-### -S -MP t.c: a plan, accepted" -### -S -MP t.c
grep -q -- '"-cc1" "t.c"' "$out/l.stderr" && pass "-### -S -MP t.c: the compilation planned" || fail "-### -S -MP t.c: no plan: $(head -1 "$out/l.stderr")"
# Not a dry run: refused for -S too, no assembly written; and -MT's operand
# -MD is a target, not a mode.
for a in "-S -MP t.c" "-c -MT -MD t.c -o t.o"; do
  # shellcheck disable=SC2086
  same_as_gcc "$a: refused" $a
  has -- "to generate dependencies you must specify either -M or -MM" < "$out/l.stderr" && [ ! -e "$out/l/t.s" ] \
    && pass "$a: refused for the dependency mode" || fail "$a: wrong refusal: $(head -1 "$out/l.stderr")"
done
LC_ALL=C same_as_gcc "-c -MD -MG t.c: refused" -c -MD -MG t.c -o t.o
has -- "-MG.* may only be used with .*-M.* or .*-MM" < "$out/l.stderr" \
  && pass "-c -MD -MG t.c: refused, as GCC's preprocessor refuses it" || fail "-c -MD -MG t.c: wrong refusal: $(head -1 "$out/l.stderr")"
# Refused before the freestanding startup is assembled (no gcc runs).
rm -rf "$work" "$out/glog"; cp -a "$tmpl" "$work"; mkdir -p "$out/glog"
GLOG_LOG="$out/glog/log" GLOG_GCC=$(type -P gcc); case $GLOG_GCC in /*) ;; *) GLOG_GCC="$PWD/$GLOG_GCC" ;; esac; export GLOG_LOG GLOG_GCC
printf '#!/bin/sh\necho "$*" >> "$GLOG_LOG"\nexec "$GLOG_GCC" "$@"\n' > "$out/glog/gcc"; chmod +x "$out/glog/gcc"
# The wrapper logs (its control), then the refusal runs none.
"$out/glog/gcc" --version > /dev/null && [ -s "$out/glog/log" ] || fail "-nostdlib -fno-pie -MP: the logging gcc does not run"
rm -f "$out/glog/log"
if (cd "$work" && ! PATH="$out/glog:$PATH" "$cc" -nostdlib -fno-pie -MP a.c -o app 2>"$out/mpfree.err") \
   && has -- "'-MP': to generate dependencies" < "$out/mpfree.err" && [ ! -e "$out/glog/log" ] && [ ! -e "$work/app" ]; then
  pass "-nostdlib -fno-pie -MP a.c: refused before any gcc runs"
else fail "-nostdlib -fno-pie -MP a.c: $(head -1 "$out/mpfree.err"); gcc ran: $(head -1 "$out/glog/log" 2>/dev/null)"; fi
# And with the default PIE level, before its probe runs gcc.
rm -rf "$work"; cp -a "$tmpl" "$work"; rm -f "$out/glog/log"
if (cd "$work" && ! PATH="$out/glog:$PATH" "$cc" -c -MP t.c 2>"$out/mpfree.err") \
   && has -- "'-MP': to generate dependencies" < "$out/mpfree.err" && [ ! -e "$out/glog/log" ]; then
  pass "-c -MP t.c: refused before any gcc runs (the PIE probe too)"
else fail "-c -MP t.c: $(head -1 "$out/mpfree.err"); gcc ran: $(head -1 "$out/glog/log" 2>/dev/null)"; fi
# A C unit including a header not yet generated: -MG names it, without
# -MG the preprocessor fails.
printf '#include "gen.h"\nint g;\n' > "$tmpl/mgc.c"
for m in -M -MM; do
  same_as_gcc "$m -MG mgc.c: accepted" $m -MG mgc.c
  has 'gen\.h' < "$out/l.stdout" && pass "$m -MG mgc.c: the missing header in the rule" || fail "$m -MG mgc.c: no gen.h in the rule"
  same_as_gcc "$m mgc.c: refused (gen.h is missing)" $m mgc.c
  [ -s "$out/l.stderr" ] && ! [ -s "$out/l.stdout" ] || fail "$m mgc.c: not refused for the missing header"
done
rm -f "$tmpl/mgc.c"
# lean-cc writes the dependency file of compiled C from the files the
# frontend's preprocessor read (issue #540), which do not include GCC's
# implicit <stdc-predef.h>: gcc's reference run is -ffreestanding, which
# reads none (t.c includes only hdr.h).
for f in "-MD -MF x.d -MT tgt" "-MMD -MF x.d -MQ a\$b" "-MD -MF x.d -MP"; do
  rm -rf "$work" "$out/gdep"; cp -a "$tmpl" "$work"
  # shellcheck disable=SC2086
  (cd "$work" && gcc "${base[@]}" -ffreestanding -c ${f//-MMD/-MD} t.c -o t.o) && cp "$work/x.d" "$out/gdep"
  rm -rf "$work"; cp -a "$tmpl" "$work"
  # shellcheck disable=SC2086
  if (cd "$work" && "$cc" -c $f t.c -o t.o) && [ -s "$out/gdep" ] && cmp -s "$out/gdep" "$work/x.d"; then
    pass "-c $f t.c: the dependency file GCC writes"
  else fail "-c $f t.c: the dependency file differs from GCC's"; fi
done
# GCC's Make syntax, byte for byte, where gcc (-ffreestanding) and the
# frontend read the same files: names that need quoting ($, #, spaces, a
# tab, backslashes before a space), a leading ./, long names that wrap,
# -MT and -MQ targets (gcc writes the -MT ones first) and -MP.
mkdir -p "$tmpl/sp ace" "$tmpl/d\$r" "$tmpl/h#sh" "$tmpl/co:lon" "$tmpl/b\\sl"
for d in "sp ace" "d\$r" "h#sh" "co:lon" "b\\sl"; do printf '/* %s */\n' "$d" > "$tmpl/$d/h.h"; done
printf '\n' > "$tmpl/tab	h.h"; printf '\n' > "$tmpl/bs\\ .h"; printf '\n' > "$tmpl/pct%.h"
long=$(printf 'l%.0s' {1..90}).h; printf '\n' > "$tmpl/$long"
{ for h in "sp ace/h.h" "d\$r/h.h" "h#sh/h.h" "co:lon/h.h" "b\\sl/h.h" "tab	h.h" "bs\\ .h" "pct%.h" "./sp ace/../d\$r/h.h" "$long"; do
    printf '#include "%s"\n' "$h"; done; printf 'int odd_v;\n'; } > "$tmpl/odd.c"
for f in "-MD" "-MMD -MP" "-MD -MP -MT tg\$t#1 -MQ q\$#2 -MT b -MQ ./c.o"; do
  rm -rf "$work" "$out/gdep"; cp -a "$tmpl" "$work"
  # shellcheck disable=SC2086
  (cd "$work" && gcc "${base[@]}" -ffreestanding -c ${f//-MMD/-MD} -MF odd.dep ./odd.c -o ./odd.o) && cp "$work/odd.dep" "$out/gdep"
  rm -rf "$work"; cp -a "$tmpl" "$work"
  # shellcheck disable=SC2086
  if (cd "$work" && "$cc" -c $f -MF odd.dep ./odd.c -o ./odd.o) && [ -s "$out/gdep" ] && cmp -s "$out/gdep" "$work/odd.dep"; then
    pass "-c $f ./odd.c: byte for byte the dependency file GCC writes, quoting and all (Make reads some of these names, : and %, as syntax)"
  else fail "-c $f ./odd.c: the dependency file differs from GCC's: $(diff "$out/gdep" "$work/odd.dep" 2>&1 | head -3 | tr '\n' ' ')"; fi
done
rm -f "$tmpl/odd.c" "$tmpl/tab	h.h" "$tmpl/bs\\ .h" "$tmpl/pct%.h" "$tmpl/$long"
rm -rf "$tmpl/sp ace" "$tmpl/d\$r" "$tmpl/h#sh" "$tmpl/co:lon" "$tmpl/b\\sl"
# The dependency file names the headers the compiled unit read, not those
# a host preprocessor would choose (issue #540): sel.h picks one of two
# headers on a macro whose value the host gcc and the frontend's
# preprocessor disagree on (__OPTIMIZE__ under -O2, the GNU C version, a
# __has_attribute answer). The object's value says which header it was
# compiled from; the rule must name that header and not the other.
for c in "-O2:defined __OPTIMIZE__" ":__GNUC__ >= 5" ":__has_attribute(cleanup)"; do
  fl=${c%%:*}; cond=${c#*:}
  rm -rf "$work"; cp -a "$tmpl" "$work"
  printf '#if %s\n#include "yes.h"\n#else\n#include "no.h"\n#endif\n' "$cond" > "$work/sel.h"
  printf '#define V 1\n' > "$work/yes.h"; printf '#define V 2\n' > "$work/no.h"
  printf '#include "sel.h"\nint sel_v = V;\n' > "$work/sel.c"
  printf '#include <stdio.h>\nextern int sel_v;\nint main(void) { printf("%%d\\n", sel_v); return 0; }\n' > "$work/selm.c"
  # The control: the host gcc chooses yes.h, with the same flags.
  # shellcheck disable=SC2086
  if ! (cd "$work" && gcc "${base[@]}" $fl -c -MD sel.c -o gsel.o && grep -qw 'yes\.h' gsel.d); then
    fail "#if $cond $fl: the host gcc does not choose yes.h (the control)"; continue
  fi
  # shellcheck disable=SC2086
  if ! (cd "$work" && "$cc" $fl -c -MD sel.c -o sel.o 2>"$out/sel.err" && gcc selm.c sel.o -o sel); then
    fail "#if $cond $fl -c -MD: $(head -1 "$out/sel.err")"; continue
  fi
  # The frontend chooses no.h (its predefined macros and answers are its
  # own): the program prints 2, and the rule names sel.h and no.h only.
  v=$("$work/sel")
  if [ "$v" = 2 ] && [ "$(cat "$work/sel.d")" = "sel.o: sel.c sel.h no.h" ]; then
    pass "#if $cond $fl -c -MD: the rule names no.h, which the object was compiled from, not yes.h"
  else fail "#if $cond $fl -c -MD: the program prints '$v' (2 wanted), the rule says: $(tr -d '\\\n' < "$work/sel.d")"; fi
done
# -save-temps and -H come from the host side pass, which chooses yes.h,
# while the object and the dependency file follow the frontend (no.h).
rm -rf "$work"; cp -a "$tmpl" "$work"
printf '#ifdef __OPTIMIZE__\n#include "yes.h"\n#else\n#include "no.h"\n#endif\n' > "$work/sel.h"
printf '#define V 1\n' > "$work/yes.h"; printf '#define V 2\n' > "$work/no.h"
printf '#include "sel.h"\nint sel_v = V;\n' > "$work/sel.c"
printf '#include <stdio.h>\nextern int sel_v;\nint main(void) { printf("%%d\\n", sel_v); return 0; }\n' > "$work/selm.c"
if (cd "$work" && "$cc" -O2 -save-temps -H -MD -c sel.c -o sel.o 2>"$out/sel.err" && gcc selm.c sel.o -o sel) \
   && [ "$("$work/sel")" = 2 ] && grep -q '"yes\.h"' "$work/sel.i" && grep -q '^\.* yes\.h' "$out/sel.err" \
   && [ "$(cat "$work/sel.d")" = "sel.o: sel.c sel.h no.h" ]; then
  pass "-O2 -save-temps -H -MD: the .i and -H are the host pass's (yes.h), the object and the rule the frontend's (no.h)"
else fail "-O2 -save-temps -H -MD: $(head -1 "$out/sel.err"); rule: $(tr -d '\\\n' < "$work/sel.d" 2>/dev/null)"; fi
# Without the host-only yes.h, -O2 -MD alone compiles (the frontend picks
# no.h), and -H's side pass fails first: the invocation fails with the host
# preprocessor's diagnostic, and the earlier dependency file is kept.
rm -f "$work/yes.h" "$work/sel.o"; printf 'seed\n' > "$work/sel.d"
if (cd "$work" && "$cc" -O2 -MD -c sel.c -o sel.o 2>"$out/sel.err") && [ "$(cat "$work/sel.d")" = "sel.o: sel.c sel.h no.h" ]; then
  pass "-O2 -MD of a unit whose host-only branch includes a missing header: compiled from no.h"
else fail "-O2 -MD without yes.h: $(head -1 "$out/sel.err")"; fi
rm -f "$work/sel.o"; printf 'seed\n' > "$work/sel.d"
if (cd "$work" && "$cc" -O2 -H -MD -c sel.c -o sel.o 2>"$out/sel.err"); then fail "-O2 -H -MD without yes.h: accepted"
elif has -F 'yes.h: No such file or directory' < "$out/sel.err" && [ "$(cat "$work/sel.d")" = seed ] && [ ! -e "$work/sel.o" ]; then
  pass "-O2 -H -MD: the host side pass's failure (yes.h missing) fails the invocation, the earlier .d kept"
else fail "-O2 -H -MD without yes.h: $(head -1 "$out/sel.err"); .d: $(head -1 "$work/sel.d")"; fi
# A header the frontend supplies itself (<stddef.h>, LeanCFrontend.Headers)
# is its own copy, which -MD names (with the host's, which it includes
# next); -MMD lists them too (a deliberate departure from GCC, which
# leaves out system headers): the same rule as -MD.
rm -rf "$work"; cp -a "$tmpl" "$work"; printf '#include <stddef.h>\n#include "hdr.h"\nsize_t sz_v;\n' > "$work/sz.c"
if (cd "$work" && "$cc" -c -MD sz.c -o sz.o 2>"$out/sz.err") && grep -q '/cfrontend/include-[^ ]*/stddef\.h' "$work/sz.d" \
   && gcc "${base[@]}" -c -MD -MF "$out/sz-gcc.d" "$work/sz.c" -o "$out/sz-gcc.o" \
   && hs=$(tr ' \\' '\n\n' < "$out/sz-gcc.d" | grep -v cfrontend | grep '/stddef\.h$') && [ -n "$hs" ] && grep -qF "$hs" "$work/sz.d"; then
  pass "-c -MD of <stddef.h>: the rule names the frontend's own stddef.h and the host's, which it includes next"
else fail "-c -MD of <stddef.h>: $(head -1 "$out/sz.err") $(tr -d '\\\n' < "$work/sz.d" 2>/dev/null)"; fi
cp "$work/sz.d" "$out/sz-md.d"; rm -f "$work/sz.d"
if (cd "$work" && "$cc" -c -MMD sz.c -o sz.o 2>"$out/sz.err") && cmp -s "$out/sz-md.d" "$work/sz.d"; then
  pass "-c -MMD of <stddef.h>: the system headers listed too, the rule -MD writes"
else fail "-c -MMD of <stddef.h>: $(head -1 "$out/sz.err") $(tr -d '\\\n' < "$work/sz.d" 2>/dev/null)"; fi
# Resources and lookups: an #embed and a __has_embed resource are read
# and listed; a header only asked about (__has_include) or in a skipped
# group is not read and not listed, nor is one found but unreadable
# (__has_embed of it, its read failing: the control shows it cannot be
# read); an empty resource is read and listed; with -MMD too.
rm -rf "$work"; cp -a "$tmpl" "$work"
printf 'AB' > "$work/data.bin"; printf 'C' > "$work/r2.bin"; printf '' > "$work/empty.bin"; printf 'x' > "$work/nr.bin"; chmod 000 "$work/nr.bin"
# (Readable when run as root: then it is read and listed.)
emb_rule="emb.o: emb.c r2.bin data.bin nr.bin empty.bin"; cat "$work/nr.bin" > /dev/null 2>&1 || emb_rule="emb.o: emb.c r2.bin data.bin empty.bin"
printf 'int q;\n' > "$work/q.h"; printf 'int sk;\n' > "$work/skip.h"
printf '#if !__has_include("q.h")\n#error q.h\n#endif\n#if 0\n#include "skip.h"\n#endif\n#if __has_embed("r2.bin") == __STDC_EMBED_FOUND__\nint r2 = 1;\n#endif\nunsigned char emb[] = {\n#embed "data.bin"\n};\n#if __has_embed("nr.bin") == __STDC_EMBED_FOUND__\nint nr = 1;\n#endif\nunsigned char e0[] = { 0,\n#embed "empty.bin"\n};\n' > "$work/emb.c"
for m in -MD -MMD; do
  rm -f "$work/emb.d"
  if (cd "$work" && "$cc" -c $m emb.c -o emb.o 2>"$out/emb.err") && [ "$(tr -d '\\\n' < "$work/emb.d")" = "$emb_rule" ]; then
    pass "-c $m of #embed and __has_embed: the resources read listed (an empty one too), a header only asked about or skipped, or a resource that cannot be read, not"
  else fail "-c $m of #embed and __has_embed: $(head -1 "$out/emb.err") $(tr -d '\\\n' < "$work/emb.d" 2>/dev/null)"; fi
done
# One prerequisite and one -MP rule for "h.h" and "./h.h" (no guard), and
# none for an include of the main file itself, as the rule names them.
rm -rf "$work"; cp -a "$tmpl" "$work"; printf 'int hh;\n' > "$work/hh.h"
printf '#ifndef DD_C\n#define DD_C\n#include "hh.h"\n#include "./hh.h"\n#include "./dd.c"\nint dd;\n#endif\n' > "$work/dd.c"
if (cd "$work" && "$cc" -c -MD -MP dd.c -o dd.o 2>"$out/dd.err") && [ "$(cat "$work/dd.d")" = "$(printf 'dd.o: dd.c hh.h\nhh.h:')" ]; then
  pass "-c -MD -MP: h.h and ./h.h are one prerequisite, the main file's own include none"
else fail "-c -MD -MP of h.h and ./h.h: $(head -1 "$out/dd.err") $(cat "$work/dd.d" 2>/dev/null | tr '\n' '|')"; fi
# -MMD lists system headers, found on the search list (C_INCLUDE_PATH)
# and beside one, as -MD does: gcc -MD's rule, where gcc -MMD's leaves
# them out (a deliberate departure, docs/DRIVER.md).
rm -rf "$work"; cp -a "$tmpl" "$work"; mkdir -p "$work/sys2"
printf '#include "sb.h"\n' > "$work/sys2/sa.h"; printf 'int sb;\n' > "$work/sys2/sb.h"; printf '#include <sa.h>\n#include "hdr.h"\nint ms;\n' > "$work/ms.c"
(cd "$work" && C_INCLUDE_PATH=sys2 gcc "${base[@]}" -ffreestanding -c -MD -MF gms.d -MQ ms.o ms.c -o gms.o) && cp "$work/gms.d" "$out/gdep"
if (cd "$work" && C_INCLUDE_PATH=sys2 "$cc" -c -MMD ms.c -o ms.o 2>"$out/ms.err") && grep -q 'sys2/sb\.h' "$work/ms.d" && cmp -s "$out/gdep" "$work/ms.d"; then
  pass "-c -MMD: system headers listed, as gcc -MD lists them"
else fail "-c -MMD of system headers: $(head -1 "$out/ms.err") $(tr -d '\\\n' < "$work/ms.d" 2>/dev/null)"; fi
# The refusals (-MD -MG, an empty -MQ) come before any step runs, each
# with its own diagnostic: no gcc runs (the logging gcc first shown to log
# a control compilation), not the PIE probe of -c -save-temps (so no .i is
# written) nor the startup's assembly of a freestanding -fno-pie link.
rm -rf "$out/glog"; mkdir -p "$out/glog"
GLOG_LOG="$out/glog/log" GLOG_GCC=$(type -P gcc); case $GLOG_GCC in /*) ;; *) GLOG_GCC="$PWD/$GLOG_GCC" ;; esac; export GLOG_LOG GLOG_GCC
printf '#!/bin/sh\necho "$*" >> "$GLOG_LOG"\nexec "$GLOG_GCC" "$@"\n' > "$out/glog/gcc"; chmod +x "$out/glog/gcc"
rm -rf "$work"; cp -a "$tmpl" "$work"
if (cd "$work" && PATH="$out/glog:$PATH" "$cc" -c -MD -save-temps t.c -o t.o 2>"$out/pf.err") && [ -s "$out/glog/log" ] && [ -e "$work/t.i" ]; then
  pass "-c -MD -save-temps (control): the logging gcc runs, and t.i is written"
else fail "-c -MD -save-temps (control): $(head -1 "$out/pf.err"); gcc log: $(head -1 "$out/glog/log" 2>/dev/null)"; fi
for f in "-MG" "-MQ ''"; do
  case $f in -MG) msg="'-MG': -MG may only be used with -M or -MM" ;; *) msg="an empty dependency target is not supported with -MQ" ;; esac
  rm -rf "$work"; cp -a "$tmpl" "$work"; rm -f "$out/glog/log"
  if (cd "$work" && eval "PATH=\"\$out/glog:\$PATH\" \"\$cc\" -c -MD -save-temps $f t.c -o t.o" 2>"$out/pf.err"); then fail "-c -MD -save-temps $f: accepted"
  elif has -F -- "$msg" < "$out/pf.err" && [ ! -e "$out/glog/log" ] && [ ! -e "$work/t.i" ] && [ ! -e "$work/t.o" ] && [ ! -e "$work/t.d" ]; then
    pass "-c -MD -save-temps $f: refused before any gcc runs (no PIE probe, no t.i)"
  else fail "-c -MD -save-temps $f: $(head -1 "$out/pf.err"); gcc ran: $(head -1 "$out/glog/log" 2>/dev/null); $(ls "$work" | tr '\n' ' ')"; fi
  rm -f "$out/glog/log"
  if (cd "$work" && eval "PATH=\"\$out/glog:\$PATH\" \"\$cc\" -nostdlib -fno-pie -MD $f a.c -o app" 2>"$out/pf.err"); then fail "-nostdlib -fno-pie -MD $f: accepted"
  elif has -F -- "$msg" < "$out/pf.err" && [ ! -e "$out/glog/log" ] && [ ! -e "$work/app" ]; then
    pass "-nostdlib -fno-pie -MD $f a.c: refused before any gcc runs"
  else fail "-nostdlib -fno-pie -MD $f: $(head -1 "$out/pf.err"); gcc ran: $(head -1 "$out/glog/log" 2>/dev/null)"; fi
done
# Mixed -MT and -MQ targets in GCC's order (the first quoted target moves
# to the end for each -MT), against gcc.
for f in "-MT x -MQ p -MQ q" "-MQ p -MT x -MT y -MQ q -MQ r"; do
  rm -rf "$work" "$out/gdep"; cp -a "$tmpl" "$work"
  # shellcheck disable=SC2086
  (cd "$work" && gcc "${base[@]}" -ffreestanding -c -MD -MF x.d $f t.c -o t.o) && cp "$work/x.d" "$out/gdep"
  rm -rf "$work"; cp -a "$tmpl" "$work"
  # shellcheck disable=SC2086
  if (cd "$work" && "$cc" -c -MD -MF x.d $f t.c -o t.o) && [ -s "$out/gdep" ] && cmp -s "$out/gdep" "$work/x.d"; then
    pass "-c -MD $f t.c: the targets in GCC's order"
  else fail "-c -MD $f t.c: $(head -1 "$work/x.d" 2>/dev/null), gcc: $(head -1 "$out/gdep" 2>/dev/null)"; fi
done
# An empty -MQ target, on which GCC's preprocessor fails, is refused
# before anything is written; an empty -MT target is GCC's.
for q in "" "./"; do
  rm -rf "$work"; cp -a "$tmpl" "$work"
  if (cd "$work" && "$cc" -c -MD -MQ "$q" t.c -o t.o 2>"$out/eq.err"); then fail "-c -MD -MQ '$q': accepted"
  elif has 'an empty dependency target is not supported' < "$out/eq.err" && [ ! -e "$work/t.o" ] && [ ! -e "$work/t.d" ]; then
    pass "-c -MD -MQ '$q': refused, nothing written"
  else fail "-c -MD -MQ '$q': $(head -1 "$out/eq.err")"; fi
done
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -c -MD -MT '' -MF x.d t.c -o t.o 2>"$out/eq.err") && [ "$(cat "$work/x.d")" = ": t.c hdr.h" ] \
  && pass "-c -MD -MT '': an empty target, as gcc writes it" || fail "-c -MD -MT '': $(head -1 "$out/eq.err") $(head -1 "$work/x.d" 2>/dev/null)"
# -MF - is standard output, never the object's file ./- (#385, a6).
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && gcc "${base[@]}" -ffreestanding -c -MD -MF - -o ./- t.c > "$out/mfgcc" 2>/dev/null && file -b ./- | has '^ELF') || fail "-c -MD -MF - -o ./-: gcc's reference run failed"
rm -rf "$work"; cp -a "$tmpl" "$work"
if (cd "$work" && "$cc" -c -MD -MF - -o ./- t.c > "$out/mfstdout" 2>"$out/mf.err") && has 'hdr\.h' < "$out/mfgcc" && cmp -s "$out/mfgcc" "$out/mfstdout" && file -b "$work/-" | has '^ELF'; then
  pass "-c -MD -MF - -o ./- t.c: the dependencies on standard output, the object at ./-"
else fail "-c -MD -MF - -o ./-: $(head -1 "$out/mf.err"); stdout: $(head -1 "$out/mfstdout")"; fi
# The control: -MF ./- names the object's file explicitly, and the object
# wins that collision, as GCC's: no rule is printed.
rm -rf "$work"; cp -a "$tmpl" "$work"
if (cd "$work" && "$cc" -c -MD -MF ./- -o ./- t.c > "$out/mfstdout" 2>"$out/mf.err") && [ ! -s "$out/mfstdout" ] && file -b "$work/-" | has '^ELF'; then
  pass "-c -MD -MF ./- -o ./- t.c: nothing on standard output, the object at ./-"
else fail "-c -MD -MF ./- -o ./-: $(head -1 "$out/mf.err"); stdout: $(head -1 "$out/mfstdout")"; fi
# The same-file guard as GCC's: /dev/null as both is no collision, and an
# absent input named as the output is (#385, a7).
same_as_gcc "-E -x c /dev/null -o /dev/null" -E -x c /dev/null -o /dev/null
same_as_gcc "-### -S missing.c -o missing.c: refused" -### -S missing.c -o missing.c
has 'same as output' < "$out/l.stderr" && pass "-### -S missing.c -o missing.c: the same-file refusal" || fail "-### -S missing.c -o missing.c: wrong refusal: $(head -1 "$out/l.stderr")"
same_as_gcc "-### -S missing.c -o other.s: accepted" -### -S missing.c -o other.s
# The boundaries: names that do not resolve compare by spelling, and the
# two exceptions are literal (#442's fifth review).
same_as_gcc "-### -S missing.c -o ./missing.c: accepted" -### -S missing.c -o ./missing.c
same_as_gcc "-### -E -x c /dev/null -o /dev/./null: refused" -### -E -x c /dev/null -o /dev/./null
has 'same as output' < "$out/l.stderr" && pass "-o /dev/./null: the same-file refusal" || fail "-o /dev/./null: wrong refusal: $(head -1 "$out/l.stderr")"
cp "$tmpl/t.c" "$tmpl/-"
same_as_gcc "-### -E -x c ./- -o -: accepted" -### -E -x c ./- -o -
rm -f "$tmpl/-"
# By real path: an output that is a symlink to the input is the input.
rm -rf "$work"; cp -a "$tmpl" "$work"; ln -s t.c "$work/ln.c"
(cd "$work" && gcc "${base[@]}" -### -S t.c -o ln.c >/dev/null 2>&1); rg=$?
if (cd "$work" && ! "$cc" -### -S t.c -o ln.c > /dev/null 2>"$out/ln.err") && [ "$rg" -ne 0 ] && has 'same as output' < "$out/ln.err"; then
  pass "-### -S t.c -o ln.c, ln.c a symlink to t.c: refused, as by GCC"
else fail "-### -S t.c -o ln.c (gcc exit $rg): $(head -1 "$out/ln.err")"; fi

echo "# -save-temps"
same_as_gcc "-c -save-temps" -c -save-temps main.S f.s
same_as_gcc "-c -save-temps -o sub/y.o" -c -save-temps main.S -o sub/y.o
same_as_gcc "-c -save-temps=obj -o sub/y.o" -c -save-temps=obj main.S -o sub/y.o
same_as_gcc "link -save-temps -o prog" -save-temps main.S f.s -o prog
same_as_gcc "link -save-temps without -o" -save-temps main.S f.s
same_as_gcc "link -save-temps=obj -o sub/prog" -save-temps=obj main.S f.s -o sub/prog
same_as_gcc "-S -save-temps on .S" -S -save-temps main.S
same_as_gcc "link -save-temps of one input with the output's stem" -save-temps main.S -o sub/main
same_as_gcc "link -save-temps of one input, output with a suffix" -save-temps main.S -o sub/main.exe
same_as_gcc "link -save-temps of one input and an object" -save-temps main.S lib.o -o sub/main
same_as_gcc "-S -P on .S (no line markers)" -S -P main.S
same_as_gcc "-c -P -save-temps on .S" -c -P -save-temps main.S
# Only .exe is removed from the link output for the auxiliary names: with
# -o sub/solo.o, the saved object is sub/solo.o-solo.o, not the output.
same_as_gcc "link -save-temps of one input, -o sub/solo.o" -save-temps solo.S -o sub/solo.o
same_as_gcc "link -save-temps of one .s input, -o sub/f.o" -nostartfiles -save-temps f.s -o sub/f.o
same_as_gcc "link -save-temps of one input, -o sub/solo.foo" -save-temps solo.S -o sub/solo.foo
same_as_gcc "link -save-temps of one input, -o sub/solo.exe" -save-temps solo.S -o sub/solo.exe
same_as_gcc "link -save-temps of one input, -o sub/solo.exe.exe" -save-temps solo.S -o sub/solo.exe.exe
same_as_gcc "link -save-temps of two inputs, -o sub/main.exe" -save-temps main.S f.s -o sub/main.exe
same_as_gcc "link -save-temps of one input, -o solo.o" -save-temps solo.S -o solo.o
# An explicit -save-temps=cwd saves in the current directory.
same_as_gcc "-c -save-temps=cwd -o sub/z.o" -c -save-temps=cwd main.S -o sub/z.o
same_as_gcc "-c -save-temps=cwd -o sub/z (no suffix)" -c -save-temps=cwd main.S -o sub/z
same_as_gcc "-c -save-temps=cwd without -o" -c -save-temps=cwd main.S f.s
same_as_gcc "link -save-temps=cwd -o sub/prog" -save-temps=cwd main.S f.s -o sub/prog
same_as_gcc "link -save-temps=cwd of one input -o sub/solo" -save-temps=cwd solo.S -o sub/solo
same_as_gcc "link -save-temps=cwd of one input -o sub/solo.exe" -save-temps=cwd solo.S -o sub/solo.exe
same_as_gcc "link -save-temps=cwd without -o" -save-temps=cwd main.S f.s
same_as_gcc "-save-temps=cwd -save-temps: the explicit form prevails" -c -save-temps=cwd -save-temps main.S -o sub/z.o
same_as_gcc "-save-temps -save-temps=cwd" -c -save-temps -save-temps=cwd main.S -o sub/z.o
same_as_gcc "-save-temps=cwd -save-temps=obj: the last prevails" -c -save-temps=cwd -save-temps=obj main.S -o sub/z.o
same_as_gcc "-save-temps=object" -c -save-temps=object main.S -o sub/z.o
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && gcc "${base[@]}" -c -H main.S -o g.o 2>"$out/hg.err"; "$cc" -c -H main.S -o l.o 2>"$out/hl.err")
grep -q '^\. hdr.h' "$out/hg.err" && grep -q '^\. hdr.h' "$out/hl.err" \
  && pass "-c -H on .S reports the include tree, as gcc" || fail "-c -H on .S: no include tree"

# As gcc, a build may write over one of its inputs: -c -save-temps a.S
# a.s saves a.s (the preprocessed a.S) over the input a.s, as gcc does.
cp "$tmpl/main.S" "$tmpl/a.S"; cp "$tmpl/f.s" "$tmpl/a.s"
same_as_gcc "-c -save-temps a.S a.s writes a.s over the input, as gcc" -c -save-temps a.S a.s
# Both succeed (gcc's and lean-cc's exit status agree, and lean-cc left
# no diagnostic and an a.o), and the a.s left is a.S preprocessed.
if [ -s "$out/l.stderr" ] || [ ! -s "$out/l/a.o" ]; then
  fail "-c -save-temps a.S a.s: failed: $(head -1 "$out/l.stderr")"
elif ! grep -q 'movl \$0, %eax' "$out/l/a.s" || grep -q 'RESULT\|^#include' "$out/l/a.s"; then
  fail "-c -save-temps a.S a.s: a.s is not a.S preprocessed"
else pass "-c -save-temps a.S a.s: succeeds, a.s is a.S preprocessed"; fi
rm -f "$tmpl/a.S"

rm -rf "$work"; cp -a "$tmpl" "$work"; mkdir "$work/maps"
(cd "$work" && "$cc" main.S f.s -Wl,-Map=maps -o sub/prog) && [ -s "$work/maps/prog.map" ] \
  && pass "-Wl,-Map=DIR writes DIR/prog.map, as gcc" || fail "-Wl,-Map=DIR"
# The assembler gcc selects with a -B file-name prefix (tools/customas)
# is the one that assembles.
rm -rf "$work"; cp -a "$tmpl" "$work"; mkdir "$work/tools"
printf '#!/bin/sh\necho "$@" >> "$(dirname "$0")/used"\nexec as "$@"\n' > "$work/tools/customas"; chmod +x "$work/tools/customas"
(cd "$work" && "$cc" -Btools/custom -c f.s -o l.o) && [ -s "$work/tools/used" ] && [ -s "$work/l.o" ] \
  && pass "-Btools/custom: lean-cc assembles with tools/customas" || fail "-Btools/custom"
rm -f "$tmpl/a.s"
# A C source the frontend refuses (a syntax error): no dependency file
# is published, a fresh one is absent and an earlier one survives
# (#378's second review).
printf 'int x = ;\n' > "$tmpl/bad.c"
rm -rf "$work"; cp -a "$tmpl" "$work"
if (cd "$work" && "$cc" -c -MD bad.c 2>"$out/bad.err"); then fail "-c -MD of a syntax error: accepted"
elif ! grep -q 'parse.expected-expression' "$out/bad.err"; then fail "-c -MD of a syntax error: not the frontend's refusal: $(head -1 "$out/bad.err")"
elif [ -e "$work/bad.d" ] || [ -e "$work/bad.o" ]; then fail "-c -MD of a syntax error: bad.d or bad.o written"
else
  echo 'seeded' > "$work/bad.d"; cp "$work/bad.d" "$out/bad.d.seed"
  if (cd "$work" && "$cc" -c -MD bad.c 2>"$out/bad.err"); then fail "-c -MD of a syntax error, a .d seeded: accepted"
  elif grep -q 'parse.expected-expression' "$out/bad.err" && cmp -s "$work/bad.d" "$out/bad.d.seed" && [ ! -e "$work/bad.o" ]; then
    pass "-c -MD of a C source the frontend refuses publishes no dependency file, an earlier one kept"
  else fail "-c -MD of a syntax error, a .d seeded: $(head -1 "$out/bad.err"); $(head -1 "$work/bad.d")"; fi
fi
rm -f "$tmpl/bad.c"
# A dependency output forwarded to the preprocessor cannot be kept private
# until compiled C succeeds, so it is refused, and nothing is written.
for f in "-Wp,-MF,public.d" "-Xpreprocessor -MF -Xpreprocessor public.d"; do
  rm -rf "$work"; cp -a "$tmpl" "$work"
  # shellcheck disable=SC2086
  if (cd "$work" && "$cc" -c -MD $f t.c 2>"$out/fw.err"); then fail "-c -MD $f of C: accepted"
  elif grep -q "'-MF' is not supported: a dependency-output option given through" "$out/fw.err" && [ ! -e "$work/public.d" ]; then
    pass "-c -MD $f of C: refused, nothing written"
  else fail "-c -MD $f of C: $(head -1 "$out/fw.err")"; fi
done
# The dependency helpers read options with their operands: with
# -MT -MFcustom the target is -MFcustom and the file is the default.
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -### -c -MD -MT -MFcustom t.c 2>"$out/mt.err") && grep -q '"-copy" "[^"]*" "t.d"$' "$out/mt.err" \
  && grep -q '"-MT" "-MFcustom"' "$out/mt.err" && pass "-c -MD -MT -MFcustom of C: file t.d, target -MFcustom" \
  || fail "-c -MD -MT -MFcustom of C: $(grep -- -copy "$out/mt.err")"
(cd "$work" && "$cc" -### -c -MD -MF ./output.o t.c -o output.o 2>"$out/al.err") && ! grep -q '"-copy"' "$out/al.err" \
  && pass "-c -MD -MF ./output.o -o output.o: the object is kept, as in gcc" || fail "-MF ./output.o would replace the object"
# ... and when the -MF path is another name of the object (#572:
# sub/../out.o, a symbolic link to it): gcc's object replaces the
# dependency file its preprocessor wrote there, and so does lean-cc's
# (the copy is skipped when it is the object's file). With -S, gcc's
# dependency file replaces the assembly, and so does lean-cc's.
# (A hard link to the object, made before the build, is another file once
# the assembler replaces out.o, as gcc's does; then both write it.)
for mf in "sub/../out.o" "lnk.o" "hl.o"; do
  for who in gcc lean; do
    rm -rf "$work"; cp -a "$tmpl" "$work"; mkdir -p "$work/sub"; ln -s out.o "$work/lnk.o"
    printf 'old\n' > "$work/out.o"; ln "$work/out.o" "$work/hl.o"
    if [ $who = gcc ]; then (cd "$work" && gcc "${base[@]}" -ffreestanding -c -MD -MF "$mf" t.c -o out.o 2>"$out/al.err")
    else (cd "$work" && "$cc" -c -MD -MF "$mf" t.c -o out.o 2>"$out/al.err"); fi
    rc=$?; k="exit $rc: $(file -b "$work/out.o" 2>/dev/null); $(file -b "$work/$mf" 2>/dev/null)"; eval "al_$who=\$k"
    cp "$work/$mf" "$out/al-$who.mf" 2>/dev/null || printf 'missing\n' > "$out/al-$who.mf"
  done
  case $al_gcc in "exit 0: "*relocatable*) ;; *) fail "-c -MD -MF $mf -o out.o: gcc (the control): $al_gcc" ;; esac
  [ "$al_lean" = "$al_gcc" ] && { [ "$mf" != hl.o ] || cmp -s "$out/al-gcc.mf" "$out/al-lean.mf"; } \
    && pass "-c -MD -MF $mf -o out.o: the object and the dependency path as gcc leaves them" \
    || fail "-c -MD -MF $mf -o out.o: lean-cc $al_lean; gcc $al_gcc"
done
# A -MF path that names a directory is not the object's name (#634:
# out.o/, out.o/., out.o/..): the copy is planned, and gcc cannot open
# it and fails, as lean-cc does, naming it.
for mf in out.o/ out.o/. out.o/..; do
  for who in gcc lean; do
    rm -rf "$work"; cp -a "$tmpl" "$work"
    if [ $who = gcc ]; then (cd "$work" && LC_ALL=C gcc "${base[@]}" -ffreestanding -c -MD -MF "$mf" t.c -o out.o 2>"$out/al-gcc.err")
    else (cd "$work" && "$cc" -c -MD -MF "$mf" t.c -o out.o 2>"$out/al.err"); fi
    eval "al_$who=\$?"
  done
  (cd "$work" && "$cc" -### -c -MD -MF "$mf" t.c -o out.o 2>"$out/al.plan") || al_lean="$al_lean; -### failed"
  grep -qF "opening dependency file $mf" "$out/al-gcc.err" || al_gcc="$al_gcc ($(head -1 "$out/al-gcc.err"))"
  [ "$al_gcc" = 1 ] && [ "$al_lean" = 1 ] && grep -qF "file: $mf" "$out/al.err" && grep -qF "\"-copy\" " "$out/al.plan" \
    && grep -qF "\"$mf\"" "$out/al.plan" && pass "-c -MD -MF $mf -o out.o: the copy is planned, and fails naming it, as in gcc" \
    || fail "-c -MD -MF $mf -o out.o: lean-cc exit $al_lean ($(head -1 "$out/al.err")); gcc exit $al_gcc"
done
# Several -c units whose shared dependency file is another name of one
# object: with -MF sub/../b.o a.S b.S gcc's last assembly leaves b.o an
# object, and so does lean-cc; with sub/../a.o, gcc's second preprocessor
# replaces a.o, while lean-cc keeps every object (a departure).
for t in b a; do
  for who in gcc lean; do
    rm -rf "$work"; cp -a "$tmpl" "$work"; mkdir -p "$work/sub"; cp "$work/main.S" "$work/a.S"; cp "$work/main.S" "$work/b.S"
    if [ $who = gcc ]; then (cd "$work" && gcc "${base[@]}" -c -MD -MF sub/../$t.o a.S b.S 2>"$out/al.err")
    else (cd "$work" && "$cc" -c -MD -MF sub/../$t.o a.S b.S 2>"$out/al.err"); fi
    rc=$?; k="exit $rc: $(file -b "$work/a.o" 2>/dev/null); $(file -b "$work/b.o" 2>/dev/null)"; eval "al_$who=\$k"
  done
  case $al_lean in "exit 0: "*relocatable*"; "*relocatable*) pass "-c -MD -MF sub/../$t.o a.S b.S: a.o and b.o are objects" ;;
    *) fail "-c -MD -MF sub/../$t.o a.S b.S: lean-cc $al_lean (gcc: $al_gcc)" ;; esac
  [ $t = b ] && case $al_gcc in "exit 0: "*relocatable*"; "*relocatable*) ;; *) fail "-c -MD -MF sub/../b.o a.S b.S: gcc (the control): $al_gcc" ;; esac
done
al_ok=1
for who in gcc lean; do
  rm -rf "$work"; cp -a "$tmpl" "$work"; mkdir -p "$work/sub"
  if [ $who = gcc ]; then (cd "$work" && gcc "${base[@]}" -ffreestanding -S -MD -MF sub/../out.s t.c -o out.s 2>"$out/al.err")
  else (cd "$work" && "$cc" -S -MD -MF sub/../out.s t.c -o out.s 2>"$out/al.err"); fi || al_ok=0
  cp "$work/out.s" "$out/al-$who.s" || al_ok=0
done
[ $al_ok = 1 ] && cmp -s "$out/al-gcc.s" "$out/al-lean.s" && grep -q '^out\.s: t\.c' "$out/al-lean.s" \
  && pass "-S -MD -MF sub/../out.s -o out.s: the dependency file replaces the assembly, as in gcc" \
  || fail "-S -MD -MF sub/../out.s -o out.s: $(head -1 "$out/al-lean.s" 2>/dev/null) (gcc: $(head -1 "$out/al-gcc.s" 2>/dev/null))"
# Several units with one dependency file (a link of several inputs with
# -o: each unit's is app.d; or one -MF): gcc writes each unit's rule
# there in turn, so only the last survives (the control) and a change to
# a header only an earlier unit read rebuilds nothing (where the file is
# the build's only record of it); lean-cc's file has
# every unit's rule, in order, each as gcc writes it for that unit alone
# (assembly with preprocessing too).
rm -rf "$work"; cp -a "$tmpl" "$work"
printf 'int ha;\n' > "$work/ha.h"; printf 'int hb;\n' > "$work/hb.h"; printf '#define HS 1\n' > "$work/hs.h"
printf '#include "ha.h"\nint main(void) { return 0; }\n' > "$work/ma.c"; printf '#include "hb.h"\nint fb;\n' > "$work/mb.c"
printf '#include "hs.h"\n\t.section .note.GNU-stack,"",@progbits\n' > "$work/ms.S"
(cd "$work" && gcc "${base[@]}" -ffreestanding -E -MD -MF gma.d -MQ app ma.c -o /dev/null \
  && gcc "${base[@]}" -ffreestanding -E -MD -MF gmb.d -MQ app mb.c -o /dev/null \
  && gcc "${base[@]}" -c -MD -MF gms.d -MQ app -x assembler-with-cpp ms.S -o /dev/null && cat gma.d gmb.d > gab.d && cat gma.d gms.d > gas.d) \
  || fail "multi-unit dependency references: gcc failed"
(cd "$work" && gcc "${base[@]}" -MD ma.c mb.c -o gapp && grep -q 'hb\.h' gapp.d && ! grep -q 'ha\.h' gapp.d) \
  && pass "-MD ma.c mb.c -o app (control): gcc's app.d has the last unit's rule only" \
  || fail "-MD ma.c mb.c -o app (control): gcc's app.d: $(tr '\n' '|' < "$work/gapp.d" 2>/dev/null)"
if (cd "$work" && "$cc" -MD ma.c mb.c -o app 2>"$out/mu.err") && cmp -s "$work/gab.d" "$work/app.d"; then
  pass "-MD ma.c mb.c -o app: app.d has both units' rules, each gcc's"
else fail "-MD ma.c mb.c -o app: $(head -1 "$out/mu.err") $(tr '\n' '|' < "$work/app.d" 2>/dev/null)"; fi
rm -f "$work/app.d"
if (cd "$work" && "$cc" -MD ma.c ms.S -o app 2>"$out/mu.err") && cmp -s "$work/gas.d" "$work/app.d"; then
  pass "-MD ma.c ms.S -o app: app.d has the C unit's and the assembly's rules"
else fail "-MD ma.c ms.S -o app: $(head -1 "$out/mu.err") $(tr '\n' '|' < "$work/app.d" 2>/dev/null)"; fi
(cd "$work" && gcc "${base[@]}" -ffreestanding -E -MD -MF gma.d ma.c -o /dev/null \
  && gcc "${base[@]}" -ffreestanding -E -MD -MF gmb.d mb.c -o /dev/null && cat gma.d gmb.d > gall.d) || fail "-c -MF all.d: the gcc references failed"
if (cd "$work" && "$cc" -c -MD -MF all.d ma.c mb.c 2>"$out/mu.err") && cmp -s "$work/gall.d" "$work/all.d"; then
  pass "-c -MD -MF all.d ma.c mb.c: all.d has both units' rules"
else fail "-c -MD -MF all.d ma.c mb.c: $(head -1 "$out/mu.err") $(tr '\n' '|' < "$work/all.d" 2>/dev/null)"; fi
# -save-temps of C keeps the preprocessed source, as gcc's (whatever
# happens to the compilation itself).
rm -rf "$work"; cp -a "$tmpl" "$work"; cp -a "$tmpl" "$out/gst"
(cd "$out/gst" && gcc "${base[@]}" -c -save-temps t.c 2>/dev/null)
(cd "$work" && "$cc" -c -save-temps t.c 2>/dev/null)
if [ -s "$work/t.i" ] && diff <(grep -v '^#' "$out/gst/t.i") <(grep -v '^#' "$work/t.i") >/dev/null; then
  pass "-c -save-temps of C keeps t.i, as gcc's"
else fail "-c -save-temps of C: t.i missing or not gcc's"; fi
rm -rf "$out/gst"

echo "# -x and input kinds"
same_as_gcc "-x assembler on a .txt" -c -x assembler notes.txt
same_as_gcc "-x assembler-with-cpp then -x none" -c -x assembler-with-cpp main.S -x none f.s
same_as_gcc "-xassembler joined" -c -xassembler notes.txt -o n.o
same_as_gcc "-x assembler from stdin" -c -x assembler - -o fromstdin.o
same_as_gcc "-c - without -x is an error" -c -
same_as_gcc "-c of several inputs" -c main.S f.s
same_as_gcc "-c -o with several inputs is an error" -c main.S f.s -o x.o
same_as_gcc "-c with an object input (unused)" -c f.s lib.o
same_as_gcc "missing input file" -c nosuch.s
same_as_gcc "-S on .s does nothing" -S f.s
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -x c++ t.c -E >/dev/null 2>&1) && fail "-x c++ must be rejected" || pass "-x c++ rejected"
(cd "$work" && "$cc" -x c-header t.c -E >/dev/null 2>&1) && fail "-x c-header must be rejected" || pass "-x c-header rejected"

echo "# -c -o names (Automake's AM_PROG_CC_C_O and friends)"
same_as_gcc "-c -o conftest2.o" -c f.s -o conftest2.o
same_as_gcc "-c -o 'odd name.o'" -c f.s -o "odd name.o"
same_as_gcc "-c -o sub/x.obj" -c f.s -o sub/x.obj
same_as_gcc "-c -o without suffix" -c f.s -o noext
same_as_gcc "-c -ojoined.o" -c f.s -ojoined.o
same_as_gcc "the last -o wins" -c f.s -o one.o -o two.o
same_as_gcc "-c -o into a missing directory fails" -c f.s -o nodir/x.o
same_as_gcc "-c -o - fails (no object on stdout)" -c f.s -o -
same_as_gcc "-pipe" -pipe -c f.s -o p.o
rm -rf "$work"; cp -a "$tmpl" "$work"
# A C file with odd output names: whatever happens, the options are parsed.
(cd "$work" && "$cc" -c t.c -o "sub/odd name.o" 2>"$out/codd.err")
if grep -q "unsupported option\|missing argument" "$out/codd.err"; then fail "-c -o odd name with C: $(head -1 "$out/codd.err")"
else pass "-c -o odd name with C input parses (outcome: $(head -1 "$out/codd.err" | cut -c1-50)...)"; fi

echo "# assembler options"
same_as_gcc "-Wa,--noexecstack" -c -Wa,--noexecstack f.s
same_as_gcc "-Wa,a,b with two options" -c -Wa,--noexecstack,--fatal-warnings f.s
same_as_gcc "-Xassembler" -c -Xassembler --noexecstack main.S
same_as_gcc "-Wa,-al listing" -c -Wa,-al f.s
# Operands are not options: in -Wa,-I,--32, --32 is the include directory.
same_as_gcc "-Wa,-I,--32 (an include directory named --32)" -c -Wa,-I,--32 f.s -o x.o
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -c -Wa,-I,--32 f.s -o x.o) && file -b "$work/x.o" | has "ELF 64-bit" \
  && pass "-Wa,-I,--32 gives an ELF64 object, as gcc" || fail "-Wa,-I,--32"
same_as_gcc "-Xassembler -I -Xassembler --64" -c -Xassembler -I -Xassembler --64 f.s -o x.o
same_as_gcc "-Wa,--defsym,-x=1 (an operand starting with a dash)" -c -Wa,--defsym,-x=1 f.s -o x.o
# GNU as takes --debug-prefix-map's operand as the next word too.
same_as_gcc "-Wa,--debug-prefix-map,-old=/src" -c -g -Wa,--debug-prefix-map,-old=/src f.s -o x.o
same_as_gcc "-Wa,--debug-prefix-map=OLD=NEW" -c -g -Wa,--debug-prefix-map="$work"=/src main.S -o x.o
same_as_gcc "-Wa,-march,generic64 (separate operand)" -c -Wa,-march,generic64 f.s -o x.o
# Legacy and no-op spellings that builds pass.
for f in -Wa,-gdwarf2 -Wa,-Qy -Wa,-Qn -Wa,--gdwarf-5 -Wa,-O2 -Wa,--compress-debug-sections=zlib -Wa,-mrelax-relocations=no; do
  same_as_gcc "$f" -c -g "$f" main.S -o x.o
done
# Words this assembler does not take are refused.
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -Wa,-K -c f.s -o x.o 2>"$out/asu.err") && fail "-Wa,-K accepted" \
  || { grep -q "unsupported assembler option '-K'" "$out/asu.err" && ! (cd "$work" && gcc -Wa,-K -c f.s -o g.o 2>/dev/null) \
       && pass "-Wa,-K refused (this assembler refuses it too)" || fail "-Wa,-K: $(head -1 "$out/asu.err")"; }
# The assembler may not be told to produce another target than the one
# lean-cc fixes, whatever the spelling.
KIND="ELF 32-bit" rejected -Wa,--32 -m64
KIND="ELF 32-bit" rejected -Wa,--noexecstack,--x32
KIND="ELF 32-bit" rejected -Xassembler --32
# GNU as reads abbreviated long options with one dash or two.
for f in -Wa,-32 -Wa,-x32 -Wa,--x3 -Wa,-3 -Wa,--x "-Xassembler -x32" -Wa,-I,inc,--32 -Wa,--defsym,a=1,--32; do
  # shellcheck disable=SC2086
  KIND="ELF 32-bit" rejected $f
done
for f in -Wa,-64 -Wa,--64 "-Xassembler --6"; do
  # shellcheck disable=SC2086
  KIND="ELF 64-bit" rejected $f
done
# Words the assembler model does not classify are refused, as are
# response files, which as would read after lean-cc's checks.
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -Wa,--bogus-option-for-the-test -c f.s -o x.o 2>"$out/asu.err") && fail "unknown -Wa, word accepted" \
  || { grep -q "unsupported assembler option '--bogus-option-for-the-test'" "$out/asu.err" \
       && pass "an -Wa, word the assembler model does not know is refused" || fail "unknown -Wa, word: $(head -1 "$out/asu.err")"; }
rm -rf "$work"; cp -a "$tmpl" "$work"; printf -- '--32\n' > "$work/as.rsp"
(cd "$work" && gcc -Wa,@as.rsp -c f.s -o g.o) && file -b "$work/g.o" | has "ELF 32-bit" \
  || fail "-Wa,@file: gcc's assembler does not read --32 from it (test setup)"
(cd "$work" && "$cc" -Wa,@as.rsp -c f.s -o l.o 2>"$out/rsp.err") && fail "-Wa,@file accepted" \
  || { grep -q "'-Wa,@as.rsp' is not supported: a response file" "$out/rsp.err" && [ ! -e "$work/l.o" ] \
       && pass "-Wa,@file refused (the assembler would read --32 from it)" || fail "-Wa,@file: $(head -1 "$out/rsp.err")"; }
(cd "$work" && "$cc" -Xassembler @as.rsp -c f.s -o l.o 2>/dev/null) && fail "-Xassembler @file accepted" \
  || pass "-Xassembler @file refused"
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && as -32 f.s -o a32.o 2>/dev/null) && file "$work/a32.o" | has "ELF 32-bit" \
  && pass "as -32 does make an ELF32 object (why -Wa,-32 is refused)" || fail "as -32 (test setup)"

echo "# tool selection (-B)"
rm -rf "$work"; cp -a "$tmpl" "$work"; mkdir "$work/tools"
printf '#!/bin/sh\necho "$@" >> "$(dirname "$0")/used"\nexec as "$@"\n' > "$work/tools/as"; chmod +x "$work/tools/as"
(cd "$work" && gcc -B tools/ -c f.s -o g.o) && [ -s "$work/tools/used" ] || fail "-B: gcc does not use tools/as (test setup)"
rm -f "$work/tools/used"
[ "$(cd "$work" && "$cc" -B tools/ -print-prog-name=as)" == "$(cd "$work" && gcc -B tools/ -print-prog-name=as)" ] \
  && pass "-B: -print-prog-name=as as gcc" || fail "-B: -print-prog-name=as"
# An empty program prefix is kept as an operand.
[ "$(cd "$work" && "$cc" -B '' -print-prog-name=as 2>&1)" == "$(cd "$work" && gcc -B '' -print-prog-name=as 2>&1)" ] \
  && pass "-B '' -print-prog-name=as as gcc" || fail "-B '': $(cd "$work" && "$cc" -B '' -print-prog-name=as 2>&1)"
same_as_gcc "-B '' when assembling" -B '' -c f.s -o b.o
rm -rf "$work"; cp -a "$tmpl" "$work"; mkdir "$work/tools"
printf '#!/bin/sh\necho "$@" >> "$(dirname "$0")/used"\nexec as "$@"\n' > "$work/tools/as"; chmod +x "$work/tools/as"
# An operand of another option is not a tool selector.
[ "$(cd "$work" && "$cc" -include -Btools/ -print-prog-name=as)" == "$(cd "$work" && gcc -include -Btools/ -print-prog-name=as)" ] \
  && pass "-include -Btools/: the operand is a header name, not a program prefix (as gcc)" || fail "-include -Btools/ taken for -B"
for q in -print-prog-name=ld -print-prog-name=ld.gold -print-file-name=libc.so; do
  [ "$("$cc" -fuse-ld=gold "$q")" == "$(gcc -fuse-ld=gold "$q")" ] \
    && pass "-fuse-ld=gold $q as gcc" || fail "-fuse-ld=gold $q: $("$cc" -fuse-ld=gold "$q") vs $(gcc -fuse-ld=gold "$q")"
done
# With C input, -B is refused (lean-c-frontend's preprocessor cannot be
# selected with it), so the generated code is never assembled by a tool
# the frontend did not see; nothing is written.
(cd "$work" && "$cc" -B tools/ -c a.c -o fx.o 2>"$out/b.err") && fail "-B with C input: accepted" \
  || { grep -q "is not supported with C input" "$out/b.err" && [ ! -e "$work/fx.o" ] && [ ! -e "$work/tools/used" ] \
       && pass "-B with C input: refused before anything runs" || fail "-B with C input: $(head -1 "$out/b.err")"; }
rm -f "$work/tools/used"
(cd "$work" && "$cc" -B tools/ -c f.s -o l.o) && [ -s "$work/tools/used" ] \
  && pass "-B: the selected assembler assembles user assembly" || fail "-B: user assembly"

echo "# link"
same_as_gcc "link .S, .s, an object and an archive in order" main.S lib.o -L. -lfx -o prog
same_as_gcc "link order matters: archive before its user fails" -L. -lfx main.S -o prog
same_as_gcc "-Wl, options" main.S f.s -Wl,--as-needed -Wl,-z,relro,-z,now -Wl,--hash-style=gnu -o prog
rm -rf "$work"; cp -a "$tmpl" "$work"
# A link map names the (temporary) objects, so it is checked, not compared.
(cd "$work" && "$cc" main.S lib.o -Wl,-Map=prog.map -o prog) && grep -q "lib.o" "$work/prog.map" \
  && pass "-Wl,-Map= writes the map" || fail "-Wl,-Map="
same_as_gcc "-Xlinker" main.S f.s -Xlinker --build-id=none -Xlinker -z -Xlinker now -o prog
same_as_gcc "-Wl,--start-group" main.S -Wl,--start-group libfx.a -Wl,--end-group -o prog
same_as_gcc "-l with a separate argument" main.S -L . -l fx -o prog
same_as_gcc "-pie" -pie main.S f.s -o prog
same_as_gcc "-no-pie" -no-pie main.S f.s -o prog
same_as_gcc "-static (as the host's static libc allows)" -static main.S f.s -o prog
same_as_gcc "-rdynamic -s" -rdynamic -s main.S f.s -o prog
same_as_gcc "-pthread" -pthread main.S f.s -o prog
same_as_gcc "-static-libgcc" -static-libgcc main.S f.s -o prog
same_as_gcc "-u and -z" -u f -z now main.S lib.o -o prog
same_as_gcc "-fuse-ld=bfd" -fuse-ld=bfd main.S f.s -o prog
same_as_gcc "-flto at link time" -flto main.S f.s -o prog
same_as_gcc "-nostdlib -nostartfiles" -nostdlib -nostartfiles f.s -Wl,-e,f -o prog
same_as_gcc "-r (relocatable link)" -r main.S f.s -o both.o
same_as_gcc "unresolved symbol fails" main.S -o prog
same_as_gcc "-o a.out by default" main.S f.s
same_as_gcc "-Wl,--version alone (Meson's linker probe)" -Wl,--version
same_as_gcc "-Wl,-G,8 is a small-data size, not a shared link" main.S f.s -Wl,-G,8 -o prog
same_as_gcc "-Wl,-G,0x10 (a hexadecimal size)" main.S f.s -Wl,-G,0x10 -o prog
same_as_gcc "-Wl,-s is --strip-all, not --shared" main.S f.s -Wl,-s -o prog
# Options builds pass to the linker (the tables are checked entry by entry
# against the host's ld in tests/driver/tooltables.sh).
for f in -Wl,--sysroot=/ -Wl,-w -Wl,--no-warnings -Wl,-O1 -Wl,--no-add-needed -Wl,-soname,libx.so.1 \
         -Wl,-rpath,/opt/lib -Wl,--version-script,vers.map -Wl,--gc-sections -Wl,--build-id=sha1 \
         -Wl,-z,noexecstack -Wl,--export-dynamic -Wl,-Bsymbolic-functions -Wl,--sort-common \
         -Wl,--defsym,-sym=0x10; do
  same_as_gcc "$f" main.S f.s "$f" -o prog
done
# One dash and o: ld reads -omagic as -o magic, which gcc does not let
# through, so it is refused (--omagic is the option).
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && gcc -nostartfiles f.s -Wl,-omagic -o g 2>/dev/null) && [ -e "$work/magic" ] && [ ! -e "$work/g" ] \
  || fail "-Wl,-omagic: ld does not write 'magic' (test setup)"
(cd "$work" && "$cc" main.S f.s -Wl,-omagic -o prog 2>"$out/om.err") && fail "-Wl,-omagic accepted" \
  || { grep -q "unsupported linker option '-omagic'" "$out/om.err" && pass "-Wl,-omagic (-o magic) refused" || fail "-Wl,-omagic: $(head -1 "$out/om.err")"; }
same_as_gcc "-Wl,--omagic" main.S f.s -Wl,--omagic -o prog
# Options this host's linker refuses in every executable link lean-cc
# allows (some are shared-link options, outside lean-cc's -shared profile), or, for
# -EB (big-endian objects, a change of target), ignores with a warning
# (binutils 2.42); lean-cc refuses them all. -format is --format for ld
# 2.41 but -f ormat for 2.42, so it is refused too (--format is accepted).
for f in -Wl,-EB -Wl,--kill-at -Wl,--subsystem=console -Wl,-f,libx.so -Wl,--no-define-common \
         -Wl,-format,elf64-x86-64; do
  rm -rf "$work"; cp -a "$tmpl" "$work"
  if (cd "$work" && "$cc" main.S f.s "$f" -o prog 2>"$out/ldr.err"); then fail "$f accepted"
  elif (cd "$work" && gcc main.S f.s "$f" -o g 2>"$out/ldg.err"); then
    if [ "$f" = -Wl,-EB ] && grep -q "endianness" "$out/ldg.err"; then
      pass "$f refused (this ld ignores the big-endian request with a warning)"
    elif [ "$f" = -Wl,-format,elf64-x86-64 ] && grep -q "unsupported linker option '-format'" "$out/ldr.err"; then
      pass "$f refused (read differently by ld 2.41 and 2.42)"
    else fail "$f: gcc links with it (refusal not justified)"; fi
  else pass "$f refused (ld fails with it too: $(head -1 "$out/ldr.err" | cut -c1-50)...)"; fi
done
same_as_gcc "-Wl,--format,elf64-x86-64" main.S f.s -Wl,--format,elf64-x86-64 -o prog
rm -rf "$work"; cp -a "$tmpl" "$work"
# gcc places -L outside the words it passes in order, so -Map's operand is -shared.
(cd "$work" && gcc main.S f.s -Wl,-Map -L. -Wl,-shared -o gprog) && [ -s "$work/-shared" ] \
  || fail "-Wl,-Map -L. -Wl,-shared: gcc refuses it (test setup)"
rm -f "$work/-shared"
(cd "$work" && "$cc" main.S f.s -Wl,-Map -L. -Wl,-shared -o prog) && [ -s "$work/-shared" ] && [ -x "$work/prog" ] \
  && pass "-Wl,-Map -L. -Wl,-shared: operand boundaries after gcc's grouping" || fail "-Wl,-Map -L. -Wl,-shared"
# Each spelling ld reads as --shared does make a shared object.
for w in --share -sh -Bsh; do
  rm -rf "$work"; cp -a "$tmpl" "$work"
  (cd "$work" && gcc -nostartfiles -Wl,$w f.s -o so 2>/dev/null) && file "$work/so" | has "shared object" \
    && pass "ld reads $w as --shared (why -Wl,$w is refused)" || fail "ld $w (test setup)"
done
rm -rf "$work"; cp -a "$tmpl" "$work"
# The map names the (temporary) objects, so it is checked, not compared.
(cd "$work" && gcc main.S f.s -Wl,-Map,-shared -o gprog) && [ -s "$work/-shared" ] || fail "-Wl,-Map,-shared: gcc refuses it (test setup)"
rm -f "$work/-shared"
(cd "$work" && "$cc" main.S f.s -Wl,-Map,-shared -o prog) && [ -s "$work/-shared" ] && [ -x "$work/prog" ] \
  && pass "-Wl,-Map,-shared: -shared is the map's file name, as in gcc" || fail "-Wl,-Map,-shared"
# Each is controlled by a link with gcc that gives what it asks for.
# -shared itself is the driver's checked shared link (PIC PR 6b; tests/run.sh).
KIND="pie executable" NOKIND="interpreter" rejected -static-pie
for f in -Wl,-shared -Wl,--shared "-Xlinker -shared" -Wl,-G "-Xlinker -G" \
         -Wl,-Map,m.map,-shared -Wl,-Bshareable -Wl,--share -Wl,-sh -Wl,-Bsh "-Xlinker --sha"; do
  # shellcheck disable=SC2086
  KIND="shared object" rejected $f
done
rm -rf "$work"; cp -a "$tmpl" "$work"; printf -- '--shared\n' > "$work/ld.rsp"
(cd "$work" && gcc -nostartfiles -Wl,@ld.rsp f.s -o gso) && file -b "$work/gso" | has "shared object" \
  || fail "-Wl,@file: gcc's linker does not read --shared from it (test setup)"
(cd "$work" && "$cc" -nostartfiles -Wl,@ld.rsp f.s -o lso 2>"$out/rsp.err") && fail "-Wl,@file accepted" \
  || { grep -q "'-Wl,@ld.rsp' is not supported: a response file" "$out/rsp.err" && [ ! -e "$work/lso" ] \
       && pass "-Wl,@file refused (the linker would read --shared from it)" || fail "-Wl,@file: $(head -1 "$out/rsp.err")"; }
(cd "$work" && "$cc" -nostartfiles -Xlinker @ld.rsp f.s -o lso 2>/dev/null) && fail "-Xlinker @file accepted" \
  || pass "-Xlinker @file refused"
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -Wl,--bogus-option-for-the-test main.S f.s -o prog 2>"$out/ldu.err") && fail "unknown -Wl, word accepted" \
  || { grep -q "unsupported linker option '--bogus-option-for-the-test'" "$out/ldu.err" && pass "an -Wl, word the linker model does not know is refused" \
       || fail "unknown -Wl, word: $(head -1 "$out/ldu.err")"; }

echo "# queries"
# The answer and the exit status are gcc's (a query gcc cannot answer, such
# as -print-sysroot-headers-suffix without a configured suffix, fails).
for q in -print-prog-name=ld -print-prog-name=as -print-file-name=libc.so -print-file-name=crt1.o \
         -print-search-dirs -print-libgcc-file-name -print-multi-directory -print-multi-lib \
         -print-multi-os-directory -print-multiarch -print-sysroot -print-sysroot-headers-suffix; do
  lo=$("$cc" "$q" 2>"$out/q.err"); lr=$?; go=$(gcc "$q" 2>/dev/null); gr=$?
  if [ "$lo" == "$go" ] && [ $((lr == 0)) -eq $((gr == 0)) ]; then
    if [ "$gr" -ne 0 ] && ! [ -s "$out/q.err" ]; then fail "$q: fails without a diagnostic"
    else pass "$q as gcc (exit $gr)"; fi
  else fail "$q (gcc exit $gr, lean-cc exit $lr)"; fi
done
"$cc" --version > "$out/v.txt" && head -1 "$out/v.txt" | has "^lean-cc " \
  && grep -qF "$(gcc --version | head -1)" "$out/v.txt" \
  && pass "--version names lean-cc and the host toolchain" || fail "--version"
[ "$("$cc" -dumpversion)" == "$("$cc" -dumpfullversion)" ] && [ -n "$("$cc" -dumpversion)" ] \
  && pass "-dumpversion, -dumpfullversion" || fail "-dumpversion"
[ "$("$cc" -dumpmachine)" == "x86_64-pc-linux-gnu" ] && pass "-dumpmachine" || fail "-dumpmachine"
"$cc" --help | has "^Usage: lean-cc" && pass "--help" || fail "--help"
"$cc" -v 2> "$out/v.err" && grep -q "^lean-cc version" "$out/v.err" && grep -q "^Target: " "$out/v.err" \
  && pass "-v alone reports the version and exits 0, as gcc" || fail "-v alone"
gcc -v 2>/dev/null && pass "gcc -v alone exits 0 too" || fail "gcc -v alone"

echo "# -v and -###"
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -v main.S f.s -o prog 2>"$out/link-v.err") && grep -q "collect2" "$out/link-v.err" \
  && grep -q '^ "gcc" ' "$out/link-v.err" \
  && pass "-v shows each step and the host's link line (CMake's implicit link parsing)" || fail "-v link"
(cd "$work" && "$cc" -v -E main.S 2>"$out/cpp-v.err" >/dev/null) && grep -q "#include <...> search starts here" "$out/cpp-v.err" \
  && pass "-v -E shows the include search list (CMake's implicit include parsing)" || fail "-v -E"
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -### main.S f.s -o prog 2>"$out/dry.err") && [ ! -e "$work/prog" ] \
  && grep -q '^ "gcc" .*"-o" "prog"$' "$out/dry.err" && pass "-### prints the steps and runs none" || fail "-###"
(cd "$work" && "$cc" -### a.c -c -o fx.o 2>"$out/dry2.err") && [ ! -e "$work/fx.o" ] \
  && grep -q '"lean-cc" "-cc1" "a.c"' "$out/dry2.err" && pass "-### shows the in-process compilation" || fail "-### compile"
same_as_gcc "-### -c of a missing input prints the plan" -### -c missing.c
same_as_gcc "-### -E of a missing input prints the plan" -### -E missing.c
rm -rf "$work"; cp -a "$tmpl" "$work"
# With nowhere to make a scratch directory, a dry run still prints its plan.
(cd "$work" && TMPDIR="$out/no-such-dir" "$cc" -### a.c -c -o fx.o 2>"$out/dry3.err") \
  && grep -q '"-cc1"' "$out/dry3.err" && [ ! -e "$out/no-such-dir" ] \
  && pass "-### makes no scratch directory" || fail "-### needs a scratch directory: $(tail -1 "$out/dry3.err")"

echo "# review round 5"
# refused_with DESC PATTERN ARGS...: lean-cc fails, with a diagnostic
# matching PATTERN, and the work tree is the template's (nothing written).
refused_with() {
  local desc=$1 pat=$2; shift 2
  rm -rf "$work"; cp -a "$tmpl" "$work"
  if (cd "$work" && "$cc" "$@" >/dev/null 2>"$out/r5.err" </dev/null); then fail "$desc: accepted"
  elif ! grep -q -- "$pat" "$out/r5.err"; then fail "$desc: $(head -1 "$out/r5.err")"
  elif ! diff -r "$tmpl" "$work" >/dev/null; then fail "$desc: refused, but files changed: $(diff -rq "$tmpl" "$work" | head -1)"
  else pass "$desc: refused, nothing written"; fi
}
# -ffreestanding changes __STDC_HOSTED__, which the frontend predefines as
# 1, so C is not checked under it; -fhosted undoes it; -E keeps it.
printf '#if __STDC_HOSTED__\nint x;\n#else\nint f(void) { for (;;) {} }\n#endif\n' > "$tmpl/fs.c"
refused_with "-fsyntax-only -ffreestanding" "'-ffreestanding' is not supported" -fsyntax-only -ffreestanding fs.c
refused_with "-c -save-temps -ffreestanding" "'-ffreestanding' is not supported" -c -save-temps -ffreestanding fs.c
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -fsyntax-only -ffreestanding -fhosted fs.c) && pass "-ffreestanding -fhosted: checked as hosted" \
  || fail "-ffreestanding -fhosted"
same_as_gcc "-E -ffreestanding (the host preprocessor's __STDC_HOSTED__)" -E -ffreestanding fs.c
rm -f "$tmpl/fs.c"
# Issue #19: the frontend's preprocessor does not apply the macro prefix
# maps, so C input under one is refused, before any step runs (also with
# -save-temps, whose files the host preprocessor would write first);
# -fdebug-prefix-map maps only debug information. -H prints no include
# tree under -fsyntax-only, so it is refused there.
printf 'int f(void) { return sizeof __FILE__; }\n' > "$tmpl/pm.c"
refused_with "-fmacro-prefix-map with C input" "'-fmacro-prefix-map=$work=/src' is not supported with C input" -fsyntax-only -fmacro-prefix-map="$work"=/src "$work/pm.c"
refused_with "-ffile-prefix-map with C input" "'-ffile-prefix-map=pm.c=pm.c' is not supported with C input" -c -ffile-prefix-map=pm.c=pm.c pm.c -o pm.o
refused_with "-save-temps -fmacro-prefix-map with C input" "is not supported with C input" -c -save-temps -fmacro-prefix-map=/x=/y pm.c
# Preprocessing alone is the host gcc's and applies the map (Codex round 10
# on PR #155).
same_as_gcc "-E -fmacro-prefix-map=pm=MAPPED pm.c, as gcc" -E -fmacro-prefix-map=pm=MAPPED pm.c
grep -q '"MAPPED.c"' "$out/l.stdout" && pass "-E -fmacro-prefix-map: __FILE__ mapped" || fail "-E -fmacro-prefix-map: __FILE__ not mapped: $(grep -m1 sizeof "$out/l.stdout")"
# And -MM: a mapped __FILE__ in an #include picks another header, which
# the rule names (Codex round 23 on PR #155).
mkdir -p "$tmpl/pmi" "$tmpl/alt"; printf '#include __FILE__\n' > "$tmpl/pmi/pmi.c"; printf '/* mapped */\n' > "$tmpl/alt/pmi.c"
same_as_gcc "-MM -I. -fmacro-prefix-map=pmi/=alt/ pmi/pmi.c, as gcc" -MM -I. -fmacro-prefix-map=pmi/=alt/ pmi/pmi.c
grep -q 'alt/pmi\.c' "$out/l.stdout" && pass "-MM -fmacro-prefix-map: the rule names the mapped header" || fail "-MM -fmacro-prefix-map: $(head -2 "$out/l.stdout")"
rm -rf "$tmpl/pmi" "$tmpl/alt"
refused_with "-fsyntax-only -fmacro-prefix-map" "is not supported with C input" -fsyntax-only -fmacro-prefix-map=/a=/b pm.c
refused_with "-### -fsyntax-only -fmacro-prefix-map with C input" "is not supported with C input" -### -fsyntax-only -fmacro-prefix-map=/x=/y pm.c
refused_with "-c -fmacro-prefix-map" "is not supported with C input" -c -fmacro-prefix-map=/a=/b pm.c -o pm.o
refused_with "-nostdlib -fmacro-prefix-map" "is not supported with C input" -nostdlib -fmacro-prefix-map=/a=/b pm.c -o pm.out
# A freestanding link refused for the map before any scratch directory
# is made (Codex rounds 8 and 11 on PR #155): its TMPDIR cannot be written,
# so making one first would fail otherwise.
rm -rf "$work"; cp -a "$tmpl" "$work"; mkdir -m 500 "$work/tmp"
if [ -w "$work/tmp" ]; then skip "-nostdlib -fmacro-prefix-map scratch test (a mode-500 directory is writable here)"
elif (cd "$work" && TMPDIR="$work/tmp" "$cc" -nostdlib -fmacro-prefix-map=/x=/y pm.c -o fs 2>"$out/pmf.err"); then fail "-nostdlib -fmacro-prefix-map: accepted"
elif grep -q "is not supported with C input" "$out/pmf.err" && [ -z "$(ls -A "$work/tmp")" ] && [ ! -e "$work/fs" ]; then pass "-nostdlib -fmacro-prefix-map: refused, no scratch directory left"
else fail "-nostdlib -fmacro-prefix-map: $(head -1 "$out/pmf.err") $(ls -A "$work/tmp")"; fi
# An option the frontend refuses is refused before the code-model
# probe: no gcc runs (a logging gcc first on PATH), and with an
# unwritable TMPDIR the frontend's refusal is still the diagnostic.
mkdir -p "$work/loggcc"
# shellcheck disable=SC2016
printf '#!/bin/sh\necho "$*" >> "$LOGGCC_LOG"\nexec "$LOGGCC_REAL" "$@"\n' > "$work/loggcc/gcc" && chmod +x "$work/loggcc/gcc"
logcc() { (cd "$work" && LOGGCC_LOG="$work/loggcc/calls" LOGGCC_REAL="$(command -v gcc)" PATH="$work/loggcc:$PATH" "$cc" "$@"); }
cp "$work/pm.c" "$out/pm.c.orig"
if ! logcc -c pm.c -o ok.o 2>"$out/pmi.err" || [ ! -s "$work/loggcc/calls" ]; then fail "-isystem: the logging gcc records no call of a plain -c: $(head -1 "$out/pmi.err")"
else
  rm -f "$work/loggcc/calls"
  if logcc -isystem . -c pm.c -o fs.o 2>"$out/pmi.err"; then fail "-isystem: accepted"
  elif grep -q "'-isystem' is not supported with C input" "$out/pmi.err" && [ ! -s "$work/loggcc/calls" ]; then pass "-isystem: refused before the PIE probe, with no gcc run"
  else fail "-isystem: $(head -1 "$out/pmi.err"), gcc runs: $(wc -l < "$work/loggcc/calls" 2>/dev/null)"; fi
  rm -f "$work/loggcc/calls"; cp "$work/pm.c" "$work/pm2.c"
  if logcc -c -isystem . pm.c pm2.c -o one.o 2>"$out/pmi.err"; then fail "-c -isystem with two sources and -o: accepted"
  elif grep -q "cannot specify -o with -c" "$out/pmi.err" && [ ! -s "$work/loggcc/calls" ]; then pass "-c -isystem with two sources and -o: the planning refusal first, with no gcc run"
  else fail "-c -isystem with two sources and -o: $(head -1 "$out/pmi.err")"; fi
  for f in "-Wp,-MF,dep.d" "-Xpreprocessor -MF -Xpreprocessor dep.d"; do
    rm -f "$work/loggcc/calls"
    # shellcheck disable=SC2086
    if logcc -c -MD $f pm.c -o fs.o 2>"$out/pmi.err"; then fail "-c -MD $f: accepted"
    elif grep -q "a dependency-output option given through" "$out/pmi.err" && [ ! -s "$work/loggcc/calls" ]; then pass "-c -MD $f: refused before the PIE probe, with no gcc run"
    else fail "-c -MD $f: $(head -1 "$out/pmi.err"), gcc runs: $(wc -l < "$work/loggcc/calls" 2>/dev/null)"; fi
  done
  rm -f "$work/loggcc/calls"
  if logcc -nostdlib -fmacro-prefix-map=/x=/y pm.c -o fs 2>"$out/pmi.err"; then fail "-nostdlib -fmacro-prefix-map: accepted"
  elif grep -q "'-fmacro-prefix-map=/x=/y' is not supported with C input" "$out/pmi.err" && [ ! -s "$work/loggcc/calls" ]; then pass "-nostdlib -fmacro-prefix-map: refused before the PIE probe, with no gcc run"
  else fail "-nostdlib -fmacro-prefix-map: $(head -1 "$out/pmi.err"), gcc runs: $(wc -l < "$work/loggcc/calls" 2>/dev/null)"; fi
  rm -f "$work/loggcc/calls"
  if logcc -isystem . -fmacro-prefix-map=/x=/y -c pm.c -o fs.o 2>"$out/pmi.err"; then fail "-isystem -fmacro-prefix-map: accepted"
  elif grep -q "'-isystem' is not supported with C input" "$out/pmi.err" && [ ! -s "$work/loggcc/calls" ]; then pass "-isystem -fmacro-prefix-map: the frontend refusal first, with no gcc run"
  else fail "-isystem -fmacro-prefix-map: $(head -1 "$out/pmi.err"), gcc runs: $(wc -l < "$work/loggcc/calls" 2>/dev/null)"; fi
  rm -f "$work/loggcc/calls"
  if logcc -fsyntax-only -Wa,-al=listing -isystem . pm.c 2>"$out/pmi.err"; then fail "-fsyntax-only -Wa,-al -isystem: accepted"
  elif grep -q "'-isystem' is not supported with C input" "$out/pmi.err" && [ ! -s "$work/loggcc/calls" ]; then pass "-fsyntax-only -Wa,-al -isystem: the frontend refusal, with no gcc run"
  else fail "-fsyntax-only -Wa,-al -isystem: $(head -1 "$out/pmi.err"), gcc runs: $(wc -l < "$work/loggcc/calls" 2>/dev/null)"; fi
fi
if [ -w "$work/tmp" ]; then skip "-isystem scratch test (a mode-500 directory is writable here)"
elif (cd "$work" && TMPDIR="$work/tmp" "$cc" -isystem . -c pm.c -o fs.o 2>"$out/pmi.err"); then fail "-isystem with an unwritable TMPDIR: accepted"
elif grep -q "'-isystem' is not supported with C input" "$out/pmi.err" && [ -z "$(ls -A "$work/tmp")" ]; then pass "-isystem with an unwritable TMPDIR: the frontend refusal, no scratch directory left"
else fail "-isystem with an unwritable TMPDIR: $(head -1 "$out/pmi.err") $(ls -A "$work/tmp")"; fi
chmod 700 "$work/tmp"
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -c -fdebug-prefix-map="$work"=/src pm.c -o pm.o) && pass "-fdebug-prefix-map with C input: compiled" \
  || fail "-fdebug-prefix-map with C input"
refused_with "-fsyntax-only -H" "'-H' is not supported with -fsyntax-only" -fsyntax-only -H pm.c
rm -f "$tmpl/pm.c"
# Issue #19: a symbol operand names no file read: the output 'main' may
# exist already.
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -nostdlib -Wl,-e,f f.s -o f && "$cc" -nostdlib -Wl,-e,f f.s -o f) \
  && pass "-Wl,-e,f -o f rebuilt" || fail "-Wl,-e,f -o f rebuilt"
mkdir "$tmpl/vs"; printf '{ global: *; };\n' > "$tmpl/vs/v.map"
# Rebuilds: a source whose text has INPUT (it reaches ld as an object), a
# thin archive with a member INPUT.o.
rm -rf "$work"; cp -a "$tmpl" "$work"
printf '# INPUT GROUP\n\t.text\n\t.globl f\nf:\n\tret\n' > "$work/src.s"
(cd "$work" && "$cc" -nostdlib src.s -Wl,-e,f -o s1 && "$cc" -nostdlib src.s -Wl,-e,f -o s1) \
  && pass "a source with INPUT in a comment rebuilt" || fail "a source with INPUT in a comment rebuilt"
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && printf '\t.text\n\t.globl g\ng:\n\tret\n' > g.s && as g.s -o INPUT.o && ar rcT thin.a INPUT.o \
  && "$cc" -nostdlib f.s thin.a -Wl,-e,f -o t1 && "$cc" -nostdlib f.s thin.a -Wl,-e,f -o t1) \
  && pass "a thin archive with a member INPUT.o rebuilt" || fail "a thin archive rebuilt"
# A joined operand that starts like a collect2 word reaches ld whole: a
# rebuild with it is no refusal (Codex round 22 on PR #155).
rm -rf "$work"; cp -a "$tmpl" "$work"; printf '{ global: f; local: *; };\n' > "$work/-flto.map"
(cd "$work" && "$cc" -nostdlib f.s -Wl,-e,f -Wl,--version-script=-flto.map -o jv && "$cc" -nostdlib f.s -Wl,-e,f -Wl,--version-script=-flto.map -o jv) \
  && pass "a rebuild with --version-script=-flto.map" || fail "a rebuild with --version-script=-flto.map"
# gcc passes collect2 the driver's own -fuse-ld=bfd, which it consumes:
# an ordinary rebuild with it is no refusal (Codex round 21 on PR #155).
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -nostdlib f.s -Wl,-e,f -fuse-ld=bfd -o fl && "$cc" -nostdlib f.s -Wl,-e,f -fuse-ld=bfd -o fl) \
  && pass "a rebuild with the driver's -fuse-ld=bfd" || fail "a rebuild with the driver's -fuse-ld=bfd"
# An x86-64 COFF object ld reads without -b is no linker script, whatever
# its symbols are named (Codex round 11 on PR #155).
if printf '\t.text\n\t.globl INPUT\nINPUT:\n\tret\n' > "$work/coff.s" && as "$work/coff.s" -o "$work/coff.o" && objcopy -O pe-x86-64 "$work/coff.o" "$work/c.coff" 2>/dev/null; then
  (cd "$work" && "$cc" -r c.coff -o cr.o && "$cc" -r c.coff -o cr.o) && pass "-r of a COFF object with a symbol INPUT: rebuilt" || fail "-r of a COFF object rebuilt"
else skip "objcopy cannot write pe-x86-64"; fi
# A BigObj COFF object and a PE file whose signature lies past the first
# 4096 bytes are no linker scripts either (Codex round 14 on PR #155).
if objcopy -O pe-bigobj-x86-64 "$work/coff.o" "$work/b.obj" 2>/dev/null && objcopy -O pei-x86-64 "$work/coff.o" "$work/p.exe" 2>/dev/null; then
  # Move the PE header of FILE to offset T: pemove FILE OUT T.
  pemove='
import struct, sys
d = open(sys.argv[1], "rb").read(); off = struct.unpack_from("<I", d, 0x3c)[0]
t = int(sys.argv[3], 0)
pad = t - off; n = bytearray(d[:off]) + bytearray(pad) + bytearray(d[off:]); struct.pack_into("<I", n, 0x3c, t)
c = t + 4; ns = struct.unpack_from("<H", n, c + 2)[0]; pst = struct.unpack_from("<I", n, c + 8)[0]
if pst: struct.pack_into("<I", n, c + 8, pst + pad)
sh = c + 20 + struct.unpack_from("<H", n, c + 16)[0]
for i in range(ns):
    for k in (20, 24, 28):
        v = struct.unpack_from("<I", n, sh + 40 * i + k)[0]
        if v: struct.pack_into("<I", n, sh + 40 * i + k, v + pad)
open(sys.argv[2], "wb").write(n)'
  python3 -I -c "$pemove" "$work/p.exe" "$work/p2.exe" 0x1100
  # And one whose signature straddles the first 4096 bytes (Codex round 16).
  python3 -I -c "$pemove" "$work/p.exe" "$work/p3.exe" 4094
  for f in b.obj p2.exe p3.exe; do
    : > "$work/old.out"
    if [ -s "$work/$f" ] && (cd "$work" && "$cc" -nostdlib -Wl,-e,INPUT "$f" -o old.out 2>"$out/pe.err") && [ -s "$work/old.out" ]; then
      pass "-nostdlib $f (with a symbol INPUT) replacing a file: linked"
    else fail "-nostdlib $f replacing a file: $(head -1 "$out/pe.err")"; fi
  done
else skip "objcopy cannot write pe-bigobj-x86-64 or pei-x86-64"; fi
# ld's -G takes a size, so a file named 8 is no input of -Wl,-G,8 (Codex
# round 12 on PR #155): a link with one holding INPUT rebuilds.
rm -rf "$work"; cp -a "$tmpl" "$work"; printf 'INPUT(x.o)\n' > "$work/8"
(cd "$work" && "$cc" -nostdlib -Wl,-e,f f.s -Wl,-G,8 -o g1 2>/dev/null && "$cc" -nostdlib -Wl,-e,f f.s -Wl,-G,8 -o g1 2>/dev/null) \
  && pass "-Wl,-G,8 with a file 8 holding INPUT: rebuilt" || fail "-Wl,-G,8 rebuilt"
# A separate signed size is no size to ld: -G +8 is a shared request and
# an input +8; joined, -G+8 is a size (Codex round 16 on PR #155).
printf 'INPUT(x.o)\n' > "$tmpl/+8"
refused_with "-Wl,-G,+8 (a shared request, +8 an input)" "a shared object is linked by the driver's -shared" -nostdlib -Wl,-e,f f.s -Wl,-G,+8 -o g1
rm -f "$tmpl/+8"
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -nostdlib -Wl,-e,f f.s -Wl,-G+8 -o g1 2>/dev/null && "$cc" -nostdlib -Wl,-e,f f.s -Wl,-G+8 -o g1 2>/dev/null) \
  && pass "-Wl,-G+8 (a joined size): rebuilt" || fail "-Wl,-G+8 rebuilt"
# -o naming the input is refused, as gcc refuses it.
printf 'int h;\n' > "$tmpl/cfg.h"; printf '#include "cfg.h"\nint main(void) { return h; }\n' > "$tmpl/usecfg.c"
refused_with "-fsyntax-only -o usecfg.c usecfg.c" "is the same as output file" -fsyntax-only usecfg.c -o usecfg.c
rm -f "$tmpl/cfg.h" "$tmpl/usecfg.c"
# A word binds to the option ld binds it to over the whole link line: in
# `-Wl,-e f.o -Wl,-e,f`, f.o is the first entry name and f the second,
# not an input, so a file f holding INPUT is not scanned (Codex round 9
# on PR #155).
rm -rf "$work"; cp -a "$tmpl" "$work"; printf 'INPUT(nothing.o)\n' > "$work/f"
(cd "$work" && "$cc" -nostdlib -c f.s -o f.o && "$cc" -nostdlib f.s -Wl,-e f.o -Wl,-e,f -o e2 \
  && "$cc" -nostdlib f.s -Wl,-e f.o -Wl,-e,f -o e2) \
  && pass "-Wl,-e f.o -Wl,-e,f with a file f holding INPUT: rebuilt" || fail "-Wl,-e f.o -Wl,-e,f rebuilt"
# A FIFO in a -L directory that ld does not read is not opened.
rm -rf "$work"; cp -a "$tmpl" "$work"; cp "$tmpl/vs/v.map" "$work/v.map"; mkfifo "$work/vs/w.map"; touch "$work/f"
(cd "$work" && timeout 20 "$cc" -nostdlib -Lvs -Wl,--version-script,v.map f.s -Wl,-e,f -o f) \
  && pass "a FIFO in an unused -L directory: rebuilt" || fail "a FIFO in an unused -L directory"
rm -f "$tmpl/v.map"
# Without a link the linker's options are ignored: -c is rebuilt.
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -c f.s -L=/any -T absent.ld -o f.o && "$cc" -c f.s -L=/any -T absent.ld -o f.o) \
  && pass "-c with -L=DIR -T rebuilt" || fail "-c with -L=DIR -T rebuilt"
# A rebuild with a version script it does not replace.
rm -rf "$work"; cp -a "$tmpl" "$work"
printf '{ global: *; };\n' > "$work/v.map"
(cd "$work" && touch f && "$cc" -nostdlib f.s -Wl,--version-script,v.map -Xlinker --entry -Xlinker '-L=/any' -o f 2>"$out/xl.err") \
  && pass "a version-script link rebuilt (-Xlinker --entry -Xlinker -L=/any is an entry symbol)" || fail "-Xlinker --entry -Xlinker -L=/any: $(grep -v warning "$out/xl.err" | head -1)"
# ld reads a one-dash abbreviation of a long option as that option
# (-entr is -entry, its operand the next word), not as the table's short
# option (-e ntr): refused, a first build too (#378's first review); the
# option spelled in full links.
# gcc links an executable with each, its entry the next word (not a
# version query, nor a relocatable object).
for w in --version -r; do
  rm -rf "$work"; cp -a "$tmpl" "$work"
  (cd "$work" && gcc -nostdlib f.s -Wl,-entr,$w -o f >/dev/null 2>&1) && file -b "$work/f" | has 'executable' \
    && pass "gcc: -Wl,-entr,$w links an executable (ld's -entry $w)" || fail "gcc: -Wl,-entr,$w: $(file -b "$work/f" 2>&1)"
done
# gcc's collect2 drops -flto from the linker's words, so -e would take
# --version as its operand: refused (the guard kept by #378).
refused_with "-Wl,-e,-flto,--version (collect2 drops -flto)" "gcc's collect2 removes the linker word '-flto'" -nostdlib f.s -Wl,-e,-flto,--version -o f
refused_with "-Wl,-entr,--version (ld's -entry)" "is a prefix of a long option ld takes with one dash" -nostdlib f.s -Wl,-entr,--version -o f
refused_with "-Wl,-entr,-r (ld's -entry)" "is a prefix of a long option ld takes with one dash" -nostdlib f.s -Wl,-entr,-r -o f
refused_with "-Wl,-entr,-shared (the entry -shared, not a shared request)" "is a prefix of a long option ld takes with one dash" -nostdlib f.s -Wl,-entr,-shared -o f
refused_with "-Wl,-entr=main (joined)" "'-Wl,-entr=main' is not supported: '-entr' is a prefix of a long option" -nostdlib f.s -Wl,-entr=main -o f
# Read as ld reads it: after -entry, -entr is its operand, and the
# -shared after it is the shared request.
refused_with "-Wl,-entry,-entr,-shared (-shared a shared request)" "a shared object is linked by the driver's -shared" -nostdlib f.s -Wl,-entry,-entr,-shared -o f
for w in aux,--version:auxiliary auxiliary,--version:auxiliary fil,x:filter; do
  refused_with "-### -Wl,-${w%%:*} (ld's -${w#*:}, which the table leaves out, not a short option joined)" "ld reads '-${w%%,*}' as its option --${w#*:}, which lean-cc does not support" -### -nostdlib f.s -Wl,-${w%%:*} -o f
done
# ld 2.41 refuses any spelling of --architecture as ambiguous.
for w in arch architecture -ar -arc -architecture; do
  refused_with "-### -Wl,-$w,i386 (ambiguous to ld)" "ld refuses '-$w' as ambiguous" -### -nostdlib f.s -Wl,-$w,i386 -o f
done
refused_with "-### -Wl,-entr,main (a link's plan too)" "is a prefix of a long option ld takes with one dash" -### -nostdlib f.s -Wl,-entr,main -o f
# The argument named is the one the abbreviation came from.
refused_with "-Wl,-entry,-entr -Xlinker -entr -Xlinker m (names -Xlinker -entr)" "'-Xlinker -entr' is not supported: '-entr' is a prefix of a long option" -nostdlib f.s -Wl,-entry,-entr -Xlinker -entr -Xlinker m -o f
# At an operand position the word is the operand, not an abbreviation:
# -Wl,-entry,-entr links, as with gcc.
rm -rf "$work"; cp -a "$tmpl" "$work"
if (cd "$work" && gcc -nostdlib f.s -Wl,-entry,-entr -o g >/dev/null 2>&1) && (cd "$work" && "$cc" -nostdlib f.s -Wl,-entry,-entr -o f 2>"$out/xl.err") && [ -x "$work/f" ]; then
  pass "-Wl,-entry,-entr: the operand -entr is no abbreviation, linked as by gcc"
else fail "-Wl,-entry,-entr: $(head -1 "$out/xl.err")"; fi
# Without a link the linker's words are unused, as in gcc: not refused.
same_as_gcc "-c with -Wl,-entr,x (no link) as gcc" -c f.s -Wl,-entr,x -o f.o
same_as_gcc "-c with -Wl,-entr,-shared (no link; -shared the operand) as gcc" -c f.s -Wl,-entr,-shared -o f.o
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -nostdlib f.s -Wl,-entry,f -o f 2>"$out/xl.err") && [ -x "$work/f" ] \
  && pass "-Wl,-entry,f spelled in full links" || fail "-Wl,-entry,f: $(head -1 "$out/xl.err")"
# -MD -o .d: the dependency file has the output's name. As gcc, -c keeps
# the object, -S the dependency file, and a link the executable.
printf 'int main(void) { return 0; }\n' > "$tmpl/dd.c"
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -c -MD dd.c -o .d) && file -b "$work/.d" | has '^ELF' && pass "-c -MD -o .d keeps the object" || fail "-c -MD -o .d"
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -S -MD dd.c -o .d) && has '^\.d: dd\.c' < "$work/.d" && pass "-S -MD -o .d keeps the dependency file" || fail "-S -MD -o .d"
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -MD dd.c -o .d) && file -b "$work/.d" | has '^ELF' && "$work/.d" && pass "-MD -o .d, linking, keeps the executable" || fail "-MD -o .d, linking"
# A checked link that fails leaves an earlier output of that name as it
# was: the dependency file named as the output is not written there (C,
# and .S beside C; #378's third review). (A link of assembly alone is
# not staged: ld removes its output on failure, as with gcc.)
printf 'int g(void);\nint main(void) { return g(); }\n' > "$tmpl/du.c"
printf 'int g2(void) { return 0; }\n' > "$tmpl/du2.c"
for src in du.c "main.S du2.c"; do
  rm -rf "$work"; cp -a "$tmpl" "$work"; echo old > "$work/.d"; cp "$work/.d" "$out/du.seed"
  # shellcheck disable=SC2086
  if (cd "$work" && "$cc" -MD $src -o .d 2>"$out/du.err"); then fail "-MD $src -o .d, an unresolved symbol: linked"
  elif ! grep -q 'undefined reference' "$out/du.err"; then fail "-MD $src -o .d: $(head -1 "$out/du.err")"
  elif cmp -s "$work/.d" "$out/du.seed"; then pass "-MD $src -o .d, a link that fails: the earlier .d is left as it was"
  else fail "-MD $src -o .d, a link that fails: .d replaced ($(head -1 "$work/.d"))"; fi
done
#   The same when the default dependency file is the earlier output
#   under another name (#634: app.d a symbolic link to app): it is not
#   written through, so a link or check that fails leaves app as it was
#   (gcc's preprocessor writes app; a departure): ld fails (C; .S beside
#   C; .S with a forwarded -M, which sets only the mode, beside a recorded
#   object), or the check after ld (-nostdlib, no checked main). A
#   dangling link to app, not yet made, is not written through either.
(cd "$tmpl" && "$cc" -c du2.c -o du2r.o) || fail "-c du2.c: the recorded fixture is not compiled"
for args in "du.c|undefined reference" "main.S du2.c|undefined reference" "-Wp,-M main.S du2r.o|undefined reference to .main'" \
    "-Xpreprocessor -MM main.S du2r.o|undefined reference to .main'" "-Wp,-M -MF app.d main.S du2r.o|undefined reference to .main'" \
    "-nostdlib solo.S du2.c|must define 'int main(void)'"; do
  src=${args%%|*}; want=${args#*|}
  rm -rf "$work"; cp -a "$tmpl" "$work"; echo old > "$work/app"; ln -s app "$work/app.d"; cp "$work/app" "$out/du.seed"
  # shellcheck disable=SC2086
  case $src in *-MF*) cmd=$src ;; *) cmd="-MD $src" ;; esac
  # shellcheck disable=SC2086
  if (cd "$work" && "$cc" $cmd -o app 2>"$out/du.err"); then fail "$cmd -o app, app.d -> app: linked"
  elif ! grep -q "$want" "$out/du.err"; then fail "$cmd -o app, app.d -> app: $(head -1 "$out/du.err")"
  elif cmp -s "$work/app" "$out/du.seed" && [ "$(readlink "$work/app.d")" = app ]; then pass "$cmd -o app, app.d -> app, a link that fails: app is left as it was"
  else fail "$cmd -o app, app.d -> app, a link that fails: app replaced ($(head -1 "$work/app"))"; fi
done
#   The control: with the dependency file elsewhere, a forwarded mode's
#   rule is published (before the link, which fails: the forwarded -M
#   makes the preprocessed text the rule, so main.S's main is never
#   assembled).
for fw in "-Wp,-M -MF sep.d" "-Xpreprocessor -M -MD -MF sep.d" "-Xpreprocessor -MM -MD -MF sep.d" "-MD -Wp,-M"; do
  case $fw in *sep.d) df=sep.d ;; *) df=app.d ;; esac
  rm -rf "$work"; cp -a "$tmpl" "$work"
  # shellcheck disable=SC2086
  if (cd "$work" && "$cc" $fw main.S du2r.o -o app 2>"$out/du.err"); then fail "$fw main.S du2r.o -o app: linked"
  elif grep -q "undefined reference to \`main'" "$out/du.err" && grep -q 'main\.S' "$work/$df" 2>/dev/null && grep -q 'hdr\.h' "$work/$df"; then pass "$fw main.S du2r.o -o app: $df has the rule"
  else fail "$fw main.S du2r.o -o app: $df $(head -1 "$work/$df" 2>&1); $(head -1 "$out/du.err")"; fi
done
rm -rf "$work"; cp -a "$tmpl" "$work"; ln -s app "$work/app.d"
if (cd "$work" && "$cc" -MD du.c -o app 2>"$out/du.err"); then fail "-MD du.c -o app, app.d -> app (dangling): linked"
elif [ ! -e "$work/app" ] && [ ! -L "$work/app" ] && [ "$(readlink "$work/app.d")" = app ] && grep -q 'undefined reference' "$out/du.err"; then
  pass "-MD du.c -o app, app.d -> app not yet made, a link that fails: no app is made, app.d left"
else fail "-MD du.c -o app, app.d -> app (dangling): $(head -c 60 "$work/app" 2>/dev/null); $(head -1 "$out/du.err")"; fi
#   Compared by directory, not by spelling: app.d -> view/app, view -> .
rm -rf "$work"; cp -a "$tmpl" "$work"; ln -s . "$work/view"; ln -s view/app "$work/app.d"
if (cd "$work" && "$cc" -MD du.c -o app 2>"$out/du.err"); then fail "-MD du.c -o app, app.d -> view/app: linked"
elif grep -q 'undefined reference' "$out/du.err" && [ ! -e "$work/app" ] && [ ! -L "$work/app" ]; then pass "-MD du.c -o app, app.d -> view/app (view -> .), a link that fails: no app is made"
else fail "-MD du.c -o app, app.d -> view/app: app $(head -c 60 "$work/app" 2>&1)"; fi
#   A staged output that is itself a symbolic link is not protected
#   (ack 129): with app -> old-app and app.d -> app, app.d -> old-app or
#   -MF app, a link that fails leaves old-app as gcc's does (the rule).
for v in "app.d>app|-MD" "app.d>old-app|-MD" "|-MD -MF app"; do
  ln_=${v%%|*}; args=${v#*|}
  for who in gcc lean; do
    rm -rf "$work"; cp -a "$tmpl" "$work"; echo old > "$work/old-app"; ln -s old-app "$work/app"
    [ -n "$ln_" ] && ln -s "${ln_#*>}" "$work/${ln_%%>*}"
    # shellcheck disable=SC2086
    if [ $who = gcc ]; then (cd "$work" && LC_ALL=C gcc "${base[@]}" $args du.c -o app 2>"$out/du.err")
    else (cd "$work" && LC_ALL=C "$cc" $args du.c -o app 2>"$out/du.err"); fi
    rc=$?; grep -q 'undefined reference' "$out/du.err" || rc="$rc, not ld"
    eval "oa_$who=\"exit \$rc: \$(head -1 \"\$work/old-app\" | cut -d' ' -f1-2)\""
  done
  case $oa_gcc in "exit 1: app: du.c") ;; *) fail "$args du.c -o app, app -> old-app ($ln_): gcc (the control): $oa_gcc" ;; esac
  [ "$oa_lean" = "$oa_gcc" ] && pass "$args du.c -o app, app -> old-app${ln_:+, ${ln_%%>*} -> ${ln_#*>}}, a link that fails: old-app as gcc leaves it (unprotected)" \
    || fail "$args du.c -o app, app -> old-app ($ln_): lean-cc $oa_lean; gcc $oa_gcc"
done
#   An assembler output at a lone guarded .S unit's dependency path is
#   replaced by the preprocessor's rule (the documented departure).
for wa in "-Wa,--MD=app.d" "-Wa,-al=app.d"; do
  rm -rf "$work"; cp -a "$tmpl" "$work"; (cd "$work" && "$cc" -c du2.c -o du2r.o) || fail "-c du2.c: the recorded fixture"
  # The control: the assembler output reaches a file of its own.
  (cd "$work" && "$cc" -MD "${wa%app.d}asm.out" solo.S du2r.o -o app 2>"$out/du.err") && [ -s "$work/asm.out" ] \
    || fail "-MD ${wa%app.d}asm.out solo.S du2r.o -o app: no assembler output (the control)"
  rm -f "$work/app" "$work/app.d"
  if (cd "$work" && "$cc" -MD "$wa" solo.S du2r.o -o app 2>"$out/du.err") && has '^app: solo\.S' < "$work/app.d"; then
    pass "-MD $wa solo.S du2r.o -o app: app.d holds the preprocessor's rule (a departure)"
  else fail "-MD $wa solo.S du2r.o -o app: app.d $(head -1 "$work/app.d" 2>&1); $(head -1 "$out/du.err")"; fi
done
#   An ordinary staged build under a locale whose messages are not UTF-8
#   (#654's eighth review: the lookups run with LC_ALL=C), where the host
#   has one.
nl=$(locale -a 2>/dev/null | grep -i -m1 '^de_DE\.iso8859-*1$')
if [ -n "$nl" ]; then
  rm -rf "$work"; cp -a "$tmpl" "$work"
  if (cd "$work" && LC_ALL=$nl "$cc" -MD du2.c solo.S -o app 2>"$out/du.err") && has '^app: ' < "$work/app.d"; then pass "LC_ALL=$nl -MD du2.c solo.S -o app: linked, app.d written"
  else fail "LC_ALL=$nl -MD du2.c solo.S -o app: $(head -1 "$out/du.err")"; fi
  rm -rf "$work"; cp -a "$tmpl" "$work"; printf 'app: old.c\n' > "$work/app.d"
  if (cd "$work" && LC_ALL=$nl "$cc" -MD du2.c solo.S -o app 2>"$out/du.err") && has '^app: [^ ]*du2' < "$work/app.d"; then pass "LC_ALL=$nl -MD du2.c solo.S -o app, an earlier app.d: linked, app.d replaced"
  else fail "LC_ALL=$nl -MD du2.c solo.S -o app, an earlier app.d: $(head -1 "$out/du.err")"; fi
fi
#   A relative link target is read from the link's directory:
#   build/app.d -> app, -o build/app.
rm -rf "$work"; cp -a "$tmpl" "$work"; mkdir "$work/build"; ln -s app "$work/build/app.d"
if (cd "$work" && "$cc" -MD du.c -o build/app 2>"$out/du.err"); then fail "-MD du.c -o build/app, build/app.d -> app: linked"
elif grep -q 'undefined reference' "$out/du.err" && [ ! -e "$work/build/app" ] && [ ! -L "$work/build/app" ]; then pass "-MD du.c -o build/app, build/app.d -> app, a link that fails: no build/app is made"
else fail "-MD du.c -o build/app, build/app.d -> app: build/app $(head -c 60 "$work/build/app" 2>&1)"; fi
#   Only one link deep (ack 123): through app.d -> x -> app the rule is
#   written, as documented (unprotected).
rm -rf "$work"; cp -a "$tmpl" "$work"; ln -s x "$work/app.d"; ln -s app "$work/x"
if (cd "$work" && "$cc" -MD du.c -o app 2>"$out/du.err"); then fail "-MD du.c -o app, app.d -> x -> app: linked"
elif grep -q 'undefined reference' "$out/du.err" && has '^app: du\.c' < "$work/app"; then pass "-MD du.c -o app, app.d -> x -> app: two links deep, the rule is written (unprotected, as documented)"
else fail "-MD du.c -o app, app.d -> x -> app: app $(head -c 60 "$work/app" 2>&1)"; fi
#   The default output too (a.out, its dependency file a-du.d).
rm -rf "$work"; cp -a "$tmpl" "$work"; echo old > "$work/a.out"; ln -s a.out "$work/a-du.d"
if (cd "$work" && "$cc" -MD du.c 2>"$out/du.err"); then fail "-MD du.c, a-du.d -> a.out: linked"
elif grep -q 'undefined reference' "$out/du.err" && [ "$(cat "$work/a.out")" = old ]; then pass "-MD du.c, a-du.d -> a.out, a link that fails: a.out is left as it was"
else fail "-MD du.c, a-du.d -> a.out: a.out $(head -c 60 "$work/a.out")"; fi
#   And an output named -, an earlier file of that name (#654: GNU stat
#   takes a lone - for standard input).
rm -rf "$work"; cp -a "$tmpl" "$work"; echo old > "$work/-"; ln -s ./- "$work/-.d"
if (cd "$work" && "$cc" -MD du.c -o - 2>"$out/du.err"); then fail "-MD du.c -o -, -.d -> -: linked"
elif grep -q 'undefined reference' "$out/du.err" && [ "$(cat "$work/-")" = old ]; then pass "-MD du.c -o -, -.d -> ./-, a link that fails: - is left as it was"
else fail "-MD du.c -o -, -.d -> ./-: - $(head -c 60 "$work/-")"; fi
#   The other direction (app -> app.d, made or not; an earlier app.d is
#   refreshed, #654's sixth review)
#   is gcc's: app.d is written, and a link that succeeds replaces the
#   link app; one that fails leaves the link app as it was (resolving to
#   the rule; gcc's ld removes it, as for any staged link that fails).
for who in gcc lean; do
  for v in fail ok old; do
    rm -rf "$work"; cp -a "$tmpl" "$work"; ln -s app.d "$work/app"
    [ $v = old ] && printf 'app: old.c\n' > "$work/app.d"
    if [ $v = fail ]; then src=du.c; else src="solo.S du2.c"; fi
    # shellcheck disable=SC2086
    if [ $who = gcc ]; then (cd "$work" && LC_ALL=C gcc "${base[@]}" -MD $src -o app 2>"$out/du.err")
    else (cd "$work" && LC_ALL=C "$cc" -MD $src -o app 2>"$out/du.err"); fi
    rc=$?; grep -q '^app: [^ ]*du2*\.c' "$work/app.d" || rc="$rc, no rule"
    [ $v = fail ] && ! grep -q 'undefined reference' "$out/du.err" && rc="$rc, not ld"
    eval "rv_${who}_$v=\"exit \$rc: \$(file -b \"\$work/app\" | cut -d, -f1); \$(file -bL \"\$work/app\" | cut -d, -f1); \$(file -b \"\$work/app.d\" | cut -d, -f1); old rule \$(grep -c 'old\\.c' \"\$work/app.d\")\""
  done
done
case $rv_gcc_fail in "exit 1: cannot open"*"; ASCII text; old rule 0") ;; *) fail "-MD du.c -o app, app -> app.d: gcc (the control): $rv_gcc_fail" ;; esac
case $rv_gcc_old in "exit 0: ELF"*"; ASCII text; old rule 0") ;; *) fail "-MD solo.S du2.c -o app, app -> app.d (an old app.d): gcc (the control): $rv_gcc_old" ;; esac
case $rv_gcc_ok in "exit 0: ELF"*"; ASCII text; old rule 0") ;; *) fail "-MD solo.S du2.c -o app, app -> app.d: gcc (the control): $rv_gcc_ok" ;; esac
[ "$rv_lean_fail" = "exit 1: symbolic link to app.d; ASCII text; ASCII text; old rule 0" ] && [ "$rv_lean_ok" = "$rv_gcc_ok" ] && [ "$rv_lean_old" = "$rv_gcc_old" ] \
  && pass "-MD -o app, app -> app.d: app.d written; app as gcc leaves it after a link that succeeds, the link kept after one that fails" \
  || fail "-MD -o app, app -> app.d: lean-cc $rv_lean_fail / $rv_lean_ok; gcc $rv_gcc_fail / $rv_gcc_ok"
#   A dependency path that cannot be opened is not taken for the output
#   (app.d -> app/, app.d -> missing/../app): the write fails, as gcc's;
#   also with app not yet made (no app is made).
rm -rf "$work"; cp -a "$tmpl" "$work"; ln -s app/ "$work/app.d"
if (cd "$work" && "$cc" -MD solo.S du2.c -o app 2>"$out/du.err"); then fail "-MD solo.S du2.c -o app, app.d -> app/, no app: linked"
elif grep -q 'file: app\.d' "$out/du.err" && [ ! -e "$work/app" ] && [ ! -L "$work/app" ]; then pass "-MD solo.S du2.c -o app, app.d -> app/, no app: the write fails, no app is made"
else fail "-MD solo.S du2.c -o app, app.d -> app/, no app: $(head -1 "$out/du.err")"; fi
for tgt in app/ missing/../app; do
  for who in gcc lean; do
    rm -rf "$work"; cp -a "$tmpl" "$work"; echo old > "$work/app"; ln -s "$tgt" "$work/app.d"
    if [ $who = gcc ]; then (cd "$work" && LC_ALL=C gcc "${base[@]}" -MD solo.S du2.c -o app 2>"$out/du-gcc.err")
    else (cd "$work" && "$cc" -MD solo.S du2.c -o app 2>"$out/du.err"); fi
    eval "du_$who=\$?"
  done
  [ "$du_gcc" != 0 ] && [ "$du_lean" != 0 ] && grep -q 'opening dependency file app\.d' "$out/du-gcc.err" && grep -q 'file: app\.d' "$out/du.err" && pass "-MD solo.S du2.c -o app, app.d -> $tgt: fails, as in gcc" \
    || fail "-MD solo.S du2.c -o app, app.d -> $tgt: lean-cc exit $du_lean, gcc exit $du_gcc"
done
rm -f "$tmpl/du2r.o"
#   A link that succeeds: app the new executable, as gcc leaves it; app.d
#   still the symbolic link to it. A hard link made before the build is
#   another file once the link replaces app: gcc's holds the rule, and
#   lean-cc's the old executable (the documented departure).
for kind in sym hard; do
  for who in gcc lean; do
    rm -rf "$work"; cp -a "$tmpl" "$work"; printf 'int main(void) { return 7; }\n' > "$work/seed.c"
    (cd "$work" && gcc "${base[@]}" seed.c -o app && cp app seed) || fail "seed.c: the seed is not linked"
    if [ $kind = sym ]; then ln -s app "$work/app.d"; else ln "$work/app" "$work/app.d"; fi
    if [ $who = gcc ]; then (cd "$work" && gcc "${base[@]}" -MD solo.S du2.c -o app 2>"$out/du.err")
    else (cd "$work" && "$cc" -MD solo.S du2.c -o app 2>"$out/du.err"); fi
    rc=$?; k="exit $rc: $(file -b "$work/app" | cut -d, -f1); $(readlink "$work/app.d"); $(file -bL "$work/app.d" | cut -d, -f1)"
    [ $kind = sym ] && { (cd "$work" && ./app.d); k="$k; app.d runs: $?"; }
    [ $kind = hard ] && { cmp -s "$work/app" "$work/seed" && k="$k; app is the seed"; cmp -s "$work/app.d" "$work/seed" && k="$k; app.d is the seed"; }
    eval "du_$who=\$k"
  done
  if [ $kind = sym ]; then
    case $du_gcc in "exit 0: ELF"*"; app; ELF"*"; app.d runs: 0") ;; *) fail "-MD solo.S du2.c -o app, app.d -> app: gcc (the control): $du_gcc" ;; esac
    [ "$du_lean" = "$du_gcc" ] && pass "-MD solo.S du2.c -o app, app.d -> app: app linked, app.d its link, as gcc leaves them" \
      || fail "-MD solo.S du2.c -o app, app.d -> app: lean-cc $du_lean; gcc $du_gcc"
  else
    case $du_gcc in "exit 0: ELF"*"; ; ASCII text") ;; *) fail "-MD solo.S du2.c -o app, app.d a hard link: gcc (the control): $du_gcc" ;; esac
    case $du_lean in *"app is the seed"*) fail "-MD solo.S du2.c -o app, app.d a hard link: app not replaced: $du_lean" ;;
      "exit 0: ELF"*"; ; ELF"*"; app.d is the seed") pass "-MD solo.S du2.c -o app, app.d a hard link: app linked, app.d the old executable (a departure)" ;;
      *) fail "-MD solo.S du2.c -o app, app.d a hard link: lean-cc $du_lean; gcc $du_gcc" ;; esac
  fi
done
#   A staged link that writes no output (a linker query) fails after the
#   link: the same, for C and for .S beside a recorded object (#378's
#   twenty-first review).
rm -rf "$work"; cp -a "$tmpl" "$work"; (cd "$work" && "$cc" -c du2.c -o du2.o) || fail "-c du2.c: the fixture is not compiled"
for args in "-fvcc-require-image-check du.c -Wl,--target-help" "solo.S du2.o -Wl,--version"; do
  rm -f "$work/app.d"; echo old > "$work/app.d"; cp "$work/app.d" "$out/du.seed"
  case $args in *target-help) ans=elf_x86_64 ;; *) ans='GNU ld' ;; esac
  # shellcheck disable=SC2086
  if (cd "$work" && "$cc" -MD $args -o app.d > "$out/du.out" 2>"$out/du.err"); then fail "-MD $args -o app.d: accepted"
  elif ! grep -q "the linker wrote no output" "$out/du.err"; then fail "-MD $args -o app.d: not refused after the link: $(tail -1 "$out/du.err")"
  elif ! grep -q "$ans" "$out/du.out"; then fail "-MD $args -o app.d: ld did not answer before the refusal"
  elif cmp -s "$work/app.d" "$out/du.seed"; then pass "-MD $args -o app.d, a staged query: refused after the link, the earlier app.d left as it was"
  else fail "-MD $args -o app.d, a staged query: app.d replaced ($(head -1 "$work/app.d"); $(head -1 "$out/du.err"))"; fi
done
rm -f "$tmpl/du.c" "$tmpl/du2.c"
# An assembly link to a name ending .d, with and without -MD: linked,
# runnable (no dependency option given gcc unless one was asked for;
# #378's fourth review).
for md in "" -MD; do
  rm -rf "$work"; cp -a "$tmpl" "$work"
  # shellcheck disable=SC2086
  if (cd "$work" && "$cc" $md solo.S -o app.d 2>"$out/sd.err") && file -b "$work/app.d" | has '^ELF' && "$work/app.d"; then
    pass "solo.S ${md:+$md }-o app.d: linked, runs"
  else fail "solo.S ${md:+$md }-o app.d: $(head -1 "$out/sd.err")"; fi
done
# A linker query writes no output, so the dependency file named after it
# is written, as by gcc, over an earlier one (#378's twentieth review).
rm -rf "$work"; cp -a "$tmpl" "$work"; echo old > "$work/app.d"
if (cd "$work" && "$cc" -MD solo.S -Wl,--version -o app.d > /dev/null 2>"$out/sd.err") && has 'solo\.S' < "$work/app.d"; then
  pass "-MD solo.S -Wl,--version -o app.d: the dependency file is written"
else fail "-MD solo.S -Wl,--version -o app.d: $(head -1 "$out/sd.err"); app.d: $(head -1 "$work/app.d")"; fi
#   ... so is one the user names as the output, or one that is a
#   symbolic link to it (#654).
for v in mf sym; do
  rm -rf "$work"; cp -a "$tmpl" "$work"; echo old > "$work/app"
  if [ $v = mf ]; then args="-MD -MF app solo.S"; else ln -s app "$work/app.d"; args="-MD solo.S"; fi
  # shellcheck disable=SC2086
  if (cd "$work" && "$cc" $args -Wl,--version -o app > "$out/sd.out" 2>"$out/sd.err") && grep -q 'GNU ld' "$out/sd.out" && has '^app: solo\.S' < "$work/app"; then
    pass "$args -Wl,--version -o app ($v): ld answers, the dependency file is written to app"
  else fail "$args -Wl,--version -o app ($v): $(head -1 "$out/sd.err"); app: $(head -1 "$work/app")"; fi
done
# The dependency file of compiled C is published only once its object
# is assembled: an assembly that fails after the compilation (its -o in
# a directory that does not exist) leaves no t.d, and an earlier one as
# it was.
rm -rf "$work"; cp -a "$tmpl" "$work"
if (cd "$work" && "$cc" -c -MD -MF t.d t.c -o nodir/t.o 2>"$out/ba.err"); then fail "-c -MD with a failing assembly: accepted"
elif grep -q "can't create nodir/t.o" "$out/ba.err" && [ ! -e "$work/t.d" ]; then
  echo seeded > "$work/t.d"; cp "$work/t.d" "$out/t.d.seed"
  if (cd "$work" && "$cc" -c -MD -MF t.d t.c -o nodir/t.o 2>"$out/ba.err"); then fail "-c -MD with a failing assembly, t.d seeded: accepted"
  elif grep -q 'nodir/t.o' "$out/ba.err" && cmp -s "$work/t.d" "$out/t.d.seed"; then
    pass "-c -MD with an assembly that fails publishes no .d, an earlier one kept"
  else fail "-c -MD with a failing assembly, t.d seeded: $(head -1 "$out/ba.err"); $(head -1 "$work/t.d")"; fi
else fail "-c -MD with a failing assembly: $(head -1 "$out/ba.err"); $(ls "$work" | tr '\n' ' ')"; fi
rm -f "$tmpl/dd.c"
rm -rf "$tmpl/vs"
printf '\t.include "inc.s"\n' > "$tmpl/incl.s"; cp "$tmpl/f.s" "$tmpl/inc.s"
# A rebuild over the previous outputs is not refused.
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -c -save-temps main.S -MD && "$cc" -c -save-temps main.S -MD && "$cc" -c incl.s && "$cc" -c incl.s) \
  && pass "a rebuild over its own outputs (headers and .include read)" || fail "a rebuild over its own outputs"
rm -f "$tmpl/incl.s" "$tmpl/inc.s"
same_as_gcc "-E -MD -MF - -o - (standard output)" -E -MD -MF - -o - main.S
# Diagnostic formats that write a file are refused.
refused_with "-fdiagnostics-format=json-file" "'-fdiagnostics-format=json-file' is not supported" -E -fdiagnostics-format=json-file t.c
refused_with "-fdiagnostics-format=sarif-file" "'-fdiagnostics-format=sarif-file' is not supported" -E -fdiagnostics-format=sarif-file main.S
# The implicit dependency output of the environment: refused where the
# frontend would write it.
for v in DEPENDENCIES_OUTPUT SUNPRO_DEPENDENCIES; do
  rm -rf "$work"; cp -a "$tmpl" "$work"; cp "$work/t.c" "$out/t.c.orig"
  if (cd "$work" && env "$v=t.c" "$cc" -c -H t.c >/dev/null 2>"$out/env.err"); then fail "$v=t.c -c -H t.c: accepted"
  elif grep -q "environment variable $v is set" "$out/env.err" && cmp -s "$out/t.c.orig" "$work/t.c"; then
    pass "$v=t.c -c -H t.c: refused, t.c intact"
  else fail "$v=t.c -c -H t.c: $(head -1 "$out/env.err")"; fi
  # The host-only modes run gcc with it, as gcc: the same file written.
  export "$v=env.d"
  same_as_gcc "-E t.c with $v set writes env.d, as gcc" -E t.c -o t.i
  unset "$v"
  [ -s "$out/l/env.d" ] || fail "-E t.c with $v set: no env.d (test setup)"
done
# Unsupported frontend options are refused before any step writes.
refused_with "-c -save-temps -isystem . (no t.i written)" "'-isystem' is not supported with C input" -c -save-temps -isystem . t.c
refused_with "-c -MD -iquote . (no t.d written)" "'-iquote' is not supported with C input" -c -MD -iquote . t.c
# Dependency flags at option positions only, named for the effective mode.
same_as_gcc "-M -MT -MD: the target is -MD, the rule goes to stdout" -M -MT -MD t.c
same_as_gcc "-M -MD t.c writes a-t.d" -M -MD t.c
cp "$tmpl/main.S" "$tmpl/a.S"
same_as_gcc "-M -MD a.S writes a.d (a single input named a)" -M -MD a.S
same_as_gcc "-MD a.S f.s writes a-a.d and a-f.d" -MD a.S f.s
same_as_gcc "-save-temps a.S f.s" -save-temps a.S f.s
rm -f "$tmpl/a.S"
cp "$tmpl/solo.S" "$tmpl/a.S"
same_as_gcc "-MD a.S writes a.d" -MD a.S
same_as_gcc "-save-temps a.S keeps a.s and a.o" -save-temps a.S
rm -f "$tmpl/a.S"
# -### runs nothing: no frontend, no time report.
rm -rf "$work"; cp -a "$tmpl" "$work"
(cd "$work" && "$cc" -### -fsyntax-only absent.c 2>"$out/dry5.err") && grep -q '"-fsyntax-only" "absent.c"' "$out/dry5.err" \
  && pass "-### -fsyntax-only of a missing file prints the check" || fail "-### -fsyntax-only absent.c: $(tail -1 "$out/dry5.err")"
(cd "$work" && "$cc" -### --time-report=tr.json -c main.S 2>/dev/null) && [ ! -e "$work/tr.json" ] \
  && pass "-### --time-report writes no report" || fail "-### --time-report wrote a report"
# --pedantic-errors is -pedantic-errors; -fsyntax-only - needs -x.
refused_with "-fsyntax-only --pedantic-errors" "'-pedantic-errors' is not supported with C input" -fsyntax-only -std=c11 --pedantic-errors t.c
refused_with "-fsyntax-only -" "-E or -x required when input is from standard input" -fsyntax-only -

echo "# response files"
rm -rf "$work"; cp -a "$tmpl" "$work"
printf -- "-c 'odd name.S'\n-o \"sub/r s.o\" -MD\n" > "$work/args.rsp"
(cd "$work" && "$cc" @args.rsp) && [ -e "$work/sub/r s.o" ] && grep -q 'sub/r\\ s.o:' "$work/sub/r s.d" \
  && pass "@file with quoted names and -MD" || fail "@file"
same_as_gcc "a missing @file is an input name" -c @nosuchfile

echo "# harness self-check"
# A wrapper that silently drops -MP must be caught by the comparison, for
# that reason only. The wrapper is fixed text; the compiler's path reaches
# it as data, in an environment variable expanded as one quoted argument.
real=$cc; cc="$out/dropping-cc"
cat > "$cc" <<'WRAPPER'
#!/bin/sh
for a; do shift; [ "$a" = -MP ] || set -- "$@" "$a"; done
exec "$LEAN_CC_REAL" "$@"
WRAPPER
chmod +x "$cc"; export LEAN_CC_REAL=$real
# Control: without -MP the wrapper runs lean-cc and agrees with gcc.
# Their results are not this harness's: the counts are put back after
# each, and they add nothing to the trailer's tally (#773).
before=$fails; bpass=$passes; rcount=$results; results=/dev/null
same_as_gcc "self-check control" -M main.S >/dev/null; control=$((fails - before)); fails=$before; passes=$bpass
same_as_gcc "self-check" -M -MP main.S >"$out/self.txt"; caught=$((fails - before)); fails=$before; passes=$bpass
results=$rcount
cc=$real; unset LEAN_CC_REAL
# The only difference must be gcc's phony rules (lines `FILE:`, and the
# blank lines before them), missing from the wrapper's output.
diff "$out/l.stdout" "$out/g.stdout" > "$out/self.diff"
if [ "$control" -ne 0 ]; then fail "harness self-check: the wrapper does not run lean-cc correctly"
elif [ "$caught" -ne 1 ] || ! grep -q "(standard output differs)" "$out/self.txt"; then
  fail "harness self-check: $(cat "$out/self.txt")"
elif grep -q '^<' "$out/self.diff" || ! grep -Eq '^> [^ ]+:$' "$out/self.diff" \
     || grep '^>' "$out/self.diff" | has -Ev '^> ?$|^> [^ ]+:$'; then
  fail "harness self-check: the outputs differ in more than the phony rules"
else pass "harness self-check: a dropped flag is detected, by the rules it would add"; fi

echo "---"; echo "$passes passed, $fails failed"
wc -c < "$results" > /dev/null || { echo "FAIL the result counter $results cannot be read"; exit 2; }
echo "flags: $(wc -c < "$results" | tr -d ' ') results"
[ "$fails" -eq 0 ]
