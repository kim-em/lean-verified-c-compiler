#!/usr/bin/env bash
# Driver behaviour against the host gcc, flag family by flag family
# (docs/DRIVER.md). This checks argument parsing and pass-through, not code
# generation: wherever lean-cc hands a step to the host toolchain (the
# user's assembly, preprocessing of assembly, dependency files, linking),
# lean-cc and gcc are run with the same arguments in the same directory,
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
pass() { passes=$((passes+1)); echo "PASS $1"; }
fail() { fails=$((fails+1)); echo "FAIL $1"; }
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
printf '/* c */ X Y __FILE__ __OPTIMIZE__\n' > "$tmpl/macros.S"
cp "$tmpl/f.s" "$tmpl/notes.txt"
(cd "$tmpl" && gcc -c f.s -o lib.o && ar rcs libfx.a lib.o) || { echo "FAIL cannot build the template"; exit 1; }
work="$out/work"

# same_as_gcc DESC ARGS...: run `gcc BASE ARGS` and `lean-cc ARGS` in the
# same fresh copy of the template (the same path, so that recorded
# directories agree), and compare exit status, stdout and the whole tree.
same_as_gcc() {
  local desc=$1; shift
  rm -rf "$work" "$out/g" "$out/l"
  cp -a "$tmpl" "$work"; (cd "$work" && gcc "${base[@]}" "$@" >"$out/g.stdout" 2>"$out/g.stderr" </dev/null); local rg=$?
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
# nothing; gcc accepts the same flag (so the refusal is deliberate).
rejected() {
  rm -rf "$work"; cp -a "$tmpl" "$work"
  if (cd "$work" && "$cc" "$@" -c f.s -o rej.o 2>"$out/rej.err"); then
    fail "rejects $*: lean-cc accepted it"
  elif ! grep -qF -- "'$1" "$out/rej.err"; then
    fail "rejects $*: diagnostic does not name the flag: $(head -1 "$out/rej.err")"
  elif [ -e "$work/rej.o" ]; then fail "rejects $*: an output was written"
  elif ! (cd "$work" && gcc "$@" -E -x c /dev/null -o /dev/null 2>/dev/null); then
    fail "rejects $*: gcc rejects it too, so the test proves nothing"
  else pass "rejects $* ($(sed -e "s/^lean-cc: '[^']*' is not supported: //" -e 's/^lean-cc: //' "$out/rej.err" | head -1 | cut -c1-60)...)"; fi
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
rejected -ffp-contract=fast

echo "# debug information"
for f in -g -g0 -g1 -g3 -ggdb -gdwarf-4 -gdwarf-5 "-g -gno-column-info"; do
  # shellcheck disable=SC2086
  same_as_gcc "assembly with $f" -c $f main.S -o m.o
done
rejected -gsplit-dwarf

echo "# code generation (-f)"
for f in -fpie -fPIE -fno-pie -fno-PIE -fno-pic -ffunction-sections -fdata-sections \
         -fvisibility=hidden -fvisibility=default -fno-common -fno-builtin -fno-builtin-memcpy \
         -ffreestanding -fno-plt -fno-semantic-interposition -fasynchronous-unwind-tables \
         -fno-asynchronous-unwind-tables -fexceptions -fno-ident -ffile-prefix-map=/a=/b \
         -fdebug-prefix-map=/a=/b -fmacro-prefix-map=/a=/b -fno-stack-protector \
         -fcf-protection=none -fno-stack-clash-protection -fsigned-char -ffp-contract=off \
         -fexcess-precision=standard -fno-fast-math -fmath-errno -fstrict-overflow -fwrapv-pointer; do
  case $f in -fwrapv-pointer) continue ;; esac
  macros_as_gcc "$f"
done
same_as_gcc "-ffile-prefix-map reaches the assembler's debug info" -c -g -ffile-prefix-map="$work"=/src main.S -o m.o
for f in -fwrapv -ftrapv -fno-strict-overflow -fwrapv-pointer -funsigned-char -fshort-enums \
         -fshort-wchar -fpack-struct -fcommon -fno-delete-null-pointer-checks -fgnu89-inline \
         -fms-extensions -fopenmp -fpic -fPIC -fstack-protector -fstack-protector-strong \
         -fstack-protector-all -fstack-clash-protection -fcf-protection -fcf-protection=full \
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

echo "# dependency files"
same_as_gcc "-M" -M main.S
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
same_as_gcc "link -MMD -MP -o with a space" -MMD -MP main.S "odd name.S" f.s -o "my prog"

echo "# -save-temps"
same_as_gcc "-c -save-temps" -c -save-temps main.S f.s
same_as_gcc "-c -save-temps -o sub/y.o" -c -save-temps main.S -o sub/y.o
same_as_gcc "-c -save-temps=obj -o sub/y.o" -c -save-temps=obj main.S -o sub/y.o
same_as_gcc "link -save-temps -o prog" -save-temps main.S f.s -o prog
same_as_gcc "link -save-temps without -o" -save-temps main.S f.s
same_as_gcc "link -save-temps=obj -o sub/prog" -save-temps=obj main.S f.s -o sub/prog
same_as_gcc "-S -save-temps on .S" -S -save-temps main.S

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
same_as_gcc "-Wa,a,b with two options" -c -Wa,--noexecstack,--64 f.s
same_as_gcc "-Xassembler" -c -Xassembler --noexecstack main.S
same_as_gcc "-Wa,-al listing" -c -Wa,-al f.s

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
for f in -shared -static-pie -Wl,-shared -Wl,--shared "-Xlinker -shared"; do
  # shellcheck disable=SC2086
  rejected $f
done

echo "# queries"
for q in -print-prog-name=ld -print-prog-name=as -print-file-name=libc.so -print-file-name=crt1.o \
         -print-search-dirs -print-libgcc-file-name -print-multi-directory -print-multi-lib \
         -print-multi-os-directory -print-multiarch -print-sysroot; do
  [ "$("$cc" "$q")" == "$(gcc "$q")" ] && pass "$q as gcc" || fail "$q"
done
"$cc" --version > "$out/v.txt" && head -1 "$out/v.txt" | grep -q "^lean-cc " \
  && grep -qF "$(gcc --version | head -1)" "$out/v.txt" \
  && pass "--version names lean-cc and the host toolchain" || fail "--version"
[ "$("$cc" -dumpversion)" == "$("$cc" -dumpfullversion)" ] && [ -n "$("$cc" -dumpversion)" ] \
  && pass "-dumpversion, -dumpfullversion" || fail "-dumpversion"
[ "$("$cc" -dumpmachine)" == "x86_64-pc-linux-gnu" ] && pass "-dumpmachine" || fail "-dumpmachine"
"$cc" --help | grep -q "^Usage: lean-cc" && pass "--help" || fail "--help"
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
(cd "$work" && "$cc" -### --fixture=two-unit/a -c -o fx.o 2>"$out/dry2.err") && [ ! -e "$work/fx.o" ] \
  && grep -q '"lean-cc" "-cc1" "two-unit/a"' "$out/dry2.err" && pass "-### shows the in-process compilation" || fail "-### compile"

echo "# response files"
rm -rf "$work"; cp -a "$tmpl" "$work"
printf -- "-c 'odd name.S'\n-o \"sub/r s.o\" -MD\n" > "$work/args.rsp"
(cd "$work" && "$cc" @args.rsp) && [ -e "$work/sub/r s.o" ] && grep -q 'sub/r\\ s.o:' "$work/sub/r s.d" \
  && pass "@file with quoted names and -MD" || fail "@file"
same_as_gcc "a missing @file is an input name" -c @nosuchfile

echo "# harness self-check"
# A wrapper that silently drops -MP must be caught by the comparison.
real=$cc; cc="$out/dropping-cc"
printf '#!/bin/sh\nfor a; do shift; [ "$a" = -MP ] || set -- "$@" "$a"; done\nexec "%s" "$@"\n' "$real" > "$cc"
chmod +x "$cc"
before=$fails; same_as_gcc "self-check" -M -MP main.S >/dev/null; caught=$((fails - before)); fails=$before
cc=$real
[ "$caught" -eq 1 ] && pass "harness self-check: a dropped flag is detected" || fail "harness self-check"

echo "---"; echo "$passes passed, $fails failed"
[ "$fails" -eq 0 ]
