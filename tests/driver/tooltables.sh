#!/usr/bin/env bash
# The assembler and linker tables of Driver/ToolArgs.lean against the host
# tools: every entry of each table is run through gcc, on a real assembly
# (`gcc -c -Wa,…`) or a real link (`gcc -Wl,…`), in each spelling the
# table gives it, to show that the table describes the tools on this host:
#
#  * the option is accepted (gcc succeeds and writes its output; an
#    option that only prints and exits, such as --help, succeeds);
#  * it takes exactly the operand the table says: for an option with an
#    operand, given separately (`-Wl,-soname,libx.so.1`), joined
#    (`-lfx`) or after `=` (`--soname=libx.so.1`), the word after the
#    operand is still read as an input; for an option without one, the
#    next word is (an input that does not exist must be reported
#    missing, so it was not taken for an operand);
#  * an option the table marks as writing a file writes it.
#
# Each entry needs a sample operand below (an entry without one fails), so
# a new table entry cannot go unchecked. An entry the host's tool does not
# know at all (an option of a newer or older binutils: the tool reports
# its double-dash spelling as an unrecognized option) is skipped, and
# reported as skipped.
#
# The runs do not depend on the host gcc's defaults: every link is made
# with -no-pie (a default PIE link refuses -r and the --omagic family),
# so the same entries are checked on every host.
#
# Usage: tests/driver/tooltables.sh LEAN-CC OUTDIR (LEAN-CC is unused: the
# tables are printed by tests/driver/ToolTables.lean).
set -uo pipefail
out=$2
root=$(cd "$(dirname "$0")/../.." && pwd)
rm -rf "$out"; mkdir -p "$out"
passes=0; fails=0; skips=0
# The completion trailer tests/run.sh checks (#773): each result line adds
# a byte to this file (from a subshell too), and the last line printed is
# "tooltables: N results", N the number of result lines (each one line: a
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
# has GREP-ARGS: grep -q of standard input that reads all of it (#58).
# Under pipefail, `PRODUCER | grep -q` fails with the producer's SIGPIPE
# (exit 141) when grep stops at a match while the producer still writes.
has() { local r; grep -q "$@"; r=$?; cat > /dev/null; return $r; }
skip() { tally; skips=$((skips+1)); printf 'SKIP %s\n' "${1//$'\n'/ }"; }

# With Lake's artifact cache, the .olean files can be in the cache only;
# LAKE_RESTORE_ARTIFACTS puts them in .lake/build, where `lake env lean`
# loads them (as tests/regalloc-corpus.sh does).
# On failure Lake's output is the diagnostic, so it is printed.
if ! build_log=$(cd "$root" && LAKE_RESTORE_ARTIFACTS=true lake build Driver.ToolArgs 2>&1); then
  printf '%s\n' "$build_log" >&2
  fail "Driver.ToolArgs does not build"; echo "---"; echo "$passes passed, $fails failed"; exit 1
fi
tables=$(cd "$root" && lake env lean --run tests/driver/ToolTables.lean) \
  || { fail "cannot print the tables (tests/driver/ToolTables.lean)"; echo "---"; echo "$passes passed, $fails failed"; exit 1; }

# --- The template every run starts from.
tmpl="$out/tmpl"; mkdir -p "$tmpl/inc"
printf '\t.text\n\t.globl f\nf:\n\tret\n\t.section .note.GNU-stack,"",@progbits\n' > "$tmpl/f.s"
printf '\t.text\n\t.globl g\ng:\n\tret\n\t.section .note.GNU-stack,"",@progbits\n' > "$tmpl/g.s"
printf '\t.text\n\t.globl _start\n_start:\n\tcall f\n\tret\n\t.section .note.GNU-stack,"",@progbits\n' > "$tmpl/start.s"
# MRI mode (as -M, --mri) reads no .section directive.
printf '\t.text\n\t.globl f\nf:\n\tret\n' > "$tmpl/mri-f.s"
printf '\t.text\n\t.globl g\ng:\n\tret\n' > "$tmpl/mri-g.s"
printf '\t.globl h\n\t.set h, 0x1234\n\t.section .note.GNU-stack,"",@progbits\n' > "$tmpl/syms.s"
(cd "$tmpl" && as f.s -o fdef.o && as start.s -o start.o && as syms.s -o syms.o && as g.s -o lib.o \
  && ar rcs libfx.a lib.o && rm lib.o) || { fail "cannot build the template"; exit 1; }
ld --verbose | sed -n '/^======/,/^======/p' | sed '1d;$d' > "$tmpl/default.ld"
printf '{ global: *; };\n' > "$tmpl/vers.map"
printf '{ f; };\n' > "$tmpl/dyn.list"
printf '_start\nf\n' > "$tmpl/syms.txt"
printf 'nomatch-*.o fdef.o\n' > "$tmpl/remap.txt"
: > "$tmpl/mri.txt"
: > "$tmpl/order.txt"
plugin=$(gcc -print-prog-name=liblto_plugin.so)

# Sample operands, by tool and option name without its dashes.
declare -A V=(
  [as:debug-prefix-map]=-old=/src [as:defsym]=sym=1 [as:size-check]=warning
  [as:elf-stt-common]=yes [as:generate-missing-build-notes]=no [as:gdwarf-cie-version]=4
  [as:hash-size]=4051 [as:multibyte-handling]=allow [as:listing-lhs-width]=2
  [as:listing-lhs-width2]=2 [as:listing-rhs-width]=100 [as:listing-cont-lines]=4
  [as:march]=generic64 [as:mtune]=generic64 [as:msse-check]=warning [as:moperand-check]=warning
  [as:mavxscalar]=128 [as:mvexwig]=0 [as:mevexlig]=128 [as:mevexwig]=0 [as:mevexrcig]=rne
  [as:mmnemonic]=att [as:msyntax]=att [as:mx86-used-note]=yes [as:momit-lock-prefix]=no
  [as:mfence-as-lock-add]=no [as:mrelax-relocations]=yes [as:malign-branch-boundary]=32
  [as:malign-branch]=jcc [as:malign-branch-prefix-size]=5 [as:mlfence-after-load]=no
  [as:mlfence-before-indirect-branch]=none [as:mlfence-before-ret]=none
  [as:compress-debug-sections]=zlib [as:MD]=dep-as.d [as:I]=inc [as:Q]=y [as:o]=t.o
  [ld:a]=default [ld:A]=i386:x86-64 [ld:architecture]=i386:x86-64 [ld:b]=elf64-x86-64
  [ld:format]=elf64-x86-64 [ld:c]=mri.txt [ld:mri-script]=mri.txt [ld:e]=_start
  [ld:entry]=_start [ld:h]=libx.so.1 [ld:soname]=libx.so.1
  [ld:I]=/lib64/ld-linux-x86-64.so.2 [ld:dynamic-linker]=/lib64/ld-linux-x86-64.so.2
  [ld:l]=fx [ld:library]=fx [ld:L]=. [ld:library-path]=. [ld:m]=elf_x86_64 [ld:O]=1
  [ld:P]=libaudit.so [ld:depaudit]=libaudit.so [ld:audit]=libaudit.so [ld:R]=syms.o
  [ld:just-symbols]=syms.o [ld:T]=default.ld [ld:script]=default.ld
  [ld:default-script]=default.ld [ld:dT]=default.ld [ld:u]=f [ld:undefined]=f [ld:y]=f
  [ld:trace-symbol]=f [ld:Y]=/usr/lib [ld:z]=now [ld:o]=prog [ld:output]=prog
  [ld:dependency-file]=dep.d [ld:gpsize]=8 [ld:sysroot]=/ [ld:plugin]=$plugin
  [ld:plugin-opt]=-pass-through=-lgcc [ld:remap-inputs-file]=remap.txt
  [ld:remap-inputs]=nomatch-*.o=fdef.o [ld:require-defined]=f [ld:assert]=definitions
  [ld:defsym]=sym=0x10 [ld:fini]=f [ld:init]=f [ld:Map]=out.map
  [ld:retain-symbols-file]=syms.txt [ld:rpath]=/opt/lib [ld:rpath-link]=/opt/lib
  [ld:sort-section]=name [ld:section-ordering-file]=order.txt [ld:spare-dynamic-tags]=5
  [ld:task-link]=f [ld:section-start]=.mysec=0x9000000 [ld:Tbss]=0x9000000
  [ld:Tdata]=0x8000000 [ld:Ttext]=0x500000 [ld:Ttext-segment]=0x500000
  [ld:Trodata-segment]=0x600000 [ld:Tldata-segment]=0x700000
  [ld:unresolved-symbols]=report-all [ld:version-script]=vers.map
  [ld:version-exports-section]=f [ld:dynamic-list]=dyn.list [ld:export-dynamic-symbol]=f
  [ld:export-dynamic-symbol-list]=dyn.list [ld:wrap]=g [ld:ignore-unresolved-symbol]=nosym
  [ld:error-handling-script]=/bin/true [ld:orphan-handling]=place
  [ld:ctf-share-types]=share-unconflicted [ld:hash-size]=31 [ld:max-cache-size]=1000000
  [ld:exclude-libs]=ALL [ld:hash-style]=gnu [ld:compress-debug-sections]=none
  [ld:flto-partition]=one [ld:fuse-ld]=bfd [ld:oformat]=elf64-x86-64 [ld:out-implib]=imp.a
  [ld:unique]=.text [ld:demangle]=auto [ld:sort-common]=ascending [ld:split-by-file]=1000
  [ld:split-by-reloc]=1000 [ld:verbose]=1 [ld:build-id]=sha1 [ld:package-metadata]='{"a":"b"}'
)
# Options that only print and exit: they must succeed; they write nothing.
declare -A EXITS=([as:help]=1 [as:target-help]=1 [as:version]=1 [as:dump-config]=1
  [ld:help]=1 [ld:target-help]=1 [ld:version]=1 [ld:print-sysroot]=1)
# Options silencing ld's diagnostics, missing inputs included: the probe is
# an object instead, defining the absolute symbol h, which must be linked
# in.
declare -A QUIET=([ld:w]=1 [ld:no-warnings]=1)
# Options that need another before them.
declare -A PRE=([ld:")"]="-(" [ld:end-group]=--start-group [ld:pop-state]=--push-state)
declare -A MRI=([as:M]=1 [as:mri]=1)

work="$out/work"
# run TOOL WORDS: in a fresh copy of the template, assemble or link with the
# words forwarded (comma-separated, as -Wa,/-Wl, take them). Leaves the
# status in $rc and the diagnostics in $out/err.
run() {
  rm -rf "$work"; cp -a "$tmpl" "$work"
  if [ "$1" = as ]; then (cd "$work" && gcc -c "-Wa,$2" "${src}f.s" -o t.o >"$out/stdout" 2>"$out/err" </dev/null)
  else (cd "$work" && gcc -no-pie -nostdlib -nostartfiles -L. start.o fdef.o "-Wl,$2" -o prog >"$out/stdout" 2>"$out/err" </dev/null); fi
  rc=$?
}
# The word that must still be read as an input after the option.
probe() {
  if [ "$1" = as ]; then echo "${src}g.s"; elif [ -n "${QUIET[$1:$2]:-}" ]; then echo syms.o
  else echo nosuch-probe.o; fi
}
# Was the probe read as an input? For as, g.s was assembled in (it defines
# g); for ld, the missing nosuch-probe.o was reported (so the link fails).
probe_read() {
  if [ "$1" = as ]; then [ "$rc" -eq 0 ] && nm "$work/t.o" 2>/dev/null | has ' T g$'
  elif [ -n "${QUIET[$1:$2]:-}" ]; then [ "$rc" -eq 0 ] && nm "$work/prog" 2>/dev/null | has ' A h$'
  else [ "$rc" -ne 0 ] && grep -q "cannot find nosuch-probe.o" "$out/err"; fi
}
# What a run produced: the output (or, for an option that exits, what it
# printed) and the names of the files left behind.
digest() {
  { if [ "$1" = as ]; then cat "$work/t.o" 2>/dev/null; else cat "$work/prog" 2>/dev/null; fi
    cat "$out/stdout"; (cd "$work" && find . -type f | sort); } | md5sum
}
produced() { if [ "$1" = as ]; then [ -s "$work/t.o" ]; else [ -s "$work/prog" ]; fi; }

# check TOOL NAME WORDS: the option, spelled as WORDS, is accepted, and the
# next word is an input. A single-dash spelling of a long option ($long1)
# must also do what the double-dash one does (identical output), so that a
# word ld or as would read as a single-letter option with a joined operand
# (`-undefined-version` as `-u ndefined-version`) is caught.
check() {
  local tool=$1 key=$2 opt=$3 words=$3 pre=${PRE[$1:$2]:-}; why=""
  [ -n "$pre" ] && words="$pre,$opt"
  src=""; [ -n "${MRI[$tool:$key]:-}" ] && src=mri-
  run "$tool" "$words"
  if [ "$rc" -ne 0 ]; then why="gcc fails with $words: $(grep -m1 -v '^collect2' "$out/err" | cut -c1-90)"
  elif [ -n "${EXITS[$tool:$key]:-}" ] && produced "$tool"; then why="$words does not exit"
  elif [ -z "${EXITS[$tool:$key]:-}" ] && ! produced "$tool"; then why="no output with $words"
  elif grep -q "cannot find entry symbol" "$out/err"; then why="$words is read as -e (entry)"
  elif [ -n "$writes_file" ] && [ ! -e "$work/$writes_file" ]; then why="$words does not write $writes_file"
  else
    # (Not for an option that exits: collect2 answers --help itself.)
    if [ -n "$long1" ] && [ -z "${EXITS[$tool:$key]:-}" ]; then
      local d1; d1=$(digest "$tool")
      run "$tool" "${pre:+$pre,}-$opt"
      [ "$d1" = "$(digest "$tool")" ] || why="$opt does not do what -$opt does"
    fi
    if [ -z "$why" ] && [ -z "${EXITS[$tool:$key]:-}" ]; then
      run "$tool" "$words,$(probe "$tool" "$key")"
      probe_read "$tool" "$key" || why="after $words, $(probe "$tool" "$key") is not read as an input"
    fi
  fi
  [ -z "$why" ]
}

# host_lacks TOOL KEY ARITY VALUE: the host's tool does not know the long
# option KEY at all (it reports --KEY as unrecognized).
host_lacks() {
  local w
  [ ${#2} -le 1 ] && return 1
  case $3 in flag) w="--$2" ;; *) w="--$2=$4" ;; esac
  src=""; run "$1" "$w"
  grep -Eq -- "unrecogni[sz]ed option '--$2" "$out/err"
}

while read -r tool name arity writes _forward; do
  key=${name#-}; key=${key#-}
  v=${V[$tool:$key]-}
  writes_file=""
  # A long option spelled with one dash (compared with its two-dash spelling).
  long1=""; if [ "${name:1:1}" != - ] && [ ${#name} -gt 2 ] && grep -qx -- "$tool -$name .*" <<< "$tables"; then long1=1; fi
  case $arity in
    flag) forms=("$name") ;;
    sep) forms=("$name,$v") ;;
    sepOrJoined) forms=("$name,$v" "$name$v") ;;
    joined) forms=("$name$v") ;;
    eq) forms=("$name=$v") ;;
    sepOrEq) forms=("$name,$v" "$name=$v") ;;
    flagOrEq) forms=("$name" "$name=$v") ;;
  esac
  if [ "$arity" != flag ] && [ -z "$v" ]; then fail "$tool $name ($arity): no sample operand in tooltables.sh"; continue; fi
  bad=""
  for w in "${forms[@]}"; do
    writes_file=""
    # The output named with -o goes where gcc's own -o would; other
    # writes are checked to be made.
    if [ "$writes" = true ] && [ "$key" != o ] && [ "$key" != output ] && [ "$w" != "$name" ]; then writes_file=$v; fi
    check "$tool" "$key" "$w" || { bad=$why; break; }
  done
  if [ -n "$bad" ] && host_lacks "$tool" "$key" "$arity" "$v"; then
    skip "$tool $name ($arity): this host's $tool does not know --$key"
  elif [ -n "$bad" ]; then fail "$tool $name ($arity): $bad"
  else pass "$tool $name ($arity${writes_file:+, writes}): ${forms[*]}"; fi
done <<< "$tables"

# The listing options of as, read apart from the table (asListing).
long1=""
for w in -al -ahls -acdghlmns "-alh=list.txt"; do
  writes_file=""; case $w in *=*) writes_file=${w#*=} ;; esac
  check as listing "$w" && pass "as $w (listing)" || fail "as $w (listing): $why"
done
# --force-exe-suffix also writes the output with .exe appended.
for w in --force-exe-suffix -force-exe-suffix; do
  writes_file=prog.exe; check ld force-exe-suffix "$w" && pass "ld $w writes prog.exe too" || fail "ld $w: $why"
done

echo "---"; echo "$passes passed, $fails failed, $skips skipped"
wc -c < "$results" > /dev/null || { echo "FAIL the result counter $results cannot be read"; exit 2; }
echo "tooltables: $(wc -c < "$results" | tr -d ' ') results"
[ "$fails" -eq 0 ]
