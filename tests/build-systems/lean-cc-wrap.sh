#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
#
# The compiler the build-system harness gives the build tools
# (tests/build-systems/run.sh copies it into a directory first in PATH,
# as cc, gcc, c99 and clang, and passes that cc as CC). It runs lean-cc
# ($LEANCC_REAL) with its arguments, unchanged, and nothing else: a
# LEANCC_REAL that is not lean-cc is refused (PR 50's fourth review). It
# records the invocation in a new file REC of the directory
# $LEANCC_INVOCATIONS: REC.args (the arguments, NUL-separated), REC.cwd
# (the working directory), REC.err (lean-cc's standard error, which is
# then passed on), REC.out (after a success, each output file as
# "SHA256 REAL-PATH", hashed as lean-cc left it, after the wrapper has
# checked that it carries lean-cc's mark) and REC.rc (its exit
# status, written last: a record without one was killed). So the harness
# judges every invocation by its own exit status and diagnostics (PR 50's
# first review), and every object by its record.
#
# lean-cc runs with $LEANCC_SHIM (the wrapper's own directory) removed
# from PATH, so that the host gcc it drives for preprocessing, assembly
# and the link is the host's, not this wrapper.
set -u
# marked FILE: the ELF file FILE carries lean-cc's mark: its __vcc_
# symbols, or, for a unit that defines nothing (Automake's dependency
# probes compile only #includes), lean-cc's empty object: no symbol at all
# (gcc's has its FILE symbol) and no contents beyond notes. tests/build-
# systems/lib.sh's objects_by_lean applies the same rule.
marked() {
  local syms
  syms=$(nm -a -- "$1" 2>/dev/null)
  grep -q ' __vcc_' <<< "$syms" && return 0
  [ -z "$syms" ] && [ "$(head -c 18 -- "$1" | tail -c 2 | od -An -tu1 | tr -d ' ')" = 10 ] || return 1
  readelf -SW -- "$1" 2>/dev/null | awk '
    /^ *\[ *[0-9]+\]/ { sub(/^ *\[ *[0-9]+\] */, ""); n=$1; t=$2; z=$5
      if ((t == "PROGBITS" || t == "NOBITS") && n !~ /^\.note/ && z !~ /^0+$/) bad=1 }
    END { exit bad }'
}
[ -n "${LEANCC_INVOCATIONS:-}" ] && [ -n "${LEANCC_REAL:-}" ] \
  || { echo "lean-cc-wrap.sh: LEANCC_INVOCATIONS and LEANCC_REAL must be set" >&2; exit 99; }
rec=$(mktemp "$LEANCC_INVOCATIONS/inv.XXXXXXXX") || exit 99
printf '%s\0' "$@" > "$rec.args"
pwd -P > "$rec.cwd"
real=$(realpath -e -- "$LEANCC_REAL" 2>/dev/null)
if [ -z "$real" ] || [ "$(basename -- "$real")" != lean-cc ]; then
  echo "lean-cc-wrap.sh: refusing to run '$LEANCC_REAL': the only compiler this wrapper runs is lean-cc" | tee "$rec.err" >&2
  echo 99 > "$rec.rc"; exit 99
fi
if [ -n "${LEANCC_SHIM:-}" ]; then
  p=":$PATH:"; p=${p//":$LEANCC_SHIM:"/:}; p=${p#:}; PATH=${p%:}
fi
"$real" "$@" 2> "$rec.err"
rc=$?
cat "$rec.err" >&2
if [ "$rc" -eq 0 ]; then
  # The outputs: -o FILE (or -oFILE); without -o, gcc's defaults (BASE.o
  # or BASE.s in the working directory for -c or -S, a.out for a link).
  o=""; c=""; nolink=""; prev=""; ins=()
  for a in "$@"; do
    case $prev in
      -o) o=$a; prev=""; continue ;;
      -I|-D|-U|-include|-imacros|-isystem|-iquote|-idirafter|-MF|-MT|-MQ|-x|-L|-l|-u|-T|-Xlinker|-Xassembler|-Xpreprocessor|-z) prev=""; continue ;;
    esac
    case $a in
      -c) c=o ;; -S) c=s ;; -E|-M|-MM|-fsyntax-only) nolink=1 ;;
      -o?*) o=${a#-o} ;;
      -*) ;;
      *.c|*.s|*.S|*.i) ins+=("$a") ;;
    esac
    prev=$a
  done
  outs=()
  if [ -n "$o" ]; then [ "$o" = - ] || outs+=("$o")
  elif [ -n "$c" ]; then for i in "${ins[@]}"; do b=$(basename -- "$i"); outs+=("${b%.*}.$c"); done
  elif [ -z "$nolink" ]; then outs+=(a.out); fi
  # Each output is verified here, while it exists, before the build
  # system can read or remove it (PR 50's fifth review): an object or an
  # executable must carry lean-cc's __vcc_ symbols, assembly its __vcc_
  # labels; otherwise this compile fails, with status 99.
  : > "$rec.out"; bad=""
  for f in "${outs[@]}"; do
    [ -f "$f" ] || continue
    if [ -z "$nolink" ]; then
      if [ "$(head -c 4 -- "$f" | od -An -c | tr -d ' ')" = '177ELF' ]; then
        marked "$f" || bad="$f (an ELF file without lean-cc's __vcc_ symbols)"
      elif [ "$c" = s ]; then
        grep -q '__vcc_' -- "$f" || bad="$f (assembly without __vcc_ labels)"
      fi
      if [ -n "${bad:-}" ]; then
        echo "lean-cc-wrap.sh: the output $bad is not lean-cc's; failing the compile" | tee -a "$rec.err" >&2
        rc=99; break
      fi
    fi
    printf '%s %s\n' "$(sha256sum -- "$f" | cut -d' ' -f1)" "$(realpath -e -- "$f")" >> "$rec.out"
  done
fi
printf '%s\n' "$rc" > "$rec.rc"
exit "$rc"
