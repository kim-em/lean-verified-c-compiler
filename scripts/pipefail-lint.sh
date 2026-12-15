#!/usr/bin/env bash
# pipefail-lint.sh FILE...: report every pipe into a quiet grep (#58, #68).
#
# Under `set -o pipefail`, `PRODUCER | grep -q PAT` fails with the
# producer's SIGPIPE (exit 141), or its write error when SIGPIPE is
# ignored, whenever grep stops at a match while the producer still
# writes. Whether a producer writes once depends on its arguments and its
# output's size, so no producer is exempt by name: each site either reads
# all of its input (`has`, in the test scripts) or carries its own
# exemption, `# pipefail-ok: REASON`, on the same command.
#
# A quiet grep is `grep`, `egrep` or `fgrep` given `-q` in any short-option
# group (`-q`, `-Fq`, `-F -q`, anywhere among its words, as GNU grep reads
# options after operands too; not as the value of `-e` and the like) or
# `--quiet`/`--silent`, after a `|` or
# `|&` (not `||`), on one line or on a pipe continued onto the next line
# (a line ending in `|` or `\`). Comment lines are skipped. Every file is
# scanned, whether or not it sets pipefail itself: a sourced helper
# inherits it from its caller.
#
# Usage: scripts/pipefail-lint.sh FILE...
#        scripts/pipefail-lint.sh --repo DIR   every tracked *.sh of DIR
#
# Prints FILE:LINE: TEXT for each finding. Exit 0: none; 1: findings; 2:
# no file given, `git ls-files` failing or listing nothing, or a file
# that cannot be read (nothing is taken for a clean scan unless every
# file was listed and read).
set -uo pipefail
if [ "${1-}" = "--repo" ]; then
  [ "$#" -eq 2 ] || { echo "usage: pipefail-lint.sh --repo DIR" >&2; exit 2; }
  cd "$2" || { echo "pipefail-lint: cannot enter $2" >&2; exit 2; }
  list=$(git ls-files -- '*.sh') || { echo "pipefail-lint: git ls-files failed in $2" >&2; exit 2; }
  [ -n "$list" ] || { echo "pipefail-lint: git ls-files lists no *.sh in $2" >&2; exit 2; }
  mapfile -t files <<<"$list"
  set -- "${files[@]}"
fi
if [ "$#" -eq 0 ]; then echo "pipefail-lint: no files to scan" >&2; exit 2; fi
for f in "$@"; do
  if ! [ -f "$f" ] || ! [ -r "$f" ]; then echo "pipefail-lint: cannot read $f" >&2; exit 2; fi
done
awk '
  function quiet_grep(s,    rest, seg, n, i, j, c, w, ws) {
    rest = s
    while (match(rest, /(^|[^|])\|&?[ \t]*(e|f)?grep([ \t]|$)/)) {
      rest = substr(rest, RSTART + RLENGTH)
      seg = rest
      if (match(seg, /(\||;|&&|\))/)) seg = substr(seg, 1, RSTART - 1)
      n = split(seg, ws, /[ \t]+/)
      for (i = 1; i <= n; i++) {
        w = ws[i]
        if (w == "--") break
        if (w == "--quiet" || w == "--silent") return 1
        # A long option that takes its value as the next word.
        if (w ~ /^--(regexp|file|max-count|after-context|before-context|context|label|devices|directories|binary-files|include|exclude|exclude-dir|exclude-from|color|colour)$/) { i++; continue }
        if (w !~ /^-[^-]/) continue
        # A group of short options (GNU grep reads them wherever they
        # are): the letters up to one that takes a value (the rest of the
        # word, or the next word).
        for (j = 2; j <= length(w); j++) {
          c = substr(w, j, 1)
          if (c == "q") return 1
          if (index("efmABCdD", c)) { if (j == length(w)) i++; break }
        }
      }
    }
    return 0
  }
  function flush() {
    if (text != "" && quiet_grep(text) && text !~ /pipefail-ok: *[^ ]/) {
      printf "%s:%d: %s\n", fname, start, text; found = 1
    }
    text = ""
  }
  FNR == 1 { if (NR > 1) flush(); fname = FILENAME }
  /^[ \t]*#/ { next }
  {
    if (text == "") start = FNR
    line = $0
    cont = (line ~ /(\||\\)[ \t]*$/)
    if (line ~ /\\[ \t]*$/) sub(/\\[ \t]*$/, "", line)
    text = (text == "" ? line : text " " line)
    if (!cont) flush()
  }
  END { flush(); exit found ? 1 : 0 }
' "$@"
r=$?
case $r in
  0|1) exit $r ;;
  *) echo "pipefail-lint: the scan failed (awk exit $r)" >&2; exit 2 ;;
esac
