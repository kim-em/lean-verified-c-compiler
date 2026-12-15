#!/usr/bin/env bash
# pipefail-lint.sh FILE...: report every pipe into a quiet grep (#58, #68, #84).
#
# Under `set -o pipefail`, `PRODUCER | grep -q PAT` fails with the
# producer's SIGPIPE (exit 141), or its write error when SIGPIPE is
# ignored, whenever grep stops at a match while the producer still
# writes. Whether a producer writes once depends on its arguments and its
# output's size, so no producer is exempt by name: each site either reads
# all of its input (`has`, in the test scripts) or carries its own
# exemption, a comment `# pipefail-ok: REASON` (REASON not blank) on a
# line of the pipeline, from its first line to the line of the grep.
# Text inside quotes or a here-document is not a comment.
#
# This is a small scanner, not a shell parser. It reads quoting (single,
# double, $'...'), backslash escapes and escaped newlines, comments (a
# `#` at the start of a word), $(...), `...`, (...), {...}, <(...) and
# >(...), ${...}, $((...)) and ((...)), here-documents (their bodies are
# skipped) and here-strings, case patterns, and the separators | |& || &&
# ; & and newlines; a pipe goes on past newlines, blank lines and
# comments. The command after a pipe is reported if it is a quiet grep:
# `grep`, `egrep` or `fgrep`, after assignments, `command` or `env
# NAME=VALUE...`, given `-q` in any short-option group (anywhere among its
# words, as GNU grep reads options after operands too; not as the value
# of `-e` and the like), or `--quiet`/`--silent` or an abbreviation of
# either. Inside a compound command that reads a pipe (a loop, an `if`, a
# group or a subshell after `|`), a quiet grep is reported unless it reads
# a file operand or its own redirected input. Every file is scanned,
# whether or not it sets pipefail itself, because a sourced helper
# inherits pipefail from its caller.
#
# What it does not follow, it reports as `unsupported (...)`, with the
# same exemption: a grep after a pipe run through a wrapper (timeout,
# nice, stdbuf, nohup, sudo, setsid, ionice, taskset, flock, chronic,
# unbuffer, time, exec, builtin) or through `env` with options, a grep in
# a string run by eval or a shell (sh, bash, dash, ksh, zsh) after a
# pipe, and a command after a pipe named by an expansion and given -q,
# --quiet or --silent. It does not see through
# functions or aliases (a function that runs `grep -q`, piped into, is
# missed), nested backquotes, or the text of strings run by eval or a
# shell elsewhere.
#
# Usage: scripts/pipefail-lint.sh FILE...
#        scripts/pipefail-lint.sh --repo DIR   every tracked *.sh of DIR
#
# Prints FILE:LINE: [KIND: ]TEXT for each finding, LINE the pipeline's
# first. Exit 0: none; 1: findings; 2: no file given, `git ls-files`
# failing or listing nothing, a file that cannot be read, or one the
# scanner cannot finish (an unterminated quote, substitution, group or
# here-document). Nothing is taken for a clean scan unless every file was
# listed, read and scanned to its end.
set -uo pipefail
if [ "${1-}" = "--repo" ]; then
  [ "$#" -eq 2 ] || { echo "usage: pipefail-lint.sh --repo DIR" >&2; exit 2; }
  # Not through CDPATH: DIR is the directory named (#84).
  CDPATH='' cd -- "$2" || { echo "pipefail-lint: cannot enter $2" >&2; exit 2; }
  # NUL-separated, so that every name is read as it is (#84).
  lst=$(mktemp) || { echo "pipefail-lint: mktemp failed" >&2; exit 2; }
  if ! git ls-files -z -- '*.sh' > "$lst"; then
    rm -f -- "$lst"; echo "pipefail-lint: git ls-files failed in $2" >&2; exit 2
  fi
  mapfile -d '' -t files < "$lst"; rm -f -- "$lst"
  [ "${#files[@]}" -gt 0 ] || { echo "pipefail-lint: git ls-files lists no *.sh in $2" >&2; exit 2; }
  set -- "${files[@]}"
fi
if [ "$#" -eq 0 ]; then echo "pipefail-lint: no files to scan" >&2; exit 2; fi
names=()
for f in "$@"; do
  if ! [ -f "$f" ] || ! [ -r "$f" ]; then echo "pipefail-lint: cannot read $f" >&2; exit 2; fi
  # A relative name goes to awk as ./NAME, so that awk never takes it for
  # an assignment (`mode=other.sh`, #84); findings print it without.
  case $f in /*|./*) names+=("$f") ;; *) names+=("./$f") ;; esac
done
set -- "${names[@]}"
awk '
# --- The scanner (see the header). State per open frame k: T[k] its
# type; for a code frame (top, cmd $(...), par (...), pst <(...)/>(...),
# bt `...`, brace {...}): W/INW the word being read, NW and WD[k,i] the
# current command, its words, CL its first line, PIPED whether it follows a
# pipe, PS the first line of the pipeline, PF whether the frame reads a pipe
# (a group or subshell after a pipe), KW/KPL the keyword nesting and the
# level of a compound command after a pipe, CASE the open case commands,
# RED a redirection waiting for its word, SIN a stdin redirection of the
# command, CONT a newline that does not end the command (after |, &&, ||).
function code(t) { return t == "top" || t == "cmd" || t == "par" || t == "pst" || t == "bt" || t == "brace" }
function owner(   k) { k = d; while (!code(T[k])) k--; return k }
function addc(c,   k) { k = owner(); W[k] = W[k] c; INW[k] = 1 }
function reset(k) { W[k] = ""; INW[k] = 0; NW[k] = 0; CL[k] = 0; PIPED[k] = 0; PS[k] = 0; PF[k] = 0
  KW[k] = 0; KPL[k] = 0; CASE[k] = 0; RED[k] = ""; SIN[k] = 0; CONT[k] = 0 }
function inpiped(k) { return PIPED[k] || PF[k] || (KPL[k] && KW[k] >= KPL[k]) }
function push(t,   p) { p = d; d++; T[d] = t; if (code(t)) { reset(d); PF[d] = (t == "pst2") } }
function pushcode(t, piped) { push(t); PF[d] = piped }
function closeframe(   k) { k = d; endword(); endcmd(k); d-- }
function pop() { if (code(T[d])) closeframe(); else d-- }
function finding(l, e, kind) { nf++; FL[nf] = l; FE[nf] = e; FK[nf] = kind }
function isgrep(w) { return w ~ /(^|\/)(e|f)?grep$/ }
# Whether the words of grep from j on make it quiet (QUIET) and give it a
# file to read rather than standard input (FILEOP).
function greparg(k, j,    w, c, x, pat, nonop, endop, rec) {
  QUIET = 0; pat = 0; nonop = 0; endop = 0; rec = 0
  for (; j <= NW[k]; j++) {
    w = WD[k, j]
    if (endop || w == "-" || w !~ /^-/) { if (w != "-") nonop++; continue }
    if (w == "--") { endop = 1; continue }
    if (w ~ /^--/) {
      x = w; sub(/=.*/, "", x)
      if (x == "--quiet" || x == "--silent" || (length(x) >= 4 && (index("--quiet", x) == 1 || index("--silent", x) == 1))) QUIET = 1
      if (x == "--regexp" || x == "--file") pat = 1
      if (x == "--recursive" || x == "--dereference-recursive") rec = 1
      # A long option that requires a value takes the next word unless
      # given one with `=` (--color and --colour take one only with `=`).
      if (w !~ /=/ && x ~ /^--(regexp|file|max-count|after-context|before-context|context|label|devices|directories|binary-files|include|exclude|exclude-dir|exclude-from|group-separator)$/) j++
      continue
    }
    # A group of short options, up to one that takes a value (the rest
    # of the word, or the next word).
    for (x = 2; x <= length(w); x++) {
      c = substr(w, x, 1)
      if (c == "q") QUIET = 1
      if (c == "r" || c == "R") rec = 1
      if (index("efmABCdD", c)) { if (c == "e" || c == "f") pat = 1; if (x == length(w)) j++; break }
    }
  }
  FILEOP = rec || nonop - (pat ? 0 : 1) > 0
  return QUIET
}
function check(k, direct,    i, w, n, j, l, e, wrap) {
  l = direct ? PS[k] : CL[k]; e = FNR; n = NW[k]; i = 1
  while (i <= n && WD[k, i] ~ /^[A-Za-z_][A-Za-z_0-9]*(\[[^]]*\])?\+?=/) i++
  if (WD[k, i] == "command") {
    i++
    while (i <= n && WD[k, i] ~ /^-/) { if (WD[k, i] == "--") { i++; break } if (WD[k, i] ~ /[vV]/) return; i++ }
  }
  if (WD[k, i] == "env") {
    i++
    while (i <= n && WD[k, i] ~ /^[A-Za-z_][A-Za-z_0-9]*=/) i++
    if (WD[k, i] ~ /^-/) { for (j = i; j <= n; j++) if (isgrep(WD[k, j])) { finding(l, e, "unsupported (grep under env with options)"); return } return }
  }
  w = WD[k, i]
  if (isgrep(w)) {
    if (greparg(k, i + 1) && (direct || (!SIN[k] && !FILEOP)))
      finding(l, e, direct ? "" : "a quiet grep in a compound command that reads a pipe")
    return
  }
  wrap = w ~ /^(timeout|nice|stdbuf|nohup|sudo|setsid|ionice|taskset|flock|chronic|unbuffer|time|exec|builtin)$/
  for (j = i + 1; j <= n; j++) {
    if (wrap && isgrep(WD[k, j])) { finding(l, e, "unsupported (grep run by " w ")"); return }
    if (w ~ /^(eval|sh|bash|dash|ksh|zsh)$/ && WD[k, j] ~ /grep/) { finding(l, e, "unsupported (grep in a string run by " w ")"); return }
    if (w ~ /\$/ && WD[k, j] ~ /^(-[A-Za-z]*q[A-Za-z]*|--quiet|--silent)$/) { finding(l, e, "unsupported (a command named by an expansion, with " WD[k, j] ")"); return }
  }
}
function endcmd(k) {
  if (NW[k] > 0 && (PIPED[k] || inpiped(k))) check(k, PIPED[k])
  NW[k] = 0; SIN[k] = 0; RED[k] = ""
}
function endword(   k, w, r) {
  k = owner(); if (!INW[k]) return
  w = W[k]; W[k] = ""; INW[k] = 0
  if (RED[k] != "") {
    r = RED[k]; RED[k] = ""
    if (r == "hd" || r == "hdt") { nh++; HD[nh] = w; HDT[nh] = (r == "hdt") }
    return
  }
  CONT[k] = 0
  if (NW[k] == 0) {
    if (w ~ /^(if|while|until|for|select|case)$/) {
      KW[k]++; if (w == "case") CASE[k]++
      if (PIPED[k] && !KPL[k]) KPL[k] = KW[k]
      if (!CL[k]) CL[k] = FNR
      if (PIPED[k] && !PS[k]) PS[k] = CL[k]
      PIPED[k] = 0; CL[k] = 0; return
    }
    if (w ~ /^(fi|done|esac)$/) {
      if (w == "esac" && CASE[k] > 0) CASE[k]--
      if (KPL[k] && KW[k] <= KPL[k]) KPL[k] = 0
      if (KW[k] > 0) KW[k]--
      if (!CL[k]) CL[k] = FNR
      return
    }
    if (w ~ /^(then|do|else|elif|in|!|time)$/) { CL[k] = 0; return }
    if (w == "{") { if (!CL[k]) CL[k] = FNR; pushcode("brace", inpiped(k)); return }
    if (w == "}" && T[k] == "brace") { endcmd(k); d--; return }
    if (!CL[k]) CL[k] = FNR
  }
  NW[k]++; WD[k, NW[k]] = w
}
function pipe(   k) {
  endword(); k = owner()
  if (!PS[k]) PS[k] = CL[k] ? CL[k] : FNR
  endcmd(k); PIPED[k] = 1; CL[k] = 0; CONT[k] = 1
}
function sep(op,   k) {
  endword(); k = owner(); endcmd(k)
  PIPED[k] = 0; PS[k] = 0; CL[k] = 0; CONT[k] = (op == "&&" || op == "||")
}
function comment(s) { if (s ~ /^#[ \t]*pipefail-ok:[ \t]*[^ \t]/) EX[FNR] = 1 }
function scanline(line,    n, i, c, t, k, two, three, join) {
  if (inhd) {
    if (HDT[hi]) sub(/^\t+/, "", line)
    if (line == HD[hi]) { hi++; if (hi > nh) { inhd = 0; nh = 0 } }
    return
  }
  n = length(line); i = 1; join = 0
  while (i <= n) {
    c = substr(line, i, 1); t = T[d]; two = substr(line, i, 2); three = substr(line, i, 3)
    if (t == "sq") { if (c == "\047") d--; else addc(c); i++; continue }
    if (t == "ansi") {
      if (c == "\\") { if (i == n) { join = 1; i++; continue } addc(substr(line, i + 1, 1)); i += 2; continue }
      if (c == "\047") d--; else addc(c); i++; continue
    }
    if (t == "arith") { if (c == "(") AP[d]++; else if (c == ")" && --AP[d] == 0) d--; i++; continue }
    if (t == "dq" || t == "param") {
      if (c == "\\") { if (i == n) { join = 1; i++; continue } addc(substr(line, i + 1, 1)); i += 2; continue }
      if (t == "dq" && c == "\"") { d--; i++; continue }
      if (t == "param" && c == "}") { d--; i++; continue }
      if (t == "param" && c == "\047") { push("sq"); i++; continue }
      if (t == "param" && c == "\"") { push("dq"); i++; continue }
      if (three == "$((") { addc("$"); push("arith"); AP[d] = 2; i += 3; continue }
      if (two == "$(") { addc("$"); pushcode("cmd", 0); i += 2; continue }
      if (two == "${") { addc("$"); push("param"); i += 2; continue }
      if (c == "`") { addc("$"); pushcode("bt", 0); i++; continue }
      addc(c); i++; continue
    }
    # A code frame.
    k = d
    if (c == "\\") { if (i == n) { join = 1; i++; continue } addc(substr(line, i + 1, 1)); i += 2; continue }
    if (c == "\047") { addc(""); push("sq"); i++; continue }
    if (c == "\"") { addc(""); push("dq"); i++; continue }
    if (c == "$") {
      if (three == "$((") { addc("$"); push("arith"); AP[d] = 2; i += 3; continue }
      if (two == "$(") { addc("$"); pushcode("cmd", 0); i += 2; continue }
      if (two == "${") { addc("$"); push("param"); i += 2; continue }
      if (two == "$\047") { addc(""); push("ansi"); i += 2; continue }
      addc(c); i++; continue
    }
    if (c == "`") { if (t == "bt") pop(); else { addc("$"); pushcode("bt", 0) } i++; continue }
    if (c == "#" && !INW[k]) { comment(substr(line, i)); i = n + 1; continue }
    if (c == " " || c == "\t") { endword(); i++; continue }
    if (c == "|") {
      if (two == "||") { sep("||"); i += 2; continue }
      pipe(); i += (two == "|&") ? 2 : 1; continue
    }
    if (c == "&") {
      if (two == "&&") { sep("&&"); i += 2; continue }
      if (two == "&>") { endword(); RED[k] = "skip"; i += 2; if (substr(line, i, 1) == ">") i++; continue }
      sep("&"); i++; continue
    }
    if (c == ";") { sep(";"); i++; while (i <= n && index(";&", substr(line, i, 1))) i++; continue }
    if (c == "(") {
      if (!INW[k] && NW[k] == 0 && two == "((") { push("arith"); AP[d] = 2; i += 2; continue }
      if (INW[k]) { pushcode("par", 0); i++; continue }     # an array or the () of a function
      endword(); if (!CL[k]) CL[k] = FNR
      pushcode("par", inpiped(k)); i++; continue
    }
    if (c == ")") {
      endword(); k = owner()                                 # so that a closing esac is seen
      if (CASE[k] > 0) { sep(")"); i++; continue }           # a case pattern
      if (t == "cmd" || t == "par" || t == "pst") { pop(); i++; continue }
      sep(")"); i++; continue
    }
    if (c == "<" || c == ">") {
      if (two == "<(" || two == ">(") { addc("$"); pushcode("pst", c == ">"); i += 2; continue }
      endword()
      if (three == "<<<") { RED[k] = "skip"; SIN[k] = 1; i += 3; continue }
      if (three == "<<-") { RED[k] = "hdt"; SIN[k] = 1; i += 3; continue }
      if (two == "<<") { RED[k] = "hd"; SIN[k] = 1; i += 2; continue }
      if (c == "<") SIN[k] = 1
      RED[k] = "skip"; i++
      while (i <= n && index(">&|", substr(line, i, 1))) i++
      continue
    }
    addc(c); i++
  }
  if (join) return
  t = T[d]
  if (t == "sq" || t == "dq" || t == "param" || t == "ansi") { addc("\n"); return }
  if (t == "arith") return
  endword(); k = owner()
  if (!CONT[k]) sep("\n")
  if (nh > 0) { inhd = 1; hi = 1 }
}
function beginfile() {
  fname = FILENAME; sub(/^\.\//, "", fname)
  d = 0; T[0] = "top"; reset(0); nf = 0; nh = 0; inhd = 0
  split("", EX); split("", src)
}
function endfile(   i, l, ex) {
  if (fname == "") return
  scanline(""); if (d == 0) { endword(); sep("\n") }
  if (d > 0 || inhd) { printf "pipefail-lint: %s: cannot scan: an unterminated %s at the end of the file\n", fname, inhd ? "here-document" : "quote or substitution" > "/dev/stderr"; bad = 1 }
  for (i = 1; i <= nf; i++) {
    ex = 0
    for (l = FL[i]; l <= FE[i]; l++) if (l in EX) ex = 1
    if (!ex) { printf "%s:%d: %s%s\n", fname, FL[i], (FK[i] != "" ? FK[i] ": " : ""), src[FL[i]]; found = 1 }
  }
  fname = ""
}
FNR == 1 { endfile(); beginfile() }
{ src[FNR] = $0; scanline($0) }
END { endfile(); exit bad ? 2 : (found ? 1 : 0) }
' "$@"
r=$?
case $r in
  0|1) exit $r ;;
  *) echo "pipefail-lint: the scan failed (awk exit $r)" >&2; exit 2 ;;
esac
