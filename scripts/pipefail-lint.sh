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
# `#` at the start of a word), $(...), `...` (outside the subset: refused), (...), {...}, <(...) and
# >(...), ${...}, $((...)) and ((...)), here-documents (their bodies are
# skipped) and here-strings, case patterns, and the separators | |& || &&
# ; & and newlines; a pipe goes on past newlines, blank lines and
# comments. The command after a pipe is reported if it is a quiet grep:
# `grep`, `egrep` or `fgrep`, after assignments, `command` or `env
# NAME=VALUE...` (also by path, `/usr/bin/env`), given `-q` in any
# short-option group (anywhere among its words, as GNU grep by default
# reads options after operands too, without POSIXLY_CORRECT; not as the
# value of `-e` and the like), or
# `--quiet`/`--silent` or any abbreviation GNU grep resolves to either
# (`--q`; and `--reg` is --regexp, taking the next word). Words are read
# as Bash reads them in these respects: a descriptor prefix (`2>`) is no word, `"\-q"` keeps
# its backslash, `$'\x2dq'` is `-q`, and a quoted word is no reserved
# word. Inside a compound command that reads a pipe (a loop, an `if`, a
# group or a subshell after `|`, and a command substitution in one, or in
# the piped command itself), a quiet grep is reported unless it cannot
# read the pipe: its operands are all files other than `-`, it is
# recursive (-r, -R and their long forms) with no operand, so searching
# `.`, or its standard input is redirected. (A substitution in an array
# assignment does not inherit an enclosing pipe here; its own pipelines
# are scanned.) An
# output process substitution, `>(...)`, is outside the subset (below):
# refused, exit 2, whatever it holds. A finding is reported, and exempted, from
# the first line of its pipeline, a compound command's first line
# included (except a keyword compound, while/until/if/for/case, that
# starts on a line after its pipe: its finding is reported, and exempted,
# at the grep's line); an exemption inside a substitution exempts only
# the pipelines inside it. Every file is scanned, whether or not it sets pipefail
# itself, because a sourced helper inherits pipefail from its caller.
#
# THE SUBSET. pipefail-lint flags the quiet-grep patterns that appear in
# this repository's scripts, and refuses anything else it cannot read; it
# is not a bash parser. Each construct the scanner reads as code (not
# inside double quotes, a ${...} or an arithmetic expansion, where it
# opens what it finds untagged) is tagged, and a
# tag outside the allowlist below (ALLOW, the constructs this
# repository's scripts use) is a lint error: exit 2, `pipefail-lint:
# FILE:LINE: cannot scan: CONSTRUCT is outside the subset the lint
# follows; rewrite it`. Words and the plain separators (newline, `!`
# before a pipeline) are read without a tag.
# The scripts are the repository's own, trusted input: the lint guards
# them against accidents, not against adversarial shell. Outside the
# allowlist, among others: select, coproc, the function keyword, |&, ;&
# and ;;&, <<- here-documents, >(...), the time keyword, and descriptor
# prefixes other than 2> and the input 3< and 3<< (which leave stdin on
# the pipe).
#
# What it does not follow, it reports as `unsupported (...)`, with the
# same exemption: a grep after a pipe run through a wrapper (timeout,
# nice, stdbuf, nohup, sudo, setsid, ionice, taskset, flock, chronic,
# unbuffer, exec, builtin, and `time` by path, /usr/bin/time; the time
# keyword is refused, above) or through `env` with options, a grep in
# a string run by eval or a shell (sh, bash, dash, ksh, zsh) after a
# pipe, and a command after a pipe named by an expansion and given -q,
# --quiet or --silent. It does not see through
# functions or aliases (a function that runs `grep -q`, piped into, is
# missed), nested backquotes, or the text of strings run by eval or a
# shell elsewhere. A wrapper is reported when one of its words is named
# grep, egrep or fgrep (by path too); env with options and a string run
# by a shell when a word contains grep; and an expanded command given any
# `--s` option (`--s` and lowercase letters): so some commands that run
# no grep are reported. Two false reports are kept, each to be exempted: a
# group whose standard input is redirected after its `}` (`{ grep -q p;
# } < f` after a pipe), and a wrapper whose operand is named grep
# (`timeout 5 cat grep`).
#
# Usage: scripts/pipefail-lint.sh FILE...
#        scripts/pipefail-lint.sh --repo DIR   every tracked *.sh of DIR
#
# Prints FILE:LINE: [KIND: ]TEXT for each finding, LINE the pipeline's
# first (but for the keyword-compound exception above). Exit 0: none; 1: findings; 2: no file given, `git ls-files`
# failing or listing nothing, a file that cannot be read, one the
# scanner cannot finish (an unterminated quote, substitution, group or
# here-document), or a construct outside the subset. Nothing is taken for a clean scan unless every file was
# listed, read and scanned to its end.
set -uo pipefail
if [ "${1-}" = "--repo" ]; then
  [ "$#" -eq 2 ] || { echo "usage: pipefail-lint.sh --repo DIR" >&2; exit 2; }
  # Not through CDPATH: DIR is the directory named (#84).
  # Not `cd -- -` either, which is $OLDPWD (#104): a relative DIR as ./DIR.
  case $2 in /*) dir=$2 ;; *) dir=./$2 ;; esac
  CDPATH='' cd -- "$dir" || { echo "pipefail-lint: cannot enter $2" >&2; exit 2; }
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
  KW[k] = 0; KPL[k] = 0; CASE[k] = 0; RED[k] = ""; SIN[k] = 0; CONT[k] = 0; QW[k] = 0; TK[k] = 0
  KST[k] = 0; PST[k] = 0 }
function inpiped(k) { return PIPED[k] || PF[k] || (KPL[k] && KW[k] >= KPL[k]) }
function push(t,   p) { p = d; d++; T[d] = t; if (code(t)) { reset(d); PF[d] = (t == "pst2") } }
# A frame reading its owner pipe starts at that pipeline (PST), so that a
# finding inside it is reported, and exempted, from the pipeline start (#104).
function pushcode(t, piped,   o) { o = owner(); push(t); PF[d] = piped
  if (piped) PST[d] = PST[o] ? PST[o] : (PS[o] ? PS[o] : (CL[o] ? CL[o] : FNR)) }
# The substitutions ($(...), `...`, <(...)) open around the current frame:
# a group or subshell does not delay a pending here-document, a
# substitution does (Codex round 53 on PR #206).
function nsub(   j, s) { s = 0; for (j = 1; j <= d; j++) if (T[j] == "cmd" || T[j] == "pst" || T[j] == "bt") s++; return s }
function closeframe(   k) { k = d; endword(); endcmd(k); d-- }
function pop() { if (code(T[d])) closeframe(); else d-- }
# A construct read (THE SUBSET): refused unless it is in ALLOW.
function use(tag) { if (!(tag in ALLOW)) outside(tag) }
function outside(what) { printf "pipefail-lint: %s:%d: cannot scan: %s is outside the subset the lint follows; rewrite it\n", fname, FNR, what > "/dev/stderr"; bad = 1 }
function finding(l, e, kind) { nf++; FL[nf] = l; FE[nf] = e; FK[nf] = kind; FD[nf] = owner() }
function isgrep(w) { return w ~ /(^|\/)(e|f)?grep$/ }
function base(w) { sub(/.*\//, "", w); return w }
# GNU grep 3 long option a word names, resolving an abbreviation that
# matches one spelling (`--q` is --quiet, `--reg` --regexp), or "". A
# prefix of two spellings of one option (`--colo`) gives "", which no
# quiet option is.
function longopt(x,   n, i, m, hit) {
  if (x in GL) return x
  n = 0; for (i = 1; i in GLS; i++) if (index(GLS[i], x) == 1) { n++; hit = GLS[i] }
  return n == 1 ? hit : ""
}
# Whether the words of grep from j on make it quiet (QUIET) and give it a
# file to read rather than standard input (FILEOP): an input operand,
# other than `-` (standard input; #104), the first operand being the
# pattern unless -e or -f gave one.
function greparg(k, j,    w, c, x, pat, endop, rec, nops, i, std) {
  QUIET = 0; pat = 0; endop = 0; rec = 0; nops = 0
  for (; j <= NW[k]; j++) {
    w = WD[k, j]
    if (endop || w == "-" || w !~ /^-/) { OPS[++nops] = w; continue }
    if (w == "--") { endop = 1; continue }
    if (w ~ /^--/) {
      x = w; sub(/=.*/, "", x); x = longopt(x)
      if (x == "--quiet" || x == "--silent") QUIET = 1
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
  std = 0
  for (i = pat ? 1 : 2; i <= nops; i++) if (OPS[i] == "-") std = 1
  FILEOP = !std && (rec || nops - (pat ? 0 : 1) > 0)
  return QUIET
}
function check(k, direct,    i, w, n, j, l, e, wrap, b) {
  l = direct ? PS[k] : (PST[k] ? PST[k] : CL[k]); e = FNR; n = NW[k]; i = 1
  while (i <= n && WD[k, i] ~ /^[A-Za-z_][A-Za-z_0-9]*(\[[^]]*\])?\+?=/) i++
  if (base(WD[k, i]) == "command") {
    i++
    while (i <= n && WD[k, i] ~ /^-/) { if (WD[k, i] == "--") { i++; break } if (WD[k, i] ~ /[vV]/) return; i++ }
  }
  if (base(WD[k, i]) == "env") {
    i++
    while (i <= n && WD[k, i] ~ /^[A-Za-z_][A-Za-z_0-9]*=/) i++
    # With options (`env -S "grep -q pat"` splits its string), any word
    # naming grep (#104).
    if (WD[k, i] ~ /^-/) { for (j = i; j <= n; j++) if (WD[k, j] ~ /grep/) { finding(l, e, "unsupported (grep under env with options)"); return } return }
  }
  w = WD[k, i]
  if (isgrep(w)) {
    if (greparg(k, i + 1) && (direct || (!SIN[k] && !FILEOP)))
      finding(l, e, direct ? "" : "a quiet grep in a compound command that reads a pipe")
    return
  }
  b = base(w)
  wrap = b ~ /^(timeout|nice|stdbuf|nohup|sudo|setsid|ionice|taskset|flock|chronic|unbuffer|time|exec|builtin)$/
  for (j = i + 1; j <= n; j++) {
    if (wrap && isgrep(WD[k, j])) { finding(l, e, "unsupported (grep run by " w ")"); return }
    if (b ~ /^(eval|sh|bash|dash|ksh|zsh)$/ && WD[k, j] ~ /grep/) { finding(l, e, "unsupported (grep in a string run by " w ")"); return }
    if (w ~ /\001/ && WD[k, j] ~ /^(-[A-Za-z]*q[A-Za-z]*|--quiet|--silent|--q[a-z]*|--s[a-z]*)$/) { finding(l, e, "unsupported (a command named by an expansion, with " WD[k, j] ")"); return }
  }
}
function endcmd(k) {
  if (NW[k] > 0 && (PIPED[k] || inpiped(k))) check(k, PIPED[k])
  NW[k] = 0; SIN[k] = 0; RED[k] = ""
}
# Close a compound command (fi, done, esac): at the outermost, the
# first line of the command is that of the compound (KST), so that a pipe after it
# starts its pipeline there (#104).
function closekw(k) {
  if (KPL[k] && KW[k] <= KPL[k]) KPL[k] = 0
  if (KW[k] > 0) KW[k]--
  CL[k] = (KW[k] == 0 && KST[k]) ? KST[k] : (CL[k] ? CL[k] : FNR)
  if (KW[k] == 0) KST[k] = 0
}
function endword(   k, w, r, q, st) {
  k = owner(); if (!INW[k]) return
  w = W[k]; W[k] = ""; INW[k] = 0; q = QW[k]; QW[k] = 0
  if (RED[k] != "") { RED[k] = ""; return }
  CONT[k] = 0
  # A case command (#104): the words of its header up to `in`, then patterns
  # up to `)`, then a body up to `;;`, `;&`, `;;&` or `esac`; the header
  # and the patterns are not commands.
  if (CASE[k] > 0) {
    st = CS[k, CASE[k]]
    if (st == "hdr") { if (w == "in" && !q) CS[k, CASE[k]] = "pat"; return }
    if (st == "pat") { if (w == "esac" && !q) { CASE[k]--; closekw(k) } return }
    if (w == "esac" && !q && NW[k] == 0) { CASE[k]--; closekw(k); return }
  }
  # A quoted or escaped word is no reserved word (`\047{\047` is a command; #104).
  if (NW[k] == 0 && !q) {
    if (TK[k] && w ~ /^-/) return                # time -p (#104)
    TK[k] = 0
    if (w ~ /^(coproc|function)$/) use("the " w " keyword")
    if (w ~ /^(if|while|until|for|select|case)$/) {
      use(w)
      KW[k]++; if (w == "case") { CASE[k]++; CS[k, CASE[k]] = "hdr" }
      if (PIPED[k] && !KPL[k]) KPL[k] = KW[k]
      if (!CL[k]) CL[k] = FNR
      if (KW[k] == 1) KST[k] = CL[k]
      if (PIPED[k] && !PS[k]) PS[k] = CL[k]
      PIPED[k] = 0; CL[k] = 0; return
    }
    if (w ~ /^(fi|done)$/ || (w == "esac" && CASE[k] == 0)) { closekw(k); return }
    if (w == "time") { use("time"); TK[k] = 1; CL[k] = 0; return }
    if (w ~ /^(then|do|else|elif|in|!)$/) { CL[k] = 0; return }
    if (w == "{") { use("{ ...; } (a group)"); if (!CL[k]) CL[k] = FNR; pushcode("brace", inpiped(k)); return }
    if (w == "}" && T[k] == "brace") { endcmd(k); d--; return }
  }
  TK[k] = 0
  if (NW[k] == 0 && !CL[k]) CL[k] = FNR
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
# An exemption, with the depth of the frame it is in: it exempts the
# findings of that frame and of the frames inside it, not of the
# pipelines around it (a comment inside a substitution; #104).
function comment(s,   k) { if (s ~ /^#[ \t]*pipefail-ok:[ \t]*[^ \t]/) { k = owner(); if (!(FNR in EX) || k < EX[FNR]) EX[FNR] = k } }
function addq() { addc(""); QW[owner()] = 1 }
function oddbs(line,   n) { n = 0; while (n < length(line) && substr(line, length(line) - n, 1) == "\\") n++; return n % 2 }
function hexv(c) { return index("0123456789abcdef", tolower(c)) - 1 }
# The here-document delimiter word at i of line, as Bash reads it: quote
# removal only, no expansion (`<<${END}` ends at the line ${END}; #104).
# Sets HDW, HDQW (whether it was quoted) and returns the index after it.
function hdword(line, i,   n, c, q) {
  n = length(line); HDW = ""; HDQW = 0; q = ""
  while (i <= n && index(" \t", substr(line, i, 1))) i++
  while (i <= n) {
    c = substr(line, i, 1)
    if (q != "") { if (c == q) q = ""; else if (q == "\"" && c == "\\" && i < n) { i++; HDW = HDW substr(line, i, 1) } else HDW = HDW c; i++; continue }
    if (c == "\047" || c == "\"") { q = c; HDQW = 1; i++; continue }
    if (c == "\\" && i < n) { HDQW = 1; HDW = HDW substr(line, i + 1, 1); i += 2; continue }
    if (index(" \t;|&<>()", c)) break
    HDW = HDW c; i++
  }
  return i
}
function scanline(line,    n, i, c, t, k, two, three, join, x, v, m, fd, toin) {
  if (inhd) {
    # In an unquoted body, a line ending in an odd number of backslashes
    # joins the next, and the joined line is compared with the delimiter
    # (#104; Codex round 54 on PR #206).
    if (HDT[hi]) sub(/^\t+/, "", line)
    if (!HDQ[hi] && oddbs(line)) { HL = HL substr(line, 1, length(line) - 1); return }
    line = HL line; HL = ""
    if (line == HD[hi]) { hi++; if (hi > nh) { inhd = 0; nh = 0 } }
    return
  }
  n = length(line); i = 1; join = 0
  while (i <= n) {
    c = substr(line, i, 1); t = T[d]; two = substr(line, i, 2); three = substr(line, i, 3)
    if (t == "sq") { if (c == "\047") d--; else addc(c); i++; continue }
    if (t == "ansi") {
      # The ANSI-C escapes \xHH (and the others the code below names)
      # decoded: $\047\\x2dq\047 is -q (#104).
      if (c == "\\") {
        if (i == n) { join = 1; i++; continue }
        x = substr(line, i + 1, 1); i += 2
        if (x == "x") { v = 0; m = 0; while (m < 2 && hexv(substr(line, i, 1)) >= 0) { v = v * 16 + hexv(substr(line, i, 1)); i++; m++ } addc(m ? sprintf("%c", v) : "\\x"); continue }
        if (x ~ /[0-7]/) { v = x + 0; m = 1; while (m < 3 && substr(line, i, 1) ~ /[0-7]/) { v = v * 8 + substr(line, i, 1); i++; m++ } addc(sprintf("%c", v)); continue }
        if (x == "n") addc("\n"); else if (x == "t") addc("\t"); else if (x == "e" || x == "E") addc("\033")
        else if (index("\\\047\"?", x)) addc(x); else addc("\\" x)
        continue
      }
      if (c == "\047") d--; else addc(c); i++; continue
    }
    if (t == "arith") {
      # Substitutions and quotes inside arithmetic (#104).
      if (three == "$((") { push("arith"); AP[d] = 2; i += 3; continue }
      if (two == "$(") { pushcode("cmd", inpiped(owner())); i += 2; continue }
      if (two == "${") { push("param"); i += 2; continue }
      if (c == "`") { pushcode("bt", inpiped(owner())); i++; continue }
      if (c == "\047") { push("sq"); i++; continue }
      if (c == "\"") { push("dq"); i++; continue }
      if (c == "(") AP[d]++; else if (c == ")" && --AP[d] == 0) d--; i++; continue
    }
    if (t == "dq" || t == "param") {
      # In double quotes a backslash escapes only $ ` " \\ and newline:
      # "\\-q" is the word \\-q (#104).
      if (c == "\\") { if (i == n) { join = 1; i++; continue }
        if (t == "dq" && !index("$`\"\\", substr(line, i + 1, 1))) addc("\\")
        addc(substr(line, i + 1, 1)); i += 2; continue }
      if (t == "dq" && c == "\"") { d--; i++; continue }
      if (t == "param" && c == "}") { d--; i++; continue }
      if (t == "param" && c == "\047") { push("sq"); i++; continue }
      if (t == "param" && c == "\"") { push("dq"); i++; continue }
      if (three == "$((") { addc("\001"); push("arith"); AP[d] = 2; i += 3; continue }
      if (two == "$(") { addc("\001"); pushcode("cmd", inpiped(owner())); i += 2; continue }
      if (two == "${") { addc("\001"); push("param"); i += 2; continue }
      if (c == "`") { addc("\001"); pushcode("bt", inpiped(owner())); i++; continue }
      if (c == "$" && substr(line, i + 1, 1) ~ /[A-Za-z_0-9@*#?$!-]/) { addc("\001"); i++; continue }
      addc(c); i++; continue
    }
    # A code frame.
    k = d
    if (c == "\\") { if (i == n) { use("a continued line"); join = 1; i++; continue } use("a backslash escape"); addq(); addc(substr(line, i + 1, 1)); i += 2; continue }
    if (c == "\047") { use("a \047...\047 string"); addq(); push("sq"); i++; continue }
    if (c == "\"") { use("a \"...\" string"); addq(); push("dq"); i++; continue }
    if (c == "$") {
      if (three == "$((") { use("$((...))"); addc("\001"); push("arith"); AP[d] = 2; i += 3; continue }
      if (two == "$(") { use("$(...)"); addc("\001"); pushcode("cmd", inpiped(owner())); i += 2; continue }
      if (two == "${") { use("${...}"); addc("\001"); push("param"); i += 2; continue }
      if (two == "$\047") { use("a $\047...\047 string"); addq(); push("ansi"); i += 2; continue }
      if (two == "$\"") use("a $\"...\" string")
      # A parameter expansion is marked, not a literal $ (#104).
      if (substr(line, i + 1, 1) ~ /[A-Za-z_0-9@*#?$!-]/) { use("$NAME"); addc("\001"); i++; continue }
      addc(c); i++; continue
    }
    if (c == "`") { if (t == "bt") pop(); else { use("`...`"); addc("\001"); pushcode("bt", inpiped(owner())) } i++; continue }
    if (c == "#" && !INW[k]) { use("a comment"); comment(substr(line, i)); i = n + 1; continue }
    if (c == " " || c == "\t") { endword(); i++; continue }
    # A | or ( in a case pattern; the word before it is ended first, so an
    # esac it closes leaves the | to the pipeline (Codex round 55 on PR #206).
    if (CASE[k] > 0 && CS[k, CASE[k]] == "pat" && (c == "|" || c == "(")) { endword(); if (CASE[k] > 0 && CS[k, CASE[k]] == "pat") { i++; continue } }
    if (c == "|") {
      if (two == "||") { use("||"); sep("||"); i += 2; continue }
      use(two == "|&" ? "|&" : "a pipe |"); pipe(); i += (two == "|&") ? 2 : 1; continue
    }
    if (c == "&") {
      if (two == "&&") { use("&&"); sep("&&"); i += 2; continue }
      if (two == "&>") { use(substr(line, i, 3) == "&>>" ? "an &>> redirection" : "an &> redirection"); endword(); RED[k] = "skip"; i += 2; if (substr(line, i, 1) == ">") i++; continue }
      use("& (a background command)"); sep("&"); i++; continue
    }
    if (c == ";") {
      if (CASE[k] > 0 && (two == ";;" || two == ";&")) { use(substr(line, i, 3) == ";;&" ? ";;&" : two); sep(";;"); CS[k, CASE[k]] = "pat"; i += 2; if (substr(line, i, 1) == "&") i++; continue }
      use(";"); sep(";"); i++; while (i <= n && index(";&", substr(line, i, 1))) { use(";; or ;& outside a case"); i++ } continue }
    if (c == "(") {
      if (!INW[k] && NW[k] == 0 && two == "((") { use("a ((...)) command"); push("arith"); AP[d] = 2; i += 2; continue }
      if (INW[k]) { use(two == "()" ? "NAME() (a function)" : "an array assignment"); pushcode("par", 0); i++; continue }     # an array or the () of a function
      use("( ... ) (a subshell)"); endword(); if (!CL[k]) CL[k] = FNR
      pushcode("par", inpiped(k)); i++; continue
    }
    if (c == ")") {
      endword(); k = owner()                                 # so that a closing esac is seen
      if (CASE[k] > 0 && CS[k, CASE[k]] == "pat") { sep(")"); CS[k, CASE[k]] = "body"; i++; continue }   # a case pattern
      if (t == "cmd" || t == "par" || t == "pst") { pop(); i++; continue }
      sep(")"); i++; continue
    }
    if (c == "<" || c == ">") {
      if (two == "<(" || two == ">(") { use(two "...)"); addc("\001"); pushcode("pst", c == ">"); i += 2; continue }
      # A descriptor prefix (2>, 3<, {fd}<) is no word of the command, and
      # input to another descriptor than 0 leaves stdin on the pipe (#104).
      # The operand of a redirection (the 1 of 2>&1>f) is none (Codex
      # round 49 on PR #206).
      fd = ""
      if (INW[k] && !QW[k] && RED[k] == "" && (W[k] ~ /^[0-9]+$/ || W[k] ~ /^\{[A-Za-z_][A-Za-z_0-9]*\}$/)) { fd = W[k]; W[k] = ""; INW[k] = 0 }
      endword()
      toin = (fd == "" || fd == "0")
      if (fd != "") use("a " fd c " redirection")
      if (three == "<<<") { use("<<< (a here-string)"); RED[k] = "skip"; if (toin) SIN[k] = 1; i += 3; continue }
      if (two == "<<") {
        use(three == "<<-" ? "a <<- here-document" : "a here-document")
        # One opened in a substitution while an outer one is pending is
        # read out of order: refused (Codex round 52 on PR #206).
        if (nh > 0 && nsub() != HDD[1]) outside("a here-document in a substitution while an outer one is pending")
        i = hdword(line, i + (three == "<<-" ? 3 : 2))
        nh++; HD[nh] = HDW; HDT[nh] = (three == "<<-"); HDQ[nh] = HDQW; HDD[nh] = nsub()
        if (toin) SIN[k] = 1
        continue
      }
      if (c == "<" && toin) SIN[k] = 1
      x = substr(line, i, 3); use(x ~ /^>>/ ? "a >> redirection" : x ~ /^>&/ ? "a >& redirection" : x ~ /^<&/ ? "a <& redirection" : x ~ /^<>/ ? "a <> redirection" : x ~ /^>\|/ ? "a >| redirection" : "a " c " redirection")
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
  # Pending here-documents are read after a newline in the substitution
  # that opened them (a group or subshell opened since included), not one
  # inside a substitution opened since (#104).
  if (nh > 0 && nsub() <= HDD[1]) { inhd = 1; hi = 1; HL = "" }
}
function beginfile() {
  fname = FILENAME; sub(/^\.\//, "", fname)
  d = 0; T[0] = "top"; reset(0); nf = 0; nh = 0; inhd = 0
  split("", EX); split("", src)
}
function endfile(   i, l, ex) {
  if (fname == "") return
  # No synthetic last line closes a here-document (#104: `cat <<\047\047`).
  if (!inhd) scanline(""); if (d == 0 && !inhd) { endword(); sep("\n") }
  if (d > 0 || inhd) { printf "pipefail-lint: %s: cannot scan: an unterminated %s at the end of the file\n", fname, inhd ? "here-document" : "quote or substitution" > "/dev/stderr"; bad = 1 }
  for (i = 1; i <= nf; i++) {
    ex = 0
    for (l = FL[i]; l <= FE[i]; l++) if ((l in EX) && EX[l] <= FD[i]) ex = 1
    if (!ex) { printf "%s:%d: %s%s\n", fname, FL[i], (FK[i] != "" ? FK[i] ": " : ""), src[FL[i]]; found = 1 }
  }
  fname = ""
}
BEGIN {
  # THE SUBSET: the constructs the scripts of this repository use.
  nal = split("$((...))\n$(...)\n$NAME\n${...}\n& (a background command)\n&&\n( ... ) (a subshell)\n;\n;;\n<(...)\n<<< (a here-string)\nNAME() (a function)\na \"...\" string\na $\047...\047 string\na \047...\047 string\na ((...)) command\na 2> redirection\na 3< redirection\na < redirection\na > redirection\na >& redirection\na >> redirection\na backslash escape\na comment\na continued line\na here-document\na pipe |\nan array assignment\ncase\nfor\nif\nwhile\n{ ...; } (a group)\n||", ALW, "\n"); for (oi = 1; oi <= nal; oi++) if (ALW[oi] != "") ALLOW[ALW[oi]] = 1
  # GNU grep 3 long options, for abbreviations (#104).
  ng = split("after-context basic-regexp before-context binary binary-files byte-offset color colour context count dereference-recursive devices directories exclude exclude-dir exclude-from extended-regexp file files-with-matches files-without-match fixed-strings group-separator help ignore-case include initial-tab invert-match label line-buffered line-number line-regexp max-count no-filename no-group-separator no-ignore-case no-messages null null-data only-matching perl-regexp quiet recursive regexp silent text version with-filename word-regexp", GLN, " ")
  for (i = 1; i <= ng; i++) { GLS[i] = "--" GLN[i]; GL["--" GLN[i]] = 1 }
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
