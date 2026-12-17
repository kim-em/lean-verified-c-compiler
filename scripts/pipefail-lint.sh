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
# `grep`, `egrep` or `fgrep`, after assignments, `command` or `env`
# (also by path, `/usr/bin/env`; its options, a short-option group read
# up to the first of -u, -C and -a, whose value is the rest of the word or
# the next word, and the long forms in any abbreviation, `--un NAME`; then
# its NAME=VALUE assignments, NAME any text without `=`; a command after
# `env -S`, which splits and unquotes its string, is unsupported), given `-q` in any
# short-option group (anywhere among its words, as GNU grep reads options
# after operands too; not as the value of `-e` and the like), or
# `--quiet`/`--silent` or any abbreviation GNU grep resolves to either
# (`--q`; and `--reg` is --regexp, taking the next word). Words are read
# as Bash reads them: a descriptor prefix (`2>`) is no word, `"\-q"` keeps
# its backslash, `$'\x2dq'` is `-q`, and a quoted word is no reserved
# word. Inside a compound command that reads a pipe (a loop, an `if`, a
# group or a subshell after `|`, and a command substitution in one, or in
# the piped command itself), a quiet grep is reported unless it reads a
# file operand other than `-` or its own redirected standard input. An
# output process substitution, `>(...)`, is outside the subset (see THE
# GRAMMAR): the scan fails on one, which cannot be exempted. A finding is reported, and exempted, from
# the first line of its pipeline, a compound command's first line
# included; an exemption inside a substitution exempts only the pipelines
# inside it. Every file is scanned, whether or not it sets pipefail
# itself, because a sourced helper inherits pipefail from its caller.
#
# THE SUBSET. The lint accepts only scripts written in a small, listed
# subset of Bash. Anything outside it is a lint error (exit 2, `cannot
# scan: ... is outside the subset the lint follows; rewrite it`), not
# something the lint tries to parse: rewrite the script into the subset.
# The only lint bug is a false acceptance: a script that the lint scans
# without a refusal (exit 0 or 1) although it is outside the subset, or a
# script in the subset whose pipe into a quiet grep is not reported. A
# pipe into a function that calls grep -q is excluded: the lint does not
# follow calls, so it is not reported and is no lint bug (see the
# limitations below). So is a command named by an expansion that runs a
# builtin which changes how later code is read or evaluated (set,
# declare, typeset, local, readonly, export, shopt, enable, source or .,
# eval, trap: `cmd=set; "$cmd" "$opt"`), whose effect the lint does not
# follow either (the coordinator on PR #206). The lint guards the
# repository's scripts against accidents, not against adversarial or
# obfuscated shell.
#
# THE GRAMMAR (the coordinator on PR #206: refuse unless recognised).
# The scanner tags each construct it meets (`use`) and accepts only these,
# the ones the repository's scripts use (PIPEFAIL_LINT_SURVEY=1 lists the
# tags a scan meets):
# - simple commands and assignments, array assignments; pipelines with |;
#   lists with ;, & (a background command), && and ||, and newlines;
#   ! (negation);
# - if, while, for NAME in ... / for NAME; (NAME a name, no reserved
#   word), case WORD in with patterns of plain or quoted words ending in
#   ;; or, for the last, at esac (no ( before a pattern, no reserved word
#   as one but the esac that ends the case); { ...; } (a group); ( ... ) (a subshell), not in a
#   pipeline; NAME() { ...; } (a function); ((...)) as a command, not in
#   a pipeline; [[ ... ]] on one line, its operands joined by && or ||,
#   with no (, ), |, < or > inside (put a regex in a variable);
# - \047...\047, "...", $\047...\047 without \c; backslash escapes and continued
#   lines; comments; $NAME, ${...}, $(...), $((...)), <(...);
# - here-documents written <<\047WORD\047 (WORD a name), here-strings (<<<);
#   redirections >, >>, 2>, 2>>, >&2, 2>&1 and < from a file; a grep
#   operand or a redirection naming something under /dev or /proc is
#   outside but /dev/null, /dev/stdout and /dev/stderr.
# Not among them, so outside: until, |&, ;& and ;;&, for ((...)), time,
# >(...), `...`, &>, 1> and 1>&2, NAME () and NAME ( ), a function body
# other than { ...; }, a command or process substitution in a redirection
# after the fi, done, esac, } or ) of a compound that reads a pipe, the
# function keyword, and
# anything else the scanner does not tag.
#
# THE WORD SHAPES (the coordinator on PR #206). In a command that reads
# a pipe, the command word, and every word of grep, env or command, is a
# literal word, a \047...\047 string, or a "..." string whose only expansions
# are $NAME or ${NAME}; anything else (an unquoted expansion, a glob, a
# $\047...\047 string, $(...), ${x:-y}, "$@", a word starting with ~) is
# outside. Before the command
# env runs, its words are literal (an assignment by a literal =).
#
# Outside the subset, among others: unquoted, double-quoted and <<-
# here-documents; any other descriptor (3<, {fd}<), copy or close (<&,
# 0>&3, >&-), <>, >| and &>>; /dev/stdin, /dev/fd/N and /proc/.../fd/N; eval,
# select, coproc, alias, shopt and the function keyword; keyword mode
# (set -k, however spelt, and a set option with an expansion); $"..." (in
# arithmetic too); a process substitution in a parameter expansion; in a
# frame that reads a pipe (or in a redirection of a compound that does),
# a name or expansion in arithmetic, an array subscript, an indexed
# assignment, an arithmetic test in [[ ]], and let, declare, typeset,
# local and readonly (each evaluates names as arithmetic, recursively); a
# nameref or integer variable (declare -n, -i, or a declare option with
# an expansion); in a frame that reads a pipe, -v tests, a test with an
# operator that is not literal, a compound test or an operand that may
# split or glob, a subscript or an expansion in an operand of read,
# mapfile, readarray, unset, getopts, wait, export or readonly, printf -v
# with a subscript or an expansion, printf with an expanded first word, a
# mapfile or readarray callback (-C), and a parameter expansion other than
# ${NAME}, ${#NAME} or ${NAME OP WORD} with OP one of :- - := = :+ + :?
# ? # % / ^ , (a substring offset is arithmetic, ${x@P} a prompt expansion,
# ${!x} an indirection); $[...] (in arithmetic too); in a frame that
# reads a pipe, a quote in arithmetic; an apostrophe in a double-quoted
# parameter expansion but in the WORD of ${NAME:-WORD} and the like (in
# a trimming pattern Bash honours it); a redirection with no target, or
# a >& whose target word goes on (>&2<(...)); an env assignment with an
# expansion or an unquoted tilde; in a frame that reads a pipe, trap, a
# mapfile option with a glob and printf -vNAME with a subscript or an
# expansion; a fi, done or esac that closes no compound it can close; a glob in an option of set or declare
# (set -[k]); a group, subshell or substitution that closes inside a
# compound command or after an operator; a command named by an expansion with a declare option that
# may make a nameref or integer variable ("$setter" -i); a
# file that ends inside a
# pipeline, list, compound command or function definition; a tilde as a
# redirection target; ${ command; } and ${| command; } (Bash 5.3); for NAME
# do; a case header of
# more than one word; extended (extglob) patterns; among the words of
# grep, env or command, an expansion that may give no word or several
# ("$@", "${a[@]}", "${!ref}", an unquoted one), and an option of command with an
# expansion; a word after env or command that starts with an expansion
# or has a glob; a glob in an option of grep or in a redirection target;
# brace expansion (a{b,c}, {1..3}); a backslash inside `...`, in quotes
# too (write $(...)); a function defined in a frame that reads a pipe
# (f() or f ()); a piped command named by a glob; a (( command that does
# not end in )) (`((a) | b)`: write `( (a) | b )`).
# And, as before, it
# fails on
# - a piped group, subshell, process substitution or compound command
#   opened inside a frame that already reads a pipe (`a | { b | { ...; };
#   }`, `a | while ...; do b | if ...; fi; done`);
# - a pipeline of its own inside a substitution, group or subshell whose
#   command or frame reads a pipe (`printf x | v=$(a | b)`, `a | { b |
#   c; }`), and an input process substitution there;
# - an array assignment, `a=(...)`, in a command that reads a pipe;
# - a here-document opened inside a substitution, or still pending while
#   a substitution is open across lines;
# - a line continued inside a case pattern, and an operator split by a
#   continued line (`<\` then `<EOF`, `;\` then `;`).
#
# What it does not follow, it reports as `unsupported (...)`, with the
# same exemption: a grep after a pipe run through a wrapper (timeout,
# nice, stdbuf, nohup, sudo, setsid, ionice, taskset, flock, chronic,
# unbuffer, time, exec, builtin), any command in a string split by
# `env -S` (whatever it runs; other `env` options, assignments and nested
# `env` are read through), a grep in a string run by a shell (sh, bash, dash, ksh, zsh) after a
# pipe, and a command after a pipe named by an expansion and given -q,
# --quiet or --silent. It does not see through
# functions or aliases (a function that runs `grep -q`, piped into, is
# missed), nested backquotes, or the text of strings run by a
# shell elsewhere. Two false reports are kept, each to be exempted: a
# group whose standard input is redirected after its `}` (`{ grep -q p;
# } < f` after a pipe), and a wrapper whose operand is named grep
# (`timeout 5 cat grep`).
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
# Bytes, not characters: an ANSI-C escape gives a byte (Codex round 7 on
# PR #206: <<$\047\\xc3\\xa9\047 ends at a line of those two bytes).
LC_ALL=C awk '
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
# QM: the word has text outside the one "..." string it has, which QC
# marks closed (Codex round 44 on PR #206: prefix"$x" is no "..." string).
function addc(c,   k) { k = owner(); if (QC[k] && code(T[d])) QM[k] = 1; W[k] = W[k] c; INW[k] = 1 }
function reset(k) { W[k] = ""; INW[k] = 0; FNB[k] = 0; UG[k] = 0; UT[k] = 0; QM[k] = 0; QC[k] = 0; UB[k] = 0; WAQ[k] = 0; KAR[k] = 0; SUBX[k] = 0; NW[k] = 0; CL[k] = 0; PIPED[k] = 0; PS[k] = 0; PF[k] = 0
  KW[k] = 0; KPL[k] = 0; KSD[k] = 0; OSUB[k] = 0; CASE[k] = 0; RED[k] = ""; RSIN[k] = 0; SIN[k] = 0; DFD[k] = ""; FV[k] = 0; LV[k] = 0; DB[k] = 0; GD[k] = 0; CONT[k] = 0; QW[k] = 0; TK[k] = 0
  KST[k] = 0; PST[k] = 0; PLN[k] = ++NPL; PL0[k] = PLN[k]; PPL[k] = 0; PPLN[k] = 0; KPS[k] = 0 }
# Whether a frame at or around k already reads a pipe: a group or
# subshell after one (PF), an output substitution (OSUB) or a piped
# compound command (KPL). A piped group or compound opened inside one is
# outside the subset the lint follows (the ruling of the coordinator on PR
# #206): the scan fails.
function insubpiped(k,   x) { for (x = k; x > 0; x--) if (T[x] ~ /^(cmd|bt|pst|pst2)$/ && (PF[x] || inpipedframe(x))) return 1; return 0 }
function inpipedframe(k,   x) { for (x = k; x >= 0; x--) if (code(T[x]) && (PF[x] || OSUB[x] || (KPL[x] && KW[x] >= KPL[x]))) return 1; return 0 }
# The grammar the lint accepts, by construct (ALLOW, set in BEGIN): a
# construct the scanner meets that is not listed is outside the subset
# (refuse unless recognised; the coordinator on PR #206). With
# PIPEFAIL_LINT_SURVEY set, the constructs met are also counted (USED) and
# listed, to show what the scripts use; the refusals stand (Codex round 35
# on PR #206).
function use(c) { USED[c]++; if (!(c in ALLOW)) outside(c) }
function outside(what) { printf "pipefail-lint: %s:%d: cannot scan: %s is outside the subset the lint follows; rewrite it (see the subset in the header)\n", fname, FNR, what > "/dev/stderr"; bad = 1 }
function nested(what) { outside(what " inside a frame that reads a pipe") }
function inpiped(k) { return PIPED[k] || PF[k] || (KPL[k] && KW[k] >= KPL[k]) }
# The first line of the pipeline a command of frame k reads: that of the frame
# (PST), else that of a piped compound it is in (KPS), else its own line.
function pstart(k) { return (KPL[k] && KW[k] >= KPL[k] && KPS[k]) ? KPS[k] : (PST[k] ? PST[k] : 0) }
function push(t,   p) { p = d; d++; T[d] = t; PM[d] = 0; ARC[d] = 0; SH[d] = 0; if (code(t)) { reset(d); PF[d] = (t == "pst2") } }
# A frame reading its owner pipe starts at that pipeline (PST), so that a
# finding inside it is reported, and exempted, from the pipeline start (#104).
function pushcode(t, piped,   o) { o = owner(); if (piped && (PIPED[o] || t == "pst") && inpipedframe(o)) nested("a piped group, subshell or process substitution"); push(t); PF[d] = piped
  if (piped) PST[d] = (PIPED[o] && PS[o]) ? PS[o] : pstart(o) ? pstart(o) : (PS[o] ? PS[o] : (pstart(o) ? pstart(o) : (CL[o] ? CL[o] : FNR))) }
# A frame that closes inside a compound or after an operator is unfinished
# (x=$(if true; then :); Codex round 43 on PR #206).
function unfinished(k) { if (KW[k] > 0 || FNB[k] || CONT[k]) outside("an unfinished compound command, function definition, pipeline or list in a group, subshell or substitution") }
function closeframe(   k) { k = d; endword(); unfinished(k); endcmd(k); d--; GD[owner()] = 1; GDP[owner()] = inpiped(owner()) || inpipedframe(owner()) }
function pop() { if (code(T[d])) closeframe(); else d-- }
# A finding, with the pipeline each frame around it was in (FPS, and FPC
# that of a piped compound it is in, which the separators inside the
# compound do not change), so an exemption in an outer frame exempts it
# only when it follows the pipeline of that frame the finding is inside
# (#104).
function finding(l, e, kind, direct,   x, o) { nf++; FL[nf] = l; FE[nf] = e; FK[nf] = kind; FD[nf] = owner(); FP[nf] = PLN[owner()]
  # The innermost frame whose own pipe the command reads (an output
  # substitution, or a piped compound in it; Codex rounds 7 and 9 on PR
  # #206): no exemption of a frame outside it covers the finding.
  o = -1; for (x = 0; x <= FD[nf]; x++) if (code(T[x]) && (OSUB[x] || (KPL[x] && KW[x] >= KPL[x]))) o = x
  # (A grep piped in its own frame reads that pipe, not an outer one:
  # v=$(seq | grep -q 1) | cat # pipefail-ok ... exempts only the outer
  # pipeline; Codex round 36 on PR #206.)
  if (direct) o = FD[nf]
  for (x = 0; x <= FD[nf]; x++) { FPS[nf, x] = x < o ? -3 : PLN[x]; FPC[nf, x] = x < o ? -3 : ((!direct && KPL[x] && KW[x] >= KPL[x]) ? KPN[x] : -2) } }
# Whether w names something under /dev or /proc (by a dev or proc
# component) but /dev/null, /dev/stdout and /dev/stderr: outside the subset
# as a grep operand or a redirection target (/dev/stdin, /dev/fd/0, ...).
function devname(w) { gsub(/[\001\003\005\006\007]/, "", w); return w ~ /(^|\/)(dev|proc)(\/|$)/ && w !~ /^\/dev\/(null|stdout|stderr)$/ }
function isstdin(w) { return w ~ /^\/(dev\/stdin|dev\/fd\/0+|proc\/self\/fd\/0+)$/ }
# Whether a word with an expansion (\001) may expand to `-` or a name of
# stdin: its literal pieces in order, anything between them.
function maystdin(w,   n, p, i, r, m, t) {
  if (w !~ /\001/) return 0
  # A substitution may give anything (Codex round 30 on PR #206).
  if (w ~ /[\006\007]/) return 1
  # An unquoted expansion (\005) may split into several words, and so may
  # "$@" and "${a[@]}": any of them may be - (Codex round 21 on PR #206).
  if (w ~ /\005/ || w ~ /\001@/ || w ~ /\001\003[^\002]*@/) return 1
  # Braced expansions whole, innermost first; then a name after $.
  do m = gsub(/\001\003[^\003\002]*\002/, "\004", w); while (m)
  if (w ~ /[\003\002]/) return 1
  gsub(/\001([A-Za-z_][A-Za-z0-9_]*|[0-9@*#?$!-])/, "\001", w); gsub(/\004/, "\001", w)
  n = split(w, p, "\001"); r = ""
  for (i = 1; i <= n; i++) { gsub(/[][\\.^$*+?(){}|\/]/, "\\\\&", p[i]); r = r (i > 1 ? ".*" : "") p[i] }
  r = "^" r "$"
  # Any spelling of a path to stdin (/dev/./stdin, /proc/PID/fd/0; Codex
  # round 29 on PR #206): what follows the last expansion, without
  # trailing / and /. components, decides.
  t = p[n]; while (sub(/\/\.?$/, "", t)) ;
  return "-" ~ r || t == "" || substr("stdin", 6 - length(t)) == t || t ~ /\/stdin$/ || t ~ /(^|\/)0+$/
}
function isgrep(w) { return w ~ /(^|\/)(e|f)?grep$/ }
function base(w) { sub(/.*\//, "", w); return w }
# GNU grep 3 long option a word names, resolving an unambiguous
# abbreviation as grep does (`--q` is --quiet, `--reg` --regexp), or "".
function longopt(x,   n, i, m, hit) {
  if (x in GL) return x
  n = 0; for (i = 1; i in GLS; i++) if (index(GLS[i], x) == 1) { n++; hit = GLS[i] }
  return n == 1 ? hit : ""
}
# Whether the words of grep from j on make it quiet (QUIET) and give it a
# file to read rather than standard input (FILEOP): an input operand,
# other than `-` (standard input; #104), the first operand being the
# pattern unless -e or -f gave one.
function greparg(k, j,    w, c, x, pat, endop, rec, nops, i, std, n2) {
  QUIET = 0; pat = 0; endop = 0; rec = 0; nops = 0; GX = 0; FOP = 0
  # A glob anywhere among the words, an option value too (-e -?*), may give
  # several words or an option (Codex round 29 on PR #206).
  for (x = j; x <= NW[k]; x++) if (WG[k, x]) GX = 1
  for (; j <= NW[k]; j++) {
    w = WD[k, j]
    # A word shaped as an assignment (OPA) is an operand, or none in
    # keyword mode, which an expanded command may turn on ("$mode" -k):
    # both readings are checked (Codex rounds 40 and 43 on PR #206).
    if (endop || w == "-" || w !~ /^-/) { if (devname(w)) outside("a grep operand " w); if (!FOP) FOP = j; OPS[++nops] = w; OPE[nops] = endop; OPG[nops] = WG[k, j]; OPA[nops] = (w ~ /^[A-Za-z_][A-Za-z_0-9]*\+?=/); continue }
    if (w == "--") { endop = 1; continue }
    # An option word with an expansion may be any option ("-$opt" is -q
    # if opt=q; Codex round 26 on PR #206).
    if (w ~ /[\001\005]/ || WG[k, j]) GX = 1
    if (w ~ /^--/) {
      x = w; sub(/=.*/, "", x); x = longopt(x)
      if (x == "--quiet" || x == "--silent") QUIET = 1
      if (x == "--regexp" || x == "--file") pat = 1
      if (x == "--recursive" || x == "--dereference-recursive") rec = 1
      # The last directory mode decides (--directories=read after -r reads
      # no tree; Codex round 24 on PR #206).
      if (x == "--directories") rec = ((w ~ /=/ ? substr(w, index(w, "=") + 1) : WD[k, j + 1]) == "recurse")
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
      if (c == "d") rec = ((x < length(w) ? substr(w, x + 1) : WD[k, j + 1]) == "recurse")
      if (index("efmABCdD", c)) { if (c == "e" || c == "f") pat = 1; if (x == length(w)) j++; break }
    }
  }
  std = 0
  # /dev/stdin and its spellings name the pipe too (Codex round 19 on PR #206).
  # An operand with an expansion may be either, if its text allows it
  # ("$input" may be -, "$l.txt" may not; Codex round 20 on PR #206).
  # (And a pattern, ?, * or [, may match a file named -: Codex round 24.)
  for (i = pat ? 1 : 2; i <= nops; i++) if (OPS[i] == "-" || isstdin(OPS[i]) || maystdin(OPS[i]) || OPS[i] ~ /[*?[]/) std = 1
  # Under POSIXLY_CORRECT, which the environment may set, every word after
  # the first operand is an operand (grep -q x -e - reads -; Codex round
  # 41 on PR #206).
  # The keyword-mode reading: without the assignment-shaped operands.
  n2 = 0; for (i = 1; i <= nops; i++) if (!OPA[i]) { n2++; if (n2 > (pat ? 0 : 1) && (OPS[i] == "-" || isstdin(OPS[i]) || maystdin(OPS[i]) || OPS[i] ~ /[*?[]/)) std = 1 }
  if (!rec && n2 - (pat ? 0 : 1) <= 0) std = 1
  if (FOP) for (x = FOP + 1; x <= NW[k]; x++) { if (devname(WD[k, x])) outside("a grep operand " WD[k, x]); if (WD[k, x] == "-" || isstdin(WD[k, x]) || maystdin(WD[k, x])) std = 1 }
  # Before --, a word that starts with an expansion may be an option, GNU
  # grep taking options after operands too ("$prefix"-F; Codex round 22).
  # (So may a glob, a file named -q matching ?q: Codex round 27.)
  for (i = 1; i <= nops; i++) if (!OPE[i] && OPG[i]) GX = 1
  GEXP = GX; if (GX) std = 1; for (i = 1; i <= nops; i++) if (!OPE[i] && OPS[i] ~ /^[\001\005]/) { std = 1; GEXP = 1 }
  FILEOP = !std && (rec || nops - (pat ? 0 : 1) > 0)
  return QUIET
}
# Does the env option w take the next word as its value: a short group
# ending in -u, -C or -a, or a long option without = that GNU env resolves
# to --unset, --chdir or --argv0 (any unambiguous abbreviation, --un).
function envopt(w,    nm, c, ch) {
  # How an option word of GNU env reads: 0 flags only, 1 its value is the
  # next word, 2 its value is attached, 3 a string split by -S. Short
  # options are read up to the first that takes a value (-ufoou unsets
  # foou; an S inside that value is no -S).
  if (w ~ /^--/) {
    if (w ~ /^--s[a-z-]*(=|$)/) return 3
    if (w !~ /^--[a-z0-9-]+$/) return 0
    nm = substr(w, 3)
    return (index("unset", nm) == 1 || index("chdir", nm) == 1 || index("argv0", nm) == 1) ? 1 : 0
  }
  for (c = 2; c <= length(w); c++) {
    ch = substr(w, c, 1)
    if (ch == "S") return 3
    if (ch ~ /[uCa]/) return c < length(w) ? 2 : 1
  }
  return 0
}
# Whether word w may expand to no word or several: an unquoted expansion
# (\005), or one of @ ("$@", "${a[@]}").
function multi(w) { return w ~ /\005|\001\003?[@*]|\[[@*]\]|\001\003!/ }
# THE WORD SHAPES (the coordinator on PR #206): a word of grep, env or
# command in a command that reads a pipe, and its command word, is a
# literal word, a \047...\047 string, or a "..." string whose only
# expansions are $NAME or ${NAME}.
function shapeok(k, j,   w) {
  if (WG[k, j] || WA[k, j]) return 0
  w = WD[k, j]
  if (WM[k, j] && w ~ /\001/) return 0
  if (w ~ /\005/) return 0
  # Nor a tilde expansion (HOME=-q; grep ~: Codex round 32 on PR #206),
  # a leading tilde quoted or not.
  if (w ~ /^~/) return 0
  gsub(/\001\003[A-Za-z_][A-Za-z_0-9]*\002/, "", w); gsub(/\001[A-Za-z_][A-Za-z_0-9]*/, "", w)
  return w !~ /[\001\002\003\006\007]/
}
function check(k, direct,    i, w, n, j, l, e, wrap, b, r, ve, qt) {
  l = direct ? PS[k] : (pstart(k) ? pstart(k) : CL[k]); e = FNR; n = NW[k]; i = 1
  while (i <= n && WD[k, i] ~ /^[A-Za-z_][A-Za-z_0-9]*(\[[^]]*\])?\+?=/) i++
  if (i <= n && !shapeok(k, i)) { outside("a piped command word that is not a literal word, a \047...\047 string or a \"...\" string with only $NAME or ${NAME} in it"); return }
  b = base(WD[k, i])
  if (isgrep(WD[k, i]) || b == "env" || b == "command")
    for (j = i + 1; j <= n; j++) if (!shapeok(k, j)) { outside("a word of " b " in a pipe that is not a literal word, a \047...\047 string or a \"...\" string with only $NAME or ${NAME} in it"); return }
  # In the words of grep, env or command (after any of the others), an
  # expansion that may give no word or several moves every boundary the
  # scan reads (an option value, an env assignment, the command): outside
  # the subset (Codex round 27 on PR #206: grep -e "$@", env -u "$@").
  b = base(WD[k, i])
  if (isgrep(WD[k, i]) || b == "env" || b == "command")
    for (j = i; j <= n; j++) if (multi(WD[k, j])) { outside("an expansion that may give no word or several among the words of " b); return }
  # (Repeated: command command -p grep; Codex round 25 on PR #206.)
  while (base(WD[k, i]) == "command") {
    i++
    # (A word that starts with an expansion or a glob may be an option:
    # Codex round 28 on PR #206.)
    if (i <= n && (WD[k, i] ~ /^[\001\005]/ || WG[k, i])) { outside("a word after command that starts with an expansion or has a glob"); return }
    while (i <= n && WD[k, i] ~ /^-/) { if (WD[k, i] == "--") { i++; break }
      # (Only a literal option: "-$v" may be -p; Codex round 27 on PR #206.)
      if (WD[k, i] ~ /[\001\005]/ || WG[k, i]) { outside("a command option with an expansion or a glob"); return }
      if (WD[k, i] ~ /[vV]/) return; i++ }
  }
  # Options, then assignments, then the command, which may be env again
  # (Codex round 5 on PR #206).
  while (base(WD[k, i]) == "env") {
    i++; ve = 1
    # (Each word up to the command: Codex round 28 on PR #206.)
    for (j = i; j <= n && WD[k, j] !~ /^[A-Za-z_][A-Za-z_0-9]*=/ || j == i; j++) {
      if (WD[k, j] ~ /^[\001\005]/ || WG[k, j]) { outside("a word after env that starts with an expansion or has a glob"); return }
      if (WD[k, j] !~ /^-/ || WD[k, j] == "--") break }
    while (i <= n && WD[k, i] ~ /^-/ && WD[k, i] != "-") {
      if (WD[k, i] == "--") { i++; break }
      # (And the value an option takes: Codex round 30 on PR #206.)
      if (envopt(WD[k, i]) == 1 && WD[k, i + 1] ~ /[\001\005]/) { outside("an env option value with an expansion"); return }
      # (An option word with an expansion: Codex round 24 on PR #206.)
      if (WD[k, i] ~ /[\001\005]/) { outside("an env option with an expansion"); return }
      if (WG[k, i]) { outside("an env option with a glob"); return }
      if (WD[k, i] ~ /\001\003?@|\[@\]/) { outside("an expansion of @ among env words"); return }
      r = envopt(WD[k, i])
      # The split string is not read: reported, whatever it runs (#104).
      if (r == 3) { finding(l, e, "unsupported (a command in a string split by env -S)", direct); return }
      if (r == 1) i++
      i++
    }
    # GNU env takes - as -i, and any operand with = in it as an
    # assignment (x-y=1, =x; Codex round 5 on PR #206).
    if (i <= n && WD[k, i] == "-") i++
    # (By a literal =, not one in an expansion: ${x:=y}; Codex round 30.)
    # (And a literal value: env X="$v" cat; Codex round 42.)
    while (i <= n && WD[k, i] ~ /^[^\001\005]*=/) { if (WD[k, i] ~ /[\001\005]/ || WT[k, i]) { outside("an env assignment with an expansion or an unquoted tilde"); return } i++ }
    # (Anywhere in it: "X$tail" may be an assignment; Codex round 33.)
    if (i <= n && WD[k, i] ~ /[\001\005]/) { outside("a word after env with an expansion in it"); return }
    # An unquoted expansion may vanish or split, so the option boundary is
    # not known (Codex round 25 on PR #206: env -i $empty -S ...).
    if (i <= n && WD[k, i] ~ /\005/) { outside("an unquoted expansion among env words"); return }
    # Nor "$@" or "${a[@]}", which may give no word or several (Codex
    # round 26 on PR #206: env -i "$@" -S ...).
    if (i <= n && WD[k, i] ~ /\001\003?@|\[@\]/) { outside("an expansion of @ among env words"); return }
  }
  if (base(WD[k, i]) == "command") { outside("command after env"); return }
  w = WD[k, i]
  # The command a piped command runs may be grep when it is named by an
  # expansion or a glob (Codex round 29 on PR #206: "$g" "-$q",
  # /usr/bin/gr[e]p).
  # /usr/bin/gr[e]p), so a glob is outside, and an expansion is reported
  # when a later word is not literal.
  if (WG[k, i]) { outside("a piped command named by a glob"); return }
  # (Its words in the word shapes too, and an option group with q
  # anywhere in it, -1q: Codex round 31 on PR #206.)
  if (w ~ /[\001\005]/) for (j = i + 1; j <= n; j++) {
    if (!shapeok(k, j)) { outside("a word of a command named by an expansion that is not a literal word, a \047...\047 string or a \"...\" string with only $NAME or ${NAME} in it"); return }
    # (Nor one with grep in it, a string env -S or bash -c may run; Codex
    # round 33.)
    # (Nor a word with a blank or an operator in it, a command string
    # bash -c or env -S may run however grep is spelt in it.)
    # (And an option that may select a command string, -c, -S or
    # --split-string: Codex round 35 on PR #206.)
    if (WD[k, j] ~ /^-[^-]*[cS]/ || WD[k, j] ~ /^--s(p(l(i(t(-(s(t(r(i(n(g)?)?)?)?)?)?)?)?)?)?)?(=|$)/ || WD[k, j] ~ /[ \t;&|<>]/ || WD[k, j] ~ /[\001\005]/ || WD[k, j] ~ /grep/ || (WD[k, j] ~ /^-[^-]/ && index(WD[k, j], "q")) || longopt(WD[k, j]) ~ /^--(quiet|silent)$/) { finding(l, e, "unsupported (a command named by an expansion, with a word that is not literal, may be -q or names grep)", direct); return } }
  if (isgrep(w)) {
    qt = greparg(k, i + 1)
    if (qt && (direct || (!SIN[k] && !FILEOP)))
      finding(l, e, direct ? "" : "a quiet grep in a compound command that reads a pipe", direct)
    # Under env, an expanded word before -- may be -q: reported as
    # unsupported, as before env was followed (Codex round 23 on PR #206).
    # Any grep, not only under env (Codex round 25 on PR #206).
    if (!qt && (direct || (!SIN[k] && !FILEOP)))
      if (GEXP) finding(l, e, "unsupported (grep with an operand that may be an option; write -e PATTERN or --)", direct)
    return
  }
  b = base(w)
  wrap = b ~ /^(timeout|nice|stdbuf|nohup|sudo|setsid|ionice|taskset|flock|chronic|unbuffer|time|exec|builtin)$/
  # xargs with an argument file leaves its standard input to the command
  # it runs (xargs -a FILE grep -q; Codex round 41 on PR #206).
  # (Its own words, those before the command it runs.)
  if (b == "xargs") for (j = i + 1; j <= NW[k] && !isgrep(WD[k, j]); j++) if (WD[k, j] ~ /^-[^-]*a|^--a(r(g(-(f(i(l(e)?)?)?)?)?)?)?(=|$)|[\001\005]/) wrap = 1
  for (j = i + 1; j <= n; j++) {
    # (In the word shapes: a glob, /usr/bin/gr[e]p; Codex round 33.)
    if (wrap && !shapeok(k, j)) { outside("a word of a wrapped command that is not a literal word, a \047...\047 string or a \"...\" string with only $NAME or ${NAME} in it"); return }
    if (wrap && isgrep(WD[k, j])) { finding(l, e, "unsupported (grep run by " w ")", direct); return }
    # (Nor a command run by a wrapper that may run grep from a string or
    # an expansion, env -S \047grep -q\047: Codex round 32 on PR #206.)
    if (wrap && (WD[k, j] ~ /grep/ || base(WD[k, j]) ~ /^(env|command|eval|sh|bash|dash|ksh|zsh|xargs)$/ || WD[k, j] ~ /[\001\005]/)) { finding(l, e, "unsupported (a command run by " w " that may run grep)", direct); return }
    # (Any -c string, not one that spells grep: g""rep; Codex round 27.)
    if (b ~ /^(eval|sh|bash|dash|ksh|zsh)$/ && (WD[k, j] ~ /grep/ || WD[k, j] ~ /^-[A-Za-z]*c/ || WD[k, j] ~ /[\001\005]/)) { finding(l, e, "unsupported (a command string run by " w ")", direct); return }
    if (w ~ /\001/ && ((WD[k, j] ~ /^-[^-]/ && index(WD[k, j], "q")) || longopt(WD[k, j]) ~ /^--(quiet|silent)$/)) { finding(l, e, "unsupported (a command named by an expansion, with " WD[k, j] ")", direct); return }
  }
}
# A name in arithmetic is evaluated recursively (v=\047a[$(...)]\047; $((v))
# runs the substitution), so in a frame that reads a pipe only numbers
# and operators are in the subset there (Codex round 35 on PR #206).
# (Also in a redirection of a compound that reads a pipe: Codex round 36.)
function pipedarith(   k) { k = owner(); return inpiped(k) || inpipedframe(k) || (GD[k] && GDP[k] && RED[k] != "") }
function endcmd(k,   i, j, m) {
  # Keyword mode (set -k, set -o keyword) moves assignment words out of
  # the arguments: outside the subset, by the words of any set command,
  # after command or builtin too (Codex rounds 34 and 35 on PR #206).
  if (NW[k] > 0) { i = 1
    # (An indexed assignment evaluates its subscript as arithmetic: Codex
    # round 36 on PR #206.)
    for (j = 1; j <= NW[k] && WD[k, j] ~ /^[A-Za-z_][A-Za-z_0-9]*(\[[^]]*\])?\+?=/; j++) if (WD[k, j] ~ /^[A-Za-z_][A-Za-z_0-9]*\[/ && (inpiped(k) || inpipedframe(k))) { outside("an indexed assignment in a frame that reads a pipe"); break }
    while (i < NW[k] && WD[k, i] ~ /^[A-Za-z_][A-Za-z_0-9]*(\[[^]]*\])?\+?=/) i++
    # (And the options of command, command -p set -k: Codex round 36.)
    # (And builtin -- set -k: Codex round 39.)
    while (i < NW[k] && (WD[k, i] ~ /^(command|builtin)$/ || (WD[k, i] ~ /^-/ && WD[k, i - 1] ~ /^(command|builtin|-.*)$/ && WD[k, 1] != "set"))) i++
    # (Its options only: set -- ARGS sets the positional parameters.)
    if (WD[k, i] == "set") for (j = i + 1; j <= NW[k] && WD[k, j] != "--"; j++) {
      if (WD[k, j] ~ /[\001\005]/ || WG[k, j] || WD[k, j] ~ /^[-+][A-Za-z]*k/ || WD[k, j] == "keyword") { outside("keyword mode, or a set option that may be it"); break }
      # (An option group ending in o takes the next word: set -euo pipefail
      # -k; Codex round 38 on PR #206.)
      if (WD[k, j] !~ /^[-+]/ && WD[k, j - 1] !~ /^[-+][A-Za-z]*o$/) break }
    # (A command named by an expansion may be set: "$mode" -k; Codex round
    # 40 on PR #206.)
    if (WD[k, i] ~ /[\001\005]/) for (j = i + 1; j <= NW[k]; j++) if (WD[k, j] ~ /^[-+][abefhkmnptuvxBCEHPT]*k[abefhkmnptuvxBCEHPT]*$/ || WD[k, j] == "keyword") { outside("keyword mode, or a set option that may be it"); break }
    if (WD[k, i] ~ /^(let|declare|typeset|local|readonly)$/ && (inpiped(k) || inpipedframe(k))) outside(WD[k, i] " in a frame that reads a pipe")
    # A nameref ("$ref" may give several words) anywhere, or options of
    # declare that may be one (Codex round 36 on PR #206).
    # (And the integer attribute, -i, which makes a later n=v arithmetic:
    # Codex round 37.)
    # (Or a command named by an expansion, which may be declare: "$setter"
    # -i n; Codex round 42 on PR #206.)
    if (WD[k, i] ~ /[\001\005]/) for (j = i + 1; j <= NW[k]; j++) if (WD[k, j] ~ /^[-+][aAfFgiIlnprtux]*[in][aAfFgiIlnprtux]*$/) { outside("a nameref or integer variable, or a declare option that may make one"); break }
    if (WD[k, i] ~ /^(declare|typeset|local)$/) for (j = i + 1; j <= NW[k] && WD[k, j] ~ /^([-+]|[\001\005])/; j++)
      if (WD[k, j] ~ /[\001\005]/ || WG[k, j] || WD[k, j] ~ /^[-+][A-Za-z]*[ni]/) { outside("a nameref or integer variable, or a declare option that may make one"); break }
    # test -v and [ -v evaluate a subscript too (Codex round 37).
    if (WD[k, i] ~ /^(test|\[)$/ && (inpiped(k) || inpipedframe(k))) for (j = i + 1; j <= NW[k]; j++) if (WD[k, j] ~ /^-[vR]$/) { outside("a -v test in a frame that reads a pipe"); break }
    # And, there, an operator that is not literal ([ "$a" "$op" b ], which
    # may be -v), or more than one test (Codex round 38 on PR #206): the
    # operator of [ OP X ], [ X OP Y ] and [ ! X OP Y ] must be literal.
    if (WD[k, i] ~ /^(test|\[)$/ && (inpiped(k) || inpipedframe(k))) { m = NW[k] - i - (WD[k, i] == "[" && WD[k, NW[k]] == "]")
      if (m > 4 || (m == 4 && WD[k, i + 1] != "!") || (m == 2 && WD[k, i + 1] ~ /[\001\005]/) || (m == 3 && WD[k, i + 2] ~ /[\001\005]/) || (m == 4 && WD[k, i + 3] ~ /[\001\005]/)) outside("a test whose operator is not literal, or a compound test, in a frame that reads a pipe")
      # (Counted by source words, so no operand may split or glob: test
      # $args may be test -v a[...]; Codex round 39.)
      else for (j = i + 1; j <= NW[k]; j++) if (WD[k, j] ~ /\005|\001\003?[@*]|\[[@*]\]/ || WG[k, j]) { outside("a test with an operand that may split or glob in a frame that reads a pipe"); break } }
    # Builtins that read a subscript in an operand (read a[i++], printf -v
    # a[i], unset, ...) in a frame that reads a pipe (Codex round 38), or
    # in an expanded one (unset "$target": Codex round 39).
    if ((inpiped(k) || inpipedframe(k)) && WD[k, i] ~ /^(read|mapfile|readarray|unset|getopts|wait|export|readonly)$/) for (j = i + 1; j <= NW[k]; j++) if (WD[k, j] ~ /[\[\001\005]/) { outside("a subscript or an expansion in an operand of " WD[k, i] " in a frame that reads a pipe"); break }
    if ((inpiped(k) || inpipedframe(k)) && WD[k, i] == "printf") for (j = i + 1; j < NW[k]; j++) if (WD[k, j] == "-v" && WD[k, j + 1] ~ /[\[\001\005]/) { outside("printf -v with a subscript or an expansion in a frame that reads a pipe"); break }
    # (Nor an expanded first word, which may be -v: "-$opt"; Codex round 41.)
    if ((inpiped(k) || inpipedframe(k)) && WD[k, i] == "printf" && WD[k, i + 1] ~ /[\001\005]/) outside("printf with an expanded first word in a frame that reads a pipe")
    # A trap set in a frame that reads a pipe runs its code on the pipe
    # (an EXIT trap of the subshell; Codex round 44 on PR #206).
    if ((inpiped(k) || inpipedframe(k)) && WD[k, i] == "trap") outside("trap in a frame that reads a pipe")
    # (printf -va[i]: the attached spelling too; Codex round 44.)
    if ((inpiped(k) || inpipedframe(k)) && WD[k, i] == "printf") for (j = i + 1; j <= NW[k]; j++) if (WD[k, j] ~ /^-v./ && WD[k, j] ~ /[\[\001\005]/) { outside("printf -v with a subscript or an expansion in a frame that reads a pipe"); break }
    # A mapfile callback (-C) runs code on the pipe (Codex round 41), and
    # a globbed option word may be one (Codex round 44).
    if ((inpiped(k) || inpipedframe(k)) && WD[k, i] ~ /^(mapfile|readarray)$/) for (j = i + 1; j <= NW[k]; j++) if (WD[k, j] ~ /^-[A-Za-z]*C/ || (WD[k, j] ~ /^-/ && WG[k, j])) { outside("a " WD[k, i] " callback (-C) in a frame that reads a pipe"); break } }
  # A redirection operator with no target word (`echo one >` at the end
  # of a line; Codex round 41 on PR #206).
  if (RED[k] != "") outside("a redirection with no target")
  if (NW[k] > 0 && (PIPED[k] || inpiped(k))) check(k, PIPED[k])
  # The subset holds outside a pipe too (Codex round 27: grep x /dev/stdin).
  # (Through literal command and env prefixes too: Codex round 43.)
  # (And env -u NAME, /usr/bin/env: Codex round 44.)
  else if (NW[k] > 0) { i = 1; while (i < NW[k] && (WD[k, i] ~ /^[A-Za-z_][A-Za-z_0-9]*(\[[^]]*\])?\+?=/ || base(WD[k, i]) ~ /^(command|env|builtin|exec)$/ || (i > 1 && WD[k, i] ~ /^-/ && !isgrep(WD[k, i])))) { if (WD[k, i] ~ /^(-[A-Za-z]*[uC]|--unset|--chdir)$/) i++; i++ }
    if (isgrep(WD[k, i])) for (i++; i <= NW[k]; i++) if (WD[k, i] !~ /^-/ && devname(WD[k, i])) { outside("a grep operand " WD[k, i]); break } }
  NW[k] = 0; SIN[k] = 0; DFD[k] = ""; RED[k] = ""; RSIN[k] = 0; LV[k] = 0; SUBX[k] = 0; KAR[k] = 0
}
# Close a compound command (fi, done, esac): at the outermost, the
# first line of the command is that of the compound (KST), so that a pipe after it
# starts its pipeline there (#104).
# A command substitution in a redirection of a compound command (fi >
# "$(...)") runs with the standard input of the compound, which the scan has
# left by then (Codex round 32 on PR #206): outside the subset.
# (Also in arithmetic, and a process substitution: Codex round 33.)
# Only after a compound that reads a pipe (done < <(...) of an unpiped
# loop is in the subset).
function csubred(   k) { k = owner(); if (GD[k] && GDP[k] && RED[k] != "") outside("a substitution in a redirection of a compound command that reads a pipe") }
# The parameter expansions in the subset in a frame that reads a pipe:
# s is the text after ${. A substring offset (${s:i:1}) is arithmetic,
# ${x@P} a prompt expansion and ${!x} an indirection, which may evaluate a
# subscript (Codex round 39 on PR #206): those are outside.
function paramok(s) { return s ~ /^#?([A-Za-z_][A-Za-z_0-9]*|[0-9]+|[@*#?$!-])([}#%\/^,]|:?[-=+?])/ }
# Whether the parameter expansion being read is ${NAME OP WORD} with OP
# one of :- - := = :+ + :? ?, whose WORD takes an apostrophe as a
# character in double quotes (a trimming pattern does not; Codex round 40).
function paramdefault(   w) { w = W[owner()]; sub(/.*\001\003/, "", w); return w ~ /^([A-Za-z_][A-Za-z_0-9]*|[0-9]+|[@*#?$!-]):?[-=+?]/ }
# Whether the parameter-expansion frame d is in double quotes.
function paramindq(   j) { j = d - 1; while (j > 0 && T[j] == "param") j--; return T[j] == "dq" }
function closekw(k) {
  # (Also a compound that inherits the pipe of a frame it is in: Codex
  # round 37 on PR #206.)
  GD[k] = 1; GDP[k] = inpipedframe(k)
  if (KPL[k] && KW[k] <= KPL[k]) {
    GDP[k] = 1
    # The incoming pipeline goes on after the compound (Codex round 7).
    PLN[k] = KPN[k]
    if (KSD[k]) { KPL[k] = KSL[k, KSD[k]]; KPS[k] = KSS[k, KSD[k]]; KPN[k] = KSN[k, KSD[k]]; KSD[k]-- } else KPL[k] = 0
  }
  if (KW[k] > 0) KW[k]--
  CL[k] = (KW[k] == 0 && KST[k]) ? KST[k] : (CL[k] ? CL[k] : FNR)
  if (KW[k] == 0) KST[k] = 0
}
function endword(   k, w, r, q, st, fv, lv, ug, wa, ut, wm) {
  k = owner(); if (!INW[k]) return
  w = W[k]; W[k] = ""; INW[k] = 0; q = QW[k]; QW[k] = 0
  ug = UG[k]; UG[k] = 0; UB[k] = 0; wa = WAQ[k]; WAQ[k] = 0; ut = UT[k]; UT[k] = 0; wm = QM[k]; QM[k] = 0; QC[k] = 0
  # ([[, ]] and [ are no globs: Codex round 30 on PR #206.)
  if (!q && w ~ /^(\[|\[\[|\]\])$/) ug = 0
  # (A < from /dev/stdin keeps the pipe: Codex round 19 on PR #206.)
  # It reopens what stdin was before it (`</dev/null </dev/stdin` is
  # /dev/null; Codex round 20): RSIN is 1 plus that binding.
  if (RED[k] != "" && devname(w)) outside("a redirection from or to " w)
  # (A glob may name one: </[d]ev/stdin; Codex round 28 on PR #206.)
  if (RED[k] != "" && ug) outside("a redirection target with a glob")
  # (Nor a tilde expansion, < ~ with HOME=/dev/stdin: Codex round 37.)
  if (RED[k] != "" && w ~ /^~/) outside("a redirection target starting with ~")
  # An expanded name after < may be /dev/stdin (Codex round 25 on PR #206).
  # (And so does an expanded name, which may be /dev/stdin, conservatively:
  # Codex round 25 on PR #206.)
  # eval, alias and shopt, however spelled or wrapped (Codex round 25).
  if (RED[k] == "" && !(CASE[k] > 0 && CS[k, CASE[k]] ~ /^(hdr|pat)$/) && w ~ /^(eval|alias|shopt)$/) outside("the command " w)
  if (RED[k] != "") { if (RSIN[k] && (isstdin(w) || w ~ /[\001\005]/)) SIN[k] = RSIN[k] - 1; RED[k] = ""; RSIN[k] = 0; return }
  CONT[k] = 0
  if (DB[k] && w == "]]" && !q) DB[k] = 0
  # (Its operands are evaluated as arithmetic, names too: Codex round 35.)
  if (DB[k] && !q && w ~ /^-(eq|ne|lt|le|gt|ge)$/ && (inpiped(k) || inpipedframe(k))) outside("an arithmetic test in [[ ]] in a frame that reads a pipe")
  # (And -v, whose operand may be a subscript, a[v]: Codex round 37.)
  if (DB[k] && !q && (w == "-v" || w == "-R") && (inpiped(k) || inpipedframe(k))) outside("a -v test in [[ ]] in a frame that reads a pipe")
  # A case command (#104): the words of its header up to `in`, then patterns
  # up to `)`, then a body up to `;;`, `;&`, `;;&` or `esac`; the header
  # and the patterns are not commands.
  # (Not the variable of a for or select in an arm, `for esac`: Codex
  # round 19 on PR #206.)
  if (CASE[k] > 0 && !FV[k]) {
    st = CS[k, CASE[k]]
    # The subset: case WORD in, patterns of plain or quoted words, no
    # reserved word among them but the esac that ends the case.
    if (st == "hdr") { if (w == "in" && !q) { CS[k, CASE[k]] = "pat"; CP[k, CASE[k]] = 0 } else if (++CHW[k, CASE[k]] > 1) outside("a case header of more than one word"); return }
    if (st == "pat" && !q && w ~ RESERVED && !(w == "esac" && !CP[k, CASE[k]])) outside("the reserved word " w " as a case pattern")
    # Only a first pattern word, with no ( before it, ends the case: in
    # (esac) or a|esac it is a pattern (Codex round 11 on PR #206).
    if (st == "pat") { if (w == "esac" && !q && !CP[k, CASE[k]]) { CASE[k]--; closekw(k) } return }
    if (w == "esac" && !q && NW[k] == 0) { CASE[k]--; closekw(k); return }
  }
  # A quoted or escaped word is no reserved word (`\047{\047` is a command; #104).
  # The variable of for or select is a name, a reserved word too (`for
  # case in x`; Codex round 16 on PR #206).
  fv = FV[k]; FV[k] = 0
  # `for NAME do`: a do straight after the variable starts the body
  # (Codex round 20 on PR #206: for if do grep -q 1; done).
  lv = LV[k]; LV[k] = 0
  # The subset: for NAME in ... or for NAME; NAME a name, no reserved word.
  if (fv && (q || w !~ /^[A-Za-z_][A-Za-z0-9_]*$/ || w ~ RESERVED)) outside("a for variable other than a plain name")
  if (lv && !q && w == "do") { outside("for NAME do"); NW[k] = 0; CL[k] = 0; return }
  if (fv) LV[k] = 1
  # After NAME(), only { ...; } (Codex round 31 on PR #206).
  if (FNB[k]) { FNB[k] = 0; if (q || w != "{") outside("a function body other than { ...; }") }
  if (NW[k] == 0 && !q && !fv) {
    if (TK[k] && w ~ /^-/) return                # time -p (#104)
    TK[k] = 0
    # The subset has no eval, coproc, select, alias or shopt, and no
    # function keyword (write NAME() { ...; }; Codex round 29 on PR #206).
    if (w ~ /^(eval|coproc|select|alias|shopt)$/) outside("the command " w)
    if (w == "function") outside("the function keyword (write NAME() { ...; })")
    if (w ~ /^(if|while|until|for|select|case)$/) {
      use(w)
      KW[k]++; if (w == "case") { CASE[k]++; CS[k, CASE[k]] = "hdr"; CHW[k, CASE[k]] = 0 }
      # The word that closes it (KK; Codex round 44 on PR #206: a done
      # does not close an if).
      KK[k, KW[k]] = (w == "if") ? "fi" : (w == "case") ? "esac" : "done"
      if (w == "for" || w == "select") FV[k] = 1
      # A piped compound inside another keeps the pipeline of the outer one to
      # restore when it closes (Codex round 5 on PR #206).
      if (PIPED[k] && (KPL[k] || inpipedframe(k))) nested("a piped compound command")
      if (PIPED[k]) { if (KPL[k]) { KSD[k]++; KSL[k, KSD[k]] = KPL[k]; KSS[k, KSD[k]] = KPS[k]; KSN[k, KSD[k]] = KPN[k] } KPL[k] = KW[k] }
      if (!CL[k]) CL[k] = FNR
      if (KW[k] == 1) KST[k] = CL[k]
      if (PIPED[k] && !PS[k]) PS[k] = CL[k]
      # The first line of the incoming pipeline, which the separators inside the
      # compound do not reset: a finding inside it is reported, and
      # exempted, from there.
      # The commands of the compound start a pipeline of their own (Codex
      # round 6 on PR #206: an exemption on the condition is no exemption
      # of the body).
      if (PIPED[k] && KPL[k] == KW[k]) { KPS[k] = PS[k]; KPN[k] = PLN[k]; PLN[k] = ++NPL }
      PIPED[k] = 0; CL[k] = 0; return
    }
    if (w ~ /^(fi|done)$/ || (w == "esac" && CASE[k] == 0)) { if (KW[k] == 0 || KK[k, KW[k]] != w) outside("a " w " that closes no compound it can close"); closekw(k); return }
    if (w == "time") { use("time"); TK[k] = 1; CL[k] = 0; return }
    if (w == "[[") { use("[[ ... ]]"); DB[k] = 1 }
    if (w == "!") use("! (negation)")
    if (w ~ /^(then|do|else|elif|in|!)$/) { CL[k] = 0; return }
    if (w == "{") { use("{ ...; } (a group)"); if (!CL[k]) CL[k] = FNR; pushcode("brace", inpiped(k)); return }
    if (w == "}" && T[k] == "brace") { unfinished(k); endcmd(k); d--; GD[owner()] = 1; GDP[owner()] = inpiped(owner()) || inpipedframe(owner()); return }
  }
  TK[k] = 0
  if (NW[k] == 0 && !CL[k]) CL[k] = FNR
  NW[k]++; WD[k, NW[k]] = w; WG[k, NW[k]] = ug; WA[k, NW[k]] = wa; WT[k, NW[k]] = ut; WM[k, NW[k]] = wm
}
function pipe(   k) {
  endword(); k = owner()
  # A pipeline of its own in a substitution whose command reads a pipe is
  # outside the subset (Codex round 15 on PR #206: an exemption of the
  # outer pipe would cover it).
  # (Through groups inside the substitution too: Codex round 16.)
  # (Or in a group or subshell that reads one: Codex round 18.)
  if (!PIPED[k] && insubpiped(k)) nested("a pipeline in a substitution")
  else if (!PIPED[k] && k > 0 && T[k] ~ /^(brace|par)$/ && inpipedframe(k)) nested("a pipeline in a group")
  if (SUBX[k]) outside("a subshell in a pipeline")
  if (KAR[k]) outside("a ((...)) command in a pipeline")
  if (!PS[k]) PS[k] = CL[k] ? CL[k] : FNR
  endcmd(k); PIPED[k] = 1; CL[k] = 0; CONT[k] = 1
}
function sep(op,   k) {
  endword(); k = owner(); endcmd(k)
  # The pipeline just ended, and its line: a comment later on that line,
  # before another command starts, still follows it (`a | grep -q x; #
  # pipefail-ok: ...`).
  PPL[k] = PLN[k]; PPLN[k] = FNR; GD[k] = 0
  PIPED[k] = 0; PS[k] = 0; CL[k] = 0; CONT[k] = (op == "&&" || op == "||"); PLN[k] = ++NPL
}
# An exemption, with the depth of the frame it is in and the pipeline of
# that frame it follows: it exempts the findings of that pipeline and of
# the frames inside the frame, not of the pipelines around it (a comment
# inside a substitution) nor of another pipeline of its frame (#104).
function comment(s,   k, p) { if (s ~ /^#[ \t]*pipefail-ok:[ \t]*[^ \t]/) { k = owner(); if (!(FNR in EX) || k < EX[FNR]) { EX[FNR] = k; EXP[FNR] = PLN[k]
  EXO[FNR] = (T[k] ~ /^(brace|par)$/ && !PF[k] && PLN[k] == PL0[k] && NW[k] == 0 && !INW[k])
  # The pipeline of the frame around the group, which the group is a
  # producer of (Codex round 9 on PR #206).
  if (EXO[FNR]) { p = k - 1; while (p > 0 && !code(T[p])) p--; EXOD[FNR] = p; EXOP[FNR] = PLN[p] }
  # (No group closed since either: Codex round 18 on PR #206.)
  EXQ[FNR] = (NW[k] == 0 && !INW[k] && !GD[k] && PPLN[k] == FNR) ? PPL[k] : -1
  # After a pipeline ended on its line (`a | grep -q x &&`), it exempts that
  # one only, not the next (Codex round 8 on PR #206).
  if (EXQ[FNR] != -1 && !PIPED[k]) EXP[FNR] = -1 } } }
function addq() { addc(""); QW[owner()] = 1 }
function oddbs(line,   n) { n = 0; while (n < length(line) && substr(line, length(line) - n, 1) == "\\") n++; return n % 2 }
# The UTF-8 bytes of the code point v, as Bash writes a \u escape.
function utf8(v) {
  if (v < 128) return sprintf("%c", v)
  if (v < 2048) return sprintf("%c%c", 192 + int(v / 64), 128 + v % 64)
  if (v < 65536) return sprintf("%c%c%c", 224 + int(v / 4096), 128 + int(v / 64) % 64, 128 + v % 64)
  return sprintf("%c%c%c%c", 240 + int(v / 262144), 128 + int(v / 4096) % 64, 128 + int(v / 64) % 64, 128 + v % 64)
}
function hexv(c) { return index("0123456789abcdef", tolower(c)) - 1 }
# The ANSI-C escape at i of line (a backslash, not the last character),
# decoded as Bash decodes it: sets AV and returns the index after it.
function ansiesc(line, i,   x, v, m) {
  x = substr(line, i + 1, 1); i += 2
  if (x == "x") { v = 0; m = 0; while (m < 2 && hexv(substr(line, i, 1)) >= 0) { v = v * 16 + hexv(substr(line, i, 1)); i++; m++ } AV = m ? sprintf("%c", v) : "\\x"; return i }
  if (x == "u" || x == "U") { v = 0; m = 0; while (m < (x == "u" ? 4 : 8) && hexv(substr(line, i, 1)) >= 0) { v = v * 16 + hexv(substr(line, i, 1)); i++; m++ } if (m && v >= 128) AMB = 1; AV = m ? utf8(v) : "\\" x; return i }
  if (x ~ /[0-7]/) { v = x + 0; m = 1; while (m < 3 && substr(line, i, 1) ~ /[0-7]/) { v = v * 8 + substr(line, i, 1); i++; m++ } AV = sprintf("%c", v); return i }
  # \cX is X with its high bits cleared, for any X (Codex round 9).
  # (And \c? is DEL: Codex round 10 on PR #206.)
  # (And \c\\ is one byte, 0x1c, both backslashes read: Codex round 11.)
  # A \c at the end of the text is itself (Codex round 14 on PR #206).
  # (The subset has no \c escape: the coordinator on PR #206.)
  if (x == "c") { outside("a \\c escape in $\047...\047"); AV = ""; return i }
  if (x == "c" && (i > length(line) || substr(line, i, 1) == "\047")) { AV = "\\c"; return i }
  if (x == "c" && substr(line, i, 2) == "\\\\") { AV = sprintf("%c", 28); return i + 2 }
  # Any other \c\ is not followed (Codex round 15 on PR #206: $\047a\c\\\047b\047).
  if (x == "c" && substr(line, i, 1) == "\\") { outside("a \\c escape of a backslash"); AV = ""; return i + 1 }
  if (x == "c" && i <= length(line)) { v = ORD[substr(line, i, 1)]; AV = sprintf("%c", substr(line, i, 1) == "?" ? 127 : v % 32); return i + 1 }
  if (x == "n") AV = "\n"; else if (x == "t") AV = "\t"; else if (x == "e" || x == "E") AV = "\033"
  else if (x == "a") AV = "\007"; else if (x == "b") AV = "\010"; else if (x == "f") AV = "\014"
  else if (x == "r") AV = "\015"; else if (x == "v") AV = "\013"
  else if (index("\\\047\"?", x)) AV = x; else AV = "\\" x
  return i
}
# The here-document delimiter word at i of line, as Bash reads it: quote
# removal only, no expansion (`<<${END}` ends at the line ${END}; #104).
# Sets HDW, HDQW (whether it was quoted) and returns the index after it.
function hdword(line, i,   n, c, q, nul, x, m, v, s0) {
  n = length(line); HDW = ""; HDQW = 0; q = ""
  while (i <= n && index(" \t", substr(line, i, 1))) i++
  s0 = i
  while (i <= n) {
    c = substr(line, i, 1)
    # $\047...\047 with its escapes decoded (`<<$\047EO\\\047F\047` ends at EO\047F).
    if (q == "$") { if (c == "\047") { q = ""; nul = 0 } else if (c == "\\" && i < n) { i = ansiesc(line, i); if (AV == "\001" || AV == "\177") HDX = 1; if (AV == "\000") nul = 1; else if (!nul) HDW = HDW AV; continue } else if (!nul) HDW = HDW c; i++; continue }
    # In double quotes a backslash goes only before $, `, " or \ (Codex
    # round 7 on PR #206: <<"E\qF" ends at E\qF).
    # (A command substitution in double quotes too: Codex round 17.)
    if (q == "\"" && ((c == "$" && substr(line, i + 1, 1) == "(") || c == "`")) { HDX = 1; return n + 1 }
    if (q != "") { if (c == q) q = ""; else if (q == "\"" && c == "\\" && i < n) { i++; HDW = HDW (index("$`\"\\", substr(line, i, 1)) ? "" : "\\") substr(line, i, 1) } else HDW = HDW c; i++; continue }
    if (c == "$" && i < n && substr(line, i + 1, 1) == "\047") { q = "$"; HDQW = 1; i += 2; continue }
    if (c == "$" && i < n && substr(line, i + 1, 1) == "\"") { i++; continue }
    # An expansion is one piece of the word, blanks and all (`<<${a:-x y}`
    # ends at the line ${a:-x y}; Codex round 11 on PR #206); a quote in
    # one, or one left open, is not followed.
    # A command substitution, which Bash respells, is not followed (Codex
    # round 15 on PR #206: <<$( echo x ) ends at $(echo x)).
    if ((c == "$" && i < n && substr(line, i + 1, 1) == "(") || c == "`") { HDX = 1; return n + 1 }
    if ((c == "$" && i < n && index("{(", substr(line, i + 1, 1))) || c == "`") {
      x = (c == "`") ? "`" : (substr(line, i + 1, 1) == "{" ? "}" : ")"); m = (c == "`") ? 1 : 2
      HDW = HDW substr(line, i, m); i += m; v = 1
      while (i <= n && v > 0) {
        c = substr(line, i, 1)
        # A command substitution inside is respelled too (Codex round 16).
        if ((c == "$" && substr(line, i + 1, 1) == "(") || c == "`") { HDX = 1; return n + 1 }
        if (index("\047\"\\", c)) { HDX = 1; return n + 1 }
        if (x == "`" && c == "`") v = 0; else if (x != "`" && c == (x == "}" ? "{" : "(")) v++; else if (c == x) v--
        HDW = HDW c; i++
      }
      if (v > 0) { HDX = 1; return n + 1 }
      continue
    }
    if (c == "\047" || c == "\"") { q = c; HDQW = 1; i++; continue }
    if (c == "\\" && i == n) { HDCONT = 1; i++; continue }
    if (c == "\\" && i < n) { HDQW = 1; HDW = HDW substr(line, i + 1, 1); i += 2; continue }
    # A process substitution attached to the word is part of it, which
    # Bash respells (`<<true<( : )` ends at true<(:); Codex round 20).
    if ((c == "<" || c == ">") && substr(line, i + 1, 1) == "(" && i > s0) { HDX = 1; return n + 1 }
    if (index(" \t;|&<>()", c)) break
    HDW = HDW c; i++
  }
  # A quote still open at the end of the line continues the word on the
  # next (Codex round 5 on PR #206).
  if (q != "") HDCONT = 1
  # Only a plain word, whole, quoted whole, or after one backslash, is
  # followed (Codex round 18 on PR #206: Bash respells or extends others,
  # `<<:<( : )`, `<<"${x:-"a b"}"`): any other delimiter fails the scan.
  # (The subset: <<\047WORD\047 only, WORD a name; the coordinator on PR #206.)
  if (substr(line, s0, i - s0) !~ /^\047[A-Za-z_][A-Za-z0-9_]*\047$/) HDS0 = 1
  return i
}
function scanline(line,    n, i, c, t, k, two, three, join, x, v, m, fd, toin, hs) {
  if (inhd) {
    # In an unquoted body, a line ending in an odd number of backslashes
    # joins the next before the delimiter is looked for (#104); with <<-
    # the leading tabs of the joined line are stripped too.
    if (HJ) { line = HJP line; HJ = 0 }
    if (HDT[hi]) sub(/^\t+/, "", line)
    if (line == HD[hi]) { hi++; if (hi > nh) { inhd = 0; nh = 0 } return }
    if (!HDQ[hi] && oddbs(line)) { HJ = 1; HJP = substr(line, 1, length(line) - 1) }
    return
  }
  n = length(line); i = 1; join = 0
  while (i <= n) {
    c = substr(line, i, 1); t = T[d]; two = substr(line, i, 2); three = substr(line, i, 3)
    # Bash removes a level of escapes in `...` before it reads the command,
    # in quotes too (Codex rounds 27 and 28 on PR #206): a backslash there
    # is outside; write $(...).
    if (c == "\\") for (x = d; x > 0; x--) if (T[x] == "bt") { outside("a backslash inside `...` (write $(...))"); break }
    if (t == "sq") { if (c == "\047") d--; else addc(c); i++; continue }
    if (t == "ansi") {
      # ANSI-C escapes decoded as Bash does: $\047\\x2dq\047 is -q (#104).
      if (c == "\\") {
        if (i == n) { join = 1; i++; continue }
        # Bash ends the text at a decoded NUL (Codex round 8 on PR #206).
        i = ansiesc(line, i); if (AV == "\000") ANUL[d] = 1; else if (!ANUL[d]) addc(AV)
        continue
      }
      if (c == "\047") { ANUL[d] = 0; d-- } else if (!ANUL[d]) addc(c); i++; continue
    }
    # A $ split from what follows by a continued line, in quotes or
    # arithmetic too, is not followed (Codex rounds 12 and 13 on PR #206).
    if ((t == "dq" || t == "param" || t == "arith") && c == "\\" && i == n && i > 1 && substr(line, i - 1, 1) == "$") { outside("an operator split by a continued line") }
    if (t == "arith") {
      # Substitutions and quotes inside arithmetic (#104).
      if (c ~ /[A-Za-z_$]/ && pipedarith()) outside("a name or expansion in arithmetic in a frame that reads a pipe")
      # (A quote there hides a name from that check, $(("v"+1)), and $[
      # is outside in arithmetic too: Codex round 40 on PR #206.)
      if ((c == "\"" || c == "\047") && pipedarith()) outside("a quote in arithmetic in a frame that reads a pipe")
      if (two == "$[") outside("a $[...] arithmetic expansion")
      if (three == "$((") { push("arith"); AP[d] = 2; ARC[d] = 1; i += 3; continue }
      if (two == "$(") { use("$(...)"); csubred(); pushcode("cmd", inpiped(owner())); i += 2; continue }
      if (two == "${" && substr(line, i + 2, 1) ~ /^([ \t|]|$)/) outside("a ${ command; } substitution (Bash 5.3)")
      if (two == "${") { push("param"); i += 2; continue }
      if (c == "`") { use("`...`"); pushcode("bt", inpiped(owner())); i++; continue }
      if (c == "\047") { push("sq"); i++; continue }
      # ($"..." and $\047...\047 there are outside: Codex round 34.)
      if (two == "$\"" || two == "$\047") outside("a $\"...\" or $\047...\047 string in arithmetic")
      if (c == "\"") { push("dq"); i++; continue }
      # `((a) | b)` is two subshells, not arithmetic (Codex round 29 on PR
      # #206): a (( whose last two ) are not together is outside.
      if (c == ")" && AP[d] == 2 && ARC[d] && substr(line, i + 1, 1) != ")") outside("a (( that does not end in )) (write ( ( ... ) ... ))")
      if (c == "(") AP[d]++; else if (c == ")" && --AP[d] == 0) d--; i++; continue
    }
    if (t == "dq" || t == "param") {
      # In double quotes a backslash escapes only $ ` " \\ and newline:
      # "\\-q" is the word \\-q (#104).
      if (c == "\\") { if (i == n) { join = 1; i++; continue }
        if (t == "dq" && !index("$`\"\\", substr(line, i + 1, 1))) addc("\\")
        addc(substr(line, i + 1, 1)); i += 2; continue }
      if (t == "dq" && c == "\"") { d--; if (code(T[d])) QC[owner()] = 1; i++; continue }
      # A braced expansion is \001\003 ... \002 in the word (maystdin).
      if (t == "param" && c == "}") { if (PM[d]) { PM[d] = 0; d--; addc("\002") } else d--; i++; continue }
      # $\047...\047 there is read as at a command (\c refused; Codex round
      # 27 on PR #206), and $"..." is outside there too.
      if (t == "param" && two == "$\047") { use("a $\047...\047 string"); WAQ[owner()] = 1; push("ansi"); i += 2; continue }
      if (t == "param" && two == "$\"") outside("a $\"...\" string")
      # In a parameter expansion in double quotes an apostrophe quotes
      # nothing ("${x:-\047$(...)\047}" runs the substitution: it is read
      # as a character), and a process substitution in one runs too (Codex
      # round 34 on PR #206).
      # (But in a trimming pattern, ${x#\047}\047}, Bash honours it: outside
      # the subset either way; Codex round 40.)
      if (t == "param" && c == "\047" && paramindq()) { if (!paramdefault()) outside("an apostrophe in a parameter expansion in double quotes, but in the word of ${NAME:-WORD} and the like"); addc(c); i++; continue }
      if (t == "param" && (two == "<(" || two == ">(")) outside("a process substitution in a parameter expansion")
      if (t == "param" && c == "[" && pipedarith()) outside("an array subscript in a frame that reads a pipe")
      if (t == "param" && c == "\047") { push("sq"); i++; continue }
      # An extended pattern in an expansion (${x##@(a|b)}; Codex round 26).
      if (t == "param" && c == "(" && index("@?*+!", substr(W[owner()], length(W[owner()]), 1))) outside("an extended (extglob) pattern")
      if (t == "param" && c == "\"") { push("dq"); i++; continue }
      if (three == "$((") { use("$((...))"); addc("\001\007"); push("arith"); AP[d] = 2; ARC[d] = 1; i += 3; continue }
      if (two == "$(") { use("$(...)"); csubred(); addc("\001\006"); pushcode("cmd", inpiped(owner())); i += 2; continue }
      if (two == "${" && substr(line, i + 2, 1) ~ /^([ \t|]|$)/) outside("a ${ command; } substitution (Bash 5.3)")
      if (two == "$[") outside("a $[...] arithmetic expansion")
      if (two == "${" && pipedarith() && !paramok(substr(line, i + 2))) outside("a parameter expansion other than ${NAME}, ${#NAME} or ${NAME OP WORD} with OP one of :- - := = :+ + :? ? # % / ^ , in a frame that reads a pipe")
      if (two == "${") { use("${...}"); addc("\001\003"); push("param"); PM[d] = 1; i += 2; continue }
      if (c == "`") { use("`...`"); addc("\001\006"); pushcode("bt", inpiped(owner())); i++; continue }
      if (c == "$" && substr(line, i + 1, 1) ~ /[A-Za-z_0-9@*#?$!-]/) { use("$NAME"); addc("\001"); i++; continue }
      addc(c); i++; continue
    }
    # A code frame.
    k = d
    # An operator split by a continued line (<\ then <EOF, $\ then (),
    # which Bash joins before it reads operators, is not followed (Codex
    # round 11 on PR #206).
    if (c == "\\" && i == n && i > 1 && index("<>$|&;", substr(line, i - 1, 1))) { outside("an operator split by a continued line") }
    # A line continued inside a case pattern, which Bash joins before it
    # reads the pattern, is not followed (Codex round 10 on PR #206).
    if (CASE[k] > 0 && CS[k, CASE[k]] == "pat" && c == "\\" && i == n) { outside("a line continued inside a case pattern") }
    if (c == "\\") { if (i == n) { use("a continued line"); join = 1; i++; continue } use("a backslash escape"); addq(); addc(substr(line, i + 1, 1)); i += 2; continue }
    if (c == "\047") { use("a \047...\047 string"); addq(); push("sq"); i++; continue }
    if (c == "\"") { use("a \"...\" string"); if (INW[k]) QM[k] = 1; addq(); push("dq"); i++; continue }
    # (Unquoted, an expansion is marked \005 too: maystdin.)
    if (c == "$") {
      if (three == "$((") { use("$((...))"); addc("\005\001\007"); push("arith"); AP[d] = 2; ARC[d] = 1; i += 3; continue }
      if (two == "$(") { use("$(...)"); csubred(); addc("\005\001\006"); pushcode("cmd", inpiped(owner())); i += 2; continue }
      if (two == "${" && substr(line, i + 2, 1) ~ /^([ \t|]|$)/) outside("a ${ command; } substitution (Bash 5.3)")
      if (two == "$[") outside("a $[...] arithmetic expansion")
      if (two == "${" && pipedarith() && !paramok(substr(line, i + 2))) outside("a parameter expansion other than ${NAME}, ${#NAME} or ${NAME OP WORD} with OP one of :- - := = :+ + :? ? # % / ^ , in a frame that reads a pipe")
      if (two == "${") { use("${...}"); addc("\005\001\003"); push("param"); PM[d] = 1; i += 2; continue }
      if (two == "$\047") { use("a $\047...\047 string"); addq(); WAQ[owner()] = 1; push("ansi"); i += 2; continue }
      # A locale-translated string is an expansion (Codex round 17 on PR #206).
      if (two == "$\"") { outside("a $\"...\" string"); addc("\001"); addq(); push("dq"); i += 2; continue }
      # A parameter expansion is marked, not a literal $ (#104).
      if (substr(line, i + 1, 1) ~ /[A-Za-z_0-9@*#?$!-]/) { use("$NAME"); addc("\005\001"); i++; continue }
      addc(c); i++; continue
    }
    if (c == "`") { if (t == "bt") pop(); else { use("`...`"); addc("\005\001\006"); pushcode("bt", inpiped(owner())) } i++; continue }
    if (c == "#" && !INW[k]) { use("a comment"); comment(substr(line, i)); i = n + 1; continue }
    if (c == " " || c == "\t") { endword(); i++; continue }
    # In [[ ]], a | and parentheses are part of a pattern (Codex rounds 21
    # and 22 on PR #206: =~ x|y, =~ (x|y)), up to the closing ]] word,
    # which an operator straight after it ends (`]]|cat`, `]])`).
    if (DB[k] && (c == "(" || c == ")" || c == "<" || c == ">" || (c == "|" && two != "||")) && !(INW[k] && !QW[k] && W[k] == "]]")) { outside("a " c " inside [[ ]] (quote the pattern, or test it otherwise)"); addc(c); i++; continue }
    # And && and || in it join its operands, separating no commands, as a
    # line end does not either (Codex round 23: [[ x && case ]]).
    if (DB[k] && (two == "&&" || two == "||") && !(INW[k] && !QW[k] && W[k] == "]]")) { endword(); i += 2; continue }
    # An extended pattern (extglob: @(...), ?(...), *(...), +(...), !(...))
    # is not followed (Codex round 9 on PR #206): the scan fails.
    if (CASE[k] > 0 && CS[k, CASE[k]] == "pat" && c == "(" && INW[k] && index("@?*+!", substr(W[k], length(W[k]), 1))) { outside("an extended pattern in a case pattern") }
    if (CASE[k] > 0 && CS[k, CASE[k]] == "pat" && c == "(") outside("a ( before a case pattern")
    if (CASE[k] > 0 && CS[k, CASE[k]] == "pat" && (c == "|" || c == "(")) { endword(); CP[k, CASE[k]] = 1; i++; continue }
    # An extended pattern in any word (Codex round 25 on PR #206).
    # (Its word so far, across a continued line: Codex round 26 on PR #206.)
    if (c == "(" && INW[k] && index("@?*+!", substr(W[k], length(W[k]), 1))) outside("an extended (extglob) pattern")
    if (c == "|") {
      if (two == "||") { use("||"); sep("||"); i += 2; continue }
      use(two == "|&" ? "|&" : "a pipe |"); pipe(); i += (two == "|&") ? 2 : 1; continue
    }
    if (c == "&") {
      if (two == "&&") { use("&&"); sep("&&"); i += 2; continue }
      if (two == "&>") { use("&>"); endword(); RED[k] = "skip"; i += 2; if (substr(line, i, 1) == ">") { outside("a &>> redirection"); i++ } continue }
      use("& (a background command)"); sep("&"); i++; continue
    }
    if (c == ";") {
      if (CASE[k] > 0 && (two == ";;" || two == ";&")) { use(substr(line, i, 3) == ";;&" ? ";;&" : two); sep(";;"); CS[k, CASE[k]] = "pat"; CP[k, CASE[k]] = 0; i += 2; if (substr(line, i, 1) == "&") i++; continue }
      use(";"); sep(";"); i++; while (i <= n && index(";&", substr(line, i, 1))) { use(";; or ;& outside a case"); i++ } continue }
    if (c == "(") {
      if (!INW[k] && NW[k] == 0 && two == "((" && FV[k]) use("for ((...))")
      if (!INW[k] && NW[k] == 0 && two == "((") { if (FNB[k]) { FNB[k] = 0; outside("a function body other than { ...; }") } if (!FV[k]) use("a ((...)) command"); if (PIPED[k] || inpipedframe(k)) outside("a ((...)) command in a pipeline"); KAR[k] = 1; FV[k] = 0; push("arith"); AP[d] = 2; ARC[d] = 1; i += 2; continue }
      # `in(` opens the first pattern (Codex round 12 on PR #206).
      if (INW[k] && !QW[k] && W[k] == "in" && CASE[k] > 0 && CS[k, CASE[k]] == "hdr") { outside("a ( before a case pattern"); endword(); CP[k, CASE[k]] = 1; i++; continue }
      # `for((` is an arithmetic for (Codex round 18 on PR #206).
      if (INW[k] && !QW[k] && W[k] == "for" && NW[k] == 0 && two == "((") { use("for ((...))"); endword(); FV[k] = 0; push("arith"); AP[d] = 2; i += 2; continue }
      # (An array assignment that reads a pipe: Codex round 23 on PR #206.)
      if (INW[k] && !QW[k] && W[k] ~ /=$/ && inpiped(k)) nested("an array assignment")
      # `[[(` opens a test, not an array (Codex round 27 on PR #206).
      if (INW[k] && !QW[k] && W[k] == "[[") outside("a ( inside [[ ]] (quote the pattern, or test it otherwise)")
      # A function defined in a frame that reads a pipe: its body would
      # end the frame (Codex round 28 on PR #206).
      if (INW[k] && (inpiped(k) || inpipedframe(k))) nested("a function definition")
      # NAME() starts a function: the name is no command word, and the
      # body that follows ({ ...; }) is a command of its own (Codex
      # rounds 28 to 30 on PR #206).
      if (INW[k] && !QW[k] && NW[k] == 0 && two == "()" && W[k] ~ /^[A-Za-z_][A-Za-z0-9_-]*$/) { use("NAME() (a function)"); endword(); NW[k] = 0; CL[k] = 0; FNB[k] = 1; i += 2; continue }
      if (INW[k]) { use(W[k] ~ /=$/ ? "an array assignment" : "a ( inside a word"); pushcode("par", 0); i++; continue }     # an array
      # (`f ()` anywhere: the coordinator on PR #206.)
      # (`f ( )` too: Codex round 30 on PR #206.)
      if (NW[k] > 0) { outside("a ( after a word, as in NAME () or NAME ( ) (write NAME())"); endword(); pushcode("par", 0); i++; continue }
      if (FNB[k]) { FNB[k] = 0; outside("a function body other than { ...; }") }
      use("( ... ) (a subshell)")
      # A subshell in a pipeline, reading it or writing to it, is outside
      # the subset (the coordinator on PR #206).
      if (PIPED[k] || inpipedframe(k)) outside("a subshell in a pipeline")
      endword(); if (!CL[k]) CL[k] = FNR
      pushcode("par", inpiped(k)); SH[d] = 1; i++; continue
    }
    if (c == ")") {
      endword(); k = owner()                                 # so that a closing esac is seen
      if (CASE[k] > 0 && CS[k, CASE[k]] == "pat") { sep(")"); CS[k, CASE[k]] = "body"; i++; continue }   # a case pattern
      if (t == "cmd" || t == "par" || t == "pst") { x = (t == "par" && SH[d]); pop(); if (x) SUBX[owner()] = 1; i++; continue }
      sep(")"); i++; continue
    }
    if (c == "<" || c == ">") {
      # An output substitution reads a pipe of its own, from the command
      # (Codex round 7 on PR #206): no exemption around it covers it.
      # An input substitution inherits the stdin of its command, which may
      # be a pipe (Codex round 10 on PR #206): outside the subset there.
      # (In a command that reads the pipe itself too: Codex round 11.)
      if (two == "<(" && (inpiped(k) || inpipedframe(k))) nested("a process substitution")
      if (two == "<(" || two == ">(") { use(two "...)"); csubred(); addc("\001\006"); pushcode("pst", c == ">"); OSUB[d] = (c == ">"); if (c == ">") PST[d] = FNR; i += 2; continue }
      # A descriptor prefix (2>, 3<, {fd}<) is no word of the command, and
      # input to another descriptor than 0 leaves stdin on the pipe (#104).
      fd = ""
      # Not the operand of a redirection before it (2>&1</dev/null).
      if (RED[k] == "" && INW[k] && !QW[k] && (W[k] ~ /^[0-9]+$/ || W[k] ~ /^\{[A-Za-z_][A-Za-z_0-9]*\}$/)) { fd = W[k]; W[k] = ""; INW[k] = 0 }
      # (The word may close a group, `{ :; }</dev/zero`: the redirection
      # belongs to the enclosing frame; Codex round 42 on PR #206.)
      endword(); k = owner()
      # The subset: 2>, >&2, 2>&1, and input from a file, a word or a
      # here-document to stdin; no other descriptor, copy or close (1> and
      # 1>&2 are refused below as "a 1> redirection": Codex round 31).
      if (fd != "" && !(fd ~ /^[12]$/ && c == ">")) outside("a redirection of descriptor " fd)
      if (two == "<&" || two == "<>") outside("a " two " redirection")
      # Only the pairs >&2 and 2>&1 (Codex round 25 on PR #206).
      if (two == ">&" && !(((fd == "" || fd == "1") && match(substr(line, i + 2), /^2([ \t;|&<>()]|$)/)) || (fd == "2" && match(substr(line, i + 2), /^1([ \t;|&<>()]|$)/)))) outside("a >& redirection other than >&2 and 2>&1")
      # (A process substitution attached to it is part of its word, >&2<(x)
      # a file name: Codex round 42.)
      if (two == ">&" && substr(line, i + 3, 2) ~ /^[<>]\(/) outside("a >& redirection whose target word goes on")
      toin = (fd == "" || fd ~ /^0+$/)
      # A descriptor the command itself opens on other input than the pipe
      # (3<<<x, 3<file, 3<<EOF), which a later 0>&3 may make stdin.
      # Any later redirection of that descriptor rebinds it (3<&0 makes it a
      # copy of the pipe; Codex round 13 on PR #206).
      # (Not by a copy to itself, 3<&3: Codex round 16.)
      if (fd ~ /^[0-9]+$/ && !((two == "<&" || two == ">&") && match(substr(line, i + 2), /^[0-9]+([ \t;|&<>()]|$)/) && substr(line, i + 2, RLENGTH) + 0 == fd + 0)) gsub(" " (fd + 0) " ", " ", DFD[k])
      if (c == "<" && !toin && fd ~ /^[0-9]+$/ && two != "<&" && two != "<(") DFD[k] = DFD[k] " " (fd + 0) " "
      if (three == "<<<") { use("<<< (a here-string)"); RED[k] = "skip"; if (toin) SIN[k] = 1; i += 3; continue }
      if (two == "<<") {
        use("a here-document")
        if (three == "<<-") outside("a <<- here-document")
        HDCONT = 0; AMB = 0; HDX = 0; HDS0 = 0; i = hdword(line, i + (three == "<<-" ? 3 : 2))
        if (HDS0 && !HDX && !AMB && !HDCONT) outside("a here-document delimiter other than \047WORD\047")
        if (HDX) { outside("a here-document delimiter with a command substitution, a quote in an expansion, or one left open") }
        # A \u or \U escape above ASCII in the delimiter depends on the
        # locale Bash runs in (Codex round 10 on PR #206): the scan fails.
        if (AMB) { outside("a here-document delimiter with a non-ASCII escape") }
        # Not followed: the scan fails, as the document it ends is not known (#104).
        if (HDCONT) { outside("a here-document delimiter continued on the next line") }
        # One opened in a substitution while one of another frame is
        # pending is read first by Bash: not followed (Codex round 7 on PR #206).
        # (By the substitution each is in, not the group: Codex round 9.)
        hs = 0; for (x = d; x > 0; x--) if (T[x] ~ /^(cmd|bt|pst|pst2)$/) { hs = x; break }
        # One opened inside a substitution is outside the subset (the
        # ruling of the coordinator on PR #206): the scan fails.
        if (hs) { outside("a here-document opened inside a substitution") }
        nh++; HD[nh] = HDW; HDT[nh] = (three == "<<-"); HDQ[nh] = HDQW; HDD[nh] = d; HDS[nh] = hs
        if (toin) SIN[k] = 1
        continue
      }
      # <&N and 0>&N make descriptor N stdin (#104), which may be a copy
      # of the pipe (3>&0, 3</dev/stdin; Codex rounds 11 and 18 on PR #206):
      # only <&- and 0>&-, which close it, count as replacing it; any other
      # operand is taken to leave the pipe (0>&0, 0>& 0, 0>&"0", 0>&3).
      if (c == "<" && toin && two != "<&") { RSIN[k] = 1 + SIN[k]; SIN[k] = 1 }
      # Each copy rebinds: the last one into stdin decides (Codex round 15
      # on PR #206: 3>&0 4<<<x 0>&4 0>&3 reads the pipe again).
      if (two == "<&" || two == ">&") {
        # A whole literal operand only (30<&0 0<&3"0" copies 30: Codex round 16).
        v = ""; if (match(substr(line, i + 2), /^[0-9]+([ \t;|&<>()]|$)/)) v = substr(line, i + 2, RLENGTH) + 0
        if (toin && (two == "<&" || fd ~ /^0+$/)) {
          if (substr(line, i + 2) ~ /^-([^0-9A-Za-z_]|$)/) SIN[k] = 1
          # Any other descriptor is taken to be the pipe (Codex round 18:
          # 3</dev/stdin is the pipe again), conservatively.
          else if (v == "" || v != 0) SIN[k] = 0
        } else if (fd ~ /^[0-9]+$/ && v != "" && ((v == 0 && SIN[k]) || (v != 0 && index(DFD[k], " " v " ")))) DFD[k] = DFD[k] " " (fd + 0) " "
      }
      # (>| is outside it: Codex round 26 on PR #206.)
      if (two == ">|" || substr(line, i, 3) == ">>|") outside("a >| redirection")
      use(two == ">>" ? "a >> redirection" : (two == ">&" || two == "<&") ? "a " two " redirection" : "a " c " redirection")
      # (2>> as one form, which the subset lists: Codex round 33.)
      if (fd != "" && two == ">>") use("a " fd ">> redirection")
      else if (fd != "") use("a " fd c " redirection")
      RED[k] = "skip"; i++
      while (i <= n && index(">&|", substr(line, i, 1))) i++
      continue
    }
    # An unquoted glob character (WG, for the words of grep; Codex round 27).
    if (index("*?[", c)) UG[k] = 1
    # An unquoted tilde (UT: env A=~; Codex round 43 on PR #206).
    if (c == "~") UT[k] = 1
    # A brace expansion, a{b,c} or {1..3}, splits a word (Codex round 28
    # on PR #206): an unquoted , or .. after an unquoted { in a word.
    if (c == "{" && !(NW[k] == 0 && !INW[k] && (i == n || substr(line, i + 1, 1) ~ /[ \t]/))) UB[k] = 1
    if (UB[k] && (c == "," || two == ".." || (c == "." && substr(W[k], length(W[k]), 1) == "."))) outside("a brace expansion")
    addc(c); i++
  }
  t = T[d]
  # Also inside a quote (Codex round 15 on PR #206), and across a
  # continued line (round 18).
  if (nh > 0 && (join || t ~ /^(sq|dq|param|ansi|arith)$/)) { hs = 0; for (x = 1; x <= d; x++) if (T[x] ~ /^(cmd|bt|pst|pst2)$/) hs = 1
    if (hs) { outside("a here-document pending while a substitution is open across lines") } }
  if (join) return
  # A line end inside a substitution or quote within [[ ]] is one inside
  # it too (Codex round 26 on PR #206); the top frame is checked below,
  # once its last word, perhaps ]], has ended.
  for (x = 0; x < d; x++) if (code(T[x]) && DB[x]) { outside("a line end inside [[ ]]"); break }
  if (t == "sq" || t == "dq" || t == "param" || t == "ansi") { addc("\n"); return }
  if (t == "arith") return
  endword(); k = owner()
  if (DB[k]) outside("a line end inside [[ ]]")
  if (!CONT[k] && !DB[k]) sep("\n")
  # Pending here-documents are read after a newline of the frame that
  # opened them, not one inside a substitution still open (#104).
  if (nh > 0) {
    # Groups and subshells opened since do not delay it (`cat <<EOF | {`).
    # (Any substitution open, at any depth: one opened after a closed
    # group can take the depth of the group; Codex round 14 on PR #206.)
    hs = 0; for (x = 1; x <= d; x++) if (T[x] ~ /^(cmd|bt|pst|pst2)$/) hs = 1
    if (!hs) { inhd = 1; hi = 1; HJ = 0 }
    # A substitution still open across the line with a here-document
    # pending is outside the subset (Codex round 14 on PR #206): the
    # scan fails.
    else { outside("a here-document pending while a substitution is open across lines") }
  }
}
function beginfile() {
  fname = FILENAME; sub(/^\.\//, "", fname)
  d = 0; T[0] = "top"; reset(0); nf = 0; nh = 0; inhd = 0
  split("", EX); split("", EXP); split("", EXO); split("", src); split("", FPS); split("", FPC)
}
function endfile(   i, l, ex) {
  if (fname == "") return
  # No synthetic last line closes a here-document (#104: `cat <<\047\047`).
  if (!inhd) scanline("")
  # A pipeline or list that an operator leaves open, or a compound command
  # with no end (Codex round 39 on PR #206).
  if (d == 0 && !inhd && (CONT[0] || KW[0] > 0 || FNB[0])) { printf "pipefail-lint: %s: cannot scan: an unfinished %s at the end of the file\n", fname, (FNB[0] ? "function definition" : KW[0] > 0 ? "compound command" : "pipeline or list") > "/dev/stderr"; bad = 1 }
  if (d == 0 && !inhd) { endword(); sep("\n") }
  if (d > 0 || inhd) { printf "pipefail-lint: %s: cannot scan: an unterminated %s at the end of the file\n", fname, inhd ? "here-document" : "quote or substitution" > "/dev/stderr"; bad = 1 }
  for (i = 1; i <= nf; i++) {
    ex = 0
    for (l = FL[i]; l <= FE[i]; l++) if ((l in EX) && EX[l] <= FD[i] && (EXP[l] == FPS[i, EX[l]] || EXQ[l] == FPS[i, EX[l]] || EXP[l] == FPC[i, EX[l]] || EXQ[l] == FPC[i, EX[l]])) ex = 1
    # An exemption opening a group or subshell on the line the pipeline is
    # reported at (`{ # pipefail-ok: ...` of a producer), before any
    # command of it, exempts that pipeline as the line does (#104).
    if (!ex && (FL[i] in EX) && EX[FL[i]] > FD[i] && EXO[FL[i]] && EXOD[FL[i]] <= FD[i] && FPS[i, EXOD[FL[i]]] == EXOP[FL[i]]) ex = 1
    if (!ex) { printf "%s:%d: %s%s\n", fname, FL[i], (FK[i] != "" ? FK[i] ": " : ""), src[FL[i]]; found = 1 }
  }
  fname = ""
}
BEGIN {
  SURVEY = ENVIRON["PIPEFAIL_LINT_SURVEY"] != ""
  nal = split("! (negation)\n$((...))\n$(...)\n$NAME\n${...}\n& (a background command)\n&&\n( ... ) (a subshell)\n;\n;;\n<(...)\n<<< (a here-string)\nNAME() (a function)\n[[ ... ]]\na \"...\" string\na $\047...\047 string\na \047...\047 string\na ((...)) command\na 2> redirection\na 2>> redirection\na < redirection\na > redirection\na >& redirection\na >> redirection\na backslash escape\na comment\na continued line\na here-document\na pipe |\nan array assignment\ncase\nfor\nif\nwhile\n{ ...; } (a group)\n||", ALW, "\n"); for (oi = 1; oi <= nal; oi++) if (ALW[oi] != "") ALLOW[ALW[oi]] = 1
  RESERVED = "^(if|then|else|elif|fi|case|esac|for|select|while|until|do|done|in|function|time|coproc|[{}!]|\\[\\[|\\]\\])$"
  for (oi = 1; oi < 256; oi++) ORD[sprintf("%c", oi)] = oi
  # GNU grep 3 long options, for abbreviations (#104).
  ng = split("after-context basic-regexp before-context binary binary-files byte-offset color colour context count dereference-recursive devices directories exclude exclude-dir exclude-from extended-regexp file files-with-matches files-without-match fixed-strings group-separator help ignore-case include initial-tab invert-match label line-buffered line-number line-regexp max-count no-filename no-group-separator no-ignore-case no-messages null null-data only-matching perl-regexp quiet recursive regexp silent text version with-filename word-regexp", GLN, " ")
  for (i = 1; i <= ng; i++) { GLS[i] = "--" GLN[i]; GL["--" GLN[i]] = 1 }
}
FNR == 1 { endfile(); beginfile() }
# Keyword mode (set -k, set -o keyword, bash -k) moves assignment words
# out of the arguments, so a word x=y is no file operand: outside the
# subset, by the text of any line (Codex round 34 on PR #206).
{ src[FNR] = $0
  # (A shebang: -k, or -o keyword through env -S; Codex round 37.)
  if (FNR == 1 && $0 ~ /^#!/ && ($0 ~ /[ \t]-[A-Za-z]*k/ || $0 ~ /keyword/)) outside("keyword mode")
  scanline($0) }
END { endfile(); if (SURVEY) for (u in USED) printf "survey: %d %s\n", USED[u], u > "/dev/stderr"; exit bad ? 2 : (found ? 1 : 0) }
' "$@"
r=$?
case $r in
  0|1) exit $r ;;
  *) echo "pipefail-lint: the scan failed (awk exit $r)" >&2; exit 2 ;;
esac
