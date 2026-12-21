#!/usr/bin/env bash
# The lowering's proof reads its no-volatile-byte invariant (`InvAt.novol`,
# `IR.NoVolMem`: no block has a volatile byte) only where the invariant is
# established and kept (the files of `allowed` below). Every other site
# uses the access-level facts `VolAccAt` and `LocalNoVol`
# (VerifiedCC/Proof/Lower/VolAccess.lean), which `Rel.lean` derives from
# it, so that volatile part (c), c-2a-ii, can replace the invariant by
# changing those derivations only. A textual check over the code (not the
# comments) of every tracked .lean file: outside `allowed`, no
# `NoVolMem`, `noVolMem_…` or `novol_init_of` token, and no `.novol`
# projection but `SettingAt`'s (`hS.novol`, the programs' objects).
# Then self-test, on files in a scratch directory, that the check fails on
# a reintroduced use (in code, by each token) and passes on comments and
# on `hS.novol`. Run by scripts/audit.sh.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"

scan() {
  python3 -I - "$@" <<'EOF'
import re, sys
allowed = {
    "VerifiedCC/IR/Instr/Sem.lean",          # the definition
    "VerifiedCC/Proof/Lower/NoVol.lean",     # steps keep it
    "VerifiedCC/Proof/Lower/VolFree.lean",   # the startup memory has it
    "VerifiedCC/Proof/Lower/StmtAt.lean",    # the initial state's InvAt
    "VerifiedCC/Proof/Lower/Rel.lean",       # InvAt, and the facts of the sites from it
    "VerifiedCC/Proof/Lower/InvStep.lean",   # InvAt along C's steps
    "VerifiedCC/Proof/Lower/SimEnv.lean",    # InvAt across the environment's steps
    "VerifiedCC/Proof/Lower/SimRet.lean",    # InvAt across returns
}
base, files = sys.argv[1], sys.argv[2:]
token = re.compile(r"(?<![\w.'])(?:[\w.]*\.)?(NoVolMem\w*|noVolMem_\w*|novol_init_of)\b|(?<![\w'])(\w+)\.novol\b")
def code(src):
    # Remove block comments (nested) and line comments, keeping line numbers.
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and src.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            out.append("\n" if src[i] == "\n" else " "); i += 1; continue
        if src.startswith("--", i):
            j = src.find("\n", i); j = n if j < 0 else j
            out.append(" " * (j - i)); i = j; continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(src[i:j + 1]); i = j + 1; continue
        out.append(src[i]); i += 1
    return "".join(out)
bad = 0
for f in files:
    if f in allowed:
        continue
    try:
        src = open(f"{base}/{f}", encoding="utf-8").read()
    except OSError as e:
        print(f"check-novol-sites: cannot read {f}: {e}", file=sys.stderr); sys.exit(2)
    for ln, line in enumerate(code(src).split("\n"), 1):
        for m in token.finditer(line):
            if m.group(2) is not None and m.group(2) == "hS":
                continue
            print(f"check-novol-sites: {f}:{ln}: `{m.group(0)}` outside the invariant's files; "
                  "use VolAccAt or LocalNoVol (VolAccess.lean)", file=sys.stderr)
            bad = 1
sys.exit(bad)
EOF
}

status=0
mapfile -t files < <(git ls-files '*.lean') || { echo "check-novol-sites: cannot list files" >&2; exit 2; }
[ "${#files[@]}" -gt 0 ] || { echo "check-novol-sites: no Lean files found" >&2; exit 2; }
scan "$root" "${files[@]}"; r=$?
if [ $r -eq 0 ]; then echo "check-novol-sites: the sites use VolAccAt and LocalNoVol only"
else status=1; fi

# Self-test, in a scratch directory.
tmp=$(mktemp -d) || { echo "check-novol-sites: cannot make a scratch directory" >&2; exit 2; }
probe=VerifiedCC/Proof/Lower/Probe.lean
mkdir -p "$tmp/VerifiedCC/Proof/Lower" "$tmp/VerifiedCC/IR/Instr"
expect() { # expect STATUS TEXT: the probe holding TEXT gives STATUS
  printf '%s\n' "$2" > "$tmp/$probe"
  scan "$tmp" "$probe" 2>/dev/null; local got=$?
  if [ "$got" -ne "$1" ]; then
    echo "check-novol-sites: self-test FAIL: exit $got, not $1, on: $2" >&2; status=1
  fi
}
expect 1 'theorem t (h : NoVolMem m) : True := trivial'
expect 1 'theorem t (h : IR.NoVolMem m) : True := trivial'
expect 1 'example := (hnv.memEq hm).hit _ _ _ |>.trans noVolMem_loadV'
expect 1 'example := VerifiedCC.Proof.Lower.noVolMem_red'
expect 1 'example := novol_init_of hl'
expect 1 '  exact head_load hA hP henv.novol hg'
expect 1 '  exact (hinv.novol m rfl).hit _ _ _'
expect 0 '/-- Comes from `InvAt.novol` (`NoVolMem`), today. -/ theorem t : True := trivial -- NoVolMem'
expect 0 '  exact InvAt.star hS.units hS.objs hS.novol hst hinv'
expect 0 '  exact hinv.volAcc.star hrs'
# An allowed file is not checked.
printf '%s\n' 'def NoVolMem (m : Mem) : Prop := True' > "$tmp/VerifiedCC/IR/Instr/Sem.lean"
scan "$tmp" VerifiedCC/IR/Instr/Sem.lean 2>/dev/null \
  || { echo "check-novol-sites: self-test FAIL: an allowed file is refused" >&2; status=1; }
rm -r "$tmp"
[ $status -eq 0 ] && echo "check-novol-sites: self-test passed"
exit $status
