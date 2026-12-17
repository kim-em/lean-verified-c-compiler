#!/usr/bin/env bash
# Check the axioms of the main theorems listed in scripts/main-theorems.txt
# and scripts/main-proved.txt, and that each proved theorem of
# scripts/main-proved.txt has exactly its statement definition, applied to
# the compiler of scripts/main-compiler.txt, as its type, with the
# compiler's link to the driver (scripts/CheckStatementType.lean);
# self-test both checks on probe theorems so they can fail.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
status=0
# lake_exe_root NAME: the root module of the executable NAME of the
# lakefile ($lakefile), which must give it explicitly. Lake reads a
# lakefile.lean in preference to lakefile.toml, so one beside it is
# refused (PR #96's third review). No other executable may write the
# binary NAME (`exeName`; issue #110), and NAME's own output is NAME.
# The production lakefile is set here, not inherited from the environment
# (issue #110); only the self-test points it elsewhere.
lakefile=lakefile.toml
lake_exe_root() {
  if [ -e "$(dirname "$lakefile")/lakefile.lean" ]; then
    echo "there is a lakefile.lean beside $lakefile, which Lake would read instead" >&2; return 1
  fi
  python3 -I -c 'import sys, tomllib
cfg = tomllib.load(open(sys.argv[1], "rb"))
exes = cfg.get("lean_exe", [])
mine = [e for e in exes if e.get("name") == sys.argv[2]]
if len(mine) != 1 or not isinstance(mine[0].get("root"), str): sys.exit(1)
# Lake names a binary by exeName, else by the target name with each "."
# made "-" (`lean.cc` writes lean-cc).
out = lambda e: e.get("exeName", str(e.get("name", "")).replace(".", "-"))
outs = [out(e) for e in exes]
# Lake joins the name to the package binary directory, so a name with a
# path component (`./lean-cc`) could write the same file under another
# spelling: refused (Codex round 2 on PR #206).
bad = [o for o in outs if not isinstance(o, str) or o in ("", ".", "..") or "/" in o or "\\" in o]
if bad:
    print(f"an executable of {sys.argv[1]} names its binary {bad[0]!r}, with a path component; not supported", file=sys.stderr)
    sys.exit(1)
# Lake reads a target name as a Lean name, decoding escapes (`lean.«cc»`
# writes lean-cc): a name with a character other than letters, digits,
# _, ., - and + is refused (Codex round 5 on PR #206).
import re
odd = [str(e.get("name", "")) for e in exes if not re.fullmatch(r"[A-Za-z0-9_.+-]+", str(e.get("name", "")))]
if odd:
    print(f"an executable of {sys.argv[1]} is named {odd[0]!r}, which Lake decodes; not supported", file=sys.stderr)
    sys.exit(1)
if out(mine[0]) != sys.argv[2] or outs.count(sys.argv[2]) != 1:
    print(f"another executable of {sys.argv[1]} writes the binary {sys.argv[2]}, or it writes another", file=sys.stderr)
    sys.exit(1)
# The audit builds and loads the root module by name (`lake build +M`):
# a root another executable declares too is refused here, an early
# diagnostic (the TOML loader of Lake refuses the duplicate as well; Codex
# rounds 30 and 31 on PR #206).
root = mine[0]["root"]
if any(e is not mine[0] and e.get("root") == root for e in exes):
    print(f"another executable of {sys.argv[1]} has the root {root!r} too, so the audited module may be another; not supported", file=sys.stderr)
    sys.exit(1)
print(mine[0]["root"])' "$lakefile" "$1"
}
# read_compiler FILE: the compiler file's options for
# CheckStatementType (`c_args`), the driver's and the executable's modules
# (`c_mods`) and the driver theorem (`c_thms`, whose axioms are checked).
# Each key exactly once (PR #96's first review). The temporary file is
# removed on every return (fourth review).
read_compiler() {
  local c_tmp rc; c_tmp=$(mktemp) || return 2
  read_compiler_lines "$@"; rc=$?
  rm -f "$c_tmp"
  return $rc
}
read_compiler_lines() {
  local k a b seen=" "
  c_args=(); c_mods=(); c_thms=()
  while read -r k a b || [ -n "$k" ]; do
    case "$k" in ''|'#'*) continue ;; esac
    case "$seen" in *" $k "*) echo "$1: $k given twice" >&2; return 2 ;; esac
    seen="$seen$k "
    case "$k" in
      compiler|entry|forget) [ -n "$a" ] && [ -z "$b" ] || { echo "$1: malformed line: $k $a $b" >&2; return 2; }
        c_args+=("--$k=$a") ;;
      driver) [ -n "$b" ] && [ "${b#* }" = "$b" ] || { echo "$1: malformed line: $k $a $b" >&2; return 2; }
        c_mods+=("$a"); c_args+=("--driver=$b") ;;
      exe) [ -n "$b" ] && [ "${b#* }" = "$b" ] || { echo "$1: malformed line: $k $a $b" >&2; return 2; }
        # The executable's root module, from the lakefile (PR #96's second
        # review); the checked main is that module's unqualified `main`
        # (third review).
        local lr lerr
        if ! lr=$(lake_exe_root "$a" 2>"$c_tmp"); then
          lerr=$(cat "$c_tmp")
          echo "$1: the lakefile ${lakefile} gives no root of the executable $a${lerr:+ ($lerr)}" >&2; return 2
        fi
        [ "$lr" = "$b" ] || { echo "$1: the executable $a's root is $lr (${lakefile}), not $b" >&2; return 2; }
        c_mods+=("$b"); c_args+=("--exe-module=$b") ;;
      driver-eq|emit-eq) [ -n "$b" ] || { echo "$1: malformed line: $k $a $b" >&2; return 2; }
        c_thms+=("$a"); c_args+=("--$k=$a" "--${k%-eq}-stmt=$b") ;;
      emit|emit-path) [ -n "$a" ] && [ -z "$b" ] || { echo "$1: malformed line: $k $a $b" >&2; return 2; }
        c_args+=("--$k=$a") ;;
      pipeline|data|allow) [ -n "$a" ] || { echo "$1: malformed line: $k" >&2; return 2; }
        c_args+=("--$k=$(echo $a $b | tr ' ' ,)") ;;
      *) echo "$1: unknown key: $k" >&2; return 2 ;;
    esac
  done < "$1"
  for k in compiler entry forget driver driver-eq emit emit-eq emit-path exe pipeline; do
    case "$seen" in *" $k "*) ;; *) echo "$1: no $k line" >&2; return 2 ;; esac
  done
}
# lean_run SCRIPT ARGS...: run a Lean script in Lake's environment, with
# the probes' library first on the search path in the self-test.
lean_run() {
  lake env sh -c 'LEAN_PATH="${1:+$1:}$LEAN_PATH"; export LEAN_PATH; shift; exec lean --run "$@"' sh "${probe_lib-}" "$@"
}
# check_lists THEOREMS PROVED [COMPILER]: the axioms of every theorem of
# both lists, and the statement type of each theorem of PROVED (of the
# compiler named by COMPILER, if given). Exit 2 if the modules do not
# build.
check_lists() {
  local names=() mods=() stmt_args=() rc=0
  c_args=(); c_mods=(); c_thms=()
  if [ -n "${3-}" ]; then read_compiler "$3" || return 2; fi
  mt_list=$1 mt_stmt=0; . scripts/main-theorems.sh
  names+=("${mt_names[@]}"); mods+=("${mt_mods[@]}")
  mt_list=$2 mt_stmt=1; . scripts/main-theorems.sh
  names+=("${mt_names[@]}" "${c_thms[@]}")
  for m in "${mt_mods[@]}" "${c_mods[@]}"; do case " ${mods[*]} " in *" $m "*) ;; *) mods+=("$m") ;; esac; done
  for i in "${!mt_names[@]}"; do stmt_args+=("${mt_names[$i]}" "${mt_stmts[$i]}"); done
  [ "${#names[@]}" -gt 0 ] || { echo "check-axioms: $1 and $2 list no theorem" >&2; return 2; }
  # With `probe_lib` (the self-test), the modules are probes compiled
  # there, outside the checkout, and not lake targets.
  if [ -z "${probe_lib-}" ]; then
    # As modules (`+M`): a bare name is read as a target first, so a
    # library named like a module could be built instead (issue #110).
    LAKE_RESTORE_ARTIFACTS=true lake build "${mods[@]/#/+}" >/dev/null 2>&1 || { echo "check-axioms: the main theorems' modules do not build" >&2; return 2; }
  fi
  local modules; modules=$(IFS=,; echo "${mods[*]}")
  lean_run scripts/CheckAxioms.lean "$modules" "${names[@]}" || rc=1
  if [ "${#stmt_args[@]}" -gt 0 ]; then
    lean_run scripts/CheckStatementType.lean "$modules" "${c_args[@]}" "${stmt_args[@]}" || rc=1
  fi
  return $rc
}
# cross_check PROVED STATEMENTS UNPROVED (PR 21's second review): the
# proved list is not empty; every proved row's statement is listed in
# STATEMENTS (so statement-deps.sh tracks the statement proved); every
# statement of STATEMENTS has a proved theorem or is listed in UNPROVED
# (intentionally unproved, and then not proved). No Lean is run.
cross_check() {
  local proved=() stmts=() unproved=() rc=0 x
  mt_list=$1 mt_stmt=1; . scripts/main-theorems.sh
  proved=("${mt_stmts[@]}")
  mt_list=$2 mt_stmt=0; . scripts/main-theorems.sh
  stmts=("${mt_names[@]}")
  mt_list=$3 mt_stmt=0; . scripts/main-theorems.sh
  unproved=("${mt_names[@]}")
  mt_stmt=0
  [ "${#proved[@]}" -gt 0 ] || { echo "check-axioms: $1 lists no proved theorem" >&2; return 1; }
  for x in "${proved[@]}"; do
    case " ${stmts[*]} " in *" $x "*) ;; *) echo "check-axioms: $1 proves $x, which $2 does not list (statement-deps.sh would not track it)" >&2; rc=1 ;; esac
    case " ${unproved[*]} " in *" $x "*) echo "check-axioms: $x is proved ($1) but listed as unproved in $3" >&2; rc=1 ;; esac
  done
  for x in "${stmts[@]}"; do
    case " ${proved[*]} ${unproved[*]} " in *" $x "*) ;; *) echo "check-axioms: the statement $x ($2) has no proved theorem in $1 and is not listed as unproved in $3" >&2; rc=1 ;; esac
  done
  for x in "${unproved[@]}"; do
    case " ${stmts[*]} " in *" $x "*) ;; *) echo "check-axioms: $3 lists $x, which $2 does not list" >&2; rc=1 ;; esac
  done
  return $rc
}
cross_check scripts/main-proved.txt scripts/main-statements.txt scripts/main-unproved.txt || status=1
check_lists scripts/main-theorems.txt scripts/main-proved.txt scripts/main-compiler.txt; rc=$?
[ $rc -eq 2 ] && exit 2
[ $rc -eq 0 ] || status=1
# Self-test, in a private scratch directory (PR #96's third review): the
# probes are compiled there with `lean -o` (not lake targets of the
# checkout), and the self-test's lakefile is there too.
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
probe_lib=$scratch/lib
mkdir -p "$scratch/src/AxiomProbeExe" "$probe_lib/AxiomProbeExe" "$probe_lib/Lake"
cat > "$scratch/src/AxiomProbe.lean" <<'LEAN'
theorem probeGood (p : Prop) : p ∨ ¬p := Classical.em p
axiom probeAx : 1 = 2
theorem probeBad : 1 = 2 := probeAx
-- From v4.38.0-rc1 `native_decide` needs `trustEvalAsAxioms`; its proof
-- rests on a generated, non-standard axiom
-- (probeNative._native.native_decide.ax_1_1).
set_option trustEvalAsAxioms true in
theorem probeNative : 2 + 2 = 4 := by native_decide
def probeStmt : Prop := 1 = 1
theorem probeExact : probeStmt := rfl
theorem probeWeak : 1 = 1 := rfl
def probeStmtBad : Prop := 1 = 2
theorem probeAxStmt : probeStmtBad := probeAx
def probeNotProp : Nat := 0
def probeEntry (o p : Nat) : Except String Nat := .ok (o + p)
def probeForget (n : Nat) : Int := n
def probeCompiler (o p : Nat) : Except String Int := (probeEntry o p).map probeForget
def probeCompilerBad (o p : Nat) : Except String Int := (probeEntry p o).map probeForget
def probeCheck (n : Nat) : Except String Unit := if n = 0 then .error "zero" else .ok ()
def probeCStmt (c : Nat → Nat → Except String Int) : Prop := c 0 0 = c 0 0
theorem probeCExact : probeCStmt probeCompiler := rfl
theorem probeCOther : probeCStmt probeCompilerBad := rfl
LEAN
# The driver and its functions, outside the probe's "pipeline" module
# (AxiomProbe).
cat > "$scratch/src/AxiomProbeDrv.lean" <<'LEAN'
import AxiomProbe
def probeDriver (n : Nat) : Except String Nat := probeEntry n n
theorem probeDriver_eq (n : Nat) : probeDriver n = probeEntry n n := rfl
theorem probeDriver_eqWeak (n : Nat) : (probeDriver n).isOk = (probeEntry n n).isOk := rfl
/-- Mentions the entry point, returns something else (PR #96's first review). -/
def probeDriverMention (n : Nat) : Except String Nat := match probeEntry n n with | _ => .ok n
theorem probeDriverMention_eq (n : Nat) : probeDriverMention n = .ok n := rfl
theorem probeOther_eq (n : Nat) : probeEntry n n = probeEntry n n := rfl
theorem probeDriverAx_eq (n : Nat) : probeDriverMention n = probeEntry n n := absurd probeAx (by decide)
-- PR #96's second review: an impossible hypothesis, an unused `let`,
-- arguments not forwarded.
theorem probeDriver_hyp (n : Nat) (_h : n = n + 1) : probeDriver n = probeEntry n n := rfl
theorem probeDriver_let (n : Nat) : let _k := 0; probeDriver n = probeEntry n n := rfl
theorem probeDriver_const (_n : Nat) : probeDriver 0 = probeEntry 0 0 := rfl
-- The emission: the object and its text.
def probeEmit (n : Nat) : Except String (Nat × String) := (probeDriver n).map fun o => (o, toString o)
theorem probeEmit_eq (n : Nat) : probeEmit n = Except.map (fun (o : Nat) => (o, toString o)) (probeDriver n) := rfl
def probeEmitMention (n : Nat) : Except String (Nat × String) := (probeDriverMention n).map fun o => (o, toString o)
theorem probeEmitMention_eq (n : Nat) :
    probeEmitMention n = Except.map (fun (o : Nat) => (o, toString o)) (probeDriverMention n) := rfl
def probeToAsm (n : Nat) : IO String := match probeEmit n with | .ok (_, s) => pure s | .error e => pure e
def probeToAsmMention (n : Nat) : IO String := match probeEmitMention n with | .ok (_, s) => pure s | .error e => pure e
def probeToAsmNone (_n : Nat) : IO String := do
  IO.println (repr (probeDriver 1).toOption); pure "mov $0, %eax"
/-- The verified call on an auxiliary path, the text from elsewhere (PR
#96's second review): a reference check cannot tell (docs/TRUST.md). -/
def probeToAsmAside (n : Nat) : IO String := do
  IO.println (repr (probeEmit n).toOption.isSome); pure "mov $0, %eax"
def probeMain : IO Unit := do
  if (probeCheck 1).toBool then IO.println (← probeToAsm 1)
def probeMainMention : IO Unit := do IO.println (← probeToAsmMention 1)
def probeMainNone : IO Unit := IO.println "no compile"
def probeMainNoEmit : IO Unit := do IO.println (← probeToAsmNone 1)
def probeMainAside : IO Unit := do IO.println (← probeToAsmAside 1)
def probeMainBypass : IO Unit := do
  IO.println (← probeToAsm 1); IO.println (repr (probeEntry 2 2).toOption)
partial def probeLoop (n : Nat) : IO Unit := do
  if n = 0 then IO.println (← probeToAsm 1)
  else IO.println (repr (probeEntry n n).toOption); probeLoop (n - 1)
def probeMainLoop : IO Unit := probeLoop 3
LEAN
# Issue #110: a module initialiser of the executable that runs the entry
# point before main.
cat > "$scratch/src/AxiomProbeInit.lean" <<'LEAN'
import AxiomProbeDrv
initialize probeInitRun : Nat ← pure ((probeEntry 1 1).toOption.getD 0)
def main : IO Unit := probeMain
LEAN
# An initialiser reached after Lean's imports: the walk takes the last
# import first, so with this one listed before Lean it walks Lean's modules
# first, and still reaches it however many modules they share (Codex
# rounds 2 and 3 on PR #206).
cat > "$scratch/src/AxiomProbeInitLate.lean" <<'LEAN'
import AxiomProbeDrv
initialize probeLateInitRun : Nat ← pure ((probeEntry 1 1).toOption.getD 0)
LEAN
# A module of the project's under a toolchain prefix (Lake.; Lean.
# would hide the toolchain's own Lean from the probe build), whose
# initialiser is audited all the same (Codex round 4 on PR #206).
mkdir -p "$scratch/src/Lake"
cat > "$scratch/src/Lake/AxiomProbeShadow.lean" <<'LEAN'
import AxiomProbeDrv
initialize probeShadowRun : Nat ← pure ((probeEntry 1 1).toOption.getD 0)
LEAN
# An unsafe opaque value, computed at startup (Codex round 6 on PR #206).
cat > "$scratch/src/AxiomProbeOpaque.lean" <<'LEAN'
import AxiomProbeDrv
unsafe opaque probeOpaqueRun : Nat := (probeEntry 1 1).toOption.getD 0
LEAN
printf 'import AxiomProbeOpaque\ndef main : IO Unit := probeMain\n' > "$scratch/src/AxiomProbeExe/Opaque.lean"
# An anonymous builtin_initialize action (Codex round 5 on PR #206).
cat > "$scratch/src/AxiomProbeBuiltin.lean" <<'LEAN'
import AxiomProbeDrv
builtin_initialize do
  if (probeEntry 1 1).toOption.getD 0 == 7 then IO.println "seven"
LEAN
printf 'import AxiomProbeBuiltin\ndef main : IO Unit := probeMain\n' > "$scratch/src/AxiomProbeExe/Builtin.lean"
# A closed unsafe definition, which the module's initialiser computes at
# startup (Codex round 4 on PR #206).
# A closed unsafe function of an abbreviated function type, declared
# first, is no root: the refusal names probeUnsafeRun (Codex round 5).
cat > "$scratch/src/AxiomProbeUnsafe.lean" <<'LEAN'
import AxiomProbeDrv
abbrev ProbeUnary := Nat → Nat
unsafe def probeUnsafeFn : ProbeUnary := fun n => (probeEntry n 1).toOption.getD 0
unsafe def probeUnsafeLetFn : let T := Nat; T → T := fun n => (probeEntry n 1).toOption.getD 0
unsafe def probeUnsafeRun : Nat := unsafeBaseIO (pure ((probeEntry 1 1).toOption.getD 0))
LEAN
printf 'import AxiomProbeUnsafe\ndef main : IO Unit := probeMain\n' > "$scratch/src/AxiomProbeExe/Unsafe.lean"
printf 'import Lake.AxiomProbeShadow\ndef main : IO Unit := probeMain\n' > "$scratch/src/AxiomProbeExe/Shadow.lean"
printf 'import AxiomProbeInitLate\nimport Lean\ndef main : IO Unit := probeMain\n' > "$scratch/src/AxiomProbeExe/LateInit.lean"
# An initialiser that reaches the compiler only through the driver, not
# the emission path: accepted (Codex round 39 on PR #206).
cat > "$scratch/src/AxiomProbeInitOk.lean" <<'LEAN'
import AxiomProbeDrv
initialize probeInitOkRun : Nat ← pure ((probeDriver 1).toOption.getD 0)
LEAN
printf 'import AxiomProbeInitOk\ndef main : IO Unit := probeMain\n' > "$scratch/src/AxiomProbeExe/InitOk.lean"
# A proof-only module's initialiser, which the executable does not run.
cat > "$scratch/src/AxiomProbeProofInit.lean" <<'LEAN'
import AxiomProbe
import AxiomProbeDrv
initialize probeProofInitRun : Nat ← pure ((probeEntry 1 1).toOption.getD 0)
theorem probeInitExact : probeCStmt probeCompiler := probeCExact
LEAN
# One executable root per scenario, each with Lean's unqualified `main`
# (the check reads no other; PR #96's third review). Decoy: a helper of
# the same module runs the compiler as it should, `main` does not.
for x in Main Mention None NoEmit Aside Bypass Loop; do
  printf 'import AxiomProbeDrv\ndef main : IO Unit := probeMain%s\n' "${x/#Main/}" > "$scratch/src/AxiomProbeExe/$x.lean"
done
printf 'import AxiomProbeDrv\ndef helper : IO Unit := probeMain\ndef main : IO Unit := probeMainNone\n' \
  > "$scratch/src/AxiomProbeExe/Decoy.lean"
probe_build() { # MODULE
  local f=${1//.//}
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" exec lean --root="$4" -o "$2.olean" "$3"' sh \
    "$probe_lib" "$probe_lib/$f" "$scratch/src/$f.lean" "$scratch/src"
}
for m in AxiomProbe AxiomProbeDrv AxiomProbeInit AxiomProbeInitLate Lake.AxiomProbeShadow AxiomProbeUnsafe AxiomProbeBuiltin AxiomProbeOpaque AxiomProbeProofInit AxiomProbeInitOk AxiomProbeExe.InitOk AxiomProbeExe.LateInit AxiomProbeExe.Shadow AxiomProbeExe.Unsafe AxiomProbeExe.Builtin AxiomProbeExe.Opaque AxiomProbeExe.Main AxiomProbeExe.Mention AxiomProbeExe.None AxiomProbeExe.NoEmit \
    AxiomProbeExe.Aside AxiomProbeExe.Bypass AxiomProbeExe.Loop AxiomProbeExe.Decoy; do
  probe_build $m >"$scratch/build.log" 2>&1 || { echo "check-axioms selftest: probe $m did not build: $(head -5 "$scratch/build.log")"; exit 1; }
done
lean_run scripts/CheckAxioms.lean AxiomProbe probeGood >/dev/null \
  && echo "PASS check-axioms accepts standard axioms" || { echo "FAIL check-axioms rejected probeGood"; status=1; }
for bad in probeBad probeNative probeMissing; do
  lean_run scripts/CheckAxioms.lean AxiomProbe $bad >/dev/null 2>&1 \
    && { echo "FAIL check-axioms accepted $bad"; status=1; } || echo "PASS check-axioms rejects $bad"
done
# The probes' executables, for the lakefile check of the exe line.
mkdir -p "$scratch/lake"
lakefile=$scratch/lake/lakefile.toml
{ for x in Main Mention None NoEmit Aside Bypass Loop Decoy LateInit Shadow Unsafe Builtin Opaque InitOk; do
    printf '[[lean_exe]]\nname = "probe-%s"\nroot = "AxiomProbeExe.%s"\n\n' "$(tr '[:upper:]' '[:lower:]' <<<"$x")" "$x"
  done
  printf '[[lean_exe]]\nname = "probe-drv"\nroot = "AxiomProbeDrv"\n\n[[lean_exe]]\nname = "probe-init"\nroot = "AxiomProbeInit"\n\n[[lean_exe]]\nname = "probe-noroot"\n'
} > "$lakefile"
# The lists: a listed proved theorem with a non-standard axiom, or whose
# type is not syntactically its statement, fails the check.
printf 'AxiomProbe probeGood\n' > "$scratch/theorems.txt"
# selftest_list DESCRIPTION accept|reject REASON PROVED [COMPILER]: a
# refusal must be for REASON (an extended regex that its first
# diagnostic must match; PR #96's second review), which is shown.
selftest_list() {
  printf '%s\n' "$4" > "$scratch/proved.txt"
  local cf= out why= r
  if [ -n "${5-}" ]; then printf '%b' "$5" > "$scratch/compiler.txt"; cf=$scratch/compiler.txt; fi
  if out=$(check_lists "$scratch/theorems.txt" "$scratch/proved.txt" $cf 2>&1); then r=accept; else r=reject
    why=$(grep -E 'check-statement-type:|check-axioms:|compiler.txt:|FAIL' <<<"$out" | head -1 | sed "s|$scratch/||g")
  fi
  if [ $r = "$2" ] && { [ $r = accept ] || grep -qE -- "$3" <<<"$why"; }; then
    echo "PASS check-axioms selftest: $1${why:+ [$why]}"
  else echo "FAIL check-axioms selftest: $1 (got $r, want $2${3:+ for '$3'})${why:+ [$why]}"; status=1; fi
}
selftest_list "a proved theorem of its statement is accepted" accept '' "AxiomProbe probeExact probeStmt"
selftest_list "a listed proved theorem with a non-standard axiom is refused" reject 'non-standard axiom probeAx' \
  "AxiomProbe probeAxStmt probeStmtBad"
selftest_list "a proved theorem whose type is not its statement constant is refused" reject 'the type of probeWeak is not probeStmt' \
  "AxiomProbe probeWeak probeStmt"
selftest_list "a proved theorem of another statement is refused" reject 'the type of probeExact is not probeStmtBad' \
  "AxiomProbe probeExact probeStmtBad"
selftest_list "a statement that is not a Prop is refused" reject 'probeNotProp is not a definition of a Prop' \
  "AxiomProbe probeExact probeNotProp"
pc='compiler probeCompiler
entry probeEntry
forget probeForget
driver AxiomProbeDrv probeDriver
driver-eq probeDriver_eq ∀ (n : Nat), probeDriver n = probeEntry n n
emit probeEmit
emit-eq probeEmit_eq ∀ (n : Nat), probeEmit n = Except.map (fun (o : Nat) => (o, toString o)) (probeDriver n)
emit-path probeToAsm
exe probe-main AxiomProbeExe.Main
pipeline AxiomProbe
allow probeCheck
'
ok='AxiomProbe probeCExact probeCStmt'
# set_line KEY VALUE: $pc with the line of KEY replaced.
set_line() { local k=$1; shift; sed "s|^$k .*|$k $*|" <<<"$pc"; }
selftest_list "a proved theorem of its statement of the compiler is accepted" accept '' "$ok" "$pc"
selftest_list "a proved theorem of its statement of another compiler is refused" reject \
  'the type of probeCOther is not probeCStmt probeCompiler' "AxiomProbe probeCOther probeCStmt" "$pc"
selftest_list "a statement that is no predicate of a compiler is refused" reject \
  'probeStmt is not a definition of a predicate of a compiler' "AxiomProbe probeExact probeStmt" "$pc"
selftest_list "a compiler that is not exactly its entry point, forgotten, is refused" reject \
  'probeCompilerBad is not exactly' "AxiomProbe probeCOther probeCStmt" "$(set_line compiler probeCompilerBad)"
# The driver's equation (PR #96's first and second reviews).
selftest_list "a driver theorem whose type is not the committed statement is refused" reject \
  'the type of probeDriver_eqWeak is not the statement' "$ok" "$(set_line driver-eq 'probeDriver_eqWeak ∀ (n : Nat), probeDriver n = probeEntry n n')"
mention() { set_line driver AxiomProbeDrv probeDriverMention | sed "s|^driver-eq .*|driver-eq $1|; s|^emit .*|emit probeEmitMention|; s|^emit-eq .*|emit-eq probeEmitMention_eq ∀ (n : Nat), probeEmitMention n = Except.map (fun (o : Nat) => (o, toString o)) (probeDriverMention n)|; s|^emit-path .*|emit-path probeToAsmMention|; s|^exe .*|exe probe-mention AxiomProbeExe.Mention|"; }
selftest_list "a driver statement whose right side is not the entry point's result is refused" reject \
  'statement of what the driver computes is not of the committed shape: its right side is not probeEntry' "$ok" \
  "$(mention 'probeDriverMention_eq ∀ (n : Nat), probeDriverMention n = .ok n')"
selftest_list "a driver that mentions the entry point but returns another result is refused" reject \
  'the type of probeDriverMention_eq is not the statement' "$ok" \
  "$(mention 'probeDriverMention_eq ∀ (n : Nat), probeDriverMention n = probeEntry n n')"
selftest_list "a driver theorem proved with a non-standard axiom is refused" reject 'non-standard axiom probeAx' "$ok" \
  "$(mention 'probeDriverAx_eq ∀ (n : Nat), probeDriverMention n = probeEntry n n')"
selftest_list "a driver statement whose left side is not the driver is refused" reject \
  'its left side is not probeDriver applied' "$ok" "$(set_line driver-eq 'probeOther_eq ∀ (n : Nat), probeEntry n n = probeEntry n n')"
selftest_list "a driver statement with an impossible hypothesis is refused" reject 'it has a hypothesis' "$ok" \
  "$(set_line driver-eq 'probeDriver_hyp ∀ (n : Nat), n = n + 1 → probeDriver n = probeEntry n n')"
selftest_list "a driver statement with an unused let is refused" reject 'it has a `let`' "$ok" \
  "$(set_line driver-eq 'probeDriver_let ∀ (n : Nat), let _k := 0; probeDriver n = probeEntry n n')"
selftest_list "a driver statement that does not forward its arguments is refused" reject \
  'its left side is not probeDriver applied to exactly its arguments' "$ok" \
  "$(set_line driver-eq 'probeDriver_const ∀ (_n : Nat), probeDriver 0 = probeEntry 0 0')"
selftest_list "a missing driver theorem is refused" reject 'probeDriver_none' "$ok" \
  "$(set_line driver-eq 'probeDriver_none ∀ (n : Nat), probeDriver n = probeEntry n n')"
selftest_list "an emission statement about another function is refused" reject \
  'statement of what the driver emits is not of the committed shape: its right side is not probeDriver' "$ok" \
  "$(set_line emit-eq 'probeEmit_eq ∀ (n : Nat), probeEmit n = Except.map (fun (o : Nat) => (o, toString o)) (probeEntry n n)')"
# The executable reaches the compiler only through the driver, and its
# emission path through the emission.
selftest_list "an executable that runs the entry point besides the driver is refused" reject \
  'other than through probeDriver: main → probeMainBypass → probeEntry' "$ok" "$(set_line exe probe-bypass AxiomProbeExe.Bypass)"
selftest_list "an executable that runs the entry point outside the pipeline's modules is refused" reject \
  'other than through probeDriver: main → probeMainBypass → probeEntry' "$ok" \
  "$(set_line exe probe-bypass AxiomProbeExe.Bypass | sed 's|^pipeline .*|pipeline AxiomProbeElsewhere|')"
selftest_list "an executable whose module initialiser runs the entry point is refused" reject \
  'a module initialiser reaches the compiler other than through probeDriver: .*probeEntry' "$ok" \
  "$(set_line exe probe-init AxiomProbeInit)"
selftest_list "an initialiser in an import after Lean's, which shares many modules, is refused" reject \
  'a module initialiser reaches the compiler other than through probeDriver: .*probeEntry' "$ok" \
  "$(set_line exe probe-lateinit AxiomProbeExe.LateInit)"
selftest_list "an initialiser of a project module named under Lake. is refused" reject \
  'a module initialiser reaches the compiler other than through probeDriver: .*probeEntry' "$ok" \
  "$(set_line exe probe-shadow AxiomProbeExe.Shadow)"
selftest_list "an executable whose anonymous builtin_initialize action runs the entry point is refused" reject \
  'a module initialiser reaches the compiler other than through probeDriver: .*probeEntry' "$ok" \
  "$(set_line exe probe-builtin AxiomProbeExe.Builtin)"
selftest_list "an executable importing an unsafe opaque value that runs the entry point is refused" reject \
  'a module initialiser reaches the compiler other than through probeDriver: probeOpaqueRun.*probeEntry' "$ok" \
  "$(set_line exe probe-opaque AxiomProbeExe.Opaque)"
selftest_list "an executable importing a closed unsafe definition that runs the entry point is refused" reject \
  'a module initialiser reaches the compiler other than through probeDriver: probeUnsafeRun.*probeEntry' "$ok" \
  "$(set_line exe probe-unsafe AxiomProbeExe.Unsafe)"
selftest_list "an executable whose module initialiser reaches the compiler only through the driver is accepted" accept '' \
  "$ok" "$(set_line exe probe-initok AxiomProbeExe.InitOk)"
selftest_list "a proof-only module's initialiser, which the executable does not import, is accepted" accept '' \
  "AxiomProbeProofInit probeInitExact probeCStmt" "$pc"
selftest_list "an executable whose partial def runs the entry point is refused" reject \
  'probeLoop._unsafe_rec → probeEntry' "$ok" "$(set_line exe probe-loop AxiomProbeExe.Loop)"
selftest_list "an executable that never reaches the driver is refused" reject 'executable.s main does not reach probeDriver' "$ok" \
  "$(set_line exe probe-none AxiomProbeExe.None)"
selftest_list "an executable that runs a check not allowed is refused" reject 'probeMain → probeCheck' "$ok" "$(grep -v '^allow ' <<<"$pc")"
selftest_list "an emission path that does not reach the emission is refused" reject 'probeToAsmNone does not reach probeEmit' "$ok" \
  "$(set_line emit-path probeToAsmNone | sed 's|^exe .*|exe probe-noemit AxiomProbeExe.NoEmit|')"
selftest_list "an executable that does not reach the emission path is refused" reject 'executable.s main does not reach the emission path probeToAsmNone' "$ok" \
  "$(set_line emit-path probeToAsmNone)"
# PR #96's second review, (c): the verified call on an auxiliary path and
# the text from elsewhere is NOT caught by a reference check (it sees no
# data flow): what compileToAsm writes is trusted (docs/TRUST.md). This
# pins the limitation, so that it stays documented.
selftest_list "KNOWN GAP: an emission path that runs the emission aside and writes other text is not caught" accept '' "$ok" \
  "$(set_line emit-path probeToAsmAside | sed 's|^exe .*|exe probe-aside AxiomProbeExe.Aside|')"
selftest_list "the pipeline's data modules are exempt" accept '' "$ok" "${pc/allow probeCheck/data AxiomProbe}"
selftest_list "a pipeline line with no module is refused" reject 'the pipeline names no module' "$ok" "$(set_line pipeline ,)"
# The executable's root module, from the lakefile (PR #96's second review).
selftest_list "an exe line whose module is not the lakefile's root is refused" reject 'probe-main.s root is AxiomProbeExe.Main' "$ok" \
  "$(set_line exe probe-main AxiomProbeExe.Decoy)"
selftest_list "a root module without main is refused" reject 'the executable.s main is not a constant' "$ok" \
  "$(set_line exe probe-drv AxiomProbeDrv)"
selftest_list "a decoy: main of the root does not compile, a helper of the same module does, is refused" reject \
  'the executable.s main does not reach probeDriver' "$ok" "$(set_line exe probe-decoy AxiomProbeExe.Decoy)"
selftest_list "an executable without an explicit root is refused" reject 'gives no root of the executable probe-noroot' "$ok" \
  "$(set_line exe probe-noroot AxiomProbeExe.Main)"
selftest_list "an executable the lakefile does not have is refused" reject 'gives no root of the executable probe-gone' "$ok" \
  "$(set_line exe probe-gone AxiomProbeExe.Main)"
# Issue #110: another executable writing the same binary.
cp "$lakefile" "$scratch/lake/lakefile.orig"
printf '[[lean_exe]]\nname = "probe-twin"\nexeName = "probe-main"\nroot = "AxiomProbeExe.Bypass"\n' >> "$lakefile"
selftest_list "a second executable writing the same binary is refused" reject 'another executable .* writes the binary probe-main' "$ok" "$pc"
cp "$scratch/lake/lakefile.orig" "$lakefile"
# A second executable with the same root, which `lake build +M` may
# resolve instead (Codex round 30 on PR #206).
printf '[[lean_exe]]\nname = "probe-sameroot"\nroot = "AxiomProbeExe.Main"\nsrcDir = "other"\n' >> "$lakefile"
selftest_list "a second executable with the same root is refused" reject 'has the root .AxiomProbeExe.Main. too' "$ok" "$pc"
cp "$scratch/lake/lakefile.orig" "$lakefile"
# Also by Lake's default name: `probe.main` writes probe-main.
printf '[[lean_exe]]\nname = "probe.main"\nroot = "AxiomProbeExe.Bypass"\n' >> "$lakefile"
selftest_list "a second executable whose default name writes the same binary is refused" reject 'another executable .* writes the binary probe-main' "$ok" "$pc"
cp "$scratch/lake/lakefile.orig" "$lakefile"
# And by a path spelling of it: `./probe-main`.
printf '[[lean_exe]]\nname = "probe-alias"\nexeName = "./probe-main"\nroot = "AxiomProbeExe.Bypass"\n' >> "$lakefile"
selftest_list "a second executable naming the binary through a path is refused" reject "names its binary './probe-main', with a path component" "$ok" "$pc"
cp "$scratch/lake/lakefile.orig" "$lakefile"
# And by an escaped name Lake decodes: `probe.«main»` writes probe-main
# (Codex round 5 on PR #206).
printf '[[lean_exe]]\nname = "probe.\302\253main\302\273"\nroot = "AxiomProbeExe.Bypass"\n' >> "$lakefile"
selftest_list "a second executable whose escaped name writes the same binary is refused" reject "is named 'probe.«main»', which Lake decodes" "$ok" "$pc"
cp "$scratch/lake/lakefile.orig" "$lakefile"
# A lakefile.lean beside lakefile.toml, which Lake would read instead (PR
# #96's third review).
printf 'import Lake\nopen Lake DSL\npackage probe\nlean_exe «probe-main» where root := `AxiomProbeDrv\n' > "$scratch/lake/lakefile.lean"
selftest_list "a lakefile.lean beside lakefile.toml is refused" reject 'lakefile.lean beside' "$ok" "$pc"
rm -f "$scratch/lake/lakefile.lean"
# Malformed compiler files (PR #96's first review: each key exactly once).
selftest_list "an incomplete compiler file is refused" reject 'no forget line' "$ok" "compiler probeCompiler\nentry probeEntry\n"
selftest_list "a key given twice is refused" reject 'entry given twice' "$ok" "${pc}entry probeEntry"
selftest_list "an unknown key is refused" reject 'unknown key: driverr' "$ok" "${pc}driverr probeDriver"
selftest_list "a driver line without its module is refused" reject 'malformed line: driver' "$ok" "$(set_line driver probeDriver)"
selftest_list "an exe line with a main is refused (the check reads main itself)" reject 'malformed line: exe' "$ok" "$(set_line exe probe-main AxiomProbeExe.Main main)"
selftest_list "an exe line without its module is refused" reject 'malformed line: exe' "$ok" "$(set_line exe probe-main)"
selftest_list "a compiler file without its exe line is refused" reject 'no exe line' "$ok" "$(grep -v '^exe ' <<<"$pc")"
selftest_list "a compiler file without its emission path is refused" reject 'no emit-path line' "$ok" "$(grep -v '^emit-path ' <<<"$pc")"
# The cross-check of the lists (no Lean).
selftest_cross() { # description, expected (accept|reject), proved, statements, unproved (lines, \n-separated)
  printf '%b' "$3" > "$scratch/cp.txt"; printf '%b' "$4" > "$scratch/cs.txt"; printf '%b' "$5" > "$scratch/cu.txt"
  if cross_check "$scratch/cp.txt" "$scratch/cs.txt" "$scratch/cu.txt" >/dev/null 2>&1; then r=accept; else r=reject; fi
  [ $r = "$2" ] && echo "PASS check-axioms selftest: $1" || { echo "FAIL check-axioms selftest: $1 (got $r)"; status=1; }
}
selftest_cross "the repository's lists are consistent" accept "$(cat scripts/main-proved.txt)\n" \
  "$(cat scripts/main-statements.txt)\n" "$(cat scripts/main-unproved.txt)\n"
selftest_cross "proved and unproved statements cover the list" accept "M a A\nM b B\n" "M A\nM B\nM C\n" "M C\n"
selftest_cross "an empty proved list is refused" reject "# none\n" "M A\n" "M A\n"
selftest_cross "a proved row whose statement is untracked is refused" reject "M a A\nM w Weaker\n" "M A\n" ""
selftest_cross "a statement neither proved nor listed as unproved is refused" reject "M a A\n" "M A\nM B\n" ""
selftest_cross "a proved statement listed as unproved is refused" reject "M a A\n" "M A\n" "M A\n"
selftest_cross "an unproved entry that is no statement is refused" reject "M a A\n" "M A\n" "M Z\n"
exit $status
