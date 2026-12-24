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
# refused (PR #96's third review).
lakefile=${lakefile:-lakefile.toml}
lake_exe_root() {
  if [ -e "$(dirname "$lakefile")/lakefile.lean" ]; then
    echo "there is a lakefile.lean beside $lakefile, which Lake would read instead" >&2; return 1
  fi
  python3 -I -c 'import sys, tomllib
cfg = tomllib.load(open(sys.argv[1], "rb"))
roots = [e.get("root") for e in cfg.get("lean_exe", []) if e.get("name") == sys.argv[2]]
if len(roots) != 1 or not isinstance(roots[0], str): sys.exit(1)
print(roots[0])' "$lakefile" "$1"
}
# read_compiler FILE: the compiler file's options for
# CheckStatementType (`c_args`), the driver's and the executable's modules
# (`c_mods`) and the driver's two equations (`c_thms`, `driver-eq` and
# `emit-eq`, whose axioms are checked).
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
    LAKE_RESTORE_ARTIFACTS=true lake build "${mods[@]}" >/dev/null 2>&1 || { echo "check-axioms: the main theorems' modules do not build" >&2; return 2; }
  fi
  local modules; modules=$(IFS=,; echo "${mods[*]}")
  lean_run scripts/CheckAxioms.lean "$modules" "${names[@]}" || rc=1
  if [ "${#stmt_args[@]}" -gt 0 ]; then
    lean_run scripts/CheckStatementType.lean "$modules" "${c_args[@]}" "${stmt_args[@]}" || rc=1
  fi
  return $rc
}
# cross_check PROVED STATEMENTS UNPROVED EXTERNAL [EXTERNALS RESULTS]
# (PR 21's second review): the proved list is not empty; every proved
# row's statement is listed in STATEMENTS (so statement-deps.sh tracks
# the statement proved); every statement of STATEMENTS has a proved
# theorem, is listed in UNPROVED (intentionally unproved, and then not
# proved) or in EXTERNAL (registered as having a theorem in another
# repository, which only a current check establishes,
# docs/design/EXTERNAL-PROOFS.md; then neither proved here nor listed as
# unproved); and EXTERNAL lists exactly the statements, each with its
# module, of the rows of the external-proofs table EXTERNALS
# (scripts/tracker/externals.toml), whose rows and check records
# (RESULTS) are well formed (scripts/tracker/externalrows.py --check).
# No Lean is run.
cross_check() {
  local proved=() stmts=() unproved=() external=() rc=0 x
  mt_list=$1 mt_stmt=1; . scripts/main-theorems.sh
  proved=("${mt_stmts[@]}")
  mt_list=$2 mt_stmt=0; . scripts/main-theorems.sh
  stmts=("${mt_names[@]}")
  mt_list=$3 mt_stmt=0; . scripts/main-theorems.sh
  unproved=("${mt_names[@]}")
  mt_list=$4 mt_stmt=0; . scripts/main-theorems.sh
  external=("${mt_names[@]}")
  mt_stmt=0
  [ "${#proved[@]}" -gt 0 ] || { echo "check-axioms: $1 lists no proved theorem" >&2; return 1; }
  for x in "${proved[@]}"; do
    case " ${stmts[*]} " in *" $x "*) ;; *) echo "check-axioms: $1 proves $x, which $2 does not list (statement-deps.sh would not track it)" >&2; rc=1 ;; esac
    case " ${unproved[*]} " in *" $x "*) echo "check-axioms: $x is proved ($1) but listed as unproved in $3" >&2; rc=1 ;; esac
    case " ${external[*]} " in *" $x "*) echo "check-axioms: $x is proved ($1) but also registered as external in $4" >&2; rc=1 ;; esac
  done
  for x in "${stmts[@]}"; do
    case " ${proved[*]} ${unproved[*]} ${external[*]} " in *" $x "*) ;; *) echo "check-axioms: the statement $x ($2) has no proved theorem in $1 and is not listed as unproved in $3 or registered as external in $4" >&2; rc=1 ;; esac
  done
  for x in "${unproved[@]}"; do
    case " ${stmts[*]} " in *" $x "*) ;; *) echo "check-axioms: $3 lists $x, which $2 does not list" >&2; rc=1 ;; esac
  done
  for x in "${external[@]}"; do
    case " ${stmts[*]} " in *" $x "*) ;; *) echo "check-axioms: $4 lists $x, which $2 does not list" >&2; rc=1 ;; esac
    case " ${unproved[*]} " in *" $x "*) echo "check-axioms: $x is listed both as unproved ($3) and registered as external ($4)" >&2; rc=1 ;; esac
  done
  python3 -I scripts/tracker/externalrows.py --check --statements "$2" --external-list "$4" \
    --externals "${5:-scripts/tracker/externals.toml}" --results "${6:-scripts/tracker/externals-results.json}" >&2 || rc=1
  return $rc
}
cross_check scripts/main-proved.txt scripts/main-statements.txt scripts/main-unproved.txt scripts/main-external.txt || status=1
# external_statements LIST: each statement registered in LIST is a
# definition of a closed Prop declared in the module LIST names with it
# (scripts/ExternalProbe.lean --statement), the only shape the external
# check can compare. Exit 2 if the modules do not build.
external_statements() {
  local pairs=() m n rest
  mt_list=$1 mt_stmt=0; . scripts/main-theorems.sh
  [ "${#mt_names[@]}" -gt 0 ] || return 0
  if [ -z "${probe_lib-}" ]; then
    LAKE_RESTORE_ARTIFACTS=true lake build "${mt_mods[@]/#/+}" >/dev/null 2>&1 || { echo "check-axioms: the external statements' modules do not build" >&2; return 2; }
  fi
  while read -r m n rest || [ -n "$m" ]; do
    case "$m" in ''|'#'*) continue ;; esac
    pairs+=("$m" "$n")
  done < "$1"
  lean_run scripts/ExternalProbe.lean --statement "${pairs[@]}"
}
external_statements scripts/main-external.txt; rc=$?
[ $rc -eq 2 ] && exit 2
[ $rc -eq 0 ] || status=1
check_lists scripts/main-theorems.txt scripts/main-proved.txt scripts/main-compiler.txt; rc=$?
[ $rc -eq 2 ] && exit 2
[ $rc -eq 0 ] || status=1
# Self-test, in a private scratch directory (PR #96's third review): the
# probes are compiled there with `lean -o` (not lake targets of the
# checkout), and the self-test's lakefile is there too.
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
probe_lib=$scratch/lib
mkdir -p "$scratch/src/AxiomProbeExe" "$probe_lib/AxiomProbeExe" "$scratch/src/TrackerTheorems" "$probe_lib/TrackerTheorems"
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
universe u in
def probeUStmt : Prop := Nonempty PUnit.{u}
def probeEntry (o p : Nat) : Except String Nat := .ok (o + p)
def probeForget (n : Nat) : Int := n
def probeCompiler (o p : Nat) : Except String Int := (probeEntry o p).map probeForget
def probeCompilerBad (o p : Nat) : Except String Int := (probeEntry p o).map probeForget
def probeCheck (n : Nat) : Except String Unit := if n = 0 then .error "zero" else .ok ()
def probeCStmt (c : Nat → Nat → Except String Int) : Prop := c 0 0 = c 0 0
theorem probeCExact : probeCStmt probeCompiler := rfl
theorem probeCOther : probeCStmt probeCompilerBad := rfl
LEAN
# A tracker general statement's shape: a closed Prop defined in a module
# under TrackerTheorems, the only place the check takes one from with the
# compiler.
cat > "$scratch/src/TrackerTheorems/AxiomProbeGeneral.lean" <<'LEAN'
def probeGStmt : Prop := 2 = 2
theorem probeGExact : probeGStmt := rfl
theorem probeGWeak : 2 = 2 := rfl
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
def probeMainBypassC : IO Unit := do
  IO.println (← probeToAsm 1); IO.println (repr (probeCompiler 2 2).toOption)
partial def probeLoop (n : Nat) : IO Unit := do
  if n = 0 then IO.println (← probeToAsm 1)
  else IO.println (repr (probeEntry n n).toOption); probeLoop (n - 1)
def probeMainLoop : IO Unit := probeLoop 3
LEAN
# One executable root per scenario, each with Lean's unqualified `main`
# (the check reads no other; PR #96's third review). Decoy: a helper of
# the same module runs the compiler as it should, `main` does not.
for x in Main Mention None NoEmit Aside Bypass BypassC Loop; do
  printf 'import AxiomProbeDrv\ndef main : IO Unit := probeMain%s\n' "${x/#Main/}" > "$scratch/src/AxiomProbeExe/$x.lean"
done
printf 'import AxiomProbeDrv\ndef helper : IO Unit := probeMain\ndef main : IO Unit := probeMainNone\n' \
  > "$scratch/src/AxiomProbeExe/Decoy.lean"
probe_build() { # MODULE
  local f=${1//.//}
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" exec lean --root="$4" -o "$2.olean" "$3"' sh \
    "$probe_lib" "$probe_lib/$f" "$scratch/src/$f.lean" "$scratch/src"
}
for m in AxiomProbe TrackerTheorems.AxiomProbeGeneral AxiomProbeDrv AxiomProbeExe.Main AxiomProbeExe.Mention AxiomProbeExe.None AxiomProbeExe.NoEmit \
    AxiomProbeExe.Aside AxiomProbeExe.Bypass AxiomProbeExe.BypassC AxiomProbeExe.Loop AxiomProbeExe.Decoy; do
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
{ for x in Main Mention None NoEmit Aside Bypass BypassC Loop Decoy; do
    printf '[[lean_exe]]\nname = "probe-%s"\nroot = "AxiomProbeExe.%s"\n\n' "$(tr '[:upper:]' '[:lower:]' <<<"$x")" "$x"
  done
  printf '[[lean_exe]]\nname = "probe-drv"\nroot = "AxiomProbeDrv"\n\n[[lean_exe]]\nname = "probe-noroot"\n'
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
selftest_list "a statement that is no predicate of a compiler, nor a Prop, is refused" reject \
  'probeNotProp is not a definition of a predicate of a compiler' "AxiomProbe probeExact probeNotProp" "$pc"
# A proved list mixing a closed Prop statement of a module under
# TrackerTheorems (a tracker general statement) with a statement of the
# compiler: each by its own type, the compiler and driver checks still
# run. A closed Prop defined outside TrackerTheorems is refused with the
# compiler, however the list names its module.
gen='TrackerTheorems.AxiomProbeGeneral probeGExact probeGStmt'
selftest_list "a mixed proved list (a TrackerTheorems closed Prop and a statement of the compiler) is accepted with the compiler" \
  accept '' "$ok"$'\n'"$gen" "$pc"
selftest_list "with the compiler, a closed Prop defined outside TrackerTheorems is refused" reject \
  'probeStmt is a Prop defined in AxiomProbe: under --compiler, a closed Prop statement must be defined in a module under TrackerTheorems' "$ok"$'\n''AxiomProbe probeExact probeStmt' "$pc"
selftest_list "with the compiler, a closed Prop outside TrackerTheorems is refused though the list names a TrackerTheorems module" reject \
  'probeStmt is a Prop defined in AxiomProbe: under --compiler, a closed Prop statement must be defined in a module under TrackerTheorems' \
  "$ok"$'\n''TrackerTheorems.AxiomProbeGeneral probeExact probeStmt' "$pc"
selftest_list "in a mixed list, a proved theorem whose type is not its closed statement is refused" reject \
  'the type of probeGWeak is not probeGStmt' "$ok"$'\n''TrackerTheorems.AxiomProbeGeneral probeGWeak probeGStmt' "$pc"
selftest_list "in a mixed list, the compiler's check still runs" reject \
  'probeCompilerBad is not exactly' "$ok"$'\n'"$gen" "$(set_line compiler probeCompilerBad)"
selftest_list "in a mixed list, the driver equation's check still runs (the compiler and both proofs valid)" reject \
  'the type of probeDriver_eqWeak is not the statement' "$ok"$'\n'"$gen" \
  "$(set_line driver-eq 'probeDriver_eqWeak ∀ (n : Nat), probeDriver n = probeEntry n n')"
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
# Issue #110: the entry point is forbidden wherever it is defined.
selftest_list "an executable that runs the entry point outside the pipeline's modules is refused" reject \
  'other than through probeDriver: main → probeMainBypass → probeEntry' "$ok" \
  "$(set_line exe probe-bypass AxiomProbeExe.Bypass | sed 's|^pipeline .*|pipeline AxiomProbeElsewhere|')"
selftest_list "an executable that runs the compiler outside the pipeline's modules is refused" reject \
  'other than through probeDriver: main → probeMainBypassC → probeCompiler$' "$ok" \
  "$(set_line exe probe-bypassc AxiomProbeExe.BypassC | sed 's|^pipeline .*|pipeline AxiomProbeElsewhere|')"
selftest_list "an executable that runs the entry point of a data module is refused" reject \
  'other than through probeDriver: main → probeMainBypass → probeEntry' "$ok" \
  "$(set_line exe probe-bypass AxiomProbeExe.Bypass)\ndata AxiomProbe\n"
selftest_list "an allowed check that is the entry point is refused" reject \
  'the allowed check probeEntry is the entry point itself' "$ok" \
  "$(set_line exe probe-bypass AxiomProbeExe.Bypass | sed 's|^allow .*|allow probeCheck probeEntry|')"
selftest_list "an allowed check that is the compiler is refused" reject \
  'the allowed check probeCompiler is the compiler itself' "$ok" \
  "$(set_line exe probe-bypassc AxiomProbeExe.BypassC | sed 's|^allow .*|allow probeCheck probeCompiler|')"
selftest_list "an executable that runs the compiler of a data module is refused" reject \
  'other than through probeDriver: main → probeMainBypassC → probeCompiler$' "$ok" \
  "$(set_line exe probe-bypassc AxiomProbeExe.BypassC)\ndata AxiomProbe\n"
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
selftest_cross() { # description, expected (accept|reject), proved, statements, unproved, external (lines, \n-separated) [externals.toml text]
  printf '%b' "$3" > "$scratch/cp.txt"; printf '%b' "$4" > "$scratch/cs.txt"; printf '%b' "$5" > "$scratch/cu.txt"
  printf '%b' "${6-}" > "$scratch/ce.txt"; printf '%b' "${7-}" > "$scratch/ct.toml"; printf '{}\n' > "$scratch/cr.json"
  if cross_check "$scratch/cp.txt" "$scratch/cs.txt" "$scratch/cu.txt" "$scratch/ce.txt" "$scratch/ct.toml" "$scratch/cr.json" >/dev/null 2>&1; then r=accept; else r=reject; fi
  [ $r = "$2" ] && echo "PASS check-axioms selftest: $1" || { echo "FAIL check-axioms selftest: $1 (got $r)"; status=1; }
}
# The repository's own files, as they are (a copy through printf '%b'
# would unescape them).
cross_check scripts/main-proved.txt scripts/main-statements.txt scripts/main-unproved.txt scripts/main-external.txt \
    >/dev/null 2>&1 && echo "PASS check-axioms selftest: the repository's lists are consistent" \
  || { echo "FAIL check-axioms selftest: the repository's lists are consistent (got reject)"; status=1; }
selftest_cross "proved and unproved statements cover the list" accept "M a A\nM b B\n" "M A\nM B\nM C\n" "M C\n"
selftest_cross "an empty proved list is refused" reject "# none\n" "M A\n" "M A\n"
selftest_cross "a proved row whose statement is untracked is refused" reject "M a A\nM w Weaker\n" "M A\n" ""
selftest_cross "a statement neither proved nor listed as unproved is refused" reject "M a A\n" "M A\nM B\n" ""
selftest_cross "a proved statement listed as unproved is refused" reject "M a A\n" "M A\n" "M A\n"
selftest_cross "an unproved entry that is no statement is refused" reject "M a A\n" "M A\n" "M Z\n"
# Statements registered as external (docs/design/EXTERNAL-PROOFS.md).
ext_row() { # STATEMENT MODULE: an externals.toml row proving it
  printf '[[external]]\nname = "x-%s"\nstatement = "%s"\nstatement_module = "%s"\nsummary = "s"\nprograms = ["hello"]\nrepo = "https://github.com/o/r"\ncommit = "%s"\ntheorem = "R.t"\ntheorem_module = "R"\ntheorem_file = "R.lean"\nlicence = "Apache-2.0"\n' \
    "$(tr '[:upper:].' '[:lower:]-' <<<"$1")" "$1" "$2" "0123456789abcdef0123456789abcdef01234567"
}
selftest_cross "a statement registered as external, with its row, covers the list" accept "M a A\n" "M A\nM B\n" "" "M B\n" "$(ext_row B M)"
selftest_cross "a statement registered as external without a row is refused" reject "M a A\n" "M A\nM B\n" "" "M B\n" ""
selftest_cross "a row whose statement is not registered as external is refused" reject "M a A\n" "M A\nM B\n" "M B\n" "" "$(ext_row B M)"
selftest_cross "a row whose statement_module is not the list's is refused" reject "M a A\n" "M A\nM B\n" "" "M B\n" "$(ext_row B N)"
selftest_cross "a statement listed with another module than the statements list's is refused" reject "M a A\n" "M A\nM B\n" "" "N B\n" "$(ext_row B N)"
selftest_cross "a statement registered as external that is no statement is refused" reject "M a A\n" "M A\n" "" "M Z\n" "$(ext_row Z M)"
selftest_cross "a statement proved here and registered as external is refused" reject "M a A\n" "M A\n" "" "M A\n" "$(ext_row A M)"
selftest_cross "a statement listed as unproved and registered as external is refused" reject "M a A\n" "M A\nM B\n" "M B\n" "M B\n" "$(ext_row B M)"
# The registered statements' shape (scripts/ExternalProbe.lean --statement).
printf 'AxiomProbe probeStmt\n' > "$scratch/ext-ok.txt"
external_statements "$scratch/ext-ok.txt" >/dev/null 2>&1 \
  && echo "PASS check-axioms selftest: a registered closed Prop statement is accepted" \
  || { echo "FAIL check-axioms selftest: a registered closed Prop statement was refused"; status=1; }
for bad in "probeCStmt:its type is not Prop" "probeNotProp:its type is not Prop" "probeExact:is not a definition" \
    "probeUStmt:it has universe parameters"; do
  printf 'AxiomProbe %s\n' "${bad%%:*}" > "$scratch/ext-bad.txt"
  external_statements "$scratch/ext-bad.txt" >"$scratch/ext.log" 2>&1 \
    && { echo "FAIL check-axioms selftest: registering ${bad%%:*} (no closed Prop definition) was accepted"; status=1; } \
    || { grep -qF "${bad#*:}" "$scratch/ext.log" \
      && echo "PASS check-axioms selftest: registering ${bad%%:*} (no closed Prop definition) is refused" \
      || { echo "FAIL check-axioms selftest: registering ${bad%%:*} was refused without '${bad#*:}': $(head -3 "$scratch/ext.log")"; status=1; }; }
done
printf 'AxiomProbeDrv probeStmt\n' > "$scratch/ext-bad.txt"
external_statements "$scratch/ext-bad.txt" >"$scratch/ext.log" 2>&1 \
  && { echo "FAIL check-axioms selftest: a statement registered with a module that only imports it was accepted"; status=1; } \
  || { grep -qF "probeStmt is declared in AxiomProbe, not AxiomProbeDrv" "$scratch/ext.log" \
    && echo "PASS check-axioms selftest: a statement registered with a module that only imports it is refused" \
    || { echo "FAIL check-axioms selftest: the misregistered module was refused for another reason: $(head -3 "$scratch/ext.log")"; status=1; }; }
selftest_cross "a malformed externals row is refused" reject "M a A\n" "M A\nM B\n" "" "M B\n" "$(ext_row B M | sed 's/^commit = .*/commit = "main"/')"
exit $status
