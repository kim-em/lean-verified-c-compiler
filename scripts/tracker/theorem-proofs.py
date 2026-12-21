# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/theorem-proofs.py: the statements and proofs of the
tracker's sample theorems (docs/TRACKER.md, Theorems; issue #698;
docs/design/TRACKER-THEOREMS.md sections 3.6 and 10.1).

For each row of scripts/tracker/theorems.toml, drafts without `proofs`
included, this script checks with Lean, in a tree where `lake build
TrackerTheorems` has run (and `lake build TrackerTheoremsGen` too, for a row
whose program modules are generated: theoremunits.py), that:

- each statement is a definition of a proposition declared in the row's
  `file` whose value is, as written, the generic statement of its place
  (`Common.CSpecOf UNITS W FACT`, then `Common.MachineSpecOf UNITS W
  FACT` with the same UNITS, W and FACT; TrackerTheorems/Statements.lean);
- UNITS is the list `[M₁.program, …]` of the row's `ast` modules'
  programs, in order, each `program` declared in its module;
- W is the row's `world` module's `world` (declared there), or `{}`
  without one;
- the world's start is a hosted one (`.main`, `.argv`), the only kind the
  environment takes so far, and the row's programs.toml row is run
  (`run = true`, since its measured run starts at `main`);
- the world's `libc` is the row's resolved `libc`;
- the world fits the units (`WORLD_FITS`, evaluated by the kernel with
  `decide`);
- FACT is `Common.Says W (Common.Piece SEP K S)`, with literal arguments
  and a non-empty S, or `fun b => Common.Says W (Common.Piece SEP K S) b ∧
  Common.Exits W N b` with a literal N;
- for a row with `math` and `fact` (required with `proofs`): the math
  module's import closure holds no module of the semantics
  (`VerifiedCCSpec`, `VerifiedCC`, `Main`, `VerifiedCCLogic`,
  `TrackerTheorems.Logic`, `LeanCFrontend.Interp`); `NAMESPACE.FACT` is a
  theorem declared in the math module; and each proof is, as written,
  `RUN.mono (Common.says_of_outcome … NAMESPACE.FACT)` (for the `Exits`
  form, `Common.says_exits_of_outcome`), so the fact the page shows is the
  math module's;
- each proof is a theorem whose own declared type is exactly its
  statement (the constant itself, not a term that elaborates against it),
  depending on the standard axioms only (`propext`, `Classical.choice`,
  `Quot.sound`; `#print axioms`).

The result is one line per statement: PASS, FAIL (the reason is
printed), or SKIP, for a row whose proofs are not named yet (its
statement checks) or, but with --gate, whose generated program modules are
not written on this host (requirement 5: a fetched record is absent); with
--gate a missing prerequisite is a FAIL, reported as such.

  theorem-proofs.py [--toml PATH] [--gate]

Exit status 1 if any statement fails, 2 on a usage or input error.
"""
import argparse
import os
import re
import subprocess
import sys
import tempfile

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(REPO, "scripts", "tracker"))
import theoremrows  # noqa: E402
import theoremunits  # noqa: E402
import tomlsubset  # noqa: E402

THEOREMS = os.path.join(REPO, "scripts", "tracker", "theorems.toml")
PROGRAMS = os.path.join(REPO, "scripts", "tracker", "programs.toml")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}

# The Lean names the checks read (TrackerTheorems/Common.lean,
# Statements.lean, Text.lean, Says.lean).
C = "TrackerTheorems.Common"
TEMPLATES = [f"{C}.CSpecOf", f"{C}.MachineSpecOf"]
MONOS = [f"{C}.CSpecOf.mono", f"{C}.MachineSpecOf.mono"]
WORLD = f"{C}.World"
WORLD_START = f"{C}.World.start"
WORLD_LIBC = f"{C}.World.libc"
LIBFN = f"{C}.LibFn"
# The hosted starts; `.call` (a library row's) is not taken yet.
HOSTED_STARTS = [f"{C}.Start.main", f"{C}.Start.argv"]
# The decidable check that the world fits the units: `WORLD_FITS UNITS W`.
WORLD_FITS = f"{C}.WorldFitsUnits"
SAYS = f"{C}.Says"
EXITS = f"{C}.Exits"
# `Common.Piece` lives in TrackerTheorems/Text.lean, re-exported by Common.
PIECES = ["TrackerTheorems.Text.Piece", f"{C}.Piece"]
SAYS_OF = f"{C}.says_of_outcome"
SAYS_EXITS_OF = f"{C}.says_exits_of_outcome"
# The import closure of a math module holds none of these (section 10.1):
# a module with one of the roots, or under one of the prefixes.
IMPURE_ROOTS = ["VerifiedCCSpec", "VerifiedCC", "Main", "VerifiedCCLogic"]
IMPURE_PREFIXES = ["TrackerTheorems.Logic", "LeanCFrontend.Interp"]


class InputError(Exception):
    """A malformed table or row: exit status 2."""


def load_rows(path):
    try:
        return theoremrows.load(path, PROGRAMS)
    except ValueError as e:
        raise InputError(str(e)) from e


def module_of(file):
    """The Lean module a repository-relative `.lean` path is."""
    return file[: -len(".lean")].replace("/", ".")


def lean_names(xs):
    return "[" + ", ".join(f"`{x}" for x in xs) + "]"


HELPERS = r"""
namespace TheoremProbe
open Lean

partial def listElems (e : Expr) : Option (List Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then (listElems e.appArg!).map (e.appFn!.appArg!.consumeMData :: ·)
  else none

def natLit? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => if e.isAppOfArity ``OfNat.ofNat 3 then
           (match e.appFn!.appArg!.consumeMData with | .lit (.natVal n) => some n | _ => none)
         else none

/-- A numeral, or the negation of one. -/
def intLit? (e : Expr) : Bool :=
  let e := e.consumeMData
  (natLit? e).isSome || (e.isAppOfArity ``Neg.neg 3 && (natLit? e.appArg!).isSome)

def pieceOK (pieces : List Name) (e : Expr) : Bool :=
  let e := e.consumeMData
  pieces.any (e.isAppOfArity · 3) &&
    (let c := e.appFn!.appFn!.appArg!.consumeMData
     c.isAppOfArity ``Char.ofNat 1 && (natLit? c.appArg!).isSome) &&
    (natLit? e.appFn!.appArg!).isSome &&
    (match e.appArg!.consumeMData with | .lit (.strVal s) => s ≠ "" | _ => false)

/-- Which hosted form `fact` is, about the world `W`: `some false` for
`Says W piece`, `some true` for `fun b => Says W piece b ∧ Exits W n b`,
`none` for neither. -/
def factForm (says exits : Name) (pieces : List Name) (W fact : Expr) : Option Bool :=
  let fact := fact.consumeMData
  if fact.isAppOfArity says 2 && fact.appFn!.appArg!.consumeMData == W && pieceOK pieces fact.appArg! then
    some false
  else match fact with
    | .lam _ _ body _ =>
      let body := body.consumeMData
      if body.isAppOfArity ``And 2 then
        let l := body.appFn!.appArg!.consumeMData
        let r := body.appArg!.consumeMData
        if l.isAppOfArity says 3 && l.appArg!.consumeMData == .bvar 0 && l.appFn!.appFn!.appArg!.consumeMData == W
            && pieceOK pieces l.appFn!.appArg! && r.isAppOfArity exits 3 && r.appArg!.consumeMData == .bvar 0
            && r.appFn!.appFn!.appArg!.consumeMData == W && intLit? r.appFn!.appArg! then some true
        else none
      else none
    | _ => none

def impure (roots prefixes : List Name) (m : Name) : Bool :=
  roots.contains m.getRoot || prefixes.any (·.isPrefixOf m)

end TheoremProbe
"""


def probe_text(row, k, ast_modules, imports, first, world_module, libc, fact, check_world):
    """A Lean file that checks the row's statement `k` (0: the C
    statement, 1: the machine-code one), and its proof if the row names
    one, printing PROBE-OK, or PROBE-FAIL and the reason. `first`, for the
    machine-code statement, is the row's C statement, whose units, world
    and fact it must state too. `check_world`: whether to check the world
    (its start, libc and fit), once per row."""
    ns = row["namespace"]
    stmt, template = row["statements"][k], TEMPLATES[k]
    proof = row["proofs"][k] if row["proofs"] else None
    s, p = f"{ns}.{stmt}", f"{ns}.{proof}" if proof else None
    module = module_of(row["file"])
    wname = f"{ns}.world"
    if world_module:
        world_part = f"""  unless W == .const `{wname} [] do throwError "PROBE-FAIL the statement's world is not {wname}"
  unless modOf `{wname} == some `{world_module} do throwError "PROBE-FAIL {wname} is not declared in {world_module}"
"""
    else:
        world_part = f"""  let w0 ← liftTermElabM do instantiateMVars (← Term.elabTermAndSynthesize (← `(({{}} : {WORLD}))) none)
  unless W == w0 do throwError "PROBE-FAIL the statement's world is not \\{{}}, and the row has no world"
"""
    libc_list = ", ".join(f"{LIBFN}.{x}" for x in libc)
    check_part = ""
    if check_world:
        check_part = f"""  -- The world: a hosted start, the row's libc, and fitting the units.
  let st ← liftTermElabM <| withTransparency .all <| whnf (mkApp (mkConst `{WORLD_START}) W)
  unless {lean_names(HOSTED_STARTS)}.any (st.getAppFn.isConstOf ·) do
    throwError "PROBE-FAIL the world's start is not a hosted one (.main or .argv): a library-call world is not taken yet"
  let want ← liftTermElabM do instantiateMVars (← Term.elabTermAndSynthesize (← `(([{libc_list}] : List {LIBFN}))) none)
  unless (← liftTermElabM (withTransparency .all (isDefEq (mkApp (mkConst `{WORLD_LIBC}) W) want))) do
    throwError "PROBE-FAIL the world's libc is not the row's ({', '.join(libc)})"
  unless env.contains `{WORLD_FITS} do throwError "PROBE-FAIL there is no {WORLD_FITS} to decide"
  let fitsTy := mkApp2 (mkConst `{WORLD_FITS}) units W
  let inst ← liftTermElabM <| synthInstance (mkApp (mkConst ``Decidable) fitsTy)
  let pf := mkApp3 (mkConst ``of_decide_eq_true) fitsTy inst
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
  try liftCoreM <| addDecl (.thmDecl {{ name := `TheoremProbe.fits, levelParams := [], type := fitsTy, value := pf }})
  catch _ => throwError "PROBE-FAIL the world does not fit the units ({WORLD_FITS}, by decide)"
"""
    units_part = "".join(
        f"""  unless us[{i}]!.isConst && us[{i}]!.constName!.getString! == "program"
      && modOf us[{i}]!.constName! == some `{m} do
    throwError "PROBE-FAIL unit {i + 1} of the statement is not a program declared in {m}"
""" for i, m in enumerate(ast_modules))
    first_part = ""
    if first:
        first_part = f"""  let some (.defnInfo dc) := env.find? `{ns}.{first} | throwError "PROBE-FAIL there is no {ns}.{first}"
  let vc := dc.value.consumeMData
  unless vc.getAppNumArgs == 3 && vc.getAppArgs.map (·.consumeMData) == v.getAppArgs.map (·.consumeMData) do
    throwError "PROBE-FAIL the statement's units, world or fact are not {ns}.{first}'s"
"""
    proof_part = ""
    if p:
        proof_part = f"""  let some (.thmInfo t) := env.find? `{p} | throwError "PROBE-FAIL the proof is not a theorem"
  unless t.type == .const s [] do throwError "PROBE-FAIL the proof's declared type is not the statement"
"""
        if fact:
            f_name = f"{ns}.{fact}"
            proof_part += f"""  let pv := t.value.consumeMData
  let pas := pv.getAppArgs
  let lemma := if exitsForm then `{SAYS_EXITS_OF} else `{SAYS_OF}
  unless pv.getAppFn.isConstOf `{MONOS[k]} && pas.size ≥ 2 &&
      (let h := pas[pas.size - 2]!.consumeMData
       h.getAppFn.isConstOf lemma && h.getAppNumArgs ≥ 1 && h.appArg!.consumeMData.isConstOf `{f_name}) do
    throwError m!"PROBE-FAIL the proof is not, as written, RUN.mono ({{lemma}} _ {f_name})"
"""
    fact_part = ""
    if fact:
        f_name = f"{ns}.{fact}"
        math_module = module_of(row["math"])
        fact_part = f"""  let some (.thmInfo _) := env.find? `{f_name} | throwError "PROBE-FAIL {f_name} is not a theorem"
  unless modOf `{f_name} == some `{math_module} do throwError "PROBE-FAIL {f_name} is not declared in {math_module}"
"""
    axioms = f"#print axioms {p}\n" if p else ""
    imps = "".join(f"import {m}\n" for m in ["Lean"] + imports)
    return f"""{imps}{HELPERS}
-- The kernel's check of the world's fit is made here, not deferred.
set_option Elab.async false
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let s := `{s}
  let some (.defnInfo d) := env.find? s | throwError "PROBE-FAIL the statement is not a definition"
  unless d.type == .sort .zero do throwError "PROBE-FAIL the statement is not a proposition"
  unless modOf s == some `{module} do throwError m!"PROBE-FAIL the statement is declared in {{toString (modOf s)}}, not {module}"
  -- The statement is, as written, the template applied to the units, the world and a fact.
  let v := d.value.consumeMData
  unless v.getAppFn.isConstOf `{template} && v.getAppNumArgs == 3 do
    throwError "PROBE-FAIL the statement is not {template} UNITS W FACT"
  let units := v.getAppArgs[0]!.consumeMData
  let W := v.getAppArgs[1]!.consumeMData
  let some us := TheoremProbe.listElems units | throwError "PROBE-FAIL the statement's units are not a list as written"
  unless us.length == {len(ast_modules)} do throwError "PROBE-FAIL the statement has {{us.length}} units, and the row {len(ast_modules)}"
{units_part}{world_part}  let some exitsForm := TheoremProbe.factForm `{SAYS} `{EXITS} {lean_names(PIECES)} W v.getAppArgs[2]! |
    throwError "PROBE-FAIL the statement's fact is not {SAYS} W ({PIECES[0]} SEP K S), with literal arguments and a non-empty S, or that and {EXITS} W N"
{check_part}{first_part}{fact_part}{proof_part}  logInfo "PROBE-OK"
{axioms}"""


def closure_text(math_module):
    """A Lean file that checks the math module's import closure (section 10.1)."""
    return f"""import Lean
import {math_module}
{HELPERS}
open Lean Elab Command in
run_cmd do
  let bad := (← getEnv).header.moduleNames.filter (TheoremProbe.impure {lean_names(IMPURE_ROOTS)} {lean_names(IMPURE_PREFIXES)})
  unless bad.isEmpty do
    logInfo m!"semantic modules in the closure: {{bad.toList.take 3}}"
    throwError "PROBE-FAIL the math module {math_module} imports the semantics"
  logInfo "PROBE-OK"
"""


def run_probe(text):
    """(output, None) if Lean printed PROBE-OK, else (output, the reason)."""
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR") or "/var/tmp") as d:
        probe = os.path.join(d, "Probe.lean")
        with open(probe, "w", encoding="utf-8") as f:
            f.write(text)
        # `lake lean` finds the imports' build outputs in Lake's artifact
        # cache too; its scratch files go to the private TMPDIR, removed here.
        p = subprocess.run(["lake", "lean", probe], cwd=REPO, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True, env=dict(os.environ, TMPDIR=d))
    out = " ".join(p.stdout.split())
    m = re.search(r"PROBE-FAIL ([^\n]*)", p.stdout)
    if m:
        return p.stdout, m.group(1).strip()
    if p.returncode != 0 or not re.search(r"^PROBE-OK$", p.stdout, re.M):
        return p.stdout, "Lean does not accept it: " + out[:400]
    return p.stdout, None


def axioms_why(stdout, name):
    """None if `name` depends on the standard axioms only, else why not."""
    n = re.escape(name)
    m = re.search(rf"^'{n}' depends on axioms: \[([^\]]*)\]$", stdout, re.M)
    if m:
        extra = {a.strip() for a in m.group(1).split(",")} - STANDARD
        if extra:
            return f"it depends on axioms beyond the standard ones: {', '.join(sorted(extra))}"
        return None
    if re.search(rf"^'{n}' does not depend on any axioms$", stdout, re.M):
        return None
    return "no axiom report: " + " ".join(stdout.split())[:400]


def programs_rows():
    return {q.get("name"): q for q in tomlsubset.load(PROGRAMS).get("program", []) if isinstance(q, dict)}


def row_verdicts(r, q, gate):
    """[(kind, statement, proof, reason)] for the row `r` (its programs.toml
    row `q`): kind PASS, FAIL or SKIP."""
    ns, stmts, proofs = r["namespace"], r["statements"], r["proofs"]
    n = len(stmts)

    def all_(kind, why):
        return [(kind, stmts[i], proofs[i] if proofs else None, why) for i in range(n)]
    gen = [a for a in r["asts"] if a.startswith(theoremunits.GENERATED)]
    absent = [a for a in gen if not os.path.isfile(os.path.join(REPO, a))]
    if absent:
        why = (f"its generated program modules are not written on this host ({', '.join(absent)}): fetch the"
               " record and run scripts/tracker/theorem-ast.py")
        return all_("FAIL" if gate else "SKIP", ("a missing prerequisite: " if gate else "") + why)
    if proofs and "math" not in r:
        return all_("FAIL", "a row with proofs names its math module and fact (math, fact)")
    if q is None or not q.get("run"):
        return all_("FAIL", "the program's programs.toml row is not run (run = true), as a hosted start's must be")
    if "math" in r:
        _, why = run_probe(closure_text(module_of(r["math"])))
        if why:
            return all_("FAIL", why)
    imports = ["TrackerTheorems"] + (["TrackerTheoremsGen"] if gen else [])
    world_module = module_of(r["world"]) if "world" in r else None
    out = []
    for k in range(n):
        text = probe_text(r, k, [module_of(a) for a in r["asts"]], imports, stmts[0] if k else None,
                          world_module, r["libc"], r.get("fact"), k == 0)
        stdout, why = run_probe(text)
        proof = proofs[k] if proofs else None
        if why is None and proof:
            why = axioms_why(stdout, f"{ns}.{proof}")
        out.append(("FAIL" if why else "PASS" if proof else "SKIP", stmts[k], proof, why))
    return out


def main(argv):
    ap = argparse.ArgumentParser(prog="theorem-proofs.py")
    ap.add_argument("--toml", default=THEOREMS)
    ap.add_argument("--gate", action="store_true",
                    help="the merge gate's host: a missing prerequisite (a generated module) is a FAIL")
    a = ap.parse_args(argv)
    try:
        rows = load_rows(a.toml)
        progs = programs_rows()
    except (InputError, ValueError, OSError) as e:
        print(f"theorem-proofs: {e}", file=sys.stderr)
        return 2
    status = 0
    for r in rows:
        prog, ns = r["program"], r["namespace"]
        for kind, stmt, proof, why in row_verdicts(r, progs.get(prog), a.gate):
            what = f"{ns}.{proof} as a proof of {ns}.{stmt}" if proof else f"the statement {ns}.{stmt}"
            if kind == "FAIL":
                print(f"FAIL {prog}: {what}: {why}")
                status = 1
            elif kind == "PASS":
                print(f"PASS {prog}: {ns}.{proof} proves {ns}.{stmt}, with the standard axioms only")
            elif why:
                print(f"SKIP {prog}: {what}: {why}")
            else:
                print(f"SKIP {prog}: the statement {ns}.{stmt} checks; no proof named yet")
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
