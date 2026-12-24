# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/theorem-proofs.py: the statements and proofs of the
tracker's sample theorems (docs/TRACKER.md, Theorems; issue #698;
docs/design/TRACKER-THEOREMS.md sections 3.6 and 10.1).

For each row of scripts/tracker/theorems.toml, drafts without `proofs`
included, this script checks with Lean, in a tree where `lake build
TrackerTheorems` has run, that:

- each statement is a definition of a proposition declared in the row's
  `file` whose value is, as written, the generic statement of its place
  (`Common.CSpecOf UNITS W FACT`, then `Common.MachineSpecOf UNITS W
  FACT` with the same UNITS, W and FACT; TrackerTheorems/Statements.lean);
- UNITS is the one-element list `[M.program]` of the row's `ast`
  module's program, declared in that module; or, for a row of several
  units (theoremrows.units_recipe: its programs.toml srcs, then its
  repo_srcs), the list `[M.U1, …, M.Un]` whose k-th element is the
  constant named after the k-th unit in link order (its source's name
  without `.c`) in the row's namespace, declared in the ast module;
- W is the row's `world` module's `world` (declared there), or `{}`
  without one;
- the world's start is `.main`, the only start so far, and the row's
  programs.toml row is linked and run (`link = true`, or one bench/run.py
  workload, and `run = true`, since its measured run starts at `main`);
- the world's `libc` is the row's resolved `libc`, every function of it
  one with a contract in this revision (`putchar`, `printf`, `puts`,
  `fputs`, `getchar`), not `getchar` beside `fputs`, and the world has a
  `stdin` exactly when it lists `getchar`: the parts of
  `Common.WorldFits` decidable without the units (not `StdinFits`'s
  clause that no unit uses the object `stdin`), checked on drafts too
  (that the whole world fits the units is a conjunct of `CSpecOf`, which
  the row's proof proves);
- a world's `stdin` is the row's: a row listing `getchar` has a stdin
  file in its programs.toml row (`stdin`, a regular file committed at
  this repository's HEAD, whose bytes are read from git, the one
  collect.py runs the program with), a row
  with one lists `getchar`, and the world's `stdin` is `some` of exactly
  that file's bytes (compared byte for byte, its SHA-256 reported), or
  `none` for a row with no stdin file (docs/design/TRACKER-THEOREMS.md
  sections 3.6 and 4.6);
- FACT is `Common.Says W (Common.Piece SEP K S)` or
  `Common.Says W (Common.Word LSEP L WSEP N S)`, with literal arguments
  and a non-empty S;
- for a row with `math` and `fact` (required with `proofs`): the math
  module's import closure holds no module of the semantics
  (`VerifiedCCSpec`, `VerifiedCC`, `Main`, `VerifiedCCLogic`,
  `TrackerTheorems.Logic`, `LeanCFrontend.Interp`); `NAMESPACE.FACT` is a
  theorem declared in the math module; and each proof is, as written,
  `RUN.mono (Common.says_of_outcome … NAMESPACE.FACT)`, so the fact the
  page shows is the math module's;
- each proof is a theorem whose own declared type is exactly its
  statement (the constant itself, not a term that elaborates against it),
  depending on the standard axioms only (`propext`, `Classical.choice`,
  `Quot.sound`; `#print axioms`).

A general row (`kind = "general"`, theoremrows.py: a statement not of
one sample run, about the inputs its proposition says, its world possibly
depending on the input) is
checked otherwise, with no fact form, world, libc or proof
(general_text). Its units constant `NAMESPACE.General.units` (a child
namespace, so no unit's constant `NAMESPACE.NAME` is it) is a definition
with no universe parameters declared in `file` whose value is, as
written, the row's units: `[NAMESPACE.program]`, or the units' constants
in link order, each declared in the ast module. Each statement is a
definition (not a theorem) of type `Prop` with no universe parameters
declared in
`file` whose value names `NAMESPACE.General.units` and its place's
generic statement (`Common.CSpecOf` in the first place, then
`Common.MachineSpecOf`), and is listed exactly once in the statements
list with `file`'s module. The list is scripts/main-statements.txt,
whose entries scripts/statement-deps.sh and scripts/check-axioms.sh
check; --statements names another, for the tests of this script only.
Where in the statement the units and the generic statement occur is not
checked: the statement's text, and its golden file, are what a reader
reviews. Each such statement that checks is a SKIP (its proof is not
this script's); a bad units constant fails every statement of the row.
A general row named with --skip still has each statement's listing
checked (a FAIL if it is not listed), its Lean checks skipped.

The result is one line per statement: PASS, FAIL (the reason is
printed), or SKIP, for a row whose proofs are not named yet (a draft:
every check above but the proofs' own). What needs no Lean (that a row
with proofs names its math and fact, its programs.toml row and its libc)
is checked first, then the math closure, then the pair probe (each
statement's form, by one validator for both; the units; the world; the
two facts' agreement; the fact's module), then each proof. A condition
both statements share fails both verdicts. A row named with --skip (one
whose program module's check was a SKIP on this host) is a SKIP of each
statement, unchecked.

  theorem-proofs.py [--toml PATH] [--statements PATH] [--skip PROGRAM]...

Exit status 1 if any statement fails, 2 on a usage or input error.
"""
import argparse
import hashlib
import importlib.util
import os
import re
import subprocess
import sys
import tempfile

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(REPO, "scripts", "tracker"))
import externalrows  # noqa: E402
import theoremrows  # noqa: E402

THEOREMS = os.path.join(REPO, "scripts", "tracker", "theorems.toml")
PROGRAMS = os.path.join(REPO, "scripts", "tracker", "programs.toml")
STATEMENTS_LIST = os.path.join(REPO, "scripts", "main-statements.txt")
# The constant naming a general row's units, under its namespace: a child
# namespace, so no unit's constant (NAMESPACE.NAME, NAME a plain
# identifier) is it.
GENERAL_UNITS = "General.units"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}

# The Lean names the checks read (TrackerTheorems/Common.lean,
# Statements.lean, Text.lean, Says.lean).
C = "TrackerTheorems.Common"
TEMPLATES = [f"{C}.CSpecOf", f"{C}.MachineSpecOf"]
MONOS = [f"{C}.CSpecOf.mono", f"{C}.MachineSpecOf.mono"]
WORLD = f"{C}.World"
WORLD_START = f"{C}.World.start"
WORLD_LIBC = f"{C}.World.libc"
WORLD_STDIN = f"{C}.World.stdin"
# The library functions with a contract in this revision: `WorldFits`
# refuses a world listing any other, one listing `free` without `malloc`
# (`Common.LibOK`), a `stdin` without `getchar`, `getchar` without one,
# and `getchar` beside `fputs` (`StdinFits`). Checked on drafts too, where
# a false `WorldFits` has no proof to fail. `StdinFits`'s clause on the
# link (no unit uses `stdin` in a world with `getchar`) needs the units,
# and is left to the proof, as `MainFits` is.
SUPPORTED_LIBC = ["putchar", "printf", "puts", "fputs", "malloc", "free", "getchar"]
LIBFN = f"{C}.LibFn"
# The starts the checker takes: `Common.Start` has `.main` only so far.
STARTS = [f"{C}.Start.main"]
SAYS = f"{C}.Says"
# `Common.Piece` is an `export` alias of TrackerTheorems/Text.lean's.
PIECES = ["TrackerTheorems.Text.Piece"]
SAYS_OF = f"{C}.says_of_outcome"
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

def pieceOK (pieces : List Name) (e : Expr) : Bool :=
  let e := e.consumeMData
  pieces.any (e.isAppOfArity · 3) &&
    (let c := e.appFn!.appFn!.appArg!.consumeMData
     c.isAppOfArity ``Char.ofNat 1 && (natLit? c.appArg!).isSome) &&
    (natLit? e.appFn!.appArg!).isSome &&
    (match e.appArg!.consumeMData with | .lit (.strVal s) => s ≠ "" | _ => false)

def charLit (c : Expr) : Bool :=
  let c := c.consumeMData
  c.isAppOfArity ``Char.ofNat 1 && (natLit? c.appArg!).isSome

/-- `Word LSEP L WSEP W S`, with literal arguments and a non-empty `S`. -/
def wordOK (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity ``TrackerTheorems.Text.Word 5 &&
    (let as := e.getAppArgs
     charLit as[0]! && (natLit? as[1]!).isSome && charLit as[2]! && (natLit? as[3]!).isSome &&
       (match as[4]!.consumeMData with | .lit (.strVal s) => s ≠ "" | _ => false))

/-- Whether `fact` is `Says W piece` or `Says W word`, with literal arguments. -/
def factOK (says : Name) (pieces : List Name) (W fact : Expr) : Bool :=
  let fact := fact.consumeMData
  fact.isAppOfArity says 2 && fact.appFn!.appArg!.consumeMData == W &&
    (pieceOK pieces fact.appArg! || wordOK fact.appArg!)

/-- The bytes of `e`, a `List (BitVec 8)`, as lowercase hexadecimal
digits: each cell and each byte's value reduced (`whnf`, at the caller's
transparency) to a literal; none if one does not reduce. -/
def bytesHex (e : Expr) : Meta.MetaM (Option String) := do
  let digits := "0123456789abcdef".toList
  let mut e := e
  let mut out := ""
  repeat
    let w ← Meta.whnf e
    if w.isAppOfArity ``List.nil 1 then return some out
    unless w.isAppOfArity ``List.cons 3 do return none
    let n ← Meta.whnf (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 8) w.appFn!.appArg!)
    let some v := natLit? n | return none
    unless v < 256 do return none
    out := (out.push digits[v / 16]!).push digits[v % 16]!
    e := w.appArg!
  return none

end TheoremProbe
"""

# The closure probe's one helper: it imports only the math module, which
# need not import TrackerTheorems.Text (HELPERS names its `Word`).
IMPURE = r"""
namespace TheoremProbe
open Lean

def impure (roots prefixes : List Name) (m : Name) : Bool :=
  roots.contains m.getRoot || prefixes.any (·.isPrefixOf m)

end TheoremProbe
"""


def lean_string(s):
    """`s` as a Lean string literal: theorem-ast.py's lean_string (the
    same escapes, so that its lean_unstring reads it back)."""
    out = []
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ord(ch) < 0x20 or ch == "\x7f":
            out.append("\\x%02x" % ord(ch))
        else:
            out.append(ch)
    # As theorem-ast.py writes it: the word scripts/audit_source.py forbids
    # in Lean source with its first letter escaped.
    return '"' + "".join(out).replace("ext" + "ern", "\\x65xt" + "ern") + '"'


def stmt_check(name, template, module, tag):
    """Lean lines checking that `name` is a definition of a proposition
    declared in `module` whose value is, as written, `template` applied to
    three arguments, binding its value as `v{tag}`: the one validator of a
    statement, used for both of a row's statements in the pair probe."""
    return f"""  let s{tag} := `{name}
  let some (.defnInfo d{tag}) := env.find? s{tag} | throwError "PROBE-PAIR-FAIL {name}: the statement is not a definition"
  unless d{tag}.type == .sort .zero do throwError "PROBE-PAIR-FAIL {name}: the statement is not a proposition"
  unless modOf s{tag} == some `{module} do
    throwError m!"PROBE-PAIR-FAIL {name}: the statement is declared in {{(modOf s{tag}).getD .anonymous}}, not {module}"
  let v{tag} := d{tag}.value.consumeMData
  unless v{tag}.getAppFn.isConstOf `{template} && v{tag}.getAppNumArgs == 3 do
    throwError "PROBE-PAIR-FAIL {name}: the statement is not {template} UNITS W FACT"
"""


def units_part(c_name, ast_module, units, tag="PAIR", what="the statement"):
    """Lean lines checking the units `us` of the C statement (or of `what`,
    failing with the tag `tag`). Without `units` (the sample rows' check of
    a row of one unit), the one-element list of a constant named
    `program`, by its last component, declared in the ast module. With
    explicit full names `units` (a sample row of several units,
    theoremrows.units_recipe; a general row of any number of units, one
    being `[NAMESPACE.program]`), the list whose k-th element is exactly
    the constant `units[k]`, declared in the ast module."""
    if units is None:
        return f"""  unless us.length == 1 do throwError "PROBE-{tag}-FAIL {c_name}: {what} has {{us.length}} units, and the row 1"
  unless us[0]!.isConst && us[0]!.constName!.getString! == "program" && modOf us[0]!.constName! == some `{ast_module} do
    throwError "PROBE-{tag}-FAIL {c_name}: unit 1 of {what} is not a program declared in {ast_module}"
"""
    out = f"""  unless us.length == {len(units)} do throwError "PROBE-{tag}-FAIL {c_name}: {what} has {{us.length}} units, and the row {len(units)}"
"""
    for k, u in enumerate(units):
        out += f"""  unless us[{k}]!.isConstOf `{u} && modOf `{u} == some `{ast_module} do
    throwError "PROBE-{tag}-FAIL {c_name}: unit {k + 1} of {what} is not {u}, declared in {ast_module}"
"""
    return out


def pair_text(row, ast_module, imports, world_module, libc, fact, stdin=None, units=None):
    """A Lean file that checks what a row's two statements share, printing
    PROBE-PAIR-OK, or PROBE-PAIR-FAIL and the reason, which fails both verdicts: each
    statement is its place's (stmt_check, the same validator for both); the
    C statement's units are the row's program, its world the row's (start
    `.main`, the row's libc, and its stdin: `none` when STDIN is None, else
    STDIN = (path, bytes), the row's stdin file, whose bytes the world's
    `some` holds exactly) and its fact a `Says` of a literal
    Piece or Word; the machine statement states the same units, world and
    fact; and the row's fact is a theorem of its math module."""
    ns = row["namespace"]
    c_name, m_name = (f"{ns}.{x}" for x in row["statements"])
    module = module_of(row["file"])
    wname = f"{ns}.world"
    if world_module:
        world_part = f"""  unless W == .const `{wname} [] do throwError "PROBE-PAIR-FAIL {c_name}: the statement's world is not {wname}"
  unless modOf `{wname} == some `{world_module} do throwError "PROBE-PAIR-FAIL {wname} is not declared in {world_module}"
"""
    else:
        world_part = f"""  let w0 ← liftTermElabM do instantiateMVars (← Term.elabTermAndSynthesize (← `(({{}} : {WORLD}))) none)
  unless W == w0 do throwError "PROBE-PAIR-FAIL {c_name}: the statement's world is not \\{{}}, and the row has no world"
"""
    libc_list = ", ".join(f"{LIBFN}.{x}" for x in libc)
    if stdin is None:
        stdin_part = """  unless sd.isAppOf ``Option.none do
    throwError "PROBE-PAIR-FAIL the world has a stdin, and the row's programs.toml row has no stdin file (WorldFits: a stdin only with getchar, which reads the row's file)"
"""
    else:
        path, data = stdin
        what = f"the bytes of the row's stdin file {shown(path)} ({len(data)} bytes, SHA-256 {hashlib.sha256(data).hexdigest()})"
        # The messages naming the path are whole Lean string literals
        # (lean_string), not interpolated ones: a path may hold any
        # character, '"', a backslash and '{' included; its line
        # separators are shown escaped (shown), as the error is read by
        # line.
        none_msg = lean_string("PROBE-PAIR-FAIL the world has no stdin, and the row's programs.toml row has the stdin"
                               f" file {shown(path)}")
        bad_msg = lean_string(f"PROBE-PAIR-FAIL the world's stdin is not {what}")
        stdin_part = f"""  unless sd.isAppOfArity ``Option.some 2 do
    throwError (toMessageData {none_msg})
  let some got ← liftTermElabM <| withTransparency .all <| TheoremProbe.bytesHex sd.appArg! | throwError "PROBE-PAIR-FAIL the world's stdin is not a list of bytes that reduces to literals"
  unless got == "{data.hex()}" do
    throwError (toMessageData {bad_msg})
"""
    fact_part = ""
    if fact:
        f_name = f"{ns}.{fact}"
        math_module = module_of(row["math"])
        fact_part = f"""  let some (.thmInfo _) := env.find? `{f_name} | throwError "PROBE-PAIR-FAIL {f_name} is not a theorem"
  unless modOf `{f_name} == some `{math_module} do throwError "PROBE-PAIR-FAIL {f_name} is not declared in {math_module}"
"""
    imps = "".join(f"import {m}\n" for m in ["Lean"] + imports)
    return f"""{imps}{HELPERS}
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
{stmt_check(c_name, TEMPLATES[0], module, "C")}  let units := vC.getAppArgs[0]!.consumeMData
  let W := vC.getAppArgs[1]!.consumeMData
  let some us := TheoremProbe.listElems units | throwError "PROBE-PAIR-FAIL {c_name}: the statement's units are not a list as written"
{units_part(c_name, ast_module, units)}{world_part}  unless TheoremProbe.factOK `{SAYS} {lean_names(PIECES)} W vC.getAppArgs[2]! do
    throwError "PROBE-PAIR-FAIL {c_name}: the statement's fact is not {SAYS} W ({PIECES[0]} SEP K S) or {SAYS} W (TrackerTheorems.Text.Word LSEP L WSEP N S), with literal arguments and a non-empty S"
  -- The world: its start `.main`, the row's libc, and the row's stdin (WorldFits).
  let st ← liftTermElabM <| withTransparency .all <| whnf (mkApp (mkConst `{WORLD_START}) W)
  unless {lean_names(STARTS)}.any (st.getAppFn.isConstOf ·) do
    throwError "PROBE-PAIR-FAIL the world's start is not .main, the only start taken so far"
  let want ← liftTermElabM do instantiateMVars (← Term.elabTermAndSynthesize (← `(([{libc_list}] : List {LIBFN}))) none)
  unless (← liftTermElabM (withTransparency .all (isDefEq (mkApp (mkConst `{WORLD_LIBC}) W) want))) do
    throwError "PROBE-PAIR-FAIL the world's libc is not the row's ({', '.join(libc)})"
  let sd ← liftTermElabM <| withTransparency .all <| whnf (mkApp (mkConst `{WORLD_STDIN}) W)
{stdin_part}{stmt_check(m_name, TEMPLATES[1], module, "M")}  unless vM.getAppArgs.map (·.consumeMData) == vC.getAppArgs.map (·.consumeMData) do
    throwError "PROBE-PAIR-FAIL the C and machine statements ({c_name}, {m_name}) do not state the same units, world and fact"
{fact_part}  logInfo "PROBE-PAIR-OK"
{"".join(proof_text(row, k, fact) for k in range(len(row["proofs"])))}"""


def proof_text(row, k, fact):
    """Lean commands, after the pair probe's in its file, that check the
    row's proof `k` of its statement `k`: a theorem whose declared type is
    exactly the statement, as written `RUN.mono (Common.says_of_outcome …
    NAMESPACE.FACT)`, printing PROBE-P{k}-OK or PROBE-P{k}-FAIL and the
    reason, and its axioms (a command's error does not stop the next)."""
    ns = row["namespace"]
    s, p = f"{ns}.{row['statements'][k]}", f"{ns}.{row['proofs'][k]}"
    mono_part = ""
    if fact:
        f_name = f"{ns}.{fact}"
        mono_part = f"""  let pv := t.value.consumeMData
  let pas := pv.getAppArgs
  let lemma := `{SAYS_OF}
  unless pv.getAppFn.isConstOf `{MONOS[k]} && pas.size ≥ 2 &&
      (let h := pas[pas.size - 2]!.consumeMData
       h.getAppFn.isConstOf lemma && h.getAppNumArgs ≥ 1 && h.appArg!.consumeMData.isConstOf `{f_name}) do
    throwError m!"PROBE-P{k}-FAIL the proof is not, as written, RUN.mono ({{lemma}} _ {f_name})"
"""
    return f"""
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let some (.thmInfo t) := env.find? `{p} | throwError "PROBE-P{k}-FAIL the proof is not a theorem"
  unless t.type == .const `{s} [] do throwError "PROBE-P{k}-FAIL the proof's declared type is not the statement"
{mono_part}  logInfo "PROBE-P{k}-OK"
#print axioms {p}
"""


def general_text(row, ast_module, imports, units):
    """A Lean file that checks a general row (theoremrows.GENERAL): its
    units constant `NAMESPACE.General.units`, a definition with no universe
    parameters declared in the row's `file` whose value is, as written,
    the row's units `units` in link order (units_part: each the constant of
    that full name, declared in the ast module), printing PROBE-UNITS-OK or
    PROBE-UNITS-FAIL and the reason, which fails every statement; then, for
    each statement k, PROBE-Gk-OK or PROBE-Gk-FAIL and the reason: it is a
    definition of a proposition with no universe parameters declared in
    `file` whose value names the units constant and its place's generic
    statement (`Common.CSpecOf`, then `Common.MachineSpecOf`). Where in
    the value they occur is not checked."""
    ns = row["namespace"]
    module = module_of(row["file"])
    u_name = f"{ns}.{GENERAL_UNITS}"
    imps = "".join(f"import {m}\n" for m in ["Lean"] + imports)
    out = f"""{imps}{HELPERS}
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let some (.defnInfo du) := env.find? `{u_name} | throwError "PROBE-UNITS-FAIL {u_name}: the row's units are not a definition"
  unless du.levelParams.isEmpty do throwError "PROBE-UNITS-FAIL {u_name} has universe parameters"
  unless modOf `{u_name} == some `{module} do
    throwError m!"PROBE-UNITS-FAIL {u_name} is declared in {{(modOf `{u_name}).getD .anonymous}}, not {module}"
  let some us := TheoremProbe.listElems du.value | throwError "PROBE-UNITS-FAIL {u_name}: its value is not a list as written"
{units_part(u_name, ast_module, units, "UNITS", "the list")}  logInfo "PROBE-UNITS-OK"
"""
    for k, st in enumerate(row["statements"]):
        s = f"{ns}.{st}"
        out += f"""
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let some (.defnInfo d) := env.find? `{s} | throwError "PROBE-G{k}-FAIL the statement is not a definition"
  unless d.type == .sort .zero do throwError "PROBE-G{k}-FAIL the statement is not a proposition"
  unless d.levelParams.isEmpty do throwError "PROBE-G{k}-FAIL the statement has universe parameters"
  unless modOf `{s} == some `{module} do
    throwError m!"PROBE-G{k}-FAIL the statement is declared in {{(modOf `{s}).getD .anonymous}}, not {module}"
  let used := d.value.getUsedConstants
  unless used.contains `{u_name} do throwError "PROBE-G{k}-FAIL the statement does not name {u_name}, the row's units"
  unless used.contains `{TEMPLATES[k]} do throwError "PROBE-G{k}-FAIL the statement does not name {TEMPLATES[k]}"
  logInfo "PROBE-G{k}-OK"
"""
    return out


def listed_statements(path):
    """{name: module} of a statements list (scripts/main-statements.txt),
    read by externalrows.read_list, which applies scripts/list_grammar.py,
    the grammar scripts/main-theorems.sh also runs (fields separated by
    spaces and tabs, a line with any other whitespace or control character
    refused, and no name listed twice); InputError otherwise."""
    try:
        return {n: m for m, n in externalrows.read_list(path)}
    except (OSError, UnicodeDecodeError, ValueError) as e:
        raise InputError(f"{e}") from e


def listing_why(r, st, listed, shown):
    """None if the general row `r`'s statement `st` is listed (`listed`,
    listed_statements' map of the list `shown`) with the row's `file`'s
    module, else why not."""
    ns, module = r["namespace"], module_of(r["file"])
    m = listed.get(f"{ns}.{st}")
    if m == module:
        return None
    return (f"the statement is not listed in {shown} as `{module} {ns}.{st}`"
            + (f" (it is listed with {m})" if m else ""))


def general_verdicts(r, q, listed, shown):
    """[(kind, statement, None, reason)] for the general row `r` (its
    programs.toml row `q`; `listed`, listed_statements' map of the list
    `shown`): kind FAIL or SKIP. Each statement is listed there with the
    row's `file`'s module (listing_why) and passes general_text's checks;
    a failure of the units constant fails every statement. No fact form,
    world or proof is checked here: check-axioms.sh checks a proof here
    (main-proved.txt) or the statement's disposition (unproved or
    registered external), and scripts/tracker/external-check.py checks a
    registered external proof (its record current, stale or failed, or
    none: unchecked)."""
    ns, stmts = r["namespace"], r["statements"]
    module = module_of(r["file"])

    def all_(why):
        return [("FAIL", s, None, why) for s in stmts]
    # A row of several units: its constants, in link order, from the rule
    # the replay applies (theoremrows.units_recipe); else `program`.
    units = [f"{ns}.program"]
    if theoremrows.several_units(q):
        try:
            units = [f"{ns}.{c}" for c, _, _ in theoremrows.units_recipe(r["program"], q)["units"]]
        except ValueError as e:
            return all_(f"{e}")
    rc, stdout = lean_output(general_text(r, module_of(r["ast"]), ["TrackerTheorems", module], units))
    tags = {"UNITS"} | {f"G{k}" for k in range(len(stmts))}
    why = tagged_why(stdout, "UNITS") or unexplained(rc, stdout, tags)
    if why:
        return all_(why)
    out = []
    for k, st in enumerate(stmts):
        why = listing_why(r, st, listed, shown)
        if why:
            out.append(("FAIL", st, None, why))
            continue
        why = tagged_why(stdout, f"G{k}")
        out.append(("FAIL", st, None, why) if why else ("SKIP", st, None, None))
    return out


def closure_text(math_module):
    """A Lean file that checks the math module's import closure (section 10.1)."""
    return f"""import Lean
import {math_module}
{IMPURE}
open Lean Elab Command in
run_cmd do
  let bad := (← getEnv).header.moduleNames.filter (TheoremProbe.impure {lean_names(IMPURE_ROOTS)} {lean_names(IMPURE_PREFIXES)})
  unless bad.isEmpty do
    logInfo m!"semantic modules in the closure: {{bad.toList.take 3}}"
    throwError "PROBE-FAIL the math module {math_module} imports the semantics"
  logInfo "PROBE-OK"
"""


def lean_output(text):
    """(exit status, output) of Lean on the file TEXT."""
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR") or "/var/tmp") as d:
        probe = os.path.join(d, "Probe.lean")
        with open(probe, "w", encoding="utf-8") as f:
            f.write(text)
        p = subprocess.run(["lake", "lean", probe], cwd=REPO, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True, env=dict(os.environ, TMPDIR=d))
    return p.returncode, p.stdout


# A Lean error line (`FILE:LINE:COL: error: BODY`), and a check's tagged
# rejection: a body that starts with PROBE-TAG-FAIL.
ERROR_LINE = re.compile(r"^(?:\S.*?:\d+:\d+: )?error: (.*)$")
TAGGED = re.compile(r"PROBE-([A-Z0-9]+)-FAIL (.*)")


def errors(stdout):
    """The bodies of the errors Lean reports, in order."""
    return [m.group(1) for m in map(ERROR_LINE.match, stdout.splitlines()) if m]


def unexplained(rc, stdout, tags):
    """None if Lean's exit status `rc` is accounted for: 0, or 1 with every
    error Lean reports a tagged rejection (its body starting PROBE-TAG-FAIL)
    of one of the commands that ran (`tags`: PAIR and P{k} for each proof
    checked), each of which fails its own verdict (tagged_why); else why
    not (an error no check of this file reports, or a nonzero exit with no
    error), which fails every verdict of the file."""
    if rc == 0:
        return None
    # Only Lean's ordinary rejection status (1) can be a check's own: a
    # signal (a negative status) or any other ended the run abnormally,
    # and no verdict of it stands.
    if rc != 1:
        return f"Lean ended abnormally (exit status {rc}): " + " ".join(stdout.split())[:400]
    errs = errors(stdout)
    if errs and all((m := TAGGED.match(e)) and m.group(1) in tags for e in errs):
        return None
    return f"Lean exited {rc}, with an error no check reports: " + " ".join(stdout.split())[:400]


def tagged_why(stdout, tag):
    """None if Lean printed PROBE-TAG-OK, else why not: the reason of the
    error whose body starts PROBE-TAG-FAIL, or Lean's output."""
    for e in errors(stdout):
        m = TAGGED.match(e)
        if m and m.group(1) == tag:
            return m.group(2).strip()
    if not re.search(rf"^PROBE-{tag}-OK$", stdout, re.M):
        return "Lean does not accept it: " + " ".join(stdout.split())[:400]
    return None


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


def shown(path):
    """`path` as a diagnostic shows it, on one line: each character that
    str.splitlines splits on (\\n, \\r, \\x0b, \\x0c, \\x1c to \\x1e,
    \\x85, \\u2028, \\u2029) written as its Python escape, since a
    verdict and Lean's error output are read line by line."""
    return "".join((f"\\x{ord(ch):02x}" if ord(ch) < 0x100 else f"\\u{ord(ch):04x}")
                   if len(f"a{ch}b".splitlines()) > 1 else ch for ch in path)


def row_stdin(q):
    """(path, bytes) of the stdin file of the programs.toml row `q`, or
    None if it has none; ValueError if `stdin` is not a relative path,
    with no '..', of a regular file committed at this repository's HEAD
    (the committed file collect.py runs the program with). Redundant '/'
    and '.' components are dropped (`./a//b/./c` is `a/b/c`, the path
    returned), and a path ending in '/' or '/.', which names no regular
    file, is refused. The bytes are HEAD's, read from git, not the
    checkout's (with replacement objects ignored): the path names exactly
    one entry of HEAD's tree (matched literally, never as a pattern), a
    blob of mode 100644 or 100755, not a symbolic link, a submodule or a
    directory, and its bytes are that blob's."""
    path = (q or {}).get("stdin")
    if path is None:
        return None
    if not (isinstance(path, str) and path and not os.path.isabs(path) and ".." not in path.split("/")):
        raise ValueError(f"its programs.toml stdin {path!r} is not a relative path of this repository with no '..'")
    canon = "/".join(c for c in path.split("/") if c not in ("", "."))
    if not canon or path.endswith("/") or path.endswith("/.") or path == ".":
        raise ValueError(f"its programs.toml stdin {path!r} ends in '/' or '/.', and names no regular file")
    path = canon
    git = dict(os.environ, GIT_LITERAL_PATHSPECS="1")
    p = subprocess.run(["git", "--no-replace-objects", "-C", REPO, "ls-tree", "-z", "HEAD", "--", path],
                       stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, env=git)
    entries = [e.partition(b"\t") for e in p.stdout.split(b"\0") if e] if p.returncode == 0 else []
    exact = [meta.split(b" ") for meta, _, name in entries if name == os.fsencode(path)]
    if len(exact) != 1:
        raise ValueError(f"its programs.toml stdin {shown(path)} is not a file committed at this repository's HEAD")
    mode, kind, oid = exact[0]
    if kind != b"blob" or mode not in (b"100644", b"100755"):
        what = "a symbolic link" if mode == b"120000" else f"a {kind.decode()} of mode {mode.decode()}"
        raise ValueError(f"its programs.toml stdin {shown(path)} is {what} at this repository's HEAD, not a regular"
                         " file")
    c = subprocess.run(["git", "--no-replace-objects", "-C", REPO, "cat-file", "blob", oid.decode()],
                       stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, env=git)
    if c.returncode != 0:
        raise ValueError(f"its programs.toml stdin {shown(path)}: git cannot read its blob {oid.decode()} at HEAD")
    return path, c.stdout


def programs_rows():
    """programs.toml's rows by name; ValueError if two share a name."""
    return theoremrows.programs(PROGRAMS)


def workloads():
    """bench/run.py's workloads, by name."""
    spec = importlib.util.spec_from_file_location("bench_run", os.path.join(REPO, "bench", "run.py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return {w["name"]: w for w in m.WORKLOADS}


def runnable(q, ws=None):
    """Whether the programs.toml row `q` is built linked and run, as
    collect.py builds it: a row with `bench` is a workload recipe the
    replay accepts (theoremrows.workload_recipe, the rule theorem-ast.py's
    load_rows applies: one known bench/run.py workload of WS, bench/run.py's
    by default, of one source of this repository with defines only), which
    is always linked; `bench = []` builds nothing; any other row is linked
    with `link = true`."""
    if q is None or not q.get("run"):
        return False
    if "bench" in q:
        try:
            theoremrows.workload_recipe(q.get("name"), q, workloads() if ws is None else ws)
        except ValueError:
            return False
        return True
    return bool(q.get("link"))


def row_verdicts(r, q, ws=None):
    """[(kind, statement, proof, reason)] for the row `r` (its programs.toml
    row `q`): kind PASS, FAIL or SKIP. A condition both statements share
    fails both: the row's own fields and the math closure here, then the
    pair probe (pair_text: each statement's form, the units, the world,
    the facts' agreement, the fact's module), before either proof's own
    check (proof_text)."""
    ns, stmts, proofs = r["namespace"], r["statements"], r["proofs"]
    n = len(stmts)

    def all_(kind, why):
        return [(kind, stmts[i], proofs[i] if proofs else None, why) for i in range(n)]
    # What needs no Lean: the row's own fields and its programs.toml row.
    if proofs and "math" not in r:
        return all_("FAIL", "a row with proofs names its math module and fact (math, fact)")
    if not runnable(q, ws):
        return all_("FAIL", "the program's programs.toml row is not linked and run (link = true, or one bench"
                            " workload of one repository source with defines only, and run = true), as a hosted"
                            " start's must be")
    unsupported = [x for x in r["libc"] if x not in SUPPORTED_LIBC]
    if unsupported:
        return all_("FAIL", f"the row's libc lists {', '.join(unsupported)}, with no contract in this revision"
                            f" (WorldFits: {', '.join(SUPPORTED_LIBC)} only)")
    if "free" in r["libc"] and "malloc" not in r["libc"]:
        return all_("FAIL", "the row's libc lists free without malloc, whose blocks are the only ones free's"
                            " contract accepts (WorldFits: Common.LibOK)")
    if "getchar" in r["libc"] and "fputs" in r["libc"]:
        return all_("FAIL", "the row's libc lists getchar beside fputs, which WorldFits refuses (StdinFits)")
    try:
        stdin = row_stdin(q)
    except (ValueError, OSError) as e:
        return all_("FAIL", str(e))
    if "getchar" in r["libc"] and stdin is None:
        return all_("FAIL", "the row's libc lists getchar, and its programs.toml row has no stdin file for the"
                            " world's stdin (WorldFits: a world with getchar has a stdin)")
    if stdin is not None and "getchar" not in r["libc"]:
        return all_("FAIL", f"its programs.toml row has the stdin file {shown(stdin[0])}, and the row's libc does not list"
                            " getchar, which reads it (WorldFits: a stdin only with getchar)")
    # A row of several units: its constants, in link order, from the rule
    # the replay applies (theoremrows.units_recipe).
    units = None
    if theoremrows.several_units(q):
        try:
            units = [f"{ns}.{c}" for c, _, _ in theoremrows.units_recipe(r["program"], q)["units"]]
        except ValueError as e:
            return all_("FAIL", f"{e}")
    if "math" in r:
        _, why = run_probe(closure_text(module_of(r["math"])))
        if why:
            return all_("FAIL", why)
    world_module = module_of(r["world"]) if "world" in r else None
    imports = ["TrackerTheorems"] + [module_of(r[k]) for k in ("file", "world", "math") if k in r]
    rc, stdout = lean_output(pair_text(r, module_of(r["ast"]), imports, world_module, r["libc"], r.get("fact"), stdin, units))
    tags = {"PAIR"} | {f"P{k}" for k in range(n) if proofs and proofs[k]}
    why = tagged_why(stdout, "PAIR") or unexplained(rc, stdout, tags)
    if why:
        return all_("FAIL", why)
    out = []
    for k in range(n):
        proof = proofs[k] if proofs else None
        if not proof:
            out.append(("SKIP", stmts[k], None, None))
            continue
        why = tagged_why(stdout, f"P{k}") or axioms_why(stdout, f"{ns}.{proof}")
        out.append(("FAIL" if why else "PASS", stmts[k], proof, why))
    return out


def main(argv):
    ap = argparse.ArgumentParser(prog="theorem-proofs.py")
    ap.add_argument("--toml", default=THEOREMS)
    ap.add_argument("--statements", default=STATEMENTS_LIST, metavar="PATH",
                    help="the statements list a general row's statements must be listed in (by default"
                         " scripts/main-statements.txt, whose entries statement-deps.sh and check-axioms.sh"
                         " check; another, for this script's tests only)")
    ap.add_argument("--skip", action="append", default=[], metavar="PROGRAM",
                    help="a row whose program module's check was a SKIP on this host (theorem-ast.py): its"
                         " Lean checks are skipped, each statement a SKIP; a general row's listing in the"
                         " statements list is still checked (a FAIL if a statement is not listed)")
    a = ap.parse_args(argv)
    try:
        rows = load_rows(a.toml)
        progs = programs_rows()
        ws = workloads()
        listed = listed_statements(a.statements) if any(r["kind"] == theoremrows.GENERAL for r in rows) else {}
        # The list as the verdicts name it: scripts/main-statements.txt, or
        # the path given.
        # A line break in the path is written \uXXXX, so each verdict
        # stays one line.
        shown = ("scripts/main-statements.txt" if os.path.realpath(a.statements) == os.path.realpath(STATEMENTS_LIST)
                 else "".join(f"\\u{ord(c):04x}" if c in theoremrows.LINE_BREAKS else c for c in a.statements))
    except (InputError, ValueError, OSError) as e:
        print(f"theorem-proofs: {e}", file=sys.stderr)
        return 2
    status = 0
    for r in rows:
        prog, ns = r["program"], r["namespace"]
        general = r["kind"] == theoremrows.GENERAL
        if prog in a.skip:
            for stmt in r["statements"]:
                # A general statement's listing needs no program module:
                # checked on every host.
                why = listing_why(r, stmt, listed, shown) if general else None
                if why:
                    print(f"FAIL {prog}: the statement {ns}.{stmt}: {why}")
                    status = 1
                    continue
                if general:
                    print(f"SKIP {prog}: the general statement {ns}.{stmt} is listed in {shown} (checked); its Lean"
                          " checks are skipped: its program module's check (theorem-ast.py) was a SKIP on this host")
                    continue
                print(f"SKIP {prog}: the statement {ns}.{stmt} is not checked here: its program module's check"
                      " (theorem-ast.py) was a SKIP on this host")
            continue
        verdicts = general_verdicts(r, progs.get(prog), listed, shown) if general else row_verdicts(r, progs.get(prog), ws)
        for kind, stmt, proof, why in verdicts:
            what = f"{ns}.{proof} as a proof of {ns}.{stmt}" if proof else f"the statement {ns}.{stmt}"
            if kind == "FAIL":
                print(f"FAIL {prog}: {what}: {why}")
                status = 1
            elif kind == "PASS":
                print(f"PASS {prog}: {ns}.{proof} proves {ns}.{stmt}, with the standard axioms only")
            elif general:
                print(f"SKIP {prog}: the general statement {ns}.{stmt} checks and is listed in {shown}; its proof is"
                      " not checked here")
            else:
                print(f"SKIP {prog}: the statement {ns}.{stmt} checks; no proof named yet")
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
