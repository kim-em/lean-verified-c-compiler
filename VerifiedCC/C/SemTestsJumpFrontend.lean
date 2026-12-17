/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import LeanCFrontend.Frontend
import Lean.Elab.Tactic

/-!
# `switch` at the frontend boundary

The C semantics' `switch` (`Step.switchV`, `selectCase`) compares the
controlling value with the `case` values as integers. That is right
because the frontend gives the controlling expression already promoted
(C17 6.3.1.1p2) and every `case` value already converted to the
promoted type (6.8.4.2p5), and rejects two `case` values that are equal
after the conversion (6.8.4.2p3). These tests run the pinned frontend on
C source and check this at the boundary:

* `case -1` under an `unsigned int` controlling expression is the
  `case` of `~0u` (4294967295), not of `-1`; under `unsigned long` it is
  that of `2^64 - 1`; under `unsigned char`, which promotes to `int`, it
  stays `-1` (`frontend_case_converted`);
* `case -1:` and `case ~0u:` in one `switch` are duplicates under an
  `unsigned int` or `int` controlling expression, but not under `long`,
  where they are `-1` and `4294967295` (`frontend_case_duplicate`);
* a declaration without an initialiser is an `init` with no steps in
  the AST, and one with an initialiser an `init` with steps
  (`frontend_uninit_decl_init`), which `Slice.initNames`, the jump
  checks and `Step.initIndet` tell apart (docs/C-SEMANTICS.md, *A
  declaration reached again*, C17 6.8p3).

The checks run in the interpreter when the file is elaborated
(`run_tac`), so a failure is an error inside the test.
-/

namespace VerifiedCC.C.SemTestsJumpFrontend

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- Parse and elaborate a C source: its program, or the identifiers of
its error diagnostics. -/
def parse (src : String) : Except (List String) Ast.Program :=
  let opts : LeanCFrontend.Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

/-- The first `switch` of a statement, in order: its controlling
expression and body. -/
partial def firstSwitch : Stmt → Option (Ast.Expr × Stmt)
  | .switch e b => some (e, b)
  | .block _ ss => ss.toList.findSome? firstSwitch
  | .ite _ t e => (firstSwitch t).orElse fun _ => firstSwitch e
  | .while _ s | .doWhile s _ | .for _ _ s .none | .case _ _ s | .default s | .label _ s => firstSwitch s
  | _ => none

/-- The `switch` of the function `f` of a C source. -/
def switchOf (src : String) : Except String (Ast.Expr × Stmt) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some fb, .. } => match firstSwitch fb.body with
      | some r => .ok r
      | none => .error "no switch"
    | _ => .error "no function f"

/-- The controlling expression's type kind, and whether `selectCase`
selects a `case` for each value of `hits` and none for each of
`misses`. -/
def dispatch (src : String) (hits misses : List Int) : Except String (Option IntKind × Bool × Bool) := do
  let (e, body) ← switchOf src
  let k := match e.ty.ty with
    | .int k => some k
    | _ => none
  return (k, hits.all fun v => (selectCase v body).isSome, misses.all fun v => (selectCase v body).isNone)

def expectOk {α : Type} [BEq α] [Repr α] (r : Except String α) (want : α) : TacticM Unit :=
  match r with
  | .ok a => unless a == want do throwError m!"got {repr a}, want {repr want}"
  | .error e => throwError m!"{e}"

/-- `case -1` is converted to the promoted controlling type: `~0u` for
`unsigned int`, `2^64 - 1` for `unsigned long`, and `-1` itself for an
`unsigned char`, which promotes to `int` (6.3.1.1p2, 6.8.4.2p5). -/
theorem frontend_case_converted : True := by
  run_tac do
    expectOk (dispatch "int f(unsigned x) { switch (x) { case -1: return 1; } return 0; }" [4294967295] [-1])
      (some .uint, true, true)
    expectOk (dispatch "int f(unsigned long x) { switch (x) { case -1: return 1; } return 0; }"
      [18446744073709551615] [-1, 4294967295]) (some .ulong, true, true)
    expectOk (dispatch "int f(unsigned char c) { switch (c) { case -1: return 1; case 255: return 2; } return 0; }"
      [-1, 255] [4294967295]) (some .int, true, true)
  trivial

/-- `switch (x) { case -1: ... case ~0u: ... }` with `x` of type `t`. -/
def dupOf (t : String) : Except (List String) Ast.Program :=
  parse s!"int f({t} x) \{ switch (x) \{ case -1: return 1; case ~0u: return 2; } return 0; }"

/-- `case -1:` and `case ~0u:` are the same value after conversion to
`unsigned int` or to `int`, a constraint violation (6.8.4.2p3); under
`long` they differ. -/
theorem frontend_case_duplicate : True := by
  run_tac do
    match dupOf "unsigned" with
    | .error ids => unless ids.contains "stmt.duplicate-case" do throwError m!"unsigned: {ids}"
    | .ok _ => throwError "unsigned: the duplicate case is accepted"
    match dupOf "int" with
    | .error ids => unless ids.contains "stmt.duplicate-case" do throwError m!"int: {ids}"
    | .ok _ => throwError "int: the duplicate case is accepted"
    match dupOf "long" with
    | .error ids => throwError m!"long: rejected: {ids}"
    | .ok _ => pure ()
  trivial

/-- The body statements of the function `f` of a C source (its block's). -/
def bodyOf (src : String) : Except String (Array Stmt) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } => .ok ss
    | _ => .error "no function f with a block body"

/-- The number of steps of an `init`, or `none` for another statement. -/
def initSteps? : Stmt → Option Nat
  | .init _ steps => some steps.size
  | _ => none

/-- The frontend emits an `init` with no steps at a declaration without
an initialiser, `int x;`, and one with steps at one with, `int x = 1;`.
The semantics makes the object indeterminate at the first, or leaves it
as it is, one of its indeterminate values (`Step.initIndet`,
`Step.initS`; C17 6.8p3); the intake refuses the jumps back that would
reach it again (`[slice.goto-back]`, which does not count an `init` with
no steps as an initialisation, `Slice.initNames`). -/
theorem frontend_uninit_decl_init : True := by
  run_tac do
    expectOk ((bodyOf "int f(void) { int x; return 0; }").map fun ss => ss.toList.map initSteps?) [some 0, none]
    expectOk ((bodyOf "int f(void) { int x = 1; return 0; }").map fun ss =>
      ss.toList.map fun st => (initSteps? st).map (0 < ·)) [some true, none]
  trivial

end VerifiedCC.C.SemTestsJumpFrontend
