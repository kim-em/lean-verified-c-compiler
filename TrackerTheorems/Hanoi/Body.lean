/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Hanoi.Program

/-!
# The parts of `hanoi`'s definition

The definition of `hanoi` in the frozen AST (`program`): its four `int`
parameters, and its body's five statements, `if (n == 0) return;`, the
first recursive call, `moves++;`, the update of `check`, and the second
recursive call, named and proved by evaluation (their shapes, with the
recursive calls' arguments: `hanoiBody_body'`, `PBody.lean`).
-/

namespace TrackerTheorems.Hanoi

open LeanCFrontend LeanCFrontend.Ast

/-- `hanoi`'s declaration. -/
def hanoiDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "hanoi")).get!

/-- `hanoi`'s body. -/
def hanoiBody : FunctionBody := hanoiDecl.body.get!

theorem find_hanoi : program.functions.toList.find? (·.symbol == "hanoi") = some hanoiDecl := by rfl

theorem hanoiDecl_body : hanoiDecl.body = some hanoiBody := by rfl

/-- `int`. -/
abbrev tInt : QualType := .mk (.int .int) {} none

/-- `unsigned long long`. -/
abbrev tULL : QualType := .mk (.int .ullong) {} none

theorem hanoiBody_params : hanoiBody.params.toList.map (fun p => (p.var.name, p.var.type, p.incoming, p.var.align)) =
    [("n", tInt, tInt, 4), ("from", tInt, tInt, 4), ("to", tInt, tInt, 4), ("via", tInt, tInt, 4)] := by rfl

/-- The statements of `hanoi`'s body, in order. -/
def stmts : Array Stmt := match hanoiBody.body with
  | .block _ ss => ss
  | _ => #[]

theorem hanoiBody_body : hanoiBody.body = .block #[] stmts := by rfl

theorem stmts_size : stmts.size = 5 := by rfl

end TrackerTheorems.Hanoi
