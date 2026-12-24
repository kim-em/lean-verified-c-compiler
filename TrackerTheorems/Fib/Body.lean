/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Fib.Program

/-!
# The parts of `fib`'s definition

The definition of `fib` in the frozen AST (`program`), and its parts,
named, with their shapes, proved by evaluation.
-/

namespace TrackerTheorems.Fib

open LeanCFrontend LeanCFrontend.Ast

/-- `fib`'s declaration. -/
def fibDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "fib")).get!

/-- `fib`'s body. -/
def fibBody : FunctionBody := fibDecl.body.get!

theorem find_fib : program.functions.toList.find? (·.symbol == "fib") = some fibDecl := by rfl

theorem fibDecl_body : fibDecl.body = some fibBody := by rfl

/-- The expression `fib` returns. -/
def fibE : Expr := match fibBody.body with
  | .block _ #[.ret (some e)] => e
  | _ => default

theorem fibBody_body : fibBody.body = .block #[] #[.ret (some fibE)] := by rfl

/-- `int`. -/
abbrev tInt : QualType := .mk (.int .int) {} none
/-- `long`. -/
abbrev tLong : QualType := .mk (.int .long) {} none

/-- The rvalue of the parameter `n`. -/
abbrev lvN (l₁ l₂ : SrcPos) : Expr := .mk (.conv .lvalue (.mk (.var (.local "n")) tInt .lvalue l₁) false false []) tInt .rvalue l₂

/-- `fib(n - j)`, with the source positions `ls`. -/
abbrev callFib (fnT pT : QualType) (fty : FunType) (j : Int) (ls : List SrcPos) : Expr :=
  .mk (.call (.mk (.conv .functionDecay (.mk (.var (.global "fib" none)) fnT .lvalue ls[0]!) false false []) pT .rvalue ls[1]!)
    #[.mk (.arith .sub (.signed 32) (lvN ls[2]! ls[3]!) (.mk (.intConst j) tInt .rvalue ls[4]!) false) tInt .rvalue ls[5]!]
    fty false) tLong .rvalue ls[6]!

theorem fibE_shape : ∃ (fnT pT : QualType) (fty : FunType) (l : List SrcPos) (l₁ l₂ : List SrcPos),
    fibE = .mk (.cond
      (.mk (.cmp .lt (.signed 32) (lvN l[0]! l[1]!) (.mk (.intConst 2) tInt .rvalue l[2]!) false) tInt .rvalue l[3]!)
      (.mk (.conv .usualArith (lvN l[4]! l[5]!) false false []) tLong .rvalue l[6]!)
      (.mk (.arith .add (.signed 64) (callFib fnT pT fty 1 l₁) (callFib fnT pT fty 2 l₂) false) tLong .rvalue l[7]!))
      tLong .rvalue l[8]! :=
  ⟨_, _, _, [_, _, _, _, _, _, _, _, _], [_, _, _, _, _, _, _], [_, _, _, _, _, _, _], rfl⟩

end TrackerTheorems.Fib
