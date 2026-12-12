/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
# Milestone-1 stand-in AST

PLAN.md allows exactly one stand-in in this repository: a hand-built
elaborated AST and an assembly-text printer for milestone 1, used until
`lean-c-frontend` and `lean-x86-64-asm` can do the job. This module is
that AST. It is deliberately tiny (32-bit `int` only, scalars and global
`int` arrays, structured control flow and calls) and is **not** the
compiler's input language: milestone 3 replaces it with an adapter from
the frontend's elaborated AST, and deletes this module.

Nothing in the proofs depends on this module.
-/

namespace VerifiedCC.Skeleton

/-- Binary operators on `int`. Comparisons yield `0` or `1`. -/
inductive BinOp where
  | add | sub | mul | div | mod
  | lt | le | gt | ge | eq | ne
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Expressions, all of type `int`. -/
inductive Expr where
  /-- An integer constant. -/
  | const (v : Int32)
  /-- A parameter or block-scope variable. -/
  | var (name : String)
  /-- A scalar `int` object with static storage duration. -/
  | global (name : String)
  /-- An element of a global `int` array. -/
  | index (array : String) (i : Expr)
  | binop (op : BinOp) (a b : Expr)
  /-- A direct call. Arguments are evaluated left to right. -/
  | call (fn : String) (args : List Expr)
  deriving Repr, Inhabited

/-- Statements. -/
inductive Stmt where
  /-- Declare a block-scope `int` with an initialiser. -/
  | decl (name : String) (init : Expr)
  | assignVar (name : String) (e : Expr)
  | assignGlobal (name : String) (e : Expr)
  | expr (e : Expr)
  | ite (c : Expr) (thn els : List Stmt)
  | while (c : Expr) (body : List Stmt)
  | ret (e : Option Expr)
  deriving Repr, Inhabited

/-- A function definition returning `int` or `void`, with `int` parameters. -/
structure Func where
  name : String
  params : List String
  body : List Stmt
  /-- `static` (internal linkage). -/
  isStatic : Bool := false
  returnsVoid : Bool := false
  deriving Repr, Inhabited

/-- A global `int` object (`count = 1`) or `int` array. An empty
initialiser means zero initialisation (`.bss`). -/
structure Global where
  name : String
  count : Nat := 1
  init : List Int32 := []
  isStatic : Bool := false
  deriving Repr, Inhabited

/-- A translation unit. Names that are used but not defined here are
external symbols, resolved by the linker. -/
structure TransUnit where
  name : String
  globals : List Global
  funcs : List Func
  deriving Repr, Inhabited

end VerifiedCC.Skeleton
