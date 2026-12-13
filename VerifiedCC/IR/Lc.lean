/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Instr
import LeanCFrontend.Ast.Program

/-!
# `Lc`: lowered C

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *Lc*). The output
of the lowering from the frontend's elaborated AST. Compared with the
AST, an `Lc` function has:

* one evaluation order: the lowering picks one of the orders the C
  semantics permits (`Plug`), so `Lc` is deterministic up to the memory
  model's choices (addresses, NaN payloads in later slices) and the
  environment;
* side effects only in instructions (`IR.Instr`), operands pure
  (`IR.Expr`) and typed by construction;
* `&&`, `||`, `?:` as control flow; conversions explicit (`Expr.conv`);
  pointer arithmetic scaled (`Instr.ptrAdd`);
* structured control flow only: blocks with numbered exits, loops,
  conditionals (`while`, `do`, `for`, `break` and `continue` all lower to
  `block`/`loop`/`exit`);
* every automatic object still a memory object (a slot), allocated on
  entry to its scope and freed on every exit from it, as in the C
  semantics (C11 6.2.4p6). Promotion of slots to temporaries is a
  milestone-8 optimisation, not part of the lowering, so that the C-to-Lc
  simulation needs no memory injection (the memories are equal).

The semantics (`IR/Lc/Sem.lean`, lane A) reuses the C semantics' values,
memory, events and environment (`C.Val`, `C.Mem`, `C.Event`,
`C.EnvSpec`), and is an open semantics of a list of units, as the C
semantics is (`C.Linked`).

Owner: lane A.
-/

namespace VerifiedCC.IR.Lc

open VerifiedCC.IR

inductive Stmt where
  | skip
  | instr (i : Instr)
  | seq (a b : Stmt)
  /-- Branch on an integer being nonzero. Pointer truth values are taken
  first with `Instr.ptrTruth`. -/
  | ite {w : Bits} {s : Bool} (c : Expr (.int w s)) (a b : Stmt)
  /-- A block that `exit 0` inside it (not inside a nested `block` or
  `loop`) leaves. -/
  | block (body : Stmt)
  /-- Run `body` for ever; leave it with `exit`. -/
  | loop (body : Stmt)
  /-- Leave the `n + 1` innermost enclosing `block`s and `loop`s. -/
  | exit (n : Nat)
  /-- Allocate the slots `slots` (new instances, indeterminate contents),
  run `body`, and free them on every way out (falling through, `exit`,
  `ret`). -/
  | scope (slots : List SlotId) (body : Stmt)
  | ret (v : Option AExpr)
  deriving Repr

/-- A function definition. The parameters are slots, allocated and
initialised from the arguments at entry (C11 6.9.1p10). -/
structure Func where
  name : SymRef
  sig : Sig
  /-- Every automatic object: parameters and block-scope objects. -/
  slots : List SlotDecl
  /-- The parameters' slots, in order, with their types. -/
  params : List (SlotId × Sty)
  body : Stmt
  deriving Repr

/-- A global object: the frontend's flattened initialiser (zero runs,
integers, symbol addresses) is kept as the frontend gives it. -/
structure Global where
  name : SymRef
  size : Nat
  align : Nat
  readOnly : Bool
  /-- `none` for a declaration (defined elsewhere). -/
  init : Option (Array LeanCFrontend.Ast.DataItem)
  deriving Repr

/-- A function the unit declares but does not define, with its
signature (an external function, or another unit's). -/
structure FuncDecl where
  name : SymRef
  sig : Sig
  deriving Repr

/-- A translation unit. -/
structure Unit where
  /-- The frontend's target name (`LeanCFrontend.Target.name`). -/
  target : String
  globals : List Global
  decls : List FuncDecl
  funcs : List Func
  deriving Repr

end VerifiedCC.IR.Lc
