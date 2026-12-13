/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc

/-!
# `Cfg`: the control-flow-graph language

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *Cfg*). The
target-neutral middle end: each function is a graph of basic blocks over
the shared instructions (`IR.Instr`), with explicit slot allocation and
release (`alloc`, `free`) in place of `Lc`'s scopes.

**Block parameters.** A block has typed parameters, and every edge
passes arguments to them, transferred simultaneously when the edge is
taken (loop back edges included). Milestone 3 produces only blocks
without parameters (temporaries are mutable). Milestone 7's SSA form is
this same language under the invariant `Cfg.Ssa` (each temporary
defined once, definitions dominating their uses at the use site, edge
arity and types matching), checked by a proved checker, so that SSA
construction, the SSA optimisations of milestone 8, and the memory bridge
all work on one syntax and one semantics.

Two semantics, one syntax (both open semantics of a list of units, with
the C semantics' events and environment):
* over block memory (`IR/Cfg/Sem.lean`, lane B): the C memory model,
  `C.Mem`, unchanged;
* over flat memory (`IR/Cfg/Flat.lean`, lane C): bytes, a machine stack
  and a frame layout (`Bridge.FlatLayout`). The memory bridge is the
  refinement between the two, for the same program.

Invariants that are not structural (labels defined once, edges to
defined blocks with matching arity and types, slots declared, the entry
block without parameters) are `Cfg.Ok`, decided by a checker with a
soundness proof (lane B).

Owner: lane B.
-/

namespace VerifiedCC.IR.Cfg

open VerifiedCC.IR

/-- An instruction of a basic block. -/
inductive Inst where
  | op (i : Instr)
  /-- Start the lifetime of a new instance of slot `s` (indeterminate
  contents). -/
  | alloc (s : SlotId)
  /-- End the lifetime of the current instances of `slots`. -/
  | free (slots : List SlotId)
  deriving Repr

/-- A jump to a block, with the arguments for its parameters. -/
structure Edge where
  target : Label
  args : List AExpr
  deriving Repr

inductive Term where
  | jump (e : Edge)
  /-- To `t` if the integer is nonzero, else to `f`. -/
  | branch {w : Bits} {s : Bool} (c : Expr (.int w s)) (t f : Edge)
  /-- Return, after the slots still allocated have been freed by `free`
  instructions (the lowering frees them on every route). -/
  | ret (v : Option AExpr)
  deriving Repr

structure Block where
  params : List ATemp
  body : List Inst
  term : Term
  deriving Repr

structure Func where
  name : SymRef
  sig : Sig
  slots : List SlotDecl
  /-- At entry the parameter slots are allocated and hold the arguments,
  as for `Lc`. -/
  params : List (SlotId × Sty)
  entry : Label
  blocks : List (Label × Block)
  deriving Repr

structure Unit where
  target : String
  globals : List Lc.Global
  decls : List Lc.FuncDecl
  funcs : List Func
  deriving Repr

end VerifiedCC.IR.Cfg
