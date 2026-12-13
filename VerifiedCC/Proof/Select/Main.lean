/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Ok
import VerifiedCC.Proof.Select.Instr

/-!
# Instruction selection: the top-level lemmas (lane D)

docs/design/COMPILER-ARCH.md, *Instruction selection* and *Interfaces
between lanes* (`Proof/*/Main.lean`).

Proved:

* `Select.slots g`: selection keeps every function's name, signature and
  slots, and the unit's target, globals and declarations
  (`Proof/Select/Ok.lean`).
* `Select.ok : Select.Shape g → (select g).Ok`, from the part of `Cfg.Ok`
  selection relies on (`Proof/Select/Ok.lean`).
* `selExpr_correct`: every expression tile computes its expression's flat
  value (`flatVal`), writing only its scratch registers, without touching
  memory (`Proof/Select/Expr.lean`); `selSet_correct` and `selSet_star`:
  the tile of `x := e` as silent `Mx.lts` steps (`Proof/Select/Instr.lean`).

Owed (they need lane B's `Cfg.Ok` and lane C's `Cfg.flatLTS` and flat
`Expr` evaluation, not yet on this branch):

* `Cfg.Ok g → Select.Shape g`, closing `Cfg.Ok g → Mx.Ok (select g)`;
* `Expr.flat_eq_flatVal`: lane C's flat evaluation, where defined, is
  `flatVal`;
* the tiles of the other instructions and of terminators against the flat
  `Cfg` instruction rules;
* `Select.correct`: for every `FL`, the naming `nm` of the linked image,
  the stack top `top` and initial flat memory `f₀`,
  `Sem.Refines (Mx.lts nm (gs.map select) FL) (Mx.init top f₀)
    (Cfg.flatLTS gs FL) (Cfg.flatInit FL f₀)`,
  by a backward simulation whose relation is: the same memory, the same
  stack and frames, each temporary's register holding its flat value in
  its low bits (`RegsHold`), positions related tile by tile, index the
  `Mx` instructions left in the current tile.

Owner: lane D.
-/
