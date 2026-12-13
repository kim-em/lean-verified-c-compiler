/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Ok
import VerifiedCC.Proof.Select.Instr
import VerifiedCC.Proof.Select.Tiles

/-!
# Instruction selection: the top-level lemmas (lane D)

docs/design/COMPILER-ARCH.md, *Instruction selection* and *Interfaces
between lanes* (`Proof/*/Main.lean`).

Proved:

* `Select.slots g`: selection keeps every function's name, signature and
  slots, and the unit's target, globals and declarations
  (`Proof/Select/Ok.lean`).
* `Select.ok : Select.Shape g → (select g).Ok`, from the part of `Cfg.Ok`
  selection relies on, and `Select.ok_of_cfgOk : Cfg.Ok g → ShapeExtra g →
  (select g).Ok` (`Proof/Select/Ok.lean`). `ShapeExtra` is what `Cfg.Ok`
  does not state: distinct block parameters, declared slot references in
  expressions, distinct function names.
* `selExpr_correct`: every expression tile computes its expression's flat
  value (`flatVal`), writing only its scratch registers, without touching
  memory (`Proof/Select/Expr.lean`).
* `Expr.flat_eq_flatVal`: lane C's flat evaluation `Expr.feval`, where
  defined, is `flatVal` (`Proof/Select/Flat.lean`).
* `selInstr_flat`: for every instruction but a call, a flat step
  `Cfg.FAct.instr FL R (readOnly P FL) m i = some (temps, m')` is matched
  by its tile, run in a related activation (`ActRel`), to the same memory
  with registers holding `temps` (`Proof/Select/Tiles.lean`); `ptrDiff`
  for scales `0 < scale < 2 ^ 63` (`ScaleOk`).

Owed:

* the tiles of calls and terminators (edges with parallel parameter
  assignment) against the flat rules, and the entry block's parameter
  stores against `Cfg.bindParams`;
* `readOnly (gs.map select) FL = readOnlyB gs FL` and the reserved bytes
  of related stacks;
* `Select.correct`: for every `FL` and initial flat memory `f₀`,
  `Sem.Refines (Mx.lts (gs.map select) FL) (Mx.init FL f₀)
    (Cfg.flatLTS gs FL) (Cfg.flatInit FL f₀)`,
  by a backward simulation (`Sem.BSim`) whose relation is: the same
  memory, the same stack and frames, each activation related by
  `ActRel`, positions related tile by tile, index the `Mx` instructions
  left in the current tile; any `Mx` state is related to the flat `wrong`
  and `envWrong` (which `Mx`'s permissive environment allocation needs).

Owner: lane D.
-/
