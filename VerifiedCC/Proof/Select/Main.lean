/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Ok
import VerifiedCC.Proof.Select.Instr
import VerifiedCC.Proof.Select.Tiles
import VerifiedCC.Proof.Select.Correct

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
  `Cfg.FAct.instr FL R (fun x => !writable P FL a.heap x) m i = some (temps, m')` is matched
  by its tile, run in a related activation (`ActRel`), to the same memory
  with registers holding `temps` (`Proof/Select/Tiles.lean`); `ptrDiff`
  for scales `0 < scale < 2 ^ 63` (`ScaleOk`).

* `Select.correct`: for units `gs` with `∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g`,
  a layout with `FL.WF gs`, and an initial flat memory `f₀` that maps the
  stack `[FL.stackLo, FL.top)` (`Bridge.InitRel`'s `stackMapped` gives
  it),
  `Sem.Refines (Mx.lts (gs.map select) FL) (Mx.init FL f₀)
    (Cfg.flatLTS gs FL) (Cfg.flatInit FL f₀)`
  (`Proof/Select/Correct.lean`), by the backward simulation
  `Select.bsim` with relation `Select.R` (`Proof/Select/Sim.lean`,
  `Proof/Select/Rel.lean`): the same memory, with the stack mapped; the
  same stack and frames, nested; each activation's function-temporary
  registers holding the flat temporaries (`RegsOn`); positions related
  tile by tile, the index the `Mx` instructions left in the block; any
  `Mx` state related to the flat `wrong` and `envWrong` (which `Mx`'s
  permissive environment allocation needs). The pieces: instructions
  (`Sim.lean`), calls and entering a function (`Calls.lean`, with the
  entry block's zeroing and parameter stores against `Cfg.bindParams` in
  `Entry.lean`), terminators (`Terms.lean`), the environment
  (`Correct.lean`, `Env.lean`), symbols (`Syms.lean`: `readOnly`, `writable`, `findByAddr`,
  `findDef`, `symAt` of the selected units).

What `Select.correct` assumes beyond `Cfg.Ok` (`ShapeExtra.funcs`,
decided by `ShapeExtra.check`): a `ptrDiff`'s scale in `(0, 2 ^ 63)`; a
call's arguments and destination of its signature's types
(`Instr.sigOk`); a branch's edge arguments temporaries (both edges'
arguments are computed before the branch); each parameter's slot
declared and at least as large as the parameter's type.

Owner: lane D.
-/
