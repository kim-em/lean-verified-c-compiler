/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Ok
import VerifiedCC.Proof.Select.Instr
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
* `selExpr_shape`, `exprTile`: whether or not an expression evaluates,
  its tile's result is of the tiler's shape; where it does, the tile
  computes its flat value, writing only its scratch registers, without
  touching memory, for any optional rules (`Proof/Select/Tiler.lean`),
  from each rule's `ExprSound` (`Proof/Select/Sound.lean` for the
  baseline rules) and `ScratchSsa` (`Proof/Select/Scratch.lean`).
* `Expr.flat_eq_flatVal`: lane C's flat evaluation `Expr.feval`, where
  defined, is `flatVal` (`Proof/Select/Flat.lean`).
* `selInstr_flat`: for every instruction but a call or a volatile access, a flat step
  `Cfg.FAct.instr FL R (fun x => !writable P FL a.heap x) m i = some (temps, m')` is matched
  by its tile, run in a related activation (`ActRel`), to the same memory
  with registers holding `temps` (`Proof/Select/Tiler.lean`), from the
  rule's `InstrSound`, for instructions that are `Rules.Legal` (a
  `ptrDiff`'s scale in `0 < scale < 2 ^ 63`).
* `selExpr_in`, `tileInstr_in`: a tile names only its source's slots and
  symbols, and contains no call (`Proof/Select/Refs.lean`), from each
  rule's `RefsOk`.

* `Select.correct_units O`, each unit `u` of a link selected with its own
  optional rules and compare-and-branch mode `O u` (milestone 8's per-unit
  optimisation levels): for
  units `gs` with `∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g`, a layout with
  `FL.WF gs`, and an initial flat memory `f₀` that maps the stack
  `[FL.stackLo, FL.top)` (`Bridge.InitRel`'s `stackMapped` gives it),
  `Sem.Refines (Mx.lts (selUnits O gs) FL (.windows FL)) (Mx.init FL f₀)
    (Cfg.flatLTS gs FL) (Cfg.flatInit FL f₀)`
  (`Proof/Select/Correct.lean`; `Main.Chain.refines` uses it with each
  unit's `X64.rulesFor` and `X64.cmpBrFor` of its options). Its corollaries:
  `Select.correct_pairs ps` (`ps : List ((List Rules.Rule × Bool) × Cfg.Unit)`,
  each unit with the rules and mode it is paired with), `Select.correct_per ps`
  (`ps : List (Compile.Opts × Cfg.Unit)`, each unit with `selectFor` of
  its options), and the special case of one list `opt` and mode `cb` for
  every unit, `Select.correct_with opt cb`, with
  `Mx.lts (gs.map (selectWith opt cb)) FL (.windows FL)`, and
  `Select.correct` (`opt = Rules.opt`, `cb = true`). The proof is by the backward simulation
  `Select.bsim` with relation `Select.RS`: `Select.R`
  (`Proof/Select/Sim.lean`, `Proof/Select/Rel.lean`) to a flat state
  that agrees with the flat semantics' state on every activation's live
  temporaries (`SEq`, `Proof/Select/Live.lean`; so the entry zeroes only
  the live temporaries' registers). `R`: the same memory, with the stack mapped; the
  same stack and frames, nested; for each activation, the registers of
  the temporaries in `selTemps` holding those temporaries' flat values
  (`RegsOn`); positions related
  tile by tile, the index the `Mx` instructions left in the block; any
  `Mx` state related to the flat `wrong` and `envWrong` (which `Mx`'s
  permissive environment allocation needs). The pieces: instructions
  (`Sim.lean`), calls and entering a function (`Calls.lean`, with the
  entry block's zeroing and parameter stores against `Cfg.bindParams` in
  `Entry.lean`), volatile accesses (`Vol.lean`), terminators (`Terms.lean`), the environment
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
