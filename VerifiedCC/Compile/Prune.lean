/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.DynOk
import VerifiedCC.Compile.Opt.Plan

/-!
# Pruning the unreachable blocks of a dynamic function

Milestone 9, docs/design/VLA.md section 4.3. Linearisation can leave
blocks no path from the entry reaches: it emits a block for every
labelled statement, whether or not a jump names the label, so a label
after a `return` keeps the code after it (C17 6.8.1p4: a label does not
change the flow; 6.8.6.4p2: the `return` has already left), and it can
drop a declaration's straight-line allocation while keeping such a block
(`int f(int n) { return 0; int a[n]; dead: a[0] = 7; return a[0]; }`).
`Cfg.DynOk` applies its stack rules (`DynOkWith`) to the reachable blocks
only, and its site count (`OneSite`) to every block, so removing an
unreachable block can change it (a second `dynAlloc s` there breaks the
count). Its checker decides it only for a dynamic function whose blocks
are all reachable
(the premise `AllReach` of `DynOk.check_iff`), and rejects one with an
unreached block (`DynOk.check_unreached`). So the pipeline first prunes
those blocks (`Cfg.prune`), after linearisation and again after the
middle end's passes, which establishes that premise for every dynamic
function (`Proof.Prune.pruneFunc_allReach`):

* only a function with a dynamic form (`Func.hasDyn`: a `DynDecl`, a
  `dynAlloc` or an `alloca`) is pruned; a static function is returned
  unchanged (`Proof.Prune.pruneFunc_static`), so today's outputs are;
* the blocks no path from the entry reaches (`Func.reachSet`, the
  depth-first search of SSA's checker, `Ssa.reachAvoid`) are removed,
  with their position entries (`IR/Pos.lean`, D1b1's rule for passes:
  `posAligned` holds of the output when it does of the input,
  `Proof.Prune.pruneFunc_posAligned`);
* a `DynDecl` is dropped only when no surviving instruction, `Term.ret`'s
  `first` or slot expression names it (`slotNames`), so that a reachable
  `free [s]` whose only `dynAlloc s` was pruned keeps `s` declared, and
  `Cfg.DynOk` rejects the missing site rather than `Cfg.Ok` an
  undeclared operand;
* the unit records, as **import witnesses** (`Cfg.Unit.imports`), each
  (symbol, kind) pair that only removed blocks referenced and that the
  unit does not define (docs/design/OPT.md, *Imports are kept*), so that
  the middle end's `imports` rule (`Proof.Opt.Foreign`) still counts it.

No execution runs an unreachable block, so the prune keeps the
semantics (`Proof.Prune.prune_refines`, `Proof/Prune/Sim.lean`); it
keeps `Cfg.Ok` (`Proof.Prune.prune_ok`) and the foreign pairs
(`Proof.Prune.prune_foreign`), and every block of each dynamic function
of its output is reachable (`Proof.Prune.pruneFunc_allReach`; a static
function keeps its unreachable blocks), so that, of an input with
`Cfg.Ok`, `DynOk.checkUnit` decides `Unit.DynOk` of the output
(`Proof.Prune.checkUnit_prune_iff`).
-/

namespace VerifiedCC.IR.Cfg

open VerifiedCC.Proof.Opt (RefKey funcRefs)
open VerifiedCC.Compile.Opt (keyOf kindOf definedSet)

/-- **The labels reachable from the entry**, as a set: those of the
depth-first search of SSA's checker (`Ssa.reachAvoid`), each a label of a
block of `f`. -/
def Func.reachSet (f : Func) : Std.HashSet Label :=
  .ofList (Ssa.reachAvoid f (Ssa.labelSet f) (Ssa.labelSet_mem f) (Ssa.succsIn f.index) none)

/-- The slots the blocks of `f` name: their instructions' (an `alloc`'s,
a `free`'s, a `dynAlloc`'s, and every `Expr.slot`), and their returns'
`first` (`funcRefs`). -/
def slotNames (f : Func) : Std.HashSet SlotId := .ofList ((funcRefs f).filterMap slotOfRef)

/-- The function with only its blocks reachable from the entry, and
their position entries. -/
def Func.pruneBlocks (f : Func) : Func :=
  let R := f.reachSet
  { f with blocks := f.blocks.filter (fun lb => R.contains lb.1), pos := f.pos.filter (fun lp => R.contains lp.1) }

/-- **The prune of a function**: for a function with a dynamic form, its
reachable blocks, and the dynamic slots they name; any other function
unchanged. -/
def pruneFunc (f : Func) : Func :=
  if f.hasDyn then
    let f₁ := f.pruneBlocks
    let N := slotNames f₁
    { f₁ with dyns := f.dyns.filter fun d => N.contains d.id }
  else f

/-- The (symbol, kind) pairs a function's blocks refer to. -/
def refPairs (f : Func) : List (SymRef × ForeignKind) :=
  (funcRefs f).filterMap fun k => (keyOf k).map fun p => (p.1, kindOf p.2)

/-- Keep the first of each element, with the elements seen so far and
the kept ones in reverse. -/
def dedupPairs.go : List (SymRef × ForeignKind) → Std.HashSet (SymRef × ForeignKind) → List (SymRef × ForeignKind) →
    List (SymRef × ForeignKind)
  | [], _, acc => acc.reverse
  | p :: ps, seen, acc => if seen.contains p then go ps seen acc else go ps (seen.insert p) (p :: acc)

/-- The first of each pair, in order. -/
def dedupPairs (ps : List (SymRef × ForeignKind)) : List (SymRef × ForeignKind) := dedupPairs.go ps {} []

/-- **The import witnesses of a prune** of unit `g` to the functions
`fs`: each (symbol, kind) pair the blocks of `g` refer to that no block
of `fs` refers to, that is not already a witness of `g`, and that `g`
does not define. -/
def pruneWitnesses (g : Unit) (fs : List Func) : List (SymRef × ForeignKind) :=
  let d := definedSet g
  let kept : Std.HashSet (SymRef × ForeignKind) := .ofList (fs.flatMap refPairs ++ g.imports)
  dedupPairs ((g.funcs.flatMap refPairs).filter fun p => !kept.contains p && !d.contains p.1)

/-- **The prune of a unit** (docs/design/VLA.md section 4.3): each
function pruned (`pruneFunc`), and the pairs only the removed blocks
referred to recorded as import witnesses. A unit with no dynamic
function is returned as it is, without computing its references. -/
def prune (g : Unit) : Unit :=
  if g.funcs.any Func.hasDyn then
    let fs := g.funcs.map pruneFunc
    { g with funcs := fs, imports := g.imports ++ pruneWitnesses g fs }
  else g

end VerifiedCC.IR.Cfg
