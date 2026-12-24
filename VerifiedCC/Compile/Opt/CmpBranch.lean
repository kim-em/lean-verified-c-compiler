/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.Live

/-!
# Compare-and-branch: a comparison substituted into its branch (B3)

docs/design/OPT.md, sections 3.2, 3.3 (*B3*) and 8 (PR 2b-ii). Lowering
gives the condition of an `if (a < b)` as a temporary: the block ends
`x := a < b` and branches on `x`. This pass substitutes the comparison
into the branch and drops the assignment, `branch (a < b)`, so that
selection's compare-and-branch case (`Select.cmpBranchK`, PR 2b-i)
branches on the comparison's own flags instead of materialising a 0/1
value and comparing it with zero.

A block is rewritten when

* its last instruction is `x := cmp op a b` (`x` of type `int`), and its
  terminator a branch on the temporary `x` itself (`cbSplit`);
* `x` is read exactly once in the whole function (`useCount`): by that
  branch. So nothing else reads the value the assignment gave (no other
  instruction, terminator or edge argument, of any block), and the
  comparison does not read `x` itself.

Edge arguments are never substituted into. Nothing else changes: every
block, label, edge, parameter, slot and header is kept, and a block's
other instructions are kept in order. The position table follows the
code (`cbPos`): a rewritten block's entry loses the position at the
assignment's index, if it has one, and its branch keeps its own.

The comparison moves from the assignment to the branch unevaluated in
between, so it reads the same temporaries there: in the rewritten code
`x` is read nowhere (`Proof/Opt/CmpBranchCode.lean`, `not_read`), so the
input's and the output's temporaries agree on every temporary the
output reads.

A function counts as changed when the rewritten function is smaller
(`funcSize`, the number of expression nodes): each rewritten block loses
exactly one node (the assignment's comparison moves to the branch,
whose temporary goes), and nothing else changes.
-/

namespace VerifiedCC.Compile.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg

/-- The temporaries a block reads, in order: its instructions' operands,
then its terminator's (`Term.uses`: the condition, then the edges'
arguments). A temporary appears once per read. -/
def blockUses (b : Block) : List ATemp := b.body.flatMap Inst.uses ++ b.term.uses

/-- How many times function `f` reads temporary `x`, over all its blocks. -/
def useCount (f : Func) (x : ATemp) : Nat := (f.blocks.flatMap fun lb => blockUses lb.2).count x

/-- **A block's candidate** (`body`, `term`): its last instruction is
`x := cmp op a b` and its terminator a branch on `x`. Gives `x`, the
body without the assignment, and the branch on the comparison. -/
def cbSplit (body : List Inst) (term : Term) : Option (ATemp × List Inst × Term) :=
  match body.getLast?, term with
  | some (.op (.set x (.cmp op a b))), .branch (w := w) (s := s) (.temp y) tE fE =>
    if (⟨.int w s, y⟩ : ATemp) = ⟨.cint, x⟩ then
      some (⟨.cint, x⟩, body.dropLast, .branch (.cmp op a b) tE fE)
    else none
  | _, _ => none

/-- **How many times each temporary is read** in function `f`, counted
in one walk over its blocks (`useCount` is the same count, one
temporary at a time: `Proof/Opt/CmpBranchCode.lean`, `useCounts_getD`). -/
def useCounts (f : Func) : Std.HashMap ATemp Nat :=
  (f.blocks.flatMap fun lb => blockUses lb.2).foldl (fun m x => m.insert x (m.getD x 0 + 1)) {}

/-- **The rest of a block, rewritten**, given the function's read counts
`cnt`: the candidate's code if its temporary is read once, else the code
itself. On a whole block it is the block's rewriting; on the rest of a
block after some of its instructions ran it is the rest of the rewritten
block. -/
def cbCodeWith (cnt : ATemp → Nat) (body : List Inst) (term : Term) : List Inst × Term :=
  match cbSplit body term with
  | some (x, body', term') => if cnt x = 1 then (body', term') else (body, term)
  | none => (body, term)

/-- `cbCodeWith` for function `f`'s own counts (`useCount`). -/
def cbCode (f : Func) : List Inst → Term → List Inst × Term := cbCodeWith (useCount f)

/-- A block, rewritten, given the read counts `cnt`. -/
def cbBlockWith (cnt : ATemp → Nat) (b : Block) : Block :=
  let c := cbCodeWith cnt b.body b.term
  { b with body := c.1, term := c.2 }

/-- Whether `cbBlockWith cnt b` drops `b`'s last instruction. -/
def cbDropsWith (cnt : ATemp → Nat) (b : Block) : Bool :=
  match cbSplit b.body b.term with
  | some (x, _, _) => cnt x == 1
  | none => false

/-- **The positions of the rewritten function** (`IR/Pos.lean`'s rule for
passes), given the read counts `cnt`: the dropped assignment takes its
position with it, and the branch keeps its own. An entry describes the
first block with its label (`PosTable.misaligned`), so the entry of a
label whose first block is rewritten loses the body position at the
assignment's index (the block's last, `body.length - 1`), if it has one;
every other position, every other entry and the table's order are kept.
An aligned table stays aligned; in a table too short or too long for its
block, the positions of the kept instructions stay where they were. -/
def cbPosWith (cnt : ATemp → Nat) (f : Func) : PosTable :=
  let drops : Std.HashMap Label (Option Nat) :=
    f.blocks.foldl (fun m lb => if m.contains lb.1 then m else
      m.insert lb.1 (if cbDropsWith cnt lb.2 then some (lb.2.body.length - 1) else none)) {}
  f.pos.map fun lp => match drops.get? lp.1 with
    | some (some i) => (lp.1, { lp.2 with body := lp.2.body.eraseIdx i })
    | _ => lp

/-- `cbPosWith` for function `f`'s own counts. -/
def cbPos (f : Func) : PosTable := cbPosWith (useCount f) f

/-- A function's blocks and positions rewritten, given its read counts. -/
def cbFuncWith (cnt : ATemp → Nat) (f : Func) : Func :=
  { f with blocks := f.blocks.map fun lb => (lb.1, cbBlockWith cnt lb.2), pos := cbPosWith cnt f }

/-- **A function rewritten**: each of its blocks, and its positions, with
its read counts computed once (`useCounts`), so that the pass is linear
in the function's size but for the hash maps. -/
def cbFunc (f : Func) : Func :=
  let m := useCounts f
  cbFuncWith (fun x => m.getD x 0) f

end VerifiedCC.Compile.Opt
