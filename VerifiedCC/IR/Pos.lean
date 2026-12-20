/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Types
import LeanCFrontend.Diagnostic
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Source positions through the passes

Milestone 11, D1b1 (docs/design/HARDENING.md, *D: debug information*).
Each function of `Lc`, `Cfg` and `Mx` carries, beside its code, the
presumed source positions of that code: annotations that no semantics
reads (no definition of `IR/Lc/Sem.lean`, `IR/Cfg/Sem.lean`,
`IR/Cfg/Flat.lean` or `Backend/X64/Mx/Sem.lean` mentions them), which
emission's line rows (D1b2) consume. The main theorems are about the
compiled code, whatever the positions say.

* `Lc.Func.pos`: one position per node of the body, in pre-order
  (`Lc.Stmt.size` of them, for a lowered function: `sitePos_length`; a
  function built otherwise may have none).
* `Cfg.Func.pos` and `Mx.Func.pos`: a table by block label (`PosTable`),
  each block's `BlockPos` listing one position per instruction of its
  body, index by index, and one for its terminator. A table may leave a
  block out (all its code then has no position); `posAligned` checks
  that every block it lists is one of the function's, listed once, with
  as many body positions as instructions.
* `declPos`, at every level: the position of the function's definition,
  for D1b2's rows before the function's first positioned code (the
  prologue) and for a function whose table fails `posAligned`; later
  code with no position continues the previous row.

The positions are those of full expressions: every instruction of a full
expression's code has that expression's position, and a statement with
no expression (`break`, `goto`, a bare `return`) has the position of the
nearest enclosing statement that has one, or, with none, the
definition's (until D1b4). An initialisation has its first stored
value's position, else (a string literal's, whose step has no position
in the frontend, or only zeroing) its declarator's. A `for` has its
condition's position, else its step's, else, with a first clause, the
clause's (an expression's, or a declaration's first object's
initialisation's, else that object's declarator's), and that is the
position its body's statements without an expression see. An expression's position is its frontend
`loc` after the frontend's normalisation: a `_Generic` or
`__builtin_expect` has its surviving expression's (the selected
association's, the first argument's), and a GNU `return e;` in a `void`
function, which the frontend makes `{ e; return; }`, has its `return`
at the bare return's position (both #896).

**The rule for passes.** A pass that rebuilds a function keeps `pos` in
step with its code, by label and index: a kept instruction or
terminator keeps its position; an instruction it adds takes the
position of the instruction or terminator it derives from, or none for code no source
construct gives (a parallel move); one it removes takes its position
with it; instructions it reorders take theirs with them; a block it adds
has its own entry or none, and a block it deletes loses its entry.
`posAligned` (`PosTable.aligned`, for any code) checks the table's
shape, and the tests run it after every pass.
-/

namespace VerifiedCC.IR

/-- A presumed source position (C17 6.10.4: after `#line`): the file
name, copied verbatim from the frontend's `SrcPos.file` (after the
frontend has interpreted the directive's string literal), and the line. No column: the
line rows (D1b2, `Backend/X64/Lines.lean`) write none (D1b3 refuses
`-gcolumn-info` at a positive debug level), though DWARF's line program
has a column. Neither is checked here; what the line table accepts is
the rows' (`Lines.rowOf`: a refused name or line gets the placeholder
row). -/
structure LinePos where
  file : String
  line : Nat
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- The presumed position of a frontend position. -/
def LinePos.ofFrontend (p : LeanCFrontend.SrcPos) : LinePos := { file := p.file, line := p.line }

/-- The positions of one block's code: one per instruction of its body,
in order (`none`: no source position), and its terminator's. -/
structure BlockPos where
  body : List (Option LinePos) := []
  term : Option LinePos := none
  deriving DecidableEq, Repr, Inhabited

/-- A function's positions, by block label. -/
abbrev PosTable := List (Label × BlockPos)

/-- The positions of block `l` (none for a block the table does not list). -/
def PosTable.find (t : PosTable) (l : Label) : Option BlockPos := (t.find? (·.1 == l)).map (·.2)

/-- The label of the first invalid entry of `t`, in table order: one
whose label is not one of the blocks `lens` (the labels with their
bodies' lengths), or repeats an earlier entry's (a label's first entry
is not itself invalid for the repeat), or whose body positions are not
as many as the block's instructions. -/
def PosTable.misaligned (lens : List (Label × Nat)) (t : PosTable) : Option Label :=
  let m : Std.HashMap Label Nat := lens.foldl (fun m ln => if m.contains ln.1 then m else m.insert ln.1 ln.2) {}
  go m {} t
where
  go (m : Std.HashMap Label Nat) (seen : Std.HashSet Label) : PosTable → Option Label
    | [] => none
    | (l, bp) :: t =>
      if seen.contains l then some l
      else match m.get? l with
        | some n => if bp.body.length == n then go m (seen.insert l) t else some l
        | none => some l

/-- The table's shape is that of the blocks `lens`. -/
def PosTable.aligned (lens : List (Label × Nat)) (t : PosTable) : Bool := (t.misaligned lens).isNone

/-- A table, indexed by label (its first entry for each). -/
abbrev PosIndex := Std.HashMap Label BlockPos

def PosTable.index (t : PosTable) : PosIndex :=
  t.foldl (fun m lb => if m.contains lb.1 then m else m.insert lb.1 lb.2) {}

/-- The positions of block `l`'s body, with none for each of its `n`
instructions when the table does not list it. -/
def PosIndex.bodyOf (t : PosIndex) (l : Label) (n : Nat) : List (Option LinePos) :=
  match t.get? l with
  | some bp => bp.body
  | none => List.replicate n none

/-- The position of block `l`'s terminator. -/
def PosIndex.termOf (t : PosIndex) (l : Label) : Option LinePos := (t.get? l).bind (·.term)

/-- `PosIndex.bodyOf` of the table. -/
def PosTable.bodyOf (t : PosTable) (l : Label) (n : Nat) : List (Option LinePos) := t.index.bodyOf l n

/-- `PosIndex.termOf` of the table. -/
def PosTable.termOf (t : PosTable) (l : Label) : Option LinePos := t.index.termOf l

end VerifiedCC.IR
