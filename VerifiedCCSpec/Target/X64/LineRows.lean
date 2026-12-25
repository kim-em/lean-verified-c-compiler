/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Obj

/-!
# The line rows of a compiled unit (milestone 11, D2e0)

What source position a debugger displays for an address of a unit's code
(docs/design/DEBUG-LOCATIONS.md, section 8, D2e0). The position is the
line row whose range holds the address, from the unit's line table, which
the assembler writes into `.debug_line` from the program's `.loc` items
and file table (`Program.files`). This file is the meaning of those rows,
on the compiled unit's own program; the driver reads the line table of
each object and image back and checks that it holds exactly these rows
(`Driver/DebugRead.lean`, docs/TRUST.md).

* **The rows** (`textRows`). A unit's code is its one `.text` section. A
  `.loc file line column` item is a row at the section offset of the
  instruction that follows it, which must come directly after it (the
  emitter writes it so, `Backend/X64/Lines.lean`'s `locsFollowed_locate`;
  `as` attaches a `.loc` to the next instruction it assembles, and this
  model does not describe what it does with a `.loc` followed by
  anything else, so the rows are then none). Offsets advance by the
  object model's sizes (`itemDir`, the sizes `Object.Models` ties to the
  linked code). The rows end at the section's size.
* **The lookup** (`rowAt`). An offset of the section has the row whose
  range holds it: from the row's offset up to the next row's, the last
  one up to the section's end. Before the first row, or at or past the
  end, there is none.
* **The displayed position** (`Row.pos`): the row's file, as the name the
  file table gives its number (from 1), its line and its column.

No statement uses these yet: the claim that will is D2a2 (ledger 230).
-/

namespace VerifiedCC.Target.X64.LineRows

open VerifiedCC.Backend.X64
open VerifiedAsm (Item Section SectionName)

/-- A line row: a section offset, and the file number (from 1, into the
file table), line and column of the `.loc` item there. -/
structure Row where
  off : Nat
  file : Nat
  line : Nat
  column : Nat
  deriving DecidableEq, Repr

/-- The rows of a section's items, from offset `pos` (see the module
documentation); `none` when a `.loc` is not directly followed by an
instruction, or the object model has no directive for an item. -/
def rowsOf : Nat → List (Item X86Asm.x86_64) → Option (List Row)
  | _, [] => some []
  | pos, .loc f l c :: rest =>
    match rest with
    | .kraken (.instr _) :: _ => (rowsOf pos rest).map (⟨pos, f, l, c⟩ :: ·)
    | _ => none
  | pos, .cfi _ :: its => rowsOf pos its
  | pos, .comm _ :: its => rowsOf pos its
  | pos, it :: its => do
    let d ← itemDir pos it
    rowsOf (pos + d.size) its

/-- The size of a section's items in the object model, from offset
`pos` (`itemsModel`). -/
def sizeOf (pos : Nat) (its : List (Item X86Asm.x86_64)) : Option Nat :=
  (itemsModel pos its).map fun ds => (ds.map (·.size)).sum

/-- The line rows of a unit's program and its code's size: the rows of
its one `.text` section, and that section's size; `none` when the
program has no `.text` section or more than one, or when the section's
rows or size are none. -/
def textRows (o : Object) : Option (List Row × Nat) :=
  match o.asm.sections.filter (·.name == .text) with
  | [s] => do
    let rs ← rowsOf 0 s.items
    let n ← sizeOf 0 s.items
    return (rs, n)
  | _ => none

/-- The row whose range holds the section offset `off`, among the rows
`rs` of a section of size `size` (see the module documentation). -/
def rowAt : List Row → Nat → Nat → Option Row
  | [], _, _ => none
  | [r], size, off => if r.off ≤ off ∧ off < size then some r else none
  | r :: s :: rs, size, off =>
    if r.off ≤ off ∧ off < s.off then some r else rowAt (s :: rs) size off

/-- The source position a row displays: the name of its file in the file
table `files` (numbered from 1), its line and its column. -/
def Row.pos (files : List String) (r : Row) : Option (String × Nat × Nat) :=
  if r.file = 0 then none else (files[r.file - 1]?).map fun n => (n, r.line, r.column)

end VerifiedCC.Target.X64.LineRows
