/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Obj

/-!
# The line rows of a compiled unit (milestone 11, D2e0)

The raw DWARF row lookup in a unit's line table, which the assembler
writes into `.debug_line` from the program's `.loc` items and file
table (`Program.files`): for an offset of the unit's code, the row
whose range holds it (milestone 11's D2 design note, section 8, D2e0:
docs/design/DEBUG-LOCATIONS.md, added by PR #1638; docs/TRUST.md, *The
line rows read back*, is this checkout's account). This file is the
meaning of those rows, on the compiled unit's own program. The driver
checks that a line table holds exactly these rows at two points
(`Driver/DebugRead.lean`, `verdict`): at a checked link, in each input
(an object, an `ld -r` object, an archive member) holding a unit record;
and at `--check-image`, in the image, for each unit its records name
that the link kept, when the image has its debug sections. Which address a debugger
looks up for a frame (a caller's return address less one, say), and how
a tool names a file when the table's entries 0 and 1 differ, are the
tool's own and not described here.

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
* **The position** (`Row.pos`): the row's file, as the name the file
  table gives its number (from 1, as DWARF 5 numbers `.file` entries
  after the unit's entry 0), its line and its column.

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

/-- The line rows of a program's sections `ss` and its code's size: the
rows of its one `.text` section, and that section's size; `none` when
there is no `.text` section or more than one, or when the section's rows
or size are none. -/
def sectionsRows (ss : List (VerifiedAsm.Section X86Asm.x86_64)) : Option (List Row × Nat) :=
  match ss.filter (·.name == .text) with
  | [s] => do
    let rs ← rowsOf 0 s.items
    let n ← sizeOf 0 s.items
    return (rs, n)
  | _ => none

/-- The line rows of a unit's program and its code's size
(`sectionsRows` of its sections). -/
def textRows (o : Object) : Option (List Row × Nat) := sectionsRows o.asm.sections

/-- The row whose range holds the section offset `off`, among the rows
`rs` of a section of size `size` (see the module documentation); none
at or past `size`, whatever the rows. -/
def rowAt : List Row → Nat → Nat → Option Row
  | [], _, _ => none
  | [r], size, off => if r.off ≤ off ∧ off < size then some r else none
  | r :: s :: rs, size, off =>
    if r.off ≤ off ∧ off < s.off ∧ off < size then some r else rowAt (s :: rs) size off

/-- The source position a row gives: the name of its file in the file
table `files` (numbered from 1), its line and its column. -/
def Row.pos (files : List String) (r : Row) : Option (String × Nat × Nat) :=
  if r.file = 0 then none else (files[r.file - 1]?).map fun n => (n, r.line, r.column)

end VerifiedCC.Target.X64.LineRows
