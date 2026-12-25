/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.LineRows

/-!
# Tests of the line rows (milestone 11, D2e0)

The model rows of a section's items and the lookup
(`VerifiedCCSpec/Target/X64/LineRows.lean`):

* `rows_offsets`, `rows_size`: a `.loc` is a row at its instruction's
  offset, past labels, CFI directives, padding and earlier instructions;
  the size counts the zero fill after the last instruction;
* `rows_label_between`, `rows_trailing`, `rows_two_locs`: a `.loc` not
  directly before an instruction (a label between, the section's end,
  another `.loc`) gives no rows;
* `at_first`, `at_between`, `at_next`, `at_last`, `at_end`,
  `at_before`, `at_empty`, `at_past_size`: an offset has the row whose range holds it,
  a coalesced instruction between rows the earlier row's, the end and
  offsets before the first row none, and every offset at or past the
  size none;
* `pos_named`, `pos_zero`, `pos_out`: a row's file names its file
  table entry, from 1; file 0 and a number past the table name none.
-/

namespace VerifiedCC.Target.LineRowsTests

open VerifiedCC.Target.X64.LineRows
open VerifiedAsm (Item)

/-- `ret`, one byte. -/
def ret : Item X86Asm.x86_64 := .kraken (.instr (.regular .W64 .W64 .ret false))

/-- A section: its start label, a CFI directive, a row, `ret`, padding
to 4, a row, `ret`, two bytes of fill. -/
def its : List (Item X86Asm.x86_64) :=
  [.kraken (.label "s"), .cfi .startproc, .loc 1 7 0, ret, .align 2 .explicit, .loc 2 9 3, ret, .zero 2]

theorem rows_offsets : rowsOf 0 its = some [⟨0, 1, 7, 0⟩, ⟨4, 2, 9, 3⟩] := by decide +kernel

theorem rows_size : sizeOf 0 its = some 7 := by decide +kernel

theorem rows_label_between : rowsOf 0 [.loc 1 1 0, .kraken (.label "x"), ret] = none := by decide +kernel

theorem rows_trailing : rowsOf 0 [ret, .loc 1 1 0] = none := by decide +kernel

theorem rows_two_locs : rowsOf 0 [.loc 1 1 0, .loc 1 2 0, ret] = none := by decide +kernel

/-- The program's one `.text` section is the code: its rows and size,
beside a data section; none with no `.text` section or two. -/
def textSec : VerifiedAsm.Section X86Asm.x86_64 := { name := .text, items := its }
def dataSec : VerifiedAsm.Section X86Asm.x86_64 := { name := .data, items := [.zero 4] }

theorem text_one : sectionsRows [dataSec, textSec] = some ([⟨0, 1, 7, 0⟩, ⟨4, 2, 9, 3⟩], 7) := by decide +kernel

theorem text_none : sectionsRows [dataSec] = none := by decide +kernel

theorem text_two : sectionsRows [textSec, textSec] = none := by decide +kernel

/-- Rows at 2 and 6 of a section of size 9. -/
def rs : List Row := [⟨2, 1, 10, 0⟩, ⟨6, 1, 11, 0⟩]

theorem at_first : rowAt rs 9 2 = some ⟨2, 1, 10, 0⟩ := by decide

theorem at_between : rowAt rs 9 5 = some ⟨2, 1, 10, 0⟩ := by decide

theorem at_next : rowAt rs 9 6 = some ⟨6, 1, 11, 0⟩ := by decide

theorem at_last : rowAt rs 9 8 = some ⟨6, 1, 11, 0⟩ := by decide

theorem at_end : rowAt rs 9 9 = none := by decide

theorem at_before : rowAt rs 9 1 = none := by decide

theorem at_empty : rowAt [] 9 0 = none := by decide

/-- Past the size, also before a later row: rows at 2 and 10 of a
section of size 8. -/
theorem at_past_size : rowAt [⟨2, 1, 10, 0⟩, ⟨10, 1, 11, 0⟩] 8 8 = none := by decide

theorem pos_named : Row.pos ["a.c", "sub/h.h"] ⟨0, 2, 3, 4⟩ = some ("sub/h.h", 3, 4) := by decide

theorem pos_zero : Row.pos ["a.c"] ⟨0, 0, 3, 4⟩ = none := by decide

theorem pos_out : Row.pos ["a.c"] ⟨0, 2, 3, 4⟩ = none := by decide

end VerifiedCC.Target.LineRowsTests
