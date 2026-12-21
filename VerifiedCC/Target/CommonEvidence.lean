/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
# The input witness of a link with commons (docs/design/COMMON-EVIDENCE.md, section 3)

The parsed evidence the linked-image check reads when one of our units
contributes a common (`ourCommonNames`, issue #1068): the selected static
inputs of the link, by occurrence, with their own symbol and section
tables, and GNU ld's map records about them (the input-section rows with
the statement that selected each, the symbol rows under them, the active
script assignments and the common table).

This module only defines the data. The driver collects it (`Driver`,
from the map `-Map` wrote and the input files), and
`ImageCommons.checkFileCommons` checks it against the image and the
replayed units. Everything here is trusted tooling: the check's verdict
is about the witness it is given, and the standalone correspondence
premise (TRUST.md) is that the witness is the real link's.
-/

namespace VerifiedCC.Target.CommonEvidence

/-- Where an input symbol is defined (its `st_shndx`, and `st_value`). -/
inductive InputPlace where
  /-- `SHN_UNDEF`. -/
  | undef
  /-- `SHN_COMMON` (`large = false`) or `SHN_X86_64_LCOMMON` (`large =
  true`): a common request of `size` bytes aligned to `align`
  (`st_value`). -/
  | common (size align : Nat) (large : Bool)
  /-- Defined in the input's section `index`, at offset `value`. -/
  | section (index : Nat) (value : Nat)
  /-- `SHN_ABS` or any other reserved index. -/
  | other (shndx : Nat) (value : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- One `.symtab` row of an input (all but its `STT_SECTION` and
`STT_FILE` rows). -/
structure InputSym where
  /-- Its index in the input's `.symtab` (row identity). -/
  index : Nat
  name : String
  bind : Nat
  type : Nat
  /-- `st_other`'s visibility. -/
  vis : Nat
  place : InputPlace
  /-- `st_size`. -/
  size : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- One section of an input, by its section index. -/
structure InputSec where
  name : String
  type : Nat
  flags : Nat
  size : Nat
  /-- `sh_addralign`. -/
  align : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- One selected static input, by occurrence. -/
structure InputObj where
  /-- The occurrence's identity: distinct across `InputWitness.inputs`
  (else the check refuses), and independent of the input's position
  there (the collector numbers the archive table's members first, then
the `LOAD` rows' objects, each in map order; the check
  reads the inputs in the order of their identities,
  `ImageCommons.canonWitness`). -/
  occ : Nat
  /-- As the map spells it (`a.o`, `lib.a(m.o)`, a thin member's path). -/
  name : String
  /-- Its lean-cc unit records (the notes it carries). -/
  notes : List String
  /-- Its sections, by section index (index 0 is the null section). -/
  secs : List InputSec
  /-- Its `.symtab` rows, `STT_SECTION` and `STT_FILE` rows left out. -/
  syms : List InputSym
  deriving Repr, BEq, Inhabited

/-- One input-section row of the map (`Discarded input sections` or the
memory map). -/
structure MapRow where
  /-- The input section's name. -/
  name : String
  /-- The file that gave it, as the map spells it. -/
  owner : String
  /-- The output section; `none` in the discarded list. -/
  out : Option String
  addr : Nat
  size : Nat
  /-- The statement that selected it: the index of the nearest selector
  line above it, and that line's text (`none` in the discarded list). -/
  stmt : Option (Nat × String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- One symbol row of the memory map: the index (in `InputWitness.rows`)
of the input-section row it belongs to, its address, and its text as the
map prints it (verbatim). -/
structure SymRow where
  row : Nat
  addr : Nat
  text : String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- One active script assignment of the memory map: its address (the
printed or bracketed final value) and its target name. -/
structure Assign where
  addr : Nat
  target : String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- One row of the map's *Allocating common symbols* table. -/
structure CommonRow where
  name : String
  size : Nat
  /-- The file that gave the allocated request, as the map spells it. -/
  file : String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- **The input witness** (section 3): one witnessed input selection. -/
structure InputWitness where
  /-- The selected static inputs, by occurrence. -/
  inputs : List InputObj
  /-- Input-section rows, kept and discarded, in map order. -/
  rows : List MapRow
  /-- Symbol rows under the kept rows, in map order. -/
  symRows : List SymRow
  /-- Active script assignments. -/
  assigns : List Assign
  /-- The common table. -/
  allocs : List CommonRow
  /-- The `LOAD` rows naming shared objects (diagnostics only). -/
  loads : List String
  /-- The image's direct dependencies, its `DT_NEEDED` entries. -/
  needed : List String
  deriving Repr, BEq, Inhabited

end VerifiedCC.Target.CommonEvidence
