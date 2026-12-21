/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Ptrdiff.Spec
import TrackerTheorems.Ptrdiff.Model
import TrackerTheorems.Decimal
import TrackerTheorems.Logic.InitStatic

/-!
# ptrdiff: its static in the startup memory

The linked unit's symbols are `table` (block 0, the unit's
`static int table[12] = {3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8};`),
`putchar`, `find`, `print_long` and `main` (blocks 1 to 4), and it has
no string literals. In a startup memory (`C.InitMem`) `table`'s block is
the unit's private, writable, 48-byte object holding the little-endian
bytes of the twelve `int`s of `Output.lean`'s `table` (`init_table`), by
the generic lemmas of `TrackerTheorems/Logic/InitStatic.lean`. An
unshared block with the table's startup contents and layout
(`TableBlock`, which says nothing of exposure) reads `table`'s element `i` at byte offset `4 * i` as
an `int` (`TableBlock.cellValAt`), and its initialiser's scalars are
integer constants (`staticScalars_table`), whose evaluation is defined
(`Logic.not_staticExprUB_intConst`).
-/

namespace TrackerTheorems.Ptrdiff

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The linked unit. -/
abbrev linked (o : Compile.Opts) : C.Linked := srcOf Target.x86_64_linux [(o, program)]

/-- The declaration of a static of the unit. -/
def staticDef (name : String) : GlobalVar := (program.globals.toList.find? (·.name == name)).get!

/-- The bytes of `table`: each element's four little-endian bytes. -/
def tableBytes : List AByte := (table.map fun v => (bytesOfInt 4 v).map .int).flatten

section
variable (o : Compile.Opts)

theorem linked_syms :
    (linked o).syms = [⟨some 0, "table"⟩, ⟨none, "putchar"⟩, ⟨some 0, "find"⟩, ⟨some 0, "print_long"⟩,
      ⟨none, "main"⟩] := by rfl

theorem linked_strs : (linked o).strs = [] := by rfl

theorem noInitAddrs_linked : noInitAddrs (linked o) = true := by rfl

theorem objDefs_table : (linked o).objDefs ⟨some 0, "table"⟩ = [(0, staticDef "table")] := by rfl

theorem funDecls_table : (linked o).funDecls ⟨some 0, "table"⟩ = [] := by rfl

theorem objSize_table : objSize (linked o).target ((linked o).comps 0) (staticDef "table").type.ty = some 48 := by rfl

theorem initBytes_table : initBytes (linked o) 0 (staticDef "table") 48 = some tableBytes := by rfl

theorem volRanges_table : volRanges (linked o).target ((linked o).comps 0) 48 (staticDef "table").type = [] := by rfl

end

theorem staticDef_table_align : (staticDef "table").align = 16 := by rfl

theorem objKind_table : objKind (staticDef "table").type = .object true := by rfl

/-- **`table` at startup**: block 0 is the unit's private, writable,
live 48-byte object aligned to 16, with no volatile bytes, holding
`tableBytes`. -/
theorem init_table {o : Compile.Opts} {m : Mem} (hm : InitMem (linked o) m) :
    ∃ blk, m.blocks 0 = some blk ∧ InitObj (staticDef "table") 48 tableBytes blk ∧ blk.kind = .object true ∧
      blk.align = 16 ∧ blk.shared = false ∧ blk.exposed = false := by
  have hs : (linked o).syms[0]? = some ⟨some 0, "table"⟩ := by rw [linked_syms]; rfl
  obtain ⟨blk, hb, hi⟩ := init_obj hm hs (objDefs_table o) (funDecls_table o) (objSize_table o)
    (initBytes_table o) (volRanges_table o)
  obtain ⟨hsh, hex, -⟩ := init_private hm (noInitAddrs_linked o) hs rfl hb hi.owner
  exact ⟨blk, hb, hi, by rw [hi.kind, objKind_table], by rw [hi.align, staticDef_table_align], hsh, hex⟩

/-- **The scalars of `table`'s initialiser are integer constants.** -/
theorem staticScalars_table {i} (hi : (staticDef "table").init = some i) :
    (staticScalars i.typed).all isIntConst = true := by
  have h : (match (staticDef "table").init with | some i => (staticScalars i.typed).all isIntConst | none => true) =
      true := by rfl
  rw [hi] at h; exact h

/-! ### The table's block -/

/-- **`table`'s block** `bt` in `m`: an unshared block with the
table's startup contents and layout (`init_table`; not its
unexposedness, which `init_table` also gives). -/
def TableBlock (bt : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks bt = some blk ∧ InitObj (staticDef "table") 48 tableBytes blk ∧ blk.kind = .object true ∧
    blk.align = 16 ∧ blk.shared = false

/-- The four bytes of `table`'s element `i` decode to it. -/
theorem table_bytes : ∀ i, i < 12 →
    (intsOf ((List.range 4).map fun k => tableBytes.getD (4 * i + k) .undef)).map (intOfBytes true) =
      some (table.getD i 0) := by
  decide +kernel

/-- **`table`'s element `i`**, read as an `int` at byte offset `4 * i`
of its block. -/
theorem TableBlock.cellValAt {bt : BlockId} {m : Mem} (h : TableBlock bt m) {i : Nat} (hi : i < 12) :
    VerifiedCC.Logic.cellValAt m bt (4 * i) 4 true 4 = some (table.getD i 0) := by
  obtain ⟨blk, hb, hin, hk, hal, -⟩ := h
  have hr : ReadOK blk (4 * i) 4 4 := by
    refine ⟨by decide, hin.alive, by simp [Block.isObject, hk], by rw [hin.size]; omega, by rw [hal]; decide,
      Nat.dvd_mul_right 4 i, by decide, hin.vol⟩
  simp only [VerifiedCC.Logic.cellValAt, hb, hr, ↓reduceIte, Mem.getBytes, hin.contents]
  exact table_bytes i hi

end TrackerTheorems.Ptrdiff
