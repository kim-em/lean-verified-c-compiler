/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Records.Spec
import TrackerTheorems.Records.Model
import TrackerTheorems.Logic.InitStatic
import TrackerTheorems.Logic.HexLoop

/-!
# records: its static in the startup memory

The linked unit's symbols are `hex` (block 0, the unit's
`static const char hex[] = "0123456789abcdef";`), `putchar`, `bytes_of`,
`checksum` and `main` (blocks 1 to 4), and it has no separate string-literal blocks (`Linked.strs = []`: the
quoted initialiser of `hex`, a string literal, C17 6.4.5, initialises
the named array, 6.7.9p14, and its bytes are `hex`'s own). In a
startup memory (`C.InitMem`) `hex`'s block is the unit's private,
read-only 17-byte object holding the code units of
`"0123456789abcdef"` and its terminating null (`init_hex`), by the
generic lemmas of `TrackerTheorems/Logic/InitStatic.lean`.
-/

namespace TrackerTheorems.Records

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The linked unit. -/
abbrev linked (o : Compile.Opts) : C.Linked := srcOf Target.x86_64_linux [(o, program)]

/-- The unit's file-scope variable declaration named `name`, the first in
`program.globals` (which may also list external declarations); `get!`
panics for a name absent from them. Used for `hex`. -/
def staticDef (name : String) : GlobalVar := (program.globals.toList.find? (·.name == name)).get!

section
variable (o : Compile.Opts)

theorem linked_syms :
    (linked o).syms = [⟨some 0, "hex"⟩, ⟨none, "putchar"⟩, ⟨some 0, "bytes_of"⟩, ⟨some 0, "checksum"⟩,
      ⟨none, "main"⟩] := by rfl

theorem linked_strs : (linked o).strs = [] := by rfl

theorem noInitAddrs_linked : noInitAddrs (linked o) = true := by rfl

theorem objDefs_hex : (linked o).objDefs ⟨some 0, "hex"⟩ = [(0, staticDef "hex")] := by rfl

theorem funDecls_hex : (linked o).funDecls ⟨some 0, "hex"⟩ = [] := by rfl

theorem objSize_hex : objSize (linked o).target ((linked o).comps 0) (staticDef "hex").type.ty = some 17 := by rfl

theorem initBytes_hex : initBytes (linked o) 0 (staticDef "hex") 17 = some hxBytes := by rfl

theorem volRanges_hex : volRanges (linked o).target ((linked o).comps 0) 17 (staticDef "hex").type = [] := by rfl

end

theorem staticDef_hex_align : (staticDef "hex").align = 16 := by rfl

theorem objKind_hex : objKind (staticDef "hex").type = .object false := by rfl

/-- **`hex` at startup**: block 0 is the unit's private, read-only,
live 17-byte object aligned to 16, with no volatile bytes, holding
`"0123456789abcdef"` and its terminating null. -/
theorem init_hex {o : Compile.Opts} {m : Mem} (hm : InitMem (linked o) m) :
    ∃ blk, m.blocks 0 = some blk ∧ InitObj (staticDef "hex") 17 hxBytes blk ∧
      Mem.getBytes blk 0 17 = hxBytes ∧ blk.kind = .object false ∧ blk.align = 16 ∧
      blk.shared = false ∧ blk.exposed = false := by
  have hs : (linked o).syms[0]? = some ⟨some 0, "hex"⟩ := by rw [linked_syms]; rfl
  obtain ⟨blk, hb, hi⟩ := init_obj hm hs (objDefs_hex o) (funDecls_hex o) (objSize_hex o) (initBytes_hex o)
    (volRanges_hex o)
  obtain ⟨hsh, hex, -⟩ := init_private hm (noInitAddrs_linked o) hs rfl hb hi.owner
  exact ⟨blk, hb, hi, hi.getBytes, by rw [hi.kind, objKind_hex], by rw [hi.align, staticDef_hex_align], hsh, hex⟩

end TrackerTheorems.Records
