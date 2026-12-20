/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Rgb.Spec
import TrackerTheorems.Logic.InitStatic

/-!
# rgb: its static in the startup memory

The linked unit's symbols are `hex` (block 0, the unit's
`static const char hex[] = "0123456789abcdef";`), `putchar`, `blend`,
`print_rgb` and `main` (blocks 1 to 4), and it has no string literals
(`hex`'s initialiser is its own array's, not a literal's object). In a
startup memory (`C.InitMem`) `hex`'s block is the unit's private,
read-only 17-byte object holding the code units of
`"0123456789abcdef"` and its terminating null (`init_hex`), by the
generic lemmas of `TrackerTheorems/Logic/InitStatic.lean`.
-/

namespace TrackerTheorems.Rgb

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The linked unit. -/
abbrev linked (o : Compile.Opts) : C.Linked := srcOf Target.x86_64_linux [(o, program)]

/-- The declaration of a static of the unit. -/
def staticDef (name : String) : GlobalVar := (program.globals.toList.find? (·.name == name)).get!

/-- The bytes of `"0123456789abcdef"`, its terminating null included. -/
def hexBytes : List AByte :=
  ([48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102, 0] : List Nat).map
    fun c => .int (BitVec.ofNat 8 c)

section
variable (o : Compile.Opts)

theorem linked_syms :
    (linked o).syms = [⟨some 0, "hex"⟩, ⟨none, "putchar"⟩, ⟨some 0, "blend"⟩, ⟨some 0, "print_rgb"⟩,
      ⟨none, "main"⟩] := by rfl

theorem linked_strs : (linked o).strs = [] := by rfl

theorem noInitAddrs_linked : noInitAddrs (linked o) = true := by rfl

theorem objDefs_hex : (linked o).objDefs ⟨some 0, "hex"⟩ = [(0, staticDef "hex")] := by rfl

theorem funDecls_hex : (linked o).funDecls ⟨some 0, "hex"⟩ = [] := by rfl

theorem objSize_hex : objSize (linked o).target ((linked o).comps 0) (staticDef "hex").type.ty = some 17 := by rfl

theorem initBytes_hex : initBytes (linked o) 0 (staticDef "hex") 17 = some hexBytes := by rfl

theorem volRanges_hex : volRanges (linked o).target ((linked o).comps 0) 17 (staticDef "hex").type = [] := by rfl

end

theorem staticDef_hex_align : (staticDef "hex").align = 16 := by rfl

theorem objKind_hex : objKind (staticDef "hex").type = .object false := by rfl

/-- **`hex` at startup**: block 0 is the unit's private, read-only,
live 17-byte object aligned to 16, with no volatile bytes, holding
`"0123456789abcdef"` and its terminating null. -/
theorem init_hex {o : Compile.Opts} {m : Mem} (hm : InitMem (linked o) m) :
    ∃ blk, m.blocks 0 = some blk ∧ InitObj (staticDef "hex") 17 hexBytes blk ∧
      Mem.getBytes blk 0 17 = hexBytes ∧ blk.kind = .object false ∧ blk.align = 16 ∧
      blk.shared = false ∧ blk.exposed = false := by
  have hs : (linked o).syms[0]? = some ⟨some 0, "hex"⟩ := by rw [linked_syms]; rfl
  obtain ⟨blk, hb, hi⟩ := init_obj hm hs (objDefs_hex o) (funDecls_hex o) (objSize_hex o) (initBytes_hex o)
    (volRanges_hex o)
  obtain ⟨hsh, hex, -⟩ := init_private hm (noInitAddrs_linked o) hs rfl hb hi.owner
  exact ⟨blk, hb, hi, hi.getBytes, by rw [hi.kind, objKind_hex], by rw [hi.align, staticDef_hex_align], hsh, hex⟩

end TrackerTheorems.Rgb
