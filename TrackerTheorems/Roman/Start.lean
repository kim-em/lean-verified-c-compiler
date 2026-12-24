/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Roman.Spec
import TrackerTheorems.Roman.Model
import TrackerTheorems.Logic.InitStatic

/-!
# roman: its static in the startup memory

The linked unit's symbols are `letters` (block 0, the unit's
`static const char letters[] = "IVXLCDM";`), `putchar`, `roman`,
`print_ulong` and `main` (blocks 1 to 4), and it has no separate
string-literal blocks (`Linked.strs = []`: the quoted initialiser of
`letters`, a string literal, C17 6.4.5, initialises the named array,
whose size, 8, it fixes, 6.7.9p14 and p22, and its bytes are
`letters`' own). In a startup memory (`C.InitMem`) `letters`' block is
the unit's private, read-only 8-byte object holding the code units of
`"IVXLCDM"` and its terminating null (`init_letters`), by the generic
lemmas of `TrackerTheorems/Logic/InitStatic.lean`.
-/

namespace TrackerTheorems.Roman

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The linked unit. -/
abbrev linked (o : Compile.Opts) : C.Linked := srcOf Target.x86_64_linux [(o, program)]

/-- The unit's file-scope variable declaration named `name`, the first in
`program.globals` (which may also list external declarations); `get!`
panics for a name absent from them. Used for `letters`. -/
def staticDef (name : String) : GlobalVar := (program.globals.toList.find? (·.name == name)).get!

/-- The bytes of `"IVXLCDM"`, its terminating null included, in the ASCII
execution character set of `Target.x86_64_linux` (C17 5.2.1 leaves the
codes to the implementation). -/
def lrBytes : List AByte :=
  ([73, 86, 88, 76, 67, 68, 77, 0] : List Nat).map fun c => .int (BitVec.ofNat 8 c)

section
variable (o : Compile.Opts)

theorem linked_syms :
    (linked o).syms = [⟨some 0, "letters"⟩, ⟨none, "putchar"⟩, ⟨some 0, "roman"⟩, ⟨some 0, "print_ulong"⟩,
      ⟨none, "main"⟩] := by rfl

theorem linked_strs : (linked o).strs = [] := by rfl

theorem noInitAddrs_linked : noInitAddrs (linked o) = true := by rfl

theorem objDefs_letters : (linked o).objDefs ⟨some 0, "letters"⟩ = [(0, staticDef "letters")] := by rfl

theorem funDecls_letters : (linked o).funDecls ⟨some 0, "letters"⟩ = [] := by rfl

theorem objSize_letters {es : Array LeanCFrontend.Ast.EnumInfo} : objSize (linked o).target ((linked o).comps 0) es (staticDef "letters").type.ty = some 8 := by
  rfl

theorem initBytes_letters : initBytes (linked o) 0 (staticDef "letters") 8 = some lrBytes := by rfl

theorem volFreeIn_letters : volFreeIn ((linked o).comps 0) (staticDef "letters").type = true := by
  have hc : (linked o).comps 0 = (linked default).comps 0 := rfl
  rw [hc]; decide +kernel

end

theorem staticDef_letters_align : (staticDef "letters").align = 1 := by rfl

/-- **`letters` at startup**: block 0 is the unit's private (`const` by its declared type),
live 8-byte object aligned to 1, with no volatile bytes, holding
`"IVXLCDM"` and its terminating null, of a declared type with a `const`
bit. -/
theorem init_letters {o : Compile.Opts} {m : Mem} (hm : InitMem (linked o) m) :
    ∃ blk, m.blocks 0 = some blk ∧ InitObj (staticDef "letters") 8 lrBytes blk ∧
      Mem.getBytes blk 0 8 = lrBytes ∧ blk.kind = .object true ∧ blk.align = 1 ∧
      blk.shared = false ∧ blk.exposed = false ∧ blockConstFree blk = false := by
  have hs : (linked o).syms[0]? = some ⟨some 0, "letters"⟩ := by rw [linked_syms]; rfl
  obtain ⟨blk, hb, hi⟩ := init_obj hm hs (objDefs_letters o) (funDecls_letters o) (objSize_letters o)
    (initBytes_letters o) (volFreeIn_letters o)
  obtain ⟨hsh, hex, -⟩ := init_private hm (noInitAddrs_linked o) hs rfl hb hi.owner
  have hty := init_obj_ty hm hs (objDefs_letters o) (funDecls_letters o) hb
  exact ⟨blk, hb, hi, hi.getBytes, hi.kind, by rw [hi.align, staticDef_letters_align],
    hsh, hex,
    by
      unfold blockConstFree; rw [hty]
      have hc : (linked o).comps 0 = (linked default).comps 0 := rfl
      have ht : (linked o).target = (linked default).target := rfl
      have he : (linked o).enums 0 = (linked default).enums 0 := rfl
      simp only [Linked.declTy, hc, ht, he]
      decide +kernel⟩

end TrackerTheorems.Roman
