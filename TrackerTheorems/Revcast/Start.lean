/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Revcast.Spec
import TrackerTheorems.Revcast.Model
import TrackerTheorems.Logic.InitStatic

/-!
# revcast: its static in the startup memory

The linked unit's symbols are `text` (block 0, the unit's
`static char text[] = "stressed desserts level drawer";`), `putchar`,
`reverse` and `main` (blocks 1 to 3), and it has no separate
string-literal blocks (`Linked.strs = []`: the quoted initialiser of
`text`, a string literal, C17 6.4.5, initialises the named array, whose
size, 31, it fixes, 6.7.9p14 and p22, and its bytes are `text`'s own).
In a startup memory (`C.InitMem`) `text`'s block is the unit's private,
writable 31-byte object, aligned to 16 (the target's alignment of an
array of at least 16 bytes), holding the code units of the text and its
terminating null (`init_text`), by the generic lemmas of
`TrackerTheorems/Logic/InitStatic.lean`.
-/

namespace TrackerTheorems.Revcast

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The linked unit. -/
abbrev linked (o : Compile.Opts) : C.Linked := srcOf Target.x86_64_linux [(o, program)]

/-- The unit's file-scope variable declaration named `name`, the first in
`program.globals` (which also lists the external declarations of
`<stdio.h>`); `get!` panics for a name absent from them. Used for `text`. -/
def staticDef (name : String) : GlobalVar := (program.globals.toList.find? (·.name == name)).get!

/-- The bytes of `text` and its terminating null, in the ASCII execution
character set of `Target.x86_64_linux` (C17 5.2.1 leaves the codes to
the implementation). -/
def txBytes : List AByte := (text.map Char.toNat ++ [0]).map fun c => .int (BitVec.ofNat 8 c)

section
variable (o : Compile.Opts)

theorem linked_syms :
    (linked o).syms = [⟨some 0, "text"⟩, ⟨none, "putchar"⟩, ⟨some 0, "reverse"⟩, ⟨none, "main"⟩] := by rfl

theorem linked_strs : (linked o).strs = [] := by rfl

theorem noInitAddrs_linked : noInitAddrs (linked o) = true := by rfl

theorem objDefs_text : (linked o).objDefs ⟨some 0, "text"⟩ = [(0, staticDef "text")] := by rfl

theorem funDecls_text : (linked o).funDecls ⟨some 0, "text"⟩ = [] := by rfl

theorem objSize_text {es : Array LeanCFrontend.Ast.EnumInfo} : objSize (linked o).target ((linked o).comps 0) es (staticDef "text").type.ty = some 31 := by
  rfl

theorem initBytes_text : initBytes (linked o) 0 (staticDef "text") 31 = some txBytes := by rfl

theorem volFreeIn_text : volFreeIn ((linked o).comps 0) (staticDef "text").type = true := by
  have hc : (linked o).comps 0 = (linked default).comps 0 := rfl
  rw [hc]; decide +kernel

end

theorem staticDef_text_align : (staticDef "text").align = 16 := by rfl

/-- **`text` at startup**: block 0 is the unit's private, writable, live
31-byte object aligned to 16, with no volatile bytes, holding the text
and its terminating null. -/
theorem init_text {o : Compile.Opts} {m : Mem} (hm : InitMem (linked o) m) :
    ∃ blk, m.blocks 0 = some blk ∧ InitObj (staticDef "text") 31 txBytes blk ∧
      Mem.getBytes blk 0 31 = txBytes ∧ blk.kind = .object true ∧ blk.align = 16 ∧
      blk.shared = false ∧ blk.exposed = false ∧ blockConstFree blk = true := by
  have hs : (linked o).syms[0]? = some ⟨some 0, "text"⟩ := by rw [linked_syms]; rfl
  obtain ⟨blk, hb, hi⟩ := init_obj hm hs (objDefs_text o) (funDecls_text o) (objSize_text o)
    (initBytes_text o) (volFreeIn_text o)
  obtain ⟨hsh, hex, -⟩ := init_private hm (noInitAddrs_linked o) hs rfl hb hi.owner
  have hty := init_obj_ty hm hs (objDefs_text o) (funDecls_text o) hb
  exact ⟨blk, hb, hi, hi.getBytes, hi.kind, by rw [hi.align, staticDef_text_align],
    hsh, hex,
    by
      unfold blockConstFree; rw [hty]
      have hc : (linked o).comps 0 = (linked default).comps 0 := rfl
      have ht : (linked o).target = (linked default).target := rfl
      have he : (linked o).enums 0 = (linked default).enums 0 := rfl
      simp only [Linked.declTy, hc, ht, he]
      decide +kernel⟩

end TrackerTheorems.Revcast
