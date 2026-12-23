/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Crc32.Spec
import TrackerTheorems.Crc32.Model
import TrackerTheorems.Logic.InitStatic
import TrackerTheorems.Logic.HexLoop

/-!
# crc32: its statics in the startup memory

The linked unit's symbols are its four statics, `table` (block 0,
`static unsigned table[256];`), `check` (block 1,
`static const char check[] = "123456789";`), `hex` (block 2,
`static const char hex[] = "0123456789abcdef";`) and `buf` (block 3,
`static unsigned char buf[65536];`), then `putchar`, `make_table`,
`crc32`, `print_hex` and `main` (blocks 4 to 8). It has no separate
string-literal blocks (`Linked.strs = []`: the quoted initialisers of
`check` and `hex`, string literals, C17 6.4.5, initialise the named
arrays, whose sizes, 10 and 17, they fix, 6.7.9p14 and p22). In a
startup memory (`C.InitMem`), by the generic lemmas of
`TrackerTheorems/Logic/InitStatic.lean`:

* `table`'s block is the unit's private, writable 1024-byte object, and
  `buf`'s its private, writable 65536-byte object, each aligned to 16
  and holding zeros (a static with no initialiser is initialised to
  zero, C17 6.7.9p10, 6.9.2p2: `initBytes_none`, with nothing
  evaluated);
* `check`'s block is the unit's private, read-only 10-byte object
  holding the codes of `"123456789"` and its terminating null
  (`ckBytes`), and `hex`'s its private, read-only 17-byte object
  holding those of `"0123456789abcdef"` and its null (`hxBytes`).
-/

namespace TrackerTheorems.Crc32

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The linked unit. -/
abbrev linked (o : Compile.Opts) : C.Linked := srcOf Target.x86_64_linux [(o, program)]

/-- The unit's file-scope variable declaration named `name`, the first in
`program.globals` (which also lists the external declarations of
`<stdio.h>`); `get!` panics for a name absent from them. Used for the
four statics. -/
def staticDef (name : String) : GlobalVar := (program.globals.toList.find? (·.name == name)).get!

/-- The bytes of `check`: `"123456789"` and its terminating null, in the
ASCII execution character set of `Target.x86_64_linux` (C17 5.2.1 leaves
the codes to the implementation). -/
def ckBytes : List AByte := (checkBytes ++ [0]).map fun c => .int (BitVec.ofNat 8 c)

section
variable (o : Compile.Opts)

theorem linked_syms :
    (linked o).syms = [⟨some 0, "table"⟩, ⟨some 0, "check"⟩, ⟨some 0, "hex"⟩, ⟨some 0, "buf"⟩, ⟨none, "putchar"⟩,
      ⟨some 0, "make_table"⟩, ⟨some 0, "crc32"⟩, ⟨some 0, "print_hex"⟩, ⟨none, "main"⟩] := by rfl

theorem linked_strs : (linked o).strs = [] := by rfl

theorem noInitAddrs_linked : noInitAddrs (linked o) = true := by rfl

theorem objDefs_table : (linked o).objDefs ⟨some 0, "table"⟩ = [(0, staticDef "table")] := by rfl
theorem objDefs_check : (linked o).objDefs ⟨some 0, "check"⟩ = [(0, staticDef "check")] := by rfl
theorem objDefs_hex : (linked o).objDefs ⟨some 0, "hex"⟩ = [(0, staticDef "hex")] := by rfl
theorem objDefs_buf : (linked o).objDefs ⟨some 0, "buf"⟩ = [(0, staticDef "buf")] := by rfl

theorem funDecls_table : (linked o).funDecls ⟨some 0, "table"⟩ = [] := by rfl
theorem funDecls_check : (linked o).funDecls ⟨some 0, "check"⟩ = [] := by rfl
theorem funDecls_hex : (linked o).funDecls ⟨some 0, "hex"⟩ = [] := by rfl
theorem funDecls_buf : (linked o).funDecls ⟨some 0, "buf"⟩ = [] := by rfl

theorem objSize_table : objSize (linked o).target ((linked o).comps 0) ((linked o).enums 0) (staticDef "table").type.ty = some 1024 := by
  rfl
theorem objSize_check : objSize (linked o).target ((linked o).comps 0) ((linked o).enums 0) (staticDef "check").type.ty = some 10 := by
  rfl
theorem objSize_hex : objSize (linked o).target ((linked o).comps 0) ((linked o).enums 0) (staticDef "hex").type.ty = some 17 := by rfl
theorem objSize_buf : objSize (linked o).target ((linked o).comps 0) ((linked o).enums 0) (staticDef "buf").type.ty = some 65536 := by
  rfl

theorem initBytes_table : initBytes (linked o) 0 (staticDef "table") 1024 = some (List.replicate 1024 (.int 0)) :=
  initBytes_none _ (by rfl)
theorem initBytes_check : initBytes (linked o) 0 (staticDef "check") 10 = some ckBytes := by rfl
theorem initBytes_hex : initBytes (linked o) 0 (staticDef "hex") 17 = some hxBytes := by rfl
theorem initBytes_buf : initBytes (linked o) 0 (staticDef "buf") 65536 = some (List.replicate 65536 (.int 0)) :=
  initBytes_none _ (by rfl)

theorem volFreeIn_table : volFreeIn ((linked o).comps 0) (staticDef "table").type = true := by
  have hc : (linked o).comps 0 = (linked default).comps 0 := rfl
  rw [hc]; decide +kernel
theorem volFreeIn_check : volFreeIn ((linked o).comps 0) (staticDef "check").type = true := by
  have hc : (linked o).comps 0 = (linked default).comps 0 := rfl
  rw [hc]; decide +kernel
theorem volFreeIn_hex : volFreeIn ((linked o).comps 0) (staticDef "hex").type = true := by
  have hc : (linked o).comps 0 = (linked default).comps 0 := rfl
  rw [hc]; decide +kernel
theorem volFreeIn_buf : volFreeIn ((linked o).comps 0) (staticDef "buf").type = true := by
  have hc : (linked o).comps 0 = (linked default).comps 0 := rfl
  rw [hc]; decide +kernel

end

theorem staticDef_table_align : (staticDef "table").align = 16 := by rfl
theorem staticDef_buf_align : (staticDef "buf").align = 16 := by rfl

/-- **A static at startup**: block `b`, the symbol `s` of the unit whose
one definition is `staticDef name`, of `n` bytes, initialised to `bs`,
is the unit's private, live object with no volatile bytes, holding
`bs`. -/
theorem init_static {o : Compile.Opts} {m : Mem} (hm : InitMem (linked o) m) {b n : Nat} {name : String}
    {bs : List AByte} (hs : (linked o).syms[b]? = some ⟨some 0, name⟩)
    (hd : (linked o).objDefs ⟨some 0, name⟩ = [(0, staticDef name)]) (hf : (linked o).funDecls ⟨some 0, name⟩ = [])
    (hn : objSize (linked o).target ((linked o).comps 0) ((linked o).enums 0) (staticDef name).type.ty = some n)
    (hbs : initBytes (linked o) 0 (staticDef name) n = some bs)
    (hv : volFreeIn ((linked o).comps 0) (staticDef name).type = true) :
    ∃ blk, m.blocks b = some blk ∧ InitObj (staticDef name) n bs blk ∧ blk.shared = false ∧ blk.exposed = false := by
  obtain ⟨blk, hb, hi⟩ := init_obj hm hs hd hf hn hbs hv
  obtain ⟨hsh, hex, -⟩ := init_private hm (noInitAddrs_linked o) hs rfl hb hi.owner
  exact ⟨blk, hb, hi, hsh, hex⟩

section
variable {o : Compile.Opts} {m : Mem} (hm : InitMem (linked o) m)
include hm

/-- **`table` at startup**: block 0 is the unit's private, writable, live
1024-byte object aligned to 16, with no volatile bytes and no `const`
bit in its declared type, holding zeros. -/
theorem init_table :
    ∃ blk, m.blocks 0 = some blk ∧ InitObj (staticDef "table") 1024 (List.replicate 1024 (.int 0)) blk ∧
      blk.kind = .object true ∧ blk.align = 16 ∧ blk.shared = false ∧ blockConstFree blk = true := by
  obtain ⟨blk, hb, hi, hsh, -⟩ := init_static hm (b := 0) (by rw [linked_syms]; rfl) (objDefs_table o)
    (funDecls_table o) (objSize_table o) (initBytes_table o) (volFreeIn_table o)
  exact ⟨blk, hb, hi, hi.kind, by rw [hi.align, staticDef_table_align], hsh,
    by
      unfold blockConstFree; rw [init_obj_ty hm (b := 0) (by rw [linked_syms]; rfl) (objDefs_table o) (funDecls_table o) hb]
      have hc : (linked o).comps 0 = (linked default).comps 0 := rfl
      have ht : (linked o).target = (linked default).target := rfl
      have he : (linked o).enums 0 = (linked default).enums 0 := rfl
      simp only [Linked.declTy, hc, ht, he]
      decide +kernel⟩

/-- **`check` at startup**: block 1 is the unit's private, read-only,
live 10-byte object, with no volatile bytes, holding `"123456789"` and
its terminating null. -/
theorem init_check :
    ∃ blk, m.blocks 1 = some blk ∧ InitObj (staticDef "check") 10 ckBytes blk ∧ blk.kind = .object true ∧
      blk.shared = false := by
  obtain ⟨blk, hb, hi, hsh, -⟩ := init_static hm (b := 1) (by rw [linked_syms]; rfl) (objDefs_check o)
    (funDecls_check o) (objSize_check o) (initBytes_check o) (volFreeIn_check o)
  exact ⟨blk, hb, hi, hi.kind, hsh⟩

/-- **`hex` at startup**: block 2 is the unit's private, read-only, live
17-byte object, with no volatile bytes, holding `"0123456789abcdef"` and
its terminating null. -/
theorem init_hex :
    ∃ blk, m.blocks 2 = some blk ∧ InitObj (staticDef "hex") 17 hxBytes blk ∧ blk.kind = .object true ∧
      blk.shared = false := by
  obtain ⟨blk, hb, hi, hsh, -⟩ := init_static hm (b := 2) (by rw [linked_syms]; rfl) (objDefs_hex o)
    (funDecls_hex o) (objSize_hex o) (initBytes_hex o) (volFreeIn_hex o)
  exact ⟨blk, hb, hi, hi.kind, hsh⟩

/-- **`buf` at startup**: block 3 is the unit's private, writable, live
65536-byte object aligned to 16, with no volatile bytes and no `const`
bit in its declared type, holding zeros. -/
theorem init_buf :
    ∃ blk, m.blocks 3 = some blk ∧ InitObj (staticDef "buf") 65536 (List.replicate 65536 (.int 0)) blk ∧
      blk.kind = .object true ∧ blk.align = 16 ∧ blk.shared = false ∧ blockConstFree blk = true := by
  obtain ⟨blk, hb, hi, hsh, -⟩ := init_static hm (b := 3) (by rw [linked_syms]; rfl) (objDefs_buf o)
    (funDecls_buf o) (objSize_buf o) (initBytes_buf o) (volFreeIn_buf o)
  exact ⟨blk, hb, hi, hi.kind, by rw [hi.align, staticDef_buf_align], hsh,
    by
      unfold blockConstFree; rw [init_obj_ty hm (b := 3) (by rw [linked_syms]; rfl) (objDefs_buf o) (funDecls_buf o) hb]
      have hc : (linked o).comps 0 = (linked default).comps 0 := rfl
      have ht : (linked o).target = (linked default).target := rfl
      have he : (linked o).enums 0 = (linked default).enums 0 := rfl
      simp only [Linked.declTy, hc, ht, he]
      decide +kernel⟩

end

end TrackerTheorems.Crc32
