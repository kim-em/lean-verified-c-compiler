/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Cells.Spec
import TrackerTheorems.Cells.Model
import TrackerTheorems.Logic.InitStatic

/-!
# cells: its static in the startup memory

The linked unit's symbols are `pool` (block 0, the unit's
`static struct cell pool[N];`, `N = 64`), `putchar`, `sum_chain`,
`print_long` and `main` (blocks 1 to 4), and it has no string literals.
In a startup memory (`C.InitMem`) `pool`'s block is the unit's private,
writable, 1024-byte object (64 cells of 16 bytes) aligned to 16, holding
zeros (a static with no initialiser has its members initialized to
zero, C17 6.7.9p10, 6.9.2p2; that this is 1,024 zero bytes is this
x86-64 layout's representation, `initBytes_pool`, `init_pool`), by the
generic lemmas of `TrackerTheorems/Logic/InitStatic.lean`.
-/

namespace TrackerTheorems.Cells

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The linked unit. -/
abbrev linked (o : Compile.Opts) : C.Linked := srcOf Target.x86_64_linux [(o, program)]

/-- The unit's file-scope variable declaration named `name`, the first
in `program.globals`, which also lists external declarations (`stdout`);
`get!` panics for a name absent from them. Used for `pool`. -/
def staticDef (name : String) : GlobalVar := (program.globals.toList.find? (·.name == name)).get!

/-- The bytes of `pool` at startup: 1024 zeros. -/
def poolBytes : List AByte := List.replicate 1024 (.int 0)

section
variable (o : Compile.Opts)

theorem linked_syms :
    (linked o).syms = [⟨some 0, "pool"⟩, ⟨none, "putchar"⟩, ⟨some 0, "sum_chain"⟩, ⟨some 0, "print_long"⟩,
      ⟨none, "main"⟩] := by rfl

theorem linked_strs : (linked o).strs = [] := by rfl

theorem noInitAddrs_linked : noInitAddrs (linked o) = true := by rfl

theorem objDefs_pool : (linked o).objDefs ⟨some 0, "pool"⟩ = [(0, staticDef "pool")] := by rfl

theorem funDecls_pool : (linked o).funDecls ⟨some 0, "pool"⟩ = [] := by rfl

theorem objSize_pool {es : Array LeanCFrontend.Ast.EnumInfo} : objSize (linked o).target ((linked o).comps 0) es (staticDef "pool").type.ty = some 1024 := by
  rfl

theorem initBytes_pool : initBytes (linked o) 0 (staticDef "pool") 1024 = some poolBytes := by rfl

theorem volFreeIn_pool : volFreeIn ((linked o).comps 0) (staticDef "pool").type = true := by
  have hc : (linked o).comps 0 = (linked default).comps 0 := rfl
  rw [hc]; decide +kernel

end

theorem staticDef_pool_align : (staticDef "pool").align = 16 := by rfl

/-- **`pool` at startup**: block 0 is the unit's private, writable,
live 1024-byte object aligned to 16, with no volatile bytes, holding
zeros, of a declared type with no `const` bit. -/
theorem init_pool {o : Compile.Opts} {m : Mem} (hm : InitMem (linked o) m) :
    ∃ blk, m.blocks 0 = some blk ∧ InitObj (staticDef "pool") 1024 poolBytes blk ∧ blk.kind = .object true ∧
      blk.align = 16 ∧ blk.shared = false ∧ blk.exposed = false ∧ blockConstFree blk = true := by
  have hs : (linked o).syms[0]? = some ⟨some 0, "pool"⟩ := by rw [linked_syms]; rfl
  obtain ⟨blk, hb, hi⟩ := init_obj hm hs (objDefs_pool o) (funDecls_pool o) (objSize_pool o)
    (initBytes_pool o) (volFreeIn_pool o)
  obtain ⟨hsh, hex, -⟩ := init_private hm (noInitAddrs_linked o) hs rfl hb hi.owner
  have hty := init_obj_ty hm hs (objDefs_pool o) (funDecls_pool o) hb
  exact ⟨blk, hb, hi, hi.kind, by rw [hi.align, staticDef_pool_align], hsh, hex,
    by
      unfold blockConstFree; rw [hty]
      have hc : (linked o).comps 0 = (linked default).comps 0 := rfl
      have ht : (linked o).target = (linked default).target := rfl
      have he : (linked o).enums 0 = (linked default).enums 0 := rfl
      simp only [Linked.declTy, hc, ht, he]
      decide +kernel⟩

/-- **The scalars of `pool`'s initialiser are integer constants**
(vacuously: it has none). -/
theorem staticScalars_pool {i} (hi : (staticDef "pool").init = some i) :
    (staticScalars i.typed).all isIntConst = true := by
  have h : (match (staticDef "pool").init with | some i => (staticScalars i.typed).all isIntConst | none => true) =
      true := by rfl
  rw [hi] at h; exact h

end TrackerTheorems.Cells
