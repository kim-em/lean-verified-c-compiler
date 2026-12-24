/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.Spec
import TrackerTheorems.Heapsort.Model
import TrackerTheorems.Logic.InitStatic

/-!
# heapsort: its static in the startup memory

The linked unit's symbols are `heap` (block 0, the unit's
`static struct rec heap[N];`, `N = 5000`), `putchar`, `sift`,
`print_uint` and `main` (blocks 1 to 4), and it has no string literals.
In a startup memory (`C.InitMem`) `heap`'s block is the unit's private,
writable, 40000-byte object (5000 records of 8 bytes) aligned to 16,
holding zeros (a static with no initialiser has its members initialized
to zero, C17 6.7.9p10, 6.9.2p2; that this is 40,000 zero bytes is this
x86-64 layout's representation, `initBytes_heap`, `init_heap`), by the
generic lemmas of `TrackerTheorems/Logic/InitStatic.lean`.
-/

namespace TrackerTheorems.Heapsort

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The linked unit. -/
abbrev linked (o : Compile.Opts) : C.Linked := srcOf Target.x86_64_linux [(o, program)]

/-- The unit's file-scope variable declaration named `name`, the first
in `program.globals`, which also lists external declarations (`stdin`,
`stdout`, `stderr`); `get!` panics for a name absent from them. Used for
`heap`. -/
def staticDef (name : String) : GlobalVar := (program.globals.toList.find? (·.name == name)).get!

/-- The bytes of `heap` at startup: 40000 zeros. -/
def zeroHeapBytes : List AByte := List.replicate 40000 (.int 0)

section
variable (o : Compile.Opts)

theorem linked_syms :
    (linked o).syms = [⟨some 0, "heap"⟩, ⟨none, "putchar"⟩, ⟨some 0, "sift"⟩, ⟨some 0, "print_uint"⟩,
      ⟨none, "main"⟩] := by rfl

theorem linked_strs : (linked o).strs = [] := by rfl

theorem noInitAddrs_linked : noInitAddrs (linked o) = true := by rfl

theorem objDefs_heap : (linked o).objDefs ⟨some 0, "heap"⟩ = [(0, staticDef "heap")] := by rfl

theorem funDecls_heap : (linked o).funDecls ⟨some 0, "heap"⟩ = [] := by rfl

theorem objSize_heap {es : Array LeanCFrontend.Ast.EnumInfo} : objSize (linked o).target ((linked o).comps 0) es (staticDef "heap").type.ty = some 40000 := by
  rfl

theorem staticDef_heap_init : (staticDef "heap").init = none := by rfl

theorem initBytes_heap : initBytes (linked o) 0 (staticDef "heap") 40000 = some zeroHeapBytes :=
  initBytes_none 40000 staticDef_heap_init

theorem volFreeIn_heap : volFreeIn ((linked o).comps 0) (staticDef "heap").type = true := by
  have hc : (linked o).comps 0 = (linked default).comps 0 := rfl
  rw [hc]; decide +kernel

end

theorem staticDef_heap_align : (staticDef "heap").align = 16 := by rfl

/-- **`heap` at startup**: block 0 is the unit's private, writable,
live 40000-byte object aligned to 16, with no volatile bytes and a
declared type with no `const` bit, holding zeros. -/
theorem init_heap {o : Compile.Opts} {m : Mem} (hm : InitMem (linked o) m) :
    ∃ blk, m.blocks 0 = some blk ∧ InitObj (staticDef "heap") 40000 zeroHeapBytes blk ∧ blk.kind = .object true ∧
      blk.align = 16 ∧ blk.shared = false ∧ blk.exposed = false ∧ blockConstFree blk = true := by
  have hs : (linked o).syms[0]? = some ⟨some 0, "heap"⟩ := by rw [linked_syms]; rfl
  obtain ⟨blk, hb, hi⟩ := init_obj hm hs (objDefs_heap o) (funDecls_heap o) (objSize_heap o)
    (initBytes_heap o) (volFreeIn_heap o)
  obtain ⟨hsh, hex, -⟩ := init_private hm (noInitAddrs_linked o) hs rfl hb hi.owner
  have hty := init_obj_ty hm hs (objDefs_heap o) (funDecls_heap o) hb
  exact ⟨blk, hb, hi, hi.kind, by rw [hi.align, staticDef_heap_align], hsh, hex,
    by
      unfold blockConstFree; rw [hty]
      have hc : (linked o).comps 0 = (linked default).comps 0 := rfl
      have ht : (linked o).target = (linked default).target := rfl
      have he : (linked o).enums 0 = (linked default).enums 0 := rfl
      simp only [Linked.declTy, hc, ht, he]
      decide +kernel⟩

/-- **The scalars of `heap`'s initialiser are integer constants**
(vacuously: it has none). -/
theorem staticScalars_heap {i} (hi : (staticDef "heap").init = some i) :
    (staticScalars i.typed).all isIntConst = true := by
  rw [staticDef_heap_init] at hi; cases hi

end TrackerTheorems.Heapsort
