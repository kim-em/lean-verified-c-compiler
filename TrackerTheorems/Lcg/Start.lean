/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Lcg.Spec
import TrackerTheorems.Lcg.Model
import TrackerTheorems.Logic.InitStatic

/-!
# lcg: its static in the startup memory

`rand_seeded`'s block-scope `static unsigned long next = 1;` has static
storage duration (C17 6.2.4p3) and no linkage (6.2.2p6); the frontend
lifts it to an object of the unit, of no linkage, with the symbol
`next.rand_seeded.0` (`declLocs` at block scope). The linked unit's symbols are
`next.rand_seeded.0` (block 0), `putchar`, `rand_seeded`, `print_uint` and `main`
(blocks 1 to 4), and it has no string literals. In a startup memory
(`C.InitMem`) block 0 is the unit's private, writable, 8-byte object
aligned to 8, holding 1 (its initialiser, C17 6.7.9p10 does not apply:
it has one; `initBytes_next`, `init_next`), by the generic lemmas of
`TrackerTheorems/Logic/InitStatic.lean`.
-/

namespace TrackerTheorems.Lcg

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The linked unit. -/
abbrev linked (o : Compile.Opts) : C.Linked := srcOf Target.x86_64_linux [(o, program)]

/-- The unit's object declaration named `name`, the first in
`program.globals`, which also lists external declarations (`stdout`);
`get!` panics for a name absent from them. Used for `next`, whose
symbol is `next.rand_seeded.0`. -/
def staticDef (name : String) : GlobalVar := (program.globals.toList.find? (·.name == name)).get!

/-- The bytes of `next` at startup: those of the `unsigned long` 1. -/
def nextBytes : List AByte := (bytesOfInt 8 1).map VerifiedCC.C.AByte.int

section
variable (o : Compile.Opts)

theorem linked_syms :
    (linked o).syms = [⟨some 0, "next.rand_seeded.0"⟩, ⟨none, "putchar"⟩, ⟨some 0, "rand_seeded"⟩, ⟨some 0, "print_uint"⟩,
      ⟨none, "main"⟩] := by rfl

theorem linked_strs : (linked o).strs = [] := by rfl

theorem noInitAddrs_linked : noInitAddrs (linked o) = true := by rfl

theorem objDefs_next : (linked o).objDefs ⟨some 0, "next.rand_seeded.0"⟩ = [(0, staticDef "next")] := by rfl

theorem funDecls_next : (linked o).funDecls ⟨some 0, "next.rand_seeded.0"⟩ = [] := by rfl

theorem objSize_next {es : Array LeanCFrontend.Ast.EnumInfo} : objSize (linked o).target ((linked o).comps 0) es (staticDef "next").type.ty = some 8 := by
  rfl

theorem initBytes_next : initBytes (linked o) 0 (staticDef "next") 8 = some nextBytes := by rfl

theorem volFreeIn_next : volFreeIn ((linked o).comps 0) (staticDef "next").type = true := by
  have hc : (linked o).comps 0 = (linked default).comps 0 := rfl
  rw [hc]; decide +kernel

end

theorem staticDef_next_align : (staticDef "next").align = 8 := by rfl

theorem staticDef_next_symbol : (staticDef "next").symbol = "next.rand_seeded.0" := by rfl

/-- **`next` at startup**: block 0 is the unit's private, writable,
live 8-byte object aligned to 8, with no volatile bytes, holding 1. -/
theorem init_next {o : Compile.Opts} {m : Mem} (hm : InitMem (linked o) m) :
    ∃ blk, m.blocks 0 = some blk ∧ InitObj (staticDef "next") 8 nextBytes blk ∧ blk.kind = .object true ∧
      blk.align = 8 ∧ blk.shared = false ∧ blk.exposed = false ∧ blockConstFree blk = true := by
  have hs : (linked o).syms[0]? = some ⟨some 0, "next.rand_seeded.0"⟩ := by rw [linked_syms]; rfl
  obtain ⟨blk, hb, hi⟩ := init_obj hm hs (objDefs_next o) (funDecls_next o) (objSize_next o)
    (initBytes_next o) (volFreeIn_next o)
  obtain ⟨hsh, hex, -⟩ := init_private hm (noInitAddrs_linked o) hs rfl hb hi.owner
  have hty := init_obj_ty hm hs (objDefs_next o) (funDecls_next o) hb
  exact ⟨blk, hb, hi, hi.kind, by rw [hi.align, staticDef_next_align], hsh, hex,
    by
      unfold blockConstFree; rw [hty]
      have hc : (linked o).comps 0 = (linked default).comps 0 := rfl
      have ht : (linked o).target = (linked default).target := rfl
      have he : (linked o).enums 0 = (linked default).enums 0 := rfl
      simp only [Linked.declTy, hc, ht, he]
      decide +kernel⟩

/-- **`next`'s startup block reads as the `unsigned long` 1.** -/
theorem init_next_cell {blk : Block} (hi : InitObj (staticDef "next") 8 nextBytes blk) (hk : blk.kind = .object true)
    (hal : blk.align = 8) (hcf : blockConstFree blk = true) {m : Mem} (hb : m.blocks 0 = some blk) : cellVal m 0 8 false 8 = some 1 := by
  have hg : Mem.getBytes blk 0 8 = nextBytes := hi.getBytes
  have hok : CellOK blk 8 8 := ⟨by decide, hi.alive, hk, by rw [hi.size]; decide, .inl (by rw [hal]; decide), by decide, hi.vol, hcf⟩
  simp only [cellVal, hb, hok, ↓reduceIte, hg]
  rfl

/-- **The scalars of `next`'s initialiser are integer constants**: the
constant 1. -/
theorem staticScalars_next {i} (hi : (staticDef "next").init = some i) :
    (staticScalars i.typed).all isIntConst = true := by
  have h : (match (staticDef "next").init with | some i => (staticScalars i.typed).all isIntConst | none => true) =
      true := by rfl
  rw [hi] at h; exact h

end TrackerTheorems.Lcg
