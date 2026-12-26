/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Digits.Spec
import TrackerTheorems.Digits.Facts
import TrackerTheorems.Logic.InitStatic

/-!
# digits: the linked unit and its objects at startup

The linked unit (`linked`), its symbols (`linked_syms`: `buf`, `len`,
`pending`, `putchar`, `next_digit`, `print_ulong`, `main`, blocks 0 to
6), and the three objects at startup: blocks 0, 1 and 2, the unit's
private, writable, zero-initialised objects (C17 6.7.9p10), with their
cells in place (`gcells_init`). The facts about a startup memory are
`TrackerTheorems/Logic/InitStatic.lean`.
-/

namespace TrackerTheorems.Digits

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The linked unit. -/
abbrev linked (o : Compile.Opts) : C.Linked := srcOf Target.x86_64_linux [(o, program)]

/-- The unit's file-scope variable declaration named `name`, the first
in `program.globals`, which also lists external declarations (`stdin`,
`stdout`, `stderr`); `get!` panics for a name absent from them. -/
def staticDef (name : String) : GlobalVar := (program.globals.toList.find? (·.name == name)).get!

section
variable (o : Compile.Opts)

theorem linked_syms :
    (linked o).syms = [⟨some 0, "buf"⟩, ⟨some 0, "len"⟩, ⟨some 0, "pending"⟩, ⟨none, "putchar"⟩,
      ⟨some 0, "next_digit"⟩, ⟨some 0, "print_ulong"⟩, ⟨none, "main"⟩] := by rfl

theorem linked_strs : (linked o).strs = [] := by rfl

theorem noInitAddrs_linked : noInitAddrs (linked o) = true := by rfl

theorem objDefs_buf : (linked o).objDefs ⟨some 0, "buf"⟩ = [(0, staticDef "buf")] := by rfl
theorem objDefs_len : (linked o).objDefs ⟨some 0, "len"⟩ = [(0, staticDef "len")] := by rfl
theorem objDefs_pend : (linked o).objDefs ⟨some 0, "pending"⟩ = [(0, staticDef "pending")] := by rfl
theorem funDecls_buf : (linked o).funDecls ⟨some 0, "buf"⟩ = [] := by rfl
theorem funDecls_len : (linked o).funDecls ⟨some 0, "len"⟩ = [] := by rfl
theorem funDecls_pend : (linked o).funDecls ⟨some 0, "pending"⟩ = [] := by rfl

theorem objSize_buf : objSize (linked o).target ((linked o).comps 0) ((linked o).enums 0) (staticDef "buf").type.ty = some 32 := by rfl
theorem objSize_len : objSize (linked o).target ((linked o).comps 0) ((linked o).enums 0) (staticDef "len").type.ty = some 4 := by rfl
theorem objSize_pend : objSize (linked o).target ((linked o).comps 0) ((linked o).enums 0) (staticDef "pending").type.ty = some 8 := by
  rfl

theorem volFreeIn_static {name : String} (h : name = "buf" ∨ name = "len" ∨ name = "pending") :
    volFreeIn ((linked o).comps 0) (staticDef name).type = true := by
  have hc : (linked o).comps 0 = (linked default).comps 0 := rfl
  rw [hc]; rcases h with rfl | rfl | rfl <;> decide +kernel

/-- The objects' declared types have no `const` bit. -/
theorem constFree_static {name : String} (h : name = "buf" ∨ name = "len" ∨ name = "pending") :
    tyConstFree ((linked o).declTy 0 (staticDef name).type) = true := by
  have hc : (linked o).comps 0 = (linked default).comps 0 := rfl
  have ht : (linked o).target = (linked default).target := rfl
  have he : (linked o).enums 0 = (linked default).enums 0 := rfl
  simp only [Linked.declTy, hc, ht, he]
  rcases h with rfl | rfl | rfl <;> decide +kernel
end

theorem staticDef_init {name : String} (h : name = "buf" ∨ name = "len" ∨ name = "pending") :
    (staticDef name).init = none := by
  rcases h with rfl | rfl | rfl <;> rfl

theorem staticDef_buf_align : (staticDef "buf").align = 16 := by rfl
theorem staticDef_len_align : (staticDef "len").align = 4 := by rfl
theorem staticDef_pend_align : (staticDef "pending").align = 8 := by rfl

/-- An object at startup: the unit's private, live, writable block of
symbol `b`, of `n` bytes, with no volatile bytes. -/
theorem init_glob {o : Compile.Opts} {m : Mem} (hm : InitMem (linked o) m) {b n : Nat} {name : String}
    (hname : name = "buf" ∨ name = "len" ∨ name = "pending") (hs : (linked o).syms[b]? = some ⟨some 0, name⟩)
    (hd : (linked o).objDefs ⟨some 0, name⟩ = [(0, staticDef name)]) (hf : (linked o).funDecls ⟨some 0, name⟩ = [])
    (hn : objSize (linked o).target ((linked o).comps 0) ((linked o).enums 0) (staticDef name).type.ty = some n)
    :
    ∃ blk, m.blocks b = some blk ∧ blk.size = n ∧ blk.align = (staticDef name).align ∧
      blk.kind = .object true ∧ blk.alive = true ∧ blockVolFree blk = true ∧ blk.shared = false ∧
      blk.owner = .unit ∧ blockConstFree blk = true := by
  obtain ⟨blk, hb, hi⟩ := init_obj hm hs hd hf hn (initBytes_none n (staticDef_init hname)) (volFreeIn_static o hname)
  obtain ⟨hsh, -, -⟩ := init_private hm (noInitAddrs_linked o) hs rfl hb hi.owner
  have hty := init_obj_ty hm hs hd hf hb
  exact ⟨blk, hb, hi.size, hi.align, hi.kind, hi.alive, hi.vol, hsh, hi.owner,
    by unfold blockConstFree; rw [hty]; exact constFree_static o hname⟩

/-- The three objects' startup blocks, owned by the unit. -/
theorem init_owner {o : Compile.Opts} {m : Mem} (hm : InitMem (linked o) m) {b : Nat} (hb : b < 3) :
    ∃ blk, m.blocks b = some blk ∧ blk.shared = false ∧ blk.owner = .unit := by
  have : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases this with rfl | rfl | rfl
  · obtain ⟨blk, h, -, -, -, -, -, p, w, -⟩ := init_glob hm (b := 0) (.inl rfl) (by rw [linked_syms]; rfl)
      (objDefs_buf o) (funDecls_buf o) (objSize_buf o)
    exact ⟨blk, h, p, w⟩
  · obtain ⟨blk, h, -, -, -, -, -, p, w, -⟩ := init_glob hm (b := 1) (.inr (.inl rfl)) (by rw [linked_syms]; rfl)
      (objDefs_len o) (funDecls_len o) (objSize_len o)
    exact ⟨blk, h, p, w⟩
  · obtain ⟨blk, h, -, -, -, -, -, p, w, -⟩ := init_glob hm (b := 2) (.inr (.inr rfl)) (by rw [linked_syms]; rfl)
      (objDefs_pend o) (funDecls_pend o) (objSize_pend o)
    exact ⟨blk, h, p, w⟩

/-- **The globals at startup**: blocks 0, 1 and 2 hold `buf`, `len` and
`pending`, with their cells in place (`GCells`). -/
theorem gcells_init {o : Compile.Opts} {m : Mem} (hm : InitMem (linked o) m) : GCells 0 1 2 m := by
  have get := @init_glob o m hm
  obtain ⟨b₀, h₀, s₀, a₀, k₀, l₀, v₀, p₀, -, c₀⟩ := get (b := 0) (.inl rfl) (by rw [linked_syms]; rfl) (objDefs_buf o)
    (funDecls_buf o) (objSize_buf o)
  obtain ⟨b₁, h₁, s₁, a₁, k₁, l₁, v₁, p₁, -, c₁⟩ := get (b := 1) (.inr (.inl rfl)) (by rw [linked_syms]; rfl) (objDefs_len o)
    (funDecls_len o) (objSize_len o)
  obtain ⟨b₂, h₂, s₂, a₂, k₂, l₂, v₂, p₂, -, c₂⟩ := get (b := 2) (.inr (.inr rfl)) (by rw [linked_syms]; rfl) (objDefs_pend o)
    (funDecls_pend o) (objSize_pend o)
  refine ⟨⟨b₁, h₁, by decide, l₁, k₁, by rw [s₁]; decide, .inl (by rw [a₁, staticDef_len_align]; decide), by decide, v₁, c₁⟩,
    ⟨b₂, h₂, by decide, l₂, k₂, by rw [s₂]; decide, .inl (by rw [a₂, staticDef_pend_align]; decide), by decide, v₂, c₂⟩,
    ⟨b₀, h₀, ⟨by decide, l₀, k₀, by rw [s₀]; decide, .inl (Nat.one_dvd _), by decide, v₀, c₀⟩, by simp [Block.isWritable, k₀]⟩,
    ?_, by decide⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨b₀, h₀, p₀⟩
  · exact ⟨b₁, h₁, p₁⟩
  · exact ⟨b₂, h₂, p₂⟩

end TrackerTheorems.Digits
