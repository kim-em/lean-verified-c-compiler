/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Call

/-!
# Binding integer and pointer parameters, any number

`BindParams` binds a function's parameters one at a time, each to a
fresh block holding its argument converted to the parameter's type
(`BindParams.cons`). For an integer parameter whose block is a
writable, non-volatile cell (`CellAt`: not `const`, not `volatile`)
`bindParams_cons_int`
gives the first binding exactly and the rest of the binding from there,
and `bindParams_cons_int_exists` builds one; by induction on the list,
`BindParams` of `n` integer parameters is `n` such steps (`bindParams_one`
is the case of one). A pointer parameter, its block a writable slot
(`SlotAt`), binds the same way (`bindParams_cons_ptr`,
`bindParams_cons_ptr_exists`), its argument stored whole
(`storePtrMem`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

section
variable {L : Linked} {a : Act} {m : Mem} {p : Param} {ps : List Param} {v x : Int} {vs : List Val} {a' : Act}
  {m' : Mem} {bs : List BlockId} {sz n : Nat} {sg : Bool} {al : Nat}

/-- **The first of several integer parameters**, its block a writable,
non-volatile cell: a fresh block holding the argument converted to the
parameter's type, then the rest. -/
theorem bindParams_cons_int (h : BindParams L a m (p :: ps) (.int v :: vs) a' m' bs)
    (hsz : sizeOf L.target (L.enums a.unit) p.var.type.ty = some sz) (hacc : accessOf L.target (L.enums a.unit) p.var.type = some (.int n sg, al))
    (hev : entryVal L.target (L.enums a.unit) p.incoming.ty p.var.type.ty (.int v) = .int x)
    (hcell : CellAt (paramAlloc L a m p sz).1 m.next n al) :
    ∃ bs', bs = m.next :: bs' ∧
      BindParams L (a.bind p.var.name m.next) (storeMem (paramAlloc L a m p sz).1 m.next n x) ps vs a' m' bs' := by
  cases h with
  | cons hsz' hacc' _ hin hrest =>
    rw [hsz] at hsz'; cases hsz'
    rw [hacc] at hacc'; cases hacc'
    rw [hev] at hin
    rw [initialise_cell_inv hcell hin] at hrest
    exact ⟨_, rfl, hrest⟩
  | consFlt => cases ‹FltConv _ _ _ _›

/-- The binding of `bindParams_cons_int` exists, given a placement of
the first block, a writable, non-volatile cell, and a binding of the
rest. -/
theorem bindParams_cons_int_exists (hsz : sizeOf L.target (L.enums a.unit) p.var.type.ty = some sz)
    (hacc : accessOf L.target (L.enums a.unit) p.var.type = some (.int n sg, al))
    (hev : entryVal L.target (L.enums a.unit) p.incoming.ty p.var.type.ty (.int v) = .int x)
    (hcell : CellAt (paramAlloc L a m p sz).1 m.next n al)
    (hpl : ∃ pl, Mem.Consistent (paramAlloc L a m p sz).1 pl)
    (hrest : BindParams L (a.bind p.var.name m.next) (storeMem (paramAlloc L a m p sz).1 m.next n x) ps vs a' m' bs) :
    BindParams L a m (p :: ps) (.int v :: vs) a' m' (m.next :: bs) := by
  have hin := initialise_cell (s := sg) hcell x
  rw [← hev] at hin
  exact .cons hsz hacc hpl hin hrest

/-- **The first of several parameters, a pointer**, its block a
writable, non-volatile slot: a fresh block holding the argument, then
the rest. -/
theorem bindParams_cons_ptr {q : Ptr} {c : Chunk} (hc : c = .ptr ∨ c = .fnPtr)
    (h : BindParams L a m (p :: ps) (.ptr q :: vs) a' m' bs)
    (hsz : sizeOf L.target (L.enums a.unit) p.var.type.ty = some sz) (hacc : accessOf L.target (L.enums a.unit) p.var.type = some (c, al))
    (hev : entryVal L.target (L.enums a.unit) p.incoming.ty p.var.type.ty (.ptr q) = .ptr q)
    (hcell : SlotAt (paramAlloc L a m p sz).1 m.next 0 8 al) :
    ∃ bs', bs = m.next :: bs' ∧
      BindParams L (a.bind p.var.name m.next) (storePtrMem (paramAlloc L a m p sz).1 m.next 0 q) ps vs a' m' bs' := by
  cases h with
  | cons hsz' hacc' _ hin hrest =>
    rw [hsz] at hsz'; cases hsz'
    rw [hacc] at hacc'; cases hacc'
    rw [hev] at hin
    rw [initialise_ptrCell_inv hc hcell.readAt hin] at hrest
    exact ⟨_, rfl, hrest⟩
  | consFlt => cases ‹FltConv _ _ _ _›

/-- The binding of `bindParams_cons_ptr` exists, given a placement of
the first block, a writable, non-volatile slot, and a binding of the
rest. -/
theorem bindParams_cons_ptr_exists {q : Ptr} {c : Chunk} (hc : c = .ptr ∨ c = .fnPtr)
    (hsz : sizeOf L.target (L.enums a.unit) p.var.type.ty = some sz)
    (hacc : accessOf L.target (L.enums a.unit) p.var.type = some (c, al))
    (hev : entryVal L.target (L.enums a.unit) p.incoming.ty p.var.type.ty (.ptr q) = .ptr q)
    (hcell : SlotAt (paramAlloc L a m p sz).1 m.next 0 8 al)
    (hpl : ∃ pl, Mem.Consistent (paramAlloc L a m p sz).1 pl)
    (hrest : BindParams L (a.bind p.var.name m.next) (storePtrMem (paramAlloc L a m p sz).1 m.next 0 q) ps vs a' m' bs) :
    BindParams L a m (p :: ps) (.ptr q :: vs) a' m' (m.next :: bs) := by
  have hin := initialise_ptrCell hc hcell.readAt q
  rw [← hev] at hin
  exact .cons hsz hacc hpl hin hrest

end

end VerifiedCC.Logic
