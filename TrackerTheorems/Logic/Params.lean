/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Call

/-!
# Binding integer parameters, any number

`BindParams` binds a function's parameters one at a time, each to a
fresh block holding its argument converted to the parameter's type
(`BindParams.cons`). For an integer parameter whose block is a
writable, non-volatile cell (`CellAt`: not `const`, not `volatile`)
`bindParams_cons_int`
gives the first binding exactly and the rest of the binding from there,
and `bindParams_cons_int_exists` builds one; by induction on the list,
`BindParams` of `n` integer parameters is `n` such steps (`bindParams_one`
is the case of one).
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
    (hsz : sizeOf L.target p.var.type.ty = some sz) (hacc : accessOf L.target p.var.type = some (.int n sg, al))
    (hev : entryVal L.target p.incoming.ty p.var.type.ty (.int v) = .int x)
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
theorem bindParams_cons_int_exists (hsz : sizeOf L.target p.var.type.ty = some sz)
    (hacc : accessOf L.target p.var.type = some (.int n sg, al))
    (hev : entryVal L.target p.incoming.ty p.var.type.ty (.int v) = .int x)
    (hcell : CellAt (paramAlloc L a m p sz).1 m.next n al)
    (hpl : ∃ pl, Mem.Consistent (paramAlloc L a m p sz).1 pl)
    (hrest : BindParams L (a.bind p.var.name m.next) (storeMem (paramAlloc L a m p sz).1 m.next n x) ps vs a' m' bs) :
    BindParams L a m (p :: ps) (.int v :: vs) a' m' (m.next :: bs) := by
  have hin := initialise_cell (s := sg) hcell x
  rw [← hev] at hin
  exact .cons hsz hacc hpl hin hrest

end

end VerifiedCC.Logic
