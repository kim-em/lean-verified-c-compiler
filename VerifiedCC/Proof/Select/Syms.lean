/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Args
import VerifiedCC.IR.Cfg.Flat

/-!
# Selected units have the same symbols, functions and read-only bytes

Selection keeps each unit's globals and declarations and each function's
name, so the `Mx` semantics of `selUnits O gs` (unit `u` selected with
its own optional rules and compare-and-branch mode `O u`) finds the same functions
(`findDef_selUnits`, `findByAddr_selUnits`), the same function symbol at
an address (`symAt_selUnits`), and the same read-only bytes
(`readOnly_selUnits`) and the same writable bytes (`writable_selUnits`)
as the flat semantics of `gs`. The `*_select` lemmas (`findDef_select`
and the others) are their corollaries for `gs.map (selectWith opt cb)`, one
list of rules and one mode for every unit (`selUnits_const`).

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx

/-- The units of a link, each selected with its own optional rules and
compare-and-branch mode: unit `u` with `O u`. -/
def selUnits (O : Nat → List Rules.Rule × Bool) (gs : List Cfg.Unit) : List Mx.Unit :=
  gs.mapIdx fun u g => selectWith (O u).1 (O u).2 g

@[simp] theorem length_selUnits (O : Nat → List Rules.Rule × Bool) (gs : List Cfg.Unit) :
    (selUnits O gs).length = gs.length := by
  simp [selUnits]

theorem selUnits_const (opt : List Rules.Rule) (cb : Bool) (gs : List Cfg.Unit) :
    selUnits (fun _ => (opt, cb)) gs = gs.map (selectWith opt cb) := by
  apply List.ext_getElem <;> simp [selUnits]

theorem zipIdx_selUnits (O : Nat → List Rules.Rule × Bool) (gs : List Cfg.Unit) :
    (selUnits O gs).zipIdx = gs.zipIdx.map fun p => (selectWith (O p.2).1 (O p.2).2 p.1, p.2) := by
  apply List.ext_getElem <;> simp [selUnits]

theorem mem_selUnits {O : Nat → List Rules.Rule × Bool} {gs : List Cfg.Unit} {x : Mx.Unit} (h : x ∈ selUnits O gs) :
    ∃ u, ∃ g ∈ gs, x = selectWith (O u).1 (O u).2 g := by
  simp only [selUnits, List.mem_mapIdx] at h
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u, _, List.getElem_mem hu, rfl⟩

variable (gs : List Cfg.Unit) (FL : FlatLayout) {O : Nat → List Rules.Rule × Bool} {opt : List Rules.Rule} {cb : Bool}

theorem funcsOf_selUnits :
    Mx.funcsOf (selUnits O gs) = (funcsOf gs).map (fun p => (p.1, selFunc (O p.1).1 (O p.1).2 p.2)) := by
  simp [Mx.funcsOf, Bridge.funcsOf, zipIdx_selUnits, List.flatMap_map, List.map_flatMap, selectWith, Function.comp_def]

theorem findDef_selUnits (s : C.Sym) :
    Mx.findDef (selUnits O gs) s = (Cfg.findDef gs s).map (fun p => (p.1, selFunc (O p.1).1 (O p.1).2 p.2)) := by
  simp only [Mx.findDef, Cfg.findDef, funcsOf_selUnits, List.find?_map]
  rfl

theorem findByAddr_selUnits (f : Nat) :
    Mx.findByAddr (selUnits O gs) FL f = (Cfg.findByAddr gs FL f).map (fun p => (p.1, selFunc (O p.1).1 (O p.1).2 p.2)) := by
  simp only [Mx.findByAddr, Cfg.findByAddr, funcsOf_selUnits, List.find?_map]
  rfl

theorem symsOf_selUnits : Mx.symsOf (selUnits O gs) = Bridge.symsOf gs := by
  simp [Mx.symsOf, Bridge.symsOf, unitSymSizes, zipIdx_selUnits, List.flatMap_map, selectWith, Function.comp_def,
    selFunc]

theorem isFuncSym_selUnits : Mx.isFuncSym (selUnits O gs) = Cfg.isFuncSym gs := by
  funext s
  simp [Mx.isFuncSym, Cfg.isFuncSym, zipIdx_selUnits, selectWith, Function.comp_def, selFunc, List.any_map]

theorem readOnly_selUnits : Mx.readOnly (selUnits O gs) FL = Cfg.readOnlyB gs FL := by
  funext x
  simp only [Mx.readOnly, Cfg.readOnlyB, zipIdx_selUnits, selectWith, List.any_map, Function.comp_def]
  congr 1

theorem writable_selUnits (h : Flat.Heap) : Mx.writable (selUnits O gs) FL h = Cfg.writableB gs FL h := by
  funext x
  simp only [Mx.writable, Cfg.writableB, symsOf_selUnits, zipIdx_selUnits, selectWith, List.any_map,
    Function.comp_def]

theorem symAt_selUnits (x : Nat) :
    Mx.symAt (selUnits O gs) FL x =
      ((Bridge.symsOf gs).find? fun (s, _) => Cfg.isFuncSym gs s && FL.symAddr s == some x).map (·.1) := by
  simp only [Mx.symAt, symsOf_selUnits, isFuncSym_selUnits]

/-! The same for one list of optional rules and one mode for every unit. -/

theorem funcsOf_select : Mx.funcsOf (gs.map (selectWith opt cb)) = (funcsOf gs).map (fun p => (p.1, selFunc opt cb p.2)) := by
  rw [← selUnits_const, funcsOf_selUnits]

theorem findDef_select (s : C.Sym) :
    Mx.findDef (gs.map (selectWith opt cb)) s = (Cfg.findDef gs s).map (fun p => (p.1, selFunc opt cb p.2)) := by
  rw [← selUnits_const, findDef_selUnits]

theorem findByAddr_select (f : Nat) :
    Mx.findByAddr (gs.map (selectWith opt cb)) FL f = (Cfg.findByAddr gs FL f).map (fun p => (p.1, selFunc opt cb p.2)) := by
  rw [← selUnits_const, findByAddr_selUnits]

theorem symsOf_select : Mx.symsOf (gs.map (selectWith opt cb)) = Bridge.symsOf gs := by
  rw [← selUnits_const, symsOf_selUnits]

theorem isFuncSym_select : Mx.isFuncSym (gs.map (selectWith opt cb)) = Cfg.isFuncSym gs := by
  rw [← selUnits_const, isFuncSym_selUnits]

theorem readOnly_select : Mx.readOnly (gs.map (selectWith opt cb)) FL = Cfg.readOnlyB gs FL := by
  rw [← selUnits_const, readOnly_selUnits]

theorem writable_select (h : Flat.Heap) : Mx.writable (gs.map (selectWith opt cb)) FL h = Cfg.writableB gs FL h := by
  rw [← selUnits_const, writable_selUnits]

theorem symAt_select (x : Nat) :
    Mx.symAt (gs.map (selectWith opt cb)) FL x =
      ((Bridge.symsOf gs).find? fun (s, _) => Cfg.isFuncSym gs s && FL.symAddr s == some x).map (·.1) := by
  rw [← selUnits_const, symAt_selUnits]

end VerifiedCC.Backend.X64.Select
