/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Args
import VerifiedCC.IR.Cfg.Flat

/-!
# Selected units have the same symbols, functions and read-only bytes

Selection keeps each unit's globals and declarations and each function's
name, so the `Mx` semantics of `gs.map (selectWith opt)` finds the same functions
(`findDef_select`, `findByAddr_select`), the same function symbol at an
address (`symAt_select`), and the same read-only bytes
(`readOnly_select`) and the same writable bytes (`writable_select`) as
the flat semantics of `gs`.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx

variable (gs : List Cfg.Unit) (FL : FlatLayout) {opt : List Rules.Rule}

theorem funcsOf_select : Mx.funcsOf (gs.map (selectWith opt)) = (funcsOf gs).map (fun p => (p.1, selFunc opt p.2)) := by
  simp [Mx.funcsOf, Bridge.funcsOf, List.zipIdx_map, List.flatMap_map, List.map_flatMap, selectWith, Function.comp_def]

theorem findDef_select (s : C.Sym) :
    Mx.findDef (gs.map (selectWith opt)) s = (Cfg.findDef gs s).map (fun p => (p.1, selFunc opt p.2)) := by
  simp only [Mx.findDef, Cfg.findDef, funcsOf_select, List.find?_map]
  rfl

theorem findByAddr_select (f : Nat) :
    Mx.findByAddr (gs.map (selectWith opt)) FL f = (Cfg.findByAddr gs FL f).map (fun p => (p.1, selFunc opt p.2)) := by
  simp only [Mx.findByAddr, Cfg.findByAddr, funcsOf_select, List.find?_map]
  rfl

theorem symsOf_select : Mx.symsOf (gs.map (selectWith opt)) = Bridge.symsOf gs := by
  simp [Mx.symsOf, Bridge.symsOf, unitSymSizes, List.zipIdx_map, List.flatMap_map, selectWith, Function.comp_def, selFunc]

theorem isFuncSym_select : Mx.isFuncSym (gs.map (selectWith opt)) = Cfg.isFuncSym gs := by
  funext s
  simp [Mx.isFuncSym, Cfg.isFuncSym, List.zipIdx_map, selectWith, Function.comp_def, selFunc, List.any_map]

theorem readOnly_select : Mx.readOnly (gs.map (selectWith opt)) FL = Cfg.readOnlyB gs FL := by
  funext x
  simp only [Mx.readOnly, Cfg.readOnlyB, List.zipIdx_map, selectWith, List.any_map, Function.comp_def, Prod.map]
  congr 1

theorem writable_select (h : Flat.Heap) : Mx.writable (gs.map (selectWith opt)) FL h = Cfg.writableB gs FL h := by
  funext x
  simp only [Mx.writable, Cfg.writableB, symsOf_select, List.zipIdx_map, selectWith, List.any_map, Function.comp_def,
    Prod.map, id]

theorem symAt_select (x : Nat) :
    Mx.symAt (gs.map (selectWith opt)) FL x =
      ((Bridge.symsOf gs).find? fun (s, _) => Cfg.isFuncSym gs s && FL.symAddr s == some x).map (·.1) := by
  simp only [Mx.symAt, symsOf_select, isFuncSym_select]

end VerifiedCC.Backend.X64.Select
