/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Regalloc
import VerifiedCC.Backend.X64.Mx.Sem

/-!
# Renaming every function of a list of units: the unit-level lookups

docs/design/SSA.md, section 5.5 (A3). `renU S m` replaces every function
`f` of `m` by `f.rename (S f)`. Renaming changes no name, signature,
global or declaration, so every unit-level lookup of `Mx.lts` on the
renamed units returns the renamed function, or the same value.
-/

namespace VerifiedCC.Proof.Alloc

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx

/-- Rename every function `f` of a unit by `S f`. -/
def renU (S : Func → VReg → VReg) (m : Mx.Unit) : Mx.Unit :=
  { m with funcs := m.funcs.map fun f => f.rename (S f) }

/-- Rename a function by its own renaming. -/
def renF (S : Func → VReg → VReg) (f : Func) : Func := f.rename (S f)

variable (S : Func → VReg → VReg) (P : List Mx.Unit) (FL : Bridge.FlatLayout)

theorem unit_eq : P.map Regalloc.unit = P.map (renU Regalloc.colour) := rfl

theorem zipIdx_renU : (P.map (renU S)).zipIdx = P.zipIdx.map fun (g, u) => (renU S g, u) := by
  rw [List.zipIdx_map]; rfl

theorem funcsOf_renU : funcsOf (P.map (renU S)) = (funcsOf P).map fun p => (p.1, renF S p.2) := by
  unfold funcsOf
  rw [zipIdx_renU, List.flatMap_map, List.map_flatMap]
  congr 1; funext x
  simp [renU, renF, List.map_map, Function.comp_def]

theorem findDef_renU (s : C.Sym) :
    findDef (P.map (renU S)) s = (findDef P s).map fun p => (p.1, renF S p.2) := by
  unfold findDef
  rw [funcsOf_renU, List.find?_map]
  rfl

theorem findDirect_renU (u : Nat) (f : SymRef) :
    findDirect (P.map (renU S)) u f = (findDirect P u f).map fun p => (p.1, renF S p.2) :=
  findDef_renU S P _

theorem findByAddr_renU (fa : Nat) :
    findByAddr (P.map (renU S)) FL fa = (findByAddr P FL fa).map fun p => (p.1, renF S p.2) := by
  unfold findByAddr
  rw [funcsOf_renU, List.find?_map]
  rfl

theorem symsOf_renU : symsOf (P.map (renU S)) = symsOf P := by
  unfold symsOf
  rw [zipIdx_renU, List.flatMap_map]
  congr 1; funext x
  simp [renU, List.map_map, Function.comp_def, Func.rename_name]

theorem isFuncSym_renU : isFuncSym (P.map (renU S)) = isFuncSym P := by
  funext s
  unfold isFuncSym
  rw [zipIdx_renU, List.any_map]
  congr 1; funext x
  simp [renU, Function.comp_def, List.any_map, Func.rename_name]

theorem symAt_renU : symAt (P.map (renU S)) FL = symAt P FL := by
  funext x
  unfold symAt
  rw [symsOf_renU, isFuncSym_renU]

theorem readOnly_renU : readOnly (P.map (renU S)) FL = readOnly P FL := by
  funext x
  unfold readOnly
  rw [zipIdx_renU, List.any_map]
  rfl

theorem writable_renU : writable (P.map (renU S)) FL = writable P FL := by
  funext h x
  unfold writable
  rw [symsOf_renU, zipIdx_renU, List.any_map]
  rfl

theorem declFits_renU (name : String) (args : List Arg) (ret : Option (Bits × Bool × Option VReg)) (σ : VReg → VReg) :
    declFits (P.map (renU S)) name (args.map (Arg.rename σ)) (ret.map fun p => (p.1, p.2.1, p.2.2.map σ)) =
      declFits P name args ret := by
  unfold declFits
  rw [List.all_map]
  congr 1; funext u
  cases ret <;> simp [renU, List.map_map, Function.comp_def, Arg.rename]

theorem EnvResp_renU : EnvResp (P.map (renU S)) FL (.windows FL) = EnvResp P FL (.windows FL) := by
  unfold EnvResp; rw [symsOf_renU, readOnly_renU]

theorem EnvRespBad_renU : EnvRespBad (P.map (renU S)) FL (.windows FL) = EnvRespBad P FL (.windows FL) := by
  unfold EnvRespBad; rw [symsOf_renU, readOnly_renU]

end VerifiedCC.Proof.Alloc
