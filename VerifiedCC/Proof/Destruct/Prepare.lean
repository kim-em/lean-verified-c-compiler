/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Prepare
import VerifiedCC.Proof.Destruct.Correct
import VerifiedCC.Proof.Destruct.Keep
import VerifiedCC.Proof.Alloc.Correct
import VerifiedCC.Proof.Alloc.Keep

/-!
# Allocation and destruction together

The facts about `prepare` (allocation, then destruction) that the proofs
downstream use: it refines (`prepare_correct`, `Alloc.correct` then
`Destruct.correct`), keeps `Mx.Ok` and emission's checks
(`prepare_ok`, `unitChecks_prepare`), and keeps the unit's names,
globals, declarations and signatures.
-/

namespace VerifiedCC.Proof.Destruct

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx

@[simp] theorem prepare_globals (m : Mx.Unit) : (prepare m).globals = m.globals := rfl
@[simp] theorem prepare_decls (m : Mx.Unit) : (prepare m).decls = m.decls := rfl
@[simp] theorem prepare_target (m : Mx.Unit) : (prepare m).target = m.target := rfl
@[simp] theorem prepare_funcs (m : Mx.Unit) : (prepare m).funcs = m.funcs.map prepareFunc := rfl
@[simp] theorem prepareFunc_name (f : Func) : (prepareFunc f).name = f.name := rfl
@[simp] theorem prepareFunc_sig (f : Func) : (prepareFunc f).sig = f.sig := rfl
@[simp] theorem prepareFunc_slots (f : Func) : (prepareFunc f).slots = f.slots := rfl
@[simp] theorem prepareFunc_entry (f : Func) : (prepareFunc f).entry = f.entry := rfl
@[simp] theorem prepareFunc_params_fst (f : Func) : (prepareFunc f).params.map (·.1) = f.params.map (·.1) :=
  Alloc.func_params_fst f

theorem map_prepare (P : List Mx.Unit) : P.map prepare = (P.map Regalloc.unit).map Destruct.unit := by
  simp only [List.map_map]; congr 1; funext m; exact prepare_eq m

theorem symsOf_prepare (P : List Mx.Unit) : symsOf (P.map prepare) = symsOf P := by
  rw [map_prepare, symsOf_unit (P.map Regalloc.unit), Alloc.symsOf_unit]

theorem prepare_ok {m : Mx.Unit} (h : m.Ok) : (prepare m).Ok := by
  rw [prepare_eq]; exact unit_ok (Alloc.unit_ok h)

theorem unitChecks_prepare {m : Mx.Unit} {secs : List ObjSection} (h : unitChecks m secs = true) :
    unitChecks (prepare m) secs = true := by
  rw [prepare_eq]; exact unitChecks_unit (by rw [Alloc.unitChecks_unit]; exact h)

/-- **Allocation and destruction refine**, on `Mx.Ok` units. -/
theorem prepare_correct {P : List Mx.Unit} (hP : ∀ m ∈ P, m.Ok) (FL : Bridge.FlatLayout) (f₀ : Bridge.Flat.FMem) :
    Refines (Mx.lts (P.map prepare) FL (.windows FL)) (Mx.init FL f₀) (Mx.lts P FL (.windows FL)) (Mx.init FL f₀) := by
  rw [map_prepare]
  refine (correct _ FL (fun m hm => ?_) f₀).trans (Alloc.correct P FL f₀)
  obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
  exact Alloc.unit_ok (hP m hm')

end VerifiedCC.Proof.Destruct
