/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Destruct.Prepare
import VerifiedCC.Proof.Emit.TotalUnit

/-!
# Destruction keeps emission's name facts

SSA destruction (`Destruct.unit`) adds register moves, which name no
symbol, and relabels edges: a terminator names the symbols it named
before, and the unit's functions, globals and declarations keep their
names. So `NamesOk'` carries over (`namesOk'_destruct`), as
`unitChecks` does (`Destruct.unitChecks_unit`), and so through allocation
and destruction together (`namesOk'_prepare`).
-/

namespace VerifiedCC.Proof.Destruct

open VerifiedCC.IR VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Destruct
open VerifiedCC.Proof.Emit VerifiedCC.Compile

theorem termSyms_dT (f : Func) (l : IR.Label) (t : Term) : termSyms (dT f l t) = termSyms t := by
  cases t <;> rfl

theorem unitRefs_destruct (o : Opts) (m : Mx.Unit) : unitRefs o (Destruct.unit m) = unitRefs o m := by
  simp [unitRefs, List.map_map, Function.comp_def]

theorem refInternal_destruct (m : Mx.Unit) (s : String) : refInternal (Destruct.unit m) s = refInternal m s := by
  simp only [refInternal, unit_globals, unit_funcs, unit_decls, List.find?_map, Function.comp_def, func_name]
  split <;> try rfl
  cases List.find? (fun x => x.name.name == s) m.funcs <;> rfl

/-- **`NamesOk'` of the destructed unit.** -/
theorem namesOk'_destruct {o : Opts} {m : Mx.Unit} (h : NamesOk' o m) : NamesOk' o (Destruct.unit m) where
  tag := h.tag
  plain := by rw [unitRefs_destruct]; exact h.plain
  distinct := by simpa [List.map_map, Function.comp_def] using h.distinct
  align := h.align
  refs := by
    intro f hf lb hlb
    simp only [unit_funcs, List.mem_map] at hf
    obtain ⟨f, hf, rfl⟩ := hf
    rw [unitRefs_destruct]
    refine ⟨fun i hi g hg => ?_, fun g hg => ?_⟩
    · rcases mem_body hlb hi with ⟨lb0, h0, hi0⟩ | ⟨d, s, rfl⟩
      · exact (h.refs f hf lb0 h0).1 i hi0 g hg
      · simp [mv, instrSyms, opndSyms] at hg
    · rcases mem_term hlb with ⟨lb0, h0, ht⟩ | ⟨l, ht⟩
      · rw [ht, termSyms_dT] at hg
        exact (h.refs f hf lb0 h0).2 g hg
      · simp [ht, termSyms] at hg
  dataRefs := h.dataRefs
  dataNames := by simpa only [refInternal_destruct, unit_globals] using h.dataNames

/-- **`NamesOk'` of the allocated, destructed unit.** -/
theorem namesOk'_prepare {o : Opts} {m : Mx.Unit} (h : NamesOk' o m) : NamesOk' o (prepare m) := by
  rw [prepare_eq]; exact namesOk'_destruct (namesOk'_unit h)

end VerifiedCC.Proof.Destruct
