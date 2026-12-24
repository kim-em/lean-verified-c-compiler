/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64

/-!
# Emission: its error branches

`emit` fails exactly when the asm library's checker rejects the emitted
program, the unit fails emission's checks (`unitChecks`), a section
labels a common symbol (`commLabelFree`), a symbol is defined twice (the checker rejects that too,
`emitUnit_defNames`), a function has a dynamic-stack instruction
(`Emit.NoDynForms`, the interim refusal of dynamic functions) or a
function has an atomic operation (`Emit.NoAtomForms`, the interim
refusal of atomics until docs/design/ATOMICS.md's PR A3-ii)
(`emit_ok_iff`), and on success its artifact is the emitted
program and model (`emit_ok_eq`). Totality therefore needs the
checker's acceptance of `(emitUnit o u alloc).asm`, `unitChecks`, which
can refuse a unit the checker accepts (23 parameters, say),
`commLabelFree`, which `Emit.total'` derives from the units' names, the
distinct definitions, which `Emit.total_of_spec` derives from `NamesOk`,
the interim `Emit.NoDynForms`, a premise of `Emit.total'`, and
`Emit.NoAtomForms`, a premise of `Emit.total'` until A3-ii.
`Emit.total'` (Proof/Emit/TotalText.lean; COMPILER-ARCH.md, section 3.5)
states it with all its premises, from `checkSpec`
(Proof/Asm/CheckSpec.lean), the checker's specification on emission's
fragment, for every assignment.
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Backend.X64 VerifiedCC.Compile

-- atom: removed by A3-ii (the `Emit.NoAtomForms` conjunct and its branch)
theorem emit_ok_iff (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment) :
    (∃ obj, emit o u alloc = .ok obj) ↔
      (emitUnit o u alloc).asm.check.isEmpty = true ∧ unitChecks u (emitUnit o u alloc).sections = true ∧
        commLabelFree o u (emitUnit o u alloc).sections = true ∧ ((emitUnit o u alloc).defs.map (·.name)).Nodup ∧
          Emit.NoDynForms u ∧ Emit.NoAtomForms u := by
  unfold emit
  simp only []
  by_cases h : (emitUnit o u alloc).asm.check.isEmpty = true
  · rw [dite_eq_left h]
    by_cases hc : unitChecks u (emitUnit o u alloc).sections = true
    · rw [dite_eq_left hc]
      by_cases hl : commLabelFree o u (emitUnit o u alloc).sections = true
      · rw [dite_eq_left hl]
        by_cases hd : ((emitUnit o u alloc).defs.map (·.name)).Nodup
        · rw [dite_eq_left (nodupB_iff.mpr hd)]
          by_cases hn : Emit.NoDynForms u
          · rw [if_pos ((Emit.noDynForms_iff u).mpr hn)]
            by_cases ha : Emit.NoAtomForms u
            · rw [if_pos ((Emit.noAtomForms_iff u).mpr ha)]; simp [h, hc, hl, hd, hn, ha]
            · rw [if_neg (fun h' => ha ((Emit.noAtomForms_iff u).mp h'))]; simp [ha]
          · rw [if_neg (fun h' => hn ((Emit.noDynForms_iff u).mp h'))]; simp [hn]
        · rw [dite_eq_right (fun h' => hd (nodupB_iff.mp h'))]; simp [hd]
      · rw [dite_eq_right hl]; simp [hl]
    · rw [dite_eq_right hc]; simp [hc]
  · rw [dite_eq_right h]
    exact ⟨fun ⟨_, h'⟩ => (by cases h'), fun h' => absurd h'.1 h⟩

-- atom: removed by A3-ii (the extra split: `emit`'s `Emit.noAtomForms` branch)
theorem emit_ok_eq {o : Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj}
    (h : emit o u alloc = .ok obj) :
    obj.asm = (emitUnit o u alloc).asm ∧ obj.sections = (emitUnit o u alloc).sections ∧
      obj.defs = (emitUnit o u alloc).defs ∧ obj.frames = (emitUnit o u alloc).frames := by
  unfold emit at h
  simp only [] at h
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · split at h
            · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- A successful emission passed `unitChecks`. -/
theorem emit_unitChecks {o : Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj}
    (h : emit o u alloc = .ok obj) : unitChecks u (emitUnit o u alloc).sections = true :=
  ((emit_ok_iff o u alloc).mp ⟨obj, h⟩).2.1

/-- A successful emission's unit has no dynamic-stack instruction. -/
theorem emit_noDynForms {o : Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj}
    (h : emit o u alloc = .ok obj) : Emit.NoDynForms u :=
  ((emit_ok_iff o u alloc).mp ⟨obj, h⟩).2.2.2.2.1

-- atom: removed by A3-ii
/-- A successful emission's unit has no atomic operation. -/
theorem emit_noAtomForms {o : Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj}
    (h : emit o u alloc = .ok obj) : Emit.NoAtomForms u :=
  ((emit_ok_iff o u alloc).mp ⟨obj, h⟩).2.2.2.2.2
/-- The back end's emission is `emit` with `place` of the allocated,
destructed unit. -/
theorem x64_emit (o : Opts) (m : Mx.Unit) : VerifiedCC.Backend.x64.emit o m = emit o (prepare m) place := by
  show emit o (prepare m) (placeFrom (placeTable (prepare m))) = _
  rw [placeFrom_table]

end VerifiedCC.Proof.Emit
