/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64

/-!
# Emission: its one error branch

`emit` fails exactly when the asm library's checker rejects the emitted
program or the unit fails emission's checks (`unitChecks`; `emit_ok_iff`), and on success its artifact is the emitted
program and model (`emit_ok_eq`). So `Emit.total` (COMPILER-ARCH.md,
section 3.5) reduces to `emit_check`: the checker accepts
`(emitUnit o u spillAll).asm` for every `Mx.Ok` unit whose names satisfy
the asm library's name rules. `emit_check` is owed: `Program.check` is
written imperatively (hash maps, loops), and its proof waits for the
asm library's specification of the checker (`docs/ASM.md`, *Checking*:
"its correctness theorems are later work").
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Backend.X64 VerifiedCC.Compile

theorem emit_ok_iff (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment) :
    (∃ obj, emit o u alloc = .ok obj) ↔
      (emitUnit o u alloc).asm.check.isEmpty = true ∧ unitChecks u (emitUnit o u alloc).sections = true := by
  unfold emit
  simp only []
  by_cases h : (emitUnit o u alloc).asm.check.isEmpty = true
  · rw [dite_eq_left h]
    cases hc : unitChecks u (emitUnit o u alloc).sections
    · simp
    · simp [h]
  · rw [dite_eq_right h]
    exact ⟨fun ⟨_, h'⟩ => (by cases h'), fun h' => absurd h'.1 h⟩

theorem emit_ok_eq {o : Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj}
    (h : emit o u alloc = .ok obj) :
    obj.asm = (emitUnit o u alloc).asm ∧ obj.sections = (emitUnit o u alloc).sections ∧
      obj.defs = (emitUnit o u alloc).defs ∧ obj.frames = (emitUnit o u alloc).frames := by
  unfold emit at h
  simp only [] at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases h
  · cases h

/-- A successful emission passed `unitChecks`. -/
theorem emit_unitChecks {o : Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj}
    (h : emit o u alloc = .ok obj) : unitChecks u (emitUnit o u alloc).sections = true :=
  ((emit_ok_iff o u alloc).mp ⟨obj, h⟩).2

/-- The back end's emission is `emit` with `spillAll` of the allocated unit. -/
theorem x64_emit (o : Opts) (m : Mx.Unit) : VerifiedCC.Backend.x64.emit o m = emit o (Regalloc.unit m) spillAll := rfl

end VerifiedCC.Proof.Emit
