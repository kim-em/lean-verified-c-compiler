/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Observed
import TrackerTheorems.Logic.Statics

/-!
# Frames kept but for placement constraints

`KeepsP m m₂` (`Keeps.lean`) is `Keeps` with `m₂`'s placement
constraints ignored: what a callee whose conditions go through the
generic condition rule (`exec_iteC`, which leaves an `Observed` memory,
constraints added) can promise its caller. The frame rules of `Keeps`
carry over:

* `KeepsP.setMem`, `KeepsP.storeMem`: a write into an old block, made on
  both sides;
* `KeepsP.callN`: the blocks of a frame pushed onto `m` (`Pushed`) die,
  and what is left is `m` kept but for constraints;
* `KeepsP.of_keeps_trans`: kept, then kept but for constraints.

Writes and frees leave the constraints alone (`setMem_setCons`,
`freeAll_setCons`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C VerifiedCC.C.Mem

/-- A byte write commutes with setting the constraints. -/
theorem setMem_setCons (m : Mem) (cs : List PlaceCon) (b : BlockId) (off : Nat) (bs : List AByte) :
    setMem ({ m with constraints := cs } : Mem) b off bs = { setMem m b off bs with constraints := cs } := by
  unfold setMem
  cases m.blocks b <;> simp [Mem.update]

namespace KeepsP
variable {m m₁ m₂ m' : Mem}

/-- **A write into an old block**, made on both sides. -/
theorem setMem (h : KeepsP m₁ m₂) {b : BlockId} (hb : b < m₁.next) (off : Nat) (bs : List AByte) :
    KeepsP (VerifiedCC.Logic.setMem m₁ b off bs) (VerifiedCC.Logic.setMem m₂ b off bs) := by
  unfold KeepsP
  rw [setMem_constraints, ← setMem_setCons]
  exact Keeps.setMem h hb off bs

theorem storeMem (h : KeepsP m₁ m₂) {b : BlockId} (hb : b < m₁.next) (n : Nat) (v : Int) :
    KeepsP (VerifiedCC.Logic.storeMem m₁ b n v) (VerifiedCC.Logic.storeMem m₂ b n v) := h.setMem hb _ _

/-- **The blocks of a pushed frame die**: `k` blocks pushed onto `m`
(`Pushed m m' k`), then kept but for constraints, and freed. -/
theorem callN (hf : Mem.Fresh m) {k : Nat} (hp : Pushed m m' k) (h : KeepsP m' m₂) :
    KeepsP m (m₂.freeAll (List.range' m.next k)) := by
  have hc : m'.constraints = m.constraints := by
    have := congrArg Mem.constraints hp.rest; simpa using this
  have := Keeps.callN hf hp h
  unfold KeepsP
  rw [freeAll_setCons] at this
  rw [← hc]; exact this

/-- Kept, then kept but for constraints. -/
theorem of_keeps_trans (h₁ : Keeps m m₁) (h₂ : KeepsP m₁ m₂) : KeepsP m m₂ := (of_keeps h₁).trans h₂

end KeepsP

end VerifiedCC.Logic
