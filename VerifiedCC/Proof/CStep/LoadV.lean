/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.Mem
import VerifiedCC.IR.Instr.LoadV

/-!
# Character reads (`Mem.LoadV`, `Mem.LoadChar`)

The ordinary scalar lvalue conversion of the C semantics, and a flagged
IR `load`, read with `Mem.LoadV` (other scalar reads, such as
`AsmArgs.outRW`, keep `Mem.Load`): `Mem.Load`, except
that a character read of an indeterminate (currently `.undef`) byte of an object that is not
`register`-like picks the byte and writes it back (`Mem.LoadChar.pick`;
docs/design/CHOICE-ORACLE.md, section 9). Every such read keeps the
memory invariant (`loadV_pres`; `Mem.loadV_cases`).
-/

namespace VerifiedCC.Proof.CStep

open VerifiedCC.C VerifiedCC.C.Mem

theorem pickOf_pres {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : PickOf m c al p b off m' v) : Pres m m' := by
  obtain ⟨s, m₀, blk, x, rfl, hl, hb, -, hu, rfl, -⟩ := h
  obtain ⟨rfl, hb₀⟩ := pick_mem hl hb hu
  exact (load_pres hl).trans (pres_update (blk := blk) (blk' := setBytes blk off [.int x]) hb₀
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)

theorem loadV_pres {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : LoadV m c al p b off m' v) : Pres m m' := by
  rcases loadV_frame h with h | ⟨m₀, v₀, blk, bs, hl, hb₀, rfl, -⟩ | ⟨_, _, blk, bs, _, -, hbw, -, hlw⟩
  · exact load_pres h
  · exact (load_pres hl).trans (pres_update (blk := blk) (blk' := setBytes blk off bs) hb₀
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)
  · exact (pres_update (blk := blk) (blk' := setBytes blk off bs) hbw
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl).trans (load_pres hlw)

end VerifiedCC.Proof.CStep
