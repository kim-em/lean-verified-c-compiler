/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.StepWait
import VerifiedCC.Bridge.SlotLemmas

/-!
# The memory bridge: the snapshot at a return to the environment

A return to the environment carries a snapshot of the memory (#36's
snapshot part): the flat machine's `retOut` takes any `s` that holds
the flat memory outside the free stack and the reserved bytes
(`Cfg.SnapAt`), the block semantics' any `s` that holds every byte of a
live shared object, its integer value where defined (`C.Mem.SnapOK`).
`snapOK_of_snapAt` relates them at the wait state the return leaves: no
live object is in the free stack or a reserved byte (`StackOwn`,
`reserved_wait`), each of its bytes is mapped and related
(`MemInv.contents`), and a related byte is the integer value where that
is defined (`MemInv.intByte_eq`).
-/

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg

/-- **The flat snapshot is a snapshot of the block memory** at a wait
state: a byte of a live shared object lies outside the free stack and
the reserved bytes, where the flat snapshot holds the flat memory,
which is related to the object's byte. -/
theorem snapOK_of_snapAt {FL : FlatLayout} (hlo : FL.stackLo % 16 = 0) {ta : TA} {m : Mem} {f : FMem}
    {stk : List Cfg.Frame} {fstk : List FFrame} {sp : Nat} {s : Snapshot}
    (hI : MemInv ta m f) (hst : StackRel FL ta m stk fstk) (hg : sp ≤ stkSp FL fstk ∧ Nested FL fstk)
    (hown : StackOwn FL ta m (stkLive stk)) (hs : Cfg.SnapAt FL fstk sp f s) : m.SnapOK s := by
  rintro x b blk base ⟨hb, hal, hobj, -, had, hge, hlt⟩
  have hta := hI.revealed b blk base hb had
  have hx : base + (x - base) = x := by omega
  obtain ⟨w, hfw, hrel⟩ := hI.contents b blk base (x - base) hb hal hobj hta (by omega)
  rw [hx] at hfw
  have hres : stackReserved fstk x = false := by
    have := reserved_wait hlo hg.2 hown hst b blk base (x - base) hb hal hobj rfl hta (by omega)
    rwa [hx] at this
  have hfs : ¬ (FL.stackLo ≤ x ∧ x < sp) := by
    have htop := WaitStep.stkSp_le_top hg.2
    rcases hown b blk base hb hal hta with h | h
    · unfold OutStack at h; omega
    · have := WaitStep.stk_live hst hg.2 h hb hta; omega
  exact ⟨w, by rw [hs x hres hfs, hfw], fun w' hw' => (hI.intByte_eq hrel hw').symm⟩

end VerifiedCC.Bridge
