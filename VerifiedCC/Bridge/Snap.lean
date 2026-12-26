/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.StepWait
import VerifiedCC.Bridge.SlotLemmas
import VerifiedCC.Bridge.CallLemmas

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
theorem snapOK_of_snapAt {FL : FlatLayout} {gs : List Cfg.Unit} {ta : TA} {m : Mem} {f : FMem}
    {stk : List Cfg.Frame} {fstk : List FFrame} {sp : Nat} {H : Heap} {s : Snapshot}
    (h16 : FL.stackLo % 16 = 0) (hI : MemInv ta m f) (hst : StackRel FL ta m stk fstk)
    (hg : sp ≤ stkSp FL fstk ∧ Nested FL fstk) (hr : PendRoom fstk) (hni : NotInternal fstk) (hown : StackOwn FL ta m (stkLive stk) (waitCalls FL fstk))
    (hH : HeapInv gs FL ta m H) (hv : VaOutStk m stk fstk) (hs : Cfg.SnapAt FL fstk sp H f s) : m.SnapOK s := by
  rintro x b blk base ⟨hb, hal, hobj, -, had, hge, hlt⟩
  have hta := hI.revealed b blk base hb had
  have hx : base + (x - base) = x := by omega
  obtain ⟨w, hfw, hrel⟩ := hI.contents b blk base (x - base) hb hal hobj hta (by omega)
  rw [hx] at hfw
  have htop := stkSp_le_top hg.2
  have hfr : ¬ EnvFree FL.stackLo FL.top sp (pendSps fstk) H x := by
    rintro ⟨hfree, hheap⟩
    rcases hown b blk base hb hal hta with h | h | ⟨how, -⟩
    · unfold OutStack at h
      rcases hfree with h1 | h1
      · simp only [below] at h1; omega
      · unfold inWindows at h1
        obtain ⟨s', hs', hw⟩ := List.any_eq_true.1 h1
        have := WaitStep.pendSps_ge hg.2 s' hs'
        simp only [inWindow, Bool.and_eq_true, decide_eq_true_eq] at hw
        unfold frameBase at hw; have := h16; omega
    · have := WaitStep.stk_live hst hg.2 hv h hb hta
      rcases hfree with h1 | h1
      · simp only [below] at h1; omega
      · have := WaitStep.stk_live_nowin hst hg.2 hr hv h hb hta (x - base) (by omega)
        rw [hx, h1] at this; cases this
    · have hrec := hH.recorded b blk base hb hal how hta
      have : inHeap H x = true := by
        simp only [inHeap, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨_, hrec, by omega, by omega⟩
      rw [this] at hheap; cases hheap
  have hres : (stackReserved fstk x && !(inHeap H x && inWindows FL.top (pendSps fstk) x)) = false := by
    rcases hown b blk base hb hal hta with h | h | ⟨how, -, -, hnh⟩
    · have : stackReserved fstk x = false := by
        cases hr' : stackReserved fstk x
        · rfl
        · have hrg := WaitStep.stackReserved_range hg.2 hr'
          cases fstk with
          | nil => simp [stackReserved] at hr'
          | cons fr rest =>
            have hf := hg.2.1
            have := hf.lo; have := hf.sp_eq; have := h16
            unfold OutStack at h
            simp only [stkSp, frameBase] at hrg
            omega
      rw [this]; rfl
    · have := (CallStep.stk_avoid hst hg.2 hv b h blk base hb hta).2 (x - base) (by omega)
      rw [hx] at this; rw [this]; rfl
    · cases hw : inWindows FL.top (pendSps fstk) x
      · have hnr : envReserved FL fstk x = false := by
          cases he : envReserved FL fstk x
          · rfl
          · obtain ⟨c, hc, hh⟩ := WaitStep.envReserved_held hg.2 hr hni he
            exact (hnh (x - base) (by omega) c hc (by rw [hx]; exact hh)).elim
        simp only [envReserved, hw, Bool.not_false, Bool.and_true] at hnr
        rw [hnr]; rfl
      · have hrec := hH.recorded b blk base hb hal how hta
        have : inHeap H x = true := by
          simp only [inHeap, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨_, hrec, by omega, by omega⟩
        rw [this]; simp
  exact ⟨w, by rw [hs x hres hfr, hfw], fun w' hw' => (hI.intByte_eq hrel hw').symm⟩

end VerifiedCC.Bridge
