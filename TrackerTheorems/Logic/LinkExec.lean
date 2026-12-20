/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.LinkStep

/-!
# Link monotonicity: the execution transport (#913)

An `Exec` of a good state without calls in `L` is one in `L'`, with the
states it ends at still good.
-/

namespace VerifiedCC.Logic.Link

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic.NoCall VerifiedCC.Logic.VaSlots

theorem allocLocals_act {L : Linked} {a m xs a' m' bs} (h : AllocLocals L a m xs a' m' bs) :
    a'.unit = a.unit ∧ a'.fn = a.fn := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ ih => exact ih

theorem enter_act {L : Linked} {a m fs k a' m' k'} (h : Enter L a m fs k a' m' k') :
    a'.unit = a.unit ∧ a'.fn = a.fn := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | block hal _ ih => exact ⟨ih.1.trans (allocLocals_act hal).1, ih.2.trans (allocLocals_act hal).2⟩
  | _ _ ih => exact ih

theorem callerStack_recordEvs {stk : List Frame} (hs : CallerStack stk) :
    ∀ evs : List Event, CallerStack (evs.foldl recordEv stk)
  | [] => hs
  | ev :: evs => callerStack_recordEvs (CallIn.callerStack_recordEv hs ev) evs

/-- The good parts of a state of activation `a'` from those of one of
activation `a` with the same unit and function. -/
theorem good_of {L L' : Linked} {B : Nat} {a a' : Act} (hu : a'.unit = a.unit) (hf : a'.fn = a.fn)
    (hA : CtxAgree L L' a.unit B) (hnr : L'.NoreturnFn a.fn ↔ L.NoreturnFn a.fn) :
    CtxAgree L L' a'.unit B ∧ (L'.NoreturnFn a'.fn ↔ L.NoreturnFn a'.fn) := by
  rw [hu, hf]; exact ⟨hA, hnr⟩

set_option hygiene false in
macro "good_close" : tactic => `(tactic| first
  | trivial
  | exact ⟨hA, hnr, hcs, NB.of_eq hN (hva _ _ rfl rfl)⟩
  | exact ⟨hA, hnr, callerStack_recordEvs hcs _, NB.of_eq hN (hva _ _ rfl rfl)⟩
  | exact ⟨(good_of (enter_act ‹_›).1 (enter_act ‹_›).2 hA hnr).1,
      (good_of (enter_act ‹_›).1 (enter_act ‹_›).2 hA hnr).2, hcs, NB.of_eq hN (hva _ _ rfl rfl)⟩
  | exact ⟨(good_of (allocLocals_act ‹_›).1 (allocLocals_act ‹_›).2 hA hnr).1,
      (good_of (allocLocals_act ‹_›).1 (allocLocals_act ‹_›).2 hA hnr).2, hcs, NB.of_eq hN (hva _ _ rfl rfl)⟩)

set_option maxHeartbeats 0 in
/-- **A silent step of a good state without calls leads to a good
state.** -/
theorem good_step {L L' : Linked} {E : EnvSpec} {log : List Event} {B : Nat} {s s' : State}
    (hg : Good L L' B s) (hs : stNC s = true) (h : Step L E log s none s') : Good L L' B s' := by
  have hva := fun m m' => step_va h hs (m := m) (m' := m')
  cases h
  case call =>
    exfalso
    obtain ⟨_, _, _, _, _, _, _, _, hp⟩ := callStep_plug ‹CallStep _ _ _ _ _ _ _ _ _ _ _›
    simp only [stNC, Bool.and_eq_true] at hs
    exact not_plug_call hs.1.1.1.1 hp
  case retInternal => simp [Good, CallerStack] at hg
  case emitNil => exact hg
  all_goals (try (simp [Good] at hg; done))
  all_goals (simp only [Good] at hg; obtain ⟨hA, hnr, hcs, hN⟩ := hg)
  all_goals (try split)
  all_goals (simp only [Good]; try good_close)

/-- **The execution transport.** -/
theorem exec_agree {L L' : Linked} {E : EnvSpec} {log : List Event} {B : Nat} {Q : State → Prop} {s : State}
    (h : Exec L E log Q s) (hg : Good L L' B s) (hs : stNC s = true) :
    Exec L' E log (fun st => Q st ∧ Good L L' B st ∧ stNC st = true) s := by
  induction h with
  | done hq => exact .done ⟨hq, hg, hs⟩
  | step hp hl _ ih =>
    obtain ⟨s', h'⟩ := hp
    refine .step ⟨s', step_agree hg hs h'⟩ (fun l s' h'' => hl l s' (step_agree hg.symm hs h'')) fun s' h'' => ?_
    have h1 := step_agree hg.symm hs h''
    exact ih s' h1 (good_step hg hs h1) (step_nc h1 hs)

end VerifiedCC.Logic.Link
