/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbPairInv
import TrackerTheorems.VCG.AmbHeld
import VerifiedCC.Proof.Progress.Pres

/-!
# The state invariants of the simulation, kept by every step of the fragment

`SimInv F L s` bundles what the simulation reads of a real state:

* `StInv` (AmbInv.lean): scopes and the types initialised;
* `MemAt` (AmbMemOK.lean): the memory invariant;
* `NoEmptyLiveAt`: no live block is empty (`NoEmptyLive`, AmbPairInv.lean);
* `HeldLenAt`: a held compound read holds as many bytes as its access
  (`HeldLen`, AmbHeld.lean);
* `SInvAt` (Progress/Inv.lean): the progress invariant.

`simInv_step`: a step of the fragment (`SFragS`) from a statement or
expression state, or from a return to no caller frame (`SimSrc`), keeps
them all. A return to a caller frame is not of the fragment's runs (the
fragment makes no calls).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open TrackerTheorems.Run VerifiedCC.Logic.VCG.Own VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress

/-- No live block of the state's memory is empty. -/
def NoEmptyLiveAt : State → Prop
  | .stmt _ _ _ _ m | .expr _ _ _ _ _ m | .ret _ _ _ _ m => NoEmptyLive m
  | _ => True

/-- The held compound reads of an expression state hold as many bytes as
their accesses. -/
def HeldLenAt (L : Linked) : State → Prop
  | .expr e _ _ a _ _ => HeldLen ⟨L, a⟩ e
  | _ => True

/-- **The state invariants of the simulation.** -/
def SimInv (F : Flags) (L : Linked) (s : State) : Prop :=
  StInv L s ∧ MemAt L s ∧ NoEmptyLiveAt s ∧ HeldLenAt L s ∧ SInvAt F L s

/-- The states the simulation steps from: statements, expressions, and
returns to no caller frame. -/
def SimSrc : State → Prop
  | .stmt .. | .expr .. => True
  | .ret _ _ _ stk _ => stk = []
  | _ => False

/-! ### Blocks freed, initialised or revealed -/

theorem lb_free (m : Mem) (b : BlockId) (blk : Block) : LBack m (m.free b blk) := by
  intro x blk' h ha
  simp only [Mem.free, Mem.update] at h
  by_cases e : x = b
  · simp only [e, ↓reduceIte, Option.some.injEq] at h; subst h; simp at ha
  · simp only [e, ↓reduceIte] at h; exact ⟨blk', h, ha, rfl⟩

theorem lb_freeAll : ∀ (m : Mem) (bs : List BlockId), LBack m (m.freeAll bs)
  | _, [] => LBack.refl _
  | m, b :: bs => by
    simp only [Mem.freeAll]
    split
    · exact (lb_free m b _).trans (lb_freeAll _ bs)
    · exact lb_freeAll m bs

theorem lb_setBytes {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (off : Nat) (bs : List AByte) :
    LBack m (m.update b (setBytes blk off bs)) :=
  lb_update hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem lb_initAgg {m m' : Mem} {n al : Nat} {p : Ptr} {bs : List AByte} {b : BlockId} {off : Nat}
    (h : InitAgg m n al p bs b off m') : LBack m m' := by
  cases h with
  | mk _ hb _ => exact (lb_commit m p true).trans (lb_setBytes (by rw [commit_blocks]; exact hb) _ _)

theorem lb_volAbi {T : Target} {es : Array EnumInfo} {m m' : Mem} {t : CType} {v : Val} {av : AbiVal}
    (h : VolAbi T es m t v m' av) : LBack m m' := by
  induction h with
  | ptr _ hr _ => exact lb_revealPtr hr
  | enum _ _ ih => exact ih
  | _ => exact LBack.refl m

/-! ### Each invariant -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event}

set_option maxHeartbeats 1000000 in
theorem stmt_noEmpty {st : Stmt} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}
    (hf : sfragOK st = true ∧ ContOK k = true) (hi : StInv L (.stmt st k a stk m)) (hne : NoEmptyLive m)
    {l : Option Event} {s' : State} (hs : Step L E log (.stmt st k a stk m) l s') : NoEmptyLiveAt s' := by
  cases hs
  all_goals (try (exfalso; simp_all [sfragOK, ContOK, sfragList, InitOK]; done))
  all_goals (try (exact trivial))
  all_goals (try (exact hne))
  case block hal => exact allocLocals_noEmpty hal hi.2.2 hne
  case nullEnd => exact hne.back (lb_freeAll _ _)
  case breakS => exact hne.back (lb_freeAll _ _)
  case continueS => exact hne.back (lb_freeAll _ _)
  case initAgg => exact hne.back (lb_setBytes ‹_› _ _)
  case initIndet => exact hne.back (lb_setBytes ‹_› _ _)
  case initZero => exact hne.back (lb_setBytes ‹_› _ _)
  case initZeroBF hw => exact hne.back (lb_bfWrite hw)
  case initZeroVol =>
    exact hne.back ((lb_setBytes ‹_› _ _).trans (lb_reveal ‹_›))

set_option maxHeartbeats 1000000 in
theorem expr_noEmpty {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}
    (hf : rfragOK e = true ∧ ECOK c = true ∧ ContOK k = true) (hne : NoEmptyLive m)
    {l : Option Event} {s' : State} (hs : Step L E log (.expr e c k a stk m) l s') : NoEmptyLiveAt s' := by
  cases hs
  all_goals (try (exfalso; simp_all [ECOK]; done))
  all_goals (try (frag_vac hf.1; done))
  all_goals (try (exact trivial))
  all_goals (try (exact hne))
  all_goals (try (split <;> first | exact trivial | exact hne; done))
  case exprStep hred => exact hne.red hred
  case initV => exact hne.back (lb_initialise ‹_›)
  case initNullptr => exact hne.back (lb_initialise ‹_›)
  case initAggV => exact hne.back (lb_initAgg ‹_›)
  case initVol =>
    exact hne.back ((lb_initialise ‹_›).trans ((lb_reveal ‹_›).trans (lb_volAbi ‹_›)))

set_option maxHeartbeats 1000000 in
theorem stmt_held {st : Stmt} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}
    (hf : sfragOK st = true ∧ ContOK k = true)
    {l : Option Event} {s' : State} (hs : Step L E log (.stmt st k a stk m) l s') : HeldLenAt L s' := by
  cases hs
  all_goals (try (exfalso; simp_all [sfragOK, ContOK, sfragList, InitOK]; done))
  all_goals (try (exact trivial))
  all_goals (try (exact heldLen_src _))

set_option maxHeartbeats 1000000 in
theorem expr_held {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}
    (hf : rfragOK e = true ∧ ECOK c = true ∧ ContOK k = true) (hh : HeldLen ⟨L, a⟩ e)
    {l : Option Event} {s' : State} (hs : Step L E log (.expr e c k a stk m) l s') : HeldLenAt L s' := by
  cases hs
  all_goals (try (exfalso; simp_all [ECOK]; done))
  all_goals (try (frag_vac hf.1; done))
  all_goals (try (exact trivial))
  all_goals (try (exact hh))
  all_goals (try (exact heldLen_src _))
  all_goals (try (split <;> first | exact trivial | exact hh | exact heldLen_src _; done))
  case exprStep hp hred => exact hh.plugRed hp (HeldLen.red hred) (fun _ _ e => by subst e; exact red_not_val hred)

/-- A return to no caller frame steps to no state the simulation reads. -/
theorem ret_succ {v : Val} {k : Cont} {a : Act} {m : Mem} {l : Option Event} {s' : State}
    (hs : Step L E log (.ret v k a [] m) l s') :
    StInv L s' ∧ MemAt L s' ∧ NoEmptyLiveAt s' ∧ HeldLenAt L s' := by
  cases hs <;> exact ⟨trivial, trivial, trivial, trivial⟩

end

/-- **Every step of the fragment keeps the simulation's invariants.** -/
theorem simInv_step {fl vo va am mem : Bool} {L : Linked} {E : EnvSpec} {log : List Event} (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L)
    (hvv : va = true → vo = false ∧ am = false) {s s' : State} {l : Option Event} (hsrc : SimSrc s) (hfrag : SFragS s)
    (hi : SimInv ⟨fl, vo, va, am, mem⟩ L s) (hs : Step L E log s l s') : SimInv ⟨fl, vo, va, am, mem⟩ L s' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hi
  have h₆ := SInvAt.step hU hs h₅ hvv
  cases s with
  | stmt st k a stk m =>
    exact ⟨stmt_inv hfrag h₁ hs, stmt_memAt hfrag h₂ hs, stmt_noEmpty hfrag h₁ h₃ hs, stmt_held hfrag hs, h₆⟩
  | expr e c k a stk m =>
    exact ⟨expr_inv hfrag h₁ hs, expr_memAt hfrag h₂ hs, expr_noEmpty hfrag h₃ hs, expr_held hfrag h₄ hs, h₆⟩
  | ret v k a stk m =>
    simp only [SimSrc] at hsrc; subst hsrc
    obtain ⟨g₁, g₂, g₃, g₄⟩ := ret_succ hs
    exact ⟨g₁, g₂, g₃, g₄, h₆⟩
  | _ => exact absurd hsrc id

end VerifiedCC.Logic.VCG
