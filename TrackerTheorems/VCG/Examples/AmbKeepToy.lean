/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Examples.AmbToy
import TrackerTheorems.VCG.AmbKeepRun

/-!
# The caller's fragments kept, up to the store's cut (untrusted)

`AmbToy.lean`'s leaf `int f(int *p) { *p = 1; return 0; }` at an
ambiguous argument, run through `reach_of_view'` (AmbKeepRun.lean): the
real derivation of `toy_real` up to the cut after the store (`AfterStore`,
with `return 0;` still to run), every state of which also keeps, below the
caller's `next`, only the fragments the caller's memory `M` holds there
(`RK`), the store check of `f` discharged by `decide` (`toy_storeOK`) and
`RK` at entry by `rk_entryState`.

`*p = 1` is a store through a pointer to an object outside `f`'s frame:
it passes the store check because it is at `int` (`FragFree`). A
synthetic store node tagged at a pointer type, through a designator that
is not a local, is a `BadStore` (`badStore_ptr`; not a typed C
dereference of `p`, whose type would be `int`), and the same node to the
local `p` is not (`badStore_local`).
-/

namespace VerifiedCC.Logic.VCG.Examples.AmbToy

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Proof.Progress
  LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run

/-- **`f` passes the store check.** -/
theorem toy_storeOK : LeafStoreOK toyP "f" = true := by decide

/-- `*p = 1` is not a store that may write fragments. -/
example : BadStore (.assign lhs one) = false := by decide

/-- A synthetic store node at a pointer type, through a designator that
is not a local, is one. -/
theorem badStore_ptr : BadStore (.assign (.mk (.deref pRd false) tP .lvalue l0) pRd) = true := by decide

/-- The same store to the local `p` passes. -/
theorem badStore_local : BadStore (.assign (.mk (.var (.local "p")) tP .lvalue l0) pRd) = false := by decide

/-- **`toy_real` with the caller's fragments kept** (`reach_of_view'`). -/
theorem toy_real_keep {fl vo va am : Bool} {L : Linked} {E : EnvSpec} {u : Nat} {M : Mem} {b₁ b₂ j : Nat}
    {stk : List Frame} {log : List Event} {Kc : List Nat}
    (hU : UnitsAt ⟨fl, vo, va, am⟩ L) (hvv : va = true → vo = false ∧ am = false)
    (hT : L.target = Target.x86_64_linux) (hu : L.units[u]? = some toyP)
    (hS : SInvAt ⟨fl, vo, va, am⟩ L (entS L u M (.amb b₁ b₂ j .whole) stk))
    (hP : PInv ⟨fl, vo, va, am⟩ (entS L u M (.amb b₁ b₂ j .whole) stk))
    (hne : NoEmptyLive (entM L u M (.amb b₁ b₂ j .whole))) (hf : EAmbFresh (entM L u M (.amb b₁ b₂ j .whole)))
    (hadj : EAdj (entM L u M (.amb b₁ b₂ j .whole)))
    (hcb : ConsBelow (entM L u M (.amb b₁ b₂ j .whole)) (entM L u M (.amb b₁ b₂ j .whole)).next)
    (hcells : ∀ i ∈ Kc, ∃ b off al c₁ c₂ j' sb,
      ptrCellAt (entM L u M (.amb b₁ b₂ j .whole)) b off al = some (.amb c₁ c₂ j' sb) ∧
      (entM L u M (.amb b₁ b₂ j .whole)).ambRep j' = (entM L u M (.amb b₁ b₂ j .whole)).ambRep i ∧
      (entM L u M (.amb b₁ b₂ j .whole)).choiceOf j' ≠ some false ∧ UpperOK (entM L u M (.amb b₁ b₂ j .whole)) c₁ c₂)
    (hin : inKc Kc (entM L u M (.amb b₁ b₂ j .whole)) j = true)
    (hb₂ : b₂ < M.next) (hs : SlotAt M b₂ 0 4 4) (hstk : Internal stk) :
    Reach (openLTS L E) (Lift (SimRK ⟨fl, vo, va, am⟩ L M.next M stk) fun _ => True)
      (Lift (SimRK ⟨fl, vo, va, am⟩ L M.next M stk) fun _ => False)
      (Lift (SimRK ⟨fl, vo, va, am⟩ L M.next M stk) (AfterStore b₂)) (entS L u M (.amb b₁ b₂ j .whole) stk, log) :=
  reach_of_view' hU hvv (fun _ h => h) (fun _ h => afterStore_live h)
    (view_reach (E := E) (log := log) hT (lit_cell hin) (slot_view (pushArgs_slotAt_lt (toy_fit _) hb₂ hs))) _
    ⟨toy_simR hT hu hS hP hne hf hadj hcb hcells, rk_entryState (toy_fit _),
      sStoreS_entry toy_defBody toy_storeOK, amk_entryState,
      stkK_entryState hstk, szK_entryState (toy_fit _)⟩

/-- **At the store's cut, the caller's fragments are kept**: at each
final state of `toy_real_keep`'s derivation (after the store), every fragment of a block below
`M.next` is one `M` holds at the same place (a store may have
overwritten one of `M`'s). -/
theorem toy_end_keep {fl vo va am : Bool} {L : Linked} {M : Mem} {b₂ : Nat} {stk : List Frame}
    {c : State × List Event}
    (h : Lift (SimRK ⟨fl, vo, va, am⟩ L M.next M stk) (AfterStore b₂) c) {m : Mem}
    (hm : VerifiedCC.Proof.CStep.memOf c.1 = some m) : FragKeep M.next M m :=
  Lift.fragKeep h hm

end VerifiedCC.Logic.VCG.Examples.AmbToy
