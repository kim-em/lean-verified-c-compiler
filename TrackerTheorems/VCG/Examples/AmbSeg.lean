/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbSegEntry
import TrackerTheorems.VCG.Examples.AmbToy
import TrackerTheorems.VCG.Examples.AmbStatics

/-!
# A segment in the view: regressions

For `VCG/AmbSeg.lean` and `VCG/AmbSegEntry.lean`:
* **Lifted past calls.** The store `*p = 1` (`AmbToy.sStore`) run with a
  real continuation `kR` that calls `g()`, an internal call, and then
  `malloc`, a `libc` call: `kR` is not of the fragment (`kR_out`), its
  cut (`eraseK kR`) is, and the segment leaves only the way it ends
  (`seg_ne`). A derivation of the view of the cut state is one of the
  real state (`seg_real`), which ends at `.null` with `kR` next and `1` at
  `*p` in the real memory: the calls run afterwards, in real mode.
* **Re-entry after real mode.** At re-entry, the view's classes are
  chosen afresh (`hcells_of_cells`). An ambiguity real mode committed to
  its upper candidate (`AmbStaticsEx.M1up`) is admitted again; one it
  committed to its lower candidate (`AmbStaticsEx.M3`) is excluded:
  no class list holding it has `seg_simR`'s `hcells`.
-/

namespace VerifiedCC.Logic.VCG.Examples.AmbSegEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Proof.Progress
open LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run
open VerifiedCC.Logic.VCG.Examples.AmbToy

/-- `void`. -/
abbrev tV : QualType := .mk .void {} none

/-- A function designator of `void (void)`, decayed. -/
def fnG (s : String) : Ast.Expr :=
  .mk (.var (.global s none)) tV .rvalue l0

/-- `g();`: an internal call. -/
def sCall : Stmt := .expr (.mk (.call (fnG "g") #[] (FunType.mk tV [] false true) false) tV .rvalue l0)

/-- `malloc(8);`: a `libc` call. -/
def sMalloc : Stmt :=
  .expr (.mk (.call (fnG "malloc") #[.mk (.intConst 8) tI .rvalue l0] (FunType.mk tP [tI] false true) false) tP
    .rvalue l0)

/-- The real continuation past the store: the calls, then the body's end. -/
abbrev kR (bs : List BlockId) : Cont := .seq [sCall, sMalloc] (.endBlock [] (.endBlock bs .stop))

/-- The real continuation is not of the fragment. -/
theorem kR_out (bs : List BlockId) : ContOK (kR bs) = false := by
  have : sfragOK sCall = false := by decide
  simp [ContOK, sfragList, this]

/-- Its cut is: the body's blocks alone. -/
theorem kR_cut (bs : List BlockId) : eraseK (kR bs) = .endBlock [] (.endBlock bs .stop) := rfl

theorem cut_ok (bs : List BlockId) : ContOK (eraseK (kR bs)) = true := rfl

theorem cut_ty {L : Linked} {u : Nat} (bs : List BlockId) : ContTy (TyOK L u) (eraseK (kR bs)) := trivial

theorem frag_store : sfragOK sStore = true := by decide

/-- The segment leaves only the way it ends. -/
theorem seg_ne {a : Act} {stk : List Frame} {m : Mem} (bs : List BlockId) :
    NE (.stmt sStore (eraseK (kR bs)) a stk m) := by
  refine ⟨?_, ?_⟩
  · simp [kR_cut, brOf, coOf, Cont.breakOut, Cont.continueAt, stmtNE, sStore]
  · simp [kR_cut, ContNE]

/-- The store, in the view of the cut state, to the segment's end. -/
theorem view_seg {L : Linked} {E : EnvSpec} {log : List Event} {u pb b : Nat} {k : Cont}
    {stk : List Frame} {V : Mem} (hT : L.target = Target.x86_64_linux)
    (hp : ptrCellAt V pb 0 8 = some (.blk b 0 .whole)) (hs : SlotAt V b 0 4 4) :
    Reach (openLTS L E) (fun _ => True) (fun _ => False)
      (fun c => ∃ V', c.1 = .stmt .null k (actT u pb) stk V' ∧ cellValAt V' b 0 4 true 4 = some 1)
      (.stmt sStore k (actT u pb) stk V, log) := by
  have ha : AsgL ⟨L, actT u pb⟩ V lhs one b 0 (.int 4 true) 4 (.int 1) ((bytesOfInt 4 1).map AByte.int) := by
    refine ⟨?_, ?_, ?_, hs, rfl, .inl ⟨4, true, 1, rfl, rfl, rfl, ?_⟩⟩
    · simp only [lhs, pRd, locVal, ptrVal, readPtr, hT, acc_tP, ref_p, decl_p, ptr_tP, hp]; rfl
    · simp [volFree, namedObj, ptrObj, lhs, pRd]
    · show accessOf _ _ tI = _
      rw [hT, acc_tI]
    · simp [pureVal, one]
  exact Exec.reach (P := fun _ => True)
    (R := fun t => ∃ V', t = .stmt .null k (actT u pb) stk V' ∧ cellValAt V' b 0 4 true 4 = some 1)
    (exec_assignLStmt ha (.done ⟨_, rfl, cellValAt_setMem_self hs.readAt 1⟩))
    trivial fun _ ⟨V', e, hc⟩ => .done ⟨V', e, hc⟩

/-- The view's postcondition, read in a real state through the cut and the
view: `1` at `*p` in its memory. -/
theorem lift_cell {F : Flags} {L : Linked} {kR k : Cont} {a : Act} {b : BlockId} {c : State × List Event}
    (h : Lift (TruncR kR) (Lift (SimR F L)
      fun c => ∃ V', c.1 = .stmt .null k a [] V' ∧ cellValAt V' b 0 4 true 4 = some 1) c) :
    ∃ k' a' stk' M', c.1 = .stmt .null k' a' stk' M' ∧ cellValAt M' b 0 4 true 4 = some 1 := by
  obtain ⟨cv, ⟨-, hr⟩, cw, ⟨K, ⟨-, hst⟩, -⟩, V', e, hval⟩ := h
  obtain ⟨c₁, t⟩ := c; obtain ⟨cv₁, tv⟩ := cv; obtain ⟨cw₁, tw⟩ := cw
  simp only at e hst hr ⊢
  subst e
  cases hst with
  | stmt hm =>
    cases hr with
    | stmt _ => exact ⟨_, _, _, _, rfl, hm.cellValAt_of_view hval⟩
    | same h₁ _ => exact (h₁ _ _ _ _ _ rfl).elim

/-- **The store, lifted past the calls** (module documentation): from the
real state at the store with the calls next, a derivation ending at
`.null` with the calls still next, in real mode; where the view's
postcondition holds there, `1` is at `*p` in the real memory. `p`'s cell
holds an ambiguity of a class of `Kc`, so the view reads it as the
literal pointer to its upper candidate `b₂`. -/
theorem seg_real {fl vo va am : Bool} {L : Linked} {E : EnvSpec} {u pb b₁ b₂ j : Nat} {bs : List BlockId}
    {stk : List Frame} {M : Mem} {log : List Event} {Kc : List Nat}
    (hU : UnitsAt ⟨fl, vo, va, am⟩ L) (hvv : va = true → vo = false ∧ am = false)
    (hT : L.target = Target.x86_64_linux) (hu : L.units[u]? = some toyP)
    (hS : SInvAt ⟨fl, vo, va, am⟩ L (.stmt sStore (kR bs) (actT u pb) stk M))
    (hP : PInv ⟨fl, vo, va, am⟩ (.stmt sStore (kR bs) (actT u pb) stk M))
    (hel : NoEmptyLive M) (hok : VerifiedCC.Logic.MemOK M)
    (hcells : ∀ i ∈ Kc, ∃ b off al c₁ c₂ j' sb, ptrCellAt M b off al = some (.amb c₁ c₂ j' sb) ∧
      M.ambRep j' = M.ambRep i ∧ M.choiceOf j' ≠ some false ∧ HeapPair M c₁ c₂)
    (hp : ptrCellAt M pb 0 8 = some (.amb b₁ b₂ j .whole)) (hin : inKc Kc M j = true) (hs : SlotAt M b₂ 0 4 4) :
    Reach (openLTS L E) (fun _ => True) (fun _ => False)
      (fun c => ∃ a stk' M', (c.1 = .stmt .null (kR bs) a stk' M' ∨ c.1 = .stmt .null (.seq [] (kR bs)) a stk' M') ∧
        (Lift (TruncR (kR bs)) (Lift (SimR ⟨fl, vo, va, am⟩ L) fun c =>
          ∃ V', c.1 = .stmt .null (eraseK (kR bs)) (actT u pb) [] V' ∧ cellValAt V' b₂ 0 4 true 4 = some 1) c →
          cellValAt M' b₂ 0 4 true 4 = some 1))
      (.stmt sStore (kR bs) (actT u pb) stk M, log) := by
  have hsim := seg_simR (log := log) (Kc := Kc) (ContCut.cut (kR := kR bs)) hS hP (seg_ne bs) frag_store (cut_ok bs)
    (cut_ty bs) (actTy_leaf hT hu toy_defBody rfl toy_leafOK) hel hok hcells
  have hpv : ptrCellAt (viewMem Kc M) pb 0 8 = some (.blk b₂ 0 .whole) := by
    rw [ptrCellAt_viewMem, hp]; simp [litPtr, hin]
  have hv := view_seg (E := E) (log := log) (u := u) (k := eraseK (kR bs)) (stk := []) hT hpv (slot_view hs)
  have h := reach_seg hU hvv (fun _ h => h)
    (fun c ⟨V', e, _⟩ => by rw [e]; trivial) ContCut.cut hsim (seg_ne bs) hv
  have hcell : ∀ c a stk' M', c.1 = .stmt .null (kR bs) a stk' M' ∨ c.1 = .stmt .null (.seq [] (kR bs)) a stk' M' →
      Lift (TruncR (kR bs)) (Lift (SimR ⟨fl, vo, va, am⟩ L) fun c =>
        ∃ V', c.1 = .stmt .null (eraseK (kR bs)) (actT u pb) [] V' ∧ cellValAt V' b₂ 0 4 true 4 = some 1) c →
      cellValAt M' b₂ 0 4 true 4 = some 1 := by
    intro c a stk' M' hc hl
    obtain ⟨k', a', stk'', M'', e, hval⟩ := lift_cell hl
    rcases hc with hc | hc <;> rw [hc] at e <;> cases e <;> exact hval
  refine (h.weaken (fun _ _ => trivial) fun _ ⟨_, _, ⟨_, _, hw⟩⟩ => hw).bind fun c hq => .done ?_
  have hend : Lift (TruncR (kR bs)) (CutNull (kR bs)) c := by
    rcases hq with ⟨cv, hr, hq | hn⟩
    · refine ⟨cv, hr, ?_⟩
      obtain ⟨cw, ⟨K, ⟨-, hst⟩, -⟩, V', e, -⟩ := hq
      obtain ⟨cw₁, tw⟩ := cw; obtain ⟨cv₁, tv⟩ := cv
      simp only at e hst
      subst e
      cases hst with
      | stmt _ => exact ⟨_, _, _, _, rfl, .inl rfl⟩
    · exact ⟨cv, hr, hn⟩
  obtain ⟨a', stk', M', hc⟩ := cutNull_real hend
  exact ⟨a', stk', M', hc, hcell c a' stk' M' hc⟩

/-! ### Re-entry after real mode -/

open VerifiedCC.Logic.VCG.Examples.AmbStaticsEx in
/-- An ambiguity committed to its upper candidate in real mode is admitted
again: its class has `seg_simR`'s `hcells`. -/
example : ∀ i ∈ cellsKc M1up [(0, 0)], ∃ b off al b₁ b₂ j sb, ptrCellAt M1up b off al = some (.amb b₁ b₂ j sb) ∧
    M1up.ambRep j = M1up.ambRep i ∧ M1up.choiceOf j ≠ some false ∧ HeapPair M1up b₁ b₂ := by
  refine hcells_of_cells fun b o hm => ⟨2, ?_, by simp [Mem.blockSize, M1up, M1, heapBlk], ?_⟩
  · simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨_, up_cell0, .inl (by simp [Mem.norm, Mem.choiceOf, M1up, M1])⟩
  · intro b₁ j s hc
    simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    rw [up_cell0] at hc; cases hc
    intro blk₁ blk₂ h₁ h₂
    simp only [M1up, M1] at h₁ h₂
    simp at h₁ h₂
    subst h₁ h₂
    simp [lowBlk, heapBlk]

open VerifiedCC.Logic.VCG.Examples.AmbStaticsEx in
/-- An ambiguity committed to its lower candidate in real mode is
excluded: no class list holding its class has `hcells`. -/
example : ¬ ∀ i ∈ [0], ∃ b off al b₁ b₂ j sb, ptrCellAt M3 b off al = some (.amb b₁ b₂ j sb) ∧
    M3.ambRep j = M3.ambRep i ∧ M3.choiceOf j ≠ some false ∧ HeapPair M3 b₁ b₂ := by
  intro h
  obtain ⟨-, -, -, -, -, j, -, -, hr, hch, -⟩ := h 0 (by simp)
  simp only [M3, M1, id] at hr
  subst hr
  exact hch (by simp [Mem.choiceOf, M3, M1])

end VerifiedCC.Logic.VCG.Examples.AmbSegEx
