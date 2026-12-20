/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Destruct.Fwd

/-!
# `Destruct.correct`: SSA destruction refines

docs/design/SSA.md, section 4. For units that are `Mx.Ok` (in
particular, each block's parameters distinct: `Mx.Func.Ok.blockParams`),
the destructed units refine the originals, by a backward simulation with
an index (`bsim`): a step of the destructed units is matched by the
originals' self-moves and one step with the same label, or, for an
edge's moves and the entry into a split block, by no step with a smaller
index (`step_back`); the destructed units step wherever the originals,
past the erased self-moves, do (`fwd_body`, `fwd_wait`), and always
during an edge (`fwd_edge`).

The premise is needed: `Mx.takeEdge` lets a later duplicate parameter
win, so for parameters `[p, p]` and arguments `[q, p]` the edge keeps `p`,
while the moves, without the self-move `p ← p`, would write `q` into `p`
(`DestructTests.dupParams`).
-/

namespace VerifiedCC.Proof.Destruct

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Destruct
open VerifiedCC.Proof.Alloc (Same)

variable (P : List Mx.Unit) (FL : Bridge.FlatLayout)

theorem stuck_run {a : Act} {code : List Mx.Instr} {term : Term} {stk : List Frame} {m : FMem}
    (h : ¬ ∃ l s1, Step P FL (.windows FL) (.run a code term stk m) l s1) : (Mx.lts P FL (.windows FL)).Stuck (.run a code term stk m) :=
  ⟨fun h => h, fun h => h, fun h => h, fun h => h, fun h => h, fun l s' hs => h ⟨l, s', hs⟩⟩

theorem stkRel_nil {stk : List Frame} (h : StkRel [] stk) : stk = [] := by cases h; rfl

theorem stkRel_nil' {stk' : List Frame} (h : StkRel stk' []) : stk' = [] := by cases h; rfl

theorem progress_body {a' a : Act} {code : List Mx.Instr} {term : Term} {l : IR.Label} {b : Block}
    {stk' stk : List Frame} {m : FMem} (hs : Same a' a) (hfn : a'.fn = func a.fn) (hok : a.fn.Ok)
    (hrg : Agree a.fn a'.regs a.regs) (hpos : Pos a.fn code term l b) (hstk : StkRel stk' stk) :
    SilentBad (Mx.lts P FL (.windows FL)) (.run a code term stk m) ∨
      (∃ s', Star (Mx.lts P FL (.windows FL)) (.run a code term stk m) [] s' ∧ (Mx.lts P FL (.windows FL)).Stuck s') ∨
      (Mx.lts (P.map Destruct.unit) FL (.windows FL)).fault (.run a' (dropSelf code ++ tailF a.fn term) (dT a.fn l term) stk' m) ∨
      (Mx.lts (P.map Destruct.unit) FL (.windows FL)).trap (.run a' (dropSelf code ++ tailF a.fn term) (dT a.fn l term) stk' m) ∨
      ∃ l' t', (Mx.lts (P.map Destruct.unit) FL (.windows FL)).step (.run a' (dropSelf code ++ tailF a.fn term) (dT a.fn l term) stk' m) l' t' := by
  obtain ⟨sl, rest, rfl, hsl, hd, hrest⟩ := split_self code
  have hstar := star_selfs P FL (a := a) (term := term) (stk := stk) (m := m) (rest := rest) hsl
  by_cases hex : ∃ l s1, Step P FL (.windows FL) (.run a rest term stk m) l s1
  · obtain ⟨lb, s1, hst⟩ := hex
    obtain ⟨l', t1, ht⟩ := fwd_body P FL hs hfn hok hrg hpos.drop hstk hrest hst
    rw [hd]
    exact .inr (.inr (.inr (.inr ⟨l', t1, ht⟩)))
  · exact .inr (.inl ⟨_, hstar, stuck_run P FL hex⟩)

/-- **Destruction's simulation.** -/
def bsim (hP : ∀ m ∈ P, m.Ok) : BSim (Mx.lts (P.map Destruct.unit) FL (.windows FL)) (Mx.lts P FL (.windows FL)) where
  R i t s := SR FL i t s
  final := by
    intro _ t s hr hf
    cases hr with
    | wait hstk =>
      cases hstk with
      | nil => exact .inr ⟨_, Star.refl _, trivial⟩
      | cons _ _ => exact hf.elim
    | halted => exact .inr ⟨_, Star.refl _, trivial⟩
    | run _ _ => exact hf.elim
    | fault => exact hf.elim
    | wrong => exact hf.elim
    | envWrong => exact hf.elim
    | trapped => exact hf.elim
  ub := by
    intro _ t s hr hu
    cases hr with
    | wrong => exact ⟨_, Star.refl _, .inl trivial⟩
    | _ => exact hu.elim
  envBad := by
    intro _ t s hr hu
    cases hr with
    | envWrong => exact ⟨_, Star.refl _, .inr trivial⟩
    | _ => exact hu.elim
  trap := by
    intro _ t s hr hu
    cases hr with
    | trapped => exact .inr ⟨_, Star.refl _, trivial⟩
    | _ => exact hu.elim
  progress := by
    intro _ t s hr hnf
    cases hr with
    | run hrun hstk =>
      cases hrun with
      | body hs hfn hok hrg hpos => exact progress_body P FL hs hfn hok hrg hpos hstk
      | edge hs hfn hok hpos htk h0 hk hregs =>
        obtain ⟨l', t1, ht⟩ := fwd_edge P FL hfn hok hpos htk
        exact .inr (.inr (.inr (.inr ⟨l', t1, ht⟩)))
    | wait hstk =>
      rename_i stk' stk m sp h
      by_cases hex : ∃ l s1, Step P FL (.windows FL) (.wait stk m sp h) l s1
      · obtain ⟨lb, s1, hst⟩ := hex
        obtain ⟨l', t1, ht⟩ := fwd_wait P FL hstk hst
        exact .inr (.inr (.inr (.inr ⟨l', t1, ht⟩)))
      · have hns : ∀ l s', ¬ (Mx.lts P FL (.windows FL)).step (.wait stk m sp h) l s' := fun l s' h => hex ⟨l, s', h⟩
        cases hstk with
        | nil => exact (hnf trivial).elim
        | cons _ _ =>
          exact .inr (.inl ⟨_, Star.refl _, fun h => h, fun h => h, fun h => h, fun h => h, fun h => h, hns⟩)
    | fault => exact .inr (.inr (.inl trivial))
    | wrong => exact .inl ⟨_, Star.refl _, .inl trivial⟩
    | envWrong => exact .inl ⟨_, Star.refl _, .inr trivial⟩
    | halted => exact (hnf trivial).elim
    | trapped => exact .inr (.inr (.inr (.inl trivial)))
  step := by
    intro _ t s l t' hr ht
    obtain ⟨i', s1, hr', hm⟩ := step_back P FL hP hr ht
    exact .inr ⟨i', s1, hr', hm⟩

/-- **SSA destruction refines** (docs/design/SSA.md, section 4): for
well-formed units, every behaviour of the destructed units is permitted
by the originals. -/
theorem correct (hP : ∀ m ∈ P, m.Ok) (f₀ : Bridge.Flat.FMem) :
    Refines (Mx.lts (P.map Destruct.unit) FL (.windows FL)) (Mx.init FL f₀) (Mx.lts P FL (.windows FL)) (Mx.init FL f₀) :=
  (bsim P FL hP).refines (i := 0) (SR.wait .nil)

end VerifiedCC.Proof.Destruct
