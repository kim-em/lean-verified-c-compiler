/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.BSim
import VerifiedCC.Proof.Opt.TEq
import VerifiedCC.Proof.Opt.PassTests

/-!
# Tests of the passes' simulations and of `Opt.TEq`

On `PassTests`' small systems: a target that terminates at once
(`tgtT`) against a source that takes one silent step into undefined
behaviour (`srcU`). With that step unmarked, an `Opt.BSim` exists and
gives the escape; with it marked, none can (it would give the refinement
`no_ub_escape` refutes); and no `Opt.MxBSim` exists either, since an `Mx`
simulation takes no escape. A target undefined at once against the same
source has an `MxBSim`: an exact match is no escape. `TEq` relates two
states whose temporaries differ only outside the correspondence's live
set, and not two with different memories.
-/

namespace VerifiedCC.Proof.Opt.SimTests

open VerifiedCC.Sem VerifiedCC.Proof.Opt.PassTests

/-- The unmarked step of `srcU` into undefined behaviour is a genuine
failure. -/
theorem srcU_bad : Opt.BadAfter srcU (fun _ => False) false [] :=
  .inl ⟨[], none, false, true, .refl _, ⟨rfl, rfl, rfl⟩, rfl, rfl, id⟩

/-- An `Opt.BSim` with the step unmarked. -/
def simGenuine : Opt.BSim (fun _ => False) tgtT srcU where
  R _ _ s := s = false
  final h _ := by subst h; exact .inl srcU_bad
  ub _ h := h.elim
  envBad _ h := h.elim
  trap _ h := h.elim
  progress _ h _ := (h trivial).elim
  step _ h := h.elim

theorem genuine_refines : Opt.Refines (fun _ => False) tgtT () srcU false :=
  simGenuine.refines (i := 0) rfl

/-- **With the step marked, no `Opt.BSim` relates the starts.** -/
theorem no_bsim_marked (sim : Opt.BSim (fun _ => True) tgtT srcU) {i : Nat} (h : sim.R i () false) : False :=
  no_ub_escape (sim.refines h)

/-- **No `Opt.MxBSim` relates them either**: it takes no escape. -/
theorem no_mxbsim (sim : Opt.MxBSim tgtT srcU) {i : Nat} (h : sim.R i () false) : False :=
  no_ub_escape (sim.refines_all h _)

/-- An exact undefined-behaviour match is an `MxBSim`. -/
def simExact : Opt.MxBSim tgtU srcU where
  R _ _ s := s = false
  final _ h := h.elim
  ub h _ := by subst h; exact ⟨true, .step (l := none) ⟨rfl, rfl, rfl⟩ (.refl _), rfl⟩
  envBad _ h := h.elim
  trap _ h := h.elim
  progress _ _ hu := (hu trivial).elim
  step _ h := h.elim

example : Opt.Refines (fun _ => True) tgtU () srcU false := simExact.refines_all (i := 0) rfl _

/-! ## `TEq` -/

open VerifiedCC.IR VerifiedCC.IR.Cfg

/-- Two temporaries agree only where the correspondence asks: here, at
every point, temporary 0. -/
def onlyZero : Corr where
  fn _ f := f
  pt _ body' term' body term := body' = body ∧ term' = term
  live _ _ _ x := x = ⟨.cint, ⟨0⟩⟩

variable (a : Act) (m m' : C.Mem) (log : List C.Event)

/-- `a` with temporary 1 changed. -/
def a₁ : Act := { a with temps := a.temps.set ⟨.cint, ⟨1⟩⟩ (.int 7) }

theorem teq_dead_temp : Opt.TEq onlyZero (.run [] .trap (a₁ a) [] m, log) (.run [] .trap a [] m, log) :=
  ⟨.run ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun x hx => by subst hx; simp [a₁, Temps.set]⟩ .nil, rfl⟩

/-- Different memories are never related. -/
theorem teq_mem (h : m' ≠ m) : ¬ Opt.TEq onlyZero (.run [] .trap a [] m', log) (.run [] .trap a [] m, log) := by
  rintro ⟨hs, -⟩
  cases hs
  exact h rfl

/-- Nor are temporaries that differ where the correspondence asks. -/
theorem teq_live (h : a.temps ⟨.cint, ⟨0⟩⟩ ≠ .int 7) :
    ¬ Opt.TEq onlyZero (.run [] .trap { a with temps := a.temps.set ⟨.cint, ⟨0⟩⟩ (.int 7) } [] m, log)
      (.run [] .trap a [] m, log) := by
  rintro ⟨hs, -⟩
  cases hs with
  | run hr _ => exact h (by have := hr.temps _ rfl; simpa [Temps.set] using this.symm)

/-- A suspended internal call's frames: related for every returned
value, its destination receiving it. -/
example (dst : ATemp) : Opt.StkRel onlyZero [.internal (some dst) [] .trap (a₁ a)] [.internal (some dst) [] .trap a] := by
  refine .cons (.internal fun v => ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun x hx => ?_⟩) .nil
  subst hx
  simp only [Act.setDst, a₁, Temps.set]
  split <;> simp_all

end VerifiedCC.Proof.Opt.SimTests
