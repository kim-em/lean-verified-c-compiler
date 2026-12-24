/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.Pass
import VerifiedCC.Proof.Opt.Fold
import VerifiedCC.Proof.Opt.CmpBranch

/-!
# The schedule's guarantee

docs/design/OPT.md, section 2.1. Every pass of the schedule
(`Compile.Opt.schedule`) meets the contract (`schedule_correct`, from
each pass's proof: constant folding's, `fold_correct`,
`Proof/Opt/Fold.lean`; compare-and-branch's, `cmpbr_correct`,
`Proof/Opt/CmpBranch.lean`), so the schedule keeps `Pre` (`run_pre`), adds
no reference (`run_refs`), and refines its input, each unit at its own
level (`run_refines`), by `runOn_refines` (`Proof/Opt/Pass.lean`).
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile VerifiedCC.Compile.Opt

/-- **Every pass of the schedule meets the contract.** -/
theorem schedule_correct : ∀ P ∈ schedule, P.Correct := by
  intro P h
  simp only [schedule, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact fold_correct
  · exact cmpbr_correct

/-- **`Opt.run_pre`**: the schedule, at the level of options `o`, keeps
`Pre` (`run_refines`' first conjunct, for one unit). -/
theorem run_pre (o : Opts) {g : Cfg.Unit} (h : Pre g) : Pre (Opt.run o g).1 := by
  rw [run_eq_runOn]; exact runOn_pre schedule schedule_correct o h

/-- **`Opt.run_refs`**: the schedule, at the level of options `o`, adds no
reference: every reference of its output is one of its input's, so
every fact of emission's that holds of each reference of the input
(`Proof/Emit/TotalSource.lean`, `KeyGood`) holds of the output's. -/
theorem run_refs (o : Opts) {g : Cfg.Unit} {k : RefKey} (h : Refs (Opt.run o g).1 k) : Refs g k := by
  rw [run_eq_runOn] at h; exact runOn_refs schedule schedule_correct o h

/-- **`Opt.run_ssaInt`**: the schedule keeps SSA of the non-floating
temporaries of an input with `Pre`. -/
theorem run_ssaInt (o : Opts) {g : Cfg.Unit} (hp : Pre g) (h : Cfg.SsaInt g) : Cfg.SsaInt (Opt.run o g).1 := by
  rw [run_eq_runOn]; exact runOn_ssaInt schedule schedule_correct o hp h

/-- **`Opt.run_refines`**: the schedule, each unit at its own level
(`Opt.run`), refines its input. -/
theorem run_refines (us : List (Opts × Cfg.Unit)) (E : C.EnvSpec) (m₀ : C.Mem)
    (hpre : ∀ p ∈ us, Pre p.2) (hssa : ∀ p ∈ us, Cfg.SsaInt p.2) (hst : Start (us.map (·.2)) m₀) :
    (∀ p ∈ us, Pre (Opt.run p.1 p.2).1) ∧
      Sem.Refines (Cfg.lts (us.map fun p => (Opt.run p.1 p.2).1) E) (.wait [] m₀, [])
        (Cfg.lts (us.map (·.2)) E) (.wait [] m₀, []) ∧
      (NoModelOnly (Cfg.lts (us.map (·.2)) E) (ModelOnly (us.map (·.2))) (.wait [] m₀, []) →
        Opt.Refines (ModelOnly (us.map (·.2))) (Cfg.lts (us.map fun p => (Opt.run p.1 p.2).1) E) (.wait [] m₀, [])
          (Cfg.lts (us.map (·.2)) E) (.wait [] m₀, [])) := by
  simp only [run_eq_runOn]
  exact runOn_refines schedule schedule_correct us E m₀ hpre hssa hst

end VerifiedCC.Proof.Opt
