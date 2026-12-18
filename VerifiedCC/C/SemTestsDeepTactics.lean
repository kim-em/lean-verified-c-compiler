/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.Mem
import VerifiedCC.C.SemTestsMainArgv

/-!
# Tactic macros of `VerifiedCC.C.SemTestsDeep`

They live here, not in the test module, so that a named test's own module declares no
syntax (scripts/mutation_check.py, `env_errors`; docs/design/MUTATIONS.md, *How it
runs*): its parse could not be checked in a mutant whose test fails. A module between
a mutated one and the test, as this one is, is checked in the mutant too. Hygiene is off
for the macro, so that the test module's own definitions it names resolve where it is
used.
-/

namespace VerifiedCC.C.SemTestsDeep

open VerifiedCC.C.Mem

set_option hygiene false in
/-- Consistency of a placement of `mCh`, or of `mCh` with some blocks
updated, by cases on its blocks. -/
macro "ch_cases" : tactic => `(tactic|
  (refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by simp [Mem.update, mCh] at hc⟩
   · rcases b with _ | _ | _ | _ | _ | b <;> simp [Mem.update, mCh] at hb <;> subst hb <;>
       simp [plCh, plBad, chL, chH, chX, chY, chZ, Block.Fits, Mem.addrBound]
   · rcases b with _ | _ | _ | _ | _ | b <;> rcases b' with _ | _ | _ | _ | _ | b' <;>
       simp [Mem.update, mCh] at hb hb' hne <;> subst hb hb' <;>
       simp [plCh, plBad, chL, chH, chX, chY, chZ, Mem.addrBound]))

end VerifiedCC.C.SemTestsDeep
