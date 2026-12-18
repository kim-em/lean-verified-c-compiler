/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Env
import VerifiedCCSpec.C.Args

/-!
# Tactic macros of `VerifiedCC.C.SemTestsPlacement`

They live here, not in the test module, so that a named test's own module declares no
syntax (scripts/mutation_check.py, `env_errors`; docs/design/MUTATIONS.md, *How it
runs*): its parse could not be checked in a mutant whose test fails. A module between
a mutated one and the test, as this one is, is checked in the mutant too. Hygiene is off
for the macro, so that the test module's own definitions it names resolve where it is
used.
-/

namespace VerifiedCC.C.SemTestsPlacement

open VerifiedCC.C.Mem

set_option hygiene false in
/-- Consistency and boundedness of a memory of `memOf` by cases on its
blocks. -/
macro "mem_cases" : tactic => `(tactic|
  first
  | (refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by simp [memOf] at hc⟩
     · rcases b with _ | _ | _ | _ | b <;> simp [memOf] at hb <;> subst hb <;>
         simp [rblk, ublk, Block.Fits, Mem.addrBound]
     · rcases b with _ | _ | _ | _ | b <;> rcases b' with _ | _ | _ | _ | b' <;>
         simp [memOf] at hb hb' hne <;> subst hb hb' <;> simp [rblk, ublk, Mem.addrBound])
  | (intro b blk hb
     rcases b with _ | _ | _ | _ | b <;> simp [memOf] at hb <;> subst hb <;> simp [rblk, ublk, Mem.addrBound]))

end VerifiedCC.C.SemTestsPlacement
