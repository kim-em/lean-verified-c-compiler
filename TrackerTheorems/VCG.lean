/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Tactic
import TrackerTheorems.VCG.IncIdx
import TrackerTheorems.VCG.RulesInc
import TrackerTheorems.VCG.Examples.Gcd
import TrackerTheorems.VCG.Examples.IncIdx
import TrackerTheorems.VCG.FirstBit
import TrackerTheorems.VCG.Examples.Wrap
import TrackerTheorems.VCG.Examples.Regress
import TrackerTheorems.VCG.Examples.Sweep
import TrackerTheorems.VCG.Examples.NautyBody
import TrackerTheorems.VCG.Examples.Next

/-!
# The verification-condition generator

A symbolic frame of a call (`VCG.Frame`), statement rules over it
(`VCG.Rules`), the values of expressions (`VCG.Eval`), a body's
statements with their source positions abstracted (`c_body`, `VCG.Body`)
and the tactics `c_val`, `c_vcg`, `c_enter` and `c_loop` (`VCG.Tactic`).
`VCG.Examples.Gcd` proves `gcd`'s specification with them; `VCG.FirstBit`
is nauty's `FIRSTBITNZ` as one expression rule; `VCG.Examples.Next` proves
nauty's `nextelement` with it.
-/
