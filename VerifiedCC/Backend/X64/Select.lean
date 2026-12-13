/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Mx

/-!
# Baseline instruction selection: `Cfg` to `Mx`

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *Instruction
selection*). A total function: every instruction of `Cfg` at every type
has a baseline tiling (PLAN.md: selection never depends on a side
condition holding), each temporary of `Cfg` becomes one virtual register,
block parameters become `Mx` block parameters, slots are kept. Milestone
7 replaces the tiling by rules in a DSL with a coverage check; the
baseline rules are those of this pass.

**PLACEHOLDER (lane D).** The body keeps the globals and declarations and
drops every function; lane D replaces it.
-/

namespace VerifiedCC.Backend.X64

open VerifiedCC.IR

/-- Select one unit. -/
def select (u : Cfg.Unit) : Mx.Unit :=
  -- PLACEHOLDER (lane D): functions are dropped.
  { target := u.target, globals := u.globals, decls := u.decls, funcs := [] }

end VerifiedCC.Backend.X64
