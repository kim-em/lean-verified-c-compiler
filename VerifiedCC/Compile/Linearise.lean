/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg

/-!
# Linearisation: `Lc` to `Cfg`

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *Linearisation*).
A total function (no error branch): structured statements become basic
blocks, `scope` becomes `alloc` on entry and `free` on every exit (the
fall-through edge, each `exit` crossing the scope, each `ret` inside it).
It produces no block parameters.

**PLACEHOLDER (lane B).** The body keeps the globals and declarations and
drops every function. It is unreachable in the pipeline until lowering
exists (`lower` fails first), and lane B replaces it.
-/

namespace VerifiedCC.Compile

open VerifiedCC.IR

/-- Linearise one function. PLACEHOLDER (lane B): no blocks. -/
def lineariseFunc (f : Lc.Func) : Cfg.Func :=
  { name := f.name, sig := f.sig, slots := f.slots, params := f.params, entry := 0, blocks := [] }

/-- Linearise one unit. -/
def linearise (u : Lc.Unit) : Cfg.Unit :=
  -- PLACEHOLDER (lane B): functions are dropped.
  { target := u.target, globals := u.globals, decls := u.decls, funcs := [] }

end VerifiedCC.Compile
