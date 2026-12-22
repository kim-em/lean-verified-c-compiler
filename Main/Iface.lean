/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness

/-!
# The interface of the units as elaborated

The statements bind the interface of the linked source the link resolves
(`Open.ifaceOf (srcAt T units foreign)`). For units with no common
definition, which is every unit the compiler admits today, that source is
`srcOf T units` (`Main.srcAt_eq_srcOf`). The proofs read the interface
of `srcOf` as `ifaceOfSrc`; the name says which source it reads, so it is
not mistaken for the statements' interface when a foreign list overrides
a definition.
-/

namespace VerifiedCC.Main

open LeanCFrontend VerifiedCC.Target VerifiedCC.Compile

/-- The interface of the units as elaborated (`srcOf`), with their unit
tags. -/
abbrev ifaceOfSrc (T : Target) (units : List (Opts × Ast.Program)) : Open.Iface :=
  Open.ifaceOf (srcOf T units) (units.map (·.1.unitTag))

/-- The interface of the units as the link resolves them (`srcAt`, with
the foreign components `foreign`), with their unit tags: the interface
the statements read (`RefinesAt`'s `F`). -/
abbrev ifaceAt (T : Target) (units : List (Opts × Ast.Program)) (foreign : List Link.Component) : Open.Iface :=
  Open.ifaceOf (srcAt T units foreign) (units.map (·.1.unitTag))

end VerifiedCC.Main
