/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness

/-!
# The interfaces of the units

The statements bind the interface of the linked source the link resolves
(`Open.ifaceOf (srcAt T units foreign)`), `ifaceAt`, which the
composition's statements (`Chain.refines'`) read. The startup memory and
the interface facts (`Chain.bridge_init`, `iface_lower`, `vols_in`) still
read the interface of the units as elaborated, `ifaceOfSrc` (of
`srcOf`); for units with no common definition, which is every unit the
compiler admits today, the two are equal (`Main.srcAt_eq_srcOf`,
`Main.srcAt_of_pipeline`; issue #1077's stage 4c-2c removes that use).
The names say which source each reads, so neither is mistaken for the
other when a foreign list overrides a definition.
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
