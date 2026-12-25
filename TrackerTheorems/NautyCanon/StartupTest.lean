/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.NautyCanon.Program
import TrackerTheorems.NautyCanonIO.Program
import TrackerTheorems.Top.StartMem

/-!
# The nauty rows' links are in the startup class (regressions)

`Common.StartupClass`, decided (`Top.startupCheck`, `Top.startupClass_of_check`)
on the link of each nauty row's units, as `TrackerTheorems/Fib/Whole.lean` decides
fib's: the units of nauty-canon16 and of nauty-canonio. Each link has one external
object whose initialiser holds addresses, naugraph.c's `dispatch_graph` (function
designators of external functions, and null pointers), which the class admits.
-/

namespace TrackerTheorems.NautyCanon.StartupTest

open VerifiedCC VerifiedCC.C LeanCFrontend

/-- The link of `units` as `Top.startupCheck` is decided on (fib's form). -/
def link (units : List LeanCFrontend.Ast.Program) : C.Linked :=
  { target := Target.x86_64_linux, units := units, profile := fun _ => C.Profile.base }

theorem canon16_startupClass :
    Common.StartupClass (link [nauty, nautil, naugraph, schreier, rngstub, canon16]) :=
  Top.startupClass_of_check (by decide +kernel)

theorem canonio_startupClass :
    Common.StartupClass (link [NautyCanonIO.nauty, NautyCanonIO.nautil, NautyCanonIO.naugraph,
      NautyCanonIO.schreier, NautyCanonIO.rngstub, NautyCanonIO.canonio]) :=
  Top.startupClass_of_check (by decide +kernel)

end TrackerTheorems.NautyCanon.StartupTest
