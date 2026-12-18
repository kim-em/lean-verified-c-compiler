/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

import VerifiedCC.C.SemTestsR4
import VerifiedCC.C.SemTestsEnumFloat

/-!
# Tactic macros of `VerifiedCC.C.SemTestsConvAlign`

They live here, not in the test module, so that a named test's own module declares no
syntax (scripts/mutation_check.py, `env_errors`; docs/design/MUTATIONS.md, *How it
runs*): its parse could not be checked in a mutant whose test fails. A module between
a mutated one and the test, as this one is, is checked in the mutant too.
-/

namespace VerifiedCC.C.SemTestsConvAlign

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTestsEnumFloat (rv qt)
open VerifiedCC.C.SemTests (intTy)
open VerifiedCC.C.SemTestsR1 (charQT aligned_of)
open VerifiedCC.C.SemTests (intObj consistent_one blk0)

/-- No conversion at `a` in the concrete cases it is used for: a checked
`CharTo` conversion between object pointer types (C17 6.3.2.3p7) whose
alignment, as `ptrAlign` gives it, does not divide `a`. It does not close
the two exempt forms, which differ in scope: `addsQuals`, a conversion
that only adds qualifiers (6.3.2.3p2; one that drops them, `const int *`
to `int *`, is checked), and `fromVoidPtr`, any conversion from `void *`,
which the model defines more widely than 6.3.2.3p1 and p7 do
(docs/C-SEMANTICS.md, *Alignment*). -/
macro "no_conv" : tactic => `(tactic| (
  intro h
  cases h with
  | ptrToPtr hdst hal =>
    cases hdst
    rcases hal with hv | hv | hal
    · cases hv
    · exact absurd hv (by decide)
    have := hal (fun _ => 8) ⟨⟨fun _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h), fun _ h => (nomatch h)⟩,
      fun _ _ _ h => (nomatch h)⟩
    exact absurd this (by decide)
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]))

end VerifiedCC.C.SemTestsConvAlign
