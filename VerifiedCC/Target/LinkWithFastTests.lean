/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.LinkWithFast
import VerifiedCC.Target.LinkTests
import VerifiedCC.Target.ImageTests

/-!
# Tests of `linkWithFast` (`Target/LinkWithFast.lean`)

`linkWithFast_eq` proves `linkWithFast` equal to `Link.linkWith`; these
tests only exercise the fast code on inputs. They are evaluated when the
file is elaborated (`run_tac expectEq`): the kernel does not reduce the
hash maps' string hashing, so `decide` cannot run `linkWithFast`.

* `commonBaseErrors`' extra bases follow their first occurrence in
  `commons`, and so do `linkWithFast`'s;
* on the common-link fixtures of `Target/LinkTests.lean` (`Commons`),
  `linkWithFast` and `linkWith` give the same errors and, on success, the
  same placed pieces with their owners, boundary, symbols, input
  definitions, common pieces and tails, and RELRO ranges (`fingerprint`).
-/

namespace VerifiedCC.Target.LinkWithFastTests

open VerifiedCC.Target.Link VerifiedCC.Target.LinkWithFast VerifiedCC.Target.LinkTests
  VerifiedCC.Target.LinkTests.Commons
open VerifiedCC.Target.ImageTests (expectEq)

/-- What the tests compare of a link's result: its errors, or the
projections of the linked program `Commons` reads, and more. -/
def fingerprint (r : Except (List LinkError) Linked) :
    List LinkError × Option (List ((Bool × SecKind × Nat × Nat × List Label) × Option Nat) ×
      List (Label × Nat) × List Label × Label × List SymDef × List (InputDefId × SymDef) ×
      List (Bool × SecKind × Nat × Nat × List Label) × List (Nat × Nat) × List (Nat × Nat)) :=
  match r with
  | .error es => (es, none)
  | .ok L => ([], some ((L.pieces.map shape).zip L.owners, L.externs, L.exported, L.envRet, L.symbols, L.inputs,
      L.commonPieces.map shape, L.commonTails, L.relro))

/-! ## The extra bases, in first-occurrence order -/

/-- With no components, every base is extra: `z` then `a`, once each. -/
theorem commonBaseErrors_order : True := by
  run_tac expectEq (commonBaseErrors [("z", 8), ("a", 16), ("z", 8)] []) [.commonBase "z", .commonBase "a"]
  run_tac expectEq (errors (linkWithFast [("z", 8), ("a", 16), ("z", 8)] [] envRetL)) [.commonBase "z",
    .commonBase "a", .envRet envRetL]
  run_tac expectEq (errors (linkWithFast [("z", 8), ("a", 16), ("z", 8)] [] envRetL .lib)) [.commonBase "z",
    .commonBase "a"]
  trivial

/-! ## Agreement with `linkWith` on the common-link fixtures -/

/-- The fixtures: bases and components. -/
def fixtures : List (List (Label × Nat) × List Component) :=
  [ ([("x", 0x405000)], [ourC [comm "x" 4 4] ["x"], libc, fc [comm "x" 16 16]]),
    ([("x", 0x405000)], [ourC [comm "x" 4 4] ["x"], ourAux [comm "x" 8 8], libc, fc [comm "x" 16 16]]),
    ([("x", 0x405000)], [ourC [comm "x" 8 8] ["x"], ourAux [comm "x" 4 4], libc, fc [comm "x" 16 16]]),
    ([("x", 0x405040)], [ourC [] ["x"], libc, fc [comm "x" 16 4], fc [comm "x" 8 64]]),
    ([("x", 0x405020)], [ourC [] ["x"], libc, fc [comm "x" 8 64], fc [comm "x" 16 4]]),
    ([], [ourC [comm "x" 32 4] ["x"], libc, strongObj "x" 0x403000 8]),
    ([], [ourC [] ["x"], libc, strongObj "x" 0x403000 8, fc [comm "x" 32 4]]),
    ([("x", 0x405000)], [ourC [comm "x" 4 4] ["x"], libc,
      fc [{ name := "x", weak := true, func := false, size := 8 }] [opaquePiece .data 0x403000 8 [("x", 0)]]]),
    ([], [ourC [] ["x"], libc,
      fc [{ name := "x", weak := true, func := false, size := 1 }, { name := "x", func := false, size := 4 }]
        [opaquePiece .data 0x403000 4 [("x", 0)]]]),
    ([], [ourC [] ["x"], libc,
      fc [{ name := "x", weak := true, func := false, size := 4 }] [opaquePiece .data 0x403100 4 [("x", 0)]],
      fc [{ name := "x", func := false, size := 4 }, { name := "x", weak := true, func := false, size := 4 }]
        [opaquePiece .data 0x403000 4 [("x", 0)]]]),
    ([], [ourC [] ["x"], libc, strongObj "x" 0x403000 4, strongObj "x" 0x403100 4]),
    ([], [ourC [] ["x"], libc]),
    ([("x", 0x405000), ("y", 0x406000)], [ourC [comm "x" 4 4] ["x"], libc]),
    ([("x", 0x405000), ("x", 0x405000)], [ourC [comm "x" 4 4] ["x"], libc]),
    ([("x", 0x405000), ("y", 0x405008)], [ourC [comm "x" 16 8, comm "y" 8 8] ["x", "y"], libc]),
    ([], [ourC [comm "x" 4 3] ["x"], libc]),
    ([], [unitA, libc, fc [comm "f" 8 8], fnF 0x401030 (some 7)]),
    ([], [callF, libc, fc [comm "f" 8 8], fnF 0x401030 none]),
    ([], [ourC [] ["x"], libc,
      fc [{ name := "x", weak := true, func := false, size := 4 }, { name := "x", func := false, size := 4 }]
        [opaquePiece .data 0x403000 8 [("x", 0), ("x", 4)]]]),
    ([], [ourC [] ["x"], libc, strongObj "x" 0x403000 4,
      fc [{ name := "x", weak := true, func := false, size := 4 }] [opaquePiece .data 0x403100 8 [("x", 0), ("x", 4)]]]),
    ([], [unitA, libc]) ]

theorem fixtures_agree : True := by
  run_tac do
    for (commons, cs) in fixtures do
      for prof in [Profile.exe, Profile.lib] do
        expectEq (fingerprint (linkWithFast commons cs envRetL prof)) (fingerprint (linkWith commons cs envRetL prof))
  trivial

/-- The fixtures are not all failures: some link, with common pieces. -/
theorem fixtures_some_link : True := by
  run_tac expectEq (decide (5 < (fixtures.filter fun (commons, cs) =>
    (errors (linkWithFast commons cs envRetL)).isEmpty).length)) true
  run_tac expectEq (fingerprint (linkWithFast [("x", 0x405000)] [ourC [comm "x" 4 4] ["x"], libc,
    fc [comm "x" 16 16]] envRetL)).2.isSome true
  trivial

end VerifiedCC.Target.LinkWithFastTests
