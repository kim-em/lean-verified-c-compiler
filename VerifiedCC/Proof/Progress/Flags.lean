/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
# The flags of the progress invariant

The invariants of `Inv.lean` (`SInvAt`, `UnitsAt` and their parts) are
indexed by one record of the typing flags they are stated at, instead of
one positional `Bool` each, so that a further flag is one more field:

* `fl`: the floats slice (`Typed`'s `floats`);
* `vo`: volatile lvalues (`Typed`'s `vol`);
* `va`: variably modified types (`Typed`'s `vla`; milestone 9,
  docs/design/VLA.md section 10, the PR 2 row). It is not yet read by
  any invariant: a later step of PR 2 states the invariants at it.

`{}` is the default index, with every flag `false`. The trusted checker
(`Frontend.Typed.checkAt`) keeps its positional flags.
-/

namespace VerifiedCC.Proof.Progress

/-- The typing flags of the progress invariant. -/
structure Flags where
  /-- The floats slice. -/
  fl : Bool := false
  /-- Volatile lvalues. -/
  vo : Bool := false
  /-- Variably modified types (not yet read by any invariant). -/
  va : Bool := false
  deriving DecidableEq, Repr, Inhabited

end VerifiedCC.Proof.Progress
