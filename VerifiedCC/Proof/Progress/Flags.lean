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
  docs/design/VLA.md section 10, the PR 2 row). `GoodSAt`,
  `GoodStepAt` and `UnitsAt.typed` type at it and, at `true`, refuse
  the forms excluded at `va` (`Stmt.hasVlaStore`); `GoodCAt .vlaBound`
  (a bound's store) arises only at `true`; `SInvAt.progress` at `true`
  takes `StateShape`;
* `am`: atomic operations (`Typed`'s `atom`; docs/design/ATOMICS.md,
  the A5-3 row). `GoodSAt`, `GoodStepAt` and `UnitsAt.typed` type at
  it; `SInvAt.progress` holds at either value; the steps keep `SInvAt`
  at either value at `va = false`, and at `am = false` at `va = true`
  (`hvv : va = true → vo = false ∧ am = false`: `Typed.func` types a
  body at `atom := false` there, `UnitsAt.vlaVo`).
* `mem`: calls returned in memory at statement position (`Typed`'s
  `mem`, `Typed.memStmt`; C2-low-1b).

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
  /-- Variably modified types. -/
  va : Bool := false
  /-- Atomic operations (`Typed`'s `atom`, docs/design/ATOMICS.md, A5-3). -/
  am : Bool := false
  /-- Calls returned in memory at statement position (`Typed`'s `mem`). -/
  mem : Bool := false
  deriving DecidableEq, Repr, Inhabited

end VerifiedCC.Proof.Progress
