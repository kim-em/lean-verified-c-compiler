/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import CFrontend.Syntax.Parser
import CFrontend.Elab.Decl
import CFrontend.Elab.Dump
import VerifiedCC.Frontend.Slice1

/-! Unit tests for the first-slice intake (`VerifiedCC.Frontend.Slice1`),
checked at build time on programs elaborated by `lean-c-frontend` from
preprocessed text (no external preprocessor, so no headers).

* `__int128` and `unsigned __int128` (frontend `IntKind.int128`,
  `.uint128`) are outside the slice, also as a global whose initialiser
  flattens to two 8-byte items, which `DataItem.inSlice` allows.
* The frontend's defined-bit mask (`--emit=data`, `Elab.staticData`): in
  the slice every byte of an initialised object is defined, so the flat
  items alone give its initial bytes (`VerifiedCC.C.initBytes`). -/

open CFrontend VerifiedCC.Frontend.Slice1

/-- Elaborate preprocessed text, or `none` if the frontend reports an error. -/
private def elab? (src : String) : Option Ast.Program :=
  let (tu, ds, sys) := Syntax.parseTextFull Dialect.default "t.c" src
  if ds.any (·.severity == .error) then none else
  let (p, ds') := Elab.elaborate {} sys tu
  if ds'.any (·.severity == .error) then none else some p

/-- The rejection identifiers of `check`, or `none` if elaboration failed. -/
private def ids? (src : String) : Option (List String) :=
  (elab? src).map fun p => (check p).toList.map (·.id)

/-- The `defined` masks of `--emit=data`, one per initialised object. -/
private def masks? (src : String) : Option (List String) :=
  (elab? src).map fun p =>
    ((Elab.staticData {} p).splitOn "\n").filterMap fun l =>
      if l.startsWith "  defined " then some (l.drop 10).toString else none

private def allDefined (m : String) : Bool := m.length % 2 == 0 && m.all (· == 'f')

/-- Rejected, and only for types outside the slice. -/
private def onlyType (src : String) : Bool :=
  match ids? src with
  | some ids => !ids.isEmpty && ids.all (· == "slice1.type")
  | none => false

-- `__int128` is outside the slice: as a global with an initialiser (the
-- rejection names the type, not the flattened items), without one, as a
-- local, a parameter and a result.
#guard onlyType "__int128 g = 1;"
#guard onlyType "unsigned __int128 g;"
#guard (ids? "__int128_t g; __uint128_t h; int f(void) { return (int)g + (int)h; }").map
  (fun ids => ids.contains "slice1.type" && ids.contains "slice1.conv") == some true
#guard onlyType "int f(int x) { unsigned __int128 y = x; return x; }"
#guard onlyType "__int128 f(__int128 x) { return x; }"
-- Arithmetic at width 128 through a conversion back to `int`.
#guard (ids? "int f(int x) { return (int)((__int128)x + 1); }").map (·.contains "slice1.conv") == some true

-- The slice's initialised objects are fully defined: no padding, no
-- unnamed bit-fields, no unions.
private def initialised : String :=
  "int a = 1; int t[4] = {1, 2}; int *p = &t[1]; int **q = &p; int *z = 0; int u[5] = {0};"
#guard ids? initialised == some []
#guard (masks? initialised).map (·.length) == some 6
#guard (masks? initialised).map (·.all allDefined) == some true
-- The mask does distinguish padding where there is some (outside the slice).
#guard (masks? "struct s { char c; int i; } v = {1, 2};").map (·.all allDefined) == some false

-- A GNU range initialiser with a side effect goes through a `__range.N`
-- temporary of the enclosing block (an `int` local, assigned by the first
-- store): in the slice.
private def range : String := "int g(void); int f(void) { int a[4] = {[0 ... 3] = g()}; return a[0]; }"
#guard ids? range == some []
#guard (elab? range).map (fun p => p.functions.any fun f =>
  f.body.any fun b => b.locals.any (·.name.startsWith "__range.")) == some true
